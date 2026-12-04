/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FunctionalSpaces.WeightedBesov.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.TestFunction.Integral

/-!
# Distributional Pairing and Dyadic Bilinear Product Setup in Weighted Besov Spaces

Continuous distributional pairing bounds and Rychkov's canonical dyadic bilinear product
construction on weighted Besov spaces $\mathcal{B}^{s, w}_{p, q}(\varphi_0)$ over
`EuclideanSpace ℝ (Fin d)` (Rychkov 2001; Bahouri–Chemin–Danchin 2011, Chapter 2).

## Main declarations

* `Distribution.exists_pairing_le_weightedBesovENorm`,
  `Distribution.exists_pairing_le_weightedBesovENorm_expWeight`,
  `Distribution.exists_pairing_le_weightedBesovENorm_rychkovPolyWeight`:
  continuous distributional pairing estimates against test functions for general positive
  continuous weights, exponential weights (uniformly on `[0, μ_star]`), and polynomial weights.
* `Distribution.stdReproducingPsi0`, `Distribution.stdReproducingPsi`,
  `Distribution.stdReproducingBlock`, `Distribution.weightedBesovDyadicBlock`,
  `Distribution.weightedBesovPartialMul`, `Distribution.HasDyadicMulLimit`,
  `Distribution.weightedBesovMul`:
  canonical order-`2` Rychkov reproducing partners, smooth dyadic blocks
  $\delta_m f = \psi_m \ast (\varphi_m \ast f)$, square partial-sum products $S_N(f, g)$, and the
  symmetric distributional product $f \cdot g$.
* `Distribution.weightedBesovMul_comm`, `Distribution.weightedBesovMul_zero_left`,
  `Distribution.weightedBesovMul_zero_right`, `Distribution.weightedBesovMul_smul_left`,
  `Distribution.weightedBesovMul_smul_right`, `Distribution.weightedBesovMul_neg_left`,
  `Distribution.weightedBesovMul_neg_right`, `Distribution.weightedBesovMul_ofFun`:
  commutativity, zero, negation, and scalar-multiplication laws, and consistency with pointwise
  multiplication on compactly supported smooth test functions.
-/

@[expose] public section
noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Set TopologicalSpace
open scoped BoundedContinuousFunction Convolution Distributions ENNReal NNReal Pointwise Topology

namespace Distribution

local notation "E[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "𝓓R[" d "]" => 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)
local notation "𝓓'R[" d "]" => 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)

/-! ### Continuous distributional pairing bounds -/

section Pairing

variable {d : ℕ}

private lemma conv_reflect_dyadicRescale_le {M : ℕ} {ψ : 𝓓R[d]}
    (hψ : TestFunction.HasVanishingMoments M ψ) {R : ℝ}
    (hψR : tsupport (ψ : E[d] → ℝ) ⊆ closedBall 0 R) {χ : 𝓓R[d]} {N : ℝ}
    (hχ : ∀ z, ‖iteratedFDeriv ℝ (M + 1) (χ : E[d] → ℝ) z‖ ≤ N) (j : ℕ) (x : E[d]) :
    |TestFunction.conv (TestFunction.reflect (TestFunction.dyadicRescale j ψ)) χ x| ≤
      ((M + 1).factorial : ℝ)⁻¹ * R ^ (M + 1) * (∫ y, |ψ y|) *
        (2 : ℝ) ^ (-((M + 1 : ℕ) : ℝ) * (j : ℝ)) * N := by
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
      mul_comm j d]
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hvm_ref : TestFunction.HasVanishingMoments M (TestFunction.reflect ψ) := by
    rw [TestFunction.hasVanishingMoments_iff]; intro r hr
    rw [show (fun y ↦ TestFunction.monomial r y * TestFunction.reflect ψ y) =
        fun y ↦ (-1 : ℝ) ^ (∑ i, r i) * (TestFunction.monomial r (-y) * ψ (-y)) by
        ext y; rw [TestFunction.reflect_apply, ← neg_one_smul ℝ y, TestFunction.monomial_smul,
          ← mul_assoc, ← mul_assoc, ← mul_pow, show (-1 : ℝ) * (-1 : ℝ) = 1 by norm_num,
          one_pow, one_mul],
      integral_const_mul, integral_neg_eq_self (fun y ↦ TestFunction.monomial r y * ψ y) volume,
      TestFunction.hasVanishingMoments_iff.mp hψ r hr, mul_zero]
  have hsupp_ref : tsupport (TestFunction.reflect ψ : E[d] → ℝ) ⊆ closedBall 0 R := by
    rw [TestFunction.tsupport_reflect]; intro y hy; rw [Set.mem_neg] at hy
    rw [mem_closedBall_zero_iff, ← norm_neg]; exact mem_closedBall_zero_iff.mp (hψR hy)
  have hpow : (((2 : ℝ) ^ j)⁻¹) ^ (M + 1) = (2 : ℝ) ^ (-((M + 1 : ℕ) : ℝ) * (j : ℝ)) := by
    rw [inv_pow, ← pow_mul, mul_comm j (M + 1), ← Real.rpow_natCast,
      ← Real.rpow_neg (by positivity), Nat.cast_mul, neg_mul]
  rw [hchange]
  have hbound := TestFunction.abs_integral_mul_comp_le_of_hasVanishingMoments hvm_ref hsupp_ref
    (χ.contDiff.of_le (by exact_mod_cast le_top)) (x := x) (h := ((2 : ℝ) ^ j)⁻¹) (M := N)
    (by positivity) (fun z _ ↦ hχ z)
  rw [show ∫ y, |TestFunction.reflect ψ y| = ∫ y, |ψ y| from by
    simp_rw [TestFunction.reflect_apply]; exact integral_neg_eq_self (fun y ↦ |ψ y|) volume,
    hpow] at hbound
  exact hbound.trans_eq (by ring)

private lemma eLpNorm_closedBall_le_of_bound {g : E[d] → ℝ} (hg : Continuous g)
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

/-- **Continuous distributional pairing bound for weighted Besov spaces.**
For any Rychkov admissible kernel `φ₀`, continuous strictly positive weight `w`, `s : ℝ`,
`1 ≤ p < ∞`, `1 ≤ q ≤ ∞`, and test function `χ`, there exists `C > 0` independent of `f` such that
`ENNReal.ofReal |f χ| ≤ ENNReal.ofReal C * weightedBesovENorm φ₀ w s p q f` for every distribution
`f`. -/
theorem exists_pairing_le_weightedBesovENorm {L : ℕ} {φ₀ : 𝓓R[d]}
    (hφ₀ : TestFunction.IsRychkovKernel L φ₀) {w : E[d] → ℝ}
    (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x) (s : ℝ) {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (hq : 1 ≤ q) (χ : 𝓓R[d]) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : 𝓓'R[d]),
      ENNReal.ofReal |f χ| ≤ ENNReal.ofReal C * weightedBesovENorm φ₀ w s p q f := by
  have hφ₀_int := (TestFunction.isRychkovKernel_iff.mp hφ₀).1
  set M := Nat.ceil (max 0 (-s))
  have hMs : 0 < ((M + 1 : ℕ) : ℝ) + s := by
    have : -s ≤ (M : ℝ) := (le_max_right 0 (-s)).trans (Nat.le_ceil _); push_cast; linarith
  obtain ⟨ψ₀, ψ, hψ_vm, -, -, hrep, -⟩ := TestFunction.exists_localReproducingFormula M hφ₀_int
  let ψBlock : ℕ → 𝓓R[d] := fun j ↦ if j = 0 then ψ₀ else TestFunction.dyadicRescale j ψ
  obtain ⟨R₀, hR₀⟩ := ψ₀.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  obtain ⟨R₁, hR₁⟩ := ψ.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  obtain ⟨R₂, hR₂⟩ := χ.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  set R := max (max R₀ R₁) 0; set Rχ := max R₂ 0; set B := closedBall (0 : E[d]) (R + Rχ)
  have hψ₀R : tsupport (ψ₀ : E[d] → ℝ) ⊆ closedBall 0 R :=
    hR₀.trans (closedBall_subset_closedBall ((le_max_left R₀ R₁).trans (le_max_left _ 0)))
  have hψR : tsupport (ψ : E[d] → ℝ) ⊆ closedBall 0 R :=
    hR₁.trans (closedBall_subset_closedBall ((le_max_right R₀ R₁).trans (le_max_left _ 0)))
  have hχR : tsupport (χ : E[d] → ℝ) ⊆ closedBall 0 Rχ :=
    hR₂.trans (closedBall_subset_closedBall (le_max_left R₂ 0))
  obtain ⟨y₀, -, hy₀_min⟩ := (isCompact_closedBall (0 : E[d]) (R + Rχ)).exists_isMinOn
    ⟨0, mem_closedBall_self (by linarith [le_max_right (max R₀ R₁) 0, le_max_right R₂ 0])⟩
    hw_cont.continuousOn
  set m := w y₀; have hm_pos : 0 < m := hw_pos y₀; set p' := p.conjExponent
  have hholder : ENNReal.HolderConjugate p p' := ENNReal.HolderConjugate.conjExponent hp
  have hp'_ge1 : 1 ≤ p' := ENNReal.inv_le_one.mp (le_add_self.trans hholder.inv_add_inv_eq_one.le)
  obtain ⟨N₀, hN₀⟩ := (χ.hasCompactSupport.iteratedFDeriv 0).norm.exists_bound_of_continuous
    (χ.contDiff.continuous_iteratedFDeriv (by simp)).norm
  obtain ⟨N₁, hN₁⟩ := (χ.hasCompactSupport.iteratedFDeriv (M + 1)).norm.exists_bound_of_continuous
    (χ.contDiff.continuous_iteratedFDeriv (by simp)).norm
  set Nχ := max (max N₀ N₁) 0
  have hχ0 (z : E[d]) : |χ z| ≤ Nχ := by
    have := (hN₀ z).trans ((le_max_left N₀ N₁).trans (le_max_left _ 0))
    rwa [norm_norm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  have hχM (z : E[d]) : ‖iteratedFDeriv ℝ (M + 1) (χ : E[d] → ℝ) z‖ ≤ Nχ := by
    simpa only [norm_norm] using (hN₁ z).trans ((le_max_right N₀ N₁).trans (le_max_left _ 0))
  set C₀ := ∫ y, |ψ₀ y|; set C₁ := ((M + 1).factorial : ℝ)⁻¹ * R ^ (M + 1) * (∫ y, |ψ y|)
  have hC₀_nn : 0 ≤ C₀ := integral_nonneg fun _ ↦ abs_nonneg _
  have hC₁_nn : 0 ≤ C₁ := mul_nonneg (mul_nonneg (by positivity)
    (pow_nonneg (le_max_right _ _) _)) (integral_nonneg fun _ ↦ abs_nonneg _)
  set r : ℝ := (2 : ℝ) ^ (-(((M + 1 : ℕ) : ℝ) + s)); have hr_pos : 0 < r := by positivity
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set S := C₀ + C₁ * (1 - r)⁻¹; set Vp := max 1 (volume.real B)
  have hS_nn : 0 ≤ S := by have : 0 < 1 - r := sub_pos.mpr hr_lt1; positivity
  set C := m ^ (-(1 / p.toReal)) * Vp * (S * Nχ) + 1
  have hC_pos : 0 < C := by have : 0 ≤ Nχ := le_max_right _ _; positivity
  refine ⟨C, hC_pos, fun f ↦ ?_⟩
  rcases eq_or_ne (weightedBesovENorm φ₀ w s p q f) ∞ with htop | hf_fin
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']; exact le_top
  set Mf := (weightedBesovENorm φ₀ w s p q f).toReal
  have hMf_nn : 0 ≤ Mf := ENNReal.toReal_nonneg
  have hNχ_nn : 0 ≤ Nχ := le_max_right _ _
  have hterm_est (j : ℕ) :
      |∫ x, testConv (TestFunction.conv (TestFunction.rychkovBlock φ₀ j) (ψBlock j)) f x * χ x| ≤
        m ^ (-(1 / p.toReal)) * Vp * Mf * Nχ * (if j = 0 then C₀ else C₁ * r ^ j) := by
    rw [show ∫ x, testConv (TestFunction.conv (TestFunction.rychkovBlock φ₀ j) (ψBlock j)) f x *
          χ x = ∫ x, testConv (TestFunction.rychkovBlock φ₀ j) f x *
            TestFunction.conv (TestFunction.reflect (ψBlock j)) χ x by
          rw [ofFun_testConv_apply, ofFun_testConv_apply, TestFunction.reflect_conv,
            TestFunction.conv_assoc]]
    set g := TestFunction.conv (TestFunction.reflect (ψBlock j)) χ
    have hg_supp : tsupport (g : E[d] → ℝ) ⊆ B := (TestFunction.tsupport_conv_subset _ _).trans
      fun z ⟨u, hu, v, hv, hzv⟩ ↦ hzv ▸ mem_closedBall_zero_iff.mpr ((norm_add_le u v).trans
        (add_le_add (by
          rw [TestFunction.tsupport_reflect, Set.mem_neg] at hu; rw [← norm_neg]
          rcases eq_or_ne j 0 with rfl | hj0
          · exact mem_closedBall_zero_iff.mp (hψ₀R (by simpa [ψBlock] using hu))
          · exact mem_closedBall_zero_iff.mp
              (TestFunction.tsupport_dyadicRescale_subset_closedBall j
                hψR (by simpa [ψBlock, hj0] using hu)))
          (mem_closedBall_zero_iff.mp (hχR hv))))
    set Bj := (if j = 0 then C₀ else C₁ * (2 : ℝ) ^ (-((M + 1 : ℕ) : ℝ) * (j : ℝ))) * Nχ
    have hBj_nn : 0 ≤ Bj := by dsimp only [Bj]; split_ifs <;> positivity
    have hg_pt (x : E[d]) : |g x| ≤ Bj := by
      rcases eq_or_ne j 0 with rfl | hj0
      · simp only [Bj, ↓reduceIte, g, ψBlock, TestFunction.conv_apply_eq_integral,
          TestFunction.reflect_apply, ← Real.norm_eq_abs]
        calc ‖∫ t, ψ₀ (-t) * χ (x - t)‖ ≤ ∫ t, |ψ₀ (-t)| * Nχ := norm_integral_le_of_norm_le
              (((ψ₀.continuous.comp continuous_neg).abs.integrable_of_hasCompactSupport
                (ψ₀.hasCompactSupport.comp_homeomorph (Homeomorph.neg _)).norm).mul_const Nχ)
              (ae_of_all _ fun t ↦ by
                rw [Real.norm_eq_abs, abs_mul]
                exact mul_le_mul_of_nonneg_left (hχ0 (x - t)) (abs_nonneg _))
          _ = C₀ * Nχ := by rw [integral_mul_const, integral_neg_eq_self (fun t ↦ |ψ₀ t|) volume]
      · simp only [Bj, hj0, ↓reduceIte, g, ψBlock]
        exact conv_reflect_dyadicRescale_le hψ_vm hψR hχM j x
    set F := testConv (TestFunction.rychkovBlock φ₀ j) f
    have hFp_le : eLpNorm (B.indicator F) p volume ≤
        ENNReal.ofReal (m ^ (-(1 / p.toReal))) * eLpNorm F p (weightedVolume w) := by
      rw [eLpNorm_weightedVolume_eq_mul_rpow hw_cont.measurable.aemeasurable hw_pos
        (zero_lt_one.trans_le hp) hp_top]
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p
        ((continuous_testConv _ f).aestronglyMeasurable.indicator isClosed_closedBall.measurableSet)
        (Filter.Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ B
      · rw [Set.indicator_of_mem hx, eNorm_mul,
          Real.eNorm_eq_ofReal (Real.rpow_nonneg (hw_pos x).le _),
          ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hm_pos.le _)]
        have h1 : 1 ≤ m ^ (-(1 / p.toReal)) * w x ^ (1 / p.toReal) := by
          rw [Real.rpow_neg hm_pos.le, inv_mul_eq_div, one_le_div (Real.rpow_pos_of_pos hm_pos _)]
          exact Real.rpow_le_rpow hm_pos.le (hy₀_min hx) (by positivity)
        exact (one_mul _).symm.trans_le (mul_le_mul_left (ENNReal.one_le_ofReal.mpr h1) ‖F x‖ₑ)
      · simp [Set.indicator_of_notMem hx]
    have hg_Lp' := eLpNorm_closedBall_le_of_bound g.continuous hBj_nn hg_supp hg_pt hp'_ge1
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
          calc m ^ (-(1 / p.toReal)) * ((2 : ℝ) ^ (-(j : ℝ) * s) * Mf) *
                (Vp * (C₁ * (2 : ℝ) ^ (-((M + 1 : ℕ) : ℝ) * (j : ℝ)) * Nχ))
              = m ^ (-(1 / p.toReal)) * Vp * Mf * Nχ * (C₁ * ((2 : ℝ) ^ (-(j : ℝ) * s) *
                  (2 : ℝ) ^ (-((M + 1 : ℕ) : ℝ) * (j : ℝ)))) := by ring
            _ = _ := by rw [← Real.rpow_add two_pos]; congr 4; ring
    exact (ENNReal.ofReal_le_ofReal_iff (by
      have : 0 ≤ (if j = 0 then C₀ else C₁ * r ^ j) := by split_ifs <;> positivity
      positivity)).mp hL1
  have habs_le : |f χ| ≤ C * Mf := by
    refine le_of_tendsto (continuous_abs.continuousAt.tendsto.comp (hrep f χ))
      (eventually_atTop.mpr ⟨0, fun N _ ↦ ?_⟩)
    have hsum_le : ∑ j ∈ Finset.range (N + 1), (if j = 0 then C₀ else C₁ * r ^ j) ≤ S := by
      rw [Finset.sum_range_succ']; simp only [↓reduceIte, Nat.succ_ne_zero]; rw [add_comm]
      dsimp only [S]; gcongr; rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ((by rw [Finset.sum_range_succ']; linarith [pow_zero r] :
        ∑ k ∈ Finset.range N, r ^ (k + 1) ≤ ∑ k ∈ Finset.range (N + 1), r ^ k).trans ?_) hC₁_nn
      rw [geom_sum_eq hr_lt1.ne, ← neg_div_neg_eq, neg_sub, neg_sub, ← one_div]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le (N + 1)])
        (sub_pos.mpr hr_lt1).le
    refine ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ hterm_est j)).trans <|
      (Finset.mul_sum ..).symm.trans_le <|
        (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans ?_
    dsimp only [C]; linarith
  rw [← ENNReal.ofReal_toReal hf_fin, ← ENNReal.ofReal_mul hC_pos.le]
  exact ENNReal.ofReal_le_ofReal habs_le

/-- **Uniform exponential-weight distributional pairing bound.**
For any Rychkov admissible kernel `φ₀`, `0 ≤ μ_star`, `s : ℝ`, `1 ≤ p < ∞`, `1 ≤ q ≤ ∞`, and test
function `χ`, there exists `C > 0` independent of `μ` and `f` such that
`ENNReal.ofReal |f χ| ≤ ENNReal.ofReal C * weightedBesovENorm φ₀ (expWeight μ) s p q f` for all
`0 ≤ μ ≤ μ_star` and all distributions `f`. -/
theorem exists_pairing_le_weightedBesovENorm_expWeight {L : ℕ} {φ₀ : 𝓓R[d]}
    (hφ₀ : TestFunction.IsRychkovKernel L φ₀) {μ_star : ℝ} (_hμ_star : 0 ≤ μ_star) (s : ℝ)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) (hq : 1 ≤ q) (χ : 𝓓R[d]) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : ℝ), 0 ≤ μ → μ ≤ μ_star → ∀ (f : 𝓓'R[d]),
      ENNReal.ofReal |f χ| ≤ ENNReal.ofReal C * weightedBesovENorm φ₀ (expWeight μ) s p q f := by
  obtain ⟨C, hC, hbound⟩ := exists_pairing_le_weightedBesovENorm hφ₀
    (continuous_expWeight μ_star) (expWeight_pos μ_star) s hp hp_top hq χ
  exact ⟨C, hC, fun μ _ hμle f ↦ (hbound f).trans (mul_le_mul_right
    (weightedBesovENorm_expWeight_mono φ₀ hμle s p (zero_lt_one.trans_le hq) f) _)⟩

/-- **Polynomial-weight distributional pairing bound.**
For any Rychkov admissible kernel `φ₀`, `s : ℝ`, `1 ≤ p < ∞`, `1 ≤ q ≤ ∞`, and test function `χ`,
there exists `C > 0` independent of `f` such that
`ENNReal.ofReal |f χ| ≤ ENNReal.ofReal C * weightedBesovENorm φ₀ (rychkovPolyWeight d) s p q f` for
all distributions `f`. -/
theorem exists_pairing_le_weightedBesovENorm_rychkovPolyWeight {L : ℕ} {φ₀ : 𝓓R[d]}
    (hφ₀ : TestFunction.IsRychkovKernel L φ₀) (s : ℝ)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) (hq : 1 ≤ q) (χ : 𝓓R[d]) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : 𝓓'R[d]),
      ENNReal.ofReal |f χ| ≤
        ENNReal.ofReal C * weightedBesovENorm φ₀ (rychkovPolyWeight d) s p q f :=
  exists_pairing_le_weightedBesovENorm hφ₀
    (continuous_rychkovPolyWeight d) (rychkovPolyWeight_pos d) s hp hp_top hq χ

end Pairing

/-! ### Canonical Rychkov dyadic bilinear product -/

section DyadicProduct

variable {d : ℕ}

/-- Canonical order-`2` low-frequency reproducing partner `ψ₀` for
`TestFunction.stdRychkovKernel d`. -/
def stdReproducingPsi0 (d : ℕ) : 𝓓R[d] :=
  Classical.choose (TestFunction.exists_localReproducingFormula 2
    (TestFunction.isRychkovKernel_iff.mp (TestFunction.isRychkovKernel_stdRychkovKernel d)).1)

/-- Canonical order-`2` high-frequency reproducing partner `ψ` for
`TestFunction.stdRychkovKernel d`. -/
def stdReproducingPsi (d : ℕ) : 𝓓R[d] :=
  Classical.choose (Classical.choose_spec (TestFunction.exists_localReproducingFormula 2
    (TestFunction.isRychkovKernel_iff.mp (TestFunction.isRychkovKernel_stdRychkovKernel d)).1))

/-- Canonical order-`2` reproducing dyadic block `ψ_m` (`ψ₀` for `m = 0` and
`2^{dm} ψ(2^m ·)` for `m ≥ 1`). -/
def stdReproducingBlock (d m : ℕ) : 𝓓R[d] :=
  if m = 0 then stdReproducingPsi0 d else TestFunction.dyadicRescale m (stdReproducingPsi d)

private lemma stdReproducing_spec (d : ℕ) :
    TestFunction.HasVanishingMoments 2 (stdReproducingPsi d) ∧
    ∫ x, TestFunction.conv (TestFunction.stdRychkovKernel d) (stdReproducingPsi0 d) x = 1 ∧
    (∀ N, ∑ j ∈ Finset.range (N + 1),
      TestFunction.conv (TestFunction.rychkovBlock (TestFunction.stdRychkovKernel d) j)
        (stdReproducingBlock d j) =
      TestFunction.dyadicRescale N
        (TestFunction.conv (TestFunction.stdRychkovKernel d) (stdReproducingPsi0 d))) := by
  have h := Classical.choose_spec (Classical.choose_spec
    (TestFunction.exists_localReproducingFormula 2
      (TestFunction.isRychkovKernel_iff.mp (TestFunction.isRychkovKernel_stdRychkovKernel d)).1))
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Canonical smooth dyadic block $\delta_m f = \psi_m \ast (\varphi_m \ast f)$ associated to
`TestFunction.stdRychkovKernel d` and its canonical order-`2` Rychkov reproducing partners. -/
def weightedBesovDyadicBlock (m : ℕ) (f : 𝓓'R[d]) : E[d] → ℝ :=
  testConv (TestFunction.conv (stdReproducingBlock d m)
    (TestFunction.rychkovBlock (TestFunction.stdRychkovKernel d) m)) f

theorem weightedBesovDyadicBlock_def (m : ℕ) (f : 𝓓'R[d]) :
    weightedBesovDyadicBlock m f =
      testConv (TestFunction.conv (stdReproducingBlock d m)
        (TestFunction.rychkovBlock (TestFunction.stdRychkovKernel d) m)) f := rfl

private lemma weightedBesovDyadicBlock_eq_conv (m : ℕ) (f : 𝓓'R[d]) :
    weightedBesovDyadicBlock m f =
      (stdReproducingBlock d m : E[d] → ℝ) ⋆[mul ℝ ℝ, volume]
        testConv (TestFunction.rychkovBlock (TestFunction.stdRychkovKernel d) m) f := by
  ext x; rw [weightedBesovDyadicBlock_def]; exact (testConv_conv _ _ f x).symm

/-- Every canonical smooth dyadic block `weightedBesovDyadicBlock m f` is continuous. -/
theorem continuous_weightedBesovDyadicBlock (m : ℕ) (f : 𝓓'R[d]) :
    Continuous (weightedBesovDyadicBlock m f) :=
  continuous_testConv _ f

@[simp, grind =]
theorem weightedBesovDyadicBlock_zero (m : ℕ) :
    weightedBesovDyadicBlock m (0 : 𝓓'R[d]) = 0 := testConv_zero _

theorem weightedBesovDyadicBlock_add (m : ℕ) (f g : 𝓓'R[d]) :
    weightedBesovDyadicBlock m (f + g) =
      weightedBesovDyadicBlock m f + weightedBesovDyadicBlock m g := testConv_add _ f g

theorem weightedBesovDyadicBlock_smul (m : ℕ) (c : ℝ) (f : 𝓓'R[d]) :
    weightedBesovDyadicBlock m (c • f) = c • weightedBesovDyadicBlock m f := testConv_smul _ f c

private lemma sum_weightedBesovDyadicBlock (N : ℕ) (f : 𝓓'R[d]) :
    (fun x ↦ ∑ m ∈ Finset.range (N + 1), weightedBesovDyadicBlock m f x) =
      testConv (TestFunction.dyadicRescale N
        (TestFunction.conv (TestFunction.stdRychkovKernel d) (stdReproducingPsi0 d))) f := by
  ext x
  simp_rw [weightedBesovDyadicBlock_def]
  rw [← Finset.sum_apply, ← sum_testConv]
  have hcomm (m : ℕ) : TestFunction.conv (stdReproducingBlock d m)
      (TestFunction.rychkovBlock (TestFunction.stdRychkovKernel d) m) =
      TestFunction.conv (TestFunction.rychkovBlock (TestFunction.stdRychkovKernel d) m)
        (stdReproducingBlock d m) := TestFunction.conv_comm _ _
  simp_rw [hcomm]; rw [(stdReproducing_spec d).2.2 N]

/-- Square partial-sum distributional product
$S_N(f, g) = \mathrm{ofFun}\bigl((\sum_{\ell = 0}^N \delta_\ell f)
(\sum_{k = 0}^N \delta_k g)\bigr)$. -/
def weightedBesovPartialMul (N : ℕ) (f g : 𝓓'R[d]) : 𝓓'R[d] :=
  ofFun (⊤ : Opens (E[d]))
    (fun x ↦ (∑ ℓ ∈ Finset.range (N + 1), weightedBesovDyadicBlock ℓ f x) *
      (∑ k ∈ Finset.range (N + 1), weightedBesovDyadicBlock k g x)) volume ⊤

theorem weightedBesovPartialMul_def (N : ℕ) (f g : 𝓓'R[d]) :
    weightedBesovPartialMul N f g =
      ofFun (⊤ : Opens (E[d]))
        (fun x ↦ (∑ ℓ ∈ Finset.range (N + 1), weightedBesovDyadicBlock ℓ f x) *
          (∑ k ∈ Finset.range (N + 1), weightedBesovDyadicBlock k g x)) volume ⊤ := rfl

/-- Symmetry of the square partial-sum product `weightedBesovPartialMul`. -/
theorem weightedBesovPartialMul_comm (N : ℕ) (f g : 𝓓'R[d]) :
    weightedBesovPartialMul N f g = weightedBesovPartialMul N g f := by
  simp only [weightedBesovPartialMul_def, mul_comm]

/-- Predicate asserting that the square partial sums `weightedBesovPartialMul N f g` converge in
the distributional topology of `𝓓'(⊤, ℝ)` to `u`. -/
def HasDyadicMulLimit (f g u : 𝓓'R[d]) : Prop :=
  ∀ χ : 𝓓R[d], Tendsto (fun N ↦ weightedBesovPartialMul N f g χ) atTop (𝓝 (u χ))

/-- Canonical symmetric Rychkov dyadic product of two distributions `f, g : 𝓓'(⊤, ℝ)`, defined as
the weak-* limit in `𝓓'(⊤, ℝ)` of the square partial sums `weightedBesovPartialMul N f g` when that
distributional limit exists, and `0` otherwise. -/
def weightedBesovMul (f g : 𝓓'R[d]) : 𝓓'R[d] :=
  @dite _ (∃ u : 𝓓'R[d], HasDyadicMulLimit f g u) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

private lemma weightedBesovMul_eq_of_limit {f g u : 𝓓'R[d]} (hu : HasDyadicMulLimit f g u) :
    weightedBesovMul f g = u := by
  classical
  have hex : ∃ v : 𝓓'R[d], HasDyadicMulLimit f g v := ⟨u, hu⟩
  rw [weightedBesovMul, dite_eq_left_of_eq_true (eq_true hex)]
  ext χ
  exact tendsto_nhds_unique (Classical.choose_spec hex χ) (hu χ)

/-- Commutativity of the Rychkov dyadic product `weightedBesovMul`. -/
theorem weightedBesovMul_comm (f g : 𝓓'R[d]) :
    weightedBesovMul f g = weightedBesovMul g f := by
  classical
  have heq : ∀ u, HasDyadicMulLimit f g u ↔ HasDyadicMulLimit g f u := fun u ↦ by
    simp only [HasDyadicMulLimit, weightedBesovPartialMul_comm]
  by_cases h : ∃ u : 𝓓'R[d], HasDyadicMulLimit f g u
  · rcases h with ⟨u, hu⟩
    rw [weightedBesovMul_eq_of_limit hu, weightedBesovMul_eq_of_limit ((heq u).mp hu)]
  · have hg : ¬ ∃ u : 𝓓'R[d], HasDyadicMulLimit g f u := fun ⟨u, hu⟩ ↦ h ⟨u, (heq u).mpr hu⟩
    rw [weightedBesovMul, weightedBesovMul, dite_eq_right_of_eq_false (eq_false h),
      dite_eq_right_of_eq_false (eq_false hg)]

private lemma ofFun_apply_cont {F : E[d] → ℝ} (hF : Continuous F) (χ : 𝓓R[d]) :
    ofFun (⊤ : Opens (E[d])) F volume ⊤ χ = ∫ x, F x * χ x := by
  rw [ofFun_apply (hF.locallyIntegrable.locallyIntegrableOn _)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)

private lemma continuous_sum_dyadicBlock (N : ℕ) (f : 𝓓'R[d]) :
    Continuous (fun x ↦ ∑ m ∈ Finset.range (N + 1), weightedBesovDyadicBlock m f x) :=
  continuous_finsetSum _ fun m _ ↦ continuous_weightedBesovDyadicBlock m f

private lemma weightedBesovPartialMul_apply (N : ℕ) (f g : 𝓓'R[d]) (χ : 𝓓R[d]) :
    weightedBesovPartialMul N f g χ =
      ∫ x, ((∑ ℓ ∈ Finset.range (N + 1), weightedBesovDyadicBlock ℓ f x) *
        (∑ k ∈ Finset.range (N + 1), weightedBesovDyadicBlock k g x)) * χ x :=
  ofFun_apply_cont ((continuous_sum_dyadicBlock N f).mul (continuous_sum_dyadicBlock N g)) χ

@[simp, grind =]
theorem weightedBesovMul_zero_left (g : 𝓓'R[d]) : weightedBesovMul (0 : 𝓓'R[d]) g = 0 := by
  refine weightedBesovMul_eq_of_limit fun χ ↦ ?_
  have h0 : (fun N ↦ weightedBesovPartialMul N 0 g χ) = fun _ ↦ (0 : ℝ) := by
    ext N; simp [weightedBesovPartialMul_apply]
  rw [h0]; exact tendsto_const_nhds

@[simp, grind =]
theorem weightedBesovMul_zero_right (f : 𝓓'R[d]) : weightedBesovMul f (0 : 𝓓'R[d]) = 0 := by
  rw [weightedBesovMul_comm, weightedBesovMul_zero_left]

private lemma hasDyadicMulLimit_smul_left (c : ℝ) {f g u : 𝓓'R[d]}
    (hu : HasDyadicMulLimit f g u) : HasDyadicMulLimit (c • f) g (c • u) := fun χ ↦ by
  have heq : (fun N ↦ weightedBesovPartialMul N (c • f) g χ) =
      fun N ↦ c * weightedBesovPartialMul N f g χ := by
    ext N
    simp only [weightedBesovPartialMul_apply, weightedBesovDyadicBlock_smul, Pi.smul_apply,
      smul_eq_mul, ← Finset.mul_sum]
    rw [← integral_const_mul]; congr 1; ext x; ring
  rw [heq]; simpa [smul_eq_mul] using (hu χ).const_mul c

/-- Left scalar-multiplication compatibility for `weightedBesovMul`. -/
theorem weightedBesovMul_smul_left (c : ℝ) (f g : 𝓓'R[d]) :
    weightedBesovMul (c • f) g = c • weightedBesovMul f g := by
  classical
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · by_cases h : ∃ u : 𝓓'R[d], HasDyadicMulLimit f g u
    · rcases h with ⟨u, hu⟩
      rw [weightedBesovMul_eq_of_limit hu,
        weightedBesovMul_eq_of_limit (hasDyadicMulLimit_smul_left c hu)]
    · have hc_not : ¬ ∃ v : 𝓓'R[d], HasDyadicMulLimit (c • f) g v := fun ⟨v, hv⟩ ↦ h <| by
        refine ⟨c⁻¹ • v, ?_⟩
        simpa [inv_smul_smul₀ hc] using hasDyadicMulLimit_smul_left c⁻¹ hv
      rw [weightedBesovMul, weightedBesovMul, dite_eq_right_of_eq_false (eq_false hc_not),
        dite_eq_right_of_eq_false (eq_false h), smul_zero]

/-- Right scalar-multiplication compatibility for `weightedBesovMul`. -/
theorem weightedBesovMul_smul_right (c : ℝ) (f g : 𝓓'R[d]) :
    weightedBesovMul f (c • g) = c • weightedBesovMul f g := by
  rw [weightedBesovMul_comm, weightedBesovMul_smul_left, weightedBesovMul_comm]

@[simp, grind =]
theorem weightedBesovMul_neg_left (f g : 𝓓'R[d]) :
    weightedBesovMul (-f) g = -weightedBesovMul f g := by
  rw [← neg_one_smul ℝ f, weightedBesovMul_smul_left, neg_one_smul]

@[simp, grind =]
theorem weightedBesovMul_neg_right (f g : 𝓓'R[d]) :
    weightedBesovMul f (-g) = -weightedBesovMul f g := by
  rw [← neg_one_smul ℝ g, weightedBesovMul_smul_right, neg_one_smul]

/-- **Consistency of `weightedBesovMul` on test functions.**
For any two test functions `χ₁, χ₂ : 𝓓(⊤, ℝ)`, `weightedBesovMul` of their canonical distributions
equals the distribution associated to the pointwise product `x ↦ χ₁ x * χ₂ x`. -/
theorem weightedBesovMul_ofFun (χ₁ χ₂ : 𝓓R[d]) :
    weightedBesovMul (ofFun (⊤ : Opens (E[d])) χ₁ volume ⊤)
      (ofFun (⊤ : Opens (E[d])) χ₂ volume ⊤) =
      ofFun (⊤ : Opens (E[d])) (fun x ↦ χ₁ x * χ₂ x) volume ⊤ := by
  refine weightedBesovMul_eq_of_limit fun χ ↦ ?_
  set Φ₀ := TestFunction.conv (TestFunction.stdRychkovKernel d) (stdReproducingPsi0 d)
  have hΦ₀_int : ∫ x, Φ₀ x = 1 := (stdReproducing_spec d).2.1
  have hconv_eq (N : ℕ) (η : 𝓓R[d]) (x : E[d]) :
      ∑ m ∈ Finset.range (N + 1),
        weightedBesovDyadicBlock m (ofFun (⊤ : Opens (E[d])) η volume ⊤) x =
      TestFunction.conv (TestFunction.dyadicRescale N Φ₀) η x := by
    have hfun : (fun y ↦ ∑ m ∈ Finset.range (N + 1),
        weightedBesovDyadicBlock m (ofFun (⊤ : Opens (E[d])) η volume ⊤) y) =
        (TestFunction.conv (TestFunction.dyadicRescale N Φ₀) η : E[d] → ℝ) := by
      rw [sum_weightedBesovDyadicBlock, testConv_ofFun _ η.continuous.locallyIntegrable,
        TestFunction.conv_def]
    exact congrFun hfun x
  let toBcf : 𝓓R[d] →L[ℝ] (E[d] →ᵇ ℝ) := TestFunction.mkCLM ℝ (fun ψ ↦ (ψ : E[d] →ᵇ ℝ))
    (fun _ _ ↦ by ext x; rfl) (fun _ _ ↦ by ext x; rfl)
    fun K _ ↦ (ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℝ
      (n := (⊤ : ℕ∞)) (K := K) (E := E[d]) (F := ℝ)).continuous
  have hunif (η : 𝓓R[d]) :
      TendstoUniformly (fun N x ↦ TestFunction.conv (TestFunction.dyadicRescale N Φ₀) η x)
        (η : E[d] → ℝ) atTop := by
    have hlim := (toBcf.continuous.tendsto η).comp
      (TestFunction.tendsto_conv_dyadicRescale hΦ₀_int η)
    rw [Metric.tendstoUniformly_iff]; intro ε hε; rw [Metric.tendsto_nhds] at hlim
    filter_upwards [hlim ε hε] with N hN x
    rw [dist_comm, Real.dist_eq, ← Real.norm_eq_abs]
    refine (BoundedContinuousFunction.norm_coe_le_norm
      (toBcf (TestFunction.conv (TestFunction.dyadicRescale N Φ₀) η) - toBcf η) x).trans_lt ?_
    simpa only [Function.comp_apply, dist_eq_norm] using hN
  rw [Metric.tendsto_nhds]; intro ε hε
  let B₁ := ‖(χ₁ : E[d] →ᵇ ℝ)‖ + 1; let B₂ := ‖(χ₂ : E[d] →ᵇ ℝ)‖ + 1
  have hB (η : 𝓓R[d]) (x : E[d]) : |η x| ≤ ‖(η : E[d] →ᵇ ℝ)‖ + 1 := by
    have h := (η : E[d] →ᵇ ℝ).norm_coe_le_norm x
    rw [TestFunction.coe_toBoundedContinuousFunction, Real.norm_eq_abs] at h; linarith
  have hB₁_pos : 0 < B₁ := lt_of_le_of_lt (norm_nonneg _) (by dsimp [B₁]; linarith)
  have hB₂_pos : 0 < B₂ := lt_of_le_of_lt (norm_nonneg _) (by dsimp [B₂]; linarith)
  set Iχ := (∫ x, |χ x|) + 1
  have hIχ_pos : 0 < Iχ := by
    have : 0 ≤ ∫ x, |χ x| := integral_nonneg fun _ ↦ abs_nonneg _; positivity
  set δ := min 1 (ε / (2 * (B₁ + B₂ + 1) * Iχ))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  filter_upwards [Metric.tendstoUniformly_iff.mp (hunif χ₁) δ hδ_pos,
    Metric.tendstoUniformly_iff.mp (hunif χ₂) δ hδ_pos] with N hN₁ hN₂
  rw [weightedBesovPartialMul_apply]
  simp_rw [hconv_eq N χ₁, hconv_eq N χ₂]
  have hofFun : ofFun (⊤ : Opens (E[d])) (fun x ↦ χ₁ x * χ₂ x) volume ⊤ χ =
      ∫ x, (χ₁ x * χ₂ x) * χ x :=
    ofFun_apply_cont (χ₁.continuous.mul χ₂.continuous) χ
  rw [hofFun, Real.dist_eq, show (∫ x, (TestFunction.conv (TestFunction.dyadicRescale N Φ₀) χ₁ x *
        TestFunction.conv (TestFunction.dyadicRescale N Φ₀) χ₂ x) * χ x) -
      ∫ x, (χ₁ x * χ₂ x) * χ x =
      ∫ x, ((TestFunction.conv (TestFunction.dyadicRescale N Φ₀) χ₁ x *
        TestFunction.conv (TestFunction.dyadicRescale N Φ₀) χ₂ x) * χ x -
        (χ₁ x * χ₂ x) * χ x) from
    (integral_sub
      (((TestFunction.conv (TestFunction.dyadicRescale N Φ₀) χ₁).continuous.mul
          (TestFunction.conv (TestFunction.dyadicRescale N Φ₀) χ₂).continuous).mul χ.continuous
        |>.integrable_of_hasCompactSupport χ.hasCompactSupport.mul_left)
      ((χ₁.continuous.mul χ₂.continuous).mul χ.continuous
        |>.integrable_of_hasCompactSupport χ.hasCompactSupport.mul_left)).symm]
  have hpt (x : E[d]) :
      ‖((TestFunction.conv (TestFunction.dyadicRescale N Φ₀) χ₁ x *
          TestFunction.conv (TestFunction.dyadicRescale N Φ₀) χ₂ x) * χ x -
          (χ₁ x * χ₂ x) * χ x)‖ ≤ δ * (B₁ + B₂ + 1) * |χ x| := by
    set u₁ := TestFunction.conv (TestFunction.dyadicRescale N Φ₀) χ₁ x
    set u₂ := TestFunction.conv (TestFunction.dyadicRescale N Φ₀) χ₂ x
    have hd₁ : |u₁ - χ₁ x| ≤ δ := by simpa only [Real.dist_eq, abs_sub_comm] using (hN₁ x).le
    have hd₂ : |u₂ - χ₂ x| ≤ δ := by simpa only [Real.dist_eq, abs_sub_comm] using (hN₂ x).le
    have hu₁ : |u₁| ≤ B₁ + 1 := by
      have : δ ≤ 1 := min_le_left _ _
      linarith [abs_sub_abs_le_abs_sub u₁ (χ₁ x), hB χ₁ x]
    rw [Real.norm_eq_abs, show (u₁ * u₂) * χ x - (χ₁ x * χ₂ x) * χ x =
      ((u₁ - χ₁ x) * χ₂ x + u₁ * (u₂ - χ₂ x)) * χ x by ring, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc |(u₁ - χ₁ x) * χ₂ x + u₁ * (u₂ - χ₂ x)|
        ≤ |u₁ - χ₁ x| * |χ₂ x| + |u₁| * |u₂ - χ₂ x| :=
          (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ δ * B₂ + (B₁ + 1) * δ := add_le_add
          (mul_le_mul hd₁ (hB χ₂ x) (abs_nonneg _) hδ_pos.le)
          (mul_le_mul hu₁ hd₂ (abs_nonneg _) (by positivity))
      _ = δ * (B₁ + B₂ + 1) := by ring
  calc |∫ x, ((TestFunction.conv (TestFunction.dyadicRescale N Φ₀) χ₁ x *
          TestFunction.conv (TestFunction.dyadicRescale N Φ₀) χ₂ x) * χ x -
          (χ₁ x * χ₂ x) * χ x)|
      ≤ ∫ x, δ * (B₁ + B₂ + 1) * |χ x| := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_of_norm_le
          ((χ.continuous.abs.integrable_of_hasCompactSupport
            χ.hasCompactSupport.norm).const_mul _) (ae_of_all _ hpt)
    _ = δ * (B₁ + B₂ + 1) * ∫ x, |χ x| := integral_const_mul _ _
    _ ≤ (ε / (2 * (B₁ + B₂ + 1) * Iχ)) * (B₁ + B₂ + 1) * Iχ := by
        have hle : δ ≤ ε / (2 * (B₁ + B₂ + 1) * Iχ) := min_le_right _ _
        have hint_le : ∫ x, |χ x| ≤ Iχ := by dsimp [Iχ]; linarith
        exact mul_le_mul (mul_le_mul_of_nonneg_right hle (by positivity)) hint_le
          (integral_nonneg fun _ ↦ abs_nonneg _) (by positivity)
    _ = ε / 2 := by field_simp [(by positivity : (B₁ + B₂ + 1) ≠ 0), hIχ_pos.ne']
    _ < ε := half_lt_self hε

end DyadicProduct

end Distribution
end
