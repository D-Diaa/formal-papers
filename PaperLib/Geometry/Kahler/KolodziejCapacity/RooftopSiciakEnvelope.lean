/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.Pluripotential.GuedjZeriahi
public import PaperLib.Geometry.Kahler.KolodziejCapacity.OmegaPSHCone

import PaperLib.Data.EReal.ENNReal
import PaperLib.Data.EReal.Lattice
import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.TianAlpha

/-!
# Skoda Exponential Integrability, Rooftop Envelopes, and Alexander–Taylor Capacity

This module develops Skoda exponential integrability, uniform `L^Q`/`L^1` bounds, rooftop
envelopes, Siciak–Zeriahi extremal functions, and Alexander–Taylor capacity on compact Kähler
manifolds `(M, σ)` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
building on `PaperLib.Geometry.Kahler.KolodziejCapacity.OmegaPSHCone` and
`TauCeti.BandoMabuchi.exists_tian_alpha_invariant`:

1. **Uniform Skoda exponential integrability and `L^Q`/`L^1` bounds**: extends Tian's `α`-invariant
   to all supremum-normalized `u ∈ PSH(M, σ)` via monotone convergence, deducing uniform `L^Q`
   (`Q ≥ 1`) and `L^1` bounds, uniform equi-integrability, and monotone `L^1` convergence.
2. **Rooftop envelopes (`rooftopEnvelope`, `rooftopMin`), Siciak–Zeriahi extremal functions
   (`siciakExtremal`), and Alexander–Taylor capacity (`alexanderTaylorCap`)**: establishes their
   lattice/monotonicity/pluripolar-vanishing API and Alexander–Taylor volume domination.

## Main definitions

* `PaperLib.Geometry.Kahler.KolodziejCapacity.rooftopEnvelope`,
  `PaperLib.Geometry.Kahler.KolodziejCapacity.rooftopMin`: obstacle and rooftop envelopes `P_σ(h)`
  and `P_σ(min u v)`.
* `PaperLib.Geometry.Kahler.KolodziejCapacity.siciakExtremal`,
  `PaperLib.Geometry.Kahler.KolodziejCapacity.alexanderTaylorCap`: global Siciak–Zeriahi extremal
  function `V_{K, σ}^*` and Alexander–Taylor capacity `T_σ(K)`.

## Main results

* `PaperLib.Geometry.Kahler.KolodziejCapacity.exists_skoda_exp_integrable_of_isKahlerPSH`,
  `PaperLib.Geometry.Kahler.KolodziejCapacity.exists_lintegral_abs_le_of_isKahlerPSH`: uniform
  Skoda exponential integrability and uniform `L^1` bounds.
* `PaperLib.Geometry.Kahler.KolodziejCapacity.isLocallyKahlerPSH_rooftopEnvelope`,
  `PaperLib.Geometry.Kahler.KolodziejCapacity.siciakExtremal_eq_top_of_isPluripolar`,
  `PaperLib.Geometry.Kahler.KolodziejCapacity.alexanderTaylorCap_eq_zero_of_isPluripolar`,
  `PaperLib.Geometry.Kahler.KolodziejCapacity.alexanderTaylor_volume_le_of_isKahlerPSH`:
  plurisubharmonicity of envelopes, vanishing on pluripolar sets, and Alexander–Taylor volume
  domination.

## References

* E. Bedford and B. A. Taylor, *A new capacity for plurisubharmonic functions*, Acta Math. 149
  (1982), 1–40.
* V. Guedj and A. Zeriahi, *Intrinsic capacities on compact Kähler manifolds*, J. Geom. Anal. 15
  (2005), 607–639.
* V. Guedj and A. Zeriahi, *Degenerate Complex Monge–Ampère Equations*, EMS Tracts in Mathematics
  26, European Mathematical Society, 2017, Ch. 8–9.

## Tags

Kahler manifold, Skoda integrability, rooftop envelope, Siciak extremal function, Alexander-Taylor
capacity
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology TauCeti PaperLib.Geometry.Complex.Pluripotential
open scoped ContDiff ENNReal Manifold Topology TauCeti.ComplexManifold

namespace PaperLib.Geometry.Kahler.KolodziejCapacity

/-! ### 1. Uniform Skoda Exponential Integrability and `L^Q`/`L^1` Compactness Bounds -/

section SkodaAndL1Compactness

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [MeasurableSpace M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- Private helper: bridge between `TauCeti.BandoMabuchi.kahlerVolume hσ` integration and
`(kahlerMeasure hσ)` integration for continuous real functions on `M`. -/
private lemma integral_kahlerVolume_eq_kahlerMeasure [BorelSpace M] [CompactSpace M]
    (hσ : σ.IsKahler E) (f : C(M, ℝ)) :
    (have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    ∫ x : BandoMabuchi.KahlerSpace hσ, f x.ofWithMetric ∂BandoMabuchi.kahlerVolume hσ) =
      ∫ x, f x ∂(kahlerMeasure hσ) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  rw [kahlerMeasure_def]
  exact (integral_map WithMetric.continuous_ofWithMetric.aemeasurable
    f.continuous.aestronglyMeasurable).symm

/-- **Uniform Skoda exponential integrability for all `IsKahlerPSH` potentials**: on a compact
connected nonempty Hausdorff Kähler manifold `(M, σ)`, there exist `α > 0` and `C > 0` depending
only on `(M, σ)` such that every supremum-normalized potential `u ∈ PSH(M, σ)` satisfies
`∫⁻ x, erealExpNegMul α (u x) ∂(kahlerMeasure hσ) ≤ ENNReal.ofReal C`. -/
theorem exists_skoda_exp_integrable_of_isKahlerPSH [BorelSpace M] [CompactSpace M]
    [ConnectedSpace M] [Nonempty M] [T2Space M] (hσ : σ.IsKahler E) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧
      ∀ u : M → EReal, IsKahlerPSH hσ u → sSup (Set.range u) = 0 →
        ∫⁻ x, erealExpNegMul α (u x) ∂(kahlerMeasure hσ) ≤ ENNReal.ofReal C := by
  obtain ⟨α, C, hα, hC, hbound⟩ := BandoMabuchi.exists_tian_alpha_invariant hσ
  refine ⟨α, C, hα, hC, fun u hu hsup ↦ ?_⟩
  obtain ⟨husc, htop, _, φ, hφ_mem, hφ_mono, hφ_lim⟩ := hu
  have hle0 : ∀ x, u x ≤ 0 := fun x ↦ hsup ▸ le_sSup (Set.mem_range_self x)
  obtain ⟨x₀, -, hmax⟩ :=
    (husc.upperSemicontinuousOn Set.univ).exists_isMaxOn Set.univ_nonempty isCompact_univ
  have hx₀ : u x₀ = 0 := by
    have h1 : ∀ x, u x ≤ u x₀ := fun x ↦ isMaxOn_iff.1 hmax x (Set.mem_univ x)
    have h2 : (0 : EReal) ≤ u x₀ := by
      rw [← hsup]
      exact sSup_le (by rintro _ ⟨x, rfl⟩; exact h1 x)
    exact le_antisymm (hle0 x₀) h2
  have hanti_φ : ∀ x, Antitone fun k ↦ (φ k x : EReal) := fun x ↦
    antitone_nat_of_succ_le fun k ↦ EReal.coe_le_coe_iff.mpr (hφ_mono k x)
  have hle_φ : ∀ k x, u x ≤ (φ k x : EReal) := fun k x ↦
    le_of_tendsto (hφ_lim x) (eventually_atTop.mpr ⟨k, fun i hi ↦ hanti_φ x hi⟩)
  have hMk_nn : ∀ k, 0 ≤ sSup (Set.range (φ k)) := fun k ↦ by
    have hbdd : BddAbove (Set.range (φ k)) := by
      rw [← Set.image_univ]
      exact (isCompact_univ.image (φ k).contMDiff.continuous).bddAbove
    have h0_le : 0 ≤ φ k x₀ := by
      have h1 := hle_φ k x₀
      rw [hx₀] at h1
      exact EReal.coe_le_coe_iff.mp h1
    exact h0_le.trans (le_csSup hbdd (Set.mem_range_self x₀))
  have hk_bound : ∀ k, ∫⁻ x, erealExpNegMul α (φ k x : EReal) ∂(kahlerMeasure hσ) ≤
      ENNReal.ofReal C := fun k ↦ by
    let g_k : C(M, ℝ) :=
      ⟨fun x ↦ Real.exp (-α * (φ k x - sSup (Set.range (φ k)))),
        Real.continuous_exp.comp
          (continuous_const.mul ((φ k).contMDiff.continuous.sub continuous_const))⟩
    have h_int_eq : ∫⁻ x, ENNReal.ofReal (Real.exp (-α * (φ k x - sSup (Set.range (φ k)))))
        ∂(kahlerMeasure hσ) =
        ENNReal.ofReal (∫ x, g_k x ∂(kahlerMeasure hσ)) := by
      have hg_int : Integrable (fun x ↦ g_k x) (kahlerMeasure hσ) :=
        g_k.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      exact (ofReal_integral_eq_lintegral_ofReal hg_int
        (ae_of_all _ fun x ↦ (Real.exp_pos _).le)).symm
    have hmono_k : ∀ x, erealExpNegMul α (φ k x : EReal) ≤
        ENNReal.ofReal (Real.exp (-α * (φ k x - sSup (Set.range (φ k))))) := fun x ↦ by
      rw [erealExpNegMul_coe]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith [hMk_nn k]))
    calc ∫⁻ x, erealExpNegMul α (φ k x : EReal) ∂(kahlerMeasure hσ)
        ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (-α * (φ k x - sSup (Set.range (φ k)))))
            ∂(kahlerMeasure hσ) := lintegral_mono hmono_k
      _ = ENNReal.ofReal (∫ x, g_k x ∂(kahlerMeasure hσ)) := h_int_eq
      _ = ENNReal.ofReal (have : FiniteDimensional ℝ E := .trans ℝ ℂ E
            ∫ x : BandoMabuchi.KahlerSpace hσ,
              g_k x.ofWithMetric ∂BandoMabuchi.kahlerVolume hσ) := by
          rw [integral_kahlerVolume_eq_kahlerMeasure]
      _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (hbound (φ k) (hφ_mem k))
  have hm_k : ∀ k, Measurable (fun x ↦ erealExpNegMul α (φ k x : EReal)) := fun k ↦
    (measurable_erealExpNegMul hα.le).comp
      (continuous_coe_real_ereal.comp (φ k).contMDiff.continuous).measurable
  have hmono_exp : ∀ x, Monotone (fun k ↦ erealExpNegMul α (φ k x : EReal)) := fun x ↦
    monotone_nat_of_le_succ fun k ↦
      erealExpNegMul_antitone hα.le (EReal.coe_le_coe_iff.mpr (hφ_mono k x))
  have hlim_exp : ∀ x, Tendsto (fun k ↦ erealExpNegMul α (φ k x : EReal)) atTop
      (𝓝 (erealExpNegMul α (u x))) := fun x ↦
    tendsto_erealExpNegMul_coe hα (htop x) (hφ_lim x)
  have hl := MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone (μ := (kahlerMeasure hσ))
    (fun k ↦ (hm_k k).aemeasurable) (ae_of_all _ hmono_exp) (ae_of_all _ hlim_exp)
  exact le_of_tendsto hl (Eventually.of_forall hk_bound)

/-- **Uniform $L^Q$ integrability (`Q ≥ 1`) for all `IsKahlerPSH` potentials**: derived from
uniform Skoda exponential integrability via `t^Q ≤ 1 + (N!/α^N) e^{α t}`. -/
theorem exists_lintegral_rpow_le_of_isKahlerPSH [BorelSpace M] [CompactSpace M]
    [ConnectedSpace M] [Nonempty M] [T2Space M] (hσ : σ.IsKahler E) {Q : ℝ} (hQ : 1 ≤ Q) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : M → EReal, IsKahlerPSH hσ u → sSup (Set.range u) = 0 →
        ∫⁻ x, (u x).abs ^ Q ∂(kahlerMeasure hσ) ≤ ENNReal.ofReal C := by
  obtain ⟨α, C₀, hα, hC₀, hskoda⟩ := exists_skoda_exp_integrable_of_isKahlerPSH hσ
  let N : ℕ := Nat.ceil Q
  have hQN : Q ≤ (N : ℝ) := Nat.le_ceil Q
  have hQ0 : 0 < Q := by linarith
  let K : ℝ := (N.factorial : ℝ) / α ^ N
  have hK_pos : 0 < K := by positivity
  refine ⟨K * C₀ + ((kahlerMeasure hσ) Set.univ).toReal, by positivity, fun u hu hsup ↦ ?_⟩
  have hle0 : ∀ x, u x ≤ 0 := fun x ↦ hsup ▸ le_sSup (Set.mem_range_self x)
  have hpt : ∀ x, (u x).abs ^ Q ≤ ENNReal.ofReal K * erealExpNegMul α (u x) + 1 := by
    intro x
    induction hux : u x using EReal.rec with
    | bot =>
      simp only [EReal.abs_bot, erealExpNegMul_bot, ENNReal.top_rpow_of_pos hQ0,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hK_pos).ne', top_add, le_rfl]
    | top => exact absurd hux (hu.2.1 x).ne
    | coe r =>
      have hr0 : r ≤ 0 := EReal.coe_le_coe_iff.mp (hux ▸ hle0 x)
      have hr_nn : 0 ≤ -r := neg_nonneg.mpr hr0
      rw [EReal.abs_def, abs_of_nonpos hr0, erealExpNegMul_coe]
      have hreal : (-r) ^ Q ≤ K * Real.exp (-α * r) + 1 := by
        have hpow_le : (-r) ^ Q ≤ (-r) ^ N + 1 := by
          rcases le_or_gt (-r) 1 with hle1 | hgt1
          · exact (Real.rpow_le_one hr_nn hle1 hQ0.le).trans (by linarith [pow_nonneg hr_nn N])
          · rw [← Real.rpow_natCast (-r) N]
            exact (Real.rpow_le_rpow_of_exponent_le hgt1.le hQN).trans (by linarith)
        have hexp_le := Real.pow_div_factorial_le_exp (α * (-r)) (mul_nonneg hα.le hr_nn) N
        have hN_le : (-r) ^ N ≤ K * Real.exp (-α * r) := by
          have h1 : α ^ N * (-r) ^ N / (N.factorial : ℝ) ≤ Real.exp (-α * r) := by
            rw [mul_pow, show α * (-r) = -α * r by ring] at hexp_le
            exact hexp_le
          have hfac : (0 : ℝ) < N.factorial := Nat.cast_pos.mpr N.factorial_pos
          have hαN : (0 : ℝ) < α ^ N := pow_pos hα N
          dsimp only [K]
          rw [div_mul_eq_mul_div, le_div_iff₀ hαN]
          rw [div_le_iff₀ hfac] at h1
          linarith
        linarith
      calc ENNReal.ofReal (-r) ^ Q
          = ENNReal.ofReal ((-r) ^ Q) := ENNReal.ofReal_rpow_of_nonneg hr_nn hQ0.le
        _ ≤ ENNReal.ofReal (K * Real.exp (-α * r) + 1) := ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal K * ENNReal.ofReal (Real.exp (-α * r)) + 1 := by
            rw [ENNReal.ofReal_add (mul_nonneg hK_pos.le (Real.exp_pos _).le) zero_le_one,
              ENNReal.ofReal_mul hK_pos.le, ENNReal.ofReal_one]
  have hm_exp : Measurable (fun x ↦ erealExpNegMul α (u x)) :=
    (measurable_erealExpNegMul hα.le).comp hu.1.measurable
  calc ∫⁻ x, (u x).abs ^ Q ∂(kahlerMeasure hσ)
      ≤ ∫⁻ x, (ENNReal.ofReal K * erealExpNegMul α (u x) + 1) ∂(kahlerMeasure hσ) :=
        lintegral_mono hpt
    _ = (∫⁻ x, ENNReal.ofReal K * erealExpNegMul α (u x) ∂(kahlerMeasure hσ)) +
          (kahlerMeasure hσ) Set.univ := by
        rw [lintegral_add_right _ measurable_const, lintegral_one]
    _ = ENNReal.ofReal K * (∫⁻ x, erealExpNegMul α (u x) ∂(kahlerMeasure hσ)) +
          (kahlerMeasure hσ) Set.univ := by
        rw [lintegral_const_mul _ hm_exp]
    _ ≤ ENNReal.ofReal K * ENNReal.ofReal C₀ + (kahlerMeasure hσ) Set.univ :=
        add_le_add (mul_le_mul_of_nonneg_left (hskoda u hu hsup) zero_le) le_rfl
    _ = ENNReal.ofReal (K * C₀ + ((kahlerMeasure hσ) Set.univ).toReal) := by
        conv_lhs =>
          rw [← ENNReal.ofReal_mul hK_pos.le,
            ← ENNReal.ofReal_toReal ((kahlerMeasure_univ_ne_top hσ)),
            ← ENNReal.ofReal_add (mul_nonneg hK_pos.le hC₀.le) ENNReal.toReal_nonneg]

/-- **Uniform $L^1$ boundedness for supremum-normalized `IsKahlerPSH` potentials**. -/
theorem exists_lintegral_abs_le_of_isKahlerPSH [BorelSpace M] [CompactSpace M]
    [ConnectedSpace M] [Nonempty M] [T2Space M] (hσ : σ.IsKahler E) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : M → EReal, IsKahlerPSH hσ u → sSup (Set.range u) = 0 →
        ∫⁻ x, (u x).abs ∂(kahlerMeasure hσ) ≤ ENNReal.ofReal C := by
  simpa only [ENNReal.rpow_one] using exists_lintegral_rpow_le_of_isKahlerPSH hσ (Q := 1) le_rfl

/-- **Uniform $L^1$ equi-integrability for supremum-normalized `IsKahlerPSH` potentials**:
`∫⁻ x in S, (u x).abs ∂(kahlerMeasure hσ) ≤ ENNReal.ofReal C * ((kahlerMeasure hσ) S) ^ (1 / 2)`. -/
theorem exists_setLIntegral_abs_le_of_isKahlerPSH [BorelSpace M] [CompactSpace M]
    [ConnectedSpace M] [Nonempty M] [T2Space M] (hσ : σ.IsKahler E) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : M → EReal, IsKahlerPSH hσ u → sSup (Set.range u) = 0 →
        ∀ {S : Set M}, MeasurableSet S →
          ∫⁻ x in S, (u x).abs ∂(kahlerMeasure hσ) ≤
            ENNReal.ofReal C * ((kahlerMeasure hσ) S) ^ ((1 : ℝ) / 2) := by
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := exists_lintegral_rpow_le_of_isKahlerPSH hσ (Q := 2) (by norm_num)
  refine ⟨Real.sqrt C₂, Real.sqrt_nonneg C₂, fun u hu hsup S hS ↦ ?_⟩
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hset : ∫⁻ x in S, (u x).abs ∂(kahlerMeasure hσ) =
      ∫⁻ x, (u x).abs * S.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂(kahlerMeasure hσ) := by
    rw [← lintegral_indicator hS]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ S <;> simp [hx]
  have hholder :
      ∫⁻ x, (u x).abs * S.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂(kahlerMeasure hσ) ≤
        (∫⁻ x, (u x).abs ^ (2 : ℝ) ∂(kahlerMeasure hσ)) ^ (1 / (2 : ℝ)) *
          (∫⁻ x, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ^ (2 : ℝ) ∂(kahlerMeasure hσ)) ^
            (1 / (2 : ℝ)) :=
    ENNReal.lintegral_mul_le_Lp_mul_Lq (kahlerMeasure hσ) hpq
      (EReal.measurable_abs.comp hu.1.measurable : Measurable fun x ↦ (u x).abs).aemeasurable
      ((measurable_const (a := (1 : ℝ≥0∞))).indicator hS).aemeasurable
  have hfirst : (∫⁻ x, (u x).abs ^ (2 : ℝ) ∂(kahlerMeasure hσ)) ^ (1 / (2 : ℝ)) ≤
      ENNReal.ofReal (Real.sqrt C₂) := by
    have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
    calc (∫⁻ x, (u x).abs ^ (2 : ℝ) ∂(kahlerMeasure hσ)) ^ (1 / (2 : ℝ))
        ≤ (ENNReal.ofReal C₂) ^ (1 / (2 : ℝ)) :=
          ENNReal.rpow_le_rpow (hC₂ u hu hsup) hhalf
      _ = ENNReal.ofReal (C₂ ^ (1 / (2 : ℝ))) :=
          ENNReal.ofReal_rpow_of_nonneg hC₂_nn hhalf
      _ = ENNReal.ofReal (Real.sqrt C₂) := by rw [Real.sqrt_eq_rpow]
  have hsecond : (∫⁻ x, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ^ (2 : ℝ) ∂(kahlerMeasure hσ)) ^
      (1 / (2 : ℝ)) = ((kahlerMeasure hσ) S) ^ ((1 : ℝ) / 2) := by
    congr 1
    have hind : ∀ x, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ^ (2 : ℝ) =
        S.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := fun x ↦ by
      by_cases hx : x ∈ S
      · simp [hx]
      · simp [hx]
    simp_rw [hind]
    exact lintegral_indicator_one hS
  rw [hset]
  rw [hsecond] at hholder
  exact hholder.trans (mul_le_mul_of_nonneg_right hfirst zero_le)

/-- **Monotone $L^1$ convergence for decreasing sequences in `IsKahlerPSH`**: if `u k ↓ u`
pointwise with `IsKahlerPSH hσ (u 0)` and `IsKahlerPSH hσ u`, then
`∫⁻ x, (u k x - u x).toENNReal ∂(kahlerMeasure hσ) → 0`. -/
theorem tendsto_lintegral_sub_of_antitone [BorelSpace M] [CompactSpace M]
    {hσ : σ.IsKahler E} {u : ℕ → M → EReal} {u₀ : M → EReal}
    (hu : ∀ k, IsKahlerPSH hσ (u k)) (hu₀ : IsKahlerPSH hσ u₀)
    (hanti : ∀ k x, u (k + 1) x ≤ u k x)
    (hlim : ∀ x, Tendsto (fun k ↦ u k x) atTop (𝓝 (u₀ x))) :
    Tendsto (fun k ↦ ∫⁻ x, (u k x - u₀ x).toENNReal ∂(kahlerMeasure hσ)) atTop (𝓝 0) := by
  have hmeas_toENNReal : Measurable EReal.toENNReal :=
    Monotone.measurable fun _ _ h ↦ EReal.toENNReal_le_toENNReal h
  have hm : ∀ k, AEMeasurable (fun x ↦ (u k x - u₀ x).toENNReal) (kahlerMeasure hσ) := fun k ↦
    (hmeas_toENNReal.comp ((hu k).1.measurable.sub hu₀.1.measurable)).aemeasurable
  have hanti_sub : ∀ x, Antitone fun k ↦ (u k x - u₀ x).toENNReal := fun x k₁ k₂ hk ↦ by
    have hant : Antitone fun k ↦ u k x := antitone_nat_of_succ_le fun k ↦ hanti k x
    exact EReal.toENNReal_le_toENNReal (EReal.sub_le_sub (hant hk) le_rfl)
  have hne_top : ∫⁻ x, (u 0 x - u₀ x).toENNReal ∂(kahlerMeasure hσ) ≠ ⊤ := by
    have hpt : ∀ x, (u 0 x - u₀ x).toENNReal ≤ (u 0 x).abs + (u₀ x).abs := fun x ↦ by
      induction ha : u 0 x using EReal.rec with
      | bot => simp
      | top => exact absurd ha ((hu 0).2.1 x).ne
      | coe r =>
        induction hb : u₀ x using EReal.rec with
        | bot => simp
        | top => exact absurd hb (hu₀.2.1 x).ne
        | coe s =>
          rw [← EReal.coe_sub]
          change ENNReal.ofReal (r - s) ≤ (r : EReal).abs + (s : EReal).abs
          rw [EReal.abs_def, EReal.abs_def, ← ENNReal.ofReal_add (abs_nonneg r) (abs_nonneg s)]
          exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self r, neg_le_abs s])
    have hint : ∫⁻ x, ((u 0 x).abs + (u₀ x).abs) ∂(kahlerMeasure hσ) < ⊤ := by
      have h_add : ∫⁻ x, ((u 0 x).abs + (u₀ x).abs) ∂(kahlerMeasure hσ) =
          (∫⁻ x, (u 0 x).abs ∂(kahlerMeasure hσ)) + ∫⁻ x, (u₀ x).abs ∂(kahlerMeasure hσ) :=
        lintegral_add_left (EReal.measurable_abs.comp (hu 0).1.measurable) _
      rw [h_add]
      exact ENNReal.add_lt_top.mpr ⟨(hu 0).2.2.1, hu₀.2.2.1⟩
    exact ((lintegral_mono hpt).trans_lt hint).ne
  have hae_lim : ∀ᵐ x ∂(kahlerMeasure hσ),
      Tendsto (fun k ↦ (u k x - u₀ x).toENNReal) atTop (𝓝 0) := by
    have hnull : (kahlerMeasure hσ) (EReal.polarLocus u₀) = 0 :=
      hu₀.kahlerMeasure_polarLocus_eq_zero
    filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
    have hne_bot : u₀ x ≠ ⊥ := fun hbot ↦ hx (EReal.mem_polarLocus_iff.mpr hbot)
    have hne_top₀ : u₀ x ≠ ⊤ := (hu₀.2.1 x).ne
    lift u₀ x to ℝ using ⟨hne_top₀, hne_bot⟩ with r₀ hr₀
    have hreal_ev : ∀ᶠ k in atTop,
        ((r₀ - 1 : ℝ) : EReal) < u k x ∧ u k x < ((r₀ + 1 : ℝ) : EReal) :=
      ((hlim x).eventually (Ioi_mem_nhds (by rw [← hr₀, EReal.coe_lt_coe_iff]; linarith))).and
        ((hlim x).eventually (Iio_mem_nhds (by rw [← hr₀, EReal.coe_lt_coe_iff]; linarith)))
    have hreal_lim : Tendsto (fun k ↦ (u k x).toReal) atTop (𝓝 r₀) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      have hwin := ((hlim x).eventually (Ioo_mem_nhds (a := ((r₀ - η : ℝ) : EReal))
        (b := ((r₀ + η : ℝ) : EReal))
        (by rw [← hr₀, EReal.coe_lt_coe_iff]; linarith)
        (by rw [← hr₀, EReal.coe_lt_coe_iff]; linarith))).and hreal_ev
      obtain ⟨N, hN⟩ := eventually_atTop.mp hwin
      refine ⟨N, fun k hk ↦ ?_⟩
      obtain ⟨⟨h1, h2⟩, ⟨hlo, hhi⟩⟩ := hN k hk
      have hk_bot : u k x ≠ ⊥ := (EReal.bot_lt_coe (r₀ - 1) |>.trans hlo).ne'
      have hk_top : u k x ≠ ⊤ := (hhi.trans (EReal.coe_lt_top (r₀ + 1))).ne
      rw [← EReal.coe_toReal hk_top hk_bot, EReal.coe_lt_coe_iff] at h1 h2
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    have hcongr : (fun k ↦ (u k x - (r₀ : EReal)).toENNReal) =ᶠ[atTop]
        fun k ↦ ENNReal.ofReal ((u k x).toReal - r₀) := by
      filter_upwards [hreal_ev] with k ⟨hlo, hhi⟩
      have hk_bot : u k x ≠ ⊥ := (EReal.bot_lt_coe (r₀ - 1) |>.trans hlo).ne'
      have hk_top : u k x ≠ ⊤ := (hhi.trans (EReal.coe_lt_top (r₀ + 1))).ne
      rw [← EReal.coe_toReal hk_top hk_bot, ← EReal.coe_sub]
      rfl
    have h0 : Tendsto (fun k ↦ ENNReal.ofReal ((u k x).toReal - r₀)) atTop (𝓝 0) := by
      have hsub : Tendsto (fun k ↦ (u k x).toReal - r₀) atTop (𝓝 0) := by
        simpa [sub_self] using hreal_lim.sub (tendsto_const_nhds (x := r₀))
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hsub
    exact Tendsto.congr' hcongr.symm h0
  simpa using MeasureTheory.lintegral_tendsto_of_tendsto_of_antitone hm
    (ae_of_all _ hanti_sub) hne_top hae_lim

end SkodaAndL1Compactness

/-! ### 2. Rooftop Envelopes, Siciak–Zeriahi Extremal Function, and Alexander–Taylor Capacity -/

section RooftopAndSiciak

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [MeasurableSpace M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- The **obstacle / rooftop envelope** `P_σ(h) = (sup {u ∈ PSH(M, σ) : u ≤ h})^*` of a
function `h : M → EReal`. -/
@[expose]
def rooftopEnvelope [LindelofSpace M] (hσ : σ.IsKahler E) (h : M → EReal) : M → EReal :=
  uscRegularization (fun x ↦ ⨆ (u : M → EReal) (_ : IsLocallyKahlerPSH hσ u) (_ : u ≤ h), u x)

/-- The **Darvas rooftop** `P_σ(u, v) = P_σ(min u v)` of two functions `u, v : M → EReal`. -/
@[expose]
def rooftopMin [LindelofSpace M] (hσ : σ.IsKahler E) (u v : M → EReal) : M → EReal :=
  rooftopEnvelope hσ (fun x ↦ min (u x) (v x))

/-- The rooftop envelope `rooftopEnvelope hσ h` is always upper semicontinuous. -/
theorem rooftopEnvelope_upperSemicontinuous [LindelofSpace M] (hσ : σ.IsKahler E) (h : M → EReal) :
    UpperSemicontinuous (rooftopEnvelope hσ h) :=
  upperSemicontinuous_uscRegularization _

/-- Every `u ∈ IsLocallyKahlerPSH` lying below `h` lies below `rooftopEnvelope hσ h`. -/
theorem le_rooftopEnvelope [LindelofSpace M] (hσ : σ.IsKahler E) {h u : M → EReal}
    (hu : IsLocallyKahlerPSH hσ u) (huh : u ≤ h) :
    u ≤ rooftopEnvelope hσ h := fun x ↦ by
  dsimp only [rooftopEnvelope]
  refine le_trans ?_ (le_uscRegularization _ x)
  exact (le_iSup (f := fun _ : u ≤ h ↦ u x) huh).trans
    (le_iSup₂ (f := fun v _ ↦ ⨆ (_ : v ≤ h), v x) u hu)

/-- Monotonicity of `rooftopEnvelope` in the obstacle `h`. -/
@[gcongr]
theorem rooftopEnvelope_mono [LindelofSpace M] (hσ : σ.IsKahler E) {h₁ h₂ : M → EReal}
    (hle : h₁ ≤ h₂) :
    rooftopEnvelope hσ h₁ ≤ rooftopEnvelope hσ h₂ :=
  uscRegularization_mono fun _ ↦
    iSup₂_mono fun _ _ ↦ iSup_mono' fun h1 ↦ ⟨h1.trans hle, le_rfl⟩

/-- If `h` is upper semicontinuous, then `rooftopEnvelope hσ h ≤ h`. -/
theorem rooftopEnvelope_le_of_upperSemicontinuous [LindelofSpace M] (hσ : σ.IsKahler E)
    {h : M → EReal} (hh : UpperSemicontinuous h) :
    rooftopEnvelope hσ h ≤ h := fun x ↦
  uscRegularization_le_of_upperSemicontinuous hh
    (fun y ↦ iSup₂_le fun _ _ ↦ iSup_le fun huh ↦ huh y) x

/-- `rooftopEnvelope hσ h` is always at most `uscRegularization h`. -/
theorem rooftopEnvelope_le_uscRegularization [LindelofSpace M] (hσ : σ.IsKahler E)
    (h : M → EReal) :
    rooftopEnvelope hσ h ≤ uscRegularization h :=
  uscRegularization_mono fun y ↦ iSup₂_le fun _ _ ↦ iSup_le fun huh ↦ huh y

/-- For any bounded-below and bounded-above obstacle `h`, `rooftopEnvelope hσ h` belongs to
`IsLocallyKahlerPSH`. -/
theorem isLocallyKahlerPSH_rooftopEnvelope [BorelSpace M] [CompactSpace M] (hσ : σ.IsKahler E)
    {h : M → EReal} {m M₀ : ℝ} (hm : ∀ x, (m : EReal) ≤ h x) (hM₀ : ∀ x, h x ≤ (M₀ : EReal)) :
    IsLocallyKahlerPSH hσ (rooftopEnvelope hσ h) := by
  let ℱ : Set (M → EReal) := {u | IsLocallyKahlerPSH hσ u ∧ u ≤ h}
  have hℱ_ne : ℱ.Nonempty := ⟨fun _ ↦ (m : EReal), isLocallyKahlerPSH_const hσ m, hm⟩
  have heq : (fun x ↦ ⨆ (u : M → EReal) (_ : IsLocallyKahlerPSH hσ u) (_ : u ≤ h), u x) =
      fun x ↦ ⨆ u ∈ ℱ, u x := by
    ext x
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun u hu ↦ iSup_le fun huh ↦ ?_
      have hmem : u ∈ ℱ := ⟨hu, huh⟩
      exact le_iSup₂ (f := fun v (_ : v ∈ ℱ) ↦ v x) u hmem
    · refine iSup₂_le fun u hu ↦ ?_
      exact (le_iSup (f := fun _ : u ≤ h ↦ u x) hu.2).trans
        (le_iSup₂ (f := fun u _ ↦ ⨆ (_ : u ≤ h), u x) u hu.1)
  change IsLocallyKahlerPSH hσ (uscRegularization _)
  rw [heq]
  exact isLocallyKahlerPSH_uscRegularization_iSup hℱ_ne (fun _ hu ↦ hu.1)
    (fun _ hu x ↦ (hu.2 x).trans (hM₀ x))

/-- Every `u ∈ IsLocallyKahlerPSH` equals its own rooftop envelope `rooftopEnvelope hσ u`. -/
@[simp, grind =]
theorem rooftopEnvelope_eq_self [LindelofSpace M] {hσ : σ.IsKahler E} {u : M → EReal}
    (hu : IsLocallyKahlerPSH hσ u) :
    rooftopEnvelope hσ u = u :=
  le_antisymm (rooftopEnvelope_le_of_upperSemicontinuous hσ hu.1)
    (le_rooftopEnvelope hσ hu le_rfl)

/-- Adding a real constant commutes with `rooftopEnvelope`. -/
theorem rooftopEnvelope_add_const [BorelSpace M] [CompactSpace M] (hσ : σ.IsKahler E)
    (h : M → EReal) (c : ℝ) :
    rooftopEnvelope hσ (fun x ↦ h x + (c : EReal)) =
      fun x ↦ rooftopEnvelope hσ h x + (c : EReal) := by
  ext x
  dsimp only [rooftopEnvelope]
  rw [← uscRegularization_add_const _ c x]
  congr 1
  ext y
  have hcancel₁ : ∀ z : EReal, z + ((-c : ℝ) : EReal) + (c : EReal) = z := fun z ↦ by
    induction z using EReal.rec with
    | bot => simp
    | top => simp
    | coe r => rw [← EReal.coe_add, ← EReal.coe_add]; norm_cast; ring
  have hcancel₂ : ∀ z : EReal, z + (c : EReal) + ((-c : ℝ) : EReal) = z := fun z ↦ by
    induction z using EReal.rec with
    | bot => simp
    | top => simp
    | coe r => rw [← EReal.coe_add, ← EReal.coe_add]; norm_cast; ring
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun u hu ↦ iSup_le fun huh ↦ ?_
    let v : M → EReal := fun z ↦ u z + ((-c : ℝ) : EReal)
    have hv : IsLocallyKahlerPSH hσ v := hu.add_const (-c)
    have hvh : v ≤ h := fun z ↦ by
      have h1 : u z ≤ h z + (c : EReal) := huh z
      dsimp only [v]
      induction huz : u z using EReal.rec with
      | bot => simp
      | top => exact absurd huz (hu.2.1 z).ne
      | coe r =>
        induction hhz : h z using EReal.rec with
        | bot =>
          rw [hhz, EReal.bot_add] at h1
          exact absurd (huz ▸ h1) (not_le_of_gt (EReal.bot_lt_coe r))
        | top => simp
        | coe s =>
          rw [huz, hhz, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
          rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
    have hle := (le_iSup₂ (f := fun u _ ↦ ⨆ (_ : u ≤ h), u y) v hv |>.trans'
      (le_iSup (f := fun _ : v ≤ h ↦ v y) hvh))
    have h2 := add_le_add hle (le_refl (c : EReal))
    dsimp only [v] at h2
    rwa [hcancel₁ (u y)] at h2
  · have hstep : (⨆ (u : M → EReal) (_ : IsLocallyKahlerPSH hσ u) (_ : u ≤ h), u y) ≤
        (⨆ (w : M → EReal) (_ : IsLocallyKahlerPSH hσ w)
          (_ : w ≤ fun z ↦ h z + (c : EReal)), w y) + ((-c : ℝ) : EReal) := by
      refine iSup₂_le fun u hu ↦ iSup_le fun huh ↦ ?_
      have huc : IsLocallyKahlerPSH hσ (fun z ↦ u z + (c : EReal)) := hu.add_const c
      have hle : (fun z ↦ u z + (c : EReal)) ≤ fun z ↦ h z + (c : EReal) := fun z ↦
        add_le_add (huh z) le_rfl
      have hle2 : u y + (c : EReal) ≤
          ⨆ (w : M → EReal) (_ : IsLocallyKahlerPSH hσ w)
            (_ : w ≤ fun z ↦ h z + (c : EReal)), w y :=
        (le_iSup (f := fun _ : (fun z ↦ u z + (c : EReal)) ≤ fun z ↦ h z + (c : EReal) ↦
          u y + (c : EReal)) hle).trans
          (le_iSup₂ (f := fun w _ ↦ ⨆ (_ : w ≤ fun z ↦ h z + (c : EReal)), w y)
            (fun z ↦ u z + (c : EReal)) huc)
      have hle3 := add_le_add hle2 (le_refl ((-c : ℝ) : EReal))
      rwa [hcancel₂ (u y)] at hle3
    have h4 := add_le_add hstep (le_refl (c : EReal))
    rwa [hcancel₁] at h4

/-- Commutativity of the Darvas rooftop `rooftopMin`. -/
theorem rooftopMin_comm [LindelofSpace M] (hσ : σ.IsKahler E) (u v : M → EReal) :
    rooftopMin hσ u v = rooftopMin hσ v u := by
  simp only [rooftopMin, min_comm]

/-- `rooftopMin hσ u v` is bounded above by `u` when `u` is upper semicontinuous. -/
theorem rooftopMin_le_left [LindelofSpace M] (hσ : σ.IsKahler E) {u v : M → EReal}
    (hu : UpperSemicontinuous u) :
    rooftopMin hσ u v ≤ u :=
  (rooftopEnvelope_le_of_upperSemicontinuous hσ hu).trans'
    (rooftopEnvelope_mono hσ fun _ ↦ min_le_left _ _)

/-- `rooftopMin hσ u v` is bounded above by `v` when `v` is upper semicontinuous. -/
theorem rooftopMin_le_right [LindelofSpace M] (hσ : σ.IsKahler E) {u v : M → EReal}
    (hv : UpperSemicontinuous v) :
    rooftopMin hσ u v ≤ v :=
  (rooftopEnvelope_le_of_upperSemicontinuous hσ hv).trans'
    (rooftopEnvelope_mono hσ fun _ ↦ min_le_right _ _)

/-- The **global Siciak–Zeriahi extremal function** `V_{K, σ}^*(x)` of a subset `K ⊆ M`, defined
as `(sup {u ∈ PSH(M, σ) : u ≤ 0 on K})^*`. -/
@[expose]
def siciakExtremal [LindelofSpace M] (hσ : σ.IsKahler E) (K : Set M) : M → EReal :=
  uscRegularization (fun x ↦ ⨆ (u : M →
    EReal) (_ : IsLocallyKahlerPSH hσ u) (_ : ∀ z ∈ K, u z ≤ 0), u x)

/-- Every `σ`-PSH function `u` with `u ≤ 0` on `K` lies below `siciakExtremal hσ K`. -/
theorem le_siciakExtremal [LindelofSpace M] (hσ : σ.IsKahler E) {K : Set M} {u : M → EReal}
    (hu : IsLocallyKahlerPSH hσ u) (huK : ∀ z ∈ K, u z ≤ 0) :
    u ≤ siciakExtremal hσ K := fun x ↦
  le_trans
    ((le_iSup (f := fun _ : ∀ z ∈ K, u z ≤ 0 ↦ u x) huK).trans
      (le_iSup₂ (f := fun v _ ↦ ⨆ (_ : ∀ z ∈ K, v z ≤ 0), v x) u hu))
    (le_uscRegularization _ x)

/-- Nonnegativity of `siciakExtremal hσ K` on compact Kähler manifolds. -/
theorem zero_le_siciakExtremal [BorelSpace M] [CompactSpace M] (hσ : σ.IsKahler E) (K : Set M) :
    0 ≤ siciakExtremal hσ K :=
  le_siciakExtremal hσ (isLocallyKahlerPSH_zero hσ) fun _ _ ↦ le_rfl

/-- Antitonicity of `siciakExtremal` in `K`: `K₁ ⊆ K₂ → V_{K₂, σ}^* ≤ V_{K₁, σ}^*`. -/
@[gcongr]
theorem siciakExtremal_antitone [LindelofSpace M] (hσ : σ.IsKahler E) {K₁ K₂ : Set M}
    (h : K₁ ⊆ K₂) :
    siciakExtremal hσ K₂ ≤ siciakExtremal hσ K₁ :=
  uscRegularization_mono fun _ ↦
    iSup₂_mono fun _ _ ↦ iSup_mono' fun h2 ↦ ⟨fun z hz ↦ h2 z (h hz), le_rfl⟩

/-- `V_{M, σ}^* = 0`. -/
@[simp, grind =]
theorem siciakExtremal_univ [BorelSpace M] [CompactSpace M] (hσ : σ.IsKahler E) :
    siciakExtremal hσ Set.univ = 0 := by
  refine le_antisymm ?_ (zero_le_siciakExtremal hσ Set.univ)
  intro x
  exact uscRegularization_le_const (fun y ↦
    iSup₂_le fun u _ ↦ iSup_le fun hu ↦ hu y (Set.mem_univ y)) x

/-- `V_{∅, σ}^* = ⊤`. -/
@[simp, grind =]
theorem siciakExtremal_empty [BorelSpace M] [CompactSpace M] (hσ : σ.IsKahler E) :
    siciakExtremal hσ ∅ = ⊤ := by
  funext x
  have hconst : ∀ c : ℝ, (c : EReal) ≤ siciakExtremal hσ ∅ x := fun c ↦
    le_siciakExtremal hσ (isLocallyKahlerPSH_const hσ c)
      (fun _ hz ↦ absurd hz (Set.notMem_empty _)) x
  induction hx : siciakExtremal hσ ∅ x using EReal.rec with
  | bot => exact absurd (hconst 0) (by rw [hx]; exact not_le_of_gt (EReal.bot_lt_coe 0))
  | top => rfl
  | coe r =>
    have hlt := hconst (r + 1)
    rw [hx, EReal.coe_le_coe_iff] at hlt
    linarith

/-- If `K` is `σ`-pluripolar (`∃ v ∈ PSH(M, σ), K ⊆ {v = ⊥}`) and `v x > ⊥`, then
`siciakExtremal hσ K x = ⊤`. -/
theorem siciakExtremal_eq_top_of_isPluripolar [BorelSpace M] [CompactSpace M] {hσ : σ.IsKahler E}
    {K : Set M} {x : M}
    (hx : ∃ v : M → EReal, IsKahlerPSH hσ v ∧ K ⊆ EReal.polarLocus v ∧ v x ≠ ⊥) :
    siciakExtremal hσ K x = ⊤ := by
  obtain ⟨v, hv, hKv, hvx⟩ := hx
  have hconst : ∀ c : ℝ, (c : EReal) ≤ siciakExtremal hσ K x := fun c ↦ by
    have hv_ne_top : v x ≠ ⊤ := (hv.2.1 x).ne
    lift v x to ℝ using ⟨hv_ne_top, hvx⟩ with r₀ hr₀
    let shift : ℝ := c - r₀
    have hle : (fun y ↦ v y + (shift : EReal)) ≤ siciakExtremal hσ K :=
      le_siciakExtremal hσ (IsKahlerPSH.isLocallyKahlerPSH (hv.add_const shift)) fun z hz ↦ by
        have hbot : v z = ⊥ := hKv hz
        simp [hbot]
    have hpt := hle x
    dsimp only at hpt
    rwa [← hr₀, ← EReal.coe_add, show r₀ + shift = c by dsimp only [shift]; ring] at hpt
  induction hx' : siciakExtremal hσ K x using EReal.rec with
  | bot => exact absurd (hconst 0) (by rw [hx']; exact not_le_of_gt (EReal.bot_lt_coe 0))
  | top => rfl
  | coe r =>
    have hlt := hconst (r + 1)
    rw [hx', EReal.coe_le_coe_iff] at hlt
    linarith

/-- The **global Alexander–Taylor capacity** `T_σ(K) = exp(- sup_M V_{K, σ}^*)` (taking value `0`
when `siciakExtremal hσ K` is unbounded above). -/
@[expose]
def alexanderTaylorCap [LindelofSpace M] (hσ : σ.IsKahler E) (K : Set M) : ℝ :=
  if sSup (Set.range (siciakExtremal hσ K)) = ⊤ then 0
  else Real.exp (-(sSup (Set.range (siciakExtremal hσ K))).toReal)

/-- Nonnegativity of `alexanderTaylorCap`. -/
theorem alexanderTaylorCap_nonneg [LindelofSpace M] (hσ : σ.IsKahler E) (K : Set M) :
    0 ≤ alexanderTaylorCap hσ K := by
  dsimp only [alexanderTaylorCap]
  split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

/-- Upper bound `alexanderTaylorCap hσ K ≤ 1` on compact nonempty Kähler manifolds. -/
theorem alexanderTaylorCap_le_one [BorelSpace M] [CompactSpace M] [Nonempty M]
    (hσ : σ.IsKahler E) (K : Set M) :
    alexanderTaylorCap hσ K ≤ 1 := by
  dsimp only [alexanderTaylorCap]
  split_ifs with htop
  · exact zero_le_one
  · rw [Real.exp_le_one_iff, neg_nonpos]
    have h0 : (0 : EReal) ≤ sSup (Set.range (siciakExtremal hσ K)) :=
      le_sSup_of_le (Set.mem_range_self (Classical.arbitrary M))
        (zero_le_siciakExtremal hσ K _)
    induction hs : sSup (Set.range (siciakExtremal hσ K)) using EReal.rec with
    | bot => rw [hs] at h0; exact absurd h0 (not_le_of_gt (EReal.bot_lt_coe 0))
    | top => exact absurd hs htop
    | coe r =>
      have h0' : ((0 : ℝ) : EReal) ≤ (r : EReal) := hs ▸ h0
      simpa using EReal.coe_le_coe_iff.mp h0'

@[simp, grind =]
theorem alexanderTaylorCap_univ [BorelSpace M] [CompactSpace M] [Nonempty M]
    (hσ : σ.IsKahler E) :
    alexanderTaylorCap hσ Set.univ = 1 := by
  have hsup : sSup (Set.range (siciakExtremal hσ Set.univ)) = 0 := by
    rw [siciakExtremal_univ]
    simp
  dsimp only [alexanderTaylorCap]
  rw [hsup]
  simp

@[simp, grind =]
theorem alexanderTaylorCap_empty [BorelSpace M] [CompactSpace M] [Nonempty M]
    (hσ : σ.IsKahler E) :
    alexanderTaylorCap hσ ∅ = 0 := by
  have hsup : sSup (Set.range (siciakExtremal hσ ∅)) = ⊤ := by
    rw [siciakExtremal_empty]
    change sSup (Set.range (fun _ : M ↦ (⊤ : EReal))) = ⊤
    rw [Set.range_const, csSup_singleton]
  dsimp only [alexanderTaylorCap]
  rw [hsup]
  simp

/-- Monotonicity of `alexanderTaylorCap`: `K₁ ⊆ K₂ → T_σ(K₁) ≤ T_σ(K₂)`. -/
@[gcongr]
theorem alexanderTaylorCap_mono [BorelSpace M] [CompactSpace M] [Nonempty M]
    (hσ : σ.IsKahler E) {K₁ K₂ : Set M} (h : K₁ ⊆ K₂) :
    alexanderTaylorCap hσ K₁ ≤ alexanderTaylorCap hσ K₂ := by
  dsimp only [alexanderTaylorCap]
  have hsup : sSup (Set.range (siciakExtremal hσ K₂)) ≤
      sSup (Set.range (siciakExtremal hσ K₁)) :=
    sSup_le fun _ ⟨x, hx⟩ ↦
      hx ▸ le_sSup_of_le (Set.mem_range_self x) (siciakExtremal_antitone hσ h x)
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact (Real.exp_pos _).le
  · rw [h2, top_le_iff] at hsup; exact absurd hsup h1
  · rw [Real.exp_le_exp, neg_le_neg_iff]
    have h0_2 : (0 : EReal) ≤ sSup (Set.range (siciakExtremal hσ K₂)) :=
      le_sSup_of_le (Set.mem_range_self (Classical.arbitrary M)) (zero_le_siciakExtremal hσ K₂ _)
    exact EReal.toReal_le_toReal hsup (EReal.bot_lt_coe 0 |>.trans_le h0_2).ne' h1

/-- Vanishing of `alexanderTaylorCap` on `σ`-pluripolar sets when `M` has a non-polar point. -/
theorem alexanderTaylorCap_eq_zero_of_isPluripolar [BorelSpace M] [CompactSpace M]
    [Nonempty M] (hσ : σ.IsKahler E) {K : Set M} (hK : IsPluripolar hσ K) :
    alexanderTaylorCap hσ K = 0 := by
  obtain ⟨v, hv, hKv⟩ := hK
  have hx : ∃ x : M, v x ≠ ⊥ := by
    by_contra hbot; push Not at hbot
    have huniv : EReal.polarLocus v = Set.univ := Set.eq_univ_of_forall hbot
    have h0 := hv.kahlerMeasure_polarLocus_eq_zero
    rw [huniv] at h0
    exact (kahlerMeasure_univ_pos hσ).ne' h0
  obtain ⟨x, hx_bot⟩ := hx
  have htop : siciakExtremal hσ K x = ⊤ :=
    siciakExtremal_eq_top_of_isPluripolar ⟨v, hv, hKv, hx_bot⟩
  have hsup : sSup (Set.range (siciakExtremal hσ K)) = ⊤ :=
    top_le_iff.mp (htop ▸ le_sSup (Set.mem_range_self x))
  simp [alexanderTaylorCap, hsup]

/-- **Alexander–Taylor exponential volume domination**: whenever `siciakExtremal hσ K` admits
global smooth decreasing approximation (`IsKahlerPSH hσ (siciakExtremal hσ K)`), and `K` is
non-pluripolar (`sSup V_{K, σ}^* < ⊤`), `(kahlerMeasure hσ) K ≤ ENNReal.ofReal (C * T_σ(K)^α)`. -/
theorem alexanderTaylor_volume_le_of_isKahlerPSH [BorelSpace M] [CompactSpace M]
    [ConnectedSpace M] [Nonempty M] [T2Space M] (hσ : σ.IsKahler E) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧
      ∀ K : Set M, MeasurableSet K →
        IsKahlerPSH hσ (siciakExtremal hσ K) →
        (∀ x ∈ K, siciakExtremal hσ K x ≤ 0) →
        (kahlerMeasure hσ) K ≤ ENNReal.ofReal (C * alexanderTaylorCap hσ K ^ α) := by
  obtain ⟨α, C, hα, hC, hskoda⟩ := exists_skoda_exp_integrable_of_isKahlerPSH hσ
  refine ⟨α, C, hα, hC, fun K hKm hV hVK ↦ ?_⟩
  obtain ⟨M_K, hMK⟩ := hV.exists_add_const_sSup_range_eq_zero
  have hV_add : IsKahlerPSH hσ (fun x ↦ siciakExtremal hσ K x + (M_K : EReal)) :=
    hV.add_const M_K
  have hsk := hskoda _ hV_add hMK
  have hsup_eq : sSup (Set.range (siciakExtremal hσ K)) = ((-M_K : ℝ) : EReal) := by
    have hbdd : ∀ x, siciakExtremal hσ K x ≤ ((-M_K : ℝ) : EReal) := fun x ↦ by
      have h1 : siciakExtremal hσ K x + (M_K : EReal) ≤ 0 := hMK ▸ le_sSup (Set.mem_range_self x)
      induction hx : siciakExtremal hσ K x using EReal.rec with
      | bot => exact (EReal.bot_lt_coe _).le
      | top => exact absurd hx (hV.2.1 x).ne
      | coe r =>
        rw [hx, ← EReal.coe_add, show (0 : EReal) = ((0 : ℝ) : EReal) from rfl,
          EReal.coe_le_coe_iff] at h1
        rw [EReal.coe_le_coe_iff]; linarith
    refine le_antisymm (sSup_le (by rintro _ ⟨x, rfl⟩; exact hbdd x)) ?_
    obtain ⟨x₀, -, hmax⟩ :=
      (hV.1.upperSemicontinuousOn Set.univ).exists_isMaxOn Set.univ_nonempty isCompact_univ
    have hx₀_max : ∀ x, siciakExtremal hσ K x ≤ siciakExtremal hσ K x₀ := fun x ↦
      isMaxOn_iff.1 hmax x (Set.mem_univ x)
    have h0_le : (0 : EReal) ≤ siciakExtremal hσ K x₀ + (M_K : EReal) := by
      rw [← hMK]
      exact sSup_le fun _ ⟨x, hx⟩ ↦ hx ▸ add_le_add (hx₀_max x) le_rfl
    induction hx₀ : siciakExtremal hσ K x₀ using EReal.rec with
    | bot => rw [hx₀] at h0_le; exact absurd h0_le (not_le_of_gt (EReal.bot_lt_coe 0))
    | top => exact absurd hx₀ (hV.2.1 x₀).ne
    | coe r₀ =>
      rw [hx₀, ← EReal.coe_add, show (0 : EReal) = ((0 : ℝ) : EReal) from rfl,
        EReal.coe_le_coe_iff] at h0_le
      exact le_sSup_of_le (Set.mem_range_self x₀) (by rw [hx₀, EReal.coe_le_coe_iff]; linarith)
  have hT_eq : alexanderTaylorCap hσ K = Real.exp M_K := by
    simp only [alexanderTaylorCap, hsup_eq, EReal.coe_ne_top, ↓reduceIte, EReal.toReal_coe,
      neg_neg]
  rw [hT_eq, ← Real.exp_mul, mul_comm M_K α]
  have hpt : ∀ x ∈ K, ENNReal.ofReal (Real.exp (-α * M_K)) ≤
      erealExpNegMul α (siciakExtremal hσ K x + (M_K : EReal)) := fun x hx ↦ by
    have hle : siciakExtremal hσ K x + (M_K : EReal) ≤ (M_K : EReal) := by
      simpa using add_le_add (hVK x hx) le_rfl
    exact (erealExpNegMul_coe α M_K).symm.trans_le (erealExpNegMul_antitone hα.le hle)
  have hbound_K :
      ENNReal.ofReal (Real.exp (-α * M_K)) * (kahlerMeasure hσ) K ≤ ENNReal.ofReal C := by
    calc ENNReal.ofReal (Real.exp (-α * M_K)) * (kahlerMeasure hσ) K
        = ∫⁻ _ in K, ENNReal.ofReal (Real.exp (-α * M_K)) ∂(kahlerMeasure hσ) := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ x in K, erealExpNegMul α (siciakExtremal hσ K x + (M_K : EReal)) ∂(kahlerMeasure hσ) :=
          setLIntegral_mono' hKm hpt
      _ ≤ ∫⁻ x, erealExpNegMul α (siciakExtremal hσ K x + (M_K : EReal)) ∂(kahlerMeasure hσ) :=
          setLIntegral_le_lintegral _ _
      _ ≤ ENNReal.ofReal C := hsk
  have hpos_exp : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (-α * M_K)) :=
    ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  calc (kahlerMeasure hσ) K
      ≤ ENNReal.ofReal C / ENNReal.ofReal (Real.exp (-α * M_K)) :=
        ENNReal.le_div_iff_mul_le (Or.inl hpos_exp.ne') (Or.inl ENNReal.ofReal_ne_top) |>.mpr
          (by rw [mul_comm]; exact hbound_K)
    _ = ENNReal.ofReal (C * Real.exp (α * M_K)) := by
        rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg,
          ← ENNReal.ofReal_mul hC.le, show -(-α * M_K) = α * M_K by ring]

end RooftopAndSiciak

/-! ### 3. Non-Degenerate Witness on `ℂP¹` (`OnePoint ℂ`) -/

section Witnesses

/-- Non-degenerate witness on `(ℂP¹, ω_FS)` (`OnePoint ℂ`): verifies `rooftopEnvelope_eq_self`,
`siciakExtremal_univ = 0`, `alexanderTaylorCap_univ = 1`, `alexanderTaylorCap_empty = 0`, and
Skoda exponential integrability of the zero potential. -/
private theorem rooftop_siciak_witness :
    let _ : MeasurableSpace (OnePoint ℂ) := borel (OnePoint ℂ)
    let hσ := OnePoint.isKahler_fubiniStudyForm
    rooftopEnvelope hσ (0 : OnePoint ℂ → EReal) = 0 ∧
      siciakExtremal hσ Set.univ = 0 ∧
      alexanderTaylorCap hσ Set.univ = 1 ∧
      alexanderTaylorCap hσ ∅ = 0 ∧
      ∃ α C : ℝ, 0 < α ∧ 0 < C ∧
        ∫⁻ x, erealExpNegMul α ((0 : OnePoint ℂ → EReal) x) ∂(kahlerMeasure hσ) ≤
          ENNReal.ofReal C := by
  let _ : MeasurableSpace (OnePoint ℂ) := borel (OnePoint ℂ)
  have _ : BorelSpace (OnePoint ℂ) := ⟨rfl⟩
  let hσ := OnePoint.isKahler_fubiniStudyForm
  obtain ⟨α, C, hα, hC, hskoda⟩ := exists_skoda_exp_integrable_of_isKahlerPSH hσ
  refine ⟨rooftopEnvelope_eq_self (isLocallyKahlerPSH_zero hσ),
    siciakExtremal_univ hσ, alexanderTaylorCap_univ hσ, alexanderTaylorCap_empty hσ,
    α, C, hα, hC, hskoda 0 (isKahlerPSH_zero hσ) (by simp)⟩

end Witnesses

end PaperLib.Geometry.Kahler.KolodziejCapacity

end
