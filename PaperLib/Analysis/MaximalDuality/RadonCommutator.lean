/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.MaximalDuality.ConvolutionLCA
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# Frequency Separation, Averaged Translations, and Commutator Estimates for Radon Convolutions

This module establishes Steps 1–2 of the dualization proof for maximal estimates of convolutions
with inner regular Borel probability measures on locally compact abelian (LCA) groups:

1. **Frequency separation**: the low-frequency approximation and high-frequency decay bounds at
   lacunary scales $s_k, s_n$ ($k < n$) combine into
   $|1 - \widehat{\mu_k}(\chi)|\,|\widehat{\mu_n}(\chi)| \le C_0 C_\infty \lambda^{-\kappa(n-k)}$
   with $\kappa = \min\{\alpha, \beta\}$.
2. **Averaged translation estimates (Step 1)**: Bochner's spectral representation
   (`MeasureTheory.integral_norm_sub_translate_measureConvLp_sq`) yields the $L^2$ averaged
   translation bound, and Riesz–Thorin interpolation
   (`TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top`) extends it to $L^r$ for all
   $r \in [2, \infty)$ with the exact constant $A_r = 2^{1 - 2/r} (2 C_0 C_\infty)^{1/r}$.
3. **Commutator estimates (Step 2)**: bounding the commutator
   $C_{k, n}(f, g) = T_k f \, T_n g - T_k(f \, T_n g)$ at gap $j = n - k \ge 1$ via Hölder's
   inequality and the averaged translation estimate, and summing over $j \ge 1$, yields the total
   $L^{r/2}$ commutator bound in terms of the finite-index vector-valued constant
   `MeasureTheory.radonSumConst`.

## Main declarations

* `MeasureTheory.highFreq_bound_iff`: equivalence between the division-free high-frequency bound
  pair and the piecewise negative-power formulation.
* `MeasureTheory.lacunary_scale_pow_mul_le`: lacunary scale growth $\lambda^{n-k} s_k \le s_n$.
* `MeasureTheory.norm_one_sub_measureFourier_mul_le`: frequency separation estimate for $k < n$.
* `MeasureTheory.eLpNorm_sub_translate_measureConv_le`: $L^r$ averaged translation estimate for
  $k < n$ and $r \in [2, \infty)$.
* `MeasureTheory.radonSumConst`: best finite-index vector-valued $L^q$ convolution constant
  $D_{q, \mathbb{I}}$.
* `MeasureTheory.eLpNorm_commutator_gap_le`: fixed-gap $L^{r/2}$ commutator bound.
* `MeasureTheory.eLpNorm_commutator_sum_le`: total $L^{r/2}$ commutator bound summed over $k < n$.
-/

open Filter Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

@[expose] public section

/-! ### Section 1: Lacunary Scales and Frequency Separation -/

section FrequencySeparation

/-- Equivalence between the division-free high-frequency decay conditions
`‖z‖ ≤ Cinf ∧ (s * ρ) ^ β * ‖z‖ ≤ Cinf` and the piecewise inverse-power formulation
`‖z‖ ≤ Cinf * (if ρ = 0 then 1 else min 1 ((s * ρ) ^ (-β)))`, avoiding `0 ^ (-β) = 0` junk at
`ρ = 0`. -/
theorem highFreq_bound_iff {z : ℂ} {s ρ β Cinf : ℝ} (hs : 0 < s) (hρ : 0 ≤ ρ) (hβ : 0 < β)
    (hCinf : 0 ≤ Cinf) :
    (‖z‖ ≤ Cinf ∧ (s * ρ) ^ β * ‖z‖ ≤ Cinf) ↔
      ‖z‖ ≤ Cinf * (if ρ = 0 then 1 else min 1 ((s * ρ) ^ (-β))) := by
  by_cases hρ0 : ρ = 0
  · subst hρ0
    simp [Real.zero_rpow hβ.ne', hCinf]
  · have hpos : 0 < s * ρ := mul_pos hs (lt_of_le_of_ne hρ (Ne.symm hρ0))
    have hpow_pos : 0 < (s * ρ) ^ β := Real.rpow_pos_of_pos hpos β
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hρ0), mul_min_of_nonneg _ _ hCinf, mul_one,
      le_min_iff, Real.rpow_neg hpos.le]
    refine and_congr_right fun _ ↦ ?_
    rw [← div_eq_mul_inv, le_div_iff₀ hpow_pos, mul_comm]

/-- Lacunary scale separation: if `lam * s m ≤ s (m + 1)` for all `m : ℤ`, then
`lam ^ (n - k) * s k ≤ s n` whenever `k ≤ n`. -/
theorem lacunary_scale_pow_mul_le {s : ℤ → ℝ} {lam : ℝ} (hlam : 1 < lam)
    (hs_lac : ∀ n, lam * s n ≤ s (n + 1)) {k n : ℤ} (hkn : k ≤ n) :
    lam ^ ((n - k : ℤ) : ℝ) * s k ≤ s n := by
  have hstep : ∀ j : ℕ, lam ^ j * s k ≤ s (k + (j : ℤ)) := by
    intro j
    induction j with
    | zero => simp
    | succ m ih =>
      have hlac : lam * s (k + (m : ℤ)) ≤ s (k + ((m + 1 : ℕ) : ℤ)) := by
        simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hs_lac (k + (m : ℤ))
      calc lam ^ (m + 1) * s k
          = lam * (lam ^ m * s k) := by rw [pow_succ']; ring
        _ ≤ lam * s (k + (m : ℤ)) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ s (k + ((m + 1 : ℕ) : ℤ)) := hlac
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hkn)
  have hcast : ((n - k : ℤ) : ℝ) = (j : ℝ) := by exact_mod_cast hj
  have hn : n = k + (j : ℤ) := by linarith
  rw [hcast, Real.rpow_natCast, hn]
  exact hstep j

/-- **Frequency separation estimate**: combining the low-frequency approximation at scale `s k`
with the high-frequency decay at scale `s n` (`k < n`) yields exponential decay in the index gap
`n - k` with exponent `min α β`. -/
theorem norm_one_sub_measureFourier_mul_le {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [MeasurableSpace G] {μ : ℤ → Measure G} {s : ℤ → ℝ}
    {ρ : PontryaginDual (Multiplicative G) → ℝ} {α β lam C₀ Cinf : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hlam : 1 < lam) (hC₀ : 0 < C₀) (hCinf : 0 < Cinf)
    (hs_pos : ∀ n, 0 < s n) (hs_lac : ∀ n, lam * s n ≤ s (n + 1)) (hρ : ∀ χ, 0 ≤ ρ χ)
    (hlow : ∀ n χ, ‖1 - measureFourier (μ n) χ‖ ≤ C₀ * min 1 ((s n * ρ χ) ^ α))
    (hhigh₁ : ∀ n χ, ‖measureFourier (μ n) χ‖ ≤ Cinf)
    (hhigh₂ : ∀ n χ, (s n * ρ χ) ^ β * ‖measureFourier (μ n) χ‖ ≤ Cinf)
    {k n : ℤ} (hkn : k < n) (χ : PontryaginDual (Multiplicative G)) :
    ‖1 - measureFourier (μ k) χ‖ * ‖measureFourier (μ n) χ‖ ≤
      C₀ * Cinf * lam ^ (-min α β * ((n - k : ℤ) : ℝ)) := by
  set κ : ℝ := min α β
  have hκ : 0 < κ := lt_min hα hβ
  have hκa : κ ≤ α := min_le_left α β
  have hκb : κ ≤ β := min_le_right α β
  set gap : ℝ := ((n - k : ℤ) : ℝ)
  have hgap_pos : 0 < gap := Int.cast_pos.mpr (sub_pos.mpr hkn)
  set R : ℝ := lam ^ gap
  have hR_gt_one : 1 < R := Real.one_lt_rpow hlam hgap_pos
  have hR_pos : 0 < R := zero_lt_one.trans hR_gt_one
  have hRκ_pos : 0 < R ^ κ := Real.rpow_pos_of_pos hR_pos κ
  set t : ℝ := s k * ρ χ
  set u : ℝ := s n * ρ χ
  have ht0 : 0 ≤ t := mul_nonneg (hs_pos k).le (hρ χ)
  have hRt : R * t ≤ u := by
    have hscale := lacunary_scale_pow_mul_le hlam hs_lac hkn.le
    calc R * t = (R * s k) * ρ χ := by ring
      _ ≤ s n * ρ χ := mul_le_mul_of_nonneg_right hscale (hρ χ)
  have hRκ_eq : lam ^ (-κ * gap) = (R ^ κ)⁻¹ := by
    rw [show R ^ κ = lam ^ (gap * κ) from (Real.rpow_mul (by linarith) gap κ).symm,
      ← Real.rpow_neg (by linarith), show -κ * gap = -(gap * κ) by ring]
  rw [hRκ_eq, ← div_eq_mul_inv, le_div_iff₀ hRκ_pos, mul_comm _ (R ^ κ)]
  have h1 : ‖1 - measureFourier (μ k) χ‖ ≤ C₀ :=
    (hlow k χ).trans (mul_le_of_le_one_right hC₀.le (min_le_left _ _))
  have h1' : ‖1 - measureFourier (μ k) χ‖ ≤ C₀ * t ^ α :=
    (hlow k χ).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC₀.le)
  have h2 : ‖measureFourier (μ n) χ‖ ≤ Cinf := hhigh₁ n χ
  have h2' : u ^ β * ‖measureFourier (μ n) χ‖ ≤ Cinf := hhigh₂ n χ
  by_cases ht1 : 1 ≤ t
  · have hRu : R ≤ u := by linarith [mul_le_mul_of_nonneg_left ht1 hR_pos.le]
    have hRκ_le : R ^ κ ≤ u ^ β :=
      (Real.rpow_le_rpow_of_exponent_le hR_gt_one.le hκb).trans
        (Real.rpow_le_rpow hR_pos.le hRu hβ.le)
    calc R ^ κ * (‖1 - measureFourier (μ k) χ‖ * ‖measureFourier (μ n) χ‖)
        = ‖1 - measureFourier (μ k) χ‖ * (R ^ κ * ‖measureFourier (μ n) χ‖) := by ring
      _ ≤ C₀ * (u ^ β * ‖measureFourier (μ n) χ‖) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_right hRκ_le (norm_nonneg _))
            (mul_nonneg hRκ_pos.le (norm_nonneg _)) hC₀.le
      _ ≤ C₀ * Cinf := mul_le_mul_of_nonneg_left h2' hC₀.le
  · push Not at ht1
    have ht_pow : t ^ α ≤ t ^ κ := Real.rpow_le_rpow_of_exponent_ge' ht0 ht1.le hκ.le hκa
    have h1κ : ‖1 - measureFourier (μ k) χ‖ ≤ C₀ * t ^ κ :=
      h1'.trans (mul_le_mul_of_nonneg_left ht_pow hC₀.le)
    by_cases hu1 : u ≤ 1
    · have hRt_pow : R ^ κ * t ^ κ ≤ 1 := by
        rw [← Real.mul_rpow hR_pos.le ht0]
        exact (Real.rpow_le_rpow (mul_nonneg hR_pos.le ht0) (hRt.trans hu1) hκ.le).trans_eq
          (Real.one_rpow κ)
      calc R ^ κ * (‖1 - measureFourier (μ k) χ‖ * ‖measureFourier (μ n) χ‖)
          = (R ^ κ * ‖1 - measureFourier (μ k) χ‖) * ‖measureFourier (μ n) χ‖ := by ring
        _ ≤ (C₀ * (R ^ κ * t ^ κ)) * Cinf :=
            mul_le_mul (by linarith [mul_le_mul_of_nonneg_left h1κ hRκ_pos.le]) h2
              (norm_nonneg _)
              (mul_nonneg hC₀.le (mul_nonneg hRκ_pos.le (Real.rpow_nonneg ht0 _)))
        _ ≤ C₀ * 1 * Cinf :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRt_pow hC₀.le) hCinf.le
        _ = C₀ * Cinf := by ring
    · push Not at hu1
      have hRt_pow : R ^ κ * t ^ κ ≤ u ^ β := by
        rw [← Real.mul_rpow hR_pos.le ht0]
        exact (Real.rpow_le_rpow (mul_nonneg hR_pos.le ht0) hRt hκ.le).trans
          (Real.rpow_le_rpow_of_exponent_le hu1.le hκb)
      calc R ^ κ * (‖1 - measureFourier (μ k) χ‖ * ‖measureFourier (μ n) χ‖)
          ≤ R ^ κ * ((C₀ * t ^ κ) * ‖measureFourier (μ n) χ‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1κ (norm_nonneg _)) hRκ_pos.le
        _ = C₀ * ((R ^ κ * t ^ κ) * ‖measureFourier (μ n) χ‖) := by ring
        _ ≤ C₀ * (u ^ β * ‖measureFourier (μ n) χ‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hRt_pow (norm_nonneg _)) hC₀.le
        _ ≤ C₀ * Cinf := mul_le_mul_of_nonneg_left h2' hC₀.le

end FrequencySeparation

/-! ### Section 2: Averaged Translation Estimates (Step 1) -/

section AveragedTranslation

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G]

omit [AddCommGroup G] in
private lemma measurePreserving_fst_prob {ν m : Measure G} [IsProbabilityMeasure ν] :
    MeasurePreserving (Prod.fst : G × G → G) (m.prod ν) m :=
  ⟨measurable_fst, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩

private lemma measurePreserving_sub_prod_prob [MeasurableSub₂ G] [MeasurableAdd G]
    {ν m : Measure G} [IsProbabilityMeasure ν] [SFinite m] [m.IsAddRightInvariant] :
    MeasurePreserving (fun p : G × G ↦ p.1 - p.2) (m.prod ν) m := by
  refine ⟨measurable_sub, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_sub hs, Measure.prod_apply_symm (measurable_sub hs)]
  have hslice : ∀ y : G,
      m ((fun x : G ↦ (x, y)) ⁻¹' ((fun p : G × G ↦ p.1 - p.2) ⁻¹' s)) = m s := fun y ↦ by
    change m ((fun x : G ↦ x - y) ⁻¹' s) = m s
    exact (measurePreserving_sub_right m y).measure_preimage hs.nullMeasurableSet
  simp [hslice]

/-- If `h ∈ L^q(m)` for `1 ≤ q < ∞`, then `y ↦ h (x - y)` is `ν`-integrable for `m`-a.e. `x`
whenever `ν` is a probability measure. -/
theorem ae_integrable_translate_of_memLp [MeasurableSub₂ G] [MeasurableAdd G]
    {ν m : Measure G} [IsProbabilityMeasure ν] [SFinite m] [m.IsAddRightInvariant]
    {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hqtop : q ≠ ∞) {h : G → ℂ} (hh : MemLp h q m) :
    ∀ᵐ x ∂m, Integrable (fun y ↦ h (x - y)) ν := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hr : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hqtop hq1
  have hr0 : 0 < q.toReal := zero_lt_one.trans_le hr
  have hprod_meas : AEStronglyMeasurable (fun p : G × G ↦ h (p.1 - p.2)) (m.prod ν) :=
    hh.aestronglyMeasurable.comp_quasiMeasurePreserving
      (measurePreserving_sub_prod_prob (ν := ν) (m := m)).quasiMeasurePreserving
  have hslice_meas : ∀ᵐ x ∂m, AEStronglyMeasurable (fun y ↦ h (x - y)) ν := by
    filter_upwards [Measure.ae_ae_of_ae_prod hprod_meas.ae_eq_mk] with x hx
    exact (hprod_meas.stronglyMeasurable_mk.comp_measurable
      measurable_prodMk_left).aestronglyMeasurable.congr (hx.mono fun _ hy ↦ hy.symm)
  have hfin_int : ∫⁻ x, (∫⁻ y, ‖h (x - y)‖ₑ ∂ν) ^ q.toReal ∂m < ∞ := by
    calc ∫⁻ x, (∫⁻ y, ‖h (x - y)‖ₑ ∂ν) ^ q.toReal ∂m
        ≤ ∫⁻ x, ν Set.univ ^ (q.toReal - 1) * ∫⁻ y, ‖h (x - y)‖ₑ ^ q.toReal ∂ν ∂m :=
          lintegral_mono fun _ ↦ TauCeti.rpow_lintegral_le_measure_univ_rpow_mul hr
      _ = ∫⁻ x, ∫⁻ y, ‖h (x - y)‖ₑ ^ q.toReal ∂ν ∂m := by simp
      _ = ∫⁻ y, ∫⁻ x, ‖h (x - y)‖ₑ ^ q.toReal ∂m ∂ν :=
          lintegral_lintegral_swap (hprod_meas.eNorm.pow_const q.toReal)
      _ = ∫⁻ _ : G, ∫⁻ x, ‖h x‖ₑ ^ q.toReal ∂m ∂ν :=
          lintegral_congr fun y ↦ lintegral_sub_right_eq_self (fun x ↦ ‖h x‖ₑ ^ q.toReal) y
      _ = ∫⁻ x, ‖h x‖ₑ ^ q.toReal ∂m := by simp
      _ < ∞ := by
          have hlt := hh.eLpNorm_lt_top
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hh.aestronglyMeasurable] at hlt
          exact (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hr0)).mp hlt
  have hfin_ae : ∀ᵐ x ∂m, (∫⁻ y, ‖h (x - y)‖ₑ ∂ν) ^ q.toReal < ∞ :=
    ae_lt_top' (hprod_meas.eNorm.lintegral_prod_right'.pow_const q.toReal) hfin_int.ne
  filter_upwards [hslice_meas, hfin_ae] with x hxm hxf
  exact ⟨hxm, (ENNReal.rpow_lt_top_iff_of_pos hr0).mp hxf⟩

/-- Convolution with a probability measure preserves `m`-almost everywhere equality. -/
theorem measureConv_congr_ae [MeasurableSub₂ G] [MeasurableAdd G]
    {ν m : Measure G} [IsProbabilityMeasure ν] [SFinite m] [m.IsAddRightInvariant]
    {f g : G → ℂ} (hfg : f =ᵐ[m] g) :
    measureConv f ν =ᵐ[m] measureConv g ν := by
  have hqmp := (measurePreserving_sub_prod_prob (ν := ν) (m := m)).quasiMeasurePreserving
  filter_upwards [Measure.ae_ae_of_ae_prod (hqmp.tendsto_ae.eventually hfg)] with x hx
  exact integral_congr_ae hx

private lemma aestronglyMeasurable_sub_translate_measureConv [MeasurableSub₂ G] [MeasurableAdd G]
    {νₖ νₙ m : Measure G} [IsProbabilityMeasure νₖ] [IsProbabilityMeasure νₙ]
    [SFinite m] [m.IsAddRightInvariant] {g : G → ℂ} (hg : AEStronglyMeasurable g m) :
    AEStronglyMeasurable
      (fun p : G × G ↦ measureConv g νₙ p.1 - measureConv g νₙ (p.1 - p.2)) (m.prod νₖ) := by
  have hconv := aestronglyMeasurable_measureConv (ν := νₙ) hg
  exact (hconv.comp_quasiMeasurePreserving
      (measurePreserving_fst_prob (ν := νₖ) (m := m)).quasiMeasurePreserving).sub
    (hconv.comp_quasiMeasurePreserving
      (measurePreserving_sub_prod_prob (ν := νₖ) (m := m)).quasiMeasurePreserving)

private lemma eLpNorm_sub_translate_measureConv_le_two [MeasurableSub₂ G] [MeasurableAdd G]
    {νₖ νₙ m : Measure G} [IsProbabilityMeasure νₖ] [IsProbabilityMeasure νₙ]
    [SFinite m] [m.IsAddRightInvariant] {q : ℝ≥0∞} (hq1 : 1 ≤ q) {g : G → ℂ}
    (hg : AEStronglyMeasurable g m) :
    eLpNorm (fun p : G × G ↦ measureConv g νₙ p.1 - measureConv g νₙ (p.1 - p.2)) q (m.prod νₖ) ≤
      2 * eLpNorm g q m := by
  have hconv := aestronglyMeasurable_measureConv (ν := νₙ) hg
  have h1 : eLpNorm (fun p : G × G ↦ measureConv g νₙ p.1) q (m.prod νₖ) =
      eLpNorm (measureConv g νₙ) q m :=
    eLpNorm_comp_measurePreserving hconv (measurePreserving_fst_prob (ν := νₖ) (m := m))
  have h2 : eLpNorm (fun p : G × G ↦ measureConv g νₙ (p.1 - p.2)) q (m.prod νₖ) =
      eLpNorm (measureConv g νₙ) q m :=
    eLpNorm_comp_measurePreserving hconv (measurePreserving_sub_prod_prob (ν := νₖ) (m := m))
  calc eLpNorm (fun p : G × G ↦ measureConv g νₙ p.1 - measureConv g νₙ (p.1 - p.2)) q (m.prod νₖ)
      ≤ eLpNorm (fun p : G × G ↦ measureConv g νₙ p.1) q (m.prod νₖ) +
          eLpNorm (fun p : G × G ↦ measureConv g νₙ (p.1 - p.2)) q (m.prod νₖ) :=
        eLpNorm_sub_le hq1
    _ = 2 * eLpNorm (measureConv g νₙ) q m := by rw [h1, h2, two_mul]
    _ ≤ 2 * eLpNorm g q m := mul_le_mul_right (eLpNorm_measureConv_le hq1) 2

private lemma eLpNorm_sub_translate_measureConv_two_le
    [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G] [BorelSpace G]
    [MeasurableSub₂ G]
    {m : Measure G} [SFinite m] [m.IsAddRightInvariant] [m.InnerRegularCompactLTTop]
    [IsLocallyFiniteMeasure m] {μ : ℤ → Measure G}
    [∀ n, IsProbabilityMeasure (μ n)] [∀ n, (μ n).InnerRegular]
    {s : ℤ → ℝ} {ρ : PontryaginDual (Multiplicative G) → ℝ} {α β lam C₀ Cinf : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hlam : 1 < lam) (hC₀ : 0 < C₀) (hCinf : 0 < Cinf)
    (hs_pos : ∀ n, 0 < s n) (hs_lac : ∀ n, lam * s n ≤ s (n + 1)) (hρ : ∀ χ, 0 ≤ ρ χ)
    (hlow : ∀ n χ, ‖1 - measureFourier (μ n) χ‖ ≤ C₀ * min 1 ((s n * ρ χ) ^ α))
    (hhigh₁ : ∀ n χ, ‖measureFourier (μ n) χ‖ ≤ Cinf)
    (hhigh₂ : ∀ n χ, (s n * ρ χ) ^ β * ‖measureFourier (μ n) χ‖ ≤ Cinf)
    {k n : ℤ} (hkn : k < n) {g : G → ℂ} (hg : MemLp g 2 m) :
    eLpNorm (fun p : G × G ↦ measureConv g (μ n) p.1 - measureConv g (μ n) (p.1 - p.2))
        2 (m.prod (μ k)) ≤
      ENNReal.ofReal (Real.sqrt (2 * C₀ * Cinf) *
        lam ^ (-min α β * ((n - k : ℤ) : ℝ) / 2)) * eLpNorm g 2 m := by
  let _ : MeasurableSpace (PontryaginDual (Multiplicative G)) := borel _
  have _ : BorelSpace (PontryaginDual (Multiplicative G)) := ⟨rfl⟩
  set g₂ : Lp ℂ 2 m := hg.toLp g
  obtain ⟨σ, hσreg, hσmass, hσ⟩ := exists_spectralMeasure_l2_translate m g₂
  have hspec := integral_norm_sub_translate_measureConvLp_sq (νₖ := μ k) (νₙ := μ n) σ hσ
  set Msq : ℝ := 2 * C₀ * Cinf * lam ^ (-min α β * ((n - k : ℤ) : ℝ))
  have hMsq_pos : 0 < Msq := by positivity
  have hbound_int : ∫ y, ‖measureConvLp (p := 2) ENNReal.ofNat_ne_top (μ n) m g₂ -
      m.translateLp 2 (-y) (measureConvLp (p := 2) ENNReal.ofNat_ne_top (μ n) m g₂)‖ ^ 2 ∂(μ k) ≤
      Msq * ‖g₂‖ ^ 2 := by
    rw [hspec]
    by_cases hint_lhs : Integrable (fun χ ↦ (1 - measureFourier (μ k) χ).re *
        ‖measureFourier (μ n) χ‖ ^ 2) σ.toMeasure
    · have hpt : ∀ χ : PontryaginDual (Multiplicative G),
          (1 - measureFourier (μ k) χ).re * ‖measureFourier (μ n) χ‖ ^ 2 ≤
            C₀ * Cinf * lam ^ (-min α β * ((n - k : ℤ) : ℝ)) := fun χ ↦ by
        have hre : (1 - measureFourier (μ k) χ).re ≤ ‖1 - measureFourier (μ k) χ‖ :=
          Complex.re_le_norm _
        have hm1 : ‖measureFourier (μ n) χ‖ ≤ 1 := norm_measureFourier_le_one (μ n) χ
        have hsep := norm_one_sub_measureFourier_mul_le hα hβ hlam hC₀ hCinf hs_pos hs_lac hρ
          hlow hhigh₁ hhigh₂ hkn χ
        calc (1 - measureFourier (μ k) χ).re * ‖measureFourier (μ n) χ‖ ^ 2
            ≤ ‖1 - measureFourier (μ k) χ‖ * ‖measureFourier (μ n) χ‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hre (sq_nonneg _)
          _ = (‖1 - measureFourier (μ k) χ‖ * ‖measureFourier (μ n) χ‖) *
                ‖measureFourier (μ n) χ‖ := by ring
          _ ≤ (C₀ * Cinf * lam ^ (-min α β * ((n - k : ℤ) : ℝ))) * 1 :=
              mul_le_mul hsep hm1 (norm_nonneg _) (by positivity)
          _ = C₀ * Cinf * lam ^ (-min α β * ((n - k : ℤ) : ℝ)) := mul_one _
      calc 2 * ∫ χ, (1 - measureFourier (μ k) χ).re * ‖measureFourier (μ n) χ‖ ^ 2 ∂σ.toMeasure
          ≤ 2 * ∫ _ : PontryaginDual (Multiplicative G),
              C₀ * Cinf * lam ^ (-min α β * ((n - k : ℤ) : ℝ)) ∂σ.toMeasure :=
            mul_le_mul_of_nonneg_left
              (integral_mono hint_lhs (integrable_const _) hpt) zero_le_two
        _ = Msq * ‖g₂‖ ^ 2 := by
            rw [integral_const, smul_eq_mul, hσmass]; dsimp only [Msq]; ring
    · rw [integral_undef hint_lhs, mul_zero]; positivity
  set h_lp := measureConvLp (p := 2) ENNReal.ofNat_ne_top (μ n) m g₂
  have hconv_ae : (⇑h_lp : G → ℂ) =ᵐ[m] measureConv g (μ n) :=
    (measureConvLp_ae_eq_measureConv (ν := μ n) ENNReal.ofNat_ne_top g₂).trans
      (measureConv_congr_ae hg.coeFn_toLp)
  have hslice_eq : ∀ y : G,
      ENNReal.ofReal (‖h_lp - m.translateLp 2 (-y) h_lp‖ ^ 2) =
        ∫⁻ x, ‖measureConv g (μ n) x - measureConv g (μ n) (x - y)‖ₑ ^ (2 : ℝ) ∂m := fun y ↦ by
    have htr_ae : (⇑(h_lp - m.translateLp 2 (-y) h_lp) : G → ℂ) =ᵐ[m]
        fun x ↦ measureConv g (μ n) x - measureConv g (μ n) (x - y) := by
      filter_upwards [Lp.coeFn_sub h_lp (m.translateLp 2 (-y) h_lp),
        m.coeFn_translateLp (-y) h_lp, hconv_ae,
        (measurePreserving_sub_right m y).quasiMeasurePreserving.ae_eq_comp hconv_ae]
        with x hsub htr hc1 hc2
      simp only [Function.comp_apply, Pi.sub_apply] at hsub htr hc2 ⊢
      rw [hsub, htr, hc1, ← sub_eq_add_neg]; exact congrArg (measureConv g (μ n) x - ·) hc2
    rw [Lp.norm_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable _),
      ENNReal.toReal_ofNat, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show (1 / (2 : ℝ)) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one]
    exact lintegral_congr_ae (htr_ae.mono fun _ hx ↦ by dsimp only; rw [hx])
  have hcont_norm : Continuous fun y : G ↦ ‖h_lp - m.translateLp 2 (-y) h_lp‖ ^ 2 :=
    ((continuous_const.sub ((m.continuous_translateLp ENNReal.ofNat_ne_top h_lp).comp
      continuous_neg)).norm).pow 2
  have hint_norm : Integrable (fun y : G ↦ ‖h_lp - m.translateLp 2 (-y) h_lp‖ ^ 2) (μ k) :=
    Integrable.of_bound hcont_norm.aestronglyMeasurable ((2 * ‖h_lp‖) ^ 2) (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      calc ‖h_lp - m.translateLp 2 (-y) h_lp‖
          ≤ ‖h_lp‖ + ‖m.translateLp 2 (-y) h_lp‖ := norm_sub_le _ _
        _ = 2 * ‖h_lp‖ := by rw [(m.translateLp 2 (-y)).norm_map, two_mul])
  have hprod_meas := aestronglyMeasurable_sub_translate_measureConv (νₖ := μ k) (νₙ := μ n)
    hg.aestronglyMeasurable
  have hsq_le : ∫⁻ p : G × G,
      ‖measureConv g (μ n) p.1 - measureConv g (μ n) (p.1 - p.2)‖ₑ ^ (2 : ℝ) ∂(m.prod (μ k)) ≤
      ENNReal.ofReal Msq * eLpNorm g 2 m ^ (2 : ℝ) := by
    rw [lintegral_prod_symm _ (hprod_meas.eNorm.pow_const 2)]
    simp_rw [← hslice_eq]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_norm (ae_of_all _ fun _ ↦ sq_nonneg _)]
    calc ENNReal.ofReal (∫ y, ‖h_lp - m.translateLp 2 (-y) h_lp‖ ^ 2 ∂(μ k))
        ≤ ENNReal.ofReal (Msq * ‖g₂‖ ^ 2) := ENNReal.ofReal_le_ofReal hbound_int
      _ = ENNReal.ofReal Msq * ENNReal.ofReal (‖g₂‖ ^ 2) := ENNReal.ofReal_mul hMsq_pos.le
      _ = ENNReal.ofReal Msq * eLpNorm g 2 m ^ (2 : ℝ) := by
          congr 1
          rw [Lp.norm_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), ← ENNReal.rpow_natCast, Nat.cast_ofNat,
            eLpNorm_congr_ae hg.coeFn_toLp]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hprod_meas,
    ENNReal.toReal_ofNat]
  refine (ENNReal.rpow_le_rpow hsq_le (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg hMsq_pos.le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  congr 2
  dsimp only [Msq]
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (by linarith) _),
    ← Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith),
    show (-min α β * ((n - k : ℤ) : ℝ)) * (1 / 2) = -min α β * ((n - k : ℤ) : ℝ) / 2 by ring]

/-- **Averaged translation estimate (`L^r`, Step 1)**: for `k < n`, `r ∈ [2, ∞)`, and `g ∈ L^r(m)`,
the `μ k`-averaged `L^r` norm of `(I - τ_y)(g * μ n)` decays exponentially in `n - k` with exact
Riesz–Thorin constant `A_r = 2 ^ (1 - 2 / r) * (2 * C₀ * Cinf) ^ (1 / r)`. -/
theorem eLpNorm_sub_translate_measureConv_le
    [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G] [BorelSpace G]
    [MeasurableSub₂ G]
    {m : Measure G} [SFinite m] [m.IsAddRightInvariant] [m.InnerRegularCompactLTTop]
    [IsLocallyFiniteMeasure m] {μ : ℤ → Measure G}
    [∀ n, IsProbabilityMeasure (μ n)] [∀ n, (μ n).InnerRegular]
    {s : ℤ → ℝ} {ρ : PontryaginDual (Multiplicative G) → ℝ} {α β lam C₀ Cinf r : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hlam : 1 < lam) (hC₀ : 0 < C₀) (hCinf : 0 < Cinf)
    (hs_pos : ∀ n, 0 < s n) (hs_lac : ∀ n, lam * s n ≤ s (n + 1)) (hρ : ∀ χ, 0 ≤ ρ χ)
    (hlow : ∀ n χ, ‖1 - measureFourier (μ n) χ‖ ≤ C₀ * min 1 ((s n * ρ χ) ^ α))
    (hhigh₁ : ∀ n χ, ‖measureFourier (μ n) χ‖ ≤ Cinf)
    (hhigh₂ : ∀ n χ, (s n * ρ χ) ^ β * ‖measureFourier (μ n) χ‖ ≤ Cinf)
    {k n : ℤ} (hkn : k < n) (hr : 2 ≤ r) {g : G → ℂ} (hg : MemLp g (ENNReal.ofReal r) m) :
    eLpNorm (fun p : G × G ↦ measureConv g (μ n) p.1 - measureConv g (μ n) (p.1 - p.2))
        (ENNReal.ofReal r) (m.prod (μ k)) ≤
      ENNReal.ofReal (2 ^ (1 - 2 / r) * (Real.sqrt (2 * C₀ * Cinf)) ^ (2 / r) *
        lam ^ (-min α β * ((n - k : ℤ) : ℝ) / r)) * eLpNorm g (ENNReal.ofReal r) m := by
  rcases hr.eq_or_lt with rfl | hr2
  · have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    rw [h2] at hg ⊢
    simpa [div_self (two_ne_zero : (2 : ℝ) ≠ 0), Real.rpow_zero, Real.rpow_one] using
      eLpNorm_sub_translate_measureConv_two_le hα hβ hlam hC₀ hCinf hs_pos hs_lac hρ
        hlow hhigh₁ hhigh₂ hkn hg
  set p : ℝ≥0∞ := ENNReal.ofReal r
  have hr0 : 0 < r := by linarith
  have hp1 : 1 ≤ p := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hp_top : p ≠ ∞ := ENNReal.ofReal_ne_top
  set κ : ℝ := min α β
  set gap : ℝ := ((n - k : ℤ) : ℝ)
  set K : ℝ := Real.sqrt (2 * C₀ * Cinf)
  have hK_pos : 0 < K := Real.sqrt_pos.mpr (by positivity)
  set M₀r : ℝ := K * lam ^ (-κ * gap / 2)
  have hM₀_pos : 0 < M₀r := mul_pos hK_pos (Real.rpow_pos_of_pos (by linarith) _)
  set M₀ : ℝ≥0 := ⟨M₀r, hM₀_pos.le⟩
  set M₁ : ℝ≥0 := 2
  set θ : ℝ := 1 - 2 / r
  have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨sub_pos.mpr ((div_lt_one hr0).mpr hr2), ?_⟩
    have : 0 < 2 / r := by positivity
    linarith
  have hp_inv : p⁻¹ = ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * ∞⁻¹ := by
    have h1θ : 1 - θ = 2 / r := by dsimp only [θ]; ring
    rw [ENNReal.inv_top, mul_zero, add_zero, h1θ, div_eq_mul_inv,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_right_comm,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul,
      ENNReal.ofReal_inv_of_pos hr0]
  have hconst_eq : (↑(M₀ ^ (1 - θ) * M₁ ^ θ) : ℝ≥0∞) =
      ENNReal.ofReal (2 ^ (1 - 2 / r) * K ^ (2 / r) * lam ^ (-κ * gap / r)) := by
    have h1θ : 1 - θ = 2 / r := by dsimp only [θ]; ring
    rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (sub_nonneg.mpr hθ.2.le),
      ENNReal.coe_rpow_of_nonneg _ hθ.1.le]
    rw [show (M₀ : ℝ≥0∞) = ENNReal.ofReal M₀r from (ENNReal.ofReal_eq_coe_nnreal hM₀_pos.le).symm,
      show (M₁ : ℝ≥0∞) = ENNReal.ofReal 2 from by simp [M₁],
      ENNReal.ofReal_rpow_of_nonneg hM₀_pos.le (sub_nonneg.mpr hθ.2.le),
      ENNReal.ofReal_rpow_of_nonneg zero_le_two hθ.1.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hM₀_pos.le _)]
    congr 1
    rw [h1θ, Real.mul_rpow hK_pos.le (Real.rpow_nonneg (by linarith) _),
      ← Real.rpow_mul (by linarith),
      show (-κ * gap / 2) * (2 / r) = -κ * gap / r by field_simp]
    dsimp only [θ]; ring
  have hint_sf : ∀ (u : SimpleFunc G ℂ) (x : G), Integrable (fun y ↦ u (x - y)) (μ n) := fun u x ↦
    Integrable.of_bound
      (u.measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (∑ c ∈ u.range, ‖c‖)
      (ae_of_all _ fun y ↦
        Finset.single_le_sum (f := fun c ↦ ‖c‖) (fun _ _ ↦ norm_nonneg _)
          (u.mem_range_self (x - y)))
  let Rlin : SimpleFunc G ℂ →ₗ[ℂ] (G × G →ₘ[m.prod (μ k)] ℂ) :=
    { toFun := fun u ↦ AEEqFun.mk
        (fun p : G × G ↦ measureConv u (μ n) p.1 - measureConv u (μ n) (p.1 - p.2))
        (aestronglyMeasurable_sub_translate_measureConv (νₖ := μ k) (νₙ := μ n)
          u.aestronglyMeasurable)
      map_add' := fun u v ↦ by
        refine AEEqFun.mk_eq_mk.mpr ?_
        filter_upwards with q
        simp only [FunLike.coe_add, Function.comp_apply, Function.uncurry_apply_pair]
        rw [measureConv_add (hint_sf u q.1) (hint_sf v q.1),
          measureConv_add (hint_sf u (q.1 - q.2)) (hint_sf v (q.1 - q.2))]
        ring
      map_smul' := fun c u ↦ by
        refine AEEqFun.mk_eq_mk.mpr ?_
        filter_upwards with q
        simp only [RingHom.id_apply, FunLike.coe_smul, measureConv_smul, Function.comp_apply]
        ring }
  have hRlin_ae : ∀ u : SimpleFunc G ℂ, (⇑(Rlin u) : G × G → ℂ) =ᵐ[m.prod (μ k)]
      fun q : G × G ↦ measureConv u (μ n) q.1 - measureConv u (μ n) (q.1 - q.2) :=
    fun u ↦ AEEqFun.coeFn_mk _ _
  have hsf_bound : ∀ u : SimpleFunc G ℂ,
      eLpNorm (fun p : G × G ↦ measureConv u (μ n) p.1 - measureConv u (μ n) (p.1 - p.2))
        p (m.prod (μ k)) ≤
        ENNReal.ofReal (2 ^ (1 - 2 / r) * K ^ (2 / r) * lam ^ (-κ * gap / r)) *
          eLpNorm u p m := by
    intro u
    have hrt := TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top (T := Rlin) (μ := m)
      (ν := m.prod (μ k)) (p₀ := 2) (p₁ := ∞) (p := p) (q₀ := 2) (q₁ := ∞) (q := p)
      one_le_two le_top hθ hp_inv hp_inv hp_top (M₀ := M₀) (M₁ := M₁)
      (fun v ↦ by
        rw [eLpNorm_congr_ae (hRlin_ae v)]
        by_cases hv2 : MemLp v 2 m
        · rw [show (M₀ : ℝ≥0∞) = ENNReal.ofReal M₀r from
            (ENNReal.ofReal_eq_coe_nnreal hM₀_pos.le).symm]
          exact eLpNorm_sub_translate_measureConv_two_le hα hβ hlam hC₀ hCinf hs_pos hs_lac hρ
            hlow hhigh₁ hhigh₂ hkn hv2
        · have htop : eLpNorm v 2 m = ∞ := by
            by_contra hne
            exact hv2 (memLp_iff.mpr (lt_top_iff_ne_top.mpr hne))
          have hM₀_ne : (M₀ : ℝ≥0∞) ≠ 0 := by
            exact_mod_cast (ne_of_gt hM₀_pos : (M₀ : ℝ) ≠ 0)
          rw [htop, ENNReal.mul_top hM₀_ne]; exact le_top)
      (fun v ↦ by
        rw [eLpNorm_congr_ae (hRlin_ae v)]
        simpa [M₁] using eLpNorm_sub_translate_measureConv_le_two (νₖ := μ k) (νₙ := μ n) le_top
          v.aestronglyMeasurable)
      u
    rw [eLpNorm_congr_ae (hRlin_ae u), hconst_eq] at hrt
    exact hrt
  set C_rt : ℝ≥0∞ := ENNReal.ofReal (2 ^ (1 - 2 / r) * K ^ (2 / r) * lam ^ (-κ * gap / r))
  set φ := hg.aestronglyMeasurable.mk g
  have hφ_meas : Measurable φ := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have :=
    hg.aestronglyMeasurable.stronglyMeasurable_mk.separableSpace_range_union_singleton (b := 0)
  have hgφ : g =ᵐ[m] φ := hg.aestronglyMeasurable.ae_eq_mk
  have hφp : MemLp φ p m := hg.ae_eq hgφ
  set u : ℕ → SimpleFunc G ℂ := fun j ↦
    SimpleFunc.approxOn φ hφ_meas (Set.range φ ∪ {0}) 0 (by simp) j
  have hup : ∀ j, MemLp (u j) p m := SimpleFunc.memLp_approxOn_range hφ_meas hφp
  have htend_u : Tendsto (fun j ↦ eLpNorm (⇑(u j) - φ) p m) atTop (𝓝 0) :=
    SimpleFunc.tendsto_approxOn_range_Lp_eLpNorm hp_top hφ_meas hφp.eLpNorm_lt_top
  have hstep : ∀ j,
      eLpNorm (fun p : G × G ↦ measureConv g (μ n) p.1 - measureConv g (μ n) (p.1 - p.2))
        p (m.prod (μ k)) ≤
        C_rt * eLpNorm g p m + (C_rt + 2) * eLpNorm (⇑(u j) - φ) p m := by
    intro j
    have hdiff_ae : measureConv φ (μ n) =ᵐ[m]
        fun x ↦ measureConv (u j) (μ n) x - measureConv (⇑(u j) - φ) (μ n) x := by
      filter_upwards [ae_integrable_translate_of_memLp (ν := μ n) hp1 hp_top hφp,
        ae_integrable_translate_of_memLp (ν := μ n) hp1 hp_top ((hup j).sub hφp)] with x h1 h2
      have hadd := measureConv_add (ν := μ n) (x := x) h1 h2
      have hsum : φ + (⇑(u j) - φ) = ⇑(u j) := add_sub_cancel _ _
      rw [hsum] at hadd; linear_combination -hadd
    have hR_ae : (fun q : G × G ↦ measureConv g (μ n) q.1 - measureConv g (μ n) (q.1 - q.2)) =ᵐ[
        m.prod (μ k)]
        fun q : G × G ↦ (measureConv (u j) (μ n) q.1 - measureConv (u j) (μ n) (q.1 - q.2)) -
          (measureConv (⇑(u j) - φ) (μ n) q.1 - measureConv (⇑(u j) - φ) (μ n) (q.1 - q.2)) := by
      have hconv_gφ : measureConv g (μ n) =ᵐ[m]
          fun x ↦ measureConv (u j) (μ n) x - measureConv (⇑(u j) - φ) (μ n) x :=
        (measureConv_congr_ae hgφ).trans hdiff_ae
      have hqmp1 := (measurePreserving_fst_prob (ν := μ k) (m := m)).quasiMeasurePreserving
      have hqmp2 := (measurePreserving_sub_prod_prob (ν := μ k) (m := m)).quasiMeasurePreserving
      filter_upwards [hqmp1.ae_eq_comp hconv_gφ, hqmp2.ae_eq_comp hconv_gφ] with q hq1 hq2
      dsimp only [Function.comp_apply] at hq1 hq2
      rw [hq1, hq2]; ring
    have hu_le : eLpNorm (u j) p m ≤ eLpNorm g p m + eLpNorm (⇑(u j) - φ) p m := by
      calc eLpNorm (u j) p m = eLpNorm (φ + (⇑(u j) - φ)) p m := by rw [add_sub_cancel]
        _ ≤ eLpNorm φ p m + eLpNorm (⇑(u j) - φ) p m := eLpNorm_add_le hp1
        _ = eLpNorm g p m + eLpNorm (⇑(u j) - φ) p m := by rw [eLpNorm_congr_ae hgφ]
    rw [eLpNorm_congr_ae hR_ae]
    calc eLpNorm (fun q : G × G ↦
            (measureConv (u j) (μ n) q.1 - measureConv (u j) (μ n) (q.1 - q.2)) -
            (measureConv (⇑(u j) - φ) (μ n) q.1 - measureConv (⇑(u j) - φ) (μ n) (q.1 - q.2)))
          p (m.prod (μ k))
        ≤ eLpNorm (fun q : G × G ↦
              measureConv (u j) (μ n) q.1 - measureConv (u j) (μ n) (q.1 - q.2))
            p (m.prod (μ k)) +
          eLpNorm (fun q : G × G ↦
              measureConv (⇑(u j) - φ) (μ n) q.1 - measureConv (⇑(u j) - φ) (μ n) (q.1 - q.2))
            p (m.prod (μ k)) :=
          eLpNorm_sub_le hp1
      _ ≤ C_rt * eLpNorm (u j) p m + 2 * eLpNorm (⇑(u j) - φ) p m :=
          add_le_add (hsf_bound (u j))
            (eLpNorm_sub_translate_measureConv_le_two hp1 ((hup j).sub hφp).aestronglyMeasurable)
      _ ≤ C_rt * (eLpNorm g p m + eLpNorm (⇑(u j) - φ) p m) + 2 * eLpNorm (⇑(u j) - φ) p m := by
          gcongr
      _ = C_rt * eLpNorm g p m + (C_rt + 2) * eLpNorm (⇑(u j) - φ) p m := by ring
  have hlim : Tendsto (fun j ↦ C_rt * eLpNorm g p m + (C_rt + 2) * eLpNorm (⇑(u j) - φ) p m)
      atTop (𝓝 (C_rt * eLpNorm g p m)) := by
    have hC_ne : C_rt + 2 ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofNat_ne_top⟩
    simpa using tendsto_const_nhds.add (ENNReal.Tendsto.const_mul htend_u (Or.inr hC_ne))
  exact ge_of_tendsto hlim (Eventually.of_forall hstep)

end AveragedTranslation

/-! ### Section 3: Vector-Valued Constant and Commutator Bounds (Step 2) -/

section CommutatorBounds

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G]

/-- Best finite-index vector-valued $L^q$ convolution constant $D_{q, \mathbb{I}}(\mu)$ on `(G, m)`:
the supremum of `eLpNorm (∑ n ∈ I, f n * μ n) q m` over `I`-indexed families with
`eLpNorm (∑ n ∈ I, ‖f n‖ₑ) q m ≤ 1`. -/
noncomputable def radonSumConst (μ : ℤ → Measure G) (m : Measure G) (I : Finset ℤ)
    (q : ℝ) : ℝ≥0∞ :=
  ⨆ (f : ℤ → G → ℂ) (_ : ∀ n ∈ I, AEStronglyMeasurable (f n) m)
    (_ : eLpNorm (fun x ↦ ∑ n ∈ I, ‖f n x‖ₑ) (ENNReal.ofReal q) m ≤ 1),
    eLpNorm (fun x ↦ ∑ n ∈ I, measureConv (f n) (μ n) x) (ENNReal.ofReal q) m

/-- Definitional expansion of `radonSumConst`. -/
theorem radonSumConst_def (μ : ℤ → Measure G) (m : Measure G) (I : Finset ℤ) (q : ℝ) :
    radonSumConst μ m I q =
      ⨆ (f : ℤ → G → ℂ) (_ : ∀ n ∈ I, AEStronglyMeasurable (f n) m)
        (_ : eLpNorm (fun x ↦ ∑ n ∈ I, ‖f n x‖ₑ) (ENNReal.ofReal q) m ≤ 1),
        eLpNorm (fun x ↦ ∑ n ∈ I, measureConv (f n) (μ n) x) (ENNReal.ofReal q) m :=
  rfl

private lemma enorm_complex_ofReal_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ‖(x : ℂ)‖ₑ = ENNReal.ofReal x := by
  rw [eNorm_eq_nnNorm, Complex.nnNorm_real, Real.nnNorm_of_nonneg hx,
    ENNReal.ofReal_eq_coe_nnreal hx]

private lemma aestronglyMeasurable_sum_fun {ι α β : Type*} [MeasurableSpace α] {m : Measure α}
    [TopologicalSpace β] [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι)
    {f : ι → α → β} (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) m) :
    AEStronglyMeasurable (fun x ↦ ∑ i ∈ s, f i x) m := by
  rw [show (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, f i from by ext x; simp]
  exact Finset.aestronglyMeasurable_sum s hf

private lemma aemeasurable_sum_ennreal {ι α : Type*} [MeasurableSpace α] {m : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, AEMeasurable (f i) m) :
    AEMeasurable (fun x ↦ ∑ i ∈ s, f i x) m := by
  rw [show (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, f i from by ext x; simp]
  exact Finset.aemeasurable_sum s hf

private lemma lintegral_finset_sum_fun {ι α : Type*} [MeasurableSpace α] {m : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, AEMeasurable (f i) m) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂m = ∑ i ∈ s, ∫⁻ x, f i x ∂m := by
  simpa only [Finset.sum_apply] using lintegral_finsetSum' s hf

private lemma enorm_sum_measureConv_of_nonneg {ι : Type*}
    {μ : ℤ → Measure G} (s : Finset ι) {k : ι → ℤ} {g : ι → G → ℝ}
    (hg0 : ∀ i ∈ s, ∀ x, 0 ≤ g i x) (x : G) :
    ‖∑ i ∈ s, measureConv (fun y ↦ (g i y : ℂ)) (μ (k i)) x‖ₑ =
      ∑ i ∈ s, ‖measureConv (fun y ↦ (g i y : ℂ)) (μ (k i)) x‖ₑ := by
  have hconv : ∀ i ∈ s,
      measureConv (fun y ↦ (g i y : ℂ)) (μ (k i)) x =
        ((∫ y, g i (x - y) ∂(μ (k i)) : ℝ) : ℂ) := fun i _ ↦ by
    rw [measureConv_apply]; exact integral_ofReal
  have hnonneg : ∀ i ∈ s, 0 ≤ ∫ y, g i (x - y) ∂(μ (k i)) := fun i hi ↦
    integral_nonneg fun y ↦ hg0 i hi (x - y)
  have hsum : (∑ i ∈ s, measureConv (fun y ↦ (g i y : ℂ)) (μ (k i)) x) =
      ((∑ i ∈ s, ∫ y, g i (x - y) ∂(μ (k i)) : ℝ) : ℂ) := by
    rw [Finset.sum_congr rfl hconv, Complex.ofReal_sum]
  rw [hsum, enorm_complex_ofReal_of_nonneg (Finset.sum_nonneg hnonneg),
    ENNReal.ofReal_sum_of_nonneg hnonneg]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [hconv i hi, enorm_complex_ofReal_of_nonneg (hnonneg i hi)]

/-- Elementary triangle-inequality bound `radonSumConst μ m I q ≤ I.card` for `1 ≤ q`. -/
theorem radonSumConst_le_card [MeasurableSub₂ G] [MeasurableAdd G]
    {μ : ℤ → Measure G} [∀ n, IsProbabilityMeasure (μ n)] {m : Measure G} [SFinite m]
    [m.IsAddRightInvariant] (I : Finset ℤ) {q : ℝ} (hq : 1 ≤ q) :
    radonSumConst μ m I q ≤ I.card := by
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq
  refine iSup₂_le fun f hfm ↦ iSup_le fun hf_le ↦ ?_
  calc eLpNorm (fun x ↦ ∑ n ∈ I, measureConv (f n) (μ n) x) (ENNReal.ofReal q) m
      = eLpNorm (∑ n ∈ I, fun x ↦ measureConv (f n) (μ n) x) (ENNReal.ofReal q) m := by
        congr 1; ext x; simp
    _ ≤ ∑ n ∈ I, eLpNorm (fun x ↦ measureConv (f n) (μ n) x) (ENNReal.ofReal q) m :=
        eLpNorm_sum_le hq1
    _ ≤ ∑ n ∈ I, eLpNorm (f n) (ENNReal.ofReal q) m :=
        Finset.sum_le_sum fun n _ ↦ eLpNorm_measureConv_le hq1
    _ ≤ ∑ _n ∈ I, eLpNorm (fun x ↦ ∑ k ∈ I, ‖f k x‖ₑ) (ENNReal.ofReal q) m := by
        refine Finset.sum_le_sum fun n hn ↦ eLpNorm_mono_eNorm (hfm n hn) fun x ↦ ?_
        simpa [eNorm_eq_self] using
          Finset.single_le_sum (f := fun k ↦ ‖f k x‖ₑ) (fun _ _ ↦ zero_le) hn
    _ ≤ ∑ _n ∈ I, (1 : ℝ≥0∞) := Finset.sum_le_sum fun _ _ ↦ hf_le
    _ = I.card := by simp

/-- At exponent `q = 1`, `L¹` contractivity of probability convolution gives
`radonSumConst μ m I 1 ≤ 1`. -/
theorem radonSumConst_one_le [MeasurableSub₂ G] [MeasurableAdd G]
    {μ : ℤ → Measure G} [∀ n, IsProbabilityMeasure (μ n)] {m : Measure G} [SFinite m]
    [m.IsAddRightInvariant] (I : Finset ℤ) :
    radonSumConst μ m I 1 ≤ 1 := by
  have h1 : ENNReal.ofReal (1 : ℝ) = 1 := ENNReal.ofReal_one
  refine iSup₂_le fun f hfm ↦ iSup_le fun hf_le ↦ ?_
  rw [h1] at hf_le ⊢
  have hsum_m : AEStronglyMeasurable (fun x ↦ ∑ n ∈ I, ‖f n x‖ₑ) m :=
    (aemeasurable_sum_ennreal I fun n hn ↦ (hfm n hn).eNorm).aestronglyMeasurable
  calc eLpNorm (fun x ↦ ∑ n ∈ I, measureConv (f n) (μ n) x) 1 m
      = eLpNorm (∑ n ∈ I, fun x ↦ measureConv (f n) (μ n) x) 1 m := by
        congr 1; ext x; simp
    _ ≤ ∑ n ∈ I, eLpNorm (measureConv (f n) (μ n)) 1 m := eLpNorm_sum_le le_rfl
    _ ≤ ∑ n ∈ I, eLpNorm (f n) 1 m := Finset.sum_le_sum fun n _ ↦ eLpNorm_measureConv_le le_rfl
    _ = ∑ n ∈ I, ∫⁻ x, ‖f n x‖ₑ ∂m :=
        Finset.sum_congr rfl fun n hn ↦ eLpNorm_one_eq_lintegral_eNorm (hfm n hn)
    _ = ∫⁻ x, ∑ n ∈ I, ‖f n x‖ₑ ∂m :=
        (lintegral_finset_sum_fun I fun n hn ↦ (hfm n hn).eNorm).symm
    _ = eLpNorm (fun x ↦ ∑ n ∈ I, ‖f n x‖ₑ) 1 m := by
        rw [eLpNorm_one_eq_lintegral_eNorm hsum_m]; simp only [eNorm_eq_self]
    _ ≤ 1 := hf_le

/-- Homogeneous vector-valued convolution inequality for `radonSumConst`:
`‖∑ n ∈ I, f n * μ n‖_{L^q} ≤ radonSumConst μ m I q * ‖∑ n ∈ I, |f n|‖_{L^q}`. -/
theorem eLpNorm_sum_measureConv_le_radonSumConst [MeasurableSub₂ G] [MeasurableAdd G]
    {μ : ℤ → Measure G} [∀ n, IsProbabilityMeasure (μ n)] {m : Measure G} [SFinite m]
    [m.IsAddRightInvariant] (I : Finset ℤ) {q : ℝ} (hq : 1 ≤ q)
    {f : ℤ → G → ℂ} (hfm : ∀ n ∈ I, AEStronglyMeasurable (f n) m)
    (hfin : eLpNorm (fun x ↦ ∑ n ∈ I, ‖f n x‖ₑ) (ENNReal.ofReal q) m < ∞) :
    eLpNorm (fun x ↦ ∑ n ∈ I, measureConv (f n) (μ n) x) (ENNReal.ofReal q) m ≤
      radonSumConst μ m I q * eLpNorm (fun x ↦ ∑ n ∈ I, ‖f n x‖ₑ) (ENNReal.ofReal q) m := by
  have hq0 : ENNReal.ofReal q ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hq)).ne'
  set H : G → ℝ≥0∞ := fun x ↦ ∑ n ∈ I, ‖f n x‖ₑ
  set N : ℝ≥0∞ := eLpNorm H (ENNReal.ofReal q) m
  rcases eq_or_ne N 0 with hN0 | hN0
  · have hH0 : H =ᵐ[m] 0 := (eLpNorm_eq_zero_iff hq0).mp hN0
    have hf0 : ∀ n ∈ I, f n =ᵐ[m] 0 := fun n hn ↦ hH0.mono fun x hx ↦ by
      have hle : ‖f n x‖ₑ ≤ H x :=
        Finset.single_le_sum (f := fun k ↦ ‖f k x‖ₑ) (fun _ _ ↦ zero_le) hn
      rw [hx, Pi.zero_apply, nonpos_iff_eq_zero, eNorm_eq_zero] at hle
      exact hle
    have hconv0 : (fun x ↦ ∑ n ∈ I, measureConv (f n) (μ n) x) =ᵐ[m] 0 := by
      have hconv_each : ∀ n ∈ I, measureConv (f n) (μ n) =ᵐ[m] 0 := fun n hn ↦
        (measureConv_congr_ae (hf0 n hn)).trans (ae_of_all _ fun _ ↦ measureConv_zero _ _)
      filter_upwards [I.eventually_all.mpr hconv_each] with x hx
      exact Finset.sum_eq_zero hx
    rw [eLpNorm_congr_ae hconv0, eLpNorm_zero]; exact zero_le
  have hNtop : N ≠ ∞ := hfin.ne
  set c : ℝ := N.toReal
  have hc_pos : 0 < c := ENNReal.toReal_pos hN0 hNtop
  have hc_eq : ENNReal.ofReal c = N := ENNReal.ofReal_toReal hNtop
  let g : ℤ → G → ℂ := fun n x ↦ ((c⁻¹ : ℝ) : ℂ) * f n x
  have hgm : ∀ n ∈ I, AEStronglyMeasurable (g n) m := fun n hn ↦ (hfm n hn).const_mul _
  have hg_sum : (fun x ↦ ∑ n ∈ I, ‖g n x‖ₑ) = fun x ↦ ENNReal.ofReal c⁻¹ * H x := by
    ext x
    simp only [g, eNorm_mul, enorm_complex_ofReal_of_nonneg (inv_nonneg.mpr hc_pos.le),
      ← Finset.mul_sum, H]
  have hg_norm : eLpNorm (fun x ↦ ∑ n ∈ I, ‖g n x‖ₑ) (ENNReal.ofReal q) m ≤ 1 := by
    rw [hg_sum]
    have hH_meas : AEStronglyMeasurable H m :=
      (aemeasurable_sum_ennreal I fun n hn ↦ (hfm n hn).eNorm).aestronglyMeasurable
    have hsm_meas : AEStronglyMeasurable (fun x ↦ ENNReal.ofReal c⁻¹ * H x) m :=
      (hH_meas.aemeasurable.const_mul _).aestronglyMeasurable
    have hmul : eLpNorm (fun x ↦ ENNReal.ofReal c⁻¹ * H x) (ENNReal.ofReal q) m =
        ENNReal.ofReal c⁻¹ * eLpNorm H (ENNReal.ofReal q) m := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top hsm_meas,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top hH_meas,
        ENNReal.toReal_ofReal (by linarith)]
      simp only [eNorm_eq_self, ENNReal.mul_rpow_of_nonneg _ _ (by linarith : (0 : ℝ) ≤ q)]
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg (by linarith)
          ENNReal.ofReal_ne_top).ne,
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel (by linarith : q ≠ 0), ENNReal.rpow_one]
    rw [hmul, ENNReal.ofReal_inv_of_pos hc_pos, hc_eq, ENNReal.inv_mul_cancel hN0 hNtop]
  have hbound : eLpNorm (fun x ↦ ∑ n ∈ I, measureConv (g n) (μ n) x) (ENNReal.ofReal q) m ≤
      radonSumConst μ m I q :=
    le_iSup_of_le g (le_iSup_of_le hgm (le_iSup_of_le hg_norm le_rfl))
  have hconv_g : (fun x ↦ ∑ n ∈ I, measureConv (g n) (μ n) x) =
      ((c⁻¹ : ℝ) : ℂ) • (fun x ↦ ∑ n ∈ I, measureConv (f n) (μ n) x) := by
    ext x
    simp only [g, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [measureConv_apply, measureConv_apply, ← integral_const_mul]
  rw [hconv_g, eLpNorm_const_smul, enorm_complex_ofReal_of_nonneg (inv_nonneg.mpr hc_pos.le),
    ENNReal.ofReal_inv_of_pos hc_pos, hc_eq] at hbound
  calc eLpNorm (fun x ↦ ∑ n ∈ I, measureConv (f n) (μ n) x) (ENNReal.ofReal q) m
      = N * (N⁻¹ * eLpNorm (fun x ↦ ∑ n ∈ I, measureConv (f n) (μ n) x) (ENNReal.ofReal q) m) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hN0 hNtop, one_mul]
    _ ≤ N * radonSumConst μ m I q := mul_le_mul_right hbound N
    _ = radonSumConst μ m I q * N := mul_comm _ _

/-- Positivity allows `radonSumConst` to be computed over nonnegative real families. -/
theorem radonSumConst_eq_iSup_nonneg [MeasurableSub₂ G] [MeasurableAdd G]
    {μ : ℤ → Measure G} [∀ n, IsProbabilityMeasure (μ n)] {m : Measure G} [SFinite m]
    [m.IsAddRightInvariant] (I : Finset ℤ) {q : ℝ} (hq : 1 ≤ q) :
    radonSumConst μ m I q =
      ⨆ (f : ℤ → G → ℝ) (_ : ∀ n ∈ I, AEStronglyMeasurable (f n) m)
        (_ : ∀ n ∈ I, ∀ x, 0 ≤ f n x)
        (_ : eLpNorm (fun x ↦ ∑ n ∈ I, ENNReal.ofReal (f n x)) (ENNReal.ofReal q) m ≤ 1),
        eLpNorm (fun x ↦ ∑ n ∈ I, measureConv (fun y ↦ (f n y : ℂ)) (μ n) x)
          (ENNReal.ofReal q) m := by
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun f hfm ↦ iSup_le fun hf_le ↦ ?_
    let g : ℤ → G → ℝ := fun n x ↦ ‖f n x‖
    have hgm : ∀ n ∈ I, AEStronglyMeasurable (g n) m := fun n hn ↦ (hfm n hn).norm
    have hg0 : ∀ n ∈ I, ∀ x, 0 ≤ g n x := fun _ _ _ ↦ norm_nonneg _
    have hg_le : eLpNorm (fun x ↦ ∑ n ∈ I, ENNReal.ofReal (g n x)) (ENNReal.ofReal q) m ≤ 1 := by
      simpa [g, ofReal_norm] using hf_le
    have hg_mem : ∀ n ∈ I, MemLp (fun x ↦ (g n x : ℂ)) (ENNReal.ofReal q) m := fun n hn ↦ by
      have hg_cm := Complex.continuous_ofReal.comp_aestronglyMeasurable (hgm n hn)
      exact (eLpNorm_mono_eNorm hg_cm fun x ↦ by
        simpa [eNorm_eq_self, enorm_complex_ofReal_of_nonneg (hg0 n hn x)] using
          Finset.single_le_sum (f := fun k ↦ ENNReal.ofReal (g k x)) (fun _ _ ↦ zero_le) hn
        ).trans_lt (hg_le.trans_lt ENNReal.one_lt_top)
    have hae_int : ∀ᵐ x ∂m, ∀ n ∈ I, Integrable (fun y ↦ (g n (x - y) : ℂ)) (μ n) :=
      I.eventually_all.mpr fun n hn ↦
        ae_integrable_translate_of_memLp hq1 ENNReal.ofReal_ne_top (hg_mem n hn)
    refine le_trans ?_ (le_iSup₂_of_le g hgm (le_iSup₂_of_le hg0 hg_le le_rfl))
    have hfconv_m : AEStronglyMeasurable (fun x ↦ ∑ n ∈ I, measureConv (f n) (μ n) x) m :=
      aestronglyMeasurable_sum_fun I fun n hn ↦ aestronglyMeasurable_measureConv (hfm n hn)
    refine eLpNorm_mono_eNorm_ae hfconv_m (hae_int.mono fun x hx ↦ ?_)
    calc ‖∑ n ∈ I, measureConv (f n) (μ n) x‖ₑ
        ≤ ∑ n ∈ I, ‖measureConv (f n) (μ n) x‖ₑ := eNorm_sum_le _ _
      _ ≤ ∑ n ∈ I, ∫⁻ y, ‖f n (x - y)‖ₑ ∂(μ n) :=
          Finset.sum_le_sum fun n _ ↦ eNorm_integral_le_lintegral_eNorm _
      _ = ∑ n ∈ I, ‖measureConv (fun y ↦ (g n y : ℂ)) (μ n) x‖ₑ := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hint_r : Integrable (fun y ↦ g n (x - y)) (μ n) :=
            (Complex.reCLM.integrable_comp (hx n hn)).congr (ae_of_all _ fun _ ↦ rfl)
          rw [show measureConv (fun y ↦ (g n y : ℂ)) (μ n) x = ((∫ y, g n (x - y) ∂(μ n) : ℝ) : ℂ)
              by rw [measureConv_apply]; exact integral_ofReal,
            enorm_complex_ofReal_of_nonneg (integral_nonneg fun y ↦ hg0 n hn (x - y)),
            ofReal_integral_eq_lintegral_ofReal hint_r (ae_of_all _ fun y ↦ hg0 n hn (x - y))]
          exact lintegral_congr fun y ↦ by simp [g, ofReal_norm]
      _ = ‖∑ n ∈ I, measureConv (fun y ↦ (g n y : ℂ)) (μ n) x‖ₑ :=
          (enorm_sum_measureConv_of_nonneg I hg0 x).symm
  · refine iSup₂_le fun g hgm ↦ iSup₂_le fun hg0 hg_le ↦ ?_
    let f : ℤ → G → ℂ := fun n x ↦ (g n x : ℂ)
    have hfm : ∀ n ∈ I, AEStronglyMeasurable (f n) m := fun n hn ↦
      Complex.continuous_ofReal.comp_aestronglyMeasurable (hgm n hn)
    have hf_le : eLpNorm (fun x ↦ ∑ n ∈ I, ‖f n x‖ₑ) (ENNReal.ofReal q) m ≤ 1 := by
      have hsum : (fun x ↦ ∑ n ∈ I, ‖f n x‖ₑ) = fun x ↦ ∑ n ∈ I, ENNReal.ofReal (g n x) := by
        ext x; exact Finset.sum_congr rfl fun n hn ↦ enorm_complex_ofReal_of_nonneg (hg0 n hn x)
      rwa [hsum]
    exact le_iSup₂_of_le f hfm (le_iSup_of_le hf_le le_rfl)

private lemma ennreal_sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) {p : ℝ} (hp : 1 ≤ p)
    (a : ι → ℝ≥0∞) : ∑ i ∈ s, a i ^ p ≤ (∑ i ∈ s, a i) ^ p := by
  have hpow : ∀ b : ℝ≥0∞, b ^ p = b * b ^ (p - 1) := fun b ↦ by
    conv_lhs => rw [show p = 1 + (p - 1) by ring]
    rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one (sub_nonneg.mpr hp), ENNReal.rpow_one]
  simp_rw [hpow, Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_right
    (ENNReal.rpow_le_rpow (Finset.single_le_sum (fun _ _ ↦ zero_le) hi) (sub_nonneg.mpr hp)) _

/-- **Fixed-gap commutator bound (Step 2)**: for any gap `j > 0`, the sum of commutators
`C_{k, k+j}(f_k, f_{k+j})` over `k ∈ I` with `k + j ∈ I` has `L^{r/2}` norm bounded by
`A_r * lam ^ (-κ * j / r) * D_{r-1, I}^{(r-1)/r} * ‖∑ k ∈ I, f_k‖_{L^r}^2`. -/
theorem eLpNorm_commutator_gap_le
    [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G] [BorelSpace G]
    [MeasurableSub₂ G]
    {m : Measure G} [SFinite m] [m.IsAddRightInvariant] [m.InnerRegularCompactLTTop]
    [IsLocallyFiniteMeasure m] {μ : ℤ → Measure G}
    [∀ n, IsProbabilityMeasure (μ n)] [∀ n, (μ n).InnerRegular]
    {s : ℤ → ℝ} {ρ : PontryaginDual (Multiplicative G) → ℝ} {α β lam C₀ Cinf r : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hlam : 1 < lam) (hC₀ : 0 < C₀) (hCinf : 0 < Cinf)
    (hs_pos : ∀ n, 0 < s n) (hs_lac : ∀ n, lam * s n ≤ s (n + 1)) (hρ : ∀ χ, 0 ≤ ρ χ)
    (hlow : ∀ n χ, ‖1 - measureFourier (μ n) χ‖ ≤ C₀ * min 1 ((s n * ρ χ) ^ α))
    (hhigh₁ : ∀ n χ, ‖measureFourier (μ n) χ‖ ≤ Cinf)
    (hhigh₂ : ∀ n χ, (s n * ρ χ) ^ β * ‖measureFourier (μ n) χ‖ ≤ Cinf)
    (I : Finset ℤ) (hr : 2 ≤ r) {f : ℤ → G → ℝ}
    (hfm : ∀ n ∈ I, AEStronglyMeasurable (f n) m) (hf0 : ∀ n ∈ I, ∀ x, 0 ≤ f n x)
    (hf_fin : eLpNorm (fun x ↦ ∑ n ∈ I, ENNReal.ofReal (f n x)) (ENNReal.ofReal r) m < ∞)
    {j : ℤ} (hj : 0 < j) :
    let Ij := I.filter (fun k ↦ k + j ∈ I)
    let comm : ℤ → ℤ → G → ℂ := fun k n x ↦
      measureConv (fun y ↦ (f k y : ℂ)) (μ k) x *
        measureConv (fun y ↦ (f n y : ℂ)) (μ n) x -
      measureConv (fun y ↦ (f k y : ℂ) * measureConv (fun z ↦ (f n z : ℂ)) (μ n) y) (μ k) x
    eLpNorm (fun x ↦ ∑ k ∈ Ij, comm k (k + j) x) (ENNReal.ofReal (r / 2)) m ≤
      ENNReal.ofReal (2 ^ (1 - 2 / r) * (Real.sqrt (2 * C₀ * Cinf)) ^ (2 / r) *
        lam ^ (-min α β * (j : ℝ) / r)) *
        radonSumConst μ m I (r - 1) ^ ((r - 1) / r) *
        eLpNorm (fun x ↦ ∑ k ∈ I, ENNReal.ofReal (f k x)) (ENNReal.ofReal r) m ^ (2 : ℝ) := by
  intro Ij comm
  set r' : ℝ := r / (r - 1)
  have hr1_pos : 0 < r - 1 := by linarith
  have hr_pos : 0 < r := by linarith
  have hr'_gt_one : 1 < r' := by dsimp only [r']; rw [one_lt_div hr1_pos]; linarith
  have hrc : r'.HolderConjugate r := by
    refine Real.holderConjugate_iff.mpr ⟨hr'_gt_one, ?_⟩
    dsimp only [r']; field_simp; ring
  have hr'_pos : 0 < r' := hrc.pos
  have hr_div_2 : 1 ≤ r / 2 := by linarith
  have h2r_pos : 0 < r / 2 := by linarith
  have hr1_ge : 1 ≤ r - 1 := by linarith
  have hr_ge_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have h2r_ge_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (r / 2) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr_div_2
  have hr1_ge_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (r - 1) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr1_ge
  have hMem : ∀ n ∈ I, MemLp (fun x ↦ (f n x : ℂ)) (ENNReal.ofReal r) m := fun n hn ↦ by
    have hcm := Complex.continuous_ofReal.comp_aestronglyMeasurable (hfm n hn)
    refine (eLpNorm_mono_eNorm hcm fun x ↦ ?_).trans_lt hf_fin
    simpa [eNorm_eq_self, enorm_complex_ofReal_of_nonneg (hf0 n hn x)] using
      Finset.single_le_sum (f := fun k ↦ ENNReal.ofReal (f k x)) (fun _ _ ↦ zero_le) hn
  let φ : ℤ → G → ℝ := fun n x ↦
    if hn : n ∈ I then max 0 ((hfm n hn).mk (f n) x) else 0
  have hφ_meas : ∀ n ∈ I, Measurable (φ n) := fun n hn ↦ by
    simp only [φ, hn, ↓reduceDIte]
    exact measurable_const.max (hfm n hn).stronglyMeasurable_mk.measurable
  have hφ0 : ∀ n ∈ I, ∀ x, 0 ≤ φ n x := fun n hn x ↦ by
    simp only [φ, hn, ↓reduceDIte]; exact le_max_left _ _
  have hφ_ae : ∀ n ∈ I, (fun x ↦ (φ n x : ℂ)) =ᵐ[m] fun x ↦ (f n x : ℂ) := fun n hn ↦
    (hfm n hn).ae_eq_mk.mono fun x hx ↦ by
      simp only [φ, hn, ↓reduceDIte, ← hx, max_eq_right (hf0 n hn x)]
  let ψ : ℤ → G → ℂ := fun n x ↦
    if hn : n ∈ I then
      (aestronglyMeasurable_measureConv (ν := μ n) (hMem n hn).aestronglyMeasurable).mk
        (measureConv (fun y ↦ (f n y : ℂ)) (μ n)) x
    else 0
  have hψ_meas : ∀ n ∈ I, Measurable (ψ n) := fun n hn ↦ by
    simp only [ψ, hn, ↓reduceDIte]
    exact (aestronglyMeasurable_measureConv (ν := μ n)
      (hMem n hn).aestronglyMeasurable).stronglyMeasurable_mk.measurable
  have hψ_ae : ∀ n ∈ I, ψ n =ᵐ[m] measureConv (fun y ↦ (f n y : ℂ)) (μ n) := fun n hn ↦ by
    simp only [ψ, hn, ↓reduceDIte]
    exact (aestronglyMeasurable_measureConv (ν := μ n)
      (hMem n hn).aestronglyMeasurable).ae_eq_mk.symm
  have hMem_prod : ∀ k ∈ Ij, MemLp
      (fun x ↦ (f k x : ℂ) * measureConv (fun z ↦ (f (k + j) z : ℂ)) (μ (k + j)) x)
      (ENNReal.ofReal (r / 2)) m := fun k hk ↦ by
    have hkI : k ∈ I := (Finset.mem_filter.mp hk).1
    have hkjI : k + j ∈ I := (Finset.mem_filter.mp hk).2
    have hconv_mem : MemLp (measureConv (fun z ↦ (f (k + j) z : ℂ)) (μ (k + j)))
        (ENNReal.ofReal r) m :=
      memLp_iff.mpr ((eLpNorm_measureConv_le hr_ge_one).trans_lt (hMem (k + j) hkjI).eLpNorm_lt_top)
    have h2 : (ENNReal.ofReal (r / 2))⁻¹ = (ENNReal.ofReal r)⁻¹ + (ENNReal.ofReal r)⁻¹ := by
      rw [← ENNReal.ofReal_inv_of_pos h2r_pos, ← ENNReal.ofReal_inv_of_pos hr_pos,
        ← ENNReal.ofReal_add (inv_nonneg.mpr hr_pos.le) (inv_nonneg.mpr hr_pos.le)]
      exact congrArg ENNReal.ofReal (by field_simp; ring)
    have : ENNReal.HolderTriple (ENNReal.ofReal r) (ENNReal.ofReal r) (ENNReal.ofReal (r / 2)) :=
      ⟨h2.symm⟩
    exact (hMem k hkI).fun_mul hconv_mem
  have hae_int : ∀ᵐ x ∂m, ∀ k ∈ Ij,
      Integrable (fun y ↦ (f k (x - y) : ℂ)) (μ k) ∧
      Integrable (fun y ↦ (f k (x - y) : ℂ) *
        measureConv (fun z ↦ (f (k + j) z : ℂ)) (μ (k + j)) (x - y)) (μ k) ∧
      (∀ᵐ y ∂(μ k), (φ k (x - y) : ℂ) = (f k (x - y) : ℂ) ∧
        ψ (k + j) (x - y) = measureConv (fun z ↦ (f (k + j) z : ℂ)) (μ (k + j)) (x - y)) ∧
      ψ (k + j) x = measureConv (fun z ↦ (f (k + j) z : ℂ)) (μ (k + j)) x := by
    refine Ij.eventually_all.mpr fun k hk ↦ ?_
    have hkI : k ∈ I := (Finset.mem_filter.mp hk).1
    have hkjI : k + j ∈ I := (Finset.mem_filter.mp hk).2
    have hqmp := (measurePreserving_sub_prod_prob (ν := μ k) (m := m)).quasiMeasurePreserving
    have h1 := ae_integrable_translate_of_memLp (ν := μ k) hr_ge_one ENNReal.ofReal_ne_top
      (hMem k hkI)
    have h2 := ae_integrable_translate_of_memLp (ν := μ k) h2r_ge_one ENNReal.ofReal_ne_top
      (hMem_prod k hk)
    have h3 : ∀ᵐ x ∂m, ∀ᵐ y ∂(μ k), (φ k (x - y) : ℂ) = (f k (x - y) : ℂ) ∧
        ψ (k + j) (x - y) = measureConv (fun z ↦ (f (k + j) z : ℂ)) (μ (k + j)) (x - y) :=
      Measure.ae_ae_of_ae_prod (hqmp.tendsto_ae.eventually ((hφ_ae k hkI).and (hψ_ae (k + j) hkjI)))
    exact h1.and (h2.and (h3.and (hψ_ae (k + j) hkjI)))
  set U : G → ℝ≥0∞ := fun x ↦
    (∑ k ∈ Ij, ∫⁻ y, ENNReal.ofReal (φ k (x - y)) ^ r' ∂(μ k)) ^ (1 / r')
  set V : G → ℝ≥0∞ := fun x ↦
    (∑ k ∈ Ij, ∫⁻ y, ‖ψ (k + j) x - ψ (k + j) (x - y)‖ₑ ^ r ∂(μ k)) ^ (1 / r)
  have hcomm_ae : ∀ᵐ x ∂m, ‖∑ k ∈ Ij, comm k (k + j) x‖ₑ ≤ U x * V x := by
    refine hae_int.mono fun x hx ↦ ?_
    have hterm : ∀ k ∈ Ij, ‖comm k (k + j) x‖ₑ ≤
        (∫⁻ y, ENNReal.ofReal (φ k (x - y)) ^ r' ∂(μ k)) ^ (1 / r') *
        (∫⁻ y, ‖ψ (k + j) x - ψ (k + j) (x - y)‖ₑ ^ r ∂(μ k)) ^ (1 / r) := fun k hk ↦ by
      have hkI : k ∈ I := (Finset.mem_filter.mp hk).1
      have hkjI : k + j ∈ I := (Finset.mem_filter.mp hk).2
      obtain ⟨hx1, hx2, hx3, hx4⟩ := hx k hk
      have h1 : measureConv (fun y ↦ (f k y : ℂ)) (μ k) x *
          measureConv (fun z ↦ (f (k + j) z : ℂ)) (μ (k + j)) x =
          ∫ y, (f k (x - y) : ℂ) *
            measureConv (fun z ↦ (f (k + j) z : ℂ)) (μ (k + j)) x ∂(μ k) := by
        rw [measureConv_apply, ← integral_mul_const]
      have h2 : comm k (k + j) x = ∫ y, (f k (x - y) : ℂ) *
          (measureConv (fun z ↦ (f (k + j) z : ℂ)) (μ (k + j)) x -
            measureConv (fun z ↦ (f (k + j) z : ℂ)) (μ (k + j)) (x - y)) ∂(μ k) := by
        dsimp only [comm]
        rw [h1]
        conv_lhs => rhs; rw [measureConv_apply]
        rw [← integral_sub (hx1.mul_const _) hx2]
        exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
      have hmeas_φk : AEMeasurable (fun y ↦ ENNReal.ofReal (φ k (x - y))) (μ k) :=
        (((hφ_meas k hkI).comp (measurable_const.sub measurable_id)).ennreal_ofReal).aemeasurable
      have hmeas_ψ : AEMeasurable (fun y ↦ ‖ψ (k + j) x - ψ (k + j) (x - y)‖ₑ) (μ k) :=
        ((measurable_const.sub ((hψ_meas (k + j) hkjI).comp
          (measurable_const.sub measurable_id))).eNorm).aemeasurable
      calc ‖comm k (k + j) x‖ₑ
          ≤ ∫⁻ y, ‖(f k (x - y) : ℂ)‖ₑ *
              ‖measureConv (fun z ↦ (f (k + j) z : ℂ)) (μ (k + j)) x -
                measureConv (fun z ↦ (f (k + j) z : ℂ)) (μ (k + j)) (x - y)‖ₑ ∂(μ k) := by
            rw [h2]
            exact (eNorm_integral_le_lintegral_eNorm _).trans_eq
              (lintegral_congr fun y ↦ by simp [eNorm_mul])
        _ = ∫⁻ y, ENNReal.ofReal (φ k (x - y)) * ‖ψ (k + j) x - ψ (k + j) (x - y)‖ₑ ∂(μ k) :=
            lintegral_congr_ae (hx3.mono fun y ⟨hy1, hy2⟩ ↦ by
              dsimp only; rw [← hy1, ← hx4, ← hy2, enorm_complex_ofReal_of_nonneg (hφ0 k hkI _)])
        _ ≤ _ := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ k) hrc hmeas_φk hmeas_ψ
    calc ‖∑ k ∈ Ij, comm k (k + j) x‖ₑ
        ≤ ∑ k ∈ Ij, ‖comm k (k + j) x‖ₑ := eNorm_sum_le _ _
      _ ≤ ∑ k ∈ Ij, (∫⁻ y, ENNReal.ofReal (φ k (x - y)) ^ r' ∂(μ k)) ^ (1 / r') *
            (∫⁻ y, ‖ψ (k + j) x - ψ (k + j) (x - y)‖ₑ ^ r ∂(μ k)) ^ (1 / r) :=
          Finset.sum_le_sum hterm
      _ ≤ U x * V x := by
          simpa only [U, V] using ENNReal.inner_le_Lp_mul_Lq Ij
            (fun k ↦ (∫⁻ y, ENNReal.ofReal (φ k (x - y)) ^ r' ∂(μ k)) ^ (1 / r'))
            (fun k ↦ (∫⁻ y, ‖ψ (k + j) x - ψ (k + j) (x - y)‖ₑ ^ r ∂(μ k)) ^ (1 / r)) hrc
          |>.trans_eq (by
            congr 1 <;> [congr 1; congr 1] <;> refine Finset.sum_congr rfl fun k _ ↦ by
              rw [← ENNReal.rpow_mul, one_div_mul_cancel, ENNReal.rpow_one]; positivity)
  have hU_meas : AEMeasurable U m :=
    (aemeasurable_sum_ennreal Ij fun k hk ↦
      ((((hφ_meas k (Finset.mem_filter.mp hk).1).comp measurable_sub).ennreal_ofReal.pow_const
        r').lintegral_prod_right').aemeasurable).pow_const _
  have hV_meas : AEMeasurable V m :=
    (aemeasurable_sum_ennreal Ij fun k hk ↦
      ((((hψ_meas (k + j) (Finset.mem_filter.mp hk).2).comp measurable_fst).sub
        ((hψ_meas (k + j) (Finset.mem_filter.mp hk).2).comp
          measurable_sub)).eNorm.pow_const r).lintegral_prod_right'.aemeasurable).pow_const _
  have hU_bound : eLpNorm U (ENNReal.ofReal r) m ≤ radonSumConst μ m I (r - 1) ^ ((r - 1) / r) *
      eLpNorm (fun x ↦ ∑ k ∈ I, ENNReal.ofReal (f k x)) (ENNReal.ofReal r) m := by
    let g : ℤ → G → ℝ := fun k x ↦ φ k x ^ r'
    have hgm : ∀ k ∈ I, AEStronglyMeasurable (g k) m := fun k hk ↦
      ((hφ_meas k hk).pow_const r').aestronglyMeasurable
    have hg0 : ∀ k ∈ I, ∀ x, 0 ≤ g k x := fun k hk x ↦ Real.rpow_nonneg (hφ0 k hk x) _
    have hr_eq : (r - 1) * r' = r := by dsimp only [r']; field_simp
    have hφ_sum_meas : AEStronglyMeasurable (fun x ↦ ∑ k ∈ I, ENNReal.ofReal (φ k x)) m :=
      (aemeasurable_sum_ennreal I fun k hk ↦
        (hφ_meas k hk).ennreal_ofReal.aemeasurable).aestronglyMeasurable
    have hf_sum_meas : AEStronglyMeasurable (fun x ↦ ∑ k ∈ I, ENNReal.ofReal (f k x)) m :=
      (aemeasurable_sum_ennreal I fun k hk ↦
        (hfm k hk).aemeasurable.ennreal_ofReal).aestronglyMeasurable
    have hg_sum_meas : AEStronglyMeasurable (fun x ↦ ∑ k ∈ I, ‖(g k x : ℂ)‖ₑ) m :=
      (aemeasurable_sum_ennreal I fun k hk ↦
        (Complex.continuous_ofReal.comp_aestronglyMeasurable (hgm k hk)).eNorm).aestronglyMeasurable
    have hsum_g_fin : eLpNorm (fun x ↦ ∑ k ∈ I, ‖(g k x : ℂ)‖ₑ) (ENNReal.ofReal (r - 1)) m ≤
        eLpNorm (fun x ↦ ∑ k ∈ I, ENNReal.ofReal (f k x)) (ENNReal.ofReal r) m ^ (r / (r - 1)) := by
      have hφ_sum_ae : (fun x ↦ ∑ k ∈ I, ENNReal.ofReal (φ k x)) =ᵐ[m]
          fun x ↦ ∑ k ∈ I, ENNReal.ofReal (f k x) :=
        (I.eventually_all.mpr hφ_ae).mono fun x hx ↦ Finset.sum_congr rfl fun k hk ↦ by
          have hre := congrArg Complex.re (hx k hk); dsimp only [Complex.ofReal_re] at hre; rw [hre]
      have hle_pt : ∀ x, ‖∑ k ∈ I, ‖(g k x : ℂ)‖ₑ‖ₑ ≤ ‖(∑ k ∈ I, ENNReal.ofReal (φ k x)) ^ r'‖ₑ :=
        fun x ↦ by
          rw [eNorm_eq_self, eNorm_eq_self]
          calc ∑ k ∈ I, ‖(g k x : ℂ)‖ₑ
              = ∑ k ∈ I, ENNReal.ofReal (φ k x) ^ r' := Finset.sum_congr rfl fun k hk ↦ by
                rw [enorm_complex_ofReal_of_nonneg (hg0 k hk x),
                  ENNReal.ofReal_rpow_of_nonneg (hφ0 k hk x) hr'_pos.le]
            _ ≤ (∑ k ∈ I, ENNReal.ofReal (φ k x)) ^ r' :=
                ennreal_sum_rpow_le_rpow_sum I hr'_gt_one.le _
      calc eLpNorm (fun x ↦ ∑ k ∈ I, ‖(g k x : ℂ)‖ₑ) (ENNReal.ofReal (r - 1)) m
          ≤ eLpNorm (fun x ↦ (∑ k ∈ I, ENNReal.ofReal (φ k x)) ^ r')
              (ENNReal.ofReal (r - 1)) m := eLpNorm_mono_eNorm hg_sum_meas hle_pt
        _ = (∫⁻ x, (∑ k ∈ I, ENNReal.ofReal (φ k x)) ^ r ∂m) ^ (1 / (r - 1)) := by
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr1_pos).ne'
                ENNReal.ofReal_ne_top (hφ_sum_meas.aemeasurable.pow_const r').aestronglyMeasurable,
              ENNReal.toReal_ofReal hr1_pos.le]
            congr 1; exact lintegral_congr fun x ↦ by
              rw [eNorm_eq_self, ← ENNReal.rpow_mul, mul_comm r', hr_eq]
        _ = (∫⁻ x, (∑ k ∈ I, ENNReal.ofReal (f k x)) ^ r ∂m) ^ (1 / (r - 1)) := by
            congr 1; exact lintegral_congr_ae (hφ_sum_ae.mono fun x hx ↦ congrArg (· ^ r) hx)
        _ = eLpNorm (fun x ↦ ∑ k ∈ I, ENNReal.ofReal (f k x)) (ENNReal.ofReal r) m ^
              (r / (r - 1)) := by
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr_pos).ne'
                ENNReal.ofReal_ne_top hf_sum_meas,
              ENNReal.toReal_ofReal hr_pos.le, ← ENNReal.rpow_mul]
            simp only [eNorm_eq_self, one_div_mul_eq_div]
            rw [show (1 / (r - 1)) = r / (r - 1) / r by field_simp]
    have hsum_g_lt : eLpNorm (fun x ↦ ∑ k ∈ I, ‖(g k x : ℂ)‖ₑ) (ENNReal.ofReal (r - 1)) m < ∞ :=
      hsum_g_fin.trans_lt (ENNReal.rpow_lt_top_of_nonneg (by positivity) hf_fin.ne)
    have hmem_g : ∀ k ∈ I, MemLp (fun x ↦ (g k x : ℂ)) (ENNReal.ofReal (r - 1)) m := fun k hk ↦ by
      have hgcm := Complex.continuous_ofReal.comp_aestronglyMeasurable (hgm k hk)
      exact (eLpNorm_mono_eNorm hgcm fun x ↦ by
        simpa [eNorm_eq_self] using
          Finset.single_le_sum (f := fun n ↦ ‖(g n x : ℂ)‖ₑ) (fun _ _ ↦ zero_le) hk).trans_lt
        hsum_g_lt
    have hae_g_int : ∀ᵐ x ∂m, ∀ k ∈ Ij, Integrable (fun y ↦ (g k (x - y) : ℂ)) (μ k) :=
      Ij.eventually_all.mpr fun k hk ↦
        ae_integrable_translate_of_memLp hr1_ge_one ENNReal.ofReal_ne_top
          (hmem_g k (Finset.mem_filter.mp hk).1)
    have hU_ae : (fun x ↦ U x ^ r') =ᵐ[m]
        fun x ↦ ‖∑ k ∈ Ij, measureConv (fun y ↦ (g k y : ℂ)) (μ k) x‖ₑ := by
      refine hae_g_int.mono fun x hx ↦ ?_
      dsimp only [U]
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hr'_pos.ne', ENNReal.rpow_one]
      calc ∑ k ∈ Ij, ∫⁻ y, ENNReal.ofReal (φ k (x - y)) ^ r' ∂(μ k)
          = ∑ k ∈ Ij, ‖measureConv (fun y ↦ (g k y : ℂ)) (μ k) x‖ₑ := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hkI : k ∈ I := (Finset.mem_filter.mp hk).1
            have hint : Integrable (fun y ↦ g k (x - y)) (μ k) :=
              (Complex.reCLM.integrable_comp (hx k hk)).congr (ae_of_all _ fun _ ↦ rfl)
            have hm_eq : measureConv (fun y ↦ (g k y : ℂ)) (μ k) x =
                ((∫ y, g k (x - y) ∂(μ k) : ℝ) : ℂ) := by
              rw [measureConv_apply]; exact integral_ofReal
            rw [hm_eq, enorm_complex_ofReal_of_nonneg (integral_nonneg fun y ↦ hg0 k hkI _),
              ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y ↦ hg0 k hkI _)]
            exact lintegral_congr fun y ↦ by
              simp only [g]; rw [ENNReal.ofReal_rpow_of_nonneg (hφ0 k hkI _) hr'_pos.le]
        _ = ‖∑ k ∈ Ij, measureConv (fun y ↦ (g k y : ℂ)) (μ k) x‖ₑ :=
            (enorm_sum_measureConv_of_nonneg Ij
              (fun k hk ↦ hg0 k (Finset.mem_filter.mp hk).1) x).symm
    let g' : ℤ → G → ℂ := fun k x ↦ if k ∈ Ij then (g k x : ℂ) else 0
    have hg'm : ∀ k ∈ I, AEStronglyMeasurable (g' k) m := fun k hk ↦ by
      by_cases hkj : k ∈ Ij
      · simp only [g', hkj, ↓reduceIte]
        exact Complex.continuous_ofReal.comp_aestronglyMeasurable (hgm k hk)
      · simp only [g', hkj, ↓reduceIte]; exact aestronglyMeasurable_const
    have hsum_g'_eq : (fun x ↦ ∑ k ∈ I, measureConv (g' k) (μ k) x) =
        fun x ↦ ∑ k ∈ Ij, measureConv (fun y ↦ (g k y : ℂ)) (μ k) x := by
      ext x
      rw [← Finset.sum_filter_add_sum_filter_not I (fun k ↦ k ∈ Ij)]
      have hsub : I.filter (fun k ↦ k ∈ Ij) = Ij := Finset.ext fun k ↦ by
        simp [Ij]
      have hzero : ∑ k ∈ I.filter (fun k ↦ k ∉ Ij), measureConv (g' k) (μ k) x = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          simp [g', (Finset.mem_filter.mp hk).2]
      rw [hzero, add_zero, hsub]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [g', hk]
    have hg'_sum_meas : AEStronglyMeasurable (fun x ↦ ∑ k ∈ I, ‖g' k x‖ₑ) m :=
      (aemeasurable_sum_ennreal I fun k hk ↦ (hg'm k hk).eNorm).aestronglyMeasurable
    have hg'_le_g : eLpNorm (fun x ↦ ∑ k ∈ I, ‖g' k x‖ₑ) (ENNReal.ofReal (r - 1)) m ≤
        eLpNorm (fun x ↦ ∑ k ∈ I, ‖(g k x : ℂ)‖ₑ) (ENNReal.ofReal (r - 1)) m := by
      refine eLpNorm_mono_eNorm hg'_sum_meas fun x ↦ ?_
      rw [eNorm_eq_self, eNorm_eq_self]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      by_cases hk : k ∈ Ij <;> simp [g', hk]
    have hD_le := eLpNorm_sum_measureConv_le_radonSumConst (μ := μ) I hr1_ge hg'm
      (hg'_le_g.trans_lt hsum_g_lt)
    rw [hsum_g'_eq] at hD_le
    have hD_r := hD_le.trans (mul_le_mul_right (hg'_le_g.trans hsum_g_fin) _)
    have hsum_conv_g_meas : AEStronglyMeasurable
        (fun x ↦ ∑ k ∈ Ij, measureConv (fun y ↦ (g k y : ℂ)) (μ k) x) m :=
      aestronglyMeasurable_sum_fun Ij fun k hk ↦
        aestronglyMeasurable_measureConv
          (Complex.continuous_ofReal.comp_aestronglyMeasurable (hgm k (Finset.mem_filter.mp hk).1))
    calc eLpNorm U (ENNReal.ofReal r) m
        = eLpNorm (fun x ↦ U x ^ r') (ENNReal.ofReal (r - 1)) m ^ (1 / r') := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr_pos).ne'
              ENNReal.ofReal_ne_top hU_meas.aestronglyMeasurable,
            eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr1_pos).ne'
              ENNReal.ofReal_ne_top (hU_meas.pow_const r').aestronglyMeasurable,
            ENNReal.toReal_ofReal hr_pos.le, ENNReal.toReal_ofReal hr1_pos.le, ← ENNReal.rpow_mul,
            show (1 / (r - 1)) * (1 / r') = 1 / r by dsimp only [r']; field_simp]
          congr 1; exact lintegral_congr fun x ↦ by
            rw [eNorm_eq_self, eNorm_eq_self]
            conv_rhs => rw [← ENNReal.rpow_mul, mul_comm r', hr_eq]
      _ = eLpNorm (fun x ↦ ∑ k ∈ Ij, measureConv (fun y ↦ (g k y : ℂ)) (μ k) x)
            (ENNReal.ofReal (r - 1)) m ^ (1 / r') := by
          congr 1
          calc eLpNorm (fun x ↦ U x ^ r') (ENNReal.ofReal (r - 1)) m
              = eLpNorm (fun x ↦ ‖∑ k ∈ Ij, measureConv (fun y ↦ (g k y : ℂ)) (μ k) x‖ₑ)
                  (ENNReal.ofReal (r - 1)) m := eLpNorm_congr_ae hU_ae
            _ = eLpNorm (fun x ↦ ∑ k ∈ Ij, measureConv (fun y ↦ (g k y : ℂ)) (μ k) x)
                  (ENNReal.ofReal (r - 1)) m := eLpNorm_eNorm _ hsum_conv_g_meas
      _ ≤ (radonSumConst μ m I (r - 1) *
            eLpNorm (fun x ↦ ∑ k ∈ I, ENNReal.ofReal (f k x)) (ENNReal.ofReal r) m ^
              (r / (r - 1))) ^ (1 / r') :=
          ENNReal.rpow_le_rpow hD_r (one_div_nonneg.mpr hr'_pos.le)
      _ = radonSumConst μ m I (r - 1) ^ ((r - 1) / r) *
            eLpNorm (fun x ↦ ∑ k ∈ I, ENNReal.ofReal (f k x)) (ENNReal.ofReal r) m := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr'_pos.le), ← ENNReal.rpow_mul,
            show 1 / r' = (r - 1) / r by dsimp only [r']; field_simp,
            show (r / (r - 1)) * ((r - 1) / r) = 1 by field_simp, ENNReal.rpow_one]
  set A_r : ℝ := 2 ^ (1 - 2 / r) * (Real.sqrt (2 * C₀ * Cinf)) ^ (2 / r) *
    lam ^ (-min α β * (j : ℝ) / r)
  have hf_sum_meas : AEStronglyMeasurable (fun x ↦ ∑ n ∈ I, ENNReal.ofReal (f n x)) m :=
    (aemeasurable_sum_ennreal I fun n hn ↦
      (hfm n hn).aemeasurable.ennreal_ofReal).aestronglyMeasurable
  have hV_bound : eLpNorm V (ENNReal.ofReal r) m ≤ ENNReal.ofReal A_r *
      eLpNorm (fun x ↦ ∑ k ∈ I, ENNReal.ofReal (f k x)) (ENNReal.ofReal r) m := by
    have hV_lint : ∫⁻ x, V x ^ r ∂m ≤
        ENNReal.ofReal A_r ^ r * ∫⁻ x, (∑ k ∈ I, ENNReal.ofReal (f k x)) ^ r ∂m := by
      have hterm_lint : ∀ k ∈ Ij, ∫⁻ x, ∫⁻ y,
          ‖ψ (k + j) x - ψ (k + j) (x - y)‖ₑ ^ r ∂(μ k) ∂m ≤
          ENNReal.ofReal A_r ^ r * ∫⁻ x, ENNReal.ofReal (f (k + j) x) ^ r ∂m := fun k hk ↦ by
        have hkjI : k + j ∈ I := (Finset.mem_filter.mp hk).2
        have hprod_ae : (fun p : G × G ↦ ‖ψ (k + j) p.1 - ψ (k + j) (p.1 - p.2)‖ₑ ^ r) =ᵐ[
            m.prod (μ k)]
            fun p : G × G ↦ ‖measureConv (fun z ↦ (f (k + j) z : ℂ)) (μ (k + j)) p.1 -
              measureConv (fun z ↦ (f (k + j) z : ℂ)) (μ (k + j)) (p.1 - p.2)‖ₑ ^ r := by
          have hq1 := (measurePreserving_fst_prob (ν := μ k) (m := m)).quasiMeasurePreserving
            |>.ae_eq_comp (hψ_ae (k + j) hkjI)
          have hq2 := (measurePreserving_sub_prod_prob (ν := μ k) (m := m)).quasiMeasurePreserving
            |>.ae_eq_comp (hψ_ae (k + j) hkjI)
          filter_upwards [hq1, hq2] with p hp1 hp2
          dsimp only [Function.comp_apply] at hp1 hp2; rw [hp1, hp2]
        have hm_meas : Measurable fun p : G × G ↦ ‖ψ (k + j) p.1 - ψ (k + j) (p.1 - p.2)‖ₑ ^ r :=
          (((hψ_meas (k + j) hkjI).comp measurable_fst).sub
            ((hψ_meas (k + j) hkjI).comp measurable_sub)).eNorm.pow_const r
        have hstep1 := eLpNorm_sub_translate_measureConv_le hα hβ hlam hC₀ hCinf hs_pos hs_lac hρ
          hlow hhigh₁ hhigh₂ (lt_add_of_pos_right k hj) hr (hMem (k + j) hkjI)
        have hstep1_r := ENNReal.rpow_le_rpow hstep1 hr_pos.le
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr_pos).ne'
            ENNReal.ofReal_ne_top (aestronglyMeasurable_sub_translate_measureConv
              (hMem (k + j) hkjI).aestronglyMeasurable),
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr_pos).ne'
            ENNReal.ofReal_ne_top (hMem (k + j) hkjI).aestronglyMeasurable,
          ENNReal.toReal_ofReal hr_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one, ENNReal.rpow_one] at hstep1_r
        have hgap : (k + j - k : ℤ) = j := by ring
        rw [hgap] at hstep1_r
        calc ∫⁻ x, ∫⁻ y, ‖ψ (k + j) x - ψ (k + j) (x - y)‖ₑ ^ r ∂(μ k) ∂m
            = ∫⁻ p : G × G, ‖ψ (k + j) p.1 - ψ (k + j) (p.1 - p.2)‖ₑ ^ r ∂(m.prod (μ k)) :=
              (lintegral_prod _ hm_meas.aemeasurable).symm
          _ = ∫⁻ p : G × G, ‖measureConv (fun z ↦ (f (k + j) z : ℂ)) (μ (k + j)) p.1 -
                measureConv (fun z ↦ (f (k + j) z : ℂ)) (μ (k + j)) (p.1 - p.2)‖ₑ ^ r
                ∂(m.prod (μ k)) := lintegral_congr_ae hprod_ae
          _ ≤ ENNReal.ofReal A_r ^ r * ∫⁻ x, ‖(f (k + j) x : ℂ)‖ₑ ^ r ∂m := hstep1_r
          _ = ENNReal.ofReal A_r ^ r * ∫⁻ x, ENNReal.ofReal (f (k + j) x) ^ r ∂m := by
              congr 1; exact lintegral_congr fun x ↦ by
                rw [enorm_complex_ofReal_of_nonneg (hf0 (k + j) hkjI x)]
      have hm_sum : ∀ k ∈ Ij, AEMeasurable (fun x ↦
          ∫⁻ y, ‖ψ (k + j) x - ψ (k + j) (x - y)‖ₑ ^ r ∂(μ k)) m := fun k hk ↦ by
        have hkjI : k + j ∈ I := (Finset.mem_filter.mp hk).2
        exact ((((hψ_meas (k + j) hkjI).comp measurable_fst).sub
          ((hψ_meas (k + j) hkjI).comp measurable_sub)).eNorm.pow_const r).lintegral_prod_right'
          |>.aemeasurable
      have hVr_eq : ∀ x, V x ^ r = ∑ k ∈ Ij,
          ∫⁻ y, ‖ψ (k + j) x - ψ (k + j) (x - y)‖ₑ ^ r ∂(μ k) := fun x ↦ by
        dsimp only [V]; rw [← ENNReal.rpow_mul, one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one]
      simp_rw [hVr_eq]
      rw [lintegral_finset_sum_fun Ij hm_sum]
      calc ∑ k ∈ Ij, ∫⁻ x, ∫⁻ y, ‖ψ (k + j) x - ψ (k + j) (x - y)‖ₑ ^ r ∂(μ k) ∂m
          ≤ ∑ k ∈ Ij, ENNReal.ofReal A_r ^ r * ∫⁻ x, ENNReal.ofReal (f (k + j) x) ^ r ∂m :=
            Finset.sum_le_sum hterm_lint
        _ = ENNReal.ofReal A_r ^ r * ∑ k ∈ Ij, ∫⁻ x, ENNReal.ofReal (f (k + j) x) ^ r ∂m := by
            rw [Finset.mul_sum]
        _ ≤ ENNReal.ofReal A_r ^ r * ∑ n ∈ I, ∫⁻ x, ENNReal.ofReal (f n x) ^ r ∂m := by
            refine mul_le_mul_right ?_ _
            calc ∑ k ∈ Ij, ∫⁻ x, ENNReal.ofReal (f (k + j) x) ^ r ∂m
                = ∑ n ∈ Ij.image (· + j), ∫⁻ x, ENNReal.ofReal (f n x) ^ r ∂m :=
                  (Finset.sum_image (f := fun n ↦ ∫⁻ x, ENNReal.ofReal (f n x) ^ r ∂m)
                    fun _ _ _ _ h ↦ add_right_cancel h).symm
              _ ≤ ∑ n ∈ I, ∫⁻ x, ENNReal.ofReal (f n x) ^ r ∂m :=
                  Finset.sum_le_sum_of_subset fun n hn ↦ by
                    rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩
                    exact (Finset.mem_filter.mp hk).2
        _ = ENNReal.ofReal A_r ^ r * ∫⁻ x, ∑ n ∈ I, ENNReal.ofReal (f n x) ^ r ∂m := by
            rw [← lintegral_finset_sum_fun I fun n hn ↦
              ((hfm n hn).aemeasurable.ennreal_ofReal.pow_const r)]
        _ ≤ ENNReal.ofReal A_r ^ r * ∫⁻ x, (∑ n ∈ I, ENNReal.ofReal (f n x)) ^ r ∂m :=
            mul_le_mul_right
              (lintegral_mono fun x ↦ ennreal_sum_rpow_le_rpow_sum I (by linarith) _) _
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr_pos).ne'
        ENNReal.ofReal_ne_top hV_meas.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr_pos).ne'
        ENNReal.ofReal_ne_top hf_sum_meas,
      ENNReal.toReal_ofReal hr_pos.le]
    simp only [eNorm_eq_self]
    refine (ENNReal.rpow_le_rpow hV_lint (one_div_nonneg.mpr hr_pos.le)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr_pos.le), ← ENNReal.rpow_mul,
      mul_one_div_cancel hr_pos.ne', ENNReal.rpow_one]
  have h22 : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have hsum_meas : AEStronglyMeasurable (fun x ↦ ∑ k ∈ Ij, comm k (k + j) x) m :=
    aestronglyMeasurable_sum_fun Ij fun k hk ↦
      ((aestronglyMeasurable_measureConv
          (hMem k (Finset.mem_filter.mp hk).1).aestronglyMeasurable).mul
        (aestronglyMeasurable_measureConv
          (hMem (k + j) (Finset.mem_filter.mp hk).2).aestronglyMeasurable)).sub
        (aestronglyMeasurable_measureConv (hMem_prod k hk).aestronglyMeasurable)
  have hUV_lint : ∫⁻ x, (U x * V x) ^ (r / 2) ∂m ≤
      (∫⁻ x, U x ^ r ∂m) ^ (1 / 2 : ℝ) * (∫⁻ x, V x ^ r ∂m) ^ (1 / 2 : ℝ) := by
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ h2r_pos.le]
    calc ∫⁻ x, U x ^ (r / 2) * V x ^ (r / 2) ∂m
        ≤ (∫⁻ x, (U x ^ (r / 2)) ^ (2 : ℝ) ∂m) ^ (1 / 2 : ℝ) *
            (∫⁻ x, (V x ^ (r / 2)) ^ (2 : ℝ) ∂m) ^ (1 / 2 : ℝ) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq m h22 (hU_meas.pow_const _) (hV_meas.pow_const _)
      _ = (∫⁻ x, U x ^ r ∂m) ^ (1 / 2 : ℝ) * (∫⁻ x, V x ^ r ∂m) ^ (1 / 2 : ℝ) := by
          simp_rw [← ENNReal.rpow_mul, show (r / 2) * (2 : ℝ) = r by ring]
  have hUV_rpow := ENNReal.rpow_le_rpow hUV_lint (one_div_nonneg.mpr h2r_pos.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr h2r_pos.le), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * (1 / (r / 2)) = 1 / r by field_simp] at hUV_rpow
  calc eLpNorm (fun x ↦ ∑ k ∈ Ij, comm k (k + j) x) (ENNReal.ofReal (r / 2)) m
      = (∫⁻ x, ‖∑ k ∈ Ij, comm k (k + j) x‖ₑ ^ (r / 2) ∂m) ^ (1 / (r / 2)) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr h2r_pos).ne'
            ENNReal.ofReal_ne_top hsum_meas, ENNReal.toReal_ofReal h2r_pos.le]
    _ ≤ (∫⁻ x, (U x * V x) ^ (r / 2) ∂m) ^ (1 / (r / 2)) :=
        ENNReal.rpow_le_rpow (lintegral_mono_ae (hcomm_ae.mono fun x hx ↦
          ENNReal.rpow_le_rpow hx h2r_pos.le)) (one_div_nonneg.mpr h2r_pos.le)
    _ ≤ eLpNorm U (ENNReal.ofReal r) m * eLpNorm V (ENNReal.ofReal r) m := by
        refine hUV_rpow.trans_eq ?_
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr_pos).ne'
            ENNReal.ofReal_ne_top hU_meas.aestronglyMeasurable,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr_pos).ne'
            ENNReal.ofReal_ne_top hV_meas.aestronglyMeasurable,
          ENNReal.toReal_ofReal hr_pos.le]
        simp only [eNorm_eq_self]
    _ ≤ (radonSumConst μ m I (r - 1) ^ ((r - 1) / r) *
            eLpNorm (fun x ↦ ∑ k ∈ I, ENNReal.ofReal (f k x)) (ENNReal.ofReal r) m) *
          (ENNReal.ofReal A_r *
            eLpNorm (fun x ↦ ∑ k ∈ I, ENNReal.ofReal (f k x)) (ENNReal.ofReal r) m) :=
        mul_le_mul' hU_bound hV_bound
    _ = ENNReal.ofReal A_r * radonSumConst μ m I (r - 1) ^ ((r - 1) / r) *
          eLpNorm (fun x ↦ ∑ k ∈ I, ENNReal.ofReal (f k x)) (ENNReal.ofReal r) m ^ (2 : ℝ) := by
        rw [ENNReal.rpow_two]; ring

/-- **Total commutator bound (Step 2)**: summing `eLpNorm_commutator_gap_le` over all positive
index gaps `j = n - k ≥ 1` yields the `L^{r/2}` bound with constant
`L_r = 2^(1 - 2/r) (2 C₀ Cinf)^(1/r) / (lam^(min α β / r) - 1)`. -/
theorem eLpNorm_commutator_sum_le
    [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G] [BorelSpace G]
    [MeasurableSub₂ G]
    {m : Measure G} [SFinite m] [m.IsAddRightInvariant] [m.InnerRegularCompactLTTop]
    [IsLocallyFiniteMeasure m] {μ : ℤ → Measure G}
    [∀ n, IsProbabilityMeasure (μ n)] [∀ n, (μ n).InnerRegular]
    {s : ℤ → ℝ} {ρ : PontryaginDual (Multiplicative G) → ℝ} {α β lam C₀ Cinf r : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hlam : 1 < lam) (hC₀ : 0 < C₀) (hCinf : 0 < Cinf)
    (hs_pos : ∀ n, 0 < s n) (hs_lac : ∀ n, lam * s n ≤ s (n + 1)) (hρ : ∀ χ, 0 ≤ ρ χ)
    (hlow : ∀ n χ, ‖1 - measureFourier (μ n) χ‖ ≤ C₀ * min 1 ((s n * ρ χ) ^ α))
    (hhigh₁ : ∀ n χ, ‖measureFourier (μ n) χ‖ ≤ Cinf)
    (hhigh₂ : ∀ n χ, (s n * ρ χ) ^ β * ‖measureFourier (μ n) χ‖ ≤ Cinf)
    (I : Finset ℤ) (hr : 2 ≤ r) {f : ℤ → G → ℝ}
    (hfm : ∀ n ∈ I, AEStronglyMeasurable (f n) m) (hf0 : ∀ n ∈ I, ∀ x, 0 ≤ f n x)
    (hf_fin : eLpNorm (fun x ↦ ∑ n ∈ I, ENNReal.ofReal (f n x)) (ENNReal.ofReal r) m < ∞) :
    let comm : ℤ → ℤ → G → ℂ := fun k n x ↦
      measureConv (fun y ↦ (f k y : ℂ)) (μ k) x *
        measureConv (fun y ↦ (f n y : ℂ)) (μ n) x -
      measureConv (fun y ↦ (f k y : ℂ) * measureConv (fun z ↦ (f n z : ℂ)) (μ n) y) (μ k) x
    eLpNorm (fun x ↦ ∑ k ∈ I, ∑ n ∈ I.filter (k < ·), comm k n x) (ENNReal.ofReal (r / 2)) m ≤
      ENNReal.ofReal (2 ^ (1 - 2 / r) * (Real.sqrt (2 * C₀ * Cinf)) ^ (2 / r) /
        (lam ^ (min α β / r) - 1)) *
        radonSumConst μ m I (r - 1) ^ ((r - 1) / r) *
        eLpNorm (fun x ↦ ∑ k ∈ I, ENNReal.ofReal (f k x)) (ENNReal.ofReal r) m ^ (2 : ℝ) := by
  intro comm
  by_cases hI : I.Nonempty
  · set a : ℤ := I.min' hI
    set b : ℤ := I.max' hI
    set N : ℕ := (b - a).toNat
    have hsplit : ∀ x, (∑ k ∈ I, ∑ n ∈ I.filter (k < ·), comm k n x) =
        ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ I.filter (fun k ↦ k + (j : ℤ) ∈ I),
          comm k (k + (j : ℤ)) x := fun x ↦ by
      have hinner : ∀ k ∈ I, (∑ n ∈ I.filter (k < ·), comm k n x) =
          ∑ j ∈ (Finset.Icc 1 N).filter (fun j : ℕ ↦ k + (j : ℤ) ∈ I),
            comm k (k + (j : ℤ)) x := by
        intro k hk
        refine Finset.sum_bij (fun n _ ↦ (n - k).toNat) ?_ ?_ ?_ ?_
        · intro n hn
          rw [Finset.mem_filter] at hn ⊢
          have hk_ge : a ≤ k := I.min'_le k hk
          have hn_le : n ≤ b := I.le_max' n hn.1
          have hpos : 0 < n - k := sub_pos.mpr hn.2
          have hle : n - k ≤ b - a := sub_le_sub hn_le hk_ge
          refine ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
          · exact Int.lt_toNat.mpr (by omega)
          · exact Int.toNat_le.mpr (hle.trans (Int.self_le_toNat _))
          · rw [Int.toNat_of_nonneg hpos.le, add_sub_cancel]; exact hn.1
        · intro n₁ hn₁ n₂ hn₂ heq
          rw [Finset.mem_filter] at hn₁ hn₂
          have h1 : ((n₁ - k).toNat : ℤ) = n₁ - k := Int.toNat_of_nonneg (sub_pos.mpr hn₁.2).le
          have h2 : ((n₂ - k).toNat : ℤ) = n₂ - k := Int.toNat_of_nonneg (sub_pos.mpr hn₂.2).le
          linarith [congrArg Int.ofNat heq]
        · intro j hj
          rw [Finset.mem_filter] at hj
          refine ⟨k + (j : ℤ), Finset.mem_filter.mpr ⟨hj.2, ?_⟩, ?_⟩
          · have : (1 : ℕ) ≤ j := (Finset.mem_Icc.mp hj.1).1
            omega
          · simp
        · intro n hn
          rw [Finset.mem_filter] at hn
          have h1 : ((n - k).toNat : ℤ) = n - k := Int.toNat_of_nonneg (sub_pos.mpr hn.2).le
          rw [h1, add_sub_cancel]
      rw [Finset.sum_congr rfl hinner]
      have hfilt : ∀ k : ℤ,
          (∑ j ∈ (Finset.Icc 1 N).filter (fun j : ℕ ↦ k + (j : ℤ) ∈ I),
            comm k (k + (j : ℤ)) x) =
          ∑ j ∈ Finset.Icc 1 N, if k + (j : ℤ) ∈ I then comm k (k + (j : ℤ)) x else 0 :=
        fun k ↦ Finset.sum_filter (p := fun j : ℕ ↦ k + (j : ℤ) ∈ I) _
      simp_rw [hfilt]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_filter (p := fun k : ℤ ↦ k + (j : ℤ) ∈ I)]
    have h2r_ge_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (r / 2) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
    have hr_pos : 0 < r := by linarith
    set κ : ℝ := min α β
    have hκ : 0 < κ := lt_min hα hβ
    set q : ℝ := lam ^ (-κ / r)
    have hq_pos : 0 < q := Real.rpow_pos_of_pos (by linarith) _
    have hq_lt_one : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hlam (div_neg_of_neg_of_pos
      (neg_lt_zero.mpr hκ) hr_pos)
    set A_0 : ℝ := 2 ^ (1 - 2 / r) * (Real.sqrt (2 * C₀ * Cinf)) ^ (2 / r)
    have hA_0 : 0 ≤ A_0 := by positivity
    have hgeom : ∑ j ∈ Finset.Icc 1 N, q ^ j ≤ 1 / (lam ^ (κ / r) - 1) := by
      have hlamκ : 1 < lam ^ (κ / r) := Real.one_lt_rpow hlam (div_pos hκ hr_pos)
      have hq_inv : q⁻¹ = lam ^ (κ / r) := by
        dsimp only [q]
        rw [← Real.rpow_neg (by linarith), show -(-κ / r) = κ / r by ring]
      have hsum_le : ∑ j ∈ Finset.Icc 1 N, q ^ j ≤ q / (1 - q) := by
        calc ∑ j ∈ Finset.Icc 1 N, q ^ j
            = ∑ j ∈ Finset.range N, q * q ^ j := by
              rw [show Finset.Icc 1 N = Finset.Ico (0 + 1) (N + 1) from rfl,
                ← Finset.sum_Ico_add' (fun j ↦ q ^ j) 0 N 1, Nat.Ico_zero_eq_range]
              exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']
          _ = q * ∑ j ∈ Finset.range N, q ^ j := (Finset.mul_sum _ _ _).symm
          _ ≤ q * (1 - q)⁻¹ := by
              refine mul_le_mul_of_nonneg_left ?_ hq_pos.le
              rw [geom_sum_eq hq_lt_one.ne, show (q ^ N - 1) / (q - 1) = (1 - q ^ N) / (1 - q) by
                have : q - 1 ≠ 0 := sub_ne_zero.mpr hq_lt_one.ne
                field_simp; ring, inv_eq_one_div]
              exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hq_pos.le N))
                (sub_pos.mpr hq_lt_one).le
          _ = q / (1 - q) := div_eq_mul_inv q (1 - q)
      refine hsum_le.trans_eq ?_
      rw [show q / (1 - q) = 1 / (q⁻¹ - 1) by
        have hq0 : q ≠ 0 := hq_pos.ne'
        have hq1 : 1 - q ≠ 0 := sub_ne_zero.mpr hq_lt_one.ne'
        field_simp, hq_inv]
    calc eLpNorm (fun x ↦ ∑ k ∈ I, ∑ n ∈ I.filter (k < ·), comm k n x) (ENNReal.ofReal (r / 2)) m
        = eLpNorm (∑ j ∈ Finset.Icc 1 N, fun x ↦ ∑ k ∈ I.filter (fun k ↦ k + (j : ℤ) ∈ I),
            comm k (k + (j : ℤ)) x) (ENNReal.ofReal (r / 2)) m := by
          congr 1; ext x; rw [hsplit x, Finset.sum_apply]
      _ ≤ ∑ j ∈ Finset.Icc 1 N,
            eLpNorm (fun x ↦ ∑ k ∈ I.filter (fun k ↦ k + (j : ℤ) ∈ I), comm k (k + (j : ℤ)) x)
              (ENNReal.ofReal (r / 2)) m := eLpNorm_sum_le h2r_ge_one
      _ ≤ ∑ j ∈ Finset.Icc 1 N, (ENNReal.ofReal (A_0 * q ^ j) *
            radonSumConst μ m I (r - 1) ^ ((r - 1) / r) *
            eLpNorm (fun x ↦ ∑ k ∈ I, ENNReal.ofReal (f k x)) (ENNReal.ofReal r) m ^ (2 : ℝ)) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_pos : (0 : ℤ) < j := by
            have := (Finset.mem_Icc.mp hj).1; omega
          have hgap := eLpNorm_commutator_gap_le hα hβ hlam hC₀ hCinf hs_pos hs_lac hρ
            hlow hhigh₁ hhigh₂ I hr hfm hf0 hf_fin hj_pos
          refine hgap.trans_eq ?_
          congr 3
          dsimp only [A_0, q]
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
          congr 1
          dsimp only [κ]
          simp only [Int.cast_natCast]
          ring
      _ = (∑ j ∈ Finset.Icc 1 N, ENNReal.ofReal (A_0 * q ^ j)) *
            radonSumConst μ m I (r - 1) ^ ((r - 1) / r) *
            eLpNorm (fun x ↦ ∑ k ∈ I, ENNReal.ofReal (f k x)) (ENNReal.ofReal r) m ^ (2 : ℝ) := by
          simp_rw [← Finset.sum_mul]
      _ ≤ ENNReal.ofReal (A_0 / (lam ^ (κ / r) - 1)) *
            radonSumConst μ m I (r - 1) ^ ((r - 1) / r) *
            eLpNorm (fun x ↦ ∑ k ∈ I, ENNReal.ofReal (f k x)) (ENNReal.ofReal r) m ^ (2 : ℝ) := by
          refine mul_le_mul_left (mul_le_mul_left ?_ _) _
          rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg hA_0 (pow_nonneg hq_pos.le j)),
            ← Finset.mul_sum, div_eq_mul_inv]
          rw [one_div] at hgeom
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hgeom hA_0)
  · rw [Finset.not_nonempty_iff_eq_empty] at hI
    subst hI
    simp

end CommutatorBounds

end

end MeasureTheory
