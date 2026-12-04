module

public import PaperLib.MeasureTheory.OptimalTransport.EmpiricalWassersteinConcentration
public import PaperLib.MeasureTheory.OptimalTransport.FournierGuillinConcentration
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import PaperLib.MeasureTheory.OptimalTransport.FournierSmallTail

/-!
# Full Fournier–Guillin Empirical $W_1$ Concentration under Light Tails

This module combines the small-deviation multiscale tail bound from
`PaperLib.MeasureTheory.OptimalTransport.FournierSmallTail` with direct norm-average
Chernoff estimates and `MeasureTheory.wassersteinEDist_empirical_exp_tail` for `x > 1` to obtain
the uniform Fournier–Guillin $1$-Wasserstein concentration theorem
(`PaperLib.MeasureTheory.fournierGuillin_wassersteinEDist_one_tail_aux`).
-/

public section

noncomputable section

open MeasureTheory Filter Function ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace PaperLib.MeasureTheory

private lemma lightTail_moment_one_lt_top {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    (P : Measure E) [IsProbabilityMeasure P] {a γ A : ℝ} (ha : 1 < a) (hγ : 0 < γ)
    (hlight : ∫⁻ u, ENNReal.ofReal (Real.exp (γ * ‖u‖ ^ a)) ∂P ≤ ENNReal.ofReal A) :
    ∫⁻ u, ENNReal.ofReal ‖u‖ ∂P < ⊤ := by
  have hpt : ∀ u : E, ENNReal.ofReal ‖u‖ ≤
      1 + ENNReal.ofReal (1 / γ) * ENNReal.ofReal (Real.exp (γ * ‖u‖ ^ a)) := fun u ↦ by
    by_cases hu : ‖u‖ ≤ 1
    · exact (ENNReal.ofReal_le_ofReal hu).trans (ENNReal.ofReal_one ▸ le_self_add)
    · push Not at hu
      have hpow : ‖u‖ ≤ ‖u‖ ^ a := Real.self_le_rpow_of_one_le hu.le ha.le
      have hexp : γ * ‖u‖ ≤ Real.exp (γ * ‖u‖ ^ a) := by
        have := Real.add_one_le_exp (γ * ‖u‖ ^ a)
        nlinarith [hγ, hpow]
      have hdiv : ‖u‖ ≤ (1 / γ) * Real.exp (γ * ‖u‖ ^ a) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hγ]; linarith [mul_comm ‖u‖ γ]
      refine (ENNReal.ofReal_le_ofReal hdiv).trans ?_
      rw [ENNReal.ofReal_mul (by positivity)]
      exact le_add_self
  calc ∫⁻ u, ENNReal.ofReal ‖u‖ ∂P
      ≤ ∫⁻ u, (1 + ENNReal.ofReal (1 / γ) * ENNReal.ofReal (Real.exp (γ * ‖u‖ ^ a))) ∂P :=
        lintegral_mono hpt
    _ = 1 + ENNReal.ofReal (1 / γ) * ∫⁻ u, ENNReal.ofReal (Real.exp (γ * ‖u‖ ^ a)) ∂P := by
        have hmeas : Measurable (fun u : E ↦ ENNReal.ofReal (Real.exp (γ * ‖u‖ ^ a))) :=
          ENNReal.measurable_ofReal.comp
            (Real.measurable_exp.comp (measurable_const.mul (measurable_norm.pow_const a)))
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ hmeas]
    _ ≤ 1 + ENNReal.ofReal (1 / γ) * ENNReal.ofReal A :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hlight zero_le)
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩

private lemma wassersteinEDist_one_le_mean_norms {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {N : ℕ} (hN : 1 ≤ N) (ξ : Fin N → EuclideanSpace ℝ (Fin d))
    (M₁ : ℝ) (hM₁ : ∫⁻ u, ENNReal.ofReal ‖u‖ ∂P ≤ ENNReal.ofReal M₁) :
    TauCeti.wassersteinEDist 1 P (uniformProbMeasure ξ) ≤
      ENNReal.ofReal M₁ + ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖ξ i‖) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have := isProbabilityMeasure_uniformProbMeasure ξ
  have h1_ge : (1 : ℝ≥0∞) ≤ 1 := le_rfl
  have htri : TauCeti.wassersteinEDist 1 P (uniformProbMeasure ξ) ≤
      TauCeti.wassersteinEDist 1 P (Measure.dirac 0) +
        TauCeti.wassersteinEDist 1 (Measure.dirac 0) (uniformProbMeasure ξ) :=
    TauCeti.wassersteinEDist_triangle measurable_edist h1_ge P (Measure.dirac 0) _
  have hed0 : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦
      edist (0 : EuclideanSpace ℝ (Fin d)) y :=
    measurable_edist.comp (measurable_const.prodMk measurable_id)
  have hleft : TauCeti.wassersteinEDist 1 P (Measure.dirac 0) ≤ ENNReal.ofReal M₁ := by
    rw [TauCeti.wassersteinEDist_comm measurable_edist,
      TauCeti.wassersteinEDist_dirac_left measurable_edist 1,
      eLpNorm_one_eq_lintegral_eNorm hed0.aestronglyMeasurable]
    have heq : (∫⁻ u, ‖edist (0 : EuclideanSpace ℝ (Fin d)) u‖ₑ ∂P) =
        ∫⁻ u, ENNReal.ofReal ‖u‖ ∂P :=
      lintegral_congr fun u ↦ by simp [edist_dist, dist_zero_left]
    rw [heq]; exact hM₁
  have hright : TauCeti.wassersteinEDist 1 (Measure.dirac 0) (uniformProbMeasure ξ) ≤
      ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖ξ i‖) := by
    rw [TauCeti.wassersteinEDist_dirac_left measurable_edist 1,
      eLpNorm_one_eq_lintegral_eNorm hed0.aestronglyMeasurable]
    have heq : (∫⁻ u, ‖edist (0 : EuclideanSpace ℝ (Fin d)) u‖ₑ ∂uniformProbMeasure ξ) =
        ∫⁻ u, ENNReal.ofReal ‖u‖ ∂uniformProbMeasure ξ :=
      lintegral_congr fun u ↦ by simp [edist_dist, dist_zero_left]
    have hcard : (Fintype.card (Fin N) : ℝ) = (N : ℝ) := by simp
    rw [heq, uniformProbMeasure_def, lintegral_finiteProbMeasure, hcard]
    simp_rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ by positivity), Finset.mul_sum]
  exact htri.trans (add_le_add hleft hright)

private lemma large_deviation_prob_le {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] {a γ A : ℝ}
    (ha : 1 < a) (hγ : 0 < γ) (hA : 0 < A)
    (hlight : ∫⁻ u, ENNReal.ofReal (Real.exp (γ * ‖u‖ ^ a)) ∂P ≤ ENNReal.ofReal A) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ (N : ℕ), 1 ≤ N → ∀ (x : ℝ), 1 < x →
      (Measure.pi fun _ : Fin N ↦ P)
        {ξ : Fin N → EuclideanSpace ℝ (Fin d) |
          ENNReal.ofReal x ≤ TauCeti.wassersteinEDist 1 P (uniformProbMeasure ξ)} ≤
        ENNReal.ofReal (C₁ * Real.exp (-C₂ * (N : ℝ) * x ^ a)) := by
  have hm1_lt : ∫⁻ u, ENNReal.ofReal ‖u‖ ∂P < ⊤ := lightTail_moment_one_lt_top P ha hγ hlight
  let M₁ : ℝ := (∫⁻ u, ENNReal.ofReal ‖u‖ ∂P).toReal
  have hM₁_eq : ∫⁻ u, ENNReal.ofReal ‖u‖ ∂P = ENNReal.ofReal M₁ :=
    (ENNReal.ofReal_toReal hm1_lt.ne).symm
  have hM₁_nn : 0 ≤ M₁ := ENNReal.toReal_nonneg
  let α : ℝ := γ / (4 : ℝ) ^ (a - 1)
  have hα_pos : 0 < α := by positivity
  let T₀ : ℝ := max 1 (((4 / α) * Real.log (A + 2)) ^ (1 / a))
  have hT₀_ge1 : 1 ≤ T₀ := le_max_left _ _
  let X₀ : ℝ := max 2 (2 * M₁ + 2 * T₀)
  have hX₀_ge2 : 2 ≤ X₀ := le_max_left _ _
  have hX₀_pos : 0 < X₀ := by linarith
  obtain ⟨C₁₀, hC₁₀_pos, C₂₀, hC₂₀_pos, htail_small⟩ :=
    wassersteinEDist_empirical_exp_tail (p := 1) le_rfl ha.le hγ
      (hlight.trans_lt ENNReal.ofReal_lt_top) one_pos
  let C₁ : ℝ := max 1 C₁₀
  let C₂ : ℝ := min (α / (2 : ℝ) ^ (a + 1)) (C₂₀ / X₀ ^ a)
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hC₂_pos : 0 < C₂ := lt_min (by positivity) (by positivity)
  refine ⟨C₁, hC₁_pos, C₂, hC₂_pos, fun N hN x hx1 ↦ ?_⟩
  by_cases hx_big : X₀ ≤ x
  · let t : ℝ := x / 2
    have ht_ge : T₀ ≤ t := by
      have : 2 * M₁ + 2 * T₀ ≤ x := (le_max_right _ _).trans hx_big
      dsimp [t]; linarith [hM₁_nn]
    have ht_ge1 : 1 ≤ t := hT₀_ge1.trans ht_ge
    let lam : ℝ := α * t ^ (a - 1)
    have hlam0 : 0 ≤ lam := by positivity
    have hpt : ∀ u : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (Real.exp (lam * ‖u‖)) ≤
          ENNReal.ofReal (Real.exp ((α / 4) * t ^ a)) +
            ENNReal.ofReal (Real.exp (γ * ‖u‖ ^ a)) := fun u ↦ by
      refine (ENNReal.ofReal_le_ofReal ?_).trans (ENNReal.ofReal_add (Real.exp_pos _).le
        (Real.exp_pos _).le).le
      by_cases hu : ‖u‖ < t / 4
      · have hle : lam * ‖u‖ ≤ (α / 4) * t ^ a := by
          have ht_eq : t ^ (a - 1) * t = t ^ a := by
            nth_rw 2 [← Real.rpow_one t]
            rw [← Real.rpow_add (by linarith)]; congr 1; ring
          calc lam * ‖u‖ ≤ lam * (t / 4) := mul_le_mul_of_nonneg_left hu.le hlam0
            _ = (α / 4) * (t ^ (a - 1) * t) := by dsimp [lam]; ring
            _ = (α / 4) * t ^ a := by rw [ht_eq]
        exact (Real.exp_le_exp.2 hle).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
      · push Not at hu
        have hpow : t ^ (a - 1) ≤ (4 * ‖u‖) ^ (a - 1) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
        have h4u : (4 * ‖u‖) ^ (a - 1) = (4 : ℝ) ^ (a - 1) * ‖u‖ ^ (a - 1) :=
          Real.mul_rpow (by norm_num) (norm_nonneg u)
        have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le (by positivity) hu
        have hu_eq : ‖u‖ ^ (a - 1) * ‖u‖ = ‖u‖ ^ a := by
          nth_rw 2 [← Real.rpow_one ‖u‖]
          rw [← Real.rpow_add hu_pos]; congr 1; ring
        have hle : lam * ‖u‖ ≤ γ * ‖u‖ ^ a := by
          calc lam * ‖u‖ = α * (t ^ (a - 1) * ‖u‖) := by dsimp [lam]; ring
            _ ≤ α * (((4 : ℝ) ^ (a - 1) * ‖u‖ ^ (a - 1)) * ‖u‖) := by
                gcongr; rw [← h4u]; exact hpow
            _ = (α * (4 : ℝ) ^ (a - 1)) * (‖u‖ ^ (a - 1) * ‖u‖) := by ring
            _ = (α * (4 : ℝ) ^ (a - 1)) * ‖u‖ ^ a := by rw [hu_eq]
            _ = γ * ‖u‖ ^ a := by dsimp [α]; field_simp
        exact (Real.exp_le_exp.2 hle).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
    have hlog_ta : Real.log (A + 2) ≤ (α / 4) * t ^ a := by
      have hlog_nn : 0 ≤ Real.log (A + 2) := Real.log_nonneg (by linarith)
      have hpow_le : (((4 / α) * Real.log (A + 2)) ^ (1 / a)) ≤ t :=
        (le_max_right _ _).trans ht_ge
      have hpow_a := Real.rpow_le_rpow (Real.rpow_nonneg (mul_nonneg (by positivity) hlog_nn) _)
        hpow_le (by linarith : 0 ≤ a)
      rw [← Real.rpow_mul (mul_nonneg (by positivity) hlog_nn),
        one_div_mul_cancel (by linarith : a ≠ 0), Real.rpow_one] at hpow_a
      calc Real.log (A + 2) = (α / 4) * ((4 / α) * Real.log (A + 2)) := by field_simp [hα_pos.ne']
        _ ≤ (α / 4) * t ^ a := by gcongr
    have hexp_ge_A2 : A + 2 ≤ Real.exp ((α / 4) * t ^ a) := by
      calc A + 2 = Real.exp (Real.log (A + 2)) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp ((α / 4) * t ^ a) := Real.exp_le_exp.2 hlog_ta
    have hmgf : ∫⁻ u, ENNReal.ofReal (Real.exp (lam * ‖u‖)) ∂P ≤
        ENNReal.ofReal (Real.exp ((α / 2) * t ^ a)) := by
      have h1 : Real.exp ((α / 4) * t ^ a) + A ≤ Real.exp ((α / 2) * t ^ a) := by
        have h2 : Real.exp ((α / 4) * t ^ a) + A ≤ 2 * Real.exp ((α / 4) * t ^ a) := by linarith
        have h2e : 2 ≤ Real.exp ((α / 4) * t ^ a) := by linarith
        calc Real.exp ((α / 4) * t ^ a) + A ≤ 2 * Real.exp ((α / 4) * t ^ a) := h2
          _ ≤ Real.exp ((α / 4) * t ^ a) * Real.exp ((α / 4) * t ^ a) :=
              mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le
          _ = Real.exp ((α / 2) * t ^ a) := by rw [← Real.exp_add]; congr 1; ring
      calc ∫⁻ u, ENNReal.ofReal (Real.exp (lam * ‖u‖)) ∂P
          ≤ ∫⁻ u, (ENNReal.ofReal (Real.exp ((α / 4) * t ^ a)) +
              ENNReal.ofReal (Real.exp (γ * ‖u‖ ^ a))) ∂P := lintegral_mono hpt
        _ = ENNReal.ofReal (Real.exp ((α / 4) * t ^ a)) +
              ∫⁻ u, ENNReal.ofReal (Real.exp (γ * ‖u‖ ^ a)) ∂P := by
            rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        _ ≤ ENNReal.ofReal (Real.exp ((α / 4) * t ^ a)) + ENNReal.ofReal A :=
            add_le_add le_rfl hlight
        _ = ENNReal.ofReal (Real.exp ((α / 4) * t ^ a) + A) := by
            rw [← ENNReal.ofReal_add (Real.exp_pos _).le hA.le]
        _ ≤ ENNReal.ofReal (Real.exp ((α / 2) * t ^ a)) := ENNReal.ofReal_le_ofReal h1
    have hsub_ev : {ξ : Fin N → EuclideanSpace ℝ (Fin d) |
          ENNReal.ofReal x ≤ TauCeti.wassersteinEDist 1 P (uniformProbMeasure ξ)} ⊆
        {ξ : Fin N → EuclideanSpace ℝ (Fin d) | t ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖ξ i‖} := by
      intro ξ hξ
      have hW := wassersteinEDist_one_le_mean_norms P hN ξ M₁ hM₁_eq.le
      have hsum_ge : ENNReal.ofReal x ≤
          ENNReal.ofReal (M₁ + (N : ℝ)⁻¹ * ∑ i : Fin N, ‖ξ i‖) := by
        rw [ENNReal.ofReal_add hM₁_nn (by positivity)]
        exact hξ.trans hW
      have hx_le := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hsum_ge
      have hM₁_le : M₁ ≤ x / 2 := by
        have : 2 * M₁ + 2 * T₀ ≤ x := (le_max_right _ _).trans hx_big
        linarith [hT₀_ge1]
      dsimp [t]; linarith
    have hpi := fgPiMeanTailLeExp P measurable_norm hlam0 hmgf N hN t
    refine (measure_mono hsub_ev).trans (hpi.trans (ENNReal.ofReal_le_ofReal ?_))
    have hexp_eq : -lam * (N : ℝ) * t + (N : ℝ) * ((α / 2) * t ^ a) =
        -(α / 2) * (N : ℝ) * t ^ a := by
      have ht_eq : t ^ (a - 1) * t = t ^ a := by
        nth_rw 2 [← Real.rpow_one t]
        rw [← Real.rpow_add (by linarith)]; congr 1; ring
      dsimp [lam]; rw [show -(α * t ^ (a - 1)) * (N : ℝ) * t =
        -(α * (N : ℝ) * (t ^ (a - 1) * t)) by ring, ht_eq]
      ring
    have hta_eq : t ^ a = x ^ a / (2 : ℝ) ^ a := by
      dsimp [t]; rw [Real.div_rpow (by linarith) zero_le_two]
    rw [hexp_eq, hta_eq]
    have hexp_le : -(α / 2) * (N : ℝ) * (x ^ a / (2 : ℝ) ^ a) ≤ -C₂ * (N : ℝ) * x ^ a := by
      have h1 : C₂ ≤ α / (2 : ℝ) ^ (a + 1) := min_le_left _ _
      have h2a : (2 : ℝ) ^ (a + 1) = (2 : ℝ) ^ a * 2 := by
        rw [Real.rpow_add two_pos, Real.rpow_one]
      have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
      have hx_nn : 0 ≤ x ^ a := by positivity
      have hmul : C₂ * ((N : ℝ) * x ^ a) ≤ (α / (2 : ℝ) ^ (a + 1)) * ((N : ℝ) * x ^ a) :=
        mul_le_mul_of_nonneg_right h1 (mul_nonneg hN0 hx_nn)
      calc -(α / 2) * (N : ℝ) * (x ^ a / (2 : ℝ) ^ a)
          = -(α / (2 : ℝ) ^ (a + 1)) * (N : ℝ) * x ^ a := by
            rw [h2a]; field_simp
        _ ≤ -C₂ * (N : ℝ) * x ^ a := by linarith only [hmul]
    calc Real.exp (-(α / 2) * (N : ℝ) * (x ^ a / (2 : ℝ) ^ a))
        ≤ Real.exp (-C₂ * (N : ℝ) * x ^ a) := Real.exp_le_exp.2 hexp_le
      _ = 1 * Real.exp (-C₂ * (N : ℝ) * x ^ a) := (one_mul _).symm
      _ ≤ C₁ * Real.exp (-C₂ * (N : ℝ) * x ^ a) := by gcongr; exact le_max_left _ _
  · push Not at hx_big
    have hsub : {ξ : Fin N → EuclideanSpace ℝ (Fin d) |
          ENNReal.ofReal x ≤ TauCeti.wassersteinEDist 1 P (uniformProbMeasure ξ)} ⊆
        {ξ : Fin N → EuclideanSpace ℝ (Fin d) |
          ENNReal.ofReal 1 ≤ TauCeti.wassersteinEDist 1 P (uniformProbMeasure ξ)} :=
      fun _ hξ ↦ (ENNReal.ofReal_le_ofReal hx1.le).trans hξ
    have hts := htail_small N hN
    nth_rw 2 [ENNReal.ofReal_one] at hts
    refine (measure_mono hsub).trans (hts.trans (ENNReal.ofReal_le_ofReal ?_))
    have hxa_le : x ^ a ≤ X₀ ^ a := Real.rpow_le_rpow (by linarith) hx_big.le (by linarith)
    have hC2_le : C₂ ≤ C₂₀ / X₀ ^ a := min_le_right _ _
    have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
    have hexp_le : -C₂₀ * (N : ℝ) ≤ -C₂ * (N : ℝ) * x ^ a := by
      have h1 : C₂ * x ^ a ≤ C₂₀ := by
        calc C₂ * x ^ a ≤ (C₂₀ / X₀ ^ a) * X₀ ^ a :=
              mul_le_mul hC2_le hxa_le (by positivity) (by positivity)
          _ = C₂₀ := div_mul_cancel₀ _ (by positivity)
      nlinarith [hN0, h1]
    calc C₁₀ * Real.exp (-C₂₀ * (N : ℝ))
        ≤ C₁ * Real.exp (-C₂₀ * (N : ℝ)) := by gcongr; exact le_max_right _ _
      _ ≤ C₁ * Real.exp (-C₂ * (N : ℝ) * x ^ a) := by gcongr

/-- **Fournier–Guillin empirical $W_1$ tail inequality under stretched-exponential tails.** -/
theorem fournierGuillin_wassersteinEDist_one_tail_aux
    {d : ℕ} (hd : 1 ≤ d) {P : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] {a γ A : ℝ} (ha : 1 < a) (hγ : 0 < γ) (hA : 0 < A)
    (hlight : ∫⁻ u, ENNReal.ofReal (Real.exp (γ * ‖u‖ ^ a)) ∂P ≤ ENNReal.ofReal A) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ (N : ℕ), 1 ≤ N → ∀ (x : ℝ), 0 < x →
      (Measure.pi fun _ : Fin N ↦ P)
        {ξ : Fin N → EuclideanSpace ℝ (Fin d) |
          ENNReal.ofReal x ≤ TauCeti.wassersteinEDist 1 P (uniformProbMeasure ξ)} ≤
        ENNReal.ofReal (C₁ * Real.exp (-C₂ * (N : ℝ) * min (fgOneRate d x) (x ^ a))) := by
  have hm1_lt : ∫⁻ u, ENNReal.ofReal ‖u‖ ∂P < ⊤ := lightTail_moment_one_lt_top P ha hγ hlight
  have hP1 : TauCeti.HasFiniteMoment 1 P := by
    rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top one_ne_zero ENNReal.one_ne_top 0 P]
    have heq : (∫⁻ y, edist (0 : EuclideanSpace ℝ (Fin d)) y ^ (1 : ℝ≥0∞).toReal ∂P) =
        ∫⁻ u, ENNReal.ofReal ‖u‖ ∂P := by
      refine lintegral_congr fun u ↦ ?_
      rw [ENNReal.toReal_one, ENNReal.rpow_one, edist_dist, dist_zero_left]
    rw [heq]
    exact hm1_lt.ne
  obtain ⟨C₂s, hC₂s_pos, hsmall⟩ :=
    fournierGuillin_small_deviation_prob_le hd ha hγ hA hlight hP1
  obtain ⟨C₁b, hC₁b_pos, C₂b, hC₂b_pos, hbig⟩ := large_deviation_prob_le ha hγ hA hlight
  refine ⟨max 7 C₁b, lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    min C₂s C₂b, lt_min hC₂s_pos hC₂b_pos, fun N hN x hx0 ↦ ?_⟩
  by_cases hx1 : x ≤ 1
  · refine (hsmall N hN x hx0 hx1).trans (ENNReal.ofReal_le_ofReal ?_)
    have hmin : min (fgOneRate d x) (x ^ a) ≤ fgOneRate d x := min_le_left _ _
    have hC2 : min C₂s C₂b ≤ C₂s := min_le_left _ _
    have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
    have hrate0 : 0 ≤ fgOneRate d x := (fgOneRate_pos hx0).le
    have hexp : -C₂s * (N : ℝ) * fgOneRate d x ≤
        -(min C₂s C₂b) * (N : ℝ) * min (fgOneRate d x) (x ^ a) := by
      have h1 : (min C₂s C₂b) * min (fgOneRate d x) (x ^ a) ≤ C₂s * fgOneRate d x :=
        mul_le_mul hC2 hmin (le_min hrate0 (by positivity)) hC₂s_pos.le
      nlinarith [hN0, h1]
    calc 7 * Real.exp (-C₂s * (N : ℝ) * fgOneRate d x)
        ≤ max 7 C₁b * Real.exp (-C₂s * (N : ℝ) * fgOneRate d x) := by gcongr; exact le_max_left _ _
      _ ≤ max 7 C₁b * Real.exp (-(min C₂s C₂b) * (N : ℝ) * min (fgOneRate d x) (x ^ a)) := by
          gcongr
  · push Not at hx1
    refine (hbig N hN x hx1).trans (ENNReal.ofReal_le_ofReal ?_)
    have hmin : min (fgOneRate d x) (x ^ a) ≤ x ^ a := min_le_right _ _
    have hC2 : min C₂s C₂b ≤ C₂b := min_le_right _ _
    have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
    have hrate0 : 0 ≤ fgOneRate d x := (fgOneRate_pos hx0).le
    have hexp : -C₂b * (N : ℝ) * x ^ a ≤
        -(min C₂s C₂b) * (N : ℝ) * min (fgOneRate d x) (x ^ a) := by
      have h1 : (min C₂s C₂b) * min (fgOneRate d x) (x ^ a) ≤ C₂b * x ^ a :=
        mul_le_mul hC2 hmin (le_min hrate0 (by positivity)) hC₂b_pos.le
      nlinarith [hN0, h1]
    calc C₁b * Real.exp (-C₂b * (N : ℝ) * x ^ a)
        ≤ max 7 C₁b * Real.exp (-C₂b * (N : ℝ) * x ^ a) := by gcongr; exact le_max_right _ _
      _ ≤ max 7 C₁b * Real.exp (-(min C₂s C₂b) * (N : ℝ) * min (fgOneRate d x) (x ^ a)) := by
          gcongr

end PaperLib.MeasureTheory
