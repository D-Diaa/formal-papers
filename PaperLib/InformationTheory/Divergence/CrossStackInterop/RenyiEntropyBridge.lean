module

public import PaperLib.InformationTheory.Divergence.CrossStackInterop.HellingerKLConversions
public import PaperLib.InformationTheory.Renyi.Divergence
public import PaperLib.InformationTheory.Renyi.Entropy
public import PaperLib.InformationTheory.Renyi.Monotonicity
public import PaperLib.InformationTheory.Renyi.DataProcessing
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.RenyiEntropy

/-!
# Cross-Stack Rényi Divergence, Rényi Entropy, and Tensorization Bridge

This module bridges Rényi entropies and Rényi divergences across `PaperLib` and `TauCeti`,
proves the exact special-order identifications at $\alpha = 1/2$ and $\alpha = 2$, packages
the order limit $\alpha \to 1$ recovering `InformationTheory.klDiv`, and establishes
product-measure additivity and tensorization across all bridged divergences:

1. **PMF Rényi entropy $\leftrightarrow$ `TauCeti.renyiEntropy` on counting measure**: relates
   `InformationTheory.pmfRenyiEntropy` with Sturm's internal-energy Rényi entropy functional
   `TauCeti.renyiEntropy` on countable measurable singleton spaces, and links both to
   `InformationTheory.renyiDiv` against the uniform distribution on finite spaces.
2. **Special-order Rényi identities**: proves exact formulas
   $D_{1/2}(P \Vert Q) = -2\log\bigl(1 - H_{1/2}^2(P, Q)\bigr)$ (expressed in all three Hellinger
   conventions `ehellingerSq`, `sqHellingerDist`, and `(1 / 2) * hellingerSq`) and
   $D_2(P \Vert Q) = \log\bigl(1 + \chi^2(P \Vert Q)\bigr)$.
3. **Order limit $\alpha \to 1$**: proves left, right, and two-sided convergence of
   `renyiDiv α μ ν` to `klDiv μ ν` as $\alpha \to 1$.
4. **Product-measure additivity and tensorization**: proves product additivity for `klDiv` and
   `renyiDiv`, exact product multiplicativity for `ehellingerAffinity`, `hellingerAffinity`,
   `1 - ehellingerSq`, `1 - sqHellingerDist`, `1 - (1 / 2) * hellingerSq`, `1 + chiSqDiv`,
   and `TauCeti.renyiEntropy` on counting measure, together with subadditivity of squared
   Hellinger distance on product measures.

## Main results

- `InformationTheory.DivergenceInterop.pmfRenyiEntropy_eq_tauCeti_renyiEntropy`:
  exact bridge recovering `pmfRenyiEntropy` from `TauCeti.renyiEntropy` on counting measure.
- `InformationTheory.DivergenceInterop.renyiDiv_half_eq_neg_two_log_one_sub_half_hellingerSq`:
  `renyiDiv (1 / 2) μ ν = ENNReal.ofReal (-2 * Real.log (1 - (1 / 2) * hellingerSq μ ν))`.
- `InformationTheory.DivergenceInterop.renyiDiv_two_eq_log_one_add_chiSqDiv`:
  `renyiDiv 2 μ ν = ENNReal.ofReal (Real.log (1 + (chiSqDiv μ ν).toReal))`.
- `InformationTheory.DivergenceInterop.tendsto_renyiDiv_ofReal_nhds_one_klDiv`:
  two-sided limit $\lim_{\alpha \to 1} D_\alpha(\mu \Vert \nu) = D_{\mathrm{KL}}(\mu \Vert \nu)$.
- `InformationTheory.DivergenceInterop.one_add_chiSqDiv_prod`:
  `1 + chiSqDiv (μ₁.prod μ₂) (ν₁.prod ν₂) = (1 + chiSqDiv μ₁ ν₁) * (1 + chiSqDiv μ₂ ν₂)`.
- `InformationTheory.DivergenceInterop.exists_bool_renyi_entropy_bridge_witness`:
  non-degenerate witness on `Bool` and `Bool × Bool`.
-/

public section

open scoped ENNReal NNReal Topology
open Filter MeasureTheory Set

namespace InformationTheory.DivergenceInterop

/-! ### PMF Rényi Entropy and `TauCeti.renyiEntropy` on Counting Measure -/

/-- On a measurable singleton space, the measure induced by a `PMF` equals counting measure
weighted by the PMF density. -/
theorem toMeasure_eq_count_withDensity {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : PMF X) :
    p.toMeasure = Measure.count.withDensity p := by
  ext s hs
  rw [p.toMeasure_apply hs, withDensity_apply _ hs, ← lintegral_indicator hs, lintegral_count]

/-- On a countable measurable singleton space, `TauCeti.renyiEntropy N Measure.count p.toMeasure`
equals `-((∑' x, p x ^ (1 - N⁻¹) : ℝ≥0∞) : EReal)` for every dimension parameter `1 < N`. -/
theorem tauCeti_renyiEntropy_count_pmf {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [Countable X] (p : PMF X) {N : ℝ} (hN : 1 < N) :
    TauCeti.renyiEntropy N Measure.count p.toMeasure =
      -((∑' x : X, p x ^ (1 - N⁻¹) : ℝ≥0∞) : EReal) := by
  have hN0 : 0 < N := by linarith
  have hpow : ∀ x : X, p x * p x ^ (-N⁻¹) = p x ^ (1 - N⁻¹) := by
    intro x
    by_cases hpx : p x = 0
    · have hpos : 0 < 1 - N⁻¹ := by
        have hinv : N⁻¹ < 1 := inv_lt_one_of_one_lt₀ hN
        linarith
      simp [hpx, ENNReal.zero_rpow_of_pos hpos]
    · have hne_top : p x ≠ ∞ := PMF.apply_ne_top p x
      have h1 := (ENNReal.rpow_add 1 (-N⁻¹) hpx hne_top).symm
      rw [ENNReal.rpow_one] at h1
      rw [sub_eq_add_neg]
      exact h1
  rw [toMeasure_eq_count_withDensity p,
    TauCeti.renyiEntropy_withDensity (AEMeasurable.of_discrete) (Or.inl hN0),
    lintegral_count]
  congr 2
  exact tsum_congr hpow

private lemma ofReal_ne_zero_of_pos {α : ℝ} (hα : 0 < α) : ENNReal.ofReal α ≠ 0 := by
  rw [ne_eq, ENNReal.ofReal_eq_zero]
  linarith

private lemma ofReal_ne_one_of_ne {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) :
    ENNReal.ofReal α ≠ 1 := by
  intro h
  have h' := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (le_of_lt hα₀), ENNReal.toReal_one] at h'
  exact hα₁ h'

/-- Exponential bridge equating `TauCeti.renyiEntropy N Measure.count p.toMeasure` with
`-EReal.exp (N⁻¹ * pmfRenyiEntropy (ofReal (1 - N⁻¹)) p)` for every `1 < N`. -/
theorem tauCeti_renyiEntropy_count_eq_neg_exp_pmfRenyiEntropy {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [Countable X] (p : PMF X) {N : ℝ} (hN : 1 < N) :
    TauCeti.renyiEntropy N Measure.count p.toMeasure =
      -(EReal.exp (((N⁻¹ : ℝ) : EReal) *
        (pmfRenyiEntropy (ENNReal.ofReal (1 - N⁻¹)) p : EReal))) := by
  have hinv_pos : 0 < N⁻¹ := inv_pos.mpr (by linarith)
  have hinv_lt : N⁻¹ < 1 := inv_lt_one_of_one_lt₀ hN
  have hα0 : 0 < 1 - N⁻¹ := by linarith
  have hexp := exp_one_sub_mul_pmfRenyiEntropy (ofReal_ne_zero_of_pos hα0)
    (ofReal_ne_one_of_ne hα0 (by linarith)) ENNReal.ofReal_ne_top p
  rw [ENNReal.toReal_ofReal (le_of_lt hα0), show 1 - (1 - N⁻¹) = N⁻¹ by ring] at hexp
  rw [tauCeti_renyiEntropy_count_pmf p hN, ← hexp]

/-- Exact bridge recovering `pmfRenyiEntropy (ENNReal.ofReal α) p` from
`TauCeti.renyiEntropy (1 - α)⁻¹ Measure.count p.toMeasure` for `0 < α < 1` on any countable
measurable singleton space. -/
theorem pmfRenyiEntropy_eq_tauCeti_renyiEntropy {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [Countable X] (p : PMF X) {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) :
    pmfRenyiEntropy (ENNReal.ofReal α) p =
      (((1 - α)⁻¹ : ℝ) *
        ENNReal.log
          (-TauCeti.renyiEntropy (1 - α)⁻¹ Measure.count p.toMeasure).toENNReal).toENNReal := by
  have hN : 1 < (1 - α)⁻¹ := (one_lt_inv₀ (by linarith)).mpr (by linarith)
  rw [pmfRenyiEntropy_of_ne (ofReal_ne_zero_of_pos hα₀)
      (ofReal_ne_one_of_ne hα₀ (ne_of_lt hα₁)) ENNReal.ofReal_ne_top p,
    ENNReal.toReal_ofReal (le_of_lt hα₀),
    tauCeti_renyiEntropy_count_pmf p hN, neg_neg, EReal.toENNReal_coe,
    inv_inv, show 1 - (1 - α) = α by ring]

private lemma toENNReal_coe_real {r : ℝ} (hr : 0 ≤ r) :
    (r : EReal).toENNReal = ENNReal.ofReal r := by
  have h : ((ENNReal.ofReal r : ℝ≥0∞) : EReal) = (r : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hr]
  rw [← h, EReal.toENNReal_coe]

/-- Real-valued bridge on a finite measurable singleton space recovering `pmfRenyiEntropy` from
`(-TauCeti.renyiEntropy (1 - α)⁻¹ Measure.count p.toMeasure).toReal`. -/
theorem pmfRenyiEntropy_fintype_eq_ofReal_tauCeti {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p : PMF X) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    pmfRenyiEntropy (ENNReal.ofReal α) p =
      ENNReal.ofReal ((1 - α)⁻¹ *
        Real.log (-TauCeti.renyiEntropy (1 - α)⁻¹ Measure.count p.toMeasure).toReal) := by
  cases nonempty_fintype X
  have hN : 1 < (1 - α)⁻¹ := (one_lt_inv₀ (by linarith)).mpr (by linarith)
  rw [pmfRenyiEntropy_fintype (ofReal_ne_zero_of_pos hα₀)
      (ofReal_ne_one_of_ne hα₀ (ne_of_lt hα₁)) ENNReal.ofReal_ne_top p,
    ENNReal.toReal_ofReal (le_of_lt hα₀),
    tauCeti_renyiEntropy_count_pmf p hN, neg_neg, inv_inv, show 1 - (1 - α) = α by ring,
    EReal.toReal_coe_ennreal, tsum_fintype,
    ENNReal.toReal_sum
      (fun x _ ↦ ENNReal.rpow_ne_top_of_nonneg (le_of_lt hα₀) (PMF.apply_ne_top p x))]
  congr 1
  congr 1
  congr 1
  exact Finset.sum_congr rfl fun x _ ↦ ENNReal.toReal_rpow (p x) α

/-- Conservation identity on a finite nonempty space: Rényi entropy plus Rényi divergence to the
uniform distribution equals `log |X|` for every positive order `α ≠ 1`. -/
theorem pmfRenyiEntropy_add_renyiDiv_uniform {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (p : PMF X) {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≠ 1) :
    pmfRenyiEntropy (ENNReal.ofReal α) p +
        renyiDiv (ENNReal.ofReal α) p.toMeasure (PMF.uniformFintype X).toMeasure =
      ENNReal.ofReal (Real.log (Fintype.card X)) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ge1 : (1 : ℝ) ≤ (Fintype.card X : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hα_ne0 : ENNReal.ofReal α ≠ 0 := ofReal_ne_zero_of_pos hα₀
  have hα_ne1 : ENNReal.ofReal α ≠ 1 := ofReal_ne_one_of_ne hα₀ hα₁
  have hu_sing : ∀ x : X, (PMF.uniformFintype X).toMeasure {x} = (Fintype.card X : ℝ≥0∞)⁻¹ := by
    intro x
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)]
    simp [PMF.uniformFintype_apply]
  have hp_sing : ∀ x : X, p.toMeasure {x} = p x := fun x ↦
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)
  have hu_pos : ∀ x : X, (PMF.uniformFintype X).toMeasure {x} ≠ 0 := by
    intro x
    rw [hu_sing x]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have hac : p.toMeasure ≪ (PMF.uniformFintype X).toMeasure := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hus ↦ ?_
    rw [PMF.toMeasure_apply_fintype] at hus ⊢
    rw [Finset.sum_eq_zero_iff] at hus ⊢
    intro x hx
    by_cases hxs : x ∈ s
    · have h0 := hus x hx
      rw [indicator_of_mem hxs] at h0
      have hne : (PMF.uniformFintype X) x ≠ 0 := by
        have h := hu_pos x
        rwa [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)] at h
      exact absurd h0 hne
    · rw [indicator_of_notMem hxs]
  have hS_pos : 0 < ∑ x : X, (p x).toReal ^ α := by
    obtain ⟨x₀, hx₀⟩ := p.support_nonempty
    have hx₀_pos : 0 < (p x₀).toReal := ENNReal.toReal_pos hx₀ (PMF.apply_ne_top p x₀)
    have hterm_pos : 0 < (p x₀).toReal ^ α := Real.rpow_pos_of_pos hx₀_pos α
    exact lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (fun x _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg α)
        (Finset.mem_univ x₀))
  have hhell : hellingerIntegral α p.toMeasure (PMF.uniformFintype X).toMeasure =
      ENNReal.ofReal ((Fintype.card X : ℝ) ^ (α - 1) * ∑ x : X, (p x).toReal ^ α) := by
    rw [hellingerIntegral_fintype_of_ac (μ := p.toMeasure) hα₀ hac]
    have hfilter : Finset.univ.filter (fun x : X ↦ 0 < (PMF.uniformFintype X).toMeasure {x}) =
        Finset.univ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact pos_iff_ne_zero.mpr (hu_pos x)
    rw [hfilter, ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt hcard_pos) _),
      ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hp_sing x, hu_sing x, mul_comm]
    congr 1
    · rw [ENNReal.inv_rpow, ← ENNReal.rpow_neg,
        show -(1 - α) = α - 1 by ring,
        ← ENNReal.ofReal_rpow_of_pos hcard_pos, ENNReal.ofReal_natCast]
    · rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (le_of_lt hα₀),
        ENNReal.ofReal_toReal (PMF.apply_ne_top p x)]
  have hprod_pos : 0 < (Fintype.card X : ℝ) ^ (α - 1) * ∑ x : X, (p x).toReal ^ α :=
    mul_pos (Real.rpow_pos_of_pos hcard_pos _) hS_pos
  have hdiv_nonneg : 0 ≤ Real.log (Fintype.card X) +
      (α - 1)⁻¹ * Real.log (∑ x : X, (p x).toReal ^ α) := by
    have hle := pmfRenyiEntropy_le_log_card (ENNReal.ofReal α) p
    rw [pmfRenyiEntropy_fintype hα_ne0 hα_ne1 ENNReal.ofReal_ne_top p,
      ENNReal.toReal_ofReal (le_of_lt hα₀)] at hle
    have hle' := (ENNReal.ofReal_le_ofReal_iff (Real.log_nonneg hcard_ge1)).mp hle
    have hneg : (α - 1)⁻¹ = -(1 - α)⁻¹ := by
      rw [← inv_neg, neg_sub]
    rw [hneg]
    linarith
  have hval_eq : (α - 1)⁻¹ * Real.log ((Fintype.card X : ℝ) ^ (α - 1) * ∑ x : X, (p x).toReal ^ α) =
      Real.log (Fintype.card X) + (α - 1)⁻¹ * Real.log (∑ x : X, (p x).toReal ^ α) := by
    rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hcard_pos _)) (ne_of_gt hS_pos),
      Real.log_rpow hcard_pos, mul_add, ← mul_assoc,
      inv_mul_cancel₀ (sub_ne_zero.mpr hα₁), one_mul]
  have hdiv_eq : renyiDiv (ENNReal.ofReal α) p.toMeasure (PMF.uniformFintype X).toMeasure =
      ENNReal.ofReal
        (Real.log (Fintype.card X) + (α - 1)⁻¹ * Real.log (∑ x : X, (p x).toReal ^ α)) := by
    rw [renyiDiv_ofReal hα₀ hα₁, hhell, ENNReal.log_ofReal_of_pos hprod_pos,
      ← EReal.coe_mul, hval_eq, toENNReal_coe_real hdiv_nonneg]
  have hp_sum : ∑ x : X, (p x).toReal = 1 := by
    have htsum := p.tsum_coe
    rw [tsum_fintype] at htsum
    have h := congrArg ENNReal.toReal htsum
    rw [ENNReal.toReal_sum (fun x _ ↦ PMF.apply_ne_top p x), ENNReal.toReal_one] at h
    exact h
  have hent_nonneg : 0 ≤ (1 - α)⁻¹ * Real.log (∑ x : X, (p x).toReal ^ α) := by
    by_cases hlt : α < 1
    · have h1 : 0 < (1 - α)⁻¹ := inv_pos.mpr (by linarith)
      have hsum_ge : 1 ≤ ∑ x : X, (p x).toReal ^ α := by
        rw [← hp_sum]
        refine Finset.sum_le_sum fun x _ ↦ ?_
        have h0 : 0 ≤ (p x).toReal := ENNReal.toReal_nonneg
        have h1' : (p x).toReal ≤ 1 :=
          ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using p.coe_le_one x)
        rcases eq_or_lt_of_le h0 with h0' | h0'
        · rw [← h0', Real.zero_rpow (ne_of_gt hα₀)]
        · conv_lhs => rw [← Real.rpow_one (p x).toReal]
          exact Real.rpow_le_rpow_of_exponent_ge h0' h1' (le_of_lt hlt)
      exact mul_nonneg (le_of_lt h1) (Real.log_nonneg hsum_ge)
    · have hgt : 1 < α := lt_of_le_of_ne (not_lt.mp hlt) hα₁.symm
      have h1 : (1 - α)⁻¹ < 0 := inv_neg''.mpr (by linarith)
      have hsum_le : ∑ x : X, (p x).toReal ^ α ≤ 1 := by
        rw [← hp_sum]
        refine Finset.sum_le_sum fun x _ ↦ ?_
        have h0 : 0 ≤ (p x).toReal := ENNReal.toReal_nonneg
        have h1' : (p x).toReal ≤ 1 :=
          ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using p.coe_le_one x)
        rcases eq_or_lt_of_le h0 with h0' | h0'
        · rw [← h0', Real.zero_rpow (ne_of_gt hα₀)]
        · conv_rhs => rw [← Real.rpow_one (p x).toReal]
          exact Real.rpow_le_rpow_of_exponent_ge h0' h1' (le_of_lt hgt)
      have hlog_le : Real.log (∑ x : X, (p x).toReal ^ α) ≤ 0 :=
        Real.log_nonpos (le_of_lt hS_pos) hsum_le
      exact mul_nonneg_of_nonpos_of_nonpos (le_of_lt h1) hlog_le
  rw [pmfRenyiEntropy_fintype hα_ne0 hα_ne1 ENNReal.ofReal_ne_top p,
    ENNReal.toReal_ofReal (le_of_lt hα₀), hdiv_eq,
    ← ENNReal.ofReal_add hent_nonneg hdiv_nonneg]
  congr 1
  have hneg : (α - 1)⁻¹ = -(1 - α)⁻¹ := by
    rw [← inv_neg, neg_sub]
  rw [hneg]
  ring

/-! ### Exact Special-Order Rényi Identities ($\alpha = 1/2$ and $\alpha = 2$) -/

/-- Extended-order identity $D_{1/2}(\mu \Vert \nu) = -2\log(1 - \widetilde{H}_{1/2}^2(\mu, \nu))$
holding unconditionally for all probability measures (including mutually singular pairs). -/
theorem renyiDiv_half_eq_two_mul_neg_log_one_sub_ehellingerSq {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    renyiDiv (1 / 2) μ ν = 2 * (-ENNReal.log (1 - ehellingerSq μ ν)).toENNReal := by
  rw [renyiDiv_half, ehellingerAffinity_eq_one_sub_ehellingerSq]

/-- Exact special-order identity $D_{1/2}(\mu \Vert \nu) = -2\log(1 - \frac{1}{2} H_2^2(\mu, \nu))$
in the unnormalized `hellingerSq` convention whenever `hellingerSq μ ν < 2`. -/
theorem renyiDiv_half_eq_neg_two_log_one_sub_half_hellingerSq {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : hellingerSq μ ν < 2) :
    renyiDiv (1 / 2) μ ν = ENNReal.ofReal (-2 * Real.log (1 - (1 / 2) * hellingerSq μ ν)) := by
  have hpos : 0 < 1 - (1 / 2) * hellingerSq μ ν := by linarith
  have hle1 : 1 - (1 / 2) * hellingerSq μ ν ≤ 1 := by linarith [hellingerSq_nonneg μ ν]
  have hlog_nonpos : Real.log (1 - (1 / 2) * hellingerSq μ ν) ≤ 0 :=
    Real.log_nonpos (le_of_lt hpos) hle1
  rw [renyiDiv_half, ehellingerAffinity_eq_ofReal_hellingerAffinity,
    hellingerAffinity_eq_one_sub_half_hellingerSq,
    ENNReal.log_ofReal_of_pos hpos, ← EReal.coe_neg,
    toENNReal_coe_real (by linarith),
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

/-- Exact special-order identity $D_{1/2}(\mu \Vert \nu) = -2\log(1 - H_{1/2}^2(\mu, \nu))$
in the half-normalized `sqHellingerDist` convention whenever `sqHellingerDist μ ν < 1`. -/
theorem renyiDiv_half_eq_neg_two_log_one_sub_sqHellingerDist {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : sqHellingerDist μ ν < 1) :
    renyiDiv (1 / 2) μ ν = ENNReal.ofReal (-2 * Real.log (1 - sqHellingerDist μ ν)) := by
  have h2 : hellingerSq μ ν < 2 := by
    rw [hellingerSq_eq_two_mul_sqHellingerDist]; linarith
  rw [renyiDiv_half_eq_neg_two_log_one_sub_half_hellingerSq h2,
    sqHellingerDist_eq_half_hellingerSq]

/-- Exact special-order identity relating $D_{1/2}(\mu \Vert \nu)$ to
`(ehellingerSq μ ν).toReal` whenever `ehellingerSq μ ν < 1`. -/
theorem renyiDiv_half_eq_neg_two_log_one_sub_toReal_ehellingerSq {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ehellingerSq μ ν < 1) :
    renyiDiv (1 / 2) μ ν = ENNReal.ofReal (-2 * Real.log (1 - (ehellingerSq μ ν).toReal)) := by
  have hsq : sqHellingerDist μ ν < 1 := by
    rw [sqHellingerDist_eq_toReal_ehellingerSq]
    have h1 := ENNReal.toReal_strict_mono (by norm_num : (1 : ℝ≥0∞) ≠ ∞) h
    simpa using h1
  rw [renyiDiv_half_eq_neg_two_log_one_sub_sqHellingerDist hsq,
    sqHellingerDist_eq_toReal_ehellingerSq]

/-- Real-valued special-order identity expressing `(renyiDiv (1 / 2) μ ν).toReal` via
`sqHellingerDist μ ν`. -/
theorem toReal_renyiDiv_half_eq_neg_two_log_one_sub_sqHellingerDist {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : sqHellingerDist μ ν < 1) :
    (renyiDiv (1 / 2) μ ν).toReal = -2 * Real.log (1 - sqHellingerDist μ ν) := by
  have hpos : 0 < 1 - sqHellingerDist μ ν := by linarith
  have hle1 : 1 - sqHellingerDist μ ν ≤ 1 := by linarith [sqHellingerDist_nonneg μ ν]
  have hnn : 0 ≤ -2 * Real.log (1 - sqHellingerDist μ ν) := by
    have hlog := Real.log_nonpos (le_of_lt hpos) hle1
    linarith
  rw [renyiDiv_half_eq_neg_two_log_one_sub_sqHellingerDist h, ENNReal.toReal_ofReal hnn]

/-- Extended-order identity $D_2(\mu \Vert \nu) = \log(1 + \chi^2(\mu \Vert \nu))$ holding
unconditionally for all probability measures (including `chiSqDiv μ ν = ∞`). -/
theorem renyiDiv_two_eq_ennrealLog_one_add_chiSqDiv {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    renyiDiv 2 μ ν = (ENNReal.log (1 + chiSqDiv μ ν)).toENNReal := by
  rw [renyiDiv_two, add_comm]

/-- Exact special-order identity $D_2(\mu \Vert \nu) = \log(1 + \chi^2(\mu \Vert \nu))$ whenever
`chiSqDiv μ ν ≠ ∞`. -/
theorem renyiDiv_two_eq_log_one_add_chiSqDiv {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hχ : chiSqDiv μ ν ≠ ∞) :
    renyiDiv 2 μ ν = ENNReal.ofReal (Real.log (1 + (chiSqDiv μ ν).toReal)) := by
  have hpos : 0 < 1 + (chiSqDiv μ ν).toReal := by positivity
  have hge1 : 1 ≤ 1 + (chiSqDiv μ ν).toReal := by
    linarith [ENNReal.toReal_nonneg (a := chiSqDiv μ ν)]
  rw [renyiDiv_two_eq_ennrealLog_one_add_chiSqDiv,
    show (1 : ℝ≥0∞) + chiSqDiv μ ν = ENNReal.ofReal (1 + (chiSqDiv μ ν).toReal) by
      rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,
        ENNReal.ofReal_toReal hχ],
    ENNReal.log_ofReal_of_pos hpos, toENNReal_coe_real (Real.log_nonneg hge1)]

/-- Real-valued special-order identity expressing `(renyiDiv 2 μ ν).toReal` via
`(chiSqDiv μ ν).toReal`. -/
theorem toReal_renyiDiv_two_eq_log_one_add_chiSqDiv {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hχ : chiSqDiv μ ν ≠ ∞) :
    (renyiDiv 2 μ ν).toReal = Real.log (1 + (chiSqDiv μ ν).toReal) := by
  have hge1 : 1 ≤ 1 + (chiSqDiv μ ν).toReal := by
    linarith [ENNReal.toReal_nonneg (a := chiSqDiv μ ν)]
  rw [renyiDiv_two_eq_log_one_add_chiSqDiv hχ, ENNReal.toReal_ofReal (Real.log_nonneg hge1)]

/-! ### Order Limit $\alpha \to 1$ Recovery of `klDiv` -/

/-- Left-hand order limit $\lim_{\alpha \to 1^-} D_\alpha(\mu \Vert \nu) = D_{\mathrm{KL}}$
for all probability measures. -/
theorem tendsto_renyiDiv_ofReal_nhdsLT_one_klDiv {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Tendsto (fun α : ℝ ↦ renyiDiv (ENNReal.ofReal α) μ ν) (𝓝[<] 1) (𝓝 (klDiv μ ν)) :=
  tendsto_renyiDiv_ofReal_nhdsLT_one

/-- Right-hand order limit $\lim_{\alpha \to 1^+} D_\alpha(\mu \Vert \nu) = D_{\mathrm{KL}}$
whenever $D_{\alpha_0}(\mu \Vert \nu) < \infty$ for some $\alpha_0 > 1$. -/
theorem tendsto_renyiDiv_ofReal_nhdsGT_one_klDiv {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α₀ : ℝ} (hα₀ : 1 < α₀) (hfin : renyiDiv (ENNReal.ofReal α₀) μ ν ≠ ∞) :
    Tendsto (fun α : ℝ ↦ renyiDiv (ENNReal.ofReal α) μ ν) (𝓝[>] 1) (𝓝 (klDiv μ ν)) :=
  tendsto_renyiDiv_ofReal_nhdsGT_one hα₀ hfin

/-- Two-sided real-order limit $\lim_{\alpha \to 1} D_\alpha(\mu \Vert \nu) = D_{\mathrm{KL}}$
whenever $D_{\alpha_0}(\mu \Vert \nu) < \infty$ for some $\alpha_0 > 1$. -/
theorem tendsto_renyiDiv_ofReal_nhds_one_klDiv {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α₀ : ℝ} (hα₀ : 1 < α₀) (hfin : renyiDiv (ENNReal.ofReal α₀) μ ν ≠ ∞) :
    Tendsto (fun α : ℝ ↦ renyiDiv (ENNReal.ofReal α) μ ν) (𝓝 1) (𝓝 (klDiv μ ν)) := by
  have h1 : renyiDiv (ENNReal.ofReal 1) μ ν = klDiv μ ν := by
    rw [ENNReal.ofReal_one, renyiDiv_one]
  have hu : (Set.univ : Set ℝ) = Set.Iio 1 ∪ {1} ∪ Set.Ioi 1 := by
    ext x
    simp
  rw [← nhdsWithin_univ, hu, nhdsWithin_union, nhdsWithin_union, tendsto_sup, tendsto_sup]
  refine ⟨⟨tendsto_renyiDiv_ofReal_nhdsLT_one_klDiv μ ν, ?_⟩,
    tendsto_renyiDiv_ofReal_nhdsGT_one_klDiv hα₀ hfin⟩
  rw [nhdsWithin_singleton, tendsto_pure_left]
  intro s hs
  exact h1 ▸ mem_of_mem_nhds hs

/-- Two-sided `ℝ≥0∞`-order limit $\lim_{\alpha \to 1} D_\alpha(\mu \Vert \nu) = D_{\mathrm{KL}}$
whenever $D_{\alpha_0}(\mu \Vert \nu) < \infty$ for some finite $\alpha_0 > 1$. -/
theorem tendsto_renyiDiv_nhds_one_klDiv {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α₀ : ℝ≥0∞} (hα₀ : 1 < α₀) (htop : α₀ ≠ ∞) (hfin : renyiDiv α₀ μ ν ≠ ∞) :
    Tendsto (fun α : ℝ≥0∞ ↦ renyiDiv α μ ν) (𝓝 1) (𝓝 (klDiv μ ν)) := by
  have hlt := tendsto_renyiDiv_nhdsLT_one (μ := μ) (ν := ν)
  have hgt := tendsto_renyiDiv_nhdsGT_one hα₀ htop hfin
  rw [renyiDiv_one] at hlt hgt
  have hu : (Set.univ : Set ℝ≥0∞) = Set.Iio 1 ∪ {1} ∪ Set.Ioi 1 := by
    ext x
    simp
  rw [← nhdsWithin_univ, hu, nhdsWithin_union, nhdsWithin_union, tendsto_sup, tendsto_sup]
  refine ⟨⟨hlt, ?_⟩, hgt⟩
  rw [nhdsWithin_singleton, tendsto_pure_left]
  intro s hs
  exact renyiDiv_one μ ν ▸ mem_of_mem_nhds hs

/-! ### Product-Measure Additivity and Tensorization Across All Bridged Divergences -/

/-- Product-measure additivity of `klDiv` via `renyiDiv_prod` at $\alpha = 1$. -/
theorem klDiv_prod_eq_add {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    klDiv (μ₁.prod μ₂) (ν₁.prod ν₂) = klDiv μ₁ ν₁ + klDiv μ₂ ν₂ := by
  simpa only [renyiDiv_one] using renyiDiv_prod (μ₁ := μ₁) (ν₁ := ν₁) (μ₂ := μ₂) (ν₂ := ν₂) 1

/-- Product-measure additivity of `renyiDiv` at every extended order $\alpha \in [0, \infty]$. -/
theorem renyiDiv_prod_eq_add {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] (α : ℝ≥0∞) :
    renyiDiv α (μ₁.prod μ₂) (ν₁.prod ν₂) = renyiDiv α μ₁ ν₁ + renyiDiv α μ₂ ν₂ :=
  renyiDiv_prod α

/-- Product-measure multiplicativity of the extended Bhattacharyya affinity `ehellingerAffinity`. -/
theorem ehellingerAffinity_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    ehellingerAffinity (μ₁.prod μ₂) (ν₁.prod ν₂) =
      ehellingerAffinity μ₁ ν₁ * ehellingerAffinity μ₂ ν₂ := by
  rw [ehellingerAffinity_def, ehellingerAffinity_def, ehellingerAffinity_def]
  exact hellingerIntegral_prod_of_le_one (by norm_num) (by norm_num)

/-- Product-measure multiplicativity of the real Bhattacharyya affinity `hellingerAffinity`. -/
theorem hellingerAffinity_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    hellingerAffinity (μ₁.prod μ₂) (ν₁.prod ν₂) =
      hellingerAffinity μ₁ ν₁ * hellingerAffinity μ₂ ν₂ := by
  have h := congrArg ENNReal.toReal (ehellingerAffinity_prod μ₁ ν₁ μ₂ ν₂)
  rw [ENNReal.toReal_mul, toReal_ehellingerAffinity_eq_hellingerAffinity,
    toReal_ehellingerAffinity_eq_hellingerAffinity,
    toReal_ehellingerAffinity_eq_hellingerAffinity] at h
  exact h

/-- Tensorization of `1 - ehellingerSq` on product probability measures. -/
theorem one_sub_ehellingerSq_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    1 - ehellingerSq (μ₁.prod μ₂) (ν₁.prod ν₂) =
      (1 - ehellingerSq μ₁ ν₁) * (1 - ehellingerSq μ₂ ν₂) := by
  rw [← ehellingerAffinity_eq_one_sub_ehellingerSq,
    ← ehellingerAffinity_eq_one_sub_ehellingerSq,
    ← ehellingerAffinity_eq_one_sub_ehellingerSq]
  exact ehellingerAffinity_prod μ₁ ν₁ μ₂ ν₂

/-- Tensorization of `1 - sqHellingerDist` on product probability measures. -/
theorem one_sub_sqHellingerDist_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    1 - sqHellingerDist (μ₁.prod μ₂) (ν₁.prod ν₂) =
      (1 - sqHellingerDist μ₁ ν₁) * (1 - sqHellingerDist μ₂ ν₂) := by
  rw [← hellingerAffinity_eq_one_sub_sqHellingerDist,
    ← hellingerAffinity_eq_one_sub_sqHellingerDist,
    ← hellingerAffinity_eq_one_sub_sqHellingerDist]
  exact hellingerAffinity_prod μ₁ ν₁ μ₂ ν₂

/-- Tensorization of `1 - (1 / 2) * hellingerSq` on product probability measures. -/
theorem one_sub_half_hellingerSq_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    1 - (1 / 2) * hellingerSq (μ₁.prod μ₂) (ν₁.prod ν₂) =
      (1 - (1 / 2) * hellingerSq μ₁ ν₁) * (1 - (1 / 2) * hellingerSq μ₂ ν₂) := by
  simpa only [sqHellingerDist_eq_half_hellingerSq] using
    one_sub_sqHellingerDist_prod μ₁ ν₁ μ₂ ν₂

/-- Subadditivity of half-normalized squared Hellinger distance on product probability measures. -/
theorem sqHellingerDist_prod_le_add {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    sqHellingerDist (μ₁.prod μ₂) (ν₁.prod ν₂) ≤
      sqHellingerDist μ₁ ν₁ + sqHellingerDist μ₂ ν₂ := by
  have h := one_sub_sqHellingerDist_prod μ₁ ν₁ μ₂ ν₂
  have h1 : 0 ≤ sqHellingerDist μ₁ ν₁ := sqHellingerDist_nonneg μ₁ ν₁
  have h2 : 0 ≤ sqHellingerDist μ₂ ν₂ := sqHellingerDist_nonneg μ₂ ν₂
  nlinarith [mul_nonneg h1 h2]

/-- Subadditivity of unnormalized squared Hellinger distance on product probability measures. -/
theorem hellingerSq_prod_le_add {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    hellingerSq (μ₁.prod μ₂) (ν₁.prod ν₂) ≤ hellingerSq μ₁ ν₁ + hellingerSq μ₂ ν₂ := by
  rw [hellingerSq_eq_two_mul_sqHellingerDist, hellingerSq_eq_two_mul_sqHellingerDist,
    hellingerSq_eq_two_mul_sqHellingerDist]
  linarith [sqHellingerDist_prod_le_add μ₁ ν₁ μ₂ ν₂]

/-- Product-measure tensorization of `1 + chiSqDiv` on probability measures. -/
theorem one_add_chiSqDiv_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    1 + chiSqDiv (μ₁.prod μ₂) (ν₁.prod ν₂) =
      (1 + chiSqDiv μ₁ ν₁) * (1 + chiSqDiv μ₂ ν₂) := by
  have hμ₁ : μ₁ ≠ 0 := IsProbabilityMeasure.ne_zero μ₁
  have hμ₂ : μ₂ ≠ 0 := IsProbabilityMeasure.ne_zero μ₂
  have h := hellingerIntegral_prod_of_one_lt (μ₁ := μ₁) (ν₁ := ν₁) (μ₂ := μ₂) (ν₂ := ν₂)
    (by norm_num : (1 : ℝ) < 2) hμ₁ hμ₂
  rw [hellingerIntegral_two_eq_chiSqDiv_add_one, hellingerIntegral_two_eq_chiSqDiv_add_one,
    hellingerIntegral_two_eq_chiSqDiv_add_one, add_comm (chiSqDiv (μ₁.prod μ₂) (ν₁.prod ν₂)) 1,
    add_comm (chiSqDiv μ₁ ν₁) 1, add_comm (chiSqDiv μ₂ ν₂) 1] at h
  exact h

/-- Multiplicative tensorization of `TauCeti.renyiEntropy` on counting measure under product PMFs,
mirroring additivity of `pmfRenyiEntropy`. -/
theorem tauCeti_renyiEntropy_count_prod {X Y : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [Countable X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Countable Y] (p : PMF X) (q : PMF Y) {N : ℝ} (hN : 1 < N) :
    TauCeti.renyiEntropy N Measure.count (p.prod q).toMeasure =
      -((-TauCeti.renyiEntropy N Measure.count p.toMeasure) *
        (-TauCeti.renyiEntropy N Measure.count q.toMeasure)) := by
  rw [tauCeti_renyiEntropy_count_eq_neg_exp_pmfRenyiEntropy (p.prod q) hN,
    tauCeti_renyiEntropy_count_eq_neg_exp_pmfRenyiEntropy p hN,
    tauCeti_renyiEntropy_count_eq_neg_exp_pmfRenyiEntropy q hN,
    neg_neg, neg_neg, pmfRenyiEntropy_prod, EReal.coe_ennreal_add]
  congr 1
  rw [← EReal.coe_ennreal_mul]
  congr 1
  rw [EReal.left_distrib_of_nonneg (EReal.coe_ennreal_nonneg _) (EReal.coe_ennreal_nonneg _),
    EReal.exp_add]

/-! ### Non-Vacuity Witness -/

/-- Non-degenerate witness on `Bool` and `Bool × Bool` exhibiting strictly positive, finite
special-order Rényi divergences, counting-measure Rényi entropy bridging, and exact product
tensorization. -/
theorem exists_bool_renyi_entropy_bridge_witness :
    ∃ (p q : PMF Bool),
      0 < sqHellingerDist p.toMeasure q.toMeasure ∧
      sqHellingerDist p.toMeasure q.toMeasure < 1 ∧
      chiSqDiv p.toMeasure q.toMeasure ≠ ∞ ∧
      renyiDiv (1 / 2) p.toMeasure q.toMeasure =
        ENNReal.ofReal (-2 * Real.log (1 - (1 / 2) * hellingerSq p.toMeasure q.toMeasure)) ∧
      renyiDiv 2 p.toMeasure q.toMeasure =
        ENNReal.ofReal (Real.log (1 + (chiSqDiv p.toMeasure q.toMeasure).toReal)) ∧
      pmfRenyiEntropy (ENNReal.ofReal (1 / 2)) p =
        (((1 - (1 / 2 : ℝ))⁻¹ : ℝ) *
          ENNReal.log (-TauCeti.renyiEntropy (1 - (1 / 2 : ℝ))⁻¹
            Measure.count p.toMeasure).toENNReal).toENNReal ∧
      klDiv (p.toMeasure.prod p.toMeasure) (q.toMeasure.prod q.toMeasure) =
        klDiv p.toMeasure q.toMeasure + klDiv p.toMeasure q.toMeasure := by
  let p : PMF Bool := PMF.ofFintype (fun b ↦ if b then (1 / 4 : ℝ≥0∞) else (3 / 4 : ℝ≥0∞)) (by
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    rw [show (1 / 4 : ℝ≥0∞) + 3 / 4 = (1 + 3) / 4 by rw [ENNReal.add_div],
      show (1 + 3 : ℝ≥0∞) = 4 by norm_num, ENNReal.div_self (by norm_num) (by norm_num)])
  let q : PMF Bool := PMF.ofFintype (fun _ ↦ (1 / 2 : ℝ≥0∞)) (by
    simp only [Fintype.sum_bool]
    rw [show (1 / 2 : ℝ≥0∞) + 1 / 2 = (1 + 1) / 2 by rw [ENNReal.add_div],
      show (1 + 1 : ℝ≥0∞) = 2 by norm_num, ENNReal.div_self (by norm_num) (by norm_num)])
  have hne : p.toMeasure ≠ q.toMeasure := by
    intro h
    have ht := congrArg (fun m : Measure Bool ↦ m {true}) h
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton true),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton true)] at ht
    simp [p, q] at ht
  have hsq_pos : 0 < sqHellingerDist p.toMeasure q.toMeasure := by
    have hnn := sqHellingerDist_nonneg p.toMeasure q.toMeasure
    have hne0 : sqHellingerDist p.toMeasure q.toMeasure ≠ 0 := fun h0 ↦
      hne ((sqHellingerDist_eq_zero_iff).mp h0)
    exact lt_of_le_of_ne hnn hne0.symm
  have hq_pos : ∀ b : Bool, q.toMeasure {b} ≠ 0 := by
    intro b
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)]
    simp only [q, PMF.ofFintype_apply]
    exact ne_of_gt (ENNReal.div_pos (by norm_num) (by norm_num))
  have hac : p.toMeasure ≪ q.toMeasure := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hqs ↦ ?_
    rw [PMF.toMeasure_apply_fintype] at hqs ⊢
    rw [Finset.sum_eq_zero_iff] at hqs ⊢
    intro b hb
    by_cases hbs : b ∈ s
    · have h0 := hqs b hb
      rw [indicator_of_mem hbs] at h0
      have hne0 : q b ≠ 0 := by
        simpa [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)] using hq_pos b
      exact absurd h0 hne0
    · rw [indicator_of_notMem hbs]
  have hchi_fin : chiSqDiv p.toMeasure q.toMeasure ≠ ∞ := by
    rw [chiSqDiv_of_ac hac]
    have hsum : ∫⁻ x, ENNReal.ofReal (((p.toMeasure.rnDeriv q.toMeasure x).toReal - 1) ^ 2)
        ∂q.toMeasure =
        ∑ x : Bool, ENNReal.ofReal (((p.toMeasure.rnDeriv q.toMeasure x).toReal - 1) ^ 2) *
          q.toMeasure {x} := lintegral_fintype _
    rw [hsum]
    exact ENNReal.sum_ne_top.mpr fun b _ ↦
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hsq_lt : sqHellingerDist p.toMeasure q.toMeasure < 1 := by
    have hkl_fin : klDiv p.toMeasure q.toMeasure ≠ ∞ := klDiv_ne_top hac Integrable.of_finite
    have haff_pos : 0 < hellingerAffinity p.toMeasure q.toMeasure :=
      hellingerAffinity_pos_of_klDiv_ne_top hkl_fin
    linarith [hellingerAffinity_eq_one_sub_sqHellingerDist p.toMeasure q.toMeasure]
  have hhell_lt : hellingerSq p.toMeasure q.toMeasure < 2 := by
    rw [hellingerSq_eq_two_mul_sqHellingerDist]; linarith
  exact ⟨p, q, hsq_pos, hsq_lt, hchi_fin,
    renyiDiv_half_eq_neg_two_log_one_sub_half_hellingerSq hhell_lt,
    renyiDiv_two_eq_log_one_add_chiSqDiv hchi_fin,
    pmfRenyiEntropy_eq_tauCeti_renyiEntropy p (by norm_num) (by norm_num),
    klDiv_prod_eq_add p.toMeasure q.toMeasure p.toMeasure q.toMeasure⟩

end InformationTheory.DivergenceInterop
