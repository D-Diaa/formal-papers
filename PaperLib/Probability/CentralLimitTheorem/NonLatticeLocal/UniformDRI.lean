module

public import PaperLib.Probability.CentralLimitTheorem.NonLatticeLocal.Stone
public import PaperLib.Probability.Renewal.DirectlyRiemannIntegrable

/-!
# Global Uniform DRI Expectation Bounds and Stone's Uniform DRI Limit

This module establishes the global uniform `O(n^{-1/2})` expectation bounds and Stone's uniform
local limit theorem for directly Riemann integrable (DRI) functions on `ℝ`:

1. **Global uniform DRI expectation bounds**: for any centered finite-variance non-lattice
   probability measure `μ` and measurable DRI function `g`,
   `√n · ∫ |g (x + s)| ∂(μ.convolutionPower n) ≤ C` uniformly in all `n ≥ 1` and `s ∈ ℝ`.
2. **Uniform DRI expectation limit (all `s ∈ ℝ`)**:
   `√n · ∫ g (x + s) ∂(μ.convolutionPower n)` converges uniformly in `s ∈ ℝ` to
   `(√(2π) σ)⁻¹ · exp(-s^2 / (2 σ^2 n)) · ∫ g`.

## Main declarations

* `ProbabilityTheory.exists_pos_forall_sqrt_mul_integral_abs_convolutionPower_le`,
  `ProbabilityTheory.exists_pos_forall_sqrt_mul_integral_convolutionPower_le`,
  `ProbabilityTheory.bddAbove_range_abs_sqrt_mul_integral_sub_gaussian`,
  `ProbabilityTheory.tendsto_forall_sqrt_mul_integral_convolutionPower_sub_gaussian`,
  `ProbabilityTheory.tendsto_iSup_abs_sqrt_mul_integral_convolutionPower_sub_gaussian`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Global Uniform DRI Expectation Bounds -/

section UniformDRIBounds

private lemma integrable_comp_add_right_of_dri (ν : Measure ℝ) [IsFiniteMeasure ν]
    {g : ℝ → ℝ} (hg : IsDirectlyRiemannIntegrable g) (hg_meas : Measurable g) (s : ℝ) :
    Integrable (fun x ↦ g (x + s)) ν := by
  obtain ⟨M, _, hM⟩ := hg.exists_bound
  exact Integrable.of_bound (hg_meas.comp (measurable_id.add_const s)).aestronglyMeasurable M
    (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hM (x + s))

private lemma exists_pos_forall_sqrt_mul_integral_abs_convolutionPower_le_aux
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hNonLat : IsNonLattice μ)
    (hL2 : MemLp id 2 μ) (hMean : ∫ x, x ∂μ = 0) (hVar : 0 < variance id μ)
    {g : ℝ → ℝ} (hg : IsDirectlyRiemannIntegrable g) (hg_meas : Measurable g) :
    ∃ C₀ > 0, (∀ n : ℕ, 1 ≤ n → ∀ u : ℝ,
        Real.sqrt (n : ℝ) * (μ.convolutionPower n).real (Set.Ioc u (u + 1)) ≤ C₀) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ s : ℝ,
        Real.sqrt (n : ℝ) * ∫ x, |g (x + s)| ∂(μ.convolutionPower n) ≤
          C₀ * ∑' k : ℤ, unitIntervalSup g k) := by
  obtain ⟨C₀, hC₀, hIcc⟩ := exists_pos_forall_sqrt_mul_convolutionPower_Icc_le
    hNonLat hL2 hMean hVar zero_lt_one
  have hIoc : ∀ n : ℕ, 1 ≤ n → ∀ u : ℝ,
      Real.sqrt (n : ℝ) * (μ.convolutionPower n).real (Set.Ioc u (u + 1)) ≤ C₀ :=
    fun n hn u ↦ (mul_le_mul_of_nonneg_left (measureReal_mono Set.Ioc_subset_Icc_self)
      (Real.sqrt_nonneg _)).trans (hIcc n hn u)
  refine ⟨C₀, hC₀, hIoc, fun n hn s ↦ ?_⟩
  have hint : Integrable (fun x ↦ |g (x + s)|) (μ.convolutionPower n) :=
    (integrable_comp_add_right_of_dri _ hg hg_meas s).abs
  have hpt : ∀ x : ℝ, ENNReal.ofReal |g (x + s)| ≤
      ∑' k : ℤ, (Set.Ioc ((k : ℝ) - s) ((k : ℝ) - s + 1)).indicator
        (fun _ ↦ ENNReal.ofReal (unitIntervalSup g k)) x := fun x ↦ by
    set k : ℤ := ⌈x + s⌉ - 1
    have hmem : x + s ∈ Set.Ioc (k : ℝ) ((k : ℝ) + 1) := by
      dsimp only [k]; push_cast
      exact ⟨by linarith [Int.ceil_lt_add_one (x + s)], by linarith [Int.le_ceil (x + s)]⟩
    have hxI : x ∈ Set.Ioc ((k : ℝ) - s) ((k : ℝ) - s + 1) :=
      ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    calc ENNReal.ofReal |g (x + s)| ≤ ENNReal.ofReal (unitIntervalSup g k) :=
          ENNReal.ofReal_le_ofReal (hg.summableUnitIntervalSup.abs_le_unitIntervalSup hmem)
      _ = (Set.Ioc ((k : ℝ) - s) ((k : ℝ) - s + 1)).indicator
            (fun _ ↦ ENNReal.ofReal (unitIntervalSup g k)) x :=
          (Set.indicator_of_mem hxI (fun _ ↦ ENNReal.ofReal (unitIntervalSup g k))).symm
      _ ≤ _ := le_tsum (f := fun j : ℤ ↦
          (Set.Ioc ((j : ℝ) - s) ((j : ℝ) - s + 1)).indicator
            (fun _ ↦ ENNReal.ofReal (unitIntervalSup g j)) x) k
  have hmul_enn : ENNReal.ofReal (Real.sqrt (n : ℝ) * ∫ x, |g (x + s)| ∂(μ.convolutionPower n)) ≤
      ENNReal.ofReal (C₀ * ∑' k : ℤ, unitIntervalSup g k) := by
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ abs_nonneg _)]
    calc ENNReal.ofReal (Real.sqrt (n : ℝ)) *
          ∫⁻ x, ENNReal.ofReal |g (x + s)| ∂(μ.convolutionPower n)
        ≤ ENNReal.ofReal (Real.sqrt (n : ℝ)) *
            ∫⁻ x, ∑' k : ℤ, (Set.Ioc ((k : ℝ) - s) ((k : ℝ) - s + 1)).indicator
              (fun _ ↦ ENNReal.ofReal (unitIntervalSup g k)) x ∂(μ.convolutionPower n) := by
          gcongr; exact hpt _
      _ = ENNReal.ofReal (Real.sqrt (n : ℝ)) *
            ∑' k : ℤ, ENNReal.ofReal (unitIntervalSup g k) *
              (μ.convolutionPower n) (Set.Ioc ((k : ℝ) - s) ((k : ℝ) - s + 1)) := by
          rw [lintegral_tsum (fun _ ↦ (measurable_const.indicator measurableSet_Ioc).aemeasurable)]
          congr 1; refine tsum_congr fun k ↦ ?_
          rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const, mul_comm]
      _ = ∑' k : ℤ, ENNReal.ofReal (unitIntervalSup g k) *
            (ENNReal.ofReal (Real.sqrt (n : ℝ)) *
              (μ.convolutionPower n) (Set.Ioc ((k : ℝ) - s) (((k : ℝ) - s) + 1))) := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun k ↦ by ring
      _ ≤ ∑' k : ℤ, ENNReal.ofReal (unitIntervalSup g k) * ENNReal.ofReal C₀ := by
          refine tsum_le_tsum fun k ↦ ?_
          gcongr
          have hfin : (μ.convolutionPower n) (Set.Ioc ((k : ℝ) - s) (((k : ℝ) - s) + 1)) ≠ ⊤ :=
            measure_ne_top _ _
          rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (hIoc n hn ((k : ℝ) - s))
      _ = ENNReal.ofReal (C₀ * ∑' k : ℤ, unitIntervalSup g k) := by
          have hsum : Summable (fun k : ℤ ↦ unitIntervalSup g k * C₀) :=
            hg.summableUnitIntervalSup.summable.mul_right C₀
          simp_rw [← ENNReal.ofReal_mul (unitIntervalSup_nonneg g _),
            ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (unitIntervalSup_nonneg g k) hC₀.le)
              hsum,
            tsum_mul_right, mul_comm _ C₀]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC₀.le
    (tsum_nonneg fun k ↦ unitIntervalSup_nonneg g k))).mp hmul_enn

/-- **Global uniform DRI expectation upper bound (absolute value)**: for any centered
finite-variance non-lattice probability measure `μ` and measurable DRI function `g`,
`√n · ∫ |g (x + s)| ∂(μ^{*n})` is bounded uniformly across all `n ≥ 1` and all `s ∈ ℝ`. -/
theorem exists_pos_forall_sqrt_mul_integral_abs_convolutionPower_le
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hNonLat : IsNonLattice μ)
    (hL2 : MemLp id 2 μ) (hMean : ∫ x, x ∂μ = 0) (hVar : 0 < variance id μ)
    {g : ℝ → ℝ} (hg : IsDirectlyRiemannIntegrable g) (hg_meas : Measurable g) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ s : ℝ,
      Real.sqrt (n : ℝ) * ∫ x, |g (x + s)| ∂(μ.convolutionPower n) ≤ C := by
  obtain ⟨C₀, _, _, hbd⟩ := exists_pos_forall_sqrt_mul_integral_abs_convolutionPower_le_aux
    hNonLat hL2 hMean hVar hg hg_meas
  exact ⟨max (C₀ * ∑' k : ℤ, unitIntervalSup g k) 1, by positivity, fun n hn s ↦
    (hbd n hn s).trans (le_max_left _ _)⟩

/-- **Global uniform DRI expectation upper bound (nonnegative functions)**: for any centered
finite-variance non-lattice probability measure `μ` and measurable nonnegative DRI function `g`,
`√n · ∫ g (x + s) ∂(μ^{*n}) ≤ C` uniformly for all `n ≥ 1` and `s ∈ ℝ`. -/
theorem exists_pos_forall_sqrt_mul_integral_convolutionPower_le
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hNonLat : IsNonLattice μ)
    (hL2 : MemLp id 2 μ) (hMean : ∫ x, x ∂μ = 0) (hVar : 0 < variance id μ)
    {g : ℝ → ℝ} (hg_nn : ∀ x, 0 ≤ g x) (hg : IsDirectlyRiemannIntegrable g)
    (hg_meas : Measurable g) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ s : ℝ,
      Real.sqrt (n : ℝ) * ∫ x, g (x + s) ∂(μ.convolutionPower n) ≤ C := by
  obtain ⟨C, hC, hbd⟩ := exists_pos_forall_sqrt_mul_integral_abs_convolutionPower_le
    hNonLat hL2 hMean hVar hg hg_meas
  refine ⟨C, hC, fun n hn s ↦ ?_⟩
  have heq : (fun x : ℝ ↦ |g (x + s)|) = fun x : ℝ ↦ g (x + s) :=
    funext fun x ↦ abs_of_nonneg (hg_nn (x + s))
  rw [← heq]; exact hbd n hn s

end UniformDRIBounds

/-! ### 2. Uniform DRI Expectation Convergence -/

section UniformDRILimit

/-- `BddAbove` guard for the supremum over `s : ℝ` of the DRI local-CLT discrepancy. -/
theorem bddAbove_range_abs_sqrt_mul_integral_sub_gaussian
    (ν : Measure ℝ) [IsFiniteMeasure ν] {g : ℝ → ℝ} (hg : IsDirectlyRiemannIntegrable g)
    (n : ℕ) (v : ℝ) :
    BddAbove (Set.range fun s : ℝ ↦
      |Real.sqrt (n : ℝ) * ∫ x, g (x + s) ∂ν -
        (1 / (Real.sqrt (2 * Real.pi) * Real.sqrt v)) *
          Real.exp (-s ^ 2 / (2 * v * (n : ℝ))) * ∫ x, g x|) := by
  obtain ⟨M, hM, hbd⟩ := hg.exists_bound
  refine ⟨Real.sqrt (n : ℝ) * (M * ν.real Set.univ) +
      |∫ x, g x| / (Real.sqrt (2 * Real.pi) * Real.sqrt v), ?_⟩
  rintro _ ⟨s, rfl⟩
  have h1 : |Real.sqrt (n : ℝ) * ∫ x, g (x + s) ∂ν| ≤
      Real.sqrt (n : ℝ) * (M * ν.real Set.univ) := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_of_norm_le_const (μ := ν) (f := fun x ↦ g (x + s)) (C := M)
        (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hbd (x + s))
  have h2 : |(1 / (Real.sqrt (2 * Real.pi) * Real.sqrt v)) *
      Real.exp (-s ^ 2 / (2 * v * (n : ℝ))) * ∫ x, g x| ≤
      |∫ x, g x| / (Real.sqrt (2 * Real.pi) * Real.sqrt v) := by
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (by positivity :
      0 ≤ 1 / (Real.sqrt (2 * Real.pi) * Real.sqrt v))]
    by_cases hv : v ≤ 0
    · simp [Real.sqrt_eq_zero_of_nonpos hv]
    · push Not at hv
      have hexp : Real.exp (-s ^ 2 / (2 * v * (n : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      calc 1 / (Real.sqrt (2 * Real.pi) * Real.sqrt v) * Real.exp (-s ^ 2 / (2 * v * (n : ℝ))) *
            |∫ x, g x|
          ≤ 1 / (Real.sqrt (2 * Real.pi) * Real.sqrt v) * 1 * |∫ x, g x| := by
            gcongr
        _ = |∫ x, g x| / (Real.sqrt (2 * Real.pi) * Real.sqrt v) := by ring
  exact (abs_sub _ _).trans (add_le_add h1 h2)

private lemma abs_exp_neg_sq_div_two_sub_le (u₁ u₂ : ℝ) :
    |Real.exp (-u₁ ^ 2 / 2) - Real.exp (-u₂ ^ 2 / 2)| ≤ |u₁ - u₂| := by
  let φ : ℝ → ℝ := fun u ↦ Real.exp (-u ^ 2 / 2)
  have hderiv : ∀ u : ℝ, HasDerivAt φ (-u * Real.exp (-u ^ 2 / 2)) u := fun u ↦ by
    have hq : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-u) u := by
      simpa using ((hasDerivAt_pow 2 u).neg.div_const 2).congr_deriv (by ring)
    simpa only [mul_comm] using hq.exp
  have hbound : ∀ u : ℝ, ‖-u * Real.exp (-u ^ 2 / 2)‖ ≤ (1 : ℝ≥0) := fun u ↦ by
    rw [NNReal.coe_one, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    have h1 : |u| ≤ 1 + u ^ 2 / 2 := by
      have hsq : 0 ≤ (|u| - 1) ^ 2 := sq_nonneg _
      rw [sub_sq, sq_abs] at hsq; linarith
    have h2 : 1 + u ^ 2 / 2 ≤ Real.exp (u ^ 2 / 2) := by
      simpa only [add_comm] using Real.add_one_le_exp (u ^ 2 / 2)
    have hle : |u| ≤ Real.exp (u ^ 2 / 2) := h1.trans h2
    calc |u| * Real.exp (-u ^ 2 / 2) ≤ Real.exp (u ^ 2 / 2) * Real.exp (-u ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, show u ^ 2 / 2 + -u ^ 2 / 2 = 0 by ring, Real.exp_zero]
  have hlip : LipschitzWith 1 φ :=
    lipschitzWith_of_nnNorm_deriv_le (fun u ↦ (hderiv u).differentiableAt) fun u ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, (hderiv u).deriv]; exact hbound u
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul, φ] using hlip.dist_le_mul u₁ u₂

private lemma tendsto_forall_sqrt_mul_measureReal_Ioc_add_sub_gaussian
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hNonLat : IsNonLattice μ)
    (hL2 : MemLp id 2 μ) (hMean : ∫ x, x ∂μ = 0) (hVar : 0 < variance id μ)
    {a b : ℝ} (hab : a < b) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ s : ℝ,
      |Real.sqrt (n : ℝ) * (μ.convolutionPower n).real {x | x + s ∈ Set.Ioc a b} -
        ((b - a) / (Real.sqrt (2 * Real.pi) * Real.sqrt (variance id μ))) *
          Real.exp (-s ^ 2 / (2 * variance id μ * (n : ℝ)))| < ε := by
  intro ε hε
  set v : ℝ := variance id μ
  set σ : ℝ := Real.sqrt v
  have hσ : 0 < σ := Real.sqrt_pos.mpr hVar
  set D : ℝ := (Real.sqrt (2 * Real.pi) * σ)⁻¹
  have hD : 0 < D := by positivity
  have hIoc_lim := tendsto_iSup_abs_sqrt_mul_convolutionPower_Ioc_sub_gaussian
    hNonLat hL2 hMean hVar (sub_pos.mpr hab)
  have hIoc_ev : ∀ᶠ n : ℕ in atTop, ∀ u : ℝ,
      |Real.sqrt (n : ℝ) * (μ.convolutionPower n).real (Set.Ioc u (u + (b - a))) -
        ((b - a) / (Real.sqrt (2 * Real.pi) * σ)) *
          Real.exp (-u ^ 2 / (2 * v * (n : ℝ)))| < ε / 2 := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hIoc_lim (ε / 2) (half_pos hε)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn u ↦ ?_⟩
    have hdist := hN n hn
    rw [Real.dist_eq, sub_zero] at hdist
    have hsup_lt : (⨆ w : ℝ, |Real.sqrt (n : ℝ) *
        (μ.convolutionPower n).real (Set.Ioc w (w + (b - a))) -
        ((b - a) / (Real.sqrt (2 * Real.pi) * σ)) *
          Real.exp (-w ^ 2 / (2 * v * (n : ℝ)))|) < ε / 2 := (le_abs_self _).trans_lt hdist
    exact (le_ciSup (bddAbove_range_abs_sqrt_mul_interval_sub_gaussian
      (μ.convolutionPower n) Set.Ioc n (b - a) v) u).trans_lt hsup_lt
  have hshift_ev : ∀ᶠ n : ℕ in atTop, (b - a) * D * (|a| / (σ * Real.sqrt (n : ℝ))) < ε / 2 := by
    have hlim0 : Tendsto (fun n : ℕ ↦ (b - a) * D * (|a| / (σ * Real.sqrt (n : ℝ))))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ |a| / (σ * Real.sqrt (n : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_const_mul_atTop_of_pos hσ).mpr
            (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
      simpa using h0.const_mul ((b - a) * D)
    exact hlim0.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [Filter.eventually_ge_atTop 1, hIoc_ev, hshift_ev] with n hn hIoc_n hsh s
  have hset_eq : {x : ℝ | x + s ∈ Set.Ioc a b} = Set.Ioc (a - s) ((a - s) + (b - a)) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_Ioc]; constructor <;> intro hx <;>
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [hset_eq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hr_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hu1 : -((a - s) ^ 2) / (2 * v * (n : ℝ)) = -((a - s) / (σ * Real.sqrt (n : ℝ))) ^ 2 / 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hVar.le, Real.sq_sqrt hn_pos.le]
    field_simp [hVar.ne', hn_pos.ne']
  have hu2 : -s ^ 2 / (2 * v * (n : ℝ)) = -((-s) / (σ * Real.sqrt (n : ℝ))) ^ 2 / 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hVar.le, Real.sq_sqrt hn_pos.le]
    field_simp [hVar.ne', hn_pos.ne']
  have hexp_diff :
      |Real.exp (-((a - s) ^ 2) / (2 * v * (n : ℝ))) - Real.exp (-s ^ 2 / (2 * v * (n : ℝ)))| ≤
        |a| / (σ * Real.sqrt (n : ℝ)) := by
    rw [hu1, hu2]
    calc |Real.exp (-((a - s) / (σ * Real.sqrt (n : ℝ))) ^ 2 / 2) -
            Real.exp (-((-s) / (σ * Real.sqrt (n : ℝ))) ^ 2 / 2)|
        ≤ |(a - s) / (σ * Real.sqrt (n : ℝ)) - (-s) / (σ * Real.sqrt (n : ℝ))| :=
          abs_exp_neg_sq_div_two_sub_le _ _
      _ = |a| / (σ * Real.sqrt (n : ℝ)) := by
          rw [← sub_div, show (a - s) - (-s) = a by ring, abs_div,
            abs_of_pos (mul_pos hσ hr_pos)]
  have h1 := hIoc_n (a - s)
  have hcoef_eq : (b - a) / (Real.sqrt (2 * Real.pi) * σ) = (b - a) * D := by
    dsimp only [D]; ring
  have h2 : |((b - a) / (Real.sqrt (2 * Real.pi) * σ)) *
        Real.exp (-((a - s) ^ 2) / (2 * v * (n : ℝ))) -
      ((b - a) / (Real.sqrt (2 * Real.pi) * σ)) *
        Real.exp (-s ^ 2 / (2 * v * (n : ℝ)))| < ε / 2 := by
    rw [hcoef_eq, ← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hab.le) hD.le)]
    exact (mul_le_mul_of_nonneg_left hexp_diff (mul_nonneg (sub_nonneg.mpr hab.le) hD.le)).trans_lt
      hsh
  have htri := abs_add_le
    (Real.sqrt (n : ℝ) * (μ.convolutionPower n).real (Set.Ioc (a - s) ((a - s) + (b - a))) -
      ((b - a) / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (-((a - s) ^ 2) / (2 * v * (n : ℝ))))
    (((b - a) / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (-((a - s) ^ 2) / (2 * v * (n : ℝ))) -
      ((b - a) / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (-s ^ 2 / (2 * v * (n : ℝ))))
  have hsub_id :
      Real.sqrt (n : ℝ) * (μ.convolutionPower n).real (Set.Ioc (a - s) ((a - s) + (b - a))) -
        ((b - a) / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (-s ^ 2 / (2 * v * (n : ℝ))) =
      (Real.sqrt (n : ℝ) * (μ.convolutionPower n).real (Set.Ioc (a - s) ((a - s) + (b - a))) -
        ((b - a) / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (-((a - s) ^ 2) / (2 * v * (n : ℝ)))) +
      (((b - a) / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (-((a - s) ^ 2) / (2 * v * (n : ℝ))) -
        ((b - a) / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (-s ^ 2 / (2 * v * (n : ℝ)))) := by
    ring
  rw [hsub_id]
  linarith

private lemma exists_darboux_boxes_osc_Ioc {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : IsRiemannIntegrableOn g a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ π₀ : BoxIntegral.TaggedPrepartition (TauCeti.BoxIntegral.intervalBox a b hab),
      π₀.IsPartition ∧
      ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) *
        (sSup (g '' Set.Icc (J.lower 0) (J.upper 0)) -
          sInf (g '' Set.Icc (J.lower 0) (J.upper 0))) ≤ ε := by
  classical
  obtain ⟨Y, hY⟩ := hg hab
  let I := TauCeti.BoxIntegral.intervalBox a b hab
  obtain ⟨r, hr_cond, hr⟩ := BoxIntegral.hasIntegral_iff.mp hY (ε / 4) (by linarith)
  set δ : ℝ := (r 0 0 : ℝ); have hδ : 0 < δ := (r 0 0).2
  have hr₀_eq (x : Fin 1 → ℝ) : (r 0 x : ℝ) = δ := congr_arg Subtype.val (hr_cond 0 rfl x)
  obtain ⟨π₀, hπ₀_base, hπ₀p⟩ :=
    BoxIntegral.IntegrationParams.Riemann.exists_memBaseSet_isPartition I (le_refl I.distortion)
      (fun _ ↦ ⟨δ / 2, half_pos hδ⟩)
  have hba : 0 < b - a := sub_pos.mpr hab
  set η : ℝ := ε / (4 * (b - a)); have hη : 0 < η := div_pos hε (by positivity)
  let m (J : BoxIntegral.Box (Fin 1)) : ℝ := sInf (g '' Set.Icc (J.lower 0) (J.upper 0))
  let M (J : BoxIntegral.Box (Fin 1)) : ℝ := sSup (g '' Set.Icc (J.lower 0) (J.upper 0))
  have hJ_ne (J : BoxIntegral.Box (Fin 1)) : (g '' Set.Icc (J.lower 0) (J.upper 0)).Nonempty :=
    ⟨g (J.upper 0), J.upper 0, ⟨(J.lower_lt_upper 0).le, le_rfl⟩, rfl⟩
  have h_hi (J : BoxIntegral.Box (Fin 1)) :
      ∃ u ∈ BoxIntegral.Box.Icc J, J ∈ π₀ → M J - η < g (u 0) := by
    by_cases hJ : J ∈ π₀
    · obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (hJ_ne J) (sub_lt_self (M J) hη)
      exact ⟨fun _ ↦ x, ⟨fun i ↦ Fin.eq_zero i ▸ hx.1, fun i ↦ Fin.eq_zero i ▸ hx.2⟩, fun _ ↦ hlt⟩
    · exact ⟨J.upper, J.upper_mem_Icc, fun h ↦ absurd h hJ⟩
  have h_lo (J : BoxIntegral.Box (Fin 1)) :
      ∃ v ∈ BoxIntegral.Box.Icc J, J ∈ π₀ → g (v 0) < m J + η := by
    by_cases hJ : J ∈ π₀
    · obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ :=
        exists_lt_of_csInf_lt (hJ_ne J) (lt_add_of_pos_right (m J) hη)
      exact ⟨fun _ ↦ x, ⟨fun i ↦ Fin.eq_zero i ▸ hx.1, fun i ↦ Fin.eq_zero i ▸ hx.2⟩, fun _ ↦ hlt⟩
    · exact ⟨J.upper, J.upper_mem_Icc, fun h ↦ absurd h hJ⟩
  choose u hu_Icc hu_lt using h_hi; choose v hv_Icc hv_lt using h_lo
  let retag (w : BoxIntegral.Box (Fin 1) → (Fin 1 → ℝ))
      (hw : ∀ J ∈ π₀, w J ∈ BoxIntegral.Box.Icc J) : BoxIntegral.TaggedPrepartition I :=
    ⟨π₀.toPrepartition, fun J ↦ if J ∈ π₀ then w J else I.upper, fun J ↦ by
      split_ifs with hJ
      · exact BoxIntegral.Box.le_iff_Icc.mp (π₀.le_of_mem' J hJ) (hw J hJ)
      · exact I.upper_mem_Icc⟩
  have hbase (w : BoxIntegral.Box (Fin 1) → (Fin 1 → ℝ))
      (hw : ∀ J ∈ π₀, w J ∈ BoxIntegral.Box.Icc J) :
      BoxIntegral.IntegrationParams.Riemann.MemBaseSet I 0 (r 0) (retag w hw) := by
    refine ⟨fun J hJ z hz ↦ ?_, fun _ J hJ ↦ ?_, fun h ↦ Bool.noConfusion h,
      fun h ↦ Bool.noConfusion h⟩
    · have hmem : J ∈ π₀ := hJ
      simp only [retag, ite_eq_left hmem, Metric.mem_closedBall, hr₀_eq]
      have hz0 := Metric.mem_closedBall.mp (hπ₀_base.isSubordinate J hJ hz)
      have ht0 := Metric.mem_closedBall.mp (hπ₀_base.isSubordinate J hJ (hw J hJ))
      linarith [dist_triangle_right z (w J) (π₀.tag J)]
    · have hmem : J ∈ π₀ := hJ; simp only [retag, ite_eq_left hmem]; exact hw J hJ
  let πHi := retag u fun J _ ↦ hu_Icc J
  let πLo := retag v fun J _ ↦ hv_Icc J
  have hVolJ (J : BoxIntegral.Box (Fin 1)) :
      (volume : Measure (Fin 1 → ℝ)).real (J : Set (Fin 1 → ℝ)) = J.upper 0 - J.lower 0 := by
    rw [measureReal_def, J.volume_apply', Fin.prod_univ_one]
  have hSumVol : ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) = b - a := by
    calc ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0)
        = ∑ J ∈ π₀.boxes, (volume : Measure (Fin 1 → ℝ)).real (J : Set (Fin 1 → ℝ)) :=
          Finset.sum_congr rfl fun J _ ↦ (hVolJ J).symm
      _ = (volume : Measure (Fin 1 → ℝ)).real (I : Set (Fin 1 → ℝ)) := by
          rw [← π₀.toPrepartition.measure_iUnion_toReal volume, hπ₀p.iUnion_eq]
      _ = b - a := by rw [hVolJ I]; simp [I]
  have hDist : BoxIntegral.integralSum (fun x ↦ g (x 0)) BoxIntegral.BoxAdditiveMap.volume πHi -
      BoxIntegral.integralSum (fun x ↦ g (x 0)) BoxIntegral.BoxAdditiveMap.volume πLo ≤ ε / 2 := by
    have h1 := hr 0 πHi (hbase u fun J _ ↦ hu_Icc J) hπ₀p
    have h2 := hr 0 πLo (hbase v fun J _ ↦ hv_Icc J) hπ₀p
    have htri := dist_triangle_right
      (BoxIntegral.integralSum (fun x ↦ g (x 0)) BoxIntegral.BoxAdditiveMap.volume πHi)
      (BoxIntegral.integralSum (fun x ↦ g (x 0)) BoxIntegral.BoxAdditiveMap.volume πLo) Y
    rw [Real.dist_eq] at htri
    linarith [le_abs_self
      (BoxIntegral.integralSum (fun x ↦ g (x 0)) BoxIntegral.BoxAdditiveMap.volume πHi -
        BoxIntegral.integralSum (fun x ↦ g (x 0)) BoxIntegral.BoxAdditiveMap.volume πLo)]
  have hDiffEq : ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * (g (u J 0) - g (v J 0)) =
      BoxIntegral.integralSum (fun x ↦ g (x 0)) BoxIntegral.BoxAdditiveMap.volume πHi -
        BoxIntegral.integralSum (fun x ↦ g (x 0)) BoxIntegral.BoxAdditiveMap.volume πLo := by
    simp only [BoxIntegral.integralSum, πHi, πLo, retag, BoxIntegral.BoxAdditiveMap.volume,
      BoxIntegral.BoxAdditiveMap.toSMul_apply, Measure.toBoxAdditive_apply, smul_eq_mul,
      ← Finset.sum_sub_distrib, ← mul_sub]
    exact Finset.sum_congr rfl fun J hJ ↦ by
      have hmem : J ∈ π₀ := hJ; simp only [hVolJ J, ite_eq_left hmem]
  refine ⟨π₀, hπ₀p, ?_⟩
  calc ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * (M J - m J)
      ≤ ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * (g (u J 0) - g (v J 0) + 2 * η) :=
        Finset.sum_le_sum fun J hJ ↦ mul_le_mul_of_nonneg_left
          (by linarith [hu_lt J hJ, hv_lt J hJ]) (sub_nonneg.mpr (J.lower_lt_upper 0).le)
    _ = ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * (g (u J 0) - g (v J 0)) +
          (∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0)) * (2 * η) := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ ε / 2 + (b - a) * (2 * η) := by rw [hDiffEq, hSumVol]; linarith
    _ = ε := by dsimp only [η]; field_simp [hba.ne']; ring

/-- **Uniform DRI expectation local CLT (all `s ∈ ℝ`, `∀ ε, ∀ᶠ n, ∀ s` form)**: for any centered
finite-variance non-lattice probability measure `μ` on `ℝ` and any measurable DRI function `g`,
`√n · ∫ g (x + s) ∂(μ^{*n})` converges uniformly in `s ∈ ℝ` to
`(√(2π) σ)⁻¹ · exp(-s^2 / (2 σ^2 n)) · ∫ g`. -/
theorem tendsto_forall_sqrt_mul_integral_convolutionPower_sub_gaussian
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hNonLat : IsNonLattice μ)
    (hL2 : MemLp id 2 μ) (hMean : ∫ x, x ∂μ = 0) (hVar : 0 < variance id μ)
    {g : ℝ → ℝ} (hg : IsDirectlyRiemannIntegrable g) (hg_meas : Measurable g) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ s : ℝ,
      |Real.sqrt (n : ℝ) * ∫ x, g (x + s) ∂(μ.convolutionPower n) -
        (1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (variance id μ))) *
          Real.exp (-s ^ 2 / (2 * variance id μ * (n : ℝ))) * ∫ x, g x| < ε := by
  intro ε hε
  set v : ℝ := variance id μ
  set σ : ℝ := Real.sqrt v
  set D : ℝ := 1 / (Real.sqrt (2 * Real.pi) * σ)
  have hD : 0 < D := by positivity
  obtain ⟨M₀, hM₀, hM_bd⟩ := hg.exists_bound
  obtain ⟨C₀, hC₀, hunit, _⟩ := exists_pos_forall_sqrt_mul_integral_abs_convolutionPower_le_aux
    hNonLat hL2 hMean hVar hg hg_meas
  have hsum_u : Summable (unitIntervalSup g) := hg.summableUnitIntervalSup.summable
  have htail_ev : ∃ K : ℕ, 1 ≤ K ∧
      (∑' k : ℤ, if k ∈ Finset.Ico (-(K : ℤ)) (K : ℤ) then 0 else unitIntervalSup g k) <
        ε / (8 * (C₀ + D + 1)) := by
    have hη : 0 < ε / (8 * (C₀ + D + 1)) := by positivity
    obtain ⟨F, hF⟩ := Metric.tendsto_atTop.mp hsum_u.hasSum (ε / (8 * (C₀ + D + 1))) hη
    set K : ℕ := max 1 (F.sup (fun k : ℤ ↦ k.natAbs) + 1)
    have hK1 : 1 ≤ K := le_max_left _ _
    let I : Finset ℤ := Finset.Ico (-(K : ℤ)) (K : ℤ)
    have hFI : F ⊆ I := fun k hk ↦ Finset.mem_Ico.mpr <| by
      have hle : k.natAbs + 1 ≤ K :=
        (Nat.add_le_add_right (Finset.le_sup (f := fun z : ℤ ↦ z.natAbs) hk) 1).trans
          (le_max_right _ _)
      omega
    have hdist := hF I hFI
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hsum_u.sum_le_tsum I fun k _ ↦
      unitIntervalSup_nonneg g k)), neg_sub] at hdist
    have h1 : Summable (fun k : ℤ ↦ if k ∈ I then unitIntervalSup g k else 0) :=
      summable_of_ne_finset_zero (s := I) fun k hk ↦ by simp [hk]
    have h2 : Summable (fun k : ℤ ↦ if k ∈ I then 0 else unitIntervalSup g k) :=
      Summable.of_nonneg_of_le
        (fun k ↦ by split_ifs <;> [exact le_rfl; exact unitIntervalSup_nonneg g k])
        (fun k ↦ by split_ifs <;> [exact unitIntervalSup_nonneg g k; exact le_rfl]) hsum_u
    have hadd := h1.tsum_add h2
    have hEq : (fun k : ℤ ↦ (if k ∈ I then unitIntervalSup g k else 0) +
        (if k ∈ I then 0 else unitIntervalSup g k)) = unitIntervalSup g := by
      ext k; by_cases hk : k ∈ I <;> simp [hk]
    have hfin_sum : (∑' k : ℤ, if k ∈ I then unitIntervalSup g k else 0) =
        ∑ k ∈ I, unitIntervalSup g k := by
      rw [tsum_eq_sum (s := I) (fun k hk ↦ by simp [hk])]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
    rw [hEq, hfin_sum] at hadd
    exact ⟨K, hK1, by linarith⟩
  obtain ⟨K, hK1, htail_lt⟩ := htail_ev
  set a : ℝ := -(K : ℝ)
  set b : ℝ := (K : ℝ)
  have hab : a < b := by
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
    dsimp only [a, b]; linarith
  set tailSup : ℝ :=
    ∑' k : ℤ, if k ∈ Finset.Ico (-(K : ℤ)) (K : ℤ) then 0 else unitIntervalSup g k
  have htail_nn : 0 ≤ tailSup := tsum_nonneg fun k ↦ by
    split_ifs <;> [exact le_rfl; exact unitIntervalSup_nonneg g k]
  have hcov_Ioc : (⋃ k ∈ Finset.Ico (-(K : ℤ)) (K : ℤ), Set.Ioc (k : ℝ) ((k : ℝ) + 1)) =
      Set.Ioc a b := by
    ext t; simp only [Set.mem_iUnion, Finset.mem_Ico, exists_prop, Set.mem_Ioc]
    constructor
    · rintro ⟨k, ⟨hk1, hk2⟩, ht1, ht2⟩
      have hk1' : a ≤ (k : ℝ) := by dsimp only [a]; exact_mod_cast hk1
      have hk2' : (k : ℝ) + 1 ≤ b := by
        dsimp only [b]; exact_mod_cast (Int.add_one_le_iff.mpr hk2)
      exact ⟨hk1'.trans_lt ht1, le_trans ht2 hk2'⟩
    · rintro ⟨hta, htb⟩
      refine ⟨⌈t⌉ - 1, ⟨?_, ?_⟩, ?_, ?_⟩
      · have : (-(K : ℤ) : ℝ) < (⌈t⌉ : ℝ) := by
          have : a < t := hta
          dsimp only [a] at this
          exact lt_of_lt_of_le (by exact_mod_cast this) (Int.le_ceil t)
        have : -(K : ℤ) < ⌈t⌉ := by exact_mod_cast this
        omega
      · have hle : ⌈t⌉ ≤ (K : ℤ) := Int.ceil_le.mpr (by exact_mod_cast htb)
        omega
      · push_cast; linarith [Int.ceil_lt_add_one t]
      · push_cast; linarith [Int.le_ceil t]
  have hint_g_compl : |∫ t in (Set.Ioc a b)ᶜ, g t| ≤ tailSup := by
    have h1 : |∫ t in (Set.Ioc a b)ᶜ, g t| ≤ ∫ t in (Set.Ioc a b)ᶜ, |g t| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun t ↦ g t)
    have h2 : ENNReal.ofReal (∫ t in (Set.Ioc a b)ᶜ, |g t|) ≤ ENNReal.ofReal tailSup := by
      rw [ofReal_integral_eq_lintegral_ofReal hg.integrable.abs.integrableOn
        (ae_of_all _ fun _ ↦ abs_nonneg _), ← lintegral_indicator measurableSet_Ioc.compl]
      have hpt : ∀ t : ℝ, (Set.Ioc a b)ᶜ.indicator (fun t ↦ ENNReal.ofReal |g t|) t ≤
          ∑' k : ℤ, (Set.Ioc (k : ℝ) ((k : ℝ) + 1)).indicator
            (fun _ ↦ ENNReal.ofReal (if k ∈ Finset.Ico (-(K : ℤ)) (K : ℤ) then 0
              else unitIntervalSup g k)) t := fun t ↦ by
        by_cases ht : t ∈ (Set.Ioc a b)ᶜ
        · rw [Set.indicator_of_mem ht]
          set k : ℤ := ⌈t⌉ - 1
          have hmem : t ∈ Set.Ioc (k : ℝ) ((k : ℝ) + 1) := by
            dsimp only [k]; push_cast
            exact ⟨by linarith [Int.ceil_lt_add_one t], by linarith [Int.le_ceil t]⟩
          have hknot : k ∉ Finset.Ico (-(K : ℤ)) (K : ℤ) := fun hkin ↦
            ht (hcov_Ioc ▸ Set.mem_iUnion₂.mpr ⟨k, hkin, hmem⟩)
          calc ENNReal.ofReal |g t| ≤ ENNReal.ofReal (unitIntervalSup g k) :=
                ENNReal.ofReal_le_ofReal (hg.summableUnitIntervalSup.abs_le_unitIntervalSup hmem)
            _ = (Set.Ioc (k : ℝ) ((k : ℝ) + 1)).indicator
                  (fun _ ↦ ENNReal.ofReal (if k ∈ Finset.Ico (-(K : ℤ)) (K : ℤ) then 0
                    else unitIntervalSup g k)) t := by
                simp [Set.indicator_of_mem hmem, hknot]
            _ ≤ _ := le_tsum (f := fun j : ℤ ↦
                (Set.Ioc (j : ℝ) ((j : ℝ) + 1)).indicator
                  (fun _ ↦ ENNReal.ofReal (if j ∈ Finset.Ico (-(K : ℤ)) (K : ℤ) then 0
                    else unitIntervalSup g j)) t) k
        · rw [Set.indicator_of_notMem ht]; exact zero_le
      calc ∫⁻ t, (Set.Ioc a b)ᶜ.indicator (fun t ↦ ENNReal.ofReal |g t|) t
          ≤ ∫⁻ t, ∑' k : ℤ, (Set.Ioc (k : ℝ) ((k : ℝ) + 1)).indicator
              (fun _ ↦ ENNReal.ofReal (if k ∈ Finset.Ico (-(K : ℤ)) (K : ℤ) then 0
                else unitIntervalSup g k)) t := lintegral_mono hpt
        _ = ∑' k : ℤ, ENNReal.ofReal (if k ∈ Finset.Ico (-(K : ℤ)) (K : ℤ) then 0
              else unitIntervalSup g k) := by
            rw [lintegral_tsum
              (fun _ ↦ (measurable_const.indicator measurableSet_Ioc).aemeasurable)]
            refine tsum_congr fun k ↦ ?_
            rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const, Real.volume_Ioc,
              add_sub_cancel_left, ENNReal.ofReal_one, mul_one]
        _ = ENNReal.ofReal tailSup := by
            have hsum_t : Summable (fun k : ℤ ↦ if k ∈ Finset.Ico (-(K : ℤ)) (K : ℤ) then 0
                else unitIntervalSup g k) :=
              Summable.of_nonneg_of_le
                (fun k ↦ by split_ifs <;> [exact le_rfl; exact unitIntervalSup_nonneg g k])
                (fun k ↦ by split_ifs <;> [exact unitIntervalSup_nonneg g k; exact le_rfl]) hsum_u
            exact (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by
              split_ifs <;> [exact le_rfl; exact unitIntervalSup_nonneg g k]) hsum_t).symm
    exact h1.trans ((ENNReal.ofReal_le_ofReal_iff htail_nn).mp h2)
  have htail_conv' : ∀ n : ℕ, 1 ≤ n → ∀ s : ℝ,
      |Real.sqrt (n : ℝ) *
        ∫ x in {x : ℝ | x + s ∉ Set.Ioc a b}, g (x + s) ∂(μ.convolutionPower n)| ≤
        C₀ * tailSup := fun n hn s ↦ by
    set S_c : Set ℝ := {x : ℝ | x + s ∉ Set.Ioc a b}
    have hS_meas : MeasurableSet S_c :=
      (measurableSet_Ioc.preimage (measurable_id.add_const s)).compl
    have hint_s : Integrable (fun x ↦ g (x + s)) (μ.convolutionPower n) :=
      integrable_comp_add_right_of_dri _ hg hg_meas s
    have h1 : |∫ x in S_c, g (x + s) ∂(μ.convolutionPower n)| ≤
        ∫ x in S_c, |g (x + s)| ∂(μ.convolutionPower n) := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x ↦ g (x + s))
    have hpt : ∀ x : ℝ, S_c.indicator (fun x ↦ ENNReal.ofReal |g (x + s)|) x ≤
        ∑' k : ℤ, (Set.Ioc ((k : ℝ) - s) ((k : ℝ) - s + 1)).indicator
          (fun _ ↦ ENNReal.ofReal (if k ∈ Finset.Ico (-(K : ℤ)) (K : ℤ) then 0
            else unitIntervalSup g k)) x := fun x ↦ by
      by_cases hx : x ∈ S_c
      · rw [Set.indicator_of_mem hx]
        set k : ℤ := ⌈x + s⌉ - 1
        have hmem : x + s ∈ Set.Ioc (k : ℝ) ((k : ℝ) + 1) := by
          dsimp only [k]; push_cast
          exact ⟨by linarith [Int.ceil_lt_add_one (x + s)], by linarith [Int.le_ceil (x + s)]⟩
        have hknot : k ∉ Finset.Ico (-(K : ℤ)) (K : ℤ) := fun hkin ↦
          hx (hcov_Ioc ▸ Set.mem_iUnion₂.mpr ⟨k, hkin, hmem⟩)
        have hxI : x ∈ Set.Ioc ((k : ℝ) - s) ((k : ℝ) - s + 1) :=
          ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
        calc ENNReal.ofReal |g (x + s)| ≤ ENNReal.ofReal (unitIntervalSup g k) :=
              ENNReal.ofReal_le_ofReal (hg.summableUnitIntervalSup.abs_le_unitIntervalSup hmem)
          _ = (Set.Ioc ((k : ℝ) - s) ((k : ℝ) - s + 1)).indicator
                (fun _ ↦ ENNReal.ofReal (if k ∈ Finset.Ico (-(K : ℤ)) (K : ℤ) then 0
                  else unitIntervalSup g k)) x := by
              simp [Set.indicator_of_mem hxI, hknot]
          _ ≤ _ := le_tsum (f := fun j : ℤ ↦
              (Set.Ioc ((j : ℝ) - s) ((j : ℝ) - s + 1)).indicator
                (fun _ ↦ ENNReal.ofReal (if j ∈ Finset.Ico (-(K : ℤ)) (K : ℤ) then 0
                  else unitIntervalSup g j)) x) k
      · rw [Set.indicator_of_notMem hx]; exact zero_le
    have hmul_enn : ENNReal.ofReal (Real.sqrt (n : ℝ) *
          ∫ x in S_c, |g (x + s)| ∂(μ.convolutionPower n)) ≤ ENNReal.ofReal (C₀ * tailSup) := by
      rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _),
        ofReal_integral_eq_lintegral_ofReal hint_s.abs.integrableOn
          (ae_of_all _ fun _ ↦ abs_nonneg _),
        ← lintegral_indicator hS_meas]
      calc ENNReal.ofReal (Real.sqrt (n : ℝ)) *
            ∫⁻ x, S_c.indicator (fun x ↦ ENNReal.ofReal |g (x + s)|) x ∂(μ.convolutionPower n)
          ≤ ENNReal.ofReal (Real.sqrt (n : ℝ)) *
              ∫⁻ x, ∑' k : ℤ, (Set.Ioc ((k : ℝ) - s) ((k : ℝ) - s + 1)).indicator
                (fun _ ↦ ENNReal.ofReal (if k ∈ Finset.Ico (-(K : ℤ)) (K : ℤ) then 0
                  else unitIntervalSup g k)) x ∂(μ.convolutionPower n) := by
            gcongr; exact hpt _
        _ = ∑' k : ℤ, ENNReal.ofReal (if k ∈ Finset.Ico (-(K : ℤ)) (K : ℤ) then 0
                else unitIntervalSup g k) *
              (ENNReal.ofReal (Real.sqrt (n : ℝ)) *
                (μ.convolutionPower n) (Set.Ioc ((k : ℝ) - s) (((k : ℝ) - s) + 1))) := by
            rw [lintegral_tsum
                (fun _ ↦ (measurable_const.indicator measurableSet_Ioc).aemeasurable),
              ← ENNReal.tsum_mul_left]
            refine tsum_congr fun k ↦ ?_
            rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const]
            ring
        _ ≤ ∑' k : ℤ, ENNReal.ofReal (if k ∈ Finset.Ico (-(K : ℤ)) (K : ℤ) then 0
                else unitIntervalSup g k) * ENNReal.ofReal C₀ := by
            refine tsum_le_tsum fun k ↦ ?_
            gcongr
            have hfin : (μ.convolutionPower n) (Set.Ioc ((k : ℝ) - s) (((k : ℝ) - s) + 1)) ≠ ⊤ :=
              measure_ne_top _ _
            rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (hunit n hn ((k : ℝ) - s))
        _ = ENNReal.ofReal (C₀ * tailSup) := by
            have hsum_t : Summable (fun k : ℤ ↦ (if k ∈ Finset.Ico (-(K : ℤ)) (K : ℤ) then 0
                else unitIntervalSup g k) * C₀) :=
              (Summable.of_nonneg_of_le
                (fun k ↦ by split_ifs <;> [exact le_rfl; exact unitIntervalSup_nonneg g k])
                (fun k ↦ by split_ifs <;> [exact unitIntervalSup_nonneg g k; exact le_rfl])
                hsum_u).mul_right C₀
            have hterm_eq : ∀ k : ℤ,
                ENNReal.ofReal (if k ∈ Finset.Ico (-(K : ℤ)) (K : ℤ) then 0
                  else unitIntervalSup g k) * ENNReal.ofReal C₀ =
                ENNReal.ofReal ((if k ∈ Finset.Ico (-(K : ℤ)) (K : ℤ) then 0
                  else unitIntervalSup g k) * C₀) := fun k ↦
              (ENNReal.ofReal_mul
                (by split_ifs <;> [exact le_rfl; exact unitIntervalSup_nonneg g k])).symm
            simp_rw [hterm_eq]
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by
                split_ifs <;> [simp; exact mul_nonneg (unitIntervalSup_nonneg g k) hC₀.le])
                hsum_t,
              tsum_mul_right, mul_comm _ C₀]
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt (n : ℝ) * |∫ x in S_c, g (x + s) ∂(μ.convolutionPower n)|
        ≤ Real.sqrt (n : ℝ) * ∫ x in S_c, |g (x + s)| ∂(μ.convolutionPower n) :=
          mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
      _ ≤ C₀ * tailSup :=
          (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC₀.le htail_nn)).mp hmul_enn
  set η_osc : ℝ := ε / (8 * (D + 1))
  have hη_osc : 0 < η_osc := by positivity
  obtain ⟨π₀, hπ₀p, hOsc⟩ := exists_darboux_boxes_osc_Ioc hab (hg.isRiemannIntegrableOn a b) hη_osc
  let m (J : BoxIntegral.Box (Fin 1)) : ℝ := sInf (g '' Set.Icc (J.lower 0) (J.upper 0))
  let M_b (J : BoxIntegral.Box (Fin 1)) : ℝ := sSup (g '' Set.Icc (J.lower 0) (J.upper 0))
  have hmM_bd : ∀ J : BoxIntegral.Box (Fin 1), |m J| ≤ M₀ ∧ |M_b J| ≤ M₀ := fun J ↦ by
    have hne : (g '' Set.Icc (J.lower 0) (J.upper 0)).Nonempty :=
      ⟨g (J.upper 0), J.upper 0, ⟨(J.lower_lt_upper 0).le, le_rfl⟩, rfl⟩
    have hba_ab : BddAbove (g '' Set.Icc (J.lower 0) (J.upper 0)) :=
      ⟨M₀, by rintro _ ⟨t, _, rfl⟩; exact (le_abs_self _).trans (hM_bd t)⟩
    have hbb_ab : BddBelow (g '' Set.Icc (J.lower 0) (J.upper 0)) :=
      ⟨-M₀, by rintro _ ⟨t, _, rfl⟩; linarith [neg_abs_le (g t), hM_bd t]⟩
    have h1 : -M₀ ≤ m J :=
      le_csInf hne (by rintro _ ⟨t, _, rfl⟩; linarith [neg_abs_le (g t), hM_bd t])
    have h2 : M_b J ≤ M₀ :=
      csSup_le hne (by rintro _ ⟨t, _, rfl⟩; exact (le_abs_self _).trans (hM_bd t))
    have hle : m J ≤ M_b J :=
      (csInf_le hbb_ab ⟨J.upper 0, ⟨(J.lower_lt_upper 0).le, le_rfl⟩, rfl⟩).trans
        (le_csSup hba_ab ⟨J.upper 0, ⟨(J.lower_lt_upper 0).le, le_rfl⟩, rfl⟩)
    exact ⟨abs_le.mpr ⟨h1, hle.trans h2⟩, abs_le.mpr ⟨h1.trans hle, h2⟩⟩
  set δ_box : ℝ := ε / (8 * ((π₀.boxes.card : ℝ) + 1) * (M₀ + 1))
  have hδ_box : 0 < δ_box := by positivity
  have hbox_ev : ∀ J ∈ π₀.boxes, ∀ᶠ n : ℕ in atTop, ∀ s : ℝ,
      |Real.sqrt (n : ℝ) *
          (μ.convolutionPower n).real {x | x + s ∈ Set.Ioc (J.lower 0) (J.upper 0)} -
        ((J.upper 0 - J.lower 0) * D) * Real.exp (-s ^ 2 / (2 * v * (n : ℝ)))| < δ_box :=
    fun J _ ↦ by
      simpa only [D, mul_one_div] using tendsto_forall_sqrt_mul_measureReal_Ioc_add_sub_gaussian
        hNonLat hL2 hMean hVar (J.lower_lt_upper 0) δ_box hδ_box
  have hall_boxes : ∀ᶠ n : ℕ in atTop, ∀ J ∈ π₀.boxes, ∀ s : ℝ,
      |Real.sqrt (n : ℝ) *
          (μ.convolutionPower n).real {x | x + s ∈ Set.Ioc (J.lower 0) (J.upper 0)} -
        ((J.upper 0 - J.lower 0) * D) * Real.exp (-s ^ 2 / (2 * v * (n : ℝ)))| < δ_box :=
    (Filter.eventually_all_finset π₀.boxes).mpr hbox_ev
  have hJ_mem (J : BoxIntegral.Box (Fin 1)) (hJ : J ∈ π₀.boxes) {t : ℝ}
      (ht : t ∈ Set.Ioc (J.lower 0) (J.upper 0)) : t ∈ Set.Ioc a b :=
    TauCeti.BoxIntegral.mem_intervalBox.mp (π₀.le_of_mem' J hJ (fun i ↦ Fin.eq_zero i ▸ ht))
  have hcov_pi : Set.Ioc a b = ⋃ J ∈ π₀.boxes, Set.Ioc (J.lower 0) (J.upper 0) := by
    ext t; simp only [Set.mem_iUnion]
    constructor
    · intro ht
      have hI : (fun _ : Fin 1 ↦ t) ∈ (TauCeti.BoxIntegral.intervalBox a b hab : Set (Fin 1 → ℝ)) :=
        TauCeti.BoxIntegral.mem_intervalBox.mpr ht
      rw [← hπ₀p.iUnion_eq, BoxIntegral.Prepartition.mem_iUnion] at hI
      obtain ⟨J, hJ, htJ⟩ := hI
      exact ⟨J, hJ, htJ 0⟩
    · rintro ⟨J, hJ, htJ⟩; exact hJ_mem J hJ htJ
  have hdisj_pi : Set.PairwiseDisjoint (π₀.boxes : Set (BoxIntegral.Box (Fin 1)))
      (fun J ↦ Set.Ioc (J.lower 0) (J.upper 0)) := fun J₁ hJ₁ J₂ hJ₂ hne ↦
    Set.disjoint_left.mpr fun t ht₁ ht₂ ↦
      Set.disjoint_left.mp (π₀.pairwiseDisjoint hJ₁ hJ₂ hne)
        (fun i ↦ Fin.eq_zero i ▸ ht₁) (fun i ↦ Fin.eq_zero i ▸ ht₂)
  have hg_Ioc_sand :
      (∑ J ∈ π₀.boxes, m J * (J.upper 0 - J.lower 0)) ≤ ∫ t in Set.Ioc a b, g t ∧
      ∫ t in Set.Ioc a b, g t ≤ ∑ J ∈ π₀.boxes, M_b J * (J.upper 0 - J.lower 0) := by
    have hg_intJ : ∀ J ∈ π₀.boxes, IntegrableOn g (Set.Ioc (J.lower 0) (J.upper 0)) := fun J hJ ↦
      (hg.isRiemannIntegrableOn a b).integrableOn_Ioc.mono_set (fun _ ht ↦ hJ_mem J hJ ht)
    rw [hcov_pi, integral_biUnion_finset π₀.boxes (fun _ _ ↦ measurableSet_Ioc) hdisj_pi hg_intJ]
    have hne : ∀ J : BoxIntegral.Box (Fin 1), (g '' Set.Icc (J.lower 0) (J.upper 0)).Nonempty :=
      fun J ↦ ⟨g (J.upper 0), J.upper 0, ⟨(J.lower_lt_upper 0).le, le_rfl⟩, rfl⟩
    have hba_ab : ∀ J : BoxIntegral.Box (Fin 1), BddAbove (g '' Set.Icc (J.lower 0) (J.upper 0)) :=
      fun _ ↦ ⟨M₀, by rintro _ ⟨t, _, rfl⟩; exact (le_abs_self _).trans (hM_bd t)⟩
    have hbb_ab : ∀ J : BoxIntegral.Box (Fin 1), BddBelow (g '' Set.Icc (J.lower 0) (J.upper 0)) :=
      fun _ ↦ ⟨-M₀, by rintro _ ⟨t, _, rfl⟩; linarith [neg_abs_le (g t), hM_bd t]⟩
    constructor
    · refine Finset.sum_le_sum fun J hJ ↦ ?_
      have hvol : volume.real (Set.Ioc (J.lower 0) (J.upper 0)) = J.upper 0 - J.lower 0 := by
        rw [measureReal_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr (J.lower_lt_upper 0).le)]
      rw [← hvol, show m J * volume.real (Set.Ioc (J.lower 0) (J.upper 0)) =
          ∫ _ in Set.Ioc (J.lower 0) (J.upper 0), m J by
            rw [setIntegral_const, smul_eq_mul, mul_comm]]
      exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (hg_intJ J hJ)
        measurableSet_Ioc fun t ht ↦ csInf_le (hbb_ab J) ⟨t, Set.Ioc_subset_Icc_self ht, rfl⟩
    · refine Finset.sum_le_sum fun J hJ ↦ ?_
      have hvol : volume.real (Set.Ioc (J.lower 0) (J.upper 0)) = J.upper 0 - J.lower 0 := by
        rw [measureReal_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr (J.lower_lt_upper 0).le)]
      rw [← hvol, show M_b J * volume.real (Set.Ioc (J.lower 0) (J.upper 0)) =
          ∫ _ in Set.Ioc (J.lower 0) (J.upper 0), M_b J by
            rw [setIntegral_const, smul_eq_mul, mul_comm]]
      exact setIntegral_mono_on (hg_intJ J hJ) (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        measurableSet_Ioc fun t ht ↦ le_csSup (hba_ab J) ⟨t, Set.Ioc_subset_Icc_self ht, rfl⟩
  filter_upwards [Filter.eventually_ge_atTop 1, hall_boxes] with n hn hboxes s
  have hint_s : Integrable (fun x ↦ g (x + s)) (μ.convolutionPower n) :=
    integrable_comp_add_right_of_dri _ hg hg_meas s
  set S_in : Set ℝ := {x : ℝ | x + s ∈ Set.Ioc a b}
  have hS_in_meas : MeasurableSet S_in := measurableSet_Ioc.preimage (measurable_id.add_const s)
  have hsplit_g : ∫ x, g (x + s) ∂(μ.convolutionPower n) =
      (∫ x in S_in, g (x + s) ∂(μ.convolutionPower n)) +
        ∫ x in S_inᶜ, g (x + s) ∂(μ.convolutionPower n) :=
    (integral_add_compl hS_in_meas hint_s).symm
  have hsplit_int : ∫ t : ℝ, g t = (∫ t in Set.Ioc a b, g t) + ∫ t in (Set.Ioc a b)ᶜ, g t :=
    (integral_add_compl measurableSet_Ioc hg.integrable).symm
  have hS_cov : S_in = ⋃ J ∈ π₀.boxes, {x : ℝ | x + s ∈ Set.Ioc (J.lower 0) (J.upper 0)} := by
    ext x; simp only [S_in, Set.mem_ofPred_eq, Set.mem_iUnion, hcov_pi]
  have hS_disj : Set.PairwiseDisjoint (π₀.boxes : Set (BoxIntegral.Box (Fin 1)))
      (fun J ↦ {x : ℝ | x + s ∈ Set.Ioc (J.lower 0) (J.upper 0)}) := fun J₁ hJ₁ J₂ hJ₂ hne ↦
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
      Set.disjoint_left.mp (hdisj_pi hJ₁ hJ₂ hne) hx₁ hx₂
  have hg_in_sand :
      (∑ J ∈ π₀.boxes, m J *
          (μ.convolutionPower n).real {x | x + s ∈ Set.Ioc (J.lower 0) (J.upper 0)}) ≤
        ∫ x in S_in, g (x + s) ∂(μ.convolutionPower n) ∧
      ∫ x in S_in, g (x + s) ∂(μ.convolutionPower n) ≤
        ∑ J ∈ π₀.boxes, M_b J *
          (μ.convolutionPower n).real {x | x + s ∈ Set.Ioc (J.lower 0) (J.upper 0)} := by
    have hmeasJ : ∀ J : BoxIntegral.Box (Fin 1),
        MeasurableSet {x : ℝ | x + s ∈ Set.Ioc (J.lower 0) (J.upper 0)} :=
      fun _ ↦ measurableSet_Ioc.preimage (measurable_id.add_const s)
    rw [hS_cov, integral_biUnion_finset π₀.boxes (fun J _ ↦ hmeasJ J) hS_disj
      (fun J _ ↦ hint_s.integrableOn)]
    have hba_ab : ∀ J : BoxIntegral.Box (Fin 1), BddAbove (g '' Set.Icc (J.lower 0) (J.upper 0)) :=
      fun _ ↦ ⟨M₀, by rintro _ ⟨t, _, rfl⟩; exact (le_abs_self _).trans (hM_bd t)⟩
    have hbb_ab : ∀ J : BoxIntegral.Box (Fin 1), BddBelow (g '' Set.Icc (J.lower 0) (J.upper 0)) :=
      fun _ ↦ ⟨-M₀, by rintro _ ⟨t, _, rfl⟩; linarith [neg_abs_le (g t), hM_bd t]⟩
    constructor
    · refine Finset.sum_le_sum fun J hJ ↦ ?_
      rw [show m J * (μ.convolutionPower n).real {x | x + s ∈ Set.Ioc (J.lower 0) (J.upper 0)} =
          ∫ _ in {x | x + s ∈ Set.Ioc (J.lower 0) (J.upper 0)}, m J ∂(μ.convolutionPower n) by
        rw [setIntegral_const, smul_eq_mul, mul_comm]]
      exact setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
        hint_s.integrableOn (hmeasJ J) fun x hx ↦
          csInf_le (hbb_ab J) ⟨x + s, Set.Ioc_subset_Icc_self hx, rfl⟩
    · refine Finset.sum_le_sum fun J hJ ↦ ?_
      rw [show M_b J * (μ.convolutionPower n).real {x | x + s ∈ Set.Ioc (J.lower 0) (J.upper 0)} =
          ∫ _ in {x | x + s ∈ Set.Ioc (J.lower 0) (J.upper 0)}, M_b J ∂(μ.convolutionPower n) by
        rw [setIntegral_const, smul_eq_mul, mul_comm]]
      exact setIntegral_mono_on hint_s.integrableOn
        (integrableOn_const (hs := measure_ne_top _ _)) (hmeasJ J) fun x hx ↦
          le_csSup (hba_ab J) ⟨x + s, Set.Ioc_subset_Icc_self hx, rfl⟩
  set E : ℝ := Real.exp (-s ^ 2 / (2 * v * (n : ℝ)))
  have hE_nn : 0 ≤ E := (Real.exp_pos _).le
  have hE_le : E ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg s)) (by positivity))
  have hboxes_sum : ∀ (w : BoxIntegral.Box (Fin 1) → ℝ), (∀ J, |w J| ≤ M₀) →
      |∑ J ∈ π₀.boxes, w J * (Real.sqrt (n : ℝ) *
          (μ.convolutionPower n).real {x | x + s ∈ Set.Ioc (J.lower 0) (J.upper 0)}) -
        ∑ J ∈ π₀.boxes, w J * ((J.upper 0 - J.lower 0) * D * E)| ≤ ε / 8 := fun w hw ↦ by
    rw [← Finset.sum_sub_distrib]
    calc |∑ J ∈ π₀.boxes, (w J * (Real.sqrt (n : ℝ) *
            (μ.convolutionPower n).real {x | x + s ∈ Set.Ioc (J.lower 0) (J.upper 0)}) -
          w J * ((J.upper 0 - J.lower 0) * D * E))|
        ≤ ∑ J ∈ π₀.boxes, |w J * (Real.sqrt (n : ℝ) *
            (μ.convolutionPower n).real {x | x + s ∈ Set.Ioc (J.lower 0) (J.upper 0)}) -
          w J * ((J.upper 0 - J.lower 0) * D * E)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ J ∈ π₀.boxes, |w J| * |Real.sqrt (n : ℝ) *
            (μ.convolutionPower n).real {x | x + s ∈ Set.Ioc (J.lower 0) (J.upper 0)} -
          ((J.upper 0 - J.lower 0) * D) * E| := by
          refine Finset.sum_congr rfl fun J _ ↦ by rw [← mul_sub, abs_mul, mul_assoc]
      _ ≤ ∑ _J ∈ π₀.boxes, M₀ * δ_box := Finset.sum_le_sum fun J hJ ↦
          mul_le_mul (hw J) (hboxes J hJ s).le (abs_nonneg _) (by linarith [abs_nonneg (w J)])
      _ = (π₀.boxes.card : ℝ) * M₀ * δ_box := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ((π₀.boxes.card : ℝ) + 1) * (M₀ + 1) * δ_box := by gcongr <;> linarith
      _ = ε / 8 := by dsimp only [δ_box]; field_simp [((by positivity :
          0 < ((π₀.boxes.card : ℝ) + 1) * (M₀ + 1))).ne']
  have hlo_sum := hboxes_sum m (fun J ↦ (hmM_bd J).1)
  have hhi_sum := hboxes_sum M_b (fun J ↦ (hmM_bd J).2)
  have hosc_DE : (∑ J ∈ π₀.boxes, M_b J * ((J.upper 0 - J.lower 0) * D * E) -
      ∑ J ∈ π₀.boxes, m J * ((J.upper 0 - J.lower 0) * D * E)) ≤ ε / 8 := by
    have hrew : (∑ J ∈ π₀.boxes, M_b J * ((J.upper 0 - J.lower 0) * D * E) -
        ∑ J ∈ π₀.boxes, m J * ((J.upper 0 - J.lower 0) * D * E)) =
        (∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * (M_b J - m J)) * D * E := by
      rw [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun J _ ↦ by ring
    rw [hrew]
    calc (∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * (M_b J - m J)) * D * E
        ≤ (η_osc * D) * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hOsc hD.le) hE_le hE_nn
          (mul_nonneg hη_osc.le hD.le)
      _ = η_osc * D := mul_one _
      _ ≤ ε / 8 := by
          dsimp only [η_osc]
          calc ε / (8 * (D + 1)) * D = (ε / 8) * (D / (D + 1)) := by
                field_simp [(by linarith : (0 : ℝ) < D + 1).ne']
            _ ≤ (ε / 8) * 1 :=
                mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith))
                  (by positivity)
            _ = ε / 8 := mul_one _
  have hmain_err : |Real.sqrt (n : ℝ) * ∫ x in S_in, g (x + s) ∂(μ.convolutionPower n) -
      D * E * ∫ t in Set.Ioc a b, g t| ≤ ε / 4 := by
    have h1 : Real.sqrt (n : ℝ) * ∫ x in S_in, g (x + s) ∂(μ.convolutionPower n) ≥
        ∑ J ∈ π₀.boxes, m J * (Real.sqrt (n : ℝ) *
          (μ.convolutionPower n).real {x | x + s ∈ Set.Ioc (J.lower 0) (J.upper 0)}) := by
      calc ∑ J ∈ π₀.boxes, m J * (Real.sqrt (n : ℝ) *
              (μ.convolutionPower n).real {x | x + s ∈ Set.Ioc (J.lower 0) (J.upper 0)})
          = Real.sqrt (n : ℝ) * ∑ J ∈ π₀.boxes, m J *
              (μ.convolutionPower n).real {x | x + s ∈ Set.Ioc (J.lower 0) (J.upper 0)} := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun J _ ↦ by ring
        _ ≤ Real.sqrt (n : ℝ) * ∫ x in S_in, g (x + s) ∂(μ.convolutionPower n) :=
            mul_le_mul_of_nonneg_left hg_in_sand.1 (Real.sqrt_nonneg _)
    have h2 : Real.sqrt (n : ℝ) * ∫ x in S_in, g (x + s) ∂(μ.convolutionPower n) ≤
        ∑ J ∈ π₀.boxes, M_b J * (Real.sqrt (n : ℝ) *
          (μ.convolutionPower n).real {x | x + s ∈ Set.Ioc (J.lower 0) (J.upper 0)}) := by
      calc Real.sqrt (n : ℝ) * ∫ x in S_in, g (x + s) ∂(μ.convolutionPower n)
          ≤ Real.sqrt (n : ℝ) * ∑ J ∈ π₀.boxes, M_b J *
              (μ.convolutionPower n).real {x | x + s ∈ Set.Ioc (J.lower 0) (J.upper 0)} :=
            mul_le_mul_of_nonneg_left hg_in_sand.2 (Real.sqrt_nonneg _)
        _ = ∑ J ∈ π₀.boxes, M_b J * (Real.sqrt (n : ℝ) *
              (μ.convolutionPower n).real {x | x + s ∈ Set.Ioc (J.lower 0) (J.upper 0)}) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun J _ ↦ by ring
    have h3 : (∑ J ∈ π₀.boxes, m J * ((J.upper 0 - J.lower 0) * D * E)) ≤
        D * E * ∫ t in Set.Ioc a b, g t := by
      have hmul := mul_le_mul_of_nonneg_left hg_Ioc_sand.1 (mul_nonneg hD.le hE_nn)
      rw [Finset.mul_sum] at hmul
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun J _ ↦ by ring)) hmul
    have h4 : D * E * ∫ t in Set.Ioc a b, g t ≤
        ∑ J ∈ π₀.boxes, M_b J * ((J.upper 0 - J.lower 0) * D * E) := by
      have hmul := mul_le_mul_of_nonneg_left hg_Ioc_sand.2 (mul_nonneg hD.le hE_nn)
      rw [Finset.mul_sum] at hmul
      exact hmul.trans_eq (Finset.sum_congr rfl fun J _ ↦ by ring)
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hlo_sum).1, (abs_le.mp hhi_sum).2],
      by linarith [(abs_le.mp hlo_sum).1, (abs_le.mp hhi_sum).2]⟩
  have htail_1 : |Real.sqrt (n : ℝ) * ∫ x in S_inᶜ, g (x + s) ∂(μ.convolutionPower n)| ≤
      C₀ * tailSup := htail_conv' n hn s
  have htail_2 : |D * E * ∫ t in (Set.Ioc a b)ᶜ, g t| ≤ D * tailSup := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hD.le hE_nn)]
    calc D * E * |∫ t in (Set.Ioc a b)ᶜ, g t|
        ≤ D * 1 * tailSup := mul_le_mul (mul_le_mul_of_nonneg_left hE_le hD.le) hint_g_compl
            (abs_nonneg _) (by positivity)
      _ = D * tailSup := by ring
  have htail_sum : C₀ * tailSup + D * tailSup < ε / 4 := by
    calc C₀ * tailSup + D * tailSup = (C₀ + D) * tailSup := by ring
      _ ≤ (C₀ + D + 1) * tailSup := mul_le_mul_of_nonneg_right (by linarith) htail_nn
      _ < (C₀ + D + 1) * (ε / (8 * (C₀ + D + 1))) := mul_lt_mul_of_pos_left htail_lt (by positivity)
      _ = ε / 8 := by field_simp [(by positivity : 0 < C₀ + D + 1).ne']
      _ < ε / 4 := by linarith
  have hsplit_err : Real.sqrt (n : ℝ) * ∫ x, g (x + s) ∂(μ.convolutionPower n) -
      D * E * ∫ x, g x =
      (Real.sqrt (n : ℝ) * ∫ x in S_in, g (x + s) ∂(μ.convolutionPower n) -
        D * E * ∫ t in Set.Ioc a b, g t) +
      Real.sqrt (n : ℝ) * ∫ x in S_inᶜ, g (x + s) ∂(μ.convolutionPower n) -
      D * E * ∫ t in (Set.Ioc a b)ᶜ, g t := by
    rw [hsplit_g, hsplit_int]; ring
  rw [show (1 / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (-s ^ 2 / (2 * v * (n : ℝ))) * ∫ x, g x =
      D * E * ∫ x, g x by rfl, hsplit_err]
  have htri1 := abs_sub ((Real.sqrt (n : ℝ) * ∫ x in S_in, g (x + s) ∂(μ.convolutionPower n) -
      D * E * ∫ t in Set.Ioc a b, g t) +
      Real.sqrt (n : ℝ) * ∫ x in S_inᶜ, g (x + s) ∂(μ.convolutionPower n))
    (D * E * ∫ t in (Set.Ioc a b)ᶜ, g t)
  have htri2 := abs_add_le (Real.sqrt (n : ℝ) * ∫ x in S_in, g (x + s) ∂(μ.convolutionPower n) -
      D * E * ∫ t in Set.Ioc a b, g t)
    (Real.sqrt (n : ℝ) * ∫ x in S_inᶜ, g (x + s) ∂(μ.convolutionPower n))
  linarith

/-- **Uniform DRI expectation local CLT (all `s ∈ ℝ`, supremum form)**. -/
theorem tendsto_iSup_abs_sqrt_mul_integral_convolutionPower_sub_gaussian
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hNonLat : IsNonLattice μ)
    (hL2 : MemLp id 2 μ) (hMean : ∫ x, x ∂μ = 0) (hVar : 0 < variance id μ)
    {g : ℝ → ℝ} (hg : IsDirectlyRiemannIntegrable g) (hg_meas : Measurable g) :
    Tendsto (fun n : ℕ ↦ ⨆ s : ℝ,
      |Real.sqrt (n : ℝ) * ∫ x, g (x + s) ∂(μ.convolutionPower n) -
        (1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (variance id μ))) *
          Real.exp (-s ^ 2 / (2 * variance id μ * (n : ℝ))) * ∫ x, g x|)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (tendsto_forall_sqrt_mul_integral_convolutionPower_sub_gaussian
      hNonLat hL2 hMean hVar hg hg_meas (ε / 2) (half_pos hε))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hsup_nn : 0 ≤ ⨆ s : ℝ, |Real.sqrt (n : ℝ) * ∫ x, g (x + s) ∂(μ.convolutionPower n) -
      (1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (variance id μ))) *
        Real.exp (-s ^ 2 / (2 * variance id μ * (n : ℝ))) * ∫ x, g x| :=
    le_ciSup_of_le (bddAbove_range_abs_sqrt_mul_integral_sub_gaussian
      (μ.convolutionPower n) hg n (variance id μ)) 0 (abs_nonneg _)
  have hsup_le : (⨆ s : ℝ, |Real.sqrt (n : ℝ) * ∫ x, g (x + s) ∂(μ.convolutionPower n) -
      (1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (variance id μ))) *
        Real.exp (-s ^ 2 / (2 * variance id μ * (n : ℝ))) * ∫ x, g x|) ≤ ε / 2 :=
    ciSup_le fun s ↦ (hN n hn s).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nn]
  linarith

end UniformDRILimit

end ProbabilityTheory

