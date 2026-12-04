module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic

import PaperLib.Analysis.Sobolev.Hardy.Hilbert
import PaperLib.Analysis.Sobolev.Hardy.Operator
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Rayleigh-Quotient Optimality of the `L²` Hardy Constant

This module proves the strict positivity of the weighted `L²` Hardy denominator for nonzero test
functions `φ ∈ 𝓓(Ω, ℝ)` and establishes the optimality of the sharp `L²` Hardy constant
`((finrank ℝ E - 2) / 2) ^ 2` in dimension `3 ≤ finrank ℝ E` as the infimum of Rayleigh quotients
`(∫_Ω ‖∇φ‖²) / (∫_Ω (φ / ‖· - x₀‖)²)` over nonzero smooth compactly supported test functions.

## Main declarations

* `TauCeti.setIntegral_div_norm_sub_sq_pos_of_ne_zero`:
  strict positivity `0 < ∫_Ω (φ / ‖· - x₀‖)²` for any nonzero test function `φ ∈ 𝓓(Ω, ℝ)` when
  `3 ≤ finrank ℝ E`.
* `TauCeti.sInf_rayleighQuotient_testFunction_eq`:
  optimality of `(((finrank ℝ E : ℝ) - 2) / 2) ^ 2` as the infimum of Rayleigh quotients over
  nonzero `φ ∈ 𝓓(Ω, ℝ)` when `3 ≤ finrank ℝ E` and `x₀ ∈ Ω`.
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### Dyadic annuli -/

section DyadicAnnulus

private def dyadicAnnulus {E : Type*} [PseudoMetricSpace E] (x₀ : E) (R : ℝ) (k : ℕ) : Set E :=
  ball x₀ (2⁻¹ ^ k * R) \ ball x₀ (2⁻¹ ^ (k + 1) * R)

private theorem measurableSet_dyadicAnnulus {E : Type*} [MeasurableSpace E] [PseudoMetricSpace E]
    [OpensMeasurableSpace E] (x₀ : E) (R : ℝ) (k : ℕ) :
    MeasurableSet (dyadicAnnulus x₀ R k) :=
  measurableSet_ball.diff measurableSet_ball

private theorem pairwiseDisjoint_dyadicAnnulus {E : Type*} [PseudoMetricSpace E] (x₀ : E)
    (R : ℝ) :
    Pairwise (Function.onFun Disjoint (dyadicAnnulus x₀ R)) := by
  intro i j hij; wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)).symm
  refine Set.disjoint_left.2 fun x hxi hxj ↦ hxi.2 ?_
  by_cases hR : 0 < R
  · refine Metric.ball_subset_ball ?_ hxj.1
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_le_of_lt hlt)) hR.le
  · have hle : 2⁻¹ ^ j * R ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 hR)
    exact False.elim ((mem_ball.1 hxj.1).not_ge (hle.trans dist_nonneg))

private theorem dyadicAnnulus_subset_ball {E : Type*} [PseudoMetricSpace E] (x₀ : E) (R : ℝ)
    (k : ℕ) :
    dyadicAnnulus x₀ R k ⊆ ball x₀ R := by
  intro x hx; by_cases hR : 0 < R
  · exact Metric.ball_subset_ball
      (mul_le_of_le_one_left hR.le (pow_le_one₀ (by positivity) (by norm_num))) hx.1
  · have hle : 2⁻¹ ^ k * R ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 hR)
    exact False.elim ((mem_ball.1 hx.1).not_ge (hle.trans dist_nonneg))

end DyadicAnnulus

/-! ### Weighted positivity and Rayleigh-quotient optimality -/

section Rayleigh

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]

private theorem measureReal_dyadicAnnulus (x₀ : E) {R : ℝ} (hR : 0 < R) (k : ℕ) :
    mu.real (dyadicAnnulus x₀ R k) =
      (1 - 2⁻¹ ^ finrank ℝ E) * (2⁻¹ ^ k * R) ^ finrank ℝ E * mu.real (ball 0 1) := by
  set r := 2⁻¹ ^ k * R
  have hr : 0 < r := by positivity
  have hr1 : 0 < 2⁻¹ * r := by positivity
  have hsub : ball x₀ (2⁻¹ * r) ⊆ ball x₀ r := Metric.ball_subset_ball (by linarith)
  have heq_ann : dyadicAnnulus x₀ R k = ball x₀ r \ ball x₀ (2⁻¹ * r) := by
    dsimp [dyadicAnnulus, r]; congr 2; ring
  rw [heq_ann, measureReal_sdiff hsub measurableSet_ball, mu.addHaar_real_ball_of_pos x₀ hr,
      mu.addHaar_real_ball_of_pos x₀ hr1, mul_pow]
  ring

private theorem integrable_norm_sq_add_one_rpow_neg_finrank_add_two (hn : 1 ≤ finrank ℝ E) :
    Integrable (fun y : E ↦ (‖y‖ ^ 2 + 1) ^ (-((finrank ℝ E : ℝ) + 2) / 2)) mu := by
  have hnpos : 0 < finrank ℝ E := by omega
  have h_nontriv : Nontrivial E := Module.nontrivial_of_finrank_pos hnpos
  set s := -((finrank ℝ E : ℝ) + 2)
  have hf_cont : Continuous (fun y : E ↦ (‖y‖ ^ 2 + 1) ^ (s / 2)) :=
    ((continuous_norm.pow 2).add continuous_const).rpow_const fun _ ↦ Or.inl (by dsimp; positivity)
  have hin : IntegrableOn (fun y : E ↦ (‖y‖ ^ 2 + 1) ^ (s / 2)) (closedBall 0 1) mu :=
    hf_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)
  have hout : IntegrableOn (fun y : E ↦ (‖y‖ ^ 2 + 1) ^ (s / 2)) (closedBall (0 : E) 1)ᶜ mu := by
    have hmaj : IntegrableOn (fun y : E ↦ ‖y‖ ^ s) (closedBall (0 : E) 1)ᶜ mu :=
      (integrableOn_norm_rpow_compl_closedBall_iff zero_lt_one).2 (by dsimp [s]; linarith)
    refine Integrable.mono' hmaj hf_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with y hy
    have hy1 : 1 < ‖y‖ := by simpa [mem_closedBall, dist_zero_right] using hy
    have hy_pos : 0 < ‖y‖ := zero_lt_one.trans hy1
    rw [Real.norm_of_nonneg (by positivity)]
    have hpow_eq : ‖y‖ ^ s = (‖y‖ ^ 2) ^ (s / 2) := by
      rw [← Real.rpow_two ‖y‖, ← Real.rpow_mul hy_pos.le]; congr 1; ring
    rw [hpow_eq]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
      (by dsimp [s]; have : (0 : ℝ) ≤ finrank ℝ E := Nat.cast_nonneg _; linarith)
  simpa [s, union_compl_self] using hin.union hout

private theorem mul_sq_integral_norm_sub_sq_add_rpow_eq (x₀ : E) {ε : ℝ} (hε : 0 < ε) :
    ε ^ 2 * (∫ x, (‖x - x₀‖ ^ 2 + ε ^ 2) ^ (-((finrank ℝ E : ℝ) + 2) / 2) ∂mu) =
      ∫ y, (‖y‖ ^ 2 + 1) ^ (-((finrank ℝ E : ℝ) + 2) / 2) ∂mu := by
  set n := (finrank ℝ E : ℝ)
  have htrans : (∫ x, (‖x - x₀‖ ^ 2 + ε ^ 2) ^ (-(n + 2) / 2) ∂mu) =
      ∫ z, (‖z‖ ^ 2 + ε ^ 2) ^ (-(n + 2) / 2) ∂mu := by
    simpa [sub_eq_add_neg] using
      integral_add_right_eq_self (fun z : E ↦ (‖z‖ ^ 2 + ε ^ 2) ^ (-(n + 2) / 2)) (-x₀) (μ := mu)
  rw [htrans]
  have hpt (z : E) : (‖z‖ ^ 2 + ε ^ 2) ^ (-(n + 2) / 2) =
      ε ^ (-(n + 2)) * (‖ε⁻¹ • z‖ ^ 2 + 1) ^ (-(n + 2) / 2) := by
    have h1 : ‖z‖ ^ 2 + ε ^ 2 = ε ^ 2 * (‖ε⁻¹ • z‖ ^ 2 + 1) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le), mul_pow, inv_pow]; field_simp
    rw [h1, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_two ε, ← Real.rpow_mul hε.le]
    congr 2; ring
  simp_rw [hpt]
  rw [integral_const_mul]; let g : E → ℝ := fun y ↦ (‖y‖ ^ 2 + 1) ^ (-(n + 2) / 2)
  change ε ^ 2 * (ε ^ (-(n + 2)) * ∫ z, g (ε⁻¹ • z) ∂mu) = ∫ y, g y ∂mu
  rw [mu.integral_comp_smul g ε⁻¹, smul_eq_mul, inv_pow, inv_inv, abs_of_pos (pow_pos hε _),
    ← mul_assoc, ← mul_assoc]
  have hfactor : ε ^ 2 * ε ^ (-(n + 2)) * ε ^ finrank ℝ E = 1 := by
    rw [← Real.rpow_two ε, ← Real.rpow_add hε, ← Real.rpow_natCast ε (finrank ℝ E),
      ← Real.rpow_add hε]
    have hexp : 2 + -(n + 2) + n = 0 := by ring
    dsimp [n] at hexp ⊢; rw [hexp, Real.rpow_zero]
  rw [hfactor, one_mul]

/-- **Strict positivity of the weighted `L²` Hardy integral on nonzero test functions.** In
dimension `3 ≤ finrank ℝ E`, for any open set `Ω ⊆ E`, any pole `x₀ : E`, and any nonzero smooth
compactly supported test function `φ ∈ 𝓓(Ω, ℝ)`, the inverse-distance weighted integral
`∫ x in Ω, (φ x / ‖x - x₀‖) ^ 2 ∂μ` is strictly positive. -/
theorem setIntegral_div_norm_sub_sq_pos_of_ne_zero {Omega : Opens E} (hn : 3 ≤ finrank ℝ E)
    (x₀ : E) {φ : 𝓓(Omega, ℝ)} (hφ : φ ≠ 0) :
    0 < ∫ x in Omega, ((φ : E → ℝ) x / ‖x - x₀‖) ^ 2 ∂mu := by
  have hnpos : 0 < finrank ℝ E := by omega
  have h_nontriv : Nontrivial E := Module.nontrivial_of_finrank_pos hnpos
  have h2lt : (2 : ℝ≥0∞).toReal < finrank ℝ E := by rw [ENNReal.toReal_ofNat]; exact_mod_cast hn
  have hmem := W1p.memLp_value_div_norm_sub (mu := mu) x₀ ENNReal.ofNat_ne_top h2lt
    (W1p.ofTestFunctionₗ_mem_w1p0Submodule (mu := mu) (p := 2) φ)
  have hint : Integrable (fun x ↦ ((φ : E → ℝ) x / ‖x - x₀‖) ^ 2) (mu.restrict Omega) := by
    refine (hmem.integrable_sq).congr ?_
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := mu) (p := 2) φ] with x hx
    rw [hx]
  have hex : ∃ y ∈ Omega, (φ : E → ℝ) y ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hφ
    ext x; by_cases hx : x ∈ Omega
    · exact hall x hx
    · exact image_eq_zero_of_notMem_tsupport fun hm ↦ hx (φ.tsupport_subset hm)
  obtain ⟨y, hy_om, hy_ne⟩ := hex
  have h_open_ne : IsOpen {x : E | x ∈ (Omega : Set E) ∧ (φ : E → ℝ) x ≠ 0} :=
    Omega.isOpen.inter (isOpen_ne_fun φ.continuous continuous_const)
  have hdiff_pos : 0 < mu ({x : E | x ∈ (Omega : Set E) ∧ (φ : E → ℝ) x ≠ 0} \ {x₀}) := by
    rw [measure_sdiff_null (measure_singleton x₀)]
    exact h_open_ne.measure_pos mu ⟨y, hy_om, hy_ne⟩
  obtain ⟨y₁, ⟨hy₁_om, hy₁_φ⟩, hy₁_ne0⟩ := nonempty_of_measure_ne_zero hdiff_pos.ne'
  have hy₁_ne : y₁ ≠ x₀ := hy₁_ne0
  set d₀ := ‖y₁ - x₀‖; have hd₀ : 0 < d₀ := norm_sub_pos_iff.2 hy₁_ne
  set η := |(φ : E → ℝ) y₁| / 2; have hη : 0 < η := div_pos (abs_pos.2 hy₁_φ) zero_lt_two
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.1 Omega.isOpen y₁ hy₁_om
  obtain ⟨r₂, hr₂, hball₂⟩ :=
    Metric.continuousAt_iff.1 (φ.continuous.abs.continuousAt (x := y₁)) η hη
  set ρ := min (min r₁ r₂) (d₀ / 2); have hρ : 0 < ρ := lt_min (lt_min hr₁ hr₂) (half_pos hd₀)
  have hρ_sub : ball y₁ ρ ⊆ Omega :=
    (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans hball₁
  set M_d := d₀ + ρ
  have hM_d : 0 < M_d := by positivity
  have hlow_ball : ∫ _ in ball y₁ ρ, (η / M_d) ^ 2 ∂mu ≤
      ∫ x in ball y₁ ρ, ((φ : E → ℝ) x / ‖x - x₀‖) ^ 2 ∂mu := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
      (hint.mono_measure (Measure.restrict_mono hρ_sub le_rfl)) measurableSet_ball fun x hx ↦ ?_
    have hd2 : dist x y₁ < r₂ := lt_of_lt_of_le hx ((min_le_left _ _).trans (min_le_right _ _))
    have hd_lt := hball₂ hd2
    rw [Real.dist_eq] at hd_lt
    have hφ_x : η ≤ |(φ : E → ℝ) x| := by
      have h1 := (abs_sub_lt_iff.1 hd_lt).2
      have h2 : |(φ : E → ℝ) y₁| - η = η := by dsimp [η]; ring
      linarith
    have hx_d0 : d₀ / 2 < ‖x - x₀‖ := by
      have hxy1 : ‖x - y₁‖ < ρ := by simpa [dist_eq_norm] using hx
      have hxy : ‖y₁ - x‖ < d₀ / 2 := by
        rw [norm_sub_rev]; exact lt_of_lt_of_le hxy1 (min_le_right _ _)
      have htri : ‖y₁ - x₀‖ ≤ ‖y₁ - x‖ + ‖x - x₀‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (y₁ - x) (x - x₀)
      have hd0_def : d₀ = ‖y₁ - x₀‖ := rfl
      linarith
    have hx_pos : 0 < ‖x - x₀‖ := lt_trans (half_pos hd₀) hx_d0
    have hx_le : ‖x - x₀‖ ≤ M_d := by
      have hxy : ‖x - y₁‖ < ρ := by simpa [dist_eq_norm] using hx
      have htri := norm_add_le (x - y₁) (y₁ - x₀)
      rw [sub_add_sub_cancel] at htri; dsimp [M_d, d₀]; linarith
    rw [← sq_abs ((φ : E → ℝ) x / ‖x - x₀‖), abs_div, abs_of_pos hx_pos]
    exact pow_le_pow_left₀ (by positivity) (div_le_div₀ (abs_nonneg _) hφ_x hx_pos hx_le) 2
  have hle_om : ∫ x in ball y₁ ρ, ((φ : E → ℝ) x / ‖x - x₀‖) ^ 2 ∂mu ≤
      ∫ x in Omega, ((φ : E → ℝ) x / ‖x - x₀‖) ^ 2 ∂mu :=
    setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ sq_nonneg _) hρ_sub.eventuallySubset
  have hpos_const : 0 < ∫ _ in ball y₁ ρ, (η / M_d) ^ 2 ∂mu := by
    rw [setIntegral_const, smul_eq_mul, mu.addHaar_real_ball_of_pos y₁ hρ]
    have hb0 : 0 < mu.real (ball 0 1) :=
      ENNReal.toReal_pos (measure_ball_pos mu (0 : E) zero_lt_one).ne' measure_ball_lt_top.ne
    positivity
  exact hpos_const.trans_le (hlow_ball.trans hle_om)

/-- **Optimality of the `L²` Hardy constant `((finrank ℝ E - 2) / 2) ^ 2`.** In dimension
`3 ≤ finrank ℝ E`, for every open set `Ω ⊆ E` and every pole `x₀ ∈ Ω`, the infimum of the Rayleigh
quotients `(∫_Ω ‖∇φ‖²) / (∫_Ω (φ / ‖· - x₀‖)²)` over nonzero `φ ∈ C_c^∞(Ω)` equals
`(((finrank ℝ E : ℝ) - 2) / 2) ^ 2`. -/
theorem sInf_rayleighQuotient_testFunction_eq {Omega : Opens E} (hn : 3 ≤ finrank ℝ E) {x₀ : E}
    (hx₀ : x₀ ∈ Omega) :
    sInf {r : ℝ | ∃ φ : 𝓓(Omega, ℝ), φ ≠ 0 ∧ r = (∫ x in Omega, ‖∇ (φ : E → ℝ) x‖ ^ 2 ∂mu) /
        ∫ x in Omega, ((φ : E → ℝ) x / ‖x - x₀‖) ^ 2 ∂mu} =
      (((finrank ℝ E : ℝ) - 2) / 2) ^ 2 := by
  set S : Set ℝ := {r : ℝ | ∃ φ : 𝓓(Omega, ℝ), φ ≠ 0 ∧
    r = (∫ x in Omega, ‖∇ (φ : E → ℝ) x‖ ^ 2 ∂mu) /
      ∫ x in Omega, ((φ : E → ℝ) x / ‖x - x₀‖) ^ 2 ∂mu}
  set c_opt : ℝ := (((finrank ℝ E : ℝ) - 2) / 2) ^ 2
  have hnpos : 0 < finrank ℝ E := by omega
  have h_nontriv : Nontrivial E := Module.nontrivial_of_finrank_pos hnpos
  have hlb : ∀ r ∈ S, c_opt ≤ r := by
    rintro r ⟨φ, hφ_ne, rfl⟩
    have hden_pos := setIntegral_div_norm_sub_sq_pos_of_ne_zero (mu := mu) hn x₀ hφ_ne
    rw [le_div_iff₀ hden_pos]; let u := W1p.ofTestFunctionₗ mu Omega 2 φ
    have hu_mem := W1p.ofTestFunctionₗ_mem_w1p0Submodule (mu := mu) (p := 2) φ
    have hrem := W1p.integral_norm_gradient_sq_sub_eq_remainder (mu := mu) x₀ hn hu_mem
    have hrem_nn : 0 ≤ (∫ x in Omega, ‖W1p.gradient u x‖ ^ 2 ∂mu) -
        c_opt * ∫ x in Omega, (W1p.value u x / ‖x - x₀‖) ^ 2 ∂mu := by
      dsimp [c_opt]; rw [hrem]; exact integral_nonneg fun _ ↦ sq_nonneg _
    have hg_eq : (∫ x in Omega, ‖W1p.gradient u x‖ ^ 2 ∂mu) =
        ∫ x in Omega, ‖∇ (φ : E → ℝ) x‖ ^ 2 ∂mu := by
      refine integral_congr_ae ?_
      have hgrad : W1p.gradient u =ᵐ[mu.restrict Omega] ∇ (φ : E → ℝ) := by
        dsimp [u]; rw [W1p.gradient_ofTestFunctionₗ]
        exact gradientTestFunctionLp_apply_ae (mu := mu) 2 φ
      filter_upwards [hgrad] with x hx; rw [hx]
    have hv_eq : (∫ x in Omega, (W1p.value u x / ‖x - x₀‖) ^ 2 ∂mu) =
        ∫ x in Omega, ((φ : E → ℝ) x / ‖x - x₀‖) ^ 2 ∂mu := by
      refine integral_congr_ae ?_
      filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := mu) (p := 2) φ] with x hx
      dsimp [u]; rw [hx]
    rw [hg_eq, hv_eq] at hrem_nn; linarith
  obtain ⟨R₀, hR₀, hball₀⟩ := Metric.isOpen_iff.1 Omega.isOpen x₀ hx₀
  set R := R₀ / 2; have hR : 0 < R := half_pos hR₀
  have hcb_sub : closedBall x₀ R ⊆ Omega :=
    (Metric.closedBall_subset_ball (half_lt_self hR₀)).trans hball₀
  let χ : ContDiffBump x₀ := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  have hχ_supp : tsupport (χ : E → ℝ) ⊆ Omega := by rw [χ.tsupport_eq]; exact hcb_sub
  let η_tf : 𝓓(Omega, ℝ) := ⟨χ, χ.contDiff, χ.hasCompactSupport, hχ_supp⟩
  have hS_nonempty : S.Nonempty := by
    refine ⟨_, η_tf, ?_, rfl⟩
    intro h0
    have h1 : (η_tf : E → ℝ) x₀ = 0 := by rw [h0]; rfl
    have h2 : (η_tf : E → ℝ) x₀ = 1 := χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le)
    linarith
  refine le_antisymm ?_ (le_csInf hS_nonempty hlb)
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  set n := (finrank ℝ E : ℝ)
  have hn3 : (3 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast hn
  have hn2_pos : 0 < n - 2 := by linarith
  set α := (n - 2) / 2
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hgrad_η_int : Integrable (fun x ↦ ‖∇ (η_tf : E → ℝ) x‖ ^ 2) (mu.restrict Omega) := by
    have h1 : ContDiff ℝ 1 (η_tf : E → ℝ) := η_tf.contDiff.of_le (by simp)
    have hc : Continuous (fun x ↦ ‖∇ (η_tf : E → ℝ) x‖ ^ 2) :=
      ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
        (h1.continuous_fderiv one_ne_zero)).norm.pow 2
    exact (hc.integrable_of_hasCompactSupport
      (.of_support_subset_isCompact (η_tf.hasCompactSupport.fderiv ℝ) fun x hx ↦ by
        by_contra hnx
        exact hx (by simp [gradient, image_eq_zero_of_notMem_tsupport hnx]))).mono_measure
      Measure.restrict_le_self
  set M₁ : ℝ := (R / 2) ^ (-(n - 2)) * ∫ x in Omega, ‖∇ (η_tf : E → ℝ) x‖ ^ 2 ∂mu
  have hM₁_nn : 0 ≤ M₁ :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  set M₂ : ℝ := n * (n - 2) / 2 * ∫ y, (‖y‖ ^ 2 + 1) ^ (-(n + 2) / 2) ∂mu
  have hM₂_nn : 0 ≤ M₂ :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by dsimp; positivity)
  set c_ann : ℝ := (2 : ℝ) ^ (-(n - 2) / 2) * (1 - 2⁻¹ ^ finrank ℝ E) * mu.real (ball 0 1)
  have hc_ann_pos : 0 < c_ann := by
    refine mul_pos (mul_pos (by positivity) ?_) ?_
    · have hlt : (2⁻¹ : ℝ) ^ finrank ℝ E < 1 :=
        pow_lt_one₀ (by positivity) (by norm_num) (by omega)
      linarith
    · exact ENNReal.toReal_pos (measure_ball_pos mu (0 : E) zero_lt_one).ne'
        measure_ball_lt_top.ne
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ((M₁ + M₂ + 1) / (δ * c_ann))
  have hN_pos : 1 ≤ N := by
    by_contra hN0
    have h0 : N = 0 := by omega
    rw [h0, Nat.cast_zero] at hN_gt
    have hpos_frac : 0 < (M₁ + M₂ + 1) / (δ * c_ann) := by positivity
    linarith
  generalize hε_def : 2⁻¹ ^ N * (R / 2) = ε
  have hε : 0 < ε := by rw [← hε_def]; positivity
  let w_ε : E → ℝ := regRadialWeight x₀ α ε
  let φ_fun : E → ℝ := fun x ↦ (η_tf : E → ℝ) x * w_ε x
  have hφ_supp : tsupport φ_fun ⊆ Omega :=
    Subset.trans tsupport_mul_subset_left η_tf.tsupport_subset
  let φ_ε : 𝓓(Omega, ℝ) :=
    ⟨φ_fun, η_tf.contDiff.mul (contDiff_regRadialWeight hε.ne'),
      η_tf.hasCompactSupport.mul_right, hφ_supp⟩
  have hφ_coe : (φ_ε : E → ℝ) = φ_fun := rfl
  have hφ_ne : φ_ε ≠ 0 := by
    intro h0
    have h1 : (φ_ε : E → ℝ) x₀ = 0 := by rw [h0]; rfl
    rw [hφ_coe] at h1
    have hη0 : (η_tf : E → ℝ) x₀ = 1 := χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le)
    have hw0 : 0 < w_ε x₀ := by change 0 < (‖x₀ - x₀‖ ^ 2 + ε ^ 2) ^ (-α / 2); positivity
    dsimp [φ_fun] at h1; rw [hη0, one_mul] at h1; linarith
  have hcancel (x : E) : ∇ (φ_ε : E → ℝ) x + (α * (φ_ε : E → ℝ) x) • regRadialField x₀ 2 ε x =
      w_ε x • ∇ (η_tf : E → ℝ) x := by
    rw [hφ_coe]
    have hd_η : HasFDerivAt (η_tf : E → ℝ) (innerSL ℝ (∇ (η_tf : E → ℝ) x)) x :=
      hasGradientAt_iff_hasFDerivAt.1
        ((η_tf.contDiff.of_le (by simp)).differentiable one_ne_zero x).hasGradientAt
    have hd_w := hasFDerivAt_regRadialWeight x₀ α hε.ne' x
    have hd_prod : HasFDerivAt φ_fun (innerSL ℝ (w_ε x • ∇ (η_tf : E → ℝ) x -
          (α * φ_fun x) • regRadialField x₀ 2 ε x)) x := by
      refine (hd_η.mul hd_w).congr_fderiv ?_
      ext v
      simp only [add_apply, smul_apply, innerSL_apply_apply, inner_sub_left, inner_smul_left,
        RCLike.conj_to_real, smul_eq_mul, regRadialField_apply, regRadialWeight_apply]
      have hs : 0 < ‖x - x₀‖ ^ 2 + ε ^ 2 := by positivity
      have hsplit : (‖x - x₀‖ ^ 2 + ε ^ 2) ^ (-α / 2 - 1) =
          (‖x - x₀‖ ^ 2 + ε ^ 2) ^ (-α / 2) * (‖x - x₀‖ ^ 2 + ε ^ 2) ^ ((-2 : ℝ) / 2) := by
        rw [← Real.rpow_add hs]; congr 1; ring
      change (η_tf : E → ℝ) x *
          (-α * (‖x - x₀‖ ^ 2 + ε ^ 2) ^ (-α / 2 - 1) * (⟪x, v⟫_ℝ - ⟪x₀, v⟫_ℝ)) +
          (‖x - x₀‖ ^ 2 + ε ^ 2) ^ (-α / 2) * ⟪∇ (η_tf : E → ℝ) x, v⟫_ℝ =
        (‖x - x₀‖ ^ 2 + ε ^ 2) ^ (-α / 2) * ⟪∇ (η_tf : E → ℝ) x, v⟫_ℝ -
          α * ((η_tf : E → ℝ) x * (‖x - x₀‖ ^ 2 + ε ^ 2) ^ (-α / 2)) *
            ((‖x - x₀‖ ^ 2 + ε ^ 2) ^ ((-2 : ℝ) / 2) * (⟪x, v⟫_ℝ - ⟪x₀, v⟫_ℝ))
      rw [hsplit]; ring
    rw [(hasGradientAt_iff_hasFDerivAt.2 hd_prod).gradient, sub_add_cancel]
  have hrem_bound : ∫ x in Omega, ‖∇ (φ_ε : E → ℝ) x +
      (α * (φ_ε : E → ℝ) x) • regRadialField x₀ 2 ε x‖ ^ 2 ∂mu ≤ M₁ := by
    simp_rw [hcancel]
    have hpt (x : E) : ‖w_ε x • ∇ (η_tf : E → ℝ) x‖ ^ 2 ≤
        (R / 2) ^ (-(n - 2)) * ‖∇ (η_tf : E → ℝ) x‖ ^ 2 := by
      by_cases hx : x ∈ ball x₀ (R / 2)
      · have hnear : (η_tf : E → ℝ) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
          filter_upwards [isOpen_ball.mem_nhds hx] with y hy
          exact χ.one_of_mem_closedBall (ball_subset_closedBall hy)
        have hg0 : ∇ (η_tf : E → ℝ) x = 0 := by rw [gradient, hnear.fderiv_eq]; simp
        simp [hg0]
      · have hx_ge : R / 2 ≤ ‖x - x₀‖ := by
          have hnot : ¬ dist x x₀ < R / 2 := by simpa [mem_ball] using hx
          simpa [dist_eq_norm] using not_lt.1 hnot
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        change ((‖x - x₀‖ ^ 2 + ε ^ 2) ^ (-α / 2)) ^ 2 ≤ (R / 2) ^ (-(n - 2))
        rw [← Real.rpow_two ((‖x - x₀‖ ^ 2 + ε ^ 2) ^ (-α / 2)),
          ← Real.rpow_mul (by positivity)]
        have hexp : -α / 2 * 2 = -(n - 2) / 2 := by dsimp [α]; ring
        rw [hexp]
        have hr_pow : (R / 2) ^ (-(n - 2)) = ((R / 2) ^ 2) ^ (-(n - 2) / 2) := by
          rw [← Real.rpow_two (R / 2), ← Real.rpow_mul (by positivity)]; congr 1; ring
        rw [hr_pow]
        have hsq_ge : (R / 2) ^ 2 ≤ ‖x - x₀‖ ^ 2 + ε ^ 2 := by
          nlinarith [pow_le_pow_left₀ (by positivity) hx_ge 2, sq_nonneg ε]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) hsq_ge (by linarith)
    rw [show M₁ = ∫ x in Omega, (R / 2) ^ (-(n - 2)) * ‖∇ (η_tf : E → ℝ) x‖ ^ 2 ∂mu by
      dsimp [M₁]; rw [integral_const_mul]]
    refine integral_mono ?_ (hgrad_η_int.const_mul _) hpt
    have h1 : ContDiff ℝ 1 (η_tf : E → ℝ) := η_tf.contDiff.of_le (by simp)
    have hc : Continuous (fun x ↦ ‖w_ε x • ∇ (η_tf : E → ℝ) x‖ ^ 2) :=
      (((contDiff_regRadialWeight hε.ne').continuous.smul
        ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
          (h1.continuous_fderiv one_ne_zero))).norm.pow 2)
    exact (hc.integrable_of_hasCompactSupport
      (.of_support_subset_isCompact (η_tf.hasCompactSupport.fderiv ℝ) fun x hx ↦ by
        by_contra hnx
        exact hx (by simp [gradient, image_eq_zero_of_notMem_tsupport hnx]))).mono_measure
      Measure.restrict_le_self
  have hreg := reg_hilbert_remainder_testFunction (mu := mu) x₀ hε φ_ε
  have hgrad_le : ∫ x in Omega, ‖∇ (φ_ε : E → ℝ) x‖ ^ 2 ∂mu ≤
      M₁ + c_opt * (∫ x in Omega, ((φ_ε : E → ℝ) x / ‖x - x₀‖) ^ 2 ∂mu) + M₂ := by
    have ht1_le : ∫ x in Omega, ‖x - x₀‖ ^ 2 / (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2 * (φ_ε : E → ℝ) x ^ 2 ∂mu
        ≤ ∫ x in Omega, ((φ_ε : E → ℝ) x / ‖x - x₀‖) ^ 2 ∂mu := by
      have hmem_div := W1p.memLp_value_div_norm_sub (mu := mu) x₀ ENNReal.ofNat_ne_top
        (by rw [ENNReal.toReal_ofNat]; exact_mod_cast hn)
        (W1p.ofTestFunctionₗ_mem_w1p0Submodule (mu := mu) (p := 2) φ_ε)
      have hint_r : Integrable (fun x ↦ ((φ_ε : E → ℝ) x / ‖x - x₀‖) ^ 2)
          (mu.restrict Omega) := by
        refine hmem_div.integrable_sq.congr ?_
        filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := mu) (p := 2) φ_ε] with x hx
        rw [hx]
      have hq_c : Continuous (fun x : E ↦ (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2) :=
        (((continuous_id.sub continuous_const).norm.pow 2).add continuous_const).pow 2
      have hint_l : Integrable (fun x ↦ ‖x - x₀‖ ^ 2 / (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2 *
          (φ_ε : E → ℝ) x ^ 2) (mu.restrict Omega) :=
        (((((continuous_id.sub continuous_const).norm.pow 2).div hq_c fun _ ↦ by
          dsimp; positivity).mul (φ_ε.continuous.pow 2)).integrable_of_hasCompactSupport
          ((φ_ε.hasCompactSupport.comp_left (zero_pow two_ne_zero)).mul_left)).mono_measure
          Measure.restrict_le_self
      refine integral_mono_ae hint_l hint_r ?_
      filter_upwards [ae_restrict_of_ae
        (show ∀ᵐ x ∂mu, x ≠ x₀ by rw [ae_iff]; simp [measure_singleton])] with x hx
      have hp : 0 < ‖x - x₀‖ := norm_sub_pos_iff.2 hx
      have h1 : ‖x - x₀‖ ^ 2 / (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2 ≤ (‖x - x₀‖ ^ 2)⁻¹ := by
        rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg ε, sq_nonneg ‖x - x₀‖]
      calc ‖x - x₀‖ ^ 2 / (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2 * (φ_ε : E → ℝ) x ^ 2
          ≤ (‖x - x₀‖ ^ 2)⁻¹ * (φ_ε : E → ℝ) x ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = ((φ_ε : E → ℝ) x / ‖x - x₀‖) ^ 2 := by rw [div_pow]; ring
    have ht2_le : n * (n - 2) / 2 * ε ^ 2 *
        (∫ x in Omega, (φ_ε : E → ℝ) x ^ 2 / (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2 ∂mu) ≤ M₂ := by
      have hint_ker : Integrable (fun x : E ↦
          (‖x - x₀‖ ^ 2 + ε ^ 2) ^ (-(n + 2) / 2)) mu := by
        have hbase := integrable_norm_sq_add_one_rpow_neg_finrank_add_two (mu := mu) (by omega)
        have hsmul : Integrable (fun z : E ↦ (‖ε⁻¹ • z‖ ^ 2 + 1) ^ (-(n + 2) / 2)) mu :=
          hbase.comp_smul (inv_ne_zero hε.ne')
        have hscale : Integrable (fun z : E ↦ (‖z‖ ^ 2 + ε ^ 2) ^ (-(n + 2) / 2)) mu := by
          refine (hsmul.const_mul (ε ^ (-(n + 2)))).congr (Eventually.of_forall fun z ↦ ?_)
          dsimp
          have h1 : ‖z‖ ^ 2 + ε ^ 2 = ε ^ 2 * (‖ε⁻¹ • z‖ ^ 2 + 1) := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le), mul_pow, inv_pow]; field_simp
          rw [h1, Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_two ε, ← Real.rpow_mul hε.le]
          congr 2; ring
        simpa [sub_eq_add_neg] using hscale.comp_add_right (-x₀)
      have hle_int : (∫ x in Omega, (φ_ε : E → ℝ) x ^ 2 / (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2 ∂mu) ≤
          ∫ x, (‖x - x₀‖ ^ 2 + ε ^ 2) ^ (-(n + 2) / 2) ∂mu := by
        refine (setIntegral_le_integral ?_ (Eventually.of_forall fun _ ↦ by positivity)).trans ?_
        · have hq_c : Continuous (fun x : E ↦ (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2) :=
            (((continuous_id.sub continuous_const).norm.pow 2).add continuous_const).pow 2
          exact ((φ_ε.continuous.pow 2).div hq_c fun _ ↦ by dsimp; positivity)
            |>.integrable_of_hasCompactSupport
            (.of_support_subset_isCompact φ_ε.hasCompactSupport fun x hx ↦ by
              by_contra hnx; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnx]))
        · refine integral_mono ?_ hint_ker fun x ↦ ?_
          · have hq_c : Continuous (fun x : E ↦ (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2) :=
              (((continuous_id.sub continuous_const).norm.pow 2).add continuous_const).pow 2
            exact ((φ_ε.continuous.pow 2).div hq_c fun _ ↦ by dsimp; positivity)
              |>.integrable_of_hasCompactSupport
              (.of_support_subset_isCompact φ_ε.hasCompactSupport fun x hx ↦ by
                by_contra hnx; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnx]))
          · rw [hφ_coe]
            change ((η_tf : E → ℝ) x * (‖x - x₀‖ ^ 2 + ε ^ 2) ^ (-α / 2)) ^ 2 /
                (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2 ≤ (‖x - x₀‖ ^ 2 + ε ^ 2) ^ (-(n + 2) / 2)
            rw [mul_pow]
            have hη_le1 : (η_tf : E → ℝ) x ^ 2 ≤ 1 := by
              have h01 : 0 ≤ (η_tf : E → ℝ) x ∧ (η_tf : E → ℝ) x ≤ 1 := ⟨χ.nonneg' x, χ.le_one⟩
              nlinarith
            have hs : 0 < ‖x - x₀‖ ^ 2 + ε ^ 2 := by positivity
            have hpow_w : ((‖x - x₀‖ ^ 2 + ε ^ 2) ^ (-α / 2)) ^ 2 / (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2 =
                (‖x - x₀‖ ^ 2 + ε ^ 2) ^ (-(n + 2) / 2) := by
              rw [← Real.rpow_two ((‖x - x₀‖ ^ 2 + ε ^ 2) ^ (-α / 2)), ← Real.rpow_mul hs.le,
                ← Real.rpow_two (‖x - x₀‖ ^ 2 + ε ^ 2), ← Real.rpow_sub hs]
              congr 1; dsimp [α]; ring
            calc (η_tf : E → ℝ) x ^ 2 * ((‖x - x₀‖ ^ 2 + ε ^ 2) ^ (-α / 2)) ^ 2 /
                  (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2
                ≤ 1 * ((‖x - x₀‖ ^ 2 + ε ^ 2) ^ (-α / 2)) ^ 2 /
                  (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2 := by
                  rw [mul_div_assoc, mul_div_assoc]
                  exact mul_le_mul_of_nonneg_right hη_le1 (by positivity)
              _ = (‖x - x₀‖ ^ 2 + ε ^ 2) ^ (-(n + 2) / 2) := by rw [one_mul, hpow_w]
      calc n * (n - 2) / 2 * ε ^ 2 *
            (∫ x in Omega, (φ_ε : E → ℝ) x ^ 2 / (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2 ∂mu)
          = n * (n - 2) / 2 *
            (ε ^ 2 * ∫ x in Omega, (φ_ε : E → ℝ) x ^ 2 / (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2 ∂mu) := by ring
        _ ≤ n * (n - 2) / 2 *
            (ε ^ 2 * ∫ x, (‖x - x₀‖ ^ 2 + ε ^ 2) ^ (-(n + 2) / 2) ∂mu) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hle_int (sq_nonneg ε)) (by positivity)
        _ = M₂ := by
            dsimp [M₂, n]; rw [mul_sq_integral_norm_sub_sq_add_rpow_eq x₀ hε]
    dsimp [α, n, c_opt] at hreg hrem_bound ht1_le ht2_le ⊢
    linarith [mul_le_mul_of_nonneg_left ht1_le (sq_nonneg (((finrank ℝ E : ℝ) - 2) / 2))]
  have hden_ge : (N : ℝ) * c_ann ≤ ∫ x in Omega, ((φ_ε : E → ℝ) x / ‖x - x₀‖) ^ 2 ∂mu := by
    have hmem_div := W1p.memLp_value_div_norm_sub (mu := mu) x₀ ENNReal.ofNat_ne_top
      (by rw [ENNReal.toReal_ofNat]; exact_mod_cast hn)
      (W1p.ofTestFunctionₗ_mem_w1p0Submodule (mu := mu) (p := 2) φ_ε)
    have hint_den : Integrable (fun x ↦ ((φ_ε : E → ℝ) x / ‖x - x₀‖) ^ 2)
        (mu.restrict Omega) := by
      refine hmem_div.integrable_sq.congr ?_
      filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := mu) (p := 2) φ_ε] with x hx
      rw [hx]
    have hann_k (k : ℕ) (hk : k < N) :
        c_ann ≤ ∫ x in dyadicAnnulus x₀ (R / 2) k, ((φ_ε : E → ℝ) x / ‖x - x₀‖) ^ 2 ∂mu := by
      have hsub_om : dyadicAnnulus x₀ (R / 2) k ⊆ Omega :=
        (dyadicAnnulus_subset_ball x₀ (R / 2) k).trans
          ((ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))).trans
            hcb_sub)
      have hfin_k : mu (dyadicAnnulus x₀ (R / 2) k) ≠ ∞ :=
        ((measure_mono (dyadicAnnulus_subset_ball x₀ (R / 2) k)).trans_lt measure_ball_lt_top).ne
      have hlow_k : ∫ _ in dyadicAnnulus x₀ (R / 2) k,
          (2 : ℝ) ^ (-(n - 2) / 2) * (2⁻¹ ^ k * (R / 2)) ^ (-finrank ℝ E : ℤ) ∂mu ≤
          ∫ x in dyadicAnnulus x₀ (R / 2) k, ((φ_ε : E → ℝ) x / ‖x - x₀‖) ^ 2 ∂mu := by
        refine setIntegral_mono_on (integrableOn_const (hs := hfin_k))
          (hint_den.mono_measure (Measure.restrict_mono hsub_om le_rfl))
          (measurableSet_dyadicAnnulus x₀ (R / 2) k) fun x hx ↦ ?_
        have hx_in : x ∈ ball x₀ (R / 2) := dyadicAnnulus_subset_ball x₀ (R / 2) k hx
        have hx_lt : ‖x - x₀‖ < 2⁻¹ ^ k * (R / 2) := by simpa [dist_eq_norm] using hx.1
        have hx_ge : 2⁻¹ ^ (k + 1) * (R / 2) ≤ ‖x - x₀‖ := by
          have hnot : ¬ dist x x₀ < 2⁻¹ ^ (k + 1) * (R / 2) := by simpa [mem_ball] using hx.2
          simpa [dist_eq_norm] using not_lt.1 hnot
        have hx_pos : 0 < ‖x - x₀‖ := lt_of_lt_of_le (by positivity) hx_ge
        have hε_le_x : ε ≤ ‖x - x₀‖ := by
          rw [← hε_def]
          exact (mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_le_of_lt hk))
            (by linarith)).trans hx_ge
        have hη1 : (η_tf : E → ℝ) x = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hx_in)
        rw [hφ_coe]
        change (2 : ℝ) ^ (-(n - 2) / 2) * (2⁻¹ ^ k * (R / 2)) ^ (-finrank ℝ E : ℤ) ≤
          ((η_tf : E → ℝ) x * (‖x - x₀‖ ^ 2 + ε ^ 2) ^ (-α / 2) / ‖x - x₀‖) ^ 2
        rw [hη1, one_mul, div_pow, ← Real.rpow_two ((‖x - x₀‖ ^ 2 + ε ^ 2) ^ (-α / 2)),
          ← Real.rpow_mul (by positivity)]
        have hexp : -α / 2 * 2 = -(n - 2) / 2 := by dsimp [α]; ring
        rw [hexp]
        have hsum_le : ‖x - x₀‖ ^ 2 + ε ^ 2 ≤ 2 * ‖x - x₀‖ ^ 2 := by
          nlinarith [pow_le_pow_left₀ hε.le hε_le_x 2]
        have hrpow_ge : (2 * ‖x - x₀‖ ^ 2) ^ (-(n - 2) / 2) ≤
            (‖x - x₀‖ ^ 2 + ε ^ 2) ^ (-(n - 2) / 2) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hsum_le (by linarith)
        have hsimp_2x : (2 * ‖x - x₀‖ ^ 2) ^ (-(n - 2) / 2) / ‖x - x₀‖ ^ 2 =
            (2 : ℝ) ^ (-(n - 2) / 2) * ‖x - x₀‖ ^ (-n) := by
          rw [Real.mul_rpow (by norm_num) (sq_nonneg _),
            ← Real.rpow_two ‖x - x₀‖, ← Real.rpow_mul hx_pos.le,
            mul_div_assoc, ← Real.rpow_sub hx_pos]
          congr 2; ring
        have hmono_r : (2⁻¹ ^ k * (R / 2)) ^ (-finrank ℝ E : ℤ) ≤ ‖x - x₀‖ ^ (-n) := by
          rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]
          have hn_def : n = (finrank ℝ E : ℝ) := rfl
          rw [← hn_def]
          exact Real.rpow_le_rpow_of_nonpos hx_pos hx_lt.le (by linarith)
        calc (2 : ℝ) ^ (-(n - 2) / 2) * (2⁻¹ ^ k * (R / 2)) ^ (-finrank ℝ E : ℤ)
            ≤ (2 : ℝ) ^ (-(n - 2) / 2) * ‖x - x₀‖ ^ (-n) :=
              mul_le_mul_of_nonneg_left hmono_r (by positivity)
          _ = (2 * ‖x - x₀‖ ^ 2) ^ (-(n - 2) / 2) / ‖x - x₀‖ ^ 2 := hsimp_2x.symm
          _ ≤ (‖x - x₀‖ ^ 2 + ε ^ 2) ^ (-(n - 2) / 2) / ‖x - x₀‖ ^ 2 :=
              div_le_div_of_nonneg_right hrpow_ge (sq_nonneg _)
      have hlhs_k : (∫ _ in dyadicAnnulus x₀ (R / 2) k,
          (2 : ℝ) ^ (-(n - 2) / 2) * (2⁻¹ ^ k * (R / 2)) ^ (-finrank ℝ E : ℤ) ∂mu) = c_ann := by
        rw [setIntegral_const, smul_eq_mul, measureReal_dyadicAnnulus x₀ (half_pos hR) k, zpow_neg,
          zpow_natCast]
        have hrk_ne : (2⁻¹ ^ k * (R / 2)) ^ finrank ℝ E ≠ 0 := pow_ne_zero _ (by positivity)
        have hc_def :
            c_ann = (2 : ℝ) ^ (-(n - 2) / 2) * (1 - 2⁻¹ ^ finrank ℝ E) * mu.real (ball 0 1) := rfl
        rw [hc_def]; field_simp [hrk_ne]
      linarith
    have hsub_u : (⋃ k ∈ Finset.range N, dyadicAnnulus x₀ (R / 2) k) ⊆ Omega :=
      iUnion₂_subset fun k _ ↦ (dyadicAnnulus_subset_ball x₀ (R / 2) k).trans
        ((ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))).trans
          hcb_sub)
    calc (N : ℝ) * c_ann = ∑ _ ∈ Finset.range N, c_ann := by simp
      _ ≤ ∑ k ∈ Finset.range N,
            ∫ x in dyadicAnnulus x₀ (R / 2) k, ((φ_ε : E → ℝ) x / ‖x - x₀‖) ^ 2 ∂mu :=
          Finset.sum_le_sum fun k hk ↦ hann_k k (Finset.mem_range.1 hk)
      _ = ∫ x in ⋃ k ∈ Finset.range N, dyadicAnnulus x₀ (R / 2) k,
            ((φ_ε : E → ℝ) x / ‖x - x₀‖) ^ 2 ∂mu := by
          rw [← integral_biUnion_finset (Finset.range N)
            (fun k _ ↦ measurableSet_dyadicAnnulus x₀ (R / 2) k)
            ((pairwiseDisjoint_dyadicAnnulus x₀ (R / 2)).set_pairwise _) fun k _ ↦
            hint_den.mono_measure (Measure.restrict_mono ((dyadicAnnulus_subset_ball x₀ (R / 2)
              k).trans ((ball_subset_closedBall.trans
                (Metric.closedBall_subset_closedBall (by linarith))).trans hcb_sub)) le_rfl)]
      _ ≤ ∫ x in Omega, ((φ_ε : E → ℝ) x / ‖x - x₀‖) ^ 2 ∂mu :=
          setIntegral_mono_set hint_den (Eventually.of_forall fun _ ↦ sq_nonneg _)
            hsub_u.eventuallySubset
  have hden_pos : 0 < ∫ x in Omega, ((φ_ε : E → ℝ) x / ‖x - x₀‖) ^ 2 ∂mu :=
    lt_of_lt_of_le (by positivity) hden_ge
  have hsInf_le : (∫ x in Omega, ‖∇ (φ_ε : E → ℝ) x‖ ^ 2 ∂mu) /
      (∫ x in Omega, ((φ_ε : E → ℝ) x / ‖x - x₀‖) ^ 2 ∂mu) ∈ S := ⟨φ_ε, hφ_ne, rfl⟩
  refine lt_of_le_of_lt (csInf_le ⟨c_opt, hlb⟩ hsInf_le) ?_
  rw [div_lt_iff₀ hden_pos]
  have hN_mul : M₁ + M₂ + 1 < (N : ℝ) * c_ann * δ := by
    have h1 := (div_lt_iff₀ (mul_pos hδ hc_ann_pos)).1 hN_gt
    linarith
  have hden_δ : (N : ℝ) * c_ann * δ ≤
      δ * ∫ x in Omega, ((φ_ε : E → ℝ) x / ‖x - x₀‖) ^ 2 ∂mu := by
    nlinarith
  nlinarith

end Rayleigh

end TauCeti
