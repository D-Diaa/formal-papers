module

import PaperLib.Meta.Megatheorem
public import PaperLib.Probability.StochasticPartialDifferentialEquation.MildSolution

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Gątarek–Gołdys Weak Mild Existence for Fractional-Drift Parabolic SPDEs

This module provides a single atomic published `megatheorem` — the **Gątarek–Gołdys Weak Mild
Existence Theorem for Fractional-Drift Parabolic SPDEs** — together with:
- an unconditional standard-axiom base case (`bDrift = FDrift = σ = 0`),
- an unconditional standard-axiom sharpness counterexample showing that the linear-growth hypothesis
  is genuinely required (the superlinear Riccati drift `x ↦ (1 + ⟪x, b 0⟫^2) • b 0` blows up in
  finite time `π / 2 < 2`, admitting no global continuous mild solution on `ℝ≥0`), and
- `sorry`-free reductions of both `gatarekGoldys_parabolic_weak_existence` (at `FDrift = 0`) and
  `gatarekGoldys_tight_galerkin_burgers_limit` to this single published theorem.

## Main results

- `PaperLib.ProbabilityTheory.gatarekGoldys_burgers_weak_existence`: atomic published `megatheorem`
  asserting weak mild existence for fractional-drift parabolic SPDEs with continuous, measurable,
  linear-growth, basis-symmetric coefficients.
- `PaperLib.ProbabilityTheory.exists_isBurgersWeakMildSolution_zero_coeffs`: unconditional
  standard-axiom base case at `bDrift = FDrift = σ = 0`.
- `PaperLib.ProbabilityTheory.not_exists_isBurgersWeakMildSolution_riccati_blowup`: unconditional
  standard-axiom sharpness counterexample proving that dropping linear growth yields nonexistence
  of global mild solutions.
- `PaperLib.ProbabilityTheory.parabolic_weak_existence_of_burgers`: `@[megatheorem_corollary]`
  recovering parabolic weak mild existence (`FDrift = 0`).
- `PaperLib.ProbabilityTheory.tight_galerkin_burgers_limit_of_weak_existence`:
  `@[megatheorem_corollary]` recovering weak mild existence under tight Galerkin approximations.

## References

- D. Gątarek and B. Gołdys, "On weak solutions of stochastic equations in Hilbert spaces",
  *Stochastics and Stochastic Reports* 46(1–2), 41–51, 1994, Theorem 2,
  DOI `10.1080/17442509408833868`, MR 1787140, Zbl 0799.60047.
- G. Da Prato, A. Debussche, and R. Temam, "Stochastic Burgers' equation",
  *Nonlinear Differential Equations and Applications NoDEA* 1(4), 389–402, 1994,
  DOI `10.1007/BF01194987`, MR 1300148, Zbl 0811.60058.
- G. Da Prato and J. Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed.,
  Encyclopedia of Mathematics and its Applications 152, Cambridge University Press, 2014,
  Chapter 8, Theorem 8.2, ISBN `978-1-107-05584-1`, DOI `10.1017/CBO9781107295513`,
  MR 3236753, Zbl 1317.60077.

##
- `\label{thm:gatarek-goldys-burgers-weak}`: `gatarekGoldys_burgers_weak_existence`.
- `\label{prop:burgers-weak-base-case}`: `exists_isBurgersWeakMildSolution_zero_coeffs`.
- `\label{prop:burgers-weak-riccati-sharpness}`:
  `not_exists_isBurgersWeakMildSolution_riccati_blowup`.
- `\label{cor:parabolic-weak-of-burgers}`: `parabolic_weak_existence_of_burgers`.
- `\label{cor:tight-galerkin-of-burgers}`: `tight_galerkin_burgers_limit_of_weak_existence`.
-/

public section

noncomputable section

universe u

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped BigOperators InnerProductSpace NNReal ENNReal

namespace PaperLib.ProbabilityTheory

variable {H H₀ : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
  {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {c η₀ M₀ : ℝ} {ι : H₀ →L[ℝ] H} {e₀ : ℕ → H₀}

/-! ### 1. Published Megatheorem: Gątarek–Gołdys Weak Mild Existence -/

/-- **Gątarek–Gołdys Weak Mild Existence Theorem for Fractional-Drift Parabolic SPDEs**
(D. Gątarek & B. Gołdys, "On weak solutions of stochastic equations in Hilbert spaces",
*Stochastics and Stochastic Reports* 46(1–2), 41–51, 1994, Theorem 2,
DOI `10.1080/17442509408833868`, MR 1787140, Zbl 0799.60047;
G. Da Prato, A. Debussche & R. Temam, "Stochastic Burgers' equation",
*Nonlinear Differential Equations and Applications NoDEA* 1(4), 389–402, 1994,
DOI `10.1007/BF01194987`, MR 1300148, Zbl 0811.60058;
G. Da Prato & J. Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed.,
Cambridge University Press, 2014, Chapter 8, Theorem 8.2, ISBN `978-1-107-05584-1`,
DOI `10.1017/CBO9781107295513`, MR 3236753, Zbl 1317.60077).

Given a compact spectral semigroup with summability gap (`IsSpectralEmbedding`), a fractional
order `ϑ ∈ (0, 1)`, and state-continuous, jointly measurable, linear-growth, basis-symmetric
coefficients `(bDrift, FDrift, σ)`, there exists a filtered probability space supporting a
normal cylindrical Brownian motion and a continuous weak mild solution `X` starting from `x₀`. -/
megatheorem gatarekGoldys_burgers_weak_existence [MeasurableSpace H] [BorelSpace H]
    [CompleteSpace H₀]
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀)
    {ϑ M_g : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hM : 0 < M_g)
    {bDrift FDrift : ℝ → H → H} {σ : ℝ → H → (H₀ →L[ℝ] H)}
    (hb_cont : ∀ t > 0, Continuous (bDrift t)) (hF_cont : ∀ t > 0, Continuous (FDrift t))
    (hσ_cont : ∀ t > 0, Continuous (σ t))
    (hb_meas : Measurable (Function.uncurry bDrift))
    (hF_meas : Measurable (Function.uncurry FDrift))
    (hσ_meas : ∀ j : ℕ, Measurable (fun q : ℝ × H ↦ σ q.1 q.2 (e₀ j)))
    (hb : HasLinearGrowth M_g bDrift) (hF : HasLinearGrowth M_g FDrift)
    (hσ : HasLinearGrowth M_g σ)
    (hsymm : ∀ t > 0, ∀ x, IsSymmetricOnBasis b e₀ (σ t x)) (x₀ : H) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (P : @Measure Ω mΩ) (β : ℕ → ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → Ω → H),
      @IsBurgersWeakMildSolution Ω H H₀ mΩ _ _ _ _ _ ℱ P β b ev
        (isSpectralEmbedding_iff.mp hemb).1.nonneg_at e₀ ϑ bDrift FDrift σ x₀ X

/-! ### 2. Unconditional Base Case and Sharpness Counterexample (Standard Lean Axioms) -/

/-- Unconditional standard-axiom base case of `gatarekGoldys_burgers_weak_existence`:
when `bDrift = 0`, `FDrift = 0`, and `σ = 0`, the deterministic spectral semigroup orbit
`t ↦ S(t) x₀` is a Burgers weak mild solution for any `ϑ : ℝ`. -/
theorem exists_isBurgersWeakMildSolution_zero_coeffs
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀) (ϑ : ℝ) (x₀ : H) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (P : @Measure Ω mΩ) (β : ℕ → ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → Ω → H),
      @IsBurgersWeakMildSolution Ω H H₀ mΩ _ _ _ _ _ ℱ P β b ev
        (isSpectralEmbedding_iff.mp hemb).1.nonneg_at e₀ ϑ 0 0 0 x₀ X := by
  obtain ⟨Ω, mΩ, _, ℱ, P, β, hweak⟩ := exists_isWeakMildSolution_zero_noise b
    (isSpectralEmbedding_iff.mp hemb).1.nonneg_at e₀ x₀
  exact ⟨Ω, mΩ, ℱ, P, β, _, (isWeakMildSolution_iff_burgers_zero ϑ).mp hweak⟩

/-- Unconditional standard-axiom sharpness counterexample for
`gatarekGoldys_burgers_weak_existence`: if the linear-growth hypothesis on `bDrift` is dropped,
global continuous mild solutions on `ℝ≥0` need not exist even for deterministic (`σ = 0`,
`FDrift = 0`) smooth drifts. Specifically, with `ev 0 = 0` and the superlinear Riccati drift
`bDrift _ x = (1 + ⟪x, b 0⟫_ℝ ^ 2) • b 0`, any continuous mild solution starting at `0` satisfies
`u(t) = ∫_0^t (1 + u(s)^2) ds` in mode `0`, hence `arctan(u(t)) = t`, impossible at `t = 2`. -/
theorem not_exists_isBurgersWeakMildSolution_riccati_blowup
    (hev : ∀ k, 0 ≤ ev k) (hev0 : ev 0 = 0) (ϑ : ℝ) :
    ¬ ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
        (P : @Measure Ω mΩ) (β : ℕ → ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → Ω → H),
        @IsBurgersWeakMildSolution Ω H H₀ mΩ _ _ _ _ _ ℱ P β b ev hev e₀ ϑ
          (fun _ x ↦ (1 + ⟪x, b 0⟫_ℝ ^ 2) • b 0) 0 0 0 X := by
  rintro ⟨Ω, mΩ, ℱ, P, β, X, hsol⟩
  obtain ⟨hβ, _, hX_cont, I, hI_conv, hmild⟩ := isBurgersWeakMildSolution_iff.mp hsol
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hI_zero : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, I t ω = 0 := fun t ↦ by
    obtain ⟨_, _, _, h_coord⟩ := isMildStochasticConv_iff.mp hI_conv
    have hcoord0 : ∀ k : ℕ, ∀ᵐ ω ∂P, ⟪I t ω, b k⟫_ℝ = 0 := fun k ↦ by
      obtain ⟨J, hJ, hJ_eq⟩ := h_coord t k
      have hJ_int : (fun (s : ℝ≥0) ω ↦ Real.exp (-(ev k + 0) * ((t : ℝ) - (s : ℝ))) •
          innerSL ℝ ((0 : ℝ → H → H₀ →L[ℝ] H) (s : ℝ) (X s ω) (e₀ k))) = 0 := by
        ext s ω x; simp
      rw [hJ_int] at hJ
      have hsup_mem := hJ.2.2.2.2.1.2.2
      have hJ_sq_int : Integrable (fun ω ↦ ‖J t ω‖ ^ 2) P :=
        (hsup_mem.integrable_sq).mono'
          (((hJ.2.2.2.2.1.1 t le_rfl).mono (ℱ.le t)).norm.aestronglyMeasurable.pow 2)
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            have hcomp : IsCompact (Iic t) := by
              rw [← Set.Icc_bot]; exact isCompact_Icc
            have hle : ‖J t ω‖ ≤ sSup ((fun s : ℝ≥0 ↦ ‖J s ω‖) '' Iic t) :=
              le_csSup ((hcomp.image_of_continuousOn
                (hJ.2.2.2.2.1.2.1 ω).norm).bddAbove) ⟨t, le_rfl, rfl⟩
            exact sq_le_sq' (by linarith [norm_nonneg (J t ω)]) hle)
      have h_iso : ∫ ω, ‖J t ω‖ ^ 2 ∂P = 0 := by
        rw [hJ.2.2.2.2.2.2.2.1 t le_rfl]
        simp [ContinuousLinearMap.hilbertSchmidtNorm_zero]
      have hJ0 : ∀ᵐ ω ∂P, J t ω = 0 := by
        filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hJ_sq_int).mp h_iso]
          with ω hω
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hω)
      filter_upwards [hJ_eq, hJ0] with ω h1 h2
      exact h1.trans h2
    filter_upwards [ae_all_iff.mpr hcoord0] with ω hω
    exact b.repr.injective (lp.ext (funext fun k ↦ by
      simp only [HilbertBasis.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]
      rw [real_inner_comm, hω k]))
  -- Obtain a single sample ω where the mild equation holds for all rational times q ∈ ℚ
  have hae_q : ∀ᵐ ω ∂P, ∀ q : ℚ,
      X (q : ℝ).toNNReal ω = ∫ s in Ioo (0 : ℝ) (((q : ℝ).toNNReal : ℝ≥0) : ℝ),
        b.spectralSemigroupOp ev hev ((((q : ℝ).toNNReal : ℝ≥0) : ℝ) - s)
          ((1 + ⟪X s.toNNReal ω, b 0⟫_ℝ ^ 2) • b 0) := by
    have hq : ∀ q : ℚ, ∀ᵐ ω ∂P,
        X (q : ℝ).toNNReal ω = ∫ s in Ioo (0 : ℝ) (((q : ℝ).toNNReal : ℝ≥0) : ℝ),
          b.spectralSemigroupOp ev hev ((((q : ℝ).toNNReal : ℝ≥0) : ℝ) - s)
            ((1 + ⟪X s.toNNReal ω, b 0⟫_ℝ ^ 2) • b 0) := fun q ↦ by
      filter_upwards [hmild (q : ℝ).toNNReal, hI_zero (q : ℝ).toNNReal] with ω hm hi
      have hburg0 : burgersConvOp b ev hev ϑ 0 (fun s ↦ (0 : ℝ → H → H) s (X s.toNNReal ω))
          (((q : ℝ).toNNReal : ℝ≥0) : ℝ) = 0 := by
        rw [burgersConvOp_apply]; simp
      rw [hburg0, hi, map_zero, zero_add, add_zero, add_zero] at hm
      exact hm
    exact ae_all_iff.mpr hq
  obtain ⟨ω, hω⟩ := hae_q.exists
  let u : ℝ → ℝ := fun s ↦ ⟪X s.toNNReal ω, b 0⟫_ℝ
  have hu_cont : Continuous u :=
    ((innerSL ℝ (b 0)).continuous.comp ((hX_cont ω).comp continuous_real_toNNReal)).congr
      fun _ ↦ real_inner_comm _ _
  -- Mode-0 integral equation at every nonnegative rational q
  have hu_q : ∀ q : ℚ, (0 : ℝ) ≤ (q : ℝ) → u (q : ℝ) = ∫ s in (0 : ℝ)..(q : ℝ), (1 + u s ^ 2) :=
    fun q hq_nn ↦ by
      have hcoe : (((q : ℝ).toNNReal : ℝ≥0) : ℝ) = (q : ℝ) := Real.coe_toNNReal _ hq_nn
      dsimp [u]
      rw [hω q, hcoe]
      have hint_H : IntegrableOn
          (fun s : ℝ ↦ b.spectralSemigroupOp ev hev ((q : ℝ) - s) ((1 + u s ^ 2) • b 0))
          (Ioo 0 (q : ℝ)) volume := by
        have hcont : Continuous (fun s : ℝ ↦ (1 + u s ^ 2) • b 0) :=
          (continuous_const.add (hu_cont.pow 2)).smul continuous_const
        have hEq : ∀ s ∈ Ioo (0 : ℝ) (q : ℝ),
            b.spectralSemigroupOp ev hev ((q : ℝ) - s) ((1 + u s ^ 2) • b 0) =
              (1 + u s ^ 2) • b 0 := fun s _ ↦ by
          rw [map_smul, b.spectralSemigroupOp_apply_basis, hev0, neg_zero, zero_mul, Real.exp_zero,
            one_smul]
        exact (hcont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
          (fun s hs ↦ (hEq s hs).symm) measurableSet_Ioo
      rw [← real_inner_comm _ (b 0), ← innerSL_apply_apply ℝ (b 0),
        ← (innerSL ℝ (b 0)).integral_comp_comm hint_H,
        intervalIntegral.integral_of_le hq_nn, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [innerSL_apply_apply, map_smul, b.spectralSemigroupOp_apply_basis, hev0, neg_zero,
        zero_mul, Real.exp_zero, one_smul, inner_smul_right,
        real_inner_self_eq_norm_sq, b.orthonormal.1 0, one_pow, mul_one]
  -- Extend u(t) = ∫_0^t (1 + u(s)^2) ds to all t ∈ [0, 2] by density of ℚ and continuity
  have hu_int : ∀ t ∈ Icc (0 : ℝ) 2, u t = ∫ s in (0 : ℝ)..t, (1 + u s ^ 2) := fun t ht ↦ by
    have hrhs_cont : ContinuousOn (fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, (1 + u s ^ 2)) (Icc 0 2) := by
      have hint2 : IntegrableOn (fun s : ℝ ↦ 1 + u s ^ 2) (uIcc 0 2) volume := by
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
        exact (continuous_const.add (hu_cont.pow 2)).continuousOn.integrableOn_Icc
      exact (intervalIntegral.continuousOn_primitive_interval hint2).mono
        (by rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)])
    obtain ⟨q, hq_mem, hq_tend⟩ : ∃ q : ℕ → ℚ, (∀ n, ((q n : ℝ) ∈ Icc (0 : ℝ) 2)) ∧
        Tendsto (fun n ↦ (q n : ℝ)) atTop (𝓝 t) := by
      have hmem : ∀ n : ℕ, ∃ q : ℚ, (q : ℝ) ∈ Icc (0 : ℝ) 2 ∧
          |(q : ℝ) - t| < 1 / ((n : ℝ) + 1) := fun n ↦ by
        have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        by_cases ht0 : t = 0
        · exact ⟨0, ⟨by norm_num, by norm_num⟩, by simpa [ht0] using hε⟩
        · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          obtain ⟨q_r, hq_lt, hq_gt⟩ := exists_rat_btwn (max_lt ht_pos (sub_lt_self t hε))
          refine ⟨q_r, ⟨(le_max_left _ _).trans hq_lt.le, hq_gt.le.trans ht.2⟩, ?_⟩
          rw [abs_of_neg (sub_neg.mpr hq_gt), neg_sub]
          linarith [le_max_right (0 : ℝ) (t - 1 / ((n : ℝ) + 1))]
      choose q hq1 hq2 using hmem
      refine ⟨q, hq1, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      exact ⟨N, fun n hn ↦ (hq2 n).trans_le ((one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hn 1)).trans hN.le)⟩
    have hq_within : Tendsto (fun n ↦ (q n : ℝ)) atTop (𝓝[Icc 0 2] t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_tend
        (Eventually.of_forall hq_mem)
    exact tendsto_nhds_unique ((hu_cont.continuousOn t ht).tendsto.comp hq_within)
      (((hrhs_cont t ht).tendsto.comp hq_within).congr fun n ↦ (hu_q (q n) (hq_mem n).1).symm)
  -- Differentiate arctan(u(t)) on [0, 2] to obtain arctan(u(2)) = 2 > π / 2, contradiction
  have hu_deriv : ∀ t ∈ Ioo (0 : ℝ) 2, HasDerivAt u (1 + u t ^ 2) t := fun t ht ↦ by
    have hcont_f : Continuous (fun s : ℝ ↦ 1 + u s ^ 2) := continuous_const.add (hu_cont.pow 2)
    have hF_deriv : HasDerivAt (fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, (1 + u s ^ 2)) (1 + u t ^ 2) t :=
      intervalIntegral.integral_hasDerivAt_right
        (hcont_f.intervalIntegrable 0 t)
        (hcont_f.stronglyMeasurableAtFilter volume (𝓝 t))
        hcont_f.continuousAt
    refine hF_deriv.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    exact hu_int r ⟨hr.1.le, hr.2.le⟩
  have hcomp_deriv : ∀ t ∈ Ioo (0 : ℝ) 2, HasDerivAt (fun r ↦ Real.arctan (u r)) 1 t :=
    fun t ht ↦ by
      have h1 : HasDerivAt (fun r ↦ Real.arctan (u r))
          (1 / (1 + u t ^ 2) * (1 + u t ^ 2)) t :=
        (Real.hasDerivAt_arctan (u t)).comp t (hu_deriv t ht)
      have hpos : (1 : ℝ) + u t ^ 2 ≠ 0 := by positivity
      rwa [one_div_mul_cancel hpos] at h1
  have hftc : ∫ _ in (0 : ℝ)..2, (1 : ℝ) = Real.arctan (u 2) - Real.arctan (u 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
      (Real.continuous_arctan.comp hu_cont).continuousOn hcomp_deriv intervalIntegrable_const
  have hu0 : u 0 = 0 := by simpa using hu_int 0 ⟨le_rfl, by norm_num⟩
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero, hu0,
    Real.arctan_zero] at hftc
  have hlt : Real.arctan (u 2) < Real.pi / 2 := Real.arctan_lt_pi_div_two (u 2)
  have hpi : Real.pi / 2 < 2 := by linarith [Real.pi_lt_four]
  linarith

/-! ### 3. Corollaries Eliminating Parabolic Weak Existence and Tight Galerkin Limit -/

/-- Parabolic weak mild existence (`FDrift = 0`) derived from
`gatarekGoldys_burgers_weak_existence`. -/
@[megatheorem_corollary]
theorem parabolic_weak_existence_of_burgers [MeasurableSpace H] [BorelSpace H] [CompleteSpace H₀]
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀)
    {M_g : ℝ} (hM : 0 < M_g)
    {bDrift : ℝ → H → H} {σ : ℝ → H → (H₀ →L[ℝ] H)}
    (hb_cont : ∀ t > 0, Continuous (bDrift t)) (hσ_cont : ∀ t > 0, Continuous (σ t))
    (hb_meas : Measurable (Function.uncurry bDrift))
    (hσ_meas : ∀ j : ℕ, Measurable (fun q : ℝ × H ↦ σ q.1 q.2 (e₀ j)))
    (hb : HasLinearGrowth M_g bDrift) (hσ : HasLinearGrowth M_g σ)
    (hsymm : ∀ t > 0, ∀ x, IsSymmetricOnBasis b e₀ (σ t x)) (x₀ : H) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (P : @Measure Ω mΩ) (β : ℕ → ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → Ω → H),
      @IsWeakMildSolution Ω H H₀ mΩ _ _ _ _ _ ℱ P β b ev
        (isSpectralEmbedding_iff.mp hemb).1.nonneg_at e₀ bDrift σ x₀ X := by
  have hF0 : HasLinearGrowth M_g (0 : ℝ → H → H) :=
    hasLinearGrowth_iff.mpr ⟨hM, fun _ _ x ↦ by
      simp only [Pi.zero_apply, norm_zero]
      exact mul_nonneg hM.le (by linarith [norm_nonneg x])⟩
  obtain ⟨Ω, mΩ, ℱ, P, β, X, hburg⟩ := gatarekGoldys_burgers_weak_existence hemb
    (ϑ := 1 / 2) (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1) hM hb_cont (fun _ _ ↦ continuous_const)
    hσ_cont hb_meas measurable_const hσ_meas hb hF0 hσ hsymm x₀
  exact ⟨Ω, mΩ, ℱ, P, β, X, (isWeakMildSolution_iff_burgers_zero (1 / 2)).mpr hburg⟩

/-- Weak mild existence for Burgers-type SPDEs under tight Galerkin approximations, derived
directly from `gatarekGoldys_burgers_weak_existence`. -/
@[megatheorem_corollary]
theorem tight_galerkin_burgers_limit_of_weak_existence [MeasurableSpace H] [BorelSpace H]
    [CompleteSpace H₀]
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀)
    {ϑ M_g : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hM : 0 < M_g)
    {bDrift FDrift : ℝ → H → H} {σ : ℝ → H → (H₀ →L[ℝ] H)}
    (hb_cont : ∀ t > 0, Continuous (bDrift t)) (hF_cont : ∀ t > 0, Continuous (FDrift t))
    (hσ_cont : ∀ t > 0, Continuous (σ t))
    (hb_meas : Measurable (Function.uncurry bDrift))
    (hF_meas : Measurable (Function.uncurry FDrift))
    (hσ_meas : ∀ j : ℕ, Measurable (fun q : ℝ × H ↦ σ q.1 q.2 (e₀ j)))
    (hb : HasLinearGrowth M_g bDrift) (hF : HasLinearGrowth M_g FDrift)
    (hσ : HasLinearGrowth M_g σ) (hsymm : ∀ t > 0, ∀ x, IsSymmetricOnBasis b e₀ (σ t x))
    (x₀ : H) :
    ∀ {p : ℝ}, max (2 / η₀) (1 / (1 - ϑ)) < p →
      ∀ (Ω_m : ℕ → Type) [∀ m, MeasurableSpace (Ω_m m)]
        (ℱ_m : ∀ m, Filtration ℝ≥0 (by infer_instance : MeasurableSpace (Ω_m m)))
        (P_m : ∀ m, Measure (Ω_m m))
        (β_m : ∀ m, ℕ → ℝ≥0 → Ω_m m → ℝ) (X_m : ∀ m, ℝ≥0 → Ω_m m → H)
        (hsol_m : ∀ m, IsBurgersWeakMildSolution (ℱ_m m) (P_m m) (β_m m) b ev
          (isSpectralEmbedding_iff.mp hemb).1.nonneg_at e₀ ϑ bDrift
          (fun t x ↦ b.galerkinProj m (FDrift t x)) σ x₀ (X_m m)),
        (∀ (T : ℝ), 0 < T → ∃ C_T > 0, ∀ m : ℕ,
          (∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖X_m m t ω‖) '' Iic T.toNNReal)) ^ p ∂(P_m m)) ≤ C_T) →
        (∀ (T : ℝ), 0 < T → ∀ (ε : ℝ), 0 < ε → ∃ K : Set C(Icc (0 : ℝ) T, H), IsCompact K ∧
          ∀ m : ℕ, 1 - ε ≤
            (pathLawOn T (P_m m) (X_m m)
              (isBurgersWeakMildSolution_iff.mp (hsol_m m)).2.2.1).real K) →
        ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (P : @Measure Ω mΩ)
          (β : ℕ → ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → Ω → H),
          @IsBurgersWeakMildSolution Ω H H₀ mΩ _ _ _ _ _ ℱ P β b ev
            (isSpectralEmbedding_iff.mp hemb).1.nonneg_at e₀ ϑ bDrift FDrift σ x₀ X :=
  fun _ _ _ _ _ _ _ _ _ _ ↦
    gatarekGoldys_burgers_weak_existence hemb hϑ hM hb_cont hF_cont hσ_cont
      hb_meas hF_meas hσ_meas hb hF hσ hsymm x₀

end PaperLib.ProbabilityTheory
