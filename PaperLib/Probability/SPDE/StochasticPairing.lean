/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.ParabolicSPDE.CylindricalElem

import PaperLib.Probability.ParabolicSPDE.StochasticLimit

/-!
# Stochastic Pairing, Cylindrical Kernel Bounds, and $L^p(\ell^2)$ Smoothing

Provides the general $L^p(\mathbb{P} \otimes \mu) \to L^2(\mathbb{P})$ test-function pairing
continuity bound on arbitrary $\sigma$-finite measure spaces, the factored $L^2(\mathbb{P})$
bound for kernel-paired elementary cylindrical stochastic integrals on arbitrary monotone time
grids, and $L^p(\ell^2)$ spatial heat-kernel smoothing and product-measure triple-integral helpers
solely under standard Lean axioms.

## Main results

* `PaperLib.Probability.lintegral_enorm_integral_mul_sq_le`
* `PaperLib.Probability.lintegral_enorm_cylElemIntegral_kernel_pair_sq_le`
* `PaperLib.Probability.integrable_mul_of_lintegral_rpow_lt_top₁`
* `PaperLib.Probability.heatKernel_conv_sub_eq`
* `PaperLib.Probability.tsum_add_enorm_sq_rpow_le`
* `PaperLib.Probability.tsum_sub_enorm_sq_rpow_le`
* `PaperLib.Probability.lintegral_triple_add_prod`
* `PaperLib.Probability.lintegral_triple_finset_sum_prod`
* `PaperLib.Probability.stopped_besselPotential_lp_props`
* `PaperLib.Probability.tendsto_mode_tail_ell2_lintegral`
* `PaperLib.Probability.exists_heatKernel_conv_ell2_sub_lt`

## References

* N. V. Krylov, "On $L_p$-theory of stochastic partial differential equations in the whole space",
  *SIAM J. Math. Anal.* 27(2), 313–340 (1996), DOI `10.1137/s0036141094263317`.
* N. V. Krylov, "An analytic approach to SPDEs", in
  *Stochastic Partial Differential Equations: Six Perspectives*, Math. Surveys Monogr. 64, AMS,
  185–242 (1999), DOI `10.1090/surv/064/05`.
* R. Mikulevicius & B. Rozovskii, "A note on Krylov's $L_p$-theory for systems of SPDEs",
  *Electron. J. Probab.* 6, 1–35 (2001), DOI `10.1214/ejp.v6-85`.
* G. Da Prato & J. Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed., Cambridge
  Univ. Press, 2014, DOI `10.1017/cbo9781107295513`.
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton
  Univ. Press, 1971, DOI `10.1515/9781400883882`.
-/

public section

open MeasureTheory Filter Finset Topology
open _root_.ProbabilityTheory
open scoped NNReal ENNReal Real Convolution

namespace PaperLib.Probability

/-! ### Section 1: `L^p(P × μ) → L²(P)` pairing continuity and kernel-paired bounds -/

section PairingAndKernelBounds

/-- **`L^p(P × μ) → L²(P)` pairing bound**: for `p ≥ 2` and bounded integrable `Φ : X → ℝ` on
a σ-finite measure space `(X, μ)`, `∫⁻ ω, ‖∫ x, f ω x * Φ x ∂μ‖ₑ ^ 2 ∂P` is controlled by
`(∫⁻ ω, ∫⁻ x, ‖f ω x‖ₑ ^ p ∂μ ∂P) ^ (2 / p)`. -/
theorem lintegral_enorm_integral_mul_sq_le {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure X} [SigmaFinite μ]
    {p M : ℝ} (hp : 2 ≤ p)
    {Φ : X → ℝ} (hΦ_int : Integrable Φ μ) (hΦ_bdd : ∀ x, |Φ x| ≤ M)
    {f : Ω → X → ℝ}
    (hf : AEStronglyMeasurable (fun q : Ω × X => f q.1 q.2) (P.prod μ)) :
    ∫⁻ ω, ‖∫ x : X, f ω x * Φ x ∂μ‖ₑ ^ (2 : ℝ) ∂P ≤
      (∫⁻ x, ‖Φ x‖ₑ ∂μ) *
        ((∫⁻ x, ‖Φ x‖ₑ ∂μ) ^ (p / 2 - 1) * ENNReal.ofReal M *
          ∫⁻ ω, ∫⁻ x : X, ‖f ω x‖ₑ ^ p ∂μ ∂P) ^ (2 / p) := by
  let IΦ : ℝ≥0∞ := ∫⁻ x : X, ‖Φ x‖ₑ ∂μ
  have hp0 : 0 < p := by linarith
  have hp2_ge1 : 1 ≤ p / 2 := by linarith
  have h2p_pos : 0 < 2 / p := by positivity
  let f' : Ω × X → ℝ := hf.mk (fun q : Ω × X => f q.1 q.2)
  have hf'_sm : StronglyMeasurable f' := hf.stronglyMeasurable_mk
  have hf'_ae : (fun q : Ω × X => f q.1 q.2) =ᵐ[P.prod μ] f' := hf.ae_eq_mk
  have hf'_ae_ω : ∀ᵐ ω ∂P, ∀ᵐ x : X ∂μ, f ω x = f' (ω, x) :=
    Measure.ae_ae_of_ae_prod hf'_ae
  have hstep1 : ∀ᵐ ω ∂P,
      ‖∫ x : X, f ω x * Φ x ∂μ‖ₑ ^ (2 : ℝ) ≤
        IΦ * ∫⁻ x : X, ‖Φ x‖ₑ * ‖f' (ω, x)‖ₑ ^ (2 : ℝ) ∂μ := by
    filter_upwards [hf'_ae_ω] with ω hω
    have heq : ∫ x : X, f ω x * Φ x ∂μ = ∫ x : X, f' (ω, x) * Φ x ∂μ :=
      integral_congr_ae (hω.mono fun x hx => by dsimp only; rw [hx])
    rw [heq]
    have h1 : ‖∫ x : X, f' (ω, x) * Φ x ∂μ‖ₑ ≤ ∫⁻ x : X, ‖Φ x‖ₑ * ‖f' (ω, x)‖ₑ ∂μ := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun x => ?_)
      rw [eNorm_mul, mul_comm]
    have hf'_ω : Measurable (fun x : X => ‖f' (ω, x)‖ₑ) :=
      (hf'_sm.measurable.comp (measurable_const.prodMk measurable_id)).eNorm
    calc ‖∫ x : X, f' (ω, x) * Φ x ∂μ‖ₑ ^ (2 : ℝ)
        ≤ (∫⁻ x : X, ‖Φ x‖ₑ * ‖f' (ω, x)‖ₑ ∂μ) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow h1 zero_le_two
      _ ≤ IΦ ^ ((2 : ℝ) - 1) * ∫⁻ x : X, ‖Φ x‖ₑ * ‖f' (ω, x)‖ₑ ^ (2 : ℝ) ∂μ :=
          lintegral_mul_rpow_le₁ one_le_two hΦ_int.aestronglyMeasurable.eNorm
            hf'_ω.aemeasurable le_rfl
      _ = IΦ * ∫⁻ x : X, ‖Φ x‖ₑ * ‖f' (ω, x)‖ₑ ^ (2 : ℝ) ∂μ := by
          rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one]
  have hΦ_prod : AEMeasurable (fun q : Ω × X => ‖Φ q.2‖ₑ) (P.prod μ) :=
    hΦ_int.aestronglyMeasurable.eNorm.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd
  have hf'_sq : AEMeasurable (fun q : Ω × X => ‖f' q‖ₑ ^ (2 : ℝ)) (P.prod μ) :=
    (hf'_sm.measurable.eNorm.pow_const (2 : ℝ)).aemeasurable
  have hw_mass : ∫⁻ q : Ω × X, ‖Φ q.2‖ₑ ∂(P.prod μ) = IΦ := by
    rw [lintegral_prod _ hΦ_prod]
    dsimp only
    rw [lintegral_const, measure_univ, mul_one]
  have hstep2 : (∫⁻ q : Ω × X, ‖Φ q.2‖ₑ * ‖f' q‖ₑ ^ (2 : ℝ) ∂(P.prod μ)) ^ (p / 2) ≤
      IΦ ^ (p / 2 - 1) * ENNReal.ofReal M *
        ∫⁻ ω, ∫⁻ x : X, ‖f ω x‖ₑ ^ p ∂μ ∂P := by
    have hhol := lintegral_mul_rpow_le₁ hp2_ge1 hΦ_prod hf'_sq hw_mass.le
    refine hhol.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_right ?_ _
    calc ∫⁻ q : Ω × X, ‖Φ q.2‖ₑ * (‖f' q‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂(P.prod μ)
        ≤ ∫⁻ q : Ω × X, ENNReal.ofReal M * ‖f' q‖ₑ ^ p ∂(P.prod μ) := by
          refine lintegral_mono fun q => ?_
          rw [← ENNReal.rpow_mul, show (2 : ℝ) * (p / 2) = p by ring]
          exact mul_le_mul_left ((Real.eNorm_eq_ofReal_abs (Φ q.2)).trans_le
            (ENNReal.ofReal_le_ofReal (hΦ_bdd q.2))) _
      _ = ENNReal.ofReal M * ∫⁻ q : Ω × X, ‖f' q‖ₑ ^ p ∂(P.prod μ) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal M * ∫⁻ ω, ∫⁻ x : X, ‖f ω x‖ₑ ^ p ∂μ ∂P := by
          congr 1
          exact (lintegral_congr_ae (hf'_ae.symm.mono fun q hq => by
            rw [hq])).trans (lintegral_prod _ (hf.eNorm.pow_const p))
  have hstep2' : ∫⁻ q : Ω × X, ‖Φ q.2‖ₑ * ‖f' q‖ₑ ^ (2 : ℝ) ∂(P.prod μ) ≤
      (IΦ ^ (p / 2 - 1) * ENNReal.ofReal M *
        ∫⁻ ω, ∫⁻ x : X, ‖f ω x‖ₑ ^ p ∂μ ∂P) ^ (2 / p) := by
    have hpow := ENNReal.rpow_le_rpow hstep2 h2p_pos.le
    rwa [← ENNReal.rpow_mul, show p / 2 * (2 / p) = 1 by field_simp, ENNReal.rpow_one] at hpow
  calc ∫⁻ ω, ‖∫ x : X, f ω x * Φ x ∂μ‖ₑ ^ (2 : ℝ) ∂P
      ≤ ∫⁻ ω, IΦ * ∫⁻ x : X, ‖Φ x‖ₑ * ‖f' (ω, x)‖ₑ ^ (2 : ℝ) ∂μ ∂P :=
        lintegral_mono_ae hstep1
    _ = IΦ * ∫⁻ ω, ∫⁻ x : X, ‖Φ x‖ₑ * ‖f' (ω, x)‖ₑ ^ (2 : ℝ) ∂μ ∂P :=
        lintegral_const_mul' _ _ hΦ_int.hasFiniteIntegral.ne
    _ = IΦ * ∫⁻ q : Ω × X, ‖Φ q.2‖ₑ * ‖f' q‖ₑ ^ (2 : ℝ) ∂(P.prod μ) := by
        congr 1; exact (lintegral_prod _ (hΦ_prod.mul hf'_sq)).symm
    _ ≤ _ := mul_le_mul_right hstep2' _

/-- **`L²(P)` bound for kernel-paired elementary cylindrical stochastic integrals**: for any
monotone grid `u` on `Set.Iic n`, any bounded `ℱ (u i)`-adapted spatial field `f`, and any
kernel family `D : ℕ → X → ℝ` with uniform `L¹(μ)` bound `K₁` and uniform `L^∞(μ)` bound `K₂`,
`∫⁻ ω, ‖cylElemIntegral β u n K (fun i ω k => ∫ y, f i ω k y * D i y ∂μ) t ω‖ₑ ^ 2 ∂P` is
bounded in terms of `bdgConst 2`, `K₁`, `K₂`, `T`, and the `L^p(P × (0, T] × μ; ℓ²)` norm of
`cylElemIntegrand u n K (fun i ω k => f i ω k y)`. -/
theorem lintegral_enorm_cylElemIntegral_kernel_pair_sq_le {Ω X : Type*}
    [mΩ : MeasurableSpace Ω] [mX : MeasurableSpace X]
    {ℱ : Filtration ℝ≥0 mΩ} {P : @Measure Ω mΩ} {μ : Measure X} [SigmaFinite μ]
    {T : ℝ≥0} {u : ℕ → ℝ≥0} {n K : ℕ} {p K₁ K₂ : ℝ} (hp : 2 ≤ p)
    (hu : MonotoneOn u (Set.Iic n))
    {β : ℕ → ℝ≥0 → Ω → ℝ}
    (hβ : IsCylindricalPreBrownian ℱ β P) (hβ_cont : ∀ k ω, Continuous (fun r => β k r ω))
    {f : ℕ → Ω → ℕ → X → ℝ}
    (hf_sm : ∀ i < n, ∀ k < K,
      StronglyMeasurable[(ℱ (u i)).prod mX] (fun q : Ω × X => f i q.1 k q.2))
    (hf_bdd : ∀ i < n, ∀ k < K, ∃ M : ℝ, ∀ ω y, |f i ω k y| ≤ M)
    {D : ℕ → X → ℝ}
    (hD_am : ∀ i < n, AEStronglyMeasurable (D i) μ)
    (hD_L1 : ∀ i < n, ∫⁻ y : X, ‖D i y‖ₑ ∂μ ≤ ENNReal.ofReal K₁)
    (hD_bdd : ∀ i < n, ∀ y : X, |D i y| ≤ K₂)
    {t : ℝ≥0} (htT : t ≤ T) :
    ∫⁻ ω, ‖cylElemIntegral β u n K
        (fun i ω k => ∫ y : X, f i ω k y * D i y ∂μ) t ω‖ₑ ^ (2 : ℝ) ∂P ≤
      ENNReal.ofReal (bdgConst 2) *
        (ENNReal.ofReal K₁ *
          (ENNReal.ofReal ((T : ℝ) * K₁) ^ (p / 2 - 1) * ENNReal.ofReal K₂ *
            ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : X,
              (∑' k : ℕ, ‖cylElemIntegrand u n K (fun i ω k => f i ω k y) s ω k‖ₑ ^ (2 : ℝ)) ^
                (p / 2) ∂μ ∂TauCeti.nnvolume ∂P) ^ (2 / p)) := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hp0 : 0 < p := by linarith
  have hp2_ge1 : 1 ≤ p / 2 := by linarith
  have h2p_pos : 0 < 2 / p := by positivity
  let D' : ℕ → X → ℝ := fun i => if hi : i < n then (hD_am i hi).mk (D i) else 0
  have hD'_sm (i : ℕ) : StronglyMeasurable (D' i) := by
    by_cases hi : i < n
    · dsimp only [D']; rw [dite_eq_left hi]; exact (hD_am i hi).stronglyMeasurable_mk
    · dsimp only [D']; rw [dite_eq_right hi]; exact stronglyMeasurable_const
  have hD'_ae {i : ℕ} (hi : i < n) : D i =ᵐ[μ] D' i := by
    dsimp only [D']; rw [dite_eq_left hi]; exact (hD_am i hi).ae_eq_mk
  have hD_int {i : ℕ} (hi : i < n) : Integrable (D i) μ :=
    ⟨hD_am i hi, hasFiniteIntegral_iff_eNorm.mpr ((hD_L1 i hi).trans_lt ENNReal.ofReal_lt_top)⟩
  have hD'_L1 (i : ℕ) : ∫⁻ y : X, ‖D' i y‖ₑ ∂μ ≤ ENNReal.ofReal K₁ := by
    by_cases hi : i < n
    · refine (lintegral_congr_ae ((hD'_ae hi).symm.mono fun y hy => ?_)).trans_le (hD_L1 i hi)
      rw [hy]
    · have h0 : D' i = 0 := by dsimp only [D']; rw [dite_eq_right hi]
      rw [h0]; simp only [Pi.zero_apply, eNorm_zero, lintegral_zero]; exact bot_le
  have hD'_bdd_ae : ∀ᵐ y ∂μ, ∀ i : ℕ, ‖D' i y‖ₑ ≤ ENNReal.ofReal K₂ := by
    refine ae_all_iff.mpr fun i => ?_
    by_cases hi : i < n
    · refine (hD'_ae hi).symm.mono fun y hy => ?_
      rw [hy, Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hD_bdd i hi y)
    · have h0 : D' i = 0 := by dsimp only [D']; rw [dite_eq_right hi]
      refine Eventually.of_forall fun y => ?_
      rw [h0, Pi.zero_apply, eNorm_zero]; exact bot_le
  let c : ℕ → Ω → ℕ → ℝ := fun i ω k => ∫ y : X, f i ω k y * D i y ∂μ
  have hf_m (i : ℕ) (hi : i < n) (k : ℕ) (hk : k < K) :
      StronglyMeasurable[mΩ.prod mX] (fun q : Ω × X => f i q.1 k q.2) :=
    (hf_sm i hi k hk).mono (MeasurableSpace.prod_mono (ℱ.le (u i)) le_rfl)
  have hc_sm (i : ℕ) (hi : i < n) (k : ℕ) (hk : k < K) :
      StronglyMeasurable[ℱ (u i)] (fun ω => c i ω k) := by
    have heq : (fun ω => c i ω k) = fun ω => ∫ y : X, f i ω k y * D' i y ∂μ :=
      funext fun ω =>
        integral_congr_ae ((hD'_ae hi).mono fun y hy => by dsimp only; rw [hy])
    rw [heq]
    exact @StronglyMeasurable.integral_prod_right' Ω X ℝ (ℱ (u i)) mX μ _ _ _ _
      ((hf_sm i hi k hk).mul
        ((hD'_sm i).comp_measurable (@measurable_snd Ω X (ℱ (u i)) mX)))
  have hc_bdd (i : ℕ) (hi : i < n) (k : ℕ) (hk : k < K) :
      ∃ M : ℝ, ∀ ω, |c i ω k| ≤ M := by
    obtain ⟨Mf, hMf⟩ := hf_bdd i hi k hk
    refine ⟨max Mf 0 * ∫ y : X, |D i y| ∂μ, fun ω => ?_⟩
    have hf_y_am : AEStronglyMeasurable (fun y : X => f i ω k y) μ :=
      ((hf_m i hi k hk).comp_measurable
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hint : Integrable (fun y : X => f i ω k y * D i y) μ :=
      (hD_int hi).bdd_mul hf_y_am (ae_of_all μ fun y => by
        rw [Real.norm_eq_abs]; exact hMf ω y)
    calc |c i ω k|
        ≤ ∫ y : X, |f i ω k y * D i y| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ y : X, max Mf 0 * |D i y| ∂μ := by
          refine integral_mono hint.abs ((hD_int hi).abs.const_mul (max Mf 0)) fun y => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right ((hMf ω y).trans (le_max_left Mf 0)) (abs_nonneg _)
      _ = max Mf 0 * ∫ y : X, |D i y| ∂μ := integral_const_mul _ _
  have hbdg := lintegral_enorm_cylElemIntegral_rpow_le hβ hβ_cont hu hc_sm hc_bdd two_pos t
  simp_rw [show (2 : ℝ) / 2 = 1 by norm_num, ENNReal.rpow_one,
    cylElemQuadVar_ofReal_eq_lintegral (K := K) hu] at hbdg
  let H : ℝ≥0 → Ω → ℕ → X → ℝ :=
    fun s ω k y => cylElemIntegrand u n K (fun i ω k => f i ω k y) s ω k
  let Ds : ℝ≥0 → X → ℝ :=
    fun s y => ∑ i ∈ range n, (Set.Ioc (u i) (u (i + 1))).indicator (fun _ => D' i y) s
  have hDs_m : Measurable (fun q : ℝ≥0 × X => Ds q.1 q.2) :=
    Finset.measurable_sum (range n) fun i _ =>
      ((hD'_sm i).measurable.comp measurable_snd).indicator
        (measurableSet_Ioc.preimage measurable_fst)
  have hH_m (k : ℕ) : Measurable (fun q : Ω × ℝ≥0 × X => H q.2.1 q.1 k q.2.2) := by
    by_cases hk : k < K
    · have heq : (fun q : Ω × ℝ≥0 × X => H q.2.1 q.1 k q.2.2) =
          fun q => ∑ i ∈ range n, {r : Ω × ℝ≥0 × X |
            r.2.1 ∈ Set.Ioc (u i) (u (i + 1))}.indicator (fun r => f i r.1 k r.2.2) q := by
        ext q; dsimp only [H]
        rw [cylElemIntegrand_def, ite_eq_left hk]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : q.2.1 ∈ Set.Ioc (u i) (u (i + 1))
        · rw [Set.indicator_of_mem hi, Set.indicator_of_mem (show q ∈ _ from hi)]
        · rw [Set.indicator_of_notMem hi, Set.indicator_of_notMem (show q ∉ _ from hi)]
      rw [heq]
      refine Finset.measurable_sum (range n) fun i hi => ?_
      refine ((hf_m i (mem_range.mp hi) k hk).measurable.comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).indicator ?_
      exact measurableSet_Ioc.preimage (measurable_fst.comp measurable_snd)
    · have h0 : (fun q : Ω × ℝ≥0 × X => H q.2.1 q.1 k q.2.2) = 0 := funext fun q =>
        cylElemIntegrand_of_ge u n K (fun i ω k => f i ω k q.2.2) q.2.1 q.1 (not_lt.mp hk)
      rw [h0]; exact measurable_const
  have hdisj : Set.Pairwise (range n : Set ℕ) fun i j =>
      Disjoint (Set.Ioc (u i) (u (i + 1))) (Set.Ioc (u j) (u (j + 1))) := by
    intro i hi j hj hij
    rw [Set.disjoint_left]
    intro s hsi hsj
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have hle : u (i + 1) ≤ u j :=
        hu (Set.mem_Iic.mpr (Nat.succ_le_of_lt (mem_range.mp hi)))
          (Set.mem_Iic.mpr (mem_range.mp hj).le) (Nat.succ_le_of_lt hlt)
      exact not_lt.mpr (hsi.2.trans hle) hsj.1
    · have hle : u (j + 1) ≤ u i :=
        hu (Set.mem_Iic.mpr (Nat.succ_le_of_lt (mem_range.mp hj)))
          (Set.mem_Iic.mpr (mem_range.mp hi).le) (Nat.succ_le_of_lt hlt)
      exact not_lt.mpr (hsj.2.trans hle) hsi.1
  have hDs_L1 (s : ℝ≥0) : ∫⁻ y : X, ‖Ds s y‖ₑ ∂μ ≤ ENNReal.ofReal K₁ := by
    by_cases hex : ∃ i ∈ range n, s ∈ Set.Ioc (u i) (u (i + 1))
    · obtain ⟨i₀, hi₀, hs₀⟩ := hex
      have hEq (y : X) : Ds s y = D' i₀ y := by
        dsimp only [Ds]
        rw [Finset.sum_eq_single i₀]
        · exact Set.indicator_of_mem hs₀ _
        · intro j hj hne
          exact Set.indicator_of_notMem (fun hsj =>
            Set.disjoint_left.1 (hdisj hi₀ hj hne.symm) hs₀ hsj) _
        · intro h; exact absurd hi₀ h
      simp_rw [hEq]; exact hD'_L1 i₀
    · push Not at hex
      have hEq (y : X) : Ds s y = 0 :=
        Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem (hex i hi) _
      simp_rw [hEq, eNorm_zero, lintegral_zero]; exact bot_le
  have hpt_s (ω : Ω) (s : ℝ≥0) :
      (∑' k : ℕ, ‖cylElemIntegrand u n K c s ω k‖ₑ ^ (2 : ℝ)) ≤
        ENNReal.ofReal K₁ *
          ∫⁻ y : X, ‖Ds s y‖ₑ * ∑' k : ℕ, ‖H s ω k y‖ₑ ^ (2 : ℝ) ∂μ := by
    have hterm (k : ℕ) :
        ‖cylElemIntegrand u n K c s ω k‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal K₁ * ∫⁻ y : X, ‖Ds s y‖ₑ * ‖H s ω k y‖ₑ ^ (2 : ℝ) ∂μ := by
      by_cases hk : k < K
      · by_cases hex : ∃ i ∈ range n, s ∈ Set.Ioc (u i) (u (i + 1))
        · obtain ⟨i₀, hi₀, hs₀⟩ := hex
          have hci : cylElemIntegrand u n K c s ω k =
              ∫ y : X, H s ω k y * Ds s y ∂μ := by
            rw [cylElemIntegrand_def, ite_eq_left hk, Finset.sum_eq_single i₀]
            · rw [Set.indicator_of_mem hs₀]; dsimp only [c]
              refine integral_congr_ae ((hD'_ae (mem_range.mp hi₀)).mono fun y hy => ?_)
              have hHy : H s ω k y = f i₀ ω k y := by
                dsimp only [H]
                rw [cylElemIntegrand_def, ite_eq_left hk, Finset.sum_eq_single i₀]
                · exact Set.indicator_of_mem hs₀ _
                · intro j hj hne
                  exact Set.indicator_of_notMem (fun hsj =>
                    Set.disjoint_left.1 (hdisj hi₀ hj hne.symm) hs₀ hsj) _
                · intro h; exact absurd hi₀ h
              have hDy : Ds s y = D' i₀ y := by
                dsimp only [Ds]; rw [Finset.sum_eq_single i₀]
                · exact Set.indicator_of_mem hs₀ _
                · intro j hj hne
                  exact Set.indicator_of_notMem (fun hsj =>
                    Set.disjoint_left.1 (hdisj hi₀ hj hne.symm) hs₀ hsj) _
                · intro h; exact absurd hi₀ h
              dsimp only; rw [hHy, hDy, hy]
            · intro j hj hne
              exact Set.indicator_of_notMem (fun hsj =>
                Set.disjoint_left.1 (hdisj hi₀ hj hne.symm) hs₀ hsj) _
            · intro h; exact absurd hi₀ h
          rw [hci]
          have h1 : ‖∫ y : X, H s ω k y * Ds s y ∂μ‖ₑ ≤
              ∫⁻ y : X, ‖Ds s y‖ₑ * ‖H s ω k y‖ₑ ∂μ := by
            refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun y => ?_)
            rw [eNorm_mul, mul_comm]
          have hDsm : Measurable (fun y : X => ‖Ds s y‖ₑ) :=
            (hDs_m.comp (measurable_const.prodMk measurable_id)).eNorm
          have hHsm : Measurable (fun y : X => ‖H s ω k y‖ₑ) :=
            ((hH_m k).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).eNorm
          calc ‖∫ y : X, H s ω k y * Ds s y ∂μ‖ₑ ^ (2 : ℝ)
              ≤ (∫⁻ y : X, ‖Ds s y‖ₑ * ‖H s ω k y‖ₑ ∂μ) ^ (2 : ℝ) :=
                ENNReal.rpow_le_rpow h1 zero_le_two
            _ ≤ ENNReal.ofReal K₁ ^ ((2 : ℝ) - 1) *
                  ∫⁻ y : X, ‖Ds s y‖ₑ * ‖H s ω k y‖ₑ ^ (2 : ℝ) ∂μ :=
                lintegral_mul_rpow_le₁ one_le_two hDsm.aemeasurable hHsm.aemeasurable (hDs_L1 s)
            _ = ENNReal.ofReal K₁ *
                  ∫⁻ y : X, ‖Ds s y‖ₑ * ‖H s ω k y‖ₑ ^ (2 : ℝ) ∂μ := by
                rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one]
        · push Not at hex
          have h0 : cylElemIntegrand u n K c s ω k = 0 := by
            rw [cylElemIntegrand_def, ite_eq_left hk]
            exact Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem (hex i hi) _
          rw [h0, eNorm_zero, ENNReal.zero_rpow_of_pos two_pos]; exact bot_le
      · rw [cylElemIntegrand_def, ite_eq_right hk, eNorm_zero, ENNReal.zero_rpow_of_pos two_pos]
        exact bot_le
    have hmk (k : ℕ) : AEMeasurable (fun y : X => ‖Ds s y‖ₑ * ‖H s ω k y‖ₑ ^ (2 : ℝ)) μ :=
      (((hDs_m.comp (measurable_const.prodMk measurable_id)).eNorm).mul
        (((hH_m k).comp (measurable_const.prodMk
          (measurable_const.prodMk measurable_id))).eNorm.pow_const (2 : ℝ))).aemeasurable
    calc ∑' k : ℕ, ‖cylElemIntegrand u n K c s ω k‖ₑ ^ (2 : ℝ)
        ≤ ∑' k : ℕ, ENNReal.ofReal K₁ *
            ∫⁻ y : X, ‖Ds s y‖ₑ * ‖H s ω k y‖ₑ ^ (2 : ℝ) ∂μ := tsum_le_tsum hterm
      _ = ENNReal.ofReal K₁ *
            ∑' k : ℕ, ∫⁻ y : X, ‖Ds s y‖ₑ * ‖H s ω k y‖ₑ ^ (2 : ℝ) ∂μ := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal K₁ *
            ∫⁻ y : X, ∑' k : ℕ, ‖Ds s y‖ₑ * ‖H s ω k y‖ₑ ^ (2 : ℝ) ∂μ := by
          congr 1; exact (lintegral_tsum hmk).symm
      _ = ENNReal.ofReal K₁ *
            ∫⁻ y : X, ‖Ds s y‖ₑ * ∑' k : ℕ, ‖H s ω k y‖ₑ ^ (2 : ℝ) ∂μ := by
          congr 1; exact lintegral_congr fun y => ENNReal.tsum_mul_left
  let μT : Measure ℝ≥0 := TauCeti.nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)
  let μAll : Measure (Ω × ℝ≥0 × X) := P.prod (μT.prod μ)
  have hqmp_x : QuasiMeasurePreserving (fun q : Ω × ℝ≥0 × X => q.2.2) μAll μ :=
    Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd
  have hDs_bdd_ae : ∀ᵐ q : Ω × ℝ≥0 × X ∂μAll, ‖Ds q.2.1 q.2.2‖ₑ ≤ ENNReal.ofReal K₂ := by
    filter_upwards [hqmp_x.ae hD'_bdd_ae] with q hq
    by_cases hex : ∃ i ∈ range n, q.2.1 ∈ Set.Ioc (u i) (u (i + 1))
    · obtain ⟨i₀, hi₀, hs₀⟩ := hex
      have hEq : Ds q.2.1 q.2.2 = D' i₀ q.2.2 := by
        dsimp only [Ds]
        rw [Finset.sum_eq_single i₀]
        · exact Set.indicator_of_mem hs₀ _
        · intro j hj hne
          exact Set.indicator_of_notMem (fun hsj =>
            Set.disjoint_left.1 (hdisj hi₀ hj hne.symm) hs₀ hsj) _
        · intro h; exact absurd hi₀ h
      rw [hEq]; exact hq i₀
    · push Not at hex
      have hEq : Ds q.2.1 q.2.2 = 0 :=
        Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem (hex i hi) _
      rw [hEq, eNorm_zero]; exact bot_le
  have hS_m : Measurable (fun q : Ω × ℝ≥0 × X => ∑' k : ℕ, ‖H q.2.1 q.1 k q.2.2‖ₑ ^ (2 : ℝ)) :=
    Measurable.tsum fun (k : ℕ) => (hH_m k).eNorm.pow_const (2 : ℝ)
  have hW_m : Measurable (fun q : Ω × ℝ≥0 × X => ‖Ds q.2.1 q.2.2‖ₑ) :=
    (hDs_m.comp measurable_snd).eNorm
  have hW_mass : ∫⁻ q : Ω × ℝ≥0 × X, ‖Ds q.2.1 q.2.2‖ₑ ∂μAll ≤
      ENNReal.ofReal ((T : ℝ) * K₁) := by
    rw [lintegral_prod _ hW_m.aemeasurable]
    calc ∫⁻ _ω : Ω, ∫⁻ p : ℝ≥0 × X, ‖Ds p.1 p.2‖ₑ ∂(μT.prod μ) ∂P
        = ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : X, ‖Ds s y‖ₑ ∂μ ∂TauCeti.nnvolume := by
          rw [lintegral_const, measure_univ, mul_one, lintegral_prod _ hDs_m.eNorm.aemeasurable]
      _ ≤ ∫⁻ _s in Set.Ioc (0 : ℝ≥0) T, ENNReal.ofReal K₁ ∂TauCeti.nnvolume :=
          lintegral_mono hDs_L1
      _ = ENNReal.ofReal K₁ * TauCeti.nnvolume (Set.Ioc (0 : ℝ≥0) T) :=
          setLIntegral_const (Set.Ioc (0 : ℝ≥0) T) _
      _ = ENNReal.ofReal ((T : ℝ) * K₁) := by
          rw [TauCeti.nnvolume_Ioc, tsub_zero, ← ENNReal.ofReal_coe_nnreal, mul_comm,
            ← ENNReal.ofReal_mul (NNReal.coe_nonneg T)]
  have hhol := lintegral_mul_rpow_le₁ (μ := μAll) hp2_ge1
    hW_m.aemeasurable hS_m.aemeasurable hW_mass
  have hhol' : ∫⁻ q : Ω × ℝ≥0 × X, ‖Ds q.2.1 q.2.2‖ₑ *
      (∑' k : ℕ, ‖H q.2.1 q.1 k q.2.2‖ₑ ^ (2 : ℝ)) ∂μAll ≤
      (ENNReal.ofReal ((T : ℝ) * K₁) ^ (p / 2 - 1) * ENNReal.ofReal K₂ *
        ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : X,
          (∑' k : ℕ, ‖H s ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂μ ∂TauCeti.nnvolume ∂P) ^ (2 / p) := by
    have hstep : (∫⁻ q : Ω × ℝ≥0 × X, ‖Ds q.2.1 q.2.2‖ₑ *
        (∑' k : ℕ, ‖H q.2.1 q.1 k q.2.2‖ₑ ^ (2 : ℝ)) ∂μAll) ^ (p / 2) ≤
        ENNReal.ofReal ((T : ℝ) * K₁) ^ (p / 2 - 1) * ENNReal.ofReal K₂ *
          ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : X,
            (∑' k : ℕ, ‖H s ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂μ ∂TauCeti.nnvolume ∂P := by
      refine hhol.trans ?_; rw [mul_assoc]
      refine mul_le_mul_right ?_ _
      calc ∫⁻ q : Ω × ℝ≥0 × X, ‖Ds q.2.1 q.2.2‖ₑ *
              (∑' k : ℕ, ‖H q.2.1 q.1 k q.2.2‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂μAll
          ≤ ∫⁻ q : Ω × ℝ≥0 × X, ENNReal.ofReal K₂ *
              (∑' k : ℕ, ‖H q.2.1 q.1 k q.2.2‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂μAll := by
            refine lintegral_mono_ae ?_
            filter_upwards [hDs_bdd_ae] with q hq
            exact mul_le_mul_left hq _
        _ = ENNReal.ofReal K₂ * ∫⁻ q : Ω × ℝ≥0 × X,
              (∑' k : ℕ, ‖H q.2.1 q.1 k q.2.2‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂μAll :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal K₂ * ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : X,
              (∑' k : ℕ, ‖H s ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂μ ∂TauCeti.nnvolume ∂P := by
            congr 1
            rw [lintegral_prod _ (hS_m.pow_const (p / 2)).aemeasurable]
            refine lintegral_congr fun ω => ?_
            exact lintegral_prod _ (((hS_m.pow_const (p / 2)).comp
              ((measurable_const (a := ω)).prodMk measurable_id)).aemeasurable)
    have hpow := ENNReal.rpow_le_rpow hstep h2p_pos.le
    rwa [← ENNReal.rpow_mul, show p / 2 * (2 / p) = 1 by field_simp, ENNReal.rpow_one] at hpow
  have hWS_m : Measurable (fun q : Ω × ℝ≥0 × X =>
      ‖Ds q.2.1 q.2.2‖ₑ * ∑' k : ℕ, ‖H q.2.1 q.1 k q.2.2‖ₑ ^ (2 : ℝ)) := hW_m.mul hS_m
  refine hbdg.trans ?_
  calc ENNReal.ofReal (bdgConst 2) *
          ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ,
            ‖cylElemIntegrand u n K c s ω k‖ₑ ^ (2 : ℝ) ∂TauCeti.nnvolume ∂P
      ≤ ENNReal.ofReal (bdgConst 2) *
          ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ENNReal.ofReal K₁ *
            ∫⁻ y : X, ‖Ds s y‖ₑ * ∑' k : ℕ, ‖H s ω k y‖ₑ ^ (2 : ℝ) ∂μ ∂TauCeti.nnvolume ∂P := by
        refine mul_le_mul_right (lintegral_mono fun ω => ?_) _
        exact (lintegral_mono_set (Set.Ioc_subset_Ioc_right htT)).trans
          (lintegral_mono fun s => hpt_s ω s)
    _ = ENNReal.ofReal (bdgConst 2) * (ENNReal.ofReal K₁ *
          ∫⁻ q : Ω × ℝ≥0 × X, ‖Ds q.2.1 q.2.2‖ₑ *
            (∑' k : ℕ, ‖H q.2.1 q.1 k q.2.2‖ₑ ^ (2 : ℝ)) ∂μAll) := by
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1; congr 1
        rw [lintegral_prod _ hWS_m.aemeasurable]
        refine lintegral_congr fun ω => ?_
        exact (lintegral_prod _ ((hWS_m.comp
          ((measurable_const (a := ω)).prodMk measurable_id)).aemeasurable)).symm
    _ ≤ _ := mul_le_mul_right (mul_le_mul_right hhol' _) _

end PairingAndKernelBounds

/-! ### Section 2: `L^p(ℓ²)` smoothing and triple-integral helpers -/

section Ell2SmoothingHelpers

/-- If `f ∈ L^p(μ)` (`p ≥ 1`) and `Φ` is integrable and uniformly bounded on `(X, μ)`, then
`f * Φ` is integrable on `(X, μ)`. -/
theorem integrable_mul_of_lintegral_rpow_lt_top₁ {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {p M : ℝ} (hp1 : 1 ≤ p)
    {f Φ : X → ℝ} (hf : AEStronglyMeasurable f μ)
    (hf_fin : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ < ⊤) (hΦ_int : Integrable Φ μ)
    (hΦ_bdd : ∀ x, |Φ x| ≤ M) :
    Integrable (fun x => f x * Φ x) μ := by
  have hp0 : 0 < p := by linarith
  refine ⟨hf.mul hΦ_int.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hrew : (∫⁻ x : X, ‖f x * Φ x‖ₑ ∂μ) = ∫⁻ x : X, ‖Φ x‖ₑ * ‖f x‖ₑ ∂μ :=
    lintegral_congr fun x => by rw [eNorm_mul, mul_comm]
  rw [hrew]
  have hpow : (∫⁻ x : X, ‖Φ x‖ₑ * ‖f x‖ₑ ∂μ) ^ p < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mul_rpow_le₁ hp1 hΦ_int.aestronglyMeasurable.eNorm
      hf.eNorm le_rfl) ?_
    have h2 : ∫⁻ x : X, ‖Φ x‖ₑ * ‖f x‖ₑ ^ p ∂μ ≤
        ENNReal.ofReal M * ∫⁻ x : X, ‖f x‖ₑ ^ p ∂μ := by
      calc ∫⁻ x : X, ‖Φ x‖ₑ * ‖f x‖ₑ ^ p ∂μ
          ≤ ∫⁻ x : X, ENNReal.ofReal M * ‖f x‖ₑ ^ p ∂μ :=
            lintegral_mono fun x => mul_le_mul_left
              ((Real.eNorm_eq_ofReal_abs (Φ x)).trans_le (ENNReal.ofReal_le_ofReal (hΦ_bdd x))) _
        _ = ENNReal.ofReal M * ∫⁻ x : X, ‖f x‖ₑ ^ p ∂μ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    refine lt_of_le_of_lt (mul_le_mul_right h2 _) (ENNReal.mul_lt_top ?_ ?_)
    · exact ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hp1) hΦ_int.hasFiniteIntegral.ne
    · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_fin
  by_contra htop
  rw [not_lt_top_iff] at htop
  rw [htop, ENNReal.top_rpow_of_pos hp0] at hpow
  exact lt_irrefl ⊤ hpow

/-- Linearity of spatial heat-kernel convolution on `L^p(ℝ^d)` (`p ≥ 1`). -/
theorem heatKernel_conv_sub_eq {d : ℕ} {p ε : ℝ} (hp1 : 1 ≤ p) (hε : 0 < ε)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume)
    (hf_fin : ∫⁻ x, ‖f x‖ₑ ^ p ∂volume < ⊤) (hg_fin : ∫⁻ x, ‖g x‖ₑ ^ p ∂volume < ⊤)
    (x : EuclideanSpace ℝ (Fin d)) :
    (TauCeti.heatKernel ε ⋆ f) x - (TauCeti.heatKernel ε ⋆ g) x =
      (TauCeti.heatKernel ε ⋆ (f - g)) x := by
  let E := EuclideanSpace ℝ (Fin d)
  set M : ℝ := (4 * Real.pi * ε) ^ (-(d : ℝ) / 2)
  have hΦ_int : Integrable (fun y : E => TauCeti.heatKernel ε (x - y)) volume :=
    (TauCeti.integrable_heatKernel (E := E) hε).comp_sub_left x
  have hΦ_bdd : ∀ y : E, |TauCeti.heatKernel ε (x - y)| ≤ M := fun y => by
    rw [abs_of_pos (TauCeti.heatKernel_pos hε _)]
    simpa [M, finrank_euclideanSpace_fin] using TauCeti.heatKernel_le hε (x - y)
  have hif : Integrable (fun y : E => TauCeti.heatKernel ε (x - y) * f y) volume := by
    simpa [mul_comm] using integrable_mul_of_lintegral_rpow_lt_top₁ hp1 hf hf_fin hΦ_int hΦ_bdd
  have hig : Integrable (fun y : E => TauCeti.heatKernel ε (x - y) * g y) volume := by
    simpa [mul_comm] using integrable_mul_of_lintegral_rpow_lt_top₁ hp1 hg hg_fin hΦ_int hΦ_bdd
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, Pi.sub_apply]
  have hsub (h : E → ℝ) : (∫ y : E, TauCeti.heatKernel ε y * h (x - y)) =
      ∫ y : E, TauCeti.heatKernel ε (x - y) * h y := by
    simpa [sub_sub_cancel] using
      integral_sub_left_eq_self (fun y : E => TauCeti.heatKernel ε (x - y) * h y) volume x
  rw [hsub f, hsub g, hsub (fun y => f y - g y), ← integral_sub hif hig]
  exact integral_congr_ae (.of_forall fun y => (mul_sub _ _ _).symm)

/-- Pointwise `ℓ²`-power triangle inequality for families in any `SeminormedAddCommGroup`:
`(∑' k, ‖a k + b k‖ₑ ^ 2) ^ (p / 2) ≤ 2 ^ (3 * p / 2) * ((∑' k, ‖a k‖ₑ ^ 2) ^ (p / 2) +
(∑' k, ‖b k‖ₑ ^ 2) ^ (p / 2))`. -/
theorem tsum_add_enorm_sq_rpow_le {ι E : Type*} [SeminormedAddCommGroup E]
    {p : ℝ} (hp : 0 ≤ p) (a b : ι → E) :
    (∑' k : ι, ‖a k + b k‖ₑ ^ (2 : ℝ)) ^ (p / 2) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (3 * p / 2)) *
        ((∑' k : ι, ‖a k‖ₑ ^ (2 : ℝ)) ^ (p / 2) + (∑' k : ι, ‖b k‖ₑ ^ (2 : ℝ)) ^ (p / 2)) := by
  have hp2 : 0 ≤ p / 2 := by linarith
  have hsum : (∑' k : ι, ‖a k + b k‖ₑ ^ (2 : ℝ)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (2 : ℝ)) *
        ((∑' k : ι, ‖a k‖ₑ ^ (2 : ℝ)) + ∑' k : ι, ‖b k‖ₑ ^ (2 : ℝ)) := by
    rw [← tsum_add, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun k => ?_
    exact (ENNReal.rpow_le_rpow (eNorm_add_le (a k) (b k)) zero_le_two).trans
      (add_two_rpow_le zero_le_two)
  calc (∑' k : ι, ‖a k + b k‖ₑ ^ (2 : ℝ)) ^ (p / 2)
      ≤ (ENNReal.ofReal ((2 : ℝ) ^ (2 : ℝ)) *
          ((∑' k : ι, ‖a k‖ₑ ^ (2 : ℝ)) + ∑' k : ι, ‖b k‖ₑ ^ (2 : ℝ))) ^ (p / 2) :=
        ENNReal.rpow_le_rpow hsum hp2
    _ = ENNReal.ofReal ((2 : ℝ) ^ (2 : ℝ)) ^ (p / 2) *
          ((∑' k : ι, ‖a k‖ₑ ^ (2 : ℝ)) + ∑' k : ι, ‖b k‖ₑ ^ (2 : ℝ)) ^ (p / 2) :=
        ENNReal.mul_rpow_of_nonneg _ _ hp2
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 : ℝ)) ^ (p / 2) *
          (ENNReal.ofReal ((2 : ℝ) ^ (p / 2)) *
            ((∑' k : ι, ‖a k‖ₑ ^ (2 : ℝ)) ^ (p / 2) + (∑' k : ι, ‖b k‖ₑ ^ (2 : ℝ)) ^ (p / 2))) :=
        mul_le_mul_right (add_two_rpow_le hp2) _
    _ = _ := by
        rw [← mul_assoc, ENNReal.ofReal_rpow_of_pos (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_mul zero_le_two,
          ← Real.rpow_add zero_lt_two, show (2 : ℝ) * (p / 2) + p / 2 = 3 * p / 2 by ring]

/-- Subtraction form of `tsum_add_enorm_sq_rpow_le`. -/
theorem tsum_sub_enorm_sq_rpow_le {ι E : Type*} [SeminormedAddCommGroup E]
    {p : ℝ} (hp : 0 ≤ p) (a b : ι → E) :
    (∑' k : ι, ‖a k - b k‖ₑ ^ (2 : ℝ)) ^ (p / 2) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (3 * p / 2)) *
        ((∑' k : ι, ‖a k‖ₑ ^ (2 : ℝ)) ^ (p / 2) + (∑' k : ι, ‖b k‖ₑ ^ (2 : ℝ)) ^ (p / 2)) := by
  simpa only [sub_eq_add_neg, eNorm_neg] using tsum_add_enorm_sq_rpow_le hp a (fun k => -b k)

/-- Additivity of triple `lintegral` over `(μ₁.prod μ₂).prod μ₃`. -/
theorem lintegral_triple_add_prod {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {μ₁ : Measure α} {μ₂ : Measure β} {μ₃ : Measure γ} [SFinite μ₂] [SFinite μ₃]
    {f g : α → β → γ → ℝ≥0∞}
    (hf : AEMeasurable (fun z : (α × β) × γ => f z.1.1 z.1.2 z.2) ((μ₁.prod μ₂).prod μ₃))
    (hg : AEMeasurable (fun z : (α × β) × γ => g z.1.1 z.1.2 z.2) ((μ₁.prod μ₂).prod μ₃)) :
    (∫⁻ ω, ∫⁻ r, ∫⁻ x, (f ω r x + g ω r x) ∂μ₃ ∂μ₂ ∂μ₁) =
      (∫⁻ ω, ∫⁻ r, ∫⁻ x, f ω r x ∂μ₃ ∂μ₂ ∂μ₁) +
        (∫⁻ ω, ∫⁻ r, ∫⁻ x, g ω r x ∂μ₃ ∂μ₂ ∂μ₁) := by
  let μ := (μ₁.prod μ₂).prod μ₃
  have hfg : AEMeasurable
      (fun z : (α × β) × γ => f z.1.1 z.1.2 z.2 + g z.1.1 z.1.2 z.2) μ :=
    hf.add hg
  have h1 : (∫⁻ ω, ∫⁻ r, ∫⁻ x, (f ω r x + g ω r x) ∂μ₃ ∂μ₂ ∂μ₁) =
      ∫⁻ z, (f z.1.1 z.1.2 z.2 + g z.1.1 z.1.2 z.2) ∂μ := by
    rw [lintegral_prod _ hfg, lintegral_prod _ hfg.lintegral_prod_right']
  have h2 : (∫⁻ ω, ∫⁻ r, ∫⁻ x, f ω r x ∂μ₃ ∂μ₂ ∂μ₁) =
      ∫⁻ z, f z.1.1 z.1.2 z.2 ∂μ := by
    rw [lintegral_prod _ hf, lintegral_prod _ hf.lintegral_prod_right']
  have h3 : (∫⁻ ω, ∫⁻ r, ∫⁻ x, g ω r x ∂μ₃ ∂μ₂ ∂μ₁) =
      ∫⁻ z, g z.1.1 z.1.2 z.2 ∂μ := by
    rw [lintegral_prod _ hg, lintegral_prod _ hg.lintegral_prod_right']
  rw [h1, h2, h3]
  exact lintegral_add_left' hf _

/-- Finite-sum additivity of triple `lintegral` over `(μ₁.prod μ₂).prod μ₃`. -/
theorem lintegral_triple_finset_sum_prod {α β γ ι : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {μ₁ : Measure α} {μ₂ : Measure β} {μ₃ : Measure γ} [SFinite μ₂] [SFinite μ₃]
    (s : Finset ι) {f : ι → α → β → γ → ℝ≥0∞}
    (hf : ∀ k ∈ s, AEMeasurable
      (fun z : (α × β) × γ => f k z.1.1 z.1.2 z.2) ((μ₁.prod μ₂).prod μ₃)) :
    (∫⁻ ω, ∫⁻ r, ∫⁻ x, (∑ k ∈ s, f k ω r x) ∂μ₃ ∂μ₂ ∂μ₁) =
      ∑ k ∈ s, ∫⁻ ω, ∫⁻ r, ∫⁻ x, f k ω r x ∂μ₃ ∂μ₂ ∂μ₁ := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty, lintegral_zero]
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    rw [lintegral_triple_add_prod (hf a (Finset.mem_cons_self a s))
        (Finset.aemeasurable_fun_sum s fun k hk => hf k (Finset.mem_cons_of_mem hk)),
      ih (fun k hk => hf k (Finset.mem_cons_of_mem hk))]

/-- Joint measurability, section measurability, and per-mode `L^p` finiteness of the stopped
Bessel potential `1_{(0, τ]} J_δ σ`. -/
theorem stopped_besselPotential_lp_props {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : @Measure Ω mΩ} {T : ℝ≥0} {p δ : ℝ} (hp : 2 ≤ p)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℝ≥0))) (hτT : ∀ ω, τ ω ≤ T)
    {σ : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG_joint : ∀ k, AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => besselPotentialOp δ (σ q.1 q.2.1 k) q.2.2)
      (TauCeti.nnvolume.prod (P.prod volume)))
    (hG_sec : ∀ r ω k, AEStronglyMeasurable (besselPotentialOp δ (σ r ω k)) volume)
    (hG_fin : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) (τ ω),
      ∫⁻ x, (∑' k : ℕ, ‖besselPotentialOp δ (σ r ω k) x‖ₑ ^ (2 : ℝ)) ^ (p / 2)
        ∂volume ∂TauCeti.nnvolume ∂P < ⊤)
    (k : ℕ) :
    let F : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ := fun r ω x =>
      (Set.Ioc (0 : ℝ≥0) (τ ω)).indicator (fun r => besselPotentialOp δ (σ r ω k) x) r
    AEStronglyMeasurable (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => F q.1 q.2.1 q.2.2)
        (TauCeti.nnvolume.prod (P.prod volume)) ∧
      (∀ r ω, AEStronglyMeasurable (F r ω) volume) ∧
      ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
        ∫⁻ x, ‖F r ω x‖ₑ ^ p ∂volume ∂TauCeti.nnvolume ∂P < ⊤ := by
  intro F
  have hp0 : 0 < p := by linarith
  have hp2_pos : 0 < p / 2 := by linarith
  have hτ_meas : Measurable τ := measurable_of_Iic fun c => by
    have hset : τ ⁻¹' Set.Iic c = {ω | (τ ω : WithTop ℝ≥0) ≤ (c : WithTop ℝ≥0)} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, WithTop.coe_le_coe]
    rw [hset]; exact ℱ.le c _ (hτ c)
  have hF_joint : AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => F q.1 q.2.1 q.2.2)
      (TauCeti.nnvolume.prod (P.prod volume)) := by
    have hset : MeasurableSet
        {q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) | q.1 ∈ Set.Ioc (0 : ℝ≥0) (τ q.2.1)} :=
      (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_le measurable_fst (hτ_meas.comp (measurable_fst.comp measurable_snd)))
    have heq : (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => F q.1 q.2.1 q.2.2) =
        {q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) | q.1 ∈ Set.Ioc (0 : ℝ≥0) (τ q.2.1)}.indicator
          (fun q => besselPotentialOp δ (σ q.1 q.2.1 k) q.2.2) := by
      ext q
      by_cases hq : q.1 ∈ Set.Ioc (0 : ℝ≥0) (τ q.2.1)
      · have hq' : q ∈
            {q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) | q.1 ∈ Set.Ioc (0 : ℝ≥0) (τ q.2.1)} := hq
        simp only [F, Set.indicator_of_mem hq, Set.indicator_of_mem hq']
      · have hq' : q ∉
            {q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) | q.1 ∈ Set.Ioc (0 : ℝ≥0) (τ q.2.1)} := hq
        simp only [F, Set.indicator_of_notMem hq, Set.indicator_of_notMem hq']
    rw [heq]; exact (hG_joint k).indicator hset
  have hF_sec (r : ℝ≥0) (ω : Ω) : AEStronglyMeasurable (F r ω) volume := by
    by_cases hr : r ∈ Set.Ioc (0 : ℝ≥0) (τ ω)
    · simpa only [F, Set.indicator_of_mem hr] using hG_sec r ω k
    · simpa only [F, Set.indicator_of_notMem hr] using aestronglyMeasurable_const
  refine ⟨hF_joint, hF_sec, lt_of_le_of_lt ?_ hG_fin⟩
  refine lintegral_mono fun ω => ?_
  have hsub : Set.Ioc (0 : ℝ≥0) (τ ω) ⊆ Set.Ioc (0 : ℝ≥0) T := Set.Ioc_subset_Ioc_right (hτT ω)
  have hr_eq : (∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x, ‖F r ω x‖ₑ ^ p ∂volume ∂TauCeti.nnvolume) =
      ∫⁻ r in Set.Ioc (0 : ℝ≥0) (τ ω),
        ∫⁻ x, ‖besselPotentialOp δ (σ r ω k) x‖ₑ ^ p ∂volume ∂TauCeti.nnvolume := by
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun r => ?_
    by_cases hrτ : r ∈ Set.Ioc (0 : ℝ≥0) (τ ω)
    · simp only [Set.indicator_of_mem hrτ, Set.indicator_of_mem (hsub hrτ), F]
    · by_cases hrT : r ∈ Set.Ioc (0 : ℝ≥0) T
      · simp only [Set.indicator_of_mem hrT, Set.indicator_of_notMem hrτ, F, eNorm_zero,
          ENNReal.zero_rpow_of_pos hp0, lintegral_zero]
      · simp only [Set.indicator_of_notMem hrT, Set.indicator_of_notMem hrτ]
  rw [hr_eq]
  refine lintegral_mono fun r => lintegral_mono fun x => ?_
  have hk_le : ‖besselPotentialOp δ (σ r ω k) x‖ₑ ^ (2 : ℝ) ≤
      ∑' j : ℕ, ‖besselPotentialOp δ (σ r ω j) x‖ₑ ^ (2 : ℝ) :=
    le_tsum (f := fun j : ℕ => ‖besselPotentialOp δ (σ r ω j) x‖ₑ ^ (2 : ℝ)) k
  have hrp := ENNReal.rpow_le_rpow hk_le hp2_pos.le
  rwa [← ENNReal.rpow_mul, show (2 : ℝ) * (p / 2) = p by ring] at hrp

/-- Mode-tail `L^p(ℓ²)` convergence to `0` by dominated convergence. -/
theorem tendsto_mode_tail_ell2_lintegral {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℝ≥0} {p : ℝ} (hp : 2 ≤ p)
    {F : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_joint : ∀ k, AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => F q.1 q.2.1 k q.2.2)
      (TauCeti.nnvolume.prod (P.prod volume)))
    (hF_fin : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
      ∫⁻ x, (∑' k : ℕ, ‖F r ω k x‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂TauCeti.nnvolume ∂P < ⊤) :
    Tendsto (fun K : ℕ => ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
      ∫⁻ x, (∑' k : ℕ, ‖F r ω (k + K) x‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂TauCeti.nnvolume ∂P)
      atTop (𝓝 0) := by
  have hp2_pos : 0 < p / 2 := by linarith
  let μT : Measure ℝ≥0 := TauCeti.nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)
  let μ := (P.prod μT).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))
  have hqm := quasiMeasurePreserving_swap_assoc (d := d) (P := P) (μ := μT) Measure.restrict_le_self
  have hFk_am (k : ℕ) : AEMeasurable
      (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) => ‖F z.1.2 z.1.1 k z.2‖ₑ ^ (2 : ℝ)) μ :=
    ((hF_joint k).comp_quasiMeasurePreserving hqm).eNorm.pow_const 2
  have htail_am (K : ℕ) : AEMeasurable
      (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) =>
        (∑' k : ℕ, ‖F z.1.2 z.1.1 (k + K) z.2‖ₑ ^ (2 : ℝ)) ^ (p / 2)) μ :=
    (AEMeasurable.tsum fun k => hFk_am (k + K)).pow_const (p / 2)
  have hB_am : AEMeasurable
      (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) =>
        (∑' k : ℕ, ‖F z.1.2 z.1.1 k z.2‖ₑ ^ (2 : ℝ)) ^ (p / 2)) μ := by
    simpa only [add_zero] using htail_am 0
  have hB_fin : ∫⁻ z, (∑' k : ℕ, ‖F z.1.2 z.1.1 k z.2‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂μ ≠ ⊤ := by
    rw [lintegral_prod _ hB_am, lintegral_prod _ hB_am.lintegral_prod_right']
    exact hF_fin.ne
  have hB_lt := ae_lt_top' hB_am hB_fin
  have htail_bd (K : ℕ) :
      (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) =>
        (∑' k : ℕ, ‖F z.1.2 z.1.1 (k + K) z.2‖ₑ ^ (2 : ℝ)) ^ (p / 2)) ≤ᵐ[μ]
      (fun z => (∑' k : ℕ, ‖F z.1.2 z.1.1 k z.2‖ₑ ^ (2 : ℝ)) ^ (p / 2)) := .of_forall fun z =>
    ENNReal.rpow_le_rpow
      (tsum_comp_le_tsum_of_injective (add_left_injective K)
        (fun k => ‖F z.1.2 z.1.1 k z.2‖ₑ ^ (2 : ℝ))) hp2_pos.le
  have htail_lim : ∀ᵐ z ∂μ,
      Tendsto (fun K : ℕ => (∑' k : ℕ, ‖F z.1.2 z.1.1 (k + K) z.2‖ₑ ^ (2 : ℝ)) ^ (p / 2))
        atTop (𝓝 0) := by
    filter_upwards [hB_lt] with z hz
    set f : ℕ → ℝ≥0∞ := fun k => ‖F z.1.2 z.1.1 k z.2‖ₑ ^ (2 : ℝ)
    have hsum_ne : (∑' k : ℕ, f k) ≠ ⊤ := ((ENNReal.rpow_lt_top_iff_of_pos hp2_pos).mp hz).ne
    have htend_sum : Tendsto (fun K : ℕ => ∑' k : ℕ, f (k + K)) atTop (𝓝 0) := by
      have hrange : Tendsto (Finset.range : ℕ → Finset ℕ) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun s =>
          ⟨s.sup id + 1, fun n hn x hx =>
            Finset.mem_range.mpr
              (lt_of_le_of_lt (Finset.le_sup (f := id) hx) (Nat.lt_of_succ_le hn))⟩
      have hcompl := (ENNReal.tendsto_tsum_compl_atTop_zero hsum_ne).comp hrange
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcompl
        (fun _ => bot_le) fun K => ?_
      have hinj : Function.Injective
          (fun k : ℕ => (⟨k + K, by simp⟩ : {x : ℕ // x ∉ range K})) :=
        fun _ _ h => Nat.add_right_cancel (congrArg Subtype.val h)
      exact tsum_comp_le_tsum_of_injective hinj (fun b : {x : ℕ // x ∉ range K} => f b)
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos hp2_pos] using
      (ENNReal.continuous_rpow_const (y := p / 2)).continuousAt.tendsto.comp htend_sum
  refine (tendsto_lintegral_of_dominated_convergence_ae htail_am htail_bd hB_fin htail_lim).congr
    fun K => ?_
  rw [lintegral_prod _ (htail_am K), lintegral_prod _ (htail_am K).lintegral_prod_right']

/-- Spatial heat-kernel smoothing approximation in `L^p(Ω × (0, T] × ℝ^d; ℓ²)`. -/
theorem exists_heatKernel_conv_ell2_sub_lt {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℝ≥0} {p : ℝ} (hp : 2 ≤ p)
    {F : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_prop : ∀ k,
      AEStronglyMeasurable (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => F q.1 q.2.1 k q.2.2)
        (TauCeti.nnvolume.prod (P.prod volume)) ∧
      (∀ r ω, AEStronglyMeasurable (F r ω k) volume) ∧
      ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x, ‖F r ω k x‖ₑ ^ p ∂volume ∂TauCeti.nnvolume ∂P < ⊤)
    (hF_fin : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
      ∫⁻ x, (∑' k : ℕ, ‖F r ω k x‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂TauCeti.nnvolume ∂P < ⊤)
    {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ η ∧
      ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
        (∑' k : ℕ, ‖(TauCeti.heatKernel ε₀ ⋆ F r ω k) y - F r ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2)
          ∂volume ∂TauCeti.nnvolume ∂P < ENNReal.ofReal η := by
  let E := EuclideanSpace ℝ (Fin d)
  let μT : Measure ℝ≥0 := TauCeti.nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)
  let μ := (P.prod μT).prod (volume : Measure E)
  have hqm := quasiMeasurePreserving_swap_assoc (d := d) (P := P) (μ := μT) Measure.restrict_le_self
  have hp1 : 1 ≤ p := by linarith
  have hp2_pos : 0 < p / 2 := by linarith
  have htail_lim := tendsto_mode_tail_ell2_lintegral hp (fun k => (hF_prop k).1) hF_fin
  set η_t : ℝ := η / (8 * (2 : ℝ) ^ (2 * p))
  have hηt_pos : 0 < η_t := by positivity
  obtain ⟨K₀, hK₀⟩ :=
    (htail_lim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hηt_pos))).exists
  have htail_bd (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
      (∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
        (∑' k : ℕ, ‖(TauCeti.heatKernel ε₀ ⋆ F r ω (k + K₀)) y - F r ω (k + K₀) y‖ₑ ^ (2 : ℝ)) ^
          (p / 2) ∂volume ∂TauCeti.nnvolume ∂P) < ENNReal.ofReal (η / (2 * (2 : ℝ) ^ (p / 2))) := by
    have hK_am (k : ℕ) := aestronglyMeasurable_heatKernel_conv_joint (P := P) (T := T) ε₀
      (F := fun r ω x => F r ω (k + K₀) x) (hF_prop (k + K₀)).1
    have hm_conv : AEMeasurable (fun q : (Ω × ℝ≥0) × E =>
        (∑' k : ℕ, ‖(TauCeti.heatKernel ε₀ ⋆ F q.1.2 q.1.1 (k + K₀)) q.2‖ₑ ^ (2 : ℝ)) ^
          (p / 2)) μ :=
      (AEMeasurable.tsum fun k => (hK_am k).eNorm.pow_const (2 : ℝ)).pow_const (p / 2)
    have hm_F : AEMeasurable (fun q : (Ω × ℝ≥0) × E =>
        (∑' k : ℕ, ‖F q.1.2 q.1.1 (k + K₀) q.2‖ₑ ^ (2 : ℝ)) ^ (p / 2)) μ :=
      (AEMeasurable.tsum fun k =>
        ((hF_prop (k + K₀)).1.comp_quasiMeasurePreserving hqm).eNorm.pow_const (2 : ℝ)).pow_const _
    calc ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
            (∑' k : ℕ, ‖(TauCeti.heatKernel ε₀ ⋆ F r ω (k + K₀)) y - F r ω (k + K₀) y‖ₑ ^
              (2 : ℝ)) ^ (p / 2) ∂volume ∂TauCeti.nnvolume ∂P
        ≤ ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
            ENNReal.ofReal ((2 : ℝ) ^ (3 * p / 2)) *
              ((∑' k : ℕ, ‖(TauCeti.heatKernel ε₀ ⋆ F r ω (k + K₀)) y‖ₑ ^ (2 : ℝ)) ^ (p / 2) +
                (∑' k : ℕ, ‖F r ω (k + K₀) y‖ₑ ^ (2 : ℝ)) ^ (p / 2))
              ∂volume ∂TauCeti.nnvolume ∂P :=
          lintegral_mono fun ω => lintegral_mono fun r => lintegral_mono fun y =>
            tsum_sub_enorm_sq_rpow_le (by linarith) _ _
      _ = ENNReal.ofReal ((2 : ℝ) ^ (3 * p / 2)) *
            ((∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
              (∑' k : ℕ, ‖(TauCeti.heatKernel ε₀ ⋆ F r ω (k + K₀)) y‖ₑ ^ (2 : ℝ)) ^ (p / 2)
                ∂volume ∂TauCeti.nnvolume ∂P) +
            (∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
              (∑' k : ℕ, ‖F r ω (k + K₀) y‖ₑ ^ (2 : ℝ)) ^ (p / 2)
                ∂volume ∂TauCeti.nnvolume ∂P)) := by
          simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          rw [lintegral_triple_add_prod hm_conv hm_F]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (3 * p / 2)) *
            (2 * ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
              (∑' k : ℕ, ‖F r ω (k + K₀) y‖ₑ ^ (2 : ℝ)) ^ (p / 2)
                ∂volume ∂TauCeti.nnvolume ∂P) := by
          refine mul_le_mul_right ?_ _
          rw [two_mul]
          refine add_le_add (lintegral_mono fun ω => lintegral_mono fun r => ?_) le_rfl
          exact lintegral_heatKernel_conv_ell2_rpow_le hε₀ hp (fun k => (hF_prop (k + K₀)).2.1 r ω)
      _ < ENNReal.ofReal ((2 : ℝ) ^ (3 * p / 2)) * (2 * ENNReal.ofReal η_t) := by
          refine ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr (by positivity)).ne'
            ENNReal.ofReal_ne_top ?_
          exact ENNReal.mul_lt_mul_right (by norm_num) (by norm_num) hK₀
      _ ≤ ENNReal.ofReal (η / (2 * (2 : ℝ) ^ (p / 2))) := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp only [η_t]
          have h2 : (2 : ℝ) ^ (3 * p / 2) * (2 : ℝ) ^ (p / 2) = (2 : ℝ) ^ (2 * p) := by
            rw [← Real.rpow_add zero_lt_two]; congr 1; ring
          rw [le_div_iff₀ (by positivity)]
          calc (2 : ℝ) ^ (3 * p / 2) * (2 * (η / (8 * (2 : ℝ) ^ (2 * p)))) *
                  (2 * (2 : ℝ) ^ (p / 2))
              = 4 * η * ((2 : ℝ) ^ (3 * p / 2) * (2 : ℝ) ^ (p / 2)) / (8 * (2 : ℝ) ^ (2 * p)) := by
                ring
            _ = η / 2 := by rw [h2]; field_simp; ring
            _ ≤ η := by linarith
  by_cases hK0 : K₀ = 0
  · subst hK0
    refine ⟨η, hη, le_rfl, ?_⟩
    have hlt := htail_bd η hη
    simp only [add_zero] at hlt
    refine hlt.trans_le (ENNReal.ofReal_le_ofReal ?_)
    have hge1 : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ (p / 2) := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (p / 2) := Real.one_le_rpow one_le_two hp2_pos.le
      linarith
    exact div_le_self hη.le hge1
  have hK_pos : (0 : ℝ) < (K₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK0)
  set δ_m : ℝ := η / (2 * (2 : ℝ) ^ (p / 2) * (K₀ : ℝ) ^ (p / 2) * (K₀ : ℝ))
  have hδm_pos : 0 < δ_m := by positivity
  have hev_k : ∀ᶠ n : ℕ in atTop,
      (∀ k ∈ range K₀, ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
        ‖(TauCeti.heatKernel (1 / ((n : ℝ) + 1)) ⋆ F r ω k) y - F r ω k y‖ₑ ^ p
          ∂volume ∂TauCeti.nnvolume ∂P < ENNReal.ofReal δ_m) ∧
      1 / ((n : ℝ) + 1) ≤ η := by
    refine Filter.Eventually.and ?_ ?_
    · rw [Finset.eventually_all]
      intro k _
      exact (tendsto_lintegral_heatKernel_conv_sub_prod hp1 (hF_prop k).1 (hF_prop k).2.1
        (hF_prop k).2.2).eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδm_pos))
    · exact tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds hη)
  obtain ⟨n₀, hn₀_k, hn₀_le⟩ := hev_k.exists
  set ε₀ : ℝ := 1 / ((n₀ : ℝ) + 1)
  have hε₀ : 0 < ε₀ := by positivity
  refine ⟨ε₀, hε₀, hn₀_le, ?_⟩
  have hpt_all (ω : Ω) (r : ℝ≥0) (y : E) :
      (∑' k : ℕ, ‖(TauCeti.heatKernel ε₀ ⋆ F r ω k) y - F r ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (p / 2)) *
          (ENNReal.ofReal ((K₀ : ℝ) ^ (p / 2)) *
            (∑ k ∈ range K₀, ‖(TauCeti.heatKernel ε₀ ⋆ F r ω k) y - F r ω k y‖ₑ ^ p) +
            (∑' k : ℕ, ‖(TauCeti.heatKernel ε₀ ⋆ F r ω (k + K₀)) y - F r ω (k + K₀) y‖ₑ ^
              (2 : ℝ)) ^ (p / 2)) := by
    rw [← (CompleteLattice.summable
      (f := fun k => ‖(TauCeti.heatKernel ε₀ ⋆ F r ω (k + K₀)) y - F r ω (k + K₀) y‖ₑ ^
        (2 : ℝ))).sum_add_tsum_nat_add'
      (f := fun k => ‖(TauCeti.heatKernel ε₀ ⋆ F r ω k) y - F r ω k y‖ₑ ^ (2 : ℝ))]
    refine (add_two_rpow_le hp2_pos.le).trans (mul_le_mul_right (add_le_add ?_ le_rfl) _)
    have hfin := finset_sum_rpow_le_card_rpow hp2_pos (range K₀)
      (fun k => ‖(TauCeti.heatKernel ε₀ ⋆ F r ω k) y - F r ω k y‖ₑ ^ (2 : ℝ))
    rw [Finset.card_range] at hfin
    refine hfin.trans (mul_le_mul_right (Finset.sum_le_sum fun k _ => ?_) _)
    rw [← ENNReal.rpow_mul, show (2 : ℝ) * (p / 2) = p by ring]
  have hdiff_am (k : ℕ) : AEStronglyMeasurable (fun q : (Ω × ℝ≥0) × E =>
      (TauCeti.heatKernel ε₀ ⋆ F q.1.2 q.1.1 k) q.2 - F q.1.2 q.1.1 k q.2) μ :=
    (aestronglyMeasurable_heatKernel_conv_joint (P := P) (T := T) ε₀
      (F := fun r ω x => F r ω k x) (hF_prop k).1).sub
      ((hF_prop k).1.comp_quasiMeasurePreserving hqm)
  have hm_pref : AEMeasurable (fun q : (Ω × ℝ≥0) × E =>
      ENNReal.ofReal ((K₀ : ℝ) ^ (p / 2)) *
        ∑ k ∈ range K₀,
          ‖(TauCeti.heatKernel ε₀ ⋆ F q.1.2 q.1.1 k) q.2 - F q.1.2 q.1.1 k q.2‖ₑ ^ p) μ :=
    (Finset.aemeasurable_fun_sum (range K₀) fun k _ => (hdiff_am k).eNorm.pow_const p).const_mul _
  have hm_tail : AEMeasurable (fun q : (Ω × ℝ≥0) × E =>
      (∑' k : ℕ, ‖(TauCeti.heatKernel ε₀ ⋆ F q.1.2 q.1.1 (k + K₀)) q.2 -
        F q.1.2 q.1.1 (k + K₀) q.2‖ₑ ^ (2 : ℝ)) ^ (p / 2)) μ :=
    (AEMeasurable.tsum fun k => ((hdiff_am (k + K₀)).eNorm).pow_const (2 : ℝ)).pow_const _
  have hpref_lt : ENNReal.ofReal ((K₀ : ℝ) ^ (p / 2)) *
      (∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
        (∑ k ∈ range K₀, ‖(TauCeti.heatKernel ε₀ ⋆ F r ω k) y - F r ω k y‖ₑ ^ p)
          ∂volume ∂TauCeti.nnvolume ∂P) <
      ENNReal.ofReal (η / (2 * (2 : ℝ) ^ (p / 2))) := by
    rw [lintegral_triple_finset_sum_prod (range K₀) fun k _ => (hdiff_am k).eNorm.pow_const p]
    calc ENNReal.ofReal ((K₀ : ℝ) ^ (p / 2)) *
            ∑ k ∈ range K₀, ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
              ‖(TauCeti.heatKernel ε₀ ⋆ F r ω k) y - F r ω k y‖ₑ ^ p ∂volume ∂TauCeti.nnvolume ∂P
        < ENNReal.ofReal ((K₀ : ℝ) ^ (p / 2)) * ∑ _k ∈ range K₀, ENNReal.ofReal δ_m := by
          refine ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr (by positivity)).ne'
            ENNReal.ofReal_ne_top ?_
          have h0mem : 0 ∈ range K₀ := Finset.mem_range.mpr (Nat.pos_of_ne_zero hK0)
          rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h0mem]
          refine (add_le_add le_rfl (Finset.sum_le_sum fun k hk =>
            (hn₀_k k (Finset.mem_of_mem_erase hk)).le)).trans_lt ?_
          exact ENNReal.add_lt_add_right
            (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top) (hn₀_k 0 h0mem)
      _ = ENNReal.ofReal (η / (2 * (2 : ℝ) ^ (p / 2))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp only [δ_m]; field_simp
  calc ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
          (∑' k : ℕ, ‖(TauCeti.heatKernel ε₀ ⋆ F r ω k) y - F r ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2)
            ∂volume ∂TauCeti.nnvolume ∂P
      ≤ ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
          ENNReal.ofReal ((2 : ℝ) ^ (p / 2)) *
            (ENNReal.ofReal ((K₀ : ℝ) ^ (p / 2)) *
              (∑ k ∈ range K₀, ‖(TauCeti.heatKernel ε₀ ⋆ F r ω k) y - F r ω k y‖ₑ ^ p) +
              (∑' k : ℕ, ‖(TauCeti.heatKernel ε₀ ⋆ F r ω (k + K₀)) y - F r ω (k + K₀) y‖ₑ ^
                (2 : ℝ)) ^ (p / 2)) ∂volume ∂TauCeti.nnvolume ∂P :=
        lintegral_mono fun ω => lintegral_mono fun r => lintegral_mono fun y => hpt_all ω r y
    _ = ENNReal.ofReal ((2 : ℝ) ^ (p / 2)) *
          (ENNReal.ofReal ((K₀ : ℝ) ^ (p / 2)) *
            (∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
              (∑ k ∈ range K₀, ‖(TauCeti.heatKernel ε₀ ⋆ F r ω k) y - F r ω k y‖ₑ ^ p)
                ∂volume ∂TauCeti.nnvolume ∂P) +
            ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
              (∑' k : ℕ, ‖(TauCeti.heatKernel ε₀ ⋆ F r ω (k + K₀)) y - F r ω (k + K₀) y‖ₑ ^
                (2 : ℝ)) ^ (p / 2) ∂volume ∂TauCeti.nnvolume ∂P) := by
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rw [lintegral_triple_add_prod hm_pref hm_tail]
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ < ENNReal.ofReal ((2 : ℝ) ^ (p / 2)) *
          (ENNReal.ofReal (η / (2 * (2 : ℝ) ^ (p / 2))) +
            ENNReal.ofReal (η / (2 * (2 : ℝ) ^ (p / 2)))) :=
        ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr (by positivity)).ne'
          ENNReal.ofReal_ne_top (ENNReal.add_lt_add hpref_lt (htail_bd ε₀ hε₀))
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp; ring

end Ell2SmoothingHelpers

end PaperLib.Probability
