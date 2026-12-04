module

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.MvPolynomial.Jacobian

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

/-!
# Multivariate Analytic Local Zeta Integrals and Normal-Crossings Change of Variables

This module establishes the analytic local zeta convergence and divergence machinery linking
algebraic normal-crossings resolutions to local integrability thresholds over `ℝ`, `ℂ`, and any
`RCLike` scalar field equipped with Borel additive Haar measure:
1. **Euclidean ball power integrability and finite-product Tonelli**: on any nontrivial
   finite-dimensional real normed space `E` with Borel additive Haar measure `μ`,
   `∫⁻ x in Metric.ball 0 r, (‖x‖₊ : ℝ≥0∞) ^ α ∂μ < ⊤ ↔ -(Module.finrank ℝ E : ℝ) < α`, with `ℝ`
   (`-1 < α`) and `ℂ` (`-2 < α`) specializations and finite-product Tonelli on `Fin d → E`.
2. **Nullity of nonzero polynomial hypersurfaces and real Jacobian determinants**: over any `RCLike`
   field `𝕜`, `{x : Fin d → 𝕜 | eval x f = 0}` is Lebesgue null for `f ≠ 0`, bridging finiteness of
   `∫⁻ x in U, (‖eval x f‖₊ : ℝ≥0∞) ^ β` with `IntegrableOn (x ↦ ‖eval x f‖ ^ β) U volume`, together
   with `|(fderiv ℝ Φ u).det| = ‖(jacobiMatrixAt P u).det‖ ^ Module.finrank ℝ 𝕜`.
3. **Local normal-crossings convergence and smooth-zero divergence**: local convergence (`c < 1`
   when `eval p (pderiv s₀ g) ≠ 0`, `p s₀ ≠ 0 ∨ γ s₀ = 0`, and `-1 < γ s` whenever `p s = 0`) and
   smooth-zero divergence (`1 ≤ c` when `p s₀ ≠ 0 ∨ γ s₀ = 0`), plus non-vanishing convergence and
   divergence, via `C¹` inverse function rectification and Haar Jacobian change of variables.
4. **Non-vacuity and sharpness witnesses**: concrete convergence, divergence, and sharpness
   witnesses over `ℝ` and `ℂ`, including sharpness of `p s₀ ≠ 0 ∨ γ s₀ = 0` at `g = X 0`, `p = 0`.

## Main declarations

* `AlgebraicGeometry.lintegral_ball_zero_nnnorm_rpow_lt_top_iff`,
  `AlgebraicGeometry.lintegral_ball_zero_real_nnnorm_rpow_lt_top_iff`,
  `AlgebraicGeometry.lintegral_ball_zero_complex_nnnorm_rpow_lt_top_iff`,
  `AlgebraicGeometry.lintegral_pi_univ_prod`.
* `AlgebraicGeometry.volume_setOf_eval_eq_zero`, `AlgebraicGeometry.volume_compl_torus_eq_zero`,
  `AlgebraicGeometry.lintegral_eval_nnnorm_rpow_lt_top_iff_integrableOn`,
  `AlgebraicGeometry.abs_det_fderiv_real_eval_family`,
  `AlgebraicGeometry.abs_det_fderiv_real_eval_family_real`,
  `AlgebraicGeometry.abs_det_fderiv_real_eval_family_complex`.
* `AlgebraicGeometry.exists_isOpen_lintegral_nonvanishing_lt_top`,
  `AlgebraicGeometry.lintegral_nonvanishing_zero_eq_top`,
  `AlgebraicGeometry.exists_isOpen_lintegral_snc_lt_top`,
  `AlgebraicGeometry.exists_isOpen_lintegral_snc_real_lt_top`,
  `AlgebraicGeometry.exists_isOpen_lintegral_snc_complex_lt_top`,
  `AlgebraicGeometry.lintegral_snc_eq_top_of_one_le`,
  `AlgebraicGeometry.lintegral_snc_real_eq_top_of_one_le`,
  `AlgebraicGeometry.lintegral_snc_complex_eq_top_of_one_le`.
* `AlgebraicGeometry.exists_nontrivial_analyticZeta_witnesses`.
-/

public section

namespace AlgebraicGeometry

open MeasureTheory Metric Set
open scoped ENNReal NNReal

/-! ### Section 1: Euclidean Ball Power Integrability and Finite-Product Tonelli -/

section BallIntegrability

private lemma rpow_antitone_of_nonpos {a b β : ℝ} (ha : 0 < a) (hab : a ≤ b) (hβ : β ≤ 0) :
    b ^ β ≤ a ^ β := by
  rw [← neg_neg β, Real.rpow_neg (ha.le.trans hab), Real.rpow_neg ha.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos ha (-β)) (Real.rpow_le_rpow ha.le hab (neg_nonneg.mpr hβ))

private lemma ennnorm_rpow_bounds_of_Icc {E : Type*} [SeminormedAddCommGroup E]
    {a b : ℝ} {x : E} (ha : 0 < a) (hax : a ≤ ‖x‖) (hxb : ‖x‖ ≤ b) (β : ℝ) :
    ENNReal.ofReal (min (a ^ β) (b ^ β)) ≤ (‖x‖₊ : ℝ≥0∞) ^ β ∧
      (‖x‖₊ : ℝ≥0∞) ^ β ≤ ENNReal.ofReal (max (a ^ β) (b ^ β)) := by
  have hxpos : 0 < ‖x‖ := ha.trans_le hax
  have hcoe : (‖x‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖x‖ := by
    rw [ENNReal.ofReal, Real.toNNReal_of_nonneg (norm_nonneg x)]; rfl
  rw [hcoe, ENNReal.ofReal_rpow_of_pos hxpos]
  rcases le_or_gt 0 β with hβ | hβ
  · exact ⟨ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (Real.rpow_le_rpow ha.le hax hβ)),
      ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow hxpos.le hxb hβ).trans (le_max_right _ _))⟩
  · exact ⟨ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans
        (rpow_antitone_of_nonpos hxpos hxb hβ.le)),
      ENNReal.ofReal_le_ofReal ((rpow_antitone_of_nonpos ha hax hβ.le).trans (le_max_left _ _))⟩

private lemma ofReal_min_rpow_ne_zero {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (β : ℝ) :
    ENNReal.ofReal (min (a ^ β) (b ^ β)) ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (lt_min (Real.rpow_pos_of_pos ha β)
    (Real.rpow_pos_of_pos (ha.trans_le hab) β))).ne'

private lemma measurable_nnnorm_rpow {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (β : ℝ) : Measurable fun x : E ↦ (‖x‖₊ : ℝ≥0∞) ^ β :=
  (measurable_nnNorm.coe_nnreal_ennreal).pow_const β

private lemma dyadicAnnulus_measure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {r : ℝ} (hr : 0 < r) (k : ℕ) :
    μ (ball (0 : E) (r / 2 ^ k) \ ball (0 : E) (r / 2 ^ (k + 1))) =
      ENNReal.ofReal (r ^ Module.finrank ℝ E * (1 - (2⁻¹ : ℝ) ^ Module.finrank ℝ E)) *
        μ (ball (0 : E) 1) * (ENNReal.ofReal ((2 : ℝ) ^ (-(Module.finrank ℝ E : ℝ)))) ^ k := by
  set m := Module.finrank ℝ E
  have hrk : 0 < r / 2 ^ k := div_pos hr (by positivity)
  have hrk1 : 0 < r / 2 ^ (k + 1) := div_pos hr (by positivity)
  have hrad_le : r / 2 ^ (k + 1) ≤ r / 2 ^ k := div_le_div_of_nonneg_left hr.le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))
  rw [measure_sdiff (ball_subset_ball hrad_le) measurableSet_ball.nullMeasurableSet
      measure_ball_lt_top.ne, Measure.addHaar_ball_of_pos μ 0 hrk,
    Measure.addHaar_ball_of_pos μ 0 hrk1, ← ENNReal.sub_mul (fun _ _ ↦ measure_ball_lt_top.ne),
    ← ENNReal.ofReal_sub _ (pow_nonneg hrk1.le m)]
  have h2m : ((2 : ℝ) ^ (-(m : ℝ))) = (2⁻¹ : ℝ) ^ m := by
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_pow]
  have halg : (r / 2 ^ k) ^ m - (r / 2 ^ (k + 1)) ^ m =
      (r ^ m * (1 - (2⁻¹ : ℝ) ^ m)) * ((2⁻¹ : ℝ) ^ m) ^ k := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow, mul_pow, pow_succ, mul_inv,
      ← inv_pow, mul_pow, ← pow_mul, mul_comm k m, pow_mul]; ring
  have hnonneg : 0 ≤ r ^ m * (1 - (2⁻¹ : ℝ) ^ m) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_one₀ (by positivity) (by norm_num)))
  rw [halg, h2m, ← ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul hnonneg]; ac_rfl

/-- **Euclidean ball power integrability**: on any nontrivial finite-dimensional real normed space
`E` equipped with a Borel additive Haar measure `μ`, the radial power `(‖x‖₊ : ℝ≥0∞) ^ α` is
integrable on `Metric.ball (0 : E) r` (`r > 0`) if and only if `-(Module.finrank ℝ E : ℝ) < α`. -/
theorem lintegral_ball_zero_nnnorm_rpow_lt_top_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {r : ℝ} (hr : 0 < r) (α : ℝ) :
    ∫⁻ x in ball (0 : E) r, (‖x‖₊ : ℝ≥0∞) ^ α ∂μ < ⊤ ↔ -(Module.finrank ℝ E : ℝ) < α := by
  classical
  set m := Module.finrank ℝ E
  have hm_pos : 0 < m := Module.finrank_pos
  let A : ℕ → Set E := fun k ↦ ball (0 : E) (r / 2 ^ k) \ ball (0 : E) (r / 2 ^ (k + 1))
  have hA_meas : ∀ k, MeasurableSet (A k) := fun _ ↦ measurableSet_ball.diff measurableSet_ball
  have hA_disj : Pairwise fun j k ↦ Disjoint (A j) (A k) := by
    intro j k hjk
    wlog hlt : j < k generalizing j k
    · exact (this hjk.symm (lt_of_le_of_ne (not_lt.mp hlt) hjk.symm)).symm
    refine Set.disjoint_left.mpr fun x hxj hxk ↦ hxj.2 (mem_ball_zero_iff.mpr ?_)
    exact (mem_ball_zero_iff.mp hxk.1).trans_le (div_le_div_of_nonneg_left hr.le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)))
  have hA_union : (⋃ k, A k) = ball (0 : E) r \ {0} := by
    ext x; simp only [mem_iUnion, A, mem_sdiff, mem_ball_zero_iff, mem_singleton_iff, not_lt]
    refine ⟨fun ⟨k, hlt, hge⟩ ↦ ?_, fun ⟨hlt, hne⟩ ↦ ?_⟩
    · have hpos : 0 < r / 2 ^ (k + 1) := div_pos hr (by positivity)
      refine ⟨hlt.trans_le (div_le_self hr.le (one_le_pow₀ (by norm_num))), fun hx0 ↦ ?_⟩
      rw [hx0, norm_zero] at hge; linarith
    · obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one
        (div_pos (norm_pos_iff.mpr hne) hr) (by norm_num : (2⁻¹ : ℝ) < 1)
      rw [inv_pow, lt_div_iff₀ hr, mul_comm, ← div_eq_mul_inv] at hN
      have hex : ∃ n : ℕ, r / 2 ^ n ≤ ‖x‖ := ⟨N, hN.le⟩
      set n := Nat.find hex
      have hn_spec : r / 2 ^ n ≤ ‖x‖ := Nat.find_spec hex
      have hn_ne : n ≠ 0 := fun h0 ↦ hlt.not_ge (by simpa [h0] using hn_spec)
      exact ⟨n - 1, not_le.mp (Nat.find_min hex (Nat.sub_one_lt hn_ne)),
        by rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn_ne)]⟩
  have hnull_zero : μ ({0} : Set E) = 0 := by
    rw [← closedBall_zero, Measure.addHaar_closedBall_eq_addHaar_ball μ 0 0, ball_zero,
      measure_empty]
  have hae_diff : (ball (0 : E) r \ {0} : Set E) =ᵐ[μ] ball (0 : E) r :=
    sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right hnull_zero)
  rw [← setLIntegral_congr hae_diff, ← hA_union, lintegral_iUnion hA_meas hA_disj]
  set c_lo := min ((r / 2) ^ α) (r ^ α)
  set c_hi := max ((r / 2) ^ α) (r ^ α)
  set C_μ := ENNReal.ofReal (r ^ m * (1 - (2⁻¹ : ℝ) ^ m)) * μ (ball (0 : E) 1)
  set q := ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ) - α))
  have hCμ_ne : C_μ ≠ 0 := mul_ne_zero
    (ENNReal.ofReal_pos.mpr (mul_pos (pow_pos hr m)
      (sub_pos.mpr (pow_lt_one₀ (by positivity) (by norm_num) hm_pos.ne')))).ne'
    (measure_ball_pos μ 0 zero_lt_one).ne'
  have hCμ_lt : C_μ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  have hclo_pos : 0 < c_lo :=
    lt_min (Real.rpow_pos_of_pos (half_pos hr) α) (Real.rpow_pos_of_pos hr α)
  have hchi_pos : 0 < c_hi := hclo_pos.trans_le min_le_max
  have hpow_scale (s : ℝ) (hs : 0 ≤ s) (k : ℕ) :
      (s / 2 ^ k) ^ α = s ^ α * ((2 : ℝ) ^ (-α)) ^ k := by
    rw [div_eq_mul_inv, Real.mul_rpow hs (by positivity), Real.inv_rpow (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_neg zero_le_two,
      ← Real.rpow_natCast ((2 : ℝ) ^ (-α)), ← Real.rpow_mul zero_le_two]; congr 2; ring
  have hterm (k : ℕ) :
      (ENNReal.ofReal c_lo * C_μ) * q ^ k ≤ ∫⁻ x in A k, (‖x‖₊ : ℝ≥0∞) ^ α ∂μ ∧
        ∫⁻ x in A k, (‖x‖₊ : ℝ≥0∞) ^ α ∂μ ≤ (ENNReal.ofReal c_hi * C_μ) * q ^ k := by
    have ha_eq : (r / 2 ^ (k + 1)) ^ α = (r / 2) ^ α * ((2 : ℝ) ^ (-α)) ^ k := by
      rw [pow_succ', ← div_div]; exact hpow_scale (r / 2) (half_pos hr).le k
    have hb_eq : (r / 2 ^ k) ^ α = r ^ α * ((2 : ℝ) ^ (-α)) ^ k := hpow_scale r hr.le k
    have hmin_eq : min ((r / 2 ^ (k + 1)) ^ α) ((r / 2 ^ k) ^ α) =
        c_lo * ((2 : ℝ) ^ (-α)) ^ k := by
      rw [ha_eq, hb_eq, ← min_mul_of_nonneg _ _ (by positivity)]
    have hmax_eq : max ((r / 2 ^ (k + 1)) ^ α) ((r / 2 ^ k) ^ α) =
        c_hi * ((2 : ℝ) ^ (-α)) ^ k := by
      rw [ha_eq, hb_eq, ← max_mul_of_nonneg _ _ (by positivity)]
    have hq_split : ENNReal.ofReal (((2 : ℝ) ^ (-α)) ^ k) *
        (ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ)))) ^ k = q ^ k := by
      rw [ENNReal.ofReal_pow (by positivity), ← mul_pow, ← ENNReal.ofReal_mul (by positivity),
        ← Real.rpow_add two_pos]; congr 2; ring_nf
    refine ⟨?_, ?_⟩
    · calc (ENNReal.ofReal c_lo * C_μ) * q ^ k
          = ∫⁻ _ in A k, ENNReal.ofReal (c_lo * ((2 : ℝ) ^ (-α)) ^ k) ∂μ := by
            rw [setLIntegral_const, dyadicAnnulus_measure μ hr k,
              ENNReal.ofReal_mul hclo_pos.le, ← hq_split]; dsimp only [C_μ, m]; ac_rfl
        _ ≤ ∫⁻ x in A k, (‖x‖₊ : ℝ≥0∞) ^ α ∂μ := setLIntegral_mono' (hA_meas k) fun x hx ↦ by
            rw [← hmin_eq]
            exact (ennnorm_rpow_bounds_of_Icc (div_pos hr (by positivity))
              (not_lt.mp (mem_ball_zero_iff.not.mp hx.2)) (mem_ball_zero_iff.mp hx.1).le α).1
    · calc ∫⁻ x in A k, (‖x‖₊ : ℝ≥0∞) ^ α ∂μ
          ≤ ∫⁻ _ in A k, ENNReal.ofReal (c_hi * ((2 : ℝ) ^ (-α)) ^ k) ∂μ :=
            setLIntegral_mono' (hA_meas k) fun x hx ↦ by
              rw [← hmax_eq]
              exact (ennnorm_rpow_bounds_of_Icc (div_pos hr (by positivity))
                (not_lt.mp (mem_ball_zero_iff.not.mp hx.2)) (mem_ball_zero_iff.mp hx.1).le α).2
        _ = (ENNReal.ofReal c_hi * C_μ) * q ^ k := by
            rw [setLIntegral_const, dyadicAnnulus_measure μ hr k,
              ENNReal.ofReal_mul hchi_pos.le, ← hq_split]; dsimp only [C_μ, m]; ac_rfl
  have htsum_lo : (ENNReal.ofReal c_lo * C_μ) * ∑' k : ℕ, q ^ k ≤
      ∑' k : ℕ, ∫⁻ x in A k, (‖x‖₊ : ℝ≥0∞) ^ α ∂μ := by
    rw [← ENNReal.tsum_mul_left]; exact tsum_le_tsum fun k ↦ (hterm k).1
  have htsum_hi : ∑' k : ℕ, ∫⁻ x in A k, (‖x‖₊ : ℝ≥0∞) ^ α ∂μ ≤
      (ENNReal.ofReal c_hi * C_μ) * ∑' k : ℕ, q ^ k := by
    rw [← ENNReal.tsum_mul_left]; exact tsum_le_tsum fun k ↦ (hterm k).2
  have hq_iff : q < 1 ↔ -(m : ℝ) < α := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one,
      Real.rpow_lt_one_iff_of_pos two_pos]
    exact ⟨by rintro (⟨-, h⟩ | ⟨h, -⟩) <;> linarith, fun h ↦ Or.inl ⟨by norm_num, by linarith⟩⟩
  refine ⟨fun hfin ↦ hq_iff.mp (tsum_geometric_lt_top.mp ?_), fun hα ↦ lt_of_le_of_lt htsum_hi
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hCμ_lt)
      (tsum_geometric_lt_top.mpr (hq_iff.mpr hα)))⟩
  by_contra htop; rw [not_lt, top_le_iff] at htop
  have hmul_lt := lt_of_le_of_lt htsum_lo hfin
  rw [htop, ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_pos.mpr hclo_pos).ne' hCμ_ne)] at hmul_lt
  exact lt_irrefl ⊤ hmul_lt

/-- One-dimensional real specialization of `lintegral_ball_zero_nnnorm_rpow_lt_top_iff`. -/
theorem lintegral_ball_zero_real_nnnorm_rpow_lt_top_iff {r : ℝ} (hr : 0 < r) (α : ℝ) :
    ∫⁻ x in ball (0 : ℝ) r, (‖x‖₊ : ℝ≥0∞) ^ α ∂volume < ⊤ ↔ -1 < α := by
  simpa using lintegral_ball_zero_nnnorm_rpow_lt_top_iff (E := ℝ) volume hr α

/-- Complex-plane specialization of `lintegral_ball_zero_nnnorm_rpow_lt_top_iff`. -/
theorem lintegral_ball_zero_complex_nnnorm_rpow_lt_top_iff {r : ℝ} (hr : 0 < r) (α : ℝ) :
    ∫⁻ z in ball (0 : ℂ) r, (‖z‖₊ : ℝ≥0∞) ^ α ∂volume < ⊤ ↔ -2 < α := by
  simpa [Complex.finrank_real_complex] using
    lintegral_ball_zero_nnnorm_rpow_lt_top_iff (E := ℂ) volume hr α

private lemma lintegral_pi_prod_univ {d : ℕ} {E : Type*} [MeasurableSpace E]
    (μ : Fin d → Measure E) [∀ i, SigmaFinite (μ i)]
    {g : Fin d → E → ℝ≥0∞} (hg : ∀ i, Measurable (g i)) :
    ∫⁻ u : Fin d → E, (∏ i : Fin d, g i (u i)) ∂Measure.pi μ =
      ∏ i : Fin d, ∫⁻ x, g i x ∂μ i := by
  induction d with
  | zero => simp
  | succ d ih =>
    have he := (measurePreserving_piFinSuccAbove μ 0).symm
    rw [← he.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    have hfun : (fun p : E × (Fin d → E) ↦
          ∏ i : Fin (d + 1), g i ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ E) 0).symm p i)) =
        fun p : E × (Fin d → E) ↦ g 0 p.1 * ∏ j : Fin d, g j.succ (p.2 j) := by
      ext ⟨x, w⟩
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.prod_univ_succ]
    have hm2 : Measurable fun w : Fin d → E ↦ ∏ j : Fin d, g j.succ (w j) :=
      Finset.measurable_prod _ fun j _ ↦ (hg j.succ).comp (measurable_pi_apply j)
    rw [hfun, lintegral_prod_mul (hg 0).aemeasurable hm2.aemeasurable]
    simp only [Fin.zero_succAbove]
    rw [ih (fun j ↦ μ j.succ) (fun j ↦ hg j.succ), Fin.prod_univ_succ]

/-- **Finite-product Tonelli theorem on `Fin d → E`**: for σ-finite `volume` on `E`, measurable
coordinate sets `S i ⊆ E`, and measurable nonnegative functions `f i : E → ℝ≥0∞`, the Lebesgue
integral of `u ↦ ∏ i, f i (u i)` over `Set.univ.pi S` factors as the product of the one-variable
integrals `∫⁻ x in S i, f i x ∂volume`. -/
theorem lintegral_pi_univ_prod {d : ℕ} {E : Type*} [MeasureSpace E]
    [SigmaFinite (volume : Measure E)] {S : Fin d → Set E} (hS : ∀ i, MeasurableSet (S i))
    {f : Fin d → E → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ u in Set.univ.pi S, (∏ i : Fin d, f i (u i)) ∂volume =
      ∏ i : Fin d, ∫⁻ x in S i, f i x ∂volume := by
  rw [← lintegral_indicator (MeasurableSet.univ_pi hS)]
  have hind : Set.indicator (Set.univ.pi S) (fun u : Fin d → E ↦ ∏ i, f i (u i)) =
      fun u : Fin d → E ↦ ∏ i, Set.indicator (S i) (f i) (u i) := by
    ext u
    by_cases hu : u ∈ Set.univ.pi S
    · simp only [indicator_of_mem hu]
      exact Finset.prod_congr rfl fun i _ ↦ (indicator_of_mem (hu i (mem_univ i)) (f i)).symm
    · rw [indicator_of_notMem hu]
      simp only [mem_pi, mem_univ, forall_true_left, not_forall] at hu
      obtain ⟨i, hi⟩ := hu
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi (f i))).symm
  rw [hind, volume_pi, lintegral_pi_prod_univ _ (fun i ↦ (hf i).indicator (hS i))]
  exact Finset.prod_congr rfl fun i _ ↦ lintegral_indicator (hS i) (f i)

end BallIntegrability

/-! ### Section 2: Polynomial Hypersurface Nullity and Real Jacobian Determinants -/

section PolynomialNullAndDet

private lemma rclike_finrank_pos {𝕜 : Type*} [RCLike 𝕜] : 0 < Module.finrank ℝ 𝕜 :=
  Module.finrank_pos

private lemma abs_algebraNorm_eq_norm_pow_finrank {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    |Algebra.norm ℝ z| = ‖z‖ ^ Module.finrank ℝ 𝕜 := by
  obtain hI | hI := RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜)
  · let e : ℝ ≃ₐ[ℝ] 𝕜 := AlgEquiv.ofBijective RCLike.ofRealAm ⟨RCLike.ofReal_injective, fun x ↦
      ⟨RCLike.re x, by have h := RCLike.re_add_im x; rw [hI, mul_zero, add_zero] at h; exact h⟩⟩
    have hfin : Module.finrank ℝ 𝕜 = 1 := by
      rw [← e.toLinearEquiv.finrank_eq, Module.finrank_self]
    have hz : z = algebraMap ℝ 𝕜 (RCLike.re z) := by
      have h := RCLike.re_add_im z; rw [hI, mul_zero, add_zero] at h; exact h.symm
    rw [hfin, pow_one, hz, Algebra.norm_algebraMap, hfin, pow_one, RCLike.norm_ofReal]
  · let e : 𝕜 ≃ₐ[ℝ] ℂ :=
      { RCLike.complexRingEquiv hI with
        commutes' := fun r ↦ by
          change (RCLike.re (r : 𝕜) : ℂ) + (RCLike.im (r : 𝕜) : ℂ) * Complex.I = (r : ℂ); simp }
    have hfin : Module.finrank ℝ 𝕜 = 2 := by
      rw [e.toLinearEquiv.finrank_eq, Complex.finrank_real_complex]
    have hez : ‖e z‖ = ‖z‖ := (RCLike.complexLinearIsometryEquiv hI).norm_map z
    rw [hfin, (Algebra.norm_eq_of_algEquiv e z).symm, Algebra.norm_complex_apply,
      Complex.normSq_eq_norm_sq, hez, abs_of_nonneg (sq_nonneg _)]

/-- **Lebesgue nullity of nonzero polynomial hypersurfaces**: over any `RCLike` field `𝕜` with
Borel additive Haar `volume`, `{x : Fin d → 𝕜 | eval x f = 0}` has measure zero when `f ≠ 0`. -/
theorem volume_setOf_eval_eq_zero
    {𝕜 : Type*} [RCLike 𝕜] [MeasureSpace 𝕜] [BorelSpace 𝕜] [(volume : Measure 𝕜).IsAddHaarMeasure]
    {d : ℕ} {f : MvPolynomial (Fin d) 𝕜} (hf : f ≠ 0) :
    volume {x : Fin d → 𝕜 | MvPolynomial.eval x f = 0} = 0 :=
  MvPolynomial.volume_setOfPred_eval_eq_zero f hf

/-- The coordinate hyperplane union `{u : Fin d → 𝕜 | ¬ ∀ i, u i ≠ 0}` has measure zero. -/
theorem volume_compl_torus_eq_zero
    {𝕜 : Type*} [RCLike 𝕜] [MeasureSpace 𝕜] [BorelSpace 𝕜] [(volume : Measure 𝕜).IsAddHaarMeasure]
    (d : ℕ) : volume ({u : Fin d → 𝕜 | ¬ ∀ i, u i ≠ 0} : Set (Fin d → 𝕜)) = 0 := by
  have hprod_ne : (∏ i : Fin d, MvPolynomial.X (R := 𝕜) i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ MvPolynomial.X_ne_zero i
  have hset : ({u : Fin d → 𝕜 | ¬ ∀ i, u i ≠ 0} : Set (Fin d → 𝕜)) =
      {u : Fin d → 𝕜 | MvPolynomial.eval u (∏ i : Fin d, MvPolynomial.X i) = 0} := by
    ext u; simp [map_prod, Finset.prod_eq_zero_iff, Classical.not_forall]
  rw [hset]; exact volume_setOf_eval_eq_zero hprod_ne

/-- Away from its null zero locus, `f ≠ 0` satisfies `∫⁻ x in U, (‖eval x f‖₊ : ℝ≥0∞) ^ β < ⊤` on
a measurable set `U` if and only if `x ↦ ‖eval x f‖ ^ β` is Bochner integrable on `U`. -/
theorem lintegral_eval_nnnorm_rpow_lt_top_iff_integrableOn
    {𝕜 : Type*} [RCLike 𝕜] [MeasureSpace 𝕜] [BorelSpace 𝕜] [(volume : Measure 𝕜).IsAddHaarMeasure]
    {d : ℕ} {f : MvPolynomial (Fin d) 𝕜} (hf : f ≠ 0)
    {U : Set (Fin d → 𝕜)} (hU : MeasurableSet U) (β : ℝ) :
    ∫⁻ x in U, (‖MvPolynomial.eval x f‖₊ : ℝ≥0∞) ^ β ∂volume < ⊤ ↔
      IntegrableOn (fun x ↦ ‖MvPolynomial.eval x f‖ ^ β) U volume := by
  have haesm : AEStronglyMeasurable (fun x : Fin d → 𝕜 ↦ ‖MvPolynomial.eval x f‖ ^ β)
      (volume.restrict U) :=
    (((MvPolynomial.measurable_eval f).norm).pow_const β).aestronglyMeasurable
  have hae_ne : ∀ᵐ x : Fin d → 𝕜 ∂volume, MvPolynomial.eval x f ≠ 0 := by
    rw [ae_iff]; simpa only [Classical.not_not] using volume_setOf_eval_eq_zero hf
  have hcongr : ∫⁻ x in U, (‖MvPolynomial.eval x f‖₊ : ℝ≥0∞) ^ β ∂volume =
      ∫⁻ x in U, ‖‖MvPolynomial.eval x f‖ ^ β‖ₑ ∂volume := by
    refine lintegral_congr_ae ((ae_restrict_iff' hU).mpr (hae_ne.mono fun x hx _ ↦ ?_))
    have hpos : 0 < ‖MvPolynomial.eval x f‖ := norm_pos_iff.mpr hx
    have hcoe : (‖MvPolynomial.eval x f‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖MvPolynomial.eval x f‖ := by
      rw [ENNReal.ofReal, Real.toNNReal_of_nonneg hpos.le]; rfl
    dsimp only; rw [hcoe, Real.eNorm_eq_ofReal (Real.rpow_pos_of_pos hpos β).le,
      ENNReal.ofReal_rpow_of_pos hpos]
  rw [IntegrableOn, Integrable, and_iff_right haesm, HasFiniteIntegral, hcongr]

/-- **Real Jacobian determinant of a multivariate polynomial map over `RCLike`**:
`|(fderiv ℝ (y ↦ fun k ↦ eval y (P k)) u).det| = ‖(jacobiMatrixAt P u).det‖ ^ finrank ℝ 𝕜`. -/
theorem abs_det_fderiv_real_eval_family
    {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (P : Fin d → MvPolynomial (Fin d) 𝕜) (u : Fin d → 𝕜) :
    |(fderiv ℝ (fun y k ↦ MvPolynomial.eval y (P k)) u).det| =
      ‖(TauCeti.jacobiMatrixAt P u).det‖ ^ Module.finrank ℝ 𝕜 := by
  have hdiff := (TauCeti.hasFDerivAt_eval_family P u).differentiableAt
  rw [hdiff.fderiv_restrictScalars ℝ, ContinuousLinearMap.det,
    ContinuousLinearMap.coe_restrictScalars, LinearMap.det_restrictScalars,
    TauCeti.fderiv_eval_family P u, ← Matrix.toLin'_apply', LinearMap.det_toLin',
    abs_algebraNorm_eq_norm_pow_finrank]

/-- Real Jacobian determinant formula for polynomial maps `ℝ^d → ℝ^d`. -/
theorem abs_det_fderiv_real_eval_family_real {d : ℕ} (P : Fin d → MvPolynomial (Fin d) ℝ)
    (u : Fin d → ℝ) : |(fderiv ℝ (fun y k ↦ MvPolynomial.eval y (P k)) u).det| =
      |(TauCeti.jacobiMatrixAt P u).det| := by
  simpa [Real.norm_eq_abs] using abs_det_fderiv_real_eval_family P u

/-- Real Jacobian determinant formula for polynomial maps `ℂ^d → ℂ^d` viewed over `ℝ`. -/
theorem abs_det_fderiv_real_eval_family_complex {d : ℕ} (P : Fin d → MvPolynomial (Fin d) ℂ)
    (u : Fin d → ℂ) : |(fderiv ℝ (fun y k ↦ MvPolynomial.eval y (P k)) u).det| =
      ‖(TauCeti.jacobiMatrixAt P u).det‖ ^ 2 := by
  simpa [Complex.finrank_real_complex] using abs_det_fderiv_real_eval_family P u

end PolynomialNullAndDet

/-! ### Section 3: Local Normal-Crossings Convergence and Smooth-Zero Divergence -/

section LocalNormalCrossings

private lemma lintegral_annulus_nnnorm_rpow_ne_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {δ : ℝ} (hδ : 0 < δ) (β : ℝ) :
    ∫⁻ x in ball (0 : E) δ \ ball (0 : E) (δ / 2), (‖x‖₊ : ℝ≥0∞) ^ β ∂μ ≠ 0 := by
  have hA_eq : ball (0 : E) δ \ ball (0 : E) (δ / 2) =
      ball (0 : E) (δ / 2 ^ 0) \ ball (0 : E) (δ / 2 ^ (0 + 1)) := by norm_num
  have hμ_ne : μ (ball (0 : E) δ \ ball (0 : E) (δ / 2)) ≠ 0 := by
    rw [hA_eq, dyadicAnnulus_measure μ hδ 0, pow_zero, mul_one]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (mul_pos (pow_pos hδ _)
      (sub_pos.mpr (pow_lt_one₀ (by positivity) (by norm_num)
        (Module.finrank_pos (R := ℝ) (M := E)).ne')))).ne' (measure_ball_pos μ 0 zero_lt_one).ne'
  set c_lo := ENNReal.ofReal (min ((δ / 2) ^ β) (δ ^ β))
  have hclo_ne : c_lo ≠ 0 := ofReal_min_rpow_ne_zero (half_pos hδ) (half_le_self hδ.le) β
  have hle : c_lo * μ (ball (0 : E) δ \ ball (0 : E) (δ / 2)) ≤
      ∫⁻ x in ball (0 : E) δ \ ball (0 : E) (δ / 2), (‖x‖₊ : ℝ≥0∞) ^ β ∂μ := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) fun x hx ↦
      (ennnorm_rpow_bounds_of_Icc (half_pos hδ)
        (not_lt.mp (mem_ball_zero_iff.not.mp hx.2)) (mem_ball_zero_iff.mp hx.1).le β).1
  intro hzero; rw [hzero, nonpos_iff_eq_zero] at hle; exact mul_ne_zero hclo_ne hμ_ne hle

private lemma prod_eq_top_of_eq_top_of_ne_zero {ι : Type*} [Fintype ι]
    {f : ι → ℝ≥0∞} {i₀ : ι} (htop : f i₀ = ⊤) (hne : ∀ i, i ≠ i₀ → f i ≠ 0) :
    ∏ i : ι, f i = ⊤ := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i₀), htop]
  exact ENNReal.top_mul (Finset.prod_ne_zero_iff.mpr fun i hi ↦ hne i (Finset.ne_of_mem_erase hi))

private lemma continuous_eval_mvPoly {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (f : MvPolynomial (Fin d) 𝕜) : Continuous fun u : Fin d → 𝕜 ↦ MvPolynomial.eval u f :=
  continuous_iff_continuousAt.mpr fun v ↦ (f.hasFDerivAt_eval v).continuousAt

private def polyShell {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (h : MvPolynomial (Fin d) 𝕜) (p : Fin d → 𝕜) : Set (Fin d → 𝕜) :=
  {u | ‖MvPolynomial.eval p h‖ / 2 < ‖MvPolynomial.eval u h‖} ∩
    {u | ‖MvPolynomial.eval u h‖ < 2 * ‖MvPolynomial.eval p h‖}

private lemma isOpen_polyShell {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (h : MvPolynomial (Fin d) 𝕜) (p : Fin d → 𝕜) : IsOpen (polyShell h p) :=
  (isOpen_lt continuous_const (continuous_eval_mvPoly h).norm).inter
    (isOpen_lt (continuous_eval_mvPoly h).norm continuous_const)

private lemma mem_polyShell_self {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {h : MvPolynomial (Fin d) 𝕜} {p : Fin d → 𝕜} (hp : MvPolynomial.eval p h ≠ 0) :
    p ∈ polyShell h p := by
  have hpos : 0 < ‖MvPolynomial.eval p h‖ := norm_pos_iff.mpr hp
  exact ⟨half_lt_self hpos, show ‖MvPolynomial.eval p h‖ < 2 * ‖MvPolynomial.eval p h‖ by linarith⟩

private lemma isOpen_coord_annulus_iInter {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (p : Fin d → 𝕜) :
    IsOpen (⋂ s : Fin d, {u : Fin d → 𝕜 | p s ≠ 0 → ‖p s‖ / 2 < ‖u s‖ ∧ ‖u s‖ < 2 * ‖p s‖}) ∧
      p ∈ ⋂ s : Fin d, {u : Fin d → 𝕜 | p s ≠ 0 → ‖p s‖ / 2 < ‖u s‖ ∧ ‖u s‖ < 2 * ‖p s‖} := by
  refine ⟨isOpen_iInter_of_finite fun s ↦ ?_, mem_iInter.mpr fun s hs ↦
    ⟨half_lt_self (norm_pos_iff.mpr hs), by linarith [norm_pos_iff.mpr hs]⟩⟩
  by_cases hs : p s = 0
  · simp [hs]
  · have hset : {u : Fin d → 𝕜 | p s ≠ 0 → ‖p s‖ / 2 < ‖u s‖ ∧ ‖u s‖ < 2 * ‖p s‖} =
        {u | ‖p s‖ / 2 < ‖u s‖} ∩ {u | ‖u s‖ < 2 * ‖p s‖} := by ext u; simp [hs]
    rw [hset]; exact (isOpen_lt continuous_const (continuous_apply s).norm).inter
      (isOpen_lt (continuous_apply s).norm continuous_const)

private lemma measurable_zeta_integrand {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] {d : ℕ} (g : MvPolynomial (Fin d) 𝕜) (α : Fin d → ℝ) (β : ℝ) :
    Measurable fun u : Fin d → 𝕜 ↦
      (∏ s : Fin d, (‖u s‖₊ : ℝ≥0∞) ^ (α s)) * (‖MvPolynomial.eval u g‖₊ : ℝ≥0∞) ^ β :=
  (Finset.measurable_prod _ fun s _ ↦ (measurable_nnnorm_rpow (α s)).comp (measurable_pi_apply s))
    |>.mul (((MvPolynomial.measurable_eval g).nnNorm.coe_nnreal_ennreal).pow_const β)

/-- **Local convergence at a non-vanishing point**: if `eval p g ≠ 0` and `-1 < γ s` whenever
`p s = 0`, then for every `c : ℝ` there exists an open neighborhood `V` of `p` on which
`(∏ s, ‖u s‖₊ ^ (finrank ℝ 𝕜 * γ s)) * ‖eval u g‖₊ ^ (-finrank ℝ 𝕜 * c)` has finite Lebesgue
integral. -/
theorem exists_isOpen_lintegral_nonvanishing_lt_top
    {𝕜 : Type*} [RCLike 𝕜] [MeasureSpace 𝕜] [BorelSpace 𝕜] [(volume : Measure 𝕜).IsAddHaarMeasure]
    {d : ℕ} {g : MvPolynomial (Fin d) 𝕜} {p : Fin d → 𝕜} (hg : MvPolynomial.eval p g ≠ 0)
    {γ : Fin d → ℝ} (hγ : ∀ s, p s = 0 → -1 < γ s) (c : ℝ) :
    ∃ V : Set (Fin d → 𝕜), IsOpen V ∧ p ∈ V ∧
      ∫⁻ u in V, (∏ s : Fin d, (‖u s‖₊ : ℝ≥0∞) ^ ((Module.finrank ℝ 𝕜 : ℝ) * γ s)) *
        (‖MvPolynomial.eval u g‖₊ : ℝ≥0∞) ^ (-(Module.finrank ℝ 𝕜 : ℝ) * c) ∂volume < ⊤ := by
  set m : ℝ := (Module.finrank ℝ 𝕜 : ℝ)
  have hm_pos : 0 < m := Nat.cast_pos.mpr rclike_finrank_pos
  have hgp_pos : 0 < ‖MvPolynomial.eval p g‖ := norm_pos_iff.mpr hg
  obtain ⟨hI_open, hpI⟩ := isOpen_coord_annulus_iInter p
  obtain ⟨δ, hδ, hball_sub⟩ := Metric.isOpen_iff.mp ((isOpen_polyShell g p).inter hI_open) p
    ⟨mem_polyShell_self hg, hpI⟩
  refine ⟨ball p δ, isOpen_ball, mem_ball_self hδ, ?_⟩
  set C_g := ENNReal.ofReal
    (max ((‖MvPolynomial.eval p g‖ / 2) ^ (-m * c)) ((2 * ‖MvPolynomial.eval p g‖) ^ (-m * c)))
  let F : Fin d → 𝕜 → ℝ≥0∞ := fun s x ↦
    if p s = 0 then (‖x‖₊ : ℝ≥0∞) ^ (m * γ s)
    else ENNReal.ofReal (max ((‖p s‖ / 2) ^ (m * γ s)) ((2 * ‖p s‖) ^ (m * γ s)))
  have hF_meas : ∀ s, Measurable (F s) := fun s ↦ by
    by_cases hs : p s = 0 <;> simp [F, hs, measurable_nnnorm_rpow, measurable_const]
  have hmF : Measurable fun u : Fin d → 𝕜 ↦ ∏ s : Fin d, F s (u s) :=
    Finset.measurable_prod _ fun s _ ↦ (hF_meas s).comp (measurable_pi_apply s)
  have hle : ∫⁻ u in ball p δ, (∏ s : Fin d, (‖u s‖₊ : ℝ≥0∞) ^ (m * γ s)) *
        (‖MvPolynomial.eval u g‖₊ : ℝ≥0∞) ^ (-m * c) ∂volume ≤
      (∏ s : Fin d, ∫⁻ x in ball (p s) δ, F s x ∂volume) * C_g := by
    calc
      _ ≤ ∫⁻ u in ball p δ, (∏ s : Fin d, F s (u s)) * C_g ∂volume :=
          setLIntegral_mono' measurableSet_ball fun u hu ↦ by
            have huW := hball_sub hu
            refine mul_le_mul' (Finset.prod_le_prod fun s _ ↦ ?_)
              (ennnorm_rpow_bounds_of_Icc (half_pos hgp_pos) huW.1.1.le huW.1.2.le (-m * c)).2
            by_cases hs : p s = 0
            · simp [F, hs]
            · simp only [F, hs, ↓reduceIte]
              have hus := (mem_iInter.mp huW.2 s) hs
              exact (ennnorm_rpow_bounds_of_Icc (half_pos (norm_pos_iff.mpr hs))
                hus.1.le hus.2.le (m * γ s)).2
      _ = (∏ s : Fin d, ∫⁻ x in ball (p s) δ, F s x ∂volume) * C_g := by
          rw [lintegral_mul_const C_g hmF, ball_pi p hδ,
            lintegral_pi_univ_prod (fun _ ↦ measurableSet_ball) hF_meas]
  refine lt_of_le_of_lt hle (ENNReal.mul_lt_top (ENNReal.prod_lt_top fun s _ ↦ ?_)
    ENNReal.ofReal_lt_top)
  by_cases hs : p s = 0
  · simp only [F, hs, ↓reduceIte]
    exact (lintegral_ball_zero_nnnorm_rpow_lt_top_iff volume hδ (m * γ s)).mpr
      (by nlinarith [hγ s hs])
  · simp only [F, hs, ↓reduceIte, setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top

/-- **Origin divergence at a non-vanishing point when `γ s₀ ≤ -1`**: if `eval 0 g ≠ 0` and some
coordinate `s₀` satisfies `γ s₀ ≤ -1`, then for every open neighborhood `V` of `0` and every
`c : ℝ`, the local zeta integrand diverges (`= ⊤`) on
`Set.univ.pi (fun _ ↦ Metric.closedBall (0 : 𝕜) 1) ∩ V`. -/
theorem lintegral_nonvanishing_zero_eq_top
    {𝕜 : Type*} [RCLike 𝕜] [MeasureSpace 𝕜] [BorelSpace 𝕜] [(volume : Measure 𝕜).IsAddHaarMeasure]
    {d : ℕ} {g : MvPolynomial (Fin d) 𝕜} (hg : MvPolynomial.eval (0 : Fin d → 𝕜) g ≠ 0)
    {γ : Fin d → ℝ} {s₀ : Fin d} (hγ : γ s₀ ≤ -1) (c : ℝ)
    {V : Set (Fin d → 𝕜)} (hV : IsOpen V) (h0 : (0 : Fin d → 𝕜) ∈ V) :
    ∫⁻ u in Set.univ.pi (fun _ : Fin d ↦ closedBall (0 : 𝕜) 1) ∩ V,
      (∏ s : Fin d, (‖u s‖₊ : ℝ≥0∞) ^ ((Module.finrank ℝ 𝕜 : ℝ) * γ s)) *
        (‖MvPolynomial.eval u g‖₊ : ℝ≥0∞) ^ (-(Module.finrank ℝ 𝕜 : ℝ) * c) ∂volume = ⊤ := by
  classical
  set m : ℝ := (Module.finrank ℝ 𝕜 : ℝ)
  have hm_pos : 0 < m := Nat.cast_pos.mpr rclike_finrank_pos
  have hg0_pos : 0 < ‖MvPolynomial.eval (0 : Fin d → 𝕜) g‖ := norm_pos_iff.mpr hg
  obtain ⟨δ₀, hδ₀, hball_sub⟩ := Metric.isOpen_iff.mp (hV.inter (isOpen_polyShell g 0)) 0
    ⟨h0, mem_polyShell_self hg⟩
  set δ := min δ₀ 1
  have hδ : 0 < δ := lt_min hδ₀ zero_lt_one
  let S : Fin d → Set 𝕜 := fun s ↦
    if s = s₀ then ball (0 : 𝕜) δ else ball (0 : 𝕜) δ \ ball (0 : 𝕜) (δ / 2)
  have hS_meas : ∀ s, MeasurableSet (S s) := fun s ↦ by
    by_cases hs : s = s₀ <;> simp [S, hs, measurableSet_ball, measurableSet_ball.diff]
  have hS_ball : ∀ u ∈ Set.univ.pi S, ∀ s, u s ∈ ball (0 : 𝕜) δ := fun u hu s ↦ by
    have hus := hu s (mem_univ s)
    by_cases hs : s = s₀
    · simpa [S, hs] using hus
    · simp only [S, hs, ↓reduceIte] at hus; exact hus.1
  have hbox_W : Set.univ.pi S ⊆ V ∩ polyShell g 0 := fun u hu ↦ by
    have hu_ball : u ∈ ball (0 : Fin d → 𝕜) δ := by
      rw [ball_pi (0 : Fin d → 𝕜) hδ]; exact fun s _ ↦ hS_ball u hu s
    exact hball_sub (ball_subset_ball (min_le_left _ _) hu_ball)
  have hbox_tgt : Set.univ.pi S ⊆ Set.univ.pi (fun _ : Fin d ↦ closedBall (0 : 𝕜) 1) ∩ V :=
    fun u hu ↦ ⟨fun s _ ↦ ball_subset_closedBall
      (ball_subset_ball (min_le_right _ _) (hS_ball u hu s)), (hbox_W hu).1⟩
  set c_g := ENNReal.ofReal (min ((‖MvPolynomial.eval (0 : Fin d → 𝕜) g‖ / 2) ^ (-m * c))
    ((2 * ‖MvPolynomial.eval (0 : Fin d → 𝕜) g‖) ^ (-m * c)))
  have hcg_ne : c_g ≠ 0 := ofReal_min_rpow_ne_zero (half_pos hg0_pos) (by linarith) (-m * c)
  have hprod_top : ∫⁻ u in Set.univ.pi S,
      (∏ s : Fin d, (‖u s‖₊ : ℝ≥0∞) ^ (m * γ s)) ∂volume = ⊤ := by
    rw [lintegral_pi_univ_prod hS_meas (fun s ↦ measurable_nnnorm_rpow (m * γ s))]
    refine prod_eq_top_of_eq_top_of_ne_zero (i₀ := s₀) ?_ fun s hs ↦ ?_
    · simp only [S, ↓reduceIte]; by_contra hne_top
      have hlt := (lintegral_ball_zero_nnnorm_rpow_lt_top_iff volume hδ (m * γ s₀)).mp
        (lt_top_iff_ne_top.mpr hne_top)
      nlinarith
    · simp only [S, hs, ↓reduceIte]; exact lintegral_annulus_nnnorm_rpow_ne_zero volume hδ (m * γ s)
  have hm_prod : Measurable fun u : Fin d → 𝕜 ↦ ∏ s : Fin d, (‖u s‖₊ : ℝ≥0∞) ^ (m * γ s) :=
    Finset.measurable_prod _ fun s _ ↦ (measurable_nnnorm_rpow _).comp (measurable_pi_apply s)
  rw [← top_le_iff]
  calc
    ⊤ = ∫⁻ u in Set.univ.pi S, (∏ s : Fin d, (‖u s‖₊ : ℝ≥0∞) ^ (m * γ s)) * c_g ∂volume := by
          rw [lintegral_mul_const c_g hm_prod, hprod_top, ENNReal.top_mul hcg_ne]
    _ ≤ ∫⁻ u in Set.univ.pi S, (∏ s : Fin d, (‖u s‖₊ : ℝ≥0∞) ^ (m * γ s)) *
          (‖MvPolynomial.eval u g‖₊ : ℝ≥0∞) ^ (-m * c) ∂volume :=
          setLIntegral_mono' (MeasurableSet.univ_pi hS_meas) fun u hu ↦ mul_le_mul' le_rfl
            (ennnorm_rpow_bounds_of_Icc (half_pos hg0_pos)
              (hbox_W hu).2.1.le (hbox_W hu).2.2.le (-m * c)).1
    _ ≤ _ := lintegral_mono_set hbox_tgt

private noncomputable def sncRectifyPoly {R : Type*} [CommSemiring R] {d : ℕ}
    (g : MvPolynomial (Fin d) R) (s₀ : Fin d) : Fin d → MvPolynomial (Fin d) R :=
  fun k ↦ if k = s₀ then g else MvPolynomial.X k

private lemma det_jacobiMatrixAt_sncRectifyPoly {R : Type*} [CommRing R] {d : ℕ}
    (g : MvPolynomial (Fin d) R) (s₀ : Fin d) (u : Fin d → R) :
    (TauCeti.jacobiMatrixAt (sncRectifyPoly g s₀) u).det =
      MvPolynomial.eval u (MvPolynomial.pderiv s₀ g) := by
  rw [Matrix.det_apply]
  have hvanish (σ : Equiv.Perm (Fin d)) (hσ : σ ≠ 1) :
      (Equiv.Perm.sign σ • ∏ i : Fin d,
        TauCeti.jacobiMatrixAt (sncRectifyPoly g s₀) u (σ i) i) = 0 := by
    suffices hprod : (∏ i : Fin d, TauCeti.jacobiMatrixAt (sncRectifyPoly g s₀) u (σ i) i) = 0 by
      rw [hprod, smul_zero]
    by_cases hs₀ : σ s₀ = s₀
    · obtain ⟨i, hi⟩ : ∃ i : Fin d, σ i ≠ i := by
        by_contra hall; push Not at hall; exact hσ (Equiv.ext hall)
      have his₀ : σ i ≠ s₀ := fun hEq ↦ hi (by rw [σ.injective (hEq.trans hs₀.symm), hs₀])
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [TauCeti.jacobiMatrixAt_apply]; simp [sncRectifyPoly, his₀, MvPolynomial.pderiv_X, hi.symm]
    · refine Finset.prod_eq_zero (Finset.mem_univ s₀) ?_
      rw [TauCeti.jacobiMatrixAt_apply]; simp [sncRectifyPoly, hs₀, MvPolynomial.pderiv_X]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin d))
      (fun σ _ hσ ↦ hvanish σ hσ) (fun h1 ↦ absurd (Finset.mem_univ _) h1)]
  simp only [map_one, one_smul, Equiv.Perm.coe_one, id_eq]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀)]
  have herase : (∏ i ∈ Finset.univ.erase s₀,
      TauCeti.jacobiMatrixAt (sncRectifyPoly g s₀) u i i) = 1 := Finset.prod_eq_one fun i hi ↦ by
    rw [TauCeti.jacobiMatrixAt_apply]
    simp [sncRectifyPoly, Finset.ne_of_mem_erase hi, MvPolynomial.pderiv_X]
  rw [herase, mul_one, TauCeti.jacobiMatrixAt_apply]; simp [sncRectifyPoly]

private lemma exists_sncRectify_chart {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (g : MvPolynomial (Fin d) 𝕜) (p : Fin d → 𝕜) (s₀ : Fin d)
    (hpderiv : MvPolynomial.eval p (MvPolynomial.pderiv s₀ g) ≠ 0)
    {W : Set (Fin d → 𝕜)} (hW : IsOpen W) (hpW : p ∈ W) :
    let Φ : (Fin d → 𝕜) → (Fin d → 𝕜) := fun u k ↦ MvPolynomial.eval u (sncRectifyPoly g s₀ k)
    Continuous Φ ∧ (∀ u, HasFDerivAt Φ (fderiv ℝ Φ u) u) ∧
      ∃ (U₀ : Set (Fin d → 𝕜)) (η M_det : ℝ≥0∞),
        IsOpen U₀ ∧ p ∈ U₀ ∧ U₀ ⊆ W ∧ Set.InjOn Φ U₀ ∧ IsOpen (Φ '' U₀) ∧ η ≠ 0 ∧ M_det < ⊤ ∧
        (∀ u ∈ U₀, η ≤ ENNReal.ofReal |(fderiv ℝ Φ u).det| ∧
          ENNReal.ofReal |(fderiv ℝ Φ u).det| ≤ M_det) ∧
        (∀ u ∈ U₀, ∀ s, p s ≠ 0 → ‖p s‖ / 2 < ‖u s‖ ∧ ‖u s‖ < 2 * ‖p s‖) := by
  intro Φ; set m_nat := Module.finrank ℝ 𝕜
  have hana := TauCeti.analyticOnNhd_eval_family (sncRectifyPoly g s₀)
  have hcd_𝕜 : ContDiff 𝕜 (⊤ : ℕ∞) Φ :=
    contDiff_iff_contDiffAt.mpr fun x ↦ (hana x (mem_univ x)).contDiffAt
  have hcd_ℝ : ContDiff ℝ (1 : WithTop ℕ∞) Φ := (hcd_𝕜.restrict_scalars ℝ).of_le (by norm_num)
  have hfderiv : ∀ u, HasFDerivAt Φ (fderiv ℝ Φ u) u := fun u ↦
    (hcd_ℝ.differentiable one_ne_zero u).hasFDerivAt
  have hdet (u : Fin d → 𝕜) : |(fderiv ℝ Φ u).det| =
      ‖MvPolynomial.eval u (MvPolynomial.pderiv s₀ g)‖ ^ m_nat := by
    rw [abs_det_fderiv_real_eval_family (sncRectifyPoly g s₀) u, det_jacobiMatrixAt_sncRectifyPoly]
  have hpd_pos : 0 < ‖MvPolynomial.eval p (MvPolynomial.pderiv s₀ g)‖ := norm_pos_iff.mpr hpderiv
  have hdet_p_ne : LinearMap.det (fderiv ℝ Φ p).toLinearMap ≠ 0 := fun h0 ↦ by
    have habs : |(fderiv ℝ Φ p).det| = 0 := by rw [ContinuousLinearMap.det, h0, abs_zero]
    exact pow_ne_zero m_nat hpd_pos.ne' (hdet p ▸ habs)
  let f' := ((fderiv ℝ Φ p).toLinearMap.equivOfDetNeZero hdet_p_ne).toContinuousLinearEquiv
  have hf'_at : HasFDerivAt Φ (f' : (Fin d → 𝕜) →L[ℝ] (Fin d → 𝕜)) p := hfderiv p
  let e := hcd_ℝ.contDiffAt.toOpenPartialHomeomorph Φ hf'_at one_ne_zero
  have he_coe : (e : (Fin d → 𝕜) → (Fin d → 𝕜)) = Φ :=
    hcd_ℝ.contDiffAt.toOpenPartialHomeomorph_coe hf'_at one_ne_zero
  have hp_src : p ∈ e.source :=
    hcd_ℝ.contDiffAt.mem_toOpenPartialHomeomorph_source hf'_at one_ne_zero
  obtain ⟨hI_open, hpI⟩ := isOpen_coord_annulus_iInter p
  let U₀ : Set (Fin d → 𝕜) := W ∩ e.source ∩ polyShell (MvPolynomial.pderiv s₀ g) p ∩
    ⋂ s : Fin d, {u | p s ≠ 0 → ‖p s‖ / 2 < ‖u s‖ ∧ ‖u s‖ < 2 * ‖p s‖}
  have hU₀_open : IsOpen U₀ :=
    ((hW.inter e.open_source).inter (isOpen_polyShell _ p)).inter hI_open
  have hU₀_src : U₀ ⊆ e.source := fun u hu ↦ hu.1.1.2
  refine ⟨hcd_ℝ.continuous, hfderiv, U₀,
    ENNReal.ofReal ((‖MvPolynomial.eval p (MvPolynomial.pderiv s₀ g)‖ / 2) ^ m_nat),
    ENNReal.ofReal ((2 * ‖MvPolynomial.eval p (MvPolynomial.pderiv s₀ g)‖) ^ m_nat),
    hU₀_open, ⟨⟨⟨hpW, hp_src⟩, mem_polyShell_self hpderiv⟩, hpI⟩, fun u hu ↦ hu.1.1.1,
    he_coe ▸ e.injOn.mono hU₀_src, he_coe ▸ e.isOpen_image_of_subset_source hU₀_open hU₀_src,
    (ENNReal.ofReal_pos.mpr (pow_pos (half_pos hpd_pos) m_nat)).ne', ENNReal.ofReal_lt_top,
    fun u hu ↦ ?_, fun u hu s hs ↦ (mem_iInter.mp hu.2 s) hs⟩
  rw [hdet u]
  exact ⟨ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (half_pos hpd_pos).le hu.1.2.1.le m_nat),
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hu.1.2.2.le m_nat)⟩

private noncomputable def sncCoordFactor {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (p : Fin d → 𝕜) (s₀ : Fin d) (K₀ : ℝ≥0∞) (K : Fin d → ℝ≥0∞) (α : Fin d → ℝ) (β : ℝ)
    (s : Fin d) (x : 𝕜) : ℝ≥0∞ :=
  if s = s₀ then K₀ * (‖x‖₊ : ℝ≥0∞) ^ β
  else if p s = 0 then (‖x‖₊ : ℝ≥0∞) ^ (α s) else K s

private lemma measurable_sncCoordFactor {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] {d : ℕ} (p : Fin d → 𝕜) (s₀ : Fin d) (K₀ : ℝ≥0∞)
    (K : Fin d → ℝ≥0∞) (α : Fin d → ℝ) (β : ℝ) (s : Fin d) :
    Measurable (sncCoordFactor p s₀ K₀ K α β s) := by
  unfold sncCoordFactor
  by_cases hs₀ : s = s₀
  · simp only [hs₀, ↓reduceIte]; exact measurable_const.mul (measurable_nnnorm_rpow β)
  · by_cases hps : p s = 0
    · simp only [hs₀, hps, ↓reduceIte]; exact measurable_nnnorm_rpow (α s)
    · simp only [hs₀, hps, ↓reduceIte]; exact measurable_const

private lemma sncRectify_zeta_split {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (g : MvPolynomial (Fin d) 𝕜) (s₀ : Fin d) (α : Fin d → ℝ) (β : ℝ) (u : Fin d → 𝕜) :
    (∏ s : Fin d, (‖u s‖₊ : ℝ≥0∞) ^ (α s)) * (‖MvPolynomial.eval u g‖₊ : ℝ≥0∞) ^ β =
      ((‖u s₀‖₊ : ℝ≥0∞) ^ (α s₀) * (‖MvPolynomial.eval u g‖₊ : ℝ≥0∞) ^ β) *
        ∏ s ∈ Finset.univ.erase s₀, (‖u s‖₊ : ℝ≥0∞) ^ (α s) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ (‖u s‖₊ : ℝ≥0∞) ^ (α s)) (Finset.mem_univ s₀),
    mul_right_comm]

/-- **Local normal-crossings convergence for `c < 1`**: let `g : MvPolynomial (Fin d) 𝕜` vanish at
`p : Fin d → 𝕜` with `eval p (pderiv s₀ g) ≠ 0`, and suppose `p s₀ ≠ 0 ∨ γ s₀ = 0` together with
`-1 < γ s` whenever `p s = 0`. For every `c < 1`, there exists an open neighborhood `V` of `p` on
which `(∏ s, ‖u s‖₊ ^ (finrank ℝ 𝕜 * γ s)) * ‖eval u g‖₊ ^ (-finrank ℝ 𝕜 * c)` is integrable. -/
theorem exists_isOpen_lintegral_snc_lt_top
    {𝕜 : Type*} [RCLike 𝕜] [MeasureSpace 𝕜] [BorelSpace 𝕜] [(volume : Measure 𝕜).IsAddHaarMeasure]
    {d : ℕ} {g : MvPolynomial (Fin d) 𝕜} {p : Fin d → 𝕜} {s₀ : Fin d}
    (hg : MvPolynomial.eval p g = 0) (hpderiv : MvPolynomial.eval p (MvPolynomial.pderiv s₀ g) ≠ 0)
    {γ : Fin d → ℝ} (hp₀ : p s₀ ≠ 0 ∨ γ s₀ = 0) (hγ : ∀ s, p s = 0 → -1 < γ s) {c : ℝ}
    (hc : c < 1) :
    ∃ V : Set (Fin d → 𝕜), IsOpen V ∧ p ∈ V ∧
      ∫⁻ u in V, (∏ s : Fin d, (‖u s‖₊ : ℝ≥0∞) ^ ((Module.finrank ℝ 𝕜 : ℝ) * γ s)) *
        (‖MvPolynomial.eval u g‖₊ : ℝ≥0∞) ^ (-(Module.finrank ℝ 𝕜 : ℝ) * c) ∂volume < ⊤ := by
  classical
  set m : ℝ := (Module.finrank ℝ 𝕜 : ℝ)
  have hm_pos : 0 < m := Nat.cast_pos.mpr rclike_finrank_pos
  let Φ : (Fin d → 𝕜) → (Fin d → 𝕜) := fun u k ↦ MvPolynomial.eval u (sncRectifyPoly g s₀ k)
  obtain ⟨hΦ_cont, hΦ_fderiv, U₀, η, _, hU₀_open, hpU₀, -, hU₀_inj, himg_open, hη_ne, -,
      hdet_bds, hcoord_bds⟩ := exists_sncRectify_chart g p s₀ hpderiv isOpen_univ (mem_univ p)
  obtain ⟨δ, hδ, hB_sub⟩ := Metric.isOpen_iff.mp himg_open (Φ p) (mem_image_of_mem Φ hpU₀)
  let V : Set (Fin d → 𝕜) := U₀ ∩ Φ ⁻¹' ball (Φ p) δ
  have hV_open : IsOpen V := hU₀_open.inter (isOpen_ball.preimage hΦ_cont)
  have hΦ_img : Φ '' V = ball (Φ p) δ := by
    rw [Set.image_inter_preimage, Set.inter_eq_right.mpr hB_sub]
  refine ⟨V, hV_open, ⟨hpU₀, mem_ball_self hδ⟩, ?_⟩
  obtain ⟨Κ₀, hΚ₀_lt, hΚ₀_le⟩ :
      ∃ Κ₀ : ℝ≥0∞, Κ₀ < ⊤ ∧ ∀ u ∈ U₀, (‖u s₀‖₊ : ℝ≥0∞) ^ (m * γ s₀) ≤ Κ₀ := by
    rcases hp₀ with hps₀ | hγs₀
    · refine ⟨ENNReal.ofReal (max ((‖p s₀‖ / 2) ^ (m * γ s₀)) ((2 * ‖p s₀‖) ^ (m * γ s₀))),
        ENNReal.ofReal_lt_top, fun u hu ↦ ?_⟩
      have hus₀ := hcoord_bds u hu s₀ hps₀
      exact (ennnorm_rpow_bounds_of_Icc (half_pos (norm_pos_iff.mpr hps₀))
        hus₀.1.le hus₀.2.le (m * γ s₀)).2
    · exact ⟨1, ENNReal.one_lt_top, fun u _ ↦ by simp [hγs₀]⟩
  set C_coord : Fin d → ℝ≥0∞ := fun s ↦
    ENNReal.ofReal (max ((‖p s‖ / 2) ^ (m * γ s)) ((2 * ‖p s‖) ^ (m * γ s)))
  let F := sncCoordFactor p s₀ Κ₀ C_coord (fun s ↦ m * γ s) (-m * c)
  have hF_meas : ∀ s, Measurable (F s) :=
    measurable_sncCoordFactor p s₀ Κ₀ C_coord (fun s ↦ m * γ s) (-m * c)
  have hpt : ∀ u ∈ V, η * ((∏ s : Fin d, (‖u s‖₊ : ℝ≥0∞) ^ (m * γ s)) *
        (‖MvPolynomial.eval u g‖₊ : ℝ≥0∞) ^ (-m * c)) ≤
      ENNReal.ofReal |(fderiv ℝ Φ u).det| * (∏ s : Fin d, F s (Φ u s)) := fun u hu ↦ by
    refine mul_le_mul' (hdet_bds u hu.1).1 ?_
    rw [sncRectify_zeta_split g s₀ (fun s ↦ m * γ s) (-m * c) u,
      ← Finset.mul_prod_erase Finset.univ (fun s ↦ F s (Φ u s)) (Finset.mem_univ s₀)]
    refine mul_le_mul' (by
        simp only [F, sncCoordFactor, Φ, sncRectifyPoly, ↓reduceIte]
        exact mul_le_mul' (hΚ₀_le u hu.1) le_rfl) (Finset.prod_le_prod fun s hs_mem ↦ ?_)
    have hs_ne : s ≠ s₀ := Finset.ne_of_mem_erase hs_mem
    by_cases hps : p s = 0
    · simp [F, sncCoordFactor, Φ, sncRectifyPoly, hs_ne, hps]
    · simp only [F, sncCoordFactor, hs_ne, hps, ↓reduceIte]
      have hus := hcoord_bds u hu.1 s hps
      exact (ennnorm_rpow_bounds_of_Icc (half_pos (norm_pos_iff.mpr hps))
        hus.1.le hus.2.le (m * γ s)).2
  have hbox_lt : ∫⁻ w in ball (Φ p) δ, (∏ s : Fin d, F s (w s)) ∂volume < ⊤ := by
    rw [ball_pi (Φ p) hδ, lintegral_pi_univ_prod (fun _ ↦ measurableSet_ball) hF_meas]
    refine ENNReal.prod_lt_top fun s _ ↦ ?_
    by_cases hs₀ : s = s₀
    · rw [hs₀]; have hΦp_s₀ : Φ p s₀ = 0 := by simp [Φ, sncRectifyPoly, hg]
      simp only [F, sncCoordFactor, ↓reduceIte, hΦp_s₀,
        lintegral_const_mul _ (measurable_nnnorm_rpow _)]
      exact ENNReal.mul_lt_top hΚ₀_lt
        ((lintegral_ball_zero_nnnorm_rpow_lt_top_iff volume hδ (-m * c)).mpr (by nlinarith))
    · by_cases hps : p s = 0
      · have hΦp_s : Φ p s = 0 := by simp [Φ, sncRectifyPoly, hs₀, hps]
        simp only [F, sncCoordFactor, hs₀, hps, ↓reduceIte, hΦp_s]
        exact (lintegral_ball_zero_nnnorm_rpow_lt_top_iff volume hδ (m * γ s)).mpr
          (by nlinarith [hγ s hps])
      · simp only [F, sncCoordFactor, hs₀, hps, ↓reduceIte, setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  have hmul_lt : η * ∫⁻ u in V, (∏ s : Fin d, (‖u s‖₊ : ℝ≥0∞) ^ (m * γ s)) *
      (‖MvPolynomial.eval u g‖₊ : ℝ≥0∞) ^ (-m * c) ∂volume < ⊤ := by
    calc
      _ = ∫⁻ u in V, η * ((∏ s : Fin d, (‖u s‖₊ : ℝ≥0∞) ^ (m * γ s)) *
            (‖MvPolynomial.eval u g‖₊ : ℝ≥0∞) ^ (-m * c)) ∂volume := by
          rw [lintegral_const_mul _ (measurable_zeta_integrand g (fun s ↦ m * γ s) (-m * c))]
      _ ≤ ∫⁻ u in V, ENNReal.ofReal |(fderiv ℝ Φ u).det| *
            (∏ s : Fin d, F s (Φ u s)) ∂volume := setLIntegral_mono' hV_open.measurableSet hpt
      _ = ∫⁻ w in ball (Φ p) δ, (∏ s : Fin d, F s (w s)) ∂volume := by
          rw [← hΦ_img]
          exact (lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hV_open.measurableSet
            (fun u _ ↦ (hΦ_fderiv u).hasFDerivWithinAt) (hU₀_inj.mono inter_subset_left)
            (fun w ↦ ∏ s : Fin d, F s (w s))).symm
      _ < ⊤ := hbox_lt
  by_contra htop; rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.mul_top hη_ne] at hmul_lt; exact lt_irrefl ⊤ hmul_lt

/-- Real specialization of `exists_isOpen_lintegral_snc_lt_top`. -/
theorem exists_isOpen_lintegral_snc_real_lt_top
    {d : ℕ} {g : MvPolynomial (Fin d) ℝ} {p : Fin d → ℝ} {s₀ : Fin d}
    (hg : MvPolynomial.eval p g = 0) (hpderiv : MvPolynomial.eval p (MvPolynomial.pderiv s₀ g) ≠ 0)
    {γ : Fin d → ℝ} (hp₀ : p s₀ ≠ 0 ∨ γ s₀ = 0) (hγ : ∀ s, p s = 0 → -1 < γ s) {c : ℝ}
    (hc : c < 1) :
    ∃ V : Set (Fin d → ℝ), IsOpen V ∧ p ∈ V ∧ ∫⁻ u in V,
      (∏ s : Fin d, (‖u s‖₊ : ℝ≥0∞) ^ (γ s)) * (‖MvPolynomial.eval u g‖₊ : ℝ≥0∞) ^ (-c) ∂volume <
        ⊤ := by simpa using exists_isOpen_lintegral_snc_lt_top hg hpderiv hp₀ hγ hc

/-- Complex specialization of `exists_isOpen_lintegral_snc_lt_top`. -/
theorem exists_isOpen_lintegral_snc_complex_lt_top
    {d : ℕ} {g : MvPolynomial (Fin d) ℂ} {p : Fin d → ℂ} {s₀ : Fin d}
    (hg : MvPolynomial.eval p g = 0) (hpderiv : MvPolynomial.eval p (MvPolynomial.pderiv s₀ g) ≠ 0)
    {γ : Fin d → ℝ} (hp₀ : p s₀ ≠ 0 ∨ γ s₀ = 0) (hγ : ∀ s, p s = 0 → -1 < γ s) {c : ℝ}
    (hc : c < 1) :
    ∃ V : Set (Fin d → ℂ), IsOpen V ∧ p ∈ V ∧ ∫⁻ u in V,
      (∏ s : Fin d, (‖u s‖₊ : ℝ≥0∞) ^ (2 * γ s)) *
        (‖MvPolynomial.eval u g‖₊ : ℝ≥0∞) ^ (-2 * c) ∂volume < ⊤ := by
  simpa [Complex.finrank_real_complex] using
    exists_isOpen_lintegral_snc_lt_top hg hpderiv hp₀ hγ hc

/-- **Smooth-zero divergence for `1 ≤ c`**: let `g : MvPolynomial (Fin d) 𝕜` vanish at
`p : Fin d → 𝕜` with `eval p (pderiv s₀ g) ≠ 0`, and suppose `p s₀ ≠ 0 ∨ γ s₀ = 0`. Then for
every open neighborhood `V` of `p` and every `1 ≤ c`, the local zeta integral over `V` is `⊤`. -/
theorem lintegral_snc_eq_top_of_one_le
    {𝕜 : Type*} [RCLike 𝕜] [MeasureSpace 𝕜] [BorelSpace 𝕜] [(volume : Measure 𝕜).IsAddHaarMeasure]
    {d : ℕ} {g : MvPolynomial (Fin d) 𝕜} {p : Fin d → 𝕜} {s₀ : Fin d}
    (hg : MvPolynomial.eval p g = 0) (hpderiv : MvPolynomial.eval p (MvPolynomial.pderiv s₀ g) ≠ 0)
    {γ : Fin d → ℝ} (hp₀ : p s₀ ≠ 0 ∨ γ s₀ = 0)
    {V : Set (Fin d → 𝕜)} (hV : IsOpen V) (hpV : p ∈ V) {c : ℝ} (hc : 1 ≤ c) :
    ∫⁻ u in V, (∏ s : Fin d, (‖u s‖₊ : ℝ≥0∞) ^ ((Module.finrank ℝ 𝕜 : ℝ) * γ s)) *
      (‖MvPolynomial.eval u g‖₊ : ℝ≥0∞) ^ (-(Module.finrank ℝ 𝕜 : ℝ) * c) ∂volume = ⊤ := by
  classical
  set m : ℝ := (Module.finrank ℝ 𝕜 : ℝ)
  have hm_pos : 0 < m := Nat.cast_pos.mpr rclike_finrank_pos
  let Φ : (Fin d → 𝕜) → (Fin d → 𝕜) := fun u k ↦ MvPolynomial.eval u (sncRectifyPoly g s₀ k)
  obtain ⟨hΦ_cont, hΦ_fderiv, U₀, _, M_det, hU₀_open, hpU₀, hU₀_V, hU₀_inj, himg_open, -,
      hM_lt, hdet_bds, hcoord_bds⟩ := exists_sncRectify_chart g p s₀ hpderiv hV hpV
  obtain ⟨δ, hδ, hB_sub⟩ := Metric.isOpen_iff.mp himg_open (Φ p) (mem_image_of_mem Φ hpU₀)
  let S : Fin d → Set 𝕜 := fun s ↦
    if s = s₀ then ball (0 : 𝕜) δ
    else if p s = 0 then ball (0 : 𝕜) δ \ ball (0 : 𝕜) (δ / 2) else ball (p s) δ
  have hS_meas : ∀ s, MeasurableSet (S s) := fun s ↦ by
    by_cases hs₀ : s = s₀
    · simp [S, hs₀, measurableSet_ball]
    · by_cases hps : p s = 0 <;> simp [S, hs₀, hps, measurableSet_ball, measurableSet_ball.diff]
  have hbox_B : Set.univ.pi S ⊆ ball (Φ p) δ := by
    rw [ball_pi (Φ p) hδ]; intro w hw s _; dsimp only
    have hws := hw s (mem_univ s)
    by_cases hs₀ : s = s₀
    · rw [hs₀] at hws ⊢; have hΦp : Φ p s₀ = 0 := by simp [Φ, sncRectifyPoly, hg]
      simp only [S, ↓reduceIte] at hws; rwa [hΦp]
    · have hΦp : Φ p s = p s := by simp [Φ, sncRectifyPoly, hs₀]
      by_cases hps : p s = 0
      · simp only [S, hs₀, hps, ↓reduceIte] at hws; rw [hΦp, hps]; exact hws.1
      · simp only [S, hs₀, hps, ↓reduceIte] at hws; rwa [hΦp]
  let U : Set (Fin d → 𝕜) := U₀ ∩ Φ ⁻¹' Set.univ.pi S
  have hU_meas : MeasurableSet U :=
    hU₀_open.measurableSet.inter ((MeasurableSet.univ_pi hS_meas).preimage hΦ_cont.measurable)
  have hΦ_img : Φ '' U = Set.univ.pi S := by
    rw [Set.image_inter_preimage, Set.inter_eq_right.mpr (hbox_B.trans hB_sub)]
  obtain ⟨κ₀, hκ₀_ne, hκ₀_le⟩ :
      ∃ κ₀ : ℝ≥0∞, κ₀ ≠ 0 ∧ ∀ u ∈ U₀, κ₀ ≤ (‖u s₀‖₊ : ℝ≥0∞) ^ (m * γ s₀) := by
    rcases hp₀ with hps₀ | hγs₀
    · refine ⟨ENNReal.ofReal (min ((‖p s₀‖ / 2) ^ (m * γ s₀)) ((2 * ‖p s₀‖) ^ (m * γ s₀))),
        ofReal_min_rpow_ne_zero (half_pos (norm_pos_iff.mpr hps₀))
          (by linarith [norm_pos_iff.mpr hps₀]) (m * γ s₀), fun u hu ↦ ?_⟩
      have hus₀ := hcoord_bds u hu s₀ hps₀
      exact (ennnorm_rpow_bounds_of_Icc (half_pos (norm_pos_iff.mpr hps₀))
        hus₀.1.le hus₀.2.le (m * γ s₀)).1
    · exact ⟨1, one_ne_zero, fun u _ ↦ by simp [hγs₀]⟩
  set c_coord : Fin d → ℝ≥0∞ := fun s ↦
    ENNReal.ofReal (min ((‖p s‖ / 2) ^ (m * γ s)) ((2 * ‖p s‖) ^ (m * γ s)))
  let F := sncCoordFactor p s₀ κ₀ c_coord (fun s ↦ m * γ s) (-m * c)
  have hF_meas : ∀ s, Measurable (F s) :=
    measurable_sncCoordFactor p s₀ κ₀ c_coord (fun s ↦ m * γ s) (-m * c)
  have hpt : ∀ u ∈ U, ENNReal.ofReal |(fderiv ℝ Φ u).det| * (∏ s : Fin d, F s (Φ u s)) ≤
      M_det * ((∏ s : Fin d, (‖u s‖₊ : ℝ≥0∞) ^ (m * γ s)) *
        (‖MvPolynomial.eval u g‖₊ : ℝ≥0∞) ^ (-m * c)) := fun u hu ↦ by
    refine mul_le_mul' (hdet_bds u hu.1).2 ?_
    rw [sncRectify_zeta_split g s₀ (fun s ↦ m * γ s) (-m * c) u,
      ← Finset.mul_prod_erase Finset.univ (fun s ↦ F s (Φ u s)) (Finset.mem_univ s₀)]
    refine mul_le_mul' (by
        simp only [F, sncCoordFactor, Φ, sncRectifyPoly, ↓reduceIte]
        exact mul_le_mul' (hκ₀_le u hu.1) le_rfl) (Finset.prod_le_prod fun s hs_mem ↦ ?_)
    have hs_ne : s ≠ s₀ := Finset.ne_of_mem_erase hs_mem
    by_cases hps : p s = 0
    · simp [F, sncCoordFactor, Φ, sncRectifyPoly, hs_ne, hps]
    · simp only [F, sncCoordFactor, hs_ne, hps, ↓reduceIte]
      have hus := hcoord_bds u hu.1 s hps
      exact (ennnorm_rpow_bounds_of_Icc (half_pos (norm_pos_iff.mpr hps))
        hus.1.le hus.2.le (m * γ s)).1
  have hbox_top : ∫⁻ w in Set.univ.pi S, (∏ s : Fin d, F s (w s)) ∂volume = ⊤ := by
    rw [lintegral_pi_univ_prod hS_meas hF_meas]
    refine prod_eq_top_of_eq_top_of_ne_zero (i₀ := s₀) ?_ fun s hs_ne ↦ ?_
    · simp only [S, F, sncCoordFactor, ↓reduceIte, lintegral_const_mul _ (measurable_nnnorm_rpow _)]
      have hball_top : ∫⁻ x in ball (0 : 𝕜) δ, (‖x‖₊ : ℝ≥0∞) ^ (-m * c) ∂volume = ⊤ := by
        by_contra hne_top
        have hlt := (lintegral_ball_zero_nnnorm_rpow_lt_top_iff volume hδ (-m * c)).mp
          (lt_top_iff_ne_top.mpr hne_top)
        nlinarith
      rw [hball_top, ENNReal.mul_top hκ₀_ne]
    · by_cases hps : p s = 0
      · simp only [S, F, sncCoordFactor, hs_ne, hps, ↓reduceIte]
        exact lintegral_annulus_nnnorm_rpow_ne_zero volume hδ (m * γ s)
      · simp only [S, F, sncCoordFactor, hs_ne, hps, ↓reduceIte, setLIntegral_const]
        exact mul_ne_zero (ofReal_min_rpow_ne_zero (half_pos (norm_pos_iff.mpr hps))
          (by linarith [norm_pos_iff.mpr hps]) (m * γ s)) (measure_ball_pos volume (p s) hδ).ne'
  have htop_le : ⊤ ≤ M_det * ∫⁻ u in V, (∏ s : Fin d, (‖u s‖₊ : ℝ≥0∞) ^ (m * γ s)) *
      (‖MvPolynomial.eval u g‖₊ : ℝ≥0∞) ^ (-m * c) ∂volume := by
    calc ⊤ = ∫⁻ w in Set.univ.pi S, (∏ s : Fin d, F s (w s)) ∂volume := hbox_top.symm
      _ = ∫⁻ u in U, ENNReal.ofReal |(fderiv ℝ Φ u).det| * (∏ s : Fin d, F s (Φ u s)) ∂volume := by
          rw [← hΦ_img]; exact lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hU_meas
            (fun u _ ↦ (hΦ_fderiv u).hasFDerivWithinAt) (hU₀_inj.mono inter_subset_left)
            (fun w ↦ ∏ s : Fin d, F s (w s))
      _ ≤ ∫⁻ u in U, M_det * ((∏ s : Fin d, (‖u s‖₊ : ℝ≥0∞) ^ (m * γ s)) *
            (‖MvPolynomial.eval u g‖₊ : ℝ≥0∞) ^ (-m * c)) ∂volume := setLIntegral_mono' hU_meas hpt
      _ = M_det * ∫⁻ u in U, (∏ s : Fin d, (‖u s‖₊ : ℝ≥0∞) ^ (m * γ s)) *
            (‖MvPolynomial.eval u g‖₊ : ℝ≥0∞) ^ (-m * c) ∂volume := by
          rw [lintegral_const_mul _ (measurable_zeta_integrand g (fun s ↦ m * γ s) (-m * c))]
      _ ≤ _ := mul_le_mul' le_rfl (lintegral_mono_set (inter_subset_left.trans hU₀_V))
  by_contra hne_top
  exact not_top_lt (lt_of_le_of_lt htop_le
    (ENNReal.mul_lt_top hM_lt (lt_top_iff_ne_top.mpr hne_top)))

/-- Real specialization of `lintegral_snc_eq_top_of_one_le`. -/
theorem lintegral_snc_real_eq_top_of_one_le {d : ℕ} {g : MvPolynomial (Fin d) ℝ} {p : Fin d → ℝ}
    {s₀ : Fin d} (hg : MvPolynomial.eval p g = 0)
    (hpderiv : MvPolynomial.eval p (MvPolynomial.pderiv s₀ g) ≠ 0) {γ : Fin d → ℝ}
    (hp₀ : p s₀ ≠ 0 ∨ γ s₀ = 0) {V : Set (Fin d → ℝ)} (hV : IsOpen V) (hpV : p ∈ V) {c : ℝ}
    (hc : 1 ≤ c) : ∫⁻ u in V, (∏ s : Fin d, (‖u s‖₊ : ℝ≥0∞) ^ (γ s)) *
      (‖MvPolynomial.eval u g‖₊ : ℝ≥0∞) ^ (-c) ∂volume = ⊤ := by
  simpa using lintegral_snc_eq_top_of_one_le hg hpderiv hp₀ hV hpV hc

/-- Complex specialization of `lintegral_snc_eq_top_of_one_le`. -/
theorem lintegral_snc_complex_eq_top_of_one_le {d : ℕ} {g : MvPolynomial (Fin d) ℂ} {p : Fin d → ℂ}
    {s₀ : Fin d} (hg : MvPolynomial.eval p g = 0)
    (hpderiv : MvPolynomial.eval p (MvPolynomial.pderiv s₀ g) ≠ 0) {γ : Fin d → ℝ}
    (hp₀ : p s₀ ≠ 0 ∨ γ s₀ = 0) {V : Set (Fin d → ℂ)} (hV : IsOpen V) (hpV : p ∈ V) {c : ℝ}
    (hc : 1 ≤ c) : ∫⁻ u in V, (∏ s : Fin d, (‖u s‖₊ : ℝ≥0∞) ^ (2 * γ s)) *
      (‖MvPolynomial.eval u g‖₊ : ℝ≥0∞) ^ (-2 * c) ∂volume = ⊤ := by
  simpa [Complex.finrank_real_complex] using lintegral_snc_eq_top_of_one_le hg hpderiv hp₀ hV hpV hc

end LocalNormalCrossings

/-! ### Section 4: Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Concrete non-vacuity and sharpness witnesses over `ℝ` and `ℂ`: sharpness of `-1 < α` on `ℝ` and
`-2 < α` on `ℂ`, normal-crossings convergence (`c = 1/2`) and divergence (`c = 1`) on
`X 0 + X 1 ^ 2 + 1` at `![-1, 0, 0]`, and sharpness of `p s₀ ≠ 0 ∨ γ s₀ = 0` at `g = X 0`, `p = 0`,
`γ = ![5]`, `c = 1`. -/
theorem exists_nontrivial_analyticZeta_witnesses :
    (∫⁻ x in ball (0 : ℝ) 1, (‖x‖₊ : ℝ≥0∞) ^ (-(1 / 2 : ℝ)) ∂volume < ⊤) ∧
    (∫⁻ x in ball (0 : ℝ) 1, (‖x‖₊ : ℝ≥0∞) ^ (-1 : ℝ) ∂volume = ⊤) ∧
    (∫⁻ z in ball (0 : ℂ) 1, (‖z‖₊ : ℝ≥0∞) ^ (-(3 / 2 : ℝ)) ∂volume < ⊤) ∧
    (∫⁻ z in ball (0 : ℂ) 1, (‖z‖₊ : ℝ≥0∞) ^ (-2 : ℝ) ∂volume = ⊤) ∧
    (∃ V : Set (Fin 3 → ℂ), IsOpen V ∧ (![-1, 0, 0] : Fin 3 → ℂ) ∈ V ∧ ∫⁻ u in V,
      (∏ s : Fin 3, (‖u s‖₊ : ℝ≥0∞) ^ (2 * (![2, -(1 / 2 : ℝ), 0] : Fin 3 → ℝ) s)) *
        (‖MvPolynomial.eval u
          (MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2 + 1 : MvPolynomial (Fin 3) ℂ)‖₊ :
            ℝ≥0∞) ^ (-2 * (1 / 2 : ℝ)) ∂volume < ⊤) ∧
    (∫⁻ u in (ball (![-1, 0, 0] : Fin 3 → ℂ) 1 : Set (Fin 3 → ℂ)),
      (∏ s : Fin 3, (‖u s‖₊ : ℝ≥0∞) ^ (2 * (![2, -(1 / 2 : ℝ), 0] : Fin 3 → ℝ) s)) *
        (‖MvPolynomial.eval u
          (MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2 + 1 : MvPolynomial (Fin 3) ℂ)‖₊ :
            ℝ≥0∞) ^ (-2 * (1 : ℝ)) ∂volume = ⊤) ∧
    (MvPolynomial.eval (0 : Fin 1 → ℝ) (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) = 0 ∧
      MvPolynomial.eval (0 : Fin 1 → ℝ)
        (MvPolynomial.pderiv 0 (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ)) ≠ 0 ∧
      ¬ ((0 : Fin 1 → ℝ) 0 ≠ 0 ∨ (![5] : Fin 1 → ℝ) 0 = 0) ∧
      ∫⁻ u in ball (0 : Fin 1 → ℝ) 1, (∏ s : Fin 1, (‖u s‖₊ : ℝ≥0∞) ^ ((![5] : Fin 1 → ℝ) s)) *
        (‖MvPolynomial.eval u (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ)‖₊ : ℝ≥0∞) ^ (-(1 : ℝ))
          ∂volume < ⊤) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lintegral_ball_zero_real_nnnorm_rpow_lt_top_iff zero_lt_one]; norm_num
  · rw [← not_lt_top_iff, lintegral_ball_zero_real_nnnorm_rpow_lt_top_iff zero_lt_one]; norm_num
  · rw [lintegral_ball_zero_complex_nnnorm_rpow_lt_top_iff zero_lt_one]; norm_num
  · rw [← not_lt_top_iff, lintegral_ball_zero_complex_nnnorm_rpow_lt_top_iff zero_lt_one]; norm_num
  · refine exists_isOpen_lintegral_snc_complex_lt_top (s₀ := 0) (by simp)
      (by simp [Derivation.leibniz_pow, MvPolynomial.pderiv_X]) (Or.inl (by simp)) (fun s hs ↦ ?_)
      (by norm_num)
    fin_cases s <;> simp_all; norm_num
  · exact lintegral_snc_complex_eq_top_of_one_le (s₀ := 0) (by simp)
      (by simp [Derivation.leibniz_pow, MvPolynomial.pderiv_X]) (Or.inl (by simp))
      isOpen_ball (mem_ball_self zero_lt_one) le_rfl
  · refine ⟨by simp, by simp [MvPolynomial.pderiv_X], by norm_num, ?_⟩
    have hae : ∀ᵐ u : Fin 1 → ℝ ∂volume,
        MvPolynomial.eval u (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ≠ 0 := by
      rw [ae_iff]; simpa only [Classical.not_not] using
        volume_setOf_eval_eq_zero (MvPolynomial.X_ne_zero (R := ℝ) (0 : Fin 1))
    have hcongr : ∫⁻ u in ball (0 : Fin 1 → ℝ) 1,
          (∏ s : Fin 1, (‖u s‖₊ : ℝ≥0∞) ^ ((![5] : Fin 1 → ℝ) s)) *
            (‖MvPolynomial.eval u (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ)‖₊ : ℝ≥0∞) ^
              (-(1 : ℝ)) ∂volume =
        ∫⁻ u in ball (0 : Fin 1 → ℝ) 1, (‖u 0‖₊ : ℝ≥0∞) ^ (4 : ℝ) ∂volume := by
      refine lintegral_congr_ae ((ae_restrict_iff' measurableSet_ball).mpr
        (hae.mono fun u hu _ ↦ ?_))
      simp only [Fin.prod_univ_one, Matrix.cons_val_zero, MvPolynomial.eval_X] at hu ⊢
      rw [← ENNReal.rpow_add _ _ (ENNReal.coe_pos.mpr (nnNorm_pos.mpr hu)).ne' ENNReal.coe_ne_top]
      norm_num
    rw [hcongr]
    refine lt_of_le_of_lt (b := ∫⁻ _ in ball (0 : Fin 1 → ℝ) 1, (1 : ℝ≥0∞) ∂volume)
      (setLIntegral_mono' measurableSet_ball fun u hu ↦ ?_)
      (by rw [setLIntegral_one]; exact measure_ball_lt_top)
    rw [ball_pi (0 : Fin 1 → ℝ) zero_lt_one] at hu
    have hu0 : (‖u 0‖₊ : ℝ≥0∞) ≤ 1 := ENNReal.coe_le_one_iff.mpr
      (show ‖u 0‖ < 1 by simpa using hu 0 (mem_univ 0)).le
    exact (ENNReal.rpow_le_rpow hu0 (by norm_num)).trans_eq (ENNReal.one_rpow 4)

end Witnesses

end AlgebraicGeometry
