module

public import PaperLib.Analysis.ParabolicInverseSource.CarlemanEstimate

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bukhgeim--Klibanov Parabolic Inverse Source Stability

This module proves the dimension-independent ($n \ge 1$) (under standard Lean axioms)
Bukhgeim--Klibanov conditional
H\"older stability and uniqueness pipeline for parabolic inverse source problems on arbitrary
bounded open Euclidean Gauss--Green domains:

1. **Temporal slice bound**: `integral_sq_mul_carlemanWeight_slice_le` bounds the weighted
   central-time slice $\int_\Omega z(x, t_0)^2 w(x, t_0)\,dx$ by the initial-time slice energy
   plus $O(s^{-1})$ times the full Carleman left-hand side via the fundamental theorem of calculus
   on $[t_0 - \delta, t_0]$ and AM--GM.
2. **Real-analysis optimization**: `eq_zero_of_exponential_tradeoff_zero` and
   `conditional_holder_stability_of_exponential_tradeoff` convert any Carleman exponential
   trade-off $A^2 \le C (e^{2 s \alpha} D^2 + e^{-2 s \gamma} M^2)$ ($s \ge s_0$) into the sharp
   conditional H\"older bound $A \le \max(\sqrt{2 C}, e^{s_0 \gamma}) M^{1 - \kappa} D^\kappa$
   with $\kappa = \gamma / (\alpha + \gamma) \in (0, 1)$, and uniqueness $A = 0$ when $D = 0$.
3. **Weighted inverse source estimate, conditional H\"older stability, and uniqueness**:
   `parabolic_inverse_source_weighted_bound`, `parabolic_inverse_source_holder_stability`,
   `parabolic_inverse_source_holder_stability_of_le`, and `parabolic_inverse_source_uniqueness`
   absorb the spatial source $f$ from $L_{b,c} z = R_t f$ and $r_0 |f| \le |z(\cdot, t_0)| + |g_0|$
   into the Carleman estimate and deduce conditional H\"older stability and uniqueness on any
   measurable subdomain $\Omega_0 \subseteq \Omega$ where the weight dominates its endpoint values.
4. **Active geometric witness**: `exists_inverse_source_geometry_unitBall2` verifies all
   inverse-source geometric separation hypotheses on the two-dimensional unit ball
   $B(0, 1) \subset \mathbb{R}^2$ with $d(x) = x_0 + 2$, $\Gamma = S^1 \cap \{x_0 > 0\}$,
   $\Omega_0 = B(0, 1) \cap \{x_0 > 1/2\}$, and $\beta = \delta = 1$.

## Main declarations

* `TauCeti.PDE.integral_sq_mul_carlemanWeight_slice_le`
* `TauCeti.PDE.eq_zero_of_exponential_tradeoff_zero`
* `TauCeti.PDE.conditional_holder_stability_of_exponential_tradeoff`
* `TauCeti.PDE.parabolic_inverse_source_weighted_bound`
* `TauCeti.PDE.parabolic_inverse_source_holder_stability`
* `TauCeti.PDE.parabolic_inverse_source_holder_stability_of_le`
* `TauCeti.PDE.parabolic_inverse_source_uniqueness`
* `TauCeti.PDE.exists_inverse_source_geometry_unitBall2`
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Gradient InnerProductSpace Laplacian Topology

namespace TauCeti.PDE

/-! ### Central-Time Weighted Slice Bound -/

section SliceBound

variable {n : ℕ}

private lemma exists_nonneg_bound_compact {α : Type*} [TopologicalSpace α]
    {K : Set α} (hK : IsCompact K) {f : α → ℝ} (hf : Continuous f) :
    ∃ M ≥ 0, ∀ x ∈ K, |f x| ≤ M := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, fun _ h ↦ h.elim⟩
  · obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMaxOn hne hf.abs.continuousOn
    exact ⟨max 0 |f x₀|, le_max_left _ _, fun x hx ↦ (hx₀ hx).trans (le_max_right _ _)⟩

private lemma slice_integrableOn_cont {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_bdd : Bornology.IsBounded Ω) {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hf : Continuous f)
    (t : ℝ) : IntegrableOn (fun x ↦ f (x, t)) Ω volume :=
  ((hf.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact
    hΩ_bdd.isCompact_closure).mono_set subset_closure

private lemma slice_integral_continuousOn_cont {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) {a b : ℝ}
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hf : Continuous f) :
    ContinuousOn (fun t ↦ ∫ x in Ω, f (x, t)) (Icc a b) := by
  obtain ⟨M, _, hbd⟩ := exists_nonneg_bound_compact (hΩ_bdd.isCompact_closure.prod isCompact_Icc) hf
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hΩ_bdd.measure_lt_top⟩
  refine continuousOn_of_dominated (bound := fun _ ↦ M)
    (fun t _ ↦ (hf.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    (fun t ht ↦ (ae_restrict_iff' hΩ_open.measurableSet).mpr (Eventually.of_forall fun x hx ↦ by
      simpa [Real.norm_eq_abs] using hbd ⟨x, t⟩ ⟨subset_closure hx, ht⟩))
    (integrable_const M)
    (Eventually.of_forall fun x ↦ (hf.comp (continuous_const.prodMk continuous_id)).continuousOn)

/-- **Bukhgeim--Klibanov weighted time-slice bound.**
By the fundamental theorem of calculus on $[t_0 - \delta, t_0]$ applied to
$t \mapsto z(x, t)^2 w(x, t)$ together with AM--GM, there exists $C_{\mathrm{bk}} > 0$
(independent of $s \ge 1$ and $z$) such that
$$
\int_\Omega z(x, t_0)^2 w(x, t_0)\,dx
\le e^{2 s \Phi_{\mathrm{end}}} \mathcal{E}_1(z, \Omega, t_0 - \delta)
  + \frac{C_{\mathrm{bk}}}{s} \int_{t_0-\delta}^{t_0+\delta} \int_\Omega
      \Big(\tfrac{1}{s}\big((\partial_t z)^2 + (\Delta z)^2\big)
        + s \|\nabla z\|^2 + s^3 z^2\Big) w\,dx\,dt.
$$ -/
theorem integral_sq_mul_carlemanWeight_slice_le
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {d : EuclideanSpace ℝ (Fin n) → ℝ}
    {lam β δ t₀ : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hd : Continuous d) (hδ : 0 < δ) :
    ∃ C_bk > 0, ∀ s ≥ (1 : ℝ),
      ∀ Φ_end : ℝ, (∀ x ∈ closure Ω, carlemanPhi d lam β t₀ x (t₀ + δ) ≤ Φ_end) →
      ∀ z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ, ContDiff ℝ 2 z →
      (∫ x in Ω, z (x, t₀) ^ 2 * carlemanWeight d lam β t₀ s x t₀) ≤
        Real.exp (2 * s * Φ_end) * carlemanSliceEnergy z Ω (t₀ - δ) +
          (C_bk / s) * (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Ω,
            ((1 / s) * (deriv (fun τ ↦ z (x, τ)) t ^ 2 + Δ (fun y ↦ z (y, t)) x ^ 2) +
              s * ‖gradient (fun y ↦ z (y, t)) x‖ ^ 2 + s ^ 3 * z (x, t) ^ 2) *
            carlemanWeight d lam β t₀ s x t) := by
  have hK : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  have hφ_cont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      carlemanPhi d lam β t₀ p.1 p.2) := by
    simp only [carlemanPhi_apply]
    exact Real.continuous_exp.comp (continuous_const.mul ((hd.comp continuous_fst).sub
      (continuous_const.mul ((continuous_snd.sub continuous_const).pow 2))))
  have hdtφ_cont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      -2 * lam * β * (p.2 - t₀) * carlemanPhi d lam β t₀ p.1 p.2) :=
    ((continuous_const.mul (continuous_snd.sub continuous_const)).mul hφ_cont)
  obtain ⟨K_t, hK_t, hKt_bd⟩ := exists_nonneg_bound_compact (hK.prod isCompact_Icc) hdtφ_cont
  refine ⟨1 + 2 * K_t, by linarith, fun s hs1 Φ_end hΦ_end z hz ↦ ?_⟩
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  have hab_half : t₀ - δ ≤ t₀ := by linarith
  have hab_right : t₀ ≤ t₀ + δ := by linarith
  have hw_cont := continuous_carlemanWeight hd lam β t₀ s
  have hdtz_cont := (contDiff_deriv_time (m := 1) hz (by norm_num)).continuous
  have hΔz_cont := (contDiff_laplacian_space (m := 0) hz (by norm_num)).continuous
  have hgz_cont := (contDiff_gradient_space (m := 1) hz (by norm_num)).continuous
  let L_z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦
    ((1 / s) * (deriv (fun τ ↦ z (p.1, τ)) p.2 ^ 2 + Δ (fun y ↦ z (y, p.2)) p.1 ^ 2) +
      s * ‖gradient (fun y ↦ z (y, p.2)) p.1‖ ^ 2 + s ^ 3 * z p ^ 2) *
      carlemanWeight d lam β t₀ s p.1 p.2
  have hLz_cont : Continuous L_z :=
    (((continuous_const.mul ((hdtz_cont.pow 2).add (hΔz_cont.pow 2))).add
      (continuous_const.mul (hgz_cont.norm.pow 2))).add
      (continuous_const.mul (hz.continuous.pow 2))).mul hw_cont
  let g' : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦
    (2 * z p * deriv (fun τ ↦ z (p.1, τ)) p.2 +
      2 * s * (-2 * lam * β * (p.2 - t₀) * carlemanPhi d lam β t₀ p.1 p.2) * z p ^ 2) *
      carlemanWeight d lam β t₀ s p.1 p.2
  have hg'_cont : Continuous g' :=
    (((continuous_const.mul hz.continuous).mul hdtz_cont).add
      ((continuous_const.mul hdtφ_cont).mul (hz.continuous.pow 2))).mul hw_cont
  have hderiv : ∀ x τ,
      HasDerivAt (fun u ↦ z (x, u) ^ 2 * carlemanWeight d lam β t₀ s x u) (g' (x, τ)) τ := by
    intro x τ
    have hz_d : DifferentiableAt ℝ (fun u ↦ z (x, u)) τ :=
      ((hz.of_le one_le_two).comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero τ
    have hz2 : HasDerivAt (fun u ↦ z (x, u) ^ 2)
        (2 * z (x, τ) * deriv (fun u ↦ z (x, u)) τ) τ :=
      (hz_d.hasDerivAt.fun_pow 2).congr_deriv (by ring)
    have hw : HasDerivAt (fun u ↦ carlemanWeight d lam β t₀ s x u)
        (2 * s * (-2 * lam * β * (τ - t₀) * carlemanPhi d lam β t₀ x τ) *
          carlemanWeight d lam β t₀ s x τ) τ := by
      have harg := (hasDerivAt_carlemanPhi_time d lam β t₀ x τ).const_mul (2 * s)
      have hfun : (fun u ↦ carlemanWeight d lam β t₀ s x u) =
          fun u ↦ Real.exp (2 * s * carlemanPhi d lam β t₀ x u) :=
        funext fun u ↦ carlemanWeight_apply d lam β t₀ s x u
      rw [hfun]
      exact harg.exp.congr_deriv (by rw [carlemanWeight_apply]; ring)
    exact (hz2.fun_mul hw).congr_deriv (by dsimp only [g']; ring)
  have hprod_int : Integrable (Function.uncurry fun t x ↦ g' (x, t))
      ((volume.restrict (Ioc (t₀ - δ) t₀)).prod (volume.restrict Ω)) := by
    rw [Measure.prod_restrict]
    exact ((hg'_cont.comp continuous_swap).continuousOn.integrableOn_compact
      (isCompact_Icc.prod hK)).mono_set (prod_mono Ioc_subset_Icc_self subset_closure)
  have hz_w_int : ∀ τ,
      IntegrableOn (fun x ↦ z (x, τ) ^ 2 * carlemanWeight d lam β t₀ s x τ) Ω volume := fun τ ↦
    slice_integrableOn_cont hΩ_bdd ((hz.continuous.pow 2).mul hw_cont) τ
  have hftc_swap : (∫ x in Ω, z (x, t₀) ^ 2 * carlemanWeight d lam β t₀ s x t₀) -
        (∫ x in Ω, z (x, t₀ - δ) ^ 2 * carlemanWeight d lam β t₀ s x (t₀ - δ)) =
      ∫ t in (t₀ - δ)..t₀, ∫ x in Ω, g' (x, t) := by
    rw [← integral_sub (hz_w_int t₀) (hz_w_int (t₀ - δ)),
      intervalIntegral.integral_of_le hab_half, MeasureTheory.integral_integral_swap hprod_int]
    refine setIntegral_congr_fun hΩ_open.measurableSet fun x _ ↦ ?_
    rw [← intervalIntegral.integral_of_le hab_half]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hderiv x τ)
      ((hg'_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)).symm
  have hend_le : (∫ x in Ω, z (x, t₀ - δ) ^ 2 * carlemanWeight d lam β t₀ s x (t₀ - δ)) ≤
      Real.exp (2 * s * Φ_end) * carlemanSliceEnergy z Ω (t₀ - δ) := by
    rw [carlemanSliceEnergy_apply, ← integral_const_mul]
    have hse_int : IntegrableOn (fun x ↦ z (x, t₀ - δ) ^ 2 +
        ‖gradient (fun y ↦ z (y, t₀ - δ)) x‖ ^ 2) Ω volume :=
      slice_integrableOn_cont hΩ_bdd ((hz.continuous.pow 2).add (hgz_cont.norm.pow 2)) (t₀ - δ)
    refine setIntegral_mono_on (hz_w_int (t₀ - δ)) (hse_int.const_mul _)
      hΩ_open.measurableSet fun x hx ↦ ?_
    have hw_le : carlemanWeight d lam β t₀ s x (t₀ - δ) ≤ Real.exp (2 * s * Φ_end) := by
      rw [carlemanWeight_apply]
      exact Real.exp_le_exp.mpr (by
        have h1 : carlemanPhi d lam β t₀ x (t₀ - δ) ≤ Φ_end := by
          rw [carlemanPhi_sub_eq_add]; exact hΦ_end x (subset_closure hx)
        nlinarith)
    have := mul_le_mul_of_nonneg_left hw_le (sq_nonneg (z (x, t₀ - δ)))
    nlinarith [Real.exp_pos (2 * s * Φ_end), sq_nonneg ‖gradient (fun y ↦ z (y, t₀ - δ)) x‖]
  have hpt_g' : ∀ t ∈ Icc (t₀ - δ) t₀, ∀ x ∈ Ω, g' (x, t) ≤ ((1 + 2 * K_t) / s) * L_z (x, t) := by
    intro t ht x hx
    have hdtφ_le : -2 * lam * β * (t - t₀) * carlemanPhi d lam β t₀ x t ≤ K_t :=
      (le_abs_self _).trans (hKt_bd ⟨x, t⟩ ⟨subset_closure hx, ⟨ht.1, ht.2.trans hab_right⟩⟩)
    have h1 : 2 * z (x, t) * deriv (fun τ ↦ z (x, τ)) t ≤
        (1 / s) ^ 2 * deriv (fun τ ↦ z (x, τ)) t ^ 2 + s ^ 2 * z (x, t) ^ 2 := by
      have hexp : ((1 / s) * deriv (fun τ ↦ z (x, τ)) t - s * z (x, t)) ^ 2 =
          (1 / s) ^ 2 * deriv (fun τ ↦ z (x, τ)) t ^ 2 -
            2 * z (x, t) * deriv (fun τ ↦ z (x, τ)) t + s ^ 2 * z (x, t) ^ 2 := by
        field_simp; ring
      linarith [sq_nonneg ((1 / s) * deriv (fun τ ↦ z (x, τ)) t - s * z (x, t))]
    have h2 : 2 * s * (-2 * lam * β * (t - t₀) * carlemanPhi d lam β t₀ x t) * z (x, t) ^ 2 ≤
        2 * K_t * s ^ 2 * z (x, t) ^ 2 := by
      have ha := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdtφ_le (by positivity : 0 ≤ 2 * s)) (sq_nonneg (z (x, t)))
      have hb := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by nlinarith : s ≤ s ^ 2) (by positivity : 0 ≤ 2 * K_t))
        (sq_nonneg (z (x, t)))
      linarith
    have hcore : 2 * z (x, t) * deriv (fun τ ↦ z (x, τ)) t +
          2 * s * (-2 * lam * β * (t - t₀) * carlemanPhi d lam β t₀ x t) * z (x, t) ^ 2 ≤
        ((1 + 2 * K_t) / s) * ((1 / s) * (deriv (fun τ ↦ z (x, τ)) t ^ 2 +
            Δ (fun y ↦ z (y, t)) x ^ 2) +
          s * ‖gradient (fun y ↦ z (y, t)) x‖ ^ 2 + s ^ 3 * z (x, t) ^ 2) := by
      have hrew : ((1 + 2 * K_t) / s) * ((1 / s) * (deriv (fun τ ↦ z (x, τ)) t ^ 2 +
            Δ (fun y ↦ z (y, t)) x ^ 2) +
          s * ‖gradient (fun y ↦ z (y, t)) x‖ ^ 2 + s ^ 3 * z (x, t) ^ 2) =
        (1 / s) ^ 2 * deriv (fun τ ↦ z (x, τ)) t ^ 2 + s ^ 2 * z (x, t) ^ 2 +
          2 * K_t * s ^ 2 * z (x, t) ^ 2 +
          (2 * K_t / s ^ 2) * deriv (fun τ ↦ z (x, τ)) t ^ 2 +
          ((1 + 2 * K_t) / s ^ 2) * Δ (fun y ↦ z (y, t)) x ^ 2 +
          (1 + 2 * K_t) * ‖gradient (fun y ↦ z (y, t)) x‖ ^ 2 := by field_simp; ring
      have hr : 0 ≤ (2 * K_t / s ^ 2) * deriv (fun τ ↦ z (x, τ)) t ^ 2 +
          ((1 + 2 * K_t) / s ^ 2) * Δ (fun y ↦ z (y, t)) x ^ 2 +
          (1 + 2 * K_t) * ‖gradient (fun y ↦ z (y, t)) x‖ ^ 2 := by positivity
      linarith
    have := mul_le_mul_of_nonneg_right hcore (carlemanWeight_pos d lam β t₀ s x t).le
    dsimp only [g', L_z]; linarith
  have hhalf_le : (∫ t in (t₀ - δ)..t₀, ∫ x in Ω, g' (x, t)) ≤
      ((1 + 2 * K_t) / s) * (∫ t in (t₀ - δ)..t₀, ∫ x in Ω, L_z (x, t)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab_half
      ((slice_integral_continuousOn_cont hΩ_open hΩ_bdd hg'_cont).intervalIntegrable_of_Icc
        (μ := volume) hab_half)
      (((slice_integral_continuousOn_cont hΩ_open hΩ_bdd hLz_cont).intervalIntegrable_of_Icc
        (μ := volume) hab_half).const_mul _) fun t ht ↦ ?_
    rw [← integral_const_mul]
    exact setIntegral_mono_on (slice_integrableOn_cont hΩ_bdd hg'_cont t)
      ((slice_integrableOn_cont hΩ_bdd hLz_cont t).const_mul _)
      hΩ_open.measurableSet (hpt_g' t ht)
  have hextend : (∫ t in (t₀ - δ)..t₀, ∫ x in Ω, L_z (x, t)) ≤
      ∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Ω, L_z (x, t) := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      ((slice_integral_continuousOn_cont hΩ_open hΩ_bdd hLz_cont).intervalIntegrable_of_Icc
        (μ := volume) hab_half)
      ((slice_integral_continuousOn_cont hΩ_open hΩ_bdd hLz_cont).intervalIntegrable_of_Icc
        (μ := volume) hab_right)
    have hnn : 0 ≤ ∫ t in t₀..(t₀ + δ), ∫ x in Ω, L_z (x, t) :=
      intervalIntegral.integral_nonneg hab_right fun t _ ↦ setIntegral_nonneg_of_ae
        (Eventually.of_forall fun x ↦ by
          dsimp only [L_z]; have := carlemanWeight_pos d lam β t₀ s x t; positivity)
    linarith
  have hmul_ext := mul_le_mul_of_nonneg_left hextend (by positivity : 0 ≤ (1 + 2 * K_t) / s)
  dsimp only [L_z] at hmul_ext
  linarith

end SliceBound

/-! ### Exponential Trade-Off Optimization -/

section ExponentialTradeoff

private lemma le_of_exp_decay {X B M C γ s₀ : ℝ}
    (hM : 0 ≤ M) (hC : 0 < C) (hγ : 0 < γ)
    (hdecay : ∀ s ≥ s₀, X ≤ B + C * (Real.exp (-(2 * s * γ)) * M ^ 2)) :
    X ≤ B := by
  by_contra hgt
  push Not at hgt
  have hdiff : 0 < X - B := sub_pos.mpr hgt
  rcases hM.eq_or_lt with rfl | hMpos
  · have := hdecay s₀ le_rfl; simp only [zero_pow two_ne_zero, mul_zero, add_zero] at this; linarith
  let s : ℝ := max s₀ (Real.log (2 * C * M ^ 2 / (X - B)) / (2 * γ) + 1)
  have htr := hdecay s (le_max_left _ _)
  have hlt : Real.log (2 * C * M ^ 2 / (X - B)) < 2 * s * γ := by
    have h1 : Real.log (2 * C * M ^ 2 / (X - B)) / (2 * γ) < s :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    linarith [(div_lt_iff₀ (by positivity : 0 < 2 * γ)).mp h1]
  have hexp : 2 * C * M ^ 2 / (X - B) < Real.exp (2 * s * γ) := by
    rw [← Real.exp_log (by positivity : 0 < 2 * C * M ^ 2 / (X - B))]
    exact Real.exp_lt_exp.mpr hlt
  have hsmall : C * (Real.exp (-(2 * s * γ)) * M ^ 2) < (X - B) / 2 := by
    rw [Real.exp_neg]
    have h1 := (div_lt_iff₀ hdiff).mp hexp
    have h2 : C * ((Real.exp (2 * s * γ))⁻¹ * M ^ 2) =
        (2 * C * M ^ 2) / (2 * Real.exp (2 * s * γ)) := by field_simp
    rw [h2, div_lt_div_iff₀ (by positivity) two_pos]; linarith
  linarith

/-- **Uniqueness from a vanishing Carleman exponential trade-off.**
If $A \ge 0$, $M \ge 0$, $D = 0$, and $A^2 \le C (e^{2 s \alpha} D^2 + e^{-2 s \gamma} M^2)$
for all $s \ge s_0$ with $C, \gamma > 0$, then $A = 0$. -/
theorem eq_zero_of_exponential_tradeoff_zero {A D M C α γ s₀ : ℝ}
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hC : 0 < C) (hγ : 0 < γ) (hD0 : D = 0)
    (htrade : ∀ s ≥ s₀,
      A ^ 2 ≤ C * (Real.exp (2 * s * α) * D ^ 2 + Real.exp (-(2 * s * γ)) * M ^ 2)) :
    A = 0 := by
  have hsq : A ^ 2 ≤ 0 := le_of_exp_decay hM hC hγ fun s hs ↦ by
    have := htrade s hs
    simp only [hD0, zero_pow two_ne_zero, mul_zero, zero_add] at this ⊢; linarith
  nlinarith [sq_nonneg A]

/-- **Conditional H\"older stability from a Carleman exponential trade-off.**
For nonnegative $A \le M$ and $D \ge 0$, if $A^2 \le C (e^{2 s \alpha} D^2 + e^{-2 s \gamma} M^2)$
holds for all $s \ge s_0$ with $C, \alpha, \gamma > 0$, then with
$\kappa = \gamma / (\alpha + \gamma) \in (0, 1)$,
$$
A \le \max\!\bigl(\sqrt{2 C},\; e^{s_0 \gamma}\bigr)\, M^{1 - \kappa} D^{\kappa}.
$$ -/
theorem conditional_holder_stability_of_exponential_tradeoff {A D M C α γ s₀ : ℝ}
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hM : 0 ≤ M) (hC : 0 < C)
    (hα : 0 < α) (hγ : 0 < γ) (hAM : A ≤ M)
    (htrade : ∀ s ≥ s₀,
      A ^ 2 ≤ C * (Real.exp (2 * s * α) * D ^ 2 + Real.exp (-(2 * s * γ)) * M ^ 2)) :
    A ≤ max (Real.sqrt (2 * C)) (Real.exp (s₀ * γ)) *
      M ^ (1 - γ / (α + γ)) * D ^ (γ / (α + γ)) := by
  let κ : ℝ := γ / (α + γ)
  have hκ_pos : 0 < κ := div_pos hγ (add_pos hα hγ)
  have h1mκ : 1 - κ = α / (α + γ) := by dsimp only [κ]; field_simp; ring
  have hC'_nn : 0 ≤ max (Real.sqrt (2 * C)) (Real.exp (s₀ * γ)) :=
    (Real.exp_pos _).le.trans (le_max_right _ _)
  rcases hD.eq_or_lt with rfl | hDpos
  · rw [eq_zero_of_exponential_tradeoff_zero hA hM hC hγ rfl htrade]
    exact mul_nonneg (mul_nonneg hC'_nn (Real.rpow_nonneg hM _)) (Real.rpow_nonneg le_rfl _)
  rcases hM.eq_or_lt with rfl | hMpos
  · rw [le_antisymm hAM hA]
    exact mul_nonneg (mul_nonneg hC'_nn (Real.rpow_nonneg le_rfl _)) (Real.rpow_nonneg hDpos.le _)
  let s_star : ℝ := Real.log (M / D) / (α + γ)
  have hMD_pos : 0 < M / D := div_pos hMpos hDpos
  by_cases hs : s₀ ≤ s_star
  · have htr := htrade s_star hs
    have hE1 : Real.exp (2 * s_star * α) * D ^ 2 = M ^ (2 * (1 - κ)) * D ^ (2 * κ) := by
      have harg : 2 * s_star * α = Real.log (M / D) * (2 * (1 - κ)) := by
        rw [h1mκ]; dsimp only [s_star]; field_simp
      rw [harg, ← Real.rpow_def_of_pos hMD_pos, Real.div_rpow hMpos.le hDpos.le, div_eq_mul_inv,
        ← Real.rpow_neg hDpos.le, mul_assoc, ← Real.rpow_two D, ← Real.rpow_add hDpos]
      congr 2; ring
    have hE2 : Real.exp (-(2 * s_star * γ)) * M ^ 2 = M ^ (2 * (1 - κ)) * D ^ (2 * κ) := by
      have harg : -(2 * s_star * γ) = Real.log (M / D) * (-(2 * κ)) := by
        dsimp only [s_star, κ]; field_simp
      rw [harg, ← Real.rpow_def_of_pos hMD_pos, Real.div_rpow hMpos.le hDpos.le, div_eq_mul_inv,
        ← Real.rpow_neg hDpos.le, neg_neg, mul_right_comm, ← Real.rpow_two M, ← Real.rpow_add hMpos]
      congr 2; ring
    rw [hE1, hE2] at htr
    have hbase : A ≤ Real.sqrt (2 * C) * M ^ (1 - κ) * D ^ κ := by
      have hrew : (Real.sqrt (2 * C) * M ^ (1 - κ) * D ^ κ) ^ 2 =
          2 * C * (M ^ (2 * (1 - κ)) * D ^ (2 * κ)) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
          ← Real.rpow_two (M ^ (1 - κ)), ← Real.rpow_mul hMpos.le,
          ← Real.rpow_two (D ^ κ), ← Real.rpow_mul hDpos.le]
        ring_nf
      have hrhs_nn : 0 ≤ Real.sqrt (2 * C) * M ^ (1 - κ) * D ^ κ :=
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hMpos.le _))
          (Real.rpow_nonneg hDpos.le _)
      nlinarith
    exact hbase.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hMpos.le _))
      (Real.rpow_nonneg hDpos.le _))
  · have hMD_le : M / D ≤ Real.exp (s₀ * (α + γ)) := by
      rw [← Real.exp_log hMD_pos]
      exact (Real.exp_lt_exp.mpr ((div_lt_iff₀ (add_pos hα hγ)).mp (not_le.mp hs))).le
    have hpow : (M / D) ^ κ ≤ Real.exp (s₀ * γ) := by
      have h1 := Real.rpow_le_rpow hMD_pos.le hMD_le hκ_pos.le
      rw [← Real.exp_mul, show s₀ * (α + γ) * κ = s₀ * γ by dsimp only [κ]; field_simp] at h1
      exact h1
    have hM_eq : M = (M / D) ^ κ * M ^ (1 - κ) * D ^ κ := by
      have hDne : D ^ κ ≠ 0 := (Real.rpow_pos_of_pos hDpos κ).ne'
      rw [Real.div_rpow hMpos.le hDpos.le]
      calc M = M ^ (κ + (1 - κ)) := by rw [add_sub_cancel, Real.rpow_one]
        _ = M ^ κ * M ^ (1 - κ) := Real.rpow_add hMpos κ (1 - κ)
        _ = M ^ κ / D ^ κ * M ^ (1 - κ) * D ^ κ := by field_simp
    have hbase : A ≤ Real.exp (s₀ * γ) * M ^ (1 - κ) * D ^ κ := by
      calc A ≤ M := hAM
        _ = (M / D) ^ κ * M ^ (1 - κ) * D ^ κ := hM_eq
        _ ≤ Real.exp (s₀ * γ) * M ^ (1 - κ) * D ^ κ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hMpos.le _))
              (Real.rpow_nonneg hDpos.le _)
    exact hbase.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hMpos.le _))
      (Real.rpow_nonneg hDpos.le _))

end ExponentialTradeoff

/-! ### Parabolic Inverse Source Stability and Uniqueness -/

section InverseSourceStability

variable {n : ℕ}

private lemma integrableOn_sq_mul_carlemanWeight {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {d : EuclideanSpace ℝ (Fin n) → ℝ} {lam β t₀ s Φ_max : ℝ}
    (hΩ_open : IsOpen Ω) (hd : Continuous d) (hs : 0 ≤ s)
    (hΦ_max : ∀ x ∈ closure Ω, carlemanPhi d lam β t₀ x t₀ ≤ Φ_max)
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_meas : Measurable g) (hg_int : IntegrableOn (fun x ↦ g x ^ 2) Ω volume) :
    IntegrableOn (fun x ↦ g x ^ 2 * carlemanWeight d lam β t₀ s x t₀) Ω volume :=
  (hg_int.const_mul (Real.exp (2 * s * Φ_max))).mono'
    ((hg_meas.pow_const 2).mul
      ((continuous_carlemanWeight hd lam β t₀ s).comp
        (continuous_id.prodMk continuous_const)).measurable).aestronglyMeasurable
    ((ae_restrict_iff' hΩ_open.measurableSet).mpr (Eventually.of_forall fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (carlemanWeight_pos ..).le)]
      have hw : carlemanWeight d lam β t₀ s x t₀ ≤ Real.exp (2 * s * Φ_max) := by
        rw [carlemanWeight_apply]
        exact Real.exp_le_exp.mpr (by nlinarith [hΦ_max x (subset_closure hx)])
      linarith [mul_le_mul_of_nonneg_left hw (sq_nonneg (g x))]))

private lemma integral_bulk_source_weight_le {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {d : EuclideanSpace ℝ (Fin n) → ℝ} {lam β δ t₀ s M_R : ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {R_t z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {ρ : ℝ → ℝ}
    (hΩ_open : IsOpen Ω) (hd : Continuous d) (hlam : 0 ≤ lam) (hβ : 0 ≤ β)
    (hδ : 0 < δ) (hs : 0 ≤ s) (hf_meas : Measurable f)
    (hf_w_int : IntegrableOn (fun x ↦ f x ^ 2 * carlemanWeight d lam β t₀ s x t₀) Ω volume)
    (hR_meas : Measurable R_t)
    (hρ_int : IntervalIntegrable (fun t ↦ ρ t ^ 2) volume (t₀ - δ) (t₀ + δ))
    (hρ_bd : (∫ t in (t₀ - δ)..(t₀ + δ), ρ t ^ 2) ≤ M_R ^ 2)
    (hR_bd : ∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), |R_t (x, t)| ≤ ρ t)
    (hpde : ∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), parabolicLinearOp b c z x t = R_t (x, t) * f x) :
    (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Ω,
        parabolicLinearOp b c z x t ^ 2 * carlemanWeight d lam β t₀ s x t) ≤
      M_R ^ 2 * (∫ x in Ω, f x ^ 2 * carlemanWeight d lam β t₀ s x t₀) := by
  have hab : t₀ - δ ≤ t₀ + δ := by linarith
  have hw_cont := continuous_carlemanWeight hd lam β t₀ s
  have hw_le_t₀ : ∀ x t, carlemanWeight d lam β t₀ s x t ≤ carlemanWeight d lam β t₀ s x t₀ :=
    fun x t ↦ by
      rw [carlemanWeight_apply, carlemanWeight_apply]
      exact Real.exp_le_exp.mpr
        (by nlinarith [carlemanPhi_le_at_center (d := d) (t₀ := t₀) hlam hβ x t])
  have hpt : ∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      (R_t (x, t) * f x) ^ 2 * carlemanWeight d lam β t₀ s x t ≤
        ρ t ^ 2 * (f x ^ 2 * carlemanWeight d lam β t₀ s x t₀) := fun x hx t ht ↦ by
    have hR2 : R_t (x, t) ^ 2 ≤ ρ t ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hR_bd x hx t ht) 2
    have h1 : (R_t (x, t) * f x) ^ 2 ≤ ρ t ^ 2 * f x ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right hR2 (sq_nonneg _)
    linarith [mul_le_mul h1 (hw_le_t₀ x t) (carlemanWeight_pos ..).le (by positivity)]
  have hρ_Ioc : IntegrableOn (fun t ↦ ρ t ^ 2) (Ioc (t₀ - δ) (t₀ + δ)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hρ_int
  have hP_t_int : IntervalIntegrable (fun t ↦ ∫ x in Ω,
      parabolicLinearOp b c z x t ^ 2 * carlemanWeight d lam β t₀ s x t)
      volume (t₀ - δ) (t₀ + δ) := by
    have hRf_prod : Integrable (Function.uncurry fun t x ↦
        (R_t (x, t) * f x) ^ 2 * carlemanWeight d lam β t₀ s x t)
        ((volume.restrict (Ioc (t₀ - δ) (t₀ + δ))).prod (volume.restrict Ω)) := by
      have hdom : Integrable (Function.uncurry fun t x ↦
          ρ t ^ 2 * (f x ^ 2 * carlemanWeight d lam β t₀ s x t₀))
          ((volume.restrict (Ioc (t₀ - δ) (t₀ + δ))).prod (volume.restrict Ω)) :=
        hρ_Ioc.mul_prod hf_w_int
      rw [Measure.prod_restrict] at hdom ⊢
      refine hdom.mono'
        ((((hR_meas.comp measurable_swap).mul (hf_meas.comp measurable_snd)).pow_const 2).mul
          (hw_cont.measurable.comp measurable_swap)).aestronglyMeasurable
        ((ae_restrict_iff' (measurableSet_Ioc.prod hΩ_open.measurableSet)).mpr
          (Eventually.of_forall fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ by
            dsimp only [Function.uncurry]
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
              (carlemanWeight_pos d lam β t₀ s x t).le)]
            exact hpt x hx t (Ioc_subset_Icc_self ht)))
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (hRf_prod.integral_prod_left.congr ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Eventually.of_forall fun t ht ↦
          setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦ by
            dsimp only [Function.uncurry]
            rw [hpde x hx t (Ioc_subset_Icc_self ht)])))
  have hspatial : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      (∫ x in Ω, parabolicLinearOp b c z x t ^ 2 * carlemanWeight d lam β t₀ s x t) ≤
        ρ t ^ 2 * (∫ x in Ω, f x ^ 2 * carlemanWeight d lam β t₀ s x t₀) := fun t ht ↦ by
    rw [setIntegral_congr_fun hΩ_open.measurableSet (fun x hx ↦ by rw [hpde x hx t ht]),
      ← integral_const_mul]
    refine setIntegral_mono_on
      ((hf_w_int.const_mul (ρ t ^ 2)).mono'
        ((((hR_meas.comp (measurable_id.prodMk measurable_const)).mul hf_meas).pow_const 2).mul
          (hw_cont.comp (continuous_id.prodMk continuous_const)).measurable).aestronglyMeasurable
        ((ae_restrict_iff' hΩ_open.measurableSet).mpr (Eventually.of_forall fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
            (carlemanWeight_pos d lam β t₀ s x t).le)]
          exact hpt x hx t ht)))
      (hf_w_int.const_mul (ρ t ^ 2)) hΩ_open.measurableSet fun x hx ↦ hpt x hx t ht
  have hle := intervalIntegral.integral_mono_on hab hP_t_int (hρ_int.mul_const _) hspatial
  rw [intervalIntegral.integral_mul_const] at hle
  have hIf_nn : 0 ≤ ∫ x in Ω, f x ^ 2 * carlemanWeight d lam β t₀ s x t₀ :=
    setIntegral_nonneg_of_ae (Eventually.of_forall fun x ↦ by
      have := carlemanWeight_pos d lam β t₀ s x t₀; positivity)
  exact hle.trans (mul_le_mul_of_nonneg_right hρ_bd hIf_nn)

private lemma integral_bdry_weight_le {Ω Γ : Set (EuclideanSpace ℝ (Fin n))}
    {D : GaussGreenBundle n} {d : EuclideanSpace ℝ (Fin n) → ℝ}
    {lam β δ t₀ s Φ_max : ℝ} {z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hGG : IsGaussGreenBoundaryDomain Ω D)
    (hΓ_sub : Γ ⊆ frontier Ω) (hΓ_meas : MeasurableSet Γ)
    (hd : Continuous d) (hlam : 0 ≤ lam) (hβ : 0 ≤ β) (hδ : 0 < δ) (hs : 0 ≤ s)
    (hΦ_max : ∀ x ∈ closure Ω, carlemanPhi d lam β t₀ x t₀ ≤ Φ_max) (hz : ContDiff ℝ 2 z) :
    (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Γ,
        ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 *
          carlemanWeight d lam β t₀ s x t ∂D.boundaryMeasure) ≤
      Real.exp (2 * s * Φ_max) * (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Γ,
        ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 ∂D.boundaryMeasure) := by
  obtain ⟨_, _, _, hfin_bd, _, hmeas_ν, hunit_ν, _⟩ := isGaussGreenBoundaryDomain_iff.mp hGG
  have hab : t₀ - δ ≤ t₀ + δ := by linarith
  have hw_cont := continuous_carlemanWeight hd lam β t₀ s
  have hgz_cont := (contDiff_gradient_space (m := 1) hz (by norm_num)).continuous
  have hw_le_max : ∀ x ∈ closure Ω, ∀ t : ℝ,
      carlemanWeight d lam β t₀ s x t ≤ Real.exp (2 * s * Φ_max) := fun x hx t ↦ by
    rw [carlemanWeight_apply]
    exact Real.exp_le_exp.mpr (by
      have := (carlemanPhi_le_at_center (d := d) (t₀ := t₀) hlam hβ x t).trans (hΦ_max x hx)
      nlinarith)
  obtain ⟨M_g, _, hMg_bd⟩ := exists_nonneg_bound_compact
    (hΩ_bdd.isCompact_closure.prod isCompact_Icc) (hgz_cont.norm.pow 2)
  have hΓ_dom0 : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ x ∈ Γ,
      ‖⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2‖ ≤ M_g := fun t ht x hxΓ ↦ by
    have hxfr := hΓ_sub hxΓ
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : |⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ| ≤
        ‖gradient (fun y ↦ z (y, t)) x‖ := by
      simpa [hunit_ν x hxfr] using
        abs_real_inner_le_norm (gradient (fun y ↦ z (y, t)) x) (D.outwardNormal x)
    have h2 : ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 ≤
        ‖gradient (fun y ↦ z (y, t)) x‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    exact h2.trans (by
      have hbd := hMg_bd ⟨x, t⟩ ⟨frontier_subset_closure hxfr, ht⟩
      dsimp only [Pi.pow_apply] at hbd
      rwa [abs_of_nonneg (sq_nonneg ‖gradient (fun y ↦ z (y, t)) x‖)] at hbd)
  have hΓ_domw : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ x ∈ Γ,
      ‖⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 *
        carlemanWeight d lam β t₀ s x t‖ ≤ M_g * Real.exp (2 * s * Φ_max) := fun t ht x hxΓ ↦ by
    rw [norm_mul, Real.norm_eq_abs (carlemanWeight d lam β t₀ s x t),
      abs_of_pos (carlemanWeight_pos ..)]
    exact mul_le_mul (hΓ_dom0 t ht x hxΓ) (hw_le_max x (frontier_subset_closure (hΓ_sub hxΓ)) t)
      (carlemanWeight_pos ..).le ((norm_nonneg _).trans (hΓ_dom0 t ht x hxΓ))
  have hmeas0 : ∀ t, Measurable (fun x ↦
      ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2) := fun t ↦
    (continuous_inner.measurable.comp
      ((hgz_cont.comp (continuous_id.prodMk continuous_const)).measurable.prodMk
        hmeas_ν)).pow_const 2
  have hΓ0_int : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), IntegrableOn (fun x ↦
      ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2) Γ D.boundaryMeasure := fun t ht ↦
    (integrableOn_const (hs := measure_ne_top D.boundaryMeasure Γ) (C := M_g)).mono'
      (hmeas0 t).aestronglyMeasurable
      ((ae_restrict_iff' hΓ_meas).mpr (Eventually.of_forall (hΓ_dom0 t ht)))
  have hΓw_int : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), IntegrableOn (fun x ↦
      ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 *
        carlemanWeight d lam β t₀ s x t) Γ D.boundaryMeasure := fun t ht ↦
    (integrableOn_const (hs := measure_ne_top D.boundaryMeasure Γ)
      (C := M_g * Real.exp (2 * s * Φ_max))).mono'
      ((hmeas0 t).mul
        (hw_cont.comp (continuous_id.prodMk continuous_const)).measurable).aestronglyMeasurable
      ((ae_restrict_iff' hΓ_meas).mpr (Eventually.of_forall (hΓ_domw t ht)))
  have : IsFiniteMeasure (D.boundaryMeasure.restrict Γ) := inferInstance
  have hΓ0_cont : ContinuousOn (fun t ↦ ∫ x in Γ,
      ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 ∂D.boundaryMeasure)
      (Icc (t₀ - δ) (t₀ + δ)) :=
    continuousOn_of_dominated (bound := fun _ ↦ M_g)
      (fun t _ ↦ (hmeas0 t).aestronglyMeasurable)
      (fun t ht ↦ (ae_restrict_iff' hΓ_meas).mpr (Eventually.of_forall (hΓ_dom0 t ht)))
      (integrable_const M_g)
      (Eventually.of_forall fun x ↦
        (((hgz_cont.comp (continuous_const.prodMk continuous_id)).inner continuous_const).pow
          2).continuousOn)
  have hΓw_cont : ContinuousOn (fun t ↦ ∫ x in Γ,
      ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 *
        carlemanWeight d lam β t₀ s x t ∂D.boundaryMeasure) (Icc (t₀ - δ) (t₀ + δ)) :=
    continuousOn_of_dominated (bound := fun _ ↦ M_g * Real.exp (2 * s * Φ_max))
      (fun t _ ↦ ((hmeas0 t).mul
        (hw_cont.comp (continuous_id.prodMk continuous_const)).measurable).aestronglyMeasurable)
      (fun t ht ↦ (ae_restrict_iff' hΓ_meas).mpr (Eventually.of_forall (hΓ_domw t ht)))
      (integrable_const _)
      (Eventually.of_forall fun x ↦
        ((((hgz_cont.comp (continuous_const.prodMk continuous_id)).inner continuous_const).pow 2)
          |>.mul (hw_cont.comp (continuous_const.prodMk continuous_id))).continuousOn)
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab
    (hΓw_cont.intervalIntegrable_of_Icc (μ := volume) hab)
    ((hΓ0_cont.intervalIntegrable_of_Icc (μ := volume) hab).const_mul _) fun t ht ↦ ?_
  rw [← integral_const_mul]
  refine setIntegral_mono_on (hΓw_int t ht) ((hΓ0_int t ht).const_mul _) hΓ_meas fun x hxΓ ↦ ?_
  have hle := mul_le_mul_of_nonneg_left
    (hw_le_max x (frontier_subset_closure (hΓ_sub hxΓ)) t)
    (sq_nonneg ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ)
  linarith

private lemma weighted_source_algebra {r₀ C_bk C' s M_R E_max E_end If Iz J IΓ Ig E1 E2 : ℝ}
    (hr₀ : 0 < r₀) (hC_bk : 0 < C_bk) (hC' : 0 < C') (hs1 : 1 ≤ s)
    (hEmax : 0 ≤ E_max) (hEend : 0 ≤ E_end)
    (hIf : 0 ≤ If) (hIΓ : 0 ≤ IΓ) (hIg : 0 ≤ Ig) (hE1 : 0 ≤ E1) (hE2 : 0 ≤ E2)
    (hs_abs : 4 * C_bk * C' * M_R ^ 2 / r₀ ^ 2 ≤ s)
    (hstep1 : r₀ ^ 2 * If ≤ 2 * Iz + 2 * E_max * Ig)
    (hslice : Iz ≤ E_end * E1 + (C_bk / s) * J)
    (hcar : J ≤ C' * (M_R ^ 2 * If) + C' * s * (E_max * IΓ) +
      C' * (1 + s ^ 2) * E_end * (E1 + E2)) :
    If ≤ ((2 / r₀ ^ 2) * (2 + 2 * C_bk * C')) *
      (E_max * (IΓ + Ig) + (1 + s) * E_end * (E1 + E2)) := by
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  have hJ_le := mul_le_mul_of_nonneg_left hcar (by positivity : 0 ≤ 2 * C_bk / s)
  have hslice2 : 2 * Iz ≤ 2 * (E_end * E1) + (2 * C_bk / s) * J := by
    have h2 := mul_le_mul_of_nonneg_left hslice (by positivity : (0 : ℝ) ≤ 2)
    have hrew : 2 * (C_bk / s * J) = (2 * C_bk / s) * J := by ring
    linarith
  have habs : (2 * C_bk / s) * (C' * (M_R ^ 2 * If)) ≤ (r₀ ^ 2 / 2) * If := by
    have h1 : 4 * C_bk * C' * M_R ^ 2 ≤ s * r₀ ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos hr₀)).mp hs_abs
    have hcoeff : (2 * C_bk / s) * (C' * M_R ^ 2) ≤ r₀ ^ 2 / 2 := by
      have hrew : (2 * C_bk / s) * (C' * M_R ^ 2) = (2 * C_bk * C' * M_R ^ 2) / s :=
        by ring
      rw [hrew, div_le_div_iff₀ hs_pos two_pos]; linarith
    linarith [mul_le_mul_of_nonneg_right hcoeff hIf]
  have hbd_eq : (2 * C_bk / s) * (C' * s * (E_max * IΓ)) = 2 * C_bk * C' * (E_max * IΓ) := by
    field_simp
  have hend_le : (2 * C_bk / s) * (C' * (1 + s ^ 2) * E_end * (E1 + E2)) ≤
      2 * C_bk * C' * ((1 + s) * E_end * (E1 + E2)) := by
    have h1 : (1 + s ^ 2) / s ≤ 1 + s := (div_le_iff₀ hs_pos).mpr (by nlinarith)
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity :
      0 ≤ 2 * C_bk * C')) (by positivity : 0 ≤ E_end * (E1 + E2))
    have hrew : (2 * C_bk / s) * (C' * (1 + s ^ 2) * E_end * (E1 + E2)) =
        2 * C_bk * C' * ((1 + s ^ 2) / s) * (E_end * (E1 + E2)) := by ring
    linarith
  have hslice_end : 2 * (E_end * E1) ≤ 2 * ((1 + s) * E_end * (E1 + E2)) := by
    have := mul_le_mul_of_nonneg_left (by nlinarith : E1 ≤ (1 + s) * (E1 + E2))
      (by positivity : 0 ≤ 2 * E_end)
    linarith
  have hKΓ := mul_le_mul_of_nonneg_right (by linarith : 2 * C_bk * C' ≤ 2 + 2 * C_bk * C')
    (mul_nonneg hEmax hIΓ)
  have hKg := mul_le_mul_of_nonneg_right (by nlinarith : 2 ≤ 2 + 2 * C_bk * C')
    (mul_nonneg hEmax hIg)
  have hdist : (2 * C_bk / s) * (C' * (M_R ^ 2 * If) + C' * s * (E_max * IΓ) +
        C' * (1 + s ^ 2) * E_end * (E1 + E2)) =
      (2 * C_bk / s) * (C' * (M_R ^ 2 * If)) +
      (2 * C_bk / s) * (C' * s * (E_max * IΓ)) +
      (2 * C_bk / s) * (C' * (1 + s ^ 2) * E_end * (E1 + E2)) := by ring
  have hcomb : (r₀ ^ 2 / 2) * If ≤ (2 + 2 * C_bk * C') *
      (E_max * (IΓ + Ig) + (1 + s) * E_end * (E1 + E2)) := by linarith
  have hfinal := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 2 / r₀ ^ 2)
  have hlhs : (2 / r₀ ^ 2) * ((r₀ ^ 2 / 2) * If) = If := by field_simp
  linarith

/-- **Weighted Bukhgeim--Klibanov inverse source estimate.**
Under the geometric and coefficient hypotheses of `parabolic_carleman_estimate_perturbed` with
$\beta \ge 0$, if $L_{b,c} z = R_t f$ on $\Omega \times [t_0 - \delta, t_0 + \delta]$ with an
$L^2_t$ envelope $|R_t(x, t)| \le \rho(t)$ satisfying
$\int_{t_0 - \delta}^{t_0 + \delta} \rho(t)^2\,dt \le M_R^2$ and
$r_0 |f(x)| \le |z(x, t_0)| + |g_0(x)|$ ($r_0 > 0$), then for all $\lambda \ge \lambda_0$ and all
sufficiently large $s \ge s_2$,
$$
\int_\Omega f(x)^2 w(x, t_0)\,dx
\le C_w \Bigl(e^{2 s \Phi_{\max}} \Bigl(\int_{t_0-\delta}^{t_0+\delta} \int_\Gamma
    (\partial_\nu z)^2\,d\sigma\,dt + \int_\Omega g_0^2\,dx\Bigr)
  + (1 + s) e^{2 s \Phi_{\mathrm{end}}}
    \bigl(\mathcal{E}_1(z, \Omega, t_0 - \delta)
      + \mathcal{E}_1(z, \Omega, t_0 + \delta)\bigr)\Bigr).
$$ -/
theorem parabolic_inverse_source_weighted_bound
    {Ω Γ : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    {d : EuclideanSpace ℝ (Fin n) → ℝ} {c_d β δ t₀ B C₀ M_R r₀ : ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hGG : IsGaussGreenBoundaryDomain Ω D)
    (hΓ_sub : Γ ⊆ frontier Ω) (hΓ_meas : MeasurableSet Γ)
    (hd : ContDiff ℝ 4 d)
    (hc_d : 0 < c_d) (hgrad_d : ∀ x ∈ closure Ω, c_d ≤ ‖gradient d x‖)
    (hΓ_sign : ∀ x ∈ frontier Ω \ Γ, ⟪gradient d x, D.outwardNormal x⟫_ℝ ≤ 0)
    (hβ : 0 ≤ β) (hδ : 0 < δ)
    (hb_meas : Measurable b) (hc_meas : Measurable c)
    (hb_bd : ∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ‖b (x, t)‖ ≤ B)
    (hc_bd : ∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), |c (x, t)| ≤ C₀)
    (hr₀ : 0 < r₀) :
    ∃ lam₀ > 0, ∀ lam ≥ lam₀, ∃ s₂ ≥ (1 : ℝ), ∃ C_w > 0, ∀ s ≥ s₂,
      ∀ Φ_end Φ_max : ℝ,
        (∀ x ∈ closure Ω, carlemanPhi d lam β t₀ x (t₀ + δ) ≤ Φ_end) →
        (∀ x ∈ closure Ω, carlemanPhi d lam β t₀ x t₀ ≤ Φ_max) →
      ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ)
        (R_t : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
        (ρ : ℝ → ℝ)
        (g₀ : EuclideanSpace ℝ (Fin n) → ℝ)
        (z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ),
        Measurable f → IntegrableOn (fun x ↦ f x ^ 2) Ω volume →
        Measurable R_t →
        IntervalIntegrable (fun t ↦ ρ t ^ 2) volume (t₀ - δ) (t₀ + δ) →
        (∫ t in (t₀ - δ)..(t₀ + δ), ρ t ^ 2) ≤ M_R ^ 2 →
        (∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), |R_t (x, t)| ≤ ρ t) →
        Measurable g₀ → IntegrableOn (fun x ↦ g₀ x ^ 2) Ω volume →
        ContDiff ℝ 2 z →
        (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ x ∈ frontier Ω,
          z (x, t) = 0 ∧
            gradient (fun y ↦ z (y, t)) x =
              ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ • D.outwardNormal x) →
        (∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), parabolicLinearOp b c z x t = R_t (x, t) * f x) →
        (∀ x ∈ Ω, r₀ * |f x| ≤ |z (x, t₀)| + |g₀ x|) →
        (∫ x in Ω, f x ^ 2 * carlemanWeight d lam β t₀ s x t₀) ≤
          C_w * (Real.exp (2 * s * Φ_max) *
              ((∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Γ,
                  ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 ∂D.boundaryMeasure) +
                (∫ x in Ω, g₀ x ^ 2)) +
            (1 + s) * Real.exp (2 * s * Φ_end) *
              (carlemanSliceEnergy z Ω (t₀ - δ) + carlemanSliceEnergy z Ω (t₀ + δ))) := by
  obtain ⟨lam₀, hlam₀, hcar_all⟩ := parabolic_carleman_estimate_perturbed hΩ_open hΩ_bdd hGG hΓ_sub
    hΓ_meas hd hc_d hgrad_d hΓ_sign hδ hb_meas hc_meas hb_bd hc_bd
  refine ⟨lam₀, hlam₀, fun lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le hlam₀ hlam
  obtain ⟨s₁, _, C', hC', hcar⟩ := hcar_all lam hlam
  obtain ⟨C_bk, hC_bk, hslice⟩ := integral_sq_mul_carlemanWeight_slice_le (lam := lam) (β := β)
    (t₀ := t₀) hΩ_open hΩ_bdd hd.continuous hδ
  let s₂ : ℝ := max s₁ (max 1 (4 * C_bk * C' * M_R ^ 2 / r₀ ^ 2))
  have hs₂_ge1 : 1 ≤ s₂ := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨s₂, hs₂_ge1, (2 / r₀ ^ 2) * (2 + 2 * C_bk * C'), by positivity,
    fun s hs Φ_end Φ_max hΦ_end hΦ_max f R_t ρ g₀ z hf_meas hf_int hR_meas hρ_int hρ_bd hR_bd
      hg₀_meas hg₀_int hz hz_bd hpde hinit ↦ ?_⟩
  have hs1 : 1 ≤ s := hs₂_ge1.trans hs
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  have hab : t₀ - δ ≤ t₀ + δ := by linarith
  have hw_cont := continuous_carlemanWeight hd.continuous lam β t₀ s
  have hf_w_int := integrableOn_sq_mul_carlemanWeight hΩ_open hd.continuous hs_pos.le hΦ_max
    hf_meas hf_int
  have hg₀_w_int := integrableOn_sq_mul_carlemanWeight hΩ_open hd.continuous hs_pos.le hΦ_max
    hg₀_meas hg₀_int
  have hz_w_int : IntegrableOn (fun x ↦ z (x, t₀) ^ 2 * carlemanWeight d lam β t₀ s x t₀)
      Ω volume := slice_integrableOn_cont hΩ_bdd ((hz.continuous.pow 2).mul hw_cont) t₀
  have hstep1 : r₀ ^ 2 * (∫ x in Ω, f x ^ 2 * carlemanWeight d lam β t₀ s x t₀) ≤
      2 * (∫ x in Ω, z (x, t₀) ^ 2 * carlemanWeight d lam β t₀ s x t₀) +
        2 * Real.exp (2 * s * Φ_max) * (∫ x in Ω, g₀ x ^ 2) := by
    have hmono := setIntegral_mono_on (hf_w_int.const_mul (r₀ ^ 2))
      ((hz_w_int.const_mul 2).add (hg₀_w_int.const_mul 2)) hΩ_open.measurableSet fun x hx ↦ by
      have h1 : (r₀ * |f x|) ^ 2 ≤ (|z (x, t₀)| + |g₀ x|) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (hinit x hx) 2
      rw [mul_pow, sq_abs] at h1
      have h2 : r₀ ^ 2 * f x ^ 2 ≤ 2 * z (x, t₀) ^ 2 + 2 * g₀ x ^ 2 := by
        nlinarith [sq_nonneg (|z (x, t₀)| - |g₀ x|), sq_abs (z (x, t₀)), sq_abs (g₀ x)]
      have := mul_le_mul_of_nonneg_right h2 (carlemanWeight_pos d lam β t₀ s x t₀).le
      dsimp only [Pi.add_apply]; linarith
    dsimp only [Pi.add_apply] at hmono
    rw [integral_const_mul, integral_add (hz_w_int.const_mul 2) (hg₀_w_int.const_mul 2),
      integral_const_mul, integral_const_mul] at hmono
    have hg₀_le : (∫ x in Ω, g₀ x ^ 2 * carlemanWeight d lam β t₀ s x t₀) ≤
        Real.exp (2 * s * Φ_max) * (∫ x in Ω, g₀ x ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hg₀_w_int (hg₀_int.const_mul _) hΩ_open.measurableSet fun x hx ↦ ?_
      have hw : carlemanWeight d lam β t₀ s x t₀ ≤ Real.exp (2 * s * Φ_max) := by
        rw [carlemanWeight_apply]
        exact Real.exp_le_exp.mpr (by nlinarith [hΦ_max x (subset_closure hx)])
      linarith [mul_le_mul_of_nonneg_left hw (sq_nonneg (g₀ x))]
    linarith
  have hbulk_le := integral_bulk_source_weight_le hΩ_open hd.continuous hlam_pos.le hβ hδ
    hs_pos.le hf_meas hf_w_int hR_meas hρ_int hρ_bd hR_bd hpde
  have hΓ_le := integral_bdry_weight_le hΩ_bdd hGG hΓ_sub hΓ_meas hd.continuous hlam_pos.le hβ hδ
    hs_pos.le hΦ_max hz
  have hcar_s := hcar s ((le_max_left _ _).trans hs) Φ_end hΦ_end z hz hz_bd
  have hcar_comb : (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Ω,
        ((1 / s) * (deriv (fun τ ↦ z (x, τ)) t ^ 2 + Δ (fun y ↦ z (y, t)) x ^ 2) +
          s * ‖gradient (fun y ↦ z (y, t)) x‖ ^ 2 + s ^ 3 * z (x, t) ^ 2) *
        carlemanWeight d lam β t₀ s x t) ≤
      C' * (M_R ^ 2 * (∫ x in Ω, f x ^ 2 * carlemanWeight d lam β t₀ s x t₀)) +
        C' * s * (Real.exp (2 * s * Φ_max) * (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Γ,
          ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 ∂D.boundaryMeasure)) +
        C' * (1 + s ^ 2) * Real.exp (2 * s * Φ_end) *
          (carlemanSliceEnergy z Ω (t₀ - δ) + carlemanSliceEnergy z Ω (t₀ + δ)) := by
    have h1 := mul_le_mul_of_nonneg_left hbulk_le hC'.le
    have h2 := mul_le_mul_of_nonneg_left hΓ_le (by positivity : 0 ≤ C' * s)
    linarith only [hcar_s, h1, h2]
  exact weighted_source_algebra hr₀ hC_bk hC' hs1 (Real.exp_pos _).le (Real.exp_pos _).le
    (setIntegral_nonneg_of_ae (Eventually.of_forall fun x ↦ by
      have := carlemanWeight_pos d lam β t₀ s x t₀; positivity))
    (intervalIntegral.integral_nonneg hab fun _ _ ↦
      setIntegral_nonneg_of_ae (Eventually.of_forall fun _ ↦ sq_nonneg _))
    (setIntegral_nonneg_of_ae (Eventually.of_forall fun _ ↦ sq_nonneg _))
    (carlemanSliceEnergy_nonneg ..) (carlemanSliceEnergy_nonneg ..)
    (((le_max_right _ _).trans (le_max_right _ _)).trans hs)
    hstep1 (hslice s hs1 Φ_end hΦ_end z hz) hcar_comb

/-- **Conditional H\"older stability for the parabolic inverse source problem.**
On any bounded open Gauss--Green domain $\Omega \subset \mathbb{R}^n$ with Carleman geometry
$(d, c_d, \beta, \delta)$ ($\beta \ge 0$, $\delta > 0$) and measurable subdomain
$\Omega_0 \subseteq \Omega$, for every $\lambda \ge \lambda_0$ and level-set bounds
$\Phi_{\mathrm{end}} < \Phi_0 \le \Phi_{\max}$ satisfying $\varphi(x, t_0 + \delta) <
\Phi_{\mathrm{end}}$ on $\overline{\Omega}$, $\Phi_0 \le \varphi(x, t_0)$ on $\Omega_0$, and
$\varphi(x, t_0) \le \Phi_{\max}$ on $\overline{\Omega}$, there exists $C_{\mathrm{stab}} > 0$
(independent of $f, R_t, \rho, g_0, z, M, D_\Gamma, D_0$) such that with
$\kappa = (\Phi_0 - \Phi_{\mathrm{end}}) / (\Phi_{\max} - \Phi_{\mathrm{end}}) \in (0, 1]$,
$$
\Bigl(\int_{\Omega_0} f(x)^2\,dx\Bigr)^{1/2}
\le C_{\mathrm{stab}}\, M^{1 - \kappa}\, (D_\Gamma + D_0)^{\kappa}.
$$ -/
theorem parabolic_inverse_source_holder_stability
    {Ω Ω₀ Γ : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    {d : EuclideanSpace ℝ (Fin n) → ℝ} {c_d β δ t₀ B C₀ M_R r₀ : ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hGG : IsGaussGreenBoundaryDomain Ω D)
    (hΓ_sub : Γ ⊆ frontier Ω) (hΓ_meas : MeasurableSet Γ)
    (hΩ₀_sub : Ω₀ ⊆ Ω) (hΩ₀_meas : MeasurableSet Ω₀)
    (hd : ContDiff ℝ 4 d)
    (hc_d : 0 < c_d) (hgrad_d : ∀ x ∈ closure Ω, c_d ≤ ‖gradient d x‖)
    (hΓ_sign : ∀ x ∈ frontier Ω \ Γ, ⟪gradient d x, D.outwardNormal x⟫_ℝ ≤ 0)
    (hβ : 0 ≤ β) (hδ : 0 < δ)
    (hb_meas : Measurable b) (hc_meas : Measurable c)
    (hb_bd : ∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ‖b (x, t)‖ ≤ B)
    (hc_bd : ∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), |c (x, t)| ≤ C₀)
    (hr₀ : 0 < r₀) :
    ∃ lam₀ > 0, ∀ lam ≥ lam₀,
      ∀ Φ_end Φ₀ Φ_max : ℝ, Φ_end < Φ₀ → Φ₀ ≤ Φ_max →
        (∀ x ∈ Ω₀, Φ₀ ≤ carlemanPhi d lam β t₀ x t₀) →
        (∀ x ∈ closure Ω, carlemanPhi d lam β t₀ x (t₀ + δ) < Φ_end) →
        (∀ x ∈ closure Ω, carlemanPhi d lam β t₀ x t₀ ≤ Φ_max) →
      ∃ C_stab > 0,
        ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ)
          (R_t : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
          (ρ : ℝ → ℝ)
          (g₀ : EuclideanSpace ℝ (Fin n) → ℝ)
          (z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
          (M D_Γ D₀ : ℝ),
          0 ≤ M → 0 ≤ D_Γ → 0 ≤ D₀ →
          Measurable f → IntegrableOn (fun x ↦ f x ^ 2) Ω volume →
          Measurable R_t →
          IntervalIntegrable (fun t ↦ ρ t ^ 2) volume (t₀ - δ) (t₀ + δ) →
          (∫ t in (t₀ - δ)..(t₀ + δ), ρ t ^ 2) ≤ M_R ^ 2 →
          (∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), |R_t (x, t)| ≤ ρ t) →
          Measurable g₀ → IntegrableOn (fun x ↦ g₀ x ^ 2) Ω volume →
          (∫ x in Ω, g₀ x ^ 2) ≤ D₀ ^ 2 →
          ContDiff ℝ 2 z →
          (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ x ∈ frontier Ω,
            z (x, t) = 0 ∧
              gradient (fun y ↦ z (y, t)) x =
                ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ • D.outwardNormal x) →
          (∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
            parabolicLinearOp b c z x t = R_t (x, t) * f x) →
          (∀ x ∈ Ω, r₀ * |f x| ≤ |z (x, t₀)| + |g₀ x|) →
          carlemanSliceEnergy z Ω (t₀ - δ) + carlemanSliceEnergy z Ω (t₀ + δ) ≤ M ^ 2 →
          (∫ x in Ω₀, f x ^ 2) ≤ M ^ 2 →
          (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Γ,
            ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 ∂D.boundaryMeasure) ≤
              D_Γ ^ 2 →
          Real.sqrt (∫ x in Ω₀, f x ^ 2) ≤
            C_stab * M ^ (1 - (Φ₀ - Φ_end) / (Φ_max - Φ_end)) *
              (D_Γ + D₀) ^ ((Φ₀ - Φ_end) / (Φ_max - Φ_end)) := by
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ_ne
  · refine ⟨1, zero_lt_one, fun _ _ _ _ _ _ _ _ _ _ ↦ ⟨1, zero_lt_one,
      fun _ _ _ _ _ M D_Γ D₀ hM hDΓ hD₀ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ ?_⟩⟩
    rw [eq_empty_of_subset hΩ₀_sub rfl, setIntegral_empty, Real.sqrt_zero]
    exact mul_nonneg (mul_nonneg zero_le_one (Real.rpow_nonneg hM _))
      (Real.rpow_nonneg (add_nonneg hDΓ hD₀) _)
  obtain ⟨lam₀, hlam₀, hweighted_all⟩ := parabolic_inverse_source_weighted_bound (M_R := M_R)
    hΩ_open hΩ_bdd hGG hΓ_sub hΓ_meas hd hc_d hgrad_d hΓ_sign hβ hδ hb_meas hc_meas hb_bd hc_bd hr₀
  refine ⟨lam₀, hlam₀, fun lam hlam Φ_end Φ₀ Φ_max hΦ_lt hΦ_le hΦ₀ hΦ_end_strict hΦ_max ↦ ?_⟩
  obtain ⟨s₂, hs₂_ge1, C_w, hC_w, hweighted⟩ := hweighted_all lam hlam
  obtain ⟨x_max, hx_max_mem, hx_max⟩ := hΩ_bdd.isCompact_closure.exists_isMaxOn
    (hΩ_ne.mono subset_closure) ((contDiff_carlemanPhi hd lam β t₀).continuous.comp
      (continuous_id.prodMk continuous_const)).continuousOn
  let Φ_end_act : ℝ := carlemanPhi d lam β t₀ x_max (t₀ + δ)
  have hε_pos : 0 < Φ_end - Φ_end_act := sub_pos.mpr (hΦ_end_strict x_max hx_max_mem)
  let C_poly : ℝ := 1 + 1 / (2 * (Φ_end - Φ_end_act))
  have hC_poly_ge1 : 1 ≤ C_poly := by
    dsimp only [C_poly]; linarith [div_pos one_pos (mul_pos two_pos hε_pos)]
  let C_tr : ℝ := C_w * C_poly
  have hC_tr_pos : 0 < C_tr := mul_pos hC_w (lt_of_lt_of_le zero_lt_one hC_poly_ge1)
  have hγ_pos : 0 < Φ₀ - Φ_end := sub_pos.mpr hΦ_lt
  have hpoly_abs : ∀ s ≥ (1 : ℝ),
      (1 + s) * Real.exp (2 * s * Φ_end_act) ≤ C_poly * Real.exp (2 * s * Φ_end) := fun s hs1 ↦ by
    have h1 : 1 + 2 * s * (Φ_end - Φ_end_act) ≤ Real.exp (2 * s * (Φ_end - Φ_end_act)) := by
      linarith [Real.add_one_le_exp (2 * s * (Φ_end - Φ_end_act))]
    have h2 : 1 + s ≤ C_poly * Real.exp (2 * s * (Φ_end - Φ_end_act)) := by
      have hrew : C_poly * (1 + 2 * s * (Φ_end - Φ_end_act)) =
          1 + s + 1 / (2 * (Φ_end - Φ_end_act)) + 2 * s * (Φ_end - Φ_end_act) := by
        dsimp only [C_poly]; field_simp; ring
      have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
      have hC1 : 1 + s ≤ C_poly * (1 + 2 * s * (Φ_end - Φ_end_act)) := by
        have : 0 ≤ 1 / (2 * (Φ_end - Φ_end_act)) + 2 * s * (Φ_end - Φ_end_act) := by positivity
        linarith
      exact hC1.trans (mul_le_mul_of_nonneg_left h1 (lt_of_lt_of_le zero_lt_one hC_poly_ge1).le)
    have hexp_eq : Real.exp (2 * s * (Φ_end - Φ_end_act)) * Real.exp (2 * s * Φ_end_act) =
        Real.exp (2 * s * Φ_end) := by rw [← Real.exp_add]; congr 1; ring
    calc (1 + s) * Real.exp (2 * s * Φ_end_act)
        ≤ C_poly * Real.exp (2 * s * (Φ_end - Φ_end_act)) * Real.exp (2 * s * Φ_end_act) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos (2 * s * Φ_end_act)).le
      _ = C_poly * (Real.exp (2 * s * (Φ_end - Φ_end_act)) * Real.exp (2 * s * Φ_end_act)) :=
          mul_assoc _ _ _
      _ = C_poly * Real.exp (2 * s * Φ_end) := by rw [hexp_eq]
  let C_stab : ℝ := max (Real.sqrt (2 * C_tr)) (Real.exp (s₂ * (Φ₀ - Φ_end)))
  refine ⟨C_stab, lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _),
    fun f R_t ρ g₀ z M D_Γ D₀ hM hDΓ hD₀ hf_meas hf_int hR_meas hρ_int hρ_bd hR_bd hg₀_meas hg₀_int
      hg₀_bd hz hz_bd hpde hinit hSE_bd hf_M hΓ_bd ↦ ?_⟩
  let A : ℝ := Real.sqrt (∫ x in Ω₀, f x ^ 2)
  have hf₀_nn : 0 ≤ ∫ x in Ω₀, f x ^ 2 :=
    setIntegral_nonneg_of_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hAM : A ≤ M := by rw [← Real.sqrt_sq hM]; exact Real.sqrt_le_sqrt hf_M
  have htrade : ∀ s ≥ s₂,
      A ^ 2 ≤ C_tr * (Real.exp (2 * s * (Φ_max - Φ₀)) * (D_Γ + D₀) ^ 2 +
        Real.exp (-(2 * s * (Φ₀ - Φ_end))) * M ^ 2) := fun s hs ↦ by
    have hs1 : 1 ≤ s := hs₂_ge1.trans hs
    have hw_bound := hweighted s hs Φ_end_act Φ_max (fun x hx ↦ hx_max hx) hΦ_max
      f R_t ρ g₀ z hf_meas hf_int hR_meas hρ_int hρ_bd hR_bd hg₀_meas hg₀_int hz hz_bd hpde hinit
    have hf_w_int := integrableOn_sq_mul_carlemanWeight hΩ_open hd.continuous
      (lt_of_lt_of_le zero_lt_one hs1).le hΦ_max hf_meas hf_int
    have hlow : Real.exp (2 * s * Φ₀) * A ^ 2 ≤
        ∫ x in Ω, f x ^ 2 * carlemanWeight d lam β t₀ s x t₀ := by
      rw [Real.sq_sqrt hf₀_nn]
      have hlow1 : Real.exp (2 * s * Φ₀) * (∫ x in Ω₀, f x ^ 2) ≤
          ∫ x in Ω₀, f x ^ 2 * carlemanWeight d lam β t₀ s x t₀ := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on ((hf_int.mono_set hΩ₀_sub).const_mul _)
          (hf_w_int.mono_set hΩ₀_sub) hΩ₀_meas fun x hx ↦ ?_
        have hle : Real.exp (2 * s * Φ₀) ≤ carlemanWeight d lam β t₀ s x t₀ := by
          rw [carlemanWeight_apply]; exact Real.exp_le_exp.mpr (by nlinarith [hΦ₀ x hx])
        linarith [mul_le_mul_of_nonneg_left hle (sq_nonneg (f x))]
      exact hlow1.trans (setIntegral_mono_set hf_w_int
        (Eventually.of_forall fun x ↦ mul_nonneg (sq_nonneg _) (carlemanWeight_pos ..).le)
        hΩ₀_sub.eventuallySubset)
    have h1 : Real.exp (2 * s * Φ_max) *
          ((∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Γ,
              ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 ∂D.boundaryMeasure) +
            (∫ x in Ω, g₀ x ^ 2)) ≤
        C_poly * (Real.exp (2 * s * Φ_max) * (D_Γ + D₀) ^ 2) := by
      have hD_sq : (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Γ,
            ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 ∂D.boundaryMeasure) +
          (∫ x in Ω, g₀ x ^ 2) ≤ (D_Γ + D₀) ^ 2 := by nlinarith
      have ha := mul_le_mul_of_nonneg_left hD_sq (Real.exp_pos (2 * s * Φ_max)).le
      have hb := mul_le_mul_of_nonneg_right hC_poly_ge1
        (mul_nonneg (Real.exp_pos (2 * s * Φ_max)).le (sq_nonneg (D_Γ + D₀)))
      linarith
    have h2 : (1 + s) * Real.exp (2 * s * Φ_end_act) *
          (carlemanSliceEnergy z Ω (t₀ - δ) + carlemanSliceEnergy z Ω (t₀ + δ)) ≤
        C_poly * (Real.exp (2 * s * Φ_end) * M ^ 2) := by
      have ha := mul_le_mul_of_nonneg_left hSE_bd
        (by positivity : 0 ≤ (1 + s) * Real.exp (2 * s * Φ_end_act))
      have hb := mul_le_mul_of_nonneg_right (hpoly_abs s hs1) (sq_nonneg M)
      linarith
    have h3 : Real.exp (2 * s * Φ₀) * A ^ 2 ≤
        C_tr * (Real.exp (2 * s * Φ_max) * (D_Γ + D₀) ^ 2 +
          Real.exp (2 * s * Φ_end) * M ^ 2) := by
      dsimp only [C_tr]
      linarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC_w.le]
    have hdiv := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-(2 * s * Φ₀))).le
    have hL : Real.exp (-(2 * s * Φ₀)) * (Real.exp (2 * s * Φ₀) * A ^ 2) = A ^ 2 := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have hR1 : Real.exp (-(2 * s * Φ₀)) * Real.exp (2 * s * Φ_max) =
        Real.exp (2 * s * (Φ_max - Φ₀)) := by rw [← Real.exp_add]; congr 1; ring
    have hR2 : Real.exp (-(2 * s * Φ₀)) * Real.exp (2 * s * Φ_end) =
        Real.exp (-(2 * s * (Φ₀ - Φ_end))) := by rw [← Real.exp_add]; congr 1; ring
    have hR : Real.exp (-(2 * s * Φ₀)) * (C_tr * (Real.exp (2 * s * Φ_max) * (D_Γ + D₀) ^ 2 +
          Real.exp (2 * s * Φ_end) * M ^ 2)) =
        C_tr * (Real.exp (2 * s * (Φ_max - Φ₀)) * (D_Γ + D₀) ^ 2 +
          Real.exp (-(2 * s * (Φ₀ - Φ_end))) * M ^ 2) := by rw [← hR1, ← hR2]; ring
    linarith
  rcases hΦ_le.eq_or_lt with rfl | hΦ_max_gt
  · rw [div_self hγ_pos.ne', sub_self, Real.rpow_zero, mul_one, Real.rpow_one]
    have hA_sq_le : A ^ 2 ≤ C_tr * (D_Γ + D₀) ^ 2 := le_of_exp_decay hM hC_tr_pos hγ_pos
      fun s hs ↦ by
        have := htrade s hs
        simp only [sub_self, mul_zero, Real.exp_zero, one_mul] at this; linarith
    have hA_le : A ≤ Real.sqrt (2 * C_tr) * (D_Γ + D₀) := by
      have h1 : A ^ 2 ≤ (Real.sqrt (2 * C_tr) * (D_Γ + D₀)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * C_tr)]
        nlinarith [sq_nonneg (D_Γ + D₀)]
      nlinarith [mul_nonneg (Real.sqrt_nonneg (2 * C_tr)) (add_nonneg hDΓ hD₀)]
    exact hA_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg hDΓ hD₀))
  · have hstab := conditional_holder_stability_of_exponential_tradeoff (Real.sqrt_nonneg _)
      (add_nonneg hDΓ hD₀) hM hC_tr_pos (sub_pos.mpr hΦ_max_gt) hγ_pos hAM htrade
    have hκ_eq : (Φ₀ - Φ_end) / ((Φ_max - Φ₀) + (Φ₀ - Φ_end)) =
        (Φ₀ - Φ_end) / (Φ_max - Φ_end) := by congr 1; ring
    simpa only [hκ_eq] using hstab

/-- **Conditional H\"older stability under non-strict endpoint upper bound
$\varphi(\cdot, t_0 + \delta) \le \Phi_{\mathrm{end}}$.**
For every H\"older exponent $\kappa \in \bigl(0, (\Phi_0 - \Phi_{\mathrm{end}}) /
(\Phi_{\max} - \Phi_{\mathrm{end}})\bigr)$, there exists $C_{\mathrm{stab}} > 0$ (independent
of $f, R_t, \rho, g_0, z, M, D_\Gamma, D_0$) giving
$\bigl(\int_{\Omega_0} f^2\bigr)^{1/2} \le C_{\mathrm{stab}} M^{1 - \kappa}
(D_\Gamma + D_0)^\kappa$. -/
theorem parabolic_inverse_source_holder_stability_of_le
    {Ω Ω₀ Γ : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    {d : EuclideanSpace ℝ (Fin n) → ℝ} {c_d β δ t₀ B C₀ M_R r₀ : ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hGG : IsGaussGreenBoundaryDomain Ω D)
    (hΓ_sub : Γ ⊆ frontier Ω) (hΓ_meas : MeasurableSet Γ)
    (hΩ₀_sub : Ω₀ ⊆ Ω) (hΩ₀_meas : MeasurableSet Ω₀)
    (hd : ContDiff ℝ 4 d)
    (hc_d : 0 < c_d) (hgrad_d : ∀ x ∈ closure Ω, c_d ≤ ‖gradient d x‖)
    (hΓ_sign : ∀ x ∈ frontier Ω \ Γ, ⟪gradient d x, D.outwardNormal x⟫_ℝ ≤ 0)
    (hβ : 0 ≤ β) (hδ : 0 < δ)
    (hb_meas : Measurable b) (hc_meas : Measurable c)
    (hb_bd : ∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ‖b (x, t)‖ ≤ B)
    (hc_bd : ∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), |c (x, t)| ≤ C₀)
    (hr₀ : 0 < r₀) :
    ∃ lam₀ > 0, ∀ lam ≥ lam₀,
      ∀ Φ_end Φ₀ Φ_max κ : ℝ, Φ_end < Φ₀ → Φ₀ < Φ_max →
        0 < κ → κ < (Φ₀ - Φ_end) / (Φ_max - Φ_end) →
        (∀ x ∈ Ω₀, Φ₀ ≤ carlemanPhi d lam β t₀ x t₀) →
        (∀ x ∈ closure Ω, carlemanPhi d lam β t₀ x (t₀ + δ) ≤ Φ_end) →
        (∀ x ∈ closure Ω, carlemanPhi d lam β t₀ x t₀ ≤ Φ_max) →
      ∃ C_stab > 0,
        ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ)
          (R_t : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
          (ρ : ℝ → ℝ)
          (g₀ : EuclideanSpace ℝ (Fin n) → ℝ)
          (z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
          (M D_Γ D₀ : ℝ),
          0 ≤ M → 0 ≤ D_Γ → 0 ≤ D₀ →
          Measurable f → IntegrableOn (fun x ↦ f x ^ 2) Ω volume →
          Measurable R_t →
          IntervalIntegrable (fun t ↦ ρ t ^ 2) volume (t₀ - δ) (t₀ + δ) →
          (∫ t in (t₀ - δ)..(t₀ + δ), ρ t ^ 2) ≤ M_R ^ 2 →
          (∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), |R_t (x, t)| ≤ ρ t) →
          Measurable g₀ → IntegrableOn (fun x ↦ g₀ x ^ 2) Ω volume →
          (∫ x in Ω, g₀ x ^ 2) ≤ D₀ ^ 2 →
          ContDiff ℝ 2 z →
          (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ x ∈ frontier Ω,
            z (x, t) = 0 ∧
              gradient (fun y ↦ z (y, t)) x =
                ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ • D.outwardNormal x) →
          (∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
            parabolicLinearOp b c z x t = R_t (x, t) * f x) →
          (∀ x ∈ Ω, r₀ * |f x| ≤ |z (x, t₀)| + |g₀ x|) →
          carlemanSliceEnergy z Ω (t₀ - δ) + carlemanSliceEnergy z Ω (t₀ + δ) ≤ M ^ 2 →
          (∫ x in Ω₀, f x ^ 2) ≤ M ^ 2 →
          (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Γ,
            ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 ∂D.boundaryMeasure) ≤
              D_Γ ^ 2 →
          Real.sqrt (∫ x in Ω₀, f x ^ 2) ≤ C_stab * M ^ (1 - κ) * (D_Γ + D₀) ^ κ := by
  obtain ⟨lam₀, hlam₀, hstab_all⟩ := parabolic_inverse_source_holder_stability (M_R := M_R)
    hΩ_open hΩ_bdd hGG hΓ_sub hΓ_meas hΩ₀_sub hΩ₀_meas hd hc_d hgrad_d hΓ_sign hβ hδ
    hb_meas hc_meas hb_bd hc_bd hr₀
  refine ⟨lam₀, hlam₀, fun lam hlam Φ_end Φ₀ Φ_max κ hΦ_lt hΦ_max_gt hκ_pos hκ_lt
    hΦ₀ hΦ_end hΦ_max ↦ ?_⟩
  have hden : 0 < Φ_max - Φ_end := by linarith
  have h1mκ : 0 < 1 - κ := sub_pos.mpr (hκ_lt.trans ((div_lt_one hden).mpr (by linarith)))
  let Φ_end' : ℝ := (Φ₀ - κ * Φ_max) / (1 - κ)
  have hgt_end : Φ_end < Φ_end' := by
    dsimp only [Φ_end']; rw [lt_div_iff₀ h1mκ]; linarith [(lt_div_iff₀ hden).mp hκ_lt]
  have hlt_Φ₀ : Φ_end' < Φ₀ := by dsimp only [Φ_end']; rw [div_lt_iff₀ h1mκ]; nlinarith
  have hκ_eq : (Φ₀ - Φ_end') / (Φ_max - Φ_end') = κ := by
    have hne : Φ_max - Φ_end' ≠ 0 := by linarith
    have hne1 : 1 - κ ≠ 0 := h1mκ.ne'
    rw [div_eq_iff hne]
    dsimp only [Φ_end']
    field_simp
    ring
  obtain ⟨C_stab, hC_stab, hmain⟩ := hstab_all lam hlam Φ_end' Φ₀ Φ_max hlt_Φ₀ hΦ_max_gt.le
    hΦ₀ (fun x hx ↦ (hΦ_end x hx).trans_lt hgt_end) hΦ_max
  exact ⟨C_stab, hC_stab, fun f R_t ρ g₀ z M D_Γ D₀ hM hDΓ hD₀ hf_meas hf_int hR_meas hρ_int
    hρ_bd hR_bd hg₀_meas hg₀_int hg₀_bd hz hz_bd hpde hinit hSE_bd hf_M hΓ_bd ↦ by
      simpa only [hκ_eq] using hmain f R_t ρ g₀ z M D_Γ D₀ hM hDΓ hD₀ hf_meas hf_int hR_meas
        hρ_int hρ_bd hR_bd hg₀_meas hg₀_int hg₀_bd hz hz_bd hpde hinit hSE_bd hf_M hΓ_bd⟩

/-- **Uniqueness for the parabolic inverse source problem.**
Under the hypotheses of `parabolic_inverse_source_holder_stability` (with non-strict endpoint bound
$\varphi(\cdot, t_0 + \delta) \le \Phi_{\mathrm{end}} < \Phi_0 \le \Phi_{\max}$), if the
boundary Neumann observation on $\Gamma \times [t_0 - \delta, t_0 + \delta]$ and the central-time
perturbation $g_0$ vanish in $L^2$, then $\int_{\Omega_0} f(x)^2\,dx = 0$. -/
theorem parabolic_inverse_source_uniqueness
    {Ω Ω₀ Γ : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    {d : EuclideanSpace ℝ (Fin n) → ℝ} {c_d β δ t₀ B C₀ M_R r₀ : ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hGG : IsGaussGreenBoundaryDomain Ω D)
    (hΓ_sub : Γ ⊆ frontier Ω) (hΓ_meas : MeasurableSet Γ)
    (hΩ₀_sub : Ω₀ ⊆ Ω) (hΩ₀_meas : MeasurableSet Ω₀)
    (hd : ContDiff ℝ 4 d)
    (hc_d : 0 < c_d) (hgrad_d : ∀ x ∈ closure Ω, c_d ≤ ‖gradient d x‖)
    (hΓ_sign : ∀ x ∈ frontier Ω \ Γ, ⟪gradient d x, D.outwardNormal x⟫_ℝ ≤ 0)
    (hβ : 0 ≤ β) (hδ : 0 < δ)
    (hb_meas : Measurable b) (hc_meas : Measurable c)
    (hb_bd : ∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ‖b (x, t)‖ ≤ B)
    (hc_bd : ∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), |c (x, t)| ≤ C₀)
    (hr₀ : 0 < r₀) :
    ∃ lam₀ > 0, ∀ lam ≥ lam₀,
      ∀ Φ_end Φ₀ Φ_max : ℝ, Φ_end < Φ₀ → Φ₀ ≤ Φ_max →
        (∀ x ∈ Ω₀, Φ₀ ≤ carlemanPhi d lam β t₀ x t₀) →
        (∀ x ∈ closure Ω, carlemanPhi d lam β t₀ x (t₀ + δ) ≤ Φ_end) →
        (∀ x ∈ closure Ω, carlemanPhi d lam β t₀ x t₀ ≤ Φ_max) →
      ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ)
        (R_t : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
        (ρ : ℝ → ℝ)
        (g₀ : EuclideanSpace ℝ (Fin n) → ℝ)
        (z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ),
        Measurable f → IntegrableOn (fun x ↦ f x ^ 2) Ω volume →
        Measurable R_t →
        IntervalIntegrable (fun t ↦ ρ t ^ 2) volume (t₀ - δ) (t₀ + δ) →
        (∫ t in (t₀ - δ)..(t₀ + δ), ρ t ^ 2) ≤ M_R ^ 2 →
        (∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), |R_t (x, t)| ≤ ρ t) →
        Measurable g₀ → IntegrableOn (fun x ↦ g₀ x ^ 2) Ω volume →
        (∫ x in Ω, g₀ x ^ 2) = 0 →
        ContDiff ℝ 2 z →
        (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ x ∈ frontier Ω,
          z (x, t) = 0 ∧
            gradient (fun y ↦ z (y, t)) x =
              ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ • D.outwardNormal x) →
        (∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
          parabolicLinearOp b c z x t = R_t (x, t) * f x) →
        (∀ x ∈ Ω, r₀ * |f x| ≤ |z (x, t₀)| + |g₀ x|) →
        (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Γ,
          ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 ∂D.boundaryMeasure) = 0 →
        (∫ x in Ω₀, f x ^ 2) = 0 := by
  obtain ⟨lam₀, hlam₀, hstab_all⟩ := parabolic_inverse_source_holder_stability (M_R := M_R)
    hΩ_open hΩ_bdd hGG hΓ_sub hΓ_meas hΩ₀_sub hΩ₀_meas hd hc_d hgrad_d hΓ_sign hβ hδ
    hb_meas hc_meas hb_bd hc_bd hr₀
  refine ⟨lam₀, hlam₀, fun lam hlam Φ_end Φ₀ Φ_max hΦ_lt hΦ_le hΦ₀ hΦ_end hΦ_max ↦ ?_⟩
  let Φ_end' : ℝ := (Φ_end + Φ₀) / 2
  have hlt1 : Φ_end < Φ_end' := by dsimp only [Φ_end']; linarith
  have hlt2 : Φ_end' < Φ₀ := by dsimp only [Φ_end']; linarith
  obtain ⟨_, _, hstab⟩ := hstab_all lam hlam Φ_end' Φ₀ Φ_max hlt2 hΦ_le
    hΦ₀ (fun x hx ↦ (hΦ_end x hx).trans_lt hlt1) hΦ_max
  intro f R_t ρ g₀ z hf_meas hf_int hR_meas hρ_int hρ_bd hR_bd hg₀_meas hg₀_int hg₀_zero hz hz_bd
    hpde hinit hΓ_zero
  have hf₀_nn : 0 ≤ ∫ x in Ω₀, f x ^ 2 :=
    setIntegral_nonneg_of_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hE_nn : 0 ≤ carlemanSliceEnergy z Ω (t₀ - δ) + carlemanSliceEnergy z Ω (t₀ + δ) :=
    add_nonneg (carlemanSliceEnergy_nonneg ..) (carlemanSliceEnergy_nonneg ..)
  let M : ℝ := Real.sqrt ((carlemanSliceEnergy z Ω (t₀ - δ) + carlemanSliceEnergy z Ω (t₀ + δ)) +
    ∫ x in Ω₀, f x ^ 2)
  have hM_sq : M ^ 2 = (carlemanSliceEnergy z Ω (t₀ - δ) + carlemanSliceEnergy z Ω (t₀ + δ)) +
      ∫ x in Ω₀, f x ^ 2 := Real.sq_sqrt (add_nonneg hE_nn hf₀_nn)
  have hbound := hstab f R_t ρ g₀ z M 0 0 (Real.sqrt_nonneg _) le_rfl le_rfl
    hf_meas hf_int hR_meas hρ_int hρ_bd hR_bd hg₀_meas hg₀_int (by rw [hg₀_zero]; norm_num)
    hz hz_bd hpde hinit (by linarith) (by linarith) (by rw [hΓ_zero]; norm_num)
  have hκ_pos : 0 < (Φ₀ - Φ_end') / (Φ_max - Φ_end') := div_pos (sub_pos.mpr hlt2) (by linarith)
  rw [add_zero, Real.zero_rpow hκ_pos.ne', mul_zero] at hbound
  have := congrArg (· ^ 2) (le_antisymm hbound (Real.sqrt_nonneg _))
  rwa [Real.sq_sqrt hf₀_nn, zero_pow two_ne_zero] at this

end InverseSourceStability

/-! ### Active Geometric Witness for Inverse Source Stability -/

section InverseSourceWitness

/-- **Active `[Nontrivial]` geometric witness for `parabolic_inverse_source_holder_stability`.**
On the two-dimensional Euclidean unit ball $\Omega = B(0, 1) \subset \mathbb{R}^2$ with
$d(x) = x_0 + 2$, observation boundary $\Gamma = S^1 \cap \{x_0 > 0\}$, subdomain
$\Omega_0 = B(0, 1) \cap \{x_0 > 1/2\}$, and parameters $\beta = 1$, $\delta = 1$, every
$\lambda > 0$ satisfies all geometric Carleman hypotheses together with the strict level-set
separation $\Phi_{\mathrm{end}} < \Phi_0 < \Phi_{\max}$ where
$\Phi_{\mathrm{end}} = e^{9 \lambda / 4}$, $\Phi_0 = e^{5 \lambda / 2}$, and
$\Phi_{\max} = e^{3 \lambda}$, and $\Omega_0$ is nonempty. -/
theorem exists_inverse_source_geometry_unitBall2 (t₀ : ℝ) :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let D : GaussGreenBundle 2 := ballGaussGreenBundle (0 : EuclideanSpace ℝ (Fin 2)) 1
    let Γ : Set (EuclideanSpace ℝ (Fin 2)) := frontier Ω ∩ {x | 0 < x 0}
    let Ω₀ : Set (EuclideanSpace ℝ (Fin 2)) := Ω ∩ {x | (1 / 2 : ℝ) < x 0}
    let d : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 + 2
    IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsGaussGreenBoundaryDomain Ω D ∧
      Γ ⊆ frontier Ω ∧ MeasurableSet Γ ∧ Γ.Nonempty ∧ (frontier Ω \ Γ).Nonempty ∧
      Ω₀ ⊆ Ω ∧ MeasurableSet Ω₀ ∧ Ω₀.Nonempty ∧
      ContDiff ℝ 4 d ∧ (∀ x ∈ closure Ω, (1 : ℝ) ≤ ‖gradient d x‖) ∧
      (∀ x ∈ frontier Ω \ Γ, ⟪gradient d x, D.outwardNormal x⟫_ℝ ≤ 0) ∧
      ∀ lam > 0,
        let Φ_end : ℝ := Real.exp (lam * (9 / 4))
        let Φ₀ : ℝ := Real.exp (lam * (5 / 2))
        let Φ_max : ℝ := Real.exp (lam * 3)
        Φ_end < Φ₀ ∧ Φ₀ ≤ Φ_max ∧
          (∀ x ∈ Ω₀, Φ₀ ≤ carlemanPhi d lam 1 t₀ x t₀) ∧
          (∀ x ∈ closure Ω, carlemanPhi d lam 1 t₀ x (t₀ + 1) < Φ_end) ∧
          (∀ x ∈ closure Ω, carlemanPhi d lam 1 t₀ x t₀ ≤ Φ_max) := by
  intro Ω D Γ Ω₀ d
  obtain ⟨hopen, hbdd, hGG, hΓ_sub, hΓ_meas, hΓ_ne, hΓ_diff_ne, hd, hgrad_d, hΓ_sign⟩ :=
    exists_carleman_geometry_unitBall2
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hΩ₀_meas : MeasurableSet Ω₀ :=
    hopen.measurableSet.inter (isOpen_lt continuous_const p0.continuous).measurableSet
  have hΩ₀_ne : Ω₀.Nonempty := ⟨EuclideanSpace.single (0 : Fin 2) (3 / 4 : ℝ), by
    simp [Ω, Metric.mem_ball, dist_zero_right]; norm_num, by simp; norm_num⟩
  refine ⟨hopen, hbdd, hGG, hΓ_sub, hΓ_meas, hΓ_ne, hΓ_diff_ne, inter_subset_left, hΩ₀_meas,
    hΩ₀_ne, hd, hgrad_d, hΓ_sign, fun lam hlam ↦ ?_⟩
  have hx0_le : ∀ x ∈ closure Ω, x 0 ≤ 1 := fun x hx ↦ by
    have hnorm : ‖x‖ ≤ 1 := by
      have hcl : closure Ω = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
        closure_ball 0 one_ne_zero
      rwa [hcl, Metric.mem_closedBall, dist_zero_right] at hx
    have hcoord : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
    exact (le_abs_self _).trans (hcoord.trans hnorm)
  refine ⟨Real.exp_lt_exp.mpr (by nlinarith), Real.exp_le_exp.mpr (by nlinarith), ?_, ?_, ?_⟩
  · intro x hx
    have hx0 : (1 / 2 : ℝ) < x 0 := hx.2
    simp only [carlemanPhi_apply, d, sub_self, zero_pow two_ne_zero, mul_zero, sub_zero]
    exact Real.exp_le_exp.mpr (by nlinarith)
  · intro x hx
    simp only [carlemanPhi_apply, d, add_sub_cancel_left, one_pow, mul_one]
    exact Real.exp_lt_exp.mpr (by nlinarith [hx0_le x hx])
  · intro x hx
    simp only [carlemanPhi_apply, d, sub_self, zero_pow two_ne_zero, mul_zero, sub_zero]
    exact Real.exp_le_exp.mpr (by nlinarith [hx0_le x hx])

end InverseSourceWitness

end TauCeti.PDE
