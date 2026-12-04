module

public import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.DaviesMoment
public import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.NashInequality

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Davies $L^2 \to L^\infty$ Ultracontractivity and Tilted Bilinear Bounds

Pure-proof under standard Lean axioms of Davies $L^2 \to L^\infty$ ultracontractivity and
exponentially tilted
$L^1 \to L^\infty$ bilinear estimates for the Meyer-truncated jump semigroup $Q_\rho(t)$ in
both the massive single-regime ($0 < \rho$) and massless two-regime ($1 \le \rho$) Nash settings.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 4. Unified Dyadic $L^2 \to L^\infty$ Ultracontractivity Iteration -/

section DyadicIteration

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma sum_half_pow_succ (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 2) = 1 / 2 - (1 / 2 : ℝ) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ, pow_succ]
      ring

private lemma sum_succ_mul_half_pow_succ (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 2) =
      1 - ((n + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      rw [pow_succ, pow_succ]
      ring

private lemma sum_two_div_three_pow (n : ℕ) :
    ∑ k ∈ Finset.range n, (2 / 3 : ℝ) ^ (k + 1) = 2 * (1 - (2 / 3 : ℝ) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring

private lemma ae_le_of_pow_moment_tendsto {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_m : Measurable v) (hv_L2 : MemLp v 2 volume) (hv_nn : ∀ᵐ x, 0 ≤ v x)
    (hv_int : ∀ n : ℕ, Integrable (fun x ↦ (v x) ^ (2 ^ (n + 1))) volume)
    {C : ℝ} (hC : 0 ≤ C) {B : ℕ → ℝ} (hB_lim : Tendsto B atTop (nhds C))
    (hbound : ∀ n : ℕ, (∫ x, (v x) ^ (2 ^ (n + 1))) ^ ((2 ^ (n + 1) : ℝ)⁻¹) ≤ B n) :
    ∀ᵐ x, v x ≤ C := by
  have hstep : ∀ m : ℕ, ∀ᵐ x, v x ≤ C + ((m + 1 : ℕ) : ℝ)⁻¹ := by
    intro m
    let ε : ℝ := ((m + 1 : ℕ) : ℝ)⁻¹
    have hε : 0 < ε := inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos m))
    let S : Set (EuclideanSpace ℝ (Fin d)) := {x | C + ε < v x}
    have hS_meas : MeasurableSet S := measurableSet_lt measurable_const hv_m
    have hS_null : volume S = 0 := by
      by_contra hne
      have hv_sq : Integrable (fun x ↦ (v x) ^ 2) volume :=
        (memLp_two_iff_integrable_sq hv_m.aestronglyMeasurable).mp hv_L2
      have hS_fin : volume S ≠ ⊤ := by
        have hmarkov : ENNReal.ofReal ((C + ε) ^ 2) * volume S ≤
            ∫⁻ x, ENNReal.ofReal ((v x) ^ 2) := by
          have hsub : S ⊆ {x | ENNReal.ofReal ((C + ε) ^ 2) ≤ ENNReal.ofReal ((v x) ^ 2)} :=
            fun x hx ↦ ENNReal.ofReal_le_ofReal
              (pow_le_pow_left₀ (by linarith) (le_of_lt hx) 2)
          exact (mul_le_mul_right (measure_mono hsub) _).trans
            (mul_meas_ge_le_lintegral₀
              (ENNReal.measurable_ofReal.comp (hv_m.pow_const 2)).aemeasurable _)
        have hlt_top : ∫⁻ x, ENNReal.ofReal ((v x) ^ 2) < ⊤ := by
          refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hv_sq.hasFiniteIntegral
          rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
        intro htop
        have hpos_ne : ENNReal.ofReal ((C + ε) ^ 2) ≠ 0 :=
          (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (by linarith))).ne'
        rw [htop, ENNReal.mul_top hpos_ne] at hmarkov
        exact (lt_of_le_of_lt hmarkov hlt_top).false
      have hvol_pos : 0 < volume.real S := ENNReal.toReal_pos hne hS_fin
      have hlower : ∀ n : ℕ,
          (C + ε) * (volume.real S) ^ (((2 : ℝ) ^ (n + 1))⁻¹) ≤ B n := by
        intro n
        have hp_cast : ((2 ^ (n + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (n + 1) := by norm_cast
        have hset_le : (C + ε) ^ (2 ^ (n + 1)) * volume.real S ≤
            ∫ x, (v x) ^ (2 ^ (n + 1)) := by
          have h1 : (C + ε) ^ (2 ^ (n + 1)) * volume.real S =
              ∫ _ in S, (C + ε) ^ (2 ^ (n + 1)) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
          rw [h1]
          have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦
              (C + ε) ^ (2 ^ (n + 1))) S volume :=
            integrableOn_const hS_fin
          have h2 : ∫ _ in S, (C + ε) ^ (2 ^ (n + 1)) ≤
              ∫ x in S, (v x) ^ (2 ^ (n + 1)) := by
            refine setIntegral_mono_ae_restrict hconst_int (hv_int n).integrableOn ?_
            filter_upwards [ae_restrict_mem hS_meas] with x hx
            exact pow_le_pow_left₀ (by linarith) (le_of_lt hx) _
          exact h2.trans (setIntegral_le_integral (hv_int n)
            (by filter_upwards [hv_nn] with x hx; exact pow_nonneg hx _))
        have hrpow := Real.rpow_le_rpow (by positivity) hset_le
          (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1)))
        rw [Real.mul_rpow (by positivity) hvol_pos.le, ← Real.rpow_natCast (C + ε),
          ← Real.rpow_mul (by linarith), hp_cast, mul_inv_cancel₀ (by positivity),
          Real.rpow_one] at hrpow
        exact hrpow.trans (hbound n)
      have hpow_lim : Tendsto (fun n : ℕ ↦ (volume.real S) ^ (((2 : ℝ) ^ (n + 1))⁻¹))
          atTop (nhds 1) := by
        have hexp0 : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ (n + 1))⁻¹) atTop (nhds 0) := by
          have h2 : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ (n + 1))) atTop (nhds 0) :=
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
              (by norm_num)).comp (tendsto_add_atTop_nat 1)
          refine h2.congr fun n ↦ ?_
          rw [one_div, inv_pow]
        simpa only [Function.comp_def, Real.rpow_zero] using
          (Real.continuousAt_const_rpow hvol_pos.ne').tendsto.comp hexp0
      have hlim_le : C + ε ≤ C := by
        have h1 : Tendsto (fun n : ℕ ↦
            (C + ε) * (volume.real S) ^ (((2 : ℝ) ^ (n + 1))⁻¹))
            atTop (nhds ((C + ε) * 1)) := hpow_lim.const_mul (C + ε)
        rw [mul_one] at h1
        exact le_of_tendsto_of_tendsto h1 hB_lim (Eventually.of_forall hlower)
      linarith
    have hcompl : Sᶜ ∈ ae volume := by rw [mem_ae_iff, compl_compl]; exact hS_null
    filter_upwards [hcompl] with x hx
    exact not_lt.mp hx
  rw [← ae_all_iff] at hstep
  filter_upwards [hstep] with x hx
  by_contra hgt
  push Not at hgt
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
  have hxm := hx m
  rw [one_div] at hm
  push_cast at hxm
  linarith

private lemma exp_damped_dini_lt {a b c L D s : ℝ} {I : ℝ → ℝ}
    (hc : 0 < c) (hs : s ∈ Ioc a b) (hcont : ContinuousOn I (Icc a b))
    (hdini : ∀ ε > 0, ∀ᶠ h in nhdsWithin 0 (Ioi 0),
      (I s - I (s - h)) / h < L * I s - D + ε) :
    ∀ ε > 0, ∀ᶠ h in nhdsWithin 0 (Ioi 0),
      (c * Real.exp (-L * (s - a)) * I s - c * Real.exp (-L * (s - h - a)) * I (s - h)) / h <
        -c * Real.exp (-L * (s - a)) * D + ε := by
  intro ε hε
  let e : ℝ → ℝ := fun r ↦ c * Real.exp (-L * (r - a))
  have hes : 0 < e s := mul_pos hc (Real.exp_pos _)
  have he_deriv : HasDerivAt e (-L * e s) s := by
    have hlin : HasDerivAt (fun r : ℝ ↦ -L * (r - a)) (-L) s := by
      simpa only [mul_one] using ((hasDerivAt_id' s).sub_const a).const_mul (-L)
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-L * (r - a)))
        (Real.exp (-L * (s - a)) * -L) s :=
      (Real.hasDerivAt_exp _).comp s hlin
    exact (hexp.const_mul c).congr_deriv (by dsimp only [e]; ring)
  have he_slope : Tendsto (fun h : ℝ ↦ (e s - e (s - h)) / h)
      (nhdsWithin 0 (Ioi 0)) (nhds (-L * e s)) := by
    have hneg : Tendsto (fun h : ℝ ↦ -h) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Iio 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      exact neg_lt_zero.mpr hh
    refine (he_deriv.tendsto_slope_zero_left.comp hneg).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    simp only [Function.comp_def, smul_eq_mul, sub_eq_add_neg]
    field_simp [hh.ne']
    ring
  have hI_lim : Tendsto (fun h : ℝ ↦ I (s - h)) (nhdsWithin 0 (Ioi 0)) (nhds (I s)) := by
    have hmap : Tendsto (fun h : ℝ ↦ s - h)
        (nhdsWithin 0 (Ioi 0)) (nhdsWithin s (Icc a b)) := by
      have hcont_sub : Continuous (fun h : ℝ ↦ s - h) := continuous_const.sub continuous_id
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa only [sub_zero] using (hcont_sub.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hs.1))] with h (hh : 0 < h) (hlt : h < s - a)
      exact ⟨by linarith, by linarith [hs.2]⟩
    exact (hcont s ⟨hs.1.le, hs.2⟩).tendsto.comp hmap
  have hprod_lim : Tendsto (fun h : ℝ ↦ ((e s - e (s - h)) / h) * I (s - h))
      (nhdsWithin 0 (Ioi 0)) (nhds (-L * e s * I s)) :=
    he_slope.mul hI_lim
  have hev1 := hprod_lim.eventually (Iio_mem_nhds (lt_add_of_pos_right _ (half_pos hε)))
  have hev2 := hdini (ε / (2 * e s)) (div_pos hε (by positivity))
  filter_upwards [hev1, hev2] with h h1 h2
  have hmul : e s * ((I s - I (s - h)) / h) < e s * (L * I s - D + ε / (2 * e s)) :=
    mul_lt_mul_of_pos_left h2 hes
  have hcancel : e s * (L * I s - D + ε / (2 * e s)) = L * e s * I s - e s * D + ε / 2 := by
    field_simp [hes.ne']
  have hsplit : (e s * I s - e (s - h) * I (s - h)) / h =
      e s * ((I s - I (s - h)) / h) + ((e s - e (s - h)) / h) * I (s - h) := by ring
  have hgoal_eq : -c * Real.exp (-L * (s - a)) * D = -e s * D := by dsimp only [e]; ring
  rw [hgoal_eq]
  change (e s * I s - e (s - h) * I (s - h)) / h < -e s * D + ε
  linarith

private lemma dyadic_iteration_core (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {ρ M_φ L_φ G M_f M_ρ θ₁ K t : ℝ}
    (hρ : 0 < ρ) (hM_φ : 0 ≤ M_φ) (hL_φ : 0 ≤ L_φ) (hG : 0 ≤ G) (hM_f : 0 ≤ M_f)
    (hM_ρ : 0 ≤ M_ρ) (hθ₁ : 0 < θ₁) (hK : 0 < K) (ht : 0 < t)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_m : Measurable φ)
    (hφ_bd : ∀ x, |φ x| ≤ M_φ) (hφ_lip : ∀ x y, |φ x - φ y| ≤ L_φ * ‖x - y‖)
    (hgauge : ∀ x,
      ∫ y, daviesJumpGauge (φ x - φ y) * aronsonTruncJK β α ψ κ ρ x y ≤ G)
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hf_nn : ∀ᵐ x, 0 ≤ f x) (hf_le : ∀ᵐ x, f x ≤ M_f)
    (hstep : ∀ (k : ℕ) (M_k : ℝ), 0 < M_k →
      let a : ℝ := (1 - (1 / 3 : ℝ) ^ k) * t
      let b : ℝ := (1 - (1 / 3 : ℝ) ^ (k + 1)) * t
      let L_k : ℝ := 4 * ((2 ^ (k + 1) : ℕ) : ℝ) ^ 2 * G + M_ρ
      (∀ s ∈ Icc a b,
        ∫ x, (Real.exp (φ x) * (truncSemigroup hsys hρ).op s f x) ^ (2 ^ (k + 1)) ≤
          M_k ^ (2 ^ (k + 1))) →
      M_k ^ (-((2 ^ (k + 2) : ℕ) : ℝ)) * Real.exp (-L_k * (b - a)) *
        (∫ x, (Real.exp (φ x) * (truncSemigroup hsys hρ).op b f x) ^ (2 ^ (k + 2))) ≤
        (3 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / θ₁) * K) :
    ∀ᵐ x, Real.exp (φ x) * (truncSemigroup hsys hρ).op t f x ≤
      Real.exp (14 * G * t + M_ρ * t) * (3 : ℝ) ^ (1 / θ₁) * K ^ (1 / 2 : ℝ) *
        (∫ y, (Real.exp (φ y) * f y) ^ 2) ^ (1 / 2 : ℝ) := by
  let Q := truncSemigroup hsys hρ
  let I : ℕ → ℝ → ℝ := fun k s ↦ ∫ x, (Real.exp (φ x) * Q.op s f x) ^ (2 ^ (k + 1))
  let tg : ℕ → ℝ := fun k ↦ (1 - (1 / 3 : ℝ) ^ k) * t
  let C_fin : ℝ := Real.exp (14 * G * t + M_ρ * t) * (3 : ℝ) ^ (1 / θ₁) *
    K ^ (1 / 2 : ℝ) * (∫ y, (Real.exp (φ y) * f y) ^ 2) ^ (1 / 2 : ℝ)
  have hC_nn : 0 ≤ C_fin := by positivity
  have htg_nn : ∀ k, 0 ≤ tg k := fun k ↦ by
    have h1 : (1 / 3 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    exact mul_nonneg (sub_nonneg.mpr h1) ht.le
  have htg_le : ∀ k, tg k ≤ t := fun k ↦ by
    have h1 : 0 ≤ (1 / 3 : ℝ) ^ k := by positivity
    dsimp only [tg]; nlinarith
  have hI_nn : ∀ k s, 0 ≤ s → 0 ≤ I k s := fun k s hs ↦
    integral_nonneg_of_ae (by
      filter_upwards [truncSemigroup_nonneg_ae hsys hρ hs hf_nn] with x hx
      exact pow_nonneg (mul_nonneg (Real.exp_nonneg _) hx) _)
  -- Handle the degenerate case where some moment vanishes at `tg k`.
  by_cases hzero : ∃ k : ℕ, I k (tg k) = 0
  · obtain ⟨k, hk0⟩ := hzero
    have hgr := truncSemigroup_tiltedMoment_gronwall hsys hρ hM_φ hL_φ hG hM_f
      hφ_m hφ_bd hφ_lip hgauge hf_nn hf_le (q := 2 ^ k) (Nat.one_le_two_pow)
      (htg_nn k) (htg_le k)
    have h2q : 2 * 2 ^ k = 2 ^ (k + 1) := by ring
    rw [h2q] at hgr
    have hIt0 : I k t = 0 := by
      have hle0 : I k t ≤ 0 := by
        have hgr' : I k t ≤
            Real.exp (4 * ((2 ^ k : ℕ) : ℝ) ^ 2 * G * (t - tg k)) * I k (tg k) :=
          hgr
        rw [hk0, mul_zero] at hgr'
        exact hgr'
      exact le_antisymm hle0 (hI_nn k t ht.le)
    have hint_t := integrable_tilted_pow hsys hρ hM_f hφ_m hφ_bd hf_nn hf_le ht.le
      (show 2 ≤ 2 ^ (k + 1) by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos k))
    have hnn_t : ∀ᵐ x, 0 ≤ (Real.exp (φ x) * Q.op t f x) ^ (2 ^ (k + 1)) := by
      filter_upwards [truncSemigroup_nonneg_ae hsys hρ ht.le hf_nn] with x hx
      exact pow_nonneg (mul_nonneg (Real.exp_nonneg _) hx) _
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn_t hint_t).mp hIt0
    filter_upwards [hae0] with x hx
    have hv0 : Real.exp (φ x) * Q.op t f x = 0 :=
      eq_zero_of_pow_eq_zero (by simpa only [Pi.zero_apply] using hx)
    rw [hv0]; exact hC_nn
  push Not at hzero
  have hI_pos : ∀ k : ℕ, 0 < I k (tg k) := fun k ↦
    lt_of_le_of_ne (hI_nn k (tg k) (htg_nn k)) (Ne.symm (hzero k))
  let N : ℕ → ℝ := fun k ↦ (I k (tg k)) ^ (((2 : ℝ) ^ (k + 1))⁻¹)
  have hN_pos : ∀ k : ℕ, 0 < N k := fun k ↦ Real.rpow_pos_of_pos (hI_pos k) _
  have hN0 : N 0 = (∫ y, (Real.exp (φ y) * f y) ^ 2) ^ (1 / 2 : ℝ) := by
    dsimp only [N, I, tg]
    simp only [pow_zero, sub_self, zero_mul, Q.op_zero, ContinuousLinearMap.id_apply,
      zero_add, pow_one, one_div]
  -- Inductive bound on `N n`.
  have hN_bound : ∀ n : ℕ,
      N n ≤ Real.exp (6 * G * t * (∑ k ∈ Finset.range n, (2 / 3 : ℝ) ^ (k + 1)) +
          M_ρ * tg n) *
        (3 : ℝ) ^ ((1 / θ₁) *
          ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 2)) *
        K ^ (∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 2)) * N 0 := by
    intro n
    induction n with
    | zero =>
        simp [tg]
    | succ k ih =>
        let Δ : ℝ := tg (k + 1) - tg k
        have hΔ_eq : Δ = 2 * (1 / 3 : ℝ) ^ (k + 1) * t := by
          dsimp only [Δ, tg]; rw [pow_succ]; ring
        have hΔ_pos : 0 < Δ := by rw [hΔ_eq]; positivity
        let M_k : ℝ := Real.exp (((2 : ℝ) ^ (k + 1)) * G * Δ) * N k
        have hM_k_pos : 0 < M_k := mul_pos (Real.exp_pos _) (hN_pos k)
        have hgr_le : ∀ s ∈ Icc (tg k) (tg (k + 1)), I k s ≤ M_k ^ (2 ^ (k + 1)) := by
          intro s hs
          have hgr := truncSemigroup_tiltedMoment_gronwall hsys hρ hM_φ hL_φ hG hM_f
            hφ_m hφ_bd hφ_lip hgauge hf_nn hf_le (q := 2 ^ k) Nat.one_le_two_pow
            (htg_nn k) hs.1
          have h2q : 2 * 2 ^ k = 2 ^ (k + 1) := by ring
          rw [h2q] at hgr
          have hpow_N : (N k) ^ (2 ^ (k + 1)) = I k (tg k) := by
            dsimp only [N]
            rw [← Real.rpow_natCast, ← Real.rpow_mul (hI_pos k).le]
            have hcast : ((2 ^ (k + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (k + 1) := by norm_cast
            rw [hcast, inv_mul_cancel₀ (by positivity), Real.rpow_one]
          have hpow_M : M_k ^ (2 ^ (k + 1)) =
              Real.exp (4 * ((2 ^ k : ℕ) : ℝ) ^ 2 * G * Δ) * I k (tg k) := by
            dsimp only [M_k]
            rw [mul_pow, hpow_N, ← Real.exp_nat_mul]
            congr 2
            push_cast
            rw [pow_succ]
            ring
          rw [hpow_M]
          have hexp_le : Real.exp (4 * ((2 ^ k : ℕ) : ℝ) ^ 2 * G * (s - tg k)) ≤
              Real.exp (4 * ((2 ^ k : ℕ) : ℝ) ^ 2 * G * Δ) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by dsimp only [Δ]; linarith [hs.2])
              (by positivity))
          exact hgr.trans (mul_le_mul_of_nonneg_right hexp_le (hI_pos k).le)
        let L_k : ℝ := 4 * ((2 ^ (k + 1) : ℕ) : ℝ) ^ 2 * G + M_ρ
        have hstep_k := hstep k M_k hM_k_pos hgr_le
        have hI_next : I (k + 1) (tg (k + 1)) ≤
            M_k ^ (2 ^ (k + 2)) * Real.exp (L_k * Δ) *
              ((3 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / θ₁) * K) := by
          have hpos_fac : 0 < M_k ^ (((2 ^ (k + 2) : ℕ) : ℝ)) * Real.exp (L_k * Δ) :=
            mul_pos (Real.rpow_pos_of_pos hM_k_pos _) (Real.exp_pos _)
          have hmul := mul_le_mul_of_nonneg_left hstep_k hpos_fac.le
          have hcancel : M_k ^ (((2 ^ (k + 2) : ℕ) : ℝ)) * Real.exp (L_k * Δ) *
              (M_k ^ (-((2 ^ (k + 2) : ℕ) : ℝ)) * Real.exp (-L_k * Δ) *
                I (k + 1) (tg (k + 1))) =
              I (k + 1) (tg (k + 1)) := by
            have h1 :
                M_k ^ (((2 ^ (k + 2) : ℕ) : ℝ)) * M_k ^ (-((2 ^ (k + 2) : ℕ) : ℝ)) = 1 := by
              rw [← Real.rpow_add hM_k_pos, add_neg_cancel, Real.rpow_zero]
            have h2 : Real.exp (L_k * Δ) * Real.exp (-L_k * Δ) = 1 := by
              rw [← Real.exp_add, show L_k * Δ + -L_k * Δ = 0 by ring, Real.exp_zero]
            calc M_k ^ (((2 ^ (k + 2) : ℕ) : ℝ)) * Real.exp (L_k * Δ) *
                  (M_k ^ (-((2 ^ (k + 2) : ℕ) : ℝ)) * Real.exp (-L_k * Δ) *
                    I (k + 1) (tg (k + 1)))
                = (M_k ^ (((2 ^ (k + 2) : ℕ) : ℝ)) * M_k ^ (-((2 ^ (k + 2) : ℕ) : ℝ))) *
                  (Real.exp (L_k * Δ) * Real.exp (-L_k * Δ)) * I (k + 1) (tg (k + 1)) := by ring
              _ = I (k + 1) (tg (k + 1)) := by rw [h1, h2]; ring
          rw [hcancel, Real.rpow_natCast] at hmul
          exact hmul
        have hinv_eq : (((2 : ℝ) ^ (k + 2))⁻¹) = (1 / 2 : ℝ) ^ (k + 2) := by
          rw [one_div, inv_pow]
        have hN_step : N (k + 1) ≤
            Real.exp (6 * G * t * (2 / 3 : ℝ) ^ (k + 1) + M_ρ * Δ) *
              (3 : ℝ) ^ ((1 / θ₁) * (((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 2))) *
              K ^ ((1 / 2 : ℝ) ^ (k + 2)) * N k := by
          have hr := Real.rpow_le_rpow (hI_pos (k + 1)).le hI_next
            (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 2)))
          have h1 : (M_k ^ (2 ^ (k + 2))) ^ (((2 : ℝ) ^ (k + 2))⁻¹) = M_k := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hM_k_pos.le]
            have hcast : ((2 ^ (k + 2) : ℕ) : ℝ) = (2 : ℝ) ^ (k + 2) := by norm_cast
            rw [hcast, mul_inv_cancel₀ (by positivity), Real.rpow_one]
          have h2 : (Real.exp (L_k * Δ)) ^ (((2 : ℝ) ^ (k + 2))⁻¹) =
              Real.exp (L_k * Δ * ((2 : ℝ) ^ (k + 2))⁻¹) := by
            rw [← Real.exp_mul]
          have h3 : ((3 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / θ₁)) ^ (((2 : ℝ) ^ (k + 2))⁻¹) =
              (3 : ℝ) ^ ((1 / θ₁) * (((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 2))) := by
            rw [← Real.rpow_mul (by norm_num), hinv_eq]
            congr 1; ring
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (Real.exp_nonneg _),
            Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) hK.le,
            h1, h2, h3, hinv_eq] at hr
          have hexp_comb : M_k * Real.exp (L_k * Δ * (1 / 2 : ℝ) ^ (k + 2)) ≤
              Real.exp (6 * G * t * (2 / 3 : ℝ) ^ (k + 1) + M_ρ * Δ) * N k := by
            dsimp only [M_k]
            rw [show Real.exp (((2 : ℝ) ^ (k + 1)) * G * Δ) * N k *
                  Real.exp (L_k * Δ * (1 / 2 : ℝ) ^ (k + 2)) =
                Real.exp (((2 : ℝ) ^ (k + 1)) * G * Δ +
                  L_k * Δ * (1 / 2 : ℝ) ^ (k + 2)) * N k by
              rw [Real.exp_add]; ring]
            refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hN_pos k).le
            have hhalf_le : (1 / 2 : ℝ) ^ (k + 2) ≤ 1 :=
              pow_le_one₀ (by positivity) (by norm_num)
            have hG_term : (2 : ℝ) ^ (k + 1) * G * Δ +
                4 * ((2 ^ (k + 1) : ℕ) : ℝ) ^ 2 * G * Δ * (1 / 2 : ℝ) ^ (k + 2) =
                6 * G * t * (2 / 3 : ℝ) ^ (k + 1) := by
              have hcast : ((2 ^ (k + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (k + 1) := by norm_cast
              have hpow2 : (2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 2) = 1 / 2 := by
                rw [pow_succ (1 / 2 : ℝ) (k + 1), ← mul_assoc, ← mul_pow]
                norm_num
              have h23 :
                  (2 : ℝ) ^ (k + 1) * (1 / 3 : ℝ) ^ (k + 1) = (2 / 3 : ℝ) ^ (k + 1) := by
                rw [← mul_pow]; norm_num
              rw [hcast, hΔ_eq]
              calc (2 : ℝ) ^ (k + 1) * G * (2 * (1 / 3 : ℝ) ^ (k + 1) * t) +
                    4 * ((2 : ℝ) ^ (k + 1)) ^ 2 * G * (2 * (1 / 3 : ℝ) ^ (k + 1) * t) *
                      (1 / 2 : ℝ) ^ (k + 2)
                  = 2 * G * t * ((2 : ℝ) ^ (k + 1) * (1 / 3 : ℝ) ^ (k + 1)) +
                    8 * G * t * ((2 : ℝ) ^ (k + 1) * (1 / 3 : ℝ) ^ (k + 1)) *
                      ((2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 2)) := by ring
                _ = 2 * G * t * (2 / 3 : ℝ) ^ (k + 1) +
                    8 * G * t * (2 / 3 : ℝ) ^ (k + 1) * (1 / 2) := by rw [h23, hpow2]
                _ = 6 * G * t * (2 / 3 : ℝ) ^ (k + 1) := by ring
            have hM_term : M_ρ * Δ * (1 / 2 : ℝ) ^ (k + 2) ≤ M_ρ * Δ :=
              (mul_le_mul_of_nonneg_left hhalf_le
                (mul_nonneg hM_ρ hΔ_pos.le)).trans_eq (mul_one _)
            dsimp only [L_k]
            linarith
          have hfac_nn :
              0 ≤ (3 : ℝ) ^ ((1 / θ₁) * (((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 2))) *
                K ^ ((1 / 2 : ℝ) ^ (k + 2)) := by positivity
          have hN_eq : N (k + 1) = I (k + 1) (tg (k + 1)) ^ ((1 / 2 : ℝ) ^ (k + 2)) := by
            dsimp only [N]; rw [hinv_eq]
          rw [hN_eq]
          calc I (k + 1) (tg (k + 1)) ^ ((1 / 2 : ℝ) ^ (k + 2))
              ≤ (M_k * Real.exp (L_k * Δ * (1 / 2 : ℝ) ^ (k + 2))) *
                  ((3 : ℝ) ^ ((1 / θ₁) * (((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 2))) *
                    K ^ ((1 / 2 : ℝ) ^ (k + 2))) := hr
            _ ≤ (Real.exp (6 * G * t * (2 / 3 : ℝ) ^ (k + 1) + M_ρ * Δ) * N k) *
                  ((3 : ℝ) ^ ((1 / θ₁) * (((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 2))) *
                    K ^ ((1 / 2 : ℝ) ^ (k + 2))) :=
                mul_le_mul_of_nonneg_right hexp_comb hfac_nn
            _ = Real.exp (6 * G * t * (2 / 3 : ℝ) ^ (k + 1) + M_ρ * Δ) *
                  (3 : ℝ) ^ ((1 / θ₁) * (((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 2))) *
                  K ^ ((1 / 2 : ℝ) ^ (k + 2)) * N k := by ring
        calc N (k + 1)
            ≤ Real.exp (6 * G * t * (2 / 3 : ℝ) ^ (k + 1) + M_ρ * Δ) *
                (3 : ℝ) ^ ((1 / θ₁) * (((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 2))) *
                K ^ ((1 / 2 : ℝ) ^ (k + 2)) * N k := hN_step
          _ ≤ Real.exp (6 * G * t * (2 / 3 : ℝ) ^ (k + 1) + M_ρ * Δ) *
                (3 : ℝ) ^ ((1 / θ₁) * (((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 2))) *
                K ^ ((1 / 2 : ℝ) ^ (k + 2)) *
                (Real.exp (6 * G * t * (∑ j ∈ Finset.range k, (2 / 3 : ℝ) ^ (j + 1)) +
                    M_ρ * tg k) *
                  (3 : ℝ) ^ ((1 / θ₁) *
                    ∑ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (j + 2)) *
                  K ^ (∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ (j + 2)) * N 0) :=
              mul_le_mul_of_nonneg_left ih (by positivity)
          _ = (Real.exp (6 * G * t * (2 / 3 : ℝ) ^ (k + 1) + M_ρ * Δ) *
                Real.exp (6 * G * t * (∑ j ∈ Finset.range k, (2 / 3 : ℝ) ^ (j + 1)) +
                    M_ρ * tg k)) *
              ((3 : ℝ) ^ ((1 / θ₁) * (((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 2))) *
                (3 : ℝ) ^ ((1 / θ₁) *
                  ∑ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (j + 2))) *
              (K ^ ((1 / 2 : ℝ) ^ (k + 2)) *
                K ^ (∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ (j + 2))) * N 0 := by ring
          _ = Real.exp (6 * G * t * (∑ j ∈ Finset.range (k + 1), (2 / 3 : ℝ) ^ (j + 1)) +
                M_ρ * tg (k + 1)) *
              (3 : ℝ) ^ ((1 / θ₁) *
                ∑ j ∈ Finset.range (k + 1), ((j + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (j + 2)) *
              K ^ (∑ j ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ (j + 2)) * N 0 := by
              have hexp_eq :
                  (6 * G * t * (2 / 3 : ℝ) ^ (k + 1) + M_ρ * Δ) +
                    (6 * G * t * (∑ j ∈ Finset.range k, (2 / 3 : ℝ) ^ (j + 1)) +
                      M_ρ * tg k) =
                  6 * G * t * (∑ j ∈ Finset.range (k + 1), (2 / 3 : ℝ) ^ (j + 1)) +
                    M_ρ * tg (k + 1) := by
                rw [Finset.sum_range_succ]; dsimp only [Δ]; ring
              have h3_eq :
                  (1 / θ₁) * (((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 2)) +
                    (1 / θ₁) *
                      ∑ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (j + 2) =
                  (1 / θ₁) *
                    ∑ j ∈ Finset.range (k + 1),
                      ((j + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (j + 2) := by
                rw [Finset.sum_range_succ]; ring
              have hK_eq :
                  (1 / 2 : ℝ) ^ (k + 2) + ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ (j + 2) =
                  ∑ j ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ (j + 2) := by
                rw [Finset.sum_range_succ]; ring
              rw [← Real.exp_add, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
                ← Real.rpow_add hK, hexp_eq, h3_eq, hK_eq]
  -- Now transport from `tg n` to `t` via Grönwall and take `n → ∞`.
  let B : ℕ → ℝ := fun n ↦
    Real.exp (14 * G * t + M_ρ * t) * (3 : ℝ) ^ (1 / θ₁) *
      K ^ (1 / 2 - (1 / 2 : ℝ) ^ (n + 1)) * N 0
  have hB_lim : Tendsto B atTop (nhds C_fin) := by
    have hK_lim : Tendsto (fun n : ℕ ↦ K ^ (1 / 2 - (1 / 2 : ℝ) ^ (n + 1)))
        atTop (nhds (K ^ (1 / 2 : ℝ))) := by
      have hexp : Tendsto (fun n : ℕ ↦ 1 / 2 - (1 / 2 : ℝ) ^ (n + 1))
          atTop (nhds (1 / 2 : ℝ)) := by
        simpa only [Function.comp_def, sub_zero] using tendsto_const_nhds.sub
          ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num)).comp (tendsto_add_atTop_nat 1))
      exact (Real.continuousAt_const_rpow hK.ne').tendsto.comp hexp
    have h1 := (hK_lim.const_mul
      (Real.exp (14 * G * t + M_ρ * t) * (3 : ℝ) ^ (1 / θ₁))).mul_const (N 0)
    have hC_eq : Real.exp (14 * G * t + M_ρ * t) * (3 : ℝ) ^ (1 / θ₁) *
        K ^ (1 / 2 : ℝ) * N 0 = C_fin := by dsimp only [C_fin]; rw [hN0]
    rw [← hC_eq]
    exact h1.congr fun n ↦ rfl
  have hbound_t : ∀ n : ℕ, (I n t) ^ (((2 : ℝ) ^ (n + 1))⁻¹) ≤ B n := by
    intro n
    have hgr := truncSemigroup_tiltedMoment_gronwall hsys hρ hM_φ hL_φ hG hM_f
      hφ_m hφ_bd hφ_lip hgauge hf_nn hf_le (q := 2 ^ n) Nat.one_le_two_pow
      (htg_nn n) (htg_le n)
    have h2q : 2 * 2 ^ n = 2 ^ (n + 1) := by ring
    rw [h2q] at hgr
    have hr := Real.rpow_le_rpow (hI_nn n t ht.le) hgr
      (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1)))
    rw [Real.mul_rpow (Real.exp_nonneg _) (hI_pos n).le, ← Real.exp_mul] at hr
    have htail_exp : 4 * ((2 ^ n : ℕ) : ℝ) ^ 2 * G * (t - tg n) * ((2 : ℝ) ^ (n + 1))⁻¹ ≤
        2 * G * t := by
      have hcast : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by norm_cast
      have hrem : t - tg n = (1 / 3 : ℝ) ^ n * t := by dsimp only [tg]; ring
      have hpow : 4 * ((2 : ℝ) ^ n) ^ 2 * ((2 : ℝ) ^ (n + 1))⁻¹ = 2 * (2 : ℝ) ^ n := by
        rw [pow_succ (2 : ℝ) n]
        field_simp [show (2 : ℝ) ^ n ≠ 0 by positivity]
        ring
      have h23_le : (2 / 3 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      have hprod : (2 : ℝ) ^ n * (1 / 3 : ℝ) ^ n = (2 / 3 : ℝ) ^ n := by
        rw [← mul_pow]; norm_num
      rw [hcast, hrem]
      calc 4 * ((2 : ℝ) ^ n) ^ 2 * G * ((1 / 3 : ℝ) ^ n * t) * ((2 : ℝ) ^ (n + 1))⁻¹
          = (4 * ((2 : ℝ) ^ n) ^ 2 * ((2 : ℝ) ^ (n + 1))⁻¹) *
              (1 / 3 : ℝ) ^ n * (G * t) := by ring
        _ = 2 * ((2 : ℝ) ^ n * (1 / 3 : ℝ) ^ n) * (G * t) := by rw [hpow]; ring
        _ = 2 * (2 / 3 : ℝ) ^ n * (G * t) := by rw [hprod]
        _ ≤ 2 * 1 * (G * t) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h23_le (by positivity))
              (mul_nonneg hG ht.le)
        _ = 2 * G * t := by ring
    have hN_le : N n ≤ Real.exp (12 * G * t + M_ρ * t) * (3 : ℝ) ^ (1 / θ₁) *
        K ^ (1 / 2 - (1 / 2 : ℝ) ^ (n + 1)) * N 0 := by
      refine (hN_bound n).trans ?_
      rw [sum_two_div_three_pow, sum_succ_mul_half_pow_succ, sum_half_pow_succ]
      have h1 : Real.exp (6 * G * t * (2 * (1 - (2 / 3 : ℝ) ^ n)) + M_ρ * tg n) ≤
          Real.exp (12 * G * t + M_ρ * t) := by
        refine Real.exp_le_exp.mpr ?_
        have h23 : 0 ≤ (2 / 3 : ℝ) ^ n := by positivity
        have htg1 : M_ρ * tg n ≤ M_ρ * t := mul_le_mul_of_nonneg_left (htg_le n) hM_ρ
        nlinarith [mul_nonneg hG ht.le]
      have h2 :
          (3 : ℝ) ^ ((1 / θ₁) * (1 - ((n + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (n + 1))) ≤
          (3 : ℝ) ^ (1 / θ₁) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hnn : 0 ≤ ((n + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by positivity
        nlinarith [one_div_pos.mpr hθ₁]
      refine mul_le_mul_of_nonneg_right ?_ (hN_pos 0).le
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hK.le _)
      exact mul_le_mul h1 h2 (Real.rpow_nonneg (by norm_num) _) (Real.exp_nonneg _)
    calc (I n t) ^ (((2 : ℝ) ^ (n + 1))⁻¹)
        ≤ Real.exp (4 * ((2 ^ n : ℕ) : ℝ) ^ 2 * G * (t - tg n) * ((2 : ℝ) ^ (n + 1))⁻¹) *
            N n := hr
      _ ≤ Real.exp (2 * G * t) * (Real.exp (12 * G * t + M_ρ * t) * (3 : ℝ) ^ (1 / θ₁) *
            K ^ (1 / 2 - (1 / 2 : ℝ) ^ (n + 1)) * N 0) :=
          mul_le_mul (Real.exp_le_exp.mpr htail_exp) hN_le (hN_pos n).le (Real.exp_nonneg _)
      _ = B n := by
          dsimp only [B]
          rw [show Real.exp (2 * G * t) *
                (Real.exp (12 * G * t + M_ρ * t) * (3 : ℝ) ^ (1 / θ₁) *
                  K ^ (1 / 2 - (1 / 2 : ℝ) ^ (n + 1)) * N 0) =
              (Real.exp (2 * G * t) * Real.exp (12 * G * t + M_ρ * t)) * (3 : ℝ) ^ (1 / θ₁) *
                K ^ (1 / 2 - (1 / 2 : ℝ) ^ (n + 1)) * N 0 by ring,
            ← Real.exp_add]
          congr 4; ring
  -- Conclude via a measurable representative of `e^φ Q_ρ(t) f`.
  obtain ⟨w, hw_L2, hw_dom, hw_ae, hw_bd⟩ :=
    truncSemigroup_exists_rep hsys hρ ht hM_f hf_nn hf_le
  let v : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp (φ x) * w x
  have hv_m : Measurable v := (Real.continuous_exp.measurable.comp hφ_m).mul hw_dom.1
  have hv_ae : v =ᵐ[volume] fun x ↦ Real.exp (φ x) * Q.op t f x := by
    filter_upwards [hw_ae] with x hx; dsimp only [v]; rw [hx]
  have hv_L2 : MemLp v 2 volume :=
    (mem_dirichletDomain_exp_mul hsys.admissible hL_φ hφ_m hφ_bd hφ_lip hw_L2 hw_dom).1
  have hv_int : ∀ n : ℕ, Integrable (fun x ↦ (v x) ^ (2 ^ (n + 1))) volume := fun n ↦
    (integrable_tilted_pow hsys hρ hM_f hφ_m hφ_bd hf_nn hf_le ht.le (by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos n))).congr
      (by filter_upwards [hv_ae] with x hx; rw [hx])
  have hv_le := ae_le_of_pow_moment_tendsto hv_m hv_L2
    (ae_of_all _ fun x ↦ mul_nonneg (Real.exp_nonneg _) (hw_bd x).1)
    hv_int hC_nn hB_lim fun n ↦ by
      have heq : ∫ x, (v x) ^ (2 ^ (n + 1)) = I n t :=
        integral_congr_ae (by filter_upwards [hv_ae] with x hx; rw [hx])
      rw [heq]; exact hbound_t n
  filter_upwards [hv_le, hv_ae] with x h1 h2
  rwa [← h2]

private lemma inv_three_pow_rpow_eq (k : ℕ) {θ : ℝ} (hθ : θ ≠ 0) :
    ((1 / 3 : ℝ) ^ (k + 1)) ^ (-1 / θ) = (3 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / θ) := by
  have h1 : (1 / 3 : ℝ) ^ (k + 1) = ((3 : ℝ) ^ (k + 1))⁻¹ := by rw [one_div, inv_pow]
  rw [h1, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
    ← Real.rpow_natCast (3 : ℝ), ← Real.rpow_mul (by norm_num)]
  congr 1
  field_simp [hθ]

private lemma davies_massive_step (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {c_N M_ρ ρ M_φ L_φ G M_f t M_k : ℝ} (hc_N : 0 < c_N) (hM_ρ : 0 ≤ M_ρ)
    (hρ : 0 < ρ) (hM_φ : 0 ≤ M_φ) (hL_φ : 0 ≤ L_φ) (hG : 0 ≤ G) (hM_f : 0 ≤ M_f)
    (ht : 0 < t) (hM_k : 0 < M_k)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_m : Measurable φ)
    (hφ_bd : ∀ x, |φ x| ≤ M_φ) (hφ_lip : ∀ x y, |φ x - φ y| ≤ L_φ * ‖x - y‖)
    (hgauge : ∀ x,
      ∫ y, daviesJumpGauge (φ x - φ y) * aronsonTruncJK β α ψ κ ρ x y ≤ G)
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hf_nn : ∀ᵐ x, 0 ≤ f x) (hf_le : ∀ᵐ x, f x ≤ M_f)
    (hnash : ∀ {u : EuclideanSpace ℝ (Fin d) → ℝ},
      Integrable u volume → MemLp u 2 volume →
      u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ → 0 < ∫ x, |u x| →
      c_N * ((∫ x, (u x) ^ 2) / (∫ x, |u x|) ^ 2) ^ (α / (d : ℝ)) * (∫ x, (u x) ^ 2) ≤
        (1 / 2 : ℝ) * truncDirichletForm β α ψ κ ρ u u + M_ρ * ∫ x, (u x) ^ 2)
    (k : ℕ)
    (hgr_le : ∀ s ∈ Icc ((1 - (1 / 3 : ℝ) ^ k) * t) ((1 - (1 / 3 : ℝ) ^ (k + 1)) * t),
      ∫ x, (Real.exp (φ x) * (truncSemigroup hsys hρ).op s f x) ^ (2 ^ (k + 1)) ≤
        M_k ^ (2 ^ (k + 1))) :
    let a : ℝ := (1 - (1 / 3 : ℝ) ^ k) * t
    let b : ℝ := (1 - (1 / 3 : ℝ) ^ (k + 1)) * t
    let L_k : ℝ := 4 * ((2 ^ (k + 1) : ℕ) : ℝ) ^ 2 * G + M_ρ
    let θ₁ : ℝ := α / (d : ℝ)
    M_k ^ (-((2 ^ (k + 2) : ℕ) : ℝ)) * Real.exp (-L_k * (b - a)) *
      (∫ x, (Real.exp (φ x) * (truncSemigroup hsys hρ).op b f x) ^ (2 ^ (k + 2))) ≤
      (3 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / θ₁) * (2 * c_N * θ₁ * t) ^ (-1 / θ₁) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hsys.admissible.one_le_dim
  have hθ₁ : 0 < α / (d : ℝ) := div_pos hsys.admissible.alpha_pos hd_pos
  let θ₁ : ℝ := α / (d : ℝ)
  let a : ℝ := (1 - (1 / 3 : ℝ) ^ k) * t
  let b : ℝ := (1 - (1 / 3 : ℝ) ^ (k + 1)) * t
  let L_k : ℝ := 4 * ((2 ^ (k + 1) : ℕ) : ℝ) ^ 2 * G + M_ρ
  let I : ℝ → ℝ := fun s ↦
    ∫ x, (Real.exp (φ x) * (truncSemigroup hsys hρ).op s f x) ^ (2 ^ (k + 2))
  let c_fac : ℝ := M_k ^ (-((2 ^ (k + 2) : ℕ) : ℝ))
  let H : ℝ → ℝ := fun s ↦ c_fac * Real.exp (-L_k * (s - a)) * I s
  have ha_nn : 0 ≤ a :=
    mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (by positivity) (by norm_num))) ht.le
  have hab : a < b := by
    have hlt : (1 / 3 : ℝ) ^ (k + 1) < (1 / 3 : ℝ) ^ k := by
      rw [pow_succ]; nlinarith [pow_pos (by positivity : (0 : ℝ) < 1 / 3) k]
    dsimp only [a, b]; nlinarith
  have hba : b - a = 2 * (1 / 3 : ℝ) ^ (k + 1) * t := by dsimp only [a, b]; rw [pow_succ]; ring
  have hc_pos : 0 < c_fac := Real.rpow_pos_of_pos hM_k _
  have h2q : 2 * 2 ^ (k + 1) = 2 ^ (k + 2) := by ring
  have hI_cont : ContinuousOn I (Icc a b) := by
    have hc := truncSemigroup_tiltedMoment_continuousOn hsys hρ hM_f hφ_m hφ_bd hf_nn hf_le
      (q := 2 ^ (k + 1)) Nat.one_le_two_pow
    simpa only [h2q] using hc.mono (fun s (hs : s ∈ Icc a b) ↦ ha_nn.trans hs.1)
  have hH_cont : ContinuousOn H (Icc a b) :=
    (continuousOn_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn).mul hI_cont
  have hdecay : H b ≤ (c_N * θ₁ * (b - a)) ^ (-1 / θ₁) := by
    refine dini_power_decay_le hab hc_N hθ₁ hH_cont fun s hs hHs ε hε ↦ ?_
    have hs_pos : 0 < s := lt_of_le_of_lt ha_nn hs.1
    obtain ⟨v, hvq_L2, hvq_dom, hv_bd, hv_ae, hdini_I⟩ :=
      truncSemigroup_tiltedMoment_dini_le hsys hρ hM_φ hL_φ hG hM_f
        hφ_m hφ_bd hφ_lip hgauge hf_nn hf_le (q := 2 ^ (k + 1)) Nat.one_le_two_pow hs_pos
    let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ v x ^ (2 ^ (k + 1))
    have hu_nn : ∀ x, 0 ≤ u x := fun x ↦ pow_nonneg (hv_bd x).1 _
    have hu_sq_eq : ∫ x, (u x) ^ 2 = I s := by
      refine integral_congr_ae ?_
      filter_upwards [hv_ae] with x hx
      dsimp only [u]; rw [← pow_mul, hx, show 2 ^ (k + 1) * 2 = 2 ^ (k + 2) by ring]
    have hu_L1 : Integrable u volume := by
      have hint1 := integrable_tilted_pow hsys hρ hM_f hφ_m hφ_bd hf_nn hf_le hs_pos.le
        (show 2 ≤ 2 ^ (k + 1) by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos k))
      exact hint1.congr (by filter_upwards [hv_ae] with x hx; dsimp only [u]; rw [hx])
    have hu_abs_eq : ∫ x, |u x| =
        ∫ x, (Real.exp (φ x) * (truncSemigroup hsys hρ).op s f x) ^ (2 ^ (k + 1)) := by
      refine integral_congr_ae ?_
      filter_upwards [hv_ae] with x hx
      rw [abs_of_nonneg (hu_nn x)]; dsimp only [u]; rw [hx]
    have hIs_pos : 0 < I s := by
      by_contra hle; push Not at hle
      have : H s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hc_pos.le (Real.exp_nonneg _)) hle
      linarith
    have hI1_pos : 0 < ∫ x, |u x| := by
      by_contra hle; push Not at hle
      have h0 : ∫ x, |u x| = 0 := le_antisymm hle (integral_nonneg fun x ↦ abs_nonneg _)
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x ↦ abs_nonneg (u x))
        hu_L1.abs).mp h0
      have hI0 : I s = 0 := by
        rw [← hu_sq_eq]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hae0] with x hx
        have hux : u x = 0 := abs_eq_zero.mp (by simpa only [Pi.zero_apply] using hx)
        simp [hux]
      linarith
    have hN_ineq := hnash hu_L1 hvq_L2 hvq_dom hI1_pos
    rw [hu_sq_eq] at hN_ineq
    have hI1_le : ∫ x, |u x| ≤ M_k ^ (2 ^ (k + 1)) := by
      rw [hu_abs_eq]; exact hgr_le s ⟨hs.1.le, hs.2⟩
    have hI1_sq_le : (∫ x, |u x|) ^ 2 ≤ M_k ^ (2 ^ (k + 2)) := by
      have hsq := pow_le_pow_left₀ hI1_pos.le hI1_le 2
      rwa [← pow_mul, show 2 ^ (k + 1) * 2 = 2 ^ (k + 2) by ring] at hsq
    have hHs_le_v : H s ≤ I s / (∫ x, |u x|) ^ 2 := by
      have he_le : Real.exp (-L_k * (s - a)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          have hL_nn : 0 ≤ L_k := by dsimp only [L_k]; positivity
          nlinarith [hs.1])
      have hinv_le : c_fac ≤ ((∫ x, |u x|) ^ 2)⁻¹ := by
        dsimp only [c_fac]
        rw [Real.rpow_neg hM_k.le, Real.rpow_natCast]
        exact inv_anti₀ (sq_pos_of_pos hI1_pos) hI1_sq_le
      calc H s = c_fac * Real.exp (-L_k * (s - a)) * I s := rfl
        _ ≤ c_fac * 1 * I s :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he_le hc_pos.le) hIs_pos.le
        _ = c_fac * I s := by rw [mul_one]
        _ ≤ ((∫ x, |u x|) ^ 2)⁻¹ * I s := mul_le_mul_of_nonneg_right hinv_le hIs_pos.le
        _ = I s / (∫ x, |u x|) ^ 2 := by rw [div_eq_inv_mul]
    have hD_le : c_N * (H s) ^ θ₁ * I s ≤
        (1 / 2 : ℝ) * truncDirichletForm β α ψ κ ρ u u + M_ρ * I s := by
      have hrp := Real.rpow_le_rpow hHs.le hHs_le_v hθ₁.le
      have h1 : c_N * (H s) ^ θ₁ * I s ≤ c_N * (I s / (∫ x, |u x|) ^ 2) ^ θ₁ * I s :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrp hc_N.le) hIs_pos.le
      exact h1.trans hN_ineq
    have hdini_comb : ∀ ε' > 0, ∀ᶠ h in nhdsWithin 0 (Ioi 0),
        (I s - I (s - h)) / h < L_k * I s - c_N * (H s) ^ θ₁ * I s + ε' := by
      intro ε' hε'
      filter_upwards [hdini_I ε' hε'] with h hh
      simp only [h2q] at hh
      dsimp only [I, L_k, u] at hh hD_le ⊢
      linarith
    have hstep_H := exp_damped_dini_lt hc_pos hs hI_cont hdini_comb ε hε
    have hHpow : c_fac * Real.exp (-L_k * (s - a)) * (c_N * (H s) ^ θ₁ * I s) =
        c_N * (H s) ^ (1 + θ₁) := by
      rw [Real.rpow_add hHs, Real.rpow_one]
      dsimp only [H]; ring
    filter_upwards [hstep_H] with h hh
    dsimp only [H]
    linarith
  refine hdecay.trans_eq ?_
  rw [hba, show c_N * θ₁ * (2 * (1 / 3 : ℝ) ^ (k + 1) * t) =
    (1 / 3 : ℝ) ^ (k + 1) * (2 * c_N * θ₁ * t) by ring,
    Real.mul_rpow (by positivity) (by positivity), inv_three_pow_rpow_eq k hθ₁.ne']

/-- Massive single-regime Davies $L^2 \to L^\infty$ ultracontractivity for $Q_\rho(t)$ ($0 < \rho$):
there exist constants $C > 0, C_M > 0$ depending only on $(d, \beta, \alpha, \psi, \kappa)$ such
that for every $\rho > 0$, bounded Lipschitz $\varphi$ with truncated gauge $\le G$, bounded
nonnegative $f \in L^2$, and $t > 0$,
$$e^{\varphi(x)} (Q_\rho(t) f)(x) \le C\,t^{-d / (2\alpha)}
  \exp\!\left(14 G t + C_M \rho_0^{-\alpha} t\right)
  \left(\int (e^{\varphi} f)^2\right)^{1/2} \quad \text{a.e. } x,$$
where $\rho_0 = \rho$ if $\beta = 0$ and $\rho_0 = \min(\rho, 1)$ if $\beta \neq 0$. -/
theorem davies_L2_to_Linf_massive (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) :
    ∃ C > 0, ∃ C_M > 0, ∀ {ρ M_φ L_φ G M_f t : ℝ},
      (hρ : 0 < ρ) → 0 ≤ M_φ → 0 ≤ L_φ → 0 ≤ G → 0 ≤ M_f → 0 < t →
      ∀ {φ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable φ →
        (∀ x, |φ x| ≤ M_φ) → (∀ x y, |φ x - φ y| ≤ L_φ * ‖x - y‖) →
        (∀ x, ∫ y, daviesJumpGauge (φ x - φ y) * aronsonTruncJK β α ψ κ ρ x y ≤ G) →
      ∀ {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))},
        (∀ᵐ x, 0 ≤ f x) → (∀ᵐ x, f x ≤ M_f) →
        let ρ₀ : ℝ := if β = 0 then ρ else min ρ 1
        ∀ᵐ x, Real.exp (φ x) * (truncSemigroup hsys hρ).op t f x ≤
          C * t ^ (-(d : ℝ) / (2 * α)) *
            Real.exp (14 * G * t + C_M * ρ₀ ^ (-α) * t) *
            (∫ y, (Real.exp (φ y) * f y) ^ 2) ^ (1 / 2 : ℝ) := by
  obtain ⟨c_N, hc_N, C_M, hC_M, hnash⟩ := nash_massive_truncDirichletForm hsys.admissible
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hsys.admissible.one_le_dim
  have hα_pos : 0 < α := hsys.admissible.alpha_pos
  let θ₁ : ℝ := α / (d : ℝ)
  have hθ₁ : 0 < θ₁ := div_pos hα_pos hd_pos
  let C : ℝ := (3 : ℝ) ^ (1 / θ₁) * (2 * c_N * θ₁) ^ (-(d : ℝ) / (2 * α))
  have hC : 0 < C := by positivity
  refine ⟨C, hC, C_M, hC_M, fun {ρ M_φ L_φ G M_f t} hρ hM_φ hL_φ hG hM_f ht
    {φ} hφ_m hφ_bd hφ_lip hgauge {f} hf_nn hf_le ↦ ?_⟩
  let ρ₀ : ℝ := if β = 0 then ρ else min ρ 1
  have hρ₀_pos : 0 < ρ₀ := by
    dsimp only [ρ₀]; split_ifs
    · exact hρ
    · exact lt_min hρ zero_lt_one
  let M_ρ : ℝ := C_M * ρ₀ ^ (-α)
  have hM_ρ : 0 ≤ M_ρ := mul_nonneg hC_M.le (Real.rpow_nonneg hρ₀_pos.le _)
  let K : ℝ := (2 * c_N * θ₁ * t) ^ (-1 / θ₁)
  have hK : 0 < K := Real.rpow_pos_of_pos (by positivity) _
  have hcore := dyadic_iteration_core hsys hρ hM_φ hL_φ hG hM_f hM_ρ hθ₁ hK ht
    hφ_m hφ_bd hφ_lip hgauge hf_nn hf_le fun k M_k hM_k hgr_le ↦
      davies_massive_step hsys hc_N hM_ρ hρ hM_φ hL_φ hG hM_f ht hM_k
        hφ_m hφ_bd hφ_lip hgauge hf_nn hf_le
        (fun hu1 hu2 hudom hpos ↦ hnash hρ hu1 hu2 hudom hpos) k hgr_le
  filter_upwards [hcore] with x hx
  refine hx.trans_eq ?_
  have hK_half : K ^ (1 / 2 : ℝ) =
      (2 * c_N * θ₁) ^ (-(d : ℝ) / (2 * α)) * t ^ (-(d : ℝ) / (2 * α)) := by
    dsimp only [K]
    rw [← Real.rpow_mul (by positivity),
      show (-1 / θ₁) * (1 / 2 : ℝ) = -(d : ℝ) / (2 * α) by
        dsimp only [θ₁]; field_simp [hd_pos.ne', hα_pos.ne'],
      Real.mul_rpow (by positivity) ht.le]
  rw [hK_half]
  dsimp only [C, M_ρ]
  ring

private lemma davies_twoRegime_step (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {c_N ρ M_φ L_φ G M_f t M_k : ℝ} (hc_N : 0 < c_N)
    (hρ : 1 ≤ ρ) (hM_φ : 0 ≤ M_φ) (hL_φ : 0 ≤ L_φ) (hG : 0 ≤ G) (hM_f : 0 ≤ M_f)
    (ht : 0 < t) (hM_k : 0 < M_k)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_m : Measurable φ)
    (hφ_bd : ∀ x, |φ x| ≤ M_φ) (hφ_lip : ∀ x y, |φ x - φ y| ≤ L_φ * ‖x - y‖)
    (hgauge : ∀ x,
      ∫ y, daviesJumpGauge (φ x - φ y) * aronsonTruncJK β α ψ κ ρ x y ≤ G)
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hf_nn : ∀ᵐ x, 0 ≤ f x) (hf_le : ∀ᵐ x, f x ≤ M_f)
    (hnash : ∀ {u : EuclideanSpace ℝ (Fin d) → ℝ},
      Integrable u volume → MemLp u 2 volume →
      u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ → 0 < ∫ x, |u x| →
      let v : ℝ := (∫ x, (u x) ^ 2) / (∫ x, |u x|) ^ 2
      c_N * min (v ^ (α / (d : ℝ))) (v ^ ((2 : ℝ) / (d : ℝ))) * (∫ x, (u x) ^ 2) ≤
        (1 / 2 : ℝ) * truncDirichletForm β α ψ κ ρ u u)
    (k : ℕ)
    (hgr_le : ∀ s ∈ Icc ((1 - (1 / 3 : ℝ) ^ k) * t) ((1 - (1 / 3 : ℝ) ^ (k + 1)) * t),
      ∫ x, (Real.exp (φ x) * (truncSemigroup hsys (zero_lt_one.trans_le hρ)).op s f x) ^
          (2 ^ (k + 1)) ≤ M_k ^ (2 ^ (k + 1))) :
    let a : ℝ := (1 - (1 / 3 : ℝ) ^ k) * t
    let b : ℝ := (1 - (1 / 3 : ℝ) ^ (k + 1)) * t
    let L_k : ℝ := 4 * ((2 ^ (k + 1) : ℕ) : ℝ) ^ 2 * G + 0
    let θ₁ : ℝ := α / (d : ℝ)
    let θ₂ : ℝ := (2 : ℝ) / (d : ℝ)
    M_k ^ (-((2 ^ (k + 2) : ℕ) : ℝ)) * Real.exp (-L_k * (b - a)) *
      (∫ x, (Real.exp (φ x) * (truncSemigroup hsys (zero_lt_one.trans_le hρ)).op b f x) ^
        (2 ^ (k + 2))) ≤
      (3 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / θ₁) *
        max ((c_N * θ₁ * t) ^ (-1 / θ₁)) ((c_N * θ₂ * t) ^ (-1 / θ₂)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hsys.admissible.one_le_dim
  have hθ₁ : 0 < α / (d : ℝ) := div_pos hsys.admissible.alpha_pos hd_pos
  have hθ₂ : 0 < (2 : ℝ) / (d : ℝ) := div_pos (by norm_num) hd_pos
  have hθ₁₂ : α / (d : ℝ) ≤ (2 : ℝ) / (d : ℝ) :=
    div_le_div_of_nonneg_right hsys.admissible.alpha_lt_two.le hd_pos.le
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  let θ₁ : ℝ := α / (d : ℝ)
  let θ₂ : ℝ := (2 : ℝ) / (d : ℝ)
  let a : ℝ := (1 - (1 / 3 : ℝ) ^ k) * t
  let b : ℝ := (1 - (1 / 3 : ℝ) ^ (k + 1)) * t
  let L_k : ℝ := 4 * ((2 ^ (k + 1) : ℕ) : ℝ) ^ 2 * G + 0
  let I : ℝ → ℝ := fun s ↦
    ∫ x, (Real.exp (φ x) * (truncSemigroup hsys hρ_pos).op s f x) ^ (2 ^ (k + 2))
  let c_fac : ℝ := M_k ^ (-((2 ^ (k + 2) : ℕ) : ℝ))
  let H : ℝ → ℝ := fun s ↦ c_fac * Real.exp (-L_k * (s - a)) * I s
  have ha_nn : 0 ≤ a :=
    mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (by positivity) (by norm_num))) ht.le
  have hab : a < b := by
    have hlt : (1 / 3 : ℝ) ^ (k + 1) < (1 / 3 : ℝ) ^ k := by
      rw [pow_succ]; nlinarith [pow_pos (by positivity : (0 : ℝ) < 1 / 3) k]
    dsimp only [a, b]; nlinarith
  have hba_half : (b - a) / 2 = (1 / 3 : ℝ) ^ (k + 1) * t := by
    dsimp only [a, b]; rw [pow_succ]; ring
  have hc_pos : 0 < c_fac := Real.rpow_pos_of_pos hM_k _
  have h2q : 2 * 2 ^ (k + 1) = 2 ^ (k + 2) := by ring
  have hI_cont : ContinuousOn I (Icc a b) := by
    have hc := truncSemigroup_tiltedMoment_continuousOn hsys hρ_pos hM_f hφ_m hφ_bd hf_nn hf_le
      (q := 2 ^ (k + 1)) Nat.one_le_two_pow
    simpa only [h2q] using hc.mono (fun s (hs : s ∈ Icc a b) ↦ ha_nn.trans hs.1)
  have hH_cont : ContinuousOn H (Icc a b) :=
    (continuousOn_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn).mul hI_cont
  have hnonpos : ∀ s ∈ Ioc a b, ∀ ε > 0, ∀ᶠ h in nhdsWithin 0 (Ioi 0),
      (H s - H (s - h)) / h < ε := by
    intro s hs ε hε
    have hs_pos : 0 < s := lt_of_le_of_lt ha_nn hs.1
    obtain ⟨v, _, _, _, _, hdini_I⟩ :=
      truncSemigroup_tiltedMoment_dini_le hsys hρ_pos hM_φ hL_φ hG hM_f
        hφ_m hφ_bd hφ_lip hgauge hf_nn hf_le (q := 2 ^ (k + 1)) Nat.one_le_two_pow hs_pos
    have hE_nn : 0 ≤ truncDirichletForm β α ψ κ ρ
        (fun x ↦ v x ^ (2 ^ (k + 1))) (fun x ↦ v x ^ (2 ^ (k + 1))) :=
      truncDirichletForm_self_nonneg hsys.admissible.hasTemperingProfile
        hsys.admissible.hasEllipticHolderJumpCoeff ρ _
    have hcomb : ∀ ε' > 0, ∀ᶠ h in nhdsWithin 0 (Ioi 0),
        (I s - I (s - h)) / h < L_k * I s - 0 + ε' := by
      intro ε' hε'
      filter_upwards [hdini_I ε' hε'] with h hh
      simp only [h2q] at hh
      dsimp only [I, L_k] at hh ⊢
      linarith
    simpa only [mul_zero, zero_add] using exp_damped_dini_lt hc_pos hs hI_cont hcomb ε hε
  have hdecay : H b ≤ max ((c_N * θ₁ * ((b - a) / 2)) ^ (-1 / θ₁))
      ((c_N * θ₂ * ((b - a) / 2)) ^ (-1 / θ₂)) := by
    refine dini_twoRegime_power_decay_le hab hc_N hθ₁ hθ₁₂ hH_cont hnonpos
      fun s hs hHs ε hε ↦ ?_
    have hs_pos : 0 < s := lt_of_le_of_lt ha_nn hs.1
    obtain ⟨v, hvq_L2, hvq_dom, hv_bd, hv_ae, hdini_I⟩ :=
      truncSemigroup_tiltedMoment_dini_le hsys hρ_pos hM_φ hL_φ hG hM_f
        hφ_m hφ_bd hφ_lip hgauge hf_nn hf_le (q := 2 ^ (k + 1)) Nat.one_le_two_pow hs_pos
    let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ v x ^ (2 ^ (k + 1))
    have hu_nn : ∀ x, 0 ≤ u x := fun x ↦ pow_nonneg (hv_bd x).1 _
    have hu_sq_eq : ∫ x, (u x) ^ 2 = I s := by
      refine integral_congr_ae ?_
      filter_upwards [hv_ae] with x hx
      dsimp only [u]; rw [← pow_mul, hx, show 2 ^ (k + 1) * 2 = 2 ^ (k + 2) by ring]
    have hu_L1 : Integrable u volume := by
      have hint1 := integrable_tilted_pow hsys hρ_pos hM_f hφ_m hφ_bd hf_nn hf_le hs_pos.le
        (show 2 ≤ 2 ^ (k + 1) by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos k))
      exact hint1.congr (by filter_upwards [hv_ae] with x hx; dsimp only [u]; rw [hx])
    have hu_abs_eq : ∫ x, |u x| =
        ∫ x, (Real.exp (φ x) * (truncSemigroup hsys hρ_pos).op s f x) ^ (2 ^ (k + 1)) := by
      refine integral_congr_ae ?_
      filter_upwards [hv_ae] with x hx
      rw [abs_of_nonneg (hu_nn x)]; dsimp only [u]; rw [hx]
    have hIs_pos : 0 < I s := by
      by_contra hle; push Not at hle
      have : H s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hc_pos.le (Real.exp_nonneg _)) hle
      linarith
    have hI1_pos : 0 < ∫ x, |u x| := by
      by_contra hle; push Not at hle
      have h0 : ∫ x, |u x| = 0 := le_antisymm hle (integral_nonneg fun x ↦ abs_nonneg _)
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x ↦ abs_nonneg (u x))
        hu_L1.abs).mp h0
      have hI0 : I s = 0 := by
        rw [← hu_sq_eq]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hae0] with x hx
        have hux : u x = 0 := abs_eq_zero.mp (by simpa only [Pi.zero_apply] using hx)
        simp [hux]
      linarith
    have hN_ineq := hnash hu_L1 hvq_L2 hvq_dom hI1_pos
    rw [hu_sq_eq] at hN_ineq
    have hI1_le : ∫ x, |u x| ≤ M_k ^ (2 ^ (k + 1)) := by
      rw [hu_abs_eq]; exact hgr_le s ⟨hs.1.le, hs.2⟩
    have hI1_sq_le : (∫ x, |u x|) ^ 2 ≤ M_k ^ (2 ^ (k + 2)) := by
      have hsq := pow_le_pow_left₀ hI1_pos.le hI1_le 2
      rwa [← pow_mul, show 2 ^ (k + 1) * 2 = 2 ^ (k + 2) by ring] at hsq
    have hHs_le_v : H s ≤ I s / (∫ x, |u x|) ^ 2 := by
      have he_le : Real.exp (-L_k * (s - a)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          have hL_nn : 0 ≤ L_k := by dsimp only [L_k]; positivity
          nlinarith [hs.1])
      have hinv_le : c_fac ≤ ((∫ x, |u x|) ^ 2)⁻¹ := by
        dsimp only [c_fac]
        rw [Real.rpow_neg hM_k.le, Real.rpow_natCast]
        exact inv_anti₀ (sq_pos_of_pos hI1_pos) hI1_sq_le
      calc H s = c_fac * Real.exp (-L_k * (s - a)) * I s := rfl
        _ ≤ c_fac * 1 * I s :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he_le hc_pos.le) hIs_pos.le
        _ = c_fac * I s := by rw [mul_one]
        _ ≤ ((∫ x, |u x|) ^ 2)⁻¹ * I s := mul_le_mul_of_nonneg_right hinv_le hIs_pos.le
        _ = I s / (∫ x, |u x|) ^ 2 := by rw [div_eq_inv_mul]
    have hmin_le : min ((H s) ^ θ₁) ((H s) ^ θ₂) ≤
        min ((I s / (∫ x, |u x|) ^ 2) ^ θ₁) ((I s / (∫ x, |u x|) ^ 2) ^ θ₂) :=
      min_le_min (Real.rpow_le_rpow hHs.le hHs_le_v hθ₁.le)
        (Real.rpow_le_rpow hHs.le hHs_le_v hθ₂.le)
    have hD_le : c_N * min ((H s) ^ θ₁) ((H s) ^ θ₂) * I s ≤
        (1 / 2 : ℝ) * truncDirichletForm β α ψ κ ρ u u :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin_le hc_N.le)
        hIs_pos.le).trans hN_ineq
    have hdini_comb : ∀ ε' > 0, ∀ᶠ h in nhdsWithin 0 (Ioi 0),
        (I s - I (s - h)) / h <
          L_k * I s - c_N * min ((H s) ^ θ₁) ((H s) ^ θ₂) * I s + ε' := by
      intro ε' hε'
      filter_upwards [hdini_I ε' hε'] with h hh
      simp only [h2q] at hh
      dsimp only [I, L_k, u] at hh hD_le ⊢
      linarith
    have hstep_H := exp_damped_dini_lt hc_pos hs hI_cont hdini_comb ε hε
    have hHpow : c_fac * Real.exp (-L_k * (s - a)) *
        (c_N * min ((H s) ^ θ₁) ((H s) ^ θ₂) * I s) =
        c_N * min ((H s) ^ (1 + θ₁)) ((H s) ^ (1 + θ₂)) := by
      rw [Real.rpow_add hHs, Real.rpow_add hHs, Real.rpow_one, ← mul_min_of_nonneg _ _ hHs.le]
      dsimp only [H]; ring
    filter_upwards [hstep_H] with h hh
    dsimp only [H]
    linarith
  refine hdecay.trans ?_
  have hfactor : ∀ {θ : ℝ}, 0 < θ → θ₁ ≤ θ →
      (c_N * θ * ((b - a) / 2)) ^ (-1 / θ) ≤
        (3 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / θ₁) * (c_N * θ * t) ^ (-1 / θ) := by
    intro θ hθ hle
    rw [hba_half, show c_N * θ * ((1 / 3 : ℝ) ^ (k + 1) * t) =
      (1 / 3 : ℝ) ^ (k + 1) * (c_N * θ * t) by ring,
      Real.mul_rpow (by positivity) (by positivity), inv_three_pow_rpow_eq k hθ.ne']
    refine mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (Real.rpow_nonneg (by positivity) _)
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hθ₁ hle
  refine max_le ?_ ?_
  · exact (hfactor hθ₁ le_rfl).trans (mul_le_mul_of_nonneg_left (le_max_left _ _)
      (Real.rpow_nonneg (by norm_num) _))
  · exact (hfactor hθ₂ hθ₁₂).trans (mul_le_mul_of_nonneg_left (le_max_right _ _)
      (Real.rpow_nonneg (by norm_num) _))

/-- Massless two-regime Davies $L^2 \to L^\infty$ ultracontractivity for $Q_\rho(t)$ ($1 \le \rho$):
there exists $C > 0$ depending only on $(d, \beta, \alpha, \psi, \kappa)$ such that for every
$\rho \ge 1$, bounded Lipschitz $\varphi$ with truncated gauge $\le G$, bounded nonnegative
$f \in L^2$, and $t > 0$,
$$e^{\varphi(x)} (Q_\rho(t) f)(x) \le C\,\max\!\left(t^{-d/(2\alpha)}, t^{-d/4}\right)
  \exp(14 G t) \left(\int (e^{\varphi} f)^2\right)^{1/2} \quad \text{a.e. } x.$$ -/
theorem davies_L2_to_Linf_twoRegime (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) :
    ∃ C > 0, ∀ {ρ M_φ L_φ G M_f t : ℝ},
      (hρ : 1 ≤ ρ) → 0 ≤ M_φ → 0 ≤ L_φ → 0 ≤ G → 0 ≤ M_f → 0 < t →
      ∀ {φ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable φ →
        (∀ x, |φ x| ≤ M_φ) → (∀ x y, |φ x - φ y| ≤ L_φ * ‖x - y‖) →
        (∀ x, ∫ y, daviesJumpGauge (φ x - φ y) * aronsonTruncJK β α ψ κ ρ x y ≤ G) →
      ∀ {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))},
        (∀ᵐ x, 0 ≤ f x) → (∀ᵐ x, f x ≤ M_f) →
        ∀ᵐ x, Real.exp (φ x) * (truncSemigroup hsys (zero_lt_one.trans_le hρ)).op t f x ≤
          C * max (t ^ (-(d : ℝ) / (2 * α))) (t ^ (-(d : ℝ) / 4)) *
            Real.exp (14 * G * t) *
            (∫ y, (Real.exp (φ y) * f y) ^ 2) ^ (1 / 2 : ℝ) := by
  obtain ⟨c_N, hc_N, hnash⟩ := nash_twoRegime_truncDirichletForm hsys.admissible
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hsys.admissible.one_le_dim
  have hα_pos : 0 < α := hsys.admissible.alpha_pos
  let θ₁ : ℝ := α / (d : ℝ)
  let θ₂ : ℝ := (2 : ℝ) / (d : ℝ)
  have hθ₁ : 0 < θ₁ := div_pos hα_pos hd_pos
  have hθ₂ : 0 < θ₂ := div_pos (by norm_num) hd_pos
  let c₁ : ℝ := (c_N * θ₁) ^ (-(d : ℝ) / (2 * α))
  let c₂ : ℝ := (c_N * θ₂) ^ (-(d : ℝ) / 4)
  let C : ℝ := (3 : ℝ) ^ (1 / θ₁) * max c₁ c₂
  have hC : 0 < C := by
    have hc₁ : 0 < c₁ := Real.rpow_pos_of_pos (by positivity) _
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (lt_of_lt_of_le hc₁ (le_max_left _ _))
  refine ⟨C, hC, fun {ρ M_φ L_φ G M_f t} hρ hM_φ hL_φ hG hM_f ht
    {φ} hφ_m hφ_bd hφ_lip hgauge {f} hf_nn hf_le ↦ ?_⟩
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  let K : ℝ := max ((c_N * θ₁ * t) ^ (-1 / θ₁)) ((c_N * θ₂ * t) ^ (-1 / θ₂))
  have hK : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos (by positivity) _) (le_max_left _ _)
  have hcore := dyadic_iteration_core hsys hρ_pos hM_φ hL_φ hG hM_f le_rfl hθ₁ hK ht
    hφ_m hφ_bd hφ_lip hgauge hf_nn hf_le fun k M_k hM_k hgr_le ↦
      davies_twoRegime_step hsys hc_N hρ hM_φ hL_φ hG hM_f ht hM_k
        hφ_m hφ_bd hφ_lip hgauge hf_nn hf_le
        (fun hu1 hu2 hudom hpos ↦ hnash hρ hu1 hu2 hudom hpos) k hgr_le
  filter_upwards [hcore] with x hx
  have hK_half : K ^ (1 / 2 : ℝ) ≤
      max c₁ c₂ * max (t ^ (-(d : ℝ) / (2 * α))) (t ^ (-(d : ℝ) / 4)) := by
    have hmono : MonotoneOn (fun r : ℝ ↦ r ^ (1 / 2 : ℝ)) (Ici 0) :=
      Real.monotoneOn_rpow_Ici_of_exponent_nonneg (by positivity)
    have hK_eq : K ^ (1 / 2 : ℝ) =
        max (((c_N * θ₁ * t) ^ (-1 / θ₁)) ^ (1 / 2 : ℝ))
          (((c_N * θ₂ * t) ^ (-1 / θ₂)) ^ (1 / 2 : ℝ)) := by
      dsimp only [K]
      rcases le_total ((c_N * θ₁ * t) ^ (-1 / θ₁))
          ((c_N * θ₂ * t) ^ (-1 / θ₂)) with h | h
      · rw [max_eq_right h, max_eq_right (hmono (Real.rpow_nonneg (by positivity) _)
          (Real.rpow_nonneg (by positivity) _) h)]
      · rw [max_eq_left h, max_eq_left (hmono (Real.rpow_nonneg (by positivity) _)
          (Real.rpow_nonneg (by positivity) _) h)]
    have h1 : ((c_N * θ₁ * t) ^ (-1 / θ₁)) ^ (1 / 2 : ℝ) =
        c₁ * t ^ (-(d : ℝ) / (2 * α)) := by
      rw [← Real.rpow_mul (by positivity),
        show (-1 / θ₁) * (1 / 2 : ℝ) = -(d : ℝ) / (2 * α) by
          dsimp only [θ₁]; field_simp [hd_pos.ne', hα_pos.ne'],
        Real.mul_rpow (by positivity) ht.le]
    have h2 : ((c_N * θ₂ * t) ^ (-1 / θ₂)) ^ (1 / 2 : ℝ) = c₂ * t ^ (-(d : ℝ) / 4) := by
      rw [← Real.rpow_mul (by positivity),
        show (-1 / θ₂) * (1 / 2 : ℝ) = -(d : ℝ) / 4 by
          dsimp only [θ₂]; field_simp [hd_pos.ne']; ring,
        Real.mul_rpow (by positivity) ht.le]
    rw [hK_eq, h1, h2]
    refine max_le ?_ ?_
    · exact mul_le_mul (le_max_left _ _) (le_max_left _ _) (Real.rpow_nonneg ht.le _)
        (le_trans (Real.rpow_nonneg (by positivity) _) (le_max_left _ _))
    · exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (Real.rpow_nonneg ht.le _)
        (le_trans (Real.rpow_nonneg (by positivity) _) (le_max_left _ _))
  have hrhs_le : Real.exp (14 * G * t + 0 * t) * (3 : ℝ) ^ (1 / θ₁) * K ^ (1 / 2 : ℝ) *
      (∫ y, (Real.exp (φ y) * f y) ^ 2) ^ (1 / 2 : ℝ) ≤
      C * max (t ^ (-(d : ℝ) / (2 * α))) (t ^ (-(d : ℝ) / 4)) * Real.exp (14 * G * t) *
        (∫ y, (Real.exp (φ y) * f y) ^ 2) ^ (1 / 2 : ℝ) := by
    rw [zero_mul, add_zero]
    have hmul := mul_le_mul_of_nonneg_left hK_half
      (mul_nonneg (Real.exp_nonneg (14 * G * t))
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (1 / θ₁)))
    have hmul2 := mul_le_mul_of_nonneg_right hmul
      (Real.rpow_nonneg
        (integral_nonneg (μ := volume)
          fun y : EuclideanSpace ℝ (Fin d) ↦ sq_nonneg (Real.exp (φ y) * f y))
        (1 / 2 : ℝ))
    dsimp only [C]
    linarith
  exact hx.trans hrhs_le

end DyadicIteration

/-! ### 5. Elementary $L^2$-Duality and Tilted $L^1 \to L^\infty$ Bilinear Bounds -/

section Duality

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma davies_duality_core (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {ρ M_φ M_f M_g t B : ℝ} (hρ : 0 < ρ) (hM_f : 0 ≤ M_f) (hM_g : 0 ≤ M_g)
    (ht : 0 < t) (hB : 0 ≤ B)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_m : Measurable φ)
    (hφ_bd : ∀ x, |φ x| ≤ M_φ)
    {f g : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hf_nn : ∀ᵐ x, 0 ≤ f x) (hf_le : ∀ᵐ x, f x ≤ M_f)
    (hf_L1 : Integrable (f : EuclideanSpace ℝ (Fin d) → ℝ) volume)
    (hg_nn : ∀ᵐ x, 0 ≤ g x) (hg_le : ∀ᵐ x, g x ≤ M_g)
    (hg_L1 : Integrable (g : EuclideanSpace ℝ (Fin d) → ℝ) volume)
    (hL2Linf_pos : ∀ {M_u : ℝ}, 0 ≤ M_u →
      ∀ {u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))},
        (∀ᵐ x, 0 ≤ u x) → (∀ᵐ x, u x ≤ M_u) →
        ∀ᵐ x, Real.exp (φ x) * (truncSemigroup hsys hρ).op (t / 2) u x ≤
          B * (∫ y, (Real.exp (φ y) * u y) ^ 2) ^ (1 / 2 : ℝ))
    (hL2Linf_neg : ∀ {M_u : ℝ}, 0 ≤ M_u →
      ∀ {u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))},
        (∀ᵐ x, 0 ≤ u x) → (∀ᵐ x, u x ≤ M_u) →
        ∀ᵐ x, Real.exp (-φ x) * (truncSemigroup hsys hρ).op (t / 2) u x ≤
          B * (∫ y, (Real.exp (-φ y) * u y) ^ 2) ^ (1 / 2 : ℝ)) :
    ⟪g, (truncSemigroup hsys hρ).op t f⟫ ≤
      B ^ 2 * (∫ x, Real.exp (φ x) * f x) * (∫ x, Real.exp (-φ x) * g x) := by
  let Q := truncSemigroup hsys hρ
  have ht2 : 0 ≤ t / 2 := by positivity
  -- Helper: L¹ → L² bound for a weight `ψ_w` given the L² → L∞ bound for `-ψ_w`.
  have hL1L2 : ∀ {M_u : ℝ} (hM_u : 0 ≤ M_u) {ψ_w : EuclideanSpace ℝ (Fin d) → ℝ}
      (hψ_m : Measurable ψ_w) (hψ_bd : ∀ x, |ψ_w x| ≤ M_φ)
      {u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
      (hu_nn : ∀ᵐ x, 0 ≤ u x) (hu_le : ∀ᵐ x, u x ≤ M_u)
      (hu_L1 : Integrable (u : EuclideanSpace ℝ (Fin d) → ℝ) volume)
      (hdual : ∀ {M_v : ℝ}, 0 ≤ M_v →
        ∀ {v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))},
          (∀ᵐ x, 0 ≤ v x) → (∀ᵐ x, v x ≤ M_v) →
          ∀ᵐ x, Real.exp (-ψ_w x) * Q.op (t / 2) v x ≤
            B * (∫ y, (Real.exp (-ψ_w y) * v y) ^ 2) ^ (1 / 2 : ℝ)),
      (∫ x, (Real.exp (ψ_w x) * Q.op (t / 2) u x) ^ 2) ^ (1 / 2 : ℝ) ≤
        B * (∫ x, Real.exp (ψ_w x) * u x) := by
    intro M_u hM_u ψ_w hψ_m hψ_bd u hu_nn hu_le hu_L1 hdual
    let w : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp (ψ_w x) * Q.op (t / 2) u x
    let v_fn : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp (ψ_w x) * w x
    have hQu_nn := truncSemigroup_nonneg_ae hsys hρ ht2 hu_nn
    have hQu_le := truncSemigroup_le_const_ae hsys hρ ht2 hM_u hu_le
    have hv_L2 : MemLp v_fn 2 volume := by
      have hsm : AEStronglyMeasurable v_fn volume :=
        ((Real.continuous_exp.measurable.comp hψ_m).aestronglyMeasurable.mul
          ((Real.continuous_exp.measurable.comp hψ_m).aestronglyMeasurable.mul
            (Lp.aestronglyMeasurable _)))
      refine ((Lp.memLp (Q.op (t / 2) u)).const_mul (Real.exp (2 * M_φ))).mono hsm
        (ae_of_all _ fun x ↦ ?_)
      dsimp only [v_fn, w]
      have h1 : Real.exp (ψ_w x) * (Real.exp (ψ_w x) * Q.op (t / 2) u x) =
          Real.exp (2 * ψ_w x) * Q.op (t / 2) u x := by
        rw [← mul_assoc, ← Real.exp_add, two_mul]
      rw [h1, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs,
        abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by linarith [(le_abs_self (ψ_w x)).trans (hψ_bd x)])) (abs_nonneg _)
    let v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := hv_L2.toLp v_fn
    have hv_ae : (v : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] v_fn :=
      MemLp.coeFn_toLp hv_L2
    have hv_nn : ∀ᵐ x, 0 ≤ v x := by
      filter_upwards [hv_ae, hQu_nn] with x hx hq
      rw [hx]; dsimp only [v_fn, w]; positivity
    have hv_le : ∀ᵐ x, v x ≤ Real.exp (2 * M_φ) * M_u := by
      filter_upwards [hv_ae, hQu_nn, hQu_le] with x hx hq0 hqM
      rw [hx]; dsimp only [v_fn, w]
      have h1 : Real.exp (ψ_w x) * (Real.exp (ψ_w x) * Q.op (t / 2) u x) =
          Real.exp (2 * ψ_w x) * Q.op (t / 2) u x := by
        rw [← mul_assoc, ← Real.exp_add, two_mul]
      rw [h1]
      exact mul_le_mul
        (Real.exp_le_exp.mpr (by linarith [(le_abs_self (ψ_w x)).trans (hψ_bd x)]))
        hqM hq0 (Real.exp_nonneg _)
    have hbd := hdual (mul_nonneg (Real.exp_nonneg _) hM_u) hv_nn hv_le
    have hnorm_v : ∫ y, (Real.exp (-ψ_w y) * v y) ^ 2 = ∫ y, (w y) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hv_ae] with y hy
      rw [hy]; dsimp only [v_fn]
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [hnorm_v] at hbd
    have heu_L1 : Integrable (fun x ↦ Real.exp (ψ_w x) * u x) volume := by
      refine (hu_L1.const_mul (Real.exp M_φ)).mono
        ((Real.continuous_exp.measurable.comp hψ_m).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable _)) (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs,
        abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr ((le_abs_self _).trans (hψ_bd x))) (abs_nonneg _)
    let S : ℝ := ∫ x, (w x) ^ 2
    have hS_nn : 0 ≤ S := integral_nonneg fun _ ↦ sq_nonneg _
    have hS_le : S ≤ B * S ^ (1 / 2 : ℝ) * ∫ x, Real.exp (ψ_w x) * u x := by
      have h1 : S = ⟪v, Q.op (t / 2) u⟫ := by
        rw [L2_inner_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [hv_ae] with x hx
        rw [hx]; dsimp only [v_fn, w]; ring
      have h2 : ⟪v, Q.op (t / 2) u⟫ = ⟪Q.op (t / 2) v, u⟫ := (Q.symm ht2 v u).symm
      conv_lhs => rw [h1, h2, L2_inner_eq_integral]
      rw [← integral_const_mul]
      refine integral_mono_ae ((Lp.memLp (Q.op (t / 2) v)).integrable_mul (Lp.memLp u))
        (heu_L1.const_mul _) ?_
      filter_upwards [hbd, hu_nn] with x hbx hux
      have hsplit : Q.op (t / 2) v x * u x =
          (Real.exp (-ψ_w x) * Q.op (t / 2) v x) * (Real.exp (ψ_w x) * u x) := by
        calc Q.op (t / 2) v x * u x
            = (Real.exp (-ψ_w x) * Real.exp (ψ_w x)) * (Q.op (t / 2) v x * u x) := by
              rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
          _ = (Real.exp (-ψ_w x) * Q.op (t / 2) v x) * (Real.exp (ψ_w x) * u x) := by ring
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right hbx (mul_nonneg (Real.exp_nonneg _) hux)
    change S ^ (1 / 2 : ℝ) ≤ B * ∫ x, Real.exp (ψ_w x) * u x
    rcases hS_nn.eq_or_lt with h0 | hS_pos
    · rw [← h0, Real.zero_rpow (by norm_num)]
      exact mul_nonneg hB (integral_nonneg_of_ae (by
        filter_upwards [hu_nn] with x hx; exact mul_nonneg (Real.exp_nonneg _) hx))
    · have hhalf_pos : 0 < S ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hS_pos _
      have hS_sq : S ^ (1 / 2 : ℝ) * S ^ (1 / 2 : ℝ) = S := by
        rw [← Real.rpow_add hS_pos,
          show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
      have hle' : S ^ (1 / 2 : ℝ) * S ^ (1 / 2 : ℝ) ≤
          S ^ (1 / 2 : ℝ) * (B * ∫ x, Real.exp (ψ_w x) * u x) := by linarith
      exact le_of_mul_le_mul_left hle' hhalf_pos
  have hf_half := hL1L2 hM_f hφ_m hφ_bd hf_nn hf_le hf_L1 hL2Linf_neg
  have hg_half : (∫ x, (Real.exp (-φ x) * Q.op (t / 2) g x) ^ 2) ^ (1 / 2 : ℝ) ≤
      B * (∫ x, Real.exp (-φ x) * g x) :=
    hL1L2 hM_g hφ_m.neg (fun x ↦ by simpa only [Pi.neg_apply, abs_neg] using hφ_bd x)
      hg_nn hg_le hg_L1
      (fun {M_u} hMu {u} hu0 huM ↦ by
        simpa only [Pi.neg_apply, neg_neg] using hL2Linf_pos hMu hu0 huM)
  have hsemi : ⟪g, Q.op t f⟫ = ⟪Q.op (t / 2) g, Q.op (t / 2) f⟫ := by
    have hadd : t / 2 + t / 2 = t := by ring
    conv_lhs => rw [← hadd, Q.op_add ht2 ht2, ContinuousLinearMap.comp_apply, ← Q.symm ht2 g]
  have huf_L2 : MemLp (fun x ↦ Real.exp (φ x) * Q.op (t / 2) f x) 2 volume := by
    refine ((Lp.memLp (Q.op (t / 2) f)).const_mul (Real.exp M_φ)).mono
      ((Real.continuous_exp.measurable.comp hφ_m).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _)) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs,
      abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr ((le_abs_self _).trans (hφ_bd x))) (abs_nonneg _)
  have hug_L2 : MemLp (fun x ↦ Real.exp (-φ x) * Q.op (t / 2) g x) 2 volume := by
    refine ((Lp.memLp (Q.op (t / 2) g)).const_mul (Real.exp M_φ)).mono
      ((Real.continuous_exp.measurable.comp hφ_m.neg).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _)) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs,
      abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by linarith [(neg_le_abs (φ x)).trans (hφ_bd x)])) (abs_nonneg _)
  have hcs_sq := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hug_L2 huf_L2
  have hinner_eq : ⟪Q.op (t / 2) g, Q.op (t / 2) f⟫ =
      ∫ x, (Real.exp (-φ x) * Q.op (t / 2) g x) * (Real.exp (φ x) * Q.op (t / 2) f x) := by
    rw [L2_inner_eq_integral]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    calc Q.op (t / 2) g x * Q.op (t / 2) f x
        = (Real.exp (-φ x) * Real.exp (φ x)) * (Q.op (t / 2) g x * Q.op (t / 2) f x) := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ = (Real.exp (-φ x) * Q.op (t / 2) g x) * (Real.exp (φ x) * Q.op (t / 2) f x) := by ring
  have hcs : ⟪Q.op (t / 2) g, Q.op (t / 2) f⟫ ≤
      (∫ x, (Real.exp (-φ x) * Q.op (t / 2) g x) ^ 2) ^ (1 / 2 : ℝ) *
        (∫ x, (Real.exp (φ x) * Q.op (t / 2) f x) ^ 2) ^ (1 / 2 : ℝ) := by
    rw [hinner_eq]
    have hnn1 : 0 ≤ ∫ x, (Real.exp (-φ x) * Q.op (t / 2) g x) ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hnn2 : 0 ≤ ∫ x, (Real.exp (φ x) * Q.op (t / 2) f x) ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hprod_sq :
        ((∫ x, (Real.exp (-φ x) * Q.op (t / 2) g x) ^ 2) ^ (1 / 2 : ℝ) *
          (∫ x, (Real.exp (φ x) * Q.op (t / 2) f x) ^ 2) ^ (1 / 2 : ℝ)) ^ 2 =
        (∫ x, (Real.exp (-φ x) * Q.op (t / 2) g x) ^ 2) *
          (∫ x, (Real.exp (φ x) * Q.op (t / 2) f x) ^ 2) := by
      rw [mul_pow, ← Real.rpow_natCast (_ ^ (1 / 2 : ℝ)),
        ← Real.rpow_natCast (_ ^ (1 / 2 : ℝ)), ← Real.rpow_mul hnn1, ← Real.rpow_mul hnn2]
      norm_num
    rw [← hprod_sq] at hcs_sq
    exact le_of_sq_le_sq hcs_sq (mul_nonneg (Real.rpow_nonneg hnn1 _) (Real.rpow_nonneg hnn2 _))
  rw [hsemi]
  calc ⟪Q.op (t / 2) g, Q.op (t / 2) f⟫
      ≤ (∫ x, (Real.exp (-φ x) * Q.op (t / 2) g x) ^ 2) ^ (1 / 2 : ℝ) *
          (∫ x, (Real.exp (φ x) * Q.op (t / 2) f x) ^ 2) ^ (1 / 2 : ℝ) := hcs
    _ ≤ (B * ∫ x, Real.exp (-φ x) * g x) * (B * ∫ x, Real.exp (φ x) * f x) :=
        mul_le_mul hg_half hf_half
          (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _)
          (mul_nonneg hB (integral_nonneg_of_ae (by
            filter_upwards [hg_nn] with x hx; exact mul_nonneg (Real.exp_nonneg _) hx)))
    _ = B ^ 2 * (∫ x, Real.exp (φ x) * f x) * (∫ x, Real.exp (-φ x) * g x) := by ring

/-- Massive single-regime Davies tilted bilinear estimate for $Q_\rho(t)$ ($0 < \rho$, $0 < t$):
$$\langle g, Q_\rho(t) f \rangle \le C\,t^{-d/\alpha}
  \exp\!\left(14 G t + C_M \rho_0^{-\alpha} t\right)
  \left(\int e^{\varphi} f\right)\left(\int e^{-\varphi} g\right).$$ -/
theorem davies_truncSemigroup_inner_le_massive (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) :
    ∃ C > 0, ∃ C_M > 0, ∀ {ρ M_φ L_φ G M_f M_g t : ℝ},
      (hρ : 0 < ρ) → 0 ≤ M_φ → 0 ≤ L_φ → 0 ≤ G → 0 ≤ M_f → 0 ≤ M_g →
      0 < t →
      ∀ {φ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable φ →
        (∀ x, |φ x| ≤ M_φ) → (∀ x y, |φ x - φ y| ≤ L_φ * ‖x - y‖) →
        (∀ x, ∫ y, daviesJumpGauge (φ x - φ y) * aronsonTruncJK β α ψ κ ρ x y ≤ G) →
      ∀ {f g : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))},
        (∀ᵐ x, 0 ≤ f x) → (∀ᵐ x, f x ≤ M_f) →
        Integrable (f : EuclideanSpace ℝ (Fin d) → ℝ) volume →
        (∀ᵐ x, 0 ≤ g x) → (∀ᵐ x, g x ≤ M_g) →
        Integrable (g : EuclideanSpace ℝ (Fin d) → ℝ) volume →
        let ρ₀ : ℝ := if β = 0 then ρ else min ρ 1
        ⟪g, (truncSemigroup hsys hρ).op t f⟫ ≤
          C * t ^ (-(d : ℝ) / α) * Real.exp (14 * G * t + C_M * ρ₀ ^ (-α) * t) *
            (∫ x, Real.exp (φ x) * f x) * (∫ x, Real.exp (-φ x) * g x) := by
  obtain ⟨C₀, hC₀, C_M, hC_M, hL2⟩ := davies_L2_to_Linf_massive hsys
  let C : ℝ := C₀ ^ 2 * (2 : ℝ) ^ ((d : ℝ) / α)
  refine ⟨C, by positivity, C_M, hC_M,
    fun {ρ M_φ L_φ G M_f M_g t} hρ hM_φ hL_φ hG hM_f hM_g ht
      {φ} hφ_m hφ_bd hφ_lip hgauge {f g} hf_nn hf_le hf_L1 hg_nn hg_le hg_L1 ↦ ?_⟩
  let ρ₀ : ℝ := if β = 0 then ρ else min ρ 1
  let B : ℝ := C₀ * (t / 2) ^ (-(d : ℝ) / (2 * α)) *
    Real.exp (14 * G * (t / 2) + C_M * ρ₀ ^ (-α) * (t / 2))
  have hB_nn : 0 ≤ B := by positivity
  have hgauge_neg : ∀ x,
      ∫ y, daviesJumpGauge ((-φ) x - (-φ) y) * aronsonTruncJK β α ψ κ ρ x y ≤ G :=
    fun x ↦ by
      have heq :
          (fun y ↦ daviesJumpGauge ((-φ) x - (-φ) y) * aronsonTruncJK β α ψ κ ρ x y) =
          fun y ↦ daviesJumpGauge (φ x - φ y) * aronsonTruncJK β α ψ κ ρ x y := by
        ext y
        simp only [Pi.neg_apply, show -φ x - -φ y = -(φ x - φ y) by ring, daviesJumpGauge_neg]
      rw [heq]; exact hgauge x
  have hcore := davies_duality_core hsys hρ hM_f hM_g ht hB_nn hφ_m hφ_bd
    hf_nn hf_le hf_L1 hg_nn hg_le hg_L1
    (fun {M_u} hMu {u} hu0 huM ↦
      hL2 hρ hM_φ hL_φ hG hMu (half_pos ht) hφ_m hφ_bd hφ_lip hgauge hu0 huM)
    (fun {M_u} hMu {u} hu0 huM ↦ by
      simpa only [Pi.neg_apply] using hL2 hρ hM_φ hL_φ hG hMu (half_pos ht) hφ_m.neg
        (fun x ↦ by simpa only [Pi.neg_apply, abs_neg] using hφ_bd x)
        (fun x y ↦ by
          simpa only [Pi.neg_apply, show -φ x - -φ y = -(φ x - φ y) by ring, abs_neg] using
            hφ_lip x y) hgauge_neg hu0 huM)
  refine hcore.trans_eq ?_
  have hB2 : B ^ 2 =
      C * t ^ (-(d : ℝ) / α) * Real.exp (14 * G * t + C_M * ρ₀ ^ (-α) * t) := by
    dsimp only [B, C]
    have hpow : ((t / 2) ^ (-(d : ℝ) / (2 * α))) ^ 2 =
        (2 : ℝ) ^ ((d : ℝ) / α) * t ^ (-(d : ℝ) / α) := by
      rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity),
        show (-(d : ℝ) / (2 * α)) * (2 : ℕ) = -(d : ℝ) / α by
          push_cast; field_simp [hsys.admissible.alpha_pos.ne'],
        Real.div_rpow ht.le (by norm_num), div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num), neg_div, neg_neg, mul_comm]
    have hexp : Real.exp (14 * G * (t / 2) + C_M * ρ₀ ^ (-α) * (t / 2)) ^ 2 =
        Real.exp (14 * G * t + C_M * ρ₀ ^ (-α) * t) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    calc (C₀ * (t / 2) ^ (-(d : ℝ) / (2 * α)) *
            Real.exp (14 * G * (t / 2) + C_M * ρ₀ ^ (-α) * (t / 2))) ^ 2
        = C₀ ^ 2 * ((t / 2) ^ (-(d : ℝ) / (2 * α))) ^ 2 *
            Real.exp (14 * G * (t / 2) + C_M * ρ₀ ^ (-α) * (t / 2)) ^ 2 := by ring
      _ = C₀ ^ 2 * ((2 : ℝ) ^ ((d : ℝ) / α) * t ^ (-(d : ℝ) / α)) *
            Real.exp (14 * G * t + C_M * ρ₀ ^ (-α) * t) := by rw [hpow, hexp]
      _ = C₀ ^ 2 * (2 : ℝ) ^ ((d : ℝ) / α) * t ^ (-(d : ℝ) / α) *
            Real.exp (14 * G * t + C_M * ρ₀ ^ (-α) * t) := by ring
  rw [hB2]

/-- Massless two-regime Davies tilted bilinear estimate for $Q_\rho(t)$ ($1 \le \rho$, $0 < t$):
$$\langle g, Q_\rho(t) f \rangle \le C\,\max\!\left(t^{-d/\alpha}, t^{-d/2}\right)
  \exp(14 G t) \left(\int e^{\varphi} f\right)\left(\int e^{-\varphi} g\right).$$ -/
theorem davies_truncSemigroup_inner_le_twoRegime (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) :
    ∃ C > 0, ∀ {ρ M_φ L_φ G M_f M_g t : ℝ},
      (hρ : 1 ≤ ρ) → 0 ≤ M_φ → 0 ≤ L_φ → 0 ≤ G → 0 ≤ M_f → 0 ≤ M_g →
      0 < t →
      ∀ {φ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable φ →
        (∀ x, |φ x| ≤ M_φ) → (∀ x y, |φ x - φ y| ≤ L_φ * ‖x - y‖) →
        (∀ x, ∫ y, daviesJumpGauge (φ x - φ y) * aronsonTruncJK β α ψ κ ρ x y ≤ G) →
      ∀ {f g : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))},
        (∀ᵐ x, 0 ≤ f x) → (∀ᵐ x, f x ≤ M_f) →
        Integrable (f : EuclideanSpace ℝ (Fin d) → ℝ) volume →
        (∀ᵐ x, 0 ≤ g x) → (∀ᵐ x, g x ≤ M_g) →
        Integrable (g : EuclideanSpace ℝ (Fin d) → ℝ) volume →
        ⟪g, (truncSemigroup hsys (zero_lt_one.trans_le hρ)).op t f⟫ ≤
          C * max (t ^ (-(d : ℝ) / α)) (t ^ (-(d : ℝ) / 2)) * Real.exp (14 * G * t) *
            (∫ x, Real.exp (φ x) * f x) * (∫ x, Real.exp (-φ x) * g x) := by
  obtain ⟨C₀, hC₀, hL2⟩ := davies_L2_to_Linf_twoRegime hsys
  let C : ℝ := C₀ ^ 2 * (2 : ℝ) ^ ((d : ℝ) / α)
  refine ⟨C, by positivity, fun {ρ M_φ L_φ G M_f M_g t} hρ hM_φ hL_φ hG hM_f hM_g ht
    {φ} hφ_m hφ_bd hφ_lip hgauge {f g} hf_nn hf_le hf_L1 hg_nn hg_le hg_L1 ↦ ?_⟩
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  let B : ℝ := C₀ * max ((t / 2) ^ (-(d : ℝ) / (2 * α))) ((t / 2) ^ (-(d : ℝ) / 4)) *
    Real.exp (14 * G * (t / 2))
  have hB_nn : 0 ≤ B := by
    have hmax_nn : 0 ≤ max ((t / 2) ^ (-(d : ℝ) / (2 * α))) ((t / 2) ^ (-(d : ℝ) / 4)) :=
      le_trans (Real.rpow_nonneg (by positivity) _) (le_max_left _ _)
    positivity
  have hgauge_neg : ∀ x,
      ∫ y, daviesJumpGauge ((-φ) x - (-φ) y) * aronsonTruncJK β α ψ κ ρ x y ≤ G :=
    fun x ↦ by
      have heq :
          (fun y ↦ daviesJumpGauge ((-φ) x - (-φ) y) * aronsonTruncJK β α ψ κ ρ x y) =
          fun y ↦ daviesJumpGauge (φ x - φ y) * aronsonTruncJK β α ψ κ ρ x y := by
        ext y
        simp only [Pi.neg_apply, show -φ x - -φ y = -(φ x - φ y) by ring, daviesJumpGauge_neg]
      rw [heq]; exact hgauge x
  have hcore := davies_duality_core hsys hρ_pos hM_f hM_g ht hB_nn hφ_m hφ_bd
    hf_nn hf_le hf_L1 hg_nn hg_le hg_L1
    (fun {M_u} hMu {u} hu0 huM ↦
      hL2 hρ hM_φ hL_φ hG hMu (half_pos ht) hφ_m hφ_bd hφ_lip hgauge hu0 huM)
    (fun {M_u} hMu {u} hu0 huM ↦ by
      simpa only [Pi.neg_apply] using hL2 hρ hM_φ hL_φ hG hMu (half_pos ht) hφ_m.neg
        (fun x ↦ by simpa only [Pi.neg_apply, abs_neg] using hφ_bd x)
        (fun x y ↦ by
          simpa only [Pi.neg_apply, show -φ x - -φ y = -(φ x - φ y) by ring, abs_neg] using
            hφ_lip x y) hgauge_neg hu0 huM)
  have hB2_le : B ^ 2 ≤
      C * max (t ^ (-(d : ℝ) / α)) (t ^ (-(d : ℝ) / 2)) * Real.exp (14 * G * t) := by
    have hpow1 : ((t / 2) ^ (-(d : ℝ) / (2 * α))) ^ 2 =
        (2 : ℝ) ^ ((d : ℝ) / α) * t ^ (-(d : ℝ) / α) := by
      rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity),
        show (-(d : ℝ) / (2 * α)) * (2 : ℕ) = -(d : ℝ) / α by
          push_cast; field_simp [hsys.admissible.alpha_pos.ne'],
        Real.div_rpow ht.le (by norm_num), div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num), neg_div, neg_neg, mul_comm]
    have hpow2 : ((t / 2) ^ (-(d : ℝ) / 4)) ^ 2 =
        (2 : ℝ) ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) := by
      rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity),
        show (-(d : ℝ) / 4) * (2 : ℕ) = -(d : ℝ) / 2 by push_cast; ring,
        Real.div_rpow ht.le (by norm_num), div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num), neg_div, neg_neg, mul_comm]
    have h2_le : (2 : ℝ) ^ ((d : ℝ) / 2) ≤ (2 : ℝ) ^ ((d : ℝ) / α) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (div_le_div_of_nonneg_left (Nat.cast_nonneg d) hsys.admissible.alpha_pos
          hsys.admissible.alpha_lt_two.le)
    have hmax_sq : max ((t / 2) ^ (-(d : ℝ) / (2 * α))) ((t / 2) ^ (-(d : ℝ) / 4)) ^ 2 ≤
        (2 : ℝ) ^ ((d : ℝ) / α) * max (t ^ (-(d : ℝ) / α)) (t ^ (-(d : ℝ) / 2)) := by
      rcases le_total ((t / 2) ^ (-(d : ℝ) / (2 * α))) ((t / 2) ^ (-(d : ℝ) / 4)) with h | h
      · rw [max_eq_right h, hpow2]
        exact mul_le_mul h2_le (le_max_right _ _) (Real.rpow_nonneg ht.le _)
          (Real.rpow_nonneg (by norm_num) _)
      · rw [max_eq_left h, hpow1]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.rpow_nonneg (by norm_num) _)
    have hexp : Real.exp (14 * G * (t / 2)) ^ 2 = Real.exp (14 * G * t) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    dsimp only [B, C]
    calc (C₀ * max ((t / 2) ^ (-(d : ℝ) / (2 * α))) ((t / 2) ^ (-(d : ℝ) / 4)) *
            Real.exp (14 * G * (t / 2))) ^ 2
        = C₀ ^ 2 * max ((t / 2) ^ (-(d : ℝ) / (2 * α))) ((t / 2) ^ (-(d : ℝ) / 4)) ^ 2 *
            Real.exp (14 * G * (t / 2)) ^ 2 := by ring
      _ ≤ C₀ ^ 2 * ((2 : ℝ) ^ ((d : ℝ) / α) *
            max (t ^ (-(d : ℝ) / α)) (t ^ (-(d : ℝ) / 2))) * Real.exp (14 * G * t) := by
          rw [hexp]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmax_sq (sq_nonneg _)) (Real.exp_nonneg _)
      _ = C₀ ^ 2 * (2 : ℝ) ^ ((d : ℝ) / α) *
            max (t ^ (-(d : ℝ) / α)) (t ^ (-(d : ℝ) / 2)) * Real.exp (14 * G * t) := by ring
  refine hcore.trans ?_
  have hf_int_nn : 0 ≤ ∫ x, Real.exp (φ x) * f x :=
    integral_nonneg_of_ae (by filter_upwards [hf_nn] with x hx; positivity)
  have hg_int_nn : 0 ≤ ∫ x, Real.exp (-φ x) * g x :=
    integral_nonneg_of_ae (by filter_upwards [hg_nn] with x hx; positivity)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB2_le hf_int_nn) hg_int_nn

end Duality

end ProbabilityTheory
