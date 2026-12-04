module

public import PaperLib.Probability.Diffusion.EulerContraction
public import PaperLib.Probability.Diffusion.StationaryOrnsteinUhlenbeck
public import PaperLib.Probability.LogSobolev.Gaussian

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Probability.Independence.Sup

/-!
# Dimension-Free Concentration for Time Averages of Stationary Dissipative Diffusions

Sharp, dimension-free Gaussian concentration inequalities for centered time averages of Lipschitz
observables along stationary Euclidean additive-noise diffusions
$X_t = X_0 - \int_0^t b(X_s)\,\mathrm{d}s + W_t$ whose drift $b \colon \ell^2(\iota) \to
\ell^2(\iota)$ is $M$-strongly monotone ($M > 0$) and $L$-Lipschitz. Following Djellout, Guillin,
and Wu (2004) and Saussereau (2012), for every $K_f$-Lipschitz observable
$f \colon \ell^2(\iota) \to \mathbb{R}$, horizon $T > 0$, and $\mu \in \mathbb{R}$,
$\mathbb{E}[\exp(\frac{\mu}{T}\int_0^T (f(X_t) - \mathbb{E}[f(X_0)])\,\mathrm{d}t)] \le
\exp(K_f^2 \mu^2 / (2 M^2 T))$, with sub-Gaussian variance proxy $K_f^2 / (M^2 T)$ independent of
$|\iota|$ and $L$.

## Main declarations

* `ProbabilityTheory.integrable_exp_timeAvg_dissipativeDiffusion`,
  `ProbabilityTheory.integral_exp_timeAvg_dissipativeDiffusion_le`,
  `ProbabilityTheory.hasSubgaussianMGF_timeAvg_dissipativeDiffusion`,
  `ProbabilityTheory.measureReal_timeAvg_dissipativeDiffusion_ge_le`,
  `ProbabilityTheory.measureReal_abs_timeAvg_dissipativeDiffusion_ge_le`.
* `ProbabilityTheory.stationaryOU2DBrownian`, `ProbabilityTheory.stationaryOU2DEuclidean`,
  `ProbabilityTheory.stationaryOU2DFiltration`,
  `ProbabilityTheory.isStationaryAdditiveDiffusion_stationaryOU2D`.

## References

* H. Djellout, A. Guillin, and L. Wu, *Ann. Probab.* 32(3B) (2004), 2702–2732, Corollary 2.6.
* B. Saussereau, *Bernoulli* 18(1) (2012), 1–23, Section 3 and Theorem 3.
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti.Probability TopologicalSpace WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Pathwise Euler Approximation and Bounded Observable Concentration -/

section BoundedAndGeneralConcentration

@[simp]
private lemma shiftedGridInc_unit {ι Ω : Type*} (W : ι → ℝ≥0 → Ω → ℝ)
    (S h : ℝ≥0) (N : ℕ) (ω : Ω) :
    shiftedGridInc (fun i t (_ : Unit) ↦ W i t ω) S h N () = shiftedGridInc W S h N ω := by
  ext p; simp only [shiftedGridInc_apply]

private lemma pow_le_exp_neg_mul_one_sub {ρ : ℝ} (hρ0 : 0 ≤ ρ) (k : ℕ) :
    ρ ^ k ≤ Real.exp (-(k : ℝ) * (1 - ρ)) := by
  calc ρ ^ k ≤ Real.exp (-(1 - ρ)) ^ k :=
        pow_le_pow_left₀ hρ0 (by linarith [Real.add_one_le_exp (-(1 - ρ))]) k
    _ = Real.exp (-(k : ℝ) * (1 - ρ)) := by rw [← Real.exp_nat_mul]; congr 1; ring

private lemma abs_finAvg_le {m : ℕ} (hm : 0 < m) (u : Fin m → ℝ) {R : ℝ}
    (hu : ∀ k, |u k| ≤ R) : |(1 / (m : ℝ)) * ∑ k : Fin m, u k| ≤ R := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hm_pos)]
  exact ((mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun k _ ↦ hu k)) (by positivity)).trans_eq (by simp [hm_pos.ne']))

private lemma abs_intervalIntegral_div_le {a b T R : ℝ} (hT : 0 < T) (hab : a ≤ b)
    (hba : b - a = T) {φ : ℝ → ℝ} (hφ : ∀ s ∈ Set.uIoc a b, |φ s| ≤ R) :
    |(1 / T) * ∫ s in a..b, φ s| ≤ R := by
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hT), ← Real.norm_eq_abs]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (f := φ)
    (C := R) fun s hs ↦ by rw [Real.norm_eq_abs]; exact hφ s hs
  rw [abs_of_nonneg (sub_nonneg.mpr hab), hba] at hb
  exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by field_simp [hT.ne'])

private lemma dist_finAvg_intervalIntegral_le {φ : ℝ → ℝ} (hφ : Continuous φ)
    {S T B : ℝ} (hT : 0 < T) {m : ℕ} (hm : 0 < m) {y : Fin m → ℝ}
    (hy : ∀ (k : Fin m), ∀ s ∈ Set.Icc (S + (k.val : ℝ) * (T / (m : ℝ)))
      (S + ((k.val + 1 : ℕ) : ℝ) * (T / (m : ℝ))), |y k - φ s| ≤ B) :
    dist ((1 / (m : ℝ)) * ∑ k : Fin m, y k) ((1 / T) * ∫ s in S..(S + T), φ s) ≤ B := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let h : ℝ := T / (m : ℝ); have hh_pos : 0 < h := div_pos hT hm_pos
  have hint : ∀ u v : ℝ, IntervalIntegrable φ volume u v := fun u v ↦ hφ.intervalIntegrable u v
  have hpart : ∫ s in S..(S + T), φ s =
      ∑ k : Fin m, ∫ s in (S + (k.val : ℝ) * h)..(S + ((k.val + 1 : ℕ) : ℝ) * h), φ s := by
    have hp := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ ↦ S + (k : ℝ) * h) (n := m) (μ := volume) (f := φ) (fun _ _ ↦ hint _ _)
    rw [show S + ((0 : ℕ) : ℝ) * h = S by simp,
      show S + (m : ℝ) * h = S + T by dsimp [h]; field_simp [hm_pos.ne']] at hp
    rw [← hp, ← Fin.sum_univ_eq_sum_range]
  have hsum_eq : (1 / (m : ℝ)) * ∑ k : Fin m, y k = (1 / T) * ∑ k : Fin m,
        ∫ _ in (S + (k.val : ℝ) * h)..(S + ((k.val + 1 : ℕ) : ℝ) * h), y k := by
    simp only [intervalIntegral.integral_const, smul_eq_mul,
      show ∀ k : Fin m, (S + ((k.val + 1 : ℕ) : ℝ) * h) - (S + (k.val : ℝ) * h) = h from
        fun _ ↦ by push_cast; ring, ← Finset.mul_sum]
    rw [show (1 / (m : ℝ) : ℝ) = (1 / T) * h by dsimp [h]; field_simp [hm_pos.ne', hT.ne'],
      mul_assoc]
  rw [Real.dist_eq, hsum_eq, hpart, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_pos (one_div_pos.mpr hT)]
  have hterm : ∀ k : Fin m,
      |(∫ _ in (S + (k.val : ℝ) * h)..(S + ((k.val + 1 : ℕ) : ℝ) * h), y k) -
        (∫ s in (S + (k.val : ℝ) * h)..(S + ((k.val + 1 : ℕ) : ℝ) * h), φ s)| ≤ B * h := fun k ↦ by
    let a_k : ℝ := S + (k.val : ℝ) * h; let b_k : ℝ := S + ((k.val + 1 : ℕ) : ℝ) * h
    have hab : a_k ≤ b_k := by dsimp [a_k, b_k]; push_cast; linarith
    rw [← intervalIntegral.integral_sub intervalIntegrable_const (hint a_k b_k), ← Real.norm_eq_abs]
    have hraw := intervalIntegral.norm_integral_le_of_norm_le_const (a := a_k) (b := b_k)
      (f := fun s : ℝ ↦ y k - φ s) (C := B) fun s hs ↦ by
        rw [Set.uIoc_of_le hab] at hs; rw [Real.norm_eq_abs]; exact hy k s ⟨hs.1.le, hs.2⟩
    rwa [show b_k - a_k = h by dsimp [a_k, b_k]; push_cast; ring, abs_of_pos hh_pos] at hraw
  exact ((mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun k _ ↦ hterm k)) (by positivity)).trans_eq
      (by simp [h]; field_simp [hm_pos.ne', hT.ne']))

private lemma tendsto_riemannAvg_zero {E : Type*} [TopologicalSpace E]
    {g : E → ℝ} (hg : Continuous g) {x : ℝ≥0 → E} (hx_cont : Continuous x)
    {T : ℝ} (hT : 0 < T) :
    Tendsto (fun m : ℕ ↦
        let m' := m + 1
        let h_nn : ℝ≥0 := NNReal.mk (T / (m' : ℝ)) (div_pos hT (Nat.cast_pos.mpr m.succ_pos)).le
        (1 / (m' : ℝ)) * ∑ k : Fin m', g (x ((k.val : ℕ) * h_nn)))
      atTop (𝓝 ((1 / T) * ∫ s in (0 : ℝ)..T, g (x s.toNNReal))) := by
  have hfg : Continuous (fun s : ℝ ↦ g (x s.toNNReal)) :=
    hg.comp (hx_cont.comp continuous_real_toNNReal)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hfg.continuousOn) (ε / 2) (half_pos hε)
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (T / δ); refine ⟨M₀, fun m hm ↦ ?_⟩
  let m' := m + 1; have hm'_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr m.succ_pos
  let h : ℝ := T / (m' : ℝ); have hh_pos : 0 < h := div_pos hT hm'_pos
  let h_nn : ℝ≥0 := NNReal.mk h hh_pos.le
  have hh_lt_δ : h < δ := by
    have hm_gt : T / δ < (m' : ℝ) := lt_of_lt_of_le hM₀ (by exact_mod_cast Nat.le_succ_of_le hm)
    rwa [div_lt_iff₀ hm'_pos, mul_comm, ← div_lt_iff₀ hδ_pos]
  have hle := dist_finAvg_intervalIntegral_le hfg (S := 0) (B := ε / 2) hT m.succ_pos
    (y := fun k : Fin m' ↦ g (x ((k.val : ℕ) * h_nn))) fun k s hs ↦ by
      simp only [zero_add] at hs
      have hb_le : ((k.val + 1 : ℕ) : ℝ) * h ≤ T := by
        have hmT : (m' : ℝ) * h = T := by dsimp [h]; field_simp [hm'_pos.ne']
        nlinarith [show ((k.val + 1 : ℕ) : ℝ) ≤ (m' : ℝ) by exact_mod_cast Nat.succ_le_of_lt k.isLt]
      have ha_mem : (k.val : ℝ) * h ∈ Set.Icc 0 T := ⟨by positivity, hs.1.trans (hs.2.trans hb_le)⟩
      have hd : dist ((k.val : ℝ) * h) s < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hs.1])]
        linarith [hs.2, show ((k.val + 1 : ℕ) : ℝ) * h - (k.val : ℝ) * h = h by push_cast; ring]
      have ha_nn : ((k.val : ℝ) * h).toNNReal = (k.val : ℕ) * h_nn := by
        ext; rw [Real.coe_toNNReal _ ha_mem.1]; dsimp [h_nn]; push_cast; rfl
      have huc_s := hδ_uc _ ha_mem s ⟨ha_mem.1.trans hs.1, hs.2.trans hb_le⟩ hd
      rw [Real.dist_eq, ha_nn] at huc_s; exact huc_s.le
  rw [zero_add] at hle; exact hle.trans_lt (half_lt_self hε)

private lemma sde_shifted_step {ι : Type*} [Fintype ι]
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hb_cont : Continuous b)
    {x : ℝ≥0 → EuclideanSpace ℝ ι} {w : ι → ℝ≥0 → ℝ} (hx_cont : Continuous x)
    (hx_eq : ∀ t : ℝ≥0, x t = x 0 - (∫ s in (0 : ℝ)..(t : ℝ), b (x s.toNNReal)) +
      WithLp.toLp 2 (fun i ↦ w i t)) (t₁ t₂ : ℝ≥0) :
    x t₂ = x t₁ - (∫ s in (t₁ : ℝ)..(t₂ : ℝ), b (x s.toNNReal)) +
      WithLp.toLp 2 (fun i ↦ w i t₂ - w i t₁) := by
  have hint : ∀ u v : ℝ, IntervalIntegrable (fun s : ℝ ↦ b (x s.toNNReal)) volume u v :=
    fun u v ↦ (hb_cont.comp (hx_cont.comp continuous_real_toNNReal)).intervalIntegrable u v
  have hadj := intervalIntegral.integral_add_adjacent_intervals (hint 0 t₁) (hint t₁ t₂)
  ext i
  have h1i := congrArg (fun v : EuclideanSpace ℝ ι ↦ v.ofLp i) (hx_eq t₁)
  have h2i := congrArg (fun v : EuclideanSpace ℝ ι ↦ v.ofLp i) (hx_eq t₂)
  have hadji := congrArg (fun v : EuclideanSpace ℝ ι ↦ v.ofLp i) hadj
  simp only [PiLp.add_apply, PiLp.sub_apply] at h1i h2i hadji ⊢; linarith

private lemma discrete_gronwall_uniform {N : ℕ} {A h L : ℝ} (hA : 0 ≤ A) (hh : 0 ≤ h)
    (hL : 0 ≤ L) {e : Fin (N + 1) → ℝ} (he0 : e 0 ≤ 0)
    (hstep : ∀ k : Fin N, e k.succ ≤ (1 + L * h) * e k.castSucc + A * h) (k : Fin (N + 1)) :
    e k ≤ A * (k.val : ℝ) * h * Real.exp (L * (N : ℝ) * h) := by
  have hrec : ∀ j : Fin (N + 1), e j ≤ A * (j.val : ℝ) * h * (1 + L * h) ^ j.val :=
    Fin.induction (by simpa using he0) fun r ih ↦ by
      have hpow_ge : 1 ≤ (1 + L * h) ^ (r.val + 1) := one_le_pow₀ (by linarith [mul_nonneg hL hh])
      exact (hstep r).trans ((add_le_add (mul_le_mul_of_nonneg_left ih (by positivity))
        (le_mul_of_one_le_right (mul_nonneg hA hh) hpow_ge)).trans_eq
          (by rw [Fin.val_castSucc, Fin.val_succ, pow_succ]; push_cast; ring))
  have hpow_exp : (1 + L * h) ^ k.val ≤ Real.exp (L * (N : ℝ) * h) := by
    refine ((pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (L * h)])
      k.val).trans_eq (Real.exp_nat_mul (L * h) k.val).symm).trans (Real.exp_le_exp.mpr ?_)
    have hkN : (k.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    nlinarith [mul_nonneg hL hh]
  exact (hrec k).trans (mul_le_mul_of_nonneg_left hpow_exp (by positivity))

private lemma norm_eulerTraj_sub_sde_le {ι : Type*} [Fintype ι]
    {L : ℝ≥0} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hb : LipschitzWith L b)
    {x : ℝ≥0 → EuclideanSpace ℝ ι} {w : ι → ℝ≥0 → ℝ} (hx_cont : Continuous x)
    (hx_eq : ∀ t : ℝ≥0, x t = x 0 - (∫ s in (0 : ℝ)..(t : ℝ), b (x s.toNNReal)) +
      WithLp.toLp 2 (fun i ↦ w i t)) (S h_nn : ℝ≥0) (hh : 0 < h_nn) (N : ℕ) {η : ℝ} (hη : 0 ≤ η)
    (hosc : ∀ j : Fin N, ∀ s ∈ Set.uIoc ((S + (j.val : ℕ) * h_nn : ℝ≥0) : ℝ)
      ((S + (j.val + 1 : ℕ) * h_nn : ℝ≥0) : ℝ),
      ‖x s.toNNReal - x (S + (j.val : ℕ) * h_nn)‖ ≤ η) (k : Fin (N + 1)) :
    ‖x (S + (k.val : ℕ) * h_nn) - eulerTraj b (h_nn : ℝ) (x S)
        (shiftedGridInc (fun i t (_ : Unit) ↦ w i t) S h_nn N ()) k‖ ≤
      (L : ℝ) * η * ((N : ℝ) * (h_nn : ℝ)) * Real.exp ((L : ℝ) * ((N : ℝ) * (h_nn : ℝ))) := by
  let h : ℝ := h_nn; have hh_pos : 0 < h := hh
  let Y := eulerTraj b h (x S) (shiftedGridInc (fun i t (_ : Unit) ↦ w i t) S h_nn N ())
  have hgr := discrete_gronwall_uniform (N := N) (A := (L : ℝ) * η) (h := h) (L := (L : ℝ))
    (by positivity) hh_pos.le (NNReal.coe_nonneg L)
    (e := fun j ↦ ‖x (S + (j.val : ℕ) * h_nn) - Y j‖) (by simp [Y]) (fun j ↦ ?_) k
  · have hkN : (k.val : ℝ) * h ≤ (N : ℝ) * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ k.isLt) hh_pos.le
    have hgr' : ‖x (S + (k.val : ℕ) * h_nn) - Y k‖ ≤
        (L : ℝ) * η * ((k.val : ℝ) * h) * Real.exp ((L : ℝ) * ((N : ℝ) * h)) := by
      simpa only [mul_assoc] using hgr
    exact hgr'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hkN (by positivity)) (Real.exp_nonneg _))
  · let t₁ : ℝ≥0 := S + (j.val : ℕ) * h_nn; let t₂ : ℝ≥0 := S + (j.val + 1 : ℕ) * h_nn
    have hy_step : Y j.succ = Y j.castSucc - h • b (Y j.castSucc) +
        WithLp.toLp 2 (fun i ↦ w i t₂ - w i t₁) := by
      simp only [Y, eulerTraj_castSucc_succ, additiveEulerStep_apply, shiftedGridInc_apply]
      congr 1; ext i; simp only [PiLp.smul_apply, smul_eq_mul, t₂, t₁]
      exact mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr hh_pos)
    have hdiff_t : (t₂ : ℝ) - (t₁ : ℝ) = h := by dsimp [t₂, t₁, h]; push_cast; ring
    have hint_bx : IntervalIntegrable (fun s : ℝ ↦ b (x s.toNNReal)) volume (t₁ : ℝ) (t₂ : ℝ) :=
      (hb.continuous.comp (hx_cont.comp continuous_real_toNNReal)).intervalIntegrable _ _
    have hdiff : x t₂ - Y j.succ = (x t₁ - Y j.castSucc) -
        ∫ s in (t₁ : ℝ)..(t₂ : ℝ), (b (x s.toNNReal) - b (Y j.castSucc)) := by
      rw [sde_shifted_step hb.continuous hx_cont hx_eq t₁ t₂, hy_step,
        intervalIntegral.integral_sub (f := fun s : ℝ ↦ b (x s.toNNReal))
          (g := fun _ : ℝ ↦ b (Y j.castSucc)) hint_bx intervalIntegrable_const,
        intervalIntegral.integral_const, hdiff_t]; abel
    change ‖x t₂ - Y j.succ‖ ≤ (1 + (L : ℝ) * h) * ‖x t₁ - Y j.castSucc‖ + (L : ℝ) * η * h
    rw [hdiff]; refine (norm_sub_le _ _).trans ?_
    have hraw := intervalIntegral.norm_integral_le_of_norm_le_const (a := (t₁ : ℝ))
      (b := (t₂ : ℝ)) (f := fun s : ℝ ↦ b (x s.toNNReal) - b (Y j.castSucc))
      (C := (L : ℝ) * (η + ‖x t₁ - Y j.castSucc‖)) fun s hs ↦ by
        have htri : ‖x s.toNNReal - Y j.castSucc‖ ≤ η + ‖x t₁ - Y j.castSucc‖ := by
          have hadd : ‖x s.toNNReal - Y j.castSucc‖ ≤
              ‖x s.toNNReal - x t₁‖ + ‖x t₁ - Y j.castSucc‖ := by
            simpa only [sub_add_sub_cancel] using
              norm_add_le (x s.toNNReal - x t₁) (x t₁ - Y j.castSucc)
          exact hadd.trans (add_le_add (hosc j s hs) le_rfl)
        have hbl : ‖b (x s.toNNReal) - b (Y j.castSucc)‖ ≤
            (L : ℝ) * ‖x s.toNNReal - Y j.castSucc‖ := by
          simpa [dist_eq_norm] using hb.dist_le_mul (x s.toNNReal) (Y j.castSucc)
        exact hbl.trans (mul_le_mul_of_nonneg_left htri (NNReal.coe_nonneg L))
    rw [abs_of_pos (by linarith), hdiff_t] at hraw; linarith

private lemma tendsto_eulerWindowAvg_shifted {ι : Type*} [Fintype ι]
    {L Kf : ℝ≥0} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hb : LipschitzWith L b)
    {g : EuclideanSpace ℝ ι → ℝ} (hg : LipschitzWith Kf g)
    {x : ℝ≥0 → EuclideanSpace ℝ ι} {w : ι → ℝ≥0 → ℝ} (hx_cont : Continuous x)
    (hx_eq : ∀ t : ℝ≥0, x t = x 0 - (∫ s in (0 : ℝ)..(t : ℝ), b (x s.toNNReal)) +
      WithLp.toLp 2 (fun i ↦ w i t)) (S : ℝ≥0) {T : ℝ} (hT : 0 < T) (q : ℕ) :
    Tendsto (fun m : ℕ ↦
        let m' := m + 1
        let h_nn : ℝ≥0 := NNReal.mk (T / (m' : ℝ)) (div_pos hT (Nat.cast_pos.mpr m.succ_pos)).le
        eulerWindowAvg b g (h_nn : ℝ) q m' (x S)
          (shiftedGridInc (fun i t (_ : Unit) ↦ w i t) S h_nn ((q + 1) * m') ()))
      atTop (𝓝 ((1 / T) * ∫ s in ((S : ℝ) + (q : ℝ) * T)..((S : ℝ) + ((q + 1 : ℕ) : ℝ) * T),
        g (x s.toNNReal))) := by
  let Tend := (S : ℝ) + ((q + 1 : ℕ) : ℝ) * T
  let C_tot : ℝ := ((Kf : ℝ) + 1) * (1 + (L : ℝ) * (((q + 1 : ℕ) : ℝ) * T) *
    Real.exp ((L : ℝ) * (((q + 1 : ℕ) : ℝ) * T)))
  have hC_pos : 0 < C_tot := by positivity
  rw [Metric.tendsto_atTop]; intro ε hε
  let η : ℝ := ε / (2 * C_tot); have hη_pos : 0 < η := div_pos hε (mul_pos zero_lt_two hC_pos)
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (by fun_prop : Continuous fun s : ℝ ↦ x s.toNNReal).continuousOn) η hη_pos
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (T / δ); refine ⟨M₀, fun m hm ↦ ?_⟩
  let m' := m + 1; have hm'_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr m.succ_pos
  let h : ℝ := T / (m' : ℝ); have hh_pos : 0 < h := div_pos hT hm'_pos
  let h_nn : ℝ≥0 := NNReal.mk h hh_pos.le
  have hh_lt_δ : h < δ := by
    have hm_gt : T / δ < (m' : ℝ) := lt_of_lt_of_le hM₀ (by exact_mod_cast Nat.le_succ_of_le hm)
    rwa [div_lt_iff₀ hm'_pos, mul_comm, ← div_lt_iff₀ hδ_pos]
  let N := (q + 1) * m'
  have hNh : (N : ℝ) * h = ((q + 1 : ℕ) : ℝ) * T := by
    have hm_ne : (m' : ℝ) ≠ 0 := hm'_pos.ne'; dsimp [N, h]; push_cast; field_simp
  let Y := eulerTraj b h (x S) (shiftedGridInc (fun i t (_ : Unit) ↦ w i t) S h_nn N ())
  let E_gron : ℝ := (L : ℝ) * η * (((q + 1 : ℕ) : ℝ) * T) *
    Real.exp ((L : ℝ) * (((q + 1 : ℕ) : ℝ) * T))
  have herr : ∀ k : Fin (N + 1), ‖x (S + (k.val : ℕ) * h_nn) - Y k‖ ≤ E_gron := fun k ↦ by
    have hgr :=
      norm_eulerTraj_sub_sde_le hb hx_cont hx_eq S h_nn hh_pos N hη_pos.le (fun j s hs ↦ ?_) k
    · change _ ≤ (L : ℝ) * η * ((N : ℝ) * h) * Real.exp ((L : ℝ) * ((N : ℝ) * h)) at hgr
      dsimp [E_gron]; rwa [hNh] at hgr
    · let t₁ : ℝ≥0 := S + (j.val : ℕ) * h_nn; let t₂ : ℝ≥0 := S + (j.val + 1 : ℕ) * h_nn
      have ht₁_le_t₂ : (t₁ : ℝ) ≤ (t₂ : ℝ) := by dsimp [t₁, t₂, h_nn]; push_cast; linarith
      rw [Set.uIoc_of_le ht₁_le_t₂] at hs
      have hdiff_t : (t₂ : ℝ) - (t₁ : ℝ) = h := by dsimp [t₂, t₁, h_nn]; push_cast; ring
      have ht₂_le : (t₂ : ℝ) ≤ Tend := by
        have hjN : ((j.val + 1 : ℕ) : ℝ) * h ≤ (N : ℝ) * h :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt j.isLt) hh_pos.le
        have : (t₂ : ℝ) = (S : ℝ) + ((j.val + 1 : ℕ) : ℝ) * h := by dsimp [t₂, h_nn]; push_cast; rfl
        dsimp [Tend]; linarith [hNh]
      have hdist_s : dist s (t₁ : ℝ) < δ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2]
      simpa [dist_eq_norm, Real.toNNReal_coe] using
        (hδ_uc s ⟨le_trans (NNReal.coe_nonneg t₁) hs.1.le, hs.2.trans ht₂_le⟩
          (t₁ : ℝ) ⟨NNReal.coe_nonneg t₁, by linarith⟩ hdist_s).le
  have hg_cont : Continuous g := hg.continuous; let S' : ℝ := (S : ℝ) + (q : ℝ) * T
  have hdist := dist_finAvg_intervalIntegral_le
    (by fun_prop : Continuous fun s : ℝ ↦ g (x s.toNNReal))
    (S := S') (B := (Kf : ℝ) * (η + E_gron)) hT m.succ_pos
    (y := fun r : Fin m' ↦ g (Y ⟨q * m' + r.val, eulerWindowIndexLt q m' r⟩)) fun r s hs ↦ by
      let idx : Fin (N + 1) := ⟨q * m' + r.val, eulerWindowIndexLt q m' r⟩
      have ha_eq : S' + (r.val : ℝ) * h = (S : ℝ) + (idx.val : ℝ) * h := by
        dsimp [S', idx, h]; have : (m' : ℝ) ≠ 0 := hm'_pos.ne'; push_cast; field_simp; ring
      have hb_le : S' + ((r.val + 1 : ℕ) : ℝ) * h ≤ Tend := by
        have hr1 : ((r.val + 1 : ℕ) : ℝ) * h ≤ (m' : ℝ) * h :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt r.isLt) hh_pos.le
        have hmT : (m' : ℝ) * h = T := by dsimp [h]; field_simp [hm'_pos.ne']
        dsimp [S', Tend]; push_cast at hr1 ⊢; linarith
      have ha_nn : (S' + (r.val : ℝ) * h).toNNReal = S + (idx.val : ℕ) * h_nn := by
        ext; rw [Real.coe_toNNReal _ (by dsimp [S']; positivity), ha_eq]
        dsimp [h_nn]; push_cast; rfl
      have hdist_s : dist s (S' + (r.val : ℝ) * h) < δ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
        have : (S' + ((r.val + 1 : ℕ) : ℝ) * h) - (S' + (r.val : ℝ) * h) = h := by push_cast; ring
        linarith [hs.2]
      have hosc : ‖x s.toNNReal - x (S + (idx.val : ℕ) * h_nn)‖ ≤ η := by
        have huc := hδ_uc s ⟨(by dsimp [S']; positivity : 0 ≤ S' + (r.val : ℝ) * h).trans hs.1,
          hs.2.trans hb_le⟩ _ ⟨by dsimp [S']; positivity, hs.1.trans (hs.2.trans hb_le)⟩ hdist_s
        rw [dist_eq_norm, ha_nn] at huc; exact huc.le
      have htri : ‖Y idx - x s.toNNReal‖ ≤ η + E_gron := by
        have hd := dist_triangle (Y idx) (x (S + (idx.val : ℕ) * h_nn)) (x s.toNNReal)
        rw [dist_comm (Y idx) (x (S + (idx.val : ℕ) * h_nn)),
          dist_comm (x (S + (idx.val : ℕ) * h_nn)) (x s.toNNReal), dist_eq_norm, dist_eq_norm,
          dist_eq_norm] at hd
        linarith [herr idx, hosc]
      have hgl : |g (Y idx) - g (x s.toNNReal)| ≤ (Kf : ℝ) * ‖Y idx - x s.toNNReal‖ := by
        simpa [Real.dist_eq, dist_eq_norm] using hg.dist_le_mul (Y idx) (x s.toNNReal)
      exact hgl.trans (mul_le_mul_of_nonneg_left htri (NNReal.coe_nonneg Kf))
  rw [show S' + T = (S : ℝ) + ((q + 1 : ℕ) : ℝ) * T by dsimp [S']; push_cast; ring,
    ← eulerWindowAvg_apply] at hdist
  refine hdist.trans_lt ?_
  calc (Kf : ℝ) * (η + E_gron) < C_tot * η := by
        have : (Kf : ℝ) < (Kf : ℝ) + 1 := lt_add_one _
        have hexp_pos : 0 < 1 + (L : ℝ) * (((q + 1 : ℕ) : ℝ) * T) *
            Real.exp ((L : ℝ) * (((q + 1 : ℕ) : ℝ) * T)) := by positivity
        dsimp [E_gron, C_tot]
        nlinarith [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right this hexp_pos) hη_pos]
    _ = ε / 2 := by dsimp [η]; have : C_tot ≠ 0 := hC_pos.ne'; field_simp
    _ < ε := half_lt_self hε

private lemma continuous_eulerWindowAvg_pair {ι : Type*} [Fintype ι]
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hb : Continuous b)
    {g : EuclideanSpace ℝ ι → ℝ} (hg : Continuous g) (h : ℝ) (q m : ℕ) :
    Continuous (fun p : EuclideanSpace ℝ ι × (Fin ((q + 1) * m) × ι → ℝ) ↦
      eulerWindowAvg b g h q m p.1 p.2) := by
  have htr : ∀ k : Fin ((q + 1) * m + 1),
      Continuous (fun p : EuclideanSpace ℝ ι × (Fin ((q + 1) * m) × ι → ℝ) ↦
        eulerTraj b h p.1 p.2 k) :=
    Fin.induction (by simpa using continuous_fst) fun j ih ↦ by
      simp only [eulerTraj_castSucc_succ, additiveEulerStep_apply]
      have hvec : Continuous (fun p : EuclideanSpace ℝ ι × (Fin ((q + 1) * m) × ι → ℝ) ↦
          WithLp.toLp 2 (fun i ↦ p.2 (j, i))) :=
        (PiLp.continuous_toLp 2 _).comp
          (continuous_pi fun i ↦ (continuous_apply (j, i)).comp continuous_snd)
      exact (ih.sub ((continuous_const (y := h)).smul (hb.comp ih))).add
        ((continuous_const (y := Real.sqrt h)).smul hvec)
  simp only [eulerWindowAvg_apply]
  exact continuous_const.mul (continuous_finsetSum Finset.univ fun r _ ↦
    hg.comp (htr ⟨q * m + r.val, eulerWindowIndexLt q m r⟩))

private lemma measurable_eulerWindowAvg_eval {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hb : Continuous b)
    {g : EuclideanSpace ℝ ι → ℝ} (hg : Continuous g)
    {W : ι → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι} (hX : Adapted ℱ X) (S : ℝ≥0) {T : ℝ} (hT : 0 < T)
    (q m : ℕ) :
    let m' := m + 1
    let h_nn : ℝ≥0 := NNReal.mk (T / (m' : ℝ)) (div_pos hT (Nat.cast_pos.mpr m.succ_pos)).le
    Measurable (fun ω ↦ eulerWindowAvg b g (h_nn : ℝ) q m' (X S ω)
      (shiftedGridInc W S h_nn ((q + 1) * m') ω)) := by
  intro m' h_nn
  obtain ⟨hmξ, _, _⟩ := shiftedGridInc_indep_and_law hW S
    (show (0 : ℝ≥0) < h_nn from div_pos hT (Nat.cast_pos.mpr m.succ_pos)) ((q + 1) * m')
  exact (continuous_eulerWindowAvg_pair hb hg (h_nn : ℝ) q m').measurable.comp
    (((hX S).mono (ℱ.le S) le_rfl).prodMk hmξ)

private lemma clampReal_lipschitz_and_bdd {E : Type*} [PseudoMetricSpace E]
    {Kf : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith Kf f) {R : ℝ} (hR : 0 ≤ R) :
    LipschitzWith Kf (fun x ↦ max (-R) (min R (f x))) ∧ ∀ x, |max (-R) (min R (f x))| ≤ R :=
  ⟨by simpa using (LipschitzWith.const (-R)).max ((LipschitzWith.const R).min hf),
   fun _ ↦ abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩⟩

private lemma clampReal_eq_eulerWindowAvg {ι : Type*} [Fintype ι]
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) {g : EuclideanSpace ℝ ι → ℝ}
    {R : ℝ} (hg_bdd : ∀ x, |g x| ≤ R) (h : ℝ) (q : ℕ) {m : ℕ} (hm : 0 < m)
    (y₀ : EuclideanSpace ℝ ι) (ξ : Fin ((q + 1) * m) × ι → ℝ) :
    max (-R) (min R (eulerWindowAvg b g h q m y₀ ξ)) = eulerWindowAvg b g h q m y₀ ξ := by
  have habs : |eulerWindowAvg b g h q m y₀ ξ| ≤ R := by
    rw [eulerWindowAvg_apply]; exact abs_finAvg_le hm _ fun _ ↦ hg_bdd _
  rcases abs_le.mp habs with ⟨hl, hu⟩; rw [min_eq_right hu, max_eq_right hl]

private lemma integrable_of_ae_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} {C : ℝ} (hfm : AEStronglyMeasurable f P)
    (hb : ∀ᵐ ω ∂P, |f ω| ≤ C) : Integrable f P :=
  (integrable_const C).mono' hfm (hb.mono fun _ h ↦ by rwa [Real.norm_eq_abs])

private lemma integrable_exp_mul_of_ae_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} {c B : ℝ} (hfm : AEStronglyMeasurable f P)
    (hb : ∀ᵐ ω ∂P, |f ω| ≤ B) : Integrable (fun ω ↦ Real.exp (c * f ω)) P :=
  integrable_of_ae_abs_le (Real.continuous_exp.comp_aestronglyMeasurable (hfm.const_mul c))
    (hb.mono fun _ h ↦ by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans <| by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg c)))

private lemma abs_integral_le_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {R : ℝ} (hf : Integrable f P)
    (hb : ∀ ω, |f ω| ≤ R) : |∫ ω, f ω ∂P| ≤ R := by
  simpa using (norm_integral_le_integral_norm f).trans
    (integral_mono hf.norm (integrable_const R) fun ω ↦ by rw [Real.norm_eq_abs]; exact hb ω)

private lemma tendsto_rho_helpers {M : ℝ} {L : ℝ≥0} (hM : 0 < M) (hML : M ≤ (L : ℝ))
    {T : ℝ} (hT : 0 < T) (q : ℕ) :
    (∀ᶠ m : ℕ in atTop,
        0 < 2 * M * (T / ((m + 1 : ℕ) : ℝ)) - (L : ℝ) ^ 2 * (T / ((m + 1 : ℕ) : ℝ)) ^ 2) ∧
      Tendsto (fun m : ℕ ↦
          let h := T / ((m + 1 : ℕ) : ℝ); h / (1 - eulerRho M L h)) atTop (𝓝 (1 / M)) ∧
      Tendsto (fun m : ℕ ↦
          Real.exp (-((q * (m + 1) : ℕ) : ℝ) * (1 - eulerRho M L (T / ((m + 1 : ℕ) : ℝ)))))
        atTop (𝓝 (Real.exp (-M * (q : ℝ) * T))) := by
  have hh_lim : Tendsto (fun m : ℕ ↦ T / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hlin_lim : Tendsto (fun m : ℕ ↦ 2 * M - (L : ℝ) ^ 2 * (T / ((m + 1 : ℕ) : ℝ)))
      atTop (𝓝 (2 * M)) := by simpa using tendsto_const_nhds.sub (hh_lim.const_mul ((L : ℝ) ^ 2))
  have hev_h2 : ∀ᶠ m : ℕ in atTop,
      0 < 2 * M * (T / ((m + 1 : ℕ) : ℝ)) - (L : ℝ) ^ 2 * (T / ((m + 1 : ℕ) : ℝ)) ^ 2 :=
    (hlin_lim.eventually (lt_mem_nhds (by positivity))).mono fun m hm ↦ by
      rw [show 2 * M * (T / ((m + 1 : ℕ) : ℝ)) - (L : ℝ) ^ 2 * (T / ((m + 1 : ℕ) : ℝ)) ^ 2 =
        (T / ((m + 1 : ℕ) : ℝ)) * (2 * M - (L : ℝ) ^ 2 * (T / ((m + 1 : ℕ) : ℝ))) by ring]
      exact mul_pos (div_pos hT (Nat.cast_pos.mpr m.succ_pos)) hm
  have hρ_lim : Tendsto (fun m : ℕ ↦ eulerRho M L (T / ((m + 1 : ℕ) : ℝ))) atTop (𝓝 1) := by
    have hrad : Tendsto (fun m : ℕ ↦
        1 - 2 * M * (T / ((m + 1 : ℕ) : ℝ)) + (L : ℝ) ^ 2 * (T / ((m + 1 : ℕ) : ℝ)) ^ 2)
        atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.sub (hh_lim.const_mul (2 * M))).add
        ((hh_lim.pow 2).const_mul ((L : ℝ) ^ 2))
    rw [← Real.sqrt_one]
    exact ((Real.continuous_sqrt.tendsto 1).comp hrad).congr fun _ ↦ (eulerRho_def _ _ _).symm
  have hquot_lim : Tendsto (fun m : ℕ ↦
      let h := T / ((m + 1 : ℕ) : ℝ); h / (1 - eulerRho M L h)) atTop (𝓝 (1 / M)) := by
    have hnum_den := ((tendsto_const_nhds (x := (1 : ℝ))).add hρ_lim).div hlin_lim (by positivity)
    rw [show (1 + 1) / (2 * M) = 1 / M by field_simp; ring] at hnum_den
    refine hnum_den.congr' (hev_h2.mono fun m hm ↦ ?_)
    let h := T / ((m + 1 : ℕ) : ℝ)
    obtain ⟨_, _, h1ρ, hρ_sq⟩ := eulerRho_props hML (div_pos hT (Nat.cast_pos.mpr m.succ_pos)) hm
    have h1_sub_sq : (1 - eulerRho M L h) * (1 + eulerRho M L h) =
        h * (2 * M - (L : ℝ) ^ 2 * h) := by
      calc (1 - eulerRho M L h) * (1 + eulerRho M L h) = 1 - eulerRho M L h ^ 2 := by ring
        _ = 1 - (1 - 2 * M * h + (L : ℝ) ^ 2 * h ^ 2) := by rw [hρ_sq]
        _ = h * (2 * M - (L : ℝ) ^ 2 * h) := by ring
    have hden_ne : 2 * M - (L : ℝ) ^ 2 * h ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at h1_sub_sq; exact (mul_pos h1ρ (by linarith)).ne' h1_sub_sq
    simp only [Pi.div_apply]; rw [div_eq_div_iff hden_ne h1ρ.ne']
    linarith [mul_comm (1 + eulerRho M L h) (1 - eulerRho M L h)]
  have h1_sub_lim : Tendsto (fun m : ℕ ↦
      ((q * (m + 1) : ℕ) : ℝ) * (1 - eulerRho M L (T / ((m + 1 : ℕ) : ℝ))))
      atTop (𝓝 (M * (q : ℝ) * T)) := by
    have hmul := (by simpa [one_div] using hquot_lim.inv₀ (by positivity) :
      Tendsto (fun m : ℕ ↦
        (1 - eulerRho M L (T / ((m + 1 : ℕ) : ℝ))) / (T / ((m + 1 : ℕ) : ℝ)))
        atTop (𝓝 M)).const_mul ((q : ℝ) * T)
    rw [show (q : ℝ) * T * M = M * (q : ℝ) * T by ring] at hmul
    refine hmul.congr fun m ↦ ?_
    have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr m.succ_pos).ne'
    have hT_ne : T ≠ 0 := hT.ne'; push_cast; field_simp
  refine ⟨hev_h2, hquot_lim, ?_⟩
  have hneg := h1_sub_lim.neg; rw [show -(M * (q : ℝ) * T) = -M * (q : ℝ) * T by ring] at hneg
  exact (Real.continuous_exp.tendsto _).comp (hneg.congr fun _ ↦ by ring)

private lemma bounded_timeAvg_shift_invariance {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {L Kf : ℝ≥0} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hb : LipschitzWith L b)
    {W : ι → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hDiff : IsStationaryAdditiveDiffusion ℱ P b W X)
    {g : EuclideanSpace ℝ ι → ℝ} (hg : LipschitzWith Kf g) {R : ℝ}
    (hg_bdd : ∀ x, |g x| ≤ R) {T : ℝ} (hT : 0 < T) (q : ℕ) :
    let A₀ : Ω → ℝ := fun ω ↦ (1 / T) * ∫ s in (0 : ℝ)..T, g (X s.toNNReal ω)
    let Aq : Ω → ℝ := fun ω ↦
      (1 / T) * ∫ s in ((q : ℝ) * T)..(((q + 1 : ℕ) : ℝ) * T), g (X s.toNNReal ω)
    AEStronglyMeasurable A₀ P ∧ AEStronglyMeasurable Aq P ∧
      (∀ᵐ ω ∂P, |A₀ ω| ≤ R ∧ |Aq ω| ≤ R) ∧
      (∫ ω, A₀ ω ∂P = ∫ ω, g (X 0 ω) ∂P ∧
        ∀ ψ : ℝ → ℝ, Continuous ψ → ∫ ω, ψ (Aq ω) ∂P = ∫ ω, ψ (A₀ ω) ∂P) := by
  have := hDiff.isProbabilityMeasure; intro A₀ Aq
  let Sq : ℝ≥0 := NNReal.mk ((q : ℝ) * T) (by positivity)
  let seqS (S : ℝ≥0) (m : ℕ) (ω : Ω) : ℝ :=
    let m' := m + 1
    let h_nn : ℝ≥0 := NNReal.mk (T / (m' : ℝ)) (div_pos hT (Nat.cast_pos.mpr m.succ_pos)).le
    eulerWindowAvg b g (h_nn : ℝ) 0 m' (X S ω) (shiftedGridInc W S h_nn ((0 + 1) * m') ω)
  have hmeas_seq : ∀ (S : ℝ≥0) (m : ℕ), Measurable (seqS S m) := fun S m ↦
    measurable_eulerWindowAvg_eval hb.continuous hg.continuous hDiff.filteredBrownian hDiff.adapted
      S hT 0 m
  have hseq_bdd : ∀ (S : ℝ≥0) (m : ℕ) (ω : Ω), |seqS S m ω| ≤ R := fun _ m _ ↦ by
    dsimp only [seqS]; rw [eulerWindowAvg_apply]; exact abs_finAvg_le m.succ_pos _ fun _ ↦ hg_bdd _
  have hlim0 : ∀ᵐ ω ∂P, Tendsto (fun m ↦ seqS 0 m ω) atTop (𝓝 (A₀ ω)) := by
    filter_upwards [hDiff.ae_sde] with ω ⟨hxc, hxeq⟩
    have ht := tendsto_eulerWindowAvg_shifted hb hg hxc hxeq 0 hT 0
    simp only [NNReal.coe_zero, Nat.cast_zero, zero_mul, add_zero, zero_add, Nat.cast_one,
      one_mul] at ht
    exact ht.congr fun _ ↦ by dsimp only [seqS]; rw [shiftedGridInc_unit]
  have hlimq : ∀ᵐ ω ∂P, Tendsto (fun m ↦ seqS Sq m ω) atTop (𝓝 (Aq ω)) := by
    filter_upwards [hDiff.ae_sde] with ω ⟨hxc, hxeq⟩
    have ht := tendsto_eulerWindowAvg_shifted hb hg hxc hxeq Sq hT 0
    rw [show (Sq : ℝ) + ((0 : ℕ) : ℝ) * T = (q : ℝ) * T by simp [Sq],
      show (Sq : ℝ) + ((0 + 1 : ℕ) : ℝ) * T = ((q + 1 : ℕ) : ℝ) * T by
        simp only [Sq, NNReal.coe_mk]; push_cast; ring] at ht
    exact ht.congr fun _ ↦ by dsimp only [seqS]; rw [shiftedGridInc_unit]
  have hbdd_ae : ∀ᵐ ω ∂P, |A₀ ω| ≤ R ∧ |Aq ω| ≤ R := by
    have hq_le : (q : ℝ) * T ≤ ((q + 1 : ℕ) : ℝ) * T := by push_cast; nlinarith
    exact .of_forall fun _ ↦ ⟨abs_intervalIntegral_div_le hT hT.le (by ring) fun _ _ ↦ hg_bdd _,
      abs_intervalIntegral_div_le hT hq_le (by push_cast; ring) fun _ _ ↦ hg_bdd _⟩
  have heq_int_seq : ∀ (m : ℕ) (ψ : ℝ → ℝ), Continuous ψ →
      ∫ ω, ψ (seqS Sq m ω) ∂P = ∫ ω, ψ (seqS 0 m ω) ∂P := fun m ψ hψ ↦ by
    let m' := m + 1; let N₀ := (0 + 1) * m'
    let h_nn : ℝ≥0 := NNReal.mk (T / (m' : ℝ)) (div_pos hT (Nat.cast_pos.mpr m.succ_pos)).le
    have hh_nn : 0 < h_nn := div_pos hT (Nat.cast_pos.mpr m.succ_pos)
    let Φ : EuclideanSpace ℝ ι × (Fin N₀ × ι → ℝ) → ℝ :=
      fun p ↦ ψ (max (-R) (min R (eulerWindowAvg b g (h_nn : ℝ) 0 m' p.1 p.2)))
    have hΦ_cont : Continuous Φ := hψ.comp (continuous_const.max (continuous_const.min
      (continuous_eulerWindowAvg_pair hb.continuous hg.continuous (h_nn : ℝ) 0 m')))
    obtain ⟨hmξ_Sq, _, _⟩ := shiftedGridInc_indep_and_law hDiff.filteredBrownian Sq hh_nn N₀
    obtain ⟨hmξ_0, _, _⟩ := shiftedGridInc_indep_and_law hDiff.filteredBrownian 0 hh_nn N₀
    have hclamp_eq : ∀ (S : ℝ≥0) (ω : Ω),
        ψ (seqS S m ω) = Φ (X S ω, shiftedGridInc W S h_nn N₀ ω) := fun S ω ↦ by
      dsimp only [Φ, seqS, N₀, m', h_nn]
      rw [clampReal_eq_eulerWindowAvg b hg_bdd (h_nn : ℝ) 0 m.succ_pos]
    rw [integral_congr_ae (.of_forall (hclamp_eq Sq)),
      integral_congr_ae (.of_forall (hclamp_eq 0)),
      ← integral_map ((hDiff.measurable_eval Sq).prodMk hmξ_Sq).aemeasurable
        hΦ_cont.aestronglyMeasurable,
      ← integral_map ((hDiff.measurable_eval 0).prodMk hmξ_0).aemeasurable
        hΦ_cont.aestronglyMeasurable,
      map_eval_prod_shiftedGridInc hDiff Sq hh_nn N₀, map_eval_prod_shiftedGridInc hDiff 0 hh_nn N₀]
  have heq_int_cont : ∀ (ψ : ℝ → ℝ), Continuous ψ →
      ∫ ω, ψ (Aq ω) ∂P = ∫ ω, ψ (A₀ ω) ∂P := fun ψ hψ ↦ by
    obtain ⟨Bψ, hBψ⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
      hψ.continuousOn
    have hdct : ∀ {S : ℝ≥0} {Alim : Ω → ℝ},
        (∀ᵐ ω ∂P, Tendsto (fun m ↦ seqS S m ω) atTop (𝓝 (Alim ω))) →
        Tendsto (fun m ↦ ∫ ω, ψ (seqS S m ω) ∂P) atTop (𝓝 (∫ ω, ψ (Alim ω) ∂P)) :=
      fun {S _} hlim ↦ tendsto_integral_of_dominated_convergence (fun _ ↦ Bψ)
        (fun m ↦ (hψ.measurable.comp (hmeas_seq S m)).aestronglyMeasurable) (integrable_const Bψ)
        (fun m ↦ .of_forall fun ω ↦ hBψ _ (abs_le.mp (hseq_bdd S m ω)))
        (hlim.mono fun _ hω ↦ (hψ.tendsto _).comp hω)
    exact tendsto_nhds_unique (hdct hlimq) ((hdct hlim0).congr fun m ↦ (heq_int_seq m ψ hψ).symm)
  have hint_A₀ : ∫ ω, A₀ ω ∂P = ∫ ω, g (X 0 ω) ∂P := by
    let riem (m : ℕ) (ω : Ω) : ℝ :=
      let m' := m + 1
      let h_nn : ℝ≥0 := NNReal.mk (T / (m' : ℝ)) (div_pos hT (Nat.cast_pos.mpr m.succ_pos)).le
      (1 / (m' : ℝ)) * ∑ k : Fin m', g (X ((k.val : ℕ) * h_nn) ω)
    have hint_riem : ∀ m, ∫ ω, riem m ω ∂P = ∫ ω, g (X 0 ω) ∂P := fun m ↦ by
      let m' := m + 1; have hm_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr m.succ_pos
      have hg_int : ∀ t : ℝ≥0, Integrable (fun ω ↦ g (X t ω)) P := fun t ↦
        integrable_of_ae_abs_le
          (hg.continuous.comp_aestronglyMeasurable (hDiff.measurable_eval t).aestronglyMeasurable)
          (.of_forall fun _ ↦ hg_bdd _)
      have hg_eq : ∀ t : ℝ≥0, ∫ ω, g (X t ω) ∂P = ∫ ω, g (X 0 ω) ∂P := fun t ↦ by
        rw [← integral_map (hDiff.measurable_eval t).aemeasurable
            hg.continuous.aestronglyMeasurable,
          ← integral_map (hDiff.measurable_eval 0).aemeasurable
            hg.continuous.aestronglyMeasurable, hDiff.map_eval_eq t]
      dsimp only [riem]
      rw [integral_const_mul, integral_finsetSum Finset.univ (fun _ _ ↦ hg_int _)]
      simp_rw [hg_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm_pos.ne']
    have hdct_r : Tendsto (fun m ↦ ∫ ω, riem m ω ∂P) atTop (𝓝 (∫ ω, A₀ ω ∂P)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ R)
        (fun m ↦ (measurable_const.mul (Finset.measurable_sum Finset.univ fun _ _ ↦
          hg.continuous.measurable.comp (hDiff.measurable_eval _))).aestronglyMeasurable)
        (integrable_const R)
        (fun m ↦ .of_forall fun _ ↦ by
          rw [Real.norm_eq_abs]; exact abs_finAvg_le m.succ_pos _ fun _ ↦ hg_bdd _)
        (hDiff.ae_sde.mono fun _ ⟨hxc, _⟩ ↦ tendsto_riemannAvg_zero hg.continuous hxc hT)
    exact tendsto_nhds_unique hdct_r (tendsto_const_nhds.congr fun m ↦ (hint_riem m).symm)
  exact ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun m ↦ (hmeas_seq 0 m).aestronglyMeasurable)
    hlim0, aestronglyMeasurable_of_tendsto_ae atTop
      (fun m ↦ (hmeas_seq Sq m).aestronglyMeasurable) hlimq, hbdd_ae, hint_A₀, heq_int_cont⟩

private lemma holderConjugate_one_add_pos {ε : ℝ} (hε : 0 < ε) :
    Real.HolderConjugate (1 + ε) ((1 + ε) / ε) := by
  rw [Real.holderConjugate_iff]
  have : 1 + ε ≠ 0 := by linarith
  have : ε ≠ 0 := hε.ne'
  exact ⟨by linarith, by field_simp⟩

private lemma tendsto_rpow_integral_exp_add_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p' c Bmax : ℝ} (hc : 0 ≤ c)
    {Y : ℕ → Ω → ℝ} {Y_lim : Ω → ℝ}
    (hYm : ∀ n, AEStronglyMeasurable (Y n) P) (hYlim_m : AEStronglyMeasurable Y_lim P)
    (hY_bdd : ∀ n ω, 0 ≤ Y n ω ∧ Y n ω ≤ Bmax) (hYlim_bdd : ∀ ω, 0 ≤ Y_lim ω ∧ Y_lim ω ≤ Bmax)
    (hY_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Y_lim ω))) :
    Tendsto (fun n ↦ (∫ ω, Real.exp (c * (Y n ω + ∫ ω', Y n ω' ∂P)) ∂P) ^ (1 / p'))
      atTop (𝓝 ((∫ ω, Real.exp (c * (Y_lim ω + ∫ ω', Y_lim ω' ∂P)) ∂P) ^ (1 / p'))) := by
  have hint_bd : ∀ {Z : Ω → ℝ}, AEStronglyMeasurable Z P →
      (∀ ω, 0 ≤ Z ω ∧ Z ω ≤ Bmax) → ∫ ω', Z ω' ∂P ≤ Bmax := fun hZm hZb ↦
    (le_abs_self _).trans (abs_integral_le_of_le (integrable_of_ae_abs_le hZm
      (.of_forall fun ω ↦ by rw [abs_of_nonneg (hZb ω).1]; exact (hZb ω).2))
      fun ω ↦ by rw [abs_of_nonneg (hZb ω).1]; exact (hZb ω).2)
  have hint_Y_lim : Tendsto (fun n ↦ ∫ ω', Y n ω' ∂P) atTop (𝓝 (∫ ω', Y_lim ω' ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ Bmax) hYm (integrable_const Bmax)
      (fun n ↦ .of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hY_bdd n ω).1]; exact (hY_bdd n ω).2) hY_lim
  have hdct : Tendsto (fun n ↦ ∫ ω, Real.exp (c * (Y n ω + ∫ ω', Y n ω' ∂P)) ∂P)
      atTop (𝓝 (∫ ω, Real.exp (c * (Y_lim ω + ∫ ω', Y_lim ω' ∂P)) ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ Real.exp (c * (2 * Bmax)))
      (fun n ↦ Real.continuous_exp.comp_aestronglyMeasurable
        (((hYm n).add aestronglyMeasurable_const).const_mul c)) (integrable_const _)
      (fun n ↦ .of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (by linarith [(hY_bdd n ω).2, hint_bd (hYm n) (hY_bdd n)]) hc))
      (hY_lim.mono fun _ hω ↦
        (Real.continuous_exp.tendsto _).comp ((hω.add hint_Y_lim).const_mul c))
  have hge1 : 1 ≤ ∫ ω, Real.exp (c * (Y_lim ω + ∫ ω', Y_lim ω' ∂P)) ∂P := by
    have hint_lim := integrable_exp_mul_of_ae_abs_le (c := c) (B := 2 * Bmax)
      (hYlim_m.add aestronglyMeasurable_const) (.of_forall fun ω ↦ by
        simp only [Pi.add_apply]
        rw [abs_of_nonneg (add_nonneg (hYlim_bdd ω).1 (integral_nonneg fun ω' ↦ (hYlim_bdd ω').1))]
        linarith [(hYlim_bdd ω).2, hint_bd hYlim_m hYlim_bdd])
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (f := fun _ : Ω ↦ (1 : ℝ))
        (g := fun ω ↦ Real.exp (c * (Y_lim ω + ∫ ω', Y_lim ω' ∂P)))
        (integrable_const (1 : ℝ)) hint_lim fun ω ↦
          Real.one_le_exp (mul_nonneg hc (add_nonneg (hYlim_bdd ω).1
            (integral_nonneg fun ω' ↦ (hYlim_bdd ω').1)))
  exact ((Real.continuousAt_rpow_const _ (1 / p')
    (Or.inl (by linarith : (0 : ℝ) < _).ne')).tendsto.comp hdct).congr fun _ ↦ rfl

private lemma abs_eulerWindowAvg_sub_zero_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {M : ℝ} {L Kf : ℝ≥0} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsStrongMonotoneDrift M L b) {g : EuclideanSpace ℝ ι → ℝ} (hg : LipschitzWith Kf g)
    {h : ℝ} (hh : 0 < h) (hh2 : 0 < 2 * M * h - (L : ℝ) ^ 2 * h ^ 2)
    (q : ℕ) {m : ℕ} (hm : 0 < m) (y₀ : EuclideanSpace ℝ ι)
    (ξ : Fin ((q + 1) * m) × ι → ℝ) :
    |eulerWindowAvg b g h q m y₀ ξ - eulerWindowAvg b g h q m 0 ξ| ≤
      (Kf : ℝ) * Real.exp (-((q * m : ℕ) : ℝ) * (1 - eulerRho M L h)) * ‖y₀‖ := by
  obtain ⟨hρ0, hρ1, _, _⟩ := eulerRho_props hb.le_lipschitz hh hh2
  rw [eulerWindowAvg_apply, eulerWindowAvg_apply, ← mul_sub, ← Finset.sum_sub_distrib]
  refine abs_finAvg_le hm _ fun r ↦ ?_
  let idx : Fin ((q + 1) * m + 1) := ⟨q * m + r.val, eulerWindowIndexLt q m r⟩
  have hgl : |g (eulerTraj b h y₀ ξ idx) - g (eulerTraj b h 0 ξ idx)| ≤
      (Kf : ℝ) * ‖eulerTraj b h y₀ ξ idx - eulerTraj b h 0 ξ idx‖ := by
    simpa [Real.dist_eq, dist_eq_norm] using hg.dist_le_mul _ _
  have htr := norm_eulerTraj_sub_init_le hb hh hh2 y₀ 0 ξ idx; rw [sub_zero] at htr
  have hexp_le := (pow_le_pow_of_le_one hρ0 hρ1.le (Nat.le_add_right (q * m) r.val)).trans
    (pow_le_exp_neg_mul_one_sub hρ0 (q * m))
  calc |g _ - g _| ≤ (Kf : ℝ) * (eulerRho M L h ^ idx.val * ‖y₀‖) :=
        hgl.trans (mul_le_mul_of_nonneg_left htr (NNReal.coe_nonneg Kf))
    _ ≤ (Kf : ℝ) * Real.exp (-((q * m : ℕ) : ℝ) * (1 - eulerRho M L h)) * ‖y₀‖ := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)) (NNReal.coe_nonneg Kf)

private noncomputable def eulerDiffCap {ι Ω : Type*} [Fintype ι]
    (M : ℝ) (L Kf : ℝ≥0) (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (g : EuclideanSpace ℝ ι → ℝ) (W : ι → ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → Ω → EuclideanSpace ℝ ι)
    (R T : ℝ) (hT : 0 < T) (q m : ℕ) (ω : Ω) : ℝ :=
  let m' := m + 1
  let h_nn : ℝ≥0 := NNReal.mk (T / (m' : ℝ)) (div_pos hT (Nat.cast_pos.mpr m.succ_pos)).le
  let Aq : ℝ := (1 / T) * ∫ s in ((q : ℝ) * T)..(((q + 1 : ℕ) : ℝ) * T), g (X s.toNNReal ω)
  min (2 * R) (|Aq - eulerWindowAvg b g (h_nn : ℝ) q m' (X 0 ω)
      (shiftedGridInc W 0 h_nn ((q + 1) * m') ω)| +
    (Kf : ℝ) * Real.exp (-((q * m' : ℕ) : ℝ) * (1 - eulerRho M L (h_nn : ℝ))) * ‖X 0 ω‖)

section EulerDiffCapBounds

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {M : ℝ} {L Kf : ℝ≥0} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {g : EuclideanSpace ℝ ι → ℝ} {W : ι → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι}

private lemma eulerDiffCap_mem_Icc {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (q m : ℕ) (ω : Ω) :
    0 ≤ eulerDiffCap M L Kf b g W X R T hT q m ω ∧
      eulerDiffCap M L Kf b g W X R T hT q m ω ≤ 2 * R :=
  ⟨le_min (by positivity) (add_nonneg (abs_nonneg _) (by positivity)), min_le_left _ _⟩

private lemma aestronglyMeasurable_eulerDiffCap (hb : Continuous b) (hg : Continuous g)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hX : Adapted ℱ X)
    (R T : ℝ) (hT : 0 < T) (q m : ℕ) {Aq : Ω → ℝ} (hasmq : AEStronglyMeasurable Aq P)
    (hAq_eq : ∀ ω, Aq ω =
      (1 / T) * ∫ s in ((q : ℝ) * T)..(((q + 1 : ℕ) : ℝ) * T), g (X s.toNNReal ω)) :
    AEStronglyMeasurable (eulerDiffCap M L Kf b g W X R T hT q m) P := by
  let h_nn : ℝ≥0 := NNReal.mk (T / ((m + 1 : ℕ) : ℝ)) (div_pos hT (Nat.cast_pos.mpr m.succ_pos)).le
  have hm_ew := measurable_eulerWindowAvg_eval hb hg hW hX 0 hT q m
  have heq : eulerDiffCap M L Kf b g W X R T hT q m = fun ω ↦
      min (2 * R) (|Aq ω - eulerWindowAvg b g (h_nn : ℝ) q (m + 1) (X 0 ω)
          (shiftedGridInc W 0 h_nn ((q + 1) * (m + 1)) ω)| +
        (Kf : ℝ) * Real.exp (-((q * (m + 1) : ℕ) : ℝ) *
          (1 - eulerRho M L (T / ((m + 1 : ℕ) : ℝ)))) * ‖X 0 ω‖) := by
    ext ω; dsimp only [eulerDiffCap, h_nn]; simp only [NNReal.coe_mk]; rw [hAq_eq ω]
  rw [heq]; exact (continuous_const.min continuous_id).comp_aestronglyMeasurable
    ((continuous_abs.comp_aestronglyMeasurable (hasmq.sub hm_ew.aestronglyMeasurable)).add
      (measurable_const.mul ((hX 0).mono (ℱ.le 0) le_rfl).norm).aestronglyMeasurable)

private lemma holder_bound_step [Nonempty ι]
    (hDiff : IsStationaryAdditiveDiffusion ℱ P b W X) (hb : IsStrongMonotoneDrift M L b)
    (hg : LipschitzWith Kf g) {R : ℝ} (hR : 0 < R) (hg_bdd : ∀ x, |g x| ≤ R)
    {T : ℝ} (hT : 0 < T) (μ : ℝ) {ε : ℝ} (hε : 0 < ε) (q m : ℕ)
    (hm2 : 0 < 2 * M * (T / ((m + 1 : ℕ) : ℝ)) - (L : ℝ) ^ 2 * (T / ((m + 1 : ℕ) : ℝ)) ^ 2) :
    let m' := m + 1
    let h_nn : ℝ≥0 := NNReal.mk (T / (m' : ℝ)) (div_pos hT (Nat.cast_pos.mpr m.succ_pos)).le
    let Aq : Ω → ℝ := fun ω ↦
      (1 / T) * ∫ s in ((q : ℝ) * T)..(((q + 1 : ℕ) : ℝ) * T), g (X s.toNNReal ω)
    let D_m : Ω → ℝ := eulerDiffCap M L Kf b g W X R T hT q m
    let p : ℝ := 1 + ε; let p' : ℝ := (1 + ε) / ε
    let C : ℝ := (Kf : ℝ) * (h_nn : ℝ) / (Real.sqrt T * (1 - eulerRho M L (h_nn : ℝ)))
    ∫ ω, Real.exp (μ * (Aq ω - ∫ ω', g (X 0 ω') ∂P)) ∂P ≤
      Real.exp (p * C ^ 2 * μ ^ 2 / 2) *
        (∫ ω, Real.exp (p' * |μ| * (D_m ω + ∫ ω', D_m ω' ∂P)) ∂P) ^ (1 / p') := by
  have := hDiff.isProbabilityMeasure; intro m' h_nn Aq D_m p p' C
  have hm'_pos : 0 < m' := m.succ_pos
  have hh_nn : 0 < h_nn := div_pos hT (Nat.cast_pos.mpr hm'_pos)
  let N := (q + 1) * m'; let mean : ℝ := ∫ ω', g (X 0 ω') ∂P
  let G0 : Ω → ℝ := fun ω ↦ eulerWindowAvg b g (h_nn : ℝ) q m' 0 (shiftedGridInc W 0 h_nn N ω)
  let V : Ω → ℝ := fun ω ↦ G0 ω - ∫ ω', G0 ω' ∂P
  have hp_pos : 0 < p := by dsimp [p]; positivity
  obtain ⟨_, hasmq, hbdd_ae, hint_A₀, heq_int⟩ :=
    bounded_timeAvg_shift_invariance hb.lipschitzWith hDiff hg hg_bdd hT q
  obtain ⟨hmξ, _, _⟩ := shiftedGridInc_indep_and_law hDiff.filteredBrownian 0 hh_nn N
  have hm_G0 : Measurable G0 := ((lipschitzWith_eulerWindowAvg_zero hb hg hT q hm'_pos hm2
    ).2.continuous.comp (PiLp.continuous_toLp 2 _)).measurable.comp hmξ
  have hG0_bdd : ∀ ω, |G0 ω| ≤ R := fun _ ↦ by
    dsimp only [G0]; rw [eulerWindowAvg_apply]; exact abs_finAvg_le hm'_pos _ fun _ ↦ hg_bdd _
  have hasm_D : AEStronglyMeasurable D_m P :=
    aestronglyMeasurable_eulerDiffCap hb.lipschitzWith.continuous hg.continuous
      hDiff.filteredBrownian hDiff.adapted R T hT q m hasmq fun _ ↦ rfl
  have hdiff_le_D : ∀ᵐ ω ∂P, |Aq ω - G0 ω| ≤ D_m ω := by
    filter_upwards [hbdd_ae] with ω ⟨_, hAq_bd⟩
    dsimp only [D_m, eulerDiffCap]
    refine le_min (by linarith [abs_sub (Aq ω) (G0 ω), hG0_bdd ω]) ?_
    let GX0 := eulerWindowAvg b g (h_nn : ℝ) q m' (X 0 ω) (shiftedGridInc W 0 h_nn N ω)
    exact ((congrArg abs (by ring : Aq ω - G0 ω = (Aq ω - GX0) + (GX0 - G0 ω))).trans_le
      (abs_add_le _ _)).trans (add_le_add le_rfl (abs_eulerWindowAvg_sub_zero_le hb hg hh_nn hm2
        q hm'_pos (X 0 ω) (shiftedGridInc W 0 h_nn N ω)))
  have hint_Aq_int := integrable_of_ae_abs_le hasmq (hbdd_ae.mono fun _ h ↦ h.2)
  have hint_G0_int := integrable_of_ae_abs_le (P := P) hm_G0.aestronglyMeasurable
    (.of_forall hG0_bdd)
  have hint_Dm := integrable_of_ae_abs_le hasm_D (.of_forall fun ω ↦ by
    rw [abs_of_nonneg (eulerDiffCap_mem_Icc hR hT q m ω).1]
    exact (eulerDiffCap_mem_Icc hR hT q m ω).2)
  have hmean_diff : |mean - ∫ ω', G0 ω' ∂P| ≤ ∫ ω', D_m ω' ∂P := by
    rw [show mean = ∫ ω, Aq ω ∂P from ((heq_int id continuous_id).trans hint_A₀).symm,
      ← integral_sub hint_Aq_int hint_G0_int]
    exact (norm_integral_le_integral_norm _).trans (integral_mono_ae
      (hint_Aq_int.sub hint_G0_int).norm hint_Dm
      (hdiff_le_D.mono fun _ hω ↦ by simp only [Pi.sub_apply, Real.norm_eq_abs]; exact hω))
  let F₁ : Ω → ℝ := fun ω ↦ Real.exp (μ * V ω)
  let F₂ : Ω → ℝ := fun ω ↦ Real.exp (|μ| * (D_m ω + ∫ ω', D_m ω' ∂P))
  have hasm_F₁ : AEStronglyMeasurable F₁ P := Real.continuous_exp.comp_aestronglyMeasurable
    ((hm_G0.aestronglyMeasurable.sub aestronglyMeasurable_const).const_mul _)
  have hasm_F₂ : AEStronglyMeasurable F₂ P := Real.continuous_exp.comp_aestronglyMeasurable
    ((hasm_D.add aestronglyMeasurable_const).const_mul _)
  have hF₁_bdd : ∀ ω, ‖F₁ ω‖ ≤ Real.exp (|μ| * (2 * R)) := fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans <| by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left
        (by linarith [abs_sub (G0 ω) (∫ ω', G0 ω' ∂P), hG0_bdd ω,
          abs_integral_le_of_le hint_G0_int hG0_bdd]) (abs_nonneg _))
  have hDm_le : ∀ ω, D_m ω ≤ 2 * R := fun ω ↦ (eulerDiffCap_mem_Icc hR hT q m ω).2
  have hF₂_bdd : ∀ ω, ‖F₂ ω‖ ≤ Real.exp (|μ| * (4 * R)) := fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hD_int_le : ∫ ω', D_m ω' ∂P ≤ 2 * R := (le_abs_self _).trans
      (abs_integral_le_of_le hint_Dm fun ω' ↦ by
        rw [abs_of_nonneg (eulerDiffCap_mem_Icc hR hT q m ω').1]; exact hDm_le ω')
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (by linarith [hDm_le ω, hD_int_le]) (abs_nonneg _))
  have hint_lhs : Integrable (fun ω ↦ Real.exp (μ * (Aq ω - mean))) P :=
    integrable_exp_mul_of_ae_abs_le (c := μ) (B := 2 * R) (hasmq.sub aestronglyMeasurable_const)
      (hbdd_ae.mono fun ω ⟨_, hAq_bd⟩ ↦ by
        linarith [abs_sub (Aq ω) mean, abs_integral_le_of_le
          (hDiff.integrable_lipschitz_eval_zero hg) fun ω' ↦ hg_bdd (X 0 ω')])
  have hint_F₁F₂ : Integrable (fun ω ↦ F₁ ω * F₂ ω) P :=
    (integrable_const (Real.exp (|μ| * (2 * R)) * Real.exp (|μ| * (4 * R)))).mono'
      (hasm_F₁.mul hasm_F₂) (.of_forall fun ω ↦ by
        rw [norm_mul]; exact mul_le_mul (hF₁_bdd ω) (hF₂_bdd ω) (norm_nonneg _) (by positivity))
  have hpt_exp : ∀ᵐ ω ∂P, Real.exp (μ * (Aq ω - mean)) ≤ F₁ ω * F₂ ω := by
    filter_upwards [hdiff_le_D] with ω hω
    dsimp only [F₁, F₂, V]; rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have hmul_abs : μ * ((Aq ω - G0 ω) - (mean - ∫ ω', G0 ω' ∂P)) ≤
        |μ| * (D_m ω + ∫ ω', D_m ω' ∂P) := (le_abs_self _).trans <| by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left
        ((abs_sub _ _).trans (add_le_add hω hmean_diff)) (abs_nonneg μ)
    linarith [show μ * (Aq ω - mean) = μ * (G0 ω - ∫ ω', G0 ω' ∂P) +
      μ * ((Aq ω - G0 ω) - (mean - ∫ ω', G0 ω' ∂P)) by ring]
  have hle_holder : ∫ ω, Real.exp (μ * (Aq ω - mean)) ∂P ≤
      (∫ ω, Real.exp ((p * μ) * V ω) ∂P) ^ (1 / p) *
        (∫ ω, Real.exp (p' * |μ| * (D_m ω + ∫ ω', D_m ω' ∂P)) ∂P) ^ (1 / p') := by
    have h := (integral_mono_ae hint_lhs hint_F₁F₂ hpt_exp).trans <|
      integral_mul_le_Lp_mul_Lq_of_nonneg (holderConjugate_one_add_pos hε)
        (.of_forall fun _ ↦ (Real.exp_pos _).le) (.of_forall fun _ ↦ (Real.exp_pos _).le)
        ((memLp_top_of_bound hasm_F₁ _ (.of_forall hF₁_bdd)).mono_exponent le_top)
        ((memLp_top_of_bound hasm_F₂ _ (.of_forall hF₂_bdd)).mono_exponent le_top)
    rwa [show (fun ω ↦ F₁ ω ^ p) = fun ω ↦ Real.exp ((p * μ) * V ω) from funext fun _ ↦ by
        dsimp only [F₁]; rw [← Real.exp_mul]; congr 1; ring,
      show (fun ω ↦ F₂ ω ^ p') = fun ω ↦ Real.exp (p' * |μ| * (D_m ω + ∫ ω', D_m ω' ∂P)) from
        funext fun _ ↦ by dsimp only [F₂]; rw [← Real.exp_mul]; congr 1; ring] at h
  have hmgf := (mgf_eulerWindowAvg_zero_le hDiff.filteredBrownian hb hg hT q hm'_pos hm2 (p * μ)).2
  have h1_rpow :
      (∫ ω, Real.exp ((p * μ) * V ω) ∂P) ^ (1 / p) ≤ Real.exp (p * C ^ 2 * μ ^ 2 / 2) :=
    (Real.rpow_le_rpow (integral_nonneg fun _ ↦ (Real.exp_pos _).le) hmgf (by positivity)).trans_eq
      (by dsimp only [C, h_nn]; rw [← Real.exp_mul]; congr 1
          have : p ≠ 0 := hp_pos.ne'; field_simp)
  exact hle_holder.trans (mul_le_mul_of_nonneg_right h1_rpow
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le) _))

private lemma integral_exp_bounded_lipschitz_le [Nonempty ι]
    (hDiff : IsStationaryAdditiveDiffusion ℱ P b W X) (hb : IsStrongMonotoneDrift M L b)
    (hg : LipschitzWith Kf g) {R : ℝ} (hR : 0 < R) (hg_bdd : ∀ x, |g x| ≤ R)
    {T : ℝ} (hT : 0 < T) (μ : ℝ) :
    let A₀ : Ω → ℝ := fun ω ↦ (1 / T) * ∫ s in (0 : ℝ)..T, g (X s.toNNReal ω)
    let mean : ℝ := ∫ ω', g (X 0 ω') ∂P
    ∫ ω, Real.exp (μ * (A₀ ω - mean)) ∂P ≤
      Real.exp ((Kf : ℝ) ^ 2 * μ ^ 2 / (2 * M ^ 2 * T)) := by
  have := hDiff.isProbabilityMeasure; intro A₀ mean
  have hM : 0 < M := hb.pos; have hML : M ≤ (L : ℝ) := hb.le_lipschitz
  suffices h_forall_eps : ∀ ε : ℝ, 0 < ε → ∫ ω, Real.exp (μ * (A₀ ω - mean)) ∂P ≤
      Real.exp ((1 + ε) * (Kf : ℝ) ^ 2 * μ ^ 2 / (2 * M ^ 2 * T)) by
    have h1 : Tendsto (fun n : ℕ ↦ 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rw [add_zero] at h1
    have h2 := (h1.mul_const ((Kf : ℝ) ^ 2 * μ ^ 2)).div_const (2 * M ^ 2 * T); rw [one_mul] at h2
    have hexp_lim : Tendsto (fun n : ℕ ↦
        Real.exp ((1 + 1 / ((n : ℝ) + 1)) * (Kf : ℝ) ^ 2 * μ ^ 2 / (2 * M ^ 2 * T)))
        atTop (𝓝 (Real.exp ((Kf : ℝ) ^ 2 * μ ^ 2 / (2 * M ^ 2 * T)))) :=
      ((Real.continuous_exp.tendsto _).comp h2).congr fun _ ↦ by
        dsimp only [Function.comp_def]; congr 1; ring
    exact ge_of_tendsto hexp_lim (.of_forall fun n ↦ h_forall_eps _ (by positivity))
  intro ε hε; let p : ℝ := 1 + ε; let p' : ℝ := (1 + ε) / ε
  let B (q : ℕ) (ω : Ω) : ℝ := min (2 * R) ((Kf : ℝ) * Real.exp (-M * (q : ℝ) * T) * ‖X 0 ω‖)
  have hm_B : ∀ q, Measurable (B q) := fun _ ↦
    measurable_const.min (measurable_const.mul (hDiff.measurable_eval 0).norm)
  have hB_bdd : ∀ q ω, 0 ≤ B q ω ∧ B q ω ≤ 2 * R := fun _ _ ↦
    ⟨le_min (by positivity) (by positivity), min_le_left _ _⟩
  suffices h_forall_q : ∀ q : ℕ, ∫ ω, Real.exp (μ * (A₀ ω - mean)) ∂P ≤
      Real.exp (p * (Kf : ℝ) ^ 2 * μ ^ 2 / (2 * M ^ 2 * T)) *
        (∫ ω, Real.exp (p' * |μ| * (B q ω + ∫ ω', B q ω' ∂P)) ∂P) ^ (1 / p') by
    have hB_lim : ∀ ω, Tendsto (fun q : ℕ ↦ B q ω) atTop (𝓝 0) := fun ω ↦ by
      have hexp0 : Tendsto (fun q : ℕ ↦ Real.exp (-(M * T) * (q : ℝ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
          (neg_lt_zero.mpr (mul_pos hM hT)) tendsto_natCast_atTop_atTop)
      have h1 := hexp0.const_mul ((Kf : ℝ) * ‖X 0 ω‖); rw [mul_zero] at h1
      have hprod : Tendsto (fun q : ℕ ↦ (Kf : ℝ) * Real.exp (-M * (q : ℝ) * T) * ‖X 0 ω‖)
          atTop (𝓝 0) := h1.congr fun q ↦ by
        rw [show -(M * T) * (q : ℝ) = -M * (q : ℝ) * T by ring]; ring
      have hmin := (tendsto_const_nhds (x := 2 * R)).min hprod
      rwa [min_eq_right (by positivity : (0 : ℝ) ≤ 2 * R)] at hmin
    have hfactor_lim := tendsto_rpow_integral_exp_add_integral (P := P) (p' := p')
      (c := p' * |μ|) (Bmax := 2 * R) (by dsimp [p']; positivity)
      (fun q ↦ (hm_B q).aestronglyMeasurable) aestronglyMeasurable_const hB_bdd
      (fun _ ↦ ⟨le_rfl, by positivity⟩) (.of_forall hB_lim)
    simpa using ge_of_tendsto
      (hfactor_lim.const_mul (Real.exp (p * (Kf : ℝ) ^ 2 * μ ^ 2 / (2 * M ^ 2 * T))))
      (.of_forall h_forall_q)
  intro q
  let Aq : Ω → ℝ := fun ω ↦
    (1 / T) * ∫ s in ((q : ℝ) * T)..(((q + 1 : ℕ) : ℝ) * T), g (X s.toNNReal ω)
  obtain ⟨_, hasmq, _, _, heq_int⟩ :=
    bounded_timeAvg_shift_invariance hb.lipschitzWith hDiff hg hg_bdd hT q
  rw [← heq_int (fun x ↦ Real.exp (μ * (x - mean))) (by fun_prop)]
  obtain ⟨hev_h2, hquot_lim, hexp_lim⟩ := tendsto_rho_helpers hM hML hT q
  let D (m : ℕ) : Ω → ℝ := eulerDiffCap M L Kf b g W X R T hT q m
  have hasm_D : ∀ m, AEStronglyMeasurable (D m) P := fun m ↦
    aestronglyMeasurable_eulerDiffCap hb.lipschitzWith.continuous hg.continuous
      hDiff.filteredBrownian hDiff.adapted R T hT q m hasmq fun _ ↦ rfl
  have hD_lim : ∀ᵐ ω ∂P, Tendsto (fun m ↦ D m ω) atTop (𝓝 (B q ω)) := by
    filter_upwards [hDiff.ae_sde] with ω ⟨hxc, hxeq⟩
    have ht1 := tendsto_eulerWindowAvg_shifted hb.lipschitzWith hg hxc hxeq 0 hT q
    simp only [NNReal.coe_zero, zero_add] at ht1
    have hAq_lim : Tendsto (fun m : ℕ ↦
        let m' := m + 1
        let h_nn : ℝ≥0 := NNReal.mk (T / (m' : ℝ)) (div_pos hT (Nat.cast_pos.mpr m.succ_pos)).le
        eulerWindowAvg b g (h_nn : ℝ) q m' (X 0 ω)
          (shiftedGridInc W 0 h_nn ((q + 1) * m') ω)) atTop (𝓝 (Aq ω)) :=
      ht1.congr fun _ ↦ by dsimp only; rw [shiftedGridInc_unit]
    have hsub0 := (tendsto_const_nhds (x := Aq ω)).sub hAq_lim; rw [sub_self] at hsub0
    have habs0 := (continuous_abs.tendsto 0).comp hsub0; rw [abs_zero] at habs0
    have hcomb := (tendsto_const_nhds (x := 2 * R)).min
      (habs0.add ((hexp_lim.const_mul (Kf : ℝ)).mul_const ‖X 0 ω‖))
    rw [zero_add] at hcomb
    exact hcomb.congr fun _ ↦ by dsimp only [D, eulerDiffCap, Aq, Function.comp_def]; rfl
  have hfactorD_lim := tendsto_rpow_integral_exp_add_integral (P := P) (p' := p')
    (c := p' * |μ|) (Bmax := 2 * R) (by dsimp [p']; positivity)
    hasm_D (hm_B q).aestronglyMeasurable (fun m ω ↦ eulerDiffCap_mem_Icc hR hT q m ω)
    (hB_bdd q) hD_lim
  have hC_lim : Tendsto (fun m : ℕ ↦
      let h := T / ((m + 1 : ℕ) : ℝ)
      (Kf : ℝ) * h / (Real.sqrt T * (1 - eulerRho M L h)))
      atTop (𝓝 ((Kf : ℝ) / Real.sqrt T * (1 / M))) :=
    (hquot_lim.const_mul ((Kf : ℝ) / Real.sqrt T)).congr fun _ ↦ by
      dsimp only [Function.comp_def]; rw [div_mul_div_comm, mul_comm (Real.sqrt T)]
  have hsq := ((hC_lim.pow 2).const_mul p).mul_const (μ ^ 2) |>.div_const 2
  rw [show p * ((Kf : ℝ) / Real.sqrt T * (1 / M)) ^ 2 * μ ^ 2 / 2 =
      p * (Kf : ℝ) ^ 2 * μ ^ 2 / (2 * M ^ 2 * T) by
    have hT_ne : T ≠ 0 := hT.ne'; have hM_ne : M ≠ 0 := hM.ne'
    rw [mul_pow, div_pow, Real.sq_sqrt hT.le]; field_simp] at hsq
  exact ge_of_tendsto (((Real.continuous_exp.tendsto _).comp hsq).mul hfactorD_lim)
    (hev_h2.mono fun m hm2 ↦ holder_bound_step hDiff hb hg hR hg_bdd hT μ hε q m hm2)

end EulerDiffCapBounds

end BoundedAndGeneralConcentration

/-! ### 2. Dimension-Free Sub-Gaussian Concentration and 2D Ornstein–Uhlenbeck Witness -/

section MainConcentrationAndWitness

private lemma coe_dissipativeVarProxy {M T : ℝ} (hM : 0 < M) (hT : 0 < T) (Kf : ℝ≥0) :
    (((Kf / NNReal.mk M hM.le) ^ 2 / NNReal.mk T hT.le : ℝ≥0) : ℝ) =
      (Kf : ℝ) ^ 2 / (M ^ 2 * T) := by
  simp only [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_mk]
  have hM_ne : M ≠ 0 := hM.ne'; have hT_ne : T ≠ 0 := hT.ne'; field_simp

private lemma dissipativeTailExponent_eq {M T : ℝ} (hM : 0 < M) (hT : 0 < T) (Kf : ℝ≥0) (ε : ℝ) :
    -ε ^ 2 / (2 * (((Kf / NNReal.mk M hM.le) ^ 2 / NNReal.mk T hT.le : ℝ≥0) : ℝ)) =
      -M ^ 2 * T * ε ^ 2 / (2 * (Kf : ℝ) ^ 2) := by
  rw [coe_dissipativeVarProxy hM hT Kf]
  by_cases hKf : (Kf : ℝ) = 0
  · simp [hKf]
  · have hM_ne : M ≠ 0 := hM.ne'; have hT_ne : T ≠ 0 := hT.ne'; field_simp

section TimeAvgTheorems

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {M : ℝ} {L Kf : ℝ≥0} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {W : ι → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι}

private lemma integrable_and_integral_exp_timeAvg_le
    (hDiff : IsStationaryAdditiveDiffusion ℱ P b W X) (hb : IsStrongMonotoneDrift M L b)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith Kf f) {T : ℝ} (hT : 0 < T) (μ : ℝ) :
    Integrable (fun ω ↦ Real.exp ((μ / T) *
      ∫ t in (0 : ℝ)..T, (f (X t.toNNReal ω) - ∫ ω', f (X 0 ω') ∂P))) P ∧
      ∫ ω, Real.exp ((μ / T) *
        ∫ t in (0 : ℝ)..T, (f (X t.toNNReal ω) - ∫ ω', f (X 0 ω') ∂P)) ∂P ≤
        Real.exp ((Kf : ℝ) ^ 2 * μ ^ 2 / (2 * M ^ 2 * T)) := by
  have := hDiff.isProbabilityMeasure; have hM : 0 < M := hb.pos
  let mean : ℝ := ∫ ω', f (X 0 ω') ∂P
  let Z : Ω → ℝ := fun ω ↦ (1 / T) * ∫ t in (0 : ℝ)..T, (f (X t.toNNReal ω) - mean)
  rw [show (fun ω ↦ Real.exp ((μ / T) * ∫ t in (0 : ℝ)..T, (f (X t.toNNReal ω) - mean))) =
    fun ω ↦ Real.exp (μ * Z ω) from funext fun _ ↦ by dsimp [Z]; congr 1; ring]
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · have hsub : ∀ x y : EuclideanSpace ℝ ι, x = y := fun _ _ ↦ by ext i; exact hEmpty.elim i
    have hmean0 : mean = f 0 := by dsimp [mean]; simp_rw [hsub (X 0 _) 0]; simp
    have hZ0 : ∀ ω, Z ω = 0 := fun _ ↦ by dsimp [Z]; simp_rw [hsub (X _ _) 0, hmean0]; simp
    simp_rw [hZ0, mul_zero, Real.exp_zero]
    exact ⟨integrable_const 1, by
      rw [integral_const, probReal_univ, one_smul]; exact Real.one_le_exp (by positivity)⟩
  · let _ := hNonempty; let R : ℕ → ℝ := fun n ↦ (n + 1 : ℕ)
    let g (n : ℕ) (x : EuclideanSpace ℝ ι) : ℝ := max (-R n) (min (R n) (f x))
    have hg_lip : ∀ n, LipschitzWith Kf (g n) := fun n ↦
      (clampReal_lipschitz_and_bdd hf (by positivity : 0 ≤ R n)).1
    have hg_bdd : ∀ n x, |g n x| ≤ R n := fun n ↦
      (clampReal_lipschitz_and_bdd hf (by positivity : 0 ≤ R n)).2
    have hg_le_f : ∀ n x, |g n x| ≤ |f x| := fun n x ↦ by
      have hRn : 0 ≤ R n := by positivity
      dsimp [g]; rw [abs_le]
      refine ⟨?_, max_le (by linarith [abs_nonneg (f x)])
        ((min_le_right _ _).trans (le_abs_self _))⟩
      by_cases hle : -|f x| ≤ -R n
      · exact le_max_of_le_left hle
      · exact le_max_of_le_right (le_min (by linarith [abs_nonneg (f x)]) (neg_abs_le (f x)))
    have hg_pt_lim : ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x)) := fun x ↦ by
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt |f x|
      refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun n hn ↦ ?_
      rcases abs_le.mp (hN₀.trans_le (by dsimp [R]; exact_mod_cast Nat.le_succ_of_le hn :
        (N₀ : ℝ) ≤ R n)).le with ⟨hl, hu⟩
      dsimp [g]; rw [min_eq_right hu, max_eq_right hl]
    let mean_n (n : ℕ) : ℝ := ∫ ω', g n (X 0 ω') ∂P
    have hmean_lim : Tendsto mean_n atTop (𝓝 mean) :=
      tendsto_integral_of_dominated_convergence (fun ω ↦ |f (X 0 ω)|)
        (fun n ↦ (hDiff.integrable_lipschitz_eval_zero (hg_lip n)).aestronglyMeasurable)
        (hDiff.integrable_lipschitz_eval_zero hf).norm
        (fun n ↦ .of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hg_le_f n _)
        (.of_forall fun _ ↦ hg_pt_lim _)
    let U (n : ℕ) (ω : Ω) : ℝ := (1 / T) * ∫ s in (0 : ℝ)..T, (g n (X s.toNNReal ω) - mean_n n)
    have hU_eq : ∀ n, ∀ᵐ ω ∂P,
        U n ω = ((1 / T) * ∫ s in (0 : ℝ)..T, g n (X s.toNNReal ω)) - mean_n n := fun n ↦ by
      filter_upwards [hDiff.ae_sde] with ω ⟨hxc, _⟩
      have hint_gn : IntervalIntegrable (fun s : ℝ ↦ g n (X s.toNNReal ω)) volume 0 T :=
        ((hg_lip n).continuous.comp (hxc.comp continuous_real_toNNReal)).intervalIntegrable 0 T
      dsimp only [U]; rw [intervalIntegral.integral_sub (f := fun s : ℝ ↦ g n (X s.toNNReal ω))
        (g := fun _ : ℝ ↦ mean_n n) hint_gn intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      have hT_ne : T ≠ 0 := hT.ne'; field_simp
    have hU_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ U n ω) atTop (𝓝 (Z ω)) := by
      filter_upwards [hDiff.ae_sde, ae_all_iff.mpr hU_eq] with ω ⟨hxc, _⟩ hUω
      obtain ⟨Bω, hBω⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hf.continuous.comp (hxc.comp continuous_real_toNNReal)).continuousOn
      obtain ⟨Nω, hNω⟩ := exists_nat_gt Bω
      have hev_int : ∀ n ≥ Nω, (1 / T) * ∫ s in (0 : ℝ)..T, g n (X s.toNNReal ω) =
          (1 / T) * ∫ s in (0 : ℝ)..T, f (X s.toNNReal ω) := fun n hn ↦ by
        congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le hT.le] at hs
        have hlt : |f (X s.toNNReal ω)| ≤ R n := by
          have hb : |f (X s.toNNReal ω)| ≤ Bω := by simpa [Real.norm_eq_abs] using hBω s hs
          exact hb.trans (hNω.trans_le (by dsimp [R]; exact_mod_cast Nat.le_succ_of_le hn :
            (Nω : ℝ) ≤ R n)).le
        rcases abs_le.mp hlt with ⟨hl, hu⟩; dsimp [g]; rw [min_eq_right hu, max_eq_right hl]
      have hint_f : IntervalIntegrable (fun s : ℝ ↦ f (X s.toNNReal ω)) volume 0 T :=
        (hf.continuous.comp (hxc.comp continuous_real_toNNReal)).intervalIntegrable 0 T
      have hZ_eq : ((1 / T) * ∫ s in (0 : ℝ)..T, f (X s.toNNReal ω)) - mean = Z ω := by
        dsimp only [Z]; rw [intervalIntegral.integral_sub (f := fun s : ℝ ↦ f (X s.toNNReal ω))
          (g := fun _ : ℝ ↦ mean) hint_f intervalIntegrable_const,
          intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        have hT_ne : T ≠ 0 := hT.ne'; field_simp
      rw [← hZ_eq]
      exact ((tendsto_atTop_of_eventually_const hev_int).sub hmean_lim).congr fun n ↦ (hUω n).symm
    have hasm_U : ∀ n, AEStronglyMeasurable (U n) P := fun n ↦
      (((bounded_timeAvg_shift_invariance hb.lipschitzWith hDiff (hg_lip n) (hg_bdd n) hT 0).1).sub
        aestronglyMeasurable_const).congr ((hU_eq n).mono fun _ h ↦ h.symm)
    let F (n : ℕ) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (μ * U n ω))
    let F_lim (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (μ * Z ω))
    let C_bound : ℝ := Real.exp ((Kf : ℝ) ^ 2 * μ ^ 2 / (2 * M ^ 2 * T))
    have hFn_le : ∀ n, ∫⁻ ω, F n ω ∂P ≤ ENNReal.ofReal C_bound := fun n ↦ by
      have hint_n : Integrable (fun ω ↦ Real.exp (μ * U n ω)) P :=
        integrable_exp_mul_of_ae_abs_le (c := μ) (B := 2 * R n) (hasm_U n)
          (((bounded_timeAvg_shift_invariance hb.lipschitzWith hDiff (hg_lip n) (hg_bdd n)
            hT 0).2.2.1.and (hU_eq n)).mono fun ω ⟨⟨hA₀_bd, _⟩, hUω⟩ ↦ by
            have hmn_bd := abs_integral_le_of_le
              (hDiff.integrable_lipschitz_eval_zero (hg_lip n)) fun ω' ↦ hg_bdd n (X 0 ω')
            rw [hUω]
            linarith [abs_sub ((1 / T) * ∫ s in (0 : ℝ)..T, g n (X s.toNNReal ω)) (mean_n n)])
      rw [← ofReal_integral_eq_lintegral_ofReal hint_n (.of_forall fun _ ↦ (Real.exp_pos _).le),
        integral_congr_ae ((hU_eq n).mono fun _ hω ↦ congrArg (fun z ↦ Real.exp (μ * z)) hω)]
      exact ENNReal.ofReal_le_ofReal
        (integral_exp_bounded_lipschitz_le hDiff hb (hg_lip n) (by positivity) (hg_bdd n) hT μ)
    have hlint_le : ∫⁻ ω, F_lim ω ∂P ≤ ENNReal.ofReal C_bound := by
      have hF_lim_ae : F_lim =ᵐ[P] fun ω ↦ Filter.liminf (fun n ↦ F n ω) atTop :=
        hU_lim.mono fun _ hω ↦
          (((ENNReal.continuous_ofReal.comp Real.continuous_exp).tendsto _).comp
            (hω.const_mul μ)).liminf_eq.symm
      calc ∫⁻ ω, F_lim ω ∂P = ∫⁻ ω, Filter.liminf (fun n ↦ F n ω) atTop ∂P :=
            lintegral_congr_ae hF_lim_ae
        _ ≤ Filter.liminf (fun n ↦ ∫⁻ ω, F n ω ∂P) atTop := lintegral_liminf_le' fun n ↦
            ENNReal.measurable_ofReal.comp_aemeasurable
              (Real.continuous_exp.comp_aestronglyMeasurable ((hasm_U n).const_mul μ)).aemeasurable
        _ ≤ ENNReal.ofReal C_bound :=
            liminf_le_of_frequently_le' (Eventually.of_forall hFn_le).frequently
    have hint_Z : Integrable (fun ω ↦ Real.exp (μ * Z ω)) P :=
      ⟨Real.continuous_exp.comp_aestronglyMeasurable
        ((aestronglyMeasurable_of_tendsto_ae atTop hasm_U hU_lim).const_mul μ), by
        rw [hasFiniteIntegral_iff_eNorm]
        rw [show (fun ω ↦ ‖Real.exp (μ * Z ω)‖ₑ) = F_lim from
          funext fun _ ↦ Real.eNorm_eq_ofReal (Real.exp_pos _).le]
        exact hlint_le.trans_lt ENNReal.ofReal_lt_top⟩
    exact ⟨hint_Z, (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp
      ((ofReal_integral_eq_lintegral_ofReal hint_Z
        (.of_forall fun _ ↦ (Real.exp_pos _).le)).trans_le hlint_le)⟩

/-- Exponential moment integrability for centered time averages of a dissipative diffusion. -/
theorem integrable_exp_timeAvg_dissipativeDiffusion
    (hDiff : IsStationaryAdditiveDiffusion ℱ P b W X) (hb : IsStrongMonotoneDrift M L b)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith Kf f) {T : ℝ} (hT : 0 < T) (μ : ℝ) :
    Integrable (fun ω ↦ Real.exp ((μ / T) *
      ∫ t in (0 : ℝ)..T, (f (X t.toNNReal ω) - ∫ ω', f (X 0 ω') ∂P))) P :=
  (integrable_and_integral_exp_timeAvg_le hDiff hb hf hT μ).1

/-- **Dimension-free sub-Gaussian exponential moment bound**: for a stationary additive-noise
diffusion with $M$-strongly monotone $L$-Lipschitz drift and any $K_f$-Lipschitz observable $f$,
$\mathbb{E}[\exp(\frac{\mu}{T}\int_0^T (f(X_t) - \mathbb{E}[f(X_0)])\,\mathrm{d}t)] \le
\exp(K_f^2 \mu^2 / (2 M^2 T))$, independent of $|\iota|$ and $L$. -/
theorem integral_exp_timeAvg_dissipativeDiffusion_le
    (hDiff : IsStationaryAdditiveDiffusion ℱ P b W X) (hb : IsStrongMonotoneDrift M L b)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith Kf f) {T : ℝ} (hT : 0 < T) (μ : ℝ) :
    ∫ ω, Real.exp ((μ / T) *
      ∫ t in (0 : ℝ)..T, (f (X t.toNNReal ω) - ∫ ω', f (X 0 ω') ∂P)) ∂P ≤
      Real.exp ((Kf : ℝ) ^ 2 * μ ^ 2 / (2 * M ^ 2 * T)) :=
  (integrable_and_integral_exp_timeAvg_le hDiff hb hf hT μ).2

/-- `HasSubgaussianMGF` bound for dissipative diffusion time averages with proxy $(K_f/M)^2/T$. -/
theorem hasSubgaussianMGF_timeAvg_dissipativeDiffusion
    (hDiff : IsStationaryAdditiveDiffusion ℱ P b W X) (hb : IsStrongMonotoneDrift M L b)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith Kf f) {T : ℝ} (hT : 0 < T) :
    HasSubgaussianMGF
      (fun ω ↦ (1 / T) * ∫ t in (0 : ℝ)..T, (f (X t.toNNReal ω) - ∫ ω', f (X 0 ω') ∂P))
      ((Kf / NNReal.mk M hb.pos.le) ^ 2 / NNReal.mk T hT.le) P := by
  have := hDiff.isProbabilityMeasure
  have hrew : ∀ μ : ℝ, (fun ω ↦ Real.exp (μ * ((1 / T) *
        ∫ t in (0 : ℝ)..T, (f (X t.toNNReal ω) - ∫ ω', f (X 0 ω') ∂P)))) =
      fun ω ↦ Real.exp ((μ / T) *
        ∫ t in (0 : ℝ)..T, (f (X t.toNNReal ω) - ∫ ω', f (X 0 ω') ∂P)) :=
    fun _ ↦ funext fun _ ↦ by congr 1; ring
  refine ⟨fun μ ↦ hrew μ ▸ integrable_exp_timeAvg_dissipativeDiffusion hDiff hb hf hT μ, fun μ ↦ ?_⟩
  rw [mgf, hrew μ, coe_dissipativeVarProxy hb.pos hT Kf,
    show (Kf : ℝ) ^ 2 / (M ^ 2 * T) * μ ^ 2 / 2 = (Kf : ℝ) ^ 2 * μ ^ 2 / (2 * M ^ 2 * T) by ring]
  exact integral_exp_timeAvg_dissipativeDiffusion_le hDiff hb hf hT μ

/-- Dimension-free one-sided Chernoff tail bound for dissipative diffusion time averages. -/
theorem measureReal_timeAvg_dissipativeDiffusion_ge_le
    (hDiff : IsStationaryAdditiveDiffusion ℱ P b W X) (hb : IsStrongMonotoneDrift M L b)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith Kf f) {T : ℝ} (hT : 0 < T)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ (1 / T) *
        ∫ t in (0 : ℝ)..T, (f (X t.toNNReal ω) - ∫ ω', f (X 0 ω') ∂P)} ≤
      Real.exp (-M ^ 2 * T * ε ^ 2 / (2 * (Kf : ℝ) ^ 2)) := by
  have hle := (hasSubgaussianMGF_timeAvg_dissipativeDiffusion hDiff hb hf hT).measure_ge_le hε
  rwa [dissipativeTailExponent_eq hb.pos hT Kf ε] at hle

/-- Dimension-free two-sided Chernoff tail bound for dissipative diffusion time averages. -/
theorem measureReal_abs_timeAvg_dissipativeDiffusion_ge_le
    (hDiff : IsStationaryAdditiveDiffusion ℱ P b W X) (hb : IsStrongMonotoneDrift M L b)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith Kf f) {T : ℝ} (hT : 0 < T)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |(1 / T) *
        ∫ t in (0 : ℝ)..T, (f (X t.toNNReal ω) - ∫ ω', f (X 0 ω') ∂P)|} ≤
      2 * Real.exp (-M ^ 2 * T * ε ^ 2 / (2 * (Kf : ℝ) ^ 2)) := by
  have := hDiff.isProbabilityMeasure
  let Z : Ω → ℝ := fun ω ↦ (1 / T) * ∫ t in (0 : ℝ)..T, (f (X t.toNNReal ω) - ∫ ω', f (X 0 ω') ∂P)
  have hsub := hasSubgaussianMGF_timeAvg_dissipativeDiffusion hDiff hb hf hT
  have hpos := hsub.measure_ge_le hε; have hneg := hsub.neg.measure_ge_le hε
  rw [dissipativeTailExponent_eq hb.pos hT Kf ε] at hpos hneg
  have hset : {ω | ε ≤ |Z ω|} ⊆ {ω | ε ≤ Z ω} ∪ {ω | ε ≤ (-Z) ω} := fun ω hω ↦ by
    rw [mem_ofPred_eq, le_abs'] at hω
    exact hω.elim (fun _ ↦ Or.inr (by simp only [mem_ofPred_eq, Pi.neg_apply]; linarith)) Or.inl
  exact ((measureReal_mono hset).trans (measureReal_union_le _ _)).trans
    ((add_le_add hpos hneg).trans_eq (by ring))

end TimeAvgTheorems

/-- Two independent planar driving Brownian motions on `stationaryOU2DSpace`. -/
noncomputable def stationaryOU2DBrownian (i : Fin 2) (t : ℝ≥0) (ω : stationaryOU2DSpace) : ℝ :=
  piGluedWienerProcess (Fin 2) i t (MeasurableEquiv.finTwoArrow.symm ω.2)

/-- Definitional unfolding of `stationaryOU2DBrownian`. -/
theorem stationaryOU2DBrownian_def : stationaryOU2DBrownian = fun i t ω ↦
    piGluedWienerProcess (Fin 2) i t (MeasurableEquiv.finTwoArrow.symm ω.2) := rfl

/-- First coordinate evaluation of `stationaryOU2DBrownian`. -/
@[simp, grind =]
theorem stationaryOU2DBrownian_apply_zero (t : ℝ≥0) (ω : stationaryOU2DSpace) :
    stationaryOU2DBrownian 0 t ω = gluedWienerProcess t ω.2.1 := rfl

/-- Second coordinate evaluation of `stationaryOU2DBrownian`. -/
@[simp, grind =]
theorem stationaryOU2DBrownian_apply_one (t : ℝ≥0) (ω : stationaryOU2DSpace) :
    stationaryOU2DBrownian 1 t ω = gluedWienerProcess t ω.2.2 := rfl

/-- Euclidean $\ell^2(\mathrm{Fin}\,2)$ embedding of the unit 2D stationary OU process. -/
noncomputable def stationaryOU2DEuclidean (t : ℝ≥0) (ω : stationaryOU2DSpace) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ((finTwoArrowEquiv ℝ).symm (stationaryIndependentOU2D 1 1 1 1 ω t))

/-- Definitional unfolding of `stationaryOU2DEuclidean`. -/
theorem stationaryOU2DEuclidean_def : stationaryOU2DEuclidean = fun t ω ↦
    WithLp.toLp 2 ((finTwoArrowEquiv ℝ).symm (stationaryIndependentOU2D 1 1 1 1 ω t)) := rfl

/-- First coordinate evaluation of `stationaryOU2DEuclidean`. -/
@[simp, grind =]
theorem stationaryOU2DEuclidean_apply_zero (t : ℝ≥0) (ω : stationaryOU2DSpace) :
    stationaryOU2DEuclidean t ω 0 = (stationaryIndependentOU2D 1 1 1 1 ω t).1 := rfl

/-- Second coordinate evaluation of `stationaryOU2DEuclidean`. -/
@[simp, grind =]
theorem stationaryOU2DEuclidean_apply_one (t : ℝ≥0) (ω : stationaryOU2DSpace) :
    stationaryOU2DEuclidean t ω 1 = (stationaryIndependentOU2D 1 1 1 1 ω t).2 := rfl

/-- Initial-state-augmented natural Brownian filtration on `stationaryOU2DSpace`. -/
noncomputable def stationaryOU2DFiltration :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace stationaryOU2DSpace) :=
  Filtration.const ℝ≥0
      (MeasurableSpace.comap (Prod.fst : stationaryOU2DSpace → ℝ × ℝ) inferInstance)
      measurable_fst.comap_le ⊔
    Filtration.natural (fun u (ω : stationaryOU2DSpace) i ↦ stationaryOU2DBrownian i u ω)
      fun u ↦ (Measurable.of_eval fun i ↦ by
        fin_cases i
        · exact (measurable_gluedWienerProcess u).comp (measurable_fst.comp measurable_snd)
        · exact (measurable_gluedWienerProcess u).comp
            (measurable_snd.comp measurable_snd)).stronglyMeasurable

/-- Definitional unfolding of `stationaryOU2DFiltration`. -/
theorem stationaryOU2DFiltration_def : stationaryOU2DFiltration =
    Filtration.const ℝ≥0
        (MeasurableSpace.comap (Prod.fst : stationaryOU2DSpace → ℝ × ℝ) inferInstance)
        measurable_fst.comap_le ⊔
      Filtration.natural (fun u (ω : stationaryOU2DSpace) i ↦ stationaryOU2DBrownian i u ω)
        (fun u ↦ (Measurable.of_eval fun i ↦ by
          fin_cases i
          · exact (measurable_gluedWienerProcess u).comp (measurable_fst.comp measurable_snd)
          · exact (measurable_gluedWienerProcess u).comp
              (measurable_snd.comp measurable_snd)).stronglyMeasurable) := rfl

private lemma ouDuhamelMap_stopped_eq (x₀ : ℝ) (w : ℕ → C(unitInterval, ℝ)) (t : ℝ≥0) :
    ouDuhamelMap 1 (x₀, ⟨fun u ↦ gluedWienerProcess (min u t) w,
      (continuous_gluedWienerProcess w).comp (continuous_id.min continuous_const)⟩) t =
    ouDuhamelMap 1 (x₀, scaledWienerPath 1 w) t := by
  simp only [ouDuhamelMap_apply, ContinuousMap.coe_mk, min_self,
    scaledWienerPath_apply, Real.sqrt_one, one_mul]
  congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le t.coe_nonneg] at hs
  rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hs.2)]

private lemma isFilteredIndepPreBrownian_stationaryOU2D :
    IsFilteredIndepPreBrownian stationaryOU2DFiltration stationaryOU2DBrownian
      (stationaryOU2DMeasure 1 1 1 1) := by
  let P : Measure stationaryOU2DSpace := stationaryOU2DMeasure 1 1 1 1
  have hP : IsProbabilityMeasure P := instIsProbabilityMeasure_stationaryOU2DMeasure 1 1 1 1
  let φ : stationaryOU2DSpace → (Fin 2 → ℕ → C(unitInterval, ℝ)) :=
    fun ω ↦ MeasurableEquiv.finTwoArrow.symm ω.2
  have hmp_φ : MeasurePreserving φ P (piGluedWienerMeasure (Fin 2)) :=
    (measurePreserving_finTwoArrow stdWienerInfinitePi).symm.comp measurePreserving_snd
  have hW0 := isIndepPreBrownian_piGluedWienerProcess (Fin 2)
  have hW_indep : IsIndepPreBrownian stationaryOU2DBrownian P := by
    refine ⟨hP, fun i ↦ ⟨fun I ↦ (hW0.coord i |>.hasLaw I).comp hmp_φ.hasLaw⟩, ?_⟩
    rw [iIndepFun_iff]; intro s f' hf'
    have hs' : ∀ i : Fin 2, ∃ A : Set (ℝ≥0 → ℝ), MeasurableSet A ∧
        (fun ω t ↦ stationaryOU2DBrownian i t ω) ⁻¹' A = if i ∈ s then f' i else Set.univ :=
      fun i ↦ if hi : i ∈ s then by
        obtain ⟨A, hAm, hAs⟩ := hf' i hi; exact ⟨A, hAm, by simp [hi, hAs]⟩
      else ⟨Set.univ, MeasurableSet.univ, by simp [hi]⟩
    choose A hAm hAs using hs'
    have hm_i : ∀ i, MeasurableSet ((fun f t ↦ piGluedWienerProcess (Fin 2) i t f) ⁻¹' A i) :=
      fun i ↦ (Measurable.of_eval fun t ↦
        (measurable_gluedWienerProcess t).comp (measurable_pi_apply i)) (hAm i)
    have hpre : ∀ i ∈ s,
        f' i = φ ⁻¹' ((fun f t ↦ piGluedWienerProcess (Fin 2) i t f) ⁻¹' A i) := fun i hi ↦ by
      ext ω; have h := Set.ext_iff.mp (hAs i) ω
      simp only [hi, ite_true, Set.mem_preimage] at h; exact h.symm
    have hinter : (⋂ i ∈ s, f' i) = φ ⁻¹' (⋂ i ∈ s,
        (fun f t ↦ piGluedWienerProcess (Fin 2) i t f) ⁻¹' A i) := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage]
      exact ⟨fun h i hi ↦ (Set.ext_iff.mp (hpre i hi) ω).mp (h i hi),
        fun h i hi ↦ (Set.ext_iff.mp (hpre i hi) ω).mpr (h i hi)⟩
    have hmeas_inter : MeasurableSet (⋂ i ∈ s,
        (fun f t ↦ piGluedWienerProcess (Fin 2) i t f) ⁻¹' A i) :=
      MeasurableSet.biInter s.countable_toSet fun i _ ↦ hm_i i
    rw [hinter, hmp_φ.measure_preimage hmeas_inter.nullMeasurableSet]
    exact ((iIndepFun_iff _ _ _).mp hW0.iIndepFun s fun i _ ↦ ⟨A i, hAm i, rfl⟩).trans
      (Finset.prod_congr rfl fun i hi ↦ by
        rw [hpre i hi]; exact (hmp_φ.measure_preimage (hm_i i).nullMeasurableSet).symm)
  have hmeas_W : ∀ u, StronglyMeasurable
      (fun (ω : stationaryOU2DSpace) (i : Fin 2) ↦ stationaryOU2DBrownian i u ω) :=
    fun u ↦ (Measurable.of_eval fun i ↦ by
      fin_cases i
      · exact (measurable_gluedWienerProcess u).comp (measurable_fst.comp measurable_snd)
      · exact (measurable_gluedWienerProcess u).comp
          (measurable_snd.comp measurable_snd)).stronglyMeasurable
  let ℱ_W := Filtration.natural
    (fun u (ω : stationaryOU2DSpace) (i : Fin 2) ↦ stationaryOU2DBrownian i u ω) hmeas_W
  change IsFilteredIndepPreBrownian (Filtration.const ℝ≥0
    (MeasurableSpace.comap (Prod.fst : stationaryOU2DSpace → ℝ × ℝ) inferInstance)
    measurable_fst.comap_le ⊔ ℱ_W) stationaryOU2DBrownian P
  have hW_nat := hW_indep.isFilteredIndepPreBrownian_natural hmeas_W
  have hind_fst_snd :
      Indep (MeasurableSpace.comap (Prod.fst : stationaryOU2DSpace → ℝ × ℝ) inferInstance)
        (MeasurableSpace.comap (Prod.snd : stationaryOU2DSpace →
          (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ))) inferInstance) P := by
    change IndepFun Prod.fst Prod.snd P
    rw [indepFun_iff_map_prod_eq_prod_map_map
      measurable_fst.aemeasurable measurable_snd.aemeasurable]
    change P.map id = (P.map Prod.fst).prod (P.map Prod.snd)
    rw [Measure.map_id, show P = ((gaussianReal 0 (Real.toNNReal (1 / (2 * 1)))).prod
        (gaussianReal 0 (Real.toNNReal (1 / (2 * 1))))).prod
      (stdWienerInfinitePi.prod stdWienerInfinitePi) from rfl,
      measurePreserving_fst.map_eq, measurePreserving_snd.map_eq]
  refine ⟨hP, hW_indep.coord, fun i t ↦ (hW_nat.2.2.1 i t).mono le_sup_right le_rfl,
    fun s t hst ↦ ⟨hW_indep.iIndepFun_sub s t, ?_⟩⟩
  let mSnd := MeasurableSpace.comap (Prod.snd : stationaryOU2DSpace →
    (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ))) inferInstance
  have hm_snd_u : ∀ (u : ℝ≥0) (i : Fin 2),
      Measurable[mSnd] (fun ω : stationaryOU2DSpace ↦ stationaryOU2DBrownian i u ω) := fun u i ↦ by
    fin_cases i
    · exact (measurable_gluedWienerProcess u).comp
        (measurable_fst.comp (comap_measurable Prod.snd))
    · exact (measurable_gluedWienerProcess u).comp
        (measurable_snd.comp (comap_measurable Prod.snd))
  have hm_Δ_snd : MeasurableSpace.comap
      (fun ω i ↦ stationaryOU2DBrownian i t ω - stationaryOU2DBrownian i s ω) inferInstance ≤
      mSnd :=
    Measurable.comap_le (Measurable.of_eval fun i ↦ (hm_snd_u t i).sub (hm_snd_u s i))
  have hFW_snd : ℱ_W s ≤ mSnd := by
    rw [Filtration.natural_eq_comap]
    exact Measurable.comap_le (Measurable.of_eval fun q ↦ Measurable.of_eval fun i ↦ hm_snd_u q.1 i)
  have hsup := Indep.sup_left ((hW_nat.2.2.2 hst).2).symm
    (indep_of_indep_of_le_right hind_fst_snd (sup_le hFW_snd hm_Δ_snd))
    (ℱ_W.le s) measurable_fst.comap_le (hm_Δ_snd.trans measurable_snd.comap_le)
  rw [sup_comm] at hsup; exact hsup.symm

/-- **Domain-authentic `[Nontrivial]` witness**: on `stationaryOU2DSpace` with unit stationary
OU measure `stationaryOU2DMeasure 1 1 1 1`, `(stationaryOU2DFiltration, ...,
stationaryOU2DEuclidean)` is a stationary additive-noise diffusion with drift `id`. -/
theorem isStationaryAdditiveDiffusion_stationaryOU2D :
    IsStationaryAdditiveDiffusion stationaryOU2DFiltration (stationaryOU2DMeasure 1 1 1 1)
      id stationaryOU2DBrownian stationaryOU2DEuclidean := by
  let P : Measure stationaryOU2DSpace := stationaryOU2DMeasure 1 1 1 1
  have hW_filt := isFilteredIndepPreBrownian_stationaryOU2D
  have hW_path : ∀ i, ∀ᵐ ω ∂P,
      Continuous (fun t ↦ stationaryOU2DBrownian i t ω) ∧ stationaryOU2DBrownian i 0 ω = 0 := by
    intro i; fin_cases i
    · exact .of_forall fun ω ↦ ⟨continuous_gluedWienerProcess ω.2.1, gluedWienerProcess_zero ω.2.1⟩
    · exact .of_forall fun ω ↦ ⟨continuous_gluedWienerProcess ω.2.2, gluedWienerProcess_zero ω.2.2⟩
  have hadapt : Adapted stationaryOU2DFiltration stationaryOU2DEuclidean := fun t ↦ by
    let wStopC (ω : stationaryOU2DSpace) : C(ℝ≥0, ℝ × ℝ) :=
      ⟨fun u ↦ (stationaryOU2DBrownian 0 (min u t) ω, stationaryOU2DBrownian 1 (min u t) ω),
        ((continuous_gluedWienerProcess ω.2.1).comp (continuous_id.min continuous_const)).prodMk
          ((continuous_gluedWienerProcess ω.2.2).comp (continuous_id.min continuous_const))⟩
    have hm_wStopC : Measurable[stationaryOU2DFiltration t] wStopC := by
      let _ : MeasurableSpace stationaryOU2DSpace := stationaryOU2DFiltration t
      rw [ContinuousMap.measurable_iff_eval_of_dense dense_univ]; intro u _
      exact ((hW_filt.2.2.1 0).measurable_le (min_le_right u t)).prodMk
        ((hW_filt.2.2.1 1).measurable_le (min_le_right u t))
    have hm_init : Measurable[stationaryOU2DFiltration t] (fun ω : stationaryOU2DSpace ↦ ω.1) :=
      (comap_measurable Prod.fst).mono le_sup_left le_rfl
    have heq_t : stationaryOU2DEuclidean t = fun ω ↦
        WithLp.toLp 2 ((finTwoArrowEquiv ℝ).symm (ouDuhamelMap2D 1 1 (ω.1, wStopC ω) t)) := by
      ext ω i; fin_cases i
      · exact (ouDuhamelMap_stopped_eq ω.1.1 ω.2.1 t).symm
      · exact (ouDuhamelMap_stopped_eq ω.1.2 ω.2.2 t).symm
    rw [heq_t]; let _ : MeasurableSpace stationaryOU2DSpace := stationaryOU2DFiltration t
    exact ((WithLp.measurable_toLp 2 _).comp Homeomorph.finTwoArrow.symm.measurable).comp
      ((ContinuousMap.measurable_eval t).comp
        ((continuous_ouDuhamelMap2D 1 1).measurable.comp (hm_init.prodMk hm_wStopC)))
  have hcont_X : ∀ ω, Continuous (fun t ↦ stationaryOU2DEuclidean t ω) := fun ω ↦
    ((PiLp.continuous_toLp 2 _).comp Homeomorph.finTwoArrow.symm.continuous).comp
      (stationaryIndependentOU2D 1 1 1 1 ω).continuous
  have hsde : ∀ᵐ ω ∂P, Continuous (fun t ↦ stationaryOU2DEuclidean t ω) ∧
      ∀ t : ℝ≥0, stationaryOU2DEuclidean t ω = stationaryOU2DEuclidean 0 ω -
        (∫ s in (0 : ℝ)..(t : ℝ), id (stationaryOU2DEuclidean s.toNNReal ω)) +
        WithLp.toLp 2 (fun i ↦ stationaryOU2DBrownian i t ω) :=
    .of_forall fun ω ↦ ⟨hcont_X ω, fun t ↦ by
      have hint_i : ∀ i : Fin 2,
          (∫ s in (0 : ℝ)..(t : ℝ), id (stationaryOU2DEuclidean s.toNNReal ω)) i =
            ∫ s in (0 : ℝ)..(t : ℝ), stationaryOU2DEuclidean s.toNNReal ω i := fun i ↦ by
        change EuclideanSpace.proj i
          (∫ s in (0 : ℝ)..(t : ℝ), stationaryOU2DEuclidean s.toNNReal ω) = _
        rw [← ContinuousLinearMap.intervalIntegral_comp_comm (EuclideanSpace.proj i)
          (f := fun s : ℝ ↦ stationaryOU2DEuclidean s.toNNReal ω)
          (((hcont_X ω).comp continuous_real_toNNReal).intervalIntegrable 0 (t : ℝ))]; rfl
      obtain ⟨heq1, heq2⟩ := stationaryIndependentOU2D_integral_eq 1 1 1 1 ω t
      ext i; fin_cases i <;> simp only [PiLp.add_apply, PiLp.sub_apply, hint_i]
      · simpa [stationaryIndependentOU2D_apply, ouDuhamelMap_apply, scaledWienerPath_apply,
          gluedWienerProcess_zero, Real.sqrt_one, one_mul] using heq1
      · simpa [stationaryIndependentOU2D_apply, ouDuhamelMap_apply, scaledWienerPath_apply,
          gluedWienerProcess_zero, Real.sqrt_one, one_mul] using heq2⟩
  have hstat : ∀ t : ℝ≥0, P.map (stationaryOU2DEuclidean t) = P.map (stationaryOU2DEuclidean 0) :=
      fun t ↦ by
    let emb : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun p ↦ WithLp.toLp 2 ((finTwoArrowEquiv ℝ).symm p)
    have hemb : Measurable emb :=
      (WithLp.measurable_toLp 2 _).comp Homeomorph.finTwoArrow.symm.measurable
    have hlaw : ∀ u : ℝ≥0, HasLaw (fun ω ↦ stationaryIndependentOU2D 1 1 1 1 ω u)
        ((gaussianReal 0 (Real.toNNReal (1 / (2 * 1)))).prod
          (gaussianReal 0 (Real.toNNReal (1 / (2 * 1))))) P :=
      hasLaw_stationaryIndependentOU2D_eval zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    change P.map (emb ∘ fun ω ↦ stationaryIndependentOU2D 1 1 1 1 ω t) =
      P.map (emb ∘ fun ω ↦ stationaryIndependentOU2D 1 1 1 1 ω 0)
    rw [← AEMeasurable.map_map_of_aemeasurable hemb.aemeasurable (hlaw t).aemeasurable,
      ← AEMeasurable.map_map_of_aemeasurable hemb.aemeasurable (hlaw 0).aemeasurable,
      (hlaw t).map_eq, (hlaw 0).map_eq]
  have hint0 : Integrable (fun ω ↦ ‖stationaryOU2DEuclidean 0 ω‖) P := by
    have h0_eq : ∀ ω, stationaryIndependentOU2D 1 1 1 1 ω 0 = ω.1 := fun _ ↦ by
      ext <;> simp [stationaryIndependentOU2D_apply, ouDuhamelMap_apply, scaledWienerPath_apply,
        gluedWienerProcess_zero]
    have hid_mem : MemLp (id : ℝ → ℝ) 1 (gaussianReal 0 (Real.toNNReal (1 / (2 * 1)))) :=
      memLp_id_gaussianReal' 1 (by simp)
    have h1_int : Integrable (fun ω : stationaryOU2DSpace ↦ |ω.1.1|) P :=
      ((hid_mem.comp_measurePreserving
        (measurePreserving_fst.comp measurePreserving_fst)).integrable le_rfl).norm
    have h2_int : Integrable (fun ω : stationaryOU2DSpace ↦ |ω.1.2|) P :=
      ((hid_mem.comp_measurePreserving
        (measurePreserving_snd.comp measurePreserving_fst)).integrable le_rfl).norm
    refine (h1_int.add h2_int).mono'
      (((hadapt 0).mono (stationaryOU2DFiltration.le 0) le_rfl).norm.aestronglyMeasurable)
      (.of_forall fun ω ↦ ?_)
    have hsq : ‖stationaryOU2DEuclidean 0 ω‖ ≤ Real.sqrt (|ω.1.1| ^ 2 + |ω.1.2| ^ 2) := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [h0_eq ω, Real.norm_eq_abs]
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_norm]
    exact hsq.trans (Real.sqrt_le_iff.mpr
      ⟨by positivity, by nlinarith [abs_nonneg ω.1.1, abs_nonneg ω.1.2]⟩)
  exact ⟨hW_filt, hW_path, hadapt, hsde, hstat, hint0⟩

end MainConcentrationAndWitness

end ProbabilityTheory
