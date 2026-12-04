module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Separated Space-Time Solenoidal Test-Function Approximation

This module proves `exists_separated_approx_of_isSolenoidalTestOnSlab`: given any smooth
solenoidal basis $e_k \in C_{c,\sigma}^\infty(\mathbb{R}^3; \mathbb{R}^3)$ whose linear span is
$C^1$-dense in $C_{c,\sigma}^\infty(B_R; \mathbb{R}^3)$ on every ball, any smooth compactly
supported solenoidal test field $\psi$ on $\mathbb{R}^3 \times (0, T)$ is approximated in $C^1$
(value, time derivative, and spatial velocity gradient) by finite separated linear combinations
$\Psi(x, t) = \sum_{m, k} a_{m, k} \eta_m(t) e_k(x)$ with $\eta_m \in C_c^\infty(0, T)$,
uniformly vanishing outside a fixed compact box $B_{N + 1} \times (0, T)$.

## Main declarations

* `IncompressibleNavierStokes.exists_separated_approx_of_isSolenoidalTestOnSlab`
-/

@[expose] public section

noncomputable section

namespace IncompressibleNavierStokes

open EuclideanSpace InnerProductSpace MeasureTheory Metric Set Filter TopologicalSpace
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

private lemma fderiv_coord_single_eq_gradient_aux (f : Vec3 → ℝ) (x : Vec3) (i : Fin 3) :
    fderiv ℝ f x (single i 1) = ∇ f x i := by
  have hi : ∇ f x i = ⟪∇ f x, single i (1 : ℝ)⟫ := by
    rw [PiLp.inner_apply]; simp
  rw [hi, inner_gradient_left]

private lemma contDiff_finset_sum_smul_aux {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (v : ι → Vec3 → Vec3) (hv : ∀ i ∈ s, ContDiff ℝ ∞ (v i)) :
    ContDiff ℝ ∞ (fun x ↦ ∑ i ∈ s, a i • v i x) :=
  ContDiff.sum fun i hi ↦ (hv i hi).const_smul (a i)

private lemma riemann_sum_uniform_approx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {X : Type*} [MetricSpace X] {K : Set X} (hK : IsCompact K)
    {a b : ℝ} (hab : a < b) {f : X → ℝ → E}
    (hf : ContinuousOn (Function.uncurry f) (K ×ˢ Set.Icc a b))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧ ∀ x ∈ K,
      ‖(((b - a) / (M : ℝ)) • ∑ j : Fin M,
          f x (a + (j.1 : ℝ) * ((b - a) / (M : ℝ)))) - ∫ s in a..b, f x s‖ ≤ ε := by
  have huc := (hK.prod isCompact_Icc).uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / (b - a)) (div_pos hε (sub_pos.mpr hab))
  obtain ⟨M, hM⟩ := exists_nat_gt ((b - a) / δ)
  have hM_pos : 0 < M := by
    by_contra h0; push Not at h0
    have hM0 : M = 0 := Nat.eq_zero_of_le_zero h0
    rw [hM0, Nat.cast_zero] at hM
    exact hM.not_ge (div_nonneg (sub_nonneg.mpr hab.le) hδ_pos.le)
  have hM_real : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  let h : ℝ := (b - a) / (M : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) hM_real
  have hh_lt : h < δ := by
    dsimp only [h]
    rw [div_lt_iff₀ hM_real, mul_comm, ← div_lt_iff₀ hδ_pos]
    exact hM
  refine ⟨M, hM_pos, fun x hx ↦ ?_⟩
  let s : ℕ → ℝ := fun j ↦ a + (j : ℝ) * h
  have hs_end : s M = b := by
    dsimp only [s, h]; rw [mul_div_cancel₀ _ hM_real.ne']; ring
  have hs_mem : ∀ j : ℕ, j ≤ M → s j ∈ Set.Icc a b := fun j hj ↦ by
    refine ⟨by dsimp only [s]; nlinarith [Nat.cast_nonneg (α := ℝ) j], ?_⟩
    have hjM : (j : ℝ) ≤ M := Nat.cast_le.mpr hj
    calc s j = a + (j : ℝ) * h := rfl
      _ ≤ a + (M : ℝ) * h := by gcongr
      _ = b := hs_end
  have hf_int : ∀ j : Fin M, IntervalIntegrable (f x) volume (s j.1) (s (j.1 + 1)) := fun j ↦ by
    have hcont : ContinuousOn (f x) (Set.Icc (s j.1) (s (j.1 + 1))) := by
      have hsub : Set.Icc (s j.1) (s (j.1 + 1)) ⊆ Set.Icc a b :=
        Set.Icc_subset_Icc (hs_mem j.1 j.2.le).1 (hs_mem (j.1 + 1) (Nat.succ_le_of_lt j.2)).2
      exact hf.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨hx, hsub ht⟩
    exact hcont.intervalIntegrable_of_Icc (by dsimp only [s]; push_cast; linarith)
  have hsum_int : ∫ t in a..b, f x t = ∑ j ∈ Finset.range M, ∫ t in s j..s (j + 1), f x t := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (a := s)
      (f := f x) (n := M) fun j hj ↦ hf_int ⟨j, hj⟩
    simpa [s, hs_end] using h.symm
  rw [hsum_int, ← Fin.sum_univ_eq_sum_range, Finset.smul_sum, ← Finset.sum_sub_distrib]
  calc ‖∑ j : Fin M, (h • f x (s j.1) - ∫ t in s j.1..s (j.1 + 1), f x t)‖
      ≤ ∑ j : Fin M, ‖h • f x (s j.1) - ∫ t in s j.1..s (j.1 + 1), f x t‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _j : Fin M, (ε / (b - a)) * h := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hstep : s (j.1 + 1) - s j.1 = h := by dsimp only [s]; push_cast; ring
        have hconst : h • f x (s j.1) = ∫ _t in s j.1..s (j.1 + 1), f x (s j.1) := by
          rw [intervalIntegral.integral_const, hstep]
        rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hf_int j)]
        have hle_s : s j.1 ≤ s (j.1 + 1) := by linarith
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (b - a))
          fun t ht ↦ ?_).trans_eq ?_
        · rw [Set.uIoc_of_le hle_s] at ht
          have ht_mem : t ∈ Set.Icc a b :=
            ⟨(hs_mem j.1 j.2.le).1.trans ht.1.le,
              ht.2.trans (hs_mem (j.1 + 1) (Nat.succ_le_of_lt j.2)).2⟩
          have hd_pt : dist (x, s j.1) (x, t) < δ := by
            rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq,
              abs_of_nonpos (sub_nonpos.mpr ht.1.le)]
            linarith [ht.2, hstep, hh_lt]
          have hclose := hδ (x, s j.1) ⟨hx, hs_mem j.1 j.2.le⟩ (x, t) ⟨hx, ht_mem⟩ hd_pt
          exact (dist_eq_norm (f x (s j.1)) (f x t) ▸ hclose).le
        · rw [abs_of_nonneg (sub_nonneg.mpr hle_s), hstep]
    _ = ε := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        dsimp only [h]; field_simp [(sub_pos.mpr hab).ne', hM_real.ne']

private lemma mollify_time_uniform_approx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Kx : Set Vec3} {T a₁ a₀ b₀ b₁ δ δg η : ℝ}
    (ha₁_pos : 0 < a₁) (ha₁_lt_a₀ : a₁ < a₀) (ha₀_le_b₀ : a₀ ≤ b₀)
    (hb₀_lt_b₁ : b₀ < b₁) (hb₁_lt_T : b₁ < T)
    (hδ_a₀ : δ < a₀ - a₁) (hδ_b₀ : δ < b₁ - b₀) (hδ_lt : δ < δg) (hη_nn : 0 ≤ η)
    {ρ : ℝ → ℝ} (hρ_cont : Continuous ρ) (hρ_cs : HasCompactSupport ρ)
    (hρ_nonneg : ∀ r, 0 ≤ ρ r) (hρ_int : ∫ r, ρ r = 1) (hρ_zero : ∀ r, δ ≤ |r| → ρ r = 0)
    {g : Spacetime3 → E} (hg_cont : Continuous g)
    (hg_zero : ∀ z : Spacetime3, z.2 ∉ Set.Icc a₀ b₀ → g z = 0)
    (hg_uc : ∀ z₁ ∈ Kx ×ˢ Set.Icc 0 T, ∀ z₂ ∈ Kx ×ˢ Set.Icc 0 T,
      dist z₁ z₂ < δg → dist (g z₁) (g z₂) < η)
    {z : Spacetime3} (hz : z ∈ Kx ×ˢ Set.Icc 0 T) :
    ‖(∫ s in a₁..b₁, ρ (z.2 - s) • g (z.1, s)) - g z‖ ≤ η := by
  have ha₁_lt_b₁ : a₁ < b₁ := by linarith
  have heq_all : ∫ s in a₁..b₁, ρ (z.2 - s) • g (z.1, s) =
      ∫ s, ρ (z.2 - s) • g (z.1, s) := by
    rw [intervalIntegral.integral_of_le ha₁_lt_b₁.le,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro s hs
    have hs0 : s ∉ Set.Icc a₀ b₀ := fun h ↦ hs ⟨ha₁_lt_a₀.trans_le h.1, h.2.trans hb₀_lt_b₁.le⟩
    simp [hg_zero (z.1, s) hs0]
  have hchg : ∫ s, ρ (z.2 - s) • g (z.1, s) = ∫ r, ρ r • g (z.1, z.2 - r) := by
    have h1 := integral_sub_left_eq_self (fun r ↦ ρ r • g (z.1, z.2 - r)) volume z.2
    have hsimp : (fun s ↦ ρ (z.2 - s) • g (z.1, z.2 - (z.2 - s))) =
        fun s ↦ ρ (z.2 - s) • g (z.1, s) := funext fun s ↦ by ring_nf
    simpa [hsimp] using h1
  have hgz : g z = ∫ r, ρ r • g z := by rw [integral_smul_const, hρ_int, one_smul]
  have hi1 : Integrable (fun r ↦ ρ r • g (z.1, z.2 - r)) volume :=
    (hρ_cont.smul (hg_cont.comp
      (continuous_const.prodMk (continuous_const.sub continuous_id))))
      |>.integrable_of_hasCompactSupport hρ_cs.smul_right
  have hi2 : Integrable (fun r ↦ ρ r • g z) volume :=
    (hρ_cont.smul continuous_const).integrable_of_hasCompactSupport hρ_cs.smul_right
  have hsub : (∫ s in a₁..b₁, ρ (z.2 - s) • g (z.1, s)) - g z =
      ∫ r, ρ r • (g (z.1, z.2 - r) - g z) := by
    calc (∫ s in a₁..b₁, ρ (z.2 - s) • g (z.1, s)) - g z
        = (∫ r, ρ r • g (z.1, z.2 - r)) - ∫ r, ρ r • g z := by rw [heq_all, hchg, ← hgz]
      _ = ∫ r, (ρ r • g (z.1, z.2 - r) - ρ r • g z) := (integral_sub hi1 hi2).symm
      _ = ∫ r, ρ r • (g (z.1, z.2 - r) - g z) :=
          integral_congr_ae (Eventually.of_forall fun r ↦ (smul_sub _ _ _).symm)
  rw [hsub]
  calc ‖∫ r, ρ r • (g (z.1, z.2 - r) - g z)‖
      ≤ ∫ r, ‖ρ r • (g (z.1, z.2 - r) - g z)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ r, ρ r * η := by
        refine integral_mono
          (((hρ_cont.smul ((hg_cont.comp
            (continuous_const.prodMk (continuous_const.sub continuous_id))).sub
              continuous_const)).integrable_of_hasCompactSupport hρ_cs.smul_right).norm)
          ((hρ_cont.integrable_of_hasCompactSupport hρ_cs).mul_const _) fun r ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (hρ_nonneg r)]
        by_cases hr : |r| < δ
        · refine mul_le_mul_of_nonneg_left ?_ (hρ_nonneg r)
          by_cases ht : z.2 - r ∈ Set.Icc 0 T
          · have hd : dist (z.1, z.2 - r) z < δg := by
              rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
              simpa using hr.trans hδ_lt
            exact (dist_eq_norm (g (z.1, z.2 - r)) (g z) ▸
              hg_uc (z.1, z.2 - r) ⟨hz.1, ht⟩ z hz hd).le
          · have hz_not : z.2 ∉ Set.Icc a₀ b₀ := fun hm ↦ ht
              ⟨by linarith [hm.1, abs_lt.mp hr, hδ_a₀, ha₁_pos],
               by linarith [hm.2, abs_lt.mp hr, hδ_b₀, hb₁_lt_T]⟩
            have hzr_not : z.2 - r ∉ Set.Icc a₀ b₀ := fun hm ↦ ht
              ⟨(ha₁_pos.trans ha₁_lt_a₀).le.trans hm.1, hm.2.trans (hb₀_lt_b₁.trans hb₁_lt_T).le⟩
            rw [hg_zero (z.1, z.2 - r) hzr_not, hg_zero z hz_not, sub_self, norm_zero]
            exact hη_nn
        · rw [hρ_zero r (not_lt.mp hr), zero_mul, zero_mul]
    _ = η := by rw [integral_mul_const, hρ_int, one_mul]

private lemma norm_sum_weighted_diff_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : ℕ} {w : Fin M → ℝ} {u v : Fin M → E} {C η : ℝ}
    (hC : 0 ≤ C) (hw : ∀ m, |w m| ≤ C) (huv : ∀ m, ‖u m - v m‖ ≤ η) :
    ‖(∑ m : Fin M, w m • u m) - ∑ m : Fin M, w m • v m‖ ≤ (M : ℝ) * (C * η) := by
  rw [← Finset.sum_sub_distrib]
  calc ‖∑ m : Fin M, (w m • u m - w m • v m)‖
      ≤ ∑ m : Fin M, ‖w m • (u m - v m)‖ := by
        simp_rw [← smul_sub]; exact norm_sum_le _ _
    _ ≤ ∑ _m : Fin M, C * η := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hw m) (huv m) (norm_nonneg _) hC
    _ = (M : ℝ) * (C * η) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

private lemma mollify_dt_ibp {ρ : ℝ → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    {ψ : Spacetime3 → Vec3} (hψ_cd : ContDiff ℝ ∞ ψ)
    (hψ_dt_cd : ContDiff ℝ ∞ (timeDerivSpacetime ψ))
    {a₁ a₀ b₀ b₁ : ℝ} (ha₁_lt_a₀ : a₁ < a₀) (hb₀_lt_b₁ : b₀ < b₁)
    (hψ_t_zero : ∀ z : Spacetime3, z.2 ∉ Set.Icc a₀ b₀ → ψ z = 0) (z : Spacetime3) :
    ∫ s in a₁..b₁, deriv ρ (z.2 - s) • ψ (z.1, s) =
      ∫ s in a₁..b₁, ρ (z.2 - s) • timeDerivSpacetime ψ (z.1, s) := by
  have hderiv_prod : ∀ s ∈ Set.uIcc a₁ b₁,
      HasDerivAt (fun τ ↦ ρ (z.2 - τ) • ψ (z.1, τ))
        (-(deriv ρ (z.2 - s) • ψ (z.1, s)) + ρ (z.2 - s) • timeDerivSpacetime ψ (z.1, s)) s := by
    intro s _
    have h1 : HasDerivAt (fun τ ↦ ρ (z.2 - τ)) (-deriv ρ (z.2 - s)) s := by
      have hcomp : HasDerivAt (fun τ ↦ ρ (z.2 - τ)) (deriv ρ (z.2 - s) * (0 - 1)) s :=
        (hρ_cd.differentiable (by simp) (z.2 - s)).hasDerivAt.comp s
          ((hasDerivAt_const s z.2).sub (hasDerivAt_id s))
      rwa [show deriv ρ (z.2 - s) * (0 - 1) = -deriv ρ (z.2 - s) by ring] at hcomp
    have h2 : HasDerivAt (fun τ ↦ ψ (z.1, τ)) (timeDerivSpacetime ψ (z.1, s)) s := by
      rw [timeDerivSpacetime_apply]
      exact ((hψ_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) s).hasDerivAt
    have hsmul : HasDerivAt (fun τ ↦ ρ (z.2 - τ) • ψ (z.1, τ))
        ((-deriv ρ (z.2 - s)) • ψ (z.1, s) + ρ (z.2 - s) • timeDerivSpacetime ψ (z.1, s)) s := by
      have h := h1.smul h2
      rwa [add_comm] at h
    rwa [neg_smul] at hsmul
  have hcont1 : Continuous (fun s ↦ -(deriv ρ (z.2 - s) • ψ (z.1, s))) :=
    (((hρ_cd.continuous_deriv (by simp)).comp (continuous_const.sub continuous_id)).smul
      (hψ_cd.continuous.comp (continuous_const.prodMk continuous_id))).neg
  have hcont2 : Continuous (fun s ↦ ρ (z.2 - s) • timeDerivSpacetime ψ (z.1, s)) :=
    (hρ_cd.continuous.comp (continuous_const.sub continuous_id)).smul
      (hψ_dt_cd.continuous.comp (continuous_const.prodMk continuous_id))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_prod
    ((hcont1.add hcont2).intervalIntegrable a₁ b₁)
  have hba : ψ (z.1, b₁) = 0 := hψ_t_zero (z.1, b₁) fun h ↦ hb₀_lt_b₁.not_ge h.2
  have haa : ψ (z.1, a₁) = 0 := hψ_t_zero (z.1, a₁) fun h ↦ ha₁_lt_a₀.not_ge h.1
  rw [hba, haa, smul_zero, smul_zero, sub_self,
    intervalIntegral.integral_add (hcont1.intervalIntegrable a₁ b₁)
      (hcont2.intervalIntegrable a₁ b₁),
    intervalIntegral.integral_neg] at hftc
  exact neg_add_eq_zero.mp hftc

private lemma contDiff_timeDerivSpacetime {ψ : Spacetime3 → Vec3} (hψ_cd : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (timeDerivSpacetime ψ) := by
  have heq : timeDerivSpacetime ψ = fun z ↦ fderiv ℝ ψ z (0, 1) := funext fun z ↦ by
    rw [timeDerivSpacetime_apply]
    have h1 : HasDerivAt (fun s : ℝ ↦ (z.1, s)) ((0 : Vec3), (1 : ℝ)) z.2 :=
      (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
    exact ((hψ_cd.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.2 h1).deriv
  rw [heq]
  exact (hψ_cd.fderiv_right (by simp)).clm_apply contDiff_const

private lemma contDiff_spatialVelGrad_coord {ψ : Spacetime3 → Vec3} (hψ_cd : ContDiff ℝ ∞ ψ)
    (i j : Fin 3) : ContDiff ℝ ∞ (fun z ↦ spatialVelGrad ψ z i j) := by
  have heq : (fun z ↦ spatialVelGrad ψ z i j) =
      fun z ↦ fderiv ℝ (fun w ↦ ψ w i) z (single j 1, 0) := funext fun z ↦ by
    rw [spatialVelGrad_apply, ← fderiv_coord_single_eq_gradient_aux]
    have hfi : ContDiff ℝ ∞ (fun w ↦ ψ w i) := (proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hψ_cd
    have h1 : HasFDerivAt (fun x : Vec3 ↦ (x, z.2))
        (ContinuousLinearMap.inl ℝ Vec3 ℝ) z.1 :=
      (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
    have h2 := (hfi.differentiable (by simp) z).hasFDerivAt.comp z.1 h1
    change fderiv ℝ ((fun w ↦ ψ w i) ∘ fun x : Vec3 ↦ (x, z.2)) z.1 (single j 1) = _
    simpa using congr_arg (fun L : Vec3 →L[ℝ] ℝ ↦ L (single j 1)) h2.fderiv
  rw [heq]
  exact (((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hψ_cd).fderiv_right (by simp)).clm_apply
    contDiff_const

private lemma spatialVelGrad_separated_sum {M : ℕ} {η : Fin M → ℝ → ℝ}
    {g : Fin M → Vec3 → Vec3} (hg_cd : ∀ m, ContDiff ℝ ∞ (g m)) (z : Spacetime3) (i j : Fin 3) :
    spatialVelGrad (fun w : Spacetime3 ↦ ∑ m : Fin M, η m w.2 • g m w.1) z i j =
      ∑ m : Fin M, η m z.2 * ∇ (fun y ↦ g m y i) z.1 j := by
  rw [spatialVelGrad_apply]
  have hfun : (fun x : Vec3 ↦ (∑ m : Fin M, η m z.2 • g m x) i) =
      fun x : Vec3 ↦ ∑ m : Fin M, η m z.2 * g m x i := funext fun x ↦ by
    change (proj i : Vec3 →L[ℝ] ℝ) (∑ m : Fin M, η m z.2 • g m x) = _
    simp [map_sum, map_smul, smul_eq_mul]
  rw [hfun]
  have hgi : ∀ m : Fin M, DifferentiableAt ℝ (fun x : Vec3 ↦ g m x i) z.1 := fun m ↦
    ((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp (hg_cd m)).differentiable (by simp) z.1
  have hd : ∀ m : Fin M, DifferentiableAt ℝ (fun x : Vec3 ↦ η m z.2 * g m x i) z.1 := fun m ↦
    (differentiableAt_const _).mul (hgi m)
  rw [← fderiv_coord_single_eq_gradient_aux, fderiv_fun_sum fun m _ ↦ hd m, sum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [fderiv_const_mul (hgi m), smul_apply, smul_eq_mul, fderiv_coord_single_eq_gradient_aux]

/-- Temporal mollification + Riemann sum discretization of a smooth compactly supported
spacetime vector field $\psi$ on $\mathbb{R}^3 \times (0, T)$: produces finitely many smooth
temporal weights $\eta_m \in C_c^\infty(0, T)$ and sample times $s_m \in (0, T)$ approximating
$\psi$, $\partial_t \psi$, and $\nabla_x \psi$ uniformly on the box
$\overline{B_{N+1}} \times [0, T]$. -/
private lemma exists_time_riemann_approx {T : ℝ} {N : ℕ} {ψ : Spacetime3 → Vec3}
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ)
    (hψ_sub : tsupport ψ ⊆ Set.univ ×ˢ Set.Ioo 0 T)
    (hne : (tsupport ψ).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (s_pt : Fin M → ℝ) (η : Fin M → ℝ → ℝ) (C : ℝ),
      0 < M ∧ 0 < C ∧
      (∀ m, ContDiff ℝ ∞ (η m) ∧ HasCompactSupport (η m) ∧ tsupport (η m) ⊆ Set.Ioo 0 T) ∧
      (∀ m t, |η m t| ≤ C ∧ |deriv (η m) t| ≤ C) ∧
      (∀ z ∈ closedBall (0 : Vec3) ((N : ℝ) + 1) ×ˢ Set.Icc 0 T,
        ‖(∑ m : Fin M, η m z.2 • ψ (z.1, s_pt m)) - ψ z‖ ≤ 2 * (ε / 3) ∧
        ‖(∑ m : Fin M, deriv (η m) z.2 • ψ (z.1, s_pt m)) - timeDerivSpacetime ψ z‖ ≤
          2 * (ε / 3) ∧
        ∀ i j : Fin 3,
          |(∑ m : Fin M, η m z.2 * spatialVelGrad ψ (z.1, s_pt m) i j) -
            spatialVelGrad ψ z i j| ≤ 2 * (ε / 3)) := by
  let Kt : Set ℝ := Prod.snd '' tsupport ψ
  have hKt_cpt : IsCompact Kt := hψ_cs.isCompact.image continuous_snd
  obtain ⟨a₀, ha₀_mem, ha₀_min⟩ := hKt_cpt.exists_isMinOn (hne.image Prod.snd) continuousOn_id
  obtain ⟨b₀, hb₀_mem, hb₀_max⟩ := hKt_cpt.exists_isMaxOn (hne.image Prod.snd) continuousOn_id
  have ha₀_pos : 0 < a₀ := by obtain ⟨z, hz, rfl⟩ := ha₀_mem; exact (hψ_sub hz).2.1
  have hb₀_lt : b₀ < T := by obtain ⟨z, hz, rfl⟩ := hb₀_mem; exact (hψ_sub hz).2.2
  have ha₀_le_b₀ : a₀ ≤ b₀ := ha₀_min hb₀_mem
  let a₁ : ℝ := a₀ / 2
  let b₁ : ℝ := (b₀ + T) / 2
  have ha₁_pos : 0 < a₁ := half_pos ha₀_pos
  have ha₁_lt_a₀ : a₁ < a₀ := half_lt_self ha₀_pos
  have hb₀_lt_b₁ : b₀ < b₁ := by dsimp only [b₁]; linarith
  have hb₁_lt_T : b₁ < T := by dsimp only [b₁]; linarith
  have ha₁_lt_b₁ : a₁ < b₁ := by linarith
  have hψ_t_zero : ∀ z : Spacetime3, z.2 ∉ Set.Icc a₀ b₀ → ψ z = 0 := fun z hz ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ hz ⟨ha₀_min ⟨z, hm, rfl⟩, hb₀_max ⟨z, hm, rfl⟩⟩
  have hψ_dt_cd : ContDiff ℝ ∞ (timeDerivSpacetime ψ) := contDiff_timeDerivSpacetime hψ_cd
  have hψ_grad_cd : ∀ i j : Fin 3, ContDiff ℝ ∞ (fun z ↦ spatialVelGrad ψ z i j) :=
    fun i j ↦ contDiff_spatialVelGrad_coord hψ_cd i j
  let Kbox : Set Spacetime3 := closedBall (0 : Vec3) ((N : ℝ) + 1) ×ˢ Set.Icc 0 T
  have hKbox_cpt : IsCompact Kbox := (isCompact_closedBall 0 _).prod isCompact_Icc
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp
    (hKbox_cpt.uniformContinuousOn_of_continuous hψ_cd.continuous.continuousOn)
    (ε / 3) (by positivity)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.uniformContinuousOn_iff.mp
    (hKbox_cpt.uniformContinuousOn_of_continuous hψ_dt_cd.continuous.continuousOn)
    (ε / 3) (by positivity)
  choose δg hδg_pos hδg using fun i j ↦ Metric.uniformContinuousOn_iff.mp
    (hKbox_cpt.uniformContinuousOn_of_continuous (hψ_grad_cd i j).continuous.continuousOn)
    (ε / 3) (by positivity)
  let δg_min : ℝ := Finset.univ.inf' Finset.univ_nonempty fun p : Fin 3 × Fin 3 ↦ δg p.1 p.2
  have hδg_min_pos : 0 < δg_min := by
    rw [Finset.lt_inf'_iff]; intro p _; exact hδg_pos p.1 p.2
  let M_δ : ℝ := min (min (min δ₁ δ₂) δg_min) (min (min a₁ (T - b₁)) (min (a₀ - a₁) (b₁ - b₀)))
  have hM_δ_pos : 0 < M_δ := lt_min (lt_min (lt_min hδ₁_pos hδ₂_pos) hδg_min_pos)
    (lt_min (lt_min ha₁_pos (sub_pos.mpr hb₁_lt_T))
      (lt_min (sub_pos.mpr ha₁_lt_a₀) (sub_pos.mpr hb₀_lt_b₁)))
  let δ : ℝ := M_δ / 2
  have hδ_pos : 0 < δ := half_pos hM_δ_pos
  have hδ_lt_M : δ < M_δ := half_lt_self hM_δ_pos
  have hδ_lt1 : δ < δ₁ := hδ_lt_M.trans_le
    ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hδ_lt2 : δ < δ₂ := hδ_lt_M.trans_le
    ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hδ_ltg : ∀ i j : Fin 3, δ < δg i j := fun i j ↦ hδ_lt_M.trans_le
    ((min_le_left _ _).trans ((min_le_right _ _).trans
      (Finset.inf'_le (f := fun p : Fin 3 × Fin 3 ↦ δg p.1 p.2) (Finset.mem_univ (i, j)))))
  have hδ_a₁ : δ < a₁ := hδ_lt_M.trans_le
    ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hδ_b₁ : δ < T - b₁ := hδ_lt_M.trans_le
    ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hδ_a₀ : δ < a₀ - a₁ := hδ_lt_M.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ_b₀ : δ < b₁ - b₀ := hδ_lt_M.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let ρb : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, half_pos hδ_pos, half_lt_self hδ_pos⟩
  let ρ : ℝ → ℝ := ρb.normed volume
  have hρ_cd : ContDiff ℝ ∞ ρ := ρb.contDiff_normed
  have hρ_cs : HasCompactSupport ρ := ρb.hasCompactSupport_normed
  have hρ_nonneg : ∀ r, 0 ≤ ρ r := ρb.nonneg_normed
  have hρ_int : ∫ r, ρ r = 1 := ρb.integral_normed
  have hρ_zero : ∀ r, δ ≤ |r| → ρ r = 0 := fun r hr ↦ by
    by_contra hne
    have hmem : r ∈ ball (0 : ℝ) δ :=
      ρb.support_normed_eq (μ := volume) ▸ Function.mem_support.mpr hne
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hmem
    linarith
  let F_val : Spacetime3 → ℝ → Vec3 := fun z s ↦ ρ (z.2 - s) • ψ (z.1, s)
  let F_dt : Spacetime3 → ℝ → Vec3 := fun z s ↦ deriv ρ (z.2 - s) • ψ (z.1, s)
  let F_grad : Fin 3 → Fin 3 → Spacetime3 → ℝ → ℝ :=
    fun i j z s ↦ ρ (z.2 - s) * spatialVelGrad ψ (z.1, s) i j
  let F_all : Spacetime3 → ℝ → Vec3 × Vec3 × VelGrad3 := fun z s ↦
    (F_val z s, F_dt z s, fun i j ↦ F_grad i j z s)
  have hF_all_cont : Continuous (Function.uncurry F_all) :=
    ((hρ_cd.continuous.comp ((continuous_snd.comp continuous_fst).sub continuous_snd)).smul
      (hψ_cd.continuous.comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd))).prodMk <|
    ((((hρ_cd.continuous_deriv (by simp)).comp
      ((continuous_snd.comp continuous_fst).sub continuous_snd)).smul
      (hψ_cd.continuous.comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))).prodMk <|
    continuous_pi fun i ↦ continuous_pi fun j ↦
      (hρ_cd.continuous.comp ((continuous_snd.comp continuous_fst).sub continuous_snd)).mul
        ((hψ_grad_cd i j).continuous.comp
          ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  obtain ⟨M, hM_pos, hM_riem⟩ :=
    riemann_sum_uniform_approx hKbox_cpt ha₁_lt_b₁ hF_all_cont.continuousOn
      (by positivity : 0 < ε / 3)
  let hstep : ℝ := (b₁ - a₁) / (M : ℝ)
  have hhstep_pos : 0 < hstep := div_pos (sub_pos.mpr ha₁_lt_b₁) (Nat.cast_pos.mpr hM_pos)
  let s_pt : Fin M → ℝ := fun m ↦ a₁ + (m.1 : ℝ) * hstep
  let η : Fin M → ℝ → ℝ := fun m t ↦ hstep * ρ (t - s_pt m)
  have hη_deriv : ∀ (m : Fin M) (t : ℝ), deriv (η m) t = hstep * deriv ρ (t - s_pt m) := by
    intro m t
    have hcomp : HasDerivAt (fun τ : ℝ ↦ ρ (τ - s_pt m)) (deriv ρ (t - s_pt m) * 1) t := by
      simpa [Function.comp_def] using
        (hρ_cd.differentiable (by simp) (t - s_pt m)).hasDerivAt.comp t
          ((hasDerivAt_id t).sub_const (s_pt m))
    rw [mul_one] at hcomp
    exact (hcomp.const_mul hstep).deriv
  obtain ⟨C1, hC1⟩ := hρ_cs.exists_bound_of_continuous hρ_cd.continuous
  obtain ⟨C2, hC2⟩ := hρ_cs.deriv.exists_bound_of_continuous (hρ_cd.continuous_deriv (by simp))
  let Cρ : ℝ := max (max C1 C2) 0 + 1
  have hCρ_pos : 0 < Cρ := by dsimp only [Cρ]; positivity
  refine ⟨M, s_pt, η, hstep * Cρ, hM_pos, mul_pos hhstep_pos hCρ_pos, ?_, ?_, ?_⟩
  · intro m
    have hsm : s_pt m ∈ Set.Icc a₁ b₁ := by
      have hm_le : (m.1 : ℝ) ≤ M := by exact_mod_cast m.2.le
      refine ⟨by dsimp only [s_pt]; nlinarith [Nat.cast_nonneg (α := ℝ) m.1, hhstep_pos], ?_⟩
      calc s_pt m = a₁ + (m.1 : ℝ) * hstep := rfl
        _ ≤ a₁ + (M : ℝ) * hstep := by gcongr
        _ = b₁ := by dsimp only [hstep]; rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr hM_pos).ne']; ring
    have hsupp : Function.support (η m) ⊆ Set.Icc (s_pt m - δ) (s_pt m + δ) := fun t ht ↦ by
      by_contra hnot
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      have hge : δ ≤ |t - s_pt m| := by
        rcases hnot with h | h
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      exact ht (by simp [η, hρ_zero _ hge])
    refine ⟨contDiff_const.mul (hρ_cd.comp (contDiff_id.sub contDiff_const)),
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp,
      (closure_minimal hsupp isClosed_Icc).trans fun t ht ↦
        ⟨by linarith [ht.1, hsm.1, hδ_a₁], by linarith [ht.2, hsm.2, hδ_b₁]⟩⟩
  · intro m t
    have hb1 : |ρ (t - s_pt m)| ≤ Cρ := by
      have h1 : |ρ (t - s_pt m)| ≤ C1 := Real.norm_eq_abs _ ▸ hC1 (t - s_pt m)
      have h2 : C1 ≤ max C1 C2 := le_max_left _ _
      have h3 : max C1 C2 ≤ max (max C1 C2) 0 := le_max_left _ _
      dsimp only [Cρ]; linarith
    have hb2 : |deriv ρ (t - s_pt m)| ≤ Cρ := by
      have h1 : |deriv ρ (t - s_pt m)| ≤ C2 := Real.norm_eq_abs _ ▸ hC2 (t - s_pt m)
      have h2 : C2 ≤ max C1 C2 := le_max_right _ _
      have h3 : max C1 C2 ≤ max (max C1 C2) 0 := le_max_left _ _
      dsimp only [Cρ]; linarith
    rw [show η m t = hstep * ρ (t - s_pt m) from rfl, hη_deriv, abs_mul, abs_mul,
      abs_of_pos hhstep_pos]
    exact ⟨mul_le_mul_of_nonneg_left hb1 hhstep_pos.le, mul_le_mul_of_nonneg_left hb2 hhstep_pos.le⟩
  · intro z hz
    have hint_all : IntervalIntegrable (F_all z) volume a₁ b₁ :=
      (hF_all_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a₁ b₁
    have hproj : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        (L : Vec3 × Vec3 × VelGrad3 →L[ℝ] E), (∀ p, ‖L p‖ ≤ ‖p‖) →
        ‖(hstep • ∑ m : Fin M, L (F_all z (s_pt m))) - ∫ s in a₁..b₁, L (F_all z s)‖ ≤ ε / 3 := by
      intro E _ _ _ L hL_norm
      have hL_int : L (∫ s in a₁..b₁, F_all z s) = ∫ s in a₁..b₁, L (F_all z s) :=
        (L.intervalIntegral_comp_comm hint_all).symm
      have hL_sum : L (hstep • ∑ m : Fin M, F_all z (s_pt m)) =
          hstep • ∑ m : Fin M, L (F_all z (s_pt m)) := by rw [map_smul, map_sum]
      have hbound := (hL_norm ((hstep • ∑ m : Fin M, F_all z (s_pt m)) -
        ∫ s in a₁..b₁, F_all z s)).trans (hM_riem z hz)
      rwa [map_sub, hL_sum, hL_int] at hbound
    refine ⟨?_, ?_, fun i j ↦ ?_⟩
    · have hmol : ‖(∫ s in a₁..b₁, F_val z s) - ψ z‖ ≤ ε / 3 :=
        mollify_time_uniform_approx ha₁_pos ha₁_lt_a₀ ha₀_le_b₀ hb₀_lt_b₁ hb₁_lt_T
          hδ_a₀ hδ_b₀ hδ_lt1 (by positivity) hρ_cd.continuous hρ_cs hρ_nonneg hρ_int hρ_zero
          hψ_cd.continuous hψ_t_zero hδ₁ hz
      have hriem : ‖(∑ m : Fin M, η m z.2 • ψ (z.1, s_pt m)) - ∫ s in a₁..b₁, F_val z s‖ ≤
          ε / 3 := by
        have hp := hproj (ContinuousLinearMap.fst ℝ Vec3 (Vec3 × VelGrad3)) norm_fst_le
        have hR : hstep • ∑ m : Fin M, F_val z (s_pt m) =
            ∑ m : Fin M, η m z.2 • ψ (z.1, s_pt m) := by
          simp [F_val, η, Finset.smul_sum, smul_smul]
        simpa only [ContinuousLinearMap.coe_fst', F_all, hR] using hp
      have htri : (∑ m : Fin M, η m z.2 • ψ (z.1, s_pt m)) - ψ z =
          ((∑ m : Fin M, η m z.2 • ψ (z.1, s_pt m)) - ∫ s in a₁..b₁, F_val z s) +
            ((∫ s in a₁..b₁, F_val z s) - ψ z) := by abel
      rw [htri]; exact (norm_add_le _ _).trans (by linarith)
    · have hdt_zero : ∀ w : Spacetime3, w.2 ∉ Set.Icc a₀ b₀ → timeDerivSpacetime ψ w = 0 := by
        intro w hw; rw [timeDerivSpacetime_apply]
        have hnhd : (fun s ↦ ψ (w.1, s)) =ᶠ[𝓝 w.2] 0 := by
          filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hw] with s hs
          exact hψ_t_zero (w.1, s) hs
        rw [hnhd.deriv_eq]; simp
      have hmol : ‖(∫ s in a₁..b₁, F_dt z s) - timeDerivSpacetime ψ z‖ ≤ ε / 3 := by
        rw [mollify_dt_ibp hρ_cd hψ_cd hψ_dt_cd ha₁_lt_a₀ hb₀_lt_b₁ hψ_t_zero z]
        exact mollify_time_uniform_approx ha₁_pos ha₁_lt_a₀ ha₀_le_b₀ hb₀_lt_b₁ hb₁_lt_T
          hδ_a₀ hδ_b₀ hδ_lt2 (by positivity) hρ_cd.continuous hρ_cs hρ_nonneg hρ_int hρ_zero
          hψ_dt_cd.continuous hdt_zero hδ₂ hz
      have hriem : ‖(∑ m : Fin M, deriv (η m) z.2 • ψ (z.1, s_pt m)) -
          ∫ s in a₁..b₁, F_dt z s‖ ≤ ε / 3 := by
        let L : Vec3 × Vec3 × VelGrad3 →L[ℝ] Vec3 :=
          (ContinuousLinearMap.fst ℝ Vec3 VelGrad3).comp
            (ContinuousLinearMap.snd ℝ Vec3 (Vec3 × VelGrad3))
        have hp := hproj L (fun p ↦ (norm_fst_le p.2).trans (norm_snd_le p))
        have hR : hstep • ∑ m : Fin M, F_dt z (s_pt m) =
            ∑ m : Fin M, deriv (η m) z.2 • ψ (z.1, s_pt m) := by
          simp [F_dt, hη_deriv, Finset.smul_sum, smul_smul]
        simpa only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', F_all, hR] using hp
      have htri : (∑ m : Fin M, deriv (η m) z.2 • ψ (z.1, s_pt m)) - timeDerivSpacetime ψ z =
          ((∑ m : Fin M, deriv (η m) z.2 • ψ (z.1, s_pt m)) - ∫ s in a₁..b₁, F_dt z s) +
            ((∫ s in a₁..b₁, F_dt z s) - timeDerivSpacetime ψ z) := by abel
      rw [htri]; exact (norm_add_le _ _).trans (by linarith)
    · have hgr_zero : ∀ w : Spacetime3, w.2 ∉ Set.Icc a₀ b₀ → spatialVelGrad ψ w i j = 0 := by
        intro w hw; rw [spatialVelGrad_apply]
        have h0 : (fun x ↦ ψ (x, w.2) i) = 0 := funext fun x ↦ by simp [hψ_t_zero (x, w.2) hw]
        rw [h0]; simp
      have hmol : |(∫ s in a₁..b₁, F_grad i j z s) - spatialVelGrad ψ z i j| ≤ ε / 3 := by
        have := mollify_time_uniform_approx ha₁_pos ha₁_lt_a₀ ha₀_le_b₀ hb₀_lt_b₁ hb₁_lt_T
          hδ_a₀ hδ_b₀ (hδ_ltg i j) (by positivity) hρ_cd.continuous hρ_cs hρ_nonneg hρ_int hρ_zero
          (hψ_grad_cd i j).continuous hgr_zero (hδg i j) hz
        simpa [F_grad, smul_eq_mul, Real.norm_eq_abs] using this
      have hriem : |(∑ m : Fin M, η m z.2 * spatialVelGrad ψ (z.1, s_pt m) i j) -
          ∫ s in a₁..b₁, F_grad i j z s| ≤ ε / 3 := by
        let L : Vec3 × Vec3 × VelGrad3 →L[ℝ] ℝ :=
          ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.proj i)).comp
            ((ContinuousLinearMap.snd ℝ Vec3 VelGrad3).comp
              (ContinuousLinearMap.snd ℝ Vec3 (Vec3 × VelGrad3)))
        have hp := hproj L fun p ↦
          (((norm_le_pi_norm (p.2.2 i) j).trans (norm_le_pi_norm p.2.2 i)).trans
            (norm_snd_le p.2)).trans (norm_snd_le p)
        have hR : hstep * ∑ m : Fin M, F_grad i j z (s_pt m) =
            ∑ m : Fin M, η m z.2 * spatialVelGrad ψ (z.1, s_pt m) i j := by
          simp [F_grad, η, Finset.mul_sum, mul_assoc]
        simpa only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
          ContinuousLinearMap.proj_apply, F_all, smul_eq_mul, hR, Real.norm_eq_abs] using hp
      have htri : (∑ m : Fin M, η m z.2 * spatialVelGrad ψ (z.1, s_pt m) i j) -
            spatialVelGrad ψ z i j =
          ((∑ m : Fin M, η m z.2 * spatialVelGrad ψ (z.1, s_pt m) i j) -
            ∫ s in a₁..b₁, F_grad i j z s) +
          ((∫ s in a₁..b₁, F_grad i j z s) - spatialVelGrad ψ z i j) := by ring
      rw [htri]; exact (abs_add_le _ _).trans (by linarith)

/-- **Separated space-time solenoidal test approximation**: given a solenoidal basis $e_k$ with
$C^1$-density on balls and any smooth compactly supported solenoidal test field $\psi$ on
$\mathbb{R}^3 \times (0, T)$, there is a fixed radius $R = N + 1$ such that for every
$\varepsilon > 0$, $\psi$ is approximated within $\varepsilon$ in $C^1$ (value, time derivative,
and spatial gradient) by a finite separated linear combination
$\Psi(x, t) = \sum_{j, k} a_{j, k} \eta_j(t) e_k(x)$ vanishing outside $B_R \times (0, T)$. -/
theorem exists_separated_approx_of_isSolenoidalTestOnSlab
    {e : ℕ → Vec3 → Vec3}
    (he_prop : ∀ k, ContDiff ℝ ∞ (e k) ∧ HasCompactSupport (e k) ∧ ∀ x, spatialDiv (e k) x = 0)
    (he_dense : ∀ (N : ℕ) (w : Vec3 → Vec3), ContDiff ℝ ∞ w → HasCompactSupport w →
      tsupport w ⊆ unitBall ((N : ℝ) + 1) → (∀ x, spatialDiv w x = 0) →
      ∀ ε : ℝ, 0 < ε → ∃ (K : ℕ) (a : Fin K → ℝ),
        (∀ x, x ∉ unitBall ((N : ℝ) + 1) → ∑ k : Fin K, a k • e k x = 0) ∧
        (∀ x, ‖(∑ k : Fin K, a k • e k x) - w x‖ ≤ ε) ∧
        (∀ x i j, |∇ (fun y ↦ (∑ k : Fin K, a k • e k y) i) x j - ∇ (fun y ↦ w y i) x j| ≤ ε))
    {T : ℝ} {ψ : Spacetime3 → Vec3} (hψ : IsSolenoidalTestOnSlab 0 T ψ) :
    ∃ N : ℕ, tsupport ψ ⊆ unitBall ((N : ℝ) + 1) ×ˢ Set.Ioo 0 T ∧
      ∀ ε : ℝ, 0 < ε → ∃ (M K : ℕ) (η : Fin M → ℝ → ℝ) (a : Fin M → Fin K → ℝ),
        (∀ m, ContDiff ℝ ∞ (η m) ∧ HasCompactSupport (η m) ∧ tsupport (η m) ⊆ Set.Ioo 0 T) ∧
        (let Ψ : Spacetime3 → Vec3 := fun z ↦
          ∑ m : Fin M, η m z.2 • ∑ k : Fin K, a m k • e k z.1
        (∀ z, z ∉ unitBall ((N : ℝ) + 1) ×ˢ Set.Ioo 0 T → Ψ z = 0) ∧
        (∀ z, ‖Ψ z - ψ z‖ ≤ ε) ∧
        (∀ z, ‖timeDerivSpacetime Ψ z - timeDerivSpacetime ψ z‖ ≤ ε) ∧
        (∀ z i j, |spatialVelGrad Ψ z i j - spatialVelGrad ψ z i j| ≤ ε)) := by
  classical
  obtain ⟨hψ_cd, hψ_cs, hψ_sub, hψ_div⟩ := isSolenoidalTestOnSlab_iff.mp hψ
  obtain ⟨R, hR⟩ := (hψ_cs.isCompact.image continuous_fst).isBounded.subset_ball (0 : Vec3)
  let N : ℕ := ⌈max R 0⌉₊
  have htsupp_x : ∀ z ∈ tsupport ψ, z.1 ∈ unitBall ((N : ℝ) + 1) := fun z hz ↦ by
    have h1 : z.1 ∈ ball (0 : Vec3) R := hR ⟨z, hz, rfl⟩
    have h2 : max R 0 ≤ N := Nat.le_ceil _
    rw [mem_unitBall_iff]
    exact (mem_ball_zero_iff.mp h1).trans_le (by linarith [le_max_left R 0])
  have htsupp_box : tsupport ψ ⊆ unitBall ((N : ℝ) + 1) ×ˢ Set.Ioo 0 T := fun z hz ↦
    ⟨htsupp_x z hz, (hψ_sub hz).2⟩
  refine ⟨N, htsupp_box, fun ε hε ↦ ?_⟩
  by_cases hne : (tsupport ψ).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hψ0 : ψ = 0 := funext fun z ↦ image_eq_zero_of_notMem_tsupport (hne ▸ Set.notMem_empty z)
    refine ⟨0, 0, Fin.elim0, Fin.elim0, fun m ↦ m.elim0, ?_, ?_, ?_, ?_⟩
    · intro z _; simp
    · intro z; simp [hψ0, hε.le]
    · intro z; simp [timeDerivSpacetime_apply, hψ0, hε.le]
    · intro z i j; simp [spatialVelGrad_apply, hψ0, hε.le]
  obtain ⟨M, s_pt, η, C, hM_pos, hC_pos, hη_prop, hη_bdd, hriem⟩ :=
    exists_time_riemann_approx (N := N) hψ_cd hψ_cs hψ_sub hne hε
  let ε_sp : ℝ := (ε / 3) / ((M : ℝ) * C)
  have hM_real : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hε_sp_pos : 0 < ε_sp := div_pos (by positivity) (mul_pos hM_real hC_pos)
  have hMC_mul : (M : ℝ) * (C * ε_sp) = ε / 3 := by
    dsimp only [ε_sp]; field_simp [hM_real.ne', hC_pos.ne']
  have hslice_approx : ∀ m : Fin M, ∃ (Km : ℕ) (am : Fin Km → ℝ),
      (∀ x, x ∉ unitBall ((N : ℝ) + 1) → ∑ k : Fin Km, am k • e k x = 0) ∧
      (∀ x, ‖(∑ k : Fin Km, am k • e k x) - ψ (x, s_pt m)‖ ≤ ε_sp) ∧
      (∀ x i j, |∇ (fun y ↦ (∑ k : Fin Km, am k • e k y) i) x j -
          spatialVelGrad ψ (x, s_pt m) i j| ≤ ε_sp) := fun m ↦ by
    have hsl_cd : ContDiff ℝ ∞ (fun x ↦ ψ (x, s_pt m)) :=
      hψ_cd.comp (contDiff_id.prodMk contDiff_const)
    have hsl_sub : tsupport (fun x ↦ ψ (x, s_pt m)) ⊆ unitBall ((N : ℝ) + 1) := by
      intro x hx
      have hmem : (x, s_pt m) ∈ tsupport ψ := by
        by_contra hnot
        have h0 := notMem_tsupport_iff_eventuallyEq.mp hnot
        have h1 : (fun y ↦ ψ (y, s_pt m)) =ᶠ[𝓝 x] 0 :=
          (continuous_id.prodMk continuous_const).continuousAt.eventually h0
        exact notMem_tsupport_iff_eventuallyEq.mpr h1 hx
      exact htsupp_x (x, s_pt m) hmem
    have hsl_cs : HasCompactSupport (fun x ↦ ψ (x, s_pt m)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ((N : ℝ) + 1))
        fun x hx ↦ mem_closedBall_zero_iff.mpr
          (mem_unitBall_iff.mp (hsl_sub (subset_tsupport _ hx))).le
    exact he_dense N (fun x ↦ ψ (x, s_pt m)) hsl_cd hsl_cs hsl_sub (fun x ↦ hψ_div (x, s_pt m))
      ε_sp hε_sp_pos
  choose Km am ham_supp ham_val ham_grad using hslice_approx
  let K : ℕ := Finset.univ.sup Km
  let a : Fin M → Fin K → ℝ := fun m k ↦
    if hk : k.1 < Km m then am m ⟨k.1, hk⟩ else 0
  let g_m : Fin M → Vec3 → Vec3 := fun m x ↦ ∑ k : Fin (Km m), am m k • e k x
  have ha_eq : ∀ (m : Fin M) (x : Vec3),
      ∑ k : Fin K, a m k • e k x = g_m m x := fun m x ↦ by
    have hle : Km m ≤ K := Finset.le_sup (f := Km) (Finset.mem_univ m)
    let f : ℕ → Vec3 := fun k ↦ if hk : k < Km m then am m ⟨k, hk⟩ • e k x else 0
    have h1 : ∑ k : Fin K, a m k • e k x = ∑ k ∈ Finset.range K, f k := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ by dsimp only [a, f]; split_ifs <;> simp
    have h2 : g_m m x = ∑ k ∈ Finset.range (Km m), f k := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ by dsimp only [f]; simp [k.2]
    rw [h1, h2]
    symm
    refine Finset.sum_subset (Finset.range_mono hle) fun k _ hk ↦ ?_
    rw [Finset.mem_range] at hk; simp [f, hk]
  have hΨ_eq : (fun w : Spacetime3 ↦ ∑ m : Fin M, η m w.2 • ∑ k : Fin K, a m k • e k w.1) =
      fun w : Spacetime3 ↦ ∑ m : Fin M, η m w.2 • g_m m w.1 :=
    funext fun w ↦ Finset.sum_congr rfl fun m _ ↦ by rw [ha_eq m w.1]
  let Kbox : Set Spacetime3 := closedBall (0 : Vec3) ((N : ℝ) + 1) ×ˢ Set.Icc 0 T
  refine ⟨M, K, η, a, hη_prop, ?_, ?_, ?_, ?_⟩
  · -- Support check
    intro z hz
    dsimp only
    rw [Set.mem_prod, not_and_or] at hz
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rcases hz with hx | ht
    · rw [ha_eq m z.1]; dsimp only [g_m]; rw [ham_supp m z.1 hx, smul_zero]
    · rw [image_eq_zero_of_notMem_tsupport fun hm ↦ ht ((hη_prop m).2.2 hm), zero_smul]
  · -- Value approximation
    intro z
    dsimp only
    rw [congr_fun hΨ_eq z]
    by_cases hz : z ∈ Kbox
    · have h1 : ‖(∑ m : Fin M, η m z.2 • g_m m z.1) -
          ∑ m : Fin M, η m z.2 • ψ (z.1, s_pt m)‖ ≤ ε / 3 :=
        (norm_sum_weighted_diff_le hC_pos.le (fun m ↦ (hη_bdd m z.2).1)
          (fun m ↦ ham_val m z.1)).trans_eq hMC_mul
      have h2 := (hriem z hz).1
      have htri : (∑ m : Fin M, η m z.2 • g_m m z.1) - ψ z =
          ((∑ m : Fin M, η m z.2 • g_m m z.1) - ∑ m : Fin M, η m z.2 • ψ (z.1, s_pt m)) +
            ((∑ m : Fin M, η m z.2 • ψ (z.1, s_pt m)) - ψ z) := by abel
      rw [htri]; exact (norm_add_le _ _).trans (by linarith)
    · have hz_out : z ∉ unitBall ((N : ℝ) + 1) ×ˢ Set.Ioo 0 T := fun hm ↦
        hz ⟨mem_closedBall_zero_iff.mpr (mem_unitBall_iff.mp hm.1).le, Ioo_subset_Icc_self hm.2⟩
      have hψz : ψ z = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hz_out (htsupp_box hm)
      have hΨz : ∑ m : Fin M, η m z.2 • g_m m z.1 = 0 := by
        rw [Set.mem_prod, not_and_or] at hz_out
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        rcases hz_out with hx | ht
        · dsimp only [g_m]; rw [ham_supp m z.1 hx, smul_zero]
        · rw [image_eq_zero_of_notMem_tsupport fun hm ↦ ht ((hη_prop m).2.2 hm), zero_smul]
      rw [hΨz, hψz, sub_self, norm_zero]; exact hε.le
  · -- Time derivative approximation
    intro z
    rw [hΨ_eq]
    have hdt_Ψ : timeDerivSpacetime (fun w : Spacetime3 ↦ ∑ m : Fin M, η m w.2 • g_m m w.1) z =
        ∑ m : Fin M, deriv (η m) z.2 • g_m m z.1 := by
      rw [timeDerivSpacetime_apply]
      exact (HasDerivAt.fun_sum fun m _ ↦
        (((hη_prop m).1.differentiable (by simp) z.2).hasDerivAt).smul_const (g_m m z.1)).deriv
    rw [hdt_Ψ]
    by_cases hz : z ∈ Kbox
    · have h1 : ‖(∑ m : Fin M, deriv (η m) z.2 • g_m m z.1) -
          ∑ m : Fin M, deriv (η m) z.2 • ψ (z.1, s_pt m)‖ ≤ ε / 3 :=
        (norm_sum_weighted_diff_le hC_pos.le (fun m ↦ (hη_bdd m z.2).2)
          (fun m ↦ ham_val m z.1)).trans_eq hMC_mul
      have h2 := (hriem z hz).2.1
      have htri : (∑ m : Fin M, deriv (η m) z.2 • g_m m z.1) - timeDerivSpacetime ψ z =
          ((∑ m : Fin M, deriv (η m) z.2 • g_m m z.1) -
            ∑ m : Fin M, deriv (η m) z.2 • ψ (z.1, s_pt m)) +
          ((∑ m : Fin M, deriv (η m) z.2 • ψ (z.1, s_pt m)) - timeDerivSpacetime ψ z) := by abel
      rw [htri]; exact (norm_add_le _ _).trans (by linarith)
    · have hz_out : z ∉ unitBall ((N : ℝ) + 1) ×ˢ Set.Ioo 0 T := fun hm ↦
        hz ⟨mem_closedBall_zero_iff.mpr (mem_unitBall_iff.mp hm.1).le, Ioo_subset_Icc_self hm.2⟩
      have hdt_ψ0 : timeDerivSpacetime ψ z = 0 := by
        rw [timeDerivSpacetime_apply]
        have hnot : z ∉ tsupport ψ := fun hm ↦ hz_out (htsupp_box hm)
        have hnhd : (fun s ↦ ψ (z.1, s)) =ᶠ[𝓝 z.2] 0 :=
          ((continuous_const.prodMk continuous_id).continuousAt.eventually
            (notMem_tsupport_iff_eventuallyEq.mp hnot))
        rw [hnhd.deriv_eq]; simp
      have hsum0 : ∑ m : Fin M, deriv (η m) z.2 • g_m m z.1 = 0 := by
        rw [Set.mem_prod, not_and_or] at hz_out
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        rcases hz_out with hx | ht
        · dsimp only [g_m]; rw [ham_supp m z.1 hx, smul_zero]
        · have hnot : z.2 ∉ tsupport (η m) := fun hm ↦ ht ((hη_prop m).2.2 hm)
          rw [(notMem_tsupport_iff_eventuallyEq.mp hnot).deriv_eq]; simp
      rw [hsum0, hdt_ψ0, sub_self, norm_zero]; exact hε.le
  · -- Spatial velocity gradient approximation
    intro z i j
    rw [hΨ_eq]
    have hgm_cd : ∀ m, ContDiff ℝ ∞ (g_m m) := fun m ↦
      contDiff_finset_sum_smul_aux Finset.univ (am m) (fun k : Fin (Km m) ↦ e k.1)
        fun k _ ↦ (he_prop k).1
    rw [spatialVelGrad_separated_sum hgm_cd z i j]
    by_cases hz : z ∈ Kbox
    · have h1 : |(∑ m : Fin M, η m z.2 * ∇ (fun y ↦ g_m m y i) z.1 j) -
          ∑ m : Fin M, η m z.2 * spatialVelGrad ψ (z.1, s_pt m) i j| ≤ ε / 3 := by
        have := norm_sum_weighted_diff_le (E := ℝ) hC_pos.le
          (w := fun m ↦ η m z.2)
          (u := fun m ↦ ∇ (fun y ↦ g_m m y i) z.1 j)
          (v := fun m ↦ spatialVelGrad ψ (z.1, s_pt m) i j)
          (fun m ↦ (hη_bdd m z.2).1)
          (fun m ↦ by simpa only [g_m, Real.norm_eq_abs] using ham_grad m z.1 i j)
        simpa [smul_eq_mul, Real.norm_eq_abs, hMC_mul] using this
      have h2 := (hriem z hz).2.2 i j
      have htri : (∑ m : Fin M, η m z.2 * ∇ (fun y ↦ g_m m y i) z.1 j) - spatialVelGrad ψ z i j =
          ((∑ m : Fin M, η m z.2 * ∇ (fun y ↦ g_m m y i) z.1 j) -
            ∑ m : Fin M, η m z.2 * spatialVelGrad ψ (z.1, s_pt m) i j) +
          ((∑ m : Fin M, η m z.2 * spatialVelGrad ψ (z.1, s_pt m) i j) -
            spatialVelGrad ψ z i j) := by ring
      rw [htri]; exact (abs_add_le _ _).trans (by linarith)
    · have hz_out : z ∉ unitBall ((N : ℝ) + 1) ×ˢ Set.Ioo 0 T := fun hm ↦
        hz ⟨mem_closedBall_zero_iff.mpr (mem_unitBall_iff.mp hm.1).le, Ioo_subset_Icc_self hm.2⟩
      have hgr_ψ0 : spatialVelGrad ψ z i j = 0 := by
        rw [spatialVelGrad_apply, ← fderiv_coord_single_eq_gradient_aux]
        have hnot : z ∉ tsupport ψ := fun hm ↦ hz_out (htsupp_box hm)
        have hnhd : (fun x ↦ ψ (x, z.2) i) =ᶠ[𝓝 z.1] 0 :=
          ((continuous_id.prodMk continuous_const).continuousAt.eventually
            (notMem_tsupport_iff_eventuallyEq.mp hnot)).mono fun x hx ↦
              congr_arg (fun v : Vec3 ↦ v i) hx
        rw [hnhd.fderiv_eq]; simp
      have hsum0 : ∑ m : Fin M, η m z.2 * ∇ (fun y ↦ g_m m y i) z.1 j = 0 := by
        rw [Set.mem_prod, not_and_or] at hz
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        rcases hz with hx | ht
        · have hgm_nhd : (fun y ↦ g_m m y i) =ᶠ[𝓝 z.1] 0 := by
            filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
            have hy_out : y ∉ unitBall ((N : ℝ) + 1) := fun hm ↦
              hy (mem_closedBall_zero_iff.mpr (mem_unitBall_iff.mp hm).le)
            simp [g_m, ham_supp m y hy_out]
          rw [← fderiv_coord_single_eq_gradient_aux, hgm_nhd.fderiv_eq]; simp
        · have ht_out : z.2 ∉ Set.Ioo 0 T := fun hm ↦ ht (Ioo_subset_Icc_self hm)
          rw [image_eq_zero_of_notMem_tsupport fun hm ↦ ht_out ((hη_prop m).2.2 hm), zero_mul]
      rw [hsum0, hgr_ψ0, sub_self, abs_zero]; exact hε.le

end IncompressibleNavierStokes

end
