module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpBandNash

/-!
# Shifted-Time Carlen–Kusuoka–Stroock Iteration for Tilted Band Semigroups

This file iterates the truncated-band Nash inequality along shifted time slices to prove the
$L^2 \to L^{2^K}$ bound (`ProbabilityTheory.exists_tilted_band_l2_to_lpow_le`) for the tilted
tilted band semigroup $u_\varepsilon(t, x) = e^{\psi(x)} P_t^{K_{\varepsilon, R}}(e^{-\psi} f)(x)$
with constants independent of $\varepsilon$, $R$, $\psi$, $f$, and $K$.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BigOperators

@[expose] public section

namespace ProbabilityTheory

section TiltedCKS

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Pure real-variable power-law ODE decay helper used in the CKS doubling step: if $g > 0$
is antitone, continuous, and satisfies $g'(s) \le -\frac{3 e^{-c\tau}}{8 C_B}
g(s)/\Phi(r'(s))$ on $[s_{\mathrm{mid}}, s_{\mathrm{prev}} + \tau]$ with
$r'(s) = (4 C_B S^2 / g(s))^{1/d}$, then $e^{c\tau} g(s_{\mathrm{prev}} + \tau)$ obeys
the uniform scale-inverse upper bound. -/
private lemma ode_decay_from_nash_deriv {d : ℕ} {β : ℝ≥0∞} {α C_B R c s_prev τ S : ℝ}
    (hd : (0 : ℝ) < (d : ℝ)) (hα₀ : 0 < α) (hα₂ : α ≤ 2) (hC_B : 0 < C_B) (hR : 0 < R)
    (hc : 0 ≤ c) (hs_prev : 0 ≤ s_prev) (hτ : 0 < τ) (hS_pos : 0 < S)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Ici 0)) (hg_anti : AntitoneOn g (Ici 0))
    (hg_nn : ∀ r ≥ 0, 0 ≤ g r) (hg_pos_on : ∀ r ∈ Icc s_prev (s_prev + τ), 0 < g r)
    (hD_nash_on : ∀ s ∈ Icc (s_prev + τ / 2) (s_prev + τ),
      ∃ D : ℝ, HasDerivAt g D s ∧
        D ≤ -(3 * Real.exp (-(c * τ)) / (8 * C_B)) * g s /
          stableLikeScale β α ((4 * C_B * S ^ 2 / g s) ^ ((d : ℝ)⁻¹))) :
    Real.exp (c * τ) * g (s_prev + τ) ≤
      (4 * C_B * max 1 (max ((32 * C_B * (d : ℝ) / (3 * α)) ^ ((d : ℝ) / α))
        ((32 * C_B * (d : ℝ) / 6) ^ ((d : ℝ) / 2)))) *
      Real.exp ((1 + (d : ℝ) / α) * c * τ) *
      (stableLikeScaleInv β α τ ^ (-(d : ℝ)) + R ^ (-(d : ℝ))) * S ^ 2 := by
  let s_mid : ℝ := s_prev + τ / 2
  have hs_mid_mem : s_mid ∈ Icc s_prev (s_prev + τ) :=
    ⟨by dsimp only [s_mid]; linarith, by dsimp only [s_mid]; linarith⟩
  let C_step : ℝ := 4 * C_B * max 1 (max ((32 * C_B * (d : ℝ) / (3 * α)) ^ ((d : ℝ) / α))
    ((32 * C_B * (d : ℝ) / 6) ^ ((d : ℝ) / 2)))
  have hC_step_ge1 : 4 * C_B ≤ C_step := by
    dsimp only [C_step]
    have h1 : (1 : ℝ) ≤ max 1 (max ((32 * C_B * (d : ℝ) / (3 * α)) ^ ((d : ℝ) / α))
      ((32 * C_B * (d : ℝ) / 6) ^ ((d : ℝ) / 2))) := le_max_left _ _
    nlinarith
  have hC_step_pos : 0 < C_step := lt_of_lt_of_le (by positivity) hC_step_ge1
  let r' : ℝ → ℝ := fun s ↦ (4 * C_B * S ^ 2 / g s) ^ ((d : ℝ)⁻¹)
  have hr'_pos : ∀ s ∈ Icc s_prev (s_prev + τ), 0 < r' s := fun s hs ↦
    Real.rpow_pos_of_pos (div_pos (by positivity) (hg_pos_on s hs)) _
  have hr'_mono : ∀ s₁ ∈ Icc s_prev (s_prev + τ), ∀ s₂ ∈ Icc s_prev (s_prev + τ),
      s₁ ≤ s₂ → r' s₁ ≤ r' s₂ := fun s₁ hs₁ s₂ hs₂ hle ↦ by
    dsimp only [r']
    refine Real.rpow_le_rpow (div_nonneg (by positivity) (hg_pos_on s₁ hs₁).le) ?_
      (inv_nonneg.mpr hd.le)
    exact div_le_div_of_nonneg_left (by positivity) (hg_pos_on s₂ hs₂)
      (hg_anti (hs_prev.trans hs₁.1) (hs_prev.trans hs₂.1) hle)
  have hpow_ode : ∀ {a b p_exp : ℝ}, s_mid ≤ a → a < b → b ≤ s_prev + τ → 0 < p_exp →
      (∀ s ∈ Icc a b, stableLikeScale β α (r' s) = r' s ^ p_exp) →
      g b ≤ 4 * C_B * (8 * C_B * (d : ℝ) / (3 * p_exp * (b - a))) ^ ((d : ℝ) / p_exp) *
        Real.exp (((d : ℝ) / p_exp) * (c * τ)) * S ^ 2 :=
    fun {a b p_exp} ha hab hb hp_pos hΦ_on ↦ by
      let θ : ℝ := p_exp / (d : ℝ)
      have hθ : 0 < θ := div_pos hp_pos hd
      let κ_o : ℝ := (3 * Real.exp (-(c * τ)) / (8 * C_B)) * (4 * C_B * S ^ 2) ^ (-θ)
      have hκ_o : 0 < κ_o := by dsimp only [κ_o]; positivity
      have hdiff : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s < t →
          κ_o * g t ^ (1 + θ) * (t - s) ≤ g s - g t := fun s hs t ht hst ↦ by
        have hsub_st : Icc s t ⊆ Icc s_mid (s_prev + τ) := fun q hq ↦
          ⟨ha.trans (hs.1.trans hq.1), (hq.2.trans ht.2).trans hb⟩
        have hcont_st : ContinuousOn g (Icc s t) :=
          hg_cont.mono fun q hq ↦ hs_prev.trans (hs_mid_mem.1.trans (hsub_st hq).1)
        have hderiv_st : ∀ q ∈ Ioo s t, HasDerivAt g (deriv g q) q := fun q hq ↦ by
          obtain ⟨D, hD, _⟩ := hD_nash_on q (hsub_st ⟨hq.1.le, hq.2.le⟩)
          rwa [hD.deriv]
        obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope g (deriv g) hst hcont_st hderiv_st
        have hξ_ab : ξ ∈ Icc a b := ⟨hs.1.trans hξ.1.le, hξ.2.le.trans ht.2⟩
        have hξ_mid : ξ ∈ Icc s_mid (s_prev + τ) := ⟨ha.trans hξ_ab.1, hξ_ab.2.trans hb⟩
        have hξ_full : ξ ∈ Icc s_prev (s_prev + τ) := ⟨hs_mid_mem.1.trans hξ_mid.1, hξ_mid.2⟩
        obtain ⟨D, hD, hD_le⟩ := hD_nash_on ξ hξ_mid
        rw [hD.deriv] at hmv
        have hΦ_ξ := hΦ_on ξ hξ_ab
        have hrpow_ξ : g ξ / stableLikeScale β α (r' ξ) =
            (4 * C_B * S ^ 2) ^ (-θ) * g ξ ^ (1 + θ) := by
          rw [hΦ_ξ]; dsimp only [r', θ]
          have hgξ : 0 < g ξ := hg_pos_on ξ hξ_full
          have h4CS : 0 < 4 * C_B * S ^ 2 := by positivity
          rw [← Real.rpow_mul (div_nonneg h4CS.le hgξ.le),
            show (d : ℝ)⁻¹ * p_exp = p_exp / (d : ℝ) by ring,
            Real.div_rpow h4CS.le hgξ.le, div_div_eq_mul_div,
            show g ξ * g ξ ^ (p_exp / (d : ℝ)) / (4 * C_B * S ^ 2) ^ (p_exp / (d : ℝ)) =
              ((4 * C_B * S ^ 2) ^ (p_exp / (d : ℝ)))⁻¹ * (g ξ * g ξ ^ (p_exp / (d : ℝ))) by
                ring,
            ← Real.rpow_neg h4CS.le, Real.rpow_add hgξ, Real.rpow_one]
        have hgt_le_gξ : g t ≤ g ξ :=
          hg_anti (hs_prev.trans hξ_full.1) (hs_prev.trans (hs_mid_mem.1.trans (ha.trans ht.1)))
            hξ.2.le
        have hpow_mono : g t ^ (1 + θ) ≤ g ξ ^ (1 + θ) :=
          Real.rpow_le_rpow (hg_nn t (hs_prev.trans (hs_mid_mem.1.trans (ha.trans ht.1))))
            hgt_le_gξ (by positivity)
        have hD_le' : D ≤ -(κ_o * g t ^ (1 + θ)) := by
          have h1 : -(3 * Real.exp (-(c * τ)) / (8 * C_B)) * g ξ /
              stableLikeScale β α (r' ξ) = -(κ_o * g ξ ^ (1 + θ)) := by
            rw [neg_mul, neg_div, mul_div_assoc, hrpow_ξ]; dsimp only [κ_o]; ring
          rw [h1] at hD_le
          have h2 := mul_le_mul_of_nonneg_left hpow_mono hκ_o.le
          linarith only [hD_le, h2]
        have hts : 0 < t - s := sub_pos.mpr hst
        have hmul := mul_le_mul_of_nonneg_right hD_le' hts.le
        have heq_mv : D * (t - s) = g t - g s := by rw [hmv, div_mul_cancel₀ _ hts.ne']
        linarith only [hmul, heq_mv]
      have hsub_ab : Icc a b ⊆ Ici 0 := fun q hq ↦
        hs_prev.trans (hs_mid_mem.1.trans (ha.trans hq.1))
      have hode := discrete_power_decay_le hab hκ_o hθ
        (hg_cont.mono hsub_ab) (hg_anti.mono hsub_ab) (fun q hq ↦ hg_nn q (hsub_ab hq)) hdiff
      refine hode.trans_eq ?_
      have h4CS : 0 < 4 * C_B * S ^ 2 := by positivity
      have hba : 0 < b - a := sub_pos.mpr hab
      have hinv_θ : -1 / θ = -((d : ℝ) / p_exp) := by
        dsimp only [θ]; field_simp [hd.ne', hp_pos.ne']
      have hprod_eq : κ_o * θ * (b - a) =
          (4 * C_B * S ^ 2) ^ (-θ) *
            (Real.exp (-(c * τ)) * (3 * p_exp * (b - a) / (8 * C_B * (d : ℝ)))) := by
        dsimp only [κ_o, θ]; field_simp [hC_B.ne', hd.ne']
      rw [hprod_eq, hinv_θ, Real.mul_rpow (Real.rpow_nonneg h4CS.le _) (by positivity),
        Real.mul_rpow (Real.exp_pos _).le (by positivity),
        ← Real.rpow_mul h4CS.le,
        show -θ * -((d : ℝ) / p_exp) = 1 by dsimp only [θ]; field_simp [hd.ne', hp_pos.ne'],
        Real.rpow_one, ← Real.exp_mul,
        show -(c * τ) * -((d : ℝ) / p_exp) = ((d : ℝ) / p_exp) * (c * τ) by ring,
        Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
      ring
  let s_q : ℝ := s_mid + τ / 4
  have hsm_sq : s_mid < s_q := by dsimp only [s_q]; linarith
  have hsq_end : s_q < s_prev + τ := by dsimp only [s_q, s_mid]; linarith
  have hsq_mem : s_q ∈ Icc s_prev (s_prev + τ) :=
    ⟨by dsimp only [s_q, s_mid]; linarith, hsq_end.le⟩
  by_cases hcase_q : r' s_q ≤ 1 ∨ β = 0
  · have hΦ_on : ∀ s ∈ Icc s_mid s_q, stableLikeScale β α (r' s) = r' s ^ α := fun s hs ↦ by
      have hs_full : s ∈ Icc s_prev (s_prev + τ) :=
        ⟨hs_mid_mem.1.trans hs.1, hs.2.trans hsq_end.le⟩
      rcases hcase_q with hq1 | hβ₀
      · exact stableLikeScale_of_mem_Ioc β α ⟨hr'_pos s hs_full,
          (hr'_mono s hs_full s_q hsq_mem hs.2).trans hq1⟩
      · rw [hβ₀, stableLikeScale_zero_left,
          stableLikeAsymptoticScale_zero_of_pos α (hr'_pos s hs_full)]
    have hgb := hpow_ode le_rfl hsm_sq hsq_end.le hα₀ hΦ_on
    have hlen : s_q - s_mid = τ / 4 := by dsimp only [s_q]; ring
    rw [hlen] at hgb
    have hanti_end : g (s_prev + τ) ≤ g s_q :=
      hg_anti (hs_prev.trans hsq_mem.1) (Set.mem_Ici.mpr (by linarith)) hsq_end.le
    have hsplit_pow : (8 * C_B * (d : ℝ) / (3 * α * (τ / 4))) ^ ((d : ℝ) / α) =
        (32 * C_B * (d : ℝ) / (3 * α)) ^ ((d : ℝ) / α) * τ ^ (-(d : ℝ) / α) := by
      have h1 : 8 * C_B * (d : ℝ) / (3 * α * (τ / 4)) =
          (32 * C_B * (d : ℝ) / (3 * α)) * τ⁻¹ := by field_simp [hα₀.ne', hτ.ne']; ring
      rw [h1, Real.mul_rpow (by positivity) (inv_nonneg.mpr hτ.le),
        Real.inv_rpow hτ.le, ← Real.rpow_neg hτ.le, show -((d : ℝ) / α) = -(d : ℝ) / α by ring]
    rw [hsplit_pow] at hgb
    have hC_ge : 4 * C_B * (32 * C_B * (d : ℝ) / (3 * α)) ^ ((d : ℝ) / α) ≤ C_step := by
      dsimp only [C_step]
      exact mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
    have hτ_le := rpow_neg_div_alpha_le_scaleInv (d := d) β hα₀ hα₂ hτ
    have hτ_le' : τ ^ (-(d : ℝ) / α) ≤
        stableLikeScaleInv β α τ ^ (-(d : ℝ)) + R ^ (-(d : ℝ)) :=
      hτ_le.trans (le_add_of_nonneg_right (Real.rpow_nonneg hR.le _))
    have h1 : Real.exp (c * τ) * g (s_prev + τ) ≤
        (4 * C_B * (32 * C_B * (d : ℝ) / (3 * α)) ^ ((d : ℝ) / α)) *
          Real.exp ((1 + (d : ℝ) / α) * c * τ) * τ ^ (-(d : ℝ) / α) * S ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_left (hanti_end.trans hgb) (Real.exp_pos (c * τ)).le
      refine h2.trans_eq ?_
      rw [show (1 + (d : ℝ) / α) * c * τ = c * τ + ((d : ℝ) / α) * (c * τ) by ring,
        Real.exp_add]; ring
    refine h1.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg S)
    exact mul_le_mul (mul_le_mul_of_nonneg_right hC_ge (Real.exp_pos _).le) hτ_le'
      (Real.rpow_nonneg hτ.le _) (by positivity)
  · push Not at hcase_q
    obtain ⟨hq1, hβ₀⟩ := hcase_q
    have hΦ_on : ∀ s ∈ Icc s_q (s_prev + τ), stableLikeScale β α (r' s) = r' s ^ (2 : ℝ) :=
      fun s hs ↦ by
        have hs_full : s ∈ Icc s_prev (s_prev + τ) := ⟨hsq_mem.1.trans hs.1, hs.2⟩
        have hgt1 : 1 < r' s := hq1.trans_le (hr'_mono s_q hsq_mem s hs_full hs.1)
        rw [stableLikeScale_of_one_lt β α hgt1,
          stableLikeAsymptoticScale_of_ne_zero_of_pos hβ₀ α (hr'_pos s hs_full)]
    have hgb := hpow_ode hsm_sq.le hsq_end le_rfl (by norm_num : (0 : ℝ) < 2) hΦ_on
    have hlen : s_prev + τ - s_q = τ / 4 := by dsimp only [s_q, s_mid]; ring
    rw [hlen] at hgb
    have hsplit_pow : (8 * C_B * (d : ℝ) / (3 * 2 * (τ / 4))) ^ ((d : ℝ) / 2) =
        (32 * C_B * (d : ℝ) / 6) ^ ((d : ℝ) / 2) * τ ^ (-(d : ℝ) / 2) := by
      have h1 : 8 * C_B * (d : ℝ) / (3 * 2 * (τ / 4)) =
          (32 * C_B * (d : ℝ) / 6) * τ⁻¹ := by field_simp [hτ.ne']; ring
      rw [h1, Real.mul_rpow (by positivity) (inv_nonneg.mpr hτ.le),
        Real.inv_rpow hτ.le, ← Real.rpow_neg hτ.le, show -((d : ℝ) / 2) = -(d : ℝ) / 2 by ring]
    rw [hsplit_pow] at hgb
    have hC_ge : 4 * C_B * (32 * C_B * (d : ℝ) / 6) ^ ((d : ℝ) / 2) ≤ C_step := by
      dsimp only [C_step]
      exact mul_le_mul_of_nonneg_left
        ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)
    have hτ_le := rpow_neg_div_two_le_scaleInv (d := d) hβ₀ hα₀ hα₂ hτ
    have hτ_le' : τ ^ (-(d : ℝ) / 2) ≤
        stableLikeScaleInv β α τ ^ (-(d : ℝ)) + R ^ (-(d : ℝ)) :=
      hτ_le.trans (le_add_of_nonneg_right (Real.rpow_nonneg hR.le _))
    have hexp_le : Real.exp ((1 + (d : ℝ) / 2) * c * τ) ≤
        Real.exp ((1 + (d : ℝ) / α) * c * τ) := by
      refine Real.exp_le_exp.mpr ?_
      have hdiv : (d : ℝ) / 2 ≤ (d : ℝ) / α := div_le_div_of_nonneg_left hd.le hα₀ hα₂
      have hct : 0 ≤ c * τ := by positivity
      nlinarith
    have h1 : Real.exp (c * τ) * g (s_prev + τ) ≤
        (4 * C_B * (32 * C_B * (d : ℝ) / 6) ^ ((d : ℝ) / 2)) *
          Real.exp ((1 + (d : ℝ) / 2) * c * τ) * τ ^ (-(d : ℝ) / 2) * S ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_left hgb (Real.exp_pos (c * τ)).le
      refine h2.trans_eq ?_
      rw [show (1 + (d : ℝ) / 2) * c * τ = c * τ + ((d : ℝ) / 2) * (c * τ) by ring,
        Real.exp_add]; ring
    refine h1.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg S)
    exact mul_le_mul (mul_le_mul hC_ge hexp_le (Real.exp_pos _).le hC_step_pos.le) hτ_le'
      (Real.rpow_nonneg hτ.le _) (by positivity)

/-- Pure real-variable exponential-decay helper ensuring that by midpoint $s_{\mathrm{mid}} =
s_{\mathrm{prev}} + \tau/2$ the Nash scale radius $(4 C_B S^2 / g(s_{\mathrm{mid}}))^{1/d}$
exceeds $2 \varepsilon$. -/
private lemma mid_radius_ge_two_eps {d : ℕ} {β : ℝ≥0∞}
    {α C_B c s_prev τ S M_pos L_cut ε : ℝ}
    (hd : (0 : ℝ) < (d : ℝ)) (hα₀ : 0 < α) (hC_B : 0 < C_B) (hc : 0 ≤ c)
    (hs_prev : 0 ≤ s_prev) (hτ : 0 < τ) (hS_pos : 0 < S) (hM_pos : 0 < M_pos)
    (hL_cut : 0 < L_cut) (hcut_lt : Real.exp (-L_cut) * M_pos < 4 * C_B * S ^ 2)
    (hε_pos : 0 < ε) (h2ε_le1 : 2 * ε ≤ 1)
    (h2ε_cut : 2 * ε ≤ (3 * Real.exp (-(c * τ)) * τ / (16 * C_B * L_cut)) ^ α⁻¹)
    {g I E : ℝ → ℝ} (hg_anti : AntitoneOn g (Ici 0))
    (hg_pos_on : ∀ r ∈ Icc s_prev (s_prev + τ), 0 < g r)
    (hg_le_I : ∀ r ∈ Icc s_prev (s_prev + τ), g r ≤ I r)
    (hg_sprev_le : g s_prev ≤ M_pos)
    (hE_nn : ∀ s ∈ Icc s_prev (s_prev + τ / 2), 0 ≤ E s)
    (hg_deriv : ∀ s ∈ Icc s_prev (s_prev + τ / 2),
      ∃ D : ℝ, HasDerivAt g D s ∧ D ≤ -(1 / 2 : ℝ) * Real.exp (-(c * (s - s_prev))) * E s)
    (hnash_on : ∀ s ∈ Icc s_prev (s_prev + τ / 2),
      I s ≤ C_B * (stableLikeScale β α (2 * ε) * E s + (2 * ε) ^ (-(d : ℝ)) * S ^ 2)) :
    2 * ε ≤ (4 * C_B * S ^ 2 / g (s_prev + τ / 2)) ^ ((d : ℝ)⁻¹) := by
  let s_mid : ℝ := s_prev + τ / 2
  have hs_mid_mem : s_mid ∈ Icc s_prev (s_prev + τ) :=
    ⟨by dsimp only [s_mid]; linarith, by dsimp only [s_mid]; linarith⟩
  let r'_mid : ℝ := (4 * C_B * S ^ 2 / g s_mid) ^ ((d : ℝ)⁻¹)
  have hr'_pos : 0 < r'_mid :=
    Real.rpow_pos_of_pos (div_pos (by positivity) (hg_pos_on s_mid hs_mid_mem)) _
  have hr'_pow_d : r'_mid ^ (-(d : ℝ)) = g s_mid / (4 * C_B * S ^ 2) := by
    dsimp only [r'_mid]
    rw [← Real.rpow_mul (div_nonneg (by positivity) (hg_pos_on s_mid hs_mid_mem).le),
      show (d : ℝ)⁻¹ * -(d : ℝ) = -1 by field_simp [hd.ne'], Real.rpow_neg_one, inv_div]
  by_contra hlt
  push Not at hlt
  have hmid_gt : 4 * C_B * S ^ 2 < g s_mid := by
    have h1 : (2 * ε) ^ (-(d : ℝ)) < r'_mid ^ (-(d : ℝ)) :=
      Real.rpow_lt_rpow_of_neg hr'_pos hlt (by linarith)
    rw [hr'_pow_d] at h1
    have h2 : (1 : ℝ) ≤ (2 * ε) ^ (-(d : ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by positivity) h2ε_le1 (by linarith)
    have h3 : 1 < g s_mid / (4 * C_B * S ^ 2) := h2.trans_lt h1
    rwa [one_lt_div (by positivity)] at h3
  let γ : ℝ := 3 * Real.exp (-(c * τ)) / (8 * C_B * stableLikeScale β α (2 * ε))
  have hΦ2ε_pos : 0 < stableLikeScale β α (2 * ε) := stableLikeScale_pos β α (by positivity)
  have hdecay_deriv : ∀ s ∈ Icc s_prev s_mid,
      ∃ D : ℝ, HasDerivAt (fun r ↦ Real.exp (γ * r) * g r) D s ∧ D ≤ 0 := fun s hs ↦ by
    have hs_full : s ∈ Icc s_prev (s_prev + τ) := ⟨hs.1, hs.2.trans hs_mid_mem.2⟩
    have hs_nn : 0 ≤ s := hs_prev.trans hs.1
    obtain ⟨D_g, hDg, hDg_le⟩ := hg_deriv s hs
    have hexp : HasDerivAt (fun r ↦ Real.exp (γ * r)) (γ * Real.exp (γ * s)) s := by
      have h0 : HasDerivAt (fun r ↦ γ * r) γ s := by
        simpa only [mul_one] using (hasDerivAt_id' s).const_mul γ
      simpa only [mul_comm] using h0.exp
    refine ⟨γ * Real.exp (γ * s) * g s + Real.exp (γ * s) * D_g, hexp.mul hDg, ?_⟩
    have hnash := hnash_on s hs
    have hl1_lt : C_B * ((2 * ε) ^ (-(d : ℝ)) * S ^ 2) ≤ (1 / 4 : ℝ) * I s := by
      have h1 : (2 * ε) ^ (-(d : ℝ)) < g s_mid / (4 * C_B * S ^ 2) := by
        rw [← hr'_pow_d]; exact Real.rpow_lt_rpow_of_neg hr'_pos hlt (by linarith)
      have h2 : g s_mid ≤ g s := hg_anti hs_nn (hs_prev.trans hs_mid_mem.1) hs.2
      have h3 : g s ≤ I s := hg_le_I s hs_full
      have h4 : (2 * ε) ^ (-(d : ℝ)) * (4 * C_B * S ^ 2) ≤ I s := by
        have := (lt_div_iff₀ (by positivity)).mp h1; linarith only [this, h2, h3]
      linarith only [h4]
    have hE_ge : (3 / 4 : ℝ) * g s ≤ C_B * stableLikeScale β α (2 * ε) * E s := by
      have h3 := hg_le_I s hs_full; rw [mul_add] at hnash; linarith only [hnash, hl1_lt, h3]
    have hexp_ge : Real.exp (-(c * τ)) ≤ Real.exp (-(c * (s - s_prev))) :=
      Real.exp_le_exp.mpr (by nlinarith [hs_full.2])
    have hDg_bound : D_g ≤ -γ * g s := by
      have h1 : γ * g s ≤ (1 / 2 : ℝ) * Real.exp (-(c * τ)) * E s := by
        have hmul := mul_le_mul_of_nonneg_left hE_ge
          (show 0 ≤ Real.exp (-(c * τ)) / (2 * C_B * stableLikeScale β α (2 * ε)) by positivity)
        have hl : Real.exp (-(c * τ)) / (2 * C_B * stableLikeScale β α (2 * ε)) *
            ((3 / 4 : ℝ) * g s) = γ * g s := by
          dsimp only [γ]; field_simp [hC_B.ne', hΦ2ε_pos.ne']; ring
        have hr_eq : Real.exp (-(c * τ)) / (2 * C_B * stableLikeScale β α (2 * ε)) *
            (C_B * stableLikeScale β α (2 * ε) * E s) =
            (1 / 2 : ℝ) * Real.exp (-(c * τ)) * E s := by
          field_simp [hC_B.ne', hΦ2ε_pos.ne']
        rw [hl, hr_eq] at hmul; exact hmul
      have h2 : (1 / 2 : ℝ) * Real.exp (-(c * τ)) * E s ≤
          (1 / 2 : ℝ) * Real.exp (-(c * (s - s_prev))) * E s :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_ge (by norm_num)) (hE_nn s hs)
      linarith only [hDg_le, h1, h2]
    have heq_d : γ * Real.exp (γ * s) * g s + Real.exp (γ * s) * D_g =
        Real.exp (γ * s) * (γ * g s + D_g) := by ring
    rw [heq_d]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith only [hDg_bound])
  have hanti_exp : AntitoneOn (fun r ↦ Real.exp (γ * r) * g r) (Icc s_prev s_mid) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc s_prev s_mid)
      (fun r hr ↦ let ⟨_, hD, _⟩ := hdecay_deriv r hr; hD.continuousAt.continuousWithinAt)
      (fun r hr ↦ let ⟨_, hD, _⟩ := hdecay_deriv r (interior_subset hr)
        hD.differentiableAt.differentiableWithinAt)
      (fun r hr ↦ let ⟨D, hD, hD_le⟩ := hdecay_deriv r (interior_subset hr); by rwa [hD.deriv])
  have hmid_le := hanti_exp ⟨le_rfl, by dsimp only [s_mid]; linarith⟩
    ⟨by dsimp only [s_mid]; linarith, le_rfl⟩ (by dsimp only [s_mid]; linarith)
  have hmul_mid := mul_le_mul_of_nonneg_left hmid_le (Real.exp_pos (-(γ * s_mid))).le
  have hg_mid_le : g s_mid ≤ Real.exp (-(γ * (τ / 2))) * M_pos := by
    have hl : Real.exp (-(γ * s_mid)) * (Real.exp (γ * s_mid) * g s_mid) = g s_mid := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have hr_eq : Real.exp (-(γ * s_mid)) * (Real.exp (γ * s_prev) * g s_prev) =
        Real.exp (-(γ * (τ / 2))) * g s_prev := by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; dsimp only [s_mid]; ring
    rw [hl, hr_eq] at hmul_mid
    exact hmul_mid.trans (mul_le_mul_of_nonneg_left hg_sprev_le (Real.exp_pos _).le)
  have hL_le_gt : L_cut ≤ γ * (τ / 2) := by
    have h2 : (2 * ε) ^ α ≤ 3 * Real.exp (-(c * τ)) * τ / (16 * C_B * L_cut) := by
      have hp := Real.rpow_le_rpow (by positivity) h2ε_cut hα₀.le
      rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα₀.ne', Real.rpow_one] at hp
    have hΦ_eq : stableLikeScale β α (2 * ε) = (2 * ε) ^ α :=
      stableLikeScale_of_mem_Ioc β α ⟨by positivity, h2ε_le1⟩
    rw [← hΦ_eq] at h2
    have h3 : L_cut * (16 * C_B * stableLikeScale β α (2 * ε)) ≤ 3 * Real.exp (-(c * τ)) * τ := by
      have h4 := (le_div_iff₀ (by positivity)).mp h2; linarith only [h4]
    have hγ_eq : γ * (τ / 2) =
        3 * Real.exp (-(c * τ)) * τ / (16 * C_B * stableLikeScale β α (2 * ε)) := by
      dsimp only [γ]; field_simp [hC_B.ne', hΦ2ε_pos.ne']; ring
    rw [hγ_eq, le_div_iff₀ (by positivity)]
    exact h3
  have hexp_le : Real.exp (-(γ * (τ / 2))) * M_pos ≤ Real.exp (-L_cut) * M_pos :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hM_pos.le
  linarith only [hmid_gt, hg_mid_le, hexp_le, hcut_lt]

/-- Pointwise algebraic deduction of the Nash differential inequality from the energy bound. -/
private lemma nash_deriv_from_energy {d : ℕ} {β : ℝ≥0∞} {C_B c τ s s_prev S g_s I_s E_s D : ℝ}
    (hd : (0 : ℝ) < (d : ℝ)) (hC_B : 0 < C_B) (hc : 0 ≤ c) (hS_pos : 0 < S)
    (hg_pos : 0 < g_s) (hg_le_I : g_s ≤ I_s) (hE_nn : 0 ≤ E_s) (hs_le : s - s_prev ≤ τ)
    (hD_le : D ≤ -(1 / 2 : ℝ) * Real.exp (-(c * (s - s_prev))) * E_s)
    (hnash : I_s ≤ C_B * (stableLikeScale β α ((4 * C_B * S ^ 2 / g_s) ^ ((d : ℝ)⁻¹)) * E_s +
      ((4 * C_B * S ^ 2 / g_s) ^ ((d : ℝ)⁻¹)) ^ (-(d : ℝ)) * S ^ 2)) :
    D ≤ -(3 * Real.exp (-(c * τ)) / (8 * C_B)) * g_s /
      stableLikeScale β α ((4 * C_B * S ^ 2 / g_s) ^ ((d : ℝ)⁻¹)) := by
  let r'_s : ℝ := (4 * C_B * S ^ 2 / g_s) ^ ((d : ℝ)⁻¹)
  have hr'_pos : 0 < r'_s := Real.rpow_pos_of_pos (div_pos (by positivity) hg_pos) _
  have hr'_pow : r'_s ^ (-(d : ℝ)) = g_s / (4 * C_B * S ^ 2) := by
    dsimp only [r'_s]
    rw [← Real.rpow_mul (div_nonneg (by positivity) hg_pos.le),
      show (d : ℝ)⁻¹ * -(d : ℝ) = -1 by field_simp [hd.ne'], Real.rpow_neg_one, inv_div]
  change I_s ≤ C_B * (stableLikeScale β α r'_s * E_s + r'_s ^ (-(d : ℝ)) * S ^ 2) at hnash
  rw [hr'_pow] at hnash
  have hl1 : C_B * (g_s / (4 * C_B * S ^ 2) * S ^ 2) = (1 / 4 : ℝ) * g_s := by
    field_simp [hC_B.ne', hS_pos.ne']
  have hE_ge : (3 / 4 : ℝ) * g_s ≤ C_B * stableLikeScale β α r'_s * E_s := by
    rw [mul_add, hl1] at hnash; linarith only [hnash, hg_le_I]
  have hΦ_pos : 0 < stableLikeScale β α r'_s := stableLikeScale_pos β α hr'_pos
  have hE_ge' : (3 / (4 * C_B)) * g_s / stableLikeScale β α r'_s ≤ E_s := by
    rw [div_le_iff₀ hΦ_pos]
    have hmul := mul_le_mul_of_nonneg_left hE_ge (inv_nonneg.mpr hC_B.le)
    have hr_eq : C_B⁻¹ * (C_B * stableLikeScale β α r'_s * E_s) =
        E_s * stableLikeScale β α r'_s := by field_simp [hC_B.ne']
    have hl_eq : C_B⁻¹ * ((3 / 4 : ℝ) * g_s) = 3 / (4 * C_B) * g_s := by field_simp [hC_B.ne']
    rw [hl_eq, hr_eq] at hmul; exact hmul
  have hexp_ge : Real.exp (-(c * τ)) ≤ Real.exp (-(c * (s - s_prev))) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h1 : (3 * Real.exp (-(c * τ)) / (8 * C_B)) * g_s / stableLikeScale β α r'_s ≤
      (1 / 2 : ℝ) * Real.exp (-(c * (s - s_prev))) * E_s := by
    calc (3 * Real.exp (-(c * τ)) / (8 * C_B)) * g_s / stableLikeScale β α r'_s
        = (1 / 2 : ℝ) * Real.exp (-(c * τ)) * ((3 / (4 * C_B)) * g_s / stableLikeScale β α r'_s) :=
          by ring
      _ ≤ (1 / 2 : ℝ) * Real.exp (-(c * τ)) * E_s :=
          mul_le_mul_of_nonneg_left hE_ge' (by positivity)
      _ ≤ (1 / 2 : ℝ) * Real.exp (-(c * (s - s_prev))) * E_s :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_ge (by norm_num)) hE_nn
  change D ≤ -(3 * Real.exp (-(c * τ)) / (8 * C_B)) * g_s / stableLikeScale β α r'_s
  rw [neg_mul, neg_div]
  linarith only [hD_le, h1]

/-- Single doubling step $L^m \to L^{2m}$ of the shifted-time CKS iteration for the
tilted semigroup $u_\varepsilon(s, x) = e^{\psi(x)} P_s^{K_{\varepsilon, R}}(e^{-\psi} f)(x)$. -/
private lemma tilted_band_step_le (hadm : IsAdmissibleJumpKernel β α ψ κ) {C_B C_J : ℝ}
    (hC_B : 0 < C_B)
    (hNash : ∀ {ε R r' : ℝ}, 0 < ε → ε ≤ 1 / 8 → 2 * ε ≤ r' → r' ≤ R →
      ∀ {u : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable u → MemLp u 2 volume →
        Integrable u volume →
        ∫ x, u x ^ 2 ≤
          C_B * (stableLikeScale β α r' *
              (∫ x, ∫ y, (u x - u y) ^ 2 * bandJumpKernel β α ψ κ ε R x y) +
            r' ^ (-(d : ℝ)) * (∫ x, |u x|) ^ 2))
    (hK_band : ∀ ε > 0, ∀ R > 0, IsBoundedSymmetricKernel (bandJumpKernel β α ψ κ ε R)
      (C_J / stableLikeScale β α ε))
    {R L_ψ Γ M s_prev τ S ε_in : ℝ} (hR : 0 < R) (hΓ : 0 ≤ Γ) (hs_prev : 0 ≤ s_prev)
    (hτ : 0 < τ) (hS_pos : 0 < S) (hε_in : 0 < ε_in)
    {ψ_t : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_meas : Measurable ψ_t) (hψ_bdd : ∀ x, |ψ_t x| ≤ L_ψ)
    (hΓ_bd : ∀ ε > 0, ∀ x,
      ∫ y, Real.sinh (ψ_t x - ψ_t y) ^ 2 * bandJumpKernel β α ψ κ ε R x y ≤ Γ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_bdd : ∀ x, |f x| ≤ M) (hf_int : Integrable f volume)
    {m : ℕ} (hm : 1 ≤ m)
    (hS : ∀ ε ∈ Ioc 0 ε_in, ∀ s ∈ Icc s_prev (s_prev + τ),
      ∫ x, (Real.exp (ψ_t x) *
        kernelSemigroup (bandJumpKernel β α ψ κ ε R) (C_J / stableLikeScale β α ε) s
          (fun y ↦ Real.exp (-ψ_t y) * f y) x) ^ m ≤ S) :
    let C_step : ℝ := 4 * C_B * max 1
      (max ((32 * C_B * (d : ℝ) / (3 * α)) ^ ((d : ℝ) / α))
        ((32 * C_B * (d : ℝ) / 6) ^ ((d : ℝ) / 2)))
    ∃ ε_out ∈ Ioc 0 ε_in, ∀ ε ∈ Ioc 0 ε_out,
      ∫ x, (Real.exp (ψ_t x) *
        kernelSemigroup (bandJumpKernel β α ψ κ ε R) (C_J / stableLikeScale β α ε) (s_prev + τ)
          (fun y ↦ Real.exp (-ψ_t y) * f y) x) ^ (2 * m) ≤
        C_step * Real.exp ((1 + (d : ℝ) / α) * (2 * (m : ℝ)) ^ 2 * Γ * τ) *
          (stableLikeScaleInv β α τ ^ (-(d : ℝ)) + R ^ (-(d : ℝ))) * S ^ 2 := by
  intro C_step
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by have := hadm.one_le_dim; omega))
  have hα₀ : 0 < α := hadm.alpha_pos
  have hα₂ : α ≤ 2 := hadm.alpha_lt_two.le
  have hL : 0 ≤ L_ψ := (abs_nonneg (ψ_t 0)).trans (hψ_bdd 0)
  have hM : 0 ≤ M := (abs_nonneg (f 0)).trans (hf_bdd 0)
  let c : ℝ := (2 * (m : ℝ)) ^ 2 * Γ
  have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
  let M_pos : ℝ := Real.exp (c * s_prev) * (∫ x, f x ^ (2 * m)) + 1
  have hf_pow_nn : 0 ≤ ∫ x, f x ^ (2 * m) := integral_nonneg fun x ↦ pow_nonneg (hf_nn x) _
  have hM_pos : 0 < M_pos := by dsimp only [M_pos]; positivity
  let L_cut : ℝ := max 0 (Real.log (M_pos / (4 * C_B * S ^ 2))) + 1
  have hL_cut : 0 < L_cut := by
    dsimp only [L_cut]; linarith [le_max_left (0 : ℝ) (Real.log (M_pos / (4 * C_B * S ^ 2)))]
  have hcut_lt : Real.exp (-L_cut) * M_pos < 4 * C_B * S ^ 2 := by
    have h1 : Real.log (M_pos / (4 * C_B * S ^ 2)) < L_cut := by
      dsimp only [L_cut]; linarith [le_max_right (0 : ℝ) (Real.log (M_pos / (4 * C_B * S ^ 2)))]
    have h2 : M_pos / (4 * C_B * S ^ 2) < Real.exp L_cut := by
      rwa [← Real.log_lt_iff_lt_exp (by positivity)]
    have h3 : M_pos < Real.exp L_cut * (4 * C_B * S ^ 2) := (div_lt_iff₀ (by positivity)).mp h2
    have h4 := mul_lt_mul_of_pos_left h3 (Real.exp_pos (-L_cut))
    rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h4
  let ε_cut : ℝ := (1 / 2 : ℝ) *
    (3 * Real.exp (-(c * τ)) * τ / (16 * C_B * L_cut)) ^ α⁻¹
  have hε_cut : 0 < ε_cut := by dsimp only [ε_cut]; positivity
  let ε_out : ℝ := min ε_in (min (R / 2) (min (1 / 8) ε_cut))
  have hε_out_pos : 0 < ε_out := lt_min hε_in (lt_min (half_pos hR) (lt_min (by norm_num) hε_cut))
  refine ⟨ε_out, ⟨hε_out_pos, min_le_left _ _⟩, fun ε hε ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_in' : ε ≤ ε_in := hε.2.trans (min_le_left _ _)
  have h2ε_R : 2 * ε ≤ R := by
    have h1 : ε ≤ R / 2 := hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hε8 : ε ≤ 1 / 8 :=
    hε.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε_cut' : ε ≤ ε_cut :=
    hε.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have h2ε_le1 : 2 * ε ≤ 1 := by linarith
  have hK := hK_band ε hε_pos R hR
  let K_b := bandJumpKernel β α ψ κ ε R
  let Λ_b := C_J / stableLikeScale β α ε
  let u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun r x ↦
    Real.exp (ψ_t x) * kernelSemigroup K_b Λ_b r (fun y ↦ Real.exp (-ψ_t y) * f y) x
  let g_in : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ Real.exp (-ψ_t y) * f y
  have hg_in_meas : Measurable g_in := (hψ_meas.neg.exp).mul hf_meas
  have hg_in_nn : ∀ y, 0 ≤ g_in y := fun y ↦ mul_nonneg (Real.exp_pos _).le (hf_nn y)
  have hψ_exp_le : ∀ x, Real.exp (ψ_t x) ≤ Real.exp L_ψ := fun x ↦
    Real.exp_le_exp.mpr ((le_abs_self _).trans (hψ_bdd x))
  have hψ_nexp_le : ∀ x, Real.exp (-ψ_t x) ≤ Real.exp L_ψ := fun x ↦
    Real.exp_le_exp.mpr ((neg_le_abs _).trans (hψ_bdd x))
  have hg_in_bdd : ∀ y, |g_in y| ≤ Real.exp L_ψ * M := fun y ↦ by
    dsimp only [g_in]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hψ_nexp_le y) (hf_bdd y) (abs_nonneg _) (Real.exp_pos _).le
  have hg_in_int : Integrable g_in volume :=
    (hf_int.norm.const_mul (Real.exp L_ψ)).mono' hg_in_meas.aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        dsimp only [g_in]
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right (hψ_nexp_le y) (abs_nonneg _))
  have hu_props : ∀ {s : ℝ}, 0 ≤ s →
      Measurable (u s) ∧ (∀ x, 0 ≤ u s x) ∧
      (∀ x, |u s x| ≤ Real.exp (2 * L_ψ) * M) ∧ Integrable (u s) volume := fun {s} hs ↦ by
    have hP_meas := measurable_kernelSemigroup hK hg_in_meas s
    have hP_nn := kernelSemigroup_nonneg hK hg_in_nn hs
    have hP_bdd := abs_kernelSemigroup_le hK hg_in_meas hg_in_bdd hs
    have hP_int := (integrable_kernelSemigroup_and_le hK hg_in_meas hg_in_bdd hg_in_int hs).1
    refine ⟨(hψ_meas.exp).mul hP_meas, fun x ↦ mul_nonneg (Real.exp_pos _).le (hP_nn x),
      fun x ↦ ?_, ?_⟩
    · dsimp only [u]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (ψ_t x) * |kernelSemigroup K_b Λ_b s g_in x|
          ≤ Real.exp L_ψ * (Real.exp L_ψ * M) :=
            mul_le_mul (hψ_exp_le x) (hP_bdd x) (abs_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (2 * L_ψ) * M := by
            rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    · refine (hP_int.norm.const_mul (Real.exp L_ψ)).mono'
        ((hψ_meas.exp).mul hP_meas).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      dsimp only [u]; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (hψ_exp_le x) (abs_nonneg _)
  have hum_props : ∀ {s : ℝ}, 0 ≤ s →
      Measurable (fun x ↦ u s x ^ m) ∧ MemLp (fun x ↦ u s x ^ m) 2 volume ∧
      Integrable (fun x ↦ u s x ^ m) volume := fun {s} hs ↦ by
    obtain ⟨hum, hunn, hubdd, huint⟩ := hu_props hs
    have hpow_meas : Measurable (fun x ↦ u s x ^ m) := hum.pow_const m
    have hpow_bdd : ∀ x, |u s x ^ m| ≤ (Real.exp (2 * L_ψ) * M) ^ m := fun x ↦ by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hubdd x) m
    have hpow_int : Integrable (fun x ↦ u s x ^ m) volume := by
      refine (huint.norm.const_mul ((Real.exp (2 * L_ψ) * M) ^ (m - 1))).mono'
        hpow_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
      have hsp : |u s x| ^ m = |u s x| ^ (m - 1) * |u s x| := by
        rw [← pow_succ, Nat.sub_add_cancel hm]
      rw [hsp]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hubdd x) _) (abs_nonneg _)
    exact ⟨hpow_meas, memLp_two_of_bdd_integrable hpow_meas hpow_bdd hpow_int, hpow_int⟩
  let g : ℝ → ℝ := fun r ↦ Real.exp (-(c * (r - s_prev))) * ∫ x, u r x ^ (2 * m)
  have hg_deriv : ∀ r ≥ 0, ∃ D : ℝ, HasDerivAt g D r ∧
      D ≤ -(1 / 2 : ℝ) * Real.exp (-(c * (r - s_prev))) *
        (∫ x, ∫ y, (u r x ^ m - u r y ^ m) ^ 2 * K_b x y) := fun r hr ↦ by
    obtain ⟨D₀, hD₀, hD₀_le⟩ := hasDerivAt_integral_tilted_pow_le hK hψ_meas hψ_bdd (hΓ_bd ε hε_pos)
      hf_meas hf_nn hf_bdd hf_int hm hr
    have hexp : HasDerivAt (fun q ↦ Real.exp (-(c * (q - s_prev))))
        (-c * Real.exp (-(c * (r - s_prev)))) r := by
      have h0 : HasDerivAt (fun q ↦ -(c * (q - s_prev))) (-c) r := by
        have := ((hasDerivAt_id' r).sub_const s_prev).const_mul (-c)
        simpa only [mul_one] using this.congr_of_eventuallyEq
          (Eventually.of_forall fun q ↦ by ring)
      simpa only [mul_comm] using h0.exp
    refine ⟨-c * Real.exp (-(c * (r - s_prev))) * (∫ x, u r x ^ (2 * m)) +
        Real.exp (-(c * (r - s_prev))) * D₀, hexp.mul hD₀, ?_⟩
    have heq : -c * Real.exp (-(c * (r - s_prev))) * (∫ x, u r x ^ (2 * m)) +
        Real.exp (-(c * (r - s_prev))) * D₀ =
        Real.exp (-(c * (r - s_prev))) * (D₀ - c * ∫ x, u r x ^ (2 * m)) := by ring
    rw [heq]
    have h1 : D₀ - c * ∫ x, u r x ^ (2 * m) ≤
        -(1 / 2 : ℝ) * ∫ x, ∫ y, (u r x ^ m - u r y ^ m) ^ 2 * K_b x y := by
      dsimp only [c]; linarith only [hD₀_le]
    exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans_eq (by ring)
  have hg_nn : ∀ r ≥ 0, 0 ≤ g r := fun r hr ↦
    mul_nonneg (Real.exp_pos _).le (integral_nonneg fun x ↦ pow_nonneg ((hu_props hr).2.1 x) _)
  have hg_anti : AntitoneOn g (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun r hr ↦ let ⟨_, hD, _⟩ := hg_deriv r hr; hD.continuousAt.continuousWithinAt)
      (fun r hr ↦ let ⟨_, hD, _⟩ := hg_deriv r (interior_subset hr)
        hD.differentiableAt.differentiableWithinAt)
      (fun r hr ↦ ?_)
    obtain ⟨D, hD, hD_le⟩ := hg_deriv r (interior_subset hr)
    rw [hD.deriv]
    have hE_nn : 0 ≤ ∫ x, ∫ y, (u r x ^ m - u r y ^ m) ^ 2 * K_b x y :=
      integral_nonneg fun x ↦ integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (hK.nonneg x y)
    have hnonpos : -(1 / 2 : ℝ) * Real.exp (-(c * (r - s_prev))) *
        (∫ x, ∫ y, (u r x ^ m - u r y ^ m) ^ 2 * K_b x y) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (by linarith [Real.exp_pos (-(c * (r - s_prev)))]) hE_nn
    exact hD_le.trans hnonpos
  have hg_cont : ContinuousOn g (Ici 0) := fun r hr ↦
    let ⟨_, hD, _⟩ := hg_deriv r hr; hD.continuousAt.continuousWithinAt
  have hg_le_I : ∀ r ∈ Icc s_prev (s_prev + τ), g r ≤ ∫ x, u r x ^ (2 * m) := fun r hr ↦ by
    dsimp only [g]
    have h1 : Real.exp (-(c * (r - s_prev))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hr.1])
    calc Real.exp (-(c * (r - s_prev))) * ∫ x, u r x ^ (2 * m)
        ≤ 1 * ∫ x, u r x ^ (2 * m) :=
          mul_le_mul_of_nonneg_right h1
            (integral_nonneg fun x ↦ pow_nonneg ((hu_props (hs_prev.trans hr.1)).2.1 x) _)
      _ = ∫ x, u r x ^ (2 * m) := one_mul _
  have hg_sprev_le : g s_prev ≤ M_pos := by
    have h0 : g s_prev = ∫ x, u s_prev x ^ (2 * m) := by
      simp only [g, sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul]
    rw [h0]
    have hgron := integral_tilted_pow_le_exp_mul hK hψ_meas hψ_bdd (hΓ_bd ε hε_pos)
      hf_meas hf_nn hf_bdd hf_int hm le_rfl hs_prev
    have hu0 : ∀ x, u 0 x = f x := fun x ↦ by
      dsimp only [u, g_in]
      rw [kernelSemigroup_zero, ← mul_assoc, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, one_mul]
    simp only [sub_zero] at hgron
    have heq0 : ∫ x, u 0 x ^ (2 * m) = ∫ x, f x ^ (2 * m) :=
      integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hu0 x])
    rw [heq0] at hgron
    dsimp only [M_pos, c]; linarith only [hgron]
  have hI_from_g : ∫ x, u (s_prev + τ) x ^ (2 * m) = Real.exp (c * τ) * g (s_prev + τ) := by
    dsimp only [g]
    rw [add_sub_cancel_left, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  let s_mid : ℝ := s_prev + τ / 2
  have hs_mid_mem : s_mid ∈ Icc s_prev (s_prev + τ) :=
    ⟨by dsimp only [s_mid]; linarith, by dsimp only [s_mid]; linarith⟩
  have hC_step_ge1 : 4 * C_B ≤ C_step := by
    dsimp only [C_step]
    have h1 : (1 : ℝ) ≤ max 1 (max ((32 * C_B * (d : ℝ) / (3 * α)) ^ ((d : ℝ) / α))
      ((32 * C_B * (d : ℝ) / 6) ^ ((d : ℝ) / 2))) := le_max_left _ _
    nlinarith
  have hC_step_pos : 0 < C_step := lt_of_lt_of_le (by positivity) hC_step_ge1
  have hexp_assoc : (1 + (d : ℝ) / α) * (2 * (m : ℝ)) ^ 2 * Γ * τ =
      (1 + (d : ℝ) / α) * c * τ := by dsimp only [c]; ring
  have hgoal_nn : 0 ≤ C_step * Real.exp ((1 + (d : ℝ) / α) * c * τ) *
      (stableLikeScaleInv β α τ ^ (-(d : ℝ)) + R ^ (-(d : ℝ))) * S ^ 2 := by
    have h1 := stableLikeScaleInv_pos β α hτ
    positivity
  by_cases hgt_zero : g (s_prev + τ) = 0
  · rw [hI_from_g, hgt_zero, mul_zero, hexp_assoc]
    exact hgoal_nn
  have hgt_pos : 0 < g (s_prev + τ) :=
    lt_of_le_of_ne (hg_nn (s_prev + τ) (by linarith)) (Ne.symm hgt_zero)
  have hg_pos_on : ∀ r ∈ Icc s_prev (s_prev + τ), 0 < g r := fun r hr ↦
    hgt_pos.trans_le (hg_anti (hs_prev.trans hr.1) (Set.mem_Ici.mpr (by linarith)) hr.2)
  let r' : ℝ → ℝ := fun s ↦ (4 * C_B * S ^ 2 / g s) ^ ((d : ℝ)⁻¹)
  have hr'_pos : ∀ s ∈ Icc s_prev (s_prev + τ), 0 < r' s := fun s hs ↦
    Real.rpow_pos_of_pos (div_pos (by positivity) (hg_pos_on s hs)) _
  have hr'_pow_d : ∀ s ∈ Icc s_prev (s_prev + τ), r' s ^ (-(d : ℝ)) = g s / (4 * C_B * S ^ 2) :=
    fun s hs ↦ by
      dsimp only [r']
      rw [← Real.rpow_mul (div_nonneg (by positivity) (hg_pos_on s hs).le),
        show (d : ℝ)⁻¹ * -(d : ℝ) = -1 by field_simp [hd.ne'],
        Real.rpow_neg_one, inv_div]
  have hr'_mono : ∀ s₁ ∈ Icc s_prev (s_prev + τ), ∀ s₂ ∈ Icc s_prev (s_prev + τ),
      s₁ ≤ s₂ → r' s₁ ≤ r' s₂ := fun s₁ hs₁ s₂ hs₂ hle ↦ by
    dsimp only [r']
    refine Real.rpow_le_rpow (div_nonneg (by positivity) (hg_pos_on s₁ hs₁).le) ?_
      (inv_nonneg.mpr hd.le)
    exact div_le_div_of_nonneg_left (by positivity) (hg_pos_on s₂ hs₂)
      (hg_anti (hs_prev.trans hs₁.1) (hs_prev.trans hs₂.1) hle)
  have hnash_S : ∀ {s r_s : ℝ}, s ∈ Icc s_prev (s_prev + τ) → 2 * ε ≤ r_s → r_s ≤ R →
      ∫ x, u s x ^ (2 * m) ≤
        C_B * (stableLikeScale β α r_s *
            (∫ x, ∫ y, (u s x ^ m - u s y ^ m) ^ 2 * K_b x y) +
          r_s ^ (-(d : ℝ)) * S ^ 2) := fun {s r_s} hs hr1 hr2 ↦ by
    have hs_nn : 0 ≤ s := hs_prev.trans hs.1
    obtain ⟨hvm, hvl2, hvint⟩ := hum_props hs_nn
    have hnash := hNash hε_pos hε8 hr1 hr2 hvm hvl2 hvint
    have hv_sq : ∫ x, (u s x ^ m) ^ 2 = ∫ x, u s x ^ (2 * m) :=
      integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [← pow_mul, mul_comm m 2])
    have hv_abs : ∫ x, |u s x ^ m| ≤ S := by
      have heq : ∫ x, |u s x ^ m| = ∫ x, u s x ^ m :=
        integral_congr_ae (ae_of_all _ fun x ↦
          abs_of_nonneg (pow_nonneg ((hu_props hs_nn).2.1 x) _))
      rw [heq]; exact hS ε ⟨hε_pos, hε_in'⟩ s hs
    have hsq_le : (∫ x, |u s x ^ m|) ^ 2 ≤ S ^ 2 :=
      pow_le_pow_left₀ (integral_nonneg fun _ ↦ abs_nonneg _) hv_abs 2
    rw [hv_sq] at hnash
    refine hnash.trans (mul_le_mul_of_nonneg_left ?_ hC_B.le)
    exact add_le_add_right (mul_le_mul_of_nonneg_left hsq_le
      (Real.rpow_nonneg (by linarith) _)) _
  have hE_nn_all : ∀ s : ℝ, 0 ≤ ∫ x, ∫ y, (u s x ^ m - u s y ^ m) ^ 2 * K_b x y := fun s ↦
    integral_nonneg fun x ↦ integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (hK.nonneg x y)
  have h2ε_cut : 2 * ε ≤ (3 * Real.exp (-(c * τ)) * τ / (16 * C_B * L_cut)) ^ α⁻¹ := by
    dsimp only [ε_cut] at hε_cut'; linarith
  have hr'_mid_ge : 2 * ε ≤ r' s_mid :=
    mid_radius_ge_two_eps (β := β) hd hα₀ hC_B hc_nn hs_prev hτ hS_pos hM_pos hL_cut hcut_lt
      hε_pos h2ε_le1 h2ε_cut hg_anti hg_pos_on hg_le_I hg_sprev_le
      (fun s _ ↦ hE_nn_all s)
      (fun s hs ↦ hg_deriv s (hs_prev.trans hs.1))
      (fun s hs ↦ hnash_S ⟨hs.1, hs.2.trans hs_mid_mem.2⟩ le_rfl h2ε_R)
  by_cases hR_lt : R < r' (s_prev + τ)
  · have hg_lt : g (s_prev + τ) < 4 * C_B * R ^ (-(d : ℝ)) * S ^ 2 := by
      have h1 : r' (s_prev + τ) ^ (-(d : ℝ)) < R ^ (-(d : ℝ)) :=
        Real.rpow_lt_rpow_of_neg hR hR_lt (by linarith)
      rw [hr'_pow_d (s_prev + τ) ⟨by linarith, le_rfl⟩] at h1
      have h2 := (div_lt_iff₀ (by positivity)).mp h1
      linarith only [h2]
    rw [hI_from_g, hexp_assoc]
    have h1 : Real.exp (c * τ) * g (s_prev + τ) ≤
        4 * C_B * Real.exp (c * τ) * R ^ (-(d : ℝ)) * S ^ 2 := by
      have := mul_le_mul_of_nonneg_left hg_lt.le (Real.exp_pos (c * τ)).le
      linarith only [this]
    have h2 : Real.exp (c * τ) ≤ Real.exp ((1 + (d : ℝ) / α) * c * τ) :=
      Real.exp_le_exp.mpr (by
        have : 0 ≤ ((d : ℝ) / α) * (c * τ) := by positivity
        linarith)
    have h3 : R ^ (-(d : ℝ)) ≤ stableLikeScaleInv β α τ ^ (-(d : ℝ)) + R ^ (-(d : ℝ)) :=
      le_add_of_nonneg_left (Real.rpow_nonneg (stableLikeScaleInv_pos β α hτ).le _)
    have h4 : 4 * C_B * Real.exp (c * τ) * R ^ (-(d : ℝ)) * S ^ 2 ≤
        C_step * Real.exp ((1 + (d : ℝ) / α) * c * τ) *
          (stableLikeScaleInv β α τ ^ (-(d : ℝ)) + R ^ (-(d : ℝ))) * S ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg S)
      exact mul_le_mul (mul_le_mul hC_step_ge1 h2 (Real.exp_pos _).le hC_step_pos.le)
        h3 (Real.rpow_nonneg hR.le _) (by positivity)
    exact h1.trans h4
  · push Not at hR_lt
    have hD_nash_on : ∀ s ∈ Icc (s_prev + τ / 2) (s_prev + τ),
        ∃ D : ℝ, HasDerivAt g D s ∧
          D ≤ -(3 * Real.exp (-(c * τ)) / (8 * C_B)) * g s /
            stableLikeScale β α ((4 * C_B * S ^ 2 / g s) ^ ((d : ℝ)⁻¹)) := fun s hs ↦ by
      have hs_full : s ∈ Icc s_prev (s_prev + τ) := ⟨hs_mid_mem.1.trans hs.1, hs.2⟩
      obtain ⟨D, hD, hD_le⟩ := hg_deriv s (hs_prev.trans hs_full.1)
      have hr'_ge : 2 * ε ≤ r' s :=
        hr'_mid_ge.trans (hr'_mono s_mid hs_mid_mem s hs_full hs.1)
      have hr'_le : r' s ≤ R :=
        (hr'_mono s hs_full (s_prev + τ) ⟨by linarith, le_rfl⟩ hs.2).trans hR_lt
      exact ⟨D, hD, nash_deriv_from_energy (β := β) (α := α) hd hC_B hc_nn hS_pos
        (hg_pos_on s hs_full) (hg_le_I s hs_full) (hE_nn_all s) (by linarith [hs_full.2]) hD_le
        (hnash_S hs_full hr'_ge hr'_le)⟩
    rw [hI_from_g, hexp_assoc]
    exact ode_decay_from_nash_deriv hd hα₀ hα₂ hC_B hR hc_nn hs_prev hτ hS_pos
      hg_cont hg_anti hg_nn hg_pos_on hD_nash_on

/-- Shifted-time Carlen–Kusuoka–Stroock $L^2 \to L^{2^K}$ bound for the tilted double-truncated
band semigroup $u_\varepsilon(t, x) = e^{\psi(x)} P_t^{K_{\varepsilon, R}}(e^{-\psi} f)(x)$:
for every $K \ge 1$ there is an $\varepsilon$-threshold $\varepsilon_0 > 0$ below which the
$L^{2^K}$ norm is bounded with constants completely independent of $\varepsilon$, $R$, $\psi$,
$f$, and $K$. -/
theorem exists_tilted_band_l2_to_lpow_le (hadm : IsAdmissibleJumpKernel β α ψ κ) {C_J : ℝ}
    (hK_band : ∀ ε > 0, ∀ R > 0, IsBoundedSymmetricKernel (bandJumpKernel β α ψ κ ε R)
      (C_J / stableLikeScale β α ε)) :
    ∃ C_CKS > 0, ∃ C_exp > 0, ∀ {R t L_ψ Γ M : ℝ}, 0 < R → 0 < t → 0 ≤ Γ →
      ∀ {ψ_t : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable ψ_t → (∀ x, |ψ_t x| ≤ L_ψ) →
      (∀ ε > 0, ∀ x,
        ∫ y, Real.sinh (ψ_t x - ψ_t y) ^ 2 * bandJumpKernel β α ψ κ ε R x y ≤ Γ) →
      ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable f → (∀ x, 0 ≤ f x) →
      (∀ x, |f x| ≤ M) → Integrable f volume →
      ∀ K : ℕ, 1 ≤ K →
        ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀,
          let u := fun x ↦ Real.exp (ψ_t x) *
            kernelSemigroup (bandJumpKernel β α ψ κ ε R) (C_J / stableLikeScale β α ε) t
              (fun y ↦ Real.exp (-ψ_t y) * f y) x
          (∫ x, u x ^ (2 ^ K)) ^ (((2 : ℝ) ^ K)⁻¹) ≤
            C_CKS * Real.exp (C_exp * Γ * t) *
              (stableLikeScaleInv β α t ^ (-(d : ℝ)) + R ^ (-(d : ℝ))) ^
                ((1 / 2 : ℝ) - ((2 : ℝ) ^ K)⁻¹) *
              Real.sqrt (∫ x, f x ^ 2) := by
  obtain ⟨C_B, hC_B, hNash⟩ := exists_bandJumpKernel_nash hadm
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by have := hadm.one_le_dim; omega))
  have hα₀ : 0 < α := hadm.alpha_pos
  have hα₂ : α ≤ 2 := hadm.alpha_lt_two.le
  let C_step : ℝ := 4 * C_B * max 1
    (max ((32 * C_B * (d : ℝ) / (3 * α)) ^ ((d : ℝ) / α))
      ((32 * C_B * (d : ℝ) / 6) ^ ((d : ℝ) / 2)))
  have hC_step_pos : 0 < C_step := by
    dsimp only [C_step]
    have : (1 : ℝ) ≤ max 1 (max ((32 * C_B * (d : ℝ) / (3 * α)) ^ ((d : ℝ) / α))
      ((32 * C_B * (d : ℝ) / 6) ^ ((d : ℝ) / 2))) := le_max_left _ _
    positivity
  let ρ : ℝ := (4 : ℝ) ^ ((d : ℝ) / α)
  have hρ_ge1 : 1 ≤ ρ := Real.one_le_rpow (by norm_num) (by positivity)
  let C_s : ℝ := max 1 C_step
  have hC_s_ge1 : 1 ≤ C_s := le_max_left _ _
  let C_CKS : ℝ := C_s * ρ
  have hC_CKS : 0 < C_CKS := mul_pos (zero_lt_one.trans_le hC_s_ge1) (zero_lt_one.trans_le hρ_ge1)
  let C_exp : ℝ := 4 + 6 * (2 + (d : ℝ) / α)
  have hC_exp : 0 < C_exp := by dsimp only [C_exp]; positivity
  refine ⟨C_CKS, hC_CKS, C_exp, hC_exp,
    fun {R t L_ψ Γ M} hR ht hΓ {ψ_t} hψ_meas hψ_bdd hΓ_bd {f} hf_meas hf_nn hf_bdd hf_int
      K hK1 ↦ ?_⟩
  let g_in : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ Real.exp (-ψ_t y) * f y
  have hg_in_meas : Measurable g_in := (hψ_meas.neg.exp).mul hf_meas
  have hL : 0 ≤ L_ψ := (abs_nonneg (ψ_t 0)).trans (hψ_bdd 0)
  have hM : 0 ≤ M := (abs_nonneg (f 0)).trans (hf_bdd 0)
  have hg_in_bdd : ∀ y, |g_in y| ≤ Real.exp L_ψ * M := fun y ↦ by
    dsimp only [g_in]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.mpr ((neg_le_abs _).trans (hψ_bdd y)))
      (hf_bdd y) (abs_nonneg _) (Real.exp_pos _).le
  have hg_in_nn : ∀ y, 0 ≤ g_in y := fun y ↦ mul_nonneg (Real.exp_pos _).le (hf_nn y)
  have hg_in_int : Integrable g_in volume :=
    (hf_int.norm.const_mul (Real.exp L_ψ)).mono' hg_in_meas.aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        dsimp only [g_in]
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr ((neg_le_abs _).trans (hψ_bdd y))) (abs_nonneg _))
  by_cases hf2_zero : ∫ x, f x ^ 2 = 0
  · refine ⟨1, zero_lt_one, fun ε hε ↦ ?_⟩
    dsimp only
    have hKε := hK_band ε hε.1 R hR
    have hu_gron := integral_tilted_pow_le_exp_mul hKε hψ_meas hψ_bdd (hΓ_bd ε hε.1)
      hf_meas hf_nn hf_bdd hf_int (m := 1) le_rfl le_rfl ht.le
    have hu0 : ∀ x, Real.exp (ψ_t x) *
        kernelSemigroup (bandJumpKernel β α ψ κ ε R) (C_J / stableLikeScale β α ε) 0 g_in x =
        f x := fun x ↦ by
      rw [kernelSemigroup_zero]; dsimp only [g_in]
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    simp only [mul_one, Nat.cast_one, sub_zero] at hu_gron
    have heq0 : ∫ x, (Real.exp (ψ_t x) *
        kernelSemigroup (bandJumpKernel β α ψ κ ε R) (C_J / stableLikeScale β α ε) 0 g_in x) ^ 2 =
        ∫ x, f x ^ 2 := integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hu0 x])
    rw [heq0, hf2_zero, mul_zero] at hu_gron
    let u_t := fun x ↦ Real.exp (ψ_t x) *
      kernelSemigroup (bandJumpKernel β α ψ κ ε R) (C_J / stableLikeScale β α ε) t g_in x
    have hu_t_meas : Measurable u_t :=
      (hψ_meas.exp).mul (measurable_kernelSemigroup hKε hg_in_meas t)
    have hu_t_nn : ∀ x, 0 ≤ u_t x := fun x ↦
      mul_nonneg (Real.exp_pos _).le
        (kernelSemigroup_nonneg hKε hg_in_nn ht.le x)
    have hu_t_bdd : ∀ x, |u_t x| ≤ Real.exp (2 * L_ψ) * M := fun x ↦ by
      dsimp only [u_t]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (ψ_t x) * |kernelSemigroup (bandJumpKernel β α ψ κ ε R)
              (C_J / stableLikeScale β α ε) t g_in x|
          ≤ Real.exp L_ψ * (Real.exp L_ψ * M) :=
            mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans (hψ_bdd x)))
              (abs_kernelSemigroup_le hKε hg_in_meas hg_in_bdd ht.le x) (abs_nonneg _)
              (Real.exp_pos _).le
        _ = Real.exp (2 * L_ψ) * M := by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    have hu_t_int : Integrable u_t volume :=
      ((integrable_kernelSemigroup_and_le hKε hg_in_meas hg_in_bdd hg_in_int ht.le).1.norm.const_mul
        (Real.exp L_ψ)).mono' hu_t_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ by
          dsimp only [u_t]
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr ((le_abs_self _).trans (hψ_bdd x))) (abs_nonneg _))
    have hu_t_sq_int : Integrable (fun x ↦ u_t x ^ 2) volume :=
      (memLp_two_iff_integrable_sq
        (memLp_two_of_bdd_integrable hu_t_meas hu_t_bdd hu_t_int).aestronglyMeasurable).mp
        (memLp_two_of_bdd_integrable hu_t_meas hu_t_bdd hu_t_int)
    have hsq_zero : ∫ x, u_t x ^ 2 = 0 :=
      le_antisymm hu_gron (integral_nonneg fun x ↦ sq_nonneg _)
    have hae_zero : (fun x ↦ u_t x ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _) hu_t_sq_int).mp hsq_zero
    have hpow_zero : ∫ x, u_t x ^ (2 ^ K) = 0 := by
      have h1 : (fun x ↦ u_t x ^ (2 ^ K)) =ᵐ[volume] 0 :=
        hae_zero.mono fun x hx ↦ by
          have hux : u_t x = 0 := sq_eq_zero_iff.mp hx
          simp only [Pi.zero_apply, hux, zero_pow (pow_ne_zero K two_ne_zero)]
      rw [integral_congr_ae h1]; simp
    rw [hpow_zero, Real.zero_rpow (inv_ne_zero (pow_ne_zero K (two_ne_zero (α := ℝ)))), hf2_zero,
      Real.sqrt_zero, mul_zero]
  have hf2_pos : 0 < ∫ x, f x ^ 2 :=
    lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) (Ne.symm hf2_zero)
  let V_base : ℝ := stableLikeScaleInv β α t ^ (-(d : ℝ)) + R ^ (-(d : ℝ))
  have hV_base_pos : 0 < V_base := by
    have := stableLikeScaleInv_pos β α ht
    dsimp only [V_base]; positivity
  let A₀ : ℝ := C_s * Real.exp (12 * (2 + (d : ℝ) / α) * Γ * t) * V_base
  have hA₀_pos : 0 < A₀ := by
    have : 0 < C_s := zero_lt_one.trans_le hC_s_ge1
    dsimp only [A₀]; positivity
  let a_time : ℕ → ℝ := fun k ↦ t * (1 - ((4 : ℝ) ^ (k - 1))⁻¹)
  let B_val : ℕ → ℝ := fun k ↦
    A₀ ^ (2 ^ (k - 1) - 1) * ρ ^ (2 ^ k - k - 1) * (∫ x, f x ^ 2) ^ (2 ^ (k - 1))
  have hind : ∀ k : ℕ, 1 ≤ k →
      ∃ ε_k > 0, ∀ ε ∈ Ioc 0 ε_k,
        ∫ x, (Real.exp (ψ_t x) *
          kernelSemigroup (bandJumpKernel β α ψ κ ε R) (C_J / stableLikeScale β α ε) (a_time k)
            g_in x) ^ (2 ^ k) ≤ B_val k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      refine ⟨1, zero_lt_one, fun ε hε ↦ ?_⟩
      have ha1 : a_time 1 = 0 := by simp [a_time]
      have hB1 : B_val 1 = ∫ x, f x ^ 2 := by simp [B_val]
      rw [ha1, hB1]
      refine le_of_eq (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
      dsimp only
      rw [kernelSemigroup_zero]; dsimp only [g_in]
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, pow_one]
    | succ k hk ih =>
      obtain ⟨ε_k, hε_k_pos, hε_k_bd⟩ := ih
      let τ_k : ℝ := 3 * ((4 : ℝ) ^ k)⁻¹ * t
      have hτ_k_pos : 0 < τ_k := by dsimp only [τ_k]; positivity
      have ha_nn : 0 ≤ a_time k := by
        dsimp only [a_time]
        have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ (k - 1) := one_le_pow₀ (by norm_num)
        have h2 : ((4 : ℝ) ^ (k - 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
        exact mul_nonneg ht.le (sub_nonneg.mpr h2)
      have ha_succ : a_time (k + 1) = a_time k + τ_k := by
        dsimp only [a_time, τ_k]
        have hpow : (4 : ℝ) ^ k = 4 * (4 : ℝ) ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        rw [Nat.add_sub_cancel, hpow]
        have hne : (4 : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
        field_simp [hne]; ring
      have hB_k_pos : 0 < B_val k := by
        dsimp only [B_val]; have : 0 < ρ := zero_lt_one.trans_le hρ_ge1; positivity
      let S_k : ℝ := Real.exp (3 * Γ * t) * B_val k
      have hS_k_pos : 0 < S_k := mul_pos (Real.exp_pos _) hB_k_pos
      have hm_eq : 2 ^ k = 2 * (2 ^ (k - 1)) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      have hS_k_bd : ∀ ε ∈ Ioc 0 ε_k, ∀ s ∈ Icc (a_time k) (a_time k + τ_k),
          ∫ x, (Real.exp (ψ_t x) *
            kernelSemigroup (bandJumpKernel β α ψ κ ε R) (C_J / stableLikeScale β α ε) s
              g_in x) ^ (2 ^ k) ≤ S_k := fun ε hε s hs ↦ by
        have hKε := hK_band ε hε.1 R hR
        have hgron := integral_tilted_pow_le_exp_mul hKε hψ_meas hψ_bdd (hΓ_bd ε hε.1)
          hf_meas hf_nn hf_bdd hf_int (m := 2 ^ (k - 1)) (Nat.one_le_two_pow) ha_nn hs.1
        rw [← hm_eq] at hgron
        have hexp_le : (2 * ((2 ^ (k - 1) : ℕ) : ℝ)) ^ 2 * Γ * (s - a_time k) ≤ 3 * Γ * t := by
          have h1 : (2 * ((2 ^ (k - 1) : ℕ) : ℝ)) ^ 2 = (4 : ℝ) ^ k := by
            push_cast; rw [← pow_succ', show k - 1 + 1 = k by omega, ← pow_mul, mul_comm k 2,
              pow_mul]; norm_num
          rw [h1]
          have h2 : s - a_time k ≤ τ_k := by linarith [hs.2]
          have h3 : (4 : ℝ) ^ k * Γ * (s - a_time k) ≤ (4 : ℝ) ^ k * Γ * τ_k :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
          have h4 : (4 : ℝ) ^ k * Γ * τ_k = 3 * Γ * t := by
            dsimp only [τ_k]
            have hne : (4 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
            field_simp [hne]
          linarith only [h3, h4]
        calc ∫ x, (Real.exp (ψ_t x) *
                kernelSemigroup (bandJumpKernel β α ψ κ ε R) (C_J / stableLikeScale β α ε) s
                  g_in x) ^ (2 ^ k)
            ≤ Real.exp ((2 * ((2 ^ (k - 1) : ℕ) : ℝ)) ^ 2 * Γ * (s - a_time k)) *
                ∫ x, (Real.exp (ψ_t x) *
                  kernelSemigroup (bandJumpKernel β α ψ κ ε R) (C_J / stableLikeScale β α ε)
                    (a_time k) g_in x) ^ (2 ^ k) := hgron
          _ ≤ Real.exp (3 * Γ * t) * B_val k :=
              mul_le_mul (Real.exp_le_exp.mpr hexp_le) (hε_k_bd ε hε)
                (integral_nonneg fun x ↦ pow_nonneg
                  (mul_nonneg (Real.exp_pos _).le
                    (kernelSemigroup_nonneg hKε hg_in_nn ha_nn x)) _)
                (Real.exp_pos _).le
      obtain ⟨ε_next, hε_next_mem, hε_next_bd⟩ := tilted_band_step_le hadm hC_B hNash hK_band
        hR hΓ ha_nn hτ_k_pos hS_k_pos hε_k_pos hψ_meas hψ_bdd hΓ_bd hf_meas hf_nn hf_bdd hf_int
        (m := 2 ^ k) Nat.one_le_two_pow hS_k_bd
      refine ⟨ε_next, hε_next_mem.1, fun ε hε ↦ ?_⟩
      have hstep := hε_next_bd ε hε
      rw [← ha_succ, show 2 * 2 ^ k = 2 ^ (k + 1) by rw [pow_succ']] at hstep
      refine hstep.trans ?_
      have h4k_tau : (2 * ((2 ^ k : ℕ) : ℝ)) ^ 2 * Γ * τ_k = 12 * Γ * t := by
        have h1 : (2 * ((2 ^ k : ℕ) : ℝ)) ^ 2 = 4 * (4 : ℝ) ^ k := by
          push_cast; rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
        rw [h1]; dsimp only [τ_k]
        have hne : (4 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
        field_simp [hne]; ring
      have hV_scale : stableLikeScaleInv β α τ_k ^ (-(d : ℝ)) + R ^ (-(d : ℝ)) ≤
          ρ ^ k * V_base := by
        have hμ_pos : 0 < 3 * ((4 : ℝ) ^ k)⁻¹ := by positivity
        have hμ_le1 : 3 * ((4 : ℝ) ^ k)⁻¹ ≤ 1 := by
          have h4k : (4 : ℝ) ≤ (4 : ℝ) ^ k := by
            simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hk
          rw [mul_inv_le_iff₀ (by positivity)]; linarith
        have hinv_ge := stableLikeScaleInv_mul_ge β hα₀ hα₂ hμ_pos hμ_le1 ht
        have hinv_neg := Real.rpow_le_rpow_of_nonpos
          (mul_pos (Real.rpow_pos_of_pos hμ_pos _) (stableLikeScaleInv_pos β α ht))
          hinv_ge (by linarith : -(d : ℝ) ≤ 0)
        rw [Real.mul_rpow (Real.rpow_nonneg hμ_pos.le _) (stableLikeScaleInv_pos β α ht).le,
          ← Real.rpow_mul hμ_pos.le] at hinv_neg
        have hμ_pow : (3 * ((4 : ℝ) ^ k)⁻¹) ^ (α⁻¹ * -(d : ℝ)) ≤ ρ ^ k := by
          have h4_eq : (((4 : ℝ) ^ k)⁻¹) ^ (α⁻¹ * -(d : ℝ)) = ρ ^ k := by
            rw [Real.inv_rpow (pow_nonneg (by norm_num) k),
              ← Real.rpow_neg (pow_nonneg (by norm_num) k),
              show -(α⁻¹ * -(d : ℝ)) = (d : ℝ) / α by ring,
              ← Real.rpow_natCast (4 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4),
              show (k : ℝ) * ((d : ℝ) / α) = ((d : ℝ) / α) * (k : ℝ) by ring,
              Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4), Real.rpow_natCast]
          rw [Real.mul_rpow (by norm_num) (inv_nonneg.mpr (pow_nonneg (by norm_num) k)), h4_eq]
          have h3_le1 : (3 : ℝ) ^ (α⁻¹ * -(d : ℝ)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
              have : 0 ≤ α⁻¹ * (d : ℝ) := by positivity
              linarith)
          calc (3 : ℝ) ^ (α⁻¹ * -(d : ℝ)) * ρ ^ k
              ≤ 1 * ρ ^ k := mul_le_mul_of_nonneg_right h3_le1 (by positivity)
            _ = ρ ^ k := one_mul _
        have h1 : stableLikeScaleInv β α τ_k ^ (-(d : ℝ)) ≤
            ρ ^ k * stableLikeScaleInv β α t ^ (-(d : ℝ)) :=
          hinv_neg.trans (mul_le_mul_of_nonneg_right hμ_pow
            (Real.rpow_nonneg (stableLikeScaleInv_pos β α ht).le _))
        have h2 : R ^ (-(d : ℝ)) ≤ ρ ^ k * R ^ (-(d : ℝ)) := by
          have : 1 ≤ ρ ^ k := one_le_pow₀ hρ_ge1
          simpa only [one_mul] using mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hR.le _)
        dsimp only [V_base]; linarith only [h1, h2]
      have hS_sq : S_k ^ 2 = Real.exp (6 * Γ * t) * B_val k ^ 2 := by
        dsimp only [S_k]; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
      have hexp_comb : Real.exp ((1 + (d : ℝ) / α) * (2 * ((2 ^ k : ℕ) : ℝ)) ^ 2 * Γ * τ_k) *
            Real.exp (6 * Γ * t) ≤ Real.exp (12 * (2 + (d : ℝ) / α) * Γ * t) := by
        rw [show (1 + (d : ℝ) / α) * (2 * ((2 ^ k : ℕ) : ℝ)) ^ 2 * Γ * τ_k =
            (1 + (d : ℝ) / α) * ((2 * ((2 ^ k : ℕ) : ℝ)) ^ 2 * Γ * τ_k) by ring,
          h4k_tau, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have : 0 ≤ 6 * Γ * t := by positivity
        linarith
      have hstep_comb : C_step *
            Real.exp ((1 + (d : ℝ) / α) * (2 * ((2 ^ k : ℕ) : ℝ)) ^ 2 * Γ * τ_k) *
            (stableLikeScaleInv β α τ_k ^ (-(d : ℝ)) + R ^ (-(d : ℝ))) * S_k ^ 2 ≤
          A₀ * ρ ^ k * B_val k ^ 2 := by
        rw [hS_sq]
        have hCs : C_step ≤ C_s := le_max_right _ _
        have h1 : C_step * Real.exp ((1 + (d : ℝ) / α) * (2 * ((2 ^ k : ℕ) : ℝ)) ^ 2 * Γ * τ_k) *
              (stableLikeScaleInv β α τ_k ^ (-(d : ℝ)) + R ^ (-(d : ℝ))) *
              (Real.exp (6 * Γ * t) * B_val k ^ 2) =
            C_step * (Real.exp ((1 + (d : ℝ) / α) * (2 * ((2 ^ k : ℕ) : ℝ)) ^ 2 * Γ * τ_k) *
              Real.exp (6 * Γ * t)) *
              (stableLikeScaleInv β α τ_k ^ (-(d : ℝ)) + R ^ (-(d : ℝ))) * B_val k ^ 2 := by ring
        rw [h1]
        have h2 : C_step * (Real.exp ((1 + (d : ℝ) / α) * (2 * ((2 ^ k : ℕ) : ℝ)) ^ 2 * Γ * τ_k) *
              Real.exp (6 * Γ * t)) ≤ C_s * Real.exp (12 * (2 + (d : ℝ) / α) * Γ * t) :=
          mul_le_mul hCs hexp_comb (by positivity) (zero_lt_one.trans_le hC_s_ge1).le
        have h3 := mul_le_mul h2 hV_scale
          (add_nonneg (Real.rpow_nonneg (stableLikeScaleInv_pos β α hτ_k_pos).le _)
            (Real.rpow_nonneg hR.le _)) (by positivity)
        have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (B_val k))
        refine h4.trans_eq ?_; dsimp only [A₀]; ring
      refine hstep_comb.trans_eq ?_
      dsimp only [B_val]
      rw [Nat.add_sub_cancel, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      have he1 : 1 + (2 ^ (k - 1) - 1) * 2 = 2 ^ k - 1 := by
        have h2ge : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
        have h2k : 2 ^ k = 2 ^ (k - 1) * 2 := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        omega
      have he2 : k + (2 ^ k - k - 1) * 2 = 2 ^ (k + 1) - (k + 1) - 1 := by
        have hlt : k < 2 ^ k := Nat.lt_two_pow_self
        have h2k1 : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
        omega
      have he3 : 2 ^ (k - 1) * 2 = 2 ^ k := by
        conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      have hrew : A₀ * ρ ^ k * (A₀ ^ ((2 ^ (k - 1) - 1) * 2) * ρ ^ ((2 ^ k - k - 1) * 2) *
          (∫ x, f x ^ 2) ^ (2 ^ (k - 1) * 2)) =
          (A₀ ^ 1 * A₀ ^ ((2 ^ (k - 1) - 1) * 2)) *
          (ρ ^ k * ρ ^ ((2 ^ k - k - 1) * 2)) * (∫ x, f x ^ 2) ^ (2 ^ (k - 1) * 2) := by ring
      rw [hrew, ← pow_add, ← pow_add, he1, he2, he3]
  obtain ⟨ε_K, hε_K_pos, hε_K_bd⟩ := hind K hK1
  refine ⟨ε_K, hε_K_pos, fun ε hε ↦ ?_⟩
  dsimp only
  have hKε := hK_band ε hε.1 R hR
  have haK_nn : 0 ≤ a_time K := by
    dsimp only [a_time]
    exact mul_nonneg ht.le (sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))))
  have haK_le : a_time K ≤ t := by
    dsimp only [a_time]
    have h1 : 0 ≤ ((4 : ℝ) ^ (K - 1))⁻¹ := by positivity
    nlinarith
  have hm_eq : 2 ^ K = 2 * (2 ^ (K - 1)) := by
    conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ']
  have hgron := integral_tilted_pow_le_exp_mul hKε hψ_meas hψ_bdd (hΓ_bd ε hε.1)
    hf_meas hf_nn hf_bdd hf_int (m := 2 ^ (K - 1)) Nat.one_le_two_pow haK_nn haK_le
  rw [← hm_eq] at hgron
  have htail_exp : (2 * ((2 ^ (K - 1) : ℕ) : ℝ)) ^ 2 * Γ * (t - a_time K) = 4 * Γ * t := by
    have h1 : (2 * ((2 ^ (K - 1) : ℕ) : ℝ)) ^ 2 = 4 * (4 : ℝ) ^ (K - 1) := by
      push_cast; rw [mul_pow, ← pow_mul, mul_comm (K - 1) 2, pow_mul]; norm_num
    have h2 : t - a_time K = t * ((4 : ℝ) ^ (K - 1))⁻¹ := by dsimp only [a_time]; ring
    rw [h1, h2]
    have hne : (4 : ℝ) ^ (K - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [hne]
  rw [htail_exp] at hgron
  have hIt_le : ∫ x, (Real.exp (ψ_t x) *
      kernelSemigroup (bandJumpKernel β α ψ κ ε R) (C_J / stableLikeScale β α ε) t g_in x) ^
        (2 ^ K) ≤ Real.exp (4 * Γ * t) * B_val K :=
    hgron.trans (mul_le_mul_of_nonneg_left (hε_K_bd ε hε) (Real.exp_pos _).le)
  have hIt_nn : 0 ≤ ∫ x, (Real.exp (ψ_t x) *
      kernelSemigroup (bandJumpKernel β α ψ κ ε R) (C_J / stableLikeScale β α ε) t g_in x) ^
        (2 ^ K) :=
    integral_nonneg fun x ↦ pow_nonneg
      (mul_nonneg (Real.exp_pos _).le
        (kernelSemigroup_nonneg hKε hg_in_nn ht.le x)) _
  have hroot := Real.rpow_le_rpow hIt_nn hIt_le (inv_nonneg.mpr (pow_nonneg zero_le_two K))
  refine hroot.trans ?_
  have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := pow_pos zero_lt_two K
  have h2K_inv_nn : (0 : ℝ) ≤ ((2 : ℝ) ^ K)⁻¹ := inv_nonneg.mpr h2K_pos.le
  have h2Km1_eq : ((2 ^ (K - 1) : ℕ) : ℝ) * ((2 : ℝ) ^ K)⁻¹ = 1 / 2 := by
    push_cast
    have h1 : (2 : ℝ) ^ K = 2 * (2 : ℝ) ^ (K - 1) := by
      conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ']
    rw [h1]
    have hne : (2 : ℝ) ^ (K - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
    field_simp [hne]
  have hsub_exp : (((2 ^ (K - 1) - 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ K)⁻¹ =
      (1 / 2 : ℝ) - ((2 : ℝ) ^ K)⁻¹ := by
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_one, sub_mul, one_mul, h2Km1_eq]
  have hB_pos : 0 ≤ B_val K := by
    dsimp only [B_val]; have : 0 ≤ ρ := (zero_lt_one.trans_le hρ_ge1).le; positivity
  rw [Real.mul_rpow (Real.exp_pos _).le hB_pos]
  dsimp only [B_val]
  have hρ_nn : 0 ≤ ρ := (zero_lt_one.trans_le hρ_ge1).le
  rw [Real.mul_rpow (mul_nonneg (pow_nonneg hA₀_pos.le _) (pow_nonneg hρ_nn _))
      (pow_nonneg hf2_pos.le _),
    Real.mul_rpow (pow_nonneg hA₀_pos.le _) (pow_nonneg (zero_lt_one.trans_le hρ_ge1).le _),
    ← Real.rpow_natCast A₀ _, ← Real.rpow_mul hA₀_pos.le, hsub_exp,
    ← Real.rpow_natCast ρ _, ← Real.rpow_mul (zero_lt_one.trans_le hρ_ge1).le,
    ← Real.rpow_natCast (∫ x, f x ^ 2) _, ← Real.rpow_mul hf2_pos.le, h2Km1_eq,
    ← Real.sqrt_eq_rpow]
  have h1_exp : Real.exp (4 * Γ * t) ^ ((2 : ℝ) ^ K)⁻¹ ≤ Real.exp (4 * Γ * t) := by
    rw [← Real.exp_mul]
    refine Real.exp_le_exp.mpr ?_
    have hinv_le1 : ((2 : ℝ) ^ K)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
    have h4gt : 0 ≤ 4 * Γ * t := by positivity
    nlinarith
  have hρ_le : ρ ^ (((2 ^ K - K - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ K)⁻¹) ≤ ρ := by
    have hexp_le1 : (((2 ^ K - K - 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ K)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ h2K_pos, one_mul]
      have hle : 2 ^ K - K - 1 ≤ 2 ^ K := by omega
      exact_mod_cast hle
    calc ρ ^ (((2 ^ K - K - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ K)⁻¹)
        ≤ ρ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hρ_ge1 hexp_le1
      _ = ρ := Real.rpow_one ρ
  have hA₀_expand : A₀ ^ ((1 / 2 : ℝ) - ((2 : ℝ) ^ K)⁻¹) ≤
      C_s * Real.exp (6 * (2 + (d : ℝ) / α) * Γ * t) *
        V_base ^ ((1 / 2 : ℝ) - ((2 : ℝ) ^ K)⁻¹) := by
    dsimp only [A₀]
    rw [Real.mul_rpow (mul_nonneg (zero_lt_one.trans_le hC_s_ge1).le (Real.exp_pos _).le)
        hV_base_pos.le,
      Real.mul_rpow (zero_lt_one.trans_le hC_s_ge1).le (Real.exp_pos _).le]
    have hexp_half : (1 / 2 : ℝ) - ((2 : ℝ) ^ K)⁻¹ ≤ 1 / 2 := by linarith
    have hCs_le : C_s ^ ((1 / 2 : ℝ) - ((2 : ℝ) ^ K)⁻¹) ≤ C_s :=
      (Real.rpow_le_rpow_of_exponent_le hC_s_ge1 (by linarith)).trans_eq (Real.rpow_one C_s)
    have hE_le : Real.exp (12 * (2 + (d : ℝ) / α) * Γ * t) ^ ((1 / 2 : ℝ) - ((2 : ℝ) ^ K)⁻¹) ≤
        Real.exp (6 * (2 + (d : ℝ) / α) * Γ * t) := by
      rw [← Real.exp_mul]
      refine Real.exp_le_exp.mpr ?_
      have hnn : 0 ≤ (2 + (d : ℝ) / α) * Γ * t := by positivity
      nlinarith
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hCs_le hE_le (Real.rpow_nonneg (Real.exp_pos _).le _)
        (zero_lt_one.trans_le hC_s_ge1).le)
      (Real.rpow_nonneg hV_base_pos.le _)
  have hcomb : Real.exp (4 * Γ * t) ^ ((2 : ℝ) ^ K)⁻¹ *
        (A₀ ^ ((1 / 2 : ℝ) - ((2 : ℝ) ^ K)⁻¹) *
          ρ ^ (((2 ^ K - K - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ K)⁻¹)) ≤
      C_CKS * Real.exp (C_exp * Γ * t) * V_base ^ ((1 / 2 : ℝ) - ((2 : ℝ) ^ K)⁻¹) := by
    have h1 := mul_le_mul hA₀_expand hρ_le
      (Real.rpow_nonneg (zero_lt_one.trans_le hρ_ge1).le _) (by positivity)
    have h2 := mul_le_mul h1_exp h1 (by positivity) (Real.exp_pos _).le
    refine h2.trans_eq ?_
    dsimp only [C_CKS, C_exp]
    rw [show (4 + 6 * (2 + (d : ℝ) / α)) * Γ * t =
      4 * Γ * t + 6 * (2 + (d : ℝ) / α) * Γ * t by ring, Real.exp_add]
    ring
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcomb (Real.sqrt_nonneg _)

end TiltedCKS

end ProbabilityTheory

end
