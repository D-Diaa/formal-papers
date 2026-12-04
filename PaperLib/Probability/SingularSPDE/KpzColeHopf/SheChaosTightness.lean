module

public import PaperLib.Probability.SingularSPDE.KpzColeHopf.SheChaosTime
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Uniform Space-Time Chaos Tightness and $L^{48}$ Kolmogorov Bounds

This module completes the $\varepsilon$-uniform Kolmogorov tightness estimates for the
renormalized mollified 1D multiplicative stochastic heat equation on $[0, T] \times \mathbb{T}^1$:

* `exists_norm_toLp_sheApproxChaosKernel_sub_time_le`: combines the head-noise term (Term 3) with
  the Markov-shift and renormalization-shift bounds from `SheChaosTime` to establish the uniform
  temporal $L^2(\Delta_n)$ increment estimate with exponent $1/16$.
* `exists_norm_toLp_sheApproxChaosKernel_sub_squareMap_le`: combined space-time $L^2(\Delta_n)$
  increment estimate along `squareMap T hT.le` with exponent $1/16$ in `squareDist a b`.
* `exists_lintegral_classicalHeatSol_sub_pow48_le`: uniform $L^{48}(\mu)$ Kolmogorov increment
  estimate with exponent $\beta = 3 > 2$ via Wiener chaos hypercontractivity
  (`chaos_series_memLp_two_mul`).
-/

open MeasureTheory Filter Set Topology ProbabilityTheory
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

namespace ProbabilityTheory.KpzColeHopf

section TightnessBounds

/-- Elementary fourth-power sum inequality $(a + b + c + d)^4 \le 64 (a^4 + b^4 + c^4 + d^4)$. -/
private lemma add_four_pow_four_le (a b c d : ℝ) :
    (a + b + c + d) ^ 4 ≤ 64 * (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) := by
  have h2 : ∀ u v : ℝ, (u + v) ^ 4 ≤ 8 * (u ^ 4 + v ^ 4) := fun u v ↦ by
    have hsq : (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by nlinarith [sq_nonneg (u - v)]
    have h4 : (u ^ 2 + v ^ 2) ^ 2 ≤ 2 * (u ^ 4 + v ^ 4) := by
      nlinarith [sq_nonneg (u ^ 2 - v ^ 2)]
    nlinarith [sq_nonneg (u + v)]
  calc (a + b + c + d) ^ 4 = ((a + b) + (c + d)) ^ 4 := by ring
    _ ≤ 8 * ((a + b) ^ 4 + (c + d) ^ 4) := h2 (a + b) (c + d)
    _ ≤ 8 * (8 * (a ^ 4 + b ^ 4) + 8 * (c ^ 4 + d ^ 4)) := by linarith [h2 a b, h2 c d]
    _ = 64 * (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) := by ring

/-- Elementary $k$-th power sum inequality $(a + b)^k \le 2^k (a^k + b^k)$ for $a, b \ge 0$. -/
private lemma add_pow_le_two_pow_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    (a + b) ^ k ≤ (2 : ℝ) ^ k * (a ^ k + b ^ k) := by
  rcases le_total a b with hle | hle
  · calc (a + b) ^ k ≤ (2 * b) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
      _ = (2 : ℝ) ^ k * b ^ k := mul_pow 2 b k
      _ ≤ (2 : ℝ) ^ k * (a ^ k + b ^ k) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg ha k)) (by positivity)
  · calc (a + b) ^ k ≤ (2 * a) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
      _ = (2 : ℝ) ^ k * a ^ k := mul_pow 2 a k
      _ ≤ (2 : ℝ) ^ k * (a ^ k + b ^ k) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hb k)) (by positivity)

/-- Pure algebraic reduction for the final step of `norm_toLp_time_term3_le`. -/
private lemma norm_toLp_time_term3_arith {T δ M C₄ L R₀ I v : ℝ} {k : ℕ}
    (hδ : 0 ≤ δ) (hM_nn : 0 ≤ M) (_hC₄ : 0 ≤ C₄) (hL_nn : 0 ≤ L) (hR₀_nn : 0 ≤ R₀)
    (_hv_nn : 0 ≤ v) (hv_sq : v ^ 2 = (((k + 1).factorial : ℝ)⁻¹) * I)
    (hI_le : I ≤ (M ^ 2 * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 2)) *
      (Real.sqrt C₄ * (16 * (Real.sqrt T + 1) * L * Real.sqrt δ) *
        (4 * (2 * R₀) ^ k * Real.sqrt (k.factorial : ℝ)))) :
    v ≤ M * (16 * Real.sqrt (Real.sqrt C₄ * (Real.sqrt T + 1) * L)) * δ ^ (1 / 4 : ℝ) *
      (Real.sqrt (8 * R₀ + 1)) ^ (k + 1) / ((k + 1).factorial : ℝ) ^ (1 / 4 : ℝ) := by
  have hkf_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hk1f_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (k + 1)
  have hfac_rel : (((k + 1).factorial : ℝ)⁻¹) * ((k + 1 : ℕ) : ℝ) *
      Real.sqrt (k.factorial : ℝ) ≤
      (2 : ℝ) ^ k / (((k + 1).factorial : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
    have hfac_succ : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ k
    have hsq_fac : (((k + 1).factorial : ℝ) ^ (1 / 4 : ℝ)) ^ 2 =
        Real.sqrt ((k + 1).factorial : ℝ) := by
      rw [← Real.rpow_natCast (_ ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hk1f_pos.le,
        Real.sqrt_eq_rpow]
      norm_num
    have h2k_ge : Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
      have hreal : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have hstep : (((k + 1).factorial : ℝ)⁻¹) * ((k + 1 : ℕ) : ℝ) *
        Real.sqrt (k.factorial : ℝ) =
        Real.sqrt ((k + 1 : ℕ) : ℝ) / Real.sqrt ((k + 1).factorial : ℝ) := by
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hsr_eq : Real.sqrt ((k + 1).factorial : ℝ) =
          Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt (k.factorial : ℝ) := by
        rw [hfac_succ, Real.sqrt_mul hk1_pos.le]
      rw [hsr_eq, hfac_succ]
      have hne1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := hk1_pos.ne'
      have hne2 : (k.factorial : ℝ) ≠ 0 := hkf_pos.ne'
      have hne3 : Real.sqrt ((k + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk1_pos).ne'
      have hne4 : Real.sqrt (k.factorial : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hkf_pos).ne'
      field_simp [hne1, hne2, hne3, hne4]
      exact Real.sq_sqrt hkf_pos.le
    rw [hsq_fac, hstep]
    exact div_le_div_of_nonneg_right h2k_ge (Real.sqrt_nonneg _)
  have hpow_le : (2 : ℝ) ^ k * (2 * R₀) ^ k * (2 : ℝ) ^ k ≤ (8 * R₀ + 1) ^ (k + 1) := by
    have h1 : (2 : ℝ) ^ k * (2 * R₀) ^ k * (2 : ℝ) ^ k = (8 * R₀) ^ k := by
      rw [← mul_pow, ← mul_pow]; congr 1; ring
    rw [h1, pow_succ]
    have h2 : (8 * R₀) ^ k ≤ (8 * R₀ + 1) ^ k :=
      pow_le_pow_left₀ (by positivity) (by linarith) k
    have h3 : (1 : ℝ) ≤ 8 * R₀ + 1 := by linarith
    have h4 : (0 : ℝ) ≤ (8 * R₀ + 1) ^ k := pow_nonneg (by positivity) k
    nlinarith
  have hstep1 : (((k + 1).factorial : ℝ)⁻¹) * I ≤
      M ^ 2 * (256 * (Real.sqrt C₄ * (Real.sqrt T + 1) * L)) * Real.sqrt δ *
        ((8 * R₀ + 1) ^ (k + 1) / (((k + 1).factorial : ℝ) ^ (1 / 4 : ℝ)) ^ 2) := by
    refine (mul_le_mul_of_nonneg_left hI_le (inv_nonneg.mpr hk1f_pos.le)).trans ?_
    have hre : (((k + 1).factorial : ℝ)⁻¹) *
        ((M ^ 2 * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 2)) *
          (Real.sqrt C₄ * (16 * (Real.sqrt T + 1) * L * Real.sqrt δ) *
            (4 * (2 * R₀) ^ k * Real.sqrt (k.factorial : ℝ)))) =
        M ^ 2 * (256 * (Real.sqrt C₄ * (Real.sqrt T + 1) * L)) * Real.sqrt δ *
          (((2 : ℝ) ^ k * (2 * R₀) ^ k) *
            ((((k + 1).factorial : ℝ)⁻¹) * ((k + 1 : ℕ) : ℝ) *
              Real.sqrt (k.factorial : ℝ))) := by
      have h2p : (2 : ℝ) ^ (k + 2) = 4 * (2 : ℝ) ^ k := by rw [pow_add]; norm_num; ring
      rw [h2p]; ring
    rw [hre]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ((2 : ℝ) ^ k * (2 * R₀) ^ k) *
          ((((k + 1).factorial : ℝ)⁻¹) * ((k + 1 : ℕ) : ℝ) * Real.sqrt (k.factorial : ℝ))
        ≤ ((2 : ℝ) ^ k * (2 * R₀) ^ k) *
            ((2 : ℝ) ^ k / (((k + 1).factorial : ℝ) ^ (1 / 4 : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hfac_rel (by positivity)
      _ = ((2 : ℝ) ^ k * (2 * R₀) ^ k * (2 : ℝ) ^ k) /
            (((k + 1).factorial : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by ring
      _ ≤ (8 * R₀ + 1) ^ (k + 1) / (((k + 1).factorial : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_right hpow_le (sq_nonneg _)
  have hsq_bd : v ^ 2 ≤
      (M * (16 * Real.sqrt (Real.sqrt C₄ * (Real.sqrt T + 1) * L)) * δ ^ (1 / 4 : ℝ) *
        (Real.sqrt (8 * R₀ + 1)) ^ (k + 1) / ((k + 1).factorial : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
    rw [hv_sq]
    refine hstep1.trans_eq ?_
    have hdq : (δ ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt δ := by
      rw [← Real.rpow_natCast (_ ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hδ, Real.sqrt_eq_rpow]
      norm_num
    have hRsq : (Real.sqrt (8 * R₀ + 1) ^ (k + 1)) ^ 2 = (8 * R₀ + 1) ^ (k + 1) := by
      rw [← pow_mul, mul_comm (k + 1) 2, pow_mul, Real.sq_sqrt (by positivity)]
    rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), hdq, hRsq]
    ring
  have hrhs_nn : 0 ≤ M * (16 * Real.sqrt (Real.sqrt C₄ * (Real.sqrt T + 1) * L)) *
      δ ^ (1 / 4 : ℝ) * (Real.sqrt (8 * R₀ + 1)) ^ (k + 1) /
        ((k + 1).factorial : ℝ) ^ (1 / 4 : ℝ) := by positivity
  nlinarith

/-- Term 3 (head-noise kernel increment) of the temporal chaos increment bound: bounds
`‖sheApproxChaosKernel ρ ε w₀ n t₂ x - brownianProd W_B K₁ n‖` in $L^2(\Delta_n)$ by
$M C_{\mathrm{hd}} \delta^{1/4} R_{\mathrm{hd}}^n / (n!)^{1/4}$. -/
private lemma norm_toLp_time_term3_le {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsSpatiallyEvenMollifier 1 ρ) {T ε t₁ t₂ : ℝ} (hT : 0 ≤ T)
    (hε : ε ∈ Ioc (0 : ℝ) 1) (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂T : t₂ ≤ T)
    (x : UnitAddTorus (Fin 1)) {w₀ : UnitAddTorus (Fin 1) → ℝ} (hw₀ : Continuous w₀)
    {M C₄ : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ y, |w₀ y| ≤ M) (hC₄ : 0 ≤ C₄)
    (hPhi4 : Integrable (fun q : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) ↦
        (renormFactor ρ ε t₂ (gluedWienerPath q.1) *
          renormFactor ρ ε t₂ (gluedWienerPath q.2)) ^ 4) kpzBM2Measure ∧
      ∫ q, (renormFactor ρ ε t₂ (gluedWienerPath q.1) *
          renormFactor ρ ε t₂ (gluedWienerPath q.2)) ^ 4 ∂kpzBM2Measure ≤ C₄ ^ 2)
    (n : ℕ) :
    let δ : ℝ := t₂ - t₁
    let L : ℝ := (∫ w : ℝ × (Fin 1 → ℝ), |ρ w|) ^ 2
    let R₀ : ℝ := 4 * (Real.sqrt T + 1) * L * Real.sqrt T
    let W_B : (ℕ → C(unitInterval, ℝ)) → ℝ := fun om ↦
      w₀ (torusBM x t₂ om) * renormFactor ρ ε t₂ (gluedWienerPath om)
    let K₁ : (ℕ → C(unitInterval, ℝ)) → ℝ × UnitAddTorus (Fin 1) → ℝ := fun om sy ↦
      pathNoiseKernel ρ ε t₁ (torusBM x δ om) (shiftPath δ.toNNReal (gluedWienerPath om)) sy
    ∀ (hgB : MemLp (brownianProd W_B K₁ n) 2 (orderedSimplexMeasure n)),
      ‖(memLp_sheApproxChaosKernel hρ.1 ε (ht₁.trans ht₁₂) hw₀ x n).toLp
          (sheApproxChaosKernel ρ ε w₀ n t₂ x) -
        hgB.toLp (brownianProd W_B K₁ n)‖ ≤
        M * (16 * Real.sqrt (Real.sqrt C₄ * (Real.sqrt T + 1) * L)) * δ ^ (1 / 4 : ℝ) *
          (Real.sqrt (8 * R₀ + 1)) ^ n / (n.factorial : ℝ) ^ (1 / 4 : ℝ) := by
  intro δ L R₀ W_B K₁ hgB
  have hδ : 0 ≤ δ := sub_nonneg.mpr ht₁₂
  have hδT : δ ≤ T := by dsimp only [δ]; linarith
  have ht₂ : 0 ≤ t₂ := ht₁.trans ht₁₂
  have ht₁T : t₁ ≤ T := ht₁₂.trans ht₂T
  have hL_nn : 0 ≤ L := sq_nonneg _
  have hR₀_nn : 0 ≤ R₀ := by dsimp only [R₀]; positivity
  let hg2 := memLp_sheApproxChaosKernel hρ.1 ε ht₂ hw₀ x n
  cases n with
  | zero =>
    have heq_fn : sheApproxChaosKernel ρ ε w₀ 0 t₂ x = brownianProd W_B K₁ 0 := by
      funext z; simp [sheApproxChaosKernel_apply, brownianProd_apply, W_B]
    have heq_lp : hg2.toLp (sheApproxChaosKernel ρ ε w₀ 0 t₂ x) =
        hgB.toLp (brownianProd W_B K₁ 0) :=
      MemLp.toLp_congr hg2 hgB (.of_forall fun z ↦ congrFun heq_fn z)
    rw [heq_lp, sub_self, norm_zero]
    positivity
  | succ k =>
    let K₂ : (ℕ → C(unitInterval, ℝ)) → ℝ × UnitAddTorus (Fin 1) → ℝ := fun om sy ↦
      pathNoiseKernel ρ ε t₂ x (gluedWienerPath om) sy
    let H : (ℕ → C(unitInterval, ℝ)) → ℝ × UnitAddTorus (Fin 1) → ℝ := fun om sy ↦
      headNoiseKernel ρ ε δ t₂ x (gluedWienerPath om) sy
    have hshe_eq : sheApproxChaosKernel ρ ε w₀ (k + 1) t₂ x = brownianProd W_B K₂ (k + 1) := by
      funext z; rw [sheApproxChaosKernel_apply, brownianProd_apply]
    obtain ⟨E₂, hE₂_nn, hE₂⟩ := exists_bound_renormFactor hρ.1 ε ht₂
    obtain ⟨K_p1, hKp1_nn, hKp1⟩ := exists_bound_pathNoiseKernel hρ.1 ε ht₁
    obtain ⟨K_p2, hKp2_nn, hKp2⟩ := exists_bound_pathNoiseKernel hρ.1 ε ht₂
    obtain ⟨R_t, hRt_nn, hRt_zero⟩ := exists_time_support_torusPeriodizedKernel hρ.1.2.1 ε
    have hW_B_m : Measurable W_B :=
      (hw₀.measurable.comp (measurable_torusBM x t₂)).mul
        ((continuous_renormFactor hρ.1 ε ht₂).measurable.comp measurable_gluedWienerPath)
    have hW_B_bd : ∀ om, |W_B om| ≤ M * E₂ := fun om ↦ by
      dsimp only [W_B]
      have hp : 0 < renormFactor ρ ε t₂ (gluedWienerPath om) := by
        rw [renormFactor_apply]; exact Real.exp_pos _
      rw [abs_mul, abs_of_pos hp]; exact mul_le_mul (hM _) (hE₂ _) hp.le hM_nn
    have hK₁_m : Measurable (Function.uncurry K₁) := by
      have heq : Function.uncurry K₁ = fun q : (ℕ → C(unitInterval, ℝ)) ×
          (ℝ × UnitAddTorus (Fin 1)) ↦
          pathNoiseKernel ρ ε t₁ 0 (shiftPath δ.toNNReal (gluedWienerPath q.1))
            (q.2.1, q.2.2 - torusBM x δ q.1) :=
        funext fun q ↦ pathNoiseKernel_translate ρ ε t₁ (torusBM x δ q.1) _ q.2
      rw [heq]
      exact (continuous_pathNoiseKernel_joint hρ.1 ε t₁ 0).measurable.comp
        (((measurable_shiftPath δ.toNNReal).comp
          (measurable_gluedWienerPath.comp measurable_fst)).prodMk
          ((measurable_fst.comp measurable_snd).prodMk
            ((measurable_snd.comp measurable_snd).sub
              ((measurable_torusBM x δ).comp measurable_fst))))
    have hK₂_m : Measurable (Function.uncurry K₂) :=
      (continuous_pathNoiseKernel_joint hρ.1 ε t₂ x).measurable.comp
        ((measurable_gluedWienerPath.comp measurable_fst).prodMk measurable_snd)
    have hK₁_bd : ∀ om sy, |K₁ om sy| ≤ K_p1 := fun om sy ↦ hKp1 (torusBM x δ om) _ sy
    have hK₂_bd : ∀ om sy, |K₂ om sy| ≤ K_p2 := fun om sy ↦ hKp2 x _ sy
    have hK₁_supp : ∀ om sy, t₂ + R_t + 1 < |sy.1| → K₁ om sy = 0 := fun om sy hgt ↦ by
      dsimp only [K₁]; rw [pathNoiseKernel_apply]
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ hRt_zero _ ?_ _
      have htri := abs_sub_abs_le_abs_sub sy.1 (t₁ - u)
      have htu : |t₁ - u| ≤ t₁ := abs_le.mpr ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩
      rw [abs_sub_comm sy.1 (t₁ - u)] at htri; linarith
    have hK₂_supp : ∀ om sy, t₂ + R_t + 1 < |sy.1| → K₂ om sy = 0 := fun om sy hgt ↦ by
      dsimp only [K₂]; rw [pathNoiseKernel_apply]
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ hRt_zero _ ?_ _
      have htri := abs_sub_abs_le_abs_sub sy.1 (t₂ - u)
      have htu : |t₂ - u| ≤ t₂ := abs_le.mpr ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩
      rw [abs_sub_comm sy.1 (t₂ - u)] at htri; linarith
    have hK₂_split : ∀ om sy, K₂ om sy = H om sy + K₁ om sy := fun om sy ↦ by
      have hsp := pathNoiseKernel_split hρ.1 ε ht₁ ht₁₂ x (gluedWienerPath om) sy
      simpa only [K₂, H, K₁, torusBM_apply, gluedWienerPath_apply] using hsp
    have hK₂_lp : ∀ om, MemLp (K₂ om) 2 (torusSpaceTimeMeasure 1) := fun om ↦ by
      have heq : K₂ om = headNoiseKernel ρ ε t₂ t₂ x (gluedWienerPath om) :=
        funext fun sy ↦ (headNoiseKernel_self ρ ε t₂ x _ sy).symm
      rw [heq]; exact headNoiseKernel_memLp_two hρ.1 ε ht₂ x (gluedWienerPath om)
    have hH_lp : ∀ om, MemLp (H om) 2 (torusSpaceTimeMeasure 1) := fun om ↦
      headNoiseKernel_memLp_two hρ.1 ε hδ x (gluedWienerPath om)
    have hK₁_lp : ∀ om, MemLp (K₁ om) 2 (torusSpaceTimeMeasure 1) := fun om ↦ by
      have heq : K₁ om = K₂ om - H om :=
        funext fun sy ↦ by dsimp only [Pi.sub_apply]; linarith [hK₂_split om sy]
      rw [heq]; exact (hK₂_lp om).sub (hH_lp om)
    let Y22 : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) → ℝ := fun p ↦
      ∫ sy, K₂ p.1 sy * K₂ p.2 sy ∂torusSpaceTimeMeasure 1
    let Y21 : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) → ℝ := fun p ↦
      ∫ sy, K₂ p.1 sy * K₁ p.2 sy ∂torusSpaceTimeMeasure 1
    let Y12 : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) → ℝ := fun p ↦
      ∫ sy, K₁ p.1 sy * K₂ p.2 sy ∂torusSpaceTimeMeasure 1
    let Y11 : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) → ℝ := fun p ↦
      ∫ sy, K₁ p.1 sy * K₁ p.2 sy ∂torusSpaceTimeMeasure 1
    let R12 : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) → ℝ := fun p ↦
      rectPairCov ρ ε δ t₂ 0 (gluedWienerPath p.1) (gluedWienerPath p.2)
    let R21 : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) → ℝ := fun p ↦
      rectPairCov ρ ε δ t₂ 0 (gluedWienerPath p.2) (gluedWienerPath p.1)
    let Rdd : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) → ℝ := fun p ↦
      rectPairCov ρ ε δ δ 0 (gluedWienerPath p.1) (gluedWienerPath p.2)
    have hmul_int : ∀ {f g : ℝ × UnitAddTorus (Fin 1) → ℝ},
        MemLp f 2 (torusSpaceTimeMeasure 1) → MemLp g 2 (torusSpaceTimeMeasure 1) →
        Integrable (fun sy ↦ f sy * g sy) (torusSpaceTimeMeasure 1) := fun hf hg ↦
      (hf.integrable_mul hg).congr (.of_forall fun _ ↦ rfl)
    have hY22_eq : ∀ p, Y22 p =
        rectPairCov ρ ε t₂ t₂ 0 (gluedWienerPath p.1) (gluedWienerPath p.2) := fun p ↦ by
      have h := integral_headNoiseKernel_mul (s₂ := t₂) (t₂ := t₂) hρ hε.1 ht₂ x
        (gluedWienerPath p.1) (gluedWienerPath p.2)
      simpa only [headNoiseKernel_self] using h
    have hY11_eq : ∀ p, Y11 p =
        pairCov ρ ε t₁ (torusBM x δ p.1 - torusBM x δ p.2)
          (shiftPath δ.toNNReal (gluedWienerPath p.1))
          (shiftPath δ.toNNReal (gluedWienerPath p.2)) := fun p ↦
      integral_pathNoiseKernel_mul_eq_pairCov hρ hε.1 ht₁ (torusBM x δ p.1) (torusBM x δ p.2) _ _
    have hY21_eq : ∀ p, Y21 p = Y22 p - R21 p := fun p ↦ by
      dsimp only [Y21, Y22, R21]
      have hsub : (fun sy ↦ K₂ p.1 sy * K₁ p.2 sy) =
          fun sy ↦ K₂ p.1 sy * K₂ p.2 sy - H p.2 sy * K₂ p.1 sy :=
        funext fun sy ↦ by rw [hK₂_split p.2 sy]; ring
      rw [hsub, integral_sub (hmul_int (hK₂_lp p.1) (hK₂_lp p.2))
        (hmul_int (hH_lp p.2) (hK₂_lp p.1))]
      congr 1
      have h := integral_headNoiseKernel_mul (s₂ := t₂) (t₂ := t₂) hρ hε.1 hδ x
        (gluedWienerPath p.2) (gluedWienerPath p.1)
      simpa only [headNoiseKernel_self] using h
    have hY12_eq : ∀ p, Y12 p = Y22 p - R12 p := fun p ↦ by
      dsimp only [Y12, Y22, R12]
      have hsub : (fun sy ↦ K₁ p.1 sy * K₂ p.2 sy) =
          fun sy ↦ K₂ p.1 sy * K₂ p.2 sy - H p.1 sy * K₂ p.2 sy :=
        funext fun sy ↦ by rw [hK₂_split p.1 sy]; ring
      rw [hsub, integral_sub (hmul_int (hK₂_lp p.1) (hK₂_lp p.2))
        (hmul_int (hH_lp p.1) (hK₂_lp p.2))]
      congr 1
      have h := integral_headNoiseKernel_mul (s₂ := t₂) (t₂ := t₂) hρ hε.1 hδ x
        (gluedWienerPath p.1) (gluedWienerPath p.2)
      simpa only [headNoiseKernel_self] using h
    have hY12_sub_Y11 : ∀ p, Y12 p - Y11 p = R21 p - Rdd p := fun p ↦ by
      dsimp only [Y12, Y11, R21, Rdd]
      rw [← integral_sub (hmul_int (hK₁_lp p.1) (hK₂_lp p.2))
        (hmul_int (hK₁_lp p.1) (hK₁_lp p.2))]
      have hsub : (fun sy ↦ K₁ p.1 sy * K₂ p.2 sy - K₁ p.1 sy * K₁ p.2 sy) =
          fun sy ↦ H p.2 sy * K₂ p.1 sy - H p.1 sy * H p.2 sy :=
        funext fun sy ↦ by rw [hK₂_split p.1 sy, hK₂_split p.2 sy]; ring
      rw [hsub, integral_sub (hmul_int (hH_lp p.2) (hK₂_lp p.1))
        (hmul_int (hH_lp p.1) (hH_lp p.2))]
      congr 1
      · have h := integral_headNoiseKernel_mul (s₂ := t₂) (t₂ := t₂) hρ hε.1 hδ x
          (gluedWienerPath p.2) (gluedWienerPath p.1)
        simpa only [headNoiseKernel_self] using h
      · exact integral_headNoiseKernel_mul (s₂ := δ) (t₂ := t₂) hρ hε.1 hδ x
          (gluedWienerPath p.1) (gluedWienerPath p.2)
    have hR12_m : Measurable R12 :=
      (continuous_rectPairCov hρ.1 ε δ t₂ 0).measurable.comp
        ((measurable_gluedWienerPath.comp measurable_fst).prodMk
          (measurable_gluedWienerPath.comp measurable_snd))
    have hR21_m : Measurable R21 :=
      (continuous_rectPairCov hρ.1 ε δ t₂ 0).measurable.comp
        ((measurable_gluedWienerPath.comp measurable_snd).prodMk
          (measurable_gluedWienerPath.comp measurable_fst))
    have hRdd_m : Measurable Rdd :=
      (continuous_rectPairCov hρ.1 ε δ δ 0).measurable.comp
        ((measurable_gluedWienerPath.comp measurable_fst).prodMk
          (measurable_gluedWienerPath.comp measurable_snd))
    have hY22_m : Measurable Y22 := by
      have heq : Y22 = fun p ↦
          rectPairCov ρ ε t₂ t₂ 0 (gluedWienerPath p.1) (gluedWienerPath p.2) :=
        funext hY22_eq
      rw [heq]
      exact (continuous_rectPairCov hρ.1 ε t₂ t₂ 0).measurable.comp
        ((measurable_gluedWienerPath.comp measurable_fst).prodMk
          (measurable_gluedWienerPath.comp measurable_snd))
    have hY11_m : Measurable Y11 :=
      ((hK₁_m.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        (hK₁_m.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
        |>.stronglyMeasurable.integral_prod_right.measurable
    have hY21_m : Measurable Y21 := by
      have heq : Y21 = fun p ↦ Y22 p - R21 p := funext hY21_eq
      rw [heq]; exact hY22_m.sub hR21_m
    have hY12_m : Measurable Y12 := by
      have heq : Y12 = fun p ↦ Y22 p - R12 p := funext hY12_eq
      rw [heq]; exact hY22_m.sub hR12_m
    obtain ⟨B22, hB22_nn, hB22⟩ := abs_rectPairCov_le_const hρ.1 ε ht₂ ht₂
    obtain ⟨B12, hB12_nn, hB12⟩ := abs_rectPairCov_le_const hρ.1 ε hδ ht₂
    obtain ⟨B11, hB11_nn, hB11⟩ := abs_rectPairCov_le_const hρ.1 ε ht₁ ht₁
    obtain ⟨Bdd, hBdd_nn, hBdd⟩ := abs_rectPairCov_le_const hρ.1 ε hδ hδ
    have hint_Y : ∀ (Y : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) → ℝ) (BY : ℝ),
        0 ≤ BY → Measurable Y → (∀ p, |Y p| ≤ BY) →
        Integrable (fun p ↦ W_B p.1 * W_B p.2 * Y p ^ (k + 1)) kpzBM2Measure :=
      fun Y BY hBY hYm hYb ↦
        Integrable.of_bound
          ((((hW_B_m.comp measurable_fst).mul (hW_B_m.comp measurable_snd)).mul
            (hYm.pow_const (k + 1))).aestronglyMeasurable)
          ((M * E₂) ^ 2 * BY ^ (k + 1)) (.of_forall fun p ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, sq]
            exact mul_le_mul (mul_le_mul (hW_B_bd p.1) (hW_B_bd p.2) (abs_nonneg _) (by positivity))
              (pow_le_pow_left₀ (abs_nonneg _) (hYb p) (k + 1))
              (pow_nonneg (abs_nonneg _) _) (by positivity))
    have hi22 : Integrable (fun p ↦ W_B p.1 * W_B p.2 * Y22 p ^ (k + 1)) kpzBM2Measure :=
      hint_Y Y22 B22 hB22_nn hY22_m fun p ↦ by rw [hY22_eq p]; exact hB22 0 _ _
    have hi21 : Integrable (fun p ↦ W_B p.1 * W_B p.2 * Y21 p ^ (k + 1)) kpzBM2Measure :=
      hint_Y Y21 (B22 + B12) (by positivity) hY21_m fun p ↦ by
        rw [hY21_eq p]
        exact (abs_sub _ _).trans (add_le_add (by rw [hY22_eq p]; exact hB22 0 _ _) (hB12 0 _ _))
    have hi12 : Integrable (fun p ↦ W_B p.1 * W_B p.2 * Y12 p ^ (k + 1)) kpzBM2Measure :=
      hint_Y Y12 (B22 + B12) (by positivity) hY12_m fun p ↦ by
        rw [hY12_eq p]
        exact (abs_sub _ _).trans (add_le_add (by rw [hY22_eq p]; exact hB22 0 _ _) (hB12 0 _ _))
    have hi11 : Integrable (fun p ↦ W_B p.1 * W_B p.2 * Y11 p ^ (k + 1)) kpzBM2Measure :=
      hint_Y Y11 B11 hB11_nn hY11_m fun p ↦ by
        rw [hY11_eq p, pairCov_apply]; exact hB11 _ _ _
    have hsq : ‖hg2.toLp (sheApproxChaosKernel ρ ε w₀ (k + 1) t₂ x) -
        hgB.toLp (brownianProd W_B K₁ (k + 1))‖ ^ 2 =
        (((k + 1).factorial : ℝ)⁻¹) * ∫ p, W_B p.1 * W_B p.2 *
          (Y22 p ^ (k + 1) - Y21 p ^ (k + 1) - Y12 p ^ (k + 1) + Y11 p ^ (k + 1))
          ∂kpzBM2Measure := by
      rw [← MemLp.toLp_sub hg2 hgB, norm_sq_toLp_eq_integral_sq (hg2.sub hgB)]
      have hg2_bp : MemLp (brownianProd W_B K₂ (k + 1)) 2 (orderedSimplexMeasure (k + 1)) := by
        rw [← hshe_eq]; exact hg2
      have hexp : (fun z ↦ (sheApproxChaosKernel ρ ε w₀ (k + 1) t₂ x z -
          brownianProd W_B K₁ (k + 1) z) ^ 2) =
          fun z ↦ ((brownianProd W_B K₂ (k + 1) z * brownianProd W_B K₂ (k + 1) z -
            brownianProd W_B K₂ (k + 1) z * brownianProd W_B K₁ (k + 1) z) -
            brownianProd W_B K₁ (k + 1) z * brownianProd W_B K₂ (k + 1) z) +
            brownianProd W_B K₁ (k + 1) z * brownianProd W_B K₁ (k + 1) z :=
        funext fun z ↦ by rw [hshe_eq]; ring
      have hmul22 : Integrable (fun z ↦ brownianProd W_B K₂ (k + 1) z *
          brownianProd W_B K₂ (k + 1) z) (orderedSimplexMeasure (k + 1)) :=
        (hg2_bp.integrable_mul hg2_bp).congr (.of_forall fun _ ↦ rfl)
      have hmul21 : Integrable (fun z ↦ brownianProd W_B K₂ (k + 1) z *
          brownianProd W_B K₁ (k + 1) z) (orderedSimplexMeasure (k + 1)) :=
        (hg2_bp.integrable_mul hgB).congr (.of_forall fun _ ↦ rfl)
      have hmul12 : Integrable (fun z ↦ brownianProd W_B K₁ (k + 1) z *
          brownianProd W_B K₂ (k + 1) z) (orderedSimplexMeasure (k + 1)) :=
        (hgB.integrable_mul hg2_bp).congr (.of_forall fun _ ↦ rfl)
      have hmul11 : Integrable (fun z ↦ brownianProd W_B K₁ (k + 1) z *
          brownianProd W_B K₁ (k + 1) z) (orderedSimplexMeasure (k + 1)) :=
        (hgB.integrable_mul hgB).congr (.of_forall fun _ ↦ rfl)
      have h22_21 : Integrable (fun z ↦ brownianProd W_B K₂ (k + 1) z *
          brownianProd W_B K₂ (k + 1) z - brownianProd W_B K₂ (k + 1) z *
          brownianProd W_B K₁ (k + 1) z) (orderedSimplexMeasure (k + 1)) := hmul22.sub hmul21
      have h22_12 : Integrable (fun z ↦ (brownianProd W_B K₂ (k + 1) z *
          brownianProd W_B K₂ (k + 1) z - brownianProd W_B K₂ (k + 1) z *
          brownianProd W_B K₁ (k + 1) z) - brownianProd W_B K₁ (k + 1) z *
          brownianProd W_B K₂ (k + 1) z) (orderedSimplexMeasure (k + 1)) := h22_21.sub hmul12
      dsimp only [Pi.sub_apply]
      rw [hexp, integral_add h22_12 hmul11, integral_sub h22_21 hmul12,
        integral_sub hmul22 hmul21]
      have hI22 := integral_brownianProd_mul_eq (by positivity) (by positivity) hKp2_nn
        (by positivity) hW_B_m hW_B_bd hW_B_m hW_B_bd hK₂_m hK₂_bd hK₂_supp hK₂_m hK₂_bd (k + 1)
      have hI21 := integral_brownianProd_mul_eq (by positivity) (by positivity) hKp2_nn
        (by positivity) hW_B_m hW_B_bd hW_B_m hW_B_bd hK₂_m hK₂_bd hK₂_supp hK₁_m hK₁_bd (k + 1)
      have hI12 := integral_brownianProd_mul_eq (by positivity) (by positivity) hKp1_nn
        (by positivity) hW_B_m hW_B_bd hW_B_m hW_B_bd hK₁_m hK₁_bd hK₁_supp hK₂_m hK₂_bd (k + 1)
      have hI11 := integral_brownianProd_mul_eq (by positivity) (by positivity) hKp1_nn
        (by positivity) hW_B_m hW_B_bd hW_B_m hW_B_bd hK₁_m hK₁_bd hK₁_supp hK₁_m hK₁_bd (k + 1)
      rw [hI22, hI21, hI12, hI11]
      have hcomb : (((k + 1).factorial : ℝ)⁻¹ * ∫ p, W_B p.1 * W_B p.2 * Y22 p ^ (k + 1)
            ∂kpzBM2Measure -
          ((k + 1).factorial : ℝ)⁻¹ * ∫ p, W_B p.1 * W_B p.2 * Y21 p ^ (k + 1)
            ∂kpzBM2Measure -
          ((k + 1).factorial : ℝ)⁻¹ * ∫ p, W_B p.1 * W_B p.2 * Y12 p ^ (k + 1)
            ∂kpzBM2Measure +
          ((k + 1).factorial : ℝ)⁻¹ * ∫ p, W_B p.1 * W_B p.2 * Y11 p ^ (k + 1)
            ∂kpzBM2Measure) =
          ((k + 1).factorial : ℝ)⁻¹ *
            ((((∫ p, W_B p.1 * W_B p.2 * Y22 p ^ (k + 1) ∂kpzBM2Measure) -
              (∫ p, W_B p.1 * W_B p.2 * Y21 p ^ (k + 1) ∂kpzBM2Measure)) -
              (∫ p, W_B p.1 * W_B p.2 * Y12 p ^ (k + 1) ∂kpzBM2Measure)) +
              (∫ p, W_B p.1 * W_B p.2 * Y11 p ^ (k + 1) ∂kpzBM2Measure)) := by ring
      have hi22_21 : Integrable (fun p ↦ W_B p.1 * W_B p.2 * Y22 p ^ (k + 1) -
          W_B p.1 * W_B p.2 * Y21 p ^ (k + 1)) kpzBM2Measure := hi22.sub hi21
      have hi22_12 : Integrable (fun p ↦ W_B p.1 * W_B p.2 * Y22 p ^ (k + 1) -
          W_B p.1 * W_B p.2 * Y21 p ^ (k + 1) -
          W_B p.1 * W_B p.2 * Y12 p ^ (k + 1)) kpzBM2Measure := hi22_21.sub hi12
      rw [hcomb, ← integral_sub hi22 hi21, ← integral_sub hi22_21 hi12,
        ← integral_add hi22_12 hi11]
      congr 1; refine integral_congr_ae (.of_forall fun p ↦ ?_); ring
    let A : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) → ℝ := fun p ↦
      renormFactor ρ ε t₂ (gluedWienerPath p.1) * renormFactor ρ ε t₂ (gluedWienerPath p.2)
    let B : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) → ℝ := fun p ↦
      |R21 p| + |Rdd p|
    let D : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) → ℝ := fun p ↦
      |Y22 p| ^ k + |Y11 p| ^ k + |R21 p| ^ k + |R12 p| ^ k
    have hA_nn : ∀ p, 0 ≤ A p := fun p ↦ by
      dsimp only [A]; rw [renormFactor_apply, renormFactor_apply]; positivity
    have hA_m : Measurable A :=
      ((continuous_renormFactor hρ.1 ε ht₂).measurable.comp
        (measurable_gluedWienerPath.comp measurable_fst)).mul
      ((continuous_renormFactor hρ.1 ε ht₂).measurable.comp
        (measurable_gluedWienerPath.comp measurable_snd))
    have hB_m : Measurable B :=
      (continuous_abs.measurable.comp hR21_m).add (continuous_abs.measurable.comp hRdd_m)
    have hD_m : Measurable D :=
      ((((continuous_abs.measurable.comp hY22_m).pow_const k).add
        ((continuous_abs.measurable.comp hY11_m).pow_const k)).add
        ((continuous_abs.measurable.comp hR21_m).pow_const k)).add
        ((continuous_abs.measurable.comp hR12_m).pow_const k)
    have hswap_eq : ∀ m : ℕ, ∫ p, |R21 p| ^ m ∂kpzBM2Measure =
        ∫ p, |R12 p| ^ m ∂kpzBM2Measure := fun m ↦ by
      have hmp : MeasurePreserving (MeasurableEquiv.prodComm) kpzBM2Measure kpzBM2Measure := by
        rw [kpzBM2Measure_def]; exact Measure.measurePreserving_swap
      exact hmp.integral_comp' (g := fun p ↦ |R12 p| ^ m)
    have hB2_int : Integrable (fun p ↦ B p ^ 2) kpzBM2Measure :=
      Integrable.of_bound (hB_m.pow_const 2).aestronglyMeasurable ((B12 + Bdd) ^ 2)
        (.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (abs_nonneg _))
            (add_le_add (hB12 0 _ _) (hBdd 0 _ _)) 2)
    have hD4_int : Integrable (fun p ↦ D p ^ 4) kpzBM2Measure :=
      Integrable.of_bound (hD_m.pow_const 4).aestronglyMeasurable
        ((B22 ^ k + B11 ^ k + B12 ^ k + B12 ^ k) ^ 4) (.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (by dsimp only [D]; positivity) 4)]
          refine pow_le_pow_left₀ (by dsimp only [D]; positivity) ?_ 4
          refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
          · exact pow_le_pow_left₀ (abs_nonneg _) (by rw [hY22_eq p]; exact hB22 0 _ _) k
          · exact pow_le_pow_left₀ (abs_nonneg _)
              (by rw [hY11_eq p, pairCov_apply]; exact hB11 _ _ _) k
          · exact pow_le_pow_left₀ (abs_nonneg _) (hB12 0 _ _) k
          · exact pow_le_pow_left₀ (abs_nonneg _) (hB12 0 _ _) k)
    have hsqA4 : Real.sqrt (Real.sqrt (∫ p, A p ^ 4 ∂kpzBM2Measure)) ≤ Real.sqrt C₄ := by
      calc Real.sqrt (Real.sqrt (∫ p, A p ^ 4 ∂kpzBM2Measure))
          ≤ Real.sqrt (Real.sqrt (C₄ ^ 2)) := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hPhi4.2)
        _ = Real.sqrt C₄ := by rw [Real.sqrt_sq hC₄]
    have hB2_bd : ∫ p, B p ^ 2 ∂kpzBM2Measure ≤
        (16 * (Real.sqrt T + 1) * L) ^ 2 * δ := by
      have hR21_2_int : Integrable (fun p ↦ |R21 p| ^ 2) kpzBM2Measure :=
        Integrable.of_bound
          ((continuous_abs.measurable.comp hR21_m).pow_const 2).aestronglyMeasurable
          (B12 ^ 2) (.of_forall fun p ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hB12 0 _ _) 2)
      have hRdd_2_int : Integrable (fun p ↦ |Rdd p| ^ 2) kpzBM2Measure :=
        Integrable.of_bound
          ((continuous_abs.measurable.comp hRdd_m).pow_const 2).aestronglyMeasurable
          (Bdd ^ 2) (.of_forall fun p ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hBdd 0 _ _) 2)
      have hle2 : ∀ p, B p ^ 2 ≤ 2 * (|R21 p| ^ 2 + |Rdd p| ^ 2) := fun p ↦ by
        dsimp only [B]; nlinarith [sq_nonneg (|R21 p| - |Rdd p|)]
      have hm1 : ∫ p, |R21 p| ^ 2 ∂kpzBM2Measure ≤
          Real.sqrt 2 * (4 * (Real.sqrt T + 1) * L) ^ 2 * δ := by
        rw [hswap_eq 2]
        have h := integral_abs_rectPairCov_pow_le hρ.1 hε.1 hδ hδT ht₂ 0 2
        have h2f : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
        have h2d : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
        simpa only [L, h2f, h2d, Real.rpow_one] using h
      have hm2 : ∫ p, |Rdd p| ^ 2 ∂kpzBM2Measure ≤
          Real.sqrt 2 * (4 * (Real.sqrt T + 1) * L) ^ 2 * δ := by
        have h := integral_abs_rectPairCov_pow_le hρ.1 hε.1 hδ hδT hδ 0 2
        have h2f : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
        have h2d : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
        simpa only [L, h2f, h2d, Real.rpow_one] using h
      have hsqrt2 : Real.sqrt 2 ≤ 4 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      calc ∫ p, B p ^ 2 ∂kpzBM2Measure
          ≤ ∫ p, 2 * (|R21 p| ^ 2 + |Rdd p| ^ 2) ∂kpzBM2Measure :=
            integral_mono hB2_int ((hR21_2_int.add hRdd_2_int).const_mul 2) hle2
        _ = 2 * ((∫ p, |R21 p| ^ 2 ∂kpzBM2Measure) + ∫ p, |Rdd p| ^ 2 ∂kpzBM2Measure) := by
            rw [integral_const_mul, integral_add hR21_2_int hRdd_2_int]
        _ ≤ 2 * (Real.sqrt 2 * (4 * (Real.sqrt T + 1) * L) ^ 2 * δ +
              Real.sqrt 2 * (4 * (Real.sqrt T + 1) * L) ^ 2 * δ) :=
            mul_le_mul_of_nonneg_left (add_le_add hm1 hm2) (by norm_num)
        _ = (4 * Real.sqrt 2) * ((4 * (Real.sqrt T + 1) * L) ^ 2 * δ) := by ring
        _ ≤ 16 * ((4 * (Real.sqrt T + 1) * L) ^ 2 * δ) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (16 * (Real.sqrt T + 1) * L) ^ 2 * δ := by ring
    have hsqB2 : Real.sqrt (∫ p, B p ^ 2 ∂kpzBM2Measure) ≤
        16 * (Real.sqrt T + 1) * L * Real.sqrt δ := by
      calc Real.sqrt (∫ p, B p ^ 2 ∂kpzBM2Measure)
          ≤ Real.sqrt ((16 * (Real.sqrt T + 1) * L) ^ 2 * δ) := Real.sqrt_le_sqrt hB2_bd
        _ = 16 * (Real.sqrt T + 1) * L * Real.sqrt δ := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hmom_bound : ∀ {s : ℝ}, 0 ≤ s → s ≤ T →
        Real.sqrt ((4 * k).factorial : ℝ) * (4 * (Real.sqrt T + 1) * L) ^ (4 * k) *
          s ^ (((4 * k : ℕ) : ℝ) / 2) ≤ ((2 * R₀) ^ k * Real.sqrt (k.factorial : ℝ)) ^ 4 := by
      intro s hs hsT
      have ht_pow : s ^ (((4 * k : ℕ) : ℝ) / 2) ≤ (Real.sqrt T) ^ (4 * k) := by
        have hexp : ((4 * k : ℕ) : ℝ) / 2 = ((2 * k : ℕ) : ℝ) := by push_cast; ring
        have h4k : 4 * k = 2 * (2 * k) := by omega
        have hsqT : (Real.sqrt T) ^ (4 * k) = T ^ (2 * k) := by
          rw [h4k, pow_mul, Real.sq_sqrt hT]
        rw [hexp, Real.rpow_natCast, hsqT]
        exact pow_le_pow_left₀ hs hsT (2 * k)
      have hfac : Real.sqrt ((4 * k).factorial : ℝ) ≤ (16 : ℝ) ^ k * (k.factorial : ℝ) ^ 2 := by
        calc Real.sqrt ((4 * k).factorial : ℝ)
            ≤ Real.sqrt ((256 : ℝ) ^ k * (k.factorial : ℝ) ^ 4) :=
              Real.sqrt_le_sqrt (factorial_four_mul_le k)
          _ = Real.sqrt (((16 : ℝ) ^ k * (k.factorial : ℝ) ^ 2) ^ 2) := by
              congr 1; rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
          _ = (16 : ℝ) ^ k * (k.factorial : ℝ) ^ 2 := Real.sqrt_sq (by positivity)
      calc Real.sqrt ((4 * k).factorial : ℝ) * (4 * (Real.sqrt T + 1) * L) ^ (4 * k) *
            s ^ (((4 * k : ℕ) : ℝ) / 2)
          ≤ ((16 : ℝ) ^ k * (k.factorial : ℝ) ^ 2) * (4 * (Real.sqrt T + 1) * L) ^ (4 * k) *
              (Real.sqrt T) ^ (4 * k) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hfac (by positivity))
              ht_pow (Real.rpow_nonneg hs _) (by positivity)
        _ = ((2 * R₀) ^ k * Real.sqrt (k.factorial : ℝ)) ^ 4 := by
            have h24 : (2 : ℝ) ^ (4 * k) = (16 : ℝ) ^ k := by rw [pow_mul]; norm_num
            have h4eq : (4 : ℕ) = 2 * 2 := rfl
            have hf4 : Real.sqrt (k.factorial : ℝ) ^ 4 = (k.factorial : ℝ) ^ 2 := by
              rw [h4eq, pow_mul, Real.sq_sqrt (by positivity)]
            have hR4 : (2 * R₀) ^ (4 * k) =
                (16 : ℝ) ^ k * (4 * (Real.sqrt T + 1) * L) ^ (4 * k) *
                  Real.sqrt T ^ (4 * k) := by
              dsimp only [R₀]; rw [mul_pow, h24, mul_pow]; ring
            rw [mul_pow ((2 * R₀) ^ k), hf4, ← pow_mul, mul_comm k 4, hR4]; ring
    have hD4_bd : Real.sqrt (Real.sqrt (∫ p, D p ^ 4 ∂kpzBM2Measure)) ≤
        4 * (2 * R₀) ^ k * Real.sqrt (k.factorial : ℝ) := by
      let M4 : ℝ := ((2 * R₀) ^ k * Real.sqrt (k.factorial : ℝ)) ^ 4
      have hY22_4_int : Integrable (fun p ↦ |Y22 p| ^ (4 * k)) kpzBM2Measure :=
        Integrable.of_bound
          ((continuous_abs.measurable.comp hY22_m).pow_const _).aestronglyMeasurable
          (B22 ^ (4 * k)) (.of_forall fun p ↦ by
            rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
            exact pow_le_pow_left₀ (abs_nonneg _) (by rw [hY22_eq p]; exact hB22 0 _ _) _)
      have hY11_4_int : Integrable (fun p ↦ |Y11 p| ^ (4 * k)) kpzBM2Measure :=
        Integrable.of_bound
          ((continuous_abs.measurable.comp hY11_m).pow_const _).aestronglyMeasurable
          (B11 ^ (4 * k)) (.of_forall fun p ↦ by
            rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (by rw [hY11_eq p, pairCov_apply]; exact hB11 _ _ _) _)
      have hR21_4_int : Integrable (fun p ↦ |R21 p| ^ (4 * k)) kpzBM2Measure :=
        Integrable.of_bound
          ((continuous_abs.measurable.comp hR21_m).pow_const _).aestronglyMeasurable
          (B12 ^ (4 * k)) (.of_forall fun p ↦ by
            rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hB12 0 _ _) _)
      have hR12_4_int : Integrable (fun p ↦ |R12 p| ^ (4 * k)) kpzBM2Measure :=
        Integrable.of_bound
          ((continuous_abs.measurable.comp hR12_m).pow_const _).aestronglyMeasurable
          (B12 ^ (4 * k)) (.of_forall fun p ↦ by
            rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hB12 0 _ _) _)
      have hI1 : ∫ p, |Y22 p| ^ (4 * k) ∂kpzBM2Measure ≤ M4 := by
        have heq : (fun p ↦ |Y22 p| ^ (4 * k)) =
            fun p ↦
              |rectPairCov ρ ε t₂ t₂ 0 (gluedWienerPath p.1) (gluedWienerPath p.2)| ^ (4 * k) :=
          funext fun p ↦ by rw [hY22_eq p]
        rw [heq]
        exact (integral_abs_rectPairCov_pow_le hρ.1 hε.1 ht₂ ht₂T ht₂ 0 (4 * k)).trans
          (hmom_bound ht₂ ht₂T)
      have hI2 : ∫ p, |Y11 p| ^ (4 * k) ∂kpzBM2Measure ≤ M4 := by
        have heq : (fun p ↦ |Y11 p| ^ (4 * k)) =
            fun p ↦ |pairCov ρ ε t₁ (torusBM x δ p.1 - torusBM x δ p.2)
              (shiftPath δ.toNNReal (gluedWienerPath p.1))
              (shiftPath δ.toNNReal (gluedWienerPath p.2))| ^ (4 * k) :=
          funext fun p ↦ by rw [hY11_eq p]
        rw [heq]
        exact (integral_abs_shiftedPairCov_pow_le hρ.1 hε.1 ht₁ ht₁T x (4 * k)).2.trans
          (hmom_bound ht₁ ht₁T)
      have hI4 : ∫ p, |R12 p| ^ (4 * k) ∂kpzBM2Measure ≤ M4 :=
        (integral_abs_rectPairCov_pow_le hρ.1 hε.1 hδ hδT ht₂ 0 (4 * k)).trans
          (hmom_bound hδ hδT)
      have hI3 : ∫ p, |R21 p| ^ (4 * k) ∂kpzBM2Measure ≤ M4 := by rw [hswap_eq (4 * k)]; exact hI4
      have hD4_le : ∫ p, D p ^ 4 ∂kpzBM2Measure ≤
          (4 * (2 * R₀) ^ k * Real.sqrt (k.factorial : ℝ)) ^ 4 := by
        have hpt4 : ∀ p, D p ^ 4 ≤
            64 * (|Y22 p| ^ (4 * k) + |Y11 p| ^ (4 * k) + |R21 p| ^ (4 * k) + |R12 p| ^ (4 * k)) :=
          fun p ↦ by
            have h4 := add_four_pow_four_le (|Y22 p| ^ k) (|Y11 p| ^ k) (|R21 p| ^ k) (|R12 p| ^ k)
            simpa only [D, ← pow_mul, mul_comm k 4] using h4
        have h12 : Integrable (fun p ↦ |Y22 p| ^ (4 * k) + |Y11 p| ^ (4 * k)) kpzBM2Measure :=
          hY22_4_int.add hY11_4_int
        have h123 : Integrable (fun p ↦
            |Y22 p| ^ (4 * k) + |Y11 p| ^ (4 * k) + |R21 p| ^ (4 * k)) kpzBM2Measure :=
          h12.add hR21_4_int
        calc ∫ p, D p ^ 4 ∂kpzBM2Measure
            ≤ ∫ p, 64 * (|Y22 p| ^ (4 * k) + |Y11 p| ^ (4 * k) + |R21 p| ^ (4 * k) +
                |R12 p| ^ (4 * k)) ∂kpzBM2Measure :=
              integral_mono hD4_int ((h123.add hR12_4_int).const_mul 64) hpt4
          _ = 64 * ((((∫ p, |Y22 p| ^ (4 * k) ∂kpzBM2Measure) +
                ∫ p, |Y11 p| ^ (4 * k) ∂kpzBM2Measure) +
                ∫ p, |R21 p| ^ (4 * k) ∂kpzBM2Measure) +
                ∫ p, |R12 p| ^ (4 * k) ∂kpzBM2Measure) := by
              rw [integral_const_mul, integral_add h123 hR12_4_int, integral_add h12 hR21_4_int,
                integral_add hY22_4_int hY11_4_int]
          _ ≤ 64 * (M4 + M4 + M4 + M4) :=
              mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hI1 hI2) hI3) hI4)
                (by norm_num)
          _ = (4 * (2 * R₀) ^ k * Real.sqrt (k.factorial : ℝ)) ^ 4 := by dsimp only [M4]; ring
      have h4eq : (4 : ℕ) = 2 * 2 := rfl
      calc Real.sqrt (Real.sqrt (∫ p, D p ^ 4 ∂kpzBM2Measure))
          ≤ Real.sqrt (Real.sqrt ((4 * (2 * R₀) ^ k * Real.sqrt (k.factorial : ℝ)) ^ 4)) :=
            Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hD4_le)
        _ = 4 * (2 * R₀) ^ k * Real.sqrt (k.factorial : ℝ) := by
            rw [h4eq, pow_mul, Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
    have hH_le : ∫ p, A p * B p * D p ∂kpzBM2Measure ≤
        Real.sqrt C₄ * (16 * (Real.sqrt T + 1) * L * Real.sqrt δ) *
          (4 * (2 * R₀) ^ k * Real.sqrt (k.factorial : ℝ)) := by
      have hH := integral_mul_mul_le_holder424 hA_nn (fun p ↦ by dsimp only [B]; positivity)
        (fun p ↦ by dsimp only [D]; positivity) hA_m.aestronglyMeasurable
        hB_m.aestronglyMeasurable hD_m.aestronglyMeasurable hPhi4.1 hB2_int hD4_int
      exact hH.trans (mul_le_mul
        (mul_le_mul hsqA4 hsqB2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        hD4_bd (Real.sqrt_nonneg _) (by positivity))
    have hABD_int : Integrable (fun p ↦ A p * B p * D p) kpzBM2Measure := by
      have hA2_lp : MemLp (fun p ↦ A p ^ 2) 2 kpzBM2Measure :=
        (memLp_two_iff_integrable_sq (hA_m.pow_const 2).aestronglyMeasurable).mpr
          (by simpa only [← pow_mul] using hPhi4.1)
      have hD2_lp : MemLp (fun p ↦ D p ^ 2) 2 kpzBM2Measure :=
        (memLp_two_iff_integrable_sq (hD_m.pow_const 2).aestronglyMeasurable).mpr
          (by simpa only [← pow_mul] using hD4_int)
      have hAD_sq : Integrable (fun p ↦ (A p * D p) ^ 2) kpzBM2Measure :=
        (hA2_lp.integrable_mul hD2_lp).congr (.of_forall fun p ↦ by
          dsimp only [Pi.mul_apply]; ring)
      have hAD_lp : MemLp (fun p ↦ A p * D p) 2 kpzBM2Measure :=
        (memLp_two_iff_integrable_sq (hA_m.mul hD_m).aestronglyMeasurable).mpr hAD_sq
      have hB_lp : MemLp B 2 kpzBM2Measure :=
        (memLp_two_iff_integrable_sq hB_m.aestronglyMeasurable).mpr hB2_int
      exact (hAD_lp.integrable_mul hB_lp).congr
        (.of_forall fun p ↦ by dsimp only [Pi.mul_apply]; ring)
    have hpt_abs : ∀ p, |W_B p.1 * W_B p.2 *
        (Y22 p ^ (k + 1) - Y21 p ^ (k + 1) - Y12 p ^ (k + 1) + Y11 p ^ (k + 1))| ≤
        (M ^ 2 * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 2)) * (A p * B p * D p) := fun p ↦ by
      have hWB_eq : W_B p.1 * W_B p.2 =
          w₀ (torusBM x t₂ p.1) * w₀ (torusBM x t₂ p.2) * A p := by
        dsimp only [W_B, A]; ring
      rw [hWB_eq, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hA_nn p)]
      have hw_bd : |w₀ (torusBM x t₂ p.1)| * |w₀ (torusBM x t₂ p.2)| ≤ M ^ 2 := by
        rw [sq]; exact mul_le_mul (hM _) (hM _) (abs_nonneg _) hM_nn
      have h1 : |Y22 p ^ (k + 1) - Y21 p ^ (k + 1)| ≤
          ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1) * |R21 p| * (|Y22 p| ^ k + |R21 p| ^ k) := by
        have ha := abs_pow_sub_pow_le (Y22 p) (Y21 p) k
        have hdiff : Y22 p - Y21 p = R21 p := by linarith [hY21_eq p]
        have hy21 : |Y21 p| ^ k ≤ (2 : ℝ) ^ k * (|Y22 p| ^ k + |R21 p| ^ k) := by
          have habs : |Y21 p| ≤ |Y22 p| + |R21 p| := by rw [hY21_eq p]; exact abs_sub _ _
          exact (pow_le_pow_left₀ (abs_nonneg _) habs k).trans
            (add_pow_le_two_pow_mul (abs_nonneg _) (abs_nonneg _) k)
        have hsum : |Y22 p| ^ k + |Y21 p| ^ k ≤
            (2 : ℝ) ^ (k + 1) * (|Y22 p| ^ k + |R21 p| ^ k) := by
          have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          have h2y : |Y22 p| ^ k ≤ (2 : ℝ) ^ k * (|Y22 p| ^ k + |R21 p| ^ k) :=
            (le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) k)).trans
              (le_mul_of_one_le_left (by positivity) h2k)
          have hpow : (2 : ℝ) ^ (k + 1) * (|Y22 p| ^ k + |R21 p| ^ k) =
              (2 : ℝ) ^ k * (|Y22 p| ^ k + |R21 p| ^ k) +
              (2 : ℝ) ^ k * (|Y22 p| ^ k + |R21 p| ^ k) := by rw [pow_succ]; ring
          linarith
        rw [hdiff] at ha
        calc |Y22 p ^ (k + 1) - Y21 p ^ (k + 1)|
            ≤ ((k + 1 : ℕ) : ℝ) * |R21 p| * (|Y22 p| ^ k + |Y21 p| ^ k) := ha
          _ ≤ ((k + 1 : ℕ) : ℝ) * |R21 p| * ((2 : ℝ) ^ (k + 1) * (|Y22 p| ^ k + |R21 p| ^ k)) :=
              mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1) * |R21 p| * (|Y22 p| ^ k + |R21 p| ^ k) := by
              ring
      have h2 : |Y12 p ^ (k + 1) - Y11 p ^ (k + 1)| ≤
          ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1) * B p *
            (|Y22 p| ^ k + |Y11 p| ^ k + |R12 p| ^ k) := by
        have ha := abs_pow_sub_pow_le (Y12 p) (Y11 p) k
        have hdiff : |Y12 p - Y11 p| ≤ B p := by
          rw [hY12_sub_Y11 p]; dsimp only [B]; exact abs_sub _ _
        have hy12 : |Y12 p| ^ k ≤ (2 : ℝ) ^ k * (|Y22 p| ^ k + |R12 p| ^ k) := by
          have habs : |Y12 p| ≤ |Y22 p| + |R12 p| := by rw [hY12_eq p]; exact abs_sub _ _
          exact (pow_le_pow_left₀ (abs_nonneg _) habs k).trans
            (add_pow_le_two_pow_mul (abs_nonneg _) (abs_nonneg _) k)
        have hsum : |Y12 p| ^ k + |Y11 p| ^ k ≤
            (2 : ℝ) ^ (k + 1) * (|Y22 p| ^ k + |Y11 p| ^ k + |R12 p| ^ k) := by
          have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          have h12' : |Y12 p| ^ k ≤ (2 : ℝ) ^ k * (|Y22 p| ^ k + |Y11 p| ^ k + |R12 p| ^ k) :=
            hy12.trans (mul_le_mul_of_nonneg_left
              (by linarith [pow_nonneg (abs_nonneg (Y11 p)) k]) (by positivity))
          have h11' : |Y11 p| ^ k ≤ (2 : ℝ) ^ k * (|Y22 p| ^ k + |Y11 p| ^ k + |R12 p| ^ k) :=
            (by linarith [pow_nonneg (abs_nonneg (Y22 p)) k,
              pow_nonneg (abs_nonneg (R12 p)) k] :
              |Y11 p| ^ k ≤ |Y22 p| ^ k + |Y11 p| ^ k + |R12 p| ^ k).trans
              (le_mul_of_one_le_left (by positivity) h2k)
          have hpow : (2 : ℝ) ^ (k + 1) * (|Y22 p| ^ k + |Y11 p| ^ k + |R12 p| ^ k) =
              (2 : ℝ) ^ k * (|Y22 p| ^ k + |Y11 p| ^ k + |R12 p| ^ k) +
              (2 : ℝ) ^ k * (|Y22 p| ^ k + |Y11 p| ^ k + |R12 p| ^ k) := by rw [pow_succ]; ring
          linarith
        calc |Y12 p ^ (k + 1) - Y11 p ^ (k + 1)|
            ≤ ((k + 1 : ℕ) : ℝ) * |Y12 p - Y11 p| * (|Y12 p| ^ k + |Y11 p| ^ k) := ha
          _ ≤ ((k + 1 : ℕ) : ℝ) * B p *
                ((2 : ℝ) ^ (k + 1) * (|Y22 p| ^ k + |Y11 p| ^ k + |R12 p| ^ k)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hdiff (by positivity)) hsum
                (by positivity) (by dsimp only [B]; positivity)
          _ = ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1) * B p *
                (|Y22 p| ^ k + |Y11 p| ^ k + |R12 p| ^ k) := by ring
      have hpoly : |Y22 p ^ (k + 1) - Y21 p ^ (k + 1) - Y12 p ^ (k + 1) + Y11 p ^ (k + 1)| ≤
          ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 2) * (B p * D p) := by
        have hrew : Y22 p ^ (k + 1) - Y21 p ^ (k + 1) - Y12 p ^ (k + 1) + Y11 p ^ (k + 1) =
            (Y22 p ^ (k + 1) - Y21 p ^ (k + 1)) - (Y12 p ^ (k + 1) - Y11 p ^ (k + 1)) := by ring
        rw [hrew]
        have hR21_le_B : |R21 p| ≤ B p := le_add_of_nonneg_right (abs_nonneg _)
        have hD1 : |Y22 p| ^ k + |R21 p| ^ k ≤ D p := by
          dsimp only [D]; linarith [pow_nonneg (abs_nonneg (Y11 p)) k,
            pow_nonneg (abs_nonneg (R12 p)) k]
        have hD2 : |Y22 p| ^ k + |Y11 p| ^ k + |R12 p| ^ k ≤ D p := by
          dsimp only [D]; linarith [pow_nonneg (abs_nonneg (R21 p)) k]
        have h1' : |Y22 p ^ (k + 1) - Y21 p ^ (k + 1)| ≤
            ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1) * (B p * D p) := by
          refine h1.trans ?_
          rw [mul_assoc (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1))]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hR21_le_B hD1 (by positivity) (by dsimp only [B]; positivity))
            (by positivity)
        have h2' : |Y12 p ^ (k + 1) - Y11 p ^ (k + 1)| ≤
            ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1) * (B p * D p) := by
          refine h2.trans ?_
          rw [mul_assoc (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1))]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hD2 (by dsimp only [B]; positivity)) (by positivity)
        calc |(Y22 p ^ (k + 1) - Y21 p ^ (k + 1)) - (Y12 p ^ (k + 1) - Y11 p ^ (k + 1))|
            ≤ |Y22 p ^ (k + 1) - Y21 p ^ (k + 1)| + |Y12 p ^ (k + 1) - Y11 p ^ (k + 1)| :=
              abs_sub _ _
          _ ≤ ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1) * (B p * D p) +
                ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1) * (B p * D p) := add_le_add h1' h2'
          _ = ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 2) * (B p * D p) := by
              rw [pow_succ (2 : ℝ) (k + 1)]; ring
      calc |w₀ (torusBM x t₂ p.1)| * |w₀ (torusBM x t₂ p.2)| * A p *
            |Y22 p ^ (k + 1) - Y21 p ^ (k + 1) - Y12 p ^ (k + 1) + Y11 p ^ (k + 1)|
          ≤ (M ^ 2 * A p) * (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 2) * (B p * D p)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hw_bd (hA_nn p)) hpoly (abs_nonneg _)
              (mul_nonneg (sq_nonneg M) (hA_nn p))
        _ = (M ^ 2 * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 2)) * (A p * B p * D p) := by ring
    have hlhs_int : Integrable (fun p ↦ W_B p.1 * W_B p.2 *
        (Y22 p ^ (k + 1) - Y21 p ^ (k + 1) - Y12 p ^ (k + 1) + Y11 p ^ (k + 1))) kpzBM2Measure := by
      have h1 : Integrable (fun p ↦ W_B p.1 * W_B p.2 * Y22 p ^ (k + 1) -
          W_B p.1 * W_B p.2 * Y21 p ^ (k + 1)) kpzBM2Measure := hi22.sub hi21
      have h2 : Integrable (fun p ↦ W_B p.1 * W_B p.2 * Y22 p ^ (k + 1) -
          W_B p.1 * W_B p.2 * Y21 p ^ (k + 1) -
          W_B p.1 * W_B p.2 * Y12 p ^ (k + 1)) kpzBM2Measure := h1.sub hi12
      have h3 : Integrable (fun p ↦ W_B p.1 * W_B p.2 * Y22 p ^ (k + 1) -
          W_B p.1 * W_B p.2 * Y21 p ^ (k + 1) -
          W_B p.1 * W_B p.2 * Y12 p ^ (k + 1) +
          W_B p.1 * W_B p.2 * Y11 p ^ (k + 1)) kpzBM2Measure := h2.add hi11
      exact h3.congr (.of_forall fun p ↦ by ring)
    have hint_le : ∫ p, W_B p.1 * W_B p.2 *
        (Y22 p ^ (k + 1) - Y21 p ^ (k + 1) - Y12 p ^ (k + 1) + Y11 p ^ (k + 1))
        ∂kpzBM2Measure ≤
        (M ^ 2 * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 2)) *
          (Real.sqrt C₄ * (16 * (Real.sqrt T + 1) * L * Real.sqrt δ) *
            (4 * (2 * R₀) ^ k * Real.sqrt (k.factorial : ℝ))) := by
      refine (integral_mono hlhs_int (hABD_int.const_mul _)
        (fun p ↦ (le_abs_self _).trans (hpt_abs p))).trans ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hH_le (by positivity)
    exact norm_toLp_time_term3_arith hδ hM_nn hC₄ hL_nn hR₀_nn (norm_nonneg _) hsq hint_le

/-- **Uniform temporal $L^2(\Delta_n)$ chaos increment bound** for the renormalized mollified
1D multiplicative SHE: for any spatially-even mollifier $\rho$ and horizon $T \ge 0$, there exist
constants $C_1, C_2 \ge 0$ and $R \ge 1$ such that uniformly in $\varepsilon \in (0, 1]$,
$t_1, t_2 \in [0, T]$, $x \in \mathbb{T}^1$, and Lipschitz continuous $w_0$,
$$\|g_n^{(\varepsilon)}(t_2, x) - g_n^{(\varepsilon)}(t_1, x)\|_{L^2(\Delta_n)}
  \le \big(L_0 C_1 + M C_2\big) |t_2 - t_1|^{1/16} R^n / (n!)^{1/4}.$$ -/
public theorem exists_norm_toLp_sheApproxChaosKernel_sub_time_le {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsSpatiallyEvenMollifier 1 ρ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C₁ C₂ R : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 1 ≤ R ∧
      ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ (t₁ : ℝ) (ht₁ : t₁ ∈ Icc (0 : ℝ) T),
        ∀ (t₂ : ℝ) (ht₂ : t₂ ∈ Icc (0 : ℝ) T) (x : UnitAddTorus (Fin 1)),
          ∀ {w₀ : UnitAddTorus (Fin 1) → ℝ} (hw₀ : Continuous w₀) {M L₀ : ℝ},
            0 ≤ M → 0 ≤ L₀ → (∀ y, |w₀ y| ≤ M) →
            (∀ (y : UnitAddTorus (Fin 1)) (u : ℝ),
              |w₀ (y + torusQuotient 1 fun _ ↦ u) - w₀ y| ≤ L₀ * |u|) →
            ∀ n : ℕ,
              ‖(memLp_sheApproxChaosKernel hρ.1 ε ht₂.1 hw₀ x n).toLp
                  (sheApproxChaosKernel ρ ε w₀ n t₂ x) -
                (memLp_sheApproxChaosKernel hρ.1 ε ht₁.1 hw₀ x n).toLp
                  (sheApproxChaosKernel ρ ε w₀ n t₁ x)‖ ≤
                (L₀ * C₁ + M * C₂) * |t₂ - t₁| ^ (1 / 16 : ℝ) * R ^ n /
                  (n.factorial : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨C₁_sp, C₂_sp, R_sp, hC₁_sp, hC₂_sp, hR_sp_ge1, hsp⟩ :=
    exists_norm_toLp_sheApproxChaosKernel_sub_space_le hρ hT
  obtain ⟨C_sh, hC_sh, hshift⟩ := exists_renormFactor_shift_sq_le hρ.1 hT
  obtain ⟨C₄, hC₄, hPhi4⟩ := integral_renormFactor_prod_pow hρ.1 hT 4
  let L : ℝ := (∫ w : ℝ × (Fin 1 → ℝ), |ρ w|) ^ 2
  let R₀ : ℝ := 4 * (Real.sqrt T + 1) * L * Real.sqrt T
  have hL_nn : 0 ≤ L := sq_nonneg _
  have hR₀_nn : 0 ≤ R₀ := by dsimp only [R₀]; positivity
  let C_hd : ℝ := 16 * Real.sqrt (Real.sqrt C₄ * (Real.sqrt T + 1) * L)
  let C₁ : ℝ := 2 * C₁_sp * T ^ (7 / 16 : ℝ)
  let C₂ : ℝ := 2 * C₂_sp + Real.sqrt C_sh * T ^ (7 / 16 : ℝ) + C_hd * T ^ (3 / 16 : ℝ)
  let R : ℝ := max R_sp (max (Real.sqrt (Real.sqrt 2 * R₀)) (Real.sqrt (8 * R₀ + 1)))
  have hR_ge1 : 1 ≤ R := hR_sp_ge1.trans (le_max_left _ _)
  have hR_sp_le : R_sp ≤ R := le_max_left _ _
  have hR2_le : Real.sqrt (Real.sqrt 2 * R₀) ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hR3_le : Real.sqrt (8 * R₀ + 1) ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hord : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ (t₁ : ℝ) (ht₁ : t₁ ∈ Icc (0 : ℝ) T),
      ∀ (t₂ : ℝ) (ht₂ : t₂ ∈ Icc (0 : ℝ) T), t₁ ≤ t₂ → ∀ (x : UnitAddTorus (Fin 1)),
        ∀ {w₀ : UnitAddTorus (Fin 1) → ℝ} (hw₀ : Continuous w₀) {M L₀ : ℝ},
          0 ≤ M → 0 ≤ L₀ → (∀ y, |w₀ y| ≤ M) →
          (∀ (y : UnitAddTorus (Fin 1)) (u : ℝ),
            |w₀ (y + torusQuotient 1 fun _ ↦ u) - w₀ y| ≤ L₀ * |u|) →
          ∀ n : ℕ,
            ‖(memLp_sheApproxChaosKernel hρ.1 ε ht₂.1 hw₀ x n).toLp
                (sheApproxChaosKernel ρ ε w₀ n t₂ x) -
              (memLp_sheApproxChaosKernel hρ.1 ε ht₁.1 hw₀ x n).toLp
                (sheApproxChaosKernel ρ ε w₀ n t₁ x)‖ ≤
              (L₀ * C₁ + M * C₂) * (t₂ - t₁) ^ (1 / 16 : ℝ) * R ^ n /
                (n.factorial : ℝ) ^ (1 / 4 : ℝ) := by
    intro ε hε t₁ ht₁ t₂ ht₂ ht₁₂ x w₀ hw₀ M L₀ hM_nn hL₀_nn hM hLip n
    let δ : ℝ := t₂ - t₁
    have hδ : 0 ≤ δ := sub_nonneg.mpr ht₁₂
    have hδT : δ ≤ T := by dsimp only [δ]; linarith [ht₁.1, ht₂.2]
    let W_B : (ℕ → C(unitInterval, ℝ)) → ℝ := fun om ↦
      w₀ (torusBM x t₂ om) * renormFactor ρ ε t₂ (gluedWienerPath om)
    let W_C : (ℕ → C(unitInterval, ℝ)) → ℝ := fun om ↦
      w₀ (torusBM x t₂ om) * renormFactor ρ ε t₁ (shiftPath δ.toNNReal (gluedWienerPath om))
    let K₁ : (ℕ → C(unitInterval, ℝ)) → ℝ × UnitAddTorus (Fin 1) → ℝ := fun om sy ↦
      pathNoiseKernel ρ ε t₁ (torusBM x δ om) (shiftPath δ.toNNReal (gluedWienerPath om)) sy
    obtain ⟨E₁, hE₁_nn, hE₁⟩ := exists_bound_renormFactor hρ.1 ε ht₁.1
    obtain ⟨E₂, hE₂_nn, hE₂⟩ := exists_bound_renormFactor hρ.1 ε ht₂.1
    obtain ⟨K_p, _, hKp⟩ := exists_bound_pathNoiseKernel hρ.1 ε ht₁.1
    obtain ⟨R_t, hRt_nn, hRt_zero⟩ := exists_time_support_torusPeriodizedKernel hρ.1.2.1 ε
    have hK₁_m : Measurable (Function.uncurry K₁) := by
      have heq : Function.uncurry K₁ = fun q : (ℕ → C(unitInterval, ℝ)) ×
          (ℝ × UnitAddTorus (Fin 1)) ↦
          pathNoiseKernel ρ ε t₁ 0 (shiftPath δ.toNNReal (gluedWienerPath q.1))
            (q.2.1, q.2.2 - torusBM x δ q.1) :=
        funext fun q ↦ pathNoiseKernel_translate ρ ε t₁ (torusBM x δ q.1) _ q.2
      rw [heq]
      exact (continuous_pathNoiseKernel_joint hρ.1 ε t₁ 0).measurable.comp
        (((measurable_shiftPath δ.toNNReal).comp
          (measurable_gluedWienerPath.comp measurable_fst)).prodMk
          ((measurable_fst.comp measurable_snd).prodMk
            ((measurable_snd.comp measurable_snd).sub
              ((measurable_torusBM x δ).comp measurable_fst))))
    have hK₁_supp : ∀ om sy, t₁ + R_t + 1 < |sy.1| → K₁ om sy = 0 := fun om sy hgt ↦ by
      dsimp only [K₁]; rw [pathNoiseKernel_apply]
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ hRt_zero _ ?_ _
      have htri := abs_sub_abs_le_abs_sub sy.1 (t₁ - u)
      have htu : |t₁ - u| ≤ t₁ := abs_le.mpr ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩
      rw [abs_sub_comm sy.1 (t₁ - u)] at htri; linarith
    have hgB : MemLp (brownianProd W_B K₁ n) 2 (orderedSimplexMeasure n) :=
      memLp_brownianProd (Mw := M * E₂) (A := t₁ + R_t + 1) (by positivity)
        (by linarith [ht₁.1, hRt_nn])
        ((hw₀.measurable.comp (measurable_torusBM x t₂)).mul
          ((continuous_renormFactor hρ.1 ε ht₂.1).measurable.comp measurable_gluedWienerPath))
        (fun om ↦ by
          have hp : 0 < renormFactor ρ ε t₂ (gluedWienerPath om) := by
            rw [renormFactor_apply]; exact Real.exp_pos _
          dsimp only [Pi.mul_apply, Function.comp_apply]
          rw [abs_mul, abs_of_pos hp]; exact mul_le_mul (hM _) (hE₂ _) hp.le hM_nn)
        hK₁_m (fun om sy ↦ hKp (torusBM x δ om) _ sy) hK₁_supp n
    have hgC : MemLp (brownianProd W_C K₁ n) 2 (orderedSimplexMeasure n) :=
      memLp_brownianProd (Mw := M * E₁) (A := t₁ + R_t + 1) (by positivity)
        (by linarith [ht₁.1, hRt_nn])
        ((hw₀.measurable.comp (measurable_torusBM x t₂)).mul
          ((continuous_renormFactor hρ.1 ε ht₁.1).measurable.comp
            ((measurable_shiftPath δ.toNNReal).comp measurable_gluedWienerPath)))
        (fun om ↦ by
          have hp : 0 < renormFactor ρ ε t₁ (shiftPath δ.toNNReal (gluedWienerPath om)) := by
            rw [renormFactor_apply]; exact Real.exp_pos _
          dsimp only [Pi.mul_apply, Function.comp_apply]
          rw [abs_mul, abs_of_pos hp]; exact mul_le_mul (hM _) (hE₁ _) hp.le hM_nn)
        hK₁_m (fun om sy ↦ hKp (torusBM x δ om) _ sy) hK₁_supp n
    let hg2 := memLp_sheApproxChaosKernel hρ.1 ε ht₂.1 hw₀ x n
    let hg1 := memLp_sheApproxChaosKernel hρ.1 ε ht₁.1 hw₀ x n
    have htri : ‖hg2.toLp (sheApproxChaosKernel ρ ε w₀ n t₂ x) -
        hg1.toLp (sheApproxChaosKernel ρ ε w₀ n t₁ x)‖ ≤
        ‖hg2.toLp (sheApproxChaosKernel ρ ε w₀ n t₂ x) - hgB.toLp (brownianProd W_B K₁ n)‖ +
        ‖hgB.toLp (brownianProd W_B K₁ n) - hgC.toLp (brownianProd W_C K₁ n)‖ +
        ‖hgC.toLp (brownianProd W_C K₁ n) - hg1.toLp (sheApproxChaosKernel ρ ε w₀ n t₁ x)‖ := by
      have h12 := norm_add_le
        (hg2.toLp (sheApproxChaosKernel ρ ε w₀ n t₂ x) - hgB.toLp (brownianProd W_B K₁ n))
        (hgB.toLp (brownianProd W_B K₁ n) - hgC.toLp (brownianProd W_C K₁ n))
      rw [sub_add_sub_cancel] at h12
      have h123 := norm_add_le
        (hg2.toLp (sheApproxChaosKernel ρ ε w₀ n t₂ x) - hgC.toLp (brownianProd W_C K₁ n))
        (hgC.toLp (brownianProd W_C K₁ n) - hg1.toLp (sheApproxChaosKernel ρ ε w₀ n t₁ x))
      rw [sub_add_sub_cancel] at h123
      linarith
    have hT1 := norm_toLp_time_term1_le hρ ht₁.1 ht₁₂ x hw₀ hM_nn hL₀_nn hC₁_sp hC₂_sp
      (zero_le_one.trans hR_sp_ge1)
      (fun r m ↦ hsp ε hε t₁ ht₁ x r hw₀ hM_nn hL₀_nn hM hLip m) n hgC
    have hsh := hshift ε hε t₁ t₂ ht₁.1 ht₁₂ ht₂.2
    have hT2 := norm_toLp_time_term2_le hρ hT hε ht₁.1 ht₁₂ ht₂.2 x hw₀ hM_nn hM hC_sh
      hsh.1 hsh.2 n hgB hgC
    have hT3 := norm_toLp_time_term3_le hρ hT hε ht₁.1 ht₁₂ ht₂.2 x hw₀ hM_nn hM hC₄
      (hPhi4 ε hε t₂ ht₂) n hgB
    have hsqrt_le : Real.sqrt δ ≤ T ^ (7 / 16 : ℝ) * δ ^ (1 / 16 : ℝ) := by
      have h1 : Real.sqrt δ = δ ^ (7 / 16 : ℝ) * δ ^ (1 / 16 : ℝ) := by
        rw [← Real.rpow_add' hδ (by norm_num), Real.sqrt_eq_rpow]; norm_num
      rw [h1]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hδ hδT (by norm_num)) (Real.rpow_nonneg hδ _)
    have hq_le : δ ^ (1 / 4 : ℝ) ≤ T ^ (3 / 16 : ℝ) * δ ^ (1 / 16 : ℝ) := by
      have h1 : δ ^ (1 / 4 : ℝ) = δ ^ (3 / 16 : ℝ) * δ ^ (1 / 16 : ℝ) := by
        rw [← Real.rpow_add' hδ (by norm_num)]; norm_num
      rw [h1]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hδ hδT (by norm_num)) (Real.rpow_nonneg hδ _)
    have hpow1 : R_sp ^ n ≤ R ^ n := pow_le_pow_left₀ (by linarith) hR_sp_le n
    have hpow2 : (Real.sqrt (Real.sqrt 2 * R₀)) ^ n ≤ R ^ n :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hR2_le n
    have hpow3 : (Real.sqrt (8 * R₀ + 1)) ^ n ≤ R ^ n :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hR3_le n
    have hden_nn : 0 ≤ (n.factorial : ℝ) ^ (1 / 4 : ℝ) := by positivity
    have hT1' : ‖hgC.toLp (brownianProd W_C K₁ n) -
        hg1.toLp (sheApproxChaosKernel ρ ε w₀ n t₁ x)‖ ≤
        (2 * L₀ * C₁_sp * T ^ (7 / 16 : ℝ) + 2 * M * C₂_sp) * δ ^ (1 / 16 : ℝ) * R ^ n /
          (n.factorial : ℝ) ^ (1 / 4 : ℝ) := by
      refine hT1.trans (div_le_div_of_nonneg_right ?_ hden_nn)
      refine mul_le_mul ?_ hpow1 (by positivity) (by positivity)
      calc 2 * L₀ * C₁_sp * Real.sqrt δ + 2 * M * C₂_sp * δ ^ (1 / 16 : ℝ)
          ≤ 2 * L₀ * C₁_sp * (T ^ (7 / 16 : ℝ) * δ ^ (1 / 16 : ℝ)) +
              2 * M * C₂_sp * δ ^ (1 / 16 : ℝ) :=
            add_le_add (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)) le_rfl
        _ = (2 * L₀ * C₁_sp * T ^ (7 / 16 : ℝ) + 2 * M * C₂_sp) * δ ^ (1 / 16 : ℝ) := by ring
    have hT2' : ‖hgB.toLp (brownianProd W_B K₁ n) - hgC.toLp (brownianProd W_C K₁ n)‖ ≤
        (M * Real.sqrt C_sh * T ^ (7 / 16 : ℝ)) * δ ^ (1 / 16 : ℝ) * R ^ n /
          (n.factorial : ℝ) ^ (1 / 4 : ℝ) := by
      refine hT2.trans (div_le_div_of_nonneg_right ?_ hden_nn)
      refine mul_le_mul ?_ hpow2 (by positivity) (by positivity)
      calc M * Real.sqrt C_sh * Real.sqrt δ
          ≤ M * Real.sqrt C_sh * (T ^ (7 / 16 : ℝ) * δ ^ (1 / 16 : ℝ)) :=
            mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
        _ = M * Real.sqrt C_sh * T ^ (7 / 16 : ℝ) * δ ^ (1 / 16 : ℝ) := by ring
    have hT3' : ‖hg2.toLp (sheApproxChaosKernel ρ ε w₀ n t₂ x) -
        hgB.toLp (brownianProd W_B K₁ n)‖ ≤
        (M * C_hd * T ^ (3 / 16 : ℝ)) * δ ^ (1 / 16 : ℝ) * R ^ n /
          (n.factorial : ℝ) ^ (1 / 4 : ℝ) := by
      refine hT3.trans (div_le_div_of_nonneg_right ?_ hden_nn)
      refine mul_le_mul ?_ hpow3 (by positivity) (by positivity)
      calc M * C_hd * δ ^ (1 / 4 : ℝ)
          ≤ M * C_hd * (T ^ (3 / 16 : ℝ) * δ ^ (1 / 16 : ℝ)) :=
            mul_le_mul_of_nonneg_left hq_le (by positivity)
        _ = M * C_hd * T ^ (3 / 16 : ℝ) * δ ^ (1 / 16 : ℝ) := by ring
    calc ‖hg2.toLp (sheApproxChaosKernel ρ ε w₀ n t₂ x) -
            hg1.toLp (sheApproxChaosKernel ρ ε w₀ n t₁ x)‖
        ≤ (M * C_hd * T ^ (3 / 16 : ℝ)) * δ ^ (1 / 16 : ℝ) * R ^ n /
              (n.factorial : ℝ) ^ (1 / 4 : ℝ) +
          (M * Real.sqrt C_sh * T ^ (7 / 16 : ℝ)) * δ ^ (1 / 16 : ℝ) * R ^ n /
              (n.factorial : ℝ) ^ (1 / 4 : ℝ) +
          (2 * L₀ * C₁_sp * T ^ (7 / 16 : ℝ) + 2 * M * C₂_sp) * δ ^ (1 / 16 : ℝ) * R ^ n /
              (n.factorial : ℝ) ^ (1 / 4 : ℝ) := by linarith
      _ = (L₀ * C₁ + M * C₂) * δ ^ (1 / 16 : ℝ) * R ^ n /
            (n.factorial : ℝ) ^ (1 / 4 : ℝ) := by dsimp only [C₁, C₂]; ring
  refine ⟨C₁, C₂, R, by positivity, by positivity, hR_ge1,
    fun ε hε t₁ ht₁ t₂ ht₂ x w₀ hw₀ M L₀ hM_nn hL₀_nn hM hLip n ↦ ?_⟩
  rcases le_total t₁ t₂ with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hord ε hε t₁ ht₁ t₂ ht₂ hle x hw₀ hM_nn hL₀_nn hM hLip n
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hord ε hε t₂ ht₂ t₁ ht₁ hle x hw₀ hM_nn hL₀_nn hM hLip n

/-- **Uniform space-time $L^2(\Delta_n)$ chaos increment bound** along `squareMap T hT.le`:
combining `exists_norm_toLp_sheApproxChaosKernel_sub_space_le` and
`exists_norm_toLp_sheApproxChaosKernel_sub_time_le` yields exponent $1/16$ in `squareDist a b`. -/
public theorem exists_norm_toLp_sheApproxChaosKernel_sub_squareMap_le
    {ρ : ℝ × (Fin 1 → ℝ) → ℝ} (hρ : IsSpatiallyEvenMollifier 1 ρ) {T : ℝ} (hT : 0 < T) :
    ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧
      ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ a b : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1,
        ∀ {w₀ : UnitAddTorus (Fin 1) → ℝ} (hw₀ : Continuous w₀) {M L₀ : ℝ},
          0 ≤ M → 0 ≤ L₀ → (∀ y, |w₀ y| ≤ M) →
          (∀ (y : UnitAddTorus (Fin 1)) (u : ℝ),
            |w₀ (y + torusQuotient 1 fun _ ↦ u) - w₀ y| ≤ L₀ * |u|) →
          ∀ n : ℕ,
            let za := squareMap T hT.le a
            let zb := squareMap T hT.le b
            ‖(memLp_sheApproxChaosKernel hρ.1 ε za.1.2.1 hw₀ za.2 n).toLp
                (sheApproxChaosKernel ρ ε w₀ n za.1.1 za.2) -
              (memLp_sheApproxChaosKernel hρ.1 ε zb.1.2.1 hw₀ zb.2 n).toLp
                (sheApproxChaosKernel ρ ε w₀ n zb.1.1 zb.2)‖ ≤
              (L₀ + M) * C * squareDist a b ^ (1 / 16 : ℝ) * R ^ n /
                (n.factorial : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨C₁_sp, C₂_sp, R_sp, hC₁_sp, hC₂_sp, hR_sp, hsp⟩ :=
    exists_norm_toLp_sheApproxChaosKernel_sub_space_le hρ hT.le
  obtain ⟨C₁_tm, C₂_tm, R_tm, hC₁_tm, hC₂_tm, hR_tm, htm⟩ :=
    exists_norm_toLp_sheApproxChaosKernel_sub_time_le hρ hT.le
  let C : ℝ := max C₁_sp C₂_sp + max C₁_tm C₂_tm * T ^ (1 / 16 : ℝ)
  let R : ℝ := max R_sp R_tm
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  have hR_ge1 : 1 ≤ R := hR_sp.trans (le_max_left _ _)
  refine ⟨C, R, hC_nn, hR_ge1, fun ε hε a b w₀ hw₀ M L₀ hM_nn hL₀_nn hM hLip n ↦ ?_⟩
  intro za zb
  let ha := memLp_sheApproxChaosKernel hρ.1 ε za.1.2.1 hw₀ za.2 n
  let hmid := memLp_sheApproxChaosKernel hρ.1 ε za.1.2.1 hw₀ zb.2 n
  let hb := memLp_sheApproxChaosKernel hρ.1 ε zb.1.2.1 hw₀ zb.2 n
  have htri : ‖ha.toLp _ - hb.toLp _‖ ≤ ‖ha.toLp _ - hmid.toLp _‖ + ‖hmid.toLp _ - hb.toLp _‖ := by
    have h := norm_add_le (ha.toLp _ - hmid.toLp _) (hmid.toLp _ - hb.toLp _)
    rwa [sub_add_sub_cancel] at h
  let d : ℝ := squareDist a b
  have hd_nn : 0 ≤ d := squareDist_nonneg a b
  have hd_le1 : d ≤ 1 := squareDist_le_one a b
  let r : ℝ := a.2.1 - b.2.1
  have hza_eq : za.2 = zb.2 + torusQuotient 1 fun _ ↦ r := by
    dsimp only [za, zb, r]; rw [squareMap_snd, squareMap_snd]
    ext i; simp only [torusQuotient_apply, Pi.add_apply]
    rw [← QuotientAddGroup.mk_add]; congr 1; ring
  have hr_le_d : |r| ≤ d := by
    dsimp only [d, r]; rw [squareDist_eq]; exact le_max_right _ _
  have hr_le_16 : |r| ≤ d ^ (1 / 16 : ℝ) := by
    rcases eq_or_lt_of_le hd_nn with hd0 | hd_pos
    · have hr0 : |r| = 0 := le_antisymm (hr_le_d.trans (by linarith)) (abs_nonneg _)
      rw [hr0]; exact Real.rpow_nonneg hd_nn _
    · calc |r| ≤ d := hr_le_d
        _ = d ^ (1 : ℝ) := (Real.rpow_one d).symm
        _ ≤ d ^ (1 / 16 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hd_pos hd_le1 (by norm_num)
  have hr8_le_16 : |r| ^ (1 / 8 : ℝ) ≤ d ^ (1 / 16 : ℝ) := by
    rcases eq_or_lt_of_le hd_nn with hd0 | hd_pos
    · have hr0 : |r| = 0 := le_antisymm (hr_le_d.trans (by linarith)) (abs_nonneg _)
      rw [hr0, Real.zero_rpow (by norm_num)]; exact Real.rpow_nonneg hd_nn _
    · calc |r| ^ (1 / 8 : ℝ) ≤ d ^ (1 / 8 : ℝ) :=
            Real.rpow_le_rpow (abs_nonneg _) hr_le_d (by norm_num)
        _ ≤ d ^ (1 / 16 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hd_pos hd_le1 (by norm_num)
  have ht_le : |za.1.1 - zb.1.1| ^ (1 / 16 : ℝ) ≤ T ^ (1 / 16 : ℝ) * d ^ (1 / 16 : ℝ) := by
    have htd : |za.1.1 - zb.1.1| ≤ T * d := by
      dsimp only [za, zb, d]
      rw [squareMap_fst, squareMap_fst, ← mul_sub, abs_mul, abs_of_pos hT, squareDist_eq]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) hT.le
    calc |za.1.1 - zb.1.1| ^ (1 / 16 : ℝ) ≤ (T * d) ^ (1 / 16 : ℝ) :=
          Real.rpow_le_rpow (abs_nonneg _) htd (by norm_num)
      _ = T ^ (1 / 16 : ℝ) * d ^ (1 / 16 : ℝ) := Real.mul_rpow hT.le hd_nn
  have hsp_leg : ‖ha.toLp _ - hmid.toLp _‖ ≤
      (L₀ + M) * max C₁_sp C₂_sp * d ^ (1 / 16 : ℝ) * R ^ n /
        (n.factorial : ℝ) ^ (1 / 4 : ℝ) := by
    have hb1 := hsp ε hε za.1.1 za.1.2 zb.2 r hw₀ hM_nn hL₀_nn hM hLip n
    have hcongr : ha.toLp (sheApproxChaosKernel ρ ε w₀ n za.1.1 za.2) =
        (memLp_sheApproxChaosKernel hρ.1 ε za.1.2.1 hw₀
          (zb.2 + torusQuotient 1 fun _ ↦ r) n).toLp
          (sheApproxChaosKernel ρ ε w₀ n za.1.1 (zb.2 + torusQuotient 1 fun _ ↦ r)) :=
      MemLp.toLp_congr ha _ (.of_forall fun z ↦ by rw [hza_eq])
    rw [hcongr]
    refine hb1.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    refine mul_le_mul ?_ (pow_le_pow_left₀ (by linarith) (le_max_left R_sp R_tm) n)
      (by positivity) (by positivity)
    calc L₀ * C₁_sp * |r| + M * C₂_sp * |r| ^ (1 / 8 : ℝ)
        ≤ L₀ * max C₁_sp C₂_sp * d ^ (1 / 16 : ℝ) + M * max C₁_sp C₂_sp * d ^ (1 / 16 : ℝ) :=
          add_le_add
            (mul_le_mul (mul_le_mul_of_nonneg_left (le_max_left _ _) hL₀_nn) hr_le_16
              (abs_nonneg _) (by positivity))
            (mul_le_mul (mul_le_mul_of_nonneg_left (le_max_right _ _) hM_nn) hr8_le_16
              (Real.rpow_nonneg (abs_nonneg _) _) (by positivity))
      _ = (L₀ + M) * max C₁_sp C₂_sp * d ^ (1 / 16 : ℝ) := by ring
  have htm_leg : ‖hmid.toLp _ - hb.toLp _‖ ≤
      (L₀ + M) * (max C₁_tm C₂_tm * T ^ (1 / 16 : ℝ)) * d ^ (1 / 16 : ℝ) * R ^ n /
        (n.factorial : ℝ) ^ (1 / 4 : ℝ) := by
    have hb2 := htm ε hε zb.1.1 zb.1.2 za.1.1 za.1.2 zb.2 hw₀ hM_nn hL₀_nn hM hLip n
    refine hb2.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    refine mul_le_mul ?_ (pow_le_pow_left₀ (by linarith) (le_max_right R_sp R_tm) n)
      (by positivity) (by positivity)
    have hcoeff : L₀ * C₁_tm + M * C₂_tm ≤ (L₀ + M) * max C₁_tm C₂_tm := by
      have h1 := mul_le_mul_of_nonneg_left (le_max_left C₁_tm C₂_tm) hL₀_nn
      have h2 := mul_le_mul_of_nonneg_left (le_max_right C₁_tm C₂_tm) hM_nn
      linarith
    calc (L₀ * C₁_tm + M * C₂_tm) * |za.1.1 - zb.1.1| ^ (1 / 16 : ℝ)
        ≤ ((L₀ + M) * max C₁_tm C₂_tm) * (T ^ (1 / 16 : ℝ) * d ^ (1 / 16 : ℝ)) :=
          mul_le_mul hcoeff ht_le (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)
      _ = (L₀ + M) * (max C₁_tm C₂_tm * T ^ (1 / 16 : ℝ)) * d ^ (1 / 16 : ℝ) := by ring
  calc ‖ha.toLp _ - hb.toLp _‖
      ≤ (L₀ + M) * max C₁_sp C₂_sp * d ^ (1 / 16 : ℝ) * R ^ n /
            (n.factorial : ℝ) ^ (1 / 4 : ℝ) +
        (L₀ + M) * (max C₁_tm C₂_tm * T ^ (1 / 16 : ℝ)) * d ^ (1 / 16 : ℝ) * R ^ n /
            (n.factorial : ℝ) ^ (1 / 4 : ℝ) := by linarith
    _ = (L₀ + M) * C * d ^ (1 / 16 : ℝ) * R ^ n / (n.factorial : ℝ) ^ (1 / 4 : ℝ) := by
        dsimp only [C]; ring

/-- **Uniform $L^{48}(\mu)$ Kolmogorov space-time increment bound** for the classical renormalized
mollified 1D multiplicative SHE with smooth initial datum $w_0$: uniformly in $\varepsilon \in
(0, 1]$, any smooth mollified white noise `ξEps`, and $a, b \in [0, 1]^2$,
$$\mathbb{E}\big[\|w_\varepsilon(\mathrm{squareMap}(a))
  - w_\varepsilon(\mathrm{squareMap}(b))\|^{48}\big]
  \le C\,\mathrm{squareDist}(a, b)^3.$$
Since $\beta = 3 > 2$, this directly feeds `tendsto_measure_exists_sub_ge_of_L2_and_inc`. -/
public theorem exists_lintegral_classicalHeatSol_sub_pow48_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {ρ : ℝ × (Fin 1 → ℝ) → ℝ} (hρ : IsSpatiallyEvenMollifier 1 ρ) {T : ℝ} (hT : 0 < T)
    {w₀ : UnitAddTorus (Fin 1) → ℝ}
    (hw₀ : ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ w₀ (torusQuotient 1 y)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ {ξEps : Ω → ℝ × UnitAddTorus (Fin 1) → ℝ},
        IsSmoothMollifiedWhiteNoiseFor 1 μ W ρ ε ξEps →
        ∀ a b : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1,
          let c : ℝ := kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε
          let za := squareMap T hT.le a
          let zb := squareMap T hT.le b
          ∫⁻ om, ‖classicalHeatSol (ξEps om) c w₀ (za.1.1, za.2) -
              classicalHeatSol (ξEps om) c w₀ (zb.1.1, zb.2)‖ₑ ^ (48 : ℝ) ∂μ ≤
            ENNReal.ofReal (C * squareDist a b ^ (3 : ℝ)) := by
  have hw₀_c : Continuous w₀ :=
    (isOpenQuotientMap_torusQuotient 1).isQuotientMap.continuous_iff.mpr hw₀.continuous
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn hw₀_c.continuousOn
  let M : ℝ := max 0 M₀
  have hM_nn : 0 ≤ M := le_max_left 0 M₀
  have hM : ∀ y, |w₀ y| ≤ M := fun y ↦
    (Real.norm_eq_abs (w₀ y) ▸ hM₀ y (mem_univ y)).trans (le_max_right 0 M₀)
  obtain ⟨L₀, hL₀_nn, hLip⟩ := exists_lipschitz_of_contDiff_torus hw₀
  obtain ⟨C_sq, R_sq, hCsq_nn, hRsq_ge1, hsq⟩ :=
    exists_norm_toLp_sheApproxChaosKernel_sub_squareMap_le hρ hT
  have hsumm_base : Summable (fun n : ℕ ↦ (Real.sqrt 47 * R_sq) ^ n /
      (n.factorial : ℝ) ^ (1 / 4 : ℝ)) :=
    summable_pow_div_rpow_factorial (Real.sqrt 47 * R_sq)
  let S : ℝ := ∑' n : ℕ, (Real.sqrt 47 * R_sq) ^ n / (n.factorial : ℝ) ^ (1 / 4 : ℝ)
  have hS_nn : 0 ≤ S := tsum_nonneg fun n ↦ by positivity
  let C : ℝ := ((L₀ + M) * C_sq * S) ^ 48
  refine ⟨C, by dsimp only [C]; positivity, fun ε hε ξEps hξ a b ↦ ?_⟩
  intro c za zb
  obtain ⟨hma, hsa⟩ := classicalHeatSol_memLp_and_hasSum_orderedWienerIntegral
    hW hρ hε.1 hξ hw₀ za.1.2.1 za.2
  obtain ⟨hmb, hsb⟩ := classicalHeatSol_memLp_and_hasSum_orderedWienerIntegral
    hW hρ hε.1 hξ hw₀ zb.1.2.1 zb.2
  let f : ∀ n : ℕ, Lp ℝ 2 (orderedSimplexMeasure n) := fun n ↦
    (memLp_sheApproxChaosKernel hρ.1 ε za.1.2.1 hw₀_c za.2 n).toLp
        (sheApproxChaosKernel ρ ε w₀ n za.1.1 za.2) -
      (memLp_sheApproxChaosKernel hρ.1 ε zb.1.2.1 hw₀_c zb.2 n).toLp
        (sheApproxChaosKernel ρ ε w₀ n zb.1.1 zb.2)
  let X : Lp ℝ 2 μ :=
    hma.toLp (fun om ↦ classicalHeatSol (ξEps om) c w₀ (za.1.1, za.2)) -
      hmb.toLp (fun om ↦ classicalHeatSol (ξEps om) c w₀ (zb.1.1, zb.2))
  have hsumX : HasSum (fun n ↦ orderedWienerIntegral hW n (f n)) X := by
    have hsub := hsa.sub hsb
    simpa only [f, map_sub] using hsub
  have hterm_le : ∀ n : ℕ, ((2 * (24 : ℕ) - 1 : ℝ) ^ ((n : ℝ) / 2)) * ‖f n‖ ≤
      ((L₀ + M) * C_sq * squareDist a b ^ (1 / 16 : ℝ)) *
        ((Real.sqrt 47 * R_sq) ^ n / (n.factorial : ℝ) ^ (1 / 4 : ℝ)) := fun n ↦ by
    have h47 : (2 * (24 : ℕ) - 1 : ℝ) ^ ((n : ℝ) / 2) = (Real.sqrt 47) ^ n := by
      have h1 : (2 * (24 : ℕ) - 1 : ℝ) = 47 := by norm_num
      rw [h1, Real.sqrt_eq_rpow, ← Real.rpow_natCast ((47 : ℝ) ^ (1 / 2 : ℝ)) n,
        ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    rw [h47]
    have hfn := hsq ε hε a b hw₀_c hM_nn hL₀_nn hM hLip n
    calc (Real.sqrt 47) ^ n * ‖f n‖
        ≤ (Real.sqrt 47) ^ n *
            ((L₀ + M) * C_sq * squareDist a b ^ (1 / 16 : ℝ) * R_sq ^ n /
              (n.factorial : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hfn (by positivity)
      _ = ((L₀ + M) * C_sq * squareDist a b ^ (1 / 16 : ℝ)) *
            ((Real.sqrt 47 * R_sq) ^ n / (n.factorial : ℝ) ^ (1 / 4 : ℝ)) := by
          rw [mul_pow]; ring
  have hsumm : Summable (fun n : ℕ ↦ ((2 * (24 : ℕ) - 1 : ℝ) ^ ((n : ℝ) / 2)) * ‖f n‖) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (Real.rpow_nonneg (by norm_num) _) (norm_nonneg _))
      hterm_le (hsumm_base.mul_left _)
  obtain ⟨hX_48, _, hX_int48⟩ :=
    chaos_series_memLp_two_mul hW 24 (by norm_num) f X hsumX hsumm
  have htsum_le : ∑' n : ℕ, ((2 * (24 : ℕ) - 1 : ℝ) ^ ((n : ℝ) / 2)) * ‖f n‖ ≤
      ((L₀ + M) * C_sq * S) * squareDist a b ^ (1 / 16 : ℝ) := by
    calc ∑' n : ℕ, ((2 * (24 : ℕ) - 1 : ℝ) ^ ((n : ℝ) / 2)) * ‖f n‖
        ≤ ∑' n : ℕ, ((L₀ + M) * C_sq * squareDist a b ^ (1 / 16 : ℝ)) *
            ((Real.sqrt 47 * R_sq) ^ n / (n.factorial : ℝ) ^ (1 / 4 : ℝ)) :=
          hsumm.tsum_le_tsum hterm_le (hsumm_base.mul_left _)
      _ = ((L₀ + M) * C_sq * squareDist a b ^ (1 / 16 : ℝ)) * S := tsum_mul_left
      _ = ((L₀ + M) * C_sq * S) * squareDist a b ^ (1 / 16 : ℝ) := by ring
  have htsum_nn : 0 ≤ ∑' n : ℕ, ((2 * (24 : ℕ) - 1 : ℝ) ^ ((n : ℝ) / 2)) * ‖f n‖ :=
    tsum_nonneg fun n ↦ mul_nonneg (Real.rpow_nonneg (by norm_num) _) (norm_nonneg _)
  have hint_bd : ∫ om, (X om) ^ 48 ∂μ ≤ C * squareDist a b ^ (3 : ℝ) := by
    have h48 : (2 * 24 : ℕ) = 48 := rfl
    rw [h48] at hX_int48
    refine hX_int48.trans ?_
    calc (∑' n : ℕ, ((2 * (24 : ℕ) - 1 : ℝ) ^ ((n : ℝ) / 2)) * ‖f n‖) ^ 48
        ≤ (((L₀ + M) * C_sq * S) * squareDist a b ^ (1 / 16 : ℝ)) ^ 48 :=
          pow_le_pow_left₀ htsum_nn htsum_le 48
      _ = C * (squareDist a b ^ (1 / 16 : ℝ)) ^ 48 := mul_pow _ _ 48
      _ = C * squareDist a b ^ (3 : ℝ) := by
          congr 1
          rw [← Real.rpow_natCast (_ ^ (1 / 16 : ℝ)) 48,
            ← Real.rpow_mul (squareDist_nonneg a b)]
          norm_num
  have hX_ae : (X : Ω → ℝ) =ᵐ[μ] fun om ↦
      classicalHeatSol (ξEps om) c w₀ (za.1.1, za.2) -
        classicalHeatSol (ξEps om) c w₀ (zb.1.1, zb.2) := by
    have hsub' : (X : Ω → ℝ) =ᵐ[μ] (hma.toLp _ : Ω → ℝ) - (hmb.toLp _ : Ω → ℝ) :=
      Lp.coeFn_sub (hma.toLp _) (hmb.toLp _)
    filter_upwards [hsub', hma.coeFn_toLp, hmb.coeFn_toLp] with om hsub ha' hb'
    rw [hsub, Pi.sub_apply, ha', hb']
  have h48_abs : ∀ r : ℝ, |r| ^ 48 = r ^ 48 := fun r ↦ by
    have h48_eq : (48 : ℕ) = 2 * 24 := rfl
    rw [h48_eq, pow_mul, pow_mul, sq_abs]
  have h48_nn : ∀ r : ℝ, 0 ≤ r ^ 48 := fun r ↦ by
    have h48_eq : (48 : ℕ) = 2 * 24 := rfl
    rw [h48_eq, pow_mul]; exact pow_nonneg (sq_nonneg r) 24
  have hpow48_int : Integrable (fun om ↦ (X om) ^ 48) μ := by
    have h1 := hX_48.integrable_norm_rpow (by norm_num) (by norm_num)
    refine h1.congr (.of_forall fun om ↦ ?_)
    have h24 : (((2 * 24 : ℕ) : ℝ≥0∞).toReal) = ((48 : ℕ) : ℝ) := by norm_num
    dsimp only
    rw [Real.norm_eq_abs, h24, Real.rpow_natCast, h48_abs]
  have hlint_eq : ∫⁻ om, ‖classicalHeatSol (ξEps om) c w₀ (za.1.1, za.2) -
        classicalHeatSol (ξEps om) c w₀ (zb.1.1, zb.2)‖ₑ ^ (48 : ℝ) ∂μ =
      ENNReal.ofReal (∫ om, (X om) ^ 48 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hpow48_int (.of_forall fun om ↦ h48_nn (X om))]
    refine lintegral_congr_ae ?_
    filter_upwards [hX_ae] with om hom
    have h48 : (48 : ℝ) = ((48 : ℕ) : ℝ) := by norm_num
    rw [← hom, Real.eNorm_eq_ofReal_abs, h48, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow (abs_nonneg _), h48_abs]
  rw [hlint_eq]
  exact ENNReal.ofReal_le_ofReal hint_bd

end TightnessBounds

end ProbabilityTheory.KpzColeHopf
