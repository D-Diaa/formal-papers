module

public import PaperLib.Probability.HypoellipticDiffusion.FokkerPlanckBalance

/-!
# Full `[0, t]` Relative-Entropy Balance and Fokker–Planck Evolution Assembly

This module completes the construction of the smooth Fokker–Planck evolution
`(B.evolvedMeasure f₀, B.evolvedDensity f₀)` for any parabolic-hypoelliptic boundary-driven
Langevin diffusion `B : BoundaryLangevinDiffusion ι κ` with `ℝ`-linear conservative drift `B.A₀`
and bulk fields `B.X k`:

1. **Right-continuity of relative entropy at `t = 0`**
   (`BoundaryLangevinDiffusion.tendsto_relativeEntropy_evolvedDensity_zero`):
   - Lower semicontinuity via Kipnis–Landim variational duality
     `integral_le_inv_mul_log_integral_exp_add_relativeEntropy` on truncated logarithms
     `W_n(x) = max (-n) (min n (log (f₀ x)))`, dominated convergence as `n → ∞`, and continuity of
     `ε ↦ ∫ W_n ∂μ_ε` at `ε = 0`.
   - Upper semicontinuity via an elementary pointwise `log (c / u) ≤ c / u - 1` conditional
     Gaussian data-processing inequality integrated over `x ~ ν_{T_+}`, `w ~ P`, and `y ~ volume`,
     using deterministic short-time spectral bounds on `S_ε(w) = T_+ Φ_ε Φ_εᵀ + C_ε` and the
     `O(ε^2)` forcing bound.
2. **Full `[0, t]` relative-entropy dissipation balance**
   (`BoundaryLangevinDiffusion.relativeEntropy_evolvedDensity_balance_Icc_zero`):
   passing `ε_n = t / (n + 2) ↓ 0` in
   `BoundaryLangevinDiffusion.relativeEntropy_evolvedDensity_balance_Icc` via monotone convergence
   (`lintegral_iSup`) for the nonnegative measurable dissipation
   `s ↦ B.totalDissipation (B.evolvedDensity f₀ s)`.
3. **Full evolution assembly**
   (`BoundaryLangevinDiffusion.exists_fokkerPlanckEvolution_of_initial`):
   packaging all seven clauses of `IsFokkerPlanckLangevinEvolution B (B.evolvedMeasure f₀)
   (B.evolvedDensity f₀)` together with `B.evolvedDensity f₀ 0 = f₀`.
-/

open MeasureTheory Filter Topology Matrix
open PaperLib.ProbabilityTheory.BoundaryLangevinDiffusion PaperLib.Matrix
open scoped NNReal ENNReal

namespace ProbabilityTheory

public section

/-! ### Section 1: Right-Continuity of Relative Entropy at `t = 0` -/

section RelativeEntropyContinuityAtZero

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Lower semicontinuity of relative entropy at `t = 0`:
for every `δ > 0`, eventually as `ε ↓ 0`, `H(f₀) - δ ≤ H(f_ε)`. -/
private lemma eventually_le_relativeEntropy_evolvedDensity
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      relativeEntropy (gaussianRefMeasure ι B.TPlus) f₀ - δ ≤
        relativeEntropy (gaussianRefMeasure ι B.TPlus) (B.evolvedDensity f₀ ε) := by
  let ν : Measure (ι → ℝ) := gaussianRefMeasure ι B.TPlus
  let W : ℕ → (ι → ℝ) → ℝ := fun n x ↦ max (-(n : ℝ)) (min (n : ℝ) (Real.log (f₀ x)))
  have hf₀_int : Integrable f₀ ν := by
    simpa only [one_mul] using hf₀.2.2.2.1 continuous_const (hasPolynomialGrowth_const 1)
  have hlog_cont : Continuous (fun x ↦ Real.log (f₀ x)) :=
    hf₀.1.continuous.log fun x ↦ (hf₀.2.1 x).ne'
  have hW_cont (n : ℕ) : Continuous (W n) :=
    continuous_const.max (continuous_const.min hlog_cont)
  have hW_abs_le_n (n : ℕ) (x : ι → ℝ) : |W n x| ≤ (n : ℝ) := by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hW_poly (n : ℕ) : HasPolynomialGrowth (W n) :=
    (hasPolynomialGrowth_const (n : ℝ)).of_le (hW_abs_le_n n)
  have hW_abs_le_log (n : ℕ) (x : ι → ℝ) : |W n x| ≤ |Real.log (f₀ x)| := by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    by_cases hlog : 0 ≤ Real.log (f₀ x)
    · have hmin_nn : 0 ≤ min (n : ℝ) (Real.log (f₀ x)) := le_min hn hlog
      have hW_eq : W n x = min (n : ℝ) (Real.log (f₀ x)) := max_eq_right (by linarith)
      rw [hW_eq, abs_of_nonneg hmin_nn, abs_of_nonneg hlog]
      exact min_le_right _ _
    · push Not at hlog
      have hmin_eq : min (n : ℝ) (Real.log (f₀ x)) = Real.log (f₀ x) := min_eq_right (by linarith)
      have hW_np : W n x ≤ 0 := max_le (by linarith) (by rw [hmin_eq]; exact hlog.le)
      have hW_ge : Real.log (f₀ x) ≤ W n x := by rw [← hmin_eq]; exact le_max_right _ _
      rw [abs_of_nonpos hW_np, abs_of_neg hlog]
      linarith
  have hW_tendsto (x : ι → ℝ) : Tendsto (fun n : ℕ ↦ W n x) atTop (𝓝 (Real.log (f₀ x))) := by
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge |Real.log (f₀ x)|
    filter_upwards [eventually_ge_atTop N] with n hn
    have hle : |Real.log (f₀ x)| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
    have habs := abs_le.mp hle
    dsimp only [W]
    rw [min_eq_right habs.2, max_eq_right habs.1]
  have hlin_tendsto : Tendsto (fun n : ℕ ↦ ∫ x, W n x * f₀ x ∂ν) atTop
      (𝓝 (relativeEntropy ν f₀)) := by
    have hrew : relativeEntropy ν f₀ = ∫ x, Real.log (f₀ x) * f₀ x ∂ν := by
      rw [relativeEntropy_apply]
      exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
    rw [hrew]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ |f₀ x * Real.log (f₀ x)|)
      (fun n ↦ ((hW_cont n).mul hf₀.1.continuous).aestronglyMeasurable)
      hf₀.2.2.2.2.abs (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hf₀.2.1 x), mul_comm (f₀ x)]
      exact mul_le_mul_of_nonneg_right (hW_abs_le_log n x) (hf₀.2.1 x).le
    · exact (hW_tendsto x).mul_const (f₀ x)
  have hexp_tendsto : Tendsto (fun n : ℕ ↦ ∫ x, Real.exp (W n x) ∂ν) atTop (𝓝 (1 : ℝ)) := by
    rw [← hf₀.2.2.1]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ 1 + f₀ x)
      (fun n ↦ (Real.continuous_exp.comp (hW_cont n)).aestronglyMeasurable)
      ((integrable_const (1 : ℝ)).add hf₀_int)
      (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      by_cases hWn : W n x ≤ 0
      · have h1 : Real.exp (W n x) ≤ 1 := Real.exp_le_one_iff.mpr hWn
        linarith [hf₀.2.1 x]
      · push Not at hWn
        have hW_le : W n x ≤ Real.log (f₀ x) := by
          have hn : -(n : ℝ) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have hne : W n x ≠ -(n : ℝ) := by linarith
          have hW_eq : W n x = min (n : ℝ) (Real.log (f₀ x)) := by
            rcases max_choice (-(n : ℝ)) (min (n : ℝ) (Real.log (f₀ x))) with h | h
            · exact absurd h hne
            · exact h
          rw [hW_eq]
          exact min_le_right _ _
        have h1 : Real.exp (W n x) ≤ f₀ x := by
          calc Real.exp (W n x) ≤ Real.exp (Real.log (f₀ x)) := Real.exp_le_exp.mpr hW_le
            _ = f₀ x := Real.exp_log (hf₀.2.1 x)
        linarith
    · simpa only [Function.comp_def, Real.exp_log (hf₀.2.1 x)] using
        (Real.continuous_exp.tendsto (Real.log (f₀ x))).comp (hW_tendsto x)
  have hlog_exp_tendsto :
      Tendsto (fun n : ℕ ↦ Real.log (∫ x, Real.exp (W n x) ∂ν)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hexp_tendsto
  have hdiff_tendsto :
      Tendsto (fun n : ℕ ↦ (∫ x, W n x * f₀ x ∂ν) - Real.log (∫ x, Real.exp (W n x) ∂ν))
        atTop (𝓝 (relativeEntropy ν f₀)) := by
    simpa only [sub_zero] using hlin_tendsto.sub hlog_exp_tendsto
  have hev_N : ∀ᶠ n : ℕ in atTop,
      relativeEntropy ν f₀ - δ / 2 <
        (∫ x, W n x * f₀ x ∂ν) - Real.log (∫ x, Real.exp (W n x) ∂ν) :=
    hdiff_tendsto.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := hev_N.exists
  have hcont_N : Tendsto (fun ε : ℝ ↦ ∫ x, W N x ∂(B.evolvedMeasure f₀ ε)) (𝓝[>] 0)
      (𝓝 (∫ x, W N x * f₀ x ∂ν)) := by
    have h0 := (B.integrable_evolvedMeasure_of_hasPolynomialGrowth hA₀ hX hf₀
      (hW_cont N) (hW_poly N) le_rfl).2.2
    rw [B.evolvedDensity_zero] at h0
    rw [← h0]
    exact ((B.continuousOn_integral_evolvedMeasure hA₀ hX hf₀ (hW_cont N) (hW_poly N)) 0
      Set.self_mem_Ici).mono Set.Ioi_subset_Ici_self
  have hev_ε : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∫ x, W N x * f₀ x ∂ν) - δ / 2 < ∫ x, W N x ∂(B.evolvedMeasure f₀ ε) :=
    hcont_N.eventually (Ioi_mem_nhds (by linarith))
  filter_upwards [hev_ε, self_mem_nhdsWithin] with ε hε_low hε_pos
  have hε_nn : 0 ≤ ε := le_of_lt hε_pos
  have hpoly_ε := B.integrable_evolvedMeasure_of_hasPolynomialGrowth hA₀ hX hf₀
    (hW_cont N) (hW_poly N) hε_nn
  have hexp_int_N : Integrable (fun x ↦ Real.exp ((1 : ℝ) * W N x)) ν :=
    (integrable_const (Real.exp (N : ℝ))).mono'
      (Real.continuous_exp.comp (continuous_const.mul (hW_cont N))).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hW_abs_le_n N x)))
  have hkl := integral_le_inv_mul_log_integral_exp_add_relativeEntropy (ν := ν) (α := 1)
    zero_lt_one (ae_of_all _ fun x ↦ (B.evolvedDensity_pos hA₀ hX hf₀ hε_nn x).le)
    (B.integrable_evolvedDensity_and_integral_eq_one hA₀ hX hf₀ hε_nn).2
    hpoly_ε.2.1 hexp_int_N (B.integrable_evolvedDensity_mul_log hA₀ hX hf₀ hε_nn)
  simp only [inv_one, one_mul] at hkl
  rw [← hpoly_ε.2.2] at hkl
  linarith

/-- Determinant lower bound from a uniform quadratic-form lower bound `m ‖v‖² ≤ vᵀ C v`. -/
private lemma pow_le_det_of_le_quad {C : Matrix ι ι ℝ} (hC : C.PosDef) {m : ℝ} (hm : 0 ≤ m)
    (hlo : ∀ v : ι → ℝ, m * dotProduct v v ≤ dotProduct v (C.mulVec v)) :
    m ^ Fintype.card ι ≤ C.det := by
  rw [hC.1.det_eq_prod_eigenvalues]
  calc m ^ Fintype.card ι
      = ∏ _i : ι, m := by simp [Finset.prod_const]
    _ ≤ ∏ i : ι, hC.1.eigenvalues i := Finset.prod_le_prod₀ (fun _ _ ↦ hm) fun i _ ↦ by
        let v : ι → ℝ := ⇑(hC.1.eigenvectorBasis i)
        have hv_dot : dotProduct v v = 1 := by
          have hnorm := hC.1.eigenvectorBasis.orthonormal.1 i
          have hsq : dotProduct v v = ‖hC.1.eigenvectorBasis i‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp [v, dotProduct, Real.norm_eq_abs, sq]
          rw [hsq, hnorm, one_pow]
        have heig : dotProduct v (C.mulVec v) = hC.1.eigenvalues i := by
          have h1 := hC.1.eigenvalues_eq i
          simpa [v, star_trivial, RCLike.re_to_real] using h1.symm
        have hle := hlo v
        rwa [heig, hv_dot, mul_one] at hle

omit [DecidableEq ι] in
/-- Quadratic perturbation bound: for `ε > 0`,
`(1 - ε) ‖y‖² - ε⁻¹ ‖b‖² ≤ ‖y - b‖²`. -/
private lemma one_sub_mul_dotProduct_le_dotProduct_sub {ε : ℝ} (hε : 0 < ε) (y b : ι → ℝ) :
    (1 - ε) * dotProduct y y - ε⁻¹ * dotProduct b b ≤ dotProduct (y - b) (y - b) := by
  have hcoord (i : ι) :
      (1 - ε) * (y i * y i) - ε⁻¹ * (b i * b i) ≤ (y i - b i) * (y i - b i) := by
    have hsq : 0 ≤ ε⁻¹ * (ε * y i - b i) ^ 2 := mul_nonneg (inv_nonneg.mpr hε.le) (sq_nonneg _)
    have hident : (y i - b i) * (y i - b i) - ((1 - ε) * (y i * y i) - ε⁻¹ * (b i * b i)) =
        ε⁻¹ * (ε * y i - b i) ^ 2 + b i ^ 2 := by
      field_simp [hε.ne']; ring
    nlinarith [sq_nonneg (b i)]
  have hsum : ∑ i : ι, ((1 - ε) * (y i * y i) - ε⁻¹ * (b i * b i)) ≤
      ∑ i : ι, (y i - b i) * (y i - b i) := Finset.sum_le_sum fun i _ ↦ hcoord i
  simpa only [dotProduct, Pi.sub_apply, Finset.sum_sub_distrib, ← Finset.mul_sum] using hsum

/-- Pointwise Gaussian log-ratio bound: if `S` has two-sided spectral bounds
`λ_lo ‖v‖² ≤ vᵀ S v ≤ λ_hi ‖v‖²` (`0 < λ_lo ≤ λ_hi`) and `‖b‖² ≤ K_b ε²`, then for `ε > 0`,
`log (gaussDensity b S y / gaussianRefDensity ι T y)` is bounded by an explicit quadratic in `y`
whose coefficients vanish as `ε ↓ 0`, `λ_lo → T`, `λ_hi → T`. -/
private lemma log_gaussDensity_div_gaussianRefDensity_le
    {T : ℝ≥0} (hT : T ≠ 0) {b : ι → ℝ} {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {ε lamLo lamHi Kb : ℝ} (hε : 0 < ε) (hLo : 0 < lamLo) (hHi : 0 < lamHi)
    (hS_lo : ∀ v : ι → ℝ, lamLo * dotProduct v v ≤ dotProduct v (S.mulVec v))
    (hS_hi : ∀ v : ι → ℝ, dotProduct v (S.mulVec v) ≤ lamHi * dotProduct v v)
    (hb : dotProduct b b ≤ Kb * ε ^ 2) (y : ι → ℝ) :
    Real.log (gaussDensity b S y / gaussianRefDensity ι T y) ≤
      (((Fintype.card ι : ℝ) / 2) * Real.log ((T : ℝ) / lamLo) +
          (1 / 2) * lamHi⁻¹ * Kb * ε) +
        ((1 / 2) * ((T : ℝ)⁻¹ - (1 - ε) * lamHi⁻¹)) * dotProduct y y := by
  have hT_pos : 0 < (T : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT)
  have hdet_lo : lamLo ^ Fintype.card ι ≤ S.det := pow_le_det_of_le_quad hS hLo.le hS_lo
  have hsqrt_lo : lamLo ^ ((Fintype.card ι : ℝ) / 2) ≤ Real.sqrt S.det := by
    have hsq : Real.sqrt (lamLo ^ Fintype.card ι) = lamLo ^ ((Fintype.card ι : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hLo.le]
      congr 1; ring
    rw [← hsq]
    exact Real.sqrt_le_sqrt hdet_lo
  have hquad_lo :
      lamHi⁻¹ * ((1 - ε) * dotProduct y y - Kb * ε) ≤
        dotProduct (y - b) (S⁻¹.mulVec (y - b)) := by
    have hinv := inv_mul_dotProduct_le_dotProduct_inv_mulVec hS hS_hi (y - b)
    have hsub := one_sub_mul_dotProduct_le_dotProduct_sub hε y b
    have hb' : ε⁻¹ * dotProduct b b ≤ Kb * ε := by
      calc ε⁻¹ * dotProduct b b ≤ ε⁻¹ * (Kb * ε ^ 2) :=
            mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hε.le)
        _ = Kb * ε := by field_simp [hε.ne']
    exact (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hHi.le)).trans hinv
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hpow_split :
      (2 * Real.pi * (T : ℝ)) ^ (-(Fintype.card ι : ℝ) / 2) =
        (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
          (T : ℝ) ^ (-(Fintype.card ι : ℝ) / 2) :=
    Real.mul_rpow h2pi_pos.le hT_pos.le
  have hratio : gaussDensity b S y / gaussianRefDensity ι T y =
      ((T : ℝ) ^ ((Fintype.card ι : ℝ) / 2) * (Real.sqrt S.det)⁻¹) *
        Real.exp (-(1 / 2) * dotProduct (y - b) (S⁻¹.mulVec (y - b)) +
          (1 / 2) * (T : ℝ)⁻¹ * dotProduct y y) := by
    rw [gaussDensity_apply, gaussianRefDensity_eq_exp_halfSumSq hT y, hpow_split]
    have h2pi_ne : (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos h2pi_pos _).ne'
    have hTpow : ((T : ℝ) ^ (-(Fintype.card ι : ℝ) / 2))⁻¹ =
        (T : ℝ) ^ ((Fintype.card ι : ℝ) / 2) := by
      rw [← Real.rpow_neg hT_pos.le]; congr 1; ring
    have hhs : halfSumSq y = (1 / 2) * dotProduct y y := by
      rw [halfSumSq_apply, dotProduct]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ sq (y i)
    have hexp_eq : Real.exp (-(1 / 2) * dotProduct (y - b) (S⁻¹.mulVec (y - b))) /
        Real.exp (-halfSumSq y / (T : ℝ)) =
        Real.exp (-(1 / 2) * dotProduct (y - b) (S⁻¹.mulVec (y - b)) +
          (1 / 2) * (T : ℝ)⁻¹ * dotProduct y y) := by
      rw [← Real.exp_sub, hhs]; congr 1; ring
    calc (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * (Real.sqrt S.det)⁻¹ *
            Real.exp (-(1 / 2) * dotProduct (y - b) (S⁻¹.mulVec (y - b))) /
            ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * (T : ℝ) ^ (-(Fintype.card ι : ℝ) / 2) *
              Real.exp (-halfSumSq y / (T : ℝ)))
        = (((T : ℝ) ^ (-(Fintype.card ι : ℝ) / 2))⁻¹ * (Real.sqrt S.det)⁻¹) *
            (Real.exp (-(1 / 2) * dotProduct (y - b) (S⁻¹.mulVec (y - b))) /
              Real.exp (-halfSumSq y / (T : ℝ))) := by field_simp [h2pi_ne]
      _ = _ := by rw [hTpow, hexp_eq]
  have hpre_pos : 0 < (T : ℝ) ^ ((Fintype.card ι : ℝ) / 2) * (Real.sqrt S.det)⁻¹ :=
    mul_pos (Real.rpow_pos_of_pos hT_pos _) (inv_pos.mpr (Real.sqrt_pos.mpr hS.det_pos))
  have hpre_le : (T : ℝ) ^ ((Fintype.card ι : ℝ) / 2) * (Real.sqrt S.det)⁻¹ ≤
      ((T : ℝ) / lamLo) ^ ((Fintype.card ι : ℝ) / 2) := by
    rw [Real.div_rpow hT_pos.le hLo.le, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ (Real.rpow_pos_of_pos hLo _) hsqrt_lo)
      (Real.rpow_pos_of_pos hT_pos _).le
  rw [hratio, Real.log_mul hpre_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hlog_pre : Real.log ((T : ℝ) ^ ((Fintype.card ι : ℝ) / 2) * (Real.sqrt S.det)⁻¹) ≤
      ((Fintype.card ι : ℝ) / 2) * Real.log ((T : ℝ) / lamLo) := by
    calc Real.log ((T : ℝ) ^ ((Fintype.card ι : ℝ) / 2) * (Real.sqrt S.det)⁻¹)
        ≤ Real.log (((T : ℝ) / lamLo) ^ ((Fintype.card ι : ℝ) / 2)) :=
          Real.log_le_log hpre_pos hpre_le
      _ = ((Fintype.card ι : ℝ) / 2) * Real.log ((T : ℝ) / lamLo) :=
          Real.log_rpow (div_pos hT_pos hLo) _
  linarith

/-- Product integrability of `(x, w) ↦ h x * gaussDensity (B.condMean ε w x) (covMat B ε w) y`
on `ν_{T_+}.prod P` for any `ν_{T_+}`-integrable `h`, `ε > 0`, and `y : ι → ℝ`. -/
private lemma integrable_mul_gaussDensity_prod_x_omega
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {ε : ℝ} (hε : 0 < ε) (y : ι → ℝ) {h : (ι → ℝ) → ℝ}
    (hh : Integrable h (gaussianRefMeasure ι B.TPlus)) :
    Integrable
      (fun p : (ι → ℝ) × MultiWienerSpace κ ↦
        h p.1 * gaussDensity (B.condMean ε.toNNReal p.2 p.1) (covMat B ε.toNNReal p.2) y)
      ((gaussianRefMeasure ι B.TPlus).prod (multiWienerMeasure κ)) := by
  have : Nonempty ι := ⟨B.iMinus⟩
  have hε' : (0 : ℝ≥0) < ε.toNNReal := Real.toNNReal_pos.mpr hε
  let ν := gaussianRefMeasure ι B.TPlus
  let P := multiWienerMeasure κ
  have hK_asm : AEStronglyMeasurable
      (fun p : (ι → ℝ) × MultiWienerSpace κ ↦
        gaussDensity (B.condMean ε.toNNReal p.2 p.1) (covMat B ε.toNNReal p.2) y)
      (ν.prod P) := by
    let U : Set (((ι → ℝ) × (ι → ι → ℝ)) × (ι → ℝ)) :=
      (Set.univ ×ˢ {C : ι → ι → ℝ | 0 < Matrix.det C}) ×ˢ Set.univ
    have hdet_cont : Continuous (fun C : ι → ι → ℝ ↦ Matrix.det C) := by
      change Continuous (fun C : Matrix ι ι ℝ ↦ C.det)
      simp only [Matrix.det_apply]; fun_prop
    have hU : IsOpen U :=
      (isOpen_univ.prod (isOpen_lt continuous_const hdet_cont)).prod isOpen_univ
    have hU_ne : U.Nonempty :=
      ⟨((0, ((1 : Matrix ι ι ℝ) : ι → ι → ℝ)), 0),
        ⟨⟨Set.mem_univ _, by change 0 < Matrix.det (1 : Matrix ι ι ℝ); simp⟩, Set.mem_univ _⟩⟩
    have hg_cont : ContinuousOn (fun q : ((ι → ℝ) × (ι → ι → ℝ)) × (ι → ℝ) ↦
        gaussDensity q.1.1 (q.1.2 : Matrix ι ι ℝ) q.2) U := by
      have h0 := continuousOn_iteratedFDeriv_gaussDensity (ι := ι) 0
      have heval :
          Continuous (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ ι → ℝ) ℝ ↦ L 0) :=
        continuous_eval_const 0
      exact (heval.comp_continuousOn h0).congr
        (fun q _ ↦ (iteratedFDeriv_zero_apply (𝕜 := ℝ) (f := gaussDensity q.1.1 q.1.2)
          (x := q.2) (m := 0)).symm)
    have hmeas : Measurable (fun p : (ι → ℝ) × MultiWienerSpace κ ↦
        (((B.condMean ε.toNNReal p.2 p.1, (covMat B ε.toNNReal p.2 : ι → ι → ℝ)), y) :
          ((ι → ℝ) × (ι → ι → ℝ)) × (ι → ℝ))) :=
      ((B.measurable_condMean hA₀ hX ε.toNNReal).prodMk
        ((B.measurable_covMat ε.toNNReal).comp measurable_snd)).prodMk measurable_const
    have hmem : ∀ᵐ p : (ι → ℝ) × MultiWienerSpace κ ∂(ν.prod P),
        (((B.condMean ε.toNNReal p.2 p.1, (covMat B ε.toNNReal p.2 : ι → ι → ℝ)), y) :
          ((ι → ℝ) × (ι → ι → ℝ)) × (ι → ℝ)) ∈ U := by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae
        (B.ae_forall_covMat_posDef hA₀ hX)] with p hpos
      exact ⟨⟨Set.mem_univ _, (hpos ε.toNNReal hε').det_pos⟩, Set.mem_univ _⟩
    exact aestronglyMeasurable_comp_of_continuousOn hU hU_ne hg_cont hmeas hmem
  obtain ⟨K0, hK0_nn, hK0⟩ := exists_norm_iteratedFDeriv_gaussDensity_le (ι := ι) 0
  let bd : MultiWienerSpace κ → ℝ := fun w ↦
    K0 * (1 + (minQuadForm (covMat B ε.toNNReal w))⁻¹ ^ (Fintype.card ι + 0))
  have hbd_int : Integrable bd P :=
    ((integrable_const (1 : ℝ)).add
      (B.integrable_inv_minQuadForm_covMat_pow hA₀ hX hε' (Fintype.card ι + 0))).const_mul K0
  refine (hh.abs.mul_prod hbd_int).mono'
    ((hh.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      hK_asm) ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (B.ae_forall_covMat_posDef hA₀ hX)] with p hpos
  have hC := hpos ε.toNNReal hε'
  have hK_bd : ‖gaussDensity (B.condMean ε.toNNReal p.2 p.1) (covMat B ε.toNNReal p.2) y‖ ≤
      bd p.2 := by
    have h1 := hK0 (m := B.condMean ε.toNNReal p.2 p.1) hC y
    rw [norm_iteratedFDeriv_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (inv_sqrt_pow_le_one_add_inv_pow (minQuadForm_pos_of_posDef hC) _) hK0_nn)
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hK_bd (abs_nonneg _)

/-- Upper semicontinuity of relative entropy at `t = 0`:
for every `δ > 0`, eventually as `ε ↓ 0`, `H(f_ε) ≤ H(f₀) + δ`. -/
private lemma eventually_relativeEntropy_evolvedDensity_le
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      relativeEntropy (gaussianRefMeasure ι B.TPlus) (B.evolvedDensity f₀ ε) ≤
        relativeEntropy (gaussianRefMeasure ι B.TPlus) f₀ + δ := by
  let ν : Measure (ι → ℝ) := gaussianRefMeasure ι B.TPlus
  let P : Measure (MultiWienerSpace κ) := multiWienerMeasure κ
  let αr : ℝ := B.scale * B.γTilde
  let ΔT : ℝ := |(B.TMinus : ℝ) - (B.TPlus : ℝ)|
  have hTp_pos : 0 < (B.TPlus : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr B.TPlus_ne_zero)
  have hαr_nn : 0 ≤ αr := mul_nonneg B.scale_pos.le B.γTilde_pos.le
  have hΔT_nn : 0 ≤ ΔT := abs_nonneg _
  obtain ⟨Kb, hKb_nn, hKb⟩ := B.exists_forcingIntegral_dot_le_mul_sq (1 : ℝ≥0)
  have hf₀_int : Integrable f₀ ν := by
    simpa only [one_mul] using hf₀.2.2.2.1 continuous_const (hasPolynomialGrowth_const 1)
  let lamLo : ℝ → ℝ := fun ε ↦ (B.TPlus : ℝ) - ΔT * αr * ε
  let lamHi : ℝ → ℝ := fun ε ↦ (B.TPlus : ℝ) + ΔT * αr * ε
  let a₁ : ℝ → ℝ := fun ε ↦
    ((Fintype.card ι : ℝ) / 2) * Real.log ((B.TPlus : ℝ) / lamLo ε) +
      (1 / 2) * (lamHi ε)⁻¹ * Kb * ε
  let a₂ : ℝ → ℝ := fun ε ↦ (1 / 2) * ((B.TPlus : ℝ)⁻¹ - (1 - ε) * (lamHi ε)⁻¹)
  have hstep (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hLo : 0 < lamLo ε) :
      relativeEntropy ν (B.evolvedDensity f₀ ε) ≤
        relativeEntropy ν f₀ + a₁ ε +
          a₂ ε * ∫ y, dotProduct y y ∂(B.evolvedMeasure f₀ ε) := by
    have hHi : 0 < lamHi ε := by dsimp only [lamHi]; positivity
    have hε_coe : (ε.toNNReal : ℝ) = ε := Real.coe_toNNReal ε hε.le
    have hε_le1 : ε.toNNReal ≤ (1 : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, hε_coe]; exact hε1
    have hε'_pos : (0 : ℝ≥0) < ε.toNNReal := Real.toNNReal_pos.mpr hε
    have hgood : ∀ᵐ w ∂P,
        (covMat B ε.toNNReal w).PosDef ∧
        (∀ v : ι → ℝ,
          lamLo ε * dotProduct v v ≤
            dotProduct v (((B.TPlus : ℝ) •
              (flowMat B ε.toNNReal w * (flowMat B ε.toNNReal w)ᵀ) +
              covMat B ε.toNNReal w).mulVec v)) ∧
        (∀ v : ι → ℝ,
          dotProduct v (((B.TPlus : ℝ) •
              (flowMat B ε.toNNReal w * (flowMat B ε.toNNReal w)ᵀ) +
              covMat B ε.toNNReal w).mulVec v) ≤
            lamHi ε * dotProduct v v) ∧
        dotProduct ((flowMat B ε.toNNReal w).mulVec (B.forcingIntegral ε.toNNReal w))
          ((flowMat B ε.toNNReal w).mulVec (B.forcingIntegral ε.toNNReal w)) ≤ Kb * ε ^ 2 := by
      filter_upwards [B.ae_forall_covMat_posDef hA₀ hX, ae_forall_flowMat_props B hA₀ hX,
        ae_forall_covMat_identity_and_bounds B hA₀ hX] with w hpos hflow hcov
      have hC := hpos ε.toNNReal hε'_pos
      let Φ := flowMat B ε.toNNReal w
      let Ψ := invFlowMat B ε.toNNReal w
      have hΨ_tr := dotProduct_transpose_mulVec_le_of_mulVec_le
        (fun u ↦ (hflow.2.2.2.2.2.2 ε.toNNReal u).2)
      have hΦΨ : Φ * Ψ = 1 := (hflow.2.2.2.2.1 ε.toNNReal).2
      have hΨTΦT : Ψᵀ * Φᵀ = 1 := by rw [← Matrix.transpose_mul, hΦΨ, Matrix.transpose_one]
      have hΦT_lo (v : ι → ℝ) :
          Real.exp (-(αr * ε)) * dotProduct v v ≤ dotProduct (Φᵀ.mulVec v) (Φᵀ.mulVec v) := by
        have hv : Ψᵀ.mulVec (Φᵀ.mulVec v) = v := by
          rw [Matrix.mulVec_mulVec, hΨTΦT, Matrix.one_mulVec]
        have h1 : dotProduct v v ≤
            Real.exp (αr * ε) * dotProduct (Φᵀ.mulVec v) (Φᵀ.mulVec v) := by
          dsimp only [Ψ] at hv
          simpa only [hv, hε_coe, αr] using hΨ_tr (Φᵀ.mulVec v)
        calc Real.exp (-(αr * ε)) * dotProduct v v
            ≤ Real.exp (-(αr * ε)) *
                (Real.exp (αr * ε) * dotProduct (Φᵀ.mulVec v) (Φᵀ.mulVec v)) :=
              mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
          _ = dotProduct (Φᵀ.mulVec v) (Φᵀ.mulVec v) := by
              rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      have hΦT_hi (v : ι → ℝ) : dotProduct (Φᵀ.mulVec v) (Φᵀ.mulVec v) ≤ dotProduct v v :=
        (hflow.2.2.2.2.2.1 ε.toNNReal v).2.2
      have hdiff_le (v : ι → ℝ) :
          dotProduct v v - dotProduct (Φᵀ.mulVec v) (Φᵀ.mulVec v) ≤ αr * ε * dotProduct v v := by
        have hexp : 1 - Real.exp (-(αr * ε)) ≤ αr * ε := by
          linarith [Real.add_one_le_exp (-(αr * ε))]
        have hvv : 0 ≤ dotProduct v v := dotProduct_self_nonneg v
        calc dotProduct v v - dotProduct (Φᵀ.mulVec v) (Φᵀ.mulVec v)
            ≤ (1 - Real.exp (-(αr * ε))) * dotProduct v v := by linarith [hΦT_lo v]
          _ ≤ αr * ε * dotProduct v v := mul_le_mul_of_nonneg_right hexp hvv
      have hquad_S (v : ι → ℝ) :
          dotProduct v (((B.TPlus : ℝ) • (Φ * Φᵀ) + covMat B ε.toNNReal w).mulVec v) =
            (B.TPlus : ℝ) * dotProduct (Φᵀ.mulVec v) (Φᵀ.mulVec v) +
              dotProduct v ((covMat B ε.toNNReal w).mulVec v) := by
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
          ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      have hcov_v := (hcov ε.toNNReal).2
      refine ⟨hC, fun v ↦ ?_, fun v ↦ ?_, ?_⟩
      · rw [hquad_S v]
        have hd_nn : 0 ≤ dotProduct v v - dotProduct (Φᵀ.mulVec v) (Φᵀ.mulVec v) := by
          linarith [hΦT_hi v]
        have hmin_ge : -ΔT ≤ min (B.TMinus : ℝ) (B.TPlus : ℝ) - (B.TPlus : ℝ) := by
          dsimp only [ΔT]
          rcases le_total (B.TMinus : ℝ) (B.TPlus : ℝ) with h | h
          · rw [min_eq_left h, abs_of_nonpos (by linarith)]; linarith
          · rw [min_eq_right h, sub_self]; linarith [abs_nonneg ((B.TMinus : ℝ) - (B.TPlus : ℝ))]
        have h1 : -ΔT * (dotProduct v v - dotProduct (Φᵀ.mulVec v) (Φᵀ.mulVec v)) ≤
            (min (B.TMinus : ℝ) (B.TPlus : ℝ) - (B.TPlus : ℝ)) *
              (dotProduct v v - dotProduct (Φᵀ.mulVec v) (Φᵀ.mulVec v)) :=
          mul_le_mul_of_nonneg_right hmin_ge hd_nn
        have h2 : ΔT * (dotProduct v v - dotProduct (Φᵀ.mulVec v) (Φᵀ.mulVec v)) ≤
            ΔT * (αr * ε * dotProduct v v) :=
          mul_le_mul_of_nonneg_left (hdiff_le v) hΔT_nn
        dsimp only [lamLo]
        linarith [(hcov_v v).1]
      · rw [hquad_S v]
        have hd_nn : 0 ≤ dotProduct v v - dotProduct (Φᵀ.mulVec v) (Φᵀ.mulVec v) := by
          linarith [hΦT_hi v]
        have hmax_le : max (B.TMinus : ℝ) (B.TPlus : ℝ) - (B.TPlus : ℝ) ≤ ΔT := by
          dsimp only [ΔT]
          rcases le_total (B.TMinus : ℝ) (B.TPlus : ℝ) with h | h
          · rw [max_eq_right h, sub_self]; exact abs_nonneg _
          · rw [max_eq_left h, abs_of_nonneg (by linarith)]
        have h1 : (max (B.TMinus : ℝ) (B.TPlus : ℝ) - (B.TPlus : ℝ)) *
              (dotProduct v v - dotProduct (Φᵀ.mulVec v) (Φᵀ.mulVec v)) ≤
            ΔT * (dotProduct v v - dotProduct (Φᵀ.mulVec v) (Φᵀ.mulVec v)) :=
          mul_le_mul_of_nonneg_right hmax_le hd_nn
        have h2 : ΔT * (dotProduct v v - dotProduct (Φᵀ.mulVec v) (Φᵀ.mulVec v)) ≤
            ΔT * (αr * ε * dotProduct v v) :=
          mul_le_mul_of_nonneg_left (hdiff_le v) hΔT_nn
        dsimp only [lamHi]
        linarith [(hcov_v v).2.1]
      · calc dotProduct (Φ.mulVec (B.forcingIntegral ε.toNNReal w))
              (Φ.mulVec (B.forcingIntegral ε.toNNReal w))
            ≤ dotProduct (B.forcingIntegral ε.toNNReal w) (B.forcingIntegral ε.toNNReal w) :=
              (hflow.2.2.2.2.2.1 ε.toNNReal _).2.1
          _ ≤ Kb * (ε.toNNReal : ℝ) ^ 2 := hKb ε.toNNReal hε_le1 w
          _ = Kb * ε ^ 2 := by rw [hε_coe]
    have hpt_y (y : ι → ℝ) :
        B.evolvedRho f₀ ε y * Real.log (B.evolvedDensity f₀ ε y) ≤
          (∫ x, (f₀ x * Real.log (f₀ x)) * B.transitionKernel ε x y ∂ν) +
            (a₁ ε + a₂ ε * dotProduct y y) * B.evolvedRho f₀ ε y := by
      let ρy : ℝ := B.evolvedRho f₀ ε y
      let fy : ℝ := B.evolvedDensity f₀ ε y
      let gy : ℝ := gaussianRefDensity ι B.TPlus y
      have hρ_pos : 0 < ρy := B.evolvedRho_pos hA₀ hX hf₀ hε.le y
      have hf_pos : 0 < fy := B.evolvedDensity_pos hA₀ hX hf₀ hε.le y
      have hg_pos : 0 < gy := gaussianRefDensity_pos B.TPlus_ne_zero y
      have hfg : fy * gy = ρy := B.evolvedDensity_mul_gaussianRefDensity f₀ ε y
      have hprod_f0 := integrable_mul_gaussDensity_prod_x_omega B hA₀ hX hε y hf₀_int
      have hprod_flog := integrable_mul_gaussDensity_prod_x_omega B hA₀ hX hε y hf₀.2.2.2.2
      have hFub_f0 : ∫ w, (∫ x, f₀ x *
            gaussDensity (B.condMean ε.toNNReal w x) (covMat B ε.toNNReal w) y ∂ν) ∂P = ρy := by
        calc ∫ w, (∫ x, f₀ x *
                gaussDensity (B.condMean ε.toNNReal w x) (covMat B ε.toNNReal w) y ∂ν) ∂P
            = ∫ x, (∫ w, f₀ x *
                gaussDensity (B.condMean ε.toNNReal w x) (covMat B ε.toNNReal w) y ∂P) ∂ν :=
              (integral_prod_symm _ hprod_f0).symm.trans (integral_prod _ hprod_f0)
          _ = ∫ x, f₀ x * B.transitionKernel ε x y ∂ν := by
              refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
              dsimp only
              rw [integral_const_mul, BoundaryLangevinDiffusion.transitionKernel_apply]
          _ = ρy := (B.evolvedRho_of_pos f₀ hε y).symm
      have hFub_flog : ∫ w, (∫ x, (f₀ x * Real.log (f₀ x)) *
            gaussDensity (B.condMean ε.toNNReal w x) (covMat B ε.toNNReal w) y ∂ν) ∂P =
          ∫ x, (f₀ x * Real.log (f₀ x)) * B.transitionKernel ε x y ∂ν := by
        calc ∫ w, (∫ x, (f₀ x * Real.log (f₀ x)) *
                gaussDensity (B.condMean ε.toNNReal w x) (covMat B ε.toNNReal w) y ∂ν) ∂P
            = ∫ x, (∫ w, (f₀ x * Real.log (f₀ x)) *
                gaussDensity (B.condMean ε.toNNReal w x) (covMat B ε.toNNReal w) y ∂P) ∂ν :=
              (integral_prod_symm _ hprod_flog).symm.trans (integral_prod _ hprod_flog)
          _ = ∫ x, (f₀ x * Real.log (f₀ x)) * B.transitionKernel ε x y ∂ν := by
              refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
              dsimp only
              rw [integral_const_mul, BoundaryLangevinDiffusion.transitionKernel_apply]
      have hw_ineq : ∀ᵐ w ∂P,
          (∫ x, f₀ x *
              gaussDensity (B.condMean ε.toNNReal w x) (covMat B ε.toNNReal w) y ∂ν) *
            (Real.log fy - a₁ ε - a₂ ε * dotProduct y y) -
          (∫ x, (f₀ x * Real.log (f₀ x)) *
              gaussDensity (B.condMean ε.toNNReal w x) (covMat B ε.toNNReal w) y ∂ν) ≤
          ρy - ∫ x, f₀ x *
              gaussDensity (B.condMean ε.toNNReal w x) (covMat B ε.toNNReal w) y ∂ν := by
        filter_upwards [hgood] with w ⟨hC, hS_lo, hS_hi, hb_le⟩
        let Φ := flowMat B ε.toNNReal w
        let b := Φ.mulVec (B.forcingIntegral ε.toNNReal w)
        let C := covMat B ε.toNNReal w
        let S := (B.TPlus : ℝ) • (Φ * Φᵀ) + C
        have hS : S.PosDef := posDef_smul_mul_transpose_add B.TPlus Φ hC
        let qw : ℝ := gaussDensity b S y
        have hq_pos : 0 < qw := gaussDensity_pos hS y
        have hlog_q : Real.log (qw / gy) ≤ a₁ ε + a₂ ε * dotProduct y y :=
          log_gaussDensity_div_gaussianRefDensity_le B.TPlus_ne_zero hS hε hLo hHi
            hS_lo hS_hi hb_le y
        have hcond_eq (x : ι → ℝ) : B.condMean ε.toNNReal w x = Φ.mulVec x + b := by
          rw [BoundaryLangevinDiffusion.condMean_def, Matrix.mulVec_add]
        let Kx : (ι → ℝ) → ℝ := fun x ↦ gaussDensity (B.condMean ε.toNNReal w x) C y
        have hKx_cont : Continuous Kx := by
          have hrew : Kx = fun x ↦
              gaussDensity 0 C (y - (Matrix.mulVecLin Φ).toContinuousLinearMap x - b) := by
            ext x
            simp only [Kx, hcond_eq x, gaussDensity_apply, sub_zero,
              LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, sub_add_eq_sub_sub]
          rw [hrew]
          exact (contDiff_gaussDensity 0 C).continuous.comp
            ((continuous_const.sub (Matrix.mulVecLin Φ).toContinuousLinearMap.continuous).sub
              continuous_const)
        let MC : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * (Real.sqrt C.det)⁻¹
        have hKx_le (x : ι → ℝ) : Kx x ≤ MC := by
          dsimp only [Kx, MC]
          rw [gaussDensity_apply]
          have hq_nn : 0 ≤ dotProduct (y - B.condMean ε.toNNReal w x)
              (C⁻¹.mulVec (y - B.condMean ε.toNNReal w x)) := by
            have h1 := hC.inv.posSemidef.dotProduct_mulVec_nonneg (y - B.condMean ε.toNNReal w x)
            simpa only [star_trivial] using h1
          have hexp : Real.exp (-(1 / 2 : ℝ) * dotProduct (y - B.condMean ε.toNNReal w x)
              (C⁻¹.mulVec (y - B.condMean ε.toNNReal w x))) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by linarith)
          exact mul_le_of_le_one_right (by have := hC.det_pos; positivity) hexp
        have hKx_int : Integrable Kx ν :=
          (integrable_const MC).mono' hKx_cont.aestronglyMeasurable (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_pos (gaussDensity_pos hC y)]; exact hKx_le x)
        have hKx_eq : ∫ x, Kx x ∂ν = qw := by
          simp_rw [Kx, hcond_eq]
          exact integral_gaussDensity_gaussianRefMeasure_eq B.TPlus Φ b hC y
        have hf0K_int : Integrable (fun x ↦ f₀ x * Kx x) ν :=
          (hf₀_int.const_mul MC).mono' (hf₀.1.continuous.mul hKx_cont).aestronglyMeasurable
            (ae_of_all _ fun x ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hf₀.2.1 x),
                abs_of_pos (gaussDensity_pos hC y), mul_comm MC]
              exact mul_le_mul_of_nonneg_left (hKx_le x) (hf₀.2.1 x).le)
        have hflogK_int : Integrable (fun x ↦ (f₀ x * Real.log (f₀ x)) * Kx x) ν :=
          (hf₀.2.2.2.2.abs.const_mul MC).mono'
            ((hf₀.1.continuous.mul (hf₀.1.continuous.log fun x ↦ (hf₀.2.1 x).ne')).mul
              hKx_cont).aestronglyMeasurable
            (ae_of_all _ fun x ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussDensity_pos hC y), mul_comm MC]
              exact mul_le_mul_of_nonneg_left (hKx_le x) (abs_nonneg _))
        have hpt_x (x : ι → ℝ) :
            (f₀ x * Kx x) * (Real.log fy - a₁ ε - a₂ ε * dotProduct y y) -
              (f₀ x * Real.log (f₀ x)) * Kx x ≤
            (ρy / qw) * Kx x - f₀ x * Kx x := by
          have hfx_pos : 0 < f₀ x := hf₀.2.1 x
          have hKx_pos : 0 < Kx x := gaussDensity_pos hC y
          let u : ℝ := f₀ x * (qw / gy)
          have hu_pos : 0 < u := mul_pos hfx_pos (div_pos hq_pos hg_pos)
          have hlog_ineq : Real.log (fy / u) ≤ fy / u - 1 :=
            Real.log_le_sub_one_of_pos (div_pos hf_pos hu_pos)
          have hmul_u : u * Real.log (fy / u) ≤ fy - u := by
            have := mul_le_mul_of_nonneg_left hlog_ineq hu_pos.le
            rwa [mul_sub, mul_div_cancel₀ _ hu_pos.ne', mul_one] at this
          have hfac_pos : 0 < (gy / qw) * Kx x := mul_pos (div_pos hg_pos hq_pos) hKx_pos
          have hmul_fac := mul_le_mul_of_nonneg_left hmul_u hfac_pos.le
          have hlog_split : Real.log (fy / u) =
              Real.log fy - Real.log (f₀ x) - Real.log (qw / gy) := by
            rw [Real.log_div hf_pos.ne' hu_pos.ne',
              Real.log_mul hfx_pos.ne' (div_pos hq_pos hg_pos).ne']
            ring
          have hLHS_eq : ((gy / qw) * Kx x) * (u * Real.log (fy / u)) =
              f₀ x * Kx x * (Real.log fy - Real.log (f₀ x) - Real.log (qw / gy)) := by
            rw [hlog_split]
            dsimp only [u]
            field_simp [hq_pos.ne', hg_pos.ne']
          have hRHS_eq : ((gy / qw) * Kx x) * (fy - u) = (ρy / qw) * Kx x - f₀ x * Kx x := by
            dsimp only [u]
            rw [← hfg]
            field_simp [hq_pos.ne', hg_pos.ne']
          rw [hLHS_eq, hRHS_eq] at hmul_fac
          have hstep1 : f₀ x * Kx x * (Real.log fy - a₁ ε - a₂ ε * dotProduct y y) -
              (f₀ x * Real.log (f₀ x)) * Kx x ≤
              f₀ x * Kx x * (Real.log fy - Real.log (f₀ x) - Real.log (qw / gy)) := by
            have hnn : 0 ≤ f₀ x * Kx x := (mul_pos hfx_pos hKx_pos).le
            nlinarith [hlog_q]
          exact hstep1.trans hmul_fac
        have hint_x := integral_mono
          ((hf0K_int.mul_const _).sub hflogK_int)
          ((hKx_int.const_mul (ρy / qw)).sub hf0K_int) hpt_x
        dsimp only [Pi.sub_apply] at hint_x
        rw [integral_sub (hf0K_int.mul_const _) hflogK_int, integral_mul_const,
          integral_sub (hKx_int.const_mul (ρy / qw)) hf0K_int, integral_const_mul,
          hKx_eq, div_mul_cancel₀ _ hq_pos.ne'] at hint_x
        exact hint_x
      have hw_L_int : Integrable (fun w ↦
          (∫ x, f₀ x *
              gaussDensity (B.condMean ε.toNNReal w x) (covMat B ε.toNNReal w) y ∂ν) *
            (Real.log fy - a₁ ε - a₂ ε * dotProduct y y) -
          (∫ x, (f₀ x * Real.log (f₀ x)) *
              gaussDensity (B.condMean ε.toNNReal w x) (covMat B ε.toNNReal w) y ∂ν)) P :=
        (hprod_f0.integral_prod_right.mul_const _).sub hprod_flog.integral_prod_right
      have hw_R_int : Integrable (fun w ↦ ρy - ∫ x, f₀ x *
          gaussDensity (B.condMean ε.toNNReal w x) (covMat B ε.toNNReal w) y ∂ν) P :=
        (integrable_const ρy).sub hprod_f0.integral_prod_right
      have hw_int := integral_mono_ae hw_L_int hw_R_int hw_ineq
      rw [integral_sub (hprod_f0.integral_prod_right.mul_const _) hprod_flog.integral_prod_right,
        integral_mul_const, hFub_f0, hFub_flog,
        integral_sub (integrable_const ρy) hprod_f0.integral_prod_right,
        integral_const, probReal_univ, one_smul, hFub_f0, sub_self] at hw_int
      linarith
    have hLHS_int : Integrable
        (fun y ↦ B.evolvedRho f₀ ε y * Real.log (B.evolvedDensity f₀ ε y)) volume := by
      have h1 := B.integrable_evolvedDensity_mul_log hA₀ hX hf₀ hε.le
      rw [gaussianRefMeasure_eq_withDensity B.TPlus_ne_zero,
        integrable_withDensity_iff
          (contDiff_gaussianRefDensity B.TPlus).continuous.measurable.ennreal_ofReal
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h1
      refine h1.congr (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (gaussianRefDensity_nonneg B.TPlus y),
        ← B.evolvedDensity_mul_gaussianRefDensity f₀ ε y]
      ring
    have hprod_yx : Integrable (fun p : (ι → ℝ) × (ι → ℝ) ↦
        (f₀ p.2 * Real.log (f₀ p.2)) * B.transitionKernel ε p.2 p.1)
        ((volume : Measure (ι → ℝ)).prod ν) := by
      have hcont : Continuous (fun p : (ι → ℝ) × (ι → ℝ) ↦
          (f₀ p.2 * Real.log (f₀ p.2)) * B.transitionKernel ε p.2 p.1) :=
        ((hf₀.1.continuous.mul (hf₀.1.continuous.log fun x ↦ (hf₀.2.1 x).ne')).comp
          continuous_snd).mul (B.continuous_transitionKernel_prod hA₀ hX hε)
      refine (integrable_prod_iff' hcont.aestronglyMeasurable).mpr
        ⟨ae_of_all _ fun x ↦ by
          dsimp only; exact (B.integrable_transitionKernel hA₀ hX hε x).const_mul _, ?_⟩
      have heq : (fun x : ι → ℝ ↦
          ∫ y, ‖(f₀ x * Real.log (f₀ x)) * B.transitionKernel ε x y‖) =
          fun x ↦ |f₀ x * Real.log (f₀ x)| := funext fun x ↦ by
        simp_rw [norm_mul, Real.norm_eq_abs,
          abs_of_pos (B.transitionKernel_pos hA₀ hX hε x _)]
        rw [integral_const_mul, B.integral_transitionKernel hA₀ hX hε x, mul_one, ← abs_mul]
      rw [heq]; exact hf₀.2.2.2.2.abs
    have hR1_int : Integrable
        (fun y ↦ ∫ x, (f₀ x * Real.log (f₀ x)) * B.transitionKernel ε x y ∂ν) volume :=
      hprod_yx.integral_prod_left
    have hR1_eq : ∫ y, (∫ x, (f₀ x * Real.log (f₀ x)) * B.transitionKernel ε x y ∂ν) =
        relativeEntropy ν f₀ := by
      calc ∫ y, (∫ x, (f₀ x * Real.log (f₀ x)) * B.transitionKernel ε x y ∂ν)
          = ∫ p, (f₀ p.2 * Real.log (f₀ p.2)) * B.transitionKernel ε p.2 p.1
              ∂((volume : Measure (ι → ℝ)).prod ν) := (integral_prod _ hprod_yx).symm
        _ = ∫ x, (∫ y, (f₀ x * Real.log (f₀ x)) * B.transitionKernel ε x y) ∂ν :=
              integral_prod_symm _ hprod_yx
        _ = ∫ x, f₀ x * Real.log (f₀ x) ∂ν := by
              refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
              dsimp only
              rw [integral_const_mul, B.integral_transitionKernel hA₀ hX hε x, mul_one]
        _ = relativeEntropy ν f₀ := (relativeEntropy_apply ν f₀).symm
    have hdot_cont : Continuous (fun y : ι → ℝ ↦ dotProduct y y) := by
      simp only [dotProduct]; fun_prop
    have hdot_poly : HasPolynomialGrowth (fun y : ι → ℝ ↦ dotProduct y y) :=
      HasPolynomialGrowth.finsetSum Finset.univ fun i _ ↦ by
        have hi := (isAdmissibleObservable_eval i).hasPolynomialGrowth
        exact hi.mul hi
    have hG_cont : Continuous (fun y : ι → ℝ ↦ a₁ ε + a₂ ε * dotProduct y y) :=
      continuous_const.add (continuous_const.mul hdot_cont)
    have hG_poly : HasPolynomialGrowth (fun y : ι → ℝ ↦ a₁ ε + a₂ ε * dotProduct y y) :=
      (hasPolynomialGrowth_const _).add (hdot_poly.const_mul _)
    have hR2_int : Integrable
        (fun y ↦ (a₁ ε + a₂ ε * dotProduct y y) * B.evolvedRho f₀ ε y) volume :=
      (B.integrable_mul_evolvedRho_and_integral_eq hA₀ hX hf₀ hG_cont hG_poly hε).1
    have hR2_eq : ∫ y, (a₁ ε + a₂ ε * dotProduct y y) * B.evolvedRho f₀ ε y =
        a₁ ε + a₂ ε * ∫ y, dotProduct y y ∂(B.evolvedMeasure f₀ ε) := by
      rw [← B.integral_evolvedMeasure_eq_integral_mul_evolvedRho hA₀ hX hf₀ _ hε.le]
      have hprob := B.isProbabilityMeasure_evolvedMeasure hA₀ hX hf₀ hε.le
      have hdot_int := (B.integrable_evolvedMeasure_of_hasPolynomialGrowth hA₀ hX hf₀
        hdot_cont hdot_poly hε.le).1
      rw [integral_add (integrable_const (a₁ ε)) (hdot_int.const_mul (a₂ ε)),
        integral_const, probReal_univ, one_smul, integral_const_mul]
    have hy_int := integral_mono hLHS_int (hR1_int.add hR2_int) hpt_y
    dsimp only [Pi.add_apply] at hy_int
    rw [← B.relativeEntropy_evolvedDensity_eq_integral_evolvedRho f₀ ε,
      integral_add hR1_int hR2_int, hR1_eq, hR2_eq] at hy_int
    linarith
  have hlamLo_t : Tendsto lamLo (𝓝[>] (0 : ℝ)) (𝓝 (B.TPlus : ℝ)) := by
    have hc : Continuous lamLo := continuous_const.sub (continuous_const.mul continuous_id)
    simpa only [lamLo, mul_zero, sub_zero] using
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hlamHi_t : Tendsto lamHi (𝓝[>] (0 : ℝ)) (𝓝 (B.TPlus : ℝ)) := by
    have hc : Continuous lamHi := continuous_const.add (continuous_const.mul continuous_id)
    simpa only [lamHi, mul_zero, add_zero] using
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have ha₁_t : Tendsto a₁ (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have h1 : Tendsto (fun ε ↦ Real.log ((B.TPlus : ℝ) / lamLo ε)) (𝓝[>] 0) (𝓝 0) := by
      have hdiv : Tendsto (fun ε ↦ (B.TPlus : ℝ) / lamLo ε) (𝓝[>] 0) (𝓝 1) := by
        have h := (tendsto_const_nhds (x := (B.TPlus : ℝ))).div hlamLo_t hTp_pos.ne'
        rw [div_self hTp_pos.ne'] at h
        exact h
      simpa only [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv
    have h2 : Tendsto (fun ε ↦ (1 / 2 : ℝ) * (lamHi ε)⁻¹ * Kb * ε) (𝓝[>] 0) (𝓝 0) := by
      have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [mul_zero] using
        (((tendsto_const_nhds.mul (hlamHi_t.inv₀ hTp_pos.ne')).mul tendsto_const_nhds).mul hid)
    simpa only [mul_zero, add_zero] using (tendsto_const_nhds.mul h1).add h2
  have ha₂_t : Tendsto a₂ (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hid0 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hid : Tendsto (fun ε : ℝ ↦ (1 : ℝ) - ε) (𝓝[>] 0) (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hid0
    have hprod : Tendsto (fun ε ↦ (1 - ε) * (lamHi ε)⁻¹) (𝓝[>] 0) (𝓝 (B.TPlus : ℝ)⁻¹) := by
      simpa only [one_mul] using hid.mul (hlamHi_t.inv₀ hTp_pos.ne')
    simpa only [sub_self, mul_zero] using
      (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
        ((tendsto_const_nhds (x := (B.TPlus : ℝ)⁻¹)).sub hprod)
  have hdot_cont : Continuous (fun y : ι → ℝ ↦ dotProduct y y) := by
    simp only [dotProduct]; fun_prop
  have hdot_poly : HasPolynomialGrowth (fun y : ι → ℝ ↦ dotProduct y y) :=
    HasPolynomialGrowth.finsetSum Finset.univ fun i _ ↦ by
      have hi := (isAdmissibleObservable_eval i).hasPolynomialGrowth
      exact hi.mul hi
  have hmom_t : Tendsto (fun ε ↦ ∫ y, dotProduct y y ∂(B.evolvedMeasure f₀ ε)) (𝓝[>] 0)
      (𝓝 (∫ y, dotProduct y y ∂(B.evolvedMeasure f₀ 0))) :=
    ((B.continuousOn_integral_evolvedMeasure hA₀ hX hf₀ hdot_cont hdot_poly) 0
      Set.self_mem_Ici).mono Set.Ioi_subset_Ici_self
  have herr_t : Tendsto
      (fun ε ↦ a₁ ε + a₂ ε * ∫ y, dotProduct y y ∂(B.evolvedMeasure f₀ ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul, add_zero] using ha₁_t.add (ha₂_t.mul hmom_t)
  have hev_err : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      a₁ ε + a₂ ε * ∫ y, dotProduct y y ∂(B.evolvedMeasure f₀ ε) ≤ δ :=
    (herr_t.eventually (Iio_mem_nhds hδ)).mono fun _ h ↦ h.le
  have hev_lo : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < lamLo ε :=
    hlamLo_t.eventually (Ioi_mem_nhds hTp_pos)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hev_lo, hev_err] with ε hε_Ioo hLo h_err
  exact (hstep ε hε_Ioo.1 hε_Ioo.2.le hLo).trans (by linarith)

/-- Right-continuity of relative entropy at `t = 0`:
`H_{ν_{T_+}}(B.evolvedDensity f₀ ε) → H_{ν_{T_+}}(f₀)` as `ε ↓ 0`. -/
theorem BoundaryLangevinDiffusion.tendsto_relativeEntropy_evolvedDensity_zero
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀) :
    Tendsto
      (fun ε : ℝ ↦ relativeEntropy (gaussianRefMeasure ι B.TPlus) (B.evolvedDensity f₀ ε))
      (𝓝[>] 0)
      (𝓝 (relativeEntropy (gaussianRefMeasure ι B.TPlus) f₀)) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hlo := eventually_le_relativeEntropy_evolvedDensity B hA₀ hX hf₀ (half_pos hδ)
  have hhi := eventually_relativeEntropy_evolvedDensity_le B hA₀ hX hf₀ (half_pos hδ)
  filter_upwards [hlo, hhi] with ε h1 h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end RelativeEntropyContinuityAtZero

/-! ### Section 2: Full `[0, t]` Balance and Fokker–Planck Evolution Assembly -/

section FokkerPlanckEvolutionAssembly

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Exact relative-entropy dissipation balance and integrability of `B.totalDissipation` on `[0, t]`
for every `t ≥ 0`. -/
theorem BoundaryLangevinDiffusion.relativeEntropy_evolvedDensity_balance_Icc_zero
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun s ↦ B.totalDissipation (B.evolvedDensity f₀ s)) (Set.Icc 0 t) volume ∧
      relativeEntropy (gaussianRefMeasure ι B.TPlus) (B.evolvedDensity f₀ t) +
        (B.scale / 2) * ∫ s in Set.Icc 0 t, B.totalDissipation (B.evolvedDensity f₀ s) =
      relativeEntropy (gaussianRefMeasure ι B.TPlus) (B.evolvedDensity f₀ 0) +
        B.scale * ∫ s in Set.Icc 0 t,
          ((B.τExt s / (B.TPlus : ℝ)) * (∫ x, x B.iPlus ∂(B.evolvedMeasure f₀ s)) +
            (B.γTilde / 2) * ((B.TPlus : ℝ)⁻¹ - (B.TMinus : ℝ)⁻¹) *
              ((B.TMinus : ℝ) - ∫ x, (x B.iMinus) ^ 2 ∂(B.evolvedMeasure f₀ s))) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [Set.Icc_self]
  let D : ℝ → ℝ := fun s ↦ B.totalDissipation (B.evolvedDensity f₀ s)
  let flux : ℝ → ℝ := fun s ↦
    (B.τExt s / (B.TPlus : ℝ)) * (∫ x, x B.iPlus ∂(B.evolvedMeasure f₀ s)) +
      (B.γTilde / 2) * ((B.TPlus : ℝ)⁻¹ - (B.TMinus : ℝ)⁻¹) *
        ((B.TMinus : ℝ) - ∫ x, (x B.iMinus) ^ 2 ∂(B.evolvedMeasure f₀ s))
  let μt : Measure ℝ := volume.restrict (Set.Icc 0 t)
  have hD_nn (s : ℝ) (hs : 0 ≤ s) : 0 ≤ D s :=
    B.totalDissipation_nonneg fun y ↦ (B.evolvedDensity_pos hA₀ hX hf₀ hs y).le
  have hD_meas : AEStronglyMeasurable D μt :=
    B.aestronglyMeasurable_totalDissipation_Icc hA₀ hX hf₀ t
  have hflux_cont : ContinuousOn flux (Set.Ici 0) := by
    have hc_ip := B.continuousOn_integral_evolvedMeasure hA₀ hX hf₀
      (continuous_apply B.iPlus) (isAdmissibleObservable_eval B.iPlus).hasPolynomialGrowth
    have hc_im2 := B.continuousOn_integral_evolvedMeasure hA₀ hX hf₀
      ((continuous_apply B.iMinus).pow 2)
      (isAdmissibleObservable_eval B.iMinus).hasPolynomialGrowth.sq
    have hc_τ : ContinuousOn (fun s ↦ B.τExt s / (B.TPlus : ℝ)) (Set.Ici 0) :=
      (B.contDiff_τExt.continuous.div_const _).continuousOn
    exact (hc_τ.mul hc_ip).add (continuousOn_const.mul (continuousOn_const.sub hc_im2))
  have hflux_on : IntegrableOn flux (Set.Icc 0 t) volume :=
    (hflux_cont.mono Set.Icc_subset_Ici_self).integrableOn_Icc
  let ε : ℕ → ℝ := fun n ↦ t / ((n : ℝ) + 2)
  have hε_pos (n : ℕ) : 0 < ε n := div_pos ht_pos (by positivity)
  have hε_le (n : ℕ) : ε n ≤ t := by
    have hge1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact div_le_self ht_pos.le hge1
  have hε_anti : Antitone ε := fun m n hmn ↦
    div_le_div_of_nonneg_left ht_pos.le (by positivity)
      (by linarith [(Nat.cast_le (α := ℝ)).mpr hmn])
  have hε_t0 : Tendsto ε atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hε_tGT : Tendsto ε atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_t0 (.of_forall hε_pos)
  have hbal (n : ℕ) := B.relativeEntropy_evolvedDensity_balance_Icc hA₀ hX hf₀
    (hε_pos n) (hε_le n)
  have hflux_tendsto :
      Tendsto (fun n : ℕ ↦ ∫ s in Set.Icc (ε n) t, flux s) atTop
        (𝓝 (∫ s in Set.Icc 0 t, flux s)) := by
    have hrew (n : ℕ) : ∫ s in Set.Icc (ε n) t, flux s =
        ∫ s, (Set.Icc (ε n) t).indicator flux s ∂μt := by
      have hinter : Set.Icc 0 t ∩ Set.Icc (ε n) t = Set.Icc (ε n) t :=
        Set.inter_eq_right.mpr fun s hs ↦ ⟨(hε_pos n).le.trans hs.1, hs.2⟩
      dsimp only [μt]
      rw [setIntegral_indicator measurableSet_Icc, hinter]
    simp_rw [hrew]
    refine tendsto_integral_of_dominated_convergence (fun s ↦ ‖flux s‖)
      (fun n ↦ hflux_on.aestronglyMeasurable.indicator measurableSet_Icc)
      hflux_on.norm (fun n ↦ ae_of_all _ fun s ↦ ?_) ?_
    · exact norm_indicator_le_norm_self flux s
    · dsimp only [μt]
      rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hε_t0.eventually (Iio_mem_nhds hs.1)] with n hn
      exact (Set.indicator_of_mem (show s ∈ Set.Icc (ε n) t from ⟨hn.le, hs.2⟩) flux).symm
  have hH_tendsto :
      Tendsto (fun n : ℕ ↦
        relativeEntropy (gaussianRefMeasure ι B.TPlus) (B.evolvedDensity f₀ (ε n)))
        atTop (𝓝 (relativeEntropy (gaussianRefMeasure ι B.TPlus) f₀)) :=
    (B.tendsto_relativeEntropy_evolvedDensity_zero hA₀ hX hf₀).comp hε_tGT
  let L : ℝ := (B.scale / 2)⁻¹ *
    (relativeEntropy (gaussianRefMeasure ι B.TPlus) f₀ +
      B.scale * (∫ s in Set.Icc 0 t, flux s) -
      relativeEntropy (gaussianRefMeasure ι B.TPlus) (B.evolvedDensity f₀ t))
  have hscale2_pos : 0 < B.scale / 2 := half_pos B.scale_pos
  have hD_tendsto : Tendsto (fun n : ℕ ↦ ∫ s in Set.Icc (ε n) t, D s) atTop (𝓝 L) := by
    have hrew (n : ℕ) : ∫ s in Set.Icc (ε n) t, D s =
        (B.scale / 2)⁻¹ *
          (relativeEntropy (gaussianRefMeasure ι B.TPlus) (B.evolvedDensity f₀ (ε n)) +
            B.scale * (∫ s in Set.Icc (ε n) t, flux s) -
            relativeEntropy (gaussianRefMeasure ι B.TPlus) (B.evolvedDensity f₀ t)) := by
      have hEq := (hbal n).2
      rw [eq_inv_mul_iff_mul_eq₀ hscale2_pos.ne']
      change (B.scale / 2) * ∫ s in Set.Icc (ε n) t, B.totalDissipation (B.evolvedDensity f₀ s) = _
      linarith
    simp_rw [hrew]
    exact tendsto_const_nhds.mul
      ((hH_tendsto.add (tendsto_const_nhds.mul hflux_tendsto)).sub tendsto_const_nhds)
  have hD_int_nn (n : ℕ) : 0 ≤ ∫ s in Set.Icc (ε n) t, D s :=
    setIntegral_nonneg measurableSet_Icc fun s hs ↦ hD_nn s ((hε_pos n).le.trans hs.1)
  have hL_nn : 0 ≤ L := ge_of_tendsto' hD_tendsto hD_int_nn
  let D' : ℝ → ℝ := hD_meas.mk D
  have hD'_meas : Measurable D' := hD_meas.stronglyMeasurable_mk.measurable
  have hD_eq_D' : D =ᵐ[μt] D' := hD_meas.ae_eq_mk
  let g : ℕ → ℝ → ℝ≥0∞ := fun n ↦ (Set.Icc (ε n) t).indicator fun s ↦ ENNReal.ofReal (D' s)
  have hg_meas (n : ℕ) : Measurable (g n) :=
    hD'_meas.ennreal_ofReal.indicator measurableSet_Icc
  have hg_mono : Monotone g := fun m n hmn s ↦ by
    dsimp only [g]
    by_cases hm : s ∈ Set.Icc (ε m) t
    · have hn : s ∈ Set.Icc (ε n) t := ⟨(hε_anti hmn).trans hm.1, hm.2⟩
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem hn]
    · rw [Set.indicator_of_notMem hm]; exact zero_le
  have hsup_eq : (fun s ↦ ⨆ n : ℕ, g n s) =ᵐ[μt] fun s ↦ ENNReal.ofReal (D s) := by
    have hIoc : ∀ᵐ s ∂μt, s ∈ Set.Ioc 0 t := by
      dsimp only [μt]
      rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
      exact ae_restrict_mem measurableSet_Ioc
    filter_upwards [hIoc, hD_eq_D'] with s hs hEq
    rw [hEq]
    refine le_antisymm (iSup_le fun n ↦ ?_) ?_
    · by_cases hmem : s ∈ Set.Icc (ε n) t
      · simp [g, hmem]
      · simp [g, hmem]
    · obtain ⟨n, hn⟩ := (hε_t0.eventually (Iio_mem_nhds hs.1)).exists
      have hmem : s ∈ Set.Icc (ε n) t := ⟨hn.le, hs.2⟩
      calc ENNReal.ofReal (D' s) = g n s := by simp [g, hmem]
        _ ≤ ⨆ k : ℕ, g k s := le_iSup (fun k ↦ g k s) n
  have hlint_n (n : ℕ) :
      ∫⁻ s, g n s ∂μt = ENNReal.ofReal (∫ s in Set.Icc (ε n) t, D s) := by
    have hsub : Set.Icc (ε n) t ⊆ Set.Icc 0 t := fun s hs ↦ ⟨(hε_pos n).le.trans hs.1, hs.2⟩
    have hEq_n : D' =ᵐ[volume.restrict (Set.Icc (ε n) t)] D :=
      Filter.EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset hsub hD_eq_D')
    calc ∫⁻ s, g n s ∂μt
        = ∫⁻ s in Set.Icc (ε n) t, ENNReal.ofReal (D' s) ∂μt :=
          lintegral_indicator measurableSet_Icc _
      _ = ∫⁻ s in Set.Icc (ε n) t, ENNReal.ofReal (D' s) := by
          rw [Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.mpr hsub]
      _ = ∫⁻ s in Set.Icc (ε n) t, ENNReal.ofReal (D s) :=
          lintegral_congr_ae (hEq_n.mono fun s hs ↦ by dsimp only; rw [hs])
      _ = ENNReal.ofReal (∫ s in Set.Icc (ε n) t, D s) :=
          (ofReal_integral_eq_lintegral_ofReal (hbal n).1
            (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
                exact hD_nn s ((hε_pos n).le.trans hs.1))).symm
  have hlint_eq : ∫⁻ s, ENNReal.ofReal (D s) ∂μt = ENNReal.ofReal L := by
    have h1 : ∫⁻ s, ENNReal.ofReal (D s) ∂μt = ⨆ n : ℕ, ∫⁻ s, g n s ∂μt := by
      rw [← lintegral_congr_ae hsup_eq, lintegral_iSup hg_meas hg_mono]
    rw [h1]
    have hmono_int : Monotone (fun n : ℕ ↦ ∫⁻ s, g n s ∂μt) := fun m n hmn ↦
      lintegral_mono (hg_mono hmn)
    have ht_ofReal : Tendsto (fun n : ℕ ↦ ∫⁻ s, g n s ∂μt) atTop (𝓝 (ENNReal.ofReal L)) := by
      simp_rw [hlint_n]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hD_tendsto
    exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_int) ht_ofReal
  have hD_int : IntegrableOn D (Set.Icc 0 t) volume := by
    refine ⟨hD_meas, ?_⟩
    change ∫⁻ s, ‖D s‖ₑ ∂μt < ⊤
    have heq : (fun s ↦ ‖D s‖ₑ) =ᵐ[μt] fun s ↦ ENNReal.ofReal (D s) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact Real.eNorm_eq_ofReal (hD_nn s hs.1)
    rw [lintegral_congr_ae heq, hlint_eq]
    exact ENNReal.ofReal_lt_top
  refine ⟨hD_int, ?_⟩
  have hD_eq_L : ∫ s in Set.Icc 0 t, D s = L := by
    have hnn_int : 0 ≤ ∫ s in Set.Icc 0 t, D s :=
      setIntegral_nonneg measurableSet_Icc fun s hs ↦ hD_nn s hs.1
    have hofReal : ENNReal.ofReal (∫ s in Set.Icc 0 t, D s) = ENNReal.ofReal L := by
      rw [ofReal_integral_eq_lintegral_ofReal hD_int
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs; exact hD_nn s hs.1),
        hlint_eq]
    exact (ENNReal.ofReal_eq_ofReal_iff hnn_int hL_nn).mp hofReal
  rw [B.evolvedDensity_zero]
  change relativeEntropy (gaussianRefMeasure ι B.TPlus) (B.evolvedDensity f₀ t) +
      (B.scale / 2) * ∫ s in Set.Icc 0 t, D s =
    relativeEntropy (gaussianRefMeasure ι B.TPlus) f₀ +
      B.scale * ∫ s in Set.Icc 0 t, flux s
  rw [hD_eq_L]
  dsimp only [L]
  rw [mul_inv_cancel_left₀ hscale2_pos.ne']
  linarith

/-- Complete (under standard Lean axioms) existence of a smooth Fokker–Planck evolution `(μ, f)`
starting from any
admissible finite-dissipation initial density `f₀` for a hypoelliptic linear-bulk
`BoundaryLangevinDiffusion`. -/
theorem BoundaryLangevinDiffusion.exists_fokkerPlanckEvolution_of_initial
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    (hF_iPlus : Integrable (fun x ↦ (coordPartial B.iPlus f₀ x) ^ 2 / f₀ x)
      (gaussianRefMeasure ι B.TPlus))
    (hD_X : ∀ k : κ, Integrable (fun x ↦ (vecFieldAct (B.X k) f₀ x) ^ 2 / f₀ x)
      (gaussianRefMeasure ι B.TPlus))
    (hF_iMinus : Integrable (fun x ↦
      (coordPartial B.iMinus (fun y ↦ f₀ y / gaussianRefRatio ι B.TMinus B.TPlus y) x) ^ 2 /
        (f₀ x / gaussianRefRatio ι B.TMinus B.TPlus x))
      (gaussianRefMeasure ι B.TMinus)) :
    ∃ (μ : ℝ → Measure (ι → ℝ)) (f : ℝ → (ι → ℝ) → ℝ),
      f 0 = f₀ ∧ IsFokkerPlanckLangevinEvolution B μ f := by
  refine ⟨B.evolvedMeasure f₀, B.evolvedDensity f₀, B.evolvedDensity_zero f₀, ?_⟩
  rw [isFokkerPlanckLangevinEvolution_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact ⟨B.isProbabilityMeasure_evolvedMeasure hA₀ hX hf₀ ht,
      B.contDiff_evolvedDensity hA₀ hX hf₀ ht,
      B.evolvedDensity_pos hA₀ hX hf₀ ht,
      (B.integrable_evolvedDensity_and_integral_eq_one hA₀ hX hf₀ ht).2,
      B.integrable_evolvedDensity_mul_log hA₀ hX hf₀ ht,
      B.evolvedMeasure_def f₀ t⟩
  · intro G hGc hGp
    exact ⟨fun t ht ↦ B.integrable_evolvedMeasure_of_hasPolynomialGrowth hA₀ hX hf₀ hGc hGp ht,
      fun t ht ↦ B.integrableOn_integral_evolvedMeasure hA₀ hX hf₀ hGc hGp ht⟩
  · refine ⟨fun s hs ↦ ?_, fun t ht ↦ ?_⟩
    · rcases eq_or_lt_of_le hs with rfl | hs_pos
      · rw [B.evolvedDensity_zero]; exact hF_iPlus
      · exact B.integrable_coordFisher_evolvedDensity hA₀ hX hf₀ hs_pos
    · have hc_pos : 0 < B.γTilde * (B.TPlus : ℝ) :=
        mul_pos B.γTilde_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr B.TPlus_ne_zero))
      have hdiss := (B.relativeEntropy_evolvedDensity_balance_Icc_zero hA₀ hX hf₀ ht).1
      refine (hdiss.const_mul (B.γTilde * (B.TPlus : ℝ))⁻¹).mono'
        (B.aestronglyMeasurable_coordFisherInfo_Icc hA₀ hX hf₀ t) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hf_nn : ∀ y, 0 ≤ B.evolvedDensity f₀ s y :=
        fun y ↦ (B.evolvedDensity_pos hA₀ hX hf₀ hs.1 y).le
      rw [Real.norm_eq_abs, abs_of_nonneg (coordFisherInfo_nonneg _ _ hf_nn)]
      have hle := B.coordFisherInfo_iPlus_le_totalDissipation hf_nn
      calc coordFisherInfo B.iPlus (gaussianRefMeasure ι B.TPlus) (B.evolvedDensity f₀ s)
          = (B.γTilde * (B.TPlus : ℝ))⁻¹ *
              (B.γTilde * (B.TPlus : ℝ) *
                coordFisherInfo B.iPlus (gaussianRefMeasure ι B.TPlus) (B.evolvedDensity f₀ s)) :=
            (inv_mul_cancel_left₀ hc_pos.ne' _).symm
        _ ≤ (B.γTilde * (B.TPlus : ℝ))⁻¹ * B.totalDissipation (B.evolvedDensity f₀ s) :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hc_pos.le)
  · intro k s hs
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · rw [B.evolvedDensity_zero]; exact hD_X k
    · exact B.integrable_dirichlet_X_evolvedDensity hA₀ hX hf₀ hs_pos k
  · refine ⟨fun s hs ↦ ?_, fun t ht ↦ ?_⟩
    · rcases eq_or_lt_of_le hs with rfl | hs_pos
      · simp_rw [B.evolvedDensity_zero]; exact hF_iMinus
      · exact B.integrable_tiltedCoordFisher_evolvedDensity hA₀ hX hf₀ hs_pos
    · have hc_pos : 0 < B.γTilde * (B.TMinus : ℝ) :=
        mul_pos B.γTilde_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr B.TMinus_ne_zero))
      have hdiss := (B.relativeEntropy_evolvedDensity_balance_Icc_zero hA₀ hX hf₀ ht).1
      refine (hdiss.const_mul (B.γTilde * (B.TMinus : ℝ))⁻¹).mono'
        (B.aestronglyMeasurable_tiltedCoordFisherInfo_Icc hA₀ hX hf₀ t) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hf_nn : ∀ y, 0 ≤ B.evolvedDensity f₀ s y :=
        fun y ↦ (B.evolvedDensity_pos hA₀ hX hf₀ hs.1 y).le
      rw [Real.norm_eq_abs, abs_of_nonneg (tiltedCoordFisherInfo_nonneg _ _ _ hf_nn)]
      have hle := B.tiltedCoordFisherInfo_iMinus_le_totalDissipation hf_nn
      calc tiltedCoordFisherInfo B.iMinus B.TMinus B.TPlus (B.evolvedDensity f₀ s)
          = (B.γTilde * (B.TMinus : ℝ))⁻¹ *
              (B.γTilde * (B.TMinus : ℝ) *
                tiltedCoordFisherInfo B.iMinus B.TMinus B.TPlus (B.evolvedDensity f₀ s)) :=
            (inv_mul_cancel_left₀ hc_pos.ne' _).symm
        _ ≤ (B.γTilde * (B.TMinus : ℝ))⁻¹ * B.totalDissipation (B.evolvedDensity f₀ s) :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hc_pos.le)
  · intro F hF t ht
    exact ⟨B.integrableOn_integral_unscaledGeneratorAt_evolvedMeasure hA₀ hX hf₀ hF ht,
      B.integral_evolvedMeasure_sub_eq hA₀ hX hf₀ hF ht⟩
  · intro t ht
    have hbal := B.relativeEntropy_evolvedDensity_balance_Icc_zero hA₀ hX hf₀ ht
    have hc_ip := B.continuousOn_integral_evolvedMeasure hA₀ hX hf₀
      (continuous_apply B.iPlus) (isAdmissibleObservable_eval B.iPlus).hasPolynomialGrowth
    have hc_τ : ContinuousOn (fun s ↦ B.τExt s / (B.TPlus : ℝ)) (Set.Ici 0) :=
      (B.contDiff_τExt.continuous.div_const _).continuousOn
    have hi_ip : IntegrableOn
        (fun s ↦ (B.τExt s / (B.TPlus : ℝ)) * (∫ x, x B.iPlus ∂(B.evolvedMeasure f₀ s)))
        (Set.Icc 0 t) volume :=
      ((hc_τ.mul hc_ip).mono Set.Icc_subset_Ici_self).integrableOn_Icc
    have hi_im2 : IntegrableOn
        (fun s ↦ ∫ x, (x B.iMinus) ^ 2 ∂(B.evolvedMeasure f₀ s)) (Set.Icc 0 t) volume :=
      B.integrableOn_integral_evolvedMeasure hA₀ hX hf₀
        ((continuous_apply B.iMinus).pow 2)
        (isAdmissibleObservable_eval B.iMinus).hasPolynomialGrowth.sq ht
    exact ⟨hbal.1, hi_ip, hi_im2, hbal.2⟩

end FokkerPlanckEvolutionAssembly

end

end ProbabilityTheory
