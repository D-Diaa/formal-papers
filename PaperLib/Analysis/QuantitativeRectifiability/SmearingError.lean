module

public import PaperLib.Analysis.QuantitativeRectifiability.ADMaximal

/-!
# Pointwise Smearing Error Bound on Compact Pieces

This module proves `MeasureTheory.smearing_error_integral_bound`, bounding the $L^1(K)$
square-function smearing error of a single exterior point $y \in E \setminus K$ uniformly in
the finite scale set $S$ and the geometry of $K \subseteq E$.
-/

@[expose] public section

open Set Filter Metric MeasureTheory Measure
open scoped ENNReal NNReal ContDiff Topology

namespace MeasureTheory

/-- Pointwise smearing-error $L^1(K)$ bound for a single exterior point $y \in E \setminus K$:
splitting the finite scale set $S$ into small scales $R_{\mathrm{ext}} 2^k \le \mathrm{dist}(y, K)$
(handled by $L^2(\Gamma)$ + AM-GM Cauchy–Schwarz) and large scales
$R_{\mathrm{ext}} 2^k > \mathrm{dist}(y, K)$ (handled by Lipschitz regularity + geometric decay)
yields a pure constant independent of $y$, $S$, and $r$. -/
theorem smearing_error_integral_bound {m d : ℕ} (hd : 1 ≤ d)
    {C C_Γ R_ext L_ext C₂ : ℝ} (hC : 0 < C) (hC_Γ : 0 < C_Γ)
    (hR_ge : 1 ≤ R_ext) (hL_pos : 0 < L_ext) (hC₂_pos : 0 < C₂)
    {ψ : EuclideanSpace ℝ (Fin m) → ℝ} (hψ : IsSmoothCompactOddKernel ψ)
    (hψ_ext_supp : ∀ (z : EuclideanSpace ℝ (Fin (m + d))),
      R_ext ≤ ‖z‖ → liftSmoothCompactOddKernel d ψ z = 0)
    (hψ_ext_lip : ∀ (u v : EuclideanSpace ℝ (Fin (m + d))),
      |liftSmoothCompactOddKernel d ψ u - liftSmoothCompactOddKernel d ψ v| ≤
        L_ext * ‖u - v‖)
    {E : Set (EuclideanSpace ℝ (Fin m))} (hE : IsADRegularSetWith d C E)
    {Γ : Set (EuclideanSpace ℝ (Fin (m + d)))} (hΓ_adr : IsADRegularSetWith d C_Γ Γ)
    (hΓ_diam : Metric.ediam Γ = ⊤)
    (hL2_Γ : ∀ ⦃h : EuclideanSpace ℝ (Fin (m + d)) → ℝ⦄,
      MemLp h 2 (μH[d].restrict Γ) →
        (∑' k : ℤ, ∫⁻ z in Γ,
          ENNReal.ofReal
            ((∫ w in Γ, dyadicScaledKernel d (liftSmoothCompactOddKernel d ψ) k (z - w) * h w
              ∂μH[d]) ^ 2) ∂μH[d]) ≤
          ENNReal.ofReal C₂ * ∫⁻ w in Γ, ENNReal.ofReal (h w ^ 2) ∂μH[d])
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK_cpt : IsCompact K) (hK_sub : K ⊆ E)
    (hK_emb : euclidEmbedLeft (d := d) '' K ⊆ Γ)
    {S : Finset ℤ} (hS_ne : S.Nonempty)
    {y py : EuclideanSpace ℝ (Fin m)} (hpyK : py ∈ K)
    (hpy_near : dist y py < (5 / 4 : ℝ) * Metric.infDist y K) :
    let r_min : ℝ := S.inf' hS_ne (fun k ↦ (2 : ℝ) ^ k)
    let ρy : ℝ := max (r_min / 100) (dist y py / 4)
    let By : Set (EuclideanSpace ℝ (Fin (m + d))) :=
      Γ ∩ Metric.ball (euclidEmbedLeft (d := d) py) ρy
    let Hy : EuclideanSpace ℝ (Fin (m + d)) → ℝ :=
      By.indicator (fun _ ↦ ((μH[d] By).toReal)⁻¹)
    let Δ : ℤ → EuclideanSpace ℝ (Fin m) → ℝ := fun k x ↦
      dyadicScaledKernel d ψ k (x - y) -
        ∫ z in Γ, dyadicScaledKernel d (liftSmoothCompactOddKernel d ψ) k
          (euclidEmbedLeft (d := d) x - z) * Hy z ∂μH[d]
    ∫⁻ x in K, ENNReal.ofReal (Real.sqrt (∑ k ∈ S, Δ k x ^ 2)) ∂μH[d] ≤
      ENNReal.ofReal (C_Γ * Real.sqrt ((5 : ℝ) ^ d * C₂) +
        16 * L_ext * ((12 : ℝ) ^ m * C) * (3 * R_ext + 2) ^ d * R_ext) := by
  intro r_min ρy By Hy Δ
  let ψ_ext := liftSmoothCompactOddKernel d ψ
  have hψ_ext : IsSmoothCompactOddKernel ψ_ext := isSmoothCompactOddKernel_lift d hψ
  have hψk_cont : ∀ k : ℤ, Continuous (dyadicScaledKernel d ψ_ext k) := fun k ↦
    continuous_const.mul (hψ_ext.contDiff.continuous.comp (continuous_const_smul ((2 : ℝ) ^ (-k))))
  have hR_pos : 0 < R_ext := by linarith
  have hrmin_pos : 0 < r_min := by
    have ⟨k, _, hkeq⟩ := Finset.exists_mem_eq_inf' hS_ne (fun k : ℤ ↦ (2 : ℝ) ^ k)
    dsimp only [r_min]; rw [hkeq]; positivity
  have hrmin_le : ∀ k ∈ S, r_min ≤ (2 : ℝ) ^ k := fun k hk ↦ Finset.inf'_le _ hk
  have hρ_pos : 0 < ρy := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hpyΓ : euclidEmbedLeft (d := d) py ∈ Γ := hK_emb ⟨py, hpyK, rfl⟩
  have hBy_meas : MeasurableSet By :=
    hΓ_adr.isClosed.measurableSet.inter Metric.isOpen_ball.measurableSet
  have hBy_lo : ENNReal.ofReal (C_Γ⁻¹ * ρy ^ d) ≤ μH[d] By :=
    hΓ_adr.lower_bound hpyΓ hρ_pos (hΓ_diam ▸ le_top)
  have hBy_hi : μH[d] By ≤ ENNReal.ofReal (C_Γ * ρy ^ d) :=
    hΓ_adr.upper_bound hpyΓ hρ_pos (hΓ_diam ▸ le_top)
  have hBy_ne0 : μH[d] By ≠ 0 :=
    (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) hBy_lo).ne'
  have hBy_ne_top : μH[d] By ≠ ⊤ := (hBy_hi.trans_lt ENNReal.ofReal_lt_top).ne
  have hvol_pos : 0 < (μH[d] By).toReal := ENNReal.toReal_pos hBy_ne0 hBy_ne_top
  have hvol_lo : C_Γ⁻¹ * ρy ^ d ≤ (μH[d] By).toReal := by
    rw [← ENNReal.ofReal_le_ofReal_iff hvol_pos.le, ENNReal.ofReal_toReal hBy_ne_top]
    exact hBy_lo
  have hHy_nn : ∀ z, 0 ≤ Hy z := fun z ↦
    Set.indicator_nonneg (fun _ _ ↦ by positivity) z
  have hHy_meas : Measurable Hy := measurable_const.indicator hBy_meas
  have hHy_int : ∫ z in Γ, Hy z ∂μH[d] = 1 := by
    dsimp only [Hy]
    rw [integral_indicator hBy_meas, Measure.restrict_restrict hBy_meas,
      Set.inter_eq_left.mpr Set.inter_subset_left, setIntegral_const, smul_eq_mul,
      Measure.real_def, mul_inv_cancel₀ hvol_pos.ne']
  have hHy_integrable : Integrable Hy (μH[d].restrict Γ) := by
    dsimp only [Hy]
    rw [integrable_indicator_iff hBy_meas]
    exact integrableOn_const (by
      rw [Measure.restrict_apply hBy_meas, Set.inter_eq_left.mpr Set.inter_subset_left]
      exact hBy_ne_top)
  have hHy_sq : ∫⁻ z in Γ, ENNReal.ofReal (Hy z ^ 2) ∂μH[d] ≤
      ENNReal.ofReal (C_Γ * (ρy ^ d)⁻¹) := by
    have heq : (fun z ↦ ENNReal.ofReal (Hy z ^ 2)) =
        By.indicator (fun _ ↦ ENNReal.ofReal ((((μH[d] By).toReal)⁻¹) ^ 2)) := by
      ext z; dsimp only [Hy]
      by_cases hz : z ∈ By
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, sq, mul_zero,
          ENNReal.ofReal_zero]
    rw [heq, lintegral_indicator hBy_meas, Measure.restrict_restrict hBy_meas,
      Set.inter_eq_left.mpr Set.inter_subset_left, setLIntegral_const]
    have hmul_eq : ENNReal.ofReal (((μH[d] By).toReal)⁻¹ ^ 2) * μH[d] By =
        ENNReal.ofReal ((((μH[d] By).toReal)⁻¹) ^ 2 * (μH[d] By).toReal) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hBy_ne_top]
      rw [ENNReal.toReal_ofReal hvol_pos.le, ← ENNReal.ofReal_mul (by positivity)]
    rw [hmul_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have hinv : ((μH[d] By).toReal)⁻¹ ≤ C_Γ * (ρy ^ d)⁻¹ := by
      rw [← inv_inv C_Γ, ← mul_inv]
      exact inv_anti₀ (by positivity) hvol_lo
    calc (((μH[d] By).toReal)⁻¹) ^ 2 * (μH[d] By).toReal
        = ((μH[d] By).toReal)⁻¹ := by field_simp [hvol_pos.ne']
      _ ≤ C_Γ * (ρy ^ d)⁻¹ := hinv
  have hHy_memLp : MemLp Hy 2 (μH[d].restrict Γ) :=
    memLp_two_of_lintegral_ofReal_sq_lt_top hHy_meas.aestronglyMeasurable
      (hHy_sq.trans_lt ENNReal.ofReal_lt_top)
  have hψk_supp : ∀ (k : ℤ) (z : EuclideanSpace ℝ (Fin (m + d))),
      R_ext * (2 : ℝ) ^ k ≤ ‖z‖ → dyadicScaledKernel d ψ_ext k z = 0 := fun k z hz ↦ by
    rw [dyadicScaledKernel_apply]
    have h1 : R_ext ≤ ‖(2 : ℝ) ^ (-k) • z‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc R_ext = (2 : ℝ) ^ (-k) * (R_ext * (2 : ℝ) ^ k) := by
            rw [zpow_neg]; field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity]
        _ ≤ (2 : ℝ) ^ (-k) * ‖z‖ := mul_le_mul_of_nonneg_left hz (by positivity)
    dsimp only [ψ_ext]
    rw [hψ_ext_supp _ h1, mul_zero]
  have hψk_lip : ∀ (k : ℤ) (z₁ z₂ : EuclideanSpace ℝ (Fin (m + d))),
      |dyadicScaledKernel d ψ_ext k z₁ - dyadicScaledKernel d ψ_ext k z₂| ≤
        L_ext * ((2 : ℝ) ^ (-k)) ^ (d + 1) * ‖z₁ - z₂‖ := fun k z₁ z₂ ↦ by
    rw [dyadicScaledKernel_apply, dyadicScaledKernel_apply, ← mul_sub, abs_mul,
      abs_of_nonneg (by positivity)]
    calc ((2 : ℝ) ^ (-k)) ^ d *
          |ψ_ext ((2 : ℝ) ^ (-k) • z₁) - ψ_ext ((2 : ℝ) ^ (-k) • z₂)|
        ≤ ((2 : ℝ) ^ (-k)) ^ d * (L_ext * ‖(2 : ℝ) ^ (-k) • z₁ - (2 : ℝ) ^ (-k) • z₂‖) :=
          mul_le_mul_of_nonneg_left (hψ_ext_lip _ _) (by positivity)
      _ = L_ext * ((2 : ℝ) ^ (-k)) ^ (d + 1) * ‖z₁ - z₂‖ := by
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), pow_succ]; ring
  have hloc_Γ : IsLocallyFiniteMeasure (μH[d].restrict Γ) := hΓ_adr.isLocallyFiniteMeasure_restrict
  have : SigmaFinite (μH[d].restrict Γ) := inferInstance
  let Qy : ℤ → EuclideanSpace ℝ (Fin (m + d)) → ℝ := fun k z ↦
    ∫ w in Γ, dyadicScaledKernel d ψ_ext k (z - w) * Hy w ∂μH[d]
  have hQy_meas : ∀ k : ℤ, Measurable (Qy k) := fun k ↦ by
    have hprod : Measurable (fun p : EuclideanSpace ℝ (Fin (m + d)) ×
        EuclideanSpace ℝ (Fin (m + d)) ↦ dyadicScaledKernel d ψ_ext k (p.1 - p.2) * Hy p.2) :=
      (((hψk_cont k).comp (continuous_fst.sub continuous_snd)).measurable).mul
        (hHy_meas.comp measurable_snd)
    exact hprod.stronglyMeasurable.integral_prod_right'.measurable
  let S_lo : Finset ℤ := S.filter (fun k ↦ R_ext * (2 : ℝ) ^ k ≤ Metric.infDist y K)
  let S_hi : Finset ℤ := S.filter (fun k ↦ Metric.infDist y K < R_ext * (2 : ℝ) ^ k)
  have hsplit : ∀ x, Real.sqrt (∑ k ∈ S, Δ k x ^ 2) ≤
      Real.sqrt (∑ k ∈ S_lo, Δ k x ^ 2) + Real.sqrt (∑ k ∈ S_hi, Δ k x ^ 2) := fun x ↦ by
    have hsum : ∑ k ∈ S, Δ k x ^ 2 = ∑ k ∈ S_lo, Δ k x ^ 2 + ∑ k ∈ S_hi, Δ k x ^ 2 := by
      have hdisj : Disjoint S_lo S_hi :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_ge h1 h2
      have hunion : S_lo ∪ S_hi = S := by
        ext k; simp only [S_lo, S_hi, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h ↦ h.elim And.left And.left, fun hk ↦
          (le_or_gt (R_ext * (2 : ℝ) ^ k) (Metric.infDist y K)).elim
            (fun h ↦ Or.inl ⟨hk, h⟩) (fun h ↦ Or.inr ⟨hk, h⟩)⟩
      rw [← Finset.sum_union hdisj, hunion]
    rw [hsum]
    have ha : 0 ≤ ∑ k ∈ S_lo, Δ k x ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hb : 0 ≤ ∑ k ∈ S_hi, Δ k x ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg (∑ k ∈ S_lo, Δ k x ^ 2),
      Real.sqrt_nonneg (∑ k ∈ S_hi, Δ k x ^ 2)]
  -- Part 1: low scales via `hL2_Γ` + AM-GM Cauchy–Schwarz on `B5`.
  have hlo_bound : ∫⁻ x in K, ENNReal.ofReal (Real.sqrt (∑ k ∈ S_lo, Δ k x ^ 2)) ∂μH[d] ≤
      ENNReal.ofReal (C_Γ * Real.sqrt ((5 : ℝ) ^ d * C₂)) := by
    by_cases hSlo : S_lo.Nonempty
    · obtain ⟨k₀, hk₀⟩ := hSlo
      have hk₀S : k₀ ∈ S := (Finset.mem_filter.mp hk₀).1
      have hk₀_le : R_ext * (2 : ℝ) ^ k₀ ≤ Metric.infDist y K := (Finset.mem_filter.mp hk₀).2
      have hinf_ge : r_min ≤ Metric.infDist y K := by
        have h1 : r_min ≤ (2 : ℝ) ^ k₀ := hrmin_le k₀ hk₀S
        have h2 : (2 : ℝ) ^ k₀ ≤ R_ext * (2 : ℝ) ^ k₀ :=
          le_mul_of_one_le_left (by positivity) hR_ge
        linarith
      have hdist_ge : Metric.infDist y K ≤ dist y py := Metric.infDist_le_dist_of_mem hpyK
      have hρ_eq : ρy = dist y py / 4 := max_eq_right (by linarith)
      let B5 : Set (EuclideanSpace ℝ (Fin (m + d))) :=
        Γ ∩ Metric.ball (euclidEmbedLeft (d := d) py) (5 * ρy)
      have hB5_meas : MeasurableSet B5 :=
        hΓ_adr.isClosed.measurableSet.inter Metric.isOpen_ball.measurableSet
      have hB5_hi : μH[d] B5 ≤ ENNReal.ofReal (C_Γ * (5 * ρy) ^ d) :=
        hΓ_adr.upper_bound hpyΓ (by positivity) (hΓ_diam ▸ le_top)
      have hΔ_eq : ∀ k ∈ S_lo, ∀ x ∈ K, Δ k x = -Qy k (euclidEmbedLeft (d := d) x) :=
        fun k hk x hxK ↦ by
          have hk_le : R_ext * (2 : ℝ) ^ k ≤ Metric.infDist y K := (Finset.mem_filter.mp hk).2
          have hnorm_ge : R_ext * (2 : ℝ) ^ k ≤
              ‖euclidEmbedLeft (d := d) x - euclidEmbedLeft (d := d) y‖ := by
            rw [← dist_eq_norm, isometry_euclidEmbedLeft.dist_eq, dist_comm]
            exact hk_le.trans (Metric.infDist_le_dist_of_mem hxK)
          have hψ0 : dyadicScaledKernel d ψ k (x - y) = 0 := by
            rw [← dyadicScaledKernel_lift_embedLeft d ψ k x y]
            exact hψk_supp k _ hnorm_ge
          dsimp only [Δ, Qy, ψ_ext]
          rw [hψ0, zero_sub]
      have hQy_supp : ∀ k ∈ S_lo, ∀ z ∈ Γ, z ∉ B5 → Qy k z = 0 := fun k hk z hzΓ hzB5 ↦ by
        have hge : 5 * ρy ≤ dist z (euclidEmbedLeft (d := d) py) := by
          by_contra hlt
          exact hzB5 ⟨hzΓ, Metric.mem_ball.mpr (lt_of_not_ge hlt)⟩
        refine setIntegral_eq_zero_of_forall_eq_zero fun w _ ↦ ?_
        by_cases hw : w ∈ By
        · have hw_dist : dist w (euclidEmbedLeft (d := d) py) < ρy := Metric.mem_ball.mp hw.2
          have hk_le : R_ext * (2 : ℝ) ^ k ≤ Metric.infDist y K := (Finset.mem_filter.mp hk).2
          have hzw : R_ext * (2 : ℝ) ^ k ≤ ‖z - w‖ := by
            rw [← dist_eq_norm]
            have htri := dist_triangle z w (euclidEmbedLeft (d := d) py)
            linarith
          rw [hψk_supp k _ hzw, zero_mul]
        · dsimp only [Hy]; rw [Set.indicator_of_notMem hw, mul_zero]
      have hpush : ∫⁻ x in K, ENNReal.ofReal (Real.sqrt (∑ k ∈ S_lo, Δ k x ^ 2)) ∂μH[d] ≤
          ∫⁻ z in B5, ENNReal.ofReal (Real.sqrt (∑ k ∈ S_lo, Qy k z ^ 2)) ∂μH[d] := by
        let g : EuclideanSpace ℝ (Fin (m + d)) → ℝ≥0∞ := fun z ↦
          B5.indicator (fun z ↦ ENNReal.ofReal (Real.sqrt (∑ k ∈ S_lo, Qy k z ^ 2))) z
        have hstep1 : ∫⁻ x in K, ENNReal.ofReal (Real.sqrt (∑ k ∈ S_lo, Δ k x ^ 2)) ∂μH[d] ≤
            ∫⁻ x in K, g (euclidEmbedLeft (d := d) x) ∂μH[d] := by
          refine setLIntegral_mono' hK_cpt.isClosed.measurableSet fun x hxK ↦ ?_
          have hsum_eq : ∑ k ∈ S_lo, Δ k x ^ 2 =
              ∑ k ∈ S_lo, Qy k (euclidEmbedLeft (d := d) x) ^ 2 :=
            Finset.sum_congr rfl fun k hk ↦ by rw [hΔ_eq k hk x hxK, neg_sq]
          rw [hsum_eq]
          by_cases hx5 : euclidEmbedLeft (d := d) x ∈ B5
          · dsimp only [g]; rw [Set.indicator_of_mem hx5]
          · have h0 : ∑ k ∈ S_lo, Qy k (euclidEmbedLeft (d := d) x) ^ 2 = 0 :=
              Finset.sum_eq_zero fun k hk ↦ by
                rw [hQy_supp k hk _ (hK_emb ⟨x, hxK, rfl⟩) hx5, sq, mul_zero]
            rw [h0, Real.sqrt_zero, ENNReal.ofReal_zero]; exact bot_le
        have hstep2 : ∫⁻ x in K, g (euclidEmbedLeft (d := d) x) ∂μH[d] =
            ∫⁻ z in euclidEmbedLeft (d := d) '' K, g z ∂μH[d] := by
          have hemb : MeasurableEmbedding (euclidEmbedLeft (m := m) (d := d)) :=
            isometry_euclidEmbedLeft.isClosedEmbedding.measurableEmbedding
          rw [← map_euclidEmbedLeft_hausdorff]
          exact (hemb.lintegral_map _).symm
        calc ∫⁻ x in K, ENNReal.ofReal (Real.sqrt (∑ k ∈ S_lo, Δ k x ^ 2)) ∂μH[d]
            ≤ ∫⁻ z in euclidEmbedLeft (d := d) '' K, g z ∂μH[d] := hstep1.trans_eq hstep2
          _ ≤ ∫⁻ z, g z ∂μH[d] := setLIntegral_le_lintegral _ _
          _ = ∫⁻ z in B5, ENNReal.ofReal (Real.sqrt (∑ k ∈ S_lo, Qy k z ^ 2)) ∂μH[d] :=
              lintegral_indicator hB5_meas _
      -- AM-GM Cauchy–Schwarz on `B5` with parameter `α = √(C₂ / 5^d) * ρy^(-d)`.
      let α : ℝ := Real.sqrt (C₂ / (5 : ℝ) ^ d) * (ρy ^ d)⁻¹
      have hα_pos : 0 < α := by dsimp [α]; positivity
      have hamgm : ∀ z, ENNReal.ofReal (Real.sqrt (∑ k ∈ S_lo, Qy k z ^ 2)) ≤
          ENNReal.ofReal (α / 2) +
            ENNReal.ofReal ((2 * α)⁻¹) * ENNReal.ofReal (∑ k ∈ S_lo, Qy k z ^ 2) := fun z ↦ by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
        refine ENNReal.ofReal_le_ofReal ?_
        set s := Real.sqrt (∑ k ∈ S_lo, Qy k z ^ 2)
        have hs_sq : s ^ 2 = ∑ k ∈ S_lo, Qy k z ^ 2 :=
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        rw [← hs_sq]
        have hsq : 0 ≤ (α - s) ^ 2 := sq_nonneg _
        have h2α : 0 < 2 * α := by positivity
        rw [← mul_le_mul_iff_right₀ h2α]
        have h1 : (α / 2 + (2 * α)⁻¹ * s ^ 2) * (2 * α) = α ^ 2 + s ^ 2 := by
          field_simp [hα_pos.ne']
        nlinarith [h1]
      have hSlo_L2 : ∫⁻ z in B5, ENNReal.ofReal (∑ k ∈ S_lo, Qy k z ^ 2) ∂μH[d] ≤
          ENNReal.ofReal (C₂ * C_Γ * (ρy ^ d)⁻¹) := by
        calc ∫⁻ z in B5, ENNReal.ofReal (∑ k ∈ S_lo, Qy k z ^ 2) ∂μH[d]
            ≤ ∫⁻ z in Γ, ENNReal.ofReal (∑ k ∈ S_lo, Qy k z ^ 2) ∂μH[d] :=
              lintegral_mono_set Set.inter_subset_left
          _ = ∑ k ∈ S_lo, ∫⁻ z in Γ, ENNReal.ofReal (Qy k z ^ 2) ∂μH[d] := by
              have hpt : (fun z ↦ ENNReal.ofReal (∑ k ∈ S_lo, Qy k z ^ 2)) =
                  fun z ↦ ∑ k ∈ S_lo, ENNReal.ofReal (Qy k z ^ 2) := by
                ext z; exact ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)
              rw [hpt]
              exact lintegral_finsetSum S_lo fun k _ ↦
                ENNReal.measurable_ofReal.comp ((hQy_meas k).pow_const 2)
          _ ≤ ∑' k : ℤ, ∫⁻ z in Γ, ENNReal.ofReal (Qy k z ^ 2) ∂μH[d] := sum_le_tsum S_lo
          _ ≤ ENNReal.ofReal C₂ * ∫⁻ w in Γ, ENNReal.ofReal (Hy w ^ 2) ∂μH[d] :=
              hL2_Γ hHy_memLp
          _ ≤ ENNReal.ofReal C₂ * ENNReal.ofReal (C_Γ * (ρy ^ d)⁻¹) :=
              mul_le_mul_right hHy_sq _
          _ = ENNReal.ofReal (C₂ * C_Γ * (ρy ^ d)⁻¹) := by
              rw [← ENNReal.ofReal_mul hC₂_pos.le]; congr 1; ring
      calc ∫⁻ x in K, ENNReal.ofReal (Real.sqrt (∑ k ∈ S_lo, Δ k x ^ 2)) ∂μH[d]
          ≤ ∫⁻ z in B5, ENNReal.ofReal (Real.sqrt (∑ k ∈ S_lo, Qy k z ^ 2)) ∂μH[d] := hpush
        _ ≤ ∫⁻ z in B5, (ENNReal.ofReal (α / 2) +
              ENNReal.ofReal ((2 * α)⁻¹) * ENNReal.ofReal (∑ k ∈ S_lo, Qy k z ^ 2)) ∂μH[d] :=
            lintegral_mono hamgm
        _ = ENNReal.ofReal (α / 2) * μH[d] B5 +
              ENNReal.ofReal ((2 * α)⁻¹) *
                ∫⁻ z in B5, ENNReal.ofReal (∑ k ∈ S_lo, Qy k z ^ 2) ∂μH[d] := by
            rw [lintegral_add_left measurable_const, setLIntegral_const,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ENNReal.ofReal (α / 2) * ENNReal.ofReal (C_Γ * (5 * ρy) ^ d) +
              ENNReal.ofReal ((2 * α)⁻¹) * ENNReal.ofReal (C₂ * C_Γ * (ρy ^ d)⁻¹) :=
            add_le_add (mul_le_mul_right hB5_hi _) (mul_le_mul_right hSlo_L2 _)
        _ = ENNReal.ofReal (C_Γ * Real.sqrt ((5 : ℝ) ^ d * C₂)) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            have h5d : (0 : ℝ) < (5 : ℝ) ^ d := by positivity
            have hρd : (0 : ℝ) < ρy ^ d := by positivity
            have hsqrt_div : Real.sqrt (C₂ / (5 : ℝ) ^ d) =
                Real.sqrt ((5 : ℝ) ^ d * C₂) / (5 : ℝ) ^ d := by
              rw [Real.sqrt_div hC₂_pos.le, Real.sqrt_mul h5d.le]
              have hne : Real.sqrt ((5 : ℝ) ^ d) ≠ 0 := (Real.sqrt_pos.mpr h5d).ne'
              field_simp [hne, h5d.ne']
              exact (Real.sq_sqrt h5d.le).symm
            have hsq_pos : 0 < Real.sqrt ((5 : ℝ) ^ d * C₂) := Real.sqrt_pos.mpr (by positivity)
            dsimp only [α]
            rw [hsqrt_div, mul_pow]
            have hsq_eq : Real.sqrt ((5 : ℝ) ^ d * C₂) ^ 2 = (5 : ℝ) ^ d * C₂ :=
              Real.sq_sqrt (by positivity)
            field_simp [h5d.ne', hρd.ne', hsq_pos.ne']
            nlinarith [hsq_eq]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSlo]
      simp only [Finset.sum_empty, Real.sqrt_zero, ENNReal.ofReal_zero, lintegral_zero]
      exact bot_le
  -- Part 2: high scales via Lipschitz cancellation + geometric decay.
  have hhi_bound : ∫⁻ x in K, ENNReal.ofReal (Real.sqrt (∑ k ∈ S_hi, Δ k x ^ 2)) ∂μH[d] ≤
      ENNReal.ofReal (16 * L_ext * ((12 : ℝ) ^ m * C) * (3 * R_ext + 2) ^ d * R_ext) := by
    have hΔ_hi : ∀ k ∈ S_hi, ∀ x ∈ K,
        |Δ k x| ≤ L_ext * ((2 : ℝ) ^ (-k)) ^ (d + 1) *
          (2 * (Metric.infDist y K + r_min)) := fun k _ x _ ↦ by
      have hdiff_int : Δ k x = ∫ z in Γ,
          (dyadicScaledKernel d ψ_ext k (euclidEmbedLeft (d := d) x - euclidEmbedLeft (d := d) y) -
            dyadicScaledKernel d ψ_ext k (euclidEmbedLeft (d := d) x - z)) * Hy z ∂μH[d] := by
        dsimp only [Δ, ψ_ext]
        rw [← dyadicScaledKernel_lift_embedLeft d ψ k x y]
        have h1 : dyadicScaledKernel d (liftSmoothCompactOddKernel d ψ) k
              (euclidEmbedLeft (d := d) x - euclidEmbedLeft (d := d) y) =
            ∫ z in Γ, dyadicScaledKernel d (liftSmoothCompactOddKernel d ψ) k
              (euclidEmbedLeft (d := d) x - euclidEmbedLeft (d := d) y) * Hy z ∂μH[d] := by
          rw [integral_const_mul, hHy_int, mul_one]
        conv_lhs => rw [h1]
        have hi1 : Integrable (fun z ↦ dyadicScaledKernel d (liftSmoothCompactOddKernel d ψ) k
              (euclidEmbedLeft (d := d) x - euclidEmbedLeft (d := d) y) * Hy z)
            (μH[d].restrict Γ) := hHy_integrable.const_mul _
        have hi2 : Integrable (fun z ↦ dyadicScaledKernel d (liftSmoothCompactOddKernel d ψ) k
              (euclidEmbedLeft (d := d) x - z) * Hy z) (μH[d].restrict Γ) := by
          obtain ⟨_, M_ext, _, _, hM_ge, _, _, hψ_sup, _⟩ := hψ_ext.exists_support_sup_lip_bounds
          have hbdd : ∀ z, ‖dyadicScaledKernel d ψ_ext k (euclidEmbedLeft (d := d) x - z) * Hy z‖ ≤
              (M_ext * ((2 : ℝ) ^ (-k)) ^ d) * ‖Hy z‖ := fun z ↦ by
            rw [norm_mul, Real.norm_eq_abs, dyadicScaledKernel_apply, abs_mul,
              abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_right
              (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hψ_sup _) (by positivity))
              (norm_nonneg _)
          have hmeas : AEStronglyMeasurable (fun z ↦ dyadicScaledKernel d ψ_ext k
                (euclidEmbedLeft (d := d) x - z) * Hy z) (μH[d].restrict Γ) :=
            (((hψk_cont k).comp (continuous_const.sub continuous_id)).measurable.mul
              hHy_meas).aestronglyMeasurable
          exact (hHy_integrable.norm.const_mul _).mono' hmeas (ae_of_all _ hbdd)
        rw [← integral_sub hi1 hi2]
        exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)
      rw [hdiff_int]
      have hdist_bound : ∀ z ∈ By,
          ‖(euclidEmbedLeft (d := d) x - euclidEmbedLeft (d := d) y) -
            (euclidEmbedLeft (d := d) x - z)‖ ≤ 2 * (Metric.infDist y K + r_min) := fun z hz ↦ by
        have hsub : (euclidEmbedLeft (d := d) x - euclidEmbedLeft (d := d) y) -
            (euclidEmbedLeft (d := d) x - z) = z - euclidEmbedLeft (d := d) y := by abel
        rw [hsub, ← dist_eq_norm]
        have hz_py : dist z (euclidEmbedLeft (d := d) py) < ρy := Metric.mem_ball.mp hz.2
        have hpy_y : dist (euclidEmbedLeft (d := d) py) (euclidEmbedLeft (d := d) y) =
            dist y py := by rw [isometry_euclidEmbedLeft.dist_eq, dist_comm]
        have hρ_le : ρy ≤ r_min / 100 + dist y py / 4 :=
          max_le (by linarith [dist_nonneg (x := y) (y := py)]) (by linarith)
        have htri := dist_triangle z (euclidEmbedLeft (d := d) py) (euclidEmbedLeft (d := d) y)
        linarith
      calc |∫ z in Γ, (dyadicScaledKernel d ψ_ext k
                (euclidEmbedLeft (d := d) x - euclidEmbedLeft (d := d) y) -
              dyadicScaledKernel d ψ_ext k (euclidEmbedLeft (d := d) x - z)) * Hy z ∂μH[d]|
          ≤ ∫ z in Γ, |(dyadicScaledKernel d ψ_ext k
                (euclidEmbedLeft (d := d) x - euclidEmbedLeft (d := d) y) -
              dyadicScaledKernel d ψ_ext k (euclidEmbedLeft (d := d) x - z)) * Hy z| ∂μH[d] :=
            abs_integral_le_integral_abs
        _ ≤ ∫ z in Γ, (L_ext * ((2 : ℝ) ^ (-k)) ^ (d + 1) *
              (2 * (Metric.infDist y K + r_min))) * Hy z ∂μH[d] := by
            have hi_lhs : Integrable (fun z ↦ |(dyadicScaledKernel d ψ_ext k
                  (euclidEmbedLeft (d := d) x - euclidEmbedLeft (d := d) y) -
                dyadicScaledKernel d ψ_ext k (euclidEmbedLeft (d := d) x - z)) * Hy z|)
                (μH[d].restrict Γ) := by
              have hmeas : AEStronglyMeasurable (fun z ↦ |(dyadicScaledKernel d ψ_ext k
                    (euclidEmbedLeft (d := d) x - euclidEmbedLeft (d := d) y) -
                  dyadicScaledKernel d ψ_ext k (euclidEmbedLeft (d := d) x - z)) * Hy z|)
                  (μH[d].restrict Γ) :=
                (continuous_abs.measurable.comp ((continuous_const.sub ((hψk_cont k).comp
                  (continuous_const.sub continuous_id))).measurable.mul hHy_meas)
                ).aestronglyMeasurable
              refine (hHy_integrable.const_mul
                (L_ext * ((2 : ℝ) ^ (-k)) ^ (d + 1) * (2 * (Metric.infDist y K + r_min)))).mono'
                hmeas (ae_of_all _ fun z ↦ ?_)
              rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg (hHy_nn z)]
              by_cases hz : z ∈ By
              · exact mul_le_mul_of_nonneg_right
                  ((hψk_lip k _ _).trans (mul_le_mul_of_nonneg_left (hdist_bound z hz)
                    (by positivity))) (hHy_nn z)
              · have h0 : Hy z = 0 := by dsimp only [Hy]; rw [Set.indicator_of_notMem hz]
                rw [h0, mul_zero, mul_zero]
            refine integral_mono hi_lhs (hHy_integrable.const_mul _) fun z ↦ ?_
            rw [abs_mul, abs_of_nonneg (hHy_nn z)]
            by_cases hz : z ∈ By
            · exact mul_le_mul_of_nonneg_right
                ((hψk_lip k _ _).trans (mul_le_mul_of_nonneg_left (hdist_bound z hz)
                  (by positivity))) (hHy_nn z)
            · have h0 : Hy z = 0 := by dsimp only [Hy]; rw [Set.indicator_of_notMem hz]
              rw [h0, mul_zero, mul_zero]
        _ = L_ext * ((2 : ℝ) ^ (-k)) ^ (d + 1) * (2 * (Metric.infDist y K + r_min)) := by
            rw [integral_const_mul, hHy_int, mul_one]
    have hΔ_hi_supp : ∀ k ∈ S_hi, ∀ x ∈ K,
        (3 * R_ext + 2) * (2 : ℝ) ^ k ≤ dist x py → Δ k x = 0 := fun k hk x _ hfar ↦ by
      have hkS : k ∈ S := (Finset.mem_filter.mp hk).1
      have hinf_lt : Metric.infDist y K < R_ext * (2 : ℝ) ^ k := (Finset.mem_filter.mp hk).2
      have hrmin_k : r_min ≤ (2 : ℝ) ^ k := hrmin_le k hkS
      have hρ_le : ρy ≤ r_min / 100 + dist y py / 4 :=
        max_le (by linarith [dist_nonneg (x := y) (y := py)]) (by linarith)
      have hxy : R_ext * (2 : ℝ) ^ k ≤
          ‖euclidEmbedLeft (d := d) x - euclidEmbedLeft (d := d) y‖ := by
        rw [← dist_eq_norm, isometry_euclidEmbedLeft.dist_eq]
        have htri := dist_triangle x y py
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ k by positivity]
      have hψ0 : dyadicScaledKernel d ψ k (x - y) = 0 := by
        rw [← dyadicScaledKernel_lift_embedLeft d ψ k x y]
        exact hψk_supp k _ hxy
      have hQ0 : Qy k (euclidEmbedLeft (d := d) x) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun z _ ↦ ?_
        by_cases hz : z ∈ By
        · have hz_py : dist z (euclidEmbedLeft (d := d) py) < ρy := Metric.mem_ball.mp hz.2
          have hxz : R_ext * (2 : ℝ) ^ k ≤ ‖euclidEmbedLeft (d := d) x - z‖ := by
            rw [← dist_eq_norm]
            have htri := dist_triangle (euclidEmbedLeft (d := d) x) z (euclidEmbedLeft (d := d) py)
            rw [isometry_euclidEmbedLeft.dist_eq] at htri
            linarith
          rw [hψk_supp k _ hxz, zero_mul]
        · dsimp only [Hy]; rw [Set.indicator_of_notMem hz, mul_zero]
      dsimp only [Qy, ψ_ext] at hQ0
      dsimp only [Δ]
      rw [hψ0, hQ0, sub_zero]
    have hΔ_k_int : ∀ k ∈ S_hi,
        ∫⁻ x in K, ENNReal.ofReal |Δ k x| ∂μH[d] ≤
          ENNReal.ofReal (2 * L_ext * ((12 : ℝ) ^ m * C) * (3 * R_ext + 2) ^ d *
            (Metric.infDist y K + r_min) * (2 : ℝ) ^ (-k)) := fun k hk ↦ by
      let B_k : Set (EuclideanSpace ℝ (Fin m)) :=
        E ∩ Metric.ball py ((3 * R_ext + 2) * (2 : ℝ) ^ k)
      have hBk_meas : MeasurableSet B_k :=
        hE.isClosed.measurableSet.inter Metric.isOpen_ball.measurableSet
      have hpt : ∀ x ∈ K, ENNReal.ofReal |Δ k x| ≤
          B_k.indicator (fun _ ↦ ENNReal.ofReal (L_ext * ((2 : ℝ) ^ (-k)) ^ (d + 1) *
            (2 * (Metric.infDist y K + r_min)))) x := fun x hxK ↦ by
        by_cases hmem : x ∈ B_k
        · rw [Set.indicator_of_mem hmem]
          exact ENNReal.ofReal_le_ofReal (hΔ_hi k hk x hxK)
        · rw [Set.indicator_of_notMem hmem]
          have hfar : (3 * R_ext + 2) * (2 : ℝ) ^ k ≤ dist x py := by
            by_contra hlt
            exact hmem ⟨hK_sub hxK, Metric.mem_ball.mpr (lt_of_not_ge hlt)⟩
          rw [hΔ_hi_supp k hk x hxK hfar, abs_zero, ENNReal.ofReal_zero]
      calc ∫⁻ x in K, ENNReal.ofReal |Δ k x| ∂μH[d]
          ≤ ∫⁻ x in K, B_k.indicator (fun _ ↦ ENNReal.ofReal (L_ext * ((2 : ℝ) ^ (-k)) ^ (d + 1) *
              (2 * (Metric.infDist y K + r_min)))) x ∂μH[d] :=
            setLIntegral_mono' hK_cpt.isClosed.measurableSet hpt
        _ ≤ ∫⁻ x, B_k.indicator (fun _ ↦ ENNReal.ofReal (L_ext * ((2 : ℝ) ^ (-k)) ^ (d + 1) *
              (2 * (Metric.infDist y K + r_min)))) x ∂μH[d] := setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal (L_ext * ((2 : ℝ) ^ (-k)) ^ (d + 1) *
              (2 * (Metric.infDist y K + r_min))) * μH[d] B_k := by
            rw [lintegral_indicator hBk_meas, setLIntegral_const]
        _ ≤ ENNReal.ofReal (L_ext * ((2 : ℝ) ^ (-k)) ^ (d + 1) *
              (2 * (Metric.infDist y K + r_min))) *
              ENNReal.ofReal ((12 : ℝ) ^ m * C * ((3 * R_ext + 2) * (2 : ℝ) ^ k) ^ d) :=
            mul_le_mul_right (hE.global_upper_bound hd (hK_sub hpyK) (by positivity)) _
        _ = ENNReal.ofReal (2 * L_ext * ((12 : ℝ) ^ m * C) * (3 * R_ext + 2) ^ d *
              (Metric.infDist y K + r_min) * (2 : ℝ) ^ (-k)) := by
            have hinf_nn : 0 ≤ Metric.infDist y K := Metric.infDist_nonneg
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
            rw [pow_succ, mul_pow, zpow_neg]
            have hcan : (((2 : ℝ) ^ k)⁻¹) ^ d * ((2 : ℝ) ^ k) ^ d = 1 := by
              rw [← mul_pow, inv_mul_cancel₀ h2k, one_pow]
            linear_combination
              (2 * L_ext * (12 : ℝ) ^ m * C * (3 * R_ext + 2) ^ d *
                (Metric.infDist y K + r_min) * ((2 : ℝ) ^ k)⁻¹) * hcan
    have hΔ_meas : ∀ k : ℤ, Measurable (Δ k) := fun k ↦ by
      have hψk_m : Measurable (fun x : EuclideanSpace ℝ (Fin m) ↦
          dyadicScaledKernel d ψ k (x - y)) :=
        ((continuous_const.mul (hψ.contDiff.continuous.comp
          (continuous_const_smul ((2 : ℝ) ^ (-k))))).comp
          (continuous_id.sub continuous_const)).measurable
      exact hψk_m.sub ((hQy_meas k).comp isometry_euclidEmbedLeft.continuous.measurable)
    have hhi_geom : ∑ k ∈ S_hi, (2 : ℝ) ^ (-k) ≤
        8 * R_ext / (Metric.infDist y K + r_min) := by
      have hA_pos : 0 < (Metric.infDist y K + r_min) / (2 * R_ext) := by
        have : 0 ≤ Metric.infDist y K := Metric.infDist_nonneg
        positivity
      have hS_lb : ∀ k ∈ S_hi, (Metric.infDist y K + r_min) / (2 * R_ext) ≤ (2 : ℝ) ^ k := by
        intro k hk
        have hkS : k ∈ S := (Finset.mem_filter.mp hk).1
        have hinf_lt : Metric.infDist y K < R_ext * (2 : ℝ) ^ k := (Finset.mem_filter.mp hk).2
        have hr_le : r_min ≤ R_ext * (2 : ℝ) ^ k :=
          (hrmin_le k hkS).trans (le_mul_of_one_le_left (by positivity) hR_ge)
        rw [div_le_iff₀ (show 0 < 2 * R_ext by positivity)]
        linarith
      calc ∑ k ∈ S_hi, (2 : ℝ) ^ (-k)
          ≤ 4 / ((Metric.infDist y K + r_min) / (2 * R_ext)) :=
            sum_zpow_neg_le_of_lower_bound S_hi hA_pos hS_lb
        _ = 8 * R_ext / (Metric.infDist y K + r_min) := by
            have hne : Metric.infDist y K + r_min ≠ 0 := by
              have : 0 ≤ Metric.infDist y K := Metric.infDist_nonneg; linarith
            field_simp [hne, hR_pos.ne']; ring
    calc ∫⁻ x in K, ENNReal.ofReal (Real.sqrt (∑ k ∈ S_hi, Δ k x ^ 2)) ∂μH[d]
        ≤ ∫⁻ x in K, ∑ k ∈ S_hi, ENNReal.ofReal |Δ k x| ∂μH[d] := by
          refine lintegral_mono fun x ↦ ?_
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (sqrt_sum_sq_le_sum_abs S_hi (fun k ↦ Δ k x))
      _ = ∑ k ∈ S_hi, ∫⁻ x in K, ENNReal.ofReal |Δ k x| ∂μH[d] :=
          lintegral_finsetSum S_hi fun k _ ↦
            ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hΔ_meas k))
      _ ≤ ∑ k ∈ S_hi, ENNReal.ofReal (2 * L_ext * ((12 : ℝ) ^ m * C) * (3 * R_ext + 2) ^ d *
            (Metric.infDist y K + r_min) * (2 : ℝ) ^ (-k)) := Finset.sum_le_sum hΔ_k_int
      _ = ENNReal.ofReal (2 * L_ext * ((12 : ℝ) ^ m * C) * (3 * R_ext + 2) ^ d *
            (Metric.infDist y K + r_min) * ∑ k ∈ S_hi, (2 : ℝ) ^ (-k)) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by
            have : 0 ≤ Metric.infDist y K := Metric.infDist_nonneg; positivity), Finset.mul_sum]
      _ ≤ ENNReal.ofReal (16 * L_ext * ((12 : ℝ) ^ m * C) * (3 * R_ext + 2) ^ d * R_ext) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hpos_sum : 0 < Metric.infDist y K + r_min := by
            have : 0 ≤ Metric.infDist y K := Metric.infDist_nonneg; linarith
          calc 2 * L_ext * ((12 : ℝ) ^ m * C) * (3 * R_ext + 2) ^ d *
                  (Metric.infDist y K + r_min) * ∑ k ∈ S_hi, (2 : ℝ) ^ (-k)
              ≤ 2 * L_ext * ((12 : ℝ) ^ m * C) * (3 * R_ext + 2) ^ d *
                  (Metric.infDist y K + r_min) * (8 * R_ext / (Metric.infDist y K + r_min)) :=
                mul_le_mul_of_nonneg_left hhi_geom (by positivity)
            _ = 16 * L_ext * ((12 : ℝ) ^ m * C) * (3 * R_ext + 2) ^ d * R_ext := by
                field_simp [hpos_sum.ne']; ring
  -- Combine low and high scale bounds.
  have hlo_meas : Measurable (fun x : EuclideanSpace ℝ (Fin m) ↦
      ENNReal.ofReal (Real.sqrt (∑ k ∈ S_lo, Δ k x ^ 2))) := by
    refine ENNReal.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp
      (Finset.measurable_sum S_lo fun k _ ↦ ?_))
    have hψk_m : Measurable (fun x : EuclideanSpace ℝ (Fin m) ↦
        dyadicScaledKernel d ψ k (x - y)) :=
      ((continuous_const.mul (hψ.contDiff.continuous.comp
        (continuous_const_smul ((2 : ℝ) ^ (-k))))).comp
        (continuous_id.sub continuous_const)).measurable
    exact (hψk_m.sub ((hQy_meas k).comp isometry_euclidEmbedLeft.continuous.measurable)).pow_const 2
  calc ∫⁻ x in K, ENNReal.ofReal (Real.sqrt (∑ k ∈ S, Δ k x ^ 2)) ∂μH[d]
      ≤ ∫⁻ x in K, (ENNReal.ofReal (Real.sqrt (∑ k ∈ S_lo, Δ k x ^ 2)) +
          ENNReal.ofReal (Real.sqrt (∑ k ∈ S_hi, Δ k x ^ 2))) ∂μH[d] := by
        refine lintegral_mono fun x ↦ ?_
        rw [← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hsplit x)
    _ = ∫⁻ x in K, ENNReal.ofReal (Real.sqrt (∑ k ∈ S_lo, Δ k x ^ 2)) ∂μH[d] +
          ∫⁻ x in K, ENNReal.ofReal (Real.sqrt (∑ k ∈ S_hi, Δ k x ^ 2)) ∂μH[d] :=
        lintegral_add_left hlo_meas _
    _ ≤ ENNReal.ofReal (C_Γ * Real.sqrt ((5 : ℝ) ^ d * C₂)) +
          ENNReal.ofReal (16 * L_ext * ((12 : ℝ) ^ m * C) * (3 * R_ext + 2) ^ d * R_ext) :=
        add_le_add hlo_bound hhi_bound
    _ = ENNReal.ofReal (C_Γ * Real.sqrt ((5 : ℝ) ^ d * C₂) +
          16 * L_ext * ((12 : ℝ) ^ m * C) * (3 * R_ext + 2) ^ d * R_ext) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm

end MeasureTheory
