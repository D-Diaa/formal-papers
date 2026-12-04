module

public import PaperLib.Probability.GaussianDiscrepancy.MollifiedDistance

/-!
# Borell–Sudakov–Tsirelson Gaussian Isoperimetry and Distance-from-Body Concentration

Building on `PaperLib.Probability.GaussianDiscrepancy.MollifiedDistance`, this module proves the
Borell–Sudakov–Tsirelson Gaussian isoperimetric inequality on arbitrary finite-dimensional real
inner product spaces and derives quantitative Gaussian distance-from-body tail bounds:

1. **Affine halfspaces (`ProbabilityTheory.gaussianHalfspace`)**: Gaussian measure
   $\gamma_E(\{x : \langle v, x \rangle \le t\}) = \Phi(t)$ for unit vectors $v$, and exact closed
   metric thickening $H(v, t)_\delta = H(v, t + \delta)$ for $\delta \ge 0$.
2. **Borell–Sudakov–Tsirelson Gaussian isoperimetric inequality
   (`ProbabilityTheory.stdGaussian_cthickening_ge_cdf`,
   `ProbabilityTheory.stdGaussian_cthickening_ge_of_halfspace`)**: for every Borel-measurable set
   $K \subseteq E$ and $\delta \ge 0$, $\gamma_E(K_\delta) \ge \Phi(\Phi^{-1}(\gamma_E(K)) +
   \delta)$ when $0 < \gamma_E(K) < 1$, and $\gamma_E(K_\delta) \ge \gamma_E(H_\delta)$ whenever
   $H = H(v, \lambda)$ is an affine halfspace with $\gamma_E(K) \ge \gamma_E(H)$.
3. **Distance-from-body Gaussian tail bound
   (`ProbabilityTheory.stdGaussian_cthickening_three_sqrt_ge`,
   `ProbabilityTheory.stdGaussian_cthickening_three_mul_ge`)**: whenever
   $\gamma_E(K) \ge e^{-t^2}$ with $t \ge 0$, $\gamma_E(K_{3t}) \ge 1 - e^{-t^2}$; in
   particular, if $\gamma_E(K) \ge e^{-\delta s}$ with $\delta, s \ge 0$, then
   $\gamma_E(K_{3\sqrt{\delta s}}) \ge 1 - e^{-\delta s}$.

## Main declarations

- `ProbabilityTheory.gaussianHalfspace`: closed affine halfspace $\{x \in E : \langle v, x \rangle
  \le \lambda\}$.
- `ProbabilityTheory.stdGaussian_cthickening_ge_cdf`: CDF-quantile Borell–Sudakov–Tsirelson
  inequality $\gamma_E(K_\delta) \ge \Phi(\Phi^{-1}(\gamma_E(K)) + \delta)$.
- `ProbabilityTheory.stdGaussian_cthickening_ge_of_halfspace`: halfspace-comparison
  Borell–Sudakov–Tsirelson theorem $\gamma_E(K) \ge \gamma_E(H) \implies
  \gamma_E(K_\delta) \ge \gamma_E(H_\delta)$.
- `ProbabilityTheory.stdGaussian_cthickening_three_mul_ge`,
  `ProbabilityTheory.stdGaussian_cthickening_three_sqrt_ge`: quantitative $3\sqrt{\delta s}$
  distance-from-body concentration bound.
- `ProbabilityTheory.exists_gaussianHalfspace_cthickening_eq`: `[Nontrivial]` halfspace optimality
  witness.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Section 1: Closed Affine Halfspaces under Standard Gaussian Measure -/

section Halfspace

/-- An affine halfspace $H(v, \lambda) = \{x \in E : \langle v, x \rangle \le \lambda\}$ in a real
inner product space $E$. -/
def gaussianHalfspace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) (lam : ℝ) : Set E :=
  {x | ⟪v, x⟫ ≤ lam}

/-- Definitional unfolding of `gaussianHalfspace`. -/
theorem gaussianHalfspace_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) (lam : ℝ) : gaussianHalfspace v lam = {x | ⟪v, x⟫ ≤ lam} := by
  rfl

/-- Membership characterization of `gaussianHalfspace v lam`. -/
@[simp, grind =]
theorem mem_gaussianHalfspace_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v x : E} {lam : ℝ} : x ∈ gaussianHalfspace v lam ↔ ⟪v, x⟫ ≤ lam :=
  Iff.rfl

/-- Closedness of the affine half-space `gaussianHalfspace v lam`. -/
theorem isClosed_gaussianHalfspace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) (lam : ℝ) : IsClosed (gaussianHalfspace v lam) :=
  isClosed_le (continuous_const.inner continuous_id) continuous_const

/-- Convexity of the affine half-space `gaussianHalfspace v lam`. -/
theorem convex_gaussianHalfspace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) (lam : ℝ) : Convex ℝ (gaussianHalfspace v lam) := fun x hx y hy a b ha hb hab ↦ by
  simp only [mem_gaussianHalfspace_iff, inner_add_right, inner_smul_right] at hx hy ⊢
  calc a * ⟪v, x⟫ + b * ⟪v, y⟫
      ≤ a * lam + b * lam :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = (a + b) * lam := by ring
    _ = lam := by rw [hab, one_mul]

/-- Borel measurability of the affine half-space `gaussianHalfspace v lam`. -/
theorem measurableSet_gaussianHalfspace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (v : E) (lam : ℝ) :
    MeasurableSet (gaussianHalfspace v lam) :=
  (isClosed_gaussianHalfspace v lam).measurableSet

/-- Directional projection of `stdGaussian E` along a unit vector $v$ has law `gaussianReal 0 1`. -/
theorem map_inner_stdGaussian_of_norm_eq_one {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {v : E} (hv : ‖v‖ = 1) :
    (stdGaussian E).map (fun x ↦ ⟪v, x⟫) = gaussianReal 0 1 := by
  apply Measure.ext_of_charFun
  funext s
  have hcont : Continuous (fun x : E ↦ ⟪v, x⟫) := continuous_const.inner continuous_id
  calc charFun ((stdGaussian E).map (fun x ↦ ⟪v, x⟫)) s
      = ∫ x, Complex.exp (↑(⟪v, x⟫ * s) * Complex.I) ∂stdGaussian E := by
          rw [charFun_apply_real, integral_map hcont.aemeasurable (by fun_prop)]
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          dsimp only; congr 1; push_cast; ring
    _ = charFun (stdGaussian E) (s • v) := by
          rw [charFun_apply]
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          dsimp only
          rw [inner_smul_right, real_inner_comm]
          congr 1; push_cast; ring
    _ = charFun (gaussianReal 0 1) s := by
          rw [charFun_stdGaussian, charFun_gaussianReal, norm_smul, hv, mul_one,
            Real.norm_eq_abs]
          have hs2 : ((|s| : ℝ) : ℂ) ^ 2 = (s : ℂ) ^ 2 := by exact_mod_cast sq_abs s
          rw [hs2]; simp; congr 1; ring

/-- Standard Gaussian measure of a unit-normal halfspace equals $\Phi(t)$. -/
theorem stdGaussian_real_gaussianHalfspace_of_norm_eq_one {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {v : E} (hv : ‖v‖ = 1) (t : ℝ) :
    (stdGaussian E).real (gaussianHalfspace v t) = cdf (gaussianReal 0 1) t := by
  have hcont : Continuous (fun x : E ↦ ⟪v, x⟫) := continuous_const.inner continuous_id
  have hpre : gaussianHalfspace v t = (fun x : E ↦ ⟪v, x⟫) ⁻¹' Iic t := rfl
  rw [hpre, ProbabilityTheory.cdf_eq_real, ← map_inner_stdGaussian_of_norm_eq_one hv]
  simp [measureReal_def, Measure.map_apply hcont.measurable measurableSet_Iic]

/-- Closed $\delta$-thickening of a unit-normal halfspace shifts the threshold by $\delta$. -/
theorem cthickening_gaussianHalfspace_of_norm_eq_one {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : E} (hv : ‖v‖ = 1)
    (t : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    cthickening δ (gaussianHalfspace v t) = gaussianHalfspace v (t + δ) := by
  ext x
  constructor
  · intro hx
    rw [mem_gaussianHalfspace_iff]
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    rw [mem_cthickening_iff] at hx
    have hlt : infEDist x (gaussianHalfspace v t) < ENNReal.ofReal (δ + ε) :=
      hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
    rw [infEDist_lt_iff] at hlt
    obtain ⟨y, hy, hdist⟩ := hlt
    rw [edist_dist] at hdist
    have hd : dist x y < δ + ε := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hdist
    have hin : ⟪v, x⟫ - ⟪v, y⟫ ≤ dist x y := by
      rw [← inner_sub_right, dist_eq_norm]
      exact (real_inner_le_norm v (x - y)).trans_eq (by rw [hv, one_mul])
    rw [mem_gaussianHalfspace_iff] at hy
    linarith
  · intro hx
    rw [mem_gaussianHalfspace_iff] at hx
    rcases le_or_gt ⟪v, x⟫ t with hle | hgt
    · exact self_subset_cthickening _ hle
    · let y : E := x - (⟪v, x⟫ - t) • v
      have hy : y ∈ gaussianHalfspace v t := by
        rw [mem_gaussianHalfspace_iff]; dsimp [y]
        rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hv]
        linarith
      have hdist : dist x y ≤ δ := by
        dsimp [y]
        rw [dist_eq_norm, sub_sub_cancel, norm_smul, hv, mul_one,
          Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hgt)]
        linarith
      exact mem_cthickening_of_dist_le x y δ _ hy hdist

end Halfspace


/-! ### Section 2: Borell–Sudakov–Tsirelson Theorem and Distance-from-Body Concentration -/

section MainTheorems

/-- Single small-jump subinterval bound on $\psi(\tau) = \Phi^{-1}(P(\tau))$. -/
private lemma quantile_cthickening_small_jump_step {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_ne : K.Nonempty)
    {a₀ b₀ m₀ L α β h : ℝ} (ha₀ : 0 < a₀) (hb₀ : b₀ < 1)
    (hm₀_pos : 0 < m₀)
    (hm₀_le : ∀ ξ ∈ Icc a₀ b₀, m₀ ≤ gaussianIsoperimetricProfile ξ)
    (hL_nn : 0 ≤ L)
    (hL_lip : ∀ x ∈ Icc a₀ b₀, ∀ y ∈ Icc a₀ b₀,
      |gaussianIsoperimetricProfile x - gaussianIsoperimetricProfile y| ≤ L * |x - y|)
    (hα0 : 0 ≤ α) (hh_pos : 0 < h) (hβ_eq : β - α = h)
    (hPα_mem : (stdGaussian (EuclideanSpace ℝ (Fin n))).real (cthickening α K) ∈ Icc a₀ b₀)
    (hPβ_mem : (stdGaussian (EuclideanSpace ℝ (Fin n))).real (cthickening β K) ∈ Icc a₀ b₀)
    (hjump : (stdGaussian (EuclideanSpace ℝ (Fin n))).real (cthickening β K) -
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real (cthickening α K) < √h) :
    let P : ℝ → ℝ := fun τ ↦ (stdGaussian (EuclideanSpace ℝ (Fin n))).real (cthickening τ K)
    let ψ : ℝ → ℝ := fun τ ↦ (gaussianReal 0 1).quantile (P τ)
    h * (1 - L * √h / m₀) / (1 + h * (√(2 * π))⁻¹) ≤ ψ β - ψ α := by
  let P : ℝ → ℝ := fun τ ↦ (stdGaussian (EuclideanSpace ℝ (Fin n))).real (cthickening τ K)
  let ψ : ℝ → ℝ := fun τ ↦ (gaussianReal 0 1).quantile (P τ)
  have hαβ : α < β := by linarith
  have hP_le : P α ≤ P β := measureReal_mono (cthickening_mono hαβ.le K)
  have hden_pos : 0 < 1 + h * (√(2 * π))⁻¹ := by positivity
  rcases eq_or_lt_of_le hP_le with hP_eq | hP_lt
  · have hiso := stdGaussian_cthickening_subinterval_le hK_ne hα0 hαβ
    change (β - α) * min (gaussianIsoperimetricProfile (P α)) (gaussianIsoperimetricProfile (P β)) ≤
      (1 + (β - α) * (√(2 * π))⁻¹) * (P β - P α) at hiso
    rw [hβ_eq, hP_eq, sub_self, mul_zero, min_self] at hiso
    have hIpos : 0 < gaussianIsoperimetricProfile (P β) :=
      gaussianIsoperimetricProfile_pos_iff.mpr ⟨ha₀.trans_le hPβ_mem.1, hPβ_mem.2.trans_lt hb₀⟩
    exact False.elim ((mul_pos hh_pos hIpos).not_ge hiso)
  · have hPα_oo : P α ∈ Ioo (0 : ℝ) 1 := ⟨ha₀.trans_le hPα_mem.1, hPα_mem.2.trans_lt hb₀⟩
    have hPβ_oo : P β ∈ Ioo (0 : ℝ) 1 := ⟨ha₀.trans_le hPβ_mem.1, hPβ_mem.2.trans_lt hb₀⟩
    have hψ_lt : ψ α < ψ β := strictMonoOn_quantile_gaussianReal_zero_one hPα_oo hPβ_oo hP_lt
    have hcdf_c : ContinuousOn (cdf (gaussianReal 0 1)) (Icc (ψ α) (ψ β)) :=
      fun u _ ↦ (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero u
        |>.continuousAt.continuousWithinAt)
    have hcdf_d : ∀ u ∈ Ioo (ψ α) (ψ β),
        HasDerivAt (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1 u) u :=
      fun u _ ↦ TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero u
    obtain ⟨c, hc_oo, hc_mvt⟩ := exists_hasDerivAt_eq_slope (cdf (gaussianReal 0 1))
      (gaussianPDFReal 0 1) hψ_lt hcdf_c hcdf_d
    set ξ : ℝ := cdf (gaussianReal 0 1) c
    have hξ_I : gaussianPDFReal 0 1 c = gaussianIsoperimetricProfile ξ :=
      (gaussianIsoperimetricProfile_cdf c).symm
    have hξ_oo : ξ ∈ Ioo (P α) (P β) := by
      have h1 := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hc_oo.1
      have h2 := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hc_oo.2
      rw [cdf_quantile_gaussianReal_zero_one hPα_oo] at h1
      rw [cdf_quantile_gaussianReal_zero_one hPβ_oo] at h2
      exact ⟨h1, h2⟩
    have hξ_ab : ξ ∈ Icc a₀ b₀ := ⟨hPα_mem.1.trans hξ_oo.1.le, hξ_oo.2.le.trans hPβ_mem.2⟩
    have hξ_Ipos : 0 < gaussianIsoperimetricProfile ξ :=
      gaussianIsoperimetricProfile_pos_iff.mpr
        ⟨ha₀.trans_le hξ_ab.1, hξ_ab.2.trans_lt hb₀⟩
    have hP_eq_Iψ : P β - P α = gaussianIsoperimetricProfile ξ * (ψ β - ψ α) := by
      rw [cdf_quantile_gaussianReal_zero_one hPβ_oo, cdf_quantile_gaussianReal_zero_one hPα_oo,
        hξ_I, eq_div_iff (sub_pos.mpr hψ_lt).ne'] at hc_mvt
      exact hc_mvt.symm
    have hiso := stdGaussian_cthickening_subinterval_le hK_ne hα0 hαβ
    change (β - α) * min (gaussianIsoperimetricProfile (P α)) (gaussianIsoperimetricProfile (P β)) ≤
      (1 + (β - α) * (√(2 * π))⁻¹) * (P β - P α) at hiso
    rw [hβ_eq] at hiso
    have hIξ_sub : gaussianIsoperimetricProfile ξ -
        min (gaussianIsoperimetricProfile (P α)) (gaussianIsoperimetricProfile (P β)) ≤
          L * √h := by
      rcases min_cases (gaussianIsoperimetricProfile (P α))
          (gaussianIsoperimetricProfile (P β)) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm]
      · have hlip := hL_lip ξ hξ_ab (P α) hPα_mem
        have hd_le : |ξ - P α| ≤ √h := by
          rw [abs_of_pos (sub_pos.mpr hξ_oo.1)]; linarith [hξ_oo.2]
        exact (le_abs_self _).trans (hlip.trans (mul_le_mul_of_nonneg_left hd_le hL_nn))
      · have hlip := hL_lip ξ hξ_ab (P β) hPβ_mem
        have hd_le : |ξ - P β| ≤ √h := by
          rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hξ_oo.2)]; linarith [hξ_oo.1]
        exact (le_abs_self _).trans (hlip.trans (mul_le_mul_of_nonneg_left hd_le hL_nn))
    have hIξ_ge_m0 : m₀ ≤ gaussianIsoperimetricProfile ξ := hm₀_le ξ hξ_ab
    have hmin_ge_ratio : gaussianIsoperimetricProfile ξ * (1 - L * √h / m₀) ≤
        min (gaussianIsoperimetricProfile (P α)) (gaussianIsoperimetricProfile (P β)) := by
      have h1 : L * √h ≤ gaussianIsoperimetricProfile ξ * (L * √h / m₀) := by
        calc L * √h = m₀ * (L * √h / m₀) := by field_simp [hm₀_pos.ne']
          _ ≤ gaussianIsoperimetricProfile ξ * (L * √h / m₀) :=
              mul_le_mul_of_nonneg_right hIξ_ge_m0 (by positivity)
      linarith
    have hmain_step : h * (gaussianIsoperimetricProfile ξ * (1 - L * √h / m₀)) ≤
        (1 + h * (√(2 * π))⁻¹) * (gaussianIsoperimetricProfile ξ * (ψ β - ψ α)) := by
      rw [← hP_eq_Iψ]
      exact (mul_le_mul_of_nonneg_left hmin_ge_ratio hh_pos.le).trans hiso
    rw [div_le_iff₀ hden_pos]
    have hmul_xi : gaussianIsoperimetricProfile ξ * (h * (1 - L * √h / m₀)) ≤
        gaussianIsoperimetricProfile ξ * ((ψ β - ψ α) * (1 + h * (√(2 * π))⁻¹)) := by
      calc gaussianIsoperimetricProfile ξ * (h * (1 - L * √h / m₀))
          = h * (gaussianIsoperimetricProfile ξ * (1 - L * √h / m₀)) := by ring
        _ ≤ (1 + h * (√(2 * π))⁻¹) * (gaussianIsoperimetricProfile ξ * (ψ β - ψ α)) := hmain_step
        _ = gaussianIsoperimetricProfile ξ * ((ψ β - ψ α) * (1 + h * (√(2 * π))⁻¹)) := by ring
    exact le_of_mul_le_mul_left hmul_xi hξ_Ipos

/-- Partition-telescoping deduction of Borell–Sudakov–Tsirelson on `EuclideanSpace ℝ (Fin n)`. -/
private lemma quantile_cthickening_grid_step {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_ne : K.Nonempty)
    {δ : ℝ} (hδ_pos : 0 < δ)
    (hP0_pos : 0 < (stdGaussian (EuclideanSpace ℝ (Fin n))).real (cthickening 0 K))
    (hPδ_lt1 : (stdGaussian (EuclideanSpace ℝ (Fin n))).real (cthickening δ K) < 1)
    (N : ℕ) :
    let P : ℝ → ℝ := fun τ ↦ (stdGaussian (EuclideanSpace ℝ (Fin n))).real (cthickening τ K)
    let m₀ : ℝ := min (gaussianIsoperimetricProfile (P 0)) (gaussianIsoperimetricProfile (P δ))
    let L : ℝ := max |(gaussianReal 0 1).quantile (P 0)| |(gaussianReal 0 1).quantile (P δ)|
    let ψ : ℝ → ℝ := fun τ ↦ (gaussianReal 0 1).quantile (P τ)
    max 0 (δ - √(δ / ((N : ℝ) + 1))) *
      max 0 (1 - L * √(δ / ((N : ℝ) + 1)) / m₀) /
        (1 + (δ / ((N : ℝ) + 1)) * (√(2 * π))⁻¹) ≤ ψ δ - ψ 0 := by
  intro P m₀ L ψ
  let μ := stdGaussian (EuclideanSpace ℝ (Fin n))
  have hP_mono : ∀ ⦃s t : ℝ⦄, s ≤ t → P s ≤ P t := fun _ _ hst ↦
    measureReal_mono (cthickening_mono hst K)
  have hP_le1 : ∀ τ, P τ ≤ 1 := fun τ ↦
    (measureReal_mono (subset_univ _)).trans_eq (by simp)
  have hab01 : ∀ τ ∈ Icc (0 : ℝ) δ, P τ ∈ Icc (P 0) (P δ) := fun τ hτ ↦
    ⟨hP_mono hτ.1, hP_mono hτ.2⟩
  have hm₀_pos : 0 < m₀ := lt_min
    (gaussianIsoperimetricProfile_pos_iff.mpr ⟨hP0_pos, (hP_mono hδ_pos.le).trans_lt hPδ_lt1⟩)
    (gaussianIsoperimetricProfile_pos_iff.mpr ⟨hP0_pos.trans_le (hP_mono hδ_pos.le), hPδ_lt1⟩)
  have hL_nn : 0 ≤ L := le_max_of_le_left (abs_nonneg _)
  have hψ_mono : ∀ ⦃s t : ℝ⦄, s ≤ t → s ∈ Icc (0 : ℝ) δ → t ∈ Icc (0 : ℝ) δ → ψ s ≤ ψ t :=
    fun s t hst hs ht ↦ by
      rcases eq_or_lt_of_le (hP_mono hst) with heq | hlt
      · dsimp [ψ]; rw [heq]
      · exact (strictMonoOn_quantile_gaussianReal_zero_one
          ⟨hP0_pos.trans_le (hab01 s hs).1, (hab01 s hs).2.trans_lt hPδ_lt1⟩
          ⟨hP0_pos.trans_le (hab01 t ht).1, (hab01 t ht).2.trans_lt hPδ_lt1⟩ hlt).le
  let M : ℕ := N + 1
  have hM_eq : (M : ℝ) = (N : ℝ) + 1 := by dsimp [M]; push_cast; ring
  have hM_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  set h : ℝ := δ / ((N : ℝ) + 1)
  have hh_pos : 0 < h := div_pos hδ_pos hM_pos
  have hsqrt_pos : 0 < √h := Real.sqrt_pos.mpr hh_pos
  let τ : ℕ → ℝ := fun i ↦ (i : ℝ) * h
  have hτ0 : τ 0 = 0 := by simp [τ]
  have hτM : τ M = δ := by dsimp [τ, h]; rw [hM_eq]; field_simp [hM_pos.ne']
  have hτ_mem : ∀ i ≤ M, τ i ∈ Icc (0 : ℝ) δ := fun i hi ↦ by
    refine ⟨by positivity, ?_⟩
    have hiR : (i : ℝ) ≤ (M : ℝ) := by exact_mod_cast hi
    calc (i : ℝ) * h ≤ (M : ℝ) * h := mul_le_mul_of_nonneg_right hiR hh_pos.le
      _ = δ := hτM
  have htel_P : ∑ i ∈ Finset.range M, (P (τ (i + 1)) - P (τ i)) = P δ - P 0 := by
    simpa [hτM, hτ0] using Finset.sum_range_sub (fun i ↦ P (τ i)) M
  have htel_ψ : ∑ i ∈ Finset.range M, (ψ (τ (i + 1)) - ψ (τ i)) = ψ δ - ψ 0 := by
    simpa [hτM, hτ0] using Finset.sum_range_sub (fun i ↦ ψ (τ i)) M
  have hP_nonneg : ∀ i ∈ Finset.range M, 0 ≤ P (τ (i + 1)) - P (τ i) := fun i _ ↦
    sub_nonneg.mpr (hP_mono (by dsimp [τ]; push_cast; linarith))
  have hψ_nonneg : ∀ i ∈ Finset.range M, 0 ≤ ψ (τ (i + 1)) - ψ (τ i) := fun i hi ↦ by
    have hi_lt := Finset.mem_range.mp hi
    exact sub_nonneg.mpr (hψ_mono (by dsimp [τ]; push_cast; linarith)
      (hτ_mem i hi_lt.le) (hτ_mem (i + 1) (Nat.succ_le_of_lt hi_lt)))
  let bigSet := (Finset.range M).filter (fun i ↦ √h ≤ P (τ (i + 1)) - P (τ i))
  let smallSet := (Finset.range M).filter (fun i ↦ ¬ (√h ≤ P (τ (i + 1)) - P (τ i)))
  have hcard_sum : (bigSet.card : ℝ) + (smallSet.card : ℝ) = (M : ℝ) := by
    have hnat : bigSet.card + smallSet.card = M := by
      dsimp [bigSet, smallSet]; simp_rw [Finset.card_filter]; rw [← Finset.sum_add_distrib]
      calc ∑ i ∈ Finset.range M, ((if √h ≤ P (τ (i + 1)) - P (τ i) then 1 else 0) +
            (if ¬ (√h ≤ P (τ (i + 1)) - P (τ i)) then 1 else 0))
          = ∑ _i ∈ Finset.range M, 1 := Finset.sum_congr rfl fun i _ ↦ by
              by_cases hi : √h ≤ P (τ (i + 1)) - P (τ i) <;> simp [hi]
        _ = M := by simp
    exact_mod_cast hnat
  have hbig_card : (bigSet.card : ℝ) * √h ≤ 1 := by
    calc (bigSet.card : ℝ) * √h
        = ∑ _i ∈ bigSet, √h := by simp
      _ ≤ ∑ i ∈ bigSet, (P (τ (i + 1)) - P (τ i)) :=
          Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i ∈ Finset.range M, (P (τ (i + 1)) - P (τ i)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun i hi _ ↦ hP_nonneg i hi
      _ = P δ - P 0 := htel_P
      _ ≤ 1 := by linarith [hP_le1 δ, hP0_pos]
  have hwidth_max : max 0 (δ - √h) ≤ (smallSet.card : ℝ) * h := by
    refine max_le (by positivity) ?_
    have hbig_h : (bigSet.card : ℝ) * h ≤ √h := by
      calc (bigSet.card : ℝ) * h = ((bigSet.card : ℝ) * √h) * √h := by
            rw [mul_assoc, Real.mul_self_sqrt hh_pos.le]
        _ ≤ 1 * √h := mul_le_mul_of_nonneg_right hbig_card hsqrt_pos.le
        _ = √h := one_mul _
    have htot_h : (bigSet.card : ℝ) * h + (smallSet.card : ℝ) * h = δ := by
      rw [← add_mul, hcard_sum]; exact hτM
    linarith
  rcases le_or_gt (1 - L * √h / m₀) 0 with hneg | hpos
  · rw [max_eq_left hneg, mul_zero, zero_div]
    exact sub_nonneg.mpr (hψ_mono hδ_pos.le ⟨le_rfl, hδ_pos.le⟩ ⟨hδ_pos.le, le_rfl⟩)
  · rw [max_eq_right hpos.le]
    have hsmall_step : ∀ i ∈ smallSet,
        h * (1 - L * √h / m₀) / (1 + h * (√(2 * π))⁻¹) ≤ ψ (τ (i + 1)) - ψ (τ i) := fun i hi ↦ by
      obtain ⟨hi_r, hnot_ge⟩ := Finset.mem_filter.mp hi
      have hi_lt := Finset.mem_range.mp hi_r
      exact quantile_cthickening_small_jump_step hK_ne hP0_pos hPδ_lt1 hm₀_pos
        (fun ξ hξ ↦ min_le_gaussianIsoperimetricProfile_of_mem_Icc hP0_pos.le hPδ_lt1.le hξ)
        hL_nn (fun x hx y hy ↦ abs_gaussianIsoperimetricProfile_sub_le hP0_pos hPδ_lt1 hx hy)
        (by dsimp [τ]; positivity) hh_pos (by dsimp [τ]; push_cast; ring)
        (hab01 _ (hτ_mem i hi_lt.le)) (hab01 _ (hτ_mem (i + 1) (Nat.succ_le_of_lt hi_lt)))
        (lt_of_not_ge hnot_ge)
    calc max 0 (δ - √h) * (1 - L * √h / m₀) / (1 + h * (√(2 * π))⁻¹)
        ≤ ((smallSet.card : ℝ) * h) * (1 - L * √h / m₀) / (1 + h * (√(2 * π))⁻¹) := by gcongr
      _ = (smallSet.card : ℝ) * (h * (1 - L * √h / m₀) / (1 + h * (√(2 * π))⁻¹)) := by ring
      _ = ∑ _i ∈ smallSet, (h * (1 - L * √h / m₀) / (1 + h * (√(2 * π))⁻¹)) := by simp
      _ ≤ ∑ i ∈ smallSet, (ψ (τ (i + 1)) - ψ (τ i)) := Finset.sum_le_sum hsmall_step
      _ ≤ ∑ i ∈ Finset.range M, (ψ (τ (i + 1)) - ψ (τ i)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun i hi _ ↦ hψ_nonneg i hi
      _ = ψ δ - ψ 0 := htel_ψ

private lemma stdGaussian_cthickening_euclideanSpace_ge_cdf {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK0 : 0 < (stdGaussian (EuclideanSpace ℝ (Fin n))).real K)
    (hK1 : (stdGaussian (EuclideanSpace ℝ (Fin n))).real K < 1)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    cdf (gaussianReal 0 1)
        ((gaussianReal 0 1).quantile ((stdGaussian (EuclideanSpace ℝ (Fin n))).real K) + δ) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real (cthickening δ K) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin n))
  let P : ℝ → ℝ := fun τ ↦ μ.real (cthickening τ K)
  have hK_ne : K.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hK0
    exact lt_irrefl 0 hK0
  have hP0_ge : μ.real K ≤ P 0 := measureReal_mono (self_subset_cthickening K)
  have hP_mono : ∀ ⦃s t : ℝ⦄, s ≤ t → P s ≤ P t := fun _ _ hst ↦
    measureReal_mono (cthickening_mono hst K)
  have hP_le1 : ∀ τ, P τ ≤ 1 := fun τ ↦
    (measureReal_mono (subset_univ _)).trans_eq (by simp [μ])
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · rw [add_zero, cdf_quantile_gaussianReal_zero_one ⟨hK0, hK1⟩]; exact hP0_ge
  · rcases eq_or_lt_of_le (hP_le1 δ) with hPδ1 | hPδ_lt1
    · dsimp only [P, μ] at hPδ1; rw [hPδ1]
      exact (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _).le
    · have hP0_pos : 0 < P 0 := hK0.trans_le hP0_ge
      set m₀ : ℝ := min (gaussianIsoperimetricProfile (P 0)) (gaussianIsoperimetricProfile (P δ))
      set L : ℝ := max |(gaussianReal 0 1).quantile (P 0)| |(gaussianReal 0 1).quantile (P δ)|
      let ψ : ℝ → ℝ := fun τ ↦ (gaussianReal 0 1).quantile (P τ)
      suffices hshift : ψ 0 + δ ≤ ψ δ by
        have hq_mono : (gaussianReal 0 1).quantile (μ.real K) ≤ ψ 0 := by
          rcases eq_or_lt_of_le hP0_ge with heq | hlt
          · dsimp [ψ]; rw [heq]
          · exact (strictMonoOn_quantile_gaussianReal_zero_one ⟨hK0, hK1⟩
              ⟨hP0_pos, (hP_mono hδ_pos.le).trans_lt hPδ_lt1⟩ hlt).le
        calc cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile (μ.real K) + δ)
            ≤ cdf (gaussianReal 0 1) (ψ δ) :=
              (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone (by linarith)
          _ = P δ := cdf_quantile_gaussianReal_zero_one
              ⟨hP0_pos.trans_le (hP_mono hδ_pos.le), hPδ_lt1⟩
      have hseq : ∀ N : ℕ, max 0 (δ - √(δ / ((N : ℝ) + 1))) *
          max 0 (1 - L * √(δ / ((N : ℝ) + 1)) / m₀) /
            (1 + (δ / ((N : ℝ) + 1)) * (√(2 * π))⁻¹) ≤ ψ δ - ψ 0 :=
        quantile_cthickening_grid_step hK_ne hδ_pos hP0_pos hPδ_lt1
      have hN_inv : Tendsto (fun N : ℕ ↦ δ / ((N : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hsqrt0 : Tendsto (fun N : ℕ ↦ √(δ / ((N : ℝ) + 1))) atTop (𝓝 0) := by
        have hc := (Real.continuous_sqrt.tendsto 0).comp hN_inv
        rwa [Real.sqrt_zero] at hc
      have ht1 : Tendsto (fun N : ℕ ↦ max 0 (δ - √(δ / ((N : ℝ) + 1)))) atTop (𝓝 δ) := by
        have hs : Tendsto (fun N : ℕ ↦ δ - √(δ / ((N : ℝ) + 1))) atTop (𝓝 (δ - 0)) :=
          tendsto_const_nhds.sub hsqrt0
        rw [sub_zero] at hs
        simpa [max_eq_right hδ_pos.le] using (tendsto_const_nhds (x := (0 : ℝ))).max hs
      have ht2 : Tendsto (fun N : ℕ ↦ max 0 (1 - L * √(δ / ((N : ℝ) + 1)) / m₀)) atTop (𝓝 1) := by
        have hm0 : Tendsto (fun N : ℕ ↦ 1 - L * √(δ / ((N : ℝ) + 1)) / m₀) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.sub ((hsqrt0.const_mul L).div_const m₀)
        simpa using (tendsto_const_nhds (x := (0 : ℝ))).max hm0
      have ht3 : Tendsto (fun N : ℕ ↦ 1 + (δ / ((N : ℝ) + 1)) * (√(2 * π))⁻¹) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add (hN_inv.mul_const (√(2 * π))⁻¹)
      have hlim : Tendsto (fun N : ℕ ↦ max 0 (δ - √(δ / ((N : ℝ) + 1))) *
          max 0 (1 - L * √(δ / ((N : ℝ) + 1)) / m₀) /
            (1 + (δ / ((N : ℝ) + 1)) * (√(2 * π))⁻¹)) atTop (𝓝 δ) := by
        have hdiv := (ht1.mul ht2).div ht3 one_ne_zero
        rwa [mul_one, div_one] at hdiv
      linarith [le_of_tendsto hlim (.of_forall hseq)]

/-- **Borell–Sudakov–Tsirelson Gaussian Isoperimetric Inequality (CDF–Quantile Form)**:
on any finite-dimensional real inner product space $E$, every Borel-measurable set $K \subseteq E$
with $0 < \gamma_E(K) < 1$ and every $\delta \ge 0$ satisfy
$\gamma_E(K_\delta) \ge \Phi(\Phi^{-1}(\gamma_E(K)) + \delta)$. -/
theorem stdGaussian_cthickening_ge_cdf {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK : MeasurableSet K)
    (hK0 : 0 < (stdGaussian E).real K) (hK1 : (stdGaussian E).real K < 1)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    cdf (gaussianReal 0 1)
        ((gaussianReal 0 1).quantile ((stdGaussian E).real K) + δ) ≤
      (stdGaussian E).real (cthickening δ K) := by
  let d := Module.finrank ℝ E
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (stdOrthonormalBasis ℝ E).repr
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin d))).map e.symm = stdGaussian E :=
    map_linearIsometryEquiv_stdGaussian e.symm
  let K' : Set (EuclideanSpace ℝ (Fin d)) := e.symm ⁻¹' K
  have hmeas_esymm : Measurable e.symm := e.symm.continuous.measurable
  have hK'_eq : (stdGaussian (EuclideanSpace ℝ (Fin d))).real K' = (stdGaussian E).real K := by
    rw [← hmap]; simp [K', measureReal_def, Measure.map_apply hmeas_esymm hK]
  have hK'0 : 0 < (stdGaussian (EuclideanSpace ℝ (Fin d))).real K' := by rwa [hK'_eq]
  have hK'1 : (stdGaussian (EuclideanSpace ℝ (Fin d))).real K' < 1 := by rwa [hK'_eq]
  have hsub : cthickening δ K' ⊆ e.symm ⁻¹' (cthickening δ K) := fun y hy ↦ by
    rw [mem_cthickening_iff] at hy
    rw [mem_preimage, mem_cthickening_iff]
    refine le_trans ?_ hy
    exact le_iInf₂ fun z hz ↦
      (infEDist_le_edist_of_mem (x := e.symm y) (y := e.symm z) hz).trans_eq
        (e.symm.isometry.edist_eq y z)
  have hcth_le : (stdGaussian (EuclideanSpace ℝ (Fin d))).real (cthickening δ K') ≤
      (stdGaussian E).real (cthickening δ K) := by
    calc (stdGaussian (EuclideanSpace ℝ (Fin d))).real (cthickening δ K')
        ≤ (stdGaussian (EuclideanSpace ℝ (Fin d))).real (e.symm ⁻¹' (cthickening δ K)) :=
          measureReal_mono hsub
      _ = (stdGaussian E).real (cthickening δ K) := by
          rw [← hmap]
          simp [measureReal_def, Measure.map_apply hmeas_esymm isClosed_cthickening.measurableSet]
  rw [← hK'_eq]
  exact (stdGaussian_cthickening_euclideanSpace_ge_cdf hK'0 hK'1 hδ).trans hcth_le

/-- **Borell–Sudakov–Tsirelson Gaussian Isoperimetric Inequality (Halfspace Comparison Form)**:
for every Borel-measurable set $K \subseteq E$, affine halfspace
$H = \{x \in E : \langle v, x \rangle \le \lambda\}$, and $\delta \ge 0$, if
$\gamma_E(K) \ge \gamma_E(H)$, then $\gamma_E(K_\delta) \ge \gamma_E(H_\delta)$. -/
theorem stdGaussian_cthickening_ge_of_halfspace {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK : MeasurableSet K) (v : E) (lam : ℝ)
    (hKH : (stdGaussian E).real (gaussianHalfspace v lam) ≤ (stdGaussian E).real K)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (stdGaussian E).real (gaussianHalfspace v lam |> cthickening δ) ≤
      (stdGaussian E).real (cthickening δ K) := by
  let μ := stdGaussian E
  rcases eq_or_ne v 0 with rfl | hv
  · rcases lt_or_ge lam 0 with hlt | hge
    · have hemp : gaussianHalfspace (0 : E) lam = ∅ := by
        ext x; simp [mem_gaussianHalfspace_iff, hlt.not_ge]
      rw [hemp, cthickening_empty, measureReal_empty]
      exact measureReal_nonneg
    · have huniv : gaussianHalfspace (0 : E) lam = univ := by
        ext x; simp [mem_gaussianHalfspace_iff, hge]
      have hK1 : 1 ≤ μ.real K := by simpa [μ, huniv] using hKH
      have hcth1 : 1 ≤ μ.real (cthickening δ K) :=
        hK1.trans (measureReal_mono (self_subset_cthickening K))
      exact ((measureReal_mono (subset_univ _)).trans_eq (by simp)).trans hcth1
  · set u : E := ‖v‖⁻¹ • v
    have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hu : ‖u‖ = 1 := by
      dsimp [u]; rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hnorm_pos,
        inv_mul_cancel₀ hnorm_pos.ne']
    set t : ℝ := lam / ‖v‖
    have hH_eq : gaussianHalfspace v lam = gaussianHalfspace u t := by
      ext x
      simp only [mem_gaussianHalfspace_iff, u, t, inner_smul_left, RCLike.conj_to_real]
      rw [div_eq_inv_mul, mul_le_mul_iff_right₀ (inv_pos.mpr hnorm_pos)]
    rw [hH_eq, cthickening_gaussianHalfspace_of_norm_eq_one hu t hδ,
      stdGaussian_real_gaussianHalfspace_of_norm_eq_one hu (t + δ)]
    rw [hH_eq, stdGaussian_real_gaussianHalfspace_of_norm_eq_one hu t] at hKH
    have hK_pos : 0 < μ.real K :=
      (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero t).trans_le hKH
    have hK_le1 : μ.real K ≤ 1 := (measureReal_mono (subset_univ K)).trans_eq (by simp [μ])
    rcases eq_or_lt_of_le hK_le1 with hK1 | hK_lt1
    · have hcth1 : 1 ≤ μ.real (cthickening δ K) := by
        rw [← hK1]; exact measureReal_mono (self_subset_cthickening K)
      exact (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero (t + δ)).le.trans hcth1
    · have hq_ge : t ≤ (gaussianReal 0 1).quantile (μ.real K) := by
        rw [← quantile_cdf_gaussianReal_zero_one t]
        rcases eq_or_lt_of_le hKH with heq | hlt
        · rw [heq]
        · exact (strictMonoOn_quantile_gaussianReal_zero_one
            ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero t,
              TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero t⟩
            ⟨hK_pos, hK_lt1⟩ hlt).le
      calc cdf (gaussianReal 0 1) (t + δ)
          ≤ cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile (μ.real K) + δ) :=
            (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
              (by linarith)
        _ ≤ μ.real (cthickening δ K) := stdGaussian_cthickening_ge_cdf hK hK_pos hK_lt1 hδ

/-- **Gaussian Distance-from-Body Concentration (`3 t` Form)**:
if $K \subseteq E$ is Borel-measurable and $\gamma_E(K) \ge e^{-t^2}$ with $t \ge 0$, then
$\gamma_E(K_{3t}) \ge 1 - e^{-t^2}$. -/
theorem stdGaussian_cthickening_three_mul_ge {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK : MeasurableSet K) {t : ℝ} (ht : 0 ≤ t)
    (hmeas : Real.exp (-(t ^ 2)) ≤ (stdGaussian E).real K) :
    1 - Real.exp (-(t ^ 2)) ≤ (stdGaussian E).real (cthickening (3 * t) K) := by
  let μ := stdGaussian E
  have hK_le1 : μ.real K ≤ 1 := (measureReal_mono (subset_univ K)).trans_eq (by simp [μ])
  rcases eq_or_lt_of_le hK_le1 with hK1 | hK_lt1
  · have hcth1 : 1 ≤ μ.real (cthickening (3 * t) K) := by
      rw [← hK1]; exact measureReal_mono (self_subset_cthickening K)
    linarith [Real.exp_pos (-(t ^ 2))]
  · have hK_pos : 0 < μ.real K := (Real.exp_pos _).trans_le hmeas
    set x : ℝ := √2 * t
    have hx_nn : 0 ≤ x := by positivity
    have hx_sq : -x ^ 2 / 2 = -(t ^ 2) := by
      dsimp [x]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hQ_lt : gaussianQ x < Real.exp (-(t ^ 2)) := by
      have hch := gaussianQ_le_half_mul_exp_neg_sq_div_two hx_nn
      rw [hx_sq] at hch
      linarith [Real.exp_pos (-(t ^ 2))]
    have hcdf_lt : cdf (gaussianReal 0 1) (-x) < μ.real K := by
      rw [← gaussianQ_eq_cdf_neg]; exact hQ_lt.trans_le hmeas
    have hq_gt : -x < (gaussianReal 0 1).quantile (μ.real K) := by
      rw [← quantile_cdf_gaussianReal_zero_one (-x)]
      exact strictMonoOn_quantile_gaussianReal_zero_one
        ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (-x),
          TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero (-x)⟩
        ⟨hK_pos, hK_lt1⟩ hcdf_lt
    have hsqrt2_lt : √2 ≤ (3 : ℝ) / 2 := by
      rw [Real.sqrt_le_iff]; norm_num
    have hshift : x ≤ (gaussianReal 0 1).quantile (μ.real K) + 3 * t := by
      dsimp [x] at hq_gt ⊢; nlinarith
    have hcdf_ge : 1 - Real.exp (-(t ^ 2)) ≤ cdf (gaussianReal 0 1) x := by
      have h1 : cdf (gaussianReal 0 1) x = 1 - gaussianQ x := by
        linarith [gaussianQ_eq_one_sub_cdf x]
      linarith
    calc 1 - Real.exp (-(t ^ 2))
        ≤ cdf (gaussianReal 0 1) x := hcdf_ge
      _ ≤ cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile (μ.real K) + 3 * t) :=
          (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hshift
      _ ≤ μ.real (cthickening (3 * t) K) :=
          stdGaussian_cthickening_ge_cdf hK hK_pos hK_lt1 (by positivity)

/-- **Gaussian Distance-from-Body Concentration (`3√(δ s)` Form)**:
if $K \subseteq E$ is Borel-measurable and $\gamma_E(K) \ge e^{-\delta s}$ with $\delta \ge 0$
and $s \ge 0$, then $\gamma_E(K_{3\sqrt{\delta s}}) \ge 1 - e^{-\delta s}$. -/
theorem stdGaussian_cthickening_three_sqrt_ge {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK : MeasurableSet K) {δ s : ℝ} (hδ : 0 ≤ δ) (hs : 0 ≤ s)
    (hmeas : Real.exp (-(δ * s)) ≤ (stdGaussian E).real K) :
    1 - Real.exp (-(δ * s)) ≤ (stdGaussian E).real (cthickening (3 * √(δ * s)) K) := by
  have hsq : √(δ * s) ^ 2 = δ * s := Real.sq_sqrt (mul_nonneg hδ hs)
  have hmul := stdGaussian_cthickening_three_mul_ge hK (t := √(δ * s)) (Real.sqrt_nonneg _)
    (by rwa [hsq])
  rwa [hsq] at hmul

/-- Non-vacuity and sharpness witness on `EuclideanSpace ℝ (Fin 2)`: the coordinate halfspace
$H = \{x \in \mathbb{R}^2 : x_0 \le 0\}$ has Gaussian measure $1 / 2$ and achieves exact equality
in Borell–Sudakov–Tsirelson for every $\delta \ge 0$. -/
theorem exists_gaussianHalfspace_cthickening_eq :
    ∃ (H : Set (EuclideanSpace ℝ (Fin 2))),
      MeasurableSet H ∧ Convex ℝ H ∧
      (stdGaussian (EuclideanSpace ℝ (Fin 2))).real H = 1 / 2 ∧
      ∀ δ : ℝ, 0 ≤ δ →
        (stdGaussian (EuclideanSpace ℝ (Fin 2))).real (cthickening δ H) =
          cdf (gaussianReal 0 1) δ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  refine ⟨gaussianHalfspace e₀ 0, measurableSet_gaussianHalfspace e₀ 0,
    convex_gaussianHalfspace e₀ 0, ?_, fun δ hδ ↦ ?_⟩
  · rw [stdGaussian_real_gaussianHalfspace_of_norm_eq_one he₀ 0]
    have hq0 := gaussianQ_eq_one_sub_cdf 0
    linarith [gaussianQ_zero]
  · rw [cthickening_gaussianHalfspace_of_norm_eq_one he₀ 0 hδ, zero_add,
      stdGaussian_real_gaussianHalfspace_of_norm_eq_one he₀ δ]

end MainTheorems

end ProbabilityTheory

end
