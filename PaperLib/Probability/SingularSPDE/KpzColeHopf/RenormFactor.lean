module

public import PaperLib.Probability.SingularSPDE.KpzColeHopf.RenormBlockApprox

/-!
# Weak Convergence of the Renormalized Feynman–Kac Weight

This module proves the weak convergence of the renormalized path weight `renormFactor` on
Brownian motion (`gluedWienerPath` / `torusBM`) to the periodic heat semigroup `torusHeatFlow1D`:
1. `tendsto_integral_cos_mul_renormFactor`: Fourier-mode limit
   $\mathbb{E}[\cos(\theta B_t)\,\Phi_\varepsilon(t, B)] \to e^{-\theta^2 t / 2}$.
2. `tendsto_integral_continuous_mul_renormFactor`: full weak convergence
   $\mathbb{E}[f(\mathrm{torusBM}\,x\,t)\,\Phi_\varepsilon(t, B)] \to (P_t f)(x)$ for every
   continuous $f \in C(\mathbb{T}^1, \mathbb{R})$.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real ComplexConjugate

namespace ProbabilityTheory.KpzColeHopf

section WeakConvergence

private lemma abs_exp_mul_pow_sub_exp_le {c₁ θ t R₀ C₀ rv x₀ : ℝ} {N : ℕ}
    (ht : 0 ≤ t) (hR₀ : 0 ≤ R₀) (hC₀ : 0 ≤ C₀)
    (hr_pos : 0 < rv) (hr_le1 : rv ≤ 1)
    (hr_le_al : rv ≤ 1 / (2 * (|c₁ - (1 / 2 : ℝ) * θ ^ 2| + 3 * C₀) + 2))
    (hx0_err : |x₀ - (1 + (c₁ - (1 / 2 : ℝ) * θ ^ 2) * rv ^ 6)| ≤ 3 * C₀ * rv ^ 8)
    (hN_le : (N : ℝ) ≤ t / rv ^ 6)
    (hNm_t : |(N : ℝ) * rv ^ 6 - t| ≤ (2 + t * R₀) * rv ^ 2) :
    let α : ℝ := c₁ - (1 / 2 : ℝ) * θ ^ 2
    let K_log : ℝ := t * (|α| + 3 * C₀) ^ 2 + 3 * C₀ * t + |α| * (2 + t * R₀)
    |Real.exp (-(c₁ * t)) * x₀ ^ N - Real.exp (-(1 / 2 : ℝ) * θ ^ 2 * t)| ≤
      Real.exp (-(1 / 2 : ℝ) * θ ^ 2 * t) *
        (K_log * rv ^ 2 * Real.exp (K_log * rv ^ 2)) := by
  intro α K_log
  let u : ℝ := x₀ - 1
  have hu_le : |u| ≤ (|α| + 3 * C₀) * rv ^ 6 := by
    have hsplit : u = (x₀ - (1 + α * rv ^ 6)) + α * rv ^ 6 := by dsimp only [u]; ring
    have hr8 : rv ^ 8 ≤ rv ^ 6 := by
      calc rv ^ 8 = rv ^ 6 * rv ^ 2 := by ring
        _ ≤ rv ^ 6 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hr_pos.le hr_le1)
            (pow_nonneg hr_pos.le 6)
        _ = rv ^ 6 := mul_one _
    calc |u| = |(x₀ - (1 + α * rv ^ 6)) + α * rv ^ 6| := congrArg abs hsplit
      _ ≤ |x₀ - (1 + α * rv ^ 6)| + |α * rv ^ 6| := abs_add_le _ _
      _ ≤ 3 * C₀ * rv ^ 8 + |α| * rv ^ 6 := by
          rw [abs_mul, abs_of_pos (pow_pos hr_pos 6)]; linarith [hx0_err]
      _ ≤ 3 * C₀ * rv ^ 6 + |α| * rv ^ 6 := by
          nlinarith [mul_le_mul_of_nonneg_left hr8 (by positivity : 0 ≤ 3 * C₀)]
      _ = (|α| + 3 * C₀) * rv ^ 6 := by ring
  have hu_half : |u| ≤ 1 / 2 := by
    have hpos : 0 < 2 * (|α| + 3 * C₀) + 2 := by positivity
    have h1 : (|α| + 3 * C₀) * rv ≤ 1 / 2 := by
      have hm := mul_le_mul_of_nonneg_left hr_le_al hpos.le
      rw [mul_one_div_cancel hpos.ne'] at hm
      nlinarith
    have hr6 : rv ^ 6 ≤ rv := by
      calc rv ^ 6 = rv * rv ^ 5 := by ring
        _ ≤ rv * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hr_pos.le hr_le1) hr_pos.le
        _ = rv := mul_one _
    calc |u| ≤ (|α| + 3 * C₀) * rv ^ 6 := hu_le
      _ ≤ (|α| + 3 * C₀) * rv := mul_le_mul_of_nonneg_left hr6 (by positivity)
      _ ≤ 1 / 2 := h1
  have hx0_pos : 0 < x₀ := by
    have hlo : -(1 / 2 : ℝ) ≤ u := (abs_le.mp hu_half).1
    dsimp only [u] at hlo; linarith
  have hlog_err : |(N : ℝ) * Real.log x₀ - α * t| ≤ K_log * rv ^ 2 := by
    have hsplit : (N : ℝ) * Real.log x₀ - α * t =
        (N : ℝ) * (Real.log (1 + u) - u) +
        (N : ℝ) * (x₀ - (1 + α * rv ^ 6)) +
        α * ((N : ℝ) * rv ^ 6 - t) := by
      have hx : 1 + u = x₀ := by dsimp only [u]; ring
      rw [hx]; dsimp only [u]; ring
    have ht1 : |(N : ℝ) * (Real.log (1 + u) - u)| ≤ t * (|α| + 3 * C₀) ^ 2 * rv ^ 2 := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
      have hlog := abs_log_one_add_sub_le hu_half
      have hu2 : u ^ 2 ≤ (|α| + 3 * C₀) ^ 2 * rv ^ 12 := by
        rw [← sq_abs u]
        calc |u| ^ 2 ≤ ((|α| + 3 * C₀) * rv ^ 6) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg u) hu_le 2
          _ = (|α| + 3 * C₀) ^ 2 * rv ^ 12 := by ring
      have hr6 : rv ^ 6 ≤ rv ^ 2 := by
        calc rv ^ 6 = rv ^ 2 * rv ^ 4 := by ring
          _ ≤ rv ^ 2 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hr_pos.le hr_le1)
              (sq_nonneg _)
          _ = rv ^ 2 := mul_one _
      calc (N : ℝ) * |Real.log (1 + u) - u| ≤ (N : ℝ) * u ^ 2 :=
            mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg N)
        _ ≤ (t / rv ^ 6) * ((|α| + 3 * C₀) ^ 2 * rv ^ 12) :=
            mul_le_mul hN_le hu2 (sq_nonneg u) (by positivity)
        _ = t * (|α| + 3 * C₀) ^ 2 * rv ^ 6 := by field_simp [hr_pos.ne']
        _ ≤ t * (|α| + 3 * C₀) ^ 2 * rv ^ 2 :=
            mul_le_mul_of_nonneg_left hr6 (by positivity)
    have ht2 : |(N : ℝ) * (x₀ - (1 + α * rv ^ 6))| ≤ 3 * C₀ * t * rv ^ 2 := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
      calc (N : ℝ) * |x₀ - (1 + α * rv ^ 6)|
          ≤ (t / rv ^ 6) * (3 * C₀ * rv ^ 8) :=
            mul_le_mul hN_le hx0_err (abs_nonneg _) (by positivity)
        _ = 3 * C₀ * t * rv ^ 2 := by field_simp [hr_pos.ne']
    have ht3 : |α * ((N : ℝ) * rv ^ 6 - t)| ≤ |α| * (2 + t * R₀) * rv ^ 2 := by
      rw [abs_mul]
      calc |α| * |(N : ℝ) * rv ^ 6 - t| ≤ |α| * ((2 + t * R₀) * rv ^ 2) :=
            mul_le_mul_of_nonneg_left hNm_t (abs_nonneg α)
        _ = |α| * (2 + t * R₀) * rv ^ 2 := by ring
    rw [hsplit]
    have htri1 := abs_add_le ((N : ℝ) * (Real.log (1 + u) - u) +
      (N : ℝ) * (x₀ - (1 + α * rv ^ 6))) (α * ((N : ℝ) * rv ^ 6 - t))
    have htri2 := abs_add_le ((N : ℝ) * (Real.log (1 + u) - u))
      ((N : ℝ) * (x₀ - (1 + α * rv ^ 6)))
    dsimp only [K_log]; linarith
  have hxN : x₀ ^ N = Real.exp ((N : ℝ) * Real.log x₀) := by
    rw [Real.exp_nat_mul, Real.exp_log hx0_pos]
  have hfac : Real.exp (-(c₁ * t)) * x₀ ^ N - Real.exp (-(1 / 2 : ℝ) * θ ^ 2 * t) =
      Real.exp (-(1 / 2 : ℝ) * θ ^ 2 * t) *
        (Real.exp ((N : ℝ) * Real.log x₀ - α * t) - 1) := by
    rw [hxN, ← Real.exp_add, mul_sub, mul_one, ← Real.exp_add]
    congr 2; dsimp only [α]; ring
  rw [hfac, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
  have hK_log_nn : 0 ≤ K_log := by dsimp only [K_log]; positivity
  calc |Real.exp ((N : ℝ) * Real.log x₀ - α * t) - 1|
      ≤ |(N : ℝ) * Real.log x₀ - α * t| * Real.exp |(N : ℝ) * Real.log x₀ - α * t| :=
        abs_exp_sub_one_le _
    _ ≤ (K_log * rv ^ 2) * Real.exp (K_log * rv ^ 2) :=
        mul_le_mul hlog_err (Real.exp_le_exp.mpr hlog_err) (Real.exp_nonneg _) (by positivity)

/-- **Fourier-mode limit of the renormalized Feynman–Kac weight**: for any spatially-even
parabolic mollifier $\rho$, $t \ge 0$, and frequency $\theta \in \mathbb{R}$,
$\mathbb{E}[\cos(\theta B_t)\,\Phi_\varepsilon(t, B)] \to e^{-\theta^2 t / 2}$ as
$\varepsilon \downarrow 0$. -/
public theorem tendsto_integral_cos_mul_renormFactor {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsSpatiallyEvenMollifier 1 ρ) {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    Tendsto (fun ε ↦ ∫ om, Real.cos (θ * gluedWienerProcess t.toNNReal om) *
        renormFactor ρ ε t (gluedWienerPath om) ∂stdWienerInfinitePi)
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (-(1 / 2 : ℝ) * θ ^ 2 * t))) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · have heq : (fun ε ↦ ∫ om, Real.cos (θ * gluedWienerProcess (0 : ℝ).toNNReal om) *
        renormFactor ρ ε 0 (gluedWienerPath om) ∂stdWienerInfinitePi) = fun _ ↦ 1 :=
      funext fun ε ↦ by
        simp [renormFactor_apply, pathQuad_apply]
    rw [heq]; simp only [mul_zero, Real.exp_zero]; exact tendsto_const_nhds
  obtain ⟨R₀, M_K, hR₀, hM, hsupp, hbd, hper_bd⟩ := exists_mollCov_support_bound hρ.1
  have hsupp_m : ∀ τ : ℝ, ∀ y : Fin 1 → ℝ, R₀ ≤ |τ| ∨ R₀ ≤ |y 0| → mollCov ρ (τ, y) = 0 :=
    fun τ y h ↦ (hsupp τ y h).2
  have hsupp_t : ∀ τ : ℝ, ∀ y : Fin 1 → ℝ, R₀ ≤ |τ| → mollCov ρ (τ, y) = 0 :=
    fun τ y h ↦ (hsupp τ y (Or.inl h)).2
  obtain ⟨C₀, hC₀, hsingle⟩ := abs_single_block_sub_linear_le hρ.1 hR₀ hM hsupp_t hbd θ
  obtain ⟨C₁, hC₁, hstrip1⟩ :=
    abs_integral_renormFactor_sub_scaled_le hρ.1 hR₀ hM hsupp_m hbd hper_bd ht θ
  obtain ⟨C₂, hC₂, hstrip2⟩ := abs_integral_scaled_sub_blocks_le hρ.1 hR₀ hM hsupp_t hbd ht θ
  let α : ℝ := kpzC1 ρ - (1 / 2 : ℝ) * θ ^ 2
  let K_log : ℝ := t * (|α| + 3 * C₀) ^ 2 + 3 * C₀ * t + |α| * (2 + t * R₀)
  let r₀ : ℝ := min (min (1 / 2) (1 / (4 * R₀)))
    (min (1 / (2 * R₀ * M_K + 1)) (1 / (2 * (|α| + 3 * C₀) + 2)))
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; positivity
  let r : ℝ → ℝ := fun ε ↦ Real.sqrt (Real.sqrt ε)
  have hr_tend : Tendsto r (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : Continuous r := Real.continuous_sqrt.comp Real.continuous_sqrt
    have h0 : r 0 = 0 := by simp [r]
    have h1 := hcont.continuousAt (x := (0 : ℝ)) |>.tendsto
    rw [h0] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  let err : ℝ → ℝ := fun ε ↦
    C₁ * r ε ^ 4 + Real.exp (-(kpzC1 ρ * t)) * C₂ * (2 * r ε ^ 3 + 2 * r ε) +
    Real.exp (-(1 / 2 : ℝ) * θ ^ 2 * t) * (K_log * r ε ^ 2 * Real.exp (K_log * r ε ^ 2))
  have herr_tend : Tendsto err (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    let φ : ℝ → ℝ := fun s ↦
      C₁ * s ^ 4 + Real.exp (-(kpzC1 ρ * t)) * C₂ * (2 * s ^ 3 + 2 * s) +
      Real.exp (-(1 / 2 : ℝ) * θ ^ 2 * t) * (K_log * s ^ 2 * Real.exp (K_log * s ^ 2))
    have hcont : Continuous φ := by dsimp only [φ]; fun_prop
    have h0 : φ 0 = 0 := by simp [φ]
    have h1 := hcont.continuousAt (x := (0 : ℝ)) |>.tendsto
    rw [h0] at h1
    exact h1.comp hr_tend
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ herr_tend)
  have hmem : Ioo (0 : ℝ) (r₀ ^ 4) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (pow_pos hr₀_pos 4)
  refine Filter.mem_of_superset hmem fun ε hε ↦ ?_
  have hε_pos : 0 < ε := hε.1
  let rv : ℝ := r ε
  have hr_pos : 0 < rv := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hε_pos)
  have hr2 : rv ^ 2 = Real.sqrt ε := Real.sq_sqrt (Real.sqrt_nonneg ε)
  have hr4 : rv ^ 4 = ε := by
    have h4 : (4 : ℕ) = 2 * 2 := rfl
    rw [h4, pow_mul, hr2, Real.sq_sqrt hε_pos.le]
  have hr_lt : rv < r₀ := by
    by_contra hge; push Not at hge
    have h4 : r₀ ^ 4 ≤ rv ^ 4 := pow_le_pow_left₀ hr₀_pos.le hge 4
    linarith [hε.2, hr4]
  have hr_le_half : rv ≤ 1 / 2 :=
    hr_lt.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr_le1 : rv ≤ 1 := by linarith
  have hr_le_R : rv ≤ 1 / (4 * R₀) :=
    hr_lt.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr_le_MK : rv ≤ 1 / (2 * R₀ * M_K + 1) :=
    hr_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_le_al : rv ≤ 1 / (2 * (|α| + 3 * C₀) + 2) :=
    hr_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε_mem : ε ∈ Ioc (0 : ℝ) (min 1 (1 / (4 * R₀))) := by
    refine ⟨hε_pos, le_min (by rw [← hr4]; exact pow_le_one₀ hr_pos.le hr_le1) ?_⟩
    rw [← hr4]
    calc rv ^ 4 = rv * rv ^ 3 := by ring
      _ ≤ rv * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hr_pos.le hr_le1) hr_pos.le
      _ = rv := mul_one _
      _ ≤ 1 / (4 * R₀) := hr_le_R
  let M : ℝ := (rv ^ 2)⁻¹
  let L : ℝ := M + R₀
  let N : ℕ := Nat.floor (t / (ε ^ 2 * L))
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hsqrtM : Real.sqrt M = rv⁻¹ := by
    dsimp only [M]; rw [Real.sqrt_inv, Real.sqrt_sq hr_pos.le]
  have hMR : R₀ ≤ M := by
    dsimp only [M]
    rw [le_inv_comm₀ (by linarith) (sq_pos_of_pos hr_pos)]
    have h1 : rv ^ 2 ≤ rv := by nlinarith
    have h2 : 1 / (4 * R₀) ≤ R₀⁻¹ := by
      rw [one_div, inv_le_inv₀ (by linarith) (by linarith)]; linarith
    linarith
  have hL_pos : 0 < L := by dsimp only [L]; linarith
  have hL_le : L ≤ 2 * M := by dsimp only [L]; linarith
  have hsmall : ε * (2 * R₀ * M_K * M) ≤ 1 := by
    have heq : ε * (2 * R₀ * M_K * M) = 2 * R₀ * M_K * rv ^ 2 := by
      rw [← hr4]; dsimp only [M]; field_simp [hr_pos.ne']
    rw [heq]
    have h1 : 2 * R₀ * M_K * rv ^ 2 ≤ (2 * R₀ * M_K + 1) * rv := by
      have hsq : rv ^ 2 ≤ rv := by nlinarith
      nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * R₀ * M_K) hr_pos.le]
    have h2 : (2 * R₀ * M_K + 1) * rv ≤ 1 := by
      have hpos : 0 < 2 * R₀ * M_K + 1 := by positivity
      calc (2 * R₀ * M_K + 1) * rv ≤ (2 * R₀ * M_K + 1) * (1 / (2 * R₀ * M_K + 1)) :=
            mul_le_mul_of_nonneg_left hr_le_MK hpos.le
        _ = 1 := mul_one_div_cancel hpos.ne'
    linarith
  have hε2L_le : ε ^ 2 * L ≤ 2 * rv ^ 6 := by
    calc ε ^ 2 * L ≤ ε ^ 2 * (2 * M) := mul_le_mul_of_nonneg_left hL_le (sq_nonneg ε)
      _ = 2 * rv ^ 6 := by rw [← hr4]; dsimp only [M]; field_simp [hr_pos.ne']
  have hε2L_le1 : ε ^ 2 * L ≤ 1 := by
    have hr6 : rv ^ 6 ≤ 1 / 2 := by
      calc rv ^ 6 = rv * rv ^ 5 := by ring
        _ ≤ (1 / 2) * 1 := mul_le_mul hr_le_half (pow_le_one₀ hr_pos.le hr_le1)
            (pow_nonneg hr_pos.le 5) (by norm_num)
        _ = 1 / 2 := mul_one _
    linarith
  have hNL_le : (N : ℝ) * L ≤ t / ε ^ 2 := by
    have h1 : (N : ℝ) ≤ t / (ε ^ 2 * L) := Nat.floor_le (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 hL_pos.le
    refine h2.trans_eq ?_
    field_simp [hε_pos.ne', hL_pos.ne']
  have htail_le : t / ε ^ 2 - (N : ℝ) * L ≤ L := by
    have h1 : t / (ε ^ 2 * L) < (N : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : t / ε ^ 2 < ((N : ℝ) + 1) * L := by
      have hm := mul_lt_mul_of_pos_right h1 hL_pos
      have heq : t / (ε ^ 2 * L) * L = t / ε ^ 2 := by field_simp [hε_pos.ne', hL_pos.ne']
      linarith
    linarith
  have hN_le : (N : ℝ) ≤ t / rv ^ 6 := by
    have h1 : (N : ℝ) * M ≤ t / ε ^ 2 := by
      calc (N : ℝ) * M ≤ (N : ℝ) * L := mul_le_mul_of_nonneg_left (by dsimp only [L]; linarith)
            (Nat.cast_nonneg N)
        _ ≤ t / ε ^ 2 := hNL_le
    rw [le_div_iff₀ (pow_pos hr_pos 6)]
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_pos_of_pos hε_pos).le
    rw [mul_div_cancel₀ t (pow_ne_zero 2 hε_pos.ne')] at h2
    refine le_trans ?_ h2
    rw [← hr4]; dsimp only [M]; field_simp [hr_pos.ne']; exact le_rfl
  let x₀ : ℝ := ∫ om, Real.cos (θ * ε * gluedWienerProcess L.toNNReal om) *
    Real.exp (ε * kpzBlock ρ M (gluedWienerPath om)) ∂stdWienerInfinitePi
  have hx0_err : |x₀ - (1 + α * rv ^ 6)| ≤ 3 * C₀ * rv ^ 8 := by
    have h1 := hsingle hε_pos hMR hsmall
    have heq_main : (kpzC1 ρ - (1 / 2 : ℝ) * θ ^ 2) * ε ^ 2 * M = α * rv ^ 6 := by
      rw [← hr4]; dsimp only [α, M]; field_simp [hr_pos.ne']
    have heq_err : ε ^ 2 + ε ^ 3 * (Real.sqrt M) ^ 3 + ε ^ 4 * M ^ 2 =
        rv ^ 8 + rv ^ 9 + rv ^ 12 := by
      rw [← hr4, hsqrtM]; dsimp only [M]; field_simp [hr_pos.ne']
    rw [heq_main, heq_err] at h1
    have hr9 : rv ^ 9 ≤ rv ^ 8 := by
      calc rv ^ 9 = rv ^ 8 * rv := by ring
        _ ≤ rv ^ 8 * 1 := mul_le_mul_of_nonneg_left hr_le1 (pow_nonneg hr_pos.le 8)
        _ = rv ^ 8 := mul_one _
    have hr12 : rv ^ 12 ≤ rv ^ 8 := by
      calc rv ^ 12 = rv ^ 8 * rv ^ 4 := by ring
        _ ≤ rv ^ 8 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hr_pos.le hr_le1)
            (pow_nonneg hr_pos.le 8)
        _ = rv ^ 8 := mul_one _
    calc |x₀ - (1 + α * rv ^ 6)| ≤ C₀ * (rv ^ 8 + rv ^ 9 + rv ^ 12) := h1
      _ ≤ C₀ * (rv ^ 8 + rv ^ 8 + rv ^ 8) :=
          mul_le_mul_of_nonneg_left (by linarith) hC₀
      _ = 3 * C₀ * rv ^ 8 := by ring
  have hNm_t : |(N : ℝ) * rv ^ 6 - t| ≤ (2 + t * R₀) * rv ^ 2 := by
    have hsub1 : 0 ≤ t - (N : ℝ) * (ε ^ 2 * L) := by
      have h1 := mul_le_mul_of_nonneg_left hNL_le (sq_nonneg ε)
      rw [mul_div_cancel₀ t (pow_ne_zero 2 hε_pos.ne')] at h1; linarith
    have hsub2 : t - (N : ℝ) * (ε ^ 2 * L) ≤ ε ^ 2 * L := by
      have h1 := mul_le_mul_of_nonneg_left htail_le (sq_nonneg ε)
      rw [mul_sub, mul_div_cancel₀ t (pow_ne_zero 2 hε_pos.ne')] at h1; linarith
    have hdiff_eq : t - (N : ℝ) * rv ^ 6 =
        (t - (N : ℝ) * (ε ^ 2 * L)) + (N : ℝ) * ε ^ 2 * R₀ := by
      rw [← hr4]; dsimp only [L, M]; field_simp [hr_pos.ne']; ring
    have hNR : (N : ℝ) * ε ^ 2 * R₀ ≤ t * R₀ * rv ^ 2 := by
      calc (N : ℝ) * ε ^ 2 * R₀ ≤ (t / rv ^ 6) * rv ^ 8 * R₀ := by
            rw [← hr4]
            have h8 : (rv ^ 4) ^ 2 = rv ^ 8 := by ring
            rw [h8]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hN_le (pow_nonneg hr_pos.le 8)) (by linarith)
        _ = t * R₀ * rv ^ 2 := by field_simp [hr_pos.ne']
    have hr6 : rv ^ 6 ≤ rv ^ 2 := by
      calc rv ^ 6 = rv ^ 2 * rv ^ 4 := by ring
        _ ≤ rv ^ 2 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hr_pos.le hr_le1)
            (sq_nonneg _)
        _ = rv ^ 2 := mul_one _
    rw [abs_sub_comm, abs_of_nonneg (by rw [hdiff_eq]; positivity)]
    rw [hdiff_eq]; linarith
  have hpow_err := abs_exp_mul_pow_sub_exp_le ht (by linarith) hC₀ hr_pos hr_le1 hr_le_al
    hx0_err hN_le hNm_t
  -- Combine all 3 error terms via the triangle inequality
  have h1 := hstrip1 ε hε_mem
  have h2 := hstrip2 hε_pos hMR hNL_le htail_le hε2L_le1
  have hfact := integral_cos_blocks_eq_pow hρ hR₀ hMR hsupp_t (ε := ε) θ N
  dsimp only at h2 hfact
  rw [hfact] at h2
  have h2_scale : |Real.exp (-(kpzC1 ρ * t)) *
        (∫ om, Real.cos (θ * ε * gluedWienerProcess (t / ε ^ 2).toNNReal om) *
          Real.exp (ε * kpzBlock ρ (t / ε ^ 2) (gluedWienerPath om)) ∂stdWienerInfinitePi) -
        Real.exp (-(kpzC1 ρ * t)) * x₀ ^ N| ≤
      Real.exp (-(kpzC1 ρ * t)) * C₂ * (2 * rv ^ 3 + 2 * rv) := by
    rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hsq1 : ε * Real.sqrt L ≤ 2 * rv ^ 3 := by
      have hsqL : Real.sqrt L ≤ 2 * rv⁻¹ := by
        calc Real.sqrt L ≤ Real.sqrt (2 * M) := Real.sqrt_le_sqrt hL_le
          _ = Real.sqrt 2 * Real.sqrt M := Real.sqrt_mul (by norm_num) M
          _ ≤ 2 * rv⁻¹ := by
              rw [hsqrtM]
              exact mul_le_mul_of_nonneg_right
                (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) (inv_nonneg.mpr hr_pos.le)
      calc ε * Real.sqrt L ≤ rv ^ 4 * (2 * rv⁻¹) := by
            rw [← hr4]; exact mul_le_mul_of_nonneg_left hsqL (pow_nonneg hr_pos.le 4)
        _ = 2 * rv ^ 3 := by field_simp [hr_pos.ne']
    have hsq2 : Real.sqrt (L⁻¹ + ε ^ 2 * L) ≤ 2 * rv := by
      have hLinv : L⁻¹ ≤ rv ^ 2 := by
        calc L⁻¹ ≤ M⁻¹ := inv_anti₀ hM_pos (by dsimp only [L]; linarith)
          _ = rv ^ 2 := by dsimp only [M]; rw [inv_inv]
      have hr6 : 2 * rv ^ 6 ≤ 2 * rv ^ 2 := by
        calc 2 * rv ^ 6 = 2 * rv ^ 2 * rv ^ 4 := by ring
          _ ≤ 2 * rv ^ 2 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hr_pos.le hr_le1)
              (by positivity)
          _ = 2 * rv ^ 2 := mul_one _
      calc Real.sqrt (L⁻¹ + ε ^ 2 * L) ≤ Real.sqrt ((2 * rv) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [hε2L_le])
        _ = 2 * rv := Real.sqrt_sq (by positivity)
    calc Real.exp (-(kpzC1 ρ * t)) * _
        ≤ Real.exp (-(kpzC1 ρ * t)) * (C₂ * (ε * Real.sqrt L + Real.sqrt (L⁻¹ + ε ^ 2 * L))) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)
      _ ≤ Real.exp (-(kpzC1 ρ * t)) * (C₂ * (2 * rv ^ 3 + 2 * rv)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hsq1 hsq2) hC₂)
            (Real.exp_nonneg _)
      _ = Real.exp (-(kpzC1 ρ * t)) * C₂ * (2 * rv ^ 3 + 2 * rv) := by ring
  dsimp only [Set.mem_ofPred_eq]
  rw [Real.norm_eq_abs]
  have htri1 := abs_sub_le
    (∫ om, Real.cos (θ * gluedWienerProcess t.toNNReal om) *
      renormFactor ρ ε t (gluedWienerPath om) ∂stdWienerInfinitePi)
    (Real.exp (-(kpzC1 ρ * t)) *
      ∫ om, Real.cos (θ * ε * gluedWienerProcess (t / ε ^ 2).toNNReal om) *
        Real.exp (ε * kpzBlock ρ (t / ε ^ 2) (gluedWienerPath om)) ∂stdWienerInfinitePi)
    (Real.exp (-(1 / 2 : ℝ) * θ ^ 2 * t))
  have htri2 := abs_sub_le
    (Real.exp (-(kpzC1 ρ * t)) *
      ∫ om, Real.cos (θ * ε * gluedWienerProcess (t / ε ^ 2).toNNReal om) *
        Real.exp (ε * kpzBlock ρ (t / ε ^ 2) (gluedWienerPath om)) ∂stdWienerInfinitePi)
    (Real.exp (-(kpzC1 ρ * t)) * x₀ ^ N)
    (Real.exp (-(1 / 2 : ℝ) * θ ^ 2 * t))
  have h1' : |∫ om, Real.cos (θ * gluedWienerProcess t.toNNReal om) *
        renormFactor ρ ε t (gluedWienerPath om) ∂stdWienerInfinitePi -
      Real.exp (-(kpzC1 ρ * t)) *
        ∫ om, Real.cos (θ * ε * gluedWienerProcess (t / ε ^ 2).toNNReal om) *
          Real.exp (ε * kpzBlock ρ (t / ε ^ 2) (gluedWienerPath om)) ∂stdWienerInfinitePi| ≤
      C₁ * rv ^ 4 := by
    rw [hr4]; exact h1
  dsimp only [err]
  change _ ≤ C₁ * rv ^ 4 + Real.exp (-(kpzC1 ρ * t)) * C₂ * (2 * rv ^ 3 + 2 * rv) +
    Real.exp (-(1 / 2 : ℝ) * θ ^ 2 * t) * (K_log * rv ^ 2 * Real.exp (K_log * rv ^ 2))
  linarith only [htri1, htri2, h1', h2_scale, hpow_err]

/-- Single Fourier-mode convergence for `torusBM` weighted by `renormFactor`:
$\mathbb{E}[e^{2\pi i k (x + \sqrt{2} B_t)} \Phi_\varepsilon(t, B)] \to
e^{-4\pi^2 k^2 t} e^{2\pi i k x}$ as $\varepsilon \downarrow 0$. -/
private lemma tendsto_integral_fourier_mul_renormFactor {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsSpatiallyEvenMollifier 1 ρ) {t : ℝ} (ht : 0 ≤ t) (k : ℤ)
    (x : UnitAddTorus (Fin 1)) :
    Tendsto (fun ε ↦ ∫ om, (fourier k ((torusBM x t om) 0) : ℂ) *
        (renormFactor ρ ε t (gluedWienerPath om) : ℂ) ∂stdWienerInfinitePi)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) : ℂ) * (fourier k (x 0) : ℂ))) := by
  let θ : ℝ := 2 * Real.pi * Real.sqrt 2 * (k : ℝ)
  have hθ2 : -(1 / 2 : ℝ) * θ ^ 2 * t = -4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t := by
    dsimp only [θ]
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc -(1 / 2 : ℝ) * (2 * Real.pi * Real.sqrt 2 * (k : ℝ)) ^ 2 * t
        = -(1 / 2 : ℝ) * (4 * Real.pi ^ 2 * (Real.sqrt 2) ^ 2 * (k : ℝ) ^ 2) * t := by ring
      _ = -(1 / 2 : ℝ) * (4 * Real.pi ^ 2 * 2 * (k : ℝ) ^ 2) * t := by rw [h2]
      _ = -4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t := by ring
  obtain ⟨_, _, hL1⟩ := exists_uniform_Lp_renormFactor hρ.1 ht 1
  have hlim_real := tendsto_integral_cos_mul_renormFactor hρ ht θ
  rw [hθ2] at hlim_real
  have hlim_c : Tendsto (fun ε ↦ ((∫ om, Real.cos (θ * gluedWienerProcess t.toNNReal om) *
        renormFactor ρ ε t (gluedWienerPath om) ∂stdWienerInfinitePi : ℝ) : ℂ) *
      (fourier k (x 0) : ℂ)) (𝓝[>] (0 : ℝ))
      (𝓝 ((Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) : ℂ) * (fourier k (x 0) : ℂ))) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_real).mul tendsto_const_nhds
  refine hlim_c.congr' (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun ε hε ↦ ?_)
  have hε1 : ε ∈ Ioc (0 : ℝ) 1 := ⟨hε.1, hε.2.le⟩
  obtain ⟨hi1, _⟩ := hL1 ε hε1 t ⟨ht, le_rfl⟩
  have hphi_i : Integrable (fun om ↦ renormFactor ρ ε t (gluedWienerPath om))
      stdWienerInfinitePi := by simpa only [pow_one] using hi1
  have hpt : ∀ om, (fourier k ((torusBM x t om) 0) : ℂ) *
        (renormFactor ρ ε t (gluedWienerPath om) : ℂ) =
      (fourier k (x 0) : ℂ) *
        (Complex.exp (Complex.I * ((θ * gluedWienerProcess t.toNNReal om : ℝ) : ℂ)) *
          (renormFactor ρ ε t (gluedWienerPath om) : ℂ)) := fun om ↦ by
    have hbm : (fourier k ((torusBM x t om) 0) : ℂ) =
        (fourier k (x 0) : ℂ) *
          Complex.exp (Complex.I * ((θ * gluedWienerProcess t.toNNReal om : ℝ) : ℂ)) := by
      rw [torusBM_apply]
      rw [Pi.add_apply, torusQuotient_apply, fourier_apply_add, fourier_coe_apply]
      congr 2; push_cast [θ]; ring
    rw [hbm, mul_assoc]
  have hinner_i : Integrable (fun om ↦
      Complex.exp (Complex.I * ((θ * gluedWienerProcess t.toNNReal om : ℝ) : ℂ)) *
        (renormFactor ρ ε t (gluedWienerPath om) : ℂ)) stdWienerInfinitePi := by
    refine hphi_i.mono'
      (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)))).measurable.comp
          (measurable_gluedWienerProcess t.toNNReal)).mul
        (Complex.continuous_ofReal.measurable.comp
          ((continuous_renormFactor hρ.1 ε ht).measurable.comp
            measurable_gluedWienerPath))).aestronglyMeasurable
      (.of_forall fun om ↦ by
        have hp : 0 < renormFactor ρ ε t (gluedWienerPath om) := by
          rw [renormFactor_apply]; exact Real.exp_pos _
        rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real,
          Real.norm_of_nonneg hp.le])
  have hinner_eq : ∫ om,
        Complex.exp (Complex.I * ((θ * gluedWienerProcess t.toNNReal om : ℝ) : ℂ)) *
        (renormFactor ρ ε t (gluedWienerPath om) : ℂ) ∂stdWienerInfinitePi =
      ((∫ om, Real.cos (θ * gluedWienerProcess t.toNNReal om) *
        renormFactor ρ ε t (gluedWienerPath om) ∂stdWienerInfinitePi : ℝ) : ℂ) := by
    have hre_pt : ∀ om,
        (Complex.exp (Complex.I * ((θ * gluedWienerProcess t.toNNReal om : ℝ) : ℂ)) *
          (renormFactor ρ ε t (gluedWienerPath om) : ℂ)).re =
        Real.cos (θ * gluedWienerProcess t.toNNReal om) *
          renormFactor ρ ε t (gluedWienerPath om) := fun om ↦ by
      rw [mul_comm Complex.I, Complex.exp_mul_I, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, Complex.add_re, Complex.cos_ofReal_re,
        Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im,
        Complex.I_im, mul_one, sub_self, add_zero]
    have him_pt : ∀ om,
        (Complex.exp (Complex.I * ((θ * gluedWienerProcess t.toNNReal om : ℝ) : ℂ)) *
          (renormFactor ρ ε t (gluedWienerPath om) : ℂ)).im =
        Real.sin (θ * gluedWienerProcess t.toNNReal om) *
          renormFactor ρ ε t (gluedWienerPath om) := fun om ↦ by
      rw [mul_comm Complex.I, Complex.exp_mul_I, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, zero_add, Complex.add_im, Complex.cos_ofReal_im, zero_add,
        Complex.mul_im, Complex.sin_ofReal_re, Complex.I_im, mul_one, Complex.sin_ofReal_im,
        Complex.I_re, mul_zero, add_zero]
    apply Complex.ext
    · rw [Complex.ofReal_re]
      simpa only [Complex.reCLM_apply, hre_pt] using
        (Complex.reCLM.integral_comp_comm hinner_i).symm
    · rw [Complex.ofReal_im]
      have him_eq : (∫ om,
            Complex.exp (Complex.I * ((θ * gluedWienerProcess t.toNNReal om : ℝ) : ℂ)) *
            (renormFactor ρ ε t (gluedWienerPath om) : ℂ) ∂stdWienerInfinitePi).im =
          ∫ om, Real.sin (θ * gluedWienerProcess t.toNNReal om) *
            renormFactor ρ ε t (gluedWienerPath om) ∂stdWienerInfinitePi := by
        simpa only [Complex.imCLM_apply, him_pt] using
          (Complex.imCLM.integral_comp_comm hinner_i).symm
      rw [him_eq]
      exact integral_sin_mul_renormFactor_eq_zero hρ ε ht θ
  dsimp only [Set.mem_ofPred_eq]
  simp_rw [hpt]
  rw [integral_const_mul, hinner_eq, mul_comm]

/-- **Weak convergence of the renormalized Feynman–Kac weight**: for every spatially-even
parabolic mollifier $\rho$, $t \ge 0$, continuous $f \in C(\mathbb{T}^1, \mathbb{R})$, and
$x \in \mathbb{T}^1$,
$\mathbb{E}[f(\mathrm{torusBM}\,x\,t)\,\Phi_\varepsilon(t, B)] \to (P_t f)(x)$ as
$\varepsilon \downarrow 0$. -/
public theorem tendsto_integral_continuous_mul_renormFactor {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsSpatiallyEvenMollifier 1 ρ) {t : ℝ} (ht : 0 ≤ t)
    {f : UnitAddTorus (Fin 1) → ℝ} (hf : Continuous f) (x : UnitAddTorus (Fin 1)) :
    Tendsto (fun ε ↦ ∫ om, f (torusBM x t om) *
        renormFactor ρ ε t (gluedWienerPath om) ∂stdWienerInfinitePi)
      (𝓝[>] (0 : ℝ)) (𝓝 (torusHeatFlow1D f t x)) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · have heq : (fun ε ↦ ∫ om, f (torusBM x 0 om) *
        renormFactor ρ ε 0 (gluedWienerPath om) ∂stdWienerInfinitePi) = fun _ ↦ f x :=
      funext fun ε ↦ by
        simp_rw [torusBM_zero]
        simp [renormFactor_apply, pathQuad_apply]
    rw [heq, torusHeatFlow1D_of_nonpos f le_rfl x]
    exact tendsto_const_nhds
  obtain ⟨C₁, hC₁, hL1⟩ := exists_uniform_Lp_renormFactor hρ.1 ht 1
  obtain ⟨M_f, hM_f⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hM_f_nn : 0 ≤ M_f := (norm_nonneg (f 0)).trans (hM_f 0 (mem_univ 0))
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let η : ℝ := δ / (4 * C₁ + 5)
  have hη : 0 < η := by dsimp only [η]; positivity
  -- Step 1: pick `s > 0` with `‖P_s f - f‖_∞ < η`
  have h_unif := torusHeatFlow1D_tendsto_uniform hf hη
  have h_ex : ∃ s : ℝ, 0 < s ∧ ∀ y : UnitAddTorus (Fin 1), |torusHeatFlow1D f s y - f y| < η := by
    have hmem := Filter.inter_mem h_unif self_mem_nhdsWithin
    obtain ⟨s, hs1, hs2⟩ := (nhdsWithin_Ioi_neBot le_rfl).nonempty_of_mem hmem
    exact ⟨s, hs2, hs1⟩
  obtain ⟨s, hs_pos, hs_close⟩ := h_ex
  -- Step 2: truncate the Fourier series of `P_s f` to a finite set `F : Finset ℤ`
  let a : ℤ → ℂ := fun k ↦ ∫ z : UnitAddTorus (Fin 1), (f z : ℂ) * (fourier (-k) (z 0) : ℂ)
  have ha_bd : ∀ k : ℤ, ‖a k‖ ≤ M_f := fun k ↦ by
    dsimp only [a]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hint : Integrable (fun z : UnitAddTorus (Fin 1) ↦ ‖(f z : ℂ) * (fourier (-k) (z 0) : ℂ)‖)
        volume :=
      Continuous.integrable_of_hasCompactSupport (by fun_prop)
        (HasCompactSupport.of_compactSpace _)
    calc ∫ z : UnitAddTorus (Fin 1), ‖(f z : ℂ) * (fourier (-k) (z 0) : ℂ)‖
        ≤ ∫ _ : UnitAddTorus (Fin 1), M_f := integral_mono hint (integrable_const M_f) fun z ↦ by
          rw [norm_mul, Complex.norm_real, fourier_apply, Circle.norm_coe, mul_one]
          exact hM_f z (mem_univ z)
      _ = M_f := by rw [integral_const, probReal_univ, one_smul]
  have hsum_dom : Summable fun k : ℤ ↦ M_f * Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * s) := by
    have h0 := summable_exp_heat1D_poly hs_pos 0
    simpa only [pow_zero, one_mul] using h0.mul_left M_f
  have hhas := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hsum_dom.hasSum η hη)
  obtain ⟨F, hF⟩ := hhas
  have htail_lt : (∑' k : ℤ, M_f * Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * s)) -
      ∑ k ∈ F, M_f * Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * s) < η := by
    have h1 := hF F le_rfl
    rw [Real.dist_eq, abs_sub_comm] at h1
    exact (le_abs_self _).trans_lt h1
  -- Define finite trigonometric polynomial `P` approximating `P_s f` uniformly within `η`
  let c : ℤ → ℂ := fun k ↦ a k * (Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * s) : ℂ)
  let P : UnitAddTorus (Fin 1) → ℝ := fun y ↦ (∑ k ∈ F, c k * (fourier k (y 0) : ℂ)).re
  have hP_cont : Continuous P := by
    dsimp only [P]
    refine Complex.continuous_re.comp (continuous_finsetSum _ fun k _ ↦ ?_)
    exact continuous_const.mul ((fourier k).continuous.comp (continuous_apply 0))
  have hP_close : ∀ y : UnitAddTorus (Fin 1), |P y - f y| ≤ 2 * η := fun y ↦ by
    have hf_int : Integrable f volume :=
      hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hPs_eq : torusHeatFlow1D f s y = (∑' k : ℤ, c k * (fourier k (y 0) : ℂ)).re :=
      torusHeatFlow1D_fourier_eq hf_int hs_pos y
    have hterm_norm : ∀ k : ℤ, ‖c k * (fourier k (y 0) : ℂ)‖ ≤
        M_f * Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * s) := fun k ↦ by
      dsimp only [c]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        fourier_apply, Circle.norm_coe, mul_one]
      exact mul_le_mul_of_nonneg_right (ha_bd k) (Real.exp_nonneg _)
    have hsum_y : Summable fun k : ℤ ↦ c k * (fourier k (y 0) : ℂ) :=
      Summable.of_norm_bounded hsum_dom hterm_norm
    have hP_Ps : |P y - torusHeatFlow1D f s y| ≤ η := by
      rw [hPs_eq]
      dsimp only [P]
      rw [← Complex.sub_re]
      refine (Complex.abs_re_le_norm _).trans ?_
      have hdiff : (∑ k ∈ F, c k * (fourier k (y 0) : ℂ)) -
            ∑' k : ℤ, c k * (fourier k (y 0) : ℂ) =
          -(∑' k : ℤ, if k ∈ F then (0 : ℂ) else c k * (fourier k (y 0) : ℂ)) := by
        have hsum_split : (∑' k : ℤ, c k * (fourier k (y 0) : ℂ)) =
            (∑ k ∈ F, c k * (fourier k (y 0) : ℂ)) +
              ∑' k : ℤ, if k ∈ F then (0 : ℂ) else c k * (fourier k (y 0) : ℂ) := by
          have h1 : (fun k : ℤ ↦ c k * (fourier k (y 0) : ℂ)) =
              fun k ↦ (if k ∈ F then c k * (fourier k (y 0) : ℂ) else 0) +
                (if k ∈ F then 0 else c k * (fourier k (y 0) : ℂ)) := funext fun k ↦ by
            by_cases hk : k ∈ F <;> simp [hk]
          have hs1 : Summable fun k : ℤ ↦ if k ∈ F then c k * (fourier k (y 0) : ℂ) else 0 :=
            summable_of_ne_finset_zero (s := F) fun k hk ↦ by simp [hk]
          have hs2 : Summable fun k : ℤ ↦ if k ∈ F then (0 : ℂ) else c k * (fourier k (y 0) : ℂ) :=
            Summable.of_norm_bounded hsum_dom fun k ↦ by
              by_cases hk : k ∈ F
              · simp only [hk, ↓reduceIte, norm_zero]; positivity
              · simp only [hk, ↓reduceIte]; exact hterm_norm k
          have hts1 : (∑' k : ℤ, if k ∈ F then c k * (fourier k (y 0) : ℂ) else 0) =
              ∑ k ∈ F, c k * (fourier k (y 0) : ℂ) := by
            rw [tsum_eq_sum (s := F) fun k hk ↦ by simp [hk]]
            exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
          conv_lhs => rw [h1]
          rw [hs1.tsum_add hs2, hts1]
        rw [hsum_split]; ring
      rw [hdiff, norm_neg]
      have hs2 : Summable fun k : ℤ ↦ if k ∈ F then (0 : ℝ) else
          M_f * Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * s) :=
        Summable.of_nonneg_of_le
          (fun k ↦ by
            by_cases hk : k ∈ F
            · simp only [hk, ↓reduceIte]; exact le_rfl
            · simp only [hk, ↓reduceIte]; positivity)
          (fun k ↦ by
            by_cases hk : k ∈ F
            · simp only [hk, ↓reduceIte]; positivity
            · simp only [hk, ↓reduceIte]; exact le_rfl) hsum_dom
      have htsum_eq : (∑' k : ℤ, if k ∈ F then (0 : ℝ) else
            M_f * Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * s)) =
          (∑' k : ℤ, M_f * Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * s)) -
            ∑ k ∈ F, M_f * Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * s) := by
        have h1 : (fun k : ℤ ↦ M_f * Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * s)) =
            fun k ↦ (if k ∈ F then M_f * Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * s) else 0) +
              (if k ∈ F then 0 else M_f * Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * s)) :=
          funext fun k ↦ by by_cases hk : k ∈ F <;> simp [hk]
        have hs1 : Summable fun k : ℤ ↦
            if k ∈ F then M_f * Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * s) else 0 :=
          summable_of_ne_finset_zero (s := F) fun k hk ↦ by simp [hk]
        have hts1 : (∑' k : ℤ, if k ∈ F then
              M_f * Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * s) else 0) =
            ∑ k ∈ F, M_f * Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * s) := by
          rw [tsum_eq_sum (s := F) fun k hk ↦ by simp [hk]]
          exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
        have htot : (∑' k : ℤ, M_f * Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * s)) =
            (∑ k ∈ F, M_f * Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * s)) +
              ∑' k : ℤ, if k ∈ F then (0 : ℝ) else
                M_f * Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * s) := by
          conv_lhs => rw [h1]
          rw [hs1.tsum_add hs2, hts1]
        linarith
      have hnorm_sum : Summable fun k : ℤ ↦
          ‖if k ∈ F then (0 : ℂ) else c k * (fourier k (y 0) : ℂ)‖ :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun k ↦ by
            by_cases hk : k ∈ F
            · simp only [hk, ↓reduceIte, norm_zero]; positivity
            · simp only [hk, ↓reduceIte]; exact hterm_norm k) hsum_dom
      calc ‖∑' k : ℤ, if k ∈ F then (0 : ℂ) else c k * (fourier k (y 0) : ℂ)‖
          ≤ ∑' k : ℤ, ‖if k ∈ F then (0 : ℂ) else c k * (fourier k (y 0) : ℂ)‖ :=
            norm_tsum_le_tsum_norm hnorm_sum
        _ ≤ ∑' k : ℤ, if k ∈ F then (0 : ℝ) else
              M_f * Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * s) :=
            Summable.tsum_le_tsum (fun k ↦ by
              by_cases hk : k ∈ F
              · simp only [hk, ↓reduceIte, norm_zero, le_rfl]
              · simp only [hk, ↓reduceIte]; exact hterm_norm k)
              hnorm_sum hs2
        _ = (∑' k : ℤ, M_f * Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * s)) -
              ∑ k ∈ F, M_f * Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * s) := htsum_eq
        _ ≤ η := htail_lt.le
    calc |P y - f y| ≤ |P y - torusHeatFlow1D f s y| + |torusHeatFlow1D f s y - f y| :=
          abs_sub_le _ _ _
      _ ≤ η + η := add_le_add hP_Ps (hs_close y).le
      _ = 2 * η := by ring
  -- Step 3: exact heat flow value and convergence for the finite trigonometric polynomial `P`
  have hPt_P : torusHeatFlow1D P t x =
      (∑ k ∈ F, c k * ((Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) : ℂ) *
        (fourier k (x 0) : ℂ))).re := by
    rw [torusHeatFlow1D_of_pos P ht_pos x]
    have hpt_y : ∀ y : UnitAddTorus (Fin 1),
        torusHeatKernel1D t (x - y) * P y =
          (∑ k ∈ F, c k * ((torusHeatKernel1D t (x - y) : ℂ) * (fourier k (y 0) : ℂ))).re :=
      fun y ↦ by
        dsimp only [P]
        have h1 : (torusHeatKernel1D t (x - y) : ℂ) * (∑ k ∈ F, c k * (fourier k (y 0) : ℂ)) =
            ∑ k ∈ F, c k * ((torusHeatKernel1D t (x - y) : ℂ) * (fourier k (y 0) : ℂ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [← h1, Complex.re_ofReal_mul]
    simp_rw [hpt_y]
    have hint_k : ∀ k : ℤ, Integrable (fun y : UnitAddTorus (Fin 1) ↦
        c k * ((torusHeatKernel1D t (x - y) : ℂ) * (fourier k (y 0) : ℂ))) volume := fun k ↦
      (Continuous.integrable_of_hasCompactSupport (by
        refine continuous_const.mul ((Complex.continuous_ofReal.comp
          ((continuous_torusHeatKernel1D ht_pos).comp (continuous_const.sub continuous_id))).mul
          ((fourier k).continuous.comp (continuous_apply 0))))
        (HasCompactSupport.of_compactSpace _))
    have hint_sum : Integrable (fun y : UnitAddTorus (Fin 1) ↦
        ∑ k ∈ F, c k * ((torusHeatKernel1D t (x - y) : ℂ) * (fourier k (y 0) : ℂ))) volume :=
      integrable_finsetSum _ fun k _ ↦ hint_k k
    have hcomm := Complex.reCLM.integral_comp_comm hint_sum
    have hre_eq : ∫ y : UnitAddTorus (Fin 1),
          (∑ k ∈ F, c k * ((torusHeatKernel1D t (x - y) : ℂ) * (fourier k (y 0) : ℂ))).re =
        (∫ y : UnitAddTorus (Fin 1),
          ∑ k ∈ F, c k * ((torusHeatKernel1D t (x - y) : ℂ) * (fourier k (y 0) : ℂ))).re :=
      hcomm
    rw [hre_eq, integral_finsetSum _ fun k _ ↦ hint_k k]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, integral_torusHeatKernel1D_mul_fourier ht_pos k x]
  have hP_tend : Tendsto (fun ε ↦ ∫ om, P (torusBM x t om) *
        renormFactor ρ ε t (gluedWienerPath om) ∂stdWienerInfinitePi)
      (𝓝[>] (0 : ℝ)) (𝓝 (torusHeatFlow1D P t x)) := by
    have hsum_tend : Tendsto (fun ε ↦ (∑ k ∈ F, c k *
          ∫ om, (fourier k ((torusBM x t om) 0) : ℂ) *
            (renormFactor ρ ε t (gluedWienerPath om) : ℂ) ∂stdWienerInfinitePi).re)
        (𝓝[>] (0 : ℝ))
        (𝓝 (∑ k ∈ F, c k * ((Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) : ℂ) *
          (fourier k (x 0) : ℂ))).re) := by
      refine Complex.continuous_re.continuousAt.tendsto.comp ?_
      refine tendsto_finsetSum F fun k _ ↦ ?_
      exact tendsto_const_nhds.mul (tendsto_integral_fourier_mul_renormFactor hρ ht k x)
    rw [hPt_P]
    refine hsum_tend.congr' (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun ε hε ↦ ?_)
    dsimp only [Set.mem_ofPred_eq]
    obtain ⟨hi1, _⟩ := hL1 ε ⟨hε.1, hε.2.le⟩ t ⟨ht, le_rfl⟩
    have hphi_i : Integrable (fun om ↦ renormFactor ρ ε t (gluedWienerPath om))
        stdWienerInfinitePi := by simpa only [pow_one] using hi1
    have hint_k : ∀ k : ℤ, Integrable (fun om ↦
        c k * ((fourier k ((torusBM x t om) 0) : ℂ) *
          (renormFactor ρ ε t (gluedWienerPath om) : ℂ))) stdWienerInfinitePi := fun k ↦ by
      have hf_c : Continuous fun y : UnitAddTorus (Fin 1) ↦ (fourier k (y 0) : ℂ) :=
        (fourier k).continuous.comp (continuous_apply (0 : Fin 1))
      refine (hphi_i.const_mul ‖c k‖).mono'
        (measurable_const.mul ((hf_c.measurable.comp (measurable_torusBM x t)).mul
          (Complex.continuous_ofReal.measurable.comp
            ((continuous_renormFactor hρ.1 ε ht).measurable.comp
              measurable_gluedWienerPath)))).aestronglyMeasurable
        (.of_forall fun om ↦ by
          have hp : 0 < renormFactor ρ ε t (gluedWienerPath om) := by
            rw [renormFactor_apply]; exact Real.exp_pos _
          rw [norm_mul, norm_mul (fourier k ((torusBM x t om) 0) : ℂ), fourier_apply,
            Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_of_nonneg hp.le])
    have hint_sum : Integrable (fun om ↦
        ∑ k ∈ F, c k * ((fourier k ((torusBM x t om) 0) : ℂ) *
          (renormFactor ρ ε t (gluedWienerPath om) : ℂ))) stdWienerInfinitePi :=
      integrable_finsetSum _ fun k _ ↦ hint_k k
    have hcomm := Complex.reCLM.integral_comp_comm hint_sum
    have hpt_om : ∀ om, (∑ k ∈ F, c k * ((fourier k ((torusBM x t om) 0) : ℂ) *
          (renormFactor ρ ε t (gluedWienerPath om) : ℂ))).re =
        P (torusBM x t om) * renormFactor ρ ε t (gluedWienerPath om) := fun om ↦ by
      dsimp only [P]
      have h1 : (∑ k ∈ F, c k * ((fourier k ((torusBM x t om) 0) : ℂ) *
            (renormFactor ρ ε t (gluedWienerPath om) : ℂ))) =
          (renormFactor ρ ε t (gluedWienerPath om) : ℂ) *
            (∑ k ∈ F, c k * (fourier k ((torusBM x t om) 0) : ℂ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [h1, Complex.re_ofReal_mul, mul_comm]
    have hsum_eq : (∑ k ∈ F, c k *
          ∫ om, (fourier k ((torusBM x t om) 0) : ℂ) *
            (renormFactor ρ ε t (gluedWienerPath om) : ℂ) ∂stdWienerInfinitePi) =
        ∫ om, ∑ k ∈ F, c k * ((fourier k ((torusBM x t om) 0) : ℂ) *
          (renormFactor ρ ε t (gluedWienerPath om) : ℂ)) ∂stdWienerInfinitePi := by
      rw [integral_finsetSum _ fun k _ ↦ hint_k k]
      refine Finset.sum_congr rfl fun k _ ↦ (integral_const_mul _ _).symm
    rw [hsum_eq]
    simpa only [Complex.reCLM_apply, hpt_om] using hcomm.symm
  -- Step 4: combine `P`-approximation with `hP_tend`
  have hP_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |∫ om, P (torusBM x t om) * renormFactor ρ ε t (gluedWienerPath om) ∂stdWienerInfinitePi -
        torusHeatFlow1D P t x| < η := by
    rw [Metric.tendsto_nhds] at hP_tend
    simpa only [Real.dist_eq] using hP_tend η hη
  refine Filter.mem_of_superset (Filter.inter_mem (Ioo_mem_nhdsGT zero_lt_one) hP_ev)
    fun ε ⟨hε, hεP⟩ ↦ ?_
  dsimp only [Set.mem_ofPred_eq] at hεP ⊢
  obtain ⟨hi1, hbd1⟩ := hL1 ε ⟨hε.1, hε.2.le⟩ t ⟨ht, le_rfl⟩
  have hphi_i : Integrable (fun om ↦ renormFactor ρ ε t (gluedWienerPath om))
      stdWienerInfinitePi := by simpa only [pow_one] using hi1
  have hphi_bd : ∫ om, renormFactor ρ ε t (gluedWienerPath om) ∂stdWienerInfinitePi ≤ C₁ := by
    simpa only [pow_one] using hbd1
  obtain ⟨M_P, hM_P⟩ := isCompact_univ.exists_bound_of_continuousOn hP_cont.continuousOn
  have hf_phi_i : Integrable (fun om ↦ f (torusBM x t om) *
      renormFactor ρ ε t (gluedWienerPath om)) stdWienerInfinitePi :=
    (hphi_i.const_mul M_f).mono'
      ((hf.measurable.comp (measurable_torusBM x t)).mul
        ((continuous_renormFactor hρ.1 ε ht).measurable.comp
          measurable_gluedWienerPath)).aestronglyMeasurable
      (.of_forall fun om ↦ by
        have hp : 0 < renormFactor ρ ε t (gluedWienerPath om) := by
          rw [renormFactor_apply]; exact Real.exp_pos _
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp]
        exact mul_le_mul_of_nonneg_right (hM_f _ (mem_univ _)) hp.le)
  have hP_phi_i : Integrable (fun om ↦ P (torusBM x t om) *
      renormFactor ρ ε t (gluedWienerPath om)) stdWienerInfinitePi :=
    (hphi_i.const_mul M_P).mono'
      ((hP_cont.measurable.comp (measurable_torusBM x t)).mul
        ((continuous_renormFactor hρ.1 ε ht).measurable.comp
          measurable_gluedWienerPath)).aestronglyMeasurable
      (.of_forall fun om ↦ by
        have hp : 0 < renormFactor ρ ε t (gluedWienerPath om) := by
          rw [renormFactor_apply]; exact Real.exp_pos _
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp]
        exact mul_le_mul_of_nonneg_right (hM_P _ (mem_univ _)) hp.le)
  have herr_fP : |(∫ om, f (torusBM x t om) * renormFactor ρ ε t (gluedWienerPath om)
        ∂stdWienerInfinitePi) -
      ∫ om, P (torusBM x t om) * renormFactor ρ ε t (gluedWienerPath om)
        ∂stdWienerInfinitePi| ≤ 2 * η * C₁ := by
    rw [← integral_sub hf_phi_i hP_phi_i, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ om, ‖f (torusBM x t om) * renormFactor ρ ε t (gluedWienerPath om) -
            P (torusBM x t om) * renormFactor ρ ε t (gluedWienerPath om)‖ ∂stdWienerInfinitePi
        ≤ ∫ om, (2 * η) * renormFactor ρ ε t (gluedWienerPath om) ∂stdWienerInfinitePi :=
          integral_mono (hf_phi_i.sub hP_phi_i).norm (hphi_i.const_mul (2 * η)) fun om ↦ by
            have hp : 0 < renormFactor ρ ε t (gluedWienerPath om) := by
              rw [renormFactor_apply]; exact Real.exp_pos _
            dsimp only [Pi.sub_apply]
            rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_pos hp, abs_sub_comm]
            exact mul_le_mul_of_nonneg_right (hP_close _) hp.le
      _ = (2 * η) * ∫ om, renormFactor ρ ε t (gluedWienerPath om) ∂stdWienerInfinitePi :=
          integral_const_mul _ _
      _ ≤ 2 * η * C₁ := mul_le_mul_of_nonneg_left hphi_bd (by positivity)
  have herr_flow : |torusHeatFlow1D P t x - torusHeatFlow1D f t x| ≤ 2 * η := by
    rw [← integral_torusBM_eq_torusHeatFlow1D ht hP_cont x,
      ← integral_torusBM_eq_torusHeatFlow1D ht hf x]
    have hP_bm : Integrable (fun om ↦ P (torusBM x t om)) stdWienerInfinitePi :=
      Integrable.of_bound (hP_cont.measurable.comp (measurable_torusBM x t)).aestronglyMeasurable
        M_P (.of_forall fun om ↦ hM_P _ (mem_univ _))
    have hf_bm : Integrable (fun om ↦ f (torusBM x t om)) stdWienerInfinitePi :=
      Integrable.of_bound (hf.measurable.comp (measurable_torusBM x t)).aestronglyMeasurable
        M_f (.of_forall fun om ↦ hM_f _ (mem_univ _))
    rw [← integral_sub hP_bm hf_bm, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ om, ‖P (torusBM x t om) - f (torusBM x t om)‖ ∂stdWienerInfinitePi
        ≤ ∫ _ : ℕ → C(unitInterval, ℝ), 2 * η ∂stdWienerInfinitePi :=
          integral_mono (hP_bm.sub hf_bm).norm (integrable_const _) fun om ↦ by
            dsimp only [Pi.sub_apply]; rw [Real.norm_eq_abs]; exact hP_close _
      _ = 2 * η := by rw [integral_const, probReal_univ, one_smul]
  rw [Real.dist_eq]
  have htri1 := abs_sub_le
    (∫ om, f (torusBM x t om) * renormFactor ρ ε t (gluedWienerPath om) ∂stdWienerInfinitePi)
    (∫ om, P (torusBM x t om) * renormFactor ρ ε t (gluedWienerPath om) ∂stdWienerInfinitePi)
    (torusHeatFlow1D f t x)
  have htri2 := abs_sub_le
    (∫ om, P (torusBM x t om) * renormFactor ρ ε t (gluedWienerPath om) ∂stdWienerInfinitePi)
    (torusHeatFlow1D P t x)
    (torusHeatFlow1D f t x)
  have hδ_eq : (4 * C₁ + 5) * η = δ := by
    dsimp only [η]; exact mul_div_cancel₀ δ (by positivity)
  nlinarith

end WeakConvergence

end ProbabilityTheory.KpzColeHopf
