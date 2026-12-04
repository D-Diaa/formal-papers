module

public import PaperLib.Probability.RandomMatrixUniversality.BeyDysonStep

/-!
# De Giorgi `L² → L^∞` Iteration Along the Discrete Dyson Semigroup

This module proves the unified high-probability two-phase De Giorgi `L² → L^∞` level-set
iteration theorem along the discrete-time nonlocal Dyson parabolic semigroup (`dysonChain` and
`dysonProp`), proved under standard Lean axioms.

Given a bulk margin `κ' ∈ (0, 1 / 2)`, weighted `L¹` cap constant `C_E1 ≥ 0`, initial
`L^∞_t L²_x` cap constant `C_S0 > 0`, rigidity-deficit exponent `α ∈ (0, 1 / 3)`, and
stretched-exponential tail exponent `β ∈ (0, 1 - 3 * α)`, any nonnegative solution `v` bounded
by `M_v` on a good trajectory satisfying the parabolic scaling `2 * r_inf ≤ L * h ≤ 4 * r_inf`,
rigidity separation `1 ≤ R_min ≤ (N * r_inf) ^ (1 - α)`, and localized space--time `L²` smallness
below a universal threshold `V₀_thr > 0` at base level `lam_base` satisfies the interior pointwise
upper bound `v n x ≤ lam_base + A_scale` for all `L / 2 ≤ n ≤ L` and `|z n x - γ_i| ≤ r_inf`,
outside an exceptional event of probability at most
`exp (-c_dg * (N * r_inf) ^ β) + dysonDeGiorgiStepError C_h h R_G N r_inf r_gap A_scale M_v`.

The proof combines the localized truncated Caccioppoli inequality
(`prob_trunc_caccioppoli_compl_le`), the deterministic single-level Caccioppoli--Nash step
(`degiorgi_level_step_det`), the Phase-1 doubly-exponential step-count bound (`exists_degiorgi_K1`),
and the two-phase nonlinear--linear recurrence decay (`degiorgi_seq_le_one`,
`degiorgi_two_phase_decay`).

## Main definitions

* `PaperLib.ProbabilityTheory.dysonDeGiorgiStepError`: polynomial discretization-error envelope
  controlling per-step remainder and Chebyshev variance terms in the De Giorgi iteration.

## Main results

* `PaperLib.ProbabilityTheory.dysonDeGiorgiStepError_nonneg`: nonnegativity of the discretization
  error envelope under positive scale parameters.
* `PaperLib.ProbabilityTheory.prob_degiorgi_linfty_compl_le`: high-probability two-phase
  De Giorgi `L² → L^∞` iteration along `dysonChain` and `dysonProp` for general rigidity-deficit
  exponent `α ∈ (0, 1 / 3)` and tail exponent `β ∈ (0, 1 - 3 * α)`.

## References

* L. A. Caffarelli and A. Vasseur, *Drift diffusion equations with fractional diffusion and the
  quasi-geostrophic equation*, Ann. of Math. (2) **171** (2010), 1903–1930,
  DOI `10.4007/annals.2010.171.1903`.
* J. Moser, *A Harnack inequality for parabolic differential equations*, Comm. Pure Appl. Math.
  **17** (1964), 101–134, DOI `10.1002/cpa.3160170106`.
* L. Erdős and H.-T. Yau, *Gap universality of generalized Wigner and β-ensembles*, J. Eur. Math.
  Soc. **17** (2015), 1927–2036, DOI `10.4171/jems/548`.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix BigOperators

namespace PaperLib.ProbabilityTheory

section DeGiorgiIteration

/-- Polynomial discretization-error envelope controlling per-step remainder and Chebyshev variance
terms across the discrete-time De Giorgi iteration along `dysonChain`. -/
@[expose]
def dysonDeGiorgiStepError (C_h h R_G : ℝ) (N : ℕ) (r_inf r_gap A_scale M_v : ℝ) : ℝ :=
  C_h * Real.sqrt h * (1 + R_G) ^ 9 * (N : ℝ) ^ 9 * (1 + 1 / r_inf) ^ 4 *
    (1 + 1 / r_gap) ^ 6 * (1 + 1 / A_scale) ^ 4 * (1 + M_v) ^ 4

/-- Nonnegativity of `dysonDeGiorgiStepError` under nonnegative bounds and positive scales. -/
theorem dysonDeGiorgiStepError_nonneg {C_h h R_G : ℝ} {N : ℕ} {r_inf r_gap A_scale M_v : ℝ}
    (hCh : 0 ≤ C_h) (hRG : 0 ≤ R_G) (hr_inf : 0 < r_inf) (hr_gap : 0 < r_gap)
    (hA : 0 < A_scale) (hMv : 0 ≤ M_v) :
    0 ≤ dysonDeGiorgiStepError C_h h R_G N r_inf r_gap A_scale M_v := by
  dsimp only [dysonDeGiorgiStepError]
  positivity

/-- Deterministic energy cap `E_det m` at De Giorgi iteration level `m`. -/
private def dysonIterEnergy (C_E ρ η_rem A_scale R : ℝ) (V_det : ℕ → ℝ) (m : ℕ) : ℝ :=
  (C_E * (8 : ℝ) ^ m * V_det m + 2 * ρ * V_det m + η_rem) * (A_scale ^ 2 * R)

/-- Quadratic-variation cap `V_cap m` at De Giorgi iteration level `m`. -/
private def dysonIterVarCap (C_E C_S0 V₀_thr ρ η_rem A_scale R : ℝ) (V_det : ℕ → ℝ) : ℕ → ℝ
  | 0 => 256 * C_S0 * V₀_thr * A_scale ^ 4 * R
  | j + 1 =>
    256 * (4 : ℝ) ^ (j + 1) * dysonIterEnergy C_E ρ η_rem A_scale R V_det j *
      V_det (j + 1) * A_scale ^ 2

/-- Per-level Azuma deviation threshold `lam_diag m`. -/
private def dysonIterDiagThresh (ρ A_scale R : ℝ) (V_det : ℕ → ℝ) (m : ℕ) : ℝ :=
  ρ * V_det m * (A_scale ^ 2 * R)

/-- Nested dyadic spectral ball radius `r_inf * (1 + 2 ^ (-m))`. -/
private def dysonIterRadius (r_inf : ℝ) (m : ℕ) : ℝ :=
  r_inf * (1 + (1 / 2 : ℝ) ^ m)

/-- Annulus width `r_inf * 2 ^ (-(m + 2))` between consecutive cutoff radii. -/
private def dysonIterWidth (r_inf : ℝ) (m : ℕ) : ℝ :=
  r_inf * (1 / 2 : ℝ) ^ (m + 2)

/-- Nested De Giorgi truncation level `lam_base + A_scale * (1 - 2 ^ (-m))`. -/
private def dysonIterLevel (lam_base A_scale : ℝ) (m : ℕ) : ℝ :=
  lam_base + A_scale * (1 - (1 / 2 : ℝ) ^ m)

/-- Prior `L^∞_t L²_x` cap entering De Giorgi level `m`. -/
private def dysonIterPrevSup (C_E C_S0 ρ η_rem A_scale R : ℝ) (V_det : ℕ → ℝ) : ℕ → ℝ
  | 0 => C_S0 * (A_scale ^ 2 * R)
  | j + 1 => dysonIterEnergy C_E ρ η_rem A_scale R V_det j

/-- Real-power threshold inversion: `M ^ (1 / p) ≤ R` implies `M ≤ R ^ p` for `M, p > 0`. -/
private lemma le_rpow_of_rpow_inv_le {M p R : ℝ} (hM : 0 < M) (hp : 0 < p)
    (hR : M ^ (1 / p) ≤ R) : M ≤ R ^ p := by
  have h1 := Real.rpow_le_rpow (by positivity) hR hp.le
  rwa [← Real.rpow_mul hM.le, one_div_mul_cancel hp.ne', Real.rpow_one] at h1

/-- Per-level Azuma exponential tail bound
`exp(-lam_diag k ^ 2 / (2 * V_cap k)) ≤ exp(-c_raw * R ^ β)` for general exponents `α, β, ε > 0`
satisfying `β + ε ≤ 1 - 3 * α`. -/
private lemma degiorgi_iter_exp_le {C_E C₁ C_S0 V₀_thr C_poly c_raw A_scale R η_rem η α β ε : ℝ}
    {K_tot k : ℕ} {V_det : ℕ → ℝ} (hk : k ≤ K_tot)
    (hCE_pos : 0 < C_E) (hC₁_ge1 : 1 ≤ C₁) (hCS0 : 0 < C_S0) (hV₀_pos : 0 < V₀_thr)
    (hCpoly_pos : 0 < C_poly) (hcraw_pos : 0 < c_raw) (hcraw1 : c_raw ≤ V₀_thr / (512 * C_S0))
    (hcraw2 : c_raw ≤ 1 / (2048 * C_poly * (C_E + 3)))
    (hA : 0 < A_scale) (hR_pos : 0 < R) (hR_ge1 : 1 ≤ R)
    (hηrem_pos : 0 < η_rem) (hη_pos : 0 < η) (hηrem_le_η : η_rem ≤ η)
    (hα_pos : 0 < α) (hε_pos : 0 < ε) (hβε : β + ε ≤ 1 - 3 * α)
    (h16_Ktot_le : (16 : ℝ) ^ K_tot ≤ C_poly * R ^ ε)
    (hVdet0 : V_det 0 = V₀_thr)
    (hVdet_pos : ∀ m, 0 < V_det m)
    (hVdet_rec : ∀ j, V_det (j + 1) =
      C₁ * (16 : ℝ) ^ j * V_det j * Real.sqrt (V_det j) +
        C₁ * (16 : ℝ) ^ j * R ^ (-α) * V_det j + η) :
    let ρ : ℝ := R ^ (-α)
    Real.exp (-(dysonIterDiagThresh ρ A_scale R V_det k ^ 2) /
        (2 * dysonIterVarCap C_E C_S0 V₀_thr ρ η_rem A_scale R V_det k)) ≤
      Real.exp (-c_raw * R ^ β) := by
  intro ρ
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hR_pos _
  have hρ_le1 : ρ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR_ge1 (by linarith only [hα_pos])
  have hEdet_pos : ∀ m, 0 < dysonIterEnergy C_E ρ η_rem A_scale R V_det m := fun m ↦ by
    dsimp only [dysonIterEnergy]
    have h1 : 0 ≤ C_E * (8 : ℝ) ^ m * V_det m + 2 * ρ * V_det m := by
      have := hVdet_pos m; positivity
    exact mul_pos (by linarith only [h1, hηrem_pos]) (by positivity)
  have hVcap_pos : 0 < dysonIterVarCap C_E C_S0 V₀_thr ρ η_rem A_scale R V_det k := by
    cases k with
    | zero => dsimp only [dysonIterVarCap]; positivity
    | succ j =>
      dsimp only [dysonIterVarCap]; have := hEdet_pos j; have := hVdet_pos (j + 1); positivity
  refine Real.exp_le_exp.mpr ?_
  rw [neg_div, neg_mul, neg_le_neg_iff, le_div_iff₀ (by positivity)]
  cases k with
  | zero =>
    dsimp only [dysonIterDiagThresh, dysonIterVarCap]; rw [hVdet0]
    have hρ2 : ρ ^ 2 * R = R ^ (1 - 2 * α) := by
      dsimp only [ρ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]
      conv_lhs => rhs; rw [← Real.rpow_one R]
      rw [← Real.rpow_add hR_pos]; congr 1; ring
    have hRβ : R ^ β ≤ R ^ (1 - 2 * α) :=
      Real.rpow_le_rpow_of_exponent_le hR_ge1 (by linarith only [hβε, hα_pos, hε_pos])
    calc c_raw * R ^ β * (2 * (256 * C_S0 * V₀_thr * A_scale ^ 4 * R))
        = (c_raw * (512 * C_S0)) * R ^ β * (V₀_thr * A_scale ^ 4 * R) := by ring
      _ ≤ V₀_thr * R ^ (1 - 2 * α) * (V₀_thr * A_scale ^ 4 * R) := by
          have h1 : c_raw * (512 * C_S0) ≤ V₀_thr := (le_div_iff₀ (by positivity)).mp hcraw1
          have hm := mul_le_mul h1 hRβ (by positivity) hV₀_pos.le
          exact mul_le_mul_of_nonneg_right hm (by positivity)
      _ = (ρ * V₀_thr * (A_scale ^ 2 * R)) ^ 2 := by rw [← hρ2]; ring
  | succ j =>
    dsimp only [dysonIterDiagThresh, dysonIterVarCap]
    have hEj_le : dysonIterEnergy C_E ρ η_rem A_scale R V_det j ≤
        ((C_E + 3) / ρ) * V_det (j + 1) * (A_scale ^ 2 * R) := by
      have hVj1 : C₁ * (16 : ℝ) ^ j * ρ * V_det j + η ≤ V_det (j + 1) := by
        rw [hVdet_rec j]
        have hnn : 0 ≤ C₁ * (16 : ℝ) ^ j * V_det j * Real.sqrt (V_det j) := by
          have := hVdet_pos j; positivity
        dsimp only [ρ]; linarith only [hnn]
      have h8_16 : (8 : ℝ) ^ j ≤ (16 : ℝ) ^ j :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) j
      have hVj_pos := hVdet_pos j
      have h1 : C_E * (8 : ℝ) ^ j * V_det j ≤ (C_E / ρ) * V_det (j + 1) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hρ_pos]
        have h16_1 : (8 : ℝ) ^ j * ρ * V_det j ≤ C₁ * (16 : ℝ) ^ j * ρ * V_det j := by
          have hnn : 0 ≤ ρ * V_det j := by positivity
          have ha : (8 : ℝ) ^ j ≤ C₁ * (16 : ℝ) ^ j :=
            h8_16.trans (le_mul_of_one_le_left (by positivity) hC₁_ge1)
          nlinarith only [ha, hnn]
        nlinarith only [h16_1, hVj1, hCE_pos, hη_pos]
      have h2 : 2 * ρ * V_det j ≤ (2 / ρ) * V_det (j + 1) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hρ_pos]
        have h16_1 : (1 : ℝ) ≤ C₁ * (16 : ℝ) ^ j := by
          nlinarith only [hC₁_ge1, one_le_pow₀ (n := j) (by norm_num : (1 : ℝ) ≤ 16)]
        have ha : ρ * (ρ * V_det j) ≤ C₁ * (16 : ℝ) ^ j * ρ * V_det j := by
          have hnn : 0 ≤ ρ * V_det j := by positivity
          nlinarith only [hρ_le1, h16_1, hnn]
        nlinarith only [ha, hVj1, hη_pos]
      have h3 : η_rem ≤ (1 / ρ) * V_det (j + 1) := by
        rw [one_div_mul_eq_div, le_div_iff₀ hρ_pos]
        have hnn : 0 ≤ C₁ * (16 : ℝ) ^ j * ρ * V_det j := by positivity
        nlinarith only [hηrem_le_η, hρ_le1, hVj1, hnn, hηrem_pos]
      dsimp only [dysonIterEnergy]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hsum : (C_E / ρ) * V_det (j + 1) + (2 / ρ) * V_det (j + 1) +
          (1 / ρ) * V_det (j + 1) = ((C_E + 3) / ρ) * V_det (j + 1) := by ring
      linarith only [h1, h2, h3, hsum]
    have h4j1 : (4 : ℝ) ^ (j + 1) ≤ 4 * C_poly * R ^ ε := by
      have hj_le : j ≤ K_tot := by omega
      calc (4 : ℝ) ^ (j + 1) = 4 * (4 : ℝ) ^ j := by rw [pow_succ]; ring
        _ ≤ 4 * (16 : ℝ) ^ K_tot := by
            have h1 : (4 : ℝ) ^ j ≤ (16 : ℝ) ^ j :=
              pow_le_pow_left₀ (by norm_num) (by norm_num) j
            have h2 : (16 : ℝ) ^ j ≤ (16 : ℝ) ^ K_tot := pow_le_pow_right₀ (by norm_num) hj_le
            linarith only [h1, h2]
        _ ≤ 4 * (C_poly * R ^ ε) := mul_le_mul_of_nonneg_left h16_Ktot_le (by norm_num)
        _ = 4 * C_poly * R ^ ε := by ring
    have hcr : c_raw * (2048 * C_poly * (C_E + 3)) ≤ 1 :=
      (le_div_iff₀ (by positivity)).mp hcraw2
    have hRpow : R ^ β * R ^ ε ≤ ρ ^ 3 * R := by
      dsimp only [ρ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]
      conv_rhs => rhs; rw [← Real.rpow_one R]
      rw [← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]
      exact Real.rpow_le_rpow_of_exponent_le hR_ge1 (by push_cast; linarith only [hβε])
    have hVj1_pos := hVdet_pos (j + 1)
    calc c_raw * R ^ β *
          (2 * (256 * (4 : ℝ) ^ (j + 1) * dysonIterEnergy C_E ρ η_rem A_scale R V_det j *
            V_det (j + 1) * A_scale ^ 2))
        ≤ c_raw * R ^ β *
          (512 * (4 * C_poly * R ^ ε) *
            (((C_E + 3) / ρ) * V_det (j + 1) * (A_scale ^ 2 * R)) *
            V_det (j + 1) * A_scale ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hm1 := mul_le_mul h4j1 hEj_le (hEdet_pos j).le (by positivity)
          have hnn : 0 ≤ 512 * (V_det (j + 1) * A_scale ^ 2) := by positivity
          calc 2 * (256 * (4 : ℝ) ^ (j + 1) * dysonIterEnergy C_E ρ η_rem A_scale R V_det j *
                V_det (j + 1) * A_scale ^ 2)
              = 512 * (V_det (j + 1) * A_scale ^ 2) *
                  ((4 : ℝ) ^ (j + 1) * dysonIterEnergy C_E ρ η_rem A_scale R V_det j) := by ring
            _ ≤ 512 * (V_det (j + 1) * A_scale ^ 2) *
                ((4 * C_poly * R ^ ε) *
                  (((C_E + 3) / ρ) * V_det (j + 1) * (A_scale ^ 2 * R))) :=
                mul_le_mul_of_nonneg_left hm1 hnn
            _ = _ := by ring
      _ = (c_raw * (2048 * C_poly * (C_E + 3))) * (R ^ β * R ^ ε) *
          (V_det (j + 1) ^ 2 * A_scale ^ 4 * R / ρ) := by
          field_simp [hρ_pos.ne']; ring
      _ ≤ 1 * (ρ ^ 3 * R) * (V_det (j + 1) ^ 2 * A_scale ^ 4 * R / ρ) := by
          have hm := mul_le_mul hcr hRpow (by positivity) (by norm_num)
          exact mul_le_mul_of_nonneg_right hm (by positivity)
      _ = (ρ * V_det (j + 1) * (A_scale ^ 2 * R)) ^ 2 := by
          field_simp [hρ_pos.ne']

/-- Abstract per-level remainder absorption and Chebyshev probability bound in the De Giorgi
iteration, parameterized by arbitrary polynomial remainder/variance constants `C_rem, C_var` and
exponent `ε ∈ (0, 1]`. -/
private lemma degiorgi_iter_rem_cheb_le {N L_k : ℕ}
    {h r_inf w r_gap R_G M_v A_scale C_poly C_η C_h C_rem C_var Rem_step Var_step η_rem ε : ℝ}
    (hN1 : 1 ≤ N) (hh0 : 0 < h) (hh1 : h ≤ 1 / 2)
    (hr_inf : 0 < r_inf) (hr1 : r_inf ≤ 1)
    (hr : 0 < r_gap) (hRG : 0 ≤ R_G) (hMv : 0 ≤ M_v) (hA : 0 < A_scale)
    (hCpoly_pos : 0 < C_poly) (hCη_pos : 0 < C_η) (hηrem_pos : 0 < η_rem)
    (hCrem_pos : 0 < C_rem) (hCvar_pos : 0 < C_var) (hVar_nn : 0 ≤ Var_step)
    (hε1 : ε ≤ 1)
    (hLkh : (L_k : ℝ) * h ≤ 4 * r_inf)
    (hR_ge1 : 1 ≤ (N : ℝ) * r_inf)
    (hinv_ηR : 1 / (η_rem * ((N : ℝ) * r_inf)) ≤ C_η * (N : ℝ))
    (h1_w : 1 + 1 / w ≤ 4 * C_poly * (N : ℝ) * (1 + 1 / r_inf))
    (h1_w_nn : 0 ≤ 1 + 1 / w)
    (hCh2 : 8 * C_rem * (4 * C_poly) ^ 3 * C_η ≤ C_h)
    (hCh3 : 512 * C_var * C_poly * (4 * C_poly) ^ 4 * C_η ^ 2 ≤ C_h)
    (hRem_bd : Rem_step ≤ C_rem * (N : ℝ) * h * Real.sqrt h * (1 + R_G) ^ 9 *
      (1 + 1 / w) ^ 3 * (1 + 1 / r_gap) ^ 6 * (1 + M_v) ^ 2)
    (hVar_bd : Var_step ≤ C_var * (N : ℝ) ^ 2 * (1 + 1 / w) ^ 4 *
      (1 + 1 / r_gap) ^ 2 * (1 + M_v) ^ 4)
    (herr1 : dysonDeGiorgiStepError C_h h R_G N r_inf r_gap A_scale M_v ≤ 1) :
    let R : ℝ := (N : ℝ) * r_inf
    (L_k : ℝ) * Rem_step ≤ (η_rem / 2) * (A_scale ^ 2 * R) ∧
      ((L_k : ℝ) * h ^ 2 * Var_step) / ((η_rem / 8) * (A_scale ^ 2 * R)) ^ 2 ≤
        dysonDeGiorgiStepError C_h h R_G N r_inf r_gap A_scale M_v / (2 * C_poly * R ^ ε) := by
  intro R
  let err_h : ℝ := dysonDeGiorgiStepError C_h h R_G N r_inf r_gap A_scale M_v
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hR_pos : 0 < R := by linarith only [hR_ge1]
  have hR_le_N : R ≤ (N : ℝ) := by dsimp only [R]; nlinarith only [hr1, hN_pos]
  have hsh_le1 : Real.sqrt h ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hh1])
  have hh_le_sh : h ≤ Real.sqrt h := by
    have : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh0.le
    nlinarith only [this, hsh_le1, Real.sqrt_nonneg h]
  have h1RG9 : (1 : ℝ) ≤ (1 + R_G) ^ 9 := one_le_pow₀ (by linarith only [hRG])
  have hCh_pos : 0 < C_h := lt_of_lt_of_le (by positivity) hCh2
  constructor
  · have hw3 : (1 + 1 / w) ^ 3 ≤ (4 * C_poly) ^ 3 * (N : ℝ) ^ 3 * (1 + 1 / r_inf) ^ 3 :=
      (pow_le_pow_left₀ h1_w_nn h1_w 3).trans_eq (by ring)
    have h1 : (L_k : ℝ) * Rem_step ≤ 4 * C_rem * R * Real.sqrt h * (1 + R_G) ^ 9 *
        ((4 * C_poly) ^ 3 * (N : ℝ) ^ 3 * (1 + 1 / r_inf) ^ 3) *
        (1 + 1 / r_gap) ^ 6 * (1 + M_v) ^ 2 := by
      calc (L_k : ℝ) * Rem_step
          ≤ (L_k : ℝ) * (C_rem * (N : ℝ) * h * Real.sqrt h * (1 + R_G) ^ 9 *
              (1 + 1 / w) ^ 3 * (1 + 1 / r_gap) ^ 6 * (1 + M_v) ^ 2) := by gcongr
        _ = C_rem * (N : ℝ) * Real.sqrt h * (1 + R_G) ^ 9 * (1 + 1 / r_gap) ^ 6 *
              (1 + M_v) ^ 2 * (((L_k : ℝ) * h) * (1 + 1 / w) ^ 3) := by ac_rfl
        _ ≤ C_rem * (N : ℝ) * Real.sqrt h * (1 + R_G) ^ 9 * (1 + 1 / r_gap) ^ 6 *
              (1 + M_v) ^ 2 *
              ((4 * r_inf) * ((4 * C_poly) ^ 3 * (N : ℝ) ^ 3 * (1 + 1 / r_inf) ^ 3)) := by
            gcongr
        _ = _ := by dsimp only [R]; ac_rfl
    have hN_pow : R * (N : ℝ) ^ 3 * (N : ℝ) ≤ (N : ℝ) ^ 9 := by
      have h5 : R * (N : ℝ) ^ 3 * (N : ℝ) ≤ (N : ℝ) ^ 5 := by
        nlinarith only [hR_le_N, show (0 : ℝ) ≤ (N : ℝ) ^ 3 * (N : ℝ) by positivity]
      exact h5.trans (pow_le_pow_right₀ hN_ge1 (by norm_num))
    have hA2 : 1 / A_scale ^ 2 ≤ (1 + 1 / A_scale) ^ 4 := by
      have hsq : 1 / A_scale ^ 2 ≤ (1 + 1 / A_scale) ^ 2 := by
        rw [one_div, ← inv_pow, ← one_div]
        exact pow_le_pow_left₀ (by positivity) (by linarith) 2
      exact hsq.trans (pow_le_pow_right₀ (by linarith [show 0 < 1 / A_scale by positivity])
        (by norm_num))
    have hW34 : (1 + 1 / r_inf) ^ 3 ≤ (1 + 1 / r_inf) ^ 4 :=
      pow_le_pow_right₀ (by linarith [show 0 < 1 / r_inf by positivity]) (by norm_num)
    have hM24 : (1 + M_v) ^ 2 ≤ (1 + M_v) ^ 4 :=
      pow_le_pow_right₀ (by linarith only [hMv]) (by norm_num)
    have hstep : (L_k : ℝ) * Rem_step / ((η_rem / 2) * (A_scale ^ 2 * R)) ≤ err_h := by
      calc (L_k : ℝ) * Rem_step / ((η_rem / 2) * (A_scale ^ 2 * R))
          = (L_k : ℝ) * Rem_step * (2 * (1 / (η_rem * R)) * (1 / A_scale ^ 2)) := by
            field_simp [hηrem_pos.ne', hA.ne', hR_pos.ne']
        _ ≤ (4 * C_rem * R * Real.sqrt h * (1 + R_G) ^ 9 *
              ((4 * C_poly) ^ 3 * (N : ℝ) ^ 3 * (1 + 1 / r_inf) ^ 3) *
              (1 + 1 / r_gap) ^ 6 * (1 + M_v) ^ 2) *
            (2 * (C_η * (N : ℝ)) * (1 + 1 / A_scale) ^ 4) := by gcongr
        _ = (8 * C_rem * (4 * C_poly) ^ 3 * C_η) * Real.sqrt h * (1 + R_G) ^ 9 *
              (R * (N : ℝ) ^ 3 * (N : ℝ)) * (1 + 1 / r_inf) ^ 3 *
              (1 + 1 / r_gap) ^ 6 * (1 + 1 / A_scale) ^ 4 * (1 + M_v) ^ 2 := by
            rw [show (8 : ℝ) = 4 * 2 by norm_num]; ac_rfl
        _ ≤ err_h := by dsimp only [err_h, dysonDeGiorgiStepError]; gcongr
    exact (div_le_one (by positivity)).mp (hstep.trans herr1)
  · have hLkh2 : (L_k : ℝ) * h ^ 2 ≤ 4 * Real.sqrt h := by
      calc (L_k : ℝ) * h ^ 2 = ((L_k : ℝ) * h) * h := by ring
        _ ≤ (4 * r_inf) * Real.sqrt h := mul_le_mul hLkh hh_le_sh hh0.le (by positivity)
        _ ≤ 4 * Real.sqrt h := by nlinarith only [hr1, Real.sqrt_nonneg h]
    have hw4 : (1 + 1 / w) ^ 4 ≤ (4 * C_poly) ^ 4 * (N : ℝ) ^ 4 * (1 + 1 / r_inf) ^ 4 :=
      (pow_le_pow_left₀ h1_w_nn h1_w 4).trans_eq (by ring)
    have hinv_le : 1 / ((η_rem / 8) * (A_scale ^ 2 * R)) ^ 2 ≤
        64 * C_η ^ 2 * (N : ℝ) ^ 2 * (1 + 1 / A_scale) ^ 4 := by
      have hA4 : 1 / A_scale ^ 4 ≤ (1 + 1 / A_scale) ^ 4 := by
        rw [one_div, ← inv_pow]
        exact pow_le_pow_left₀ (by positivity) (by rw [← one_div]; linarith) 4
      calc 1 / ((η_rem / 8) * (A_scale ^ 2 * R)) ^ 2
          = 64 * (1 / (η_rem * R)) ^ 2 * (1 / A_scale ^ 4) := by
            field_simp [hηrem_pos.ne', hA.ne', hR_pos.ne']; ring
        _ ≤ 64 * (C_η * (N : ℝ)) ^ 2 * (1 + 1 / A_scale) ^ 4 := by gcongr
        _ = 64 * C_η ^ 2 * (N : ℝ) ^ 2 * (1 + 1 / A_scale) ^ 4 := by ring
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * C_poly * R ^ ε)]
    have hRε : R ^ ε ≤ (N : ℝ) :=
      ((Real.rpow_le_rpow_of_exponent_le hR_ge1 hε1).trans_eq (Real.rpow_one R)).trans hR_le_N
    have hN9 : (N : ℝ) ^ 2 * (N : ℝ) ^ 4 * (N : ℝ) ^ 2 * R ^ ε ≤ (N : ℝ) ^ 9 :=
      (mul_le_mul_of_nonneg_left hRε (by positivity)).trans_eq (by ring)
    have hΓ26 : (1 + 1 / r_gap) ^ 2 ≤ (1 + 1 / r_gap) ^ 6 :=
      pow_le_pow_right₀ (by linarith [show 0 < 1 / r_gap by positivity]) (by norm_num)
    have hV2 : Var_step ≤ C_var * (N : ℝ) ^ 2 *
        ((4 * C_poly) ^ 4 * (N : ℝ) ^ 4 * (1 + 1 / r_inf) ^ 4) *
        (1 + 1 / r_gap) ^ 2 * (1 + M_v) ^ 4 := hVar_bd.trans (by gcongr)
    calc ((L_k : ℝ) * h ^ 2 * Var_step) / ((η_rem / 8) * (A_scale ^ 2 * R)) ^ 2 *
          (2 * C_poly * R ^ ε)
        = ((L_k : ℝ) * h ^ 2) * Var_step * (1 / ((η_rem / 8) * (A_scale ^ 2 * R)) ^ 2) *
            (2 * C_poly * R ^ ε) := by ring
      _ ≤ (4 * Real.sqrt h) *
            (C_var * (N : ℝ) ^ 2 * ((4 * C_poly) ^ 4 * (N : ℝ) ^ 4 * (1 + 1 / r_inf) ^ 4) *
              (1 + 1 / r_gap) ^ 2 * (1 + M_v) ^ 4) *
            (64 * C_η ^ 2 * (N : ℝ) ^ 2 * (1 + 1 / A_scale) ^ 4) *
            (2 * C_poly * R ^ ε) := by gcongr
      _ = (512 * C_var * C_poly * (4 * C_poly) ^ 4 * C_η ^ 2) * Real.sqrt h *
            ((N : ℝ) ^ 2 * (N : ℝ) ^ 4 * (N : ℝ) ^ 2 * R ^ ε) *
            (1 + 1 / r_inf) ^ 4 * (1 + 1 / r_gap) ^ 2 *
            (1 + 1 / A_scale) ^ 4 * (1 + M_v) ^ 4 := by
          rw [show (512 : ℝ) = 4 * 64 * 2 by norm_num]; ac_rfl
      _ ≤ (512 * C_var * C_poly * (4 * C_poly) ^ 4 * C_η ^ 2) * Real.sqrt h *
            ((N : ℝ) ^ 2 * (N : ℝ) ^ 4 * (N : ℝ) ^ 2 * R ^ ε) *
            (1 + 1 / r_inf) ^ 4 * (1 + 1 / r_gap) ^ 2 *
            (1 + 1 / A_scale) ^ 4 * (1 + M_v) ^ 4 * (1 + R_G) ^ 9 :=
          le_mul_of_one_le_right (by positivity) h1RG9
      _ = (512 * C_var * C_poly * (4 * C_poly) ^ 4 * C_η ^ 2) * Real.sqrt h * (1 + R_G) ^ 9 *
            ((N : ℝ) ^ 2 * (N : ℝ) ^ 4 * (N : ℝ) ^ 2 * R ^ ε) *
            (1 + 1 / r_inf) ^ 4 * (1 + 1 / r_gap) ^ 2 *
            (1 + 1 / A_scale) ^ 4 * (1 + M_v) ^ 4 := by ac_rfl
      _ ≤ err_h := by dsimp only [err_h, dysonDeGiorgiStepError]; gcongr

/-- Terminal energy threshold `E_det K_tot ≤ (A_scale / 2^(K_tot + 1))^2` in the De Giorgi
iteration, for arbitrary exponents `α, γ, ε > 0` and Phase-2 step count `K₂`. -/
private lemma degiorgi_iter_end_small
    {C_E C₁ C_η_fac C_poly A_scale R η V_end α γ ε : ℝ} {K_tot K₂ : ℕ}
    (hCE8 : 8 ≤ C_E) (hC₁_ge1 : 1 ≤ C₁) (hCη_ge1 : 1 ≤ C_η_fac)
    (hCpoly_pos : 0 < C_poly) (hR_pos : 0 < R) (hR_ge1 : 1 ≤ R)
    (hα_pos : 0 < α)
    (hR_end : 8 * (C_E + 3) * C_poly ^ 2 ≤ R ^ ((K₂ : ℝ) * γ + 2 * α - 1 - 2 * ε))
    (h16_Ktot_le : (16 : ℝ) ^ K_tot ≤ C_poly * R ^ ε)
    (hS_lin_strong : 3 * C₁ * (16 : ℝ) ^ K_tot * R ^ (-α) ≤ R ^ (-γ))
    (hV_pos : 0 < V_end)
    (hη_le : η ≤ C_η_fac * (16 : ℝ) ^ K_tot *
      (1 / (24 * (3 * C₁) ^ 2 * C_η_fac * (C_E + 3) * ((16 : ℝ) ^ K_tot) ^ 5 * R)))
    (hVdet_end : V_end ≤
      max ((3 * C₁ * (16 : ℝ) ^ K_tot * R ^ (-α)) ^ K₂ * (R ^ (-α)) ^ 2) (3 * η)) :
    let ρ : ℝ := R ^ (-α)
    let η_rem : ℝ :=
      1 / (24 * (3 * C₁) ^ 2 * C_η_fac * (C_E + 3) * ((16 : ℝ) ^ K_tot) ^ 5 * R)
    (C_E * (8 : ℝ) ^ K_tot * V_end + 2 * ρ * V_end + η_rem) * (A_scale ^ 2 * R) ≤
      (A_scale / (2 : ℝ) ^ (K_tot + 1)) ^ 2 := by
  intro ρ η_rem
  have hCE_pos : 0 < C_E := by linarith only [hCE8]
  have hC₁_pos : 0 < C₁ := by linarith only [hC₁_ge1]
  have hCη_pos : 0 < C_η_fac := by linarith only [hCη_ge1]
  have hρ_le1 : ρ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR_ge1 (by linarith only [hα_pos])
  let δ_end : ℝ := (K₂ : ℝ) * γ + 2 * α - 1 - 2 * ε
  have hcoeff_small : (C_E * (8 : ℝ) ^ K_tot * V_end + 2 * ρ * V_end + η_rem) * R ≤
      1 / (4 : ℝ) ^ (K_tot + 1) := by
    have h16_1 : (1 : ℝ) ≤ (16 : ℝ) ^ K_tot := one_le_pow₀ (by norm_num)
    have h8_16 : (8 : ℝ) ^ K_tot ≤ (16 : ℝ) ^ K_tot :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) K_tot
    have h4_16 : (4 : ℝ) ^ (K_tot + 1) ≤ 4 * (16 : ℝ) ^ K_tot := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) K_tot)
        (by norm_num)
    have hη_part : 4 * (16 : ℝ) ^ K_tot * (η_rem * R) ≤ 1 / 2 := by
      have h1 : 4 * (16 : ℝ) ^ K_tot * (η_rem * R) =
          1 / (6 * (3 * C₁) ^ 2 * C_η_fac * (C_E + 3) * ((16 : ℝ) ^ K_tot) ^ 4) := by
        dsimp only [η_rem]; field_simp [hC₁_pos.ne', hCη_pos.ne', hCE_pos.ne', hR_pos.ne']; ring
      rw [h1, div_le_div_iff₀ (by positivity) (by norm_num)]
      have hp : 1 ≤ (3 * C₁) ^ 2 * C_η_fac * (C_E + 3) * ((16 : ℝ) ^ K_tot) ^ 4 :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le (by nlinarith only [hC₁_ge1]) hCη_ge1)
            (by linarith only [hCE8])) (one_le_pow₀ (n := 4) h16_1)
      nlinarith only [hp]
    have hV_part : 4 * (16 : ℝ) ^ K_tot * ((C_E + 3) * (16 : ℝ) ^ K_tot * V_end * R) ≤ 1 / 2 := by
      have hbr1 : 4 * (16 : ℝ) ^ K_tot *
          ((C_E + 3) * (16 : ℝ) ^ K_tot * ((3 * C₁ * (16 : ℝ) ^ K_tot * ρ) ^ K₂ * ρ ^ 2) * R) ≤
          1 / 2 := by
        have hK2_pow : (3 * C₁ * (16 : ℝ) ^ K_tot * ρ) ^ K₂ ≤ R ^ (-((K₂ : ℝ) * γ)) := by
          calc (3 * C₁ * (16 : ℝ) ^ K_tot * ρ) ^ K₂ ≤ (R ^ (-γ)) ^ K₂ :=
                pow_le_pow_left₀ (by positivity) hS_lin_strong K₂
            _ = R ^ (-((K₂ : ℝ) * γ)) := by
                rw [← Real.rpow_natCast (R ^ (-γ)) K₂, ← Real.rpow_mul hR_pos.le]
                congr 1; ring
        have hρ2 : ρ ^ 2 = R ^ (-(2 * α)) := by
          dsimp only [ρ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]; congr 1; ring
        have h16_sq : ((16 : ℝ) ^ K_tot) ^ 2 ≤ C_poly ^ 2 * R ^ (2 * ε) := by
          calc ((16 : ℝ) ^ K_tot) ^ 2 ≤ (C_poly * R ^ ε) ^ 2 :=
                pow_le_pow_left₀ (by positivity) h16_Ktot_le 2
            _ = C_poly ^ 2 * (R ^ ε) ^ 2 := by ring
            _ = C_poly ^ 2 * R ^ (2 * ε) := by
                rw [← Real.rpow_natCast (R ^ ε) 2, ← Real.rpow_mul hR_pos.le]
                congr 2; push_cast; ring
        calc 4 * (16 : ℝ) ^ K_tot *
              ((C_E + 3) * (16 : ℝ) ^ K_tot * ((3 * C₁ * (16 : ℝ) ^ K_tot * ρ) ^ K₂ * ρ ^ 2) * R)
            = 4 * (C_E + 3) * ((16 : ℝ) ^ K_tot) ^ 2 *
                ((3 * C₁ * (16 : ℝ) ^ K_tot * ρ) ^ K₂ * (ρ ^ 2 * R)) := by ring
          _ ≤ 4 * (C_E + 3) * (C_poly ^ 2 * R ^ (2 * ε)) *
                (R ^ (-((K₂ : ℝ) * γ)) * (R ^ (-(2 * α)) * R)) := by
              rw [hρ2]
              refine mul_le_mul (mul_le_mul_of_nonneg_left h16_sq (by positivity))
                (mul_le_mul_of_nonneg_right hK2_pow (by positivity)) (by positivity) (by positivity)
          _ = (1 / 2) * ((8 * (C_E + 3) * C_poly ^ 2) * R ^ (-δ_end)) := by
              have hpow : R ^ (2 * ε) * (R ^ (-((K₂ : ℝ) * γ)) * (R ^ (-(2 * α)) * R)) =
                  R ^ (-δ_end) := by
                rw [show R ^ (2 * ε) * (R ^ (-((K₂ : ℝ) * γ)) * (R ^ (-(2 * α)) * R)) =
                  R ^ (2 * ε) * (R ^ (-((K₂ : ℝ) * γ)) * (R ^ (-(2 * α)) * R ^ (1 : ℝ))) by
                    rw [Real.rpow_one]]
                rw [← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]
                dsimp only [δ_end]; congr 1; ring
              rw [show 4 * (C_E + 3) * (C_poly ^ 2 * R ^ (2 * ε)) *
                  (R ^ (-((K₂ : ℝ) * γ)) * (R ^ (-(2 * α)) * R)) =
                  (1 / 2) * ((8 * (C_E + 3) * C_poly ^ 2) *
                    (R ^ (2 * ε) * (R ^ (-((K₂ : ℝ) * γ)) * (R ^ (-(2 * α)) * R)))) by ring,
                hpow]
          _ ≤ (1 / 2) * (R ^ δ_end * R ^ (-δ_end)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hR_end (by positivity)) (by norm_num)
          _ = 1 / 2 := by rw [← Real.rpow_add hR_pos, add_neg_cancel, Real.rpow_zero]; ring
      have hbr2 : 4 * (16 : ℝ) ^ K_tot * ((C_E + 3) * (16 : ℝ) ^ K_tot * (3 * η) * R) ≤ 1 / 2 := by
        calc 4 * (16 : ℝ) ^ K_tot * ((C_E + 3) * (16 : ℝ) ^ K_tot * (3 * η) * R)
            ≤ 4 * (16 : ℝ) ^ K_tot *
                ((C_E + 3) * (16 : ℝ) ^ K_tot * (3 * (C_η_fac * (16 : ℝ) ^ K_tot * η_rem)) * R) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη_le (by norm_num))
                  (by positivity)) hR_pos.le) (by positivity)
          _ = 1 / (2 * (3 * C₁) ^ 2 * ((16 : ℝ) ^ K_tot) ^ 2) := by
              dsimp only [η_rem]
              field_simp [hC₁_pos.ne', hCη_pos.ne', hCE_pos.ne', hR_pos.ne']; ring
          _ ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by
              have hp : 1 ≤ (3 * C₁) ^ 2 * ((16 : ℝ) ^ K_tot) ^ 2 :=
                one_le_mul_of_one_le_of_one_le (by nlinarith only [hC₁_ge1])
                  (one_le_pow₀ (n := 2) h16_1)
              nlinarith only [hp])
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hVdet_end (by positivity)) hR_pos.le) (by positivity)).trans
        (by
          rcases max_cases ((3 * C₁ * (16 : ℝ) ^ K_tot * ρ) ^ K₂ * ρ ^ 2) (3 * η) with
            ⟨hm, _⟩ | ⟨hm, _⟩
          · rw [hm]; exact hbr1
          · rw [hm]; exact hbr2)
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ (K_tot + 1))]
    have hmain_le : (C_E * (8 : ℝ) ^ K_tot * V_end + 2 * ρ * V_end + η_rem) * R ≤
        (C_E + 3) * (16 : ℝ) ^ K_tot * V_end * R + η_rem * R := by
      have h1 : C_E * (8 : ℝ) ^ K_tot + 2 * ρ ≤ (C_E + 3) * (16 : ℝ) ^ K_tot := by
        nlinarith only [h8_16, hCE_pos, hρ_le1, h16_1]
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hV_pos.le) hR_pos.le
      linarith only [h2]
    calc (C_E * (8 : ℝ) ^ K_tot * V_end + 2 * ρ * V_end + η_rem) * R * (4 : ℝ) ^ (K_tot + 1)
        ≤ ((C_E + 3) * (16 : ℝ) ^ K_tot * V_end * R + η_rem * R) * (4 * (16 : ℝ) ^ K_tot) :=
          mul_le_mul hmain_le h4_16 (by positivity) (by positivity)
      _ = 4 * (16 : ℝ) ^ K_tot * ((C_E + 3) * (16 : ℝ) ^ K_tot * V_end * R) +
          4 * (16 : ℝ) ^ K_tot * (η_rem * R) := by ring
      _ ≤ 1 / 2 + 1 / 2 := add_le_add hV_part hη_part
      _ = 1 := by norm_num
  have h4eq :
      (A_scale / (2 : ℝ) ^ (K_tot + 1)) ^ 2 = (1 / (4 : ℝ) ^ (K_tot + 1)) * A_scale ^ 2 := by
    rw [div_pow, ← pow_mul, mul_comm (K_tot + 1) 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
    ring
  rw [h4eq]
  calc (C_E * (8 : ℝ) ^ K_tot * V_end + 2 * ρ * V_end + η_rem) * (A_scale ^ 2 * R)
      = ((C_E * (8 : ℝ) ^ K_tot * V_end + 2 * ρ * V_end + η_rem) * R) * A_scale ^ 2 := by ring
    _ ≤ (1 / (4 : ℝ) ^ (K_tot + 1)) * A_scale ^ 2 :=
        mul_le_mul_of_nonneg_right hcoeff_small (sq_nonneg _)

/-- Auxiliary polynomial-vs-exponential and scale-count bounds for
`prob_degiorgi_linfty_compl_le`, parameterized by arbitrary exponents `α, β, γ, ε > 0` and
Phase-1/Phase-2 step counts `K₁₀, K₂`. -/
private lemma degiorgi_iter_setup {C₁ c_raw R α β γ ε : ℝ} {K₁₀ K₂ : ℕ}
    (hC₁_pos : 0 < C₁) (hcraw_pos : 0 < c_raw) (hR_ge3 : 3 ≤ R)
    (hε_pos : 0 < ε)
    (hK₁₀_16 : (16 : ℝ) ^ K₁₀ ≤ 16 * (Real.log R) ^ 7)
    (hR_lin : 3 * C₁ * ((16 : ℝ) ^ (K₂ + 2) * (7 / ε) ^ 7) ≤ R ^ (α - γ - ε))
    (hR_exp : 4 * ((16 : ℝ) ^ (K₂ + 2) * (7 / ε) ^ 7) / (c_raw / 2) ≤ R ^ (β - ε)) :
    let C_poly : ℝ := (16 : ℝ) ^ (K₂ + 2) * (7 / ε) ^ 7
    let K_tot : ℕ := K₁₀ + 1 + K₂
    (16 : ℝ) ^ K_tot ≤ C_poly * R ^ ε ∧
    3 * C₁ * (16 : ℝ) ^ K_tot * R ^ (-α) ≤ R ^ (-γ) ∧
    ((K_tot + 1 : ℕ) : ℝ) ≤ 2 * C_poly * R ^ ε ∧
    ((K_tot + 1 : ℕ) : ℝ) * (2 * Real.exp (-c_raw * R ^ β)) ≤
      Real.exp (-(c_raw / 2) * R ^ β) := by
  intro C_poly K_tot
  have hR_pos : 0 < R := by linarith only [hR_ge3]
  have hR_ge1 : 1 ≤ R := by linarith only [hR_ge3]
  have hcdg_pos : 0 < c_raw / 2 := by positivity
  have h16_Ktot_le : (16 : ℝ) ^ K_tot ≤ C_poly * R ^ ε := by
    have hlog : Real.log R ≤ (7 / ε) * R ^ (ε / 7) := by
      have h1 := Real.log_le_rpow_div hR_pos.le (show (0 : ℝ) < ε / 7 by positivity)
      have heq : R ^ (ε / 7) / (ε / 7) = (7 / ε) * R ^ (ε / 7) := by
        field_simp [hε_pos.ne']
      linarith only [h1, heq]
    have hlog7 : (Real.log R) ^ 7 ≤ (7 / ε) ^ 7 * R ^ ε := by
      have hlog_nn : 0 ≤ Real.log R := Real.log_nonneg hR_ge1
      calc (Real.log R) ^ 7 ≤ ((7 / ε) * R ^ (ε / 7)) ^ 7 :=
            pow_le_pow_left₀ hlog_nn hlog 7
        _ = (7 / ε) ^ 7 * (R ^ (ε / 7)) ^ 7 := by ring
        _ = (7 / ε) ^ 7 * R ^ ε := by
            rw [← Real.rpow_natCast (R ^ (ε / 7)) 7, ← Real.rpow_mul hR_pos.le]
            congr 2; push_cast; ring
    calc (16 : ℝ) ^ K_tot = (16 : ℝ) ^ (K₂ + 1) * (16 : ℝ) ^ K₁₀ := by
          dsimp only [K_tot]; rw [← pow_add]; congr 1; omega
      _ ≤ (16 : ℝ) ^ (K₂ + 1) * (16 * (Real.log R) ^ 7) :=
          mul_le_mul_of_nonneg_left hK₁₀_16 (by positivity)
      _ = (16 : ℝ) ^ (K₂ + 2) * (Real.log R) ^ 7 := by rw [pow_succ]; ring
      _ ≤ (16 : ℝ) ^ (K₂ + 2) * ((7 / ε) ^ 7 * R ^ ε) :=
          mul_le_mul_of_nonneg_left hlog7 (by positivity)
      _ = C_poly * R ^ ε := by dsimp only [C_poly]; ring
  have hS_lin_strong : 3 * C₁ * (16 : ℝ) ^ K_tot * R ^ (-α) ≤ R ^ (-γ) := by
    calc 3 * C₁ * (16 : ℝ) ^ K_tot * R ^ (-α)
        ≤ 3 * C₁ * (C_poly * R ^ ε) * R ^ (-α) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hR_pos _).le
          exact mul_le_mul_of_nonneg_left h16_Ktot_le (by positivity)
      _ = (3 * C₁ * C_poly) * R ^ (ε - α) := by
          rw [show 3 * C₁ * (C_poly * R ^ ε) * R ^ (-α) =
              (3 * C₁ * C_poly) * (R ^ ε * R ^ (-α)) by ring,
            ← Real.rpow_add hR_pos, sub_eq_add_neg]
      _ ≤ R ^ (α - γ - ε) * R ^ (ε - α) :=
          mul_le_mul_of_nonneg_right hR_lin (by positivity)
      _ = R ^ (-γ) := by rw [← Real.rpow_add hR_pos]; congr 1; ring
  have hKtot_cnt : ((K_tot + 1 : ℕ) : ℝ) ≤ 2 * C_poly * R ^ ε := by
    have h1 : ∀ m : ℕ, ((m + 1 : ℕ) : ℝ) ≤ 2 * (16 : ℝ) ^ m := fun m ↦ by
      induction m with
      | zero => norm_num
      | succ m ih =>
        push_cast at ih ⊢; rw [pow_succ]
        have hp : (1 : ℝ) ≤ (16 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        linarith only [ih, hp]
    calc ((K_tot + 1 : ℕ) : ℝ) ≤ 2 * (16 : ℝ) ^ K_tot := h1 K_tot
      _ ≤ 2 * (C_poly * R ^ ε) := mul_le_mul_of_nonneg_left h16_Ktot_le (by norm_num)
      _ = 2 * C_poly * R ^ ε := by ring
  have hExp_tot : ((K_tot + 1 : ℕ) : ℝ) * (2 * Real.exp (-c_raw * R ^ β)) ≤
      Real.exp (-(c_raw / 2) * R ^ β) := by
    have hpoly_le_exp : 4 * C_poly * R ^ ε ≤ Real.exp ((c_raw / 2) * R ^ β) := by
      have h1 : 4 * C_poly * R ^ ε ≤ (c_raw / 2) * R ^ β := by
        have h2 := (div_le_iff₀ hcdg_pos).mp hR_exp
        calc 4 * C_poly * R ^ ε
            ≤ (R ^ (β - ε) * (c_raw / 2)) * R ^ ε :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = (c_raw / 2) * (R ^ (β - ε) * R ^ ε) := by ring
          _ = (c_raw / 2) * R ^ β := by rw [← Real.rpow_add hR_pos]; congr 2; ring
      linarith only [h1, Real.add_one_le_exp ((c_raw / 2) * R ^ β)]
    have hmul := mul_le_mul_of_nonneg_right hpoly_le_exp
      (Real.exp_pos (-c_raw * R ^ β)).le
    rw [← Real.exp_add, show (c_raw / 2) * R ^ β + -c_raw * R ^ β =
      -(c_raw / 2) * R ^ β by ring] at hmul
    calc ((K_tot + 1 : ℕ) : ℝ) * (2 * Real.exp (-c_raw * R ^ β))
        ≤ (2 * C_poly * R ^ ε) * (2 * Real.exp (-c_raw * R ^ β)) :=
          mul_le_mul_of_nonneg_right hKtot_cnt (by positivity)
      _ = 4 * C_poly * R ^ ε * Real.exp (-c_raw * R ^ β) := by ring
      _ ≤ Real.exp (-(c_raw / 2) * R ^ β) := hmul
  exact ⟨h16_Ktot_le, hS_lin_strong, hKtot_cnt, hExp_tot⟩

/-- Deterministic induction for `prob_degiorgi_linfty_compl_le`: runs the `K_tot + 1` De Giorgi
levels on a single good trajectory `(z, v)` and concludes `v n x ≤ lam_base + A_scale`. -/
private lemma degiorgi_iter_det_induction {κ' : ℝ} (hκ' : κ' ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {N L K_tot : ℕ} (hκN32 : 32 ≤ κ' * (N : ℝ)) (hL_pow : 2 ^ (K_tot + 4) ≤ L)
    {h δ_rig r_inf R_min A_scale lam_base C_E C_S0 ρ η_rem : ℝ}
    {V_det C_step_seq : ℕ → ℝ}
    (hh0 : 0 < h) (hδκ : δ_rig ≤ κ' / 32) (hr_inf : 0 < r_inf) (hr_κ : r_inf ≤ κ' / 100)
    (hδr : δ_rig ≤ r_inf) (hLh_lo : 2 * r_inf ≤ (L : ℝ) * h) (hR1 : 1 ≤ (N : ℝ) * r_inf)
    (hRmin1 : 1 ≤ R_min) (hRmin_le : R_min ≤ (N : ℝ) * r_inf) (hNδ : (N : ℝ) * δ_rig ≤ R_min)
    (hA : 0 < A_scale) (hCE8 : 8 ≤ C_E)
    (hVdet_pos : ∀ k, 0 < V_det k) (hVdet_le1 : ∀ k ≤ K_tot, V_det k ≤ 1)
    (hρ_pos : 0 < ρ) (hρ_le1 : ρ ≤ 1) (hRmin_ρ : R_min / ((N : ℝ) * r_inf) ≤ ρ)
    (hηrem_pos : 0 < η_rem)
    (hVdet_succ : ∀ k, V_det (k + 1) =
      max 1 (2 * Real.sqrt (40 / (bulkMinDensity κ' ^ 2 / 2)) * C_E +
        4 * Real.sqrt (40 / (bulkMinDensity κ' ^ 2 / 2)) +
        (16 / (bulkMinDensity κ' ^ 2 / 2)) * C_E + 32 / (bulkMinDensity κ' ^ 2 / 2)) *
        (16 : ℝ) ^ k * V_det k * Real.sqrt (V_det k) +
      max 1 (2 * Real.sqrt (40 / (bulkMinDensity κ' ^ 2 / 2)) * C_E +
        4 * Real.sqrt (40 / (bulkMinDensity κ' ^ 2 / 2)) +
        (16 / (bulkMinDensity κ' ^ 2 / 2)) * C_E + 32 / (bulkMinDensity κ' ^ 2 / 2)) *
        (16 : ℝ) ^ k * ρ * V_det k +
      (2 * Real.sqrt (40 / (bulkMinDensity κ' ^ 2 / 2)) * (2 : ℝ) ^ K_tot +
        16 / (bulkMinDensity κ' ^ 2 / 2)) * η_rem)
    (hCstep_le : ∀ k ≤ K_tot, C_step_seq k ≤ (C_E - 8) * (8 : ℝ) ^ k / r_inf)
    (hEnd_small :
      dysonIterEnergy C_E ρ η_rem A_scale ((N : ℝ) * r_inf) V_det K_tot ≤
        (A_scale / (2 : ℝ) ^ (K_tot + 1)) ^ 2)
    {i : Fin N} (hi1 : κ' * (N : ℝ) ≤ (i.val : ℝ) + 1)
    (hi2 : (i.val : ℝ) + 1 ≤ (1 - κ') * (N : ℝ))
    {z v : ℕ → Fin N → ℝ}
    (hsm_all : ∀ m < L, StrictMono (z m))
    (hrig_all : ∀ m < L, ∀ a : Fin N, (κ' / 4) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
      (a.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) →
      |z m a - semicircleClassicalLocation N a.rev| ≤ δ_rig)
    (hS0 : ∀ m < L, ∑ x ∈ Finset.univ.filter
      (fun x : Fin N ↦ |z m x - semicircleClassicalLocation N i.rev| ≤ 2 * r_inf),
      max (v m x - lam_base) 0 ^ 2 ≤ C_S0 * (A_scale ^ 2 * ((N : ℝ) * r_inf)))
    (hI0 : ∑ m ∈ Finset.range L, h * ∑ x ∈ Finset.univ.filter
      (fun x : Fin N ↦ |z m x - semicircleClassicalLocation N i.rev| ≤ 2 * r_inf),
      max (v m x - lam_base) 0 ^ 2 ≤ V_det 0 * (A_scale ^ 2 * ((N : ℝ) * r_inf) * r_inf))
    (hCacc_all : ∀ k ≤ K_tot,
      let z₀ : ℝ := semicircleClassicalLocation N i.rev
      let r₁ : ℝ := dysonIterRadius r_inf (k + 1)
      let r₂ : ℝ := r₁ + dysonIterWidth r_inf k
      let S_prev := dysonIterPrevSup C_E C_S0 ρ η_rem A_scale ((N : ℝ) * r_inf) V_det k
      let I_prev := V_det k * (A_scale ^ 2 * ((N : ℝ) * r_inf) * r_inf)
      (∀ m ∈ Finset.Ico (dgTime L k) L,
        ∑ x ∈ Finset.univ.filter (fun x : Fin N ↦ |z m x - z₀| ≤ dysonIterRadius r_inf k),
          max (v m x - dysonIterLevel lam_base A_scale k) 0 ^ 2 ≤ S_prev) →
      (∑ m ∈ Finset.Ico (dgTime L k) L, h *
        ∑ x ∈ Finset.univ.filter (fun x : Fin N ↦ |z m x - z₀| ≤ dysonIterRadius r_inf k),
          max (v m x - dysonIterLevel lam_base A_scale k) 0 ^ 2 ≤ I_prev) →
      ∀ s n, dgTime L k ≤ s → s ≤ n → n ≤ L →
        ((∑ x : Fin N, smoothBump z₀ r₁ r₂ (z n x) ^ 2 *
            max (v n x - dysonIterLevel lam_base A_scale (k + 1)) 0 ^ 2) -
          ∑ x : Fin N, smoothBump z₀ r₁ r₂ (z s x) ^ 2 *
            max (v s x - dysonIterLevel lam_base A_scale (k + 1)) 0 ^ 2) +
          (1 / 2 : ℝ) * ∑ m ∈ Finset.Ico s n, h *
            (∑ x : Fin N, ∑ y : Fin N, dysonRate (z m) x y *
              (smoothBump z₀ r₁ r₂ (z m x) *
                  max (v m x - dysonIterLevel lam_base A_scale (k + 1)) 0 -
                smoothBump z₀ r₁ r₂ (z m y) *
                  max (v m y - dysonIterLevel lam_base A_scale (k + 1)) 0) ^ 2) ≤
          C_step_seq k * ∑ m ∈ Finset.Ico s n, h *
            (∑ x ∈ Finset.univ.filter (fun x : Fin N ↦ |z m x - z₀| ≤ dysonIterRadius r_inf k),
              max (v m x - dysonIterLevel lam_base A_scale k) 0 ^ 2) +
            (2 * ρ * V_det k + η_rem) * (A_scale ^ 2 * ((N : ℝ) * r_inf))) :
    ∀ n, L / 2 ≤ n → n ≤ L → ∀ x : Fin N,
      |z n x - semicircleClassicalLocation N i.rev| ≤ r_inf → v n x ≤ lam_base + A_scale := by
  let z₀ : ℝ := semicircleClassicalLocation N i.rev
  let R : ℝ := (N : ℝ) * r_inf
  let r₁_seq : ℕ → ℝ := fun j ↦ dysonIterRadius r_inf (j + 1)
  let r₂_seq : ℕ → ℝ := fun j ↦ r₁_seq j + dysonIterWidth r_inf j
  let I_prev : ℕ → ℝ := fun j ↦ V_det j * (A_scale ^ 2 * R * r_inf)
  have hlam_diff : ∀ k, dysonIterLevel lam_base A_scale (k + 1) -
      dysonIterLevel lam_base A_scale k = A_scale / (2 : ℝ) ^ (k + 1) := fun k ↦ by
    dsimp only [dysonIterLevel]
    rw [show (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k / 2 by rw [pow_succ]; ring, one_div_pow]; ring
  have hind : ∀ k ≤ K_tot,
      (∀ m ∈ Finset.Ico (dgTime L k) L,
        ∑ x ∈ Finset.univ.filter (fun x : Fin N ↦ |z m x - z₀| ≤ dysonIterRadius r_inf k),
          max (v m x - dysonIterLevel lam_base A_scale k) 0 ^ 2 ≤
          dysonIterPrevSup C_E C_S0 ρ η_rem A_scale R V_det k) ∧
      (∑ m ∈ Finset.Ico (dgTime L k) L, h *
        ∑ x ∈ Finset.univ.filter (fun x : Fin N ↦ |z m x - z₀| ≤ dysonIterRadius r_inf k),
          max (v m x - dysonIterLevel lam_base A_scale k) 0 ^ 2 ≤ I_prev k) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hr0 : dysonIterRadius r_inf 0 = 2 * r_inf := by dsimp only [dysonIterRadius]; ring
      have hl0 : dysonIterLevel lam_base A_scale 0 = lam_base := by
        dsimp only [dysonIterLevel]; ring
      simp only [dgTime_zero, Nat.Ico_zero_eq_range, hr0, hl0, dysonIterPrevSup]
      exact ⟨fun m hm ↦ hS0 m (Finset.mem_range.mp hm), hI0⟩
    | succ k ih =>
      intro hk1
      have hk : k ≤ K_tot := Nat.le_of_succ_le hk1
      obtain ⟨hSk, hIk⟩ := ih hk
      have hCacc_k := hCacc_all k hk hSk hIk
      have hL_pow_k : 2 ^ (k + 4) ≤ L :=
        le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hL_pow
      have hstep_k := degiorgi_level_step_det hκ' hκN32 hL_pow_k hk hh0 hδκ hr_inf hr_κ hδr
        hLh_lo hR1 hRmin1 hRmin_le hNδ hA hCE8 (hVdet_pos k).le (hVdet_le1 k hk)
        hρ_pos hρ_le1 hRmin_ρ hηrem_pos.le (hCstep_le k hk) le_rfl hi1 hi2 (hlam_diff k)
        (fun m hm ↦ hsm_all m (Finset.mem_Ico.mp hm).2)
        (fun m hm ↦ hrig_all m (Finset.mem_Ico.mp hm).2) hIk hCacc_k
      refine ⟨fun m hm ↦ ?_, ?_⟩
      · have hm_icc : m ∈ Finset.Icc (dgTime L (k + 1)) L :=
          Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hm).1, (Finset.mem_Ico.mp hm).2.le⟩
        have hXm := hstep_k.1 m hm_icc
        have hr12 : r₁_seq k < r₂_seq k := by
          dsimp only [r₂_seq, dysonIterWidth]
          have : 0 < r_inf * (1 / 2 : ℝ) ^ (k + 2) := by positivity
          linarith only [this]
        calc ∑ x ∈ Finset.univ.filter
              (fun x : Fin N ↦ |z m x - z₀| ≤ dysonIterRadius r_inf (k + 1)),
              max (v m x - dysonIterLevel lam_base A_scale (k + 1)) 0 ^ 2
            = ∑ x ∈ Finset.univ.filter (fun x : Fin N ↦ |z m x - z₀| ≤ r₁_seq k),
                smoothBump z₀ (r₁_seq k) (r₂_seq k) (z m x) ^ 2 *
                  max (v m x - dysonIterLevel lam_base A_scale (k + 1)) 0 ^ 2 := by
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              rw [smoothBump_of_abs_le hr12 (Finset.mem_filter.mp hx).2, one_pow, one_mul]
          _ ≤ ∑ x : Fin N, smoothBump z₀ (r₁_seq k) (r₂_seq k) (z m x) ^ 2 *
                max (v m x - dysonIterLevel lam_base A_scale (k + 1)) 0 ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun _ _ _ ↦ by positivity)
          _ ≤ dysonIterPrevSup C_E C_S0 ρ η_rem A_scale R V_det (k + 1) := hXm
      · have h2 := hstep_k.2
        rw [← hVdet_succ k] at h2
        exact h2
  obtain ⟨hS_end, hI_end⟩ := hind K_tot le_rfl
  have hCacc_end := hCacc_all K_tot le_rfl hS_end hI_end
  have hstep_end := degiorgi_level_step_det hκ' hκN32 hL_pow le_rfl hh0 hδκ hr_inf hr_κ hδr
    hLh_lo hR1 hRmin1 hRmin_le hNδ hA hCE8 (hVdet_pos K_tot).le (hVdet_le1 K_tot le_rfl)
    hρ_pos hρ_le1 hRmin_ρ hηrem_pos.le (hCstep_le K_tot le_rfl) le_rfl hi1 hi2 (hlam_diff K_tot)
    (fun m hm ↦ hsm_all m (Finset.mem_Ico.mp hm).2)
    (fun m hm ↦ hrig_all m (Finset.mem_Ico.mp hm).2) hI_end hCacc_end
  intro n hn1 hn2 x hx
  have hn_mem : n ∈ Finset.Icc (dgTime L (K_tot + 1)) L := by
    have hq := dgTime_le_quarter L (K_tot + 1)
    exact Finset.mem_Icc.mpr ⟨by omega, hn2⟩
  have hXn := hstep_end.1 n hn_mem
  have hr12_end : r₁_seq K_tot < r₂_seq K_tot := by
    dsimp only [r₂_seq, dysonIterWidth]
    have : 0 < r_inf * (1 / 2 : ℝ) ^ (K_tot + 2) := by positivity
    linarith only [this]
  have hx_r1 : |z n x - z₀| ≤ r₁_seq K_tot := by
    dsimp only [r₁_seq, dysonIterRadius]
    have hp : 0 ≤ (1 / 2 : ℝ) ^ (K_tot + 1) := by positivity
    nlinarith only [hx, hr_inf, hp]
  have hsq_le : max (v n x - dysonIterLevel lam_base A_scale (K_tot + 1)) 0 ^ 2 ≤
      (A_scale / (2 : ℝ) ^ (K_tot + 1)) ^ 2 :=
    calc max (v n x - dysonIterLevel lam_base A_scale (K_tot + 1)) 0 ^ 2
        = smoothBump z₀ (r₁_seq K_tot) (r₂_seq K_tot) (z n x) ^ 2 *
            max (v n x - dysonIterLevel lam_base A_scale (K_tot + 1)) 0 ^ 2 := by
          rw [smoothBump_of_abs_le hr12_end hx_r1, one_pow, one_mul]
      _ ≤ ∑ y : Fin N, smoothBump z₀ (r₁_seq K_tot) (r₂_seq K_tot) (z n y) ^ 2 *
            max (v n y - dysonIterLevel lam_base A_scale (K_tot + 1)) 0 ^ 2 :=
          Finset.single_le_sum
            (f := fun y : Fin N ↦ smoothBump z₀ (r₁_seq K_tot) (r₂_seq K_tot) (z n y) ^ 2 *
              max (v n y - dysonIterLevel lam_base A_scale (K_tot + 1)) 0 ^ 2)
            (fun _ _ ↦ by positivity) (Finset.mem_univ x)
      _ ≤ dysonIterEnergy C_E ρ η_rem A_scale R V_det K_tot := hXn
      _ ≤ (A_scale / (2 : ℝ) ^ (K_tot + 1)) ^ 2 := hEnd_small
  have hmax_le : max (v n x - dysonIterLevel lam_base A_scale (K_tot + 1)) 0 ≤
      A_scale / (2 : ℝ) ^ (K_tot + 1) := by
    nlinarith only [hsq_le, le_max_right (v n x - dysonIterLevel lam_base A_scale (K_tot + 1)) 0,
      show (0 : ℝ) < A_scale / (2 : ℝ) ^ (K_tot + 1) by positivity]
  have hlam_top : dysonIterLevel lam_base A_scale (K_tot + 1) +
      A_scale / (2 : ℝ) ^ (K_tot + 1) = lam_base + A_scale := by
    dsimp only [dysonIterLevel]; rw [one_div_pow]; ring
  linarith only [le_max_left (v n x - dysonIterLevel lam_base A_scale (K_tot + 1)) 0,
    hmax_le, hlam_top]

/-- **Unified two-phase De Giorgi `L² → L^∞` iteration** along `dysonChain` and `dysonProp`:
for any bulk margin `κ' ∈ (0, 1 / 2)`, weighted `L¹` cap `C_E1 ≥ 0`, initial `L^∞_t L²_x` cap
`C_S0 > 0`, rigidity-deficit exponent `α ∈ (0, 1 / 3)`, and stretched-exponential tail exponent
`β ∈ (0, 1 - 3 * α)`, if a nonnegative solution `v` bounded by `M_v` satisfies weighted `L¹`
truncation bound `C_E1`, localized `L^∞_t L²_x` cap `C_S0`, and localized `L²_t L²_x` smallness
below the universal threshold `V₀_thr(κ', C_E1)` at level `lam_base`, then outside an event of
probability at most
`exp (-c_dg * (N * r_inf) ^ β) + dysonDeGiorgiStepError C_h h R_G N r_inf r_gap A_scale M_v`,
we have `v n x ≤ lam_base + A_scale` for all `L / 2 ≤ n ≤ L` and `|z n x - γ_i| ≤ r_inf`. -/
theorem prob_degiorgi_linfty_compl_le {κ' C_E1 C_S0 α β : ℝ}
    (hκ' : κ' ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hCE1 : 0 ≤ C_E1) (hCS0 : 0 < C_S0)
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 3)) (hβ : β ∈ Set.Ioo (0 : ℝ) (1 - 3 * α)) :
    ∃ V₀_thr > (0 : ℝ), ∃ c_dg > (0 : ℝ), ∃ C_dg > (0 : ℝ), ∃ C_h > (0 : ℝ),
      ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ (N K k₀ L : ℕ), N₀ ≤ N → ∀ (hkL : k₀ + L ≤ K),
      ∀ {h δ_rig r_inf d R_min r_gap R_G M_v lam_base A_scale : ℝ},
        0 < h → h ≤ 1 / 2 → 0 ≤ δ_rig → δ_rig ≤ κ' / 32 →
        0 < r_inf → 2 * r_inf ≤ d → r_inf ≤ κ' / 100 →
        2 * r_inf ≤ (L : ℝ) * h → (L : ℝ) * h ≤ 4 * r_inf →
        C_dg ≤ (N : ℝ) * r_inf →
        1 ≤ R_min → R_min ≤ ((N : ℝ) * r_inf) ^ (1 - α) →
        (N : ℝ) * δ_rig ≤ R_min →
        0 < r_gap → 0 ≤ R_G → 0 ≤ M_v → 0 ≤ lam_base → 0 < A_scale →
        Real.sqrt (1 - Real.exp (-h)) * R_G ≤
          Real.sqrt (1 - (1 - Real.exp (-h))) * r_gap / 8 →
        dysonDeGiorgiStepError C_h h R_G N r_inf r_gap A_scale M_v ≤ 1 →
        ∀ (x₀ : Fin N → ℝ) (i : Fin N),
          κ' * (N : ℝ) ≤ (i.val : ℝ) + 1 → (i.val : ℝ) + 1 ≤ (1 - κ') * (N : ℝ) →
          ∀ {f₀ : (Fin K → Fin N × Fin N → ℝ) → Fin N → ℝ},
            (∀ x : Fin N, Measurable fun g ↦ f₀ g x) →
            (∀ g₁ g₂ : Fin K → Fin N × Fin N → ℝ,
              (∀ r : Fin K, r.val < k₀ → g₁ r = g₂ r) → f₀ g₁ = f₀ g₂) →
            (∀ g x, 0 ≤ f₀ g x ∧ f₀ g x ≤ M_v) →
            let δ : ℝ := 1 - Real.exp (-h)
            let z₀ : ℝ := semicircleClassicalLocation N i.rev
            let z (g : Fin K → Fin N × Fin N → ℝ) (m : ℕ) :=
              dysonChain δ (extendNoise g) x₀ (k₀ + m)
            let v g m := dysonProp
              (fun j ↦ dysonRate (dysonChain δ (extendNoise g) x₀ j)) h k₀ (k₀ + m) *ᵥ f₀ g
            let R : ℝ := (N : ℝ) * r_inf
            ∃ Bad : Set (Fin K → Fin N × Fin N → ℝ),
              (dysonChainMeasure N K).real Bad ≤
                Real.exp (-c_dg * R ^ β) +
                  dysonDeGiorgiStepError C_h h R_G N r_inf r_gap A_scale M_v ∧
              ∀ g, g ∉ Bad →
                dysonGoodTraj k₀ L hkL δ x₀ κ' δ_rig r_gap R_G g →
                (∀ m < L, ∑ y : Fin N, polyWeight z₀ d (z g m y) *
                  max (v g m y - lam_base) 0 ≤ C_E1 * (R * A_scale)) →
                (∀ m < L, ∑ x ∈ Finset.univ.filter (fun x : Fin N ↦ |z g m x - z₀| ≤ 2 * r_inf),
                  max (v g m x - lam_base) 0 ^ 2 ≤ C_S0 * (A_scale ^ 2 * R)) →
                (∑ m ∈ Finset.range L, h *
                  (∑ x ∈ Finset.univ.filter (fun x : Fin N ↦ |z g m x - z₀| ≤ 2 * r_inf),
                    max (v g m x - lam_base) 0 ^ 2) ≤ V₀_thr * (A_scale ^ 2 * R * r_inf)) →
                ∀ n, L / 2 ≤ n → n ≤ L → ∀ x : Fin N, |z g n x - z₀| ≤ r_inf →
                  v g n x ≤ lam_base + A_scale := by
  obtain ⟨C_tr, hCtr_pos, N_tr, hN_tr, htr⟩ := prob_trunc_caccioppoli_compl_le hκ'
  have hκ'_pos : 0 < κ' := hκ'.1
  have hα_pos : 0 < α := hα.1
  have hα_lt : α < 1 / 3 := hα.2
  have hβ_pos : 0 < β := hβ.1
  have hβ_lt : β < 1 - 3 * α := hβ.2
  have hρmin_pos : 0 < bulkMinDensity κ' := bulkMinDensity_pos hκ'
  have hρmin_le1 : bulkMinDensity κ' ≤ 1 :=
    (bulkMinDensity_le_inv_pi κ').trans (inv_le_one_of_one_le₀ (by linarith only [Real.two_le_pi]))
  set c_N : ℝ := bulkMinDensity κ' ^ 2 / 2
  have hcN_pos : 0 < c_N := by dsimp only [c_N]; positivity
  have hcN_le : c_N ≤ 1 / 2 := by
    dsimp only [c_N]; nlinarith only [hρmin_pos, hρmin_le1]
  set C_E : ℝ := 8 + 4 * (C_tr + 16 + 64 / κ' ^ 2) + 128 * C_E1
  have hCE8 : 8 ≤ C_E := by
    dsimp only [C_E]
    have : 0 ≤ 4 * (C_tr + 16 + 64 / κ' ^ 2) + 128 * C_E1 := by positivity
    linarith only [this]
  have hCE_pos : 0 < C_E := by linarith only [hCE8]
  set C₁ : ℝ := max 1 (2 * Real.sqrt (40 / c_N) * C_E + 4 * Real.sqrt (40 / c_N) +
    (16 / c_N) * C_E + 32 / c_N)
  have hC₁_ge1 : 1 ≤ C₁ := le_max_left _ _
  have hC₁_pos : 0 < C₁ := by linarith only [hC₁_ge1]
  set V₀_thr : ℝ := (1 / (9 * C₁ ^ 2 * (16 : ℝ) ^ 4)) * (1 / 2 : ℝ)
  have hV₀_pos : 0 < V₀_thr := by dsimp only [V₀_thr]; positivity
  set γ : ℝ := α / 2
  have hγ_pos : 0 < γ := by dsimp only [γ]; linarith only [hα_pos]
  set ε : ℝ := min ((1 - 3 * α - β) / 2) (min (α / 4) (min (β / 4) (1 / 5)))
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    exact lt_min (by linarith only [hβ_lt])
      (lt_min (by linarith only [hα_pos]) (lt_min (by linarith only [hβ_pos]) (by norm_num)))
  have hε_le_gap : ε ≤ (1 - 3 * α - β) / 2 := min_le_left _ _
  have hε_le_α4 : ε ≤ α / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_le_β4 : ε ≤ β / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_le_15 : ε ≤ 1 / 5 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hβε : β + ε ≤ 1 - 3 * α := by linarith only [hε_le_gap, hβ_lt]
  have hαγε_pos : 0 < α - γ - ε := by dsimp only [γ]; linarith only [hε_le_α4, hα_pos]
  have hαε_pos : 0 < α - ε := by linarith only [hε_le_α4, hα_pos]
  have hβε_sub_pos : 0 < β - ε := by linarith only [hε_le_β4, hβ_pos]
  set K₂ : ℕ := Nat.ceil (1 / γ) + 1
  have hK₂γ : 1 ≤ (K₂ : ℝ) * γ := by
    have h1 : 1 / γ ≤ (K₂ : ℝ) := by
      have hceil : 1 / γ ≤ (Nat.ceil (1 / γ) : ℝ) := Nat.le_ceil _
      have hinc : (Nat.ceil (1 / γ) : ℝ) ≤ (K₂ : ℝ) := by
        dsimp only [K₂]; push_cast; linarith
      exact hceil.trans hinc
    exact (div_le_iff₀ hγ_pos).mp h1
  set δ_end : ℝ := (K₂ : ℝ) * γ + 2 * α - 1 - 2 * ε
  have hδend_pos : 0 < δ_end := by dsimp only [δ_end]; linarith only [hK₂γ, hε_le_α4, hα_pos]
  set C_poly : ℝ := (16 : ℝ) ^ (K₂ + 2) * (7 / ε) ^ 7
  have hCpoly_ge1 : 1 ≤ C_poly := by
    dsimp only [C_poly]
    have h7ε : (1 : ℝ) ≤ 7 / ε := (one_le_div hε_pos).mpr (by linarith only [hε_le_15])
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ h7ε)
  have hCpoly_pos : 0 < C_poly := by linarith only [hCpoly_ge1]
  set c_raw : ℝ := min (V₀_thr / (512 * C_S0)) (1 / (2048 * C_poly * (C_E + 3)))
  have hcraw_pos : 0 < c_raw := by dsimp only [c_raw]; positivity
  set c_dg : ℝ := c_raw / 2
  have hcdg_pos : 0 < c_dg := by dsimp only [c_dg]; positivity
  set C_η_fac : ℝ := 2 * Real.sqrt (40 / c_N) + 16 / c_N
  have hCη_ge1 : 1 ≤ C_η_fac := by
    dsimp only [C_η_fac]
    have h1 : (32 : ℝ) ≤ 16 / c_N := (le_div_iff₀ hcN_pos).mpr (by linarith only [hcN_le])
    have h2 : 0 ≤ 2 * Real.sqrt (40 / c_N) := by positivity
    linarith only [h1, h2]
  have hCηfac_pos : 0 < C_η_fac := by linarith only [hCη_ge1]
  set C_η : ℝ := 24 * (3 * C₁) ^ 2 * C_η_fac * (C_E + 3) * C_poly ^ 5
  have hCη_pos : 0 < C_η := by dsimp only [C_η]; positivity
  set C_dg : ℝ := max (max 3 ((3 * C₁ * C_poly) ^ (1 / (α - γ - ε))))
    (max (max ((8 * (C_E + 3) * C_poly ^ 2) ^ (1 / δ_end)) ((32 * C_poly) ^ (1 / (α - ε))))
      ((4 * C_poly / c_dg) ^ (1 / (β - ε))))
  have hCdg_ge3 : 3 ≤ C_dg := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCdg_pos : 0 < C_dg := by linarith only [hCdg_ge3]
  set C_h : ℝ := max (8 * C_poly)
    (max (8 * (10 : ℝ) ^ 11 * (4 * C_poly) ^ 3 * C_η)
      (512 * (10 : ℝ) ^ 4 * C_poly * (4 * C_poly) ^ 4 * C_η ^ 2))
  have hCh_pos : 0 < C_h := by dsimp only [C_h]; positivity
  refine ⟨V₀_thr, hV₀_pos, c_dg, hcdg_pos, C_dg, hCdg_pos, C_h, hCh_pos,
    max N_tr (Nat.ceil (32 / κ') + 1), le_trans hN_tr (le_max_left _ _), ?_⟩
  intro N K k₀ L hN hkL h δ_rig r_inf d R_min r_gap R_G M_v lam_base A_scale
    hh0 hh1 hδ0 hδκ hr_inf hr_d hr_κ hLh_lo hLh_hi hR_ge hRmin1 hRmin_le hNδ hr hRG hMv
    hlam_b hA hsmall herr1 x₀ i hi1 hi2 f₀ hf₀_meas hf₀_adapt hf₀_bd δ z₀ z v R
  let err_h : ℝ := dysonDeGiorgiStepError C_h h R_G N r_inf r_gap A_scale M_v
  have hN_tr' : N_tr ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans hN_tr hN_tr'
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hκN32 : 32 ≤ κ' * (N : ℝ) := by
    have h1 : (Nat.ceil (32 / κ') : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.le_of_succ_le (le_trans (le_max_right _ _) hN)
    linarith only [(div_le_iff₀ hκ'_pos).mp (le_trans (Nat.le_ceil _) h1)]
  have hR_ge3 : 3 ≤ R := le_trans hCdg_ge3 hR_ge
  have hR_pos : 0 < R := by linarith only [hR_ge3]
  have hR_ge1 : 1 ≤ R := by linarith only [hR_ge3]
  have hR_le_N : R ≤ (N : ℝ) := by
    dsimp only [R]; have hr1 : r_inf ≤ 1 := by linarith only [hr_κ, hκ'.2]
    nlinarith only [hr1, hN_pos]
  obtain ⟨K₁₀, hK₁₀_dec, hK₁₀_16⟩ := exists_degiorgi_K1 hR_ge3
  let K₁ : ℕ := K₁₀ + 1
  let K_tot : ℕ := K₁ + K₂
  have hR_lin : 3 * C₁ * C_poly ≤ R ^ (α - γ - ε) :=
    le_rpow_of_rpow_inv_le (by positivity) hαγε_pos
      (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR_ge)
  have hR_exp : 4 * C_poly / (c_raw / 2) ≤ R ^ (β - ε) :=
    le_rpow_of_rpow_inv_le (by positivity) hβε_sub_pos
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hR_ge))
  have hR_end : 8 * (C_E + 3) * C_poly ^ 2 ≤ R ^ δ_end :=
    le_rpow_of_rpow_inv_le (by positivity) hδend_pos
      (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hR_ge)
  have hR_w : 32 * C_poly ≤ R ^ (α - ε) :=
    le_rpow_of_rpow_inv_le (by positivity) hαε_pos
      (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hR_ge)
  obtain ⟨h16_Ktot_le, hS_lin_strong, hKtot_cnt, hExp_tot⟩ :=
    degiorgi_iter_setup hC₁_pos hcraw_pos hR_ge3 hε_pos hK₁₀_16 hR_lin hR_exp
  let ρ : ℝ := R ^ (-α)
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hR_pos _
  have hρ_le1 : ρ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR_ge1 (by linarith only [hα_pos])
  have hRmin_ρ : R_min / R ≤ ρ := by
    rw [div_le_iff₀ hR_pos]
    calc R_min ≤ R ^ (1 - α) := hRmin_le
      _ = ρ * R := by
          dsimp only [ρ]
          conv_rhs => rhs; rw [← Real.rpow_one R]
          rw [← Real.rpow_add hR_pos]; congr 1; ring
  have hRmin_le_R : R_min ≤ R := by
    have h1 := (div_le_iff₀ hR_pos).mp hRmin_ρ
    nlinarith only [h1, hρ_le1, hR_pos]
  have hS_lin : 3 * C₁ * (16 : ℝ) ^ K_tot * ρ ≤ 1 :=
    hS_lin_strong.trans (Real.rpow_le_one_of_one_le_of_nonpos hR_ge1 (by linarith only [hγ_pos]))
  let η_rem : ℝ :=
    1 / (24 * (3 * C₁) ^ 2 * C_η_fac * (C_E + 3) * ((16 : ℝ) ^ K_tot) ^ 5 * R)
  have hηrem_pos : 0 < η_rem := by dsimp only [η_rem]; positivity
  let η : ℝ := (2 * Real.sqrt (40 / c_N) * (2 : ℝ) ^ K_tot + 16 / c_N) * η_rem
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hηrem_le_η : η_rem ≤ η := by
    dsimp only [η]
    have h1 : (1 : ℝ) ≤ 16 / c_N := (le_div_iff₀ hcN_pos).mpr (by linarith only [hcN_le])
    have h2 : 0 ≤ 2 * Real.sqrt (40 / c_N) * (2 : ℝ) ^ K_tot := by positivity
    nlinarith only [h1, h2, hηrem_pos]
  have hη_le : η ≤ C_η_fac * (16 : ℝ) ^ K_tot * η_rem := by
    dsimp only [η, C_η_fac]
    have h2_le : (2 : ℝ) ^ K_tot ≤ (16 : ℝ) ^ K_tot :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) K_tot
    have h1_le : (1 : ℝ) ≤ (16 : ℝ) ^ K_tot := one_le_pow₀ (by norm_num)
    have hnn1 : 0 ≤ 2 * Real.sqrt (40 / c_N) := by positivity
    have hnn2 : 0 ≤ 16 / c_N := by positivity
    have h1 : 2 * Real.sqrt (40 / c_N) * (2 : ℝ) ^ K_tot + 16 / c_N ≤
        (2 * Real.sqrt (40 / c_N) + 16 / c_N) * (16 : ℝ) ^ K_tot := by
      nlinarith only [h2_le, h1_le, hnn1, hnn2]
    exact mul_le_mul_of_nonneg_right h1 hηrem_pos.le
  have hS_err : (3 * C₁ * (16 : ℝ) ^ K_tot) ^ 2 * (3 * η) ≤ 1 := by
    have h16_1 : (1 : ℝ) ≤ (16 : ℝ) ^ K_tot := one_le_pow₀ (by norm_num)
    calc (3 * C₁ * (16 : ℝ) ^ K_tot) ^ 2 * (3 * η)
        ≤ (3 * C₁ * (16 : ℝ) ^ K_tot) ^ 2 * (3 * (C_η_fac * (16 : ℝ) ^ K_tot * η_rem)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη_le (by norm_num)) (by positivity)
      _ = 1 / (8 * (C_E + 3) * ((16 : ℝ) ^ K_tot) ^ 2 * R) := by
          dsimp only [η_rem]
          field_simp [hC₁_pos.ne', hCηfac_pos.ne', hCE_pos.ne', hR_pos.ne']; ring
      _ ≤ 1 := div_le_one_of_le₀ (by
          have hp : 1 ≤ ((16 : ℝ) ^ K_tot) ^ 2 * R :=
            one_le_mul_of_one_le_of_one_le (one_le_pow₀ h16_1) hR_ge1
          nlinarith only [hCE8, hp]) (by positivity)
  let V_det : ℕ → ℝ := Nat.rec V₀_thr (fun k Vk ↦
    C₁ * (16 : ℝ) ^ k * Vk * Real.sqrt Vk + C₁ * (16 : ℝ) ^ k * ρ * Vk + η)
  have hVdet_pos : ∀ k, 0 < V_det k := fun k ↦ by
    induction k with
    | zero => exact hV₀_pos
    | succ k ih =>
      change 0 < C₁ * (16 : ℝ) ^ k * V_det k * Real.sqrt (V_det k) +
        C₁ * (16 : ℝ) ^ k * ρ * V_det k + η
      have h1 : 0 ≤ C₁ * (16 : ℝ) ^ k * V_det k * Real.sqrt (V_det k) +
        C₁ * (16 : ℝ) ^ k * ρ * V_det k := by positivity
      linarith only [h1, hη_pos]
  have hVdet_le1 : ∀ k ≤ K_tot, V_det k ≤ 1 :=
    degiorgi_seq_le_one (fun k ↦ (hVdet_pos k).le) hC₁_ge1 hρ_pos hη_pos.le hS_lin hS_err le_rfl
      (fun k _ ↦ le_rfl)
  have hVdet_end : V_det K_tot ≤
      max ((3 * C₁ * (16 : ℝ) ^ K_tot * ρ) ^ K₂ * ρ ^ 2) (3 * η) := by
    have hK₁_bd : (1 / (9 * C₁ ^ 2 * (16 : ℝ) ^ 4)) * (1 / (16 : ℝ) ^ 2) ^ K₁ *
        (1 / 2 : ℝ) ^ (degiorgiExp K₁) ≤ ρ ^ 2 := by
      have h1 : (1 / (9 * C₁ ^ 2 * (16 : ℝ) ^ 4)) * (1 / (16 : ℝ) ^ 2) ^ K₁ ≤ 1 := by
        have ha : 1 / (9 * C₁ ^ 2 * (16 : ℝ) ^ 4) ≤ 1 :=
          div_le_one_of_le₀ (by nlinarith only [one_le_pow₀ (n := 2) hC₁_ge1]) (by positivity)
        have hb : (1 / (16 : ℝ) ^ 2) ^ K₁ ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
        nlinarith only [ha, hb, show (0 : ℝ) ≤ (1 / (16 : ℝ) ^ 2) ^ K₁ by positivity]
      have hdec1 : (1 / 2 : ℝ) ^ (degiorgiExp K₁) ≤ R ^ (-(3 / 4 : ℝ)) := by
        dsimp only [K₁]
        rw [degiorgiExp_succ, mul_comm, Real.rpow_mul (by norm_num)]
        calc ((1 / 2 : ℝ) ^ (degiorgiExp K₁₀)) ^ (3 / 2 : ℝ)
            ≤ (R ^ (-(1 / 2 : ℝ))) ^ (3 / 2 : ℝ) :=
              Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hK₁₀_dec (by norm_num)
          _ = R ^ (-(3 / 4 : ℝ)) := by rw [← Real.rpow_mul hR_pos.le]; norm_num
      have h2 : ρ ^ 2 = R ^ (-(2 * α)) := by
        dsimp only [ρ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]; congr 1; ring
      have h34 : R ^ (-(3 / 4 : ℝ)) ≤ R ^ (-(2 * α)) :=
        Real.rpow_le_rpow_of_exponent_le hR_ge1 (by linarith only [hα_lt])
      rw [h2]
      calc _ ≤ 1 * (1 / 2 : ℝ) ^ (degiorgiExp K₁) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (by norm_num) _)
        _ = (1 / 2 : ℝ) ^ (degiorgiExp K₁) := one_mul _
        _ ≤ R ^ (-(3 / 4 : ℝ)) := hdec1
        _ ≤ R ^ (-(2 * α)) := h34
    exact degiorgi_two_phase_decay (V := V_det) (C₁ := C₁) (B := 16) (ρ := ρ) (η := η)
      (K₁ := K₁) (K₂ := K₂) (fun k ↦ (hVdet_pos k).le) hC₁_ge1 (by norm_num) hρ_pos hη_pos.le
      hS_lin hS_err le_rfl hK₁_bd (fun k _ ↦ le_rfl)
  let r_rad : ℕ → ℝ := dysonIterRadius r_inf
  let r₁_seq : ℕ → ℝ := fun k ↦ r_rad (k + 1)
  let w_seq : ℕ → ℝ := dysonIterWidth r_inf
  let r₂_seq : ℕ → ℝ := fun k ↦ r₁_seq k + w_seq k
  let lam_seq : ℕ → ℝ := dysonIterLevel lam_base A_scale
  let E_det : ℕ → ℝ := dysonIterEnergy C_E ρ η_rem A_scale R V_det
  let S_prev : ℕ → ℝ := dysonIterPrevSup C_E C_S0 ρ η_rem A_scale R V_det
  let I_prev : ℕ → ℝ := fun k ↦ V_det k * (A_scale ^ 2 * R * r_inf)
  let V_cap : ℕ → ℝ := dysonIterVarCap C_E C_S0 V₀_thr ρ η_rem A_scale R V_det
  let lam_diag : ℕ → ℝ := dysonIterDiagThresh ρ A_scale R V_det
  let lam_err : ℝ := (η_rem / 8) * (A_scale ^ 2 * R)
  have hlam_err_pos : 0 < lam_err := by dsimp only [lam_err]; positivity
  have hEdet_pos : ∀ k, 0 < E_det k := fun k ↦ by
    dsimp only [E_det, dysonIterEnergy]
    have h1 : 0 ≤ C_E * (8 : ℝ) ^ k * V_det k + 2 * ρ * V_det k := by
      have := hVdet_pos k; positivity
    exact mul_pos (by linarith only [h1, hηrem_pos]) (by positivity)
  have hSprev_nn : ∀ k, 0 ≤ S_prev k := fun k ↦ by
    cases k with
    | zero => dsimp only [S_prev, dysonIterPrevSup]; positivity
    | succ j => exact (hEdet_pos j).le
  have hVcap_pos : ∀ k, 0 < V_cap k := fun k ↦ by
    cases k with
    | zero => dsimp only [V_cap, dysonIterVarCap]; positivity
    | succ j =>
      dsimp only [V_cap, dysonIterVarCap]
      have := hEdet_pos j; have := hVdet_pos (j + 1); positivity
  have hlam_diff : ∀ k, lam_seq (k + 1) - lam_seq k = A_scale / (2 : ℝ) ^ (k + 1) := fun k ↦ by
    dsimp only [lam_seq, dysonIterLevel]
    rw [show (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k / 2 by rw [pow_succ]; ring, one_div_pow]; ring
  have hw_min_eq : ∀ k ≤ K_tot, r_inf / (4 * C_poly * R ^ ε) ≤ w_seq k := fun k hk ↦ by
    have h2_le : (2 : ℝ) ^ (k + 2) ≤ 4 * C_poly * R ^ ε := by
      calc (2 : ℝ) ^ (k + 2) = 4 * (2 : ℝ) ^ k := by rw [pow_add]; norm_num; ring
        _ ≤ 4 * (16 : ℝ) ^ K_tot := by
            have h1 : (2 : ℝ) ^ k ≤ (16 : ℝ) ^ k :=
              pow_le_pow_left₀ (by norm_num) (by norm_num) k
            have h2 : (16 : ℝ) ^ k ≤ (16 : ℝ) ^ K_tot := pow_le_pow_right₀ (by norm_num) hk
            linarith only [h1, h2]
        _ ≤ 4 * (C_poly * R ^ ε) := mul_le_mul_of_nonneg_left h16_Ktot_le (by norm_num)
        _ = 4 * C_poly * R ^ ε := by ring
    dsimp only [w_seq, dysonIterWidth]
    rw [one_div_pow, mul_one_div]
    exact div_le_div_of_nonneg_left hr_inf.le (by positivity) h2_le
  have hinv_ηR : 1 / (η_rem * R) ≤ C_η * (N : ℝ) := by
    have heq : 1 / (η_rem * R) =
        24 * (3 * C₁) ^ 2 * C_η_fac * (C_E + 3) * ((16 : ℝ) ^ K_tot) ^ 5 := by
      dsimp only [η_rem]; field_simp [hC₁_pos.ne', hCηfac_pos.ne', hCE_pos.ne', hR_pos.ne']
    rw [heq]
    have h5 : ((16 : ℝ) ^ K_tot) ^ 5 ≤ C_poly ^ 5 * (N : ℝ) := by
      calc ((16 : ℝ) ^ K_tot) ^ 5 ≤ (C_poly * R ^ ε) ^ 5 :=
            pow_le_pow_left₀ (by positivity) h16_Ktot_le 5
        _ = C_poly ^ 5 * (R ^ ε) ^ 5 := by ring
        _ = C_poly ^ 5 * R ^ (5 * ε) := by
            rw [← Real.rpow_natCast (R ^ ε) 5, ← Real.rpow_mul hR_pos.le]; congr 2; push_cast; ring
        _ ≤ C_poly ^ 5 * R := by
            have h1 : R ^ (5 * ε) ≤ R := by
              conv_rhs => rw [← Real.rpow_one R]
              exact Real.rpow_le_rpow_of_exponent_le hR_ge1 (by linarith only [hε_le_15])
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ C_poly ^ 5 * (N : ℝ) := mul_le_mul_of_nonneg_left hR_le_N (by positivity)
    calc 24 * (3 * C₁) ^ 2 * C_η_fac * (C_E + 3) * ((16 : ℝ) ^ K_tot) ^ 5
        ≤ 24 * (3 * C₁) ^ 2 * C_η_fac * (C_E + 3) * (C_poly ^ 5 * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = C_η * (N : ℝ) := by dsimp only [C_η]; ring
  have hRε_le_N : R ^ ε ≤ (N : ℝ) :=
    ((Real.rpow_le_rpow_of_exponent_le hR_ge1 (by linarith only [hε_le_15])).trans_eq
      (Real.rpow_one R)).trans hR_le_N
  have h1_w_le : ∀ k ≤ K_tot, 1 + 1 / w_seq k ≤ 4 * C_poly * (N : ℝ) * (1 + 1 / r_inf) :=
    fun k hk ↦ by
      have hw_lo := hw_min_eq k hk
      have hw_pos : 0 < w_seq k := by dsimp only [w_seq, dysonIterWidth]; positivity
      have h1 : 1 / w_seq k ≤ 4 * C_poly * R ^ ε / r_inf := by
        rw [div_le_iff₀ hw_pos]
        have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * C_poly * R ^ ε)).mp hw_lo
        rw [div_mul_eq_mul_div, le_div_iff₀ hr_inf]; linarith only [h2]
      have h2 : 4 * C_poly * R ^ ε / r_inf ≤ 4 * C_poly * (N : ℝ) * (1 / r_inf) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hRε_le_N (by positivity)) (by positivity)
      have h3 : (1 : ℝ) ≤ 4 * C_poly * (N : ℝ) := by nlinarith only [hCpoly_ge1, hN_ge1]
      linarith only [h1, h2, h3]
  have hN_w_ge : ∀ k ≤ K_tot, 8 * R_min ≤ (N : ℝ) * w_seq k := fun k hk ↦ by
    calc 8 * R_min ≤ 8 * R ^ (1 - α) := by linarith only [hRmin_le]
      _ = (32 * C_poly * R ^ (1 - α)) / (4 * C_poly) := by
          field_simp [hCpoly_pos.ne']; ring
      _ ≤ (R ^ (α - ε) * R ^ (1 - α)) / (4 * C_poly) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hR_w (by positivity)) (by positivity)
      _ = R / (4 * C_poly * R ^ ε) := by
          rw [← Real.rpow_add hR_pos, div_eq_div_iff (by positivity) (by positivity)]
          calc R ^ (α - ε + (1 - α)) * (4 * C_poly * R ^ ε)
              = 4 * C_poly * (R ^ (1 - ε) * R ^ ε) := by
                have heq : α - ε + (1 - α) = 1 - ε := by ring
                rw [heq]; ring
            _ = 4 * C_poly * R := by
                rw [← Real.rpow_add hR_pos, sub_add_cancel, Real.rpow_one]
            _ = R * (4 * C_poly) := by ring
      _ = (N : ℝ) * (r_inf / (4 * C_poly * R ^ ε)) := by dsimp only [R]; ring
      _ ≤ (N : ℝ) * w_seq k := mul_le_mul_of_nonneg_left (hw_min_eq k hk) hN_pos.le
  have hsh_le1 : Real.sqrt h ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hh1])
  have hh_le_sh : h ≤ Real.sqrt h := by
    have : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh0.le
    nlinarith only [this, hsh_le1, Real.sqrt_nonneg h]
  have hL_pow : 2 ^ (K_tot + 4) ≤ L := by
    have hprod : 8 * C_poly * Real.sqrt h * (N : ℝ) * (1 / r_inf) ≤ 1 := by
      have hN19 : (N : ℝ) ≤ (N : ℝ) ^ 9 := le_self_pow₀ hN_ge1 (by norm_num)
      have hr14 : 1 / r_inf ≤ (1 + 1 / r_inf) ^ 4 :=
        (le_add_of_nonneg_left zero_le_one).trans
          (le_self_pow₀ (le_add_of_nonneg_right (by positivity)) (by norm_num))
      have hc : 1 ≤ (1 + R_G) ^ 9 * (1 + 1 / r_gap) ^ 6 * (1 + 1 / A_scale) ^ 4 * (1 + M_v) ^ 4 :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [hRG]))
            (one_le_pow₀ (le_add_of_nonneg_right (by positivity))))
          (one_le_pow₀ (le_add_of_nonneg_right (by positivity))))
          (one_le_pow₀ (by linarith only [hMv]))
      have h1 : 8 * C_poly * Real.sqrt h * (N : ℝ) * (1 / r_inf) ≤ err_h := by
        dsimp only [err_h, dysonDeGiorgiStepError]
        calc 8 * C_poly * Real.sqrt h * (N : ℝ) * (1 / r_inf)
            ≤ C_h * Real.sqrt h * (N : ℝ) ^ 9 * (1 + 1 / r_inf) ^ 4 := by
              have hC : 8 * C_poly ≤ C_h := le_max_left _ _
              gcongr
          _ ≤ C_h * Real.sqrt h * (N : ℝ) ^ 9 * (1 + 1 / r_inf) ^ 4 *
                ((1 + R_G) ^ 9 * (1 + 1 / r_gap) ^ 6 * (1 + 1 / A_scale) ^ 4 * (1 + M_v) ^ 4) :=
              le_mul_of_one_le_right (by positivity) hc
          _ = _ := by ac_rfl
      exact h1.trans herr1
    have h2K : ((2 ^ (K_tot + 4) : ℕ) : ℝ) ≤ (L : ℝ) := by
      push_cast
      have h1 : (2 : ℝ) ^ (K_tot + 4) ≤ 16 * C_poly * (N : ℝ) := by
        calc (2 : ℝ) ^ (K_tot + 4) = 16 * (2 : ℝ) ^ K_tot := by rw [pow_add]; norm_num; ring
          _ ≤ 16 * (16 : ℝ) ^ K_tot := by gcongr; norm_num
          _ ≤ 16 * (C_poly * R ^ ε) := by gcongr
          _ ≤ 16 * (C_poly * (N : ℝ)) := by gcongr
          _ = 16 * C_poly * (N : ℝ) := by ring
      have h2 : 16 * C_poly * (N : ℝ) ≤ 2 * r_inf / Real.sqrt h := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr hh0)]
        have h3 : 8 * C_poly * Real.sqrt h * (N : ℝ) ≤ r_inf := by
          rw [mul_one_div, div_le_one hr_inf] at hprod; exact hprod
        linarith only [h3]
      exact h1.trans (h2.trans ((div_le_div_of_nonneg_left (by positivity) hh0 hh_le_sh).trans
        ((div_le_iff₀ hh0).mpr hLh_lo)))
    exact_mod_cast h2K
  have hlevel : ∀ k ≤ K_tot,
      let s₀ := dgTime L k
      let r₁ := r₁_seq k
      let r₂ := r₂_seq k
      let w := w_seq k
      let φ := smoothBump z₀ r₁ r₂
      ∃ Bad_k : Set (Fin K → Fin N × Fin N → ℝ),
        (dysonChainMeasure N K).real Bad_k ≤
          2 * Real.exp (-c_raw * R ^ β) + err_h / (2 * C_poly * R ^ ε) ∧
        ∀ g, g ∉ Bad_k →
          dysonGoodTraj k₀ L hkL δ x₀ κ' δ_rig r_gap R_G g →
          (∀ m ∈ Finset.Ico s₀ L, ∑ y : Fin N, polyWeight z₀ d (z g m y) *
            max (v g m y - lam_seq k) 0 ≤ C_E1 * (R * A_scale)) →
          (∀ m ∈ Finset.Ico s₀ L,
            ∑ x ∈ Finset.univ.filter (fun x : Fin N ↦ |z g m x - z₀| ≤ r_rad k),
            max (v g m x - lam_seq k) 0 ^ 2 ≤ S_prev k) →
          (∑ m ∈ Finset.Ico s₀ L, h *
            ∑ x ∈ Finset.univ.filter (fun x : Fin N ↦ |z g m x - z₀| ≤ r_rad k),
              max (v g m x - lam_seq k) 0 ^ 2 ≤ I_prev k) →
          ∀ s n, s₀ ≤ s → s ≤ n → n ≤ L →
            ((∑ x : Fin N, φ (z g n x) ^ 2 * max (v g n x - lam_seq (k + 1)) 0 ^ 2) -
              ∑ x : Fin N, φ (z g s x) ^ 2 * max (v g s x - lam_seq (k + 1)) 0 ^ 2) +
              (1 / 2 : ℝ) * ∑ m ∈ Finset.Ico s n, h *
                (∑ x : Fin N, ∑ y : Fin N, dysonRate (z g m) x y *
                  (φ (z g m x) * max (v g m x - lam_seq (k + 1)) 0 -
                    φ (z g m y) * max (v g m y - lam_seq (k + 1)) 0) ^ 2) ≤
              ((C_tr + 16 + 64 / κ' ^ 2) / w +
                4 * (C_E1 * (R * A_scale)) / ((N : ℝ) * w ^ 2 * (lam_seq (k + 1) - lam_seq k))) *
                ∑ m ∈ Finset.Ico s n, h *
                  (∑ x ∈ Finset.univ.filter (fun x : Fin N ↦ |z g m x - z₀| ≤ r_rad k),
                    max (v g m x - lam_seq k) 0 ^ 2) +
                (2 * ρ * V_det k + η_rem) * (A_scale ^ 2 * R) := by
    intro k hk s₀ r₁ r₂ w φ
    let L_k : ℕ := L - s₀
    have hs₀_le_L : s₀ ≤ L := by have := dgTime_le_quarter L k; omega
    have hw_pos : 0 < w := by dsimp only [w, w_seq, dysonIterWidth]; positivity
    have hr1_pos : 0 < r₁ := by dsimp only [r₁, r₁_seq, r_rad, dysonIterRadius]; positivity
    have hr12 : r₁ < r₂ := by dsimp only [r₂, r₂_seq]; linarith only [hw_pos]
    have hr2_w_eq : r₂ + w = r_rad k := by
      dsimp only [r₂, r₂_seq, r₁, r₁_seq, w, w_seq, r_rad, dysonIterRadius, dysonIterWidth]
      rw [show (1 / 2 : ℝ) ^ (k + 2) = (1 / 2 : ℝ) ^ k * (1 / 4) by ring,
        show (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k * (1 / 2) by ring]
      ring
    have hr_rad_le : r_rad k ≤ 2 * r_inf := by
      dsimp only [r_rad, dysonIterRadius]
      have hp : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith only [hr_inf, hp]
    have hr2_sub : r₂ - r₁ = w := by dsimp only [r₂, r₂_seq]; ring
    have hr3d : r₂ + (r₂ - r₁) ≤ d := by rw [hr2_sub, hr2_w_eq]; exact hr_rad_le.trans hr_d
    have hr3κ : r₂ + (r₂ - r₁) ≤ κ' / 16 := by
      rw [hr2_sub, hr2_w_eq]; linarith only [hr_rad_le, hr_κ, hκ'_pos]
    have hNw : 1 ≤ (N : ℝ) * (r₂ - r₁) := by
      rw [hr2_sub]; linarith only [hN_w_ge k hk, hRmin1]
    have hδw : 8 * δ_rig ≤ r₂ - r₁ := by
      rw [hr2_sub]
      have h1 : 8 * ((N : ℝ) * δ_rig) ≤ (N : ℝ) * w := by linarith only [hNδ, hN_w_ge k hk]
      exact le_of_mul_le_mul_left (by linarith only [h1]) hN_pos
    have hlamk_nn : 0 ≤ lam_seq k := by
      dsimp only [lam_seq, dysonIterLevel]
      have hp : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith only [hlam_b, hA, hp]
    have hlamk_lt : lam_seq k < lam_seq (k + 1) := by
      have h1 := hlam_diff k
      have h2 : 0 < A_scale / (2 : ℝ) ^ (k + 1) := by positivity
      linarith only [h1, h2]
    have hVcap_eq : (16 / ((N : ℝ) * (r₂ - r₁) ^ 2)) * S_prev k * I_prev k ≤ V_cap k := by
      rw [hr2_sub]
      have hw_sq : 16 / ((N : ℝ) * w ^ 2) = 256 * (4 : ℝ) ^ k / (R * r_inf) := by
        dsimp only [w, w_seq, dysonIterWidth, R]
        rw [mul_pow, ← pow_mul, mul_comm (k + 2) 2, pow_mul,
          show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num, one_div_pow, pow_add]
        field_simp [hN_pos.ne', hr_inf.ne']; ring
      rw [hw_sq]
      cases k with
      | zero =>
        dsimp only [S_prev, dysonIterPrevSup, I_prev, V_cap, dysonIterVarCap, V_det]
        rw [pow_zero, mul_one]; field_simp [hR_pos.ne', hr_inf.ne']; exact le_rfl
      | succ j =>
        dsimp only [S_prev, dysonIterPrevSup, I_prev, V_cap, dysonIterVarCap]
        field_simp [hR_pos.ne', hr_inf.ne']; exact le_rfl
    let f₀_k : (Fin K → Fin N × Fin N → ℝ) → Fin N → ℝ := fun g ↦
      dysonProp (fun j ↦ dysonRate (dysonChain δ (extendNoise g) x₀ j)) h k₀ (k₀ + s₀) *ᵥ f₀ g
    have hf₀k_meas : ∀ x : Fin N, Measurable fun g ↦ f₀_k g x := fun x ↦ by
      dsimp only [f₀_k]; simp_rw [Matrix.mulVec, dotProduct]
      refine Finset.measurable_sum Finset.univ fun y _ ↦ ?_
      exact (measurable_dysonProp_of_nonneg hh0.le (fun g _ a b ↦ dysonRate_nonneg _ a b)
        (fun j a b ↦ measurable_dysonRate (measurable_dysonChain K δ x₀ j) a b)
        (Nat.le_add_right k₀ s₀) x y).mul (hf₀_meas y)
    have hf₀k_adapt : ∀ g₁ g₂ : Fin K → Fin N × Fin N → ℝ,
        (∀ r : Fin K, r.val < k₀ + s₀ → g₁ r = g₂ r) → f₀_k g₁ = f₀_k g₂ := fun g₁ g₂ h12 ↦ by
      dsimp only [f₀_k]
      rw [dysonProp_rate_adapted δ h x₀ k₀ (k₀ + s₀) (k₀ + s₀) (Nat.le_add_right _ _)
        (Nat.le_succ _) h12,
        hf₀_adapt g₁ g₂ (fun r hr ↦ h12 r (by omega))]
    have hf₀k_bd : ∀ g x, 0 ≤ f₀_k g x ∧ f₀_k g x ≤ M_v := fun g x ↦
      (dysonProp_mulVec_mem_Icc_and_abs_le hh0.le (fun _ a b ↦ dysonRate_nonneg _ a b)
        k₀ (k₀ + s₀) (fun y ↦ hf₀_bd g y)
        (fun y ↦ by rw [abs_of_nonneg (hf₀_bd g y).1]; exact (hf₀_bd g y).2) x).1
    have hlam_diag_nn : 0 ≤ lam_diag k := by
      dsimp only [lam_diag, dysonIterDiagThresh]; have := hVdet_pos k; positivity
    obtain ⟨Bad_k, hBadk_prob, hBadk_good⟩ := htr N K (k₀ + s₀) L_k hN_tr' (by omega)
      (E1_q_cap := C_E1 * (R * A_scale)) (lam_diag := lam_diag k)
      hh0 hh1 hδ0 hδκ hr1_pos hr12 hr3d hr3κ hNw hδw hr hRG hMv hlamk_nn hlamk_lt
      (hSprev_nn k) (hVcap_pos k) hlam_diag_nn hlam_err_pos
      hsmall hVcap_eq x₀ i hi1 hi2 hf₀k_meas hf₀k_adapt hf₀k_bd
    have hExp_le : Real.exp (-(lam_diag k ^ 2) / (2 * V_cap k)) ≤
        Real.exp (-c_raw * R ^ β) :=
      degiorgi_iter_exp_le hk hCE_pos hC₁_ge1 hCS0 hV₀_pos hCpoly_pos hcraw_pos (min_le_left _ _)
        (min_le_right _ _) hA hR_pos hR_ge1 hηrem_pos hη_pos hηrem_le_η hα_pos hε_pos hβε
        h16_Ktot_le rfl hVdet_pos (fun _ ↦ rfl)
    have hLkh : (L_k : ℝ) * h ≤ 4 * r_inf := by
      have hle : (L_k : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr (Nat.sub_le L s₀)
      exact (mul_le_mul_of_nonneg_right hle hh0.le).trans hLh_hi
    have hr1 : r_inf ≤ 1 := by linarith only [hr_κ, hκ'.2]
    obtain ⟨hRem_bd, hVar_bd⟩ := trunc_rem_and_var_le hN1 hh0 hh1 hw_pos hr hRG hMv
    have ⟨hRem_le, hCheb_le_w⟩ := degiorgi_iter_rem_cheb_le (ε := ε) hN1 hh0 hh1 hr_inf
      hr1 hr hRG hMv hA hCpoly_pos hCη_pos hηrem_pos (by positivity) (by positivity)
      (by positivity) (by linarith only [hε_le_15]) hLkh hR_ge1 hinv_ηR (h1_w_le k hk)
      (by positivity) (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (le_max_right _ _) (le_max_right _ _)) hRem_bd hVar_bd herr1
    rw [hr2_sub] at hBadk_prob
    refine ⟨Bad_k, hBadk_prob.trans (add_le_add
      (mul_le_mul_of_nonneg_left hExp_le (by norm_num)) hCheb_le_w), ?_⟩
    intro g hg htraj hE1k hSk hIk s n hs0 hsn hnL
    have htraj_s := dysonGoodTraj_shift hs₀_le_L htraj
    have hz_shift : ∀ m, dysonChain δ (extendNoise g) x₀ (k₀ + s₀ + m) = z g (s₀ + m) := fun m ↦ by
      dsimp only [z]; rw [Nat.add_assoc]
    have hv_shift : ∀ m, dysonProp
        (fun j ↦ dysonRate (dysonChain δ (extendNoise g) x₀ j)) h (k₀ + s₀) (k₀ + s₀ + m) *ᵥ
        f₀_k g = v g (s₀ + m) := fun m ↦ by
      dsimp only [f₀_k, v]; rw [Nat.add_assoc]
      exact dysonProp_shift_mulVec _ h (Nat.le_add_right s₀ m) (f₀ g)
    have hE1_s : ∀ m < L_k, ∑ y : Fin N, polyWeight z₀ d
        (dysonChain δ (extendNoise g) x₀ (k₀ + s₀ + m) y) *
        max ((dysonProp (fun j ↦ dysonRate (dysonChain δ (extendNoise g) x₀ j)) h
          (k₀ + s₀) (k₀ + s₀ + m) *ᵥ f₀_k g) y - lam_seq k) 0 ≤ C_E1 * (R * A_scale) :=
      fun m hm ↦ by
        rw [hz_shift m, hv_shift m]
        exact hE1k (s₀ + m) (Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩)
    have hS_s : ∀ m < L_k, ∑ x ∈ Finset.univ.filter (fun x : Fin N ↦
        |dysonChain δ (extendNoise g) x₀ (k₀ + s₀ + m) x - z₀| ≤ r₂ + (r₂ - r₁)),
        max ((dysonProp (fun j ↦ dysonRate (dysonChain δ (extendNoise g) x₀ j)) h
          (k₀ + s₀) (k₀ + s₀ + m) *ᵥ f₀_k g) x - lam_seq k) 0 ^ 2 ≤ S_prev k := fun m hm ↦ by
      rw [hr2_sub, hr2_w_eq, hz_shift m, hv_shift m]
      exact hSk (s₀ + m) (Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩)
    have hI_s : ∑ m ∈ Finset.range L_k, h *
        ∑ x ∈ Finset.univ.filter (fun x : Fin N ↦
          |dysonChain δ (extendNoise g) x₀ (k₀ + s₀ + m) x - z₀| ≤ r₂ + (r₂ - r₁)),
        max ((dysonProp (fun j ↦ dysonRate (dysonChain δ (extendNoise g) x₀ j)) h
          (k₀ + s₀) (k₀ + s₀ + m) *ᵥ f₀_k g) x - lam_seq k) 0 ^ 2 ≤ I_prev k := by
      have hsum_eq : ∑ m ∈ Finset.range L_k, h *
          ∑ x ∈ Finset.univ.filter (fun x : Fin N ↦
            |dysonChain δ (extendNoise g) x₀ (k₀ + s₀ + m) x - z₀| ≤ r₂ + (r₂ - r₁)),
          max ((dysonProp (fun j ↦ dysonRate (dysonChain δ (extendNoise g) x₀ j)) h
            (k₀ + s₀) (k₀ + s₀ + m) *ᵥ f₀_k g) x - lam_seq k) 0 ^ 2 =
          ∑ m ∈ Finset.Ico s₀ L, h *
            ∑ x ∈ Finset.univ.filter (fun x : Fin N ↦ |z g m x - z₀| ≤ r_rad k),
              max (v g m x - lam_seq k) 0 ^ 2 := by
        symm
        rw [show Finset.Ico s₀ L = Finset.Ico (0 + s₀) (L_k + s₀) by congr 1 <;> omega,
          ← Finset.sum_Ico_add, Nat.Ico_zero_eq_range]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [hr2_sub, hr2_w_eq, hz_shift m, hv_shift m]
      rw [hsum_eq]; exact hIk
    have hmain := hBadk_good g hg htraj_s hE1_s hS_s hI_s (s - s₀) (n - s₀) (by omega) (by omega)
    have hs_eq : s₀ + (s - s₀) = s := by omega
    have hn_eq : s₀ + (n - s₀) = n := by omega
    have hdir_eq : ∑ m ∈ Finset.Ico (s - s₀) (n - s₀), h *
        (∑ x : Fin N, ∑ y : Fin N,
          dysonRate (dysonChain δ (extendNoise g) x₀ (k₀ + s₀ + m)) x y *
            (φ (dysonChain δ (extendNoise g) x₀ (k₀ + s₀ + m) x) *
              max ((dysonProp (fun j ↦ dysonRate (dysonChain δ (extendNoise g) x₀ j)) h
                (k₀ + s₀) (k₀ + s₀ + m) *ᵥ f₀_k g) x - lam_seq (k + 1)) 0 -
              φ (dysonChain δ (extendNoise g) x₀ (k₀ + s₀ + m) y) *
              max ((dysonProp (fun j ↦ dysonRate (dysonChain δ (extendNoise g) x₀ j)) h
                (k₀ + s₀) (k₀ + s₀ + m) *ᵥ f₀_k g) y - lam_seq (k + 1)) 0) ^ 2) =
        ∑ m ∈ Finset.Ico s n, h *
          (∑ x : Fin N, ∑ y : Fin N, dysonRate (z g m) x y *
            (φ (z g m x) * max (v g m x - lam_seq (k + 1)) 0 -
              φ (z g m y) * max (v g m y - lam_seq (k + 1)) 0) ^ 2) := by
      symm
      rw [show Finset.Ico s n = Finset.Ico ((s - s₀) + s₀) ((n - s₀) + s₀) by congr 1 <;> omega,
        ← Finset.sum_Ico_add]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hz_shift m, hv_shift m]
    have hsrc_eq : ∑ m ∈ Finset.Ico (s - s₀) (n - s₀), h *
        (∑ x ∈ Finset.univ.filter (fun x : Fin N ↦
          |dysonChain δ (extendNoise g) x₀ (k₀ + s₀ + m) x - z₀| ≤ r₂ + (r₂ - r₁)),
          max ((dysonProp (fun j ↦ dysonRate (dysonChain δ (extendNoise g) x₀ j)) h
            (k₀ + s₀) (k₀ + s₀ + m) *ᵥ f₀_k g) x - lam_seq k) 0 ^ 2) =
        ∑ m ∈ Finset.Ico s n, h *
          (∑ x ∈ Finset.univ.filter (fun x : Fin N ↦ |z g m x - z₀| ≤ r_rad k),
            max (v g m x - lam_seq k) 0 ^ 2) := by
      symm
      rw [show Finset.Ico s n = Finset.Ico ((s - s₀) + s₀) ((n - s₀) + s₀) by congr 1 <;> omega,
        ← Finset.sum_Ico_add]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hr2_sub, hr2_w_eq, hz_shift m, hv_shift m]
    dsimp only at hmain
    rw [hz_shift (n - s₀), hv_shift (n - s₀), hn_eq, hz_shift (s - s₀), hv_shift (s - s₀), hs_eq,
      hdir_eq, hsrc_eq, hr2_sub] at hmain
    have hdiag_err : 2 * lam_diag k + 4 * lam_err =
        (2 * ρ * V_det k + η_rem / 2) * (A_scale ^ 2 * R) := by
      dsimp only [lam_diag, dysonIterDiagThresh, lam_err]; ring
    rw [add_assoc _ (2 * lam_diag k) (4 * lam_err),
      add_assoc _ (2 * lam_diag k + 4 * lam_err), hdiag_err] at hmain
    exact hmain.trans (add_le_add le_rfl ((add_le_add le_rfl hRem_le).trans_eq (by ring)))
  choose Bad_seq hBad_prob hBad_good using hlevel
  let Bad : Set (Fin K → Fin N × Fin N → ℝ) :=
    ⋃ k : Fin (K_tot + 1), Bad_seq k.val (Nat.lt_succ_iff.mp k.isLt)
  have hBad_tot : (dysonChainMeasure N K).real Bad ≤ Real.exp (-c_dg * R ^ β) + err_h := by
    have hsum : (dysonChainMeasure N K).real Bad ≤
        ((K_tot + 1 : ℕ) : ℝ) * (2 * Real.exp (-c_raw * R ^ β) +
          err_h / (2 * C_poly * R ^ ε)) := by
      calc (dysonChainMeasure N K).real Bad
          ≤ ∑ k : Fin (K_tot + 1), (dysonChainMeasure N K).real
              (Bad_seq k.val (Nat.lt_succ_iff.mp k.isLt)) := measureReal_iUnion_fintype_le _
        _ ≤ ∑ _k : Fin (K_tot + 1), (2 * Real.exp (-c_raw * R ^ β) +
              err_h / (2 * C_poly * R ^ ε)) :=
            Finset.sum_le_sum fun k _ ↦ hBad_prob k.val (Nat.lt_succ_iff.mp k.isLt)
        _ = ((K_tot + 1 : ℕ) : ℝ) * _ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hCheb_tot : ((K_tot + 1 : ℕ) : ℝ) * (err_h / (2 * C_poly * R ^ ε)) ≤ err_h := by
      have herr_nn : 0 ≤ err_h := dysonDeGiorgiStepError_nonneg hCh_pos.le hRG hr_inf hr hA hMv
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_right hKtot_cnt herr_nn).trans_eq (mul_comm _ _)
    exact hsum.trans ((mul_add _ _ _).le.trans (add_le_add hExp_tot hCheb_tot))
  refine ⟨Bad, hBad_tot, fun g hg htraj hE1_0 hS0 hI0 ↦ ?_⟩
  have hg_all : ∀ k (hk : k ≤ K_tot), g ∉ Bad_seq k hk := fun k hk hmem ↦
    hg (Set.mem_iUnion.mpr ⟨⟨k, Nat.lt_succ_of_le hk⟩, hmem⟩)
  have hE1_all : ∀ k ≤ K_tot, ∀ m ∈ Finset.Ico (dgTime L k) L,
      ∑ y : Fin N, polyWeight z₀ d (z g m y) * max (v g m y - lam_seq k) 0 ≤
        C_E1 * (R * A_scale) := fun k _ m hm ↦ by
    have hmL : m < L := (Finset.mem_Ico.mp hm).2
    have hlam_ge : lam_base ≤ lam_seq k := by
      dsimp only [lam_seq, dysonIterLevel]
      have hp : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith only [hA, hp]
    calc ∑ y : Fin N, polyWeight z₀ d (z g m y) * max (v g m y - lam_seq k) 0
        ≤ ∑ y : Fin N, polyWeight z₀ d (z g m y) * max (v g m y - lam_base) 0 :=
          Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
            (max_le_max_right 0 (by linarith only [hlam_ge])) (polyWeight_pos z₀ d _).le
      _ ≤ C_E1 * (R * A_scale) := hE1_0 m hmL
  have hCstep_le : ∀ k ≤ K_tot,
      (C_tr + 16 + 64 / κ' ^ 2) / w_seq k +
        4 * (C_E1 * (R * A_scale)) / ((N : ℝ) * w_seq k ^ 2 * (lam_seq (k + 1) - lam_seq k)) ≤
        (C_E - 8) * (8 : ℝ) ^ k / r_inf := fun k _ ↦ by
    rw [hlam_diff k]
    have h1 : (C_tr + 16 + 64 / κ' ^ 2) / w_seq k =
        4 * (C_tr + 16 + 64 / κ' ^ 2) * (2 : ℝ) ^ k / r_inf := by
      dsimp only [w_seq, dysonIterWidth]; rw [one_div_pow, pow_add]; field_simp [hr_inf.ne']; ring
    have h2 : 4 * (C_E1 * (R * A_scale)) /
        ((N : ℝ) * w_seq k ^ 2 * (A_scale / (2 : ℝ) ^ (k + 1))) =
        128 * C_E1 * (8 : ℝ) ^ k / r_inf := by
      dsimp only [w_seq, dysonIterWidth, R]
      rw [mul_pow, ← pow_mul, mul_comm (k + 2) 2, pow_mul,
        show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num, one_div_pow, pow_add, pow_succ (2 : ℝ) k]
      have h8eq : (8 : ℝ) ^ k = (4 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
      rw [h8eq]; field_simp [hN_pos.ne', hr_inf.ne', hA.ne']; ring
    rw [h1, h2]
    have h2_8 : (2 : ℝ) ^ k ≤ (8 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have hnn : 0 ≤ 4 * (C_tr + 16 + 64 / κ' ^ 2) / r_inf := by positivity
    dsimp only [C_E]
    have heq : (8 + 4 * (C_tr + 16 + 64 / κ' ^ 2) + 128 * C_E1 - 8) * (8 : ℝ) ^ k / r_inf =
        (4 * (C_tr + 16 + 64 / κ' ^ 2) / r_inf) * (8 : ℝ) ^ k +
          128 * C_E1 * (8 : ℝ) ^ k / r_inf := by ring
    rw [heq, show 4 * (C_tr + 16 + 64 / κ' ^ 2) * (2 : ℝ) ^ k / r_inf =
      (4 * (C_tr + 16 + 64 / κ' ^ 2) / r_inf) * (2 : ℝ) ^ k by ring]
    nlinarith only [h2_8, hnn]
  have htraj_unpack := (dysonGoodTraj_def k₀ L hkL δ x₀ κ' δ_rig r_gap R_G g).mp htraj
  have hsm_all : ∀ m < L, StrictMono (z g m) := fun m hm a b hab ↦ by
    have h1 := htraj_unpack.1 m hm.le a b hab
    linarith only [h1, hr]
  have hδr : δ_rig ≤ r_inf := by
    have h1 : 8 * ((N : ℝ) * δ_rig) ≤ (N : ℝ) * w_seq 0 := by
      linarith only [hNδ, hN_w_ge 0 (Nat.zero_le _)]
    have hw0 : (N : ℝ) * w_seq 0 = ((N : ℝ) * r_inf) / 4 := by
      dsimp only [w_seq, dysonIterWidth]; ring
    rw [hw0] at h1
    exact le_of_mul_le_mul_left (by linarith only [h1, show (0 : ℝ) < (N : ℝ) * r_inf from hR_pos])
      hN_pos
  have hEnd_small : E_det K_tot ≤ (A_scale / (2 : ℝ) ^ (K_tot + 1)) ^ 2 :=
    degiorgi_iter_end_small hCE8 hC₁_ge1 hCη_ge1 hCpoly_pos hR_pos hR_ge1 hα_pos
      hR_end h16_Ktot_le hS_lin_strong (hVdet_pos K_tot) hη_le hVdet_end
  exact degiorgi_iter_det_induction hκ' hκN32 hL_pow hh0 hδκ hr_inf hr_κ hδr hLh_lo hR_ge1
    hRmin1 hRmin_le_R hNδ hA hCE8 hVdet_pos hVdet_le1 hρ_pos hρ_le1 hRmin_ρ hηrem_pos
    (fun _ ↦ rfl) hCstep_le hEnd_small hi1 hi2 hsm_all
    (fun m hm ↦ htraj_unpack.2.2.1 m hm.le) hS0 hI0
    (fun k hk hSk hIk ↦ hBad_good k hk g (hg_all k hk) htraj (hE1_all k hk) hSk hIk)

/-- Non-vacuous parameter-regime witness for `prob_degiorgi_linfty_compl_le` at the classical
exponents `α = 1 / 4`, `β = 1 / 5`. -/
example :
    ∃ V₀_thr > (0 : ℝ), ∃ c_dg > (0 : ℝ), ∃ C_dg > (0 : ℝ), ∃ C_h > (0 : ℝ),
      ∃ N₀ : ℕ, 1 ≤ N₀ := by
  obtain ⟨V₀_thr, hV₀, c_dg, hcdg, C_dg, hCdg, C_h, hCh, N₀, hN₀, _⟩ :=
    prob_degiorgi_linfty_compl_le (κ' := 1 / 4) (C_E1 := 1) (C_S0 := 1) (α := 1 / 4) (β := 1 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨V₀_thr, hV₀, c_dg, hcdg, C_dg, hCdg, C_h, hCh, N₀, hN₀⟩

end DeGiorgiIteration

end PaperLib.ProbabilityTheory
