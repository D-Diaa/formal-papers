module

public import PaperLib.Analysis.PlanarElasticScattering.KupradzeTensor
public import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.Asymptotics
public import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.FundSol
public import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.Oscillatory

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Two-Dimensional Helmholtz Fundamental Solution: Analytic, Asymptotic, and Distributional Theory

Analytic, local-integrability, small-argument logarithmic, far-field asymptotic, and distributional
properties of the two-dimensional outgoing Helmholtz fundamental solution
`Elasticity.helmholtzFundSol k x y = (i / 4) * H_0^{(1)}(k ‖x - y‖)` for arbitrary positive
wavenumber `k > 0` on `EuclideanSpace ℝ (Fin 2)`:

1. **Distributional bridge and off-diagonal `Δ` PDE**:
   identification `helmholtzFundSol 1 x 0 = TemperedDistribution.helmholtzFundSol2D x` (and general
   `k ≥ 0` scaling to `helmholtzFundSol2D (k • (x - y))`), together with Mathlib's `Δ` Helmholtz PDE
   `Δ (fun z ↦ helmholtzFundSol k z y) x + k^2 * helmholtzFundSol k x y = 0` off the diagonal
   `x ≠ y` in both variables.
2. **Decay and local integrability for arbitrary `k > 0`**:
   large-argument `‖x - y‖ ^ (-1 / 2)` decay when `1 ≤ k * ‖x - y‖` and local integrability in
   both arguments via scaling and translation from
   `Complex.integrableOn_hankelH1Int_zero_closedBall`.
3. **Small-argument logarithmic expansion**:
   `O(r^2)` bound for `Real.besselYSeriesNat 0` as `r → 0⁺`, and `O(r^2 log(r⁻¹))` remainder
   bounds for the radial and spatial logarithmic singularity of `helmholtzFundSol k` near `r = 0⁺`
   and `x = y`.
4. **Far-field asymptotics**:
   `O(u^{-(3/2)})` radial asymptotic against `(exp (i π / 4) / √(8 π u)) * exp (i u)` and uniform
   `O(R^{-(3/2)})` shifted far-field expansions on `R • θ - r'` (both without and with the linear
   radial correction `1 + (1 / 2) * ⟨θ, r'⟩ / R`), proved via conjugation from the incoming
   `Complex.hankelH2Int` estimates.
5. **General-wavenumber distributional Helmholtz identity**:
   for every `k > 0`, `φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)`, and `y`,
   `(Δ φ + k^2 φ) * helmholtzFundSol k · y` is integrable and integrates to `-φ y`.
6. **Non-vacuity witnesses**:
   explicit nonvanishing and off-diagonal PDE witnesses.

## Main declarations

- `Elasticity.helmholtzFundSol_eq_helmholtzFundSol2D_smul`,
  `Elasticity.helmholtzFundSol_one_zero_eq_helmholtzFundSol2D`,
  `Elasticity.laplacian_helmholtzFundSol_add_sq_eq_zero`,
  `Elasticity.laplacian_helmholtzFundSol_right_add_sq_eq_zero`.
- `Elasticity.exists_norm_helmholtzFundSol_le_mul_rpow_neg_half`,
  `Elasticity.exists_norm_helmholtzFundSol_le_rpow_neg_half`,
  `Elasticity.locallyIntegrable_helmholtzFundSol_left`,
  `Elasticity.locallyIntegrable_helmholtzFundSol_right`.
- `Elasticity.besselYSeriesNat_zero_isBigO_nhdsGT_zero`,
  `Elasticity.helmholtzFundSol_radial_isBigO_sq_mul_log_nhdsGT_zero`,
  `Elasticity.helmholtzFundSol_sub_log_isBigO_nhdsNE`.
- `Elasticity.exists_norm_helmholtzFundSol_radial_sub_le`,
  `Elasticity.exists_norm_helmholtzFundSol_farField_sub_le`,
  `Elasticity.exists_norm_helmholtzFundSol_farField_lin_sub_le`.
- `Elasticity.integral_laplacian_add_sq_mul_helmholtzFundSol_schwartz`.
- `Elasticity.helmholtzFundSol_one_single_ne_zero`,
  `Elasticity.exists_helmholtzFundSol_nonvanishing`.
-/

@[expose] public section

namespace Elasticity

noncomputable section

open Asymptotics Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff Real RealInnerProductSpace SchwartzMap

/-! ### 1. Bridge to `helmholtzFundSol2D` and Off-Diagonal `Δ` Helmholtz PDE -/

section BridgeAndPDE

/-- For `0 ≤ k`, `helmholtzFundSol k x y` equals `TemperedDistribution.helmholtzFundSol2D`
evaluated at the rescaled displacement `k • (x - y)`. -/
theorem helmholtzFundSol_eq_helmholtzFundSol2D_smul {k : ℝ} (hk : 0 ≤ k)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    helmholtzFundSol k x y = TemperedDistribution.helmholtzFundSol2D (k • (x - y)) := by
  rw [helmholtzFundSol_def, TemperedDistribution.helmholtzFundSol2D_def, norm_smul,
    Real.norm_of_nonneg hk]

/-- At wavenumber `k = 1` and source `y = 0`, `Elasticity.helmholtzFundSol 1 x 0` coincides with
`TemperedDistribution.helmholtzFundSol2D x`. -/
theorem helmholtzFundSol_one_zero_eq_helmholtzFundSol2D (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzFundSol 1 x 0 = TemperedDistribution.helmholtzFundSol2D x := by
  rw [helmholtzFundSol_eq_helmholtzFundSol2D_smul zero_le_one, one_smul, sub_zero]

/-- Off-diagonal 2D Helmholtz PDE in the first variable with Mathlib's `Δ`: for `0 < k` and
`x ≠ y`, `Δ (fun z ↦ helmholtzFundSol k z y) x + (k : ℂ) ^ 2 * helmholtzFundSol k x y = 0`. -/
theorem laplacian_helmholtzFundSol_add_sq_eq_zero {k : ℝ} (hk : 0 < k)
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    Δ (fun z ↦ helmholtzFundSol k z y) x + (k : ℂ) ^ 2 * helmholtzFundSol k x y = 0 := by
  have hfun : (fun z ↦ helmholtzFundSol k z y) =
      (Complex.I / 4) • fun z ↦ outgoingHelmholtzMultipole 0 k (z + (-y)) := by
    ext z
    rw [Pi.smul_apply, smul_eq_mul, helmholtzFundSol_eq_outgoingHelmholtzMultipole, sub_eq_add_neg]
  have hcd : ContDiffAt ℝ 2 (fun z ↦ outgoingHelmholtzMultipole 0 k (z + (-y))) x := by
    refine ((contDiffAt_outgoingHelmholtzMultipole 0 hk (sub_ne_zero.mpr hxy)).of_le
      (by simp)).comp x ?_
    simpa [sub_eq_add_neg] using (contDiffAt_id (𝕜 := ℝ) (x := x)).add contDiffAt_const
  rw [hfun, laplacian_smul (Complex.I / 4) hcd,
    TauCeti.laplacian_comp_add_right (outgoingHelmholtzMultipole 0 k) (-y),
    helmholtzFundSol_eq_outgoingHelmholtzMultipole]
  change (Complex.I / 4) * Δ (outgoingHelmholtzMultipole 0 k) (x - y) +
      (k : ℂ) ^ 2 * ((Complex.I / 4) * outgoingHelmholtzMultipole 0 k (x - y)) = 0
  have hode := laplacian_outgoingHelmholtzMultipole_add_sq_eq_zero 0 hk (sub_ne_zero.mpr hxy)
  linear_combination (Complex.I / 4) * hode

/-- Off-diagonal 2D Helmholtz PDE in the second variable with Mathlib's `Δ`: for `0 < k` and
`x ≠ y`, `Δ (fun z ↦ helmholtzFundSol k x z) y + (k : ℂ) ^ 2 * helmholtzFundSol k x y = 0`. -/
theorem laplacian_helmholtzFundSol_right_add_sq_eq_zero {k : ℝ} (hk : 0 < k)
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    Δ (fun z ↦ helmholtzFundSol k x z) y + (k : ℂ) ^ 2 * helmholtzFundSol k x y = 0 := by
  rw [show (fun z ↦ helmholtzFundSol k x z) = fun z ↦ helmholtzFundSol k z x from
    funext fun z ↦ helmholtzFundSol_symm k x z, helmholtzFundSol_symm]
  exact laplacian_helmholtzFundSol_add_sq_eq_zero hk hxy.symm

end BridgeAndPDE

/-! ### 2. Large-Argument Decay and Local Integrability for `k > 0` -/

section DecayAndLocalIntegrability

/-- Uniform large-argument decay of `helmholtzFundSol`: there exists `C > 0` independent of `k`
such that `‖helmholtzFundSol k x y‖ ≤ C * (k * ‖x - y‖) ^ (-(1 / 2 : ℝ))` whenever
`1 ≤ k * ‖x - y‖`. -/
theorem exists_norm_helmholtzFundSol_le_mul_rpow_neg_half :
    ∃ C > 0, ∀ (k : ℝ) (x y : EuclideanSpace ℝ (Fin 2)), 1 ≤ k * ‖x - y‖ →
      ‖helmholtzFundSol k x y‖ ≤ C * (k * ‖x - y‖) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C₀, hC₀, hbd⟩ := Complex.exists_norm_hankelH1Int_le_rpow_neg_half 0
  refine ⟨C₀ / 4, by positivity, fun k x y hxy ↦ ?_⟩
  rw [helmholtzFundSol_def, norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat]
  exact (mul_le_mul_of_nonneg_left (hbd (k * ‖x - y‖) hxy) (by norm_num)).trans_eq (by ring)

/-- Large-argument spatial decay of the 2D outgoing Helmholtz fundamental solution: for `0 < k`,
there exists `C > 0` such that `‖helmholtzFundSol k x y‖ ≤ C * ‖x - y‖ ^ (-(1 / 2 : ℝ))`
whenever `1 ≤ k * ‖x - y‖`. -/
theorem exists_norm_helmholtzFundSol_le_rpow_neg_half {k : ℝ} (hk : 0 < k) :
    ∃ C > 0, ∀ x y : EuclideanSpace ℝ (Fin 2), 1 ≤ k * ‖x - y‖ →
      ‖helmholtzFundSol k x y‖ ≤ C * ‖x - y‖ ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_norm_helmholtzFundSol_le_mul_rpow_neg_half
  refine ⟨C₀ * k ^ (-(1 / 2 : ℝ)), by positivity, fun x y hxy ↦ ?_⟩
  refine (hbd k x y hxy).trans_eq ?_
  rw [Real.mul_rpow hk.le (norm_nonneg _)]
  ring

/-- For `0 < k` and any fixed source `y`, `x ↦ helmholtzFundSol k x y` is locally integrable on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem locallyIntegrable_helmholtzFundSol_left {k : ℝ} (hk : 0 < k)
    (y : EuclideanSpace ℝ (Fin 2)) :
    LocallyIntegrable (fun x ↦ helmholtzFundSol k x y) := by
  have hloc_base : LocallyIntegrable (fun z : EuclideanSpace ℝ (Fin 2) ↦
      Complex.hankelH1Int 0 ‖z‖) := by
    intro z
    refine ⟨Metric.closedBall 0 (‖z‖ + 1), ?_,
      Complex.integrableOn_hankelH1Int_zero_closedBall (‖z‖ + 1)⟩
    refine Filter.mem_of_superset (Metric.ball_mem_nhds z zero_lt_one) fun w hw ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖w‖ = ‖(w - z) + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ 1 + ‖z‖ := by
          gcongr
          simpa [Metric.mem_ball, dist_eq_norm] using hw.le
      _ = ‖z‖ + 1 := add_comm _ _
  have hloc_scaled : LocallyIntegrableOn (fun w : EuclideanSpace ℝ (Fin 2) ↦
      Complex.hankelH1Int 0 ‖k • w‖) univ :=
    (locallyIntegrableOn_univ.mpr hloc_base).comp_smul_of_mapsTo hk.ne' (Set.mapsTo_univ _ _)
  have hloc_shift :
      LocallyIntegrableOn (fun z : EuclideanSpace ℝ (Fin 2) ↦
        Complex.hankelH1Int 0 ‖k • (z + (-y))‖) univ :=
    hloc_scaled.comp_add_right_of_mapsTo (Set.mapsTo_univ _ _)
  have hloc_mul : LocallyIntegrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ (Complex.I / 4) *
      Complex.hankelH1Int 0 ‖k • (z + (-y))‖) :=
    LocallyIntegrable.smul (locallyIntegrableOn_univ.mp hloc_shift) (Complex.I / 4)
  refine hloc_mul.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [helmholtzFundSol_def, norm_smul, Real.norm_of_nonneg hk.le, sub_eq_add_neg]

/-- For `0 < k` and any fixed observation point `x`, `y ↦ helmholtzFundSol k x y` is locally
integrable on `EuclideanSpace ℝ (Fin 2)`. -/
theorem locallyIntegrable_helmholtzFundSol_right {k : ℝ} (hk : 0 < k)
    (x : EuclideanSpace ℝ (Fin 2)) :
    LocallyIntegrable (fun y ↦ helmholtzFundSol k x y) := by
  simpa only [helmholtzFundSol_symm k x] using locallyIntegrable_helmholtzFundSol_left hk x

end DecayAndLocalIntegrability

/-! ### 3. Small-Argument Logarithmic Expansion -/

section SmallArgument

private lemma harmonic_le_nat (n : ℕ) : (harmonic n : ℝ) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ]
    push_cast
    linarith [inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)] : (1 : ℝ) ≤ n + 1)]

private lemma harmonic_nonneg_real (n : ℕ) : 0 ≤ (harmonic n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [harmonic_succ]; push_cast; exact add_nonneg ih (by positivity)

/-- Near-origin quadratic bound for the regular series part of `Y_0`:
`Real.besselYSeriesNat 0 =O[𝓝[>] 0] (fun r : ℝ ↦ r ^ 2)`. -/
theorem besselYSeriesNat_zero_isBigO_nhdsGT_zero :
    Real.besselYSeriesNat 0 =O[𝓝[>] 0] (fun r : ℝ ↦ r ^ 2) := by
  let C : ℝ := (1 / 2 : ℝ) * ∑' m : ℕ, (1 / 4 : ℝ) ^ m / (m.factorial : ℝ)
  refine IsBigO.of_bound C ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r ⟨hr0, hr1⟩
  let term : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * ((harmonic k : ℝ) + (harmonic (k + 0) : ℝ)) /
    ((k.factorial : ℝ) * ((k + 0).factorial : ℝ)) * (r / 2) ^ (2 * k + 0)
  have hsum : HasSum (fun m : ℕ ↦ term (m + 1)) (Real.besselYSeriesNat 0 r) := by
    have h0 := (hasSum_nat_add_iff' 1).mpr (Real.hasSum_besselYSeriesNat 0 r)
    have hinit : ∑ k ∈ Finset.range 1, term k = 0 := by simp [term]
    simpa [term, hinit] using h0
  have hmaj_sum : Summable (fun m : ℕ ↦ (r ^ 2 / 2) * ((1 / 4 : ℝ) ^ m / (m.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (1 / 4)).mul_left (r ^ 2 / 2)
  have hterm_bd : ∀ m : ℕ, ‖term (m + 1)‖ ≤
      (r ^ 2 / 2) * ((1 / 4 : ℝ) ^ m / (m.factorial : ℝ)) := fun m ↦ by
    have hharm_nn : 0 ≤ (harmonic (m + 1) : ℝ) + (harmonic (m + 1) : ℝ) :=
      add_nonneg (harmonic_nonneg_real _) (harmonic_nonneg_real _)
    have hharm : (harmonic (m + 1) : ℝ) + (harmonic (m + 1) : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by
      have h := harmonic_le_nat (m + 1)
      push_cast at h ⊢
      linarith
    have hfac_ge : ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) ≤
        ((m + 1).factorial : ℝ) * ((m + 1).factorial : ℝ) := by
      conv_rhs => lhs; rw [Nat.factorial_succ, Nat.cast_mul]
      have h1 : (1 : ℝ) ≤ ((m + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (m + 1)
      have hpos : 0 ≤ ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by positivity
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left h1 hpos
    have hcoeff : ((harmonic (m + 1) : ℝ) + (harmonic (m + 1) : ℝ)) /
        (((m + 1).factorial : ℝ) * ((m + 1).factorial : ℝ)) ≤ 2 / (m.factorial : ℝ) := by
      have hpos_m1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by positivity
      have hdiv1 : ((harmonic (m + 1) : ℝ) + (harmonic (m + 1) : ℝ)) /
          (((m + 1).factorial : ℝ) * ((m + 1).factorial : ℝ)) ≤
          (2 * ((m + 1 : ℕ) : ℝ)) / (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)) :=
        div_le_div₀ (by positivity) hharm hpos_m1 hfac_ge
      refine hdiv1.trans_eq ?_
      have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hmf_ne : (m.factorial : ℝ) ≠ 0 := by positivity
      field_simp [hm1_ne, hmf_ne]
    have hr2_le : (r / 2) ^ 2 ≤ 1 / 4 := by nlinarith
    have hpow : |(r / 2) ^ (2 * (m + 1))| ≤ (r ^ 2 / 4) * (1 / 4 : ℝ) ^ m := by
      rw [abs_of_nonneg (by positivity), show 2 * (m + 1) = 2 + 2 * m by omega, pow_add, pow_mul]
      have hpow_le : ((r / 2) ^ 2) ^ m ≤ (1 / 4 : ℝ) ^ m :=
        pow_le_pow_left₀ (by positivity) hr2_le m
      calc (r / 2) ^ 2 * ((r / 2) ^ 2) ^ m
          ≤ (r / 2) ^ 2 * (1 / 4 : ℝ) ^ m := mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = (r ^ 2 / 4) * (1 / 4 : ℝ) ^ m := by ring
    dsimp only [term]
    rw [add_zero, Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_of_nonneg hharm_nn,
      abs_of_nonneg (by positivity : 0 ≤ ((m + 1).factorial : ℝ) * ((m + 1).factorial : ℝ))]
    calc ((harmonic (m + 1) : ℝ) + harmonic (m + 1)) /
          (((m + 1).factorial : ℝ) * ((m + 1).factorial : ℝ)) * |(r / 2) ^ (2 * (m + 1))|
        ≤ (2 / (m.factorial : ℝ)) * ((r ^ 2 / 4) * (1 / 4 : ℝ) ^ m) :=
          mul_le_mul hcoeff hpow (abs_nonneg _) (by positivity)
      _ = (r ^ 2 / 2) * ((1 / 4 : ℝ) ^ m / (m.factorial : ℝ)) := by ring
  have hnorm_sum : Summable (fun m : ℕ ↦ ‖term (m + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd hmaj_sum
  calc ‖Real.besselYSeriesNat 0 r‖ = ‖∑' m : ℕ, term (m + 1)‖ := by rw [hsum.tsum_eq]
    _ ≤ ∑' m : ℕ, ‖term (m + 1)‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' m : ℕ, (r ^ 2 / 2) * ((1 / 4 : ℝ) ^ m / (m.factorial : ℝ)) :=
        hnorm_sum.tsum_le_tsum hterm_bd hmaj_sum
    _ = C * ‖r ^ 2‖ := by
        rw [tsum_mul_left, Real.norm_of_nonneg (sq_nonneg r)]
        dsimp only [C]
        ring

private lemma tendsto_const_mul_nhdsGT_zero {k : ℝ} (hk : 0 < k) :
    Tendsto (fun r : ℝ ↦ k * r) (𝓝[>] 0) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ mul_pos hk hr⟩
  simpa using ((continuous_const_mul k).continuousAt (x := (0 : ℝ))).tendsto.mono_left
    nhdsWithin_le_nhds

private lemma isBigO_const_log_inv_nhdsGT_zero :
    (fun _ : ℝ ↦ (1 : ℝ)) =O[𝓝[>] 0] (fun r : ℝ ↦ Real.log (r⁻¹)) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-1))] with r ⟨hr0, hr_exp⟩
  have hinv_gt : Real.exp 1 < r⁻¹ := by
    rw [Real.exp_neg] at hr_exp
    exact (lt_inv_comm₀ (Real.exp_pos 1) hr0).mpr hr_exp
  have hlog_gt : 1 < Real.log (r⁻¹) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hinv_gt
  rw [norm_one, one_mul, Real.norm_of_nonneg (by linarith)]
  exact hlog_gt.le

private lemma ofReal_isBigO {E : Type*} {l : Filter E} {f : E → ℝ} {g : E → ℝ}
    (h : f =O[l] g) : (fun x ↦ (f x : ℂ)) =O[l] g := by
  obtain ⟨c, hc⟩ := h.bound
  refine IsBigO.of_bound c ?_
  filter_upwards [hc] with x hx
  simpa [Complex.norm_real] using hx

/-- Small-argument logarithmic expansion of the radial 2D Helmholtz fundamental solution for `0 < k`
as `r → 0⁺`, with `O(r ^ 2 * Real.log (r⁻¹))` error. -/
theorem helmholtzFundSol_radial_isBigO_sq_mul_log_nhdsGT_zero {k : ℝ} (hk : 0 < k) :
    (fun r : ℝ ↦ (Complex.I / 4) * Complex.hankelH1Int 0 (k * r) -
        (((2 * Real.pi)⁻¹ * Real.log (r⁻¹) - Real.eulerMascheroniConstant / (2 * Real.pi) -
          (2 * Real.pi)⁻¹ * Real.log (k / 2) : ℝ) : ℂ) - Complex.I / 4)
      =O[𝓝[>] 0] (fun r : ℝ ↦ r ^ 2 * Real.log (r⁻¹)) := by
  have hk_tend := tendsto_const_mul_nhdsGT_zero hk
  have hJ_rem : (fun r : ℝ ↦ Real.besselJRemainder 0 (k * r)) =O[𝓝[>] 0] (fun r : ℝ ↦ r ^ 2) := by
    have h0 := (Real.isBigO_besselJRemainder_nhdsGT_zero 0).comp_tendsto hk_tend
    have hcongr : (fun r : ℝ ↦ Real.besselJRemainder 0 (k * r)) =O[𝓝[>] 0]
        (fun r : ℝ ↦ k ^ 2 * r ^ 2) := by
      refine h0.congr' (.of_forall fun _ ↦ rfl) ?_
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      dsimp only [Function.comp_apply]
      rw [zero_add, Real.rpow_two, mul_pow]
    refine hcongr.trans (IsBigO.of_bound (k ^ 2) ?_)
    filter_upwards with r
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg k) (sq_nonneg r)),
      Real.norm_of_nonneg (sq_nonneg r)]
  have hY_ser : (fun r : ℝ ↦ Real.besselYSeriesNat 0 (k * r)) =O[𝓝[>] 0] (fun r : ℝ ↦ r ^ 2) := by
    have h0 := besselYSeriesNat_zero_isBigO_nhdsGT_zero.comp_tendsto hk_tend
    refine h0.trans (IsBigO.of_bound (k ^ 2) ?_)
    filter_upwards with r
    dsimp only [Function.comp_apply]
    rw [mul_pow, Real.norm_of_nonneg (mul_nonneg (sq_nonneg k) (sq_nonneg r)),
      Real.norm_of_nonneg (sq_nonneg r)]
  have hsq_to_sqlog : (fun r : ℝ ↦ r ^ 2) =O[𝓝[>] 0] (fun r : ℝ ↦ r ^ 2 * Real.log (r⁻¹)) := by
    simpa using (isBigO_refl (fun r : ℝ ↦ r ^ 2) (𝓝[>] 0)).mul isBigO_const_log_inv_nhdsGT_zero
  have hlog_fac : (fun r : ℝ ↦ Real.log (k * r / 2) + Real.eulerMascheroniConstant)
      =O[𝓝[>] 0] (fun r : ℝ ↦ Real.log (r⁻¹)) := by
    have hc : (fun _ : ℝ ↦ Real.log (k / 2) + Real.eulerMascheroniConstant) =O[𝓝[>] 0]
        (fun r : ℝ ↦ Real.log (r⁻¹)) := by
      simpa using isBigO_const_log_inv_nhdsGT_zero.const_mul_left
        (Real.log (k / 2) + Real.eulerMascheroniConstant)
    have h1 := ((isBigO_refl (fun r : ℝ ↦ Real.log (r⁻¹)) (𝓝[>] 0)).neg_left).add hc
    refine h1.congr' ?_ (.of_forall fun _ ↦ rfl)
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [show k * r / 2 = r * (k / 2) by ring, Real.log_mul hr.ne' (by positivity), Real.log_inv]
    simp only [neg_neg]; ring
  have hterm1 : (fun r : ℝ ↦ (Complex.I / 4) * (Real.besselJRemainder 0 (k * r) : ℂ))
      =O[𝓝[>] 0] (fun r : ℝ ↦ r ^ 2 * Real.log (r⁻¹)) :=
    (ofReal_isBigO (hJ_rem.trans hsq_to_sqlog)).const_mul_left (Complex.I / 4)
  have hterm2 : (fun r : ℝ ↦
      (-((2 * Real.pi)⁻¹ * (Real.log (k * r / 2) + Real.eulerMascheroniConstant) *
        Real.besselJRemainder 0 (k * r)) : ℝ))
      =O[𝓝[>] 0] (fun r : ℝ ↦ r ^ 2 * Real.log (r⁻¹)) := by
    have hprod := (hlog_fac.mul hJ_rem).const_mul_left (-(2 * Real.pi)⁻¹)
    refine hprod.congr' (.of_forall fun r ↦ ?_) (.of_forall fun r ↦ ?_)
    · ring
    · dsimp only; ring
  have hterm3 : (fun r : ℝ ↦ ((1 / (4 * Real.pi)) * Real.besselYSeriesNat 0 (k * r) : ℝ))
      =O[𝓝[>] 0] (fun r : ℝ ↦ r ^ 2 * Real.log (r⁻¹)) :=
    (hY_ser.trans hsq_to_sqlog).const_mul_left (1 / (4 * Real.pi))
  have hsum := hterm1.add ((ofReal_isBigO hterm2).add (ofReal_isBigO hterm3))
  refine hsum.congr' ?_ (.of_forall fun _ ↦ rfl)
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have hkr : 0 < k * r := mul_pos hk hr
  have hJ_eq : Real.besselJ 0 (k * r) = 1 + Real.besselJRemainder 0 (k * r) := by
    have hd := Real.besselJRemainder_def 0 (k * r)
    rw [Real.rpow_zero, zero_add, Real.Gamma_one, div_one] at hd
    linarith
  have hlog_eq : Real.log (k * r / 2) = -Real.log (r⁻¹) + Real.log (k / 2) := by
    rw [show k * r / 2 = r * (k / 2) by ring, Real.log_mul hr.ne' (by positivity), Real.log_inv,
      neg_neg]
  have hY_eq := Real.besselYInt_natCast_of_pos 0 hkr
  rw [Nat.cast_zero, Real.besselYSingularNat_zero, mul_zero, sub_zero] at hY_eq
  rw [Complex.hankelH1Int_def, Int.cast_zero, hY_eq, Nat.cast_zero, hJ_eq, hlog_eq]
  have halg_gen (L Lk J S γ : ℝ) :
      (Complex.I / 4) * (((1 + J : ℝ) : ℂ) + Complex.I *
          ((2 / Real.pi * (-L + Lk + γ) * (1 + J) - 1 / Real.pi * S : ℝ) : ℂ)) -
        (((2 * Real.pi)⁻¹ * L - γ / (2 * Real.pi) - (2 * Real.pi)⁻¹ * Lk : ℝ) : ℂ) -
        Complex.I / 4 =
      (Complex.I / 4) * (J : ℂ) +
        (((-((2 * Real.pi)⁻¹ * (-L + Lk + γ) * J) : ℝ) : ℂ) +
          (((1 / (4 * Real.pi)) * S : ℝ) : ℂ)) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hpi]
    ring_nf
    rw [Complex.I_sq]
    ring
  exact (halg_gen (Real.log (r⁻¹)) (Real.log (k / 2)) (Real.besselJRemainder 0 (k * r))
    (Real.besselYSeriesNat 0 (k * r)) Real.eulerMascheroniConstant).symm

/-- Spatial small-argument logarithmic expansion of `helmholtzFundSol k x y` along `𝓝[≠] y`:
`γ_k(x, y) - ((2π)⁻¹ log(‖x - y‖⁻¹) - γ / (2π) - (2π)⁻¹ log(k / 2) + i / 4)` is
`O(‖x - y‖ ^ 2 * Real.log (‖x - y‖⁻¹))`. -/
theorem helmholtzFundSol_sub_log_isBigO_nhdsNE {k : ℝ} (hk : 0 < k)
    (y : EuclideanSpace ℝ (Fin 2)) :
    (fun x : EuclideanSpace ℝ (Fin 2) ↦ helmholtzFundSol k x y -
        (((2 * Real.pi)⁻¹ * Real.log (‖x - y‖⁻¹) - Real.eulerMascheroniConstant / (2 * Real.pi) -
          (2 * Real.pi)⁻¹ * Real.log (k / 2) : ℝ) : ℂ) - Complex.I / 4)
      =O[𝓝[≠] y] (fun x ↦ ‖x - y‖ ^ 2 * Real.log (‖x - y‖⁻¹)) := by
  have htend : Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x - y‖) (𝓝[≠] y) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun x (hx : x ≠ y) ↦
      norm_pos_iff.mpr (sub_ne_zero.mpr hx)⟩
    have hc : ContinuousAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x - y‖) y :=
      (continuousAt_id.sub continuousAt_const).norm
    simpa [sub_self, norm_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [Function.comp_def, helmholtzFundSol_def] using
    (helmholtzFundSol_radial_isBigO_sq_mul_log_nhdsGT_zero hk).comp_tendsto htend

end SmallArgument

/-! ### 4. Far-Field Asymptotics (Radial and Shifted) -/

section FarFieldAsymptotics

private lemma exp_I_pi_div_four_div_sqrt_eight (a : ℝ) :
    Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) / (Real.sqrt (8 * a) : ℂ) =
      (1 + Complex.I) / (4 * (Real.sqrt a : ℂ)) := by
  by_cases ha : a ≤ 0
  · have h8a : 8 * a ≤ 0 := by linarith
    simp [Real.sqrt_eq_zero_of_nonpos ha, Real.sqrt_eq_zero_of_nonpos h8a]
  · push Not at ha
    have hexp : Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
        (Real.sqrt 2 : ℂ) / 2 * (1 + Complex.I) := by
      rw [show Complex.I * ((Real.pi / 4 : ℝ) : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by ring,
        Complex.exp_ofReal_mul_I, Real.cos_pi_div_four, Real.sin_pi_div_four]
      push_cast; ring
    have hsqrt : Real.sqrt (8 * a) = 2 * Real.sqrt 2 * Real.sqrt a := by
      rw [show 8 * a = 4 * (2 * a) by ring, Real.sqrt_mul (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two,
        Real.sqrt_mul zero_le_two, mul_assoc]
    have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'
    have hsa : (Real.sqrt a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha).ne'
    rw [hexp, hsqrt, Complex.ofReal_mul, Complex.ofReal_mul]
    push_cast; field_simp [hs2, hsa]; ring

private lemma neg_star_quarter_I_hankelH2Int (u : ℝ) :
    -star ((Complex.I / 4) * Complex.hankelH2Int 0 u) =
      (Complex.I / 4) * Complex.hankelH1Int 0 u := by
  rw [star_mul, Complex.star_hankelH2Int, star_div₀, Complex.star_def, Complex.conj_I,
    Complex.conj_ofNat]
  ring

private lemma neg_star_sub_neg_star_norm (a b : ℂ) : ‖-star a - -star b‖ = ‖a - b‖ := by
  rw [show -star a - -star b = -star (a - b) by rw [star_sub]; ring, norm_neg, norm_star]

private lemma neg_star_asymp_factor (s x : ℝ) :
    -star (((-1 + Complex.I) / (4 * (s : ℂ))) * Complex.exp (-Complex.I * (x : ℂ))) =
      ((1 + Complex.I) / (4 * (s : ℂ))) * Complex.exp (Complex.I * (x : ℂ)) := by
  rw [star_mul, star_div₀, Complex.star_def, map_add, map_neg, map_one, Complex.conj_I, map_mul,
    Complex.conj_ofNat, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
    Complex.conj_ofReal, neg_neg, mul_comm (Complex.exp _)]
  ring

/-- Radial far-field asymptotic of the 2D outgoing Helmholtz fundamental solution: there exists
`C ≥ 0` such that for all `1 ≤ u`,
`‖(i / 4) * H_0^{(1)}(u) - (exp (i π / 4) / √(8 π u)) * exp (i u)‖ ≤ C * u ^ (-(3 / 2 : ℝ))`. -/
theorem exists_norm_helmholtzFundSol_radial_sub_le :
    ∃ C ≥ 0, ∀ u : ℝ, 1 ≤ u →
      ‖(Complex.I / 4) * Complex.hankelH1Int 0 u -
          (Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) /
            (Real.sqrt (8 * Real.pi * u) : ℂ)) * Complex.exp (Complex.I * (u : ℂ))‖ ≤
        C * u ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ := Complex.exists_norm_quarter_I_mul_hankelH2Int_zero_sub_le
  refine ⟨C, hC, fun u hu ↦ ?_⟩
  have hpre : Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) /
      (Real.sqrt (8 * Real.pi * u) : ℂ) =
      (1 + Complex.I) / (4 * (Real.sqrt (Real.pi * u) : ℂ)) := by
    rw [show 8 * Real.pi * u = 8 * (Real.pi * u) by ring]
    exact exp_I_pi_div_four_div_sqrt_eight (Real.pi * u)
  rw [hpre, ← neg_star_quarter_I_hankelH2Int u, ← neg_star_asymp_factor (Real.sqrt (Real.pi * u)) u,
    neg_star_sub_neg_star_norm]
  exact hbd u hu

/-- Shifted far-field asymptotic of the 2D outgoing Helmholtz fundamental solution: for `0 < k` and
`0 ≤ rMax`, there exist `R₀ ≥ 1` and `C ≥ 0` such that for all `R ≥ R₀`, `‖θ‖ = 1`, and
`‖r'‖ ≤ rMax`,
`‖helmholtzFundSol k (R • θ) r' - (exp (i π / 4) / √(8 π k R)) * exp (i k R) * exp (-i k ⟨θ, r'⟩)‖`
is bounded by `C * R ^ (-(3 / 2 : ℝ))`. -/
theorem exists_norm_helmholtzFundSol_farField_sub_le {k rMax : ℝ} (hk : 0 < k) (hr : 0 ≤ rMax) :
    ∃ R₀ ≥ 1, ∃ C ≥ 0, ∀ R : ℝ, R₀ ≤ R → ∀ θ r' : EuclideanSpace ℝ (Fin 2),
      ‖θ‖ = 1 → ‖r'‖ ≤ rMax →
      ‖helmholtzFundSol k (R • θ) r' -
          (Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) /
            (Real.sqrt (8 * Real.pi * k * R) : ℂ)) *
            Complex.exp (Complex.I * ((k * R : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((k * ⟪θ, r'⟫_ℝ : ℝ) : ℂ))‖ ≤
        C * R ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨R₀, hR₀, C, hC, hbd⟩ :=
    Complex.exists_norm_quarter_I_mul_hankelH2Int_zero_norm_sub_le hk hr
  refine ⟨R₀, hR₀, C, hC, fun R hR θ r' hθ hrm ↦ ?_⟩
  have hpre : Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) /
      (Real.sqrt (8 * Real.pi * k * R) : ℂ) =
      (1 + Complex.I) / (4 * (Real.sqrt (k * Real.pi * R) : ℂ)) := by
    rw [show 8 * Real.pi * k * R = 8 * (k * Real.pi * R) by ring]
    exact exp_I_pi_div_four_div_sqrt_eight (k * Real.pi * R)
  have hlead :
      -star (((-1 + Complex.I) / (4 * (Real.sqrt (k * Real.pi * R) : ℂ))) *
        Complex.exp (-Complex.I * ((k * R : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((k * ⟪θ, r'⟫_ℝ : ℝ) : ℂ))) =
      ((1 + Complex.I) / (4 * (Real.sqrt (k * Real.pi * R) : ℂ))) *
        Complex.exp (Complex.I * ((k * R : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((k * ⟪θ, r'⟫_ℝ : ℝ) : ℂ)) := by
    have h1 := neg_star_asymp_factor (Real.sqrt (k * Real.pi * R)) (k * R)
    have h2 : star (Complex.exp (Complex.I * ((k * ⟪θ, r'⟫_ℝ : ℝ) : ℂ))) =
        Complex.exp (-Complex.I * ((k * ⟪θ, r'⟫_ℝ : ℝ) : ℂ)) := by
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
        neg_mul]
    rw [star_mul, h2, ← neg_mul]
    calc -Complex.exp (-Complex.I * ((k * ⟪θ, r'⟫_ℝ : ℝ) : ℂ)) *
            star (((-1 + Complex.I) / (4 * (Real.sqrt (k * Real.pi * R) : ℂ))) *
              Complex.exp (-Complex.I * ((k * R : ℝ) : ℂ)))
        = (-star (((-1 + Complex.I) / (4 * (Real.sqrt (k * Real.pi * R) : ℂ))) *
            Complex.exp (-Complex.I * ((k * R : ℝ) : ℂ)))) *
            Complex.exp (-Complex.I * ((k * ⟪θ, r'⟫_ℝ : ℝ) : ℂ)) := by ring
      _ = _ := by rw [h1]
  rw [helmholtzFundSol_def, hpre, ← neg_star_quarter_I_hankelH2Int (k * ‖R • θ - r'‖), ← hlead,
    neg_star_sub_neg_star_norm]
  exact hbd R hR θ r' hθ hrm

/-- Shifted far-field asymptotic of `helmholtzFundSol` with linear radial amplitude factor
`1 + (1 / 2) * ⟨θ, r'⟩ / R`: for `0 < k` and `0 ≤ rMax`, there exist `R₀ ≥ 1` and `C ≥ 0` such
that for all `R ≥ R₀`, `‖θ‖ = 1`, and `‖r'‖ ≤ rMax`,
`‖helmholtzFundSol k (R • θ) r' - L * (1 + (1 / 2) * ⟨θ, r'⟩ / R)‖ ≤ C * R ^ (-(3 / 2 : ℝ))`
where `L = (exp (i π / 4) / √(8 π k R)) * exp (i k R) * exp (-i k ⟨θ, r'⟩)`. -/
theorem exists_norm_helmholtzFundSol_farField_lin_sub_le {k rMax : ℝ} (hk : 0 < k)
    (hr : 0 ≤ rMax) :
    ∃ R₀ ≥ 1, ∃ C ≥ 0, ∀ R : ℝ, R₀ ≤ R → ∀ θ r' : EuclideanSpace ℝ (Fin 2),
      ‖θ‖ = 1 → ‖r'‖ ≤ rMax →
      ‖helmholtzFundSol k (R • θ) r' -
          (Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) /
            (Real.sqrt (8 * Real.pi * k * R) : ℂ)) *
            Complex.exp (Complex.I * ((k * R : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((k * ⟪θ, r'⟫_ℝ : ℝ) : ℂ)) *
            ((1 + (1 / 2 : ℝ) * ⟪θ, r'⟫_ℝ / R : ℝ) : ℂ)‖ ≤
        C * R ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨R₀, hR₀, C₀, hC₀, hbd⟩ := exists_norm_helmholtzFundSol_farField_sub_le hk hr
  let c₁ : ℝ := rMax / (2 * Real.sqrt (8 * Real.pi * k))
  refine ⟨R₀, hR₀, C₀ + c₁, by positivity, fun R hR θ r' hθ hrm ↦ ?_⟩
  have hR_pos : 0 < R := by linarith
  let L : ℂ := (Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) /
      (Real.sqrt (8 * Real.pi * k * R) : ℂ)) *
    Complex.exp (Complex.I * ((k * R : ℝ) : ℂ)) *
    Complex.exp (-Complex.I * ((k * ⟪θ, r'⟫_ℝ : ℝ) : ℂ))
  have hL_norm : ‖L‖ = (Real.sqrt (8 * Real.pi * k))⁻¹ * R ^ (-(1 / 2 : ℝ)) := by
    have hexp_pi : ‖Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))‖ = 1 := by
      rw [show Complex.I * ((Real.pi / 4 : ℝ) : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I]
    have hexp_kR : ‖Complex.exp (Complex.I * ((k * R : ℝ) : ℂ))‖ = 1 := by
      rw [show Complex.I * ((k * R : ℝ) : ℂ) = ((k * R : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I]
    have hexp_kr : ‖Complex.exp (-Complex.I * ((k * ⟪θ, r'⟫_ℝ : ℝ) : ℂ))‖ = 1 := by
      rw [show -Complex.I * ((k * ⟪θ, r'⟫_ℝ : ℝ) : ℂ) =
        ((-(k * ⟪θ, r'⟫_ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hsqrt : Real.sqrt (8 * Real.pi * k * R) =
        Real.sqrt (8 * Real.pi * k) * Real.sqrt R :=
      Real.sqrt_mul (by positivity) R
    dsimp only [L]
    rw [norm_mul, norm_mul, norm_div, hexp_pi, hexp_kR, hexp_kr, mul_one, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hsqrt, one_div, mul_inv,
      Real.sqrt_eq_rpow R, ← Real.rpow_neg hR_pos.le]
  have hinner : |⟪θ, r'⟫_ℝ| ≤ rMax := by
    have hcs := abs_real_inner_le_norm θ r'
    rw [hθ, one_mul] at hcs
    exact hcs.trans hrm
  have hdiff_le : ‖L - L * ((1 + (1 / 2 : ℝ) * ⟪θ, r'⟫_ℝ / R : ℝ) : ℂ)‖ ≤
      c₁ * R ^ (-(3 / 2 : ℝ)) := by
    have hfac : L - L * ((1 + (1 / 2 : ℝ) * ⟪θ, r'⟫_ℝ / R : ℝ) : ℂ) =
        -L * (((1 / 2 : ℝ) * ⟪θ, r'⟫_ℝ / R : ℝ) : ℂ) := by
      push_cast; ring
    have hpow_comb : R ^ (-(1 / 2 : ℝ)) * R⁻¹ = R ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hR_pos]
      congr 1; norm_num
    rw [hfac, norm_mul, norm_neg, hL_norm, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos hR_pos]
    calc (Real.sqrt (8 * Real.pi * k))⁻¹ * R ^ (-(1 / 2 : ℝ)) * (1 / 2 * |⟪θ, r'⟫_ℝ| / R)
        ≤ (Real.sqrt (8 * Real.pi * k))⁻¹ * R ^ (-(1 / 2 : ℝ)) * (1 / 2 * rMax / R) := by
          gcongr
      _ = c₁ * (R ^ (-(1 / 2 : ℝ)) * R⁻¹) := by dsimp only [c₁]; ring
      _ = c₁ * R ^ (-(3 / 2 : ℝ)) := by rw [hpow_comb]
  calc ‖helmholtzFundSol k (R • θ) r' - L * ((1 + (1 / 2 : ℝ) * ⟪θ, r'⟫_ℝ / R : ℝ) : ℂ)‖
      ≤ ‖helmholtzFundSol k (R • θ) r' - L‖ +
          ‖L - L * ((1 + (1 / 2 : ℝ) * ⟪θ, r'⟫_ℝ / R : ℝ) : ℂ)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ C₀ * R ^ (-(3 / 2 : ℝ)) + c₁ * R ^ (-(3 / 2 : ℝ)) :=
        add_le_add (hbd R hR θ r' hθ hrm) hdiff_le
    _ = (C₀ + c₁) * R ^ (-(3 / 2 : ℝ)) := by ring

end FarFieldAsymptotics

/-! ### 5. Distributional Helmholtz Identity on Schwartz Functions for General `k > 0` -/

section DistributionalHelmholtz

/-- **Distributional Helmholtz identity** for `helmholtzFundSol` on 2D Schwartz test functions
for arbitrary `k > 0`: for every `φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)` and `y`,
`x ↦ (Δ φ x + k^2 φ x) * helmholtzFundSol k x y` is integrable and integrates to `-φ y`. -/
theorem integral_laplacian_add_sq_mul_helmholtzFundSol_schwartz {k : ℝ} (hk : 0 < k)
    (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (y : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun x ↦ (Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) x + (k : ℂ) ^ 2 * φ x) *
        helmholtzFundSol k x y) ∧
      ∫ x, (Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) x + (k : ℂ) ^ 2 * φ x) *
        helmholtzFundSol k x y = -φ y := by
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun u ↦ k⁻¹ • u + y
  have hg_temp : g.HasTemperateGrowth := by dsimp [g]; fun_prop
  have hg_upper : ∃ m C, ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ ≤ C * (1 + ‖g u‖) ^ m := by
    refine ⟨1, k * (1 + ‖y‖), fun u ↦ ?_⟩
    have htri : ‖k⁻¹ • u‖ ≤ ‖g u‖ + ‖y‖ := by
      calc ‖k⁻¹ • u‖ = ‖g u - y‖ := by dsimp [g]; rw [add_sub_cancel_right]
        _ ≤ ‖g u‖ + ‖y‖ := norm_sub_le _ _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk.le)] at htri
    have hmul : ‖u‖ ≤ k * (‖g u‖ + ‖y‖) := by
      simpa [hk.ne'] using mul_le_mul_of_nonneg_left htri hk.le
    have hquad : ‖g u‖ + ‖y‖ ≤ (1 + ‖y‖) * (1 + ‖g u‖) := by
      nlinarith [norm_nonneg (g u), norm_nonneg y]
    calc ‖u‖ ≤ k * (‖g u‖ + ‖y‖) := hmul
      _ ≤ k * ((1 + ‖y‖) * (1 + ‖g u‖)) := mul_le_mul_of_nonneg_left hquad hk.le
      _ = k * (1 + ‖y‖) * (1 + ‖g u‖) ^ 1 := by ring
  let ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) := SchwartzMap.compCLM ℂ hg_temp hg_upper φ
  have hψ_apply : ∀ u : EuclideanSpace ℝ (Fin 2), ψ u = φ (k⁻¹ • u + y) := fun _ ↦ rfl
  have hψ_lap : ∀ u : EuclideanSpace ℝ (Fin 2), Δ (ψ : EuclideanSpace ℝ (Fin 2) → ℂ) u =
      ((k⁻¹ : ℝ) ^ 2 : ℂ) * Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (k⁻¹ • u + y) := fun u ↦ by
    have hfun : (ψ : EuclideanSpace ℝ (Fin 2) → ℂ) =
        fun w ↦ (fun z ↦ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (z + y)) (k⁻¹ • w) := rfl
    rw [hfun, TauCeti.laplacian_comp_smul_right k⁻¹
        (fun z ↦ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (z + y)),
      TauCeti.laplacian_comp_add_right (φ : EuclideanSpace ℝ (Fin 2) → ℂ) y]
    dsimp only
    rw [Complex.real_smul]; push_cast; rfl
  have hF_eq : ∀ u : EuclideanSpace ℝ (Fin 2),
      (Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (k⁻¹ • u + y) +
          (k : ℂ) ^ 2 * φ (k⁻¹ • u + y)) * helmholtzFundSol k (k⁻¹ • u + y) y =
      -((k : ℂ) ^ 2) * ((-Δ (ψ : EuclideanSpace ℝ (Fin 2) → ℂ) u - ψ u) *
        TemperedDistribution.helmholtzFundSol2D u) := fun u ↦ by
    have hfund : helmholtzFundSol k (k⁻¹ • u + y) y =
        TemperedDistribution.helmholtzFundSol2D u := by
      rw [helmholtzFundSol_eq_helmholtzFundSol2D_smul hk.le, add_sub_cancel_right, smul_smul,
        mul_inv_cancel₀ hk.ne', one_smul]
    have hlap_u : Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (k⁻¹ • u + y) =
        (k : ℂ) ^ 2 * Δ (ψ : EuclideanSpace ℝ (Fin 2) → ℂ) u := by
      rw [hψ_lap u]
      have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
      push_cast; field_simp [hkC]
    rw [hfund, hlap_u, ← hψ_apply u]
    ring
  let χ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) := -Δ ψ - ψ
  have hint_χ : Integrable (fun u : EuclideanSpace ℝ (Fin 2) ↦
      (-Δ (ψ : EuclideanSpace ℝ (Fin 2) → ℂ) u - ψ u) *
        TemperedDistribution.helmholtzFundSol2D u) := by
    simpa only [χ, sub_apply, neg_apply, SchwartzMap.laplacian_apply] using
      TemperedDistribution.integrable_schwartz_mul_helmholtzFundSol2D χ
  have hint_u : Integrable (fun u : EuclideanSpace ℝ (Fin 2) ↦
      (Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (k⁻¹ • u + y) + (k : ℂ) ^ 2 * φ (k⁻¹ • u + y)) *
        helmholtzFundSol k (k⁻¹ • u + y) y) :=
    (hint_χ.const_mul (-((k : ℂ) ^ 2))).congr (ae_of_all _ fun u ↦ (hF_eq u).symm)
  have hint_shift : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦
      (Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (z + y) + (k : ℂ) ^ 2 * φ (z + y)) *
        helmholtzFundSol k (z + y) y) :=
    (integrable_comp_smul_iff volume (fun z : EuclideanSpace ℝ (Fin 2) ↦
      (Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (z + y) + (k : ℂ) ^ 2 * φ (z + y)) *
        helmholtzFundSol k (z + y) y) (inv_ne_zero hk.ne')).mp hint_u
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) x + (k : ℂ) ^ 2 * φ x) * helmholtzFundSol k x y) := by
    simpa only [add_assoc, neg_add_cancel, add_zero] using hint_shift.comp_add_right (-y)
  refine ⟨hint, ?_⟩
  have htd := congrArg (fun T : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ) ↦ T ψ)
    TemperedDistribution.neg_laplacian_sub_helmholtzFundSol2DTempered
  have htd_eval : (-Δ TemperedDistribution.helmholtzFundSol2DTempered -
      TemperedDistribution.helmholtzFundSol2DTempered) ψ =
      ∫ u : EuclideanSpace ℝ (Fin 2), (-Δ (ψ : EuclideanSpace ℝ (Fin 2) → ℂ) u - ψ u) *
        TemperedDistribution.helmholtzFundSol2D u := by
    simp only [sub_apply, neg_apply, TemperedDistribution.laplacian_apply_apply,
      TemperedDistribution.helmholtzFundSol2DTempered_apply, SchwartzMap.laplacian_apply]
    have h1 : Integrable (fun u : EuclideanSpace ℝ (Fin 2) ↦
        -Δ (ψ : EuclideanSpace ℝ (Fin 2) → ℂ) u * TemperedDistribution.helmholtzFundSol2D u) :=
      (TemperedDistribution.integrable_schwartz_mul_helmholtzFundSol2D (Δ ψ)).neg.congr
        (ae_of_all _ fun u ↦ by
          dsimp only [Pi.neg_apply]; rw [SchwartzMap.laplacian_apply, neg_mul])
    have h2 := TemperedDistribution.integrable_schwartz_mul_helmholtzFundSol2D ψ
    rw [← integral_neg, ← integral_sub (by simpa only [neg_mul] using h1) h2]
    exact integral_congr_ae (.of_forall fun u ↦ by dsimp only; ring)
  rw [htd_eval, TemperedDistribution.delta_apply, hψ_apply, smul_zero, zero_add] at htd
  have hcov : ∫ u : EuclideanSpace ℝ (Fin 2),
      (Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (k⁻¹ • u + y) + (k : ℂ) ^ 2 * φ (k⁻¹ • u + y)) *
        helmholtzFundSol k (k⁻¹ • u + y) y =
      ((k : ℂ) ^ 2) * ∫ x : EuclideanSpace ℝ (Fin 2),
        (Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) x + (k : ℂ) ^ 2 * φ x) * helmholtzFundSol k x y := by
    rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun z : EuclideanSpace ℝ (Fin 2) ↦
        (Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (z + y) + (k : ℂ) ^ 2 * φ (z + y)) *
          helmholtzFundSol k (z + y) y) hk.le,
      integral_add_right_eq_self (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) x + (k : ℂ) ^ 2 * φ x) *
          helmholtzFundSol k x y) y,
      finrank_euclideanSpace_fin, Complex.real_smul]
    push_cast; rfl
  have heval_u : ∫ u : EuclideanSpace ℝ (Fin 2),
      (Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (k⁻¹ • u + y) + (k : ℂ) ^ 2 * φ (k⁻¹ • u + y)) *
        helmholtzFundSol k (k⁻¹ • u + y) y =
      -((k : ℂ) ^ 2) * φ y := by
    rw [integral_congr_ae (.of_forall hF_eq), integral_const_mul, htd]
  have hk2_ne : (k : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hk.ne')
  exact mul_left_cancel₀ hk2_ne (hcov.symm.trans (by linear_combination heval_u))

end DistributionalHelmholtz

/-! ### 6. Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete non-vacuity witness: `helmholtzFundSol 1 (EuclideanSpace.single 0 1) 0 ≠ 0`. -/
theorem helmholtzFundSol_one_single_ne_zero :
    helmholtzFundSol 1 (EuclideanSpace.single 0 1) 0 ≠ 0 := by
  rw [helmholtzFundSol_one_zero_eq_helmholtzFundSol2D]
  exact TemperedDistribution.helmholtzFundSol2D_single_ne_zero

/-- Joint non-vacuity witness for `helmholtzFundSol`: at `k = 1`, `x = e_0`, `y = 0`, the kernel
is nonzero and satisfies the off-diagonal `Δ` Helmholtz PDE. -/
theorem exists_helmholtzFundSol_nonvanishing :
    ∃ (k : ℝ) (x y : EuclideanSpace ℝ (Fin 2)), 0 < k ∧ x ≠ y ∧ helmholtzFundSol k x y ≠ 0 ∧
      Δ (fun z ↦ helmholtzFundSol k z y) x + (k : ℂ) ^ 2 * helmholtzFundSol k x y = 0 := by
  have hx0 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp at h0
  exact ⟨1, EuclideanSpace.single 0 1, 0, zero_lt_one, hx0,
    helmholtzFundSol_one_single_ne_zero,
    laplacian_helmholtzFundSol_add_sq_eq_zero zero_lt_one hx0⟩

end NonVacuityWitnesses

end

end Elasticity
