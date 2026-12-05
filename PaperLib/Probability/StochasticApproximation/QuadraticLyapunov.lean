module

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import PaperLib.Probability.StochasticApproximation.StepSize
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Probability.StochasticApproximation.MartingaleNoise
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Quadratic-Lyapunov Convergence for Stochastic Approximation

Deterministic and almost-sure convergence theorems for Robbins–Monro and ordinary differential
equation (ODE) stochastic approximation recursions on finite-dimensional real inner product spaces
under radial quadratic Lyapunov dissipativity (Borkar, *Stochastic Approximation: A Dynamical
Systems Viewpoint*, 2008, Chapter 2, Corollary 3):

1. **Deterministic noise-tail cancellation and compact-annulus trapping**
   (`ProbabilityTheory.tendsto_of_quadratic_lyapunov_recursion`): for a bounded trajectory
   `θ_{n+1} = θ_n + a_n • (h(θ_n) + ζ_n + r_n)` in a finite-dimensional real inner product space
   with `a_n > 0`, `¬ Summable a`, `a_n → 0`, Lipschitz drift `h` satisfying `h(xStar) = 0` and
   `⟪x - xStar, h x⟫_ℝ < 0` for `x ≠ xStar`, convergent weighted noise sums
   `∑_{k < n} a_k • ζ_k → s`, and vanishing remainder `r_n → 0`, one has `θ_n → xStar`.
2. **Almost-sure quadratic-Lyapunov stochastic approximation**
   (`ProbabilityTheory.ae_tendsto_of_quadratic_lyapunov`,
   `ProbabilityTheory.ae_tendsto_harmonic_of_quadratic_lyapunov`): pathwise bounded recursions
   driven by `L^2` martingale-difference noise with almost-surely bounded conditional second
   moments and positive Robbins–Monro step sizes (including `a_n = 1 / (n + 1)`) converge almost
   surely to `xStar`.
3. **Diagonalizable negative-eigenvalue affine drift**
   (`ProbabilityTheory.ae_tendsto_of_linear_diag_neg`): if `T : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)`
   conjugates `A : E →L[ℝ] E` into diagonal form with strictly negative eigenvalues `lam i < 0` and
   `h x = A x + b` satisfies `A xStar + b = 0`, pushing the recursion forward along `T` yields
   `θ_n(ω) → xStar` almost everywhere even when `A` is non-symmetric.
4. **Non-vacuity and hypothesis-sharpness witnesses**
   (`ProbabilityTheory.exists_ae_tendsto_of_linear_diag_neg_finTwo`,
   `ProbabilityTheory.exists_not_tendsto_of_quadratic_lyapunov_zero_drift`,
   `ProbabilityTheory.exists_not_tendsto_zero_of_quadratic_lyapunov_const_rem`): concrete
   non-symmetric lower-triangular stochastic witness on `EuclideanSpace ℝ (Fin 2)` over `Bool`,
   together with sharpness counterexamples for omitting strict inward drift or remainder decay.

## Main declarations

* `ProbabilityTheory.tendsto_of_quadratic_lyapunov_recursion`: deterministic quadratic-Lyapunov
  convergence under convergent weighted noise partial sums and vanishing remainder.
* `ProbabilityTheory.ae_tendsto_of_quadratic_lyapunov`: almost-sure quadratic-Lyapunov convergence
  under `L^2` martingale-difference noise with pathwise bounded conditional second moments.
* `ProbabilityTheory.ae_tendsto_harmonic_of_quadratic_lyapunov`: specialization to the harmonic
  step-size schedule `n ↦ 1 / ((n : ℝ) + 1)`.
* `ProbabilityTheory.ae_tendsto_of_linear_diag_neg`: almost-sure convergence for affine drifts
  `h x = A x + b` whose linear part is continuously diagonalizable with negative eigenvalues.
* `ProbabilityTheory.exists_ae_tendsto_of_linear_diag_neg_finTwo`,
  `ProbabilityTheory.exists_not_tendsto_of_quadratic_lyapunov_zero_drift`,
  `ProbabilityTheory.exists_not_tendsto_zero_of_quadratic_lyapunov_const_rem`: two-dimensional
  non-symmetric stochastic witness and deterministic sharpness counterexamples.
-/

public section

open Filter Finset Set MeasureTheory
open scoped NNReal ENNReal Topology ProbabilityTheory InnerProductSpace

namespace ProbabilityTheory

/-! ### Deterministic noise-tail cancellation and compact-annulus trapping -/

section Deterministic

private lemma tendsto_zero_of_perturbed_lyapunov
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (ha_div : ¬ Summable a) (ha_zero : Tendsto a atTop (𝓝 0))
    {h : E → E} {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y : E, ‖h x - h y‖ ≤ L * ‖x - y‖)
    {xStar : E} (hh_eq : h xStar = 0) (hh_lyap : ∀ x : E, x ≠ xStar → ⟪x - xStar, h x⟫_ℝ < 0)
    {u δ : ℕ → E} {R : ℝ} (hR : 0 < R) (hu_bdd : ∀ n : ℕ, ‖u n‖ ≤ R)
    (hδ_zero : Tendsto δ atTop (𝓝 0))
    (hu_rec : ∀ n : ℕ, u (n + 1) = u n + a n • (h (xStar + u n) + δ n)) :
    Tendsto u atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε₀ hε₀
  let ε : ℝ := ε₀ / 2
  have hε : 0 < ε := half_pos hε₀
  let A : Set E := {v : E | ε / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ R}
  by_cases hA_ne : A.Nonempty
  · have hA_closed : IsClosed A :=
      (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    have hA_compact : IsCompact A :=
      IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E) R) hA_closed fun v hv ↦ by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hv.2
    have hh_cont : Continuous h :=
      (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun x y ↦ by
        rw [Real.coe_toNNReal L hL, dist_eq_norm, dist_eq_norm]; exact hLip x y).continuous
    let φ : E → ℝ := fun v ↦ ⟪v, h (xStar + v)⟫_ℝ
    have hφ_cont : Continuous φ :=
      continuous_id.inner (hh_cont.comp (continuous_const.add continuous_id))
    obtain ⟨v₀, hv₀_mem, hv₀_max⟩ := hA_compact.exists_isMaxOn hA_ne hφ_cont.continuousOn
    have hv₀_neg : φ v₀ < 0 := by
      have hv₀_ne : v₀ ≠ 0 := norm_ne_zero_iff.mp (by linarith [hv₀_mem.1])
      simpa only [φ, add_sub_cancel_left] using hh_lyap (xStar + v₀) (by simpa using hv₀_ne)
    let κ : ℝ := -φ v₀
    have hκ : 0 < κ := neg_pos.mpr hv₀_neg
    have hφ_le : ∀ v ∈ A, φ v ≤ -κ := fun v hv ↦ by
      dsimp only [κ]; linarith [isMaxOn_iff.mp hv₀_max v hv]
    let Mh : ℝ := L * R + 1
    have hMh : 0 < Mh := by positivity
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hδ_zero (min 1 (κ / (4 * R)))
      (lt_min zero_lt_one (by positivity))
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp ha_zero (min ((ε / 2) / Mh) ((κ / 2) / Mh ^ 2))
      (lt_min (by positivity) (by positivity))
    let N : ℕ := max N₁ N₂
    let g : ℕ → E := fun n ↦ h (xStar + u n) + δ n
    have hδ_lt : ∀ n ≥ N, ‖δ n‖ < min 1 (κ / (4 * R)) := fun n hn ↦ by
      simpa only [dist_zero_right] using hN₁ n ((le_max_left _ _).trans hn)
    have ha_lt : ∀ n ≥ N, a n < min ((ε / 2) / Mh) ((κ / 2) / Mh ^ 2) := fun n hn ↦ by
      have hd := hN₂ n ((le_max_right _ _).trans hn)
      rwa [Real.dist_eq, sub_zero, abs_of_pos (ha_pos n)] at hd
    have hg_le : ∀ n ≥ N, ‖g n‖ ≤ Mh := fun n hn ↦ by
      have hδ1 : ‖δ n‖ ≤ 1 := (hδ_lt n hn).le.trans (min_le_left _ _)
      have hhu : ‖h (xStar + u n)‖ ≤ L * R := by
        rw [← sub_zero (h (xStar + u n)), ← hh_eq]
        exact (hLip (xStar + u n) xStar).trans
          (by rw [add_sub_cancel_left]; exact mul_le_mul_of_nonneg_left (hu_bdd n) hL)
      exact (norm_add_le _ _).trans (by dsimp only [Mh]; linarith)
    have hstep_lt : ∀ n ≥ N, ‖u (n + 1) - u n‖ < ε / 2 := fun n hn ↦ by
      have hsub : u (n + 1) - u n = a n • g n := sub_eq_of_eq_add' (hu_rec n)
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (ha_pos n)]
      have ha_mh : a n < (ε / 2) / Mh := (ha_lt n hn).trans_le (min_le_left _ _)
      exact (mul_le_mul_of_nonneg_left (hg_le n hn) (ha_pos n).le).trans_lt
        ((mul_lt_mul_of_pos_right ha_mh hMh).trans_eq (div_mul_cancel₀ _ hMh.ne'))
    have hsq_dec : ∀ n ≥ N, ε / 2 ≤ ‖u n‖ → ‖u (n + 1)‖ ^ 2 ≤ ‖u n‖ ^ 2 - κ * a n := by
      intro n hn hu_ge
      have hδ_bd : ‖δ n‖ ≤ κ / (4 * R) := (hδ_lt n hn).le.trans (min_le_right _ _)
      have hin_δ : ⟪u n, δ n⟫_ℝ ≤ κ / 4 :=
        (real_inner_le_norm _ _).trans
          ((mul_le_mul (hu_bdd n) hδ_bd (norm_nonneg _) hR.le).trans_eq (by field_simp))
      have hin_g : ⟪u n, g n⟫_ℝ ≤ -(3 * κ / 4) := by
        rw [show g n = h (xStar + u n) + δ n from rfl, inner_add_right]
        linarith [hφ_le (u n) ⟨hu_ge, hu_bdd n⟩, hin_δ]
      have hsq_g : (a n) ^ 2 * ‖g n‖ ^ 2 ≤ a n * (κ / 2) := by
        have ha_mh2 : a n ≤ (κ / 2) / Mh ^ 2 := (ha_lt n hn).le.trans (min_le_right _ _)
        have hgn2 : ‖g n‖ ^ 2 ≤ Mh ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hg_le n hn) 2
        calc
          (a n) ^ 2 * ‖g n‖ ^ 2 ≤ (a n) ^ 2 * Mh ^ 2 :=
              mul_le_mul_of_nonneg_left hgn2 (sq_nonneg _)
          _ = a n * (a n * Mh ^ 2) := by ring
          _ ≤ a n * (((κ / 2) / Mh ^ 2) * Mh ^ 2) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right ha_mh2 (sq_nonneg _)) (ha_pos n).le
          _ = a n * (κ / 2) := by rw [div_mul_cancel₀ _ (pow_ne_zero 2 hMh.ne')]
      have hexp : ‖u (n + 1)‖ ^ 2 =
          ‖u n‖ ^ 2 + 2 * a n * ⟪u n, g n⟫_ℝ + (a n) ^ 2 * ‖g n‖ ^ 2 := by
        rw [hu_rec n, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (ha_pos n), mul_pow]; ring
      nlinarith [ha_pos n]
    have hex_enter : ∃ N₀ ≥ N, ‖u N₀‖ < ε / 2 := by
      by_contra! hall
      apply ha_div
      rw [← summable_nat_add_iff N]
      refine summable_of_sum_range_le (c := R ^ 2 / κ) (fun j ↦ (ha_pos (j + N)).le) fun K ↦ ?_
      have htel : κ * (∑ j ∈ Finset.range K, a (j + N)) ≤ ‖u N‖ ^ 2 - ‖u (K + N)‖ ^ 2 := by
        induction K with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, mul_add, Nat.succ_add]
          linarith [hsq_dec (k + N) (Nat.le_add_left N k) (hall (k + N) (Nat.le_add_left N k))]
      have hle_R2 : κ * (∑ j ∈ Finset.range K, a (j + N)) ≤ R ^ 2 := by
        linarith [pow_le_pow_left₀ (norm_nonneg _) (hu_bdd N) 2, sq_nonneg ‖u (K + N)‖]
      exact (le_div_iff₀' hκ).mpr hle_R2
    obtain ⟨N₀, hN₀_ge, hu_N₀⟩ := hex_enter
    have htrap : ∀ n ≥ N₀, ‖u n‖ < ε := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => linarith
      | succ k hk ih =>
        have hkN : N ≤ k := hN₀_ge.trans hk
        by_cases hlow : ‖u k‖ < ε / 2
        · have htri : ‖u (k + 1)‖ ≤ ‖u k‖ + ‖u (k + 1) - u k‖ := by
            simpa only [add_sub_cancel] using norm_add_le (u k) (u (k + 1) - u k)
          linarith [hstep_lt k hkN]
        · push Not at hlow
          have hdec := hsq_dec k hkN hlow
          have hsq_lt : ‖u (k + 1)‖ ^ 2 < ε ^ 2 := by nlinarith [norm_nonneg (u k), ha_pos k]
          nlinarith [norm_nonneg (u (k + 1))]
    exact ⟨N₀, fun n hn ↦ by rw [dist_zero_right]; exact (htrap n hn).trans (half_lt_self hε₀)⟩
  · refine ⟨0, fun n _ ↦ ?_⟩
    rw [dist_zero_right]
    have hlt : ‖u n‖ < ε / 2 := by by_contra! hge; exact hA_ne ⟨u n, hge, hu_bdd n⟩
    dsimp only [ε] at hlt; linarith

/-- **Deterministic quadratic-Lyapunov convergence**: let `E` be a finite-dimensional real inner
product space, let `a : ℕ → ℝ` satisfy `∀ n, 0 < a n`, `¬ Summable a`, and `a n → 0`, and let
`h : E → E` be Lipschitz continuous with equilibrium `h xStar = 0` satisfying
`⟪x - xStar, h x⟫_ℝ < 0` for all `x ≠ xStar`. If `θ : ℕ → E` is bounded in norm and satisfies
`θ (n + 1) = θ n + a n • (h (θ n) + ζ n + r n)` where `∑ k ∈ Finset.range n, a k • ζ k` converges
in `E` and `r n → 0`, then `θ n → xStar`. -/
theorem tendsto_of_quadratic_lyapunov_recursion
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (ha_div : ¬ Summable a) (ha_zero : Tendsto a atTop (𝓝 0))
    {h : E → E} (hh_lip : ∃ L ≥ 0, ∀ x y : E, ‖h x - h y‖ ≤ L * ‖x - y‖)
    {xStar : E} (hh_eq : h xStar = 0)
    (hh_lyap : ∀ x : E, x ≠ xStar → ⟪x - xStar, h x⟫_ℝ < 0)
    {θ ζ r : ℕ → E} (hθ_bdd : ∃ B : ℝ, ∀ n : ℕ, ‖θ n‖ ≤ B)
    (hrec : ∀ n : ℕ, θ (n + 1) = θ n + a n • (h (θ n) + ζ n + r n))
    (hζ_conv : ∃ s : E, Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, a k • ζ k) atTop (𝓝 s))
    (hr_zero : Tendsto r atTop (𝓝 0)) :
    Tendsto θ atTop (𝓝 xStar) := by
  obtain ⟨L, hL, hLip⟩ := hh_lip
  obtain ⟨B, hB⟩ := hθ_bdd
  obtain ⟨s, hs⟩ := hζ_conv
  let sSeq : ℕ → E := fun n ↦ ∑ k ∈ Finset.range n, a k • ζ k
  let z : ℕ → E := fun n ↦ sSeq n - s
  have hz_zero : Tendsto z atTop (𝓝 0) := by
    simpa only [sub_self] using hs.sub (tendsto_const_nhds (x := s))
  have hz_step : ∀ n : ℕ, z (n + 1) = z n + a n • ζ n := fun n ↦ by
    simp only [z, sSeq, Finset.sum_range_succ]; abel
  let u : ℕ → E := fun n ↦ θ n - xStar - z n
  let δ : ℕ → E := fun n ↦ (h (θ n) - h (xStar + u n)) + r n
  have hu_rec : ∀ n : ℕ, u (n + 1) = u n + a n • (h (xStar + u n) + δ n) := fun n ↦ by
    have hsum : h (xStar + u n) + δ n = h (θ n) + r n := by dsimp only [δ]; abel
    rw [hsum]
    change θ (n + 1) - xStar - z (n + 1) = (θ n - xStar - z n) + a n • (h (θ n) + r n)
    rw [hrec n, hz_step n, smul_add, smul_add, smul_add]
    abel
  have hdiff_zero : Tendsto (fun n ↦ h (θ n) - h (xStar + u n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa only [norm_zero, mul_zero] using hz_zero.norm.const_mul L)
    exact (hLip _ _).trans_eq (by rw [show θ n - (xStar + u n) = z n by dsimp only [u]; abel])
  have hδ_zero : Tendsto δ atTop (𝓝 0) := by simpa only [add_zero] using hdiff_zero.add hr_zero
  obtain ⟨Nz, hNz⟩ := Metric.tendsto_atTop.mp hz_zero 1 zero_lt_one
  let Bz : ℝ := 1 + ∑ k ∈ Finset.range Nz, ‖z k‖
  have hz_bdd : ∀ n : ℕ, ‖z n‖ ≤ Bz := fun n ↦ by
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range Nz, ‖z k‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    by_cases hn : n < Nz
    · have hle := Finset.single_le_sum (f := fun k ↦ ‖z k‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_range.mpr hn)
      dsimp only [Bz]; linarith
    · push Not at hn
      have hlt : ‖z n‖ < 1 := by simpa only [dist_zero_right] using hNz n hn
      dsimp only [Bz]; linarith
  let R : ℝ := max B 0 + ‖xStar‖ + Bz + 1
  have hR : 0 < R := by
    have hBz_nn : 0 ≤ Bz := add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    dsimp only [R]; positivity
  have hu_bdd : ∀ n : ℕ, ‖u n‖ ≤ R := fun n ↦ by
    have h1 : ‖θ n - xStar - z n‖ ≤ ‖θ n‖ + ‖xStar‖ + ‖z n‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    dsimp only [u, R]; linarith [(hB n).trans (le_max_left B 0), hz_bdd n]
  have hu_zero : Tendsto u atTop (𝓝 0) :=
    tendsto_zero_of_perturbed_lyapunov ha_pos ha_div ha_zero hL hLip hh_eq hh_lyap hR hu_bdd
      hδ_zero hu_rec
  rw [show θ = fun n ↦ xStar + u n + z n by ext n; dsimp only [u]; abel]
  simpa only [add_zero] using (tendsto_const_nhds.add hu_zero).add hz_zero

end Deterministic

/-! ### Almost-sure quadratic-Lyapunov and diagonalizable linear convergence -/

section Stochastic

/-- **Almost-sure quadratic-Lyapunov convergence**: on a finite measure space (in particular, any
probability space), let `a` be a positive Robbins–Monro step-size sequence, let `h : E → E` be
Lipschitz on a finite-dimensional real inner product space `E` with equilibrium `h xStar = 0` and
`⟪x - xStar, h x⟫_ℝ < 0` for `x ≠ xStar`, and let `ξ` be an `L^2` martingale-difference sequence
whose conditional second moments `P[‖ξ_n‖^2 | ℱ n]` are pathwise bounded almost everywhere. If
`r n ω → 0` almost everywhere and `θ` is pathwise bounded and satisfies
`θ (n + 1) ω = θ n ω + a n • (h (θ n ω) + ξ n ω + r n ω)` almost everywhere, then
`θ n ω → xStar` almost everywhere. -/
theorem ae_tendsto_of_quadratic_lyapunov
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ℱ : Filtration ℕ mΩ}
    {a : ℕ → ℝ} (ha : IsRobbinsMonroStepSize a) (ha_pos : ∀ n, 0 < a n)
    {h : E → E} (hh_lip : ∃ L ≥ 0, ∀ x y : E, ‖h x - h y‖ ≤ L * ‖x - y‖)
    {xStar : E} (hh_eq : h xStar = 0)
    (hh_lyap : ∀ x : E, x ≠ xStar → ⟪x - xStar, h x⟫_ℝ < 0)
    {ξ : ℕ → Ω → E} (hξ : MeasureTheory.IsMartingaleDifference ξ ℱ P)
    (hξ_L2 : ∀ n, MemLp (ξ n) 2 P)
    (hξ_var : ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ n : ℕ, P[fun ω' ↦ ‖ξ n ω'‖ ^ 2 | ℱ n] ω ≤ C)
    {r : ℕ → Ω → E} (hr_zero : ∀ᵐ ω ∂P, Tendsto (fun n ↦ r n ω) atTop (𝓝 0))
    {θ : ℕ → Ω → E} (hθ_bdd : ∀ᵐ ω ∂P, ∃ B : ℝ, ∀ n : ℕ, ‖θ n ω‖ ≤ B)
    (hrec : ∀ᵐ ω ∂P, ∀ n : ℕ, θ (n + 1) ω = θ n ω + a n • (h (θ n ω) + ξ n ω + r n ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ θ n ω) atTop (𝓝 xStar) := by
  have hcond_nn : ∀ᵐ ω ∂P, ∀ n : ℕ, 0 ≤ P[fun ω' ↦ ‖ξ n ω'‖ ^ 2 | ℱ n] ω :=
    ae_all_iff.mpr fun n ↦ condExp_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
  filter_upwards [hξ.ae_exists_tendsto_deterministic_weightedNoiseSum_on_event hξ_L2 a,
    hcond_nn, hξ_var, hr_zero, hθ_bdd, hrec] with ω hnoise hnn ⟨C, hC⟩ hr hθ hrec_ω
  have hsum_ω : Summable (fun n ↦ a n ^ 2 * P[fun ω' ↦ ‖ξ n ω'‖ ^ 2 | ℱ n] ω) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (sq_nonneg _) (hnn n))
      (fun n ↦ mul_le_mul_of_nonneg_left ((hC n).trans (le_max_left C 0)) (sq_nonneg _))
      (ha.summable_sq.mul_right (max C 0))
  obtain ⟨s, hs⟩ := hnoise hsum_ω
  exact tendsto_of_quadratic_lyapunov_recursion ha_pos ha.not_summable ha.tendsto_zero
    hh_lip hh_eq hh_lyap hθ hrec_ω ⟨s, by simpa only [weightedNoiseSum_def] using hs⟩ hr

/-- **Harmonic-step quadratic-Lyapunov convergence**: specialization of
`ProbabilityTheory.ae_tendsto_of_quadratic_lyapunov` to the harmonic step-size schedule
`a n = 1 / ((n : ℝ) + 1)`. -/
theorem ae_tendsto_harmonic_of_quadratic_lyapunov
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ℱ : Filtration ℕ mΩ}
    {h : E → E} (hh_lip : ∃ L ≥ 0, ∀ x y : E, ‖h x - h y‖ ≤ L * ‖x - y‖)
    {xStar : E} (hh_eq : h xStar = 0)
    (hh_lyap : ∀ x : E, x ≠ xStar → ⟪x - xStar, h x⟫_ℝ < 0)
    {ξ : ℕ → Ω → E} (hξ : MeasureTheory.IsMartingaleDifference ξ ℱ P)
    (hξ_L2 : ∀ n, MemLp (ξ n) 2 P)
    (hξ_var : ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ n : ℕ, P[fun ω' ↦ ‖ξ n ω'‖ ^ 2 | ℱ n] ω ≤ C)
    {r : ℕ → Ω → E} (hr_zero : ∀ᵐ ω ∂P, Tendsto (fun n ↦ r n ω) atTop (𝓝 0))
    {θ : ℕ → Ω → E} (hθ_bdd : ∀ᵐ ω ∂P, ∃ B : ℝ, ∀ n : ℕ, ‖θ n ω‖ ≤ B)
    (hrec : ∀ᵐ ω ∂P, ∀ n : ℕ,
      θ (n + 1) ω = θ n ω + (1 / ((n : ℝ) + 1)) • (h (θ n ω) + ξ n ω + r n ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ θ n ω) atTop (𝓝 xStar) :=
  ae_tendsto_of_quadratic_lyapunov isRobbinsMonroStepSize_one_div_succ (fun _ ↦ by positivity)
    hh_lip hh_eq hh_lyap hξ hξ_L2 hξ_var hr_zero hθ_bdd hrec

private lemma isMartingaleDifference_comp_continuousLinearMap
    {Ω E F : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {ℱ : Filtration ℕ mΩ} {ξ : ℕ → Ω → E}
    (hξ : MeasureTheory.IsMartingaleDifference ξ ℱ P) (L : E →L[ℝ] F) :
    MeasureTheory.IsMartingaleDifference (fun n ω ↦ L (ξ n ω)) ℱ P := by
  rw [MeasureTheory.isMartingaleDifference_iff]
  refine ⟨fun n ↦ L.continuous.comp_stronglyMeasurable (hξ.stronglyMeasurable_succ n),
    fun n ↦ L.integrable_comp (hξ.integrable n), fun n ↦ ?_⟩
  change P[L ∘ ξ n | ℱ n] =ᵐ[P] 0
  filter_upwards [(L.comp_condExp_comm (m := ℱ n) (hξ.integrable n)).symm,
    hξ.condExp_ae_eq_zero n] with ω hcomm h0
  simp only [Function.comp_apply, Pi.zero_apply] at hcomm h0 ⊢
  rw [hcomm, h0, map_zero]

private lemma ae_condExp_norm_comp_sq_bdd
    {Ω E F : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ℱ : Filtration ℕ mΩ} {ξ : ℕ → Ω → E} (hξ_L2 : ∀ n, MemLp (ξ n) 2 P)
    (hξ_var : ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ n : ℕ, P[fun ω' ↦ ‖ξ n ω'‖ ^ 2 | ℱ n] ω ≤ C)
    (L : E →L[ℝ] F) :
    ∀ᵐ ω ∂P, ∃ C' : ℝ, ∀ n : ℕ, P[fun ω' ↦ ‖L (ξ n ω')‖ ^ 2 | ℱ n] ω ≤ C' := by
  have hle_n : ∀ n : ℕ, P[fun ω' ↦ ‖L (ξ n ω')‖ ^ 2 | ℱ n] ≤ᵐ[P]
      fun ω ↦ ‖L‖ ^ 2 * P[fun ω' ↦ ‖ξ n ω'‖ ^ 2 | ℱ n] ω := fun n ↦ by
    have hint_L : Integrable (fun ω' ↦ ‖L (ξ n ω')‖ ^ 2) P :=
      (L.comp_memLp' (hξ_L2 n)).integrable_norm_pow (by norm_num)
    have hint_ξ : Integrable (fun ω' ↦ ‖ξ n ω'‖ ^ 2) P :=
      (hξ_L2 n).integrable_norm_pow (by norm_num)
    have hpt : (fun ω' ↦ ‖L (ξ n ω')‖ ^ 2) ≤ᵐ[P] fun ω' ↦ ‖L‖ ^ 2 * ‖ξ n ω'‖ ^ 2 :=
      ae_of_all _ fun ω' ↦
        (pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm (ξ n ω')) 2).trans_eq (mul_pow _ _ 2)
    exact (condExp_mono hint_L (hint_ξ.const_mul (‖L‖ ^ 2)) hpt).trans
      (condExp_smul (‖L‖ ^ 2) (fun ω' ↦ ‖ξ n ω'‖ ^ 2) (ℱ n)).le
  filter_upwards [ae_all_iff.mpr hle_n, hξ_var] with ω hle ⟨C, hC⟩
  exact ⟨‖L‖ ^ 2 * max C 0, fun n ↦ (hle n).trans
    (mul_le_mul_of_nonneg_left ((hC n).trans (le_max_left C 0)) (sq_nonneg ‖L‖))⟩

/-- **Almost-sure convergence for diagonalizable negative-eigenvalue affine drift**: suppose
`T : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)` conjugates `A : E →L[ℝ] E` into diagonal form
`T (A x) i = lam i * (T x) i` with `lam i < 0` for every `i : Fin d`, and `h x = A x + b` has
equilibrium `A xStar + b = 0`. Under a positive Robbins–Monro step-size schedule, `L^2`
martingale-difference noise with pathwise bounded conditional second moments, almost-surely
vanishing remainder, and pathwise bounded iterates, `θ n ω → xStar` almost everywhere. -/
theorem ae_tendsto_of_linear_diag_neg
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {d : ℕ}
    (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {A : E →L[ℝ] E} {lam : Fin d → ℝ} (hlam : ∀ i : Fin d, lam i < 0)
    (hdiag : ∀ (x : E) (i : Fin d), T (A x) i = lam i * T x i)
    {b xStar : E} (hxStar : A xStar + b = 0)
    {h : E → E} (hh : ∀ x : E, h x = A x + b)
    {a : ℕ → ℝ} (ha : IsRobbinsMonroStepSize a) (ha_pos : ∀ n, 0 < a n)
    {ξ : ℕ → Ω → E} (hξ : MeasureTheory.IsMartingaleDifference ξ ℱ P)
    (hξ_L2 : ∀ n, MemLp (ξ n) 2 P)
    (hξ_var : ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ n : ℕ, P[fun ω' ↦ ‖ξ n ω'‖ ^ 2 | ℱ n] ω ≤ C)
    {r : ℕ → Ω → E} (hr_zero : ∀ᵐ ω ∂P, Tendsto (fun n ↦ r n ω) atTop (𝓝 0))
    {θ : ℕ → Ω → E} (hθ_bdd : ∀ᵐ ω ∂P, ∃ B : ℝ, ∀ n : ℕ, ‖θ n ω‖ ≤ B)
    (hrec : ∀ᵐ ω ∂P, ∀ n : ℕ, θ (n + 1) ω = θ n ω + a n • (h (θ n ω) + ξ n ω + r n ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ θ n ω) atTop (𝓝 xStar) := by
  let LT : E →L[ℝ] EuclideanSpace ℝ (Fin d) := T.toContinuousLinearMap
  let B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    LT.comp (A.comp T.symm.toContinuousLinearMap)
  let h' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ B y + T b
  let yStar : EuclideanSpace ℝ (Fin d) := T xStar
  have hh'_lip : ∃ L ≥ 0, ∀ y₁ y₂ : EuclideanSpace ℝ (Fin d), ‖h' y₁ - h' y₂‖ ≤ L * ‖y₁ - y₂‖ :=
    ⟨‖B‖, norm_nonneg B, fun y₁ y₂ ↦ by
      rw [show h' y₁ - h' y₂ = B (y₁ - y₂) by
        dsimp only [h']; rw [add_sub_add_right_eq_sub, ← map_sub]]
      exact B.le_opNorm (y₁ - y₂)⟩
  have hh'_eq : h' yStar = 0 := by
    dsimp only [h', B, LT, yStar]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply, ← map_add, hxStar, map_zero]
  have hh'_coord : ∀ (y : EuclideanSpace ℝ (Fin d)) (i : Fin d),
      h' y i = lam i * (y i - yStar i) := fun y i ↦ by
    rw [show h' y i = h' y i - h' yStar i by rw [hh'_eq]; simp]
    have hsub : h' y - h' yStar = T (A (T.symm y - xStar)) := by
      dsimp only [h', B, LT, yStar]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply, add_sub_add_right_eq_sub, ← map_sub]
    change (h' y - h' yStar) i = _
    rw [hsub, hdiag]
    simp only [map_sub, ContinuousLinearEquiv.apply_symm_apply, yStar, PiLp.sub_apply]
  have hh'_lyap : ∀ y : EuclideanSpace ℝ (Fin d), y ≠ yStar → ⟪y - yStar, h' y⟫_ℝ < 0 := by
    intro y hy
    rw [PiLp.inner_apply]
    have hterm : ∀ i : Fin d, ⟪(y - yStar) i, h' y i⟫_ℝ = lam i * (y i - yStar i) ^ 2 := fun i ↦ by
      rw [hh'_coord y i, RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
      ring
    simp_rw [hterm]
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, y i₀ ≠ yStar i₀ := by
      by_contra! hall; exact hy (PiLp.ext hall)
    have hneg_i₀ : lam i₀ * (y i₀ - yStar i₀) ^ 2 < 0 :=
      mul_neg_of_neg_of_pos (hlam i₀) (sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀))
    have hle_zero : ∀ i ∈ Finset.univ.erase i₀, lam i * (y i - yStar i) ^ 2 ≤ 0 := fun i _ ↦
      mul_nonpos_of_nonpos_of_nonneg (hlam i).le (sq_nonneg _)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    linarith [Finset.sum_nonpos hle_zero]
  have hξ' : MeasureTheory.IsMartingaleDifference (fun n ω ↦ T (ξ n ω)) ℱ P :=
    isMartingaleDifference_comp_continuousLinearMap hξ LT
  have hξ'_L2 : ∀ n, MemLp (fun ω ↦ T (ξ n ω)) 2 P := fun n ↦ LT.comp_memLp' (hξ_L2 n)
  have hξ'_var := ae_condExp_norm_comp_sq_bdd hξ_L2 hξ_var LT
  have hr'_zero : ∀ᵐ ω ∂P, Tendsto (fun n ↦ T (r n ω)) atTop (𝓝 0) :=
    hr_zero.mono fun ω hω ↦ by
      simpa only [Function.comp_def, map_zero] using (T.continuous.tendsto 0).comp hω
  have hθ'_bdd : ∀ᵐ ω ∂P, ∃ B' : ℝ, ∀ n : ℕ, ‖T (θ n ω)‖ ≤ B' :=
    hθ_bdd.mono fun ω ⟨B₀, hB₀⟩ ↦
      ⟨‖LT‖ * max B₀ 0, fun n ↦ (LT.le_opNorm (θ n ω)).trans
        (mul_le_mul_of_nonneg_left ((hB₀ n).trans (le_max_left B₀ 0)) (norm_nonneg LT))⟩
  have hrec' : ∀ᵐ ω ∂P, ∀ n : ℕ,
      T (θ (n + 1) ω) = T (θ n ω) + a n • (h' (T (θ n ω)) + T (ξ n ω) + T (r n ω)) :=
    hrec.mono fun ω hω n ↦ by
      have hhT : h' (T (θ n ω)) = T (h (θ n ω)) := by
        dsimp only [h', B, LT]; rw [hh (θ n ω), map_add]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.symm_apply_apply]
      rw [hω n, map_add, map_smul, map_add, map_add, hhT]
  refine (ae_tendsto_of_quadratic_lyapunov ha ha_pos hh'_lip hh'_eq hh'_lyap
    hξ' hξ'_L2 hξ'_var hr'_zero hθ'_bdd hrec').mono fun ω hω ↦ ?_
  simpa only [Function.comp_def, yStar, ContinuousLinearEquiv.symm_apply_apply] using
    (T.symm.continuous.tendsto yStar).comp hω

end Stochastic

/-! ### Non-symmetric two-dimensional witness and sharpness counterexamples -/

section Witnesses

private noncomputable def nonSymmTriOp :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let e := EuclideanSpace.equiv (Fin 2) ℝ
  let L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x ↦ ![-x 0, 2 * x 0 - 2 * x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> (simp; ring)
      map_smul' := fun c x ↦ by
        ext i; fin_cases i
        · simp
        · simp; ring }
  e.symm.toContinuousLinearMap.comp (L.toContinuousLinearMap.comp e.toContinuousLinearMap)

private noncomputable def nonSymmDiagEquiv :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let e := EuclideanSpace.equiv (Fin 2) ℝ
  let E₂ : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x ↦ ![x 0, x 1 - 2 * x 0]
      invFun := fun y ↦ ![y 0, y 1 + 2 * y 0]
      map_add' := fun x y ↦ by
        ext i; fin_cases i
        · simp
        · simp; ring
      map_smul' := fun c x ↦ by
        ext i; fin_cases i
        · simp
        · simp; ring
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp
      right_inv := fun y ↦ by ext i; fin_cases i <;> simp }
  e.trans (E₂.toContinuousLinearEquiv.trans e.symm)

private lemma nonSymmTriOp_zero (x : EuclideanSpace ℝ (Fin 2)) : nonSymmTriOp x 0 = -x 0 := rfl

private lemma nonSymmTriOp_one (x : EuclideanSpace ℝ (Fin 2)) :
    nonSymmTriOp x 1 = 2 * x 0 - 2 * x 1 := rfl

private lemma nonSymmDiag_zero (x : EuclideanSpace ℝ (Fin 2)) : nonSymmDiagEquiv x 0 = x 0 := rfl

private lemma nonSymmDiag_one (x : EuclideanSpace ℝ (Fin 2)) :
    nonSymmDiagEquiv x 1 = x 1 - 2 * x 0 := rfl

/-- **Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`**: on the fair-coin probability space over
`Bool`, the non-symmetric lower-triangular operator `A(x_0, x_1) = (-x_0, 2 x_0 - 2 x_1)` (which
fails symmetry `⟪e_1, A e_0⟫_ℝ ≠ ⟪e_0, A e_1⟫_ℝ` and is diagonalized with negative eigenvalues
`-1, -2`) and nontrivial Rademacher noise satisfy all hypotheses of
`ProbabilityTheory.ae_tendsto_of_linear_diag_neg`, yield distinct random states at step `1`, and
converge almost surely to `xStar = (1, 1)`. -/
theorem exists_ae_tendsto_of_linear_diag_neg_finTwo :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (T : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
      (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (lam : Fin 2 → ℝ) (b xStar : EuclideanSpace ℝ (Fin 2))
      (ξ θ : ℕ → Bool → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure P ∧
      (∃ u v : EuclideanSpace ℝ (Fin 2), ⟪u, A v⟫_ℝ ≠ ⟪v, A u⟫_ℝ) ∧
      (∀ i : Fin 2, lam i < 0) ∧
      (∀ (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2), T (A x) i = lam i * T x i) ∧
      A xStar + b = 0 ∧
      MeasureTheory.IsMartingaleDifference ξ ℱ P ∧
      θ 1 false ≠ θ 1 true ∧
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ θ n ω) atTop (𝓝 xStar) := by
  obtain ⟨P, ℱ, d, hP_prob, hd_md, hd0_f, hd0_t, hd_succ, _⟩ :=
    MeasureTheory.exists_nontrivial_isMartingaleDifference_bool
  let : IsProbabilityMeasure P := hP_prob
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  let lam : Fin 2 → ℝ := ![-1, -2]
  let a : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let L_v₀ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := (ContinuousLinearMap.id ℝ ℝ).smulRight v₀
  let ξ : ℕ → Bool → EuclideanSpace ℝ (Fin 2) := fun n ω ↦ L_v₀ (d n ω)
  let θ : ℕ → Bool → EuclideanSpace ℝ (Fin 2) := fun n ω ↦
    Nat.rec 0 (fun k θk ↦ θk + a k • (nonSymmTriOp θk + b + ξ k ω)) n
  have hnon_symm : ∃ u v : EuclideanSpace ℝ (Fin 2),
      ⟪u, nonSymmTriOp v⟫_ℝ ≠ ⟪v, nonSymmTriOp u⟫_ℝ := by
    refine ⟨WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 0], ?_⟩
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [nonSymmTriOp_zero, nonSymmTriOp_one, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hlam : ∀ i : Fin 2, lam i < 0 := fun i ↦ by fin_cases i <;> norm_num [lam]
  have hdiag : ∀ (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2),
      nonSymmDiagEquiv (nonSymmTriOp x) i = lam i * nonSymmDiagEquiv x i := fun x i ↦ by
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, nonSymmDiag_zero, nonSymmDiag_one, nonSymmTriOp_zero,
        nonSymmTriOp_one, lam, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  have hxStar : nonSymmTriOp xStar + b = 0 := by
    refine PiLp.ext fun i ↦ ?_
    fin_cases i <;> simp [xStar, b, nonSymmTriOp_zero, nonSymmTriOp_one]
  have hξ_md : MeasureTheory.IsMartingaleDifference ξ ℱ P :=
    isMartingaleDifference_comp_continuousLinearMap hd_md L_v₀
  have hd_le_one : ∀ n ω, ‖d n ω‖ ≤ 1 := fun n ω ↦ by
    cases n with
    | zero => cases ω <;> simp [hd0_f, hd0_t]
    | succ k => simp [hd_succ k ω]
  have hd_L2 : ∀ n, MemLp (d n) 2 P := fun n ↦
    MemLp.of_bound (hd_md.integrable n).aestronglyMeasurable 1 (ae_of_all _ (hd_le_one n))
  have hξ_L2 : ∀ n, MemLp (ξ n) 2 P := fun n ↦ L_v₀.comp_memLp' (hd_L2 n)
  have hξ_var : ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ n : ℕ, P[fun ω' ↦ ‖ξ n ω'‖ ^ 2 | ℱ n] ω ≤ C := by
    have hle1 : ∀ n : ℕ, P[fun ω' ↦ ‖d n ω'‖ ^ 2 | ℱ n] ≤ᵐ[P] fun _ ↦ (1 : ℝ) := fun n ↦ by
      have hm := condExp_mono (m := ℱ n) ((hd_L2 n).integrable_norm_pow (by norm_num))
        (integrable_const (1 : ℝ))
        (ae_of_all _ fun ω' ↦ by nlinarith [hd_le_one n ω', norm_nonneg (d n ω')])
      rwa [condExp_const (ℱ.le n) (1 : ℝ)] at hm
    exact ae_condExp_norm_comp_sq_bdd hd_L2
      ((ae_all_iff.mpr hle1).mono fun _ hω ↦ ⟨1, hω⟩) L_v₀
  have hθ1_ne : θ 1 false ≠ θ 1 true := by
    intro heq
    have h0 : (0 + a 0 • (nonSymmTriOp 0 + b + ξ 0 false)) 0 =
        (0 + a 0 • (nonSymmTriOp 0 + b + ξ 0 true)) 0 := congr_arg (fun v ↦ v 0) heq
    dsimp only [a, b, ξ, L_v₀, v₀] at h0
    rw [hd0_f, hd0_t] at h0
    simp only [map_zero, zero_add, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply] at h0
    norm_num at h0
  have hθ_bdd : ∀ᵐ ω ∂P, ∃ B : ℝ, ∀ n : ℕ, ‖θ n ω‖ ≤ B := by
    refine ae_of_all _ fun ω ↦ ?_
    let y : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ nonSymmDiagEquiv (θ n ω - xStar)
    have hy_step : ∀ m : ℕ, ∀ i : Fin 2, |y (m + 2) i| ≤ |y (m + 1) i| := fun m i ↦ by
      have hξ_zero : ξ (m + 1) ω = 0 := by simp [ξ, L_v₀, hd_succ m ω]
      have hθ_sub : θ (m + 2) ω - xStar =
          (θ (m + 1) ω - xStar) + a (m + 1) • nonSymmTriOp (θ (m + 1) ω - xStar) := by
        change (θ (m + 1) ω + a (m + 1) • (nonSymmTriOp (θ (m + 1) ω) + b + ξ (m + 1) ω)) -
          xStar = _
        rw [hξ_zero, add_zero,
          show b = -nonSymmTriOp xStar from eq_neg_of_add_eq_zero_right hxStar,
          ← sub_eq_add_neg, ← map_sub]
        abel
      have hy_eq : y (m + 2) i = (1 + a (m + 1) * lam i) * y (m + 1) i := by
        dsimp only [y]
        rw [hθ_sub, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, hdiag, smul_eq_mul]; ring
      rw [hy_eq, abs_mul]
      have ha_le : a (m + 1) ≤ 1 / 2 := by
        dsimp only [a]; push_cast
        exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
      have ha_nn : 0 ≤ a (m + 1) := by dsimp only [a]; positivity
      refine mul_le_of_le_one_left (abs_nonneg _) ?_
      fin_cases i <;> simp only [lam, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, abs_le] <;> constructor <;> linarith
    have hy_coord_bdd : ∀ n : ℕ, ∀ i : Fin 2, |y n i| ≤ max |y 0 i| |y 1 i| := fun n i ↦ by
      cases n with
      | zero => exact le_max_left _ _
      | succ k =>
        refine le_trans ?_ (le_max_right _ _)
        induction k with
        | zero => exact le_rfl
        | succ m ih => exact (hy_step m i).trans ih
    let My : ℝ := max |y 0 0| |y 1 0| + max |y 0 1| |y 1 1|
    refine ⟨‖nonSymmDiagEquiv.symm.toContinuousLinearMap‖ * My + ‖xStar‖, fun n ↦ ?_⟩
    have hyn : ‖y n‖ ≤ My := by
      have hM0 : 0 ≤ max |y 0 0| |y 1 0| := (abs_nonneg _).trans (le_max_left _ _)
      have hM1 : 0 ≤ max |y 0 1| |y 1 1| := (abs_nonneg _).trans (le_max_left _ _)
      have hsq : ‖y n‖ ^ 2 ≤ My ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs]
        dsimp only [My]
        nlinarith [hy_coord_bdd n 0, hy_coord_bdd n 1, abs_nonneg (y n 0), abs_nonneg (y n 1)]
      nlinarith [norm_nonneg (y n)]
    rw [show θ n ω = nonSymmDiagEquiv.symm (y n) + xStar by
      dsimp only [y]; rw [ContinuousLinearEquiv.symm_apply_apply, sub_add_cancel]]
    exact (norm_add_le _ _).trans (add_le_add
      ((nonSymmDiagEquiv.symm.toContinuousLinearMap.le_opNorm (y n)).trans
        (mul_le_mul_of_nonneg_left hyn (norm_nonneg _))) le_rfl)
  have hae_conv := ae_tendsto_of_linear_diag_neg nonSymmDiagEquiv hlam hdiag hxStar
    (h := fun x ↦ nonSymmTriOp x + b) (fun _ ↦ rfl)
    isRobbinsMonroStepSize_one_div_succ (fun _ ↦ by positivity)
    hξ_md hξ_L2 hξ_var (r := 0) (ae_of_all _ fun _ ↦ tendsto_const_nhds)
    hθ_bdd (ae_of_all _ fun ω n ↦ by simp [θ, a])
  exact ⟨P, ℱ, nonSymmDiagEquiv, nonSymmTriOp, lam, b, xStar, ξ, θ,
    hP_prob, hnon_symm, hlam, hdiag, hxStar, hξ_md, hθ1_ne, hae_conv⟩

/-- **Sharpness of strict inward drift**: without `∀ x ≠ xStar, ⟪x - xStar, h x⟫_ℝ < 0`, a
bounded recursion on `ℝ` with `h = 0`, harmonic step sizes `a n = 1 / (n + 1)`, zero noise, and
zero remainder satisfies every other hypothesis of
`ProbabilityTheory.tendsto_of_quadratic_lyapunov_recursion` for `xStar = 0`, yet stays identically
at `1 ≠ 0`. -/
theorem exists_not_tendsto_of_quadratic_lyapunov_zero_drift :
    ∃ (a : ℕ → ℝ) (h : ℝ → ℝ) (θ ζ r : ℕ → ℝ),
      (∀ n, 0 < a n) ∧ ¬ Summable a ∧ Tendsto a atTop (𝓝 0) ∧
      (∃ L ≥ 0, ∀ x y : ℝ, ‖h x - h y‖ ≤ L * ‖x - y‖) ∧ h 0 = 0 ∧
      (∃ B : ℝ, ∀ n : ℕ, ‖θ n‖ ≤ B) ∧
      (∀ n : ℕ, θ (n + 1) = θ n + a n • (h (θ n) + ζ n + r n)) ∧
      (∃ s : ℝ, Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, a k • ζ k) atTop (𝓝 s)) ∧
      Tendsto r atTop (𝓝 0) ∧
      ¬ Tendsto θ atTop (𝓝 0) := by
  let a : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have ha_rm : IsRobbinsMonroStepSize a := isRobbinsMonroStepSize_one_div_succ
  refine ⟨a, 0, fun _ ↦ 1, 0, 0, fun _ ↦ by dsimp only [a]; positivity,
    ha_rm.not_summable, ha_rm.tendsto_zero, ⟨0, le_rfl, fun _ _ ↦ by simp⟩, rfl,
    ⟨1, fun _ ↦ by simp⟩, fun _ ↦ by simp, ⟨0, by simp⟩, tendsto_const_nhds, ?_⟩
  intro hconv
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hconv
  norm_num at h10

/-- **Sharpness of vanishing remainder**: in any real inner product space `E`, for any nonzero bias
vector `v ≠ 0`, the linear contraction `h x = -x` (`xStar = 0`), harmonic step sizes
`a n = 1 / (n + 1)`, zero martingale noise `ζ = 0`, and constant remainder `r n = v` satisfy every
hypothesis of `ProbabilityTheory.tendsto_of_quadratic_lyapunov_recursion` except `r n → 0`, yet the
trajectory starting from `θ 0 = 0` satisfies `θ n → v ≠ 0` and hence fails to converge to `0`. -/
theorem exists_not_tendsto_zero_of_quadratic_lyapunov_const_rem
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : E} (hv : v ≠ 0) :
    ∃ (a : ℕ → ℝ) (h : E → E) (θ ζ r : ℕ → E),
      (∀ n, 0 < a n) ∧ ¬ Summable a ∧ Tendsto a atTop (𝓝 0) ∧
      (∃ L ≥ 0, ∀ x y : E, ‖h x - h y‖ ≤ L * ‖x - y‖) ∧ h 0 = 0 ∧
      (∀ x : E, x ≠ 0 → ⟪x - 0, h x⟫_ℝ < 0) ∧
      (∃ B : ℝ, ∀ n : ℕ, ‖θ n‖ ≤ B) ∧
      (∀ n : ℕ, θ (n + 1) = θ n + a n • (h (θ n) + ζ n + r n)) ∧
      (∃ s : E, Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, a k • ζ k) atTop (𝓝 s)) ∧
      Tendsto θ atTop (𝓝 v) ∧ ¬ Tendsto θ atTop (𝓝 0) := by
  let a : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have ha_rm : IsRobbinsMonroStepSize a := isRobbinsMonroStepSize_one_div_succ
  let θ : ℕ → E := fun n ↦ match n with | 0 => 0 | _ + 1 => v
  have hlyap : ∀ x : E, x ≠ 0 → ⟪x - 0, -x⟫_ℝ < 0 := fun x hx ↦ by
    rw [sub_zero, inner_neg_right, real_inner_self_eq_norm_sq]
    exact neg_lt_zero.mpr (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))
  have hθ_bdd : ∃ B : ℝ, ∀ n : ℕ, ‖θ n‖ ≤ B := ⟨‖v‖, fun n ↦ by cases n <;> simp [θ]⟩
  have hrec : ∀ n : ℕ, θ (n + 1) = θ n + a n • (-θ n + 0 + v) := fun n ↦ by
    cases n <;> simp [θ, a]
  have hθ_conv : Tendsto θ atTop (𝓝 v) :=
    tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
      cases n with | zero => omega | succ _ => rfl⟩)
  refine ⟨a, fun x ↦ -x, θ, 0, fun _ ↦ v, fun _ ↦ by dsimp only [a]; positivity,
    ha_rm.not_summable, ha_rm.tendsto_zero,
    ⟨1, zero_le_one, fun x y ↦ by rw [one_mul, neg_sub_neg, norm_sub_rev]⟩,
    neg_zero, hlyap, hθ_bdd, hrec, ⟨0, by simp⟩, hθ_conv,
    fun h0 ↦ hv (tendsto_nhds_unique hθ_conv h0)⟩

end Witnesses

end ProbabilityTheory
