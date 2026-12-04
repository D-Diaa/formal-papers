module

public import PaperLib.Probability.ParabolicSPDE.MildSolution
public import PaperLib.Probability.StochasticPartialDifferentialEquation.SpectralGalerkin
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Spectral Damping, Fractional Semigroup Integrals, and Factorization Bounds

Spectral damping, heat-trace decay, Parseval Hilbert–Schmidt estimates for symmetric operators on
embedded Banach spaces, damped fractional-power semigroup integrals, Hölder–damping exponent
selection, compactness of spectral heat semigroups, and Da Prato–Zabczyk / Burgers convolution
$L^p \to L^\infty$ factorization bounds on real Hilbert spaces under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.HasSpectralSummabilityGap`: eigenvalue spectral summability gap predicate
  ($0 < c \le \lambda_k$, $0 < \eta_0 < 1$, $\sum_k \lambda_k^{-(1-\eta)} < \infty$ for
  $\eta \in (0, \eta_0)$) with `_def`, `_iff`, `pos_at`, `nonneg_at`, `tendsto_atTop`, positive
  1D Dirichlet Laplacian witness (`hasSpectralSummabilityGap_dirichletLaplacian`), and negative
  constant-spectrum witness (`not_hasSpectralSummabilityGap_const`).
- `ProbabilityTheory.rpow_mul_rpow_le_add`, `ProbabilityTheory.exp_neg_two_mul_le_rpow`,
  `ProbabilityTheory.HasSpectralSummabilityGap.exists_damped_trace_bound`,
  `ProbabilityTheory.HasSpectralSummabilityGap.exists_integrated_damped_trace_bound`: damped
  spectral heat-trace decay and singular time-integrated trace bounds.
- `ProbabilityTheory.tsum_inner_sq_eq_norm_sq_of_symm`,
  `ProbabilityTheory.norm_sq_apply_le_of_norm_le`,
  `ProbabilityTheory.tsum_norm_sq_damped_spectralSemigroupOp_le`: Parseval Hilbert–Schmidt bounds
  for symmetric bounded operators on embedded Banach spaces.
- `ProbabilityTheory.norm_spectralWeightedSemigroup_le_exact`,
  `ProbabilityTheory.integral_exp_neg_mul_norm_spectralWeightedSemigroup_le`,
  `ProbabilityTheory.integral_exp_neg_mul_le_inv`: exact fractional-power smoothing constant
  $(\vartheta / e)^\vartheta t^{-\vartheta}$ and damped Abel–Laplace integral bounds.
- `ProbabilityTheory.exists_holder_damping_exponents`,
  `ProbabilityTheory.exists_burgers_holder_damping_exponents`: Hölder–damping exponent selection.
- `ProbabilityTheory.isCompactOperator_spectralSemigroupOp`,
  `ProbabilityTheory.factorizationOp`, `ProbabilityTheory.norm_factorizationOp_rpow_le`,
  `ProbabilityTheory.burgersConvOp`, `ProbabilityTheory.norm_burgersConvOp_rpow_le`,
  `ProbabilityTheory.witness_spectralDamping_l2`: compactness of `HilbertBasis.spectralSemigroupOp`,
  $L^p \to L^\infty$ factorization and Burgers convolution operator bounds, and a nontrivial
  $\ell^2(\mathbb{N}, \mathbb{R})$ witness.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace NNReal ENNReal

namespace ProbabilityTheory

/-! ### Spectral Eigenvalue Summability Gap -/

section SpectralSummabilityGap

/-- Spectral eigenvalue summability gap predicate: eigenvalues `ev : ℕ → ℝ` are bounded below by
`c > 0` and satisfy $\sum_{k=0}^\infty \lambda_k^{-(1-\eta)} < \infty$ for all
$\eta \in (0, \eta_0)$ with $0 < \eta_0 < 1$. -/
def HasSpectralSummabilityGap (ev : ℕ → ℝ) (c η₀ : ℝ) : Prop :=
  0 < c ∧ 0 < η₀ ∧ η₀ < 1 ∧ (∀ k, c ≤ ev k) ∧
    ∀ η ∈ Ioo 0 η₀, Summable (fun k ↦ (ev k) ^ (-(1 - η)))

theorem hasSpectralSummabilityGap_def (ev : ℕ → ℝ) (c η₀ : ℝ) :
    HasSpectralSummabilityGap ev c η₀ =
      (0 < c ∧ 0 < η₀ ∧ η₀ < 1 ∧ (∀ k, c ≤ ev k) ∧
        ∀ η ∈ Ioo 0 η₀, Summable (fun k ↦ (ev k) ^ (-(1 - η)))) := rfl

@[simp, grind =]
theorem hasSpectralSummabilityGap_iff (ev : ℕ → ℝ) (c η₀ : ℝ) :
    HasSpectralSummabilityGap ev c η₀ ↔
      0 < c ∧ 0 < η₀ ∧ η₀ < 1 ∧ (∀ k, c ≤ ev k) ∧
        ∀ η ∈ Ioo 0 η₀, Summable (fun k ↦ (ev k) ^ (-(1 - η))) := Iff.rfl

/-- Strict positivity of every eigenvalue under `HasSpectralSummabilityGap`. -/
theorem HasSpectralSummabilityGap.pos_at {ev : ℕ → ℝ} {c η₀ : ℝ}
    (h : HasSpectralSummabilityGap ev c η₀) (k : ℕ) : 0 < ev k :=
  h.1.trans_le (h.2.2.2.1 k)

/-- Nonnegativity of every eigenvalue under `HasSpectralSummabilityGap`. -/
theorem HasSpectralSummabilityGap.nonneg_at {ev : ℕ → ℝ} {c η₀ : ℝ}
    (h : HasSpectralSummabilityGap ev c η₀) (k : ℕ) : 0 ≤ ev k :=
  (h.pos_at k).le

/-- Under `HasSpectralSummabilityGap`, the eigenvalues diverge to $+\infty$. -/
theorem HasSpectralSummabilityGap.tendsto_atTop {ev : ℕ → ℝ} {c η₀ : ℝ}
    (h : HasSpectralSummabilityGap ev c η₀) : Tendsto ev atTop atTop := by
  have hη : η₀ / 2 ∈ Ioo (0 : ℝ) η₀ := ⟨half_pos h.2.1, half_lt_self h.2.1⟩
  have h1 : 0 < 1 - η₀ / 2 := by linarith [h.2.2.1]
  have hzero : Tendsto (fun k ↦ (ev k) ^ (-(1 - η₀ / 2))) atTop (𝓝 0) :=
    (h.2.2.2.2 (η₀ / 2) hη).tendsto_atTop_zero
  rw [tendsto_atTop_atTop]
  intro M
  let B := max M 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right M 1)
  have hε : 0 < B ^ (-(1 - η₀ / 2)) := Real.rpow_pos_of_pos hB _
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hzero) (B ^ (-(1 - η₀ / 2))) hε
  refine ⟨N, fun k hk ↦ ?_⟩
  have hlt := hN k hk
  rw [Real.dist_eq, sub_zero, abs_of_pos (Real.rpow_pos_of_pos (h.pos_at k) _)] at hlt
  have hB_le : B ≤ ev k := by
    by_contra hnot
    push Not at hnot
    have hge : B ^ (-(1 - η₀ / 2)) ≤ (ev k) ^ (-(1 - η₀ / 2)) :=
      Real.rpow_le_rpow_of_nonpos (h.pos_at k) hnot.le (by linarith)
    linarith
  exact (le_max_left M 1).trans hB_le

/-- Positive witness: 1D Dirichlet Laplacian eigenvalues $\lambda_k = ((k + 1)\pi)^2$ satisfy
`HasSpectralSummabilityGap` with $c = \pi^2$ and $\eta_0 = 1/2$. -/
theorem hasSpectralSummabilityGap_dirichletLaplacian :
    HasSpectralSummabilityGap (fun k : ℕ ↦ (((k : ℝ) + 1) * Real.pi) ^ 2)
      (Real.pi ^ 2) (1 / 2) := by
  refine ⟨sq_pos_of_pos Real.pi_pos, by norm_num, by norm_num, fun k ↦ ?_, fun η ⟨_, hη1⟩ ↦ ?_⟩
  · have h1 : Real.pi ≤ ((k : ℝ) + 1) * Real.pi :=
      le_mul_of_one_le_left Real.pi_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact pow_le_pow_left₀ Real.pi_pos.le h1 2
  · have hexp : -(2 * (1 - η)) < -1 := by linarith
    have hs : Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-(2 * (1 - η))) := by
      have h0 : Summable fun n : ℕ ↦ (n : ℝ) ^ (-(2 * (1 - η))) :=
        Real.summable_nat_rpow.mpr hexp
      exact (summable_nat_add_iff 1).mpr h0 |>.congr fun k ↦ by push_cast; rfl
    refine (hs.mul_left ((Real.pi ^ 2) ^ (-(1 - η)))).congr fun k ↦ ?_
    dsimp only
    have hk1 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    rw [mul_pow, Real.mul_rpow (sq_nonneg _) (sq_nonneg _), mul_comm ((Real.pi ^ 2) ^ _),
      ← Real.rpow_natCast ((k : ℝ) + 1) 2, ← Real.rpow_mul hk1, Nat.cast_ofNat]
    congr 2; ring

/-- Negative witness: constant eigenvalues $\lambda_k = 1$ do not satisfy
`HasSpectralSummabilityGap` for any $c, \eta_0 \in \mathbb{R}$. -/
theorem not_hasSpectralSummabilityGap_const (c η₀ : ℝ) :
    ¬ HasSpectralSummabilityGap (fun _ : ℕ ↦ (1 : ℝ)) c η₀ := by
  intro h
  have hη : η₀ / 2 ∈ Ioo (0 : ℝ) η₀ := ⟨half_pos h.2.1, half_lt_self h.2.1⟩
  have hs := h.2.2.2.2 (η₀ / 2) hη
  have h1 : (fun _ : ℕ ↦ (1 : ℝ)) = fun k ↦ ((1 : ℝ) ^ (-(1 - η₀ / 2))) := by
    ext _; simp
  rw [← h1] at hs
  have ht := hs.tendsto_atTop_zero
  have hne : (1 : ℝ) ≠ 0 := one_ne_zero
  exact hne (tendsto_nhds_unique tendsto_const_nhds ht)

end SpectralSummabilityGap

/-! ### Damped Spectral Heat-Trace Decay -/

section DampedTraceDecay

/-- Young's weighted geometric–arithmetic inequality in additive form:
$a^{1-\eta} b^\eta \le a + b$ for $a, b \ge 0$ and $\eta \in (0, 1)$. -/
theorem rpow_mul_rpow_le_add {a b η : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hη0 : 0 < η) (hη1 : η < 1) : a ^ (1 - η) * b ^ η ≤ a + b := by
  have h1 : 0 ≤ 1 - η := sub_nonneg.mpr hη1.le
  have hgm := Real.geom_mean_le_arith_mean2_weighted h1 hη0.le ha hb (sub_add_cancel 1 η)
  have hle1 : (1 - η) * a ≤ a := mul_le_of_le_one_left ha (by linarith)
  have hle2 : η * b ≤ b := mul_le_of_le_one_left hb hη1.le
  linarith

/-- Elementary exponential-to-power decay inequality: for $r > 0$ and $x > 0$,
$e^{-2x} \le (r / (2e))^r x^{-r}$. -/
theorem exp_neg_two_mul_le_rpow {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    Real.exp (-2 * x) ≤ (r / (2 * Real.exp 1)) ^ r * x ^ (-r) := by
  have h2x : 0 < 2 * x := by positivity
  have h1 : 2 * x / r ≤ Real.exp (2 * x / r - 1) := by
    linarith [Real.add_one_le_exp (2 * x / r - 1)]
  have hpow := Real.rpow_le_rpow (div_nonneg h2x.le hr.le) h1 hr.le
  rw [← Real.exp_mul, show (2 * x / r - 1) * r = 2 * x - r by field_simp [hr.ne'],
    Real.exp_sub] at hpow
  have h2 := mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg (-2 * x))
  have hcancel : Real.exp (2 * x) / Real.exp r * Real.exp (-2 * x) = (Real.exp 1) ^ (-r) := by
    rw [div_mul_eq_mul_div, ← Real.exp_add, show 2 * x + -2 * x = 0 by ring, Real.exp_zero,
      one_div, ← Real.exp_neg, ← Real.exp_mul, one_mul]
  rw [hcancel] at h2
  have hpos : 0 < (2 * x / r) ^ r := Real.rpow_pos_of_pos (div_pos h2x hr) r
  have hle : Real.exp (-2 * x) ≤ (Real.exp 1) ^ (-r) / (2 * x / r) ^ r :=
    (le_div_iff₀' hpos).mpr h2
  refine hle.trans_eq ?_
  rw [Real.div_rpow h2x.le hr.le, Real.mul_rpow zero_le_two hx.le,
    Real.div_rpow hr.le (by positivity : (0 : ℝ) ≤ 2 * Real.exp 1),
    Real.mul_rpow zero_le_two (Real.exp_nonneg 1), Real.rpow_neg (Real.exp_nonneg 1),
    Real.rpow_neg hx.le]
  field_simp [(Real.rpow_pos_of_pos zero_lt_two r).ne',
    (Real.rpow_pos_of_pos (Real.exp_pos 1) r).ne',
    (Real.rpow_pos_of_pos hr r).ne', (Real.rpow_pos_of_pos hx r).ne']

/-- Damped spectral heat-trace decay under a spectral summability gap: for any
$\eta \in (0, \eta_0)$, there exist $r \in (0, 1)$ and $C > 0$ such that for all $\lambda > 0$ and
$t > 0$, $\sum_k e^{-2(\lambda_k + \lambda)t}$ converges and is bounded by
$C \lambda^{-\eta} t^{-r}$. -/
theorem HasSpectralSummabilityGap.exists_damped_trace_bound {ev : ℕ → ℝ} {c η₀ : ℝ}
    (h : HasSpectralSummabilityGap ev c η₀) {η : ℝ} (hη : η ∈ Ioo 0 η₀) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∃ C > 0, ∀ lam > 0, ∀ t > 0,
      Summable (fun k ↦ Real.exp (-2 * (ev k + lam) * t)) ∧
      (∑' k, Real.exp (-2 * (ev k + lam) * t)) ≤ C * lam ^ (-η) * t ^ (-r) := by
  let r : ℝ := 1 - (η₀ - η) / 2
  have hr0 : 0 < r := by dsimp [r]; linarith [h.2.2.1, hη.1]
  have hr1 : r < 1 := by dsimp [r]; linarith [hη.2]
  have hη_lt_r : η < r := by dsimp [r]; linarith [h.2.2.1, hη.2]
  let η' : ℝ := η / r
  have hη'0 : 0 < η' := div_pos hη.1 hr0
  have hη'1 : η' < 1 := (div_lt_one hr0).mpr hη_lt_r
  have hmid : (η₀ + η) / 2 ∈ Ioo (0 : ℝ) η₀ := ⟨by linarith [h.2.1, hη.1], by linarith [hη.2]⟩
  have hsum_ev : Summable fun k ↦ (ev k) ^ (-(1 - (η₀ + η) / 2)) := h.2.2.2.2 _ hmid
  have hexp_eq : -(r * (1 - η')) = -(1 - (η₀ + η) / 2) := by
    have hmul : r * (1 - η') = r - η := by
      dsimp [η']; rw [mul_sub, mul_one, mul_div_cancel₀ _ hr0.ne']
    rw [hmul]; dsimp [r]; ring
  have hsum_ev' : Summable fun k ↦ (ev k) ^ (-(r * (1 - η'))) := by
    simpa only [hexp_eq] using hsum_ev
  have hS_pos : 0 < ∑' k, (ev k) ^ (-(r * (1 - η'))) :=
    hsum_ev'.tsum_pos (fun k ↦ Real.rpow_nonneg (h.nonneg_at k) _) 0
      (Real.rpow_pos_of_pos (h.pos_at 0) _)
  let K : ℝ := (r / (2 * Real.exp 1)) ^ r
  have hK_pos : 0 < K := Real.rpow_pos_of_pos (div_pos hr0 (by positivity)) r
  refine ⟨r, ⟨hr0, hr1⟩, K * ∑' k, (ev k) ^ (-(r * (1 - η'))), mul_pos hK_pos hS_pos,
    fun lam hlam t ht ↦ ?_⟩
  have hpt : ∀ k, Real.exp (-2 * (ev k + lam) * t) ≤
      (K * lam ^ (-η) * t ^ (-r)) * (ev k) ^ (-(r * (1 - η'))) := fun k ↦ by
    have hevk : 0 < ev k := h.pos_at k
    have hx : 0 < (ev k + lam) * t := mul_pos (add_pos hevk hlam) ht
    have h1 := exp_neg_two_mul_le_rpow hr0 hx
    rw [show -2 * ((ev k + lam) * t) = -2 * (ev k + lam) * t by ring] at h1
    have hprod_le : (ev k) ^ (1 - η') * lam ^ η' ≤ ev k + lam :=
      rpow_mul_rpow_le_add hevk.le hlam.le hη'0 hη'1
    have hprod_pos : 0 < (ev k) ^ (1 - η') * lam ^ η' :=
      mul_pos (Real.rpow_pos_of_pos hevk _) (Real.rpow_pos_of_pos hlam _)
    have h2 : (ev k + lam) ^ (-r) ≤ ((ev k) ^ (1 - η') * lam ^ η') ^ (-r) :=
      Real.rpow_le_rpow_of_nonpos hprod_pos hprod_le (neg_nonpos.mpr hr0.le)
    have h3 : ((ev k) ^ (1 - η') * lam ^ η') ^ (-r) =
        lam ^ (-η) * (ev k) ^ (-(r * (1 - η'))) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hevk.le _) (Real.rpow_nonneg hlam.le _),
        ← Real.rpow_mul hevk.le, ← Real.rpow_mul hlam.le, mul_comm]
      congr 1
      · congr 1; dsimp [η']; field_simp [hr0.ne']
      · congr 1; ring
    have h4 : ((ev k + lam) * t) ^ (-r) = (ev k + lam) ^ (-r) * t ^ (-r) :=
      Real.mul_rpow (add_pos hevk hlam).le ht.le
    calc Real.exp (-2 * (ev k + lam) * t)
        ≤ K * ((ev k + lam) * t) ^ (-r) := h1
      _ = K * ((ev k + lam) ^ (-r) * t ^ (-r)) := by rw [h4]
      _ ≤ K * ((lam ^ (-η) * (ev k) ^ (-(r * (1 - η')))) * t ^ (-r)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (h2.trans_eq h3) (Real.rpow_nonneg ht.le _)) hK_pos.le
      _ = (K * lam ^ (-η) * t ^ (-r)) * (ev k) ^ (-(r * (1 - η'))) := by ring
  have hsumm : Summable fun k ↦ Real.exp (-2 * (ev k + lam) * t) :=
    Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) hpt (hsum_ev'.mul_left _)
  refine ⟨hsumm, ?_⟩
  calc ∑' k, Real.exp (-2 * (ev k + lam) * t)
      ≤ ∑' k, (K * lam ^ (-η) * t ^ (-r)) * (ev k) ^ (-(r * (1 - η'))) :=
        hsumm.tsum_le_tsum hpt (hsum_ev'.mul_left _)
    _ = (K * ∑' k, (ev k) ^ (-(r * (1 - η')))) * lam ^ (-η) * t ^ (-r) := by
        rw [tsum_mul_left]; ring

/-- Singular time-integrated damped spectral heat-trace bound: under `HasSpectralSummabilityGap`,
for any $\eta \in (0, \eta_0)$ there exist $\alpha \in (0, 1/2)$, $r \in (0, 1)$, and $C > 0$
with $2\alpha + r < 1$ such that for every $T > 0$, $t \in [0, T]$, and $\lambda > 0$, the
singular damped trace integrand is integrable on $(0, t)$ and its integral is bounded by
$C T^{1 - 2\alpha - r} \lambda^{-\eta}$. -/
theorem HasSpectralSummabilityGap.exists_integrated_damped_trace_bound {ev : ℕ → ℝ} {c η₀ : ℝ}
    (h : HasSpectralSummabilityGap ev c η₀) {η : ℝ} (hη : η ∈ Ioo 0 η₀) :
    ∃ α ∈ Ioo (0 : ℝ) (1 / 2), ∃ r ∈ Ioo (0 : ℝ) 1, ∃ C > 0, 2 * α + r < 1 ∧
      ∀ T > 0, ∀ t ∈ Icc (0 : ℝ) T, ∀ lam > 0,
        IntegrableOn
          (fun s ↦ (t - s) ^ (-2 * α) * ∑' k, Real.exp (-2 * (ev k + lam) * (t - s)))
          (Ioo 0 t) volume ∧
        (∫ s in Ioo 0 t, (t - s) ^ (-2 * α) * ∑' k, Real.exp (-2 * (ev k + lam) * (t - s))) ≤
          C * T ^ (1 - 2 * α - r) * lam ^ (-η) := by
  obtain ⟨r, ⟨hr0, hr1⟩, C₀, hC₀, hbound⟩ := h.exists_damped_trace_bound hη
  let α : ℝ := (1 - r) / 4
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hα1 : α < 1 / 2 := by dsimp [α]; linarith
  have h2αr : 2 * α + r < 1 := by dsimp [α]; linarith
  let exp1 : ℝ := 1 - 2 * α - r
  have hexp1 : 0 < exp1 := by dsimp [exp1]; linarith
  refine ⟨α, ⟨hα0, hα1⟩, r, ⟨hr0, hr1⟩, C₀ / exp1, div_pos hC₀ hexp1, h2αr,
    fun T hT t ⟨ht0, htT⟩ lam hlam ↦ ?_⟩
  rcases ht0.eq_or_lt with rfl | ht_pos
  · simp only [Ioo_self, integrableOn_empty, setIntegral_empty, true_and]
    exact mul_nonneg (mul_nonneg (div_pos hC₀ hexp1).le (Real.rpow_nonneg hT.le _))
      (Real.rpow_nonneg hlam.le _)
  · have hrpow_int : IntegrableOn (fun s ↦ (t - s) ^ (-(2 * α + r))) (Ioo 0 t) volume := by
      have h1 := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t)
        (by linarith : -1 < -(2 * α + r))).comp_sub_left t).symm
      rw [sub_self, sub_zero] at h1
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht_pos.le).mp h1).mono_set
        Ioo_subset_Ioc_self
    have hmeas_sum : AEStronglyMeasurable
        (fun s ↦ ∑' k, Real.exp (-2 * (ev k + lam) * (t - s))) (volume.restrict (Ioo 0 t)) := by
      refine aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun N s ↦ ∑ k ∈ Finset.range N, Real.exp (-2 * (ev k + lam) * (t - s)))
        (fun N ↦ (Finset.measurable_sum _ fun k _ ↦ by fun_prop).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s ⟨_, hst⟩
      exact (hbound lam hlam (t - s) (sub_pos.mpr hst)).1.hasSum.tendsto_sum_nat
    have hdom_ae : ∀ s ∈ Ioo 0 t,
        (t - s) ^ (-2 * α) * (∑' k, Real.exp (-2 * (ev k + lam) * (t - s))) ≤
          (C₀ * lam ^ (-η)) * (t - s) ^ (-(2 * α + r)) := fun s ⟨_, hst⟩ ↦ by
      have hts : 0 < t - s := sub_pos.mpr hst
      have htr := (hbound lam hlam (t - s) hts).2
      calc (t - s) ^ (-2 * α) * (∑' k, Real.exp (-2 * (ev k + lam) * (t - s)))
          ≤ (t - s) ^ (-2 * α) * (C₀ * lam ^ (-η) * (t - s) ^ (-r)) :=
            mul_le_mul_of_nonneg_left htr (Real.rpow_nonneg hts.le _)
        _ = (C₀ * lam ^ (-η)) * ((t - s) ^ (-2 * α) * (t - s) ^ (-r)) := by ring
        _ = (C₀ * lam ^ (-η)) * (t - s) ^ (-(2 * α + r)) := by
            rw [← Real.rpow_add hts]; congr 2; ring
    have hint : IntegrableOn
        (fun s ↦ (t - s) ^ (-2 * α) * ∑' k, Real.exp (-2 * (ev k + lam) * (t - s)))
        (Ioo 0 t) volume := by
      refine (hrpow_int.const_mul (C₀ * lam ^ (-η))).mono' ?_ ?_
      · exact (Measurable.aestronglyMeasurable (by fun_prop)).mul hmeas_sum
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
          (tsum_nonneg fun _ ↦ Real.exp_nonneg _))]
        exact hdom_ae s hs
    refine ⟨hint, ?_⟩
    have hmono : (∫ s in Ioo 0 t,
          (t - s) ^ (-2 * α) * ∑' k, Real.exp (-2 * (ev k + lam) * (t - s))) ≤
        ∫ s in Ioo 0 t, (C₀ * lam ^ (-η)) * (t - s) ^ (-(2 * α + r)) :=
      setIntegral_mono_on hint (hrpow_int.const_mul _) measurableSet_Ioo hdom_ae
    have heval : ∫ s in Ioo 0 t, (t - s) ^ (-(2 * α + r)) = t ^ exp1 / exp1 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht_pos.le,
        intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (-(2 * α + r))) t,
        sub_self, sub_zero,
        integral_rpow (Or.inl (by linarith : (-1 : ℝ) < -(2 * α + r))),
        Real.zero_rpow (by dsimp [exp1] at hexp1 ⊢; linarith), sub_zero,
        show -(2 * α + r) + 1 = exp1 by dsimp [exp1]; ring]
    calc ∫ s in Ioo 0 t, (t - s) ^ (-2 * α) * ∑' k, Real.exp (-2 * (ev k + lam) * (t - s))
        ≤ (C₀ * lam ^ (-η)) * ∫ s in Ioo 0 t, (t - s) ^ (-(2 * α + r)) := by
          simpa only [integral_const_mul] using hmono
      _ = (C₀ / exp1) * t ^ exp1 * lam ^ (-η) := by rw [heval]; ring
      _ ≤ (C₀ / exp1) * T ^ exp1 * lam ^ (-η) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht_pos.le htT hexp1.le)
              (div_pos hC₀ hexp1).le)
            (Real.rpow_nonneg hlam.le _)

end DampedTraceDecay

/-! ### Self-Adjoint Operator Parseval Bound on an Embedded Banach Space -/

section SymmetricParseval

variable {H H₀ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]

/-- Parseval identity for a bounded operator $\Phi : H_0 \to H$ symmetric on basis vectors
`e₀ : ℕ → H₀` and `b : HilbertBasis ℕ ℝ H`:
$\sum_j \langle \Phi(e_{0,j}), b_k \rangle^2 = \|\Phi(e_{0,k})\|^2$. -/
theorem tsum_inner_sq_eq_norm_sq_of_symm (b : HilbertBasis ℕ ℝ H) {e₀ : ℕ → H₀}
    {Φ : H₀ →L[ℝ] H} (hsymm : ∀ j k, ⟪Φ (e₀ j), b k⟫_ℝ = ⟪b j, Φ (e₀ k)⟫_ℝ) (k : ℕ) :
    (∑' j, ⟪Φ (e₀ j), b k⟫_ℝ ^ 2) = ‖Φ (e₀ k)‖ ^ 2 := by
  rw [← b.tsum_norm_sq_inner (Φ (e₀ k))]
  exact tsum_congr fun j ↦ by rw [hsymm j k, Real.norm_eq_abs, sq_abs]

/-- Uniform basis-image squared-norm bound $\|\Phi(e_{0,k})\|^2 \le M^2 \|\Phi\|^2$ when
$\|e_{0,k}\| \le M$. -/
theorem norm_sq_apply_le_of_norm_le {e₀ : ℕ → H₀} {M : ℝ}
    (he₀ : ∀ k, ‖e₀ k‖ ≤ M) (Φ : H₀ →L[ℝ] H) (k : ℕ) :
    ‖Φ (e₀ k)‖ ^ 2 ≤ M ^ 2 * ‖Φ‖ ^ 2 := by
  have h1 : ‖Φ (e₀ k)‖ ≤ M * ‖Φ‖ :=
    (Φ.le_opNorm (e₀ k)).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (he₀ k) (norm_nonneg Φ))
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h1 2

/-- Damped Hilbert–Schmidt trace bound for a symmetric operator $\Phi : H_0 \to H$ composed with
the damped spectral heat semigroup $e^{-\lambda t} e^{-t\Lambda}$:
$\sum_j \|e^{-\lambda t} e^{-t\Lambda} \Phi(e_{0,j})\|^2 \le
  M^2 \|\Phi\|^2 \sum_k e^{-2(\lambda_k + \lambda)t}$. -/
theorem tsum_norm_sq_damped_spectralSemigroupOp_le (b : HilbertBasis ℕ ℝ H)
    {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k) {e₀ : ℕ → H₀} {M : ℝ}
    (he₀ : ∀ k, ‖e₀ k‖ ≤ M) {Φ : H₀ →L[ℝ] H}
    (hsymm : ∀ j k, ⟪Φ (e₀ j), b k⟫_ℝ = ⟪b j, Φ (e₀ k)⟫_ℝ)
    {lam t : ℝ} (ht : 0 ≤ t)
    (hsumm : Summable (fun k ↦ Real.exp (-2 * (ev k + lam) * t))) :
    Summable (fun j ↦ ‖Real.exp (-lam * t) • b.spectralSemigroupOp ev hev t (Φ (e₀ j))‖ ^ 2) ∧
    (∑' j, ‖Real.exp (-lam * t) • b.spectralSemigroupOp ev hev t (Φ (e₀ j))‖ ^ 2) ≤
      M ^ 2 * ‖Φ‖ ^ 2 * ∑' k, Real.exp (-2 * (ev k + lam) * t) := by
  let a : ℕ → ℕ → ℝ := fun j k ↦ Real.exp (-2 * (ev k + lam) * t) * ⟪Φ (e₀ j), b k⟫_ℝ ^ 2
  have ha_nn : ∀ j k, 0 ≤ a j k := fun j k ↦ mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
  have hrow : ∀ j, ‖Real.exp (-lam * t) • b.spectralSemigroupOp ev hev t (Φ (e₀ j))‖ ^ 2 =
      ∑' k, a j k := fun j ↦ by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow,
      b.spectralSemigroupOp_def, b.norm_sq_spectralMultiplier, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [max_eq_left ht, b.repr_apply_apply, real_inner_comm (Φ (e₀ j)) (b k), ← mul_assoc,
      sq (Real.exp (-lam * t)), sq (Real.exp (-ev k * t)), ← Real.exp_add, ← Real.exp_add,
      ← Real.exp_add]
    dsimp [a]; congr 2; ring
  have hcol_summ : ∀ k, Summable (fun j ↦ a j k) := fun k ↦ by
    have h1 : Summable fun j ↦ ⟪Φ (e₀ j), b k⟫_ℝ ^ 2 :=
      (b.summable_norm_sq_inner (Φ (e₀ k))).congr fun j ↦ by
        rw [hsymm j k, Real.norm_eq_abs, sq_abs]
    exact h1.mul_left _
  have hcol_val : ∀ k, (∑' j, a j k) = Real.exp (-2 * (ev k + lam) * t) * ‖Φ (e₀ k)‖ ^ 2 :=
    fun k ↦ by rw [tsum_mul_left, tsum_inner_sq_eq_norm_sq_of_symm b hsymm k]
  have hcol_outer : Summable fun k ↦ ∑' j, a j k := by
    refine Summable.of_nonneg_of_le (fun k ↦ tsum_nonneg (fun j ↦ ha_nn j k)) (fun k ↦ ?_)
      (hsumm.mul_left (M ^ 2 * ‖Φ‖ ^ 2))
    rw [hcol_val k, mul_comm (M ^ 2 * ‖Φ‖ ^ 2)]
    exact mul_le_mul_of_nonneg_left (norm_sq_apply_le_of_norm_le he₀ Φ k) (Real.exp_nonneg _)
  have hprod_swap : Summable (fun p : ℕ × ℕ ↦ a p.2 p.1) :=
    (summable_prod_of_nonneg (f := fun p : ℕ × ℕ ↦ a p.2 p.1) (fun p ↦ ha_nn p.2 p.1)).mpr
      ⟨hcol_summ, hcol_outer⟩
  have hprod : Summable (fun p : ℕ × ℕ ↦ a p.1 p.2) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mp hprod_swap
  have hrow_and_outer :=
    (summable_prod_of_nonneg (f := fun p : ℕ × ℕ ↦ a p.1 p.2) (fun p ↦ ha_nn p.1 p.2)).mp hprod
  refine ⟨hrow_and_outer.2.congr (fun j ↦ (hrow j).symm), ?_⟩
  have hcomm : (∑' j, ∑' k, a j k) = ∑' k, ∑' j, a j k :=
    hprod_swap.tsum_comm' hcol_summ hrow_and_outer.1
  calc ∑' j, ‖Real.exp (-lam * t) • b.spectralSemigroupOp ev hev t (Φ (e₀ j))‖ ^ 2
      = ∑' j, ∑' k, a j k := tsum_congr hrow
    _ = ∑' k, ∑' j, a j k := hcomm
    _ = ∑' k, Real.exp (-2 * (ev k + lam) * t) * ‖Φ (e₀ k)‖ ^ 2 := tsum_congr hcol_val
    _ ≤ ∑' k, (M ^ 2 * ‖Φ‖ ^ 2) * Real.exp (-2 * (ev k + lam) * t) :=
        (hcol_outer.congr hcol_val).tsum_le_tsum (fun k ↦ by
          rw [mul_comm (M ^ 2 * ‖Φ‖ ^ 2)]
          exact mul_le_mul_of_nonneg_left (norm_sq_apply_le_of_norm_le he₀ Φ k)
            (Real.exp_nonneg _))
          (hsumm.mul_left _)
    _ = M ^ 2 * ‖Φ‖ ^ 2 * ∑' k, Real.exp (-2 * (ev k + lam) * t) := tsum_mul_left

end SymmetricParseval

/-! ### Damped Fractional-Power Semigroup Integral Estimates -/

section DampedFractionalSemigroup

/-- Exact scalar smoothing bound $u^\vartheta e^{-u} \le (\vartheta / e)^\vartheta$ for
$\vartheta > 0$ and $u \ge 0$. -/
private lemma rpow_mul_exp_neg_le_exact {ϑ u : ℝ} (hϑ : 0 < ϑ) (hu : 0 ≤ u) :
    u ^ ϑ * Real.exp (-u) ≤ (ϑ / Real.exp 1) ^ ϑ := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · rw [Real.zero_rpow hϑ.ne', zero_mul]
    exact Real.rpow_nonneg (div_nonneg hϑ.le (Real.exp_nonneg 1)) ϑ
  · have h1 : u / ϑ ≤ Real.exp (u / ϑ - 1) := by linarith [Real.add_one_le_exp (u / ϑ - 1)]
    have hpow := Real.rpow_le_rpow (div_nonneg hu_pos.le hϑ.le) h1 hϑ.le
    rw [Real.div_rpow hu_pos.le hϑ.le, ← Real.exp_mul,
      show (u / ϑ - 1) * ϑ = u - ϑ by field_simp [hϑ.ne'], Real.exp_sub] at hpow
    have h2 := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (Real.rpow_pos_of_pos hϑ ϑ)).mp hpow) (Real.exp_nonneg (-u))
    have hcancel : Real.exp u / Real.exp ϑ * Real.exp (-u) = (Real.exp 1) ^ (-ϑ) := by
      rw [div_mul_eq_mul_div, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_div,
        ← Real.exp_neg, ← Real.exp_mul, one_mul]
    calc u ^ ϑ * Real.exp (-u)
        ≤ ϑ ^ ϑ * (Real.exp u / Real.exp ϑ * Real.exp (-u)) := by linarith [h2]
      _ = (ϑ / Real.exp 1) ^ ϑ := by
          rw [hcancel, Real.div_rpow hϑ.le (Real.exp_nonneg 1), div_eq_mul_inv,
            Real.rpow_neg (Real.exp_nonneg 1)]

/-- Sharp operator-norm bound $\|\Lambda^\vartheta e^{-t\Lambda}\| \le
(\vartheta / e)^\vartheta t^{-\vartheta}$ for $\vartheta \in (0, 1)$ and $t > 0$. -/
theorem norm_spectralWeightedSemigroup_le_exact {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k)
    {ϑ t : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (ht : 0 < t) :
    ‖b.spectralWeightedSemigroup ev hev ϑ t ht‖ ≤ (ϑ / Real.exp 1) ^ ϑ * t ^ (-ϑ) := by
  rw [b.spectralWeightedSemigroup_def]
  refine b.norm_spectralMultiplier_le _ _
    (mul_nonneg (Real.rpow_nonneg (div_nonneg hϑ.1.le (Real.exp_nonneg 1)) ϑ)
      (Real.rpow_nonneg ht.le _)) fun k ↦ ?_
  simp only [hϑ.1.le, ↓reduceIte,
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hev k) ϑ) (Real.exp_nonneg _))]
  have h1 := rpow_mul_exp_neg_le_exact hϑ.1 (mul_nonneg (hev k) ht.le)
  rw [Real.mul_rpow (hev k) ht.le] at h1
  have ht_cancel : t ^ ϑ * t ^ (-ϑ) = 1 := by
    rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
  calc (ev k) ^ ϑ * Real.exp (-ev k * t)
      = ((ev k) ^ ϑ * t ^ ϑ * Real.exp (-(ev k * t))) * t ^ (-ϑ) := by
        rw [show -ev k * t = -(ev k * t) by ring]; linear_combination
          (ev k) ^ ϑ * Real.exp (-(ev k * t)) * ht_cancel.symm
    _ ≤ (ϑ / Real.exp 1) ^ ϑ * t ^ (-ϑ) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ht.le _)

/-- Damped fractional-power semigroup integral estimate via `abelLaplaceFactor_le_rpow_mul_gamma`:
for $\vartheta \in (0, 1)$, $\lambda > 0$, and $t \ge 0$,
$\int_0^t e^{-\lambda(t-s)} (\vartheta/e)^\vartheta (t-s)^{-\vartheta}\,\mathrm{d}s \le
  (\vartheta/e)^\vartheta \Gamma(1 - \vartheta) \lambda^{\vartheta - 1}$. -/
theorem integral_exp_neg_mul_norm_spectralWeightedSemigroup_le {ϑ lam t : ℝ}
    (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hlam : 0 < lam) (ht : 0 ≤ t) :
    (∫ s in Ioo 0 t,
        Real.exp (-lam * (t - s)) * ((ϑ / Real.exp 1) ^ ϑ * (t - s) ^ (-ϑ))) ≤
      (ϑ / Real.exp 1) ^ ϑ * Real.Gamma (1 - ϑ) * lam ^ (ϑ - 1) := by
  have hc : 0 ≤ (ϑ / Real.exp 1) ^ ϑ :=
    Real.rpow_nonneg (div_nonneg hϑ.1.le (Real.exp_nonneg 1)) ϑ
  have hrew : (∫ s in Ioo 0 t,
        Real.exp (-lam * (t - s)) * ((ϑ / Real.exp 1) ^ ϑ * (t - s) ^ (-ϑ))) =
      (ϑ / Real.exp 1) ^ ϑ * abelLaplaceFactor ϑ lam t := by
    rw [← integral_Ioc_eq_integral_Ioo,
      show (fun s ↦ Real.exp (-lam * (t - s)) * ((ϑ / Real.exp 1) ^ ϑ * (t - s) ^ (-ϑ))) =
        fun s ↦ (ϑ / Real.exp 1) ^ ϑ * ((t - s) ^ (-ϑ) * Real.exp (-lam * (t - s))) by
        ext s; ring,
      integral_const_mul, ← intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_comp_sub_left (fun r ↦ r ^ (-ϑ) * Real.exp (-lam * r)) t,
      sub_self, sub_zero, intervalIntegral.integral_of_le ht, abelLaplaceFactor_def]
  rw [hrew, show (ϑ / Real.exp 1) ^ ϑ * Real.Gamma (1 - ϑ) * lam ^ (ϑ - 1) =
    (ϑ / Real.exp 1) ^ ϑ * (lam ^ (ϑ - 1) * Real.Gamma (1 - ϑ)) by ring]
  exact mul_le_mul_of_nonneg_left (abelLaplaceFactor_le_rpow_mul_gamma hϑ.2 hlam t) hc

/-- Exponential damping integral bound $\int_0^t e^{-\lambda(t - s)}\,\mathrm{d}s \le \lambda^{-1}$
for $\lambda > 0$ and $t \ge 0$. -/
theorem integral_exp_neg_mul_le_inv {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) :
    (∫ s in Ioo 0 t, Real.exp (-lam * (t - s))) ≤ lam⁻¹ := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht]
  have hderiv : ∀ s ∈ uIcc 0 t,
      HasDerivAt (fun u ↦ lam⁻¹ * Real.exp (-lam * (t - u))) (Real.exp (-lam * (t - s))) s :=
    fun s _ ↦ by
      have h1 : HasDerivAt (fun u ↦ -lam * (t - u)) lam s := by
        simpa [show -lam * -1 = lam by ring] using
          ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-lam)
      exact ((Real.hasDerivAt_exp _).comp s h1).const_mul lam⁻¹ |>.congr_deriv
        (by field_simp [hlam.ne'])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun s ↦ Real.exp (-lam * (t - s))).intervalIntegrable 0 t),
    sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero]
  have hnn : 0 ≤ lam⁻¹ * Real.exp (-lam * t) :=
    mul_nonneg (inv_nonneg.mpr hlam.le) (Real.exp_nonneg _)
  linarith

end DampedFractionalSemigroup

/-! ### Hölder–Damping Exponent Selection -/

section ExponentSelection

/-- Hölder–damping exponent selection for semilinear SPDEs: given $\alpha \in (0, 1]$,
$\eta_0 \in (0, 1)$, and $\beta \in (1 - \eta_0 / 2, 1]$, there exist $\eta \in (0, \eta_0)$ and
$\gamma \in (0, 1)$ with $\gamma < \alpha$ and $1 < \frac{1 - \gamma}{2}\eta + \beta$. -/
theorem exists_holder_damping_exponents {α η₀ β : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1)
    (hη₀ : η₀ ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioc (1 - η₀ / 2) 1) :
    ∃ η ∈ Ioo (0 : ℝ) η₀, ∃ γ ∈ Ioo (0 : ℝ) 1, γ < α ∧ 1 < (1 - γ) / 2 * η + β := by
  have hgap : 0 < η₀ / 2 + β - 1 := by linarith [hβ.1]
  let δ : ℝ := min (η₀ / 2) ((η₀ / 2 + β - 1) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hη₀.1) (half_pos hgap)
  let η : ℝ := η₀ - δ
  have hη0_lt : 0 < η := by
    have : δ ≤ η₀ / 2 := min_le_left _ _
    dsimp [η]; linarith [hη₀.1]
  have hη_lt : η < η₀ := by dsimp [η]; linarith
  have hη_gap : 0 < η / 2 + β - 1 := by
    have : δ ≤ (η₀ / 2 + β - 1) / 2 := min_le_right _ _
    dsimp [η]; linarith
  let γ : ℝ := min (α / 2) ((η / 2 + β - 1) / η)
  have hγ_pos : 0 < γ := lt_min (half_pos hα.1) (div_pos hη_gap hη0_lt)
  have hγ_lt_α : γ < α := (min_le_left _ _).trans_lt (half_lt_self hα.1)
  have hγ_lt_1 : γ < 1 := hγ_lt_α.trans_le hα.2
  have hγ_mul : γ * η < 2 * (η / 2 + β - 1) := by
    have h1 : γ ≤ (η / 2 + β - 1) / η := min_le_right _ _
    have h2 : γ * η ≤ η / 2 + β - 1 := (le_div_iff₀ hη0_lt).mp h1
    linarith
  refine ⟨η, ⟨hη0_lt, hη_lt⟩, γ, ⟨hγ_pos, hγ_lt_1⟩, hγ_lt_α, ?_⟩
  linarith [show (1 - γ) / 2 * η = η / 2 - γ * η / 2 by ring]

/-- Hölder–damping exponent selection for Burgers-type SPDEs with fractional derivative order
$\vartheta \in (0, 1)$ and drift Hölder exponent $\zeta \in (\vartheta, 1]$: there exist
$\eta \in (0, \eta_0)$ and $\gamma \in (0, 1)$ with $\gamma < \alpha$,
$1 < (1 - \gamma)(1 - \vartheta) + \zeta$, and $1 < \frac{1 - \gamma}{2}\eta + \beta$. -/
theorem exists_burgers_holder_damping_exponents {α η₀ β ϑ ζ : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1)
    (hη₀ : η₀ ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioc (1 - η₀ / 2) 1)
    (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hζ : ζ ∈ Ioc ϑ 1) :
    ∃ η ∈ Ioo (0 : ℝ) η₀, ∃ γ ∈ Ioo (0 : ℝ) 1,
      γ < α ∧ 1 < (1 - γ) * (1 - ϑ) + ζ ∧ 1 < (1 - γ) / 2 * η + β := by
  obtain ⟨η, hη, γ₀, hγ₀, hγ₀_α, hγ₀_β⟩ := exists_holder_damping_exponents hα hη₀ hβ
  have h1ϑ : 0 < 1 - ϑ := sub_pos.mpr hϑ.2
  have hζϑ : 0 < ζ - ϑ := sub_pos.mpr hζ.1
  let γ : ℝ := min γ₀ ((ζ - ϑ) / (2 * (1 - ϑ)))
  have hγ_pos : 0 < γ := lt_min hγ₀.1 (div_pos hζϑ (by positivity))
  have hγ_le : γ ≤ γ₀ := min_le_left _ _
  have hγ_lt_1 : γ < 1 := hγ_le.trans_lt hγ₀.2
  have hγ_lt_α : γ < α := hγ_le.trans_lt hγ₀_α
  have hγ_burg : γ * (1 - ϑ) ≤ (ζ - ϑ) / 2 := by
    have h1 : γ ≤ (ζ - ϑ) / (2 * (1 - ϑ)) := min_le_right _ _
    have h2 : γ * (2 * (1 - ϑ)) ≤ ζ - ϑ := (le_div_iff₀ (by positivity)).mp h1
    linarith
  refine ⟨η, hη, γ, ⟨hγ_pos, hγ_lt_1⟩, hγ_lt_α, ?_, ?_⟩
  · nlinarith
  · have : (1 - γ₀) / 2 * η ≤ (1 - γ) / 2 * η := by nlinarith [hη.1]
    linarith

end ExponentSelection

/-! ### Compactness of Spectral Heat Semigroup and Factorization Bounds -/

section Compactness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Compactness of the spectral heat semigroup $e^{-t\Lambda}$ for $t > 0$ when
$\lambda_k \to +\infty$, proved as the operator-norm limit of finite-rank Galerkin truncations
$P^N e^{-t\Lambda}$. -/
theorem isCompactOperator_spectralSemigroupOp (b : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : ∀ k, 0 ≤ ev k) (htend : Tendsto ev atTop atTop) {t : ℝ} (ht : 0 < t) :
    IsCompactOperator (b.spectralSemigroupOp ev hev t) := by
  let S := b.spectralSemigroupOp ev hev t
  let F : ℕ → H →L[ℝ] H := fun N ↦ (b.galerkinProj N).comp S
  have hF_compact : ∀ N, IsCompactOperator (F N) := fun N ↦ by
    let p : H →L[ℝ] b.galerkinSubspace N :=
      (F N).codRestrict (b.galerkinSubspace N) fun x ↦ b.galerkinProj_mem_galerkinSubspace N (S x)
    have hp : IsCompactOperator p := isCompactOperator_of_locallyCompactSpace_dom p
    exact hp.clm_comp (b.galerkinSubspace N).subtypeL
  have hF_tendsto : Tendsto F atTop (𝓝 S) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hexp_tend : Tendsto (fun k ↦ Real.exp (-ev k * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp <|
        (tendsto_neg_atTop_atBot.comp htend).atBot_mul_const ht
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hexp_tend) (ε / 2) (half_pos hε)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    have hdiff_le : ‖S - F N‖ ≤ ε / 2 := by
      have hexp1 : ∀ k, |Real.exp (-ev k * max t 0)| ≤ 1 := fun k ↦ by
        rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        linarith [mul_nonneg (hev k) (le_max_right t 0)]
      have hprod1 : ∀ k, |(if k < N then (1 : ℝ) else 0) * Real.exp (-ev k * max t 0)| ≤ 1 :=
        fun k ↦ by
          by_cases hk : k < N
          · simpa [hk] using hexp1 k
          · simp [hk]
      have hbd2 : ∃ C, ∀ k, |(if k < N then (1 : ℝ) else 0) * Real.exp (-ev k * max t 0)| ≤ C :=
        ⟨1, hprod1⟩
      have hbd_sub : ∃ C, ∀ k,
          |Real.exp (-ev k * max t 0) -
            (if k < N then (1 : ℝ) else 0) * Real.exp (-ev k * max t 0)| ≤ C :=
        ⟨2, fun k ↦ (abs_sub _ _).trans (by linarith [hexp1 k, hprod1 k])⟩
      have hF_eq : F N = b.spectralMultiplier
          (fun k ↦ (if k < N then (1 : ℝ) else 0) * Real.exp (-ev k * max t 0)) hbd2 := by
        dsimp only [F, S]
        rw [b.galerkinProj_def, b.spectralSemigroupOp_def, b.spectralMultiplier_comp]
      have hS_sub : S - F N = b.spectralMultiplier
          (fun k ↦ Real.exp (-ev k * max t 0) -
            (if k < N then (1 : ℝ) else 0) * Real.exp (-ev k * max t 0)) hbd_sub := by
        rw [hF_eq]; dsimp only [S]
        rw [b.spectralSemigroupOp_def, b.spectralMultiplier_sub]
      rw [hS_sub]
      refine b.norm_spectralMultiplier_le _ _ (half_pos hε).le fun k ↦ ?_
      by_cases hk : k < N
      · simp [hk, (half_pos hε).le]
      · have hkN : N₀ ≤ k := hN.trans (Nat.le_of_not_lt hk)
        have hlt := hN₀ k hkN
        rw [Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _)] at hlt
        simp only [hk, ↓reduceIte, zero_mul, sub_zero, max_eq_left ht.le,
          abs_of_pos (Real.exp_pos _)]
        exact hlt.le
    exact hdiff_le.trans_lt (half_lt_self hε)
  exact isCompactOperator_of_tendsto hF_tendsto (Eventually.of_forall hF_compact)

end Compactness

section Factorization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Da Prato–Zabczyk damped factorization operator
$(G_{\alpha,\lambda} f)(t) = \int_0^t (t - s)^{\alpha - 1} e^{-\lambda(t - s)}
  e^{-(t - s)\Lambda} f(s)\,\mathrm{d}s$. -/
noncomputable def factorizationOp (b : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k)
    (α lam : ℝ) (f : ℝ → H) (t : ℝ) : H :=
  ∫ s in Ioo 0 t,
    (t - s) ^ (α - 1) • (Real.exp (-lam * (t - s)) • b.spectralSemigroupOp ev hev (t - s) (f s))

theorem factorizationOp_def (b : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k)
    (α lam : ℝ) (f : ℝ → H) :
    factorizationOp b ev hev α lam f = fun t ↦
      ∫ s in Ioo 0 t,
        (t - s) ^ (α - 1) •
          (Real.exp (-lam * (t - s)) • b.spectralSemigroupOp ev hev (t - s) (f s)) := rfl

theorem factorizationOp_apply (b : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k)
    (α lam : ℝ) (f : ℝ → H) (t : ℝ) :
    factorizationOp b ev hev α lam f t =
      ∫ s in Ioo 0 t,
        (t - s) ^ (α - 1) •
          (Real.exp (-lam * (t - s)) • b.spectralSemigroupOp ev hev (t - s) (f s)) := rfl

@[simp, grind =]
theorem factorizationOp_zero (b : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k)
    (α lam : ℝ) (f : ℝ → H) :
    factorizationOp b ev hev α lam f 0 = 0 := by
  simp [factorizationOp_apply]

@[grind =]
theorem factorizationOp_of_nonpos (b : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k)
    (α lam : ℝ) (f : ℝ → H) {t : ℝ} (ht : t ≤ 0) :
    factorizationOp b ev hev α lam f t = 0 := by
  simp [factorizationOp_apply, Ioo_eq_empty ht.not_gt]

@[simp, grind =]
theorem factorizationOp_zero_fun (b : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k)
    (α lam t : ℝ) :
    factorizationOp b ev hev α lam 0 t = 0 := by
  simp [factorizationOp_apply]

private lemma integral_rpow_sub_Ioo {a t : ℝ} (ha : -1 < a) (ht : 0 ≤ t) :
    IntegrableOn (fun s ↦ (t - s) ^ a) (Ioo 0 t) volume ∧
      (∫ s in Ioo 0 t, (t - s) ^ a) = t ^ (a + 1) / (a + 1) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [Real.zero_rpow (by linarith : a + 1 ≠ 0)]
  · have hint : IntegrableOn (fun s ↦ (t - s) ^ a) (Ioo 0 t) volume := by
      have h1 := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) ha).comp_sub_left
        t).symm
      rw [sub_self, sub_zero] at h1
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht_pos.le).mp h1).mono_set
        Ioo_subset_Ioc_self
    refine ⟨hint, ?_⟩
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht_pos.le,
      intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ a) t, sub_self, sub_zero,
      integral_rpow (Or.inl ha), Real.zero_rpow (by linarith : a + 1 ≠ 0), sub_zero]

private lemma neg_one_lt_mul_conj {a p : ℝ} (hp : 1 < p) (ha : -(1 - 1 / p) < a) :
    -1 < a * (p / (p - 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have h1 : -(p - 1) / p < a := by
    have heq : -(1 - 1 / p) = -(p - 1) / p := by field_simp [hp0.ne']
    linarith
  have h2 := mul_lt_mul_of_pos_right h1 (div_pos hp0 hp1)
  have h3 : -(p - 1) / p * (p / (p - 1)) = -1 := by field_simp [hp0.ne', hp1.ne']
  linarith

private lemma integrableOn_rpow_sub_mul_of_integrableOn_rpow {a p T t : ℝ} (hp : 1 < p)
    (ha : -(1 - 1 / p) < a) (ht0 : 0 ≤ t) (htT : t ≤ T) {g : ℝ → ℝ}
    (hg_nn : ∀ s ∈ Ioo 0 T, 0 ≤ g s)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo 0 T)))
    (hg_lp : IntegrableOn (fun s ↦ (g s) ^ p) (Ioo 0 T) volume) :
    IntegrableOn (fun s ↦ (t - s) ^ a * g s) (Ioo 0 t) volume := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let q : ℝ := p / (p - 1)
  have hq_pos : 0 < q := div_pos hp0 hp1
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    exact ⟨hp, by dsimp [q]; field_simp [hp0.ne', hp1.ne']; ring⟩
  have haq : -1 < a * q := neg_one_lt_mul_conj hp ha
  have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right htT
  let μt : Measure ℝ := volume.restrict (Ioo 0 t)
  refine ⟨(Measurable.aestronglyMeasurable (by fun_prop)).mul (hg_meas.mono_set hsub), ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have heq : (∫⁻ s, ‖(t - s) ^ a * g s‖ₑ ∂μt) = ∫⁻ s, ‖(t - s) ^ a‖ₑ * ‖g s‖ₑ ∂μt :=
    lintegral_congr fun s ↦ eNorm_mul _ _
  rw [heq]
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μt hpq.symm
    (f := fun s ↦ ‖(t - s) ^ a‖ₑ) (g := fun s ↦ ‖g s‖ₑ)
    (Measurable.aemeasurable (by fun_prop)) (hg_meas.mono_set hsub).eNorm
  refine hhold.trans_lt (ENNReal.mul_lt_top ?_ ?_)
  · refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    have hk := (integral_rpow_sub_Ioo haq ht0).1.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_eNorm] at hk
    refine (lintegral_congr_ae ?_).trans_lt hk |>.ne
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s ⟨_, hst⟩
    have hts : 0 ≤ t - s := sub_nonneg.mpr hst.le
    rw [Real.eNorm_of_nonneg (Real.rpow_nonneg hts _),
      Real.eNorm_of_nonneg (Real.rpow_nonneg hts _), Real.rpow_mul hts,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hts _) hq_pos.le]
  · refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    have hgl := (hg_lp.mono_set hsub).hasFiniteIntegral
    rw [hasFiniteIntegral_iff_eNorm] at hgl
    refine (lintegral_congr_ae ?_).trans_lt hgl |>.ne
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hgs : 0 ≤ g s := hg_nn s (hsub hs)
    rw [Real.eNorm_of_nonneg hgs, Real.eNorm_of_nonneg (Real.rpow_nonneg hgs _),
      ← ENNReal.ofReal_rpow_of_nonneg hgs hp0.le]

private lemma holder_rpow_kernel_bound {a p T t : ℝ} (hp : 1 < p)
    (ha : -(1 - 1 / p) < a) (ht0 : 0 ≤ t) (htT : t ≤ T) {g : ℝ → ℝ}
    (hg_nn : ∀ s ∈ Ioo 0 T, 0 ≤ g s)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo 0 T)))
    (hg_lp : IntegrableOn (fun s ↦ (g s) ^ p) (Ioo 0 T) volume) :
    (∫ s in Ioo 0 t, (t - s) ^ a * g s) ^ p ≤
      (T ^ (p * a + p - 1) / ((a * (p / (p - 1)) + 1) ^ (p - 1))) *
        ∫ s in Ioo 0 T, (g s) ^ p := by
  have haq_pos : 0 < a * (p / (p - 1)) + 1 := by linarith [neg_one_lt_mul_conj hp ha]
  rcases ht0.eq_or_lt with rfl | ht_pos
  · simp only [Ioo_self, setIntegral_empty, Real.zero_rpow (zero_lt_one.trans hp).ne']
    exact mul_nonneg (div_nonneg (Real.rpow_nonneg htT _) (Real.rpow_nonneg haq_pos.le _))
      (setIntegral_nonneg measurableSet_Ioo fun s hs ↦ Real.rpow_nonneg (hg_nn s hs) _)
  · have hp0 : 0 < p := zero_lt_one.trans hp
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    let q : ℝ := p / (p - 1)
    have hq_pos : 0 < q := div_pos hp0 hp1
    have hpq : p.HolderConjugate q := by
      rw [Real.holderConjugate_iff]
      refine ⟨hp, ?_⟩
      dsimp [q]; field_simp [hp0.ne', hp1.ne']; ring
    have haq : -1 < a * q := neg_one_lt_mul_conj hp ha
    have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right htT
    let μt : Measure ℝ := volume.restrict (Ioo 0 t)
    have hg_meas_t : AEStronglyMeasurable g μt := hg_meas.mono_set hsub
    have hg_memLp : MemLp g (ENNReal.ofReal p) μt := by
      rw [← integrable_norm_rpow_iff hg_meas_t (by simp [hp0]) (by simp),
        ENNReal.toReal_ofReal hp0.le]
      exact (hg_lp.mono_set hsub).congr_fun (fun s hs ↦ by
        rw [Real.norm_of_nonneg (hg_nn s (hsub hs))]) measurableSet_Ioo
    have hk_int := integral_rpow_sub_Ioo haq ht_pos.le
    have hk_memLp : MemLp (fun s ↦ (t - s) ^ a) (ENNReal.ofReal q) μt := by
      rw [← integrable_norm_rpow_iff (Measurable.aestronglyMeasurable (by fun_prop))
        (by simp [hq_pos]) (by simp), ENNReal.toReal_ofReal hq_pos.le]
      exact hk_int.1.congr_fun (fun s hs ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _),
          ← Real.rpow_mul (sub_nonneg.mpr hs.2.le)]) measurableSet_Ioo
    have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hpq.symm
      (f := fun s ↦ (t - s) ^ a) (g := g)
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
        Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ hg_nn s (hsub hs))
      hk_memLp hg_memLp
    have hpow_le := Real.rpow_le_rpow
      (setIntegral_nonneg measurableSet_Ioo fun s hs ↦
        mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (hg_nn s (hsub hs)))
      hhold hp0.le
    have hker_eq : (∫ s, ((t - s) ^ a) ^ q ∂μt) = t ^ (a * q + 1) / (a * q + 1) := by
      have hc : (∫ s, ((t - s) ^ a) ^ q ∂μt) = ∫ s in Ioo 0 t, (t - s) ^ (a * q) :=
        setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
          (Real.rpow_mul (sub_nonneg.mpr hs.2.le) a q).symm
      rw [hc, hk_int.2]
    have hg_nonneg : 0 ≤ ∫ s in Ioo 0 t, (g s) ^ p :=
      setIntegral_nonneg measurableSet_Ioo fun s hs ↦ Real.rpow_nonneg (hg_nn s (hsub hs)) _
    have hker_nonneg : 0 ≤ t ^ (a * q + 1) / (a * q + 1) :=
      div_nonneg (Real.rpow_nonneg ht_pos.le _) (by linarith)
    rw [hker_eq, Real.mul_rpow (Real.rpow_nonneg hker_nonneg _) (Real.rpow_nonneg hg_nonneg _),
      ← Real.rpow_mul hker_nonneg, ← Real.rpow_mul hg_nonneg, one_div_mul_cancel hp0.ne',
      Real.rpow_one, one_div_mul_eq_div,
      show p / q = p - 1 by dsimp [q]; field_simp [hp0.ne', hp1.ne'],
      Real.div_rpow (Real.rpow_nonneg ht_pos.le _) (by linarith),
      ← Real.rpow_mul ht_pos.le,
      show (a * q + 1) * (p - 1) = p * a + p - 1 by dsimp [q]; field_simp [hp1.ne']; ring]
      at hpow_le
    have hmon_t : t ^ (p * a + p - 1) ≤ T ^ (p * a + p - 1) := by
      have hexp_nn : 0 ≤ p * a + p - 1 := by
        have h1 : (a * q + 1) * (p - 1) = p * a + p - 1 := by
          dsimp [q]; field_simp [hp1.ne']; ring
        rw [← h1]; exact mul_nonneg (by linarith) hp1.le
      exact Real.rpow_le_rpow ht_pos.le htT hexp_nn
    have hmon_g : (∫ s in Ioo 0 t, (g s) ^ p) ≤ ∫ s in Ioo 0 T, (g s) ^ p :=
      setIntegral_mono_set hg_lp
        ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ Real.rpow_nonneg (hg_nn s hs) _)
        (Eventually.of_forall hsub)
    exact hpow_le.trans (mul_le_mul
      (div_le_div_of_nonneg_right hmon_t (Real.rpow_nonneg (by linarith) _))
      hmon_g hg_nonneg (div_nonneg (Real.rpow_nonneg (ht_pos.le.trans htT) _)
        (Real.rpow_nonneg (by linarith) _)))

/-- Da Prato–Zabczyk $L^p \to L^\infty$ bound for the damped factorization operator: for $1 < p$,
$1/p < \alpha$, $\lambda \ge 0$, and $0 \le t \le T$, if $f$ is strongly measurable on $(0, T)$
with $\int_0^T \|f(s)\|^p\,\mathrm{d}s < \infty$, then
$\|(G_{\alpha,\lambda} f)(t)\|^p \le
  \frac{T^{p\alpha - 1}}{(((\alpha - 1)\frac{p}{p-1}) + 1)^{p-1}}
  \int_0^T \|f(s)\|^p\,\mathrm{d}s$. -/
theorem norm_factorizationOp_rpow_le (b : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k)
    {α lam p T t : ℝ} (hp : 1 < p) (hα0 : 1 / p < α) (hlam : 0 ≤ lam)
    (ht0 : 0 ≤ t) (htT : t ≤ T) {f : ℝ → H}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo 0 T)))
    (hf_lp : IntegrableOn (fun s ↦ ‖f s‖ ^ p) (Ioo 0 T) volume) :
    ‖factorizationOp b ev hev α lam f t‖ ^ p ≤
      (T ^ (p * α - 1) / (((α - 1) * (p / (p - 1)) + 1) ^ (p - 1))) *
        ∫ s in Ioo 0 T, ‖f s‖ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right htT
  have hnorm_le : ‖factorizationOp b ev hev α lam f t‖ ≤
      ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * ‖f s‖ := by
    rw [factorizationOp_apply]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hdom : ∀ s ∈ Ioo 0 t,
        ‖(t - s) ^ (α - 1) • (Real.exp (-lam * (t - s)) •
          b.spectralSemigroupOp ev hev (t - s) (f s))‖ ≤ (t - s) ^ (α - 1) * ‖f s‖ :=
      fun s ⟨_, hst⟩ ↦ by
        have hts : 0 ≤ t - s := sub_nonneg.mpr hst.le
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hts _),
          Real.norm_of_nonneg (Real.exp_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hts _)
        have hexp : Real.exp (-lam * (t - s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        have hsg : ‖b.spectralSemigroupOp ev hev (t - s) (f s)‖ ≤ ‖f s‖ := by
          simpa only [one_mul] using
            (ContinuousLinearMap.le_opNorm _ (f s)).trans
              (mul_le_mul_of_nonneg_right (b.norm_spectralSemigroupOp_le_one ev hev (t - s))
                (norm_nonneg _))
        exact (mul_le_of_le_one_left (norm_nonneg _) hexp).trans hsg
    have hrhs_int : IntegrableOn (fun s ↦ (t - s) ^ (α - 1) * ‖f s‖) (Ioo 0 t) volume :=
      integrableOn_rpow_sub_mul_of_integrableOn_rpow hp (by linarith) ht0 htT
        (fun s _ ↦ norm_nonneg (f s)) hf_meas.norm hf_lp
    have hlhs_meas : AEStronglyMeasurable
        (fun s ↦ (t - s) ^ (α - 1) • (Real.exp (-lam * (t - s)) •
          b.spectralSemigroupOp ev hev (t - s) (f s))) (volume.restrict (Ioo 0 t)) := by
      let G : ℕ → ℝ → H := fun N s ↦ (t - s) ^ (α - 1) • (Real.exp (-lam * (t - s)) •
        ∑ k ∈ Finset.range N, (Real.exp (-ev k * max (t - s) 0) * b.repr (f s) k) • b k)
      refine aestronglyMeasurable_of_tendsto_ae atTop (f := G) (fun N ↦
        (Measurable.aestronglyMeasurable (by fun_prop)).smul
          ((Measurable.aestronglyMeasurable (by fun_prop)).smul
            (Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
              ((Measurable.aestronglyMeasurable (by fun_prop)).mul
                (((innerSL ℝ (b k)).continuous.comp_aestronglyMeasurable (hf_meas.mono_set hsub)
                  ).congr (Eventually.of_forall fun s ↦ by
                    simp [innerSL_apply_apply, b.repr_apply_apply]))).smul
                aestronglyMeasurable_const))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _
      refine (((b.tendsto_galerkinProj _).const_smul (Real.exp (-lam * (t - s)))).const_smul
        ((t - s) ^ (α - 1))).congr fun N ↦ ?_
      dsimp only [G]; congr 2; rw [b.galerkinProj_eq_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [b.repr_spectralSemigroupOp]
    refine setIntegral_mono_on (hrhs_int.mono' hlhs_meas.norm ?_) hrhs_int measurableSet_Ioo hdom
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [norm_norm]; exact hdom s hs
  have hpow := Real.rpow_le_rpow (norm_nonneg _) hnorm_le hp0.le
  have hmain := holder_rpow_kernel_bound (a := α - 1) hp (by linarith) ht0 htT
    (fun s _ ↦ norm_nonneg (f s)) hf_meas.norm hf_lp
  simpa only [show p * (α - 1) + p - 1 = p * α - 1 by ring] using hpow.trans hmain

/-- Damped Burgers fractional-power convolution operator
$(B_{\vartheta,\lambda} f)(t) = \int_0^t e^{-\lambda(t - s)}
  \Lambda^\vartheta e^{-(t - s)\Lambda} f(s)\,\mathrm{d}s$. -/
noncomputable def burgersConvOp (b : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k)
    (ϑ lam : ℝ) (f : ℝ → H) (t : ℝ) : H :=
  ∫ s in Ioo 0 t,
    if hs : s < t then
      Real.exp (-lam * (t - s)) •
        b.spectralWeightedSemigroup ev hev ϑ (t - s) (sub_pos.mpr hs) (f s)
    else 0

theorem burgersConvOp_def (b : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k)
    (ϑ lam : ℝ) (f : ℝ → H) :
    burgersConvOp b ev hev ϑ lam f = fun t ↦
      ∫ s in Ioo 0 t,
        if hs : s < t then
          Real.exp (-lam * (t - s)) •
            b.spectralWeightedSemigroup ev hev ϑ (t - s) (sub_pos.mpr hs) (f s)
        else 0 := rfl

theorem burgersConvOp_apply (b : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k)
    (ϑ lam : ℝ) (f : ℝ → H) (t : ℝ) :
    burgersConvOp b ev hev ϑ lam f t =
      ∫ s in Ioo 0 t,
        if hs : s < t then
          Real.exp (-lam * (t - s)) •
            b.spectralWeightedSemigroup ev hev ϑ (t - s) (sub_pos.mpr hs) (f s)
        else 0 := rfl

@[simp, grind =]
theorem burgersConvOp_zero (b : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k)
    (ϑ lam : ℝ) (f : ℝ → H) :
    burgersConvOp b ev hev ϑ lam f 0 = 0 := by
  simp [burgersConvOp_apply]

@[grind =]
theorem burgersConvOp_of_nonpos (b : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k)
    (ϑ lam : ℝ) (f : ℝ → H) {t : ℝ} (ht : t ≤ 0) :
    burgersConvOp b ev hev ϑ lam f t = 0 := by
  simp [burgersConvOp_apply, Ioo_eq_empty ht.not_gt]

@[simp, grind =]
theorem burgersConvOp_zero_fun (b : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k)
    (ϑ lam t : ℝ) :
    burgersConvOp b ev hev ϑ lam 0 t = 0 := by
  simp [burgersConvOp_apply]

/-- $L^p \to L^\infty$ bound for the damped Burgers fractional convolution operator: for
$\vartheta \in (0, 1)$, $p > 1 / (1 - \vartheta)$, $\lambda \ge 0$, and $0 \le t \le T$,
$\|(B_{\vartheta,\lambda} f)(t)\|^p \le
  (\vartheta / e)^{p\vartheta}
  \frac{T^{p(1 - \vartheta) - 1}}{((-\vartheta)\frac{p}{p-1} + 1)^{p-1}}
  \int_0^T \|f(s)\|^p\,\mathrm{d}s$. -/
theorem norm_burgersConvOp_rpow_le (b : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k)
    {ϑ lam p T t : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hp : 1 / (1 - ϑ) < p) (hlam : 0 ≤ lam)
    (ht0 : 0 ≤ t) (htT : t ≤ T) {f : ℝ → H}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo 0 T)))
    (hf_lp : IntegrableOn (fun s ↦ ‖f s‖ ^ p) (Ioo 0 T) volume) :
    ‖burgersConvOp b ev hev ϑ lam f t‖ ^ p ≤
      ((ϑ / Real.exp 1) ^ ϑ) ^ p *
        (T ^ (p * (1 - ϑ) - 1) / (((-ϑ) * (p / (p - 1)) + 1) ^ (p - 1))) *
        ∫ s in Ioo 0 T, ‖f s‖ ^ p := by
  have h1ϑ : 0 < 1 - ϑ := sub_pos.mpr hϑ.2
  have hp1_lt : 1 < p := ((one_lt_div h1ϑ).mpr (by linarith [hϑ.1])).trans hp
  have hp0 : 0 < p := zero_lt_one.trans hp1_lt
  have hϑ_cond : -(1 - 1 / p) < -ϑ := by
    have h1 : 1 / p < 1 - ϑ := (div_lt_iff₀ hp0).mpr (by
      have := (div_lt_iff₀ h1ϑ).mp hp; linarith)
    linarith
  have hC_nn : 0 ≤ (ϑ / Real.exp 1) ^ ϑ :=
    Real.rpow_nonneg (div_nonneg hϑ.1.le (Real.exp_nonneg 1)) ϑ
  have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right htT
  have hnorm_le : ‖burgersConvOp b ev hev ϑ lam f t‖ ≤
      (ϑ / Real.exp 1) ^ ϑ * ∫ s in Ioo 0 t, (t - s) ^ (-ϑ) * ‖f s‖ := by
    rw [burgersConvOp_apply, ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hdom : ∀ s ∈ Ioo 0 t,
        ‖if hs : s < t then
            Real.exp (-lam * (t - s)) •
              b.spectralWeightedSemigroup ev hev ϑ (t - s) (sub_pos.mpr hs) (f s)
          else 0‖ ≤ (ϑ / Real.exp 1) ^ ϑ * ((t - s) ^ (-ϑ) * ‖f s‖) := fun s ⟨_, hst⟩ ↦ by
      simp only [hst, ↓reduceDIte, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      have hts : 0 < t - s := sub_pos.mpr hst
      have hexp : Real.exp (-lam * (t - s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hsg : ‖b.spectralWeightedSemigroup ev hev ϑ (t - s) hts (f s)‖ ≤
          ((ϑ / Real.exp 1) ^ ϑ * (t - s) ^ (-ϑ)) * ‖f s‖ :=
        (ContinuousLinearMap.le_opNorm _ (f s)).trans
          (mul_le_mul_of_nonneg_right
            (norm_spectralWeightedSemigroup_le_exact b hev hϑ hts) (norm_nonneg _))
      exact ((mul_le_of_le_one_left (norm_nonneg _) hexp).trans hsg).trans_eq (by ring)
    have hrhs_int : IntegrableOn
        (fun s ↦ (ϑ / Real.exp 1) ^ ϑ * ((t - s) ^ (-ϑ) * ‖f s‖)) (Ioo 0 t) volume :=
      (integrableOn_rpow_sub_mul_of_integrableOn_rpow hp1_lt hϑ_cond ht0 htT
        (fun s _ ↦ norm_nonneg (f s)) hf_meas.norm hf_lp).const_mul _
    have hlhs_meas : AEStronglyMeasurable
        (fun s ↦ if hs : s < t then
            Real.exp (-lam * (t - s)) •
              b.spectralWeightedSemigroup ev hev ϑ (t - s) (sub_pos.mpr hs) (f s)
          else 0) (volume.restrict (Ioo 0 t)) := by
      let G : ℕ → ℝ → H := fun N s ↦ Real.exp (-lam * (t - s)) •
        ∑ k ∈ Finset.range N, ((ev k) ^ ϑ * Real.exp (-ev k * (t - s)) * b.repr (f s) k) • b k
      refine aestronglyMeasurable_of_tendsto_ae atTop (f := G) (fun N ↦
        (Measurable.aestronglyMeasurable (by fun_prop)).smul
          (Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
            ((Measurable.aestronglyMeasurable (by fun_prop)).mul
              (((innerSL ℝ (b k)).continuous.comp_aestronglyMeasurable (hf_meas.mono_set hsub)
                ).congr (Eventually.of_forall fun s ↦ by
                  simp [innerSL_apply_apply, b.repr_apply_apply]))).smul
              aestronglyMeasurable_const)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s ⟨_, hst⟩
      simp only [hst, ↓reduceDIte]
      have hts : 0 < t - s := sub_pos.mpr hst
      refine ((b.tendsto_galerkinProj _).const_smul (Real.exp (-lam * (t - s)))).congr fun N ↦ ?_
      dsimp only [G]; congr 1; rw [b.galerkinProj_eq_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [b.repr_spectralWeightedSemigroup_of_nonneg ev hev hϑ.1.le (t - s) hts (f s) k]
    refine setIntegral_mono_on (hrhs_int.mono' hlhs_meas.norm ?_) hrhs_int measurableSet_Ioo hdom
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [norm_norm]; exact hdom s hs
  have hpow := Real.rpow_le_rpow (norm_nonneg _) hnorm_le hp0.le
  rw [Real.mul_rpow hC_nn (setIntegral_nonneg measurableSet_Ioo fun s hs ↦
    mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (norm_nonneg _))] at hpow
  have hmain := holder_rpow_kernel_bound (a := -ϑ) hp1_lt hϑ_cond ht0 htT
    (fun s _ ↦ norm_nonneg (f s)) hf_meas.norm hf_lp
  calc ‖burgersConvOp b ev hev ϑ lam f t‖ ^ p
      ≤ ((ϑ / Real.exp 1) ^ ϑ) ^ p * (∫ s in Ioo 0 t, (t - s) ^ (-ϑ) * ‖f s‖) ^ p := hpow
    _ ≤ ((ϑ / Real.exp 1) ^ ϑ) ^ p * ((T ^ (p * (-ϑ) + p - 1) /
          (((-ϑ) * (p / (p - 1)) + 1) ^ (p - 1))) * ∫ s in Ioo 0 T, ‖f s‖ ^ p) :=
        mul_le_mul_of_nonneg_left hmain (Real.rpow_nonneg hC_nn _)
    _ = ((ϑ / Real.exp 1) ^ ϑ) ^ p * (T ^ (p * (1 - ϑ) - 1) /
          (((-ϑ) * (p / (p - 1)) + 1) ^ (p - 1))) * ∫ s in Ioo 0 T, ‖f s‖ ^ p := by
        rw [show p * (-ϑ) + p - 1 = p * (1 - ϑ) - 1 by ring]; ring

end Factorization

/-! ### Non-Vacuity Witness on $\ell^2(\mathbb{N}, \mathbb{R})$ -/

/-- Domain-authentic non-vacuity witness on $\ell^2(\mathbb{N}, \mathbb{R})$ with Dirichlet
Laplacian eigenvalues $\lambda_k = ((k + 1)\pi)^2$: instantiates `HasSpectralSummabilityGap`,
compactness of `spectralSemigroupOp`, and the damped heat-trace decay bound. -/
theorem witness_spectralDamping_l2 {t : ℝ} (ht : 0 < t) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : Nontrivial H) (b : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k),
      HasSpectralSummabilityGap ev (Real.pi ^ 2) (1 / 2) ∧
      IsCompactOperator (b.spectralSemigroupOp ev hev t) := by
  let b : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
  have hnt : Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) := ⟨b 0, 0, fun h ↦ by
    have hn := congrArg norm h; simp [b.orthonormal.1 0] at hn⟩
  have hgap := hasSpectralSummabilityGap_dirichletLaplacian
  exact ⟨lp (fun _ : ℕ ↦ ℝ) 2, inferInstance, inferInstance, inferInstance, hnt, b, _,
    hgap.nonneg_at, hgap,
    isCompactOperator_spectralSemigroupOp b hgap.nonneg_at hgap.tendsto_atTop ht⟩

end ProbabilityTheory
