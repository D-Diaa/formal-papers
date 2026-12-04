module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Algebra.GroupWithZero.Action.Units
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.Compact

/-!
# Discrete Scale Invariance and Log-Periodic Functional Equations

Theory of the **discrete scale invariance** functional equation on `(0, ∞)`,
$$g(\lambda x) = \mu\, g(x) \qquad (x > 0),$$
for fixed scaling ratios $\lambda > 1$ and $\mu > 0$ ($\mu > 1$ in the supercritical regime),
together with discrete-spectrum iteration $g(\lambda^n x) = \mu^n g(x)$ ($n \in \mathbb{Z}$),
complete classification via log-periodic modulations $g(x) = x^\alpha F(\ln x / \ln \lambda)$ with
$\alpha = \ln \mu / \ln \lambda$ and $1$-periodic $F(z + 1) = F(z)$, continuity and critical-point
vanishing as $x \to 0^+$, inhomogeneous renormalization-group decimation series
$f(x) = \sum_{n=0}^\infty \mu^{-n} h_0(\lambda^n x)$, and bilateral log-periodic Fourier and
harmonic identities with log-frequency $\omega = 2\pi / \ln \lambda$.

## Main declarations

- `Real.IsDiscreteScaleInvariant`, `Real.isDiscreteScaleInvariant_def`,
  `Real.isDiscreteScaleInvariant_iff`, `Real.isDiscreteScaleInvariant_congr`:
  predicate and characterization for discrete scale invariance $g(\lambda x) = \mu g(x)$ on
  `(0, ∞)`.
- `Real.IsDiscreteScaleInvariant.zero`, `Real.IsDiscreteScaleInvariant.add`,
  `Real.IsDiscreteScaleInvariant.neg`, `Real.IsDiscreteScaleInvariant.sub`,
  `Real.IsDiscreteScaleInvariant.smul`, `Real.IsDiscreteScaleInvariant.mul`,
  `Real.IsDiscreteScaleInvariant.apply_pow_mul`,
  `Real.IsDiscreteScaleInvariant.apply_zpow_mul`:
  algebraic closure and discrete-spectrum scaling $g(\lambda^n x) = \mu^n g(x)$ for
  $n \in \mathbb{N}$ and $n \in \mathbb{Z}$.
- `Real.dsiExponent`, `Real.dsiPeriodicProfile`, `Real.dsiPeriodicProfile_add_one`,
  `Real.periodic_dsiPeriodicProfile`, `Real.eq_rpow_mul_dsiPeriodicProfile`,
  `Real.isDiscreteScaleInvariant_rpow_mul_periodic`,
  `Real.isDiscreteScaleInvariant_iff_exists_periodic`:
  critical exponent $\alpha = \ln \mu / \ln \lambda$, $1$-periodic log-profile $F(z)$, and
  complete classification of discretely scale-invariant functions on `(0, ∞)`.
- `Real.continuousOn_dsiPeriodicProfile_iff`,
  `Real.bounded_of_continuous_periodic`,
  `Real.tendsto_nhdsWithin_zero_of_isDiscreteScaleInvariant_of_continuousOn`:
  continuity transfer between $g$ and $F$, uniform boundedness of continuous $1$-periodic
  profiles, and critical-point limit $g(x) \to 0$ as $x \to 0^+$ for $\lambda, \mu > 1$.
- `Real.rgDecimation_telescoping`, `Real.rgDecimation_eq_tsum`,
  `Real.rgDecimation_asymptotic_error`:
  finite telescoping identity, infinite series solution, and asymptotic remainder bound for the
  inhomogeneous renormalization-group decimation equation $f(x) = h_0(x) + \mu^{-1} f(\lambda x)$.
- `Real.logFreq`, `Complex.cpow_I_mul_logFreq`, `Real.bilateralLogFourierCoeff`,
  `Complex.re_tsum_cpow_eq_bilateral`, `Real.cos_sub_sin_eq_sign_sqrt_cos_add_arctan`,
  `Real.isDiscreteScaleInvariant_rpow`, `Real.isDiscreteScaleInvariant_rpow_mul_cos`,
  `Real.not_isDiscreteScaleInvariant_const_one`:
  log-frequency $\omega = 2\pi / \ln \lambda$, Euler log-periodic expansion, bilateral real-part
  Fourier identity, phase-amplitude harmonic identity, and positive/negative witnesses.
-/

@[expose] public section

open scoped Topology Real

namespace Real

section DiscreteScaleInvariance

/-- A real function `g : ℝ → ℝ` satisfies **discrete scale invariance** with scaling factor `lam`
and multiplier `mu` if `g (lam * x) = mu * g x` for all `x > 0`. -/
def IsDiscreteScaleInvariant (lam mu : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → g (lam * x) = mu * g x

/-- Definitional equality for `Real.IsDiscreteScaleInvariant`. -/
theorem isDiscreteScaleInvariant_def (lam mu : ℝ) (g : ℝ → ℝ) :
    IsDiscreteScaleInvariant lam mu g = ∀ x : ℝ, 0 < x → g (lam * x) = mu * g x :=
  rfl

/-- Characterization of `Real.IsDiscreteScaleInvariant` by the scaling identity on `(0, ∞)`. -/
@[simp, grind =]
theorem isDiscreteScaleInvariant_iff (lam mu : ℝ) (g : ℝ → ℝ) :
    IsDiscreteScaleInvariant lam mu g ↔ ∀ x : ℝ, 0 < x → g (lam * x) = mu * g x :=
  Iff.rfl

/-- Congruence for `Real.IsDiscreteScaleInvariant` under pointwise equality on `(0, ∞)`. -/
theorem isDiscreteScaleInvariant_congr {lam mu : ℝ} {g₁ g₂ : ℝ → ℝ}
    (h : ∀ x : ℝ, 0 < x → g₁ x = g₂ x) (hlam : 0 < lam) :
    IsDiscreteScaleInvariant lam mu g₁ ↔ IsDiscreteScaleInvariant lam mu g₂ := by
  refine ⟨fun h₁ x hx ↦ ?_, fun h₂ x hx ↦ ?_⟩
  · rw [← h (lam * x) (mul_pos hlam hx), ← h x hx]
    exact h₁ x hx
  · rw [h (lam * x) (mul_pos hlam hx), h x hx]
    exact h₂ x hx

/-- The zero function satisfies `Real.IsDiscreteScaleInvariant` for all `lam, mu`. -/
theorem IsDiscreteScaleInvariant.zero (lam mu : ℝ) :
    IsDiscreteScaleInvariant lam mu (fun _ ↦ 0) :=
  fun _ _ ↦ (mul_zero mu).symm

/-- Pointwise sum of two solutions with the same `(lam, mu)` is discretely scale invariant. -/
theorem IsDiscreteScaleInvariant.add {lam mu : ℝ} {g₁ g₂ : ℝ → ℝ}
    (h₁ : IsDiscreteScaleInvariant lam mu g₁) (h₂ : IsDiscreteScaleInvariant lam mu g₂) :
    IsDiscreteScaleInvariant lam mu (fun x ↦ g₁ x + g₂ x) := by
  intro x hx
  dsimp only
  rw [h₁ x hx, h₂ x hx, mul_add]

/-- Pointwise negation preserves `Real.IsDiscreteScaleInvariant`. -/
theorem IsDiscreteScaleInvariant.neg {lam mu : ℝ} {g : ℝ → ℝ}
    (hg : IsDiscreteScaleInvariant lam mu g) :
    IsDiscreteScaleInvariant lam mu (fun x ↦ -g x) := by
  intro x hx
  dsimp only
  rw [hg x hx, mul_neg]

/-- Pointwise difference of two solutions with the same `(lam, mu)` is discretely scale invariant.
-/
theorem IsDiscreteScaleInvariant.sub {lam mu : ℝ} {g₁ g₂ : ℝ → ℝ}
    (h₁ : IsDiscreteScaleInvariant lam mu g₁) (h₂ : IsDiscreteScaleInvariant lam mu g₂) :
    IsDiscreteScaleInvariant lam mu (fun x ↦ g₁ x - g₂ x) := by
  intro x hx
  dsimp only
  rw [h₁ x hx, h₂ x hx, mul_sub]

/-- Scalar multiplication preserves `Real.IsDiscreteScaleInvariant`. -/
theorem IsDiscreteScaleInvariant.smul {lam mu : ℝ} {g : ℝ → ℝ} (c : ℝ)
    (hg : IsDiscreteScaleInvariant lam mu g) :
    IsDiscreteScaleInvariant lam mu (fun x ↦ c * g x) := by
  intro x hx
  dsimp only
  rw [hg x hx]
  ring

/-- Pointwise product of two discretely scale-invariant functions multiplies their multipliers. -/
theorem IsDiscreteScaleInvariant.mul {lam mu₁ mu₂ : ℝ} {g₁ g₂ : ℝ → ℝ}
    (h₁ : IsDiscreteScaleInvariant lam mu₁ g₁) (h₂ : IsDiscreteScaleInvariant lam mu₂ g₂) :
    IsDiscreteScaleInvariant lam (mu₁ * mu₂) (fun x ↦ g₁ x * g₂ x) := by
  intro x hx
  dsimp only
  rw [h₁ x hx, h₂ x hx]
  ring

/-- Natural-number discrete spectrum iteration: `g (lam ^ n * x) = mu ^ n * g x` for `n : ℕ`. -/
theorem IsDiscreteScaleInvariant.apply_pow_mul {lam mu : ℝ} {g : ℝ → ℝ}
    (hg : IsDiscreteScaleInvariant lam mu g) (hlam : 0 < lam) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    g (lam ^ n * x) = mu ^ n * g x := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hkx : 0 < lam ^ k * x := mul_pos (pow_pos hlam k) hx
    calc
      g (lam ^ (k + 1) * x) = g (lam * (lam ^ k * x)) := by ring_nf
      _ = mu * g (lam ^ k * x) := hg (lam ^ k * x) hkx
      _ = mu * (mu ^ k * g x) := by rw [ih]
      _ = mu ^ (k + 1) * g x := by ring

/-- Integer discrete spectrum iteration: `g (lam ^ n * x) = mu ^ n * g x` for all `n : ℤ`. -/
theorem IsDiscreteScaleInvariant.apply_zpow_mul {lam mu : ℝ} {g : ℝ → ℝ}
    (hg : IsDiscreteScaleInvariant lam mu g) (hlam : 0 < lam) (hmu : mu ≠ 0) (n : ℤ)
    {x : ℝ} (hx : 0 < x) :
    g (lam ^ n * x) = mu ^ n * g x := by
  cases n with
  | ofNat k =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hg.apply_pow_mul hlam k hx
  | negSucc k =>
    let m : ℕ := k + 1
    have hmx : 0 < lam ^ (-(m : ℤ)) * x := mul_pos (zpow_pos hlam _) hx
    have hpos := hg.apply_pow_mul hlam m hmx
    have hcancel : lam ^ m * (lam ^ (-(m : ℤ)) * x) = x := by
      rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hlam.ne', add_neg_cancel, zpow_zero, one_mul]
    rw [hcancel] at hpos
    have hpow_ne : mu ^ m ≠ 0 := pow_ne_zero m hmu
    have hinv : g (lam ^ (-(m : ℤ)) * x) = (mu ^ m)⁻¹ * g x := by
      rw [hpos]
      field_simp
    have hcast : (Int.negSucc k : ℤ) = -(m : ℤ) := by
      dsimp [m]
      omega
    rw [hcast, zpow_neg, zpow_natCast]
    exact hinv

/-- The discrete-scale-invariance critical exponent `α = log mu / log lam`. -/
noncomputable def dsiExponent (lam mu : ℝ) : ℝ :=
  Real.log mu / Real.log lam

/-- Definitional equality for `Real.dsiExponent`. -/
theorem dsiExponent_def (lam mu : ℝ) :
    dsiExponent lam mu = Real.log mu / Real.log lam :=
  rfl

/-- Strict positivity of `dsiExponent lam mu` when `1 < lam` and `1 < mu`. -/
theorem dsiExponent_pos {lam mu : ℝ} (hlam : 1 < lam) (hmu : 1 < mu) :
    0 < dsiExponent lam mu :=
  div_pos (Real.log_pos hmu) (Real.log_pos hlam)

/-- The `1`-periodic log-profile `F z = mu ^ (-z) * g (lam ^ z)` associated to `g`. -/
noncomputable def dsiPeriodicProfile (g : ℝ → ℝ) (lam mu : ℝ) (z : ℝ) : ℝ :=
  mu ^ (-z) * g (lam ^ z)

/-- Definitional equality for `Real.dsiPeriodicProfile`. -/
theorem dsiPeriodicProfile_def (g : ℝ → ℝ) (lam mu : ℝ) (z : ℝ) :
    dsiPeriodicProfile g lam mu z = mu ^ (-z) * g (lam ^ z) :=
  rfl

/-- Translation invariance by `1` of `dsiPeriodicProfile g lam mu` for any solution `g`. -/
theorem dsiPeriodicProfile_add_one {lam mu : ℝ} {g : ℝ → ℝ}
    (hg : IsDiscreteScaleInvariant lam mu g) (hlam : 0 < lam) (hmu : 0 < mu) (z : ℝ) :
    dsiPeriodicProfile g lam mu (z + 1) = dsiPeriodicProfile g lam mu z := by
  dsimp [dsiPeriodicProfile]
  have hlamz : 0 < lam ^ z := Real.rpow_pos_of_pos hlam z
  have hpow_lam : lam ^ (z + 1) = lam * lam ^ z := by
    rw [Real.rpow_add hlam, Real.rpow_one, mul_comm]
  have hpow_mu : mu ^ (-(z + 1)) = mu⁻¹ * mu ^ (-z) := by
    have hneg : -(z + 1) = -z + (-1 : ℝ) := by ring
    rw [hneg, Real.rpow_add hmu, Real.rpow_neg_one, mul_comm]
  rw [hpow_lam, hpow_mu, hg (lam ^ z) hlamz]
  have hmu_ne : mu ≠ 0 := hmu.ne'
  field_simp

/-- Periodicity with period `1` of `dsiPeriodicProfile g lam mu`. -/
theorem periodic_dsiPeriodicProfile {lam mu : ℝ} {g : ℝ → ℝ}
    (hg : IsDiscreteScaleInvariant lam mu g) (hlam : 0 < lam) (hmu : 0 < mu) :
    Function.Periodic (dsiPeriodicProfile g lam mu) 1 :=
  dsiPeriodicProfile_add_one hg hlam hmu

/-- Representation `g x = x ^ (dsiExponent lam mu) * dsiPeriodicProfile g lam mu (log x / log lam)`
for all `x > 0`. -/
theorem eq_rpow_mul_dsiPeriodicProfile {lam mu : ℝ} (g : ℝ → ℝ)
    (hlam_pos : 0 < lam) (hlam_ne : lam ≠ 1) (hmu_pos : 0 < mu) {x : ℝ} (hx : 0 < x) :
    g x = x ^ dsiExponent lam mu * dsiPeriodicProfile g lam mu (Real.log x / Real.log lam) := by
  dsimp [dsiExponent, dsiPeriodicProfile]
  have hlog_lam : Real.log lam ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hlam_pos hlam_ne
  have hlam_pow : lam ^ (Real.log x / Real.log lam) = x := by
    rw [Real.rpow_def_of_pos hlam_pos, mul_div_cancel₀ _ hlog_lam, Real.exp_log hx]
  have hmu_pow : x ^ (Real.log mu / Real.log lam) * mu ^ (-(Real.log x / Real.log lam)) = 1 := by
    rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hmu_pos, ← Real.exp_add]
    have hexp_zero :
        Real.log x * (Real.log mu / Real.log lam) + Real.log mu * -(Real.log x / Real.log lam) =
          0 := by
      ring
    rw [hexp_zero, Real.exp_zero]
  rw [hlam_pow, ← mul_assoc, hmu_pow, one_mul]

/-- Conversely, for any `1`-periodic function `F : ℝ → ℝ`, `x ↦ x ^ α * F (log x / log lam)`
satisfies discrete scale invariance with parameters `(lam, mu)`. -/
theorem isDiscreteScaleInvariant_rpow_mul_periodic {lam mu : ℝ} (hlam_pos : 0 < lam)
    (hlam_ne : lam ≠ 1) (hmu_pos : 0 < mu) {F : ℝ → ℝ} (hF : Function.Periodic F 1) :
    IsDiscreteScaleInvariant lam mu
      (fun x ↦ x ^ dsiExponent lam mu * F (Real.log x / Real.log lam)) := by
  intro x hx
  dsimp only
  have hlog_lam : Real.log lam ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hlam_pos hlam_ne
  have harg : Real.log (lam * x) / Real.log lam = Real.log x / Real.log lam + 1 := by
    rw [Real.log_mul hlam_pos.ne' hx.ne']
    field_simp
    ring
  have hrpow : (lam * x) ^ dsiExponent lam mu = mu * x ^ dsiExponent lam mu := by
    rw [Real.mul_rpow hlam_pos.le hx.le]
    have hlam_mu : lam ^ dsiExponent lam mu = mu := by
      dsimp [dsiExponent]
      rw [Real.rpow_def_of_pos hlam_pos, mul_div_cancel₀ _ hlog_lam, Real.exp_log hmu_pos]
    rw [hlam_mu]
  rw [harg, hF, hrpow, mul_assoc]

/-- Complete classification of discretely scale-invariant functions on `(0, ∞)` in terms of
`1`-periodic log-profiles. -/
theorem isDiscreteScaleInvariant_iff_exists_periodic {lam mu : ℝ} (hlam_pos : 0 < lam)
    (hlam_ne : lam ≠ 1) (hmu_pos : 0 < mu) (g : ℝ → ℝ) :
    IsDiscreteScaleInvariant lam mu g ↔
      ∃ F : ℝ → ℝ, Function.Periodic F 1 ∧
        ∀ x : ℝ, 0 < x → g x = x ^ dsiExponent lam mu * F (Real.log x / Real.log lam) := by
  refine ⟨fun hg ↦ ⟨dsiPeriodicProfile g lam mu,
    periodic_dsiPeriodicProfile hg hlam_pos hmu_pos,
    fun x hx ↦ eq_rpow_mul_dsiPeriodicProfile g hlam_pos hlam_ne hmu_pos hx⟩, ?_⟩
  rintro ⟨F, hF_per, hF_eq⟩
  exact (isDiscreteScaleInvariant_congr hF_eq hlam_pos).mpr
    (isDiscreteScaleInvariant_rpow_mul_periodic hlam_pos hlam_ne hmu_pos hF_per)

/-- Continuity of `g` on `(0, ∞)` is equivalent to continuity of its periodic profile
`dsiPeriodicProfile g lam mu` on `ℝ` when `lam > 0, lam ≠ 1, mu > 0`. -/
theorem continuousOn_dsiPeriodicProfile_iff {lam mu : ℝ} (hlam_pos : 0 < lam)
    (hlam_ne : lam ≠ 1) (hmu_pos : 0 < mu) (g : ℝ → ℝ) :
    Continuous (dsiPeriodicProfile g lam mu) ↔ ContinuousOn g (Set.Ioi 0) := by
  refine ⟨fun hF ↦ ?_, fun hg ↦ ?_⟩
  · have hfun : ContinuousOn
        (fun x ↦ x ^ dsiExponent lam mu * dsiPeriodicProfile g lam mu (Real.log x / Real.log lam))
        (Set.Ioi 0) := by
      refine ContinuousOn.mul ?_ ?_
      · exact continuousOn_id.rpow_const (fun x hx ↦ Or.inl (ne_of_gt hx))
      · exact hF.comp_continuousOn
          ((Real.continuousOn_log.mono (fun x hx ↦ ne_of_gt hx)).div_const (Real.log lam))
    exact hfun.congr (fun x hx ↦ eq_rpow_mul_dsiPeriodicProfile g hlam_pos hlam_ne hmu_pos hx)
  · refine Continuous.mul ?_ ?_
    · exact continuous_const.rpow continuous_neg (fun _ ↦ Or.inl hmu_pos.ne')
    · exact hg.comp_continuous
        (continuous_const.rpow continuous_id (fun _ ↦ Or.inl hlam_pos.ne'))
        (fun z ↦ Real.rpow_pos_of_pos hlam_pos z)

/-- Every continuous `1`-periodic function on `ℝ` is globally bounded. -/
theorem bounded_of_continuous_periodic {F : ℝ → ℝ} (hF_cont : Continuous F)
    (hF_per : Function.Periodic F 1) :
    ∃ M : ℝ, ∀ z : ℝ, |F z| ≤ M := by
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨z₀, _, hz₀⟩ := isCompact_Icc.exists_isMaxOn hne hF_cont.abs.continuousOn
  refine ⟨|F z₀|, fun z ↦ ?_⟩
  have hfract_mem : Int.fract z ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg z, (Int.fract_lt_one z).le⟩
  have hper_fract : F (Int.fract z) = F z := by
    have h1 := hF_per.sub_zsmul_eq (x := z) ⌊z⌋
    simpa only [Int.fract, zsmul_one] using h1
  rw [← hper_fract]
  exact hz₀ hfract_mem

/-- If `1 < lam`, `1 < mu`, and `g` is continuous on `(0, ∞)` and discretely scale invariant, then
`g x → 0` as `x → 0⁺`. -/
theorem tendsto_nhdsWithin_zero_of_isDiscreteScaleInvariant_of_continuousOn {lam mu : ℝ}
    (hlam : 1 < lam) (hmu : 1 < mu) {g : ℝ → ℝ}
    (hg_dsi : IsDiscreteScaleInvariant lam mu g) (hg_cont : ContinuousOn g (Set.Ioi 0)) :
    Filter.Tendsto g (𝓝[>] 0) (𝓝 0) := by
  have hlam_pos : 0 < lam := by linarith
  have hmu_pos : 0 < mu := by linarith
  have hF_cont : Continuous (dsiPeriodicProfile g lam mu) :=
    (continuousOn_dsiPeriodicProfile_iff hlam_pos hlam.ne' hmu_pos g).mpr hg_cont
  have hF_per : Function.Periodic (dsiPeriodicProfile g lam mu) 1 :=
    periodic_dsiPeriodicProfile hg_dsi hlam_pos hmu_pos
  obtain ⟨M, hM⟩ := bounded_of_continuous_periodic hF_cont hF_per
  have hα_pos : 0 < dsiExponent lam mu := dsiExponent_pos hlam hmu
  have hrpow_tendsto : Filter.Tendsto (fun x : ℝ ↦ x ^ dsiExponent lam mu) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousWithinAt (fun x : ℝ ↦ x ^ dsiExponent lam mu) (Set.Ioi 0) 0 :=
      (continuous_id.rpow_const (fun _ ↦ Or.inr hα_pos.le)).continuousWithinAt
    simpa only [ContinuousWithinAt, Real.zero_rpow hα_pos.ne'] using hcont
  have hbound_tendsto :
      Filter.Tendsto (fun x : ℝ ↦ M * x ^ dsiExponent lam mu) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using hrpow_tendsto.const_mul M
  have hneg_tendsto :
      Filter.Tendsto (fun x : ℝ ↦ -(M * x ^ dsiExponent lam mu)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [neg_zero] using hbound_tendsto.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg_tendsto hbound_tendsto ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    rw [eq_rpow_mul_dsiPeriodicProfile g hlam_pos hlam.ne' hmu_pos hx]
    have hx_pow : 0 ≤ x ^ dsiExponent lam mu := (Real.rpow_pos_of_pos hx _).le
    have hF_le := abs_le.mp (hM (Real.log x / Real.log lam))
    nlinarith
  · filter_upwards [self_mem_nhdsWithin] with x hx
    rw [eq_rpow_mul_dsiPeriodicProfile g hlam_pos hlam.ne' hmu_pos hx]
    have hx_pow : 0 ≤ x ^ dsiExponent lam mu := (Real.rpow_pos_of_pos hx _).le
    have hF_le := abs_le.mp (hM (Real.log x / Real.log lam))
    nlinarith

end DiscreteScaleInvariance

section RenormalizationGroupDecimation

/-- Finite telescoping identity for the renormalization-group decimation equation
`f x = h₀ x + μ⁻¹ * f (lam * x)`: for every `N : ℕ` and `x > 0`,
`f x = (∑ n ∈ Finset.range N, μ⁻¹ ^ n * h₀ (lam ^ n * x)) + μ⁻¹ ^ N * f (lam ^ N * x)`. -/
theorem rgDecimation_telescoping {lam mu : ℝ} {f h₀ : ℝ → ℝ}
    (hrec : ∀ x : ℝ, 0 < x → f x = h₀ x + mu⁻¹ * f (lam * x))
    (hlam : 0 < lam) (N : ℕ) {x : ℝ} (hx : 0 < x) :
    f x = (∑ n ∈ Finset.range N, mu⁻¹ ^ n * h₀ (lam ^ n * x)) +
      mu⁻¹ ^ N * f (lam ^ N * x) := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hkx : 0 < lam ^ k * x := mul_pos (pow_pos hlam k) hx
    have hstep := hrec (lam ^ k * x) hkx
    have hpow_lam : lam * (lam ^ k * x) = lam ^ (k + 1) * x := by ring
    rw [hpow_lam] at hstep
    rw [Finset.sum_range_succ, ih, hstep]
    ring

/-- Infinite series solution for the renormalization-group decimation equation: if
`n ↦ mu⁻¹ ^ n * h₀ (lam ^ n * x)` is summable and `mu⁻¹ ^ N * f (lam ^ N * x) → 0` as `N → ∞`,
then `f x = ∑' n : ℕ, mu⁻¹ ^ n * h₀ (lam ^ n * x)`. -/
theorem rgDecimation_eq_tsum {lam mu : ℝ} {f h₀ : ℝ → ℝ}
    (hrec : ∀ x : ℝ, 0 < x → f x = h₀ x + mu⁻¹ * f (lam * x))
    (hlam : 0 < lam) {x : ℝ} (hx : 0 < x)
    (hsumm : Summable (fun n : ℕ ↦ mu⁻¹ ^ n * h₀ (lam ^ n * x)))
    (htail : Filter.Tendsto (fun N : ℕ ↦ mu⁻¹ ^ N * f (lam ^ N * x)) Filter.atTop (𝓝 0)) :
    f x = ∑' n : ℕ, mu⁻¹ ^ n * h₀ (lam ^ n * x) := by
  have hsum_tendsto :
      Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, mu⁻¹ ^ n * h₀ (lam ^ n * x))
        Filter.atTop (𝓝 (f x)) := by
    have h_eq : (fun N : ℕ ↦ ∑ n ∈ Finset.range N, mu⁻¹ ^ n * h₀ (lam ^ n * x)) =
        fun N : ℕ ↦ f x - mu⁻¹ ^ N * f (lam ^ N * x) := by
      ext N
      have ht := rgDecimation_telescoping hrec hlam N hx
      linarith
    rw [h_eq]
    simpa only [sub_zero] using tendsto_const_nhds.sub htail
  exact tendsto_nhds_unique hsum_tendsto hsumm.hasSum.tendsto_sum_nat

/-- Finite-step asymptotic error bound for an approximate renormalization-group decimation
relation `|f u - (h₀ u + mu⁻¹ * f (lam * u))| ≤ C * u ^ β` on `(0, ∞)`. -/
theorem rgDecimation_asymptotic_error {lam mu C β : ℝ} {f h₀ : ℝ → ℝ}
    (happrox : ∀ u : ℝ, 0 < u → |f u - (h₀ u + mu⁻¹ * f (lam * u))| ≤ C * u ^ β)
    (hlam : 0 < lam) (hmu : 0 < mu) (N : ℕ) {x : ℝ} (hx : 0 < x) :
    |f x - ((∑ n ∈ Finset.range N, mu⁻¹ ^ n * h₀ (lam ^ n * x)) +
        mu⁻¹ ^ N * f (lam ^ N * x))| ≤
      C * x ^ β * ∑ n ∈ Finset.range N, (lam ^ β / mu) ^ n := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hkx : 0 < lam ^ k * x := mul_pos (pow_pos hlam k) hx
    have hstep := happrox (lam ^ k * x) hkx
    have hpow_lam : lam * (lam ^ k * x) = lam ^ (k + 1) * x := by ring
    rw [hpow_lam] at hstep
    have hmu_pow_pos : 0 < mu⁻¹ ^ k := pow_pos (inv_pos.mpr hmu) k
    have hdecomp :
        f x - ((∑ n ∈ Finset.range (k + 1), mu⁻¹ ^ n * h₀ (lam ^ n * x)) +
            mu⁻¹ ^ (k + 1) * f (lam ^ (k + 1) * x)) =
          (f x - ((∑ n ∈ Finset.range k, mu⁻¹ ^ n * h₀ (lam ^ n * x)) +
            mu⁻¹ ^ k * f (lam ^ k * x))) +
          mu⁻¹ ^ k * (f (lam ^ k * x) -
            (h₀ (lam ^ k * x) + mu⁻¹ * f (lam ^ (k + 1) * x))) := by
      rw [Finset.sum_range_succ]
      ring
    rw [hdecomp]
    have hterm :
        |mu⁻¹ ^ k * (f (lam ^ k * x) -
            (h₀ (lam ^ k * x) + mu⁻¹ * f (lam ^ (k + 1) * x)))| ≤
          C * x ^ β * (lam ^ β / mu) ^ k := by
      rw [abs_mul, abs_of_pos hmu_pow_pos]
      have hmul := mul_le_mul_of_nonneg_left hstep hmu_pow_pos.le
      have hrpow_eq : (lam ^ k * x) ^ β = (lam ^ β) ^ k * x ^ β := by
        rw [Real.mul_rpow (pow_pos hlam k).le hx.le, ← Real.rpow_natCast lam k,
          ← Real.rpow_mul hlam.le, mul_comm (k : ℝ) β, Real.rpow_mul hlam.le,
          Real.rpow_natCast]
      have halg : mu⁻¹ ^ k * (C * ((lam ^ β) ^ k * x ^ β)) = C * x ^ β * (lam ^ β / mu) ^ k := by
        rw [div_pow, inv_pow]
        ring
      rwa [hrpow_eq, halg] at hmul
    calc
      |(f x - ((∑ n ∈ Finset.range k, mu⁻¹ ^ n * h₀ (lam ^ n * x)) +
            mu⁻¹ ^ k * f (lam ^ k * x))) +
          mu⁻¹ ^ k * (f (lam ^ k * x) -
            (h₀ (lam ^ k * x) + mu⁻¹ * f (lam ^ (k + 1) * x)))|
        ≤ |f x - ((∑ n ∈ Finset.range k, mu⁻¹ ^ n * h₀ (lam ^ n * x)) +
            mu⁻¹ ^ k * f (lam ^ k * x))| +
          |mu⁻¹ ^ k * (f (lam ^ k * x) -
            (h₀ (lam ^ k * x) + mu⁻¹ * f (lam ^ (k + 1) * x)))| := abs_add_le _ _
      _ ≤ C * x ^ β * ∑ n ∈ Finset.range k, (lam ^ β / mu) ^ n +
          C * x ^ β * (lam ^ β / mu) ^ k := add_le_add ih hterm
      _ = C * x ^ β * ∑ n ∈ Finset.range (k + 1), (lam ^ β / mu) ^ n := by
          rw [Finset.sum_range_succ, mul_add]

end RenormalizationGroupDecimation

section LogPeriodicFourier

/-- The log-frequency `ω = 2 * π / log lam` associated to a discrete scaling factor `lam`. -/
noncomputable def logFreq (lam : ℝ) : ℝ :=
  2 * Real.pi / Real.log lam

/-- Definitional equality for `Real.logFreq`. -/
theorem logFreq_def (lam : ℝ) :
    logFreq lam = 2 * Real.pi / Real.log lam :=
  rfl

/-- Strict positivity of `logFreq lam` when `1 < lam`. -/
theorem logFreq_pos {lam : ℝ} (hlam : 1 < lam) :
    0 < logFreq lam :=
  div_pos Real.two_pi_pos (Real.log_pos hlam)

/-- Bilateral Fourier coefficient sequence `B : ℤ → ℂ` representing the real part of a one-sided
log-periodic series `∑_{n ≥ 0} A_n x^{i n ω}`: `B 0 = (A 0).re`, `B (n + 1) = A (n + 1) / 2`,
and `B (-(n + 1)) = star (A (n + 1)) / 2`. -/
noncomputable def bilateralLogFourierCoeff (A : ℕ → ℂ) : ℤ → ℂ
  | 0 => ((A 0).re : ℂ)
  | Int.ofNat (n + 1) => A (n + 1) / 2
  | Int.negSucc n => star (A (n + 1)) / 2

@[simp]
theorem bilateralLogFourierCoeff_zero (A : ℕ → ℂ) :
    bilateralLogFourierCoeff A 0 = ((A 0).re : ℂ) :=
  rfl

@[simp]
theorem bilateralLogFourierCoeff_nat_succ (A : ℕ → ℂ) (n : ℕ) :
    bilateralLogFourierCoeff A ((n : ℤ) + 1) = A (n + 1) / 2 :=
  rfl

@[simp]
theorem bilateralLogFourierCoeff_neg_nat_succ (A : ℕ → ℂ) (n : ℕ) :
    bilateralLogFourierCoeff A (-((n : ℤ) + 1)) = star (A (n + 1)) / 2 :=
  rfl

/-- Harmonic amplitude-phase identity: for `b ≠ 0`,
`b * cos θ - c * sin θ = (b / |b|) * √(b ^ 2 + c ^ 2) * cos (θ + Real.arctan (c / b))`. -/
theorem cos_sub_sin_eq_sign_sqrt_cos_add_arctan {b c : ℝ} (hb : b ≠ 0) (θ : ℝ) :
    b * Real.cos θ - c * Real.sin θ =
      (b / |b|) * Real.sqrt (b ^ 2 + c ^ 2) * Real.cos (θ + Real.arctan (c / b)) := by
  have hsq_pos : 0 < 1 + (c / b) ^ 2 := by positivity
  have hsqrt_ne : Real.sqrt (1 + (c / b) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsq_pos).ne'
  have hcos_arc : Real.cos (Real.arctan (c / b)) = 1 / Real.sqrt (1 + (c / b) ^ 2) :=
    Real.cos_arctan (c / b)
  have hsin_arc : Real.sin (Real.arctan (c / b)) = (c / b) / Real.sqrt (1 + (c / b) ^ 2) :=
    Real.sin_arctan (c / b)
  rw [Real.cos_add, hcos_arc, hsin_arc]
  have hsqrt_prod :
      (b / |b|) * Real.sqrt (b ^ 2 + c ^ 2) * (1 / Real.sqrt (1 + (c / b) ^ 2)) = b := by
    have hdecomp : b ^ 2 + c ^ 2 = b ^ 2 * (1 + (c / b) ^ 2) := by
      field_simp
    rw [hdecomp, Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq_eq_abs]
    have hsign_abs : (b / |b|) * |b| = b := div_mul_cancel₀ b (abs_ne_zero.mpr hb)
    calc
      (b / |b|) * (|b| * Real.sqrt (1 + (c / b) ^ 2)) * (1 / Real.sqrt (1 + (c / b) ^ 2))
        = ((b / |b|) * |b|) *
            (Real.sqrt (1 + (c / b) ^ 2) / Real.sqrt (1 + (c / b) ^ 2)) := by ring
      _ = b * 1 := by rw [hsign_abs, div_self hsqrt_ne]
      _ = b := mul_one b
  have hsqrt_prod_sin :
      (b / |b|) * Real.sqrt (b ^ 2 + c ^ 2) * ((c / b) / Real.sqrt (1 + (c / b) ^ 2)) = c := by
    have h1 :
        (b / |b|) * Real.sqrt (b ^ 2 + c ^ 2) * ((c / b) / Real.sqrt (1 + (c / b) ^ 2)) =
          ((b / |b|) * Real.sqrt (b ^ 2 + c ^ 2) * (1 / Real.sqrt (1 + (c / b) ^ 2))) *
            (c / b) := by
      ring
    rw [h1, hsqrt_prod, mul_div_cancel₀ c hb]
  calc
    b * Real.cos θ - c * Real.sin θ
      = ((b / |b|) * Real.sqrt (b ^ 2 + c ^ 2) * (1 / Real.sqrt (1 + (c / b) ^ 2))) *
          Real.cos θ -
        ((b / |b|) * Real.sqrt (b ^ 2 + c ^ 2) * ((c / b) / Real.sqrt (1 + (c / b) ^ 2))) *
          Real.sin θ := by rw [hsqrt_prod, hsqrt_prod_sin]
    _ = (b / |b|) * Real.sqrt (b ^ 2 + c ^ 2) *
          (Real.cos θ * (1 / Real.sqrt (1 + (c / b) ^ 2)) -
           Real.sin θ * ((c / b) / Real.sqrt (1 + (c / b) ^ 2))) := by ring

end LogPeriodicFourier

end Real

namespace Complex

/-- Euler's log-periodic complex power identity: for `x > 0` and `ω : ℝ`,
`(x : ℂ) ^ (I * ω) = cos (ω * log x) + I * sin (ω * log x)`. -/
theorem cpow_I_mul_logFreq {x : ℝ} (hx : 0 < x) (ω : ℝ) :
    (x : ℂ) ^ (Complex.I * (ω : ℂ)) =
      Complex.cos (ω * Real.log x) + Complex.I * Complex.sin (ω * Real.log x) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), ← Complex.ofReal_log hx.le]
  have harg :
      (Real.log x : ℂ) * (Complex.I * (ω : ℂ)) = ((ω * Real.log x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I]
  push_cast
  ring

/-- Conjugation of `A * (x : ℂ) ^ (I * n * ω)` for `x > 0` and `ω : ℝ`. -/
private theorem star_mul_cpow_I_mul {x : ℝ} (hx : 0 < x) (A : ℂ) (n : ℕ) (ω : ℝ) :
    star (A * (x : ℂ) ^ (Complex.I * (n : ℂ) * (ω : ℂ))) =
      star A * (x : ℂ) ^ (Complex.I * ((-(n : ℤ) : ℤ) : ℂ) * (ω : ℂ)) := by
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [star_mul, mul_comm _ (star A)]
  congr 1
  simp only [Complex.cpow_def_of_ne_zero hx_ne, ← Complex.ofReal_log hx.le]
  have h1 :
      star (Complex.exp ((Real.log x : ℂ) * (Complex.I * (n : ℂ) * (ω : ℂ)))) =
        Complex.exp (star ((Real.log x : ℂ) * (Complex.I * (n : ℂ) * (ω : ℂ)))) := by
    rw [Complex.star_def, ← Complex.exp_conj]
  rw [h1]
  congr 1
  simp only [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast]
  push_cast
  ring

/-- Bilateral real-part Fourier series identity for log-periodic sums: for `x > 0`, `ω : ℝ`,
and any summable one-sided log-periodic series `∑' n : ℕ, A n * (x : ℂ) ^ (I * n * ω)`, its real
part equals the symmetric bilateral series
`∑' n : ℤ, bilateralLogFourierCoeff A n * (x : ℂ) ^ (I * n * ω)`. -/
theorem re_tsum_cpow_eq_bilateral {x : ℝ} (hx : 0 < x) (ω : ℝ) (A : ℕ → ℂ)
    (hsumm : Summable (fun n : ℕ ↦ A n * (x : ℂ) ^ (Complex.I * (n : ℂ) * (ω : ℂ)))) :
    ((Complex.re (∑' n : ℕ, A n * (x : ℂ) ^ (Complex.I * (n : ℂ) * (ω : ℂ))) : ℝ) : ℂ) =
      ∑' n : ℤ,
        Real.bilateralLogFourierCoeff A n * (x : ℂ) ^ (Complex.I * (n : ℂ) * (ω : ℂ)) := by
  let u : ℕ → ℂ := fun n ↦ A n * (x : ℂ) ^ (Complex.I * (n : ℂ) * (ω : ℂ))
  let v : ℤ → ℂ :=
    fun n ↦ Real.bilateralLogFourierCoeff A n * (x : ℂ) ^ (Complex.I * (n : ℂ) * (ω : ℂ))
  have hv_pos : ∀ n : ℕ, v ((n : ℤ) + 1) = u (n + 1) / 2 := by
    intro n
    dsimp [v, u]
    push_cast
    ring
  have hv_neg : ∀ n : ℕ, v (-((n : ℤ) + 1)) = star (u (n + 1)) / 2 := by
    intro n
    dsimp [v, u]
    have hstar := star_mul_cpow_I_mul hx (A (n + 1)) (n + 1) ω
    have hcpow :
        (x : ℂ) ^ (Complex.I * ((-((n : ℤ) + 1) : ℤ) : ℂ) * (ω : ℂ)) =
          (x : ℂ) ^ (Complex.I * ((-((n + 1 : ℕ) : ℤ) : ℤ) : ℂ) * (ω : ℂ)) := rfl
    rw [hcpow]
    calc
      (starRingEnd ℂ) (A (n + 1)) / 2 *
          (x : ℂ) ^ (Complex.I * ((-((n + 1 : ℕ) : ℤ) : ℤ) : ℂ) * (ω : ℂ))
        = (star (A (n + 1)) *
            (x : ℂ) ^ (Complex.I * ((-((n + 1 : ℕ) : ℤ) : ℤ) : ℂ) * (ω : ℂ))) / 2 := by
            rw [Complex.star_def]
            ring
      _ = star (A (n + 1) * (x : ℂ) ^ (Complex.I * ((n + 1 : ℕ) : ℂ) * (ω : ℂ))) / 2 := by
            rw [← hstar]
      _ = (starRingEnd ℂ) (A (n + 1) * (x : ℂ) ^ (Complex.I * ((n + 1 : ℕ) : ℂ) * (ω : ℂ))) /
            2 := rfl
  have hsub : Summable (fun n : ℕ ↦ u (n + 1)) := (summable_nat_add_iff 1).mpr hsumm
  have hpos : Summable (fun n : ℕ ↦ v ((n : ℤ) + 1)) := by
    simp_rw [hv_pos]
    exact hsub.div_const 2
  have hneg : Summable (fun n : ℕ ↦ v (-((n : ℤ) + 1))) := by
    simp_rw [hv_neg]
    exact hsub.star.div_const 2
  rw [tsum_of_add_one_of_neg_add_one hpos hneg]
  have htsum_pos : (∑' n : ℕ, v ((n : ℤ) + 1)) = (∑' n : ℕ, u (n + 1)) / 2 := by
    simp_rw [hv_pos, tsum_div_const]
  have htsum_neg : (∑' n : ℕ, v (-((n : ℤ) + 1))) = star (∑' n : ℕ, u (n + 1)) / 2 := by
    simp_rw [hv_neg, tsum_div_const]
    congr 1
    exact (hsub.hasSum.map Complex.conjAe Complex.continuous_conj).tsum_eq
  have hv0 : v 0 = ((Complex.re (u 0) : ℝ) : ℂ) := by
    dsimp [v, u]
    simp
  have hu_split : (∑' n : ℕ, u n) = u 0 + ∑' n : ℕ, u (n + 1) :=
    hsumm.tsum_eq_zero_add
  rw [htsum_pos, htsum_neg, hv0, hu_split, Complex.add_re, Complex.ofReal_add]
  have hre_tail :
      ((Complex.re (∑' n : ℕ, u (n + 1)) : ℝ) : ℂ) =
        (∑' n : ℕ, u (n + 1)) / 2 + star (∑' n : ℕ, u (n + 1)) / 2 := by
    rw [Complex.star_def, Complex.re_eq_add_conj]
    ring
  rw [hre_tail]
  ring

end Complex

namespace Real

section Witnesses

/-- Every power function `x ↦ x ^ (dsiExponent lam mu)` satisfies discrete scale invariance
with parameters `(lam, mu)`. -/
theorem isDiscreteScaleInvariant_rpow {lam mu : ℝ} (hlam_pos : 0 < lam) (hlam_ne : lam ≠ 1)
    (hmu_pos : 0 < mu) :
    IsDiscreteScaleInvariant lam mu (fun x : ℝ ↦ x ^ dsiExponent lam mu) := by
  have hper : Function.Periodic (fun _ : ℝ ↦ (1 : ℝ)) 1 := fun _ ↦ rfl
  simpa only [mul_one] using
    isDiscreteScaleInvariant_rpow_mul_periodic hlam_pos hlam_ne hmu_pos hper

/-- Every log-periodic power function `x ↦ x ^ (dsiExponent lam mu) * cos (logFreq lam * log x + φ)`
satisfies discrete scale invariance with parameters `(lam, mu)`. -/
theorem isDiscreteScaleInvariant_rpow_mul_cos {lam mu : ℝ} (hlam_pos : 0 < lam)
    (hlam_ne : lam ≠ 1) (hmu_pos : 0 < mu) (φ : ℝ) :
    IsDiscreteScaleInvariant lam mu
      (fun x : ℝ ↦ x ^ dsiExponent lam mu * Real.cos (logFreq lam * Real.log x + φ)) := by
  have hper : Function.Periodic (fun z : ℝ ↦ Real.cos (2 * Real.pi * z + φ)) 1 := by
    intro z
    dsimp only
    have harg : 2 * Real.pi * (z + 1) + φ = (2 * Real.pi * z + φ) + 2 * Real.pi := by ring
    rw [harg, Real.cos_add_two_pi]
  have hcongr :
      ∀ x : ℝ, 0 < x →
        x ^ dsiExponent lam mu * Real.cos (2 * Real.pi * (Real.log x / Real.log lam) + φ) =
          x ^ dsiExponent lam mu * Real.cos (logFreq lam * Real.log x + φ) := by
    intro x _
    dsimp [logFreq]
    ring_nf
  exact (isDiscreteScaleInvariant_congr hcongr hlam_pos).mp
    (isDiscreteScaleInvariant_rpow_mul_periodic hlam_pos hlam_ne hmu_pos hper)

/-- Negative witness: the constant function `1` fails discrete scale invariance whenever `mu ≠ 1`.
-/
theorem not_isDiscreteScaleInvariant_const_one {lam mu : ℝ} (hmu : mu ≠ 1) :
    ¬ IsDiscreteScaleInvariant lam mu (fun _ : ℝ ↦ (1 : ℝ)) := by
  intro h
  have h1 := h 1 zero_lt_one
  simp only [mul_one] at h1
  exact hmu h1.symm

end Witnesses

end Real
