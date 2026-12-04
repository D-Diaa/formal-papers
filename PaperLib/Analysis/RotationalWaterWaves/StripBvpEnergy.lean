module

public import PaperLib.Analysis.RotationalWaterWaves.CriticalEigenpair
public import PaperLib.Analysis.RotationalWaterWaves.PiconePoincare
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Complex 1D Strip BVP Resolvent & Uniform High-Frequency Estimates

This module constructs the complex-parameterized 1D vertical strip BVP resolvent arising after
taking a shifted horizontal Fourier transform $V(X, p) = e^{-\sigma X}\mathcal{F}^{-1}u(X, p)$ of
the projected rotational water-wave strip system on $[0, 1]$:
$$u' = a^3 (w - n_1), \qquad w' = \frac{\zeta^2}{a} u - i\zeta m_2 + c \frac{\varphi_1}{a},$$
with $u(0) = 0$, $w(1) = u(1)$, $\zeta = \lambda_1 (2\pi k + i\sigma)$, and projection scalar
$c = M_1^{-1}\bigl(-\int_0^1 \varphi_1' n_1 + i\zeta \int_0^1 \varphi_1 m_2\bigr)$.

## Main declarations

- `WaterWave.StripSlice`: the Banach algebra $C([0, 1], \mathbb{C})$ of vertical profiles.
- `WaterWave.stripFreq`, `WaterWave.stripProjCoeff`, `WaterWave.IsStripBvpSol`: frequency symbol,
  Fredholm projection scalar, and 1D BVP specification.
- `WaterWave.stripBvpSol_orth`: automatic orthogonality $\int_0^1 (\varphi_1 / a)\, u = 0$.
- `WaterWave.stripBvpSol_energy_bound`: complex Picone–Poincaré $L^2$ energy bound.
- `WaterWave.stripBvpSol_linf_bound`: uniform $L^\infty$ resolvent estimate across low and high
  frequencies $(1 + \lambda_1 |k|)\|u\|_\infty + \|w\|_\infty \le C_{\mathrm{res}}(\|n_1\|_\infty
  + \|m_2\|_\infty)$ via complex Riemann invariants $z_\pm = \xi u \pm a^2 w$.
- `WaterWave.stripResolventCLM`: the continuous-in-$k$ bounded $\mathbb{C}$-linear resolvent
  operator $(n_1, m_2) \mapsto (u, w)$, with Hermitian and even-frequency symmetries.
- `WaterWave.eq_zero_of_second_deriv_ge`: Phragmén–Lindelöf uniqueness for $E'' \ge \kappa^2 E$.
-/

@[expose] public section

namespace WaterWave

open Set MeasureTheory
open scoped Topology ComplexConjugate

/-! ### Vertical slice algebra, clamping, and frequency symbol -/

/-- The complex commutative Banach algebra $C([0, 1], \mathbb{C})$ of continuous vertical slices. -/
abbrev StripSlice : Type := C(Icc (0 : ℝ) 1, ℂ)

/-- Continuous retraction of $\mathbb{R}$ onto $[0, 1]$. -/
noncomputable def clampUnit (p : ℝ) : Icc (0 : ℝ) 1 :=
  Set.projIcc (0 : ℝ) 1 zero_le_one p

lemma continuous_clampUnit : Continuous clampUnit := continuous_projIcc (h := zero_le_one)

lemma clampUnit_eq_of_mem_Icc {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : clampUnit p = ⟨p, hp⟩ :=
  Set.projIcc_of_mem zero_le_one hp

/-- Clamped extension of a `StripSlice` from $[0, 1]$ to all of $\mathbb{R}$. -/
noncomputable def evalClamped (f : StripSlice) (p : ℝ) : ℂ := f (clampUnit p)

lemma evalClamped_def (f : StripSlice) (p : ℝ) : evalClamped f p = f (clampUnit p) := rfl

lemma continuous_evalClamped (f : StripSlice) : Continuous (evalClamped f) :=
  f.continuous.comp continuous_clampUnit

lemma norm_evalClamped_le (f : StripSlice) (p : ℝ) : ‖evalClamped f p‖ ≤ ‖f‖ :=
  f.norm_coe_le_norm (clampUnit p)

lemma evalClamped_of_mem (f : StripSlice) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    evalClamped f p = f ⟨p, hp⟩ := by
  simp only [evalClamped, clampUnit_eq_of_mem_Icc hp]

/-- Complex shifted Fourier wavenumber $\zeta = \lambda_1 (2\pi k + i\sigma)$. -/
noncomputable def stripFreq (lam σ k : ℝ) : ℂ :=
  (lam : ℂ) * ((2 * Real.pi * k : ℝ) + Complex.I * (σ : ℝ))

@[simp] lemma stripFreq_re (lam σ k : ℝ) :
    (stripFreq lam σ k).re = 2 * Real.pi * lam * k := by
  simp only [stripFreq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
  ring

@[simp] lemma stripFreq_im (lam σ k : ℝ) :
    (stripFreq lam σ k).im = lam * σ := by
  simp only [stripFreq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
  ring

lemma stripFreq_sq_re (lam σ k : ℝ) :
    (stripFreq lam σ k ^ 2).re = (2 * Real.pi * lam * k) ^ 2 - (lam * σ) ^ 2 := by
  rw [sq, Complex.mul_re, stripFreq_re, stripFreq_im]; ring

lemma stripFreq_sq_im (lam σ k : ℝ) :
    (stripFreq lam σ k ^ 2).im = 2 * (2 * Real.pi * lam * k) * (lam * σ) := by
  rw [sq, Complex.mul_im, stripFreq_re, stripFreq_im]; ring

lemma norm_sq_stripFreq (lam σ k : ℝ) :
    ‖stripFreq lam σ k‖ ^ 2 = (2 * Real.pi * lam * k) ^ 2 + (lam * σ) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, stripFreq_re, stripFreq_im]; ring

lemma stripFreq_neg_eq_neg_conj (lam σ k : ℝ) :
    stripFreq lam σ (-k) = -star (stripFreq lam σ k) := by
  apply Complex.ext <;> simp

lemma I_mul_stripFreq_neg (lam σ k : ℝ) :
    Complex.I * stripFreq lam σ (-k) = star (Complex.I * stripFreq lam σ k) := by
  apply Complex.ext <;> simp

lemma stripFreq_sq_neg (lam σ k : ℝ) :
    stripFreq lam σ (-k) ^ 2 = star (stripFreq lam σ k ^ 2) := by
  rw [stripFreq_neg_eq_neg_conj, neg_sq, star_pow]

lemma stripFreq_zero_sigma_neg (lam k : ℝ) :
    stripFreq lam 0 (-k) = -stripFreq lam 0 k := by
  apply Complex.ext <;> simp

lemma stripFreq_sq_add_lam_sq_ne_zero {lam σ k : ℝ} (hlam : 0 < lam) (hσ : 0 ≤ σ) (hσ1 : σ ≠ 1) :
    stripFreq lam σ k ^ 2 + ((lam ^ 2 : ℝ) : ℂ) ≠ 0 := by
  intro h0
  have hre : (stripFreq lam σ k ^ 2 + ((lam ^ 2 : ℝ) : ℂ)).re = 0 := by rw [h0]; simp
  have him : (stripFreq lam σ k ^ 2 + ((lam ^ 2 : ℝ) : ℂ)).im = 0 := by rw [h0]; simp
  rw [Complex.add_re, Complex.ofReal_re, stripFreq_sq_re] at hre
  rw [Complex.add_im, Complex.ofReal_im, add_zero, stripFreq_sq_im] at him
  by_cases hσ0 : σ = 0
  · subst hσ0
    have hpos : 0 < (2 * Real.pi * lam * k) ^ 2 - (lam * 0) ^ 2 + lam ^ 2 := by
      nlinarith [sq_nonneg (2 * Real.pi * lam * k), sq_pos_of_pos hlam]
    linarith
  · have hk0 : k = 0 := by
      have hfac : 4 * Real.pi * lam ^ 2 * σ ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_pos.ne')
          (pow_ne_zero 2 hlam.ne')) hσ0
      have heq : 4 * Real.pi * lam ^ 2 * σ * k = 0 := by linarith
      exact (mul_eq_zero.mp heq).resolve_left hfac
    subst hk0
    have h1 : lam ^ 2 * (1 - σ ^ 2) = 0 := by linarith
    have h2 : 1 - σ ^ 2 = 0 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hlam.ne')
    have h3 : (1 - σ) * (1 + σ) = 0 := by linarith
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact hσ1 (by linarith)
    · linarith

/-! ### 1D Complex Strip BVP Specification & Automatic Orthogonality -/

/-- Fredholm solvability projection scalar $c = M_1^{-1}(-\int_0^1 \varphi_1' n_1
+ i\zeta \int_0^1 \varphi_1 m_2)$ enforcing $\int_0^1 (\varphi_1 / a) u = 0$. -/
noncomputable def stripProjCoeff (Ω : ℝ → ℝ) (s lam : ℝ) (φ : ℝ → ℝ) (σ k : ℝ)
    (n₁ m₂ : StripSlice) : ℂ :=
  ((∫ p in (0 : ℝ)..1, φ p ^ 2 / laminarDerivProfile Ω s p : ℝ) : ℂ)⁻¹ *
    (-(∫ p in (0 : ℝ)..1,
        ((derivWithin φ (Icc (0 : ℝ) 1) p : ℝ) : ℂ) * evalClamped n₁ p) +
      (Complex.I * stripFreq lam σ k) *
        (∫ p in (0 : ℝ)..1, ((φ p : ℝ) : ℂ) * evalClamped m₂ p))

lemma stripProjCoeff_def (Ω : ℝ → ℝ) (s lam : ℝ) (φ : ℝ → ℝ) (σ k : ℝ)
    (n₁ m₂ : StripSlice) :
    stripProjCoeff Ω s lam φ σ k n₁ m₂ =
      ((∫ p in (0 : ℝ)..1, φ p ^ 2 / laminarDerivProfile Ω s p : ℝ) : ℂ)⁻¹ *
        (-(∫ p in (0 : ℝ)..1,
            ((derivWithin φ (Icc (0 : ℝ) 1) p : ℝ) : ℂ) * evalClamped n₁ p) +
          (Complex.I * stripFreq lam σ k) *
            (∫ p in (0 : ℝ)..1, ((φ p : ℝ) : ℂ) * evalClamped m₂ p)) := rfl

/-- Classical $C^1([0, 1], \mathbb{C})$ solution predicate for the projected complex strip BVP. -/
def IsStripBvpSol (Ω : ℝ → ℝ) (s lam : ℝ) (φ : ℝ → ℝ) (σ k : ℝ) (n₁ m₂ : StripSlice)
    (u w : ℝ → ℂ) : Prop :=
  (∀ p ∈ Icc (0 : ℝ) 1,
    HasDerivWithinAt u
      (((laminarDerivProfile Ω s p ^ 3 : ℝ) : ℂ) * (w p - evalClamped n₁ p))
      (Icc (0 : ℝ) 1) p) ∧
  (∀ p ∈ Icc (0 : ℝ) 1,
    HasDerivWithinAt w
      ((stripFreq lam σ k ^ 2 / (laminarDerivProfile Ω s p : ℂ)) * u p -
        (Complex.I * stripFreq lam σ k) * evalClamped m₂ p +
        stripProjCoeff Ω s lam φ σ k n₁ m₂ *
          (((φ p / laminarDerivProfile Ω s p : ℝ) : ℂ)))
      (Icc (0 : ℝ) 1) p) ∧
  u 0 = 0 ∧ w 1 = u 1

/-- Automatic orthogonality $\int_0^1 (\varphi_1 / a)\,u = 0$ for any solution of the projected
strip BVP when $\sigma \ge 0$ and $\sigma \ne 1$. -/
theorem stripBvpSol_orth {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {s lam m₀ M₀ : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s) (hm₀ : 0 < m₀)
    (ha_bdd : ∀ p ∈ Icc (0 : ℝ) 1,
      m₀ ≤ laminarDerivProfile Ω s p ∧ laminarDerivProfile Ω s p ≤ M₀)
    {φ : ℝ → ℝ} (hprinc : IsPrincipalDispersionEigenpair Ω s lam φ)
    {σ k : ℝ} (hσ : 0 ≤ σ) (hσ1 : σ ≠ 1) {n₁ m₂ : StripSlice} {u w : ℝ → ℂ}
    (hsol : IsStripBvpSol Ω s lam φ σ k n₁ m₂ u w) :
    (∫ p in (0 : ℝ)..1, ((φ p / laminarDerivProfile Ω s p : ℝ) : ℂ) * u p) = 0 := by
  set a := laminarDerivProfile Ω s
  set ζ := stripFreq lam σ k
  set c := stripProjCoeff Ω s lam φ σ k n₁ m₂
  have ha_cont : ContinuousOn a (Icc (0 : ℝ) 1) := continuousOn_laminarDerivProfile hΩ hs
  have ha_ne : ∀ p ∈ Icc (0 : ℝ) 1, (a p : ℂ) ≠ 0 := fun p hp ↦
    Complex.ofReal_ne_zero.mpr (hm₀.trans_le (ha_bdd p hp).1).ne'
  have hu_cont : ContinuousOn u (Icc (0 : ℝ) 1) := fun p hp ↦ (hsol.1 p hp).continuousWithinAt
  have hw_cont : ContinuousOn w (Icc (0 : ℝ) 1) := fun p hp ↦ (hsol.2.1 p hp).continuousWithinAt
  have hφ_c : ContinuousOn (fun p ↦ (φ p : ℂ)) (Icc (0 : ℝ) 1) :=
    Complex.continuous_ofReal.comp_continuousOn hprinc.robin.continuousOn_phi
  have hφ'_c : ContinuousOn (fun p ↦ ((derivWithin φ (Icc (0 : ℝ) 1) p : ℝ) : ℂ)) (Icc (0 : ℝ) 1) :=
    Complex.continuous_ofReal.comp_continuousOn hprinc.robin.continuousOn_derivWithin
  have ha_c : ContinuousOn (fun p ↦ (a p : ℂ)) (Icc (0 : ℝ) 1) :=
    Complex.continuous_ofReal.comp_continuousOn ha_cont
  set H : ℝ → ℂ := fun p ↦
    (φ p : ℂ) * w p - (((derivWithin φ (Icc (0 : ℝ) 1) p / a p ^ 3 : ℝ) : ℂ)) * u p
  set H' : ℝ → ℂ := fun p ↦
    (ζ ^ 2 + ((lam ^ 2 : ℝ) : ℂ)) * (((φ p / a p : ℝ) : ℂ) * u p) +
      (((derivWithin φ (Icc (0 : ℝ) 1) p : ℝ) : ℂ) * evalClamped n₁ p -
        (Complex.I * ζ) * ((φ p : ℂ) * evalClamped m₂ p) +
        c * ((φ p ^ 2 / a p : ℝ) : ℂ))
  have hdH : ∀ p ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (H' p) (Icc (0 : ℝ) 1) p := fun p hp ↦ by
    have hd_φ : HasDerivWithinAt (fun τ ↦ (φ τ : ℂ))
        ((derivWithin φ (Icc (0 : ℝ) 1) p : ℝ) : ℂ) (Icc (0 : ℝ) 1) p :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt p (hprinc.robin.hasDerivWithinAt_phi hp)
    have hd_q : HasDerivWithinAt
        (fun τ ↦ (((derivWithin φ (Icc (0 : ℝ) 1) τ / a τ ^ 3 : ℝ) : ℂ)))
        (((-(lam ^ 2) * (φ p / a p) : ℝ) : ℂ)) (Icc (0 : ℝ) 1) p :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt p (hprinc.robin.2.2.2.2 p hp)
    refine ((hd_φ.mul (hsol.2.1 p hp)).sub (hd_q.mul (hsol.1 p hp))).congr_deriv ?_
    have hap : (laminarDerivProfile Ω s p : ℂ) ≠ 0 := ha_ne p hp
    dsimp only [H', ζ, c, a]
    push_cast
    field_simp [hap]
    ring
  have hc1 : ContinuousOn (fun p ↦ ((φ p / a p : ℝ) : ℂ) * u p) (Icc (0 : ℝ) 1) :=
    (Complex.continuous_ofReal.comp_continuousOn
      (hprinc.robin.continuousOn_phi.div ha_cont fun p hp ↦
        (hm₀.trans_le (ha_bdd p hp).1).ne')).mul hu_cont
  have hc2 : ContinuousOn (fun p ↦
      ((derivWithin φ (Icc (0 : ℝ) 1) p : ℝ) : ℂ) * evalClamped n₁ p) (Icc (0 : ℝ) 1) :=
    hφ'_c.mul (continuous_evalClamped n₁).continuousOn
  have hc3 : ContinuousOn (fun p ↦ (φ p : ℂ) * evalClamped m₂ p) (Icc (0 : ℝ) 1) :=
    hφ_c.mul (continuous_evalClamped m₂).continuousOn
  have hc4 : ContinuousOn (fun p ↦ ((φ p ^ 2 / a p : ℝ) : ℂ)) (Icc (0 : ℝ) 1) :=
    Complex.continuous_ofReal.comp_continuousOn
      ((hprinc.robin.continuousOn_phi.pow 2).div ha_cont fun p hp ↦
        (hm₀.trans_le (ha_bdd p hp).1).ne')
  have hcH' : ContinuousOn H' (Icc (0 : ℝ) 1) :=
    (continuousOn_const.mul hc1).add
      ((hc2.sub (continuousOn_const.mul hc3)).add (continuousOn_const.mul hc4))
  have hftc_icc : (∫ p in (0 : ℝ)..1, H' p) = H 1 - H 0 := by
    have hcontH : ContinuousOn H (Icc (0 : ℝ) 1) := fun p hp ↦ (hdH p hp).continuousWithinAt
    have hd_open : ∀ p ∈ Ioo (0 : ℝ) 1, HasDerivAt H (H' p) p := fun p hp ↦
      (hdH p (Ioo_subset_Icc_self hp)).hasDerivAt (Icc_mem_nhds hp.1 hp.2)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcontH hd_open
      (hcH'.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
  have hH0 : H 0 = 0 := by simp [H, hprinc.robin.2.2.1, hsol.2.2.1]
  have hH1 : H 1 = 0 := by
    have ha1 : a 1 ≠ 0 := (hm₀.trans_le (ha_bdd 1 (right_mem_Icc.mpr zero_le_one)).1).ne'
    have hrob : derivWithin φ (Icc (0 : ℝ) 1) 1 = a 1 ^ 3 * φ 1 := hprinc.robin.2.2.2.1
    simp only [H, hrob, hsol.2.2.2]
    have hdiv : a 1 ^ 3 * φ 1 / a 1 ^ 3 = φ 1 := by field_simp [ha1]
    rw [hdiv, sub_self]
  rw [hH1, hH0, sub_self] at hftc_icc
  have hi1 : IntervalIntegrable (fun p ↦ ((φ p / a p : ℝ) : ℂ) * u p) volume 0 1 :=
    hc1.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hi2 : IntervalIntegrable (fun p ↦
      ((derivWithin φ (Icc (0 : ℝ) 1) p : ℝ) : ℂ) * evalClamped n₁ p) volume 0 1 :=
    hc2.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hi3 : IntervalIntegrable (fun p ↦ (φ p : ℂ) * evalClamped m₂ p) volume 0 1 :=
    hc3.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hi4 : IntervalIntegrable (fun p ↦ ((φ p ^ 2 / a p : ℝ) : ℂ)) volume 0 1 :=
    hc4.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hsplit : (∫ p in (0 : ℝ)..1, H' p) =
      (ζ ^ 2 + ((lam ^ 2 : ℝ) : ℂ)) * (∫ p in (0 : ℝ)..1, ((φ p / a p : ℝ) : ℂ) * u p) +
        ((∫ p in (0 : ℝ)..1, ((derivWithin φ (Icc (0 : ℝ) 1) p : ℝ) : ℂ) * evalClamped n₁ p) -
          (Complex.I * ζ) * (∫ p in (0 : ℝ)..1, (φ p : ℂ) * evalClamped m₂ p) +
          c * (∫ p in (0 : ℝ)..1, ((φ p ^ 2 / a p : ℝ) : ℂ))) := by
    dsimp only [H']
    rw [intervalIntegral.integral_add (hi1.const_mul _)
        ((hi2.sub (hi3.const_mul _)).add (hi4.const_mul _)),
      intervalIntegral.integral_add (hi2.sub (hi3.const_mul _)) (hi4.const_mul _),
      intervalIntegral.integral_sub hi2 (hi3.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hM1_pos : 0 < ∫ p in (0 : ℝ)..1, φ p ^ 2 / a p :=
    hprinc.robin.pos_weighted_sq_integral hΩ hs
  have hM1_cast : (∫ p in (0 : ℝ)..1, ((φ p ^ 2 / a p : ℝ) : ℂ)) =
      ((∫ p in (0 : ℝ)..1, φ p ^ 2 / a p : ℝ) : ℂ) := by
    simpa [Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.intervalIntegral_comp_comm
        (((hprinc.robin.continuousOn_phi.pow 2).div ha_cont fun p hp ↦
          (hm₀.trans_le (ha_bdd p hp).1).ne').intervalIntegrable_of_Icc (μ := volume) zero_le_one)
  have hcancel :
      (∫ p in (0 : ℝ)..1, ((derivWithin φ (Icc (0 : ℝ) 1) p : ℝ) : ℂ) * evalClamped n₁ p) -
        (Complex.I * ζ) * (∫ p in (0 : ℝ)..1, (φ p : ℂ) * evalClamped m₂ p) +
        c * (∫ p in (0 : ℝ)..1, ((φ p ^ 2 / a p : ℝ) : ℂ)) = 0 := by
    rw [hM1_cast]
    have hne : ((∫ p in (0 : ℝ)..1, φ p ^ 2 / laminarDerivProfile Ω s p : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hM1_pos.ne'
    dsimp only [c, stripProjCoeff, ζ, a]
    field_simp [hne]
    ring
  rw [hsplit, hcancel, add_zero] at hftc_icc
  exact (mul_eq_zero.mp hftc_icc).resolve_left
    (stripFreq_sq_add_lam_sq_ne_zero hprinc.lam_pos hσ hσ1)

/-! ### General Energy Estimate, Uniqueness, and Low-Frequency Bound -/

private lemma sq_integral_le_integral_sq {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    (∫ p in (0 : ℝ)..1, f p) ^ 2 ≤ ∫ p in (0 : ℝ)..1, f p ^ 2 := by
  set I : ℝ := ∫ p in (0 : ℝ)..1, f p
  have hi1 : IntervalIntegrable f volume 0 1 :=
    hf.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hi2 : IntervalIntegrable (fun p ↦ f p ^ 2) volume 0 1 :=
    (hf.pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hi_c : IntervalIntegrable (fun _ : ℝ ↦ I ^ 2) volume 0 1 := intervalIntegrable_const
  have hnn : 0 ≤ ∫ p in (0 : ℝ)..1, (f p - I) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun p _ ↦ sq_nonneg _
  have hexp : (∫ p in (0 : ℝ)..1, (f p - I) ^ 2) =
      (∫ p in (0 : ℝ)..1, f p ^ 2) - 2 * I * (∫ p in (0 : ℝ)..1, f p) + I ^ 2 := by
    have hcongr : (∫ p in (0 : ℝ)..1, (f p - I) ^ 2) =
        ∫ p in (0 : ℝ)..1, (f p ^ 2 - (2 * I) * f p + I ^ 2) :=
      intervalIntegral.integral_congr fun p _ ↦ by ring
    rw [hcongr, intervalIntegral.integral_add (hi2.sub (hi1.const_mul (2 * I))) hi_c,
      intervalIntegral.integral_sub hi2 (hi1.const_mul (2 * I)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    ring
  dsimp only [I] at hexp
  linarith

lemma norm_stripProjCoeff_le {Ω : ℝ → ℝ}
    {s lam m₁ Cφ : ℝ} (hm₁ : 0 < m₁) (hCφ : 0 ≤ Cφ)
    {φ : ℝ → ℝ}
    (hφ_hi : ∀ p ∈ Icc (0 : ℝ) 1,
      |φ p| ≤ Cφ ∧ |derivWithin φ (Icc (0 : ℝ) 1) p| ≤ Cφ)
    (hM1_lo : m₁ ≤ ∫ p in (0 : ℝ)..1, φ p ^ 2 / laminarDerivProfile Ω s p)
    (σ k : ℝ) (n₁ m₂ : StripSlice) :
    ‖stripProjCoeff Ω s lam φ σ k n₁ m₂‖ ≤
      (Cφ / m₁) * (‖n₁‖ + ‖stripFreq lam σ k‖ * ‖m₂‖) := by
  set M1 := ∫ p in (0 : ℝ)..1, φ p ^ 2 / laminarDerivProfile Ω s p
  have hM1_pos : 0 < M1 := hm₁.trans_le hM1_lo
  have h1 : ‖∫ p in (0 : ℝ)..1,
      ((derivWithin φ (Icc (0 : ℝ) 1) p : ℝ) : ℂ) * evalClamped n₁ p‖ ≤ Cφ * ‖n₁‖ := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := Cφ * ‖n₁‖)
      (f := fun p ↦ ((derivWithin φ (Icc (0 : ℝ) 1) p : ℝ) : ℂ) * evalClamped n₁ p)
      fun p hp ↦ by
        rw [Set.uIoc_of_le zero_le_one] at hp
        have hp' : p ∈ Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2⟩
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hφ_hi p hp').2 (norm_evalClamped_le n₁ p) (norm_nonneg _) hCφ
    simpa [abs_of_pos zero_lt_one] using hle
  have h2 : ‖∫ p in (0 : ℝ)..1, ((φ p : ℝ) : ℂ) * evalClamped m₂ p‖ ≤ Cφ * ‖m₂‖ := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := Cφ * ‖m₂‖)
      (f := fun p ↦ ((φ p : ℝ) : ℂ) * evalClamped m₂ p)
      fun p hp ↦ by
        rw [Set.uIoc_of_le zero_le_one] at hp
        have hp' : p ∈ Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2⟩
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hφ_hi p hp').1 (norm_evalClamped_le m₂ p) (norm_nonneg _) hCφ
    simpa [abs_of_pos zero_lt_one] using hle
  have hinv : ‖((M1 : ℝ) : ℂ)⁻¹‖ ≤ m₁⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM1_pos]
    exact inv_anti₀ hm₁ hM1_lo
  have hnum : ‖-(∫ p in (0 : ℝ)..1,
      ((derivWithin φ (Icc (0 : ℝ) 1) p : ℝ) : ℂ) * evalClamped n₁ p) +
      (Complex.I * stripFreq lam σ k) *
        (∫ p in (0 : ℝ)..1, ((φ p : ℝ) : ℂ) * evalClamped m₂ p)‖ ≤
      Cφ * (‖n₁‖ + ‖stripFreq lam σ k‖ * ‖m₂‖) := by
    calc _ ≤ ‖-(∫ p in (0 : ℝ)..1,
            ((derivWithin φ (Icc (0 : ℝ) 1) p : ℝ) : ℂ) * evalClamped n₁ p)‖ +
          ‖(Complex.I * stripFreq lam σ k) *
            (∫ p in (0 : ℝ)..1, ((φ p : ℝ) : ℂ) * evalClamped m₂ p)‖ := norm_add_le _ _
      _ = ‖∫ p in (0 : ℝ)..1,
            ((derivWithin φ (Icc (0 : ℝ) 1) p : ℝ) : ℂ) * evalClamped n₁ p‖ +
          ‖stripFreq lam σ k‖ * ‖∫ p in (0 : ℝ)..1, ((φ p : ℝ) : ℂ) * evalClamped m₂ p‖ := by
            rw [norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul]
      _ ≤ Cφ * ‖n₁‖ + ‖stripFreq lam σ k‖ * (Cφ * ‖m₂‖) :=
            add_le_add h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      _ = Cφ * (‖n₁‖ + ‖stripFreq lam σ k‖ * ‖m₂‖) := by ring
  have hpos_rhs : 0 ≤ Cφ * (‖n₁‖ + ‖stripFreq lam σ k‖ * ‖m₂‖) := by positivity
  calc ‖stripProjCoeff Ω s lam φ σ k n₁ m₂‖
      = ‖((M1 : ℝ) : ℂ)⁻¹‖ *
          ‖-(∫ p in (0 : ℝ)..1,
            ((derivWithin φ (Icc (0 : ℝ) 1) p : ℝ) : ℂ) * evalClamped n₁ p) +
          (Complex.I * stripFreq lam σ k) *
            (∫ p in (0 : ℝ)..1, ((φ p : ℝ) : ℂ) * evalClamped m₂ p)‖ := by
        rw [stripProjCoeff, norm_mul]
    _ ≤ m₁⁻¹ * (Cφ * (‖n₁‖ + ‖stripFreq lam σ k‖ * ‖m₂‖)) :=
        mul_le_mul hinv hnum (norm_nonneg _) (inv_nonneg.mpr hm₁.le)
    _ = (Cφ / m₁) * (‖n₁‖ + ‖stripFreq lam σ k‖ * ‖m₂‖) := by ring

/-- General complex Picone–Poincaré energy estimate for the 1D strip system with arbitrary
orthogonal `u` and general right-hand side `f₂` in the `w'` equation. Used simultaneously for
uniqueness, low-frequency resolvent bounds, and operator-norm continuity in `k`. -/
theorem stripBvp_general_energy_bound {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {s lam m₀ M₀ cφ Cφ : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s)
    (hm₀ : 0 < m₀) (hcφ : 0 < cφ) (hCφ : cφ ≤ Cφ)
    (ha_bdd : ∀ p ∈ Icc (0 : ℝ) 1,
      m₀ ≤ laminarDerivProfile Ω s p ∧ laminarDerivProfile Ω s p ≤ M₀)
    {φ : ℝ → ℝ} (hprinc : IsPrincipalDispersionEigenpair Ω s lam φ)
    (hφ_bdd : ∀ p ∈ Icc (0 : ℝ) 1, cφ * p ≤ φ p ∧ φ p ≤ Cφ ∧
      cφ ≤ derivWithin φ (Icc (0 : ℝ) 1) p ∧ derivWithin φ (Icc (0 : ℝ) 1) p ≤ Cφ)
    {σ k : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2))
    (hlam_sq : lam ^ 2 ≤ ((cφ ^ 4 * m₀ ^ 2) / (3 * M₀ ^ 4 * Cφ ^ 4)) / 10)
    {n₁ f₂ : StripSlice} {c : ℂ} {u w : ℝ → ℂ}
    (hu_d : ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt u
        (((laminarDerivProfile Ω s p ^ 3 : ℝ) : ℂ) * (w p - evalClamped n₁ p))
        (Icc (0 : ℝ) 1) p)
    (hw_d : ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt w
        ((stripFreq lam σ k ^ 2 / (laminarDerivProfile Ω s p : ℂ)) * u p -
          evalClamped f₂ p + c * (((φ p / laminarDerivProfile Ω s p : ℝ) : ℂ)))
        (Icc (0 : ℝ) 1) p)
    (hu0 : u 0 = 0) (hw1 : w 1 = u 1)
    (horth : (∫ p in (0 : ℝ)..1, ((φ p / laminarDerivProfile Ω s p : ℝ) : ℂ) * u p) = 0) :
    let μstar := (cφ ^ 4 * m₀ ^ 2) / (3 * M₀ ^ 4 * Cφ ^ 4)
    let C_tr := M₀ + 2 * M₀ ^ 4
    let θ := μstar / (2 * (C_tr + μstar))
    (θ / 4) * (∫ p in (0 : ℝ)..1,
        ‖((laminarDerivProfile Ω s p ^ 3 : ℝ) : ℂ) * (w p - evalClamped n₁ p)‖ ^ 2 /
          laminarDerivProfile Ω s p ^ 3) +
      (μstar / 8) * (∫ p in (0 : ℝ)..1, ‖u p‖ ^ 2 / laminarDerivProfile Ω s p) ≤
      (M₀ ^ 3 / θ) * ‖n₁‖ ^ 2 + (2 * M₀ / μstar) * ‖f₂‖ ^ 2 := by
  intro μstar C_tr θ
  set a := laminarDerivProfile Ω s
  set ζ := stripFreq lam σ k
  set u' : ℝ → ℂ := fun p ↦ ((a p ^ 3 : ℝ) : ℂ) * (w p - evalClamped n₁ p)
  set w' : ℝ → ℂ := fun p ↦
    (ζ ^ 2 / (a p : ℂ)) * u p - evalClamped f₂ p + c * (((φ p / a p : ℝ) : ℂ))
  have hM₀ : 0 < M₀ := hm₀.trans_le ((ha_bdd 0 (left_mem_Icc.mpr zero_le_one)).1.trans
    (ha_bdd 0 (left_mem_Icc.mpr zero_le_one)).2)
  have hCφ_pos : 0 < Cφ := hcφ.trans_le hCφ
  have hμstar : 0 < μstar := by dsimp only [μstar]; positivity
  have hCtr : 0 < C_tr := by dsimp only [C_tr]; positivity
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  have ha_cont : ContinuousOn a (Icc (0 : ℝ) 1) := continuousOn_laminarDerivProfile hΩ hs
  have hu_cont : ContinuousOn u (Icc (0 : ℝ) 1) := fun p hp ↦ (hu_d p hp).continuousWithinAt
  have hw_cont : ContinuousOn w (Icc (0 : ℝ) 1) := fun p hp ↦ (hw_d p hp).continuousWithinAt
  have hu'_cont : ContinuousOn u' (Icc (0 : ℝ) 1) :=
    (Complex.continuous_ofReal.comp_continuousOn (ha_cont.pow 3)).mul
      (hw_cont.sub (continuous_evalClamped n₁).continuousOn)
  have hw'_cont : ContinuousOn w' (Icc (0 : ℝ) 1) :=
    (((continuousOn_const.div (Complex.continuous_ofReal.comp_continuousOn ha_cont)
      fun p hp ↦ Complex.ofReal_ne_zero.mpr (hm₀.trans_le (ha_bdd p hp).1).ne').mul hu_cont).sub
      (continuous_evalClamped f₂).continuousOn).add
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        (hprinc.robin.continuousOn_phi.div ha_cont fun p hp ↦
          (hm₀.trans_le (ha_bdd p hp).1).ne')))
  have hpic := picone_poincare_complex hΩ hs hm₀ hcφ hCφ ha_bdd hprinc hφ_bdd hu_d hu'_cont
    hu0 horth
  -- Integration by parts on `p ↦ star (u p) * w p`.
  set P : ℝ → ℂ := fun p ↦ star (u p) * w p
  set P' : ℝ → ℂ := fun p ↦ star (u' p) * w p + star (u p) * w' p
  have hdP : ∀ p ∈ Icc (0 : ℝ) 1, HasDerivWithinAt P (P' p) (Icc (0 : ℝ) 1) p := fun p hp ↦
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt p
      (hu_d p hp)).mul (hw_d p hp)
  have hP'_cont : ContinuousOn P' (Icc (0 : ℝ) 1) :=
    ((Complex.continuous_conj.comp_continuousOn hu'_cont).mul hw_cont).add
      ((Complex.continuous_conj.comp_continuousOn hu_cont).mul hw'_cont)
  have hftc : (∫ p in (0 : ℝ)..1, P' p) = P 1 - P 0 := by
    have hcontP : ContinuousOn P (Icc (0 : ℝ) 1) := fun p hp ↦ (hdP p hp).continuousWithinAt
    have hd_open : ∀ p ∈ Ioo (0 : ℝ) 1, HasDerivAt P (P' p) p := fun p hp ↦
      (hdP p (Ioo_subset_Icc_self hp)).hasDerivAt (Icc_mem_nhds hp.1 hp.2)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcontP hd_open
      (hP'_cont.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
  have hP1 : (P 1).re = ‖u 1‖ ^ 2 := by
    simp only [P, hw1, Complex.star_def, mul_comm (starRingEnd ℂ (u 1)), Complex.mul_conj,
      Complex.ofReal_re, Complex.sq_norm]
  have hP0 : (P 0).re = 0 := by simp [P, hu0]
  -- Drop the orthogonal projection term `∫ c * (φ/a) * star u = 0`.
  have hint_phi_u : IntervalIntegrable (fun p ↦ ((φ p / a p : ℝ) : ℂ) * u p) volume 0 1 :=
    ((Complex.continuous_ofReal.comp_continuousOn
      (hprinc.robin.continuousOn_phi.div ha_cont fun p hp ↦
        (hm₀.trans_le (ha_bdd p hp).1).ne')).mul hu_cont).intervalIntegrable_of_Icc
      (μ := volume) zero_le_one
  have horth_conj : (∫ p in (0 : ℝ)..1, star (u p) * (c * ((φ p / a p : ℝ) : ℂ))) = 0 := by
    have hconj_int : (∫ p in (0 : ℝ)..1, ((φ p / a p : ℝ) : ℂ) * star (u p)) = 0 := by
      have hcomm := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint_phi_u
      have hcongr : (∫ p in (0 : ℝ)..1,
          Complex.conjCLE.toContinuousLinearMap (((φ p / a p : ℝ) : ℂ) * u p)) =
          ∫ p in (0 : ℝ)..1, ((φ p / a p : ℝ) : ℂ) * star (u p) :=
        intervalIntegral.integral_congr fun p _ ↦ by
          simp [map_mul]
      rw [hcongr] at hcomm
      rw [hcomm, horth, map_zero]
    have heq : (∫ p in (0 : ℝ)..1, star (u p) * (c * ((φ p / a p : ℝ) : ℂ))) =
        c * (∫ p in (0 : ℝ)..1, ((φ p / a p : ℝ) : ℂ) * star (u p)) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun p _ ↦ by ring
    rw [heq, hconj_int, mul_zero]
  -- Split `P'` into four integrable pieces + orthogonal piece.
  have hi_u'2 : IntervalIntegrable (fun p ↦ ‖u' p‖ ^ 2 / a p ^ 3) volume 0 1 :=
    (((hu'_cont.norm).pow 2).div (ha_cont.pow 3) fun p hp ↦
      pow_ne_zero 3 (hm₀.trans_le (ha_bdd p hp).1).ne').intervalIntegrable_of_Icc
      (μ := volume) zero_le_one
  have hi_u2 : IntervalIntegrable (fun p ↦ ‖u p‖ ^ 2 / a p) volume 0 1 :=
    (((hu_cont.norm).pow 2).div ha_cont fun p hp ↦
      (hm₀.trans_le (ha_bdd p hp).1).ne').intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hi_n1 : IntervalIntegrable (fun p ↦ (star (u' p) * evalClamped n₁ p).re) volume 0 1 :=
    (Complex.continuous_re.comp_continuousOn
      ((Complex.continuous_conj.comp_continuousOn hu'_cont).mul
        (continuous_evalClamped n₁).continuousOn)).intervalIntegrable_of_Icc
      (μ := volume) zero_le_one
  have hi_f2 : IntervalIntegrable (fun p ↦ (star (u p) * evalClamped f₂ p).re) volume 0 1 :=
    (Complex.continuous_re.comp_continuousOn
      ((Complex.continuous_conj.comp_continuousOn hu_cont).mul
        (continuous_evalClamped f₂).continuousOn)).intervalIntegrable_of_Icc
      (μ := volume) zero_le_one
  have hi_orth_re : IntervalIntegrable
      (fun p ↦ (star (u p) * (c * ((φ p / a p : ℝ) : ℂ))).re) volume 0 1 :=
    (Complex.continuous_re.comp_continuousOn
      ((Complex.continuous_conj.comp_continuousOn hu_cont).mul
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
          (hprinc.robin.continuousOn_phi.div ha_cont fun p hp ↦
            (hm₀.trans_le (ha_bdd p hp).1).ne'))))).intervalIntegrable_of_Icc
      (μ := volume) zero_le_one
  have horth_re : (∫ p in (0 : ℝ)..1, (star (u p) * (c * ((φ p / a p : ℝ) : ℂ))).re) = 0 := by
    have hi_c : IntervalIntegrable
        (fun p ↦ star (u p) * (c * ((φ p / a p : ℝ) : ℂ))) volume 0 1 :=
      ((Complex.continuous_conj.comp_continuousOn hu_cont).mul
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
          (hprinc.robin.continuousOn_phi.div ha_cont fun p hp ↦
            (hm₀.trans_le (ha_bdd p hp).1).ne')))).intervalIntegrable_of_Icc
        (μ := volume) zero_le_one
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm hi_c
    rw [horth_conj, map_zero] at hcomm
    simpa [Complex.reCLM_apply] using hcomm
  have hre_ftc : (∫ p in (0 : ℝ)..1, (P' p).re) = ‖u 1‖ ^ 2 := by
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm
      (hP'_cont.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
    rw [hftc, Complex.reCLM_apply, Complex.sub_re, hP1, hP0, sub_zero] at hcomm
    simpa [Complex.reCLM_apply] using hcomm
  have hP'_re_eq : ∀ p ∈ Icc (0 : ℝ) 1,
      (P' p).re = ‖u' p‖ ^ 2 / a p ^ 3 + (star (u' p) * evalClamped n₁ p).re +
        (ζ ^ 2).re * (‖u p‖ ^ 2 / a p) - (star (u p) * evalClamped f₂ p).re +
        (star (u p) * (c * ((φ p / a p : ℝ) : ℂ))).re := fun p hp ↦ by
    have hap : a p ≠ 0 := (hm₀.trans_le (ha_bdd p hp).1).ne'
    have hapc : (a p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hap
    have hw_eq : w p = u' p / ((a p ^ 3 : ℝ) : ℂ) + evalClamped n₁ p := by
      dsimp only [u']; field_simp [pow_ne_zero 3 hapc]; ring
    have h1 : (star (u' p) * w p).re =
        ‖u' p‖ ^ 2 / a p ^ 3 + (star (u' p) * evalClamped n₁ p).re := by
      rw [hw_eq, mul_add, Complex.add_re]
      congr 1
      have hmul : star (u' p) * (u' p / ((a p ^ 3 : ℝ) : ℂ)) =
          ((‖u' p‖ ^ 2 / a p ^ 3 : ℝ) : ℂ) := by
        rw [mul_div_assoc', Complex.star_def, mul_comm (starRingEnd ℂ (u' p)), Complex.mul_conj,
          ← Complex.sq_norm]
        push_cast; rfl
      rw [hmul, Complex.ofReal_re]
    have h2 : (star (u p) * ((ζ ^ 2 / (a p : ℂ)) * u p)).re = (ζ ^ 2).re * (‖u p‖ ^ 2 / a p) := by
      have hmul : star (u p) * ((ζ ^ 2 / (a p : ℂ)) * u p) =
          ζ ^ 2 * ((‖u p‖ ^ 2 / a p : ℝ) : ℂ) := by
        calc star (u p) * ((ζ ^ 2 / (a p : ℂ)) * u p)
            = ζ ^ 2 * ((u p * starRingEnd ℂ (u p)) / (a p : ℂ)) := by
              rw [Complex.star_def]; ring
          _ = ζ ^ 2 * ((‖u p‖ ^ 2 / a p : ℝ) : ℂ) := by
              rw [Complex.mul_conj, ← Complex.sq_norm]; push_cast; rfl
      rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    simp only [P', w', mul_add, mul_sub, Complex.add_re, Complex.sub_re, h1, h2]
    ring
  have hre_split : (∫ p in (0 : ℝ)..1, (P' p).re) =
      (∫ p in (0 : ℝ)..1, ‖u' p‖ ^ 2 / a p ^ 3) +
        (∫ p in (0 : ℝ)..1, (star (u' p) * evalClamped n₁ p).re) +
        (ζ ^ 2).re * (∫ p in (0 : ℝ)..1, ‖u p‖ ^ 2 / a p) -
        (∫ p in (0 : ℝ)..1, (star (u p) * evalClamped f₂ p).re) := by
    have hcongr : (∫ p in (0 : ℝ)..1, (P' p).re) =
        ∫ p in (0 : ℝ)..1, (‖u' p‖ ^ 2 / a p ^ 3 + (star (u' p) * evalClamped n₁ p).re +
          (ζ ^ 2).re * (‖u p‖ ^ 2 / a p) - (star (u p) * evalClamped f₂ p).re +
          (star (u p) * (c * ((φ p / a p : ℝ) : ℂ))).re) :=
      intervalIntegral.integral_congr fun p hp ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hp; exact hP'_re_eq p hp
    rw [hcongr,
      intervalIntegral.integral_add
        (((hi_u'2.add hi_n1).add (hi_u2.const_mul _)).sub hi_f2) hi_orth_re,
      horth_re, add_zero,
      intervalIntegral.integral_sub ((hi_u'2.add hi_n1).add (hi_u2.const_mul _)) hi_f2,
      intervalIntegral.integral_add (hi_u'2.add hi_n1) (hi_u2.const_mul _),
      intervalIntegral.integral_add hi_u'2 hi_n1,
      intervalIntegral.integral_const_mul]
  -- Young bounds for the two forcing terms.
  have h_n1_bd : -(∫ p in (0 : ℝ)..1, (star (u' p) * evalClamped n₁ p).re) ≤
      (θ / 4) * (∫ p in (0 : ℝ)..1, ‖u' p‖ ^ 2 / a p ^ 3) + (M₀ ^ 3 / θ) * ‖n₁‖ ^ 2 := by
    have hpt : ∀ p ∈ Icc (0 : ℝ) 1,
        -(star (u' p) * evalClamped n₁ p).re ≤
          (θ / 4) * (‖u' p‖ ^ 2 / a p ^ 3) + (M₀ ^ 3 / θ) * ‖n₁‖ ^ 2 := fun p hp ↦ by
      have hap : 0 < a p := hm₀.trans_le (ha_bdd p hp).1
      have ha_le : a p ^ 3 ≤ M₀ ^ 3 := pow_le_pow_left₀ hap.le (ha_bdd p hp).2 3
      have hcs : -(star (u' p) * evalClamped n₁ p).re ≤ ‖u' p‖ * ‖n₁‖ :=
        calc -(star (u' p) * evalClamped n₁ p).re
            ≤ |(star (u' p) * evalClamped n₁ p).re| := neg_le_abs _
          _ ≤ ‖star (u' p) * evalClamped n₁ p‖ := Complex.abs_re_le_norm _
          _ = ‖u' p‖ * ‖evalClamped n₁ p‖ := by rw [norm_mul, norm_star]
          _ ≤ ‖u' p‖ * ‖n₁‖ :=
              mul_le_mul_of_nonneg_left (norm_evalClamped_le n₁ p) (norm_nonneg _)
      have hy : ‖u' p‖ * ‖n₁‖ ≤ (θ / 4) * (‖u' p‖ ^ 2 / a p ^ 3) + (a p ^ 3 / θ) * ‖n₁‖ ^ 2 := by
        have hsq : 0 ≤ (θ * a p ^ 3)⁻¹ * ((θ / 2) * ‖u' p‖ - a p ^ 3 * ‖n₁‖) ^ 2 :=
          mul_nonneg (inv_nonneg.mpr (by positivity)) (sq_nonneg _)
        have halg : (θ * a p ^ 3)⁻¹ * ((θ / 2) * ‖u' p‖ - a p ^ 3 * ‖n₁‖) ^ 2 =
            (θ / 4) * (‖u' p‖ ^ 2 / a p ^ 3) + (a p ^ 3 / θ) * ‖n₁‖ ^ 2 - ‖u' p‖ * ‖n₁‖ := by
          field_simp [hθ.ne', (pow_pos hap 3).ne']; ring
        linarith
      have hmono : (a p ^ 3 / θ) * ‖n₁‖ ^ 2 ≤ (M₀ ^ 3 / θ) * ‖n₁‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ha_le hθ.le) (sq_nonneg _)
      linarith
    have hi_n1_neg : IntervalIntegrable
        (fun p ↦ -(star (u' p) * evalClamped n₁ p).re) volume 0 1 := hi_n1.neg
    have hint := intervalIntegral.integral_mono_on zero_le_one hi_n1_neg
      ((hi_u'2.const_mul (θ / 4)).add intervalIntegrable_const) hpt
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_add (hi_u'2.const_mul (θ / 4))
      intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul] at hint
    linarith
  have h_f2_bd : (∫ p in (0 : ℝ)..1, (star (u p) * evalClamped f₂ p).re) ≤
      (μstar / 8) * (∫ p in (0 : ℝ)..1, ‖u p‖ ^ 2 / a p) + (2 * M₀ / μstar) * ‖f₂‖ ^ 2 := by
    have hpt : ∀ p ∈ Icc (0 : ℝ) 1,
        (star (u p) * evalClamped f₂ p).re ≤
          (μstar / 8) * (‖u p‖ ^ 2 / a p) + (2 * M₀ / μstar) * ‖f₂‖ ^ 2 := fun p hp ↦ by
      have hap : 0 < a p := hm₀.trans_le (ha_bdd p hp).1
      have hcs : (star (u p) * evalClamped f₂ p).re ≤ ‖u p‖ * ‖f₂‖ :=
        calc (star (u p) * evalClamped f₂ p).re
            ≤ ‖star (u p) * evalClamped f₂ p‖ := Complex.re_le_norm _
          _ = ‖u p‖ * ‖evalClamped f₂ p‖ := by rw [norm_mul, norm_star]
          _ ≤ ‖u p‖ * ‖f₂‖ :=
              mul_le_mul_of_nonneg_left (norm_evalClamped_le f₂ p) (norm_nonneg _)
      have hy : ‖u p‖ * ‖f₂‖ ≤ (μstar / 8) * (‖u p‖ ^ 2 / a p) + (2 * a p / μstar) * ‖f₂‖ ^ 2 := by
        have hsq : 0 ≤ (2 / (μstar * a p)) * ((μstar / 4) * ‖u p‖ - a p * ‖f₂‖) ^ 2 :=
          mul_nonneg (by positivity) (sq_nonneg _)
        have halg : (2 / (μstar * a p)) * ((μstar / 4) * ‖u p‖ - a p * ‖f₂‖) ^ 2 =
            (μstar / 8) * (‖u p‖ ^ 2 / a p) + (2 * a p / μstar) * ‖f₂‖ ^ 2 - ‖u p‖ * ‖f₂‖ := by
          field_simp [hμstar.ne', hap.ne']; ring
        linarith
      have hmono : (2 * a p / μstar) * ‖f₂‖ ^ 2 ≤ (2 * M₀ / μstar) * ‖f₂‖ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith [(ha_bdd p hp).2]) hμstar.le) (sq_nonneg _)
      linarith
    have hint := intervalIntegral.integral_mono_on zero_le_one hi_f2
      ((hi_u2.const_mul (μstar / 8)).add intervalIntegrable_const) hpt
    rw [intervalIntegral.integral_add (hi_u2.const_mul (μstar / 8))
      intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul] at hint
    linarith
  -- Lower bound on `Re(ζ²) ≥ -μ*/4`.
  have hre_ζ : -(μstar / 4) ≤ (ζ ^ 2).re := by
    rw [stripFreq_sq_re]
    have hσ_sq : σ ^ 2 ≤ 9 / 4 := by nlinarith [hσ.1, hσ.2]
    have h1 : (lam * σ) ^ 2 ≤ μstar / 4 := by
      have : (lam * σ) ^ 2 = lam ^ 2 * σ ^ 2 := by ring
      rw [this]
      nlinarith [sq_nonneg lam]
    nlinarith [sq_nonneg (2 * Real.pi * lam * k)]
  have hu2_nn : 0 ≤ ∫ p in (0 : ℝ)..1, ‖u p‖ ^ 2 / a p :=
    intervalIntegral.integral_nonneg zero_le_one fun p hp ↦
      div_nonneg (sq_nonneg _) (hm₀.trans_le (ha_bdd p hp).1).le
  have hζ_term : -(μstar / 4) * (∫ p in (0 : ℝ)..1, ‖u p‖ ^ 2 / a p) ≤
      (ζ ^ 2).re * (∫ p in (0 : ℝ)..1, ‖u p‖ ^ 2 / a p) :=
    mul_le_mul_of_nonneg_right hre_ζ hu2_nn
  linarith

/-- Pointwise $L^\infty$ consequences of `stripBvp_general_energy_bound`. -/
theorem stripBvp_general_linf_bound {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {s lam m₀ M₀ cφ Cφ : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s)
    (hm₀ : 0 < m₀) (hcφ : 0 < cφ) (hCφ : cφ ≤ Cφ)
    (ha_bdd : ∀ p ∈ Icc (0 : ℝ) 1,
      m₀ ≤ laminarDerivProfile Ω s p ∧ laminarDerivProfile Ω s p ≤ M₀)
    {φ : ℝ → ℝ} (hprinc : IsPrincipalDispersionEigenpair Ω s lam φ)
    (hφ_bdd : ∀ p ∈ Icc (0 : ℝ) 1, cφ * p ≤ φ p ∧ φ p ≤ Cφ ∧
      cφ ≤ derivWithin φ (Icc (0 : ℝ) 1) p ∧ derivWithin φ (Icc (0 : ℝ) 1) p ≤ Cφ)
    {σ k : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2))
    (hlam_sq : lam ^ 2 ≤ ((cφ ^ 4 * m₀ ^ 2) / (3 * M₀ ^ 4 * Cφ ^ 4)) / 10)
    {n₁ f₂ : StripSlice} {c : ℂ} {u w : ℝ → ℂ}
    (hu_d : ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt u
        (((laminarDerivProfile Ω s p ^ 3 : ℝ) : ℂ) * (w p - evalClamped n₁ p))
        (Icc (0 : ℝ) 1) p)
    (hw_d : ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt w
        ((stripFreq lam σ k ^ 2 / (laminarDerivProfile Ω s p : ℂ)) * u p -
          evalClamped f₂ p + c * (((φ p / laminarDerivProfile Ω s p : ℝ) : ℂ)))
        (Icc (0 : ℝ) 1) p)
    (hu0 : u 0 = 0) (hw1 : w 1 = u 1)
    (horth : (∫ p in (0 : ℝ)..1, ((φ p / laminarDerivProfile Ω s p : ℝ) : ℂ) * u p) = 0) :
    let μstar := (cφ ^ 4 * m₀ ^ 2) / (3 * M₀ ^ 4 * Cφ ^ 4)
    let C_tr := M₀ + 2 * M₀ ^ 4
    let θ := μstar / (2 * (C_tr + μstar))
    let C_u := Real.sqrt ((4 * M₀ ^ 3 / θ) * max (M₀ ^ 3 / θ) (2 * M₀ / μstar))
    (∀ p ∈ Icc (0 : ℝ) 1, ‖u p‖ ≤ C_u * (‖n₁‖ + ‖f₂‖)) ∧
    (∀ p ∈ Icc (0 : ℝ) 1, ‖w p‖ ≤
      (1 + ‖stripFreq lam σ k‖ ^ 2 / m₀) * (C_u * (‖n₁‖ + ‖f₂‖)) + ‖f₂‖ + ‖c‖ * (Cφ / m₀)) := by
  intro μstar C_tr θ C_u
  set a := laminarDerivProfile Ω s
  set ζ := stripFreq lam σ k
  set u' : ℝ → ℂ := fun p ↦ ((a p ^ 3 : ℝ) : ℂ) * (w p - evalClamped n₁ p)
  set w' : ℝ → ℂ := fun p ↦
    (ζ ^ 2 / (a p : ℂ)) * u p - evalClamped f₂ p + c * (((φ p / a p : ℝ) : ℂ))
  have hM₀ : 0 < M₀ := hm₀.trans_le ((ha_bdd 0 (left_mem_Icc.mpr zero_le_one)).1.trans
    (ha_bdd 0 (left_mem_Icc.mpr zero_le_one)).2)
  have hCφ_pos : 0 < Cφ := hcφ.trans_le hCφ
  have hμstar : 0 < μstar := by dsimp only [μstar]; positivity
  have hCtr : 0 < C_tr := by dsimp only [C_tr]; positivity
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  have ha_cont : ContinuousOn a (Icc (0 : ℝ) 1) := continuousOn_laminarDerivProfile hΩ hs
  have hu_cont : ContinuousOn u (Icc (0 : ℝ) 1) := fun p hp ↦ (hu_d p hp).continuousWithinAt
  have hw_cont : ContinuousOn w (Icc (0 : ℝ) 1) := fun p hp ↦ (hw_d p hp).continuousWithinAt
  have hu'_cont : ContinuousOn u' (Icc (0 : ℝ) 1) :=
    (Complex.continuous_ofReal.comp_continuousOn (ha_cont.pow 3)).mul
      (hw_cont.sub (continuous_evalClamped n₁).continuousOn)
  have hw'_cont : ContinuousOn w' (Icc (0 : ℝ) 1) :=
    (((continuousOn_const.div (Complex.continuous_ofReal.comp_continuousOn ha_cont)
      fun p hp ↦ Complex.ofReal_ne_zero.mpr (hm₀.trans_le (ha_bdd p hp).1).ne').mul hu_cont).sub
      (continuous_evalClamped f₂).continuousOn).add
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        (hprinc.robin.continuousOn_phi.div ha_cont fun p hp ↦
          (hm₀.trans_le (ha_bdd p hp).1).ne')))
  have hen := stripBvp_general_energy_bound hΩ hs hm₀ hcφ hCφ ha_bdd hprinc hφ_bdd hσ hlam_sq
    hu_d hw_d hu0 hw1 horth
  have hu2_nn : 0 ≤ ∫ p in (0 : ℝ)..1, ‖u p‖ ^ 2 / a p :=
    intervalIntegral.integral_nonneg zero_le_one fun p hp ↦
      div_nonneg (sq_nonneg _) (hm₀.trans_le (ha_bdd p hp).1).le
  have hE_le : (∫ p in (0 : ℝ)..1, ‖u' p‖ ^ 2 / a p ^ 3) ≤
      (4 / θ) * ((M₀ ^ 3 / θ) * ‖n₁‖ ^ 2 + (2 * M₀ / μstar) * ‖f₂‖ ^ 2) := by
    have h1 : (θ / 4) * (∫ p in (0 : ℝ)..1, ‖u' p‖ ^ 2 / a p ^ 3) ≤
        (M₀ ^ 3 / θ) * ‖n₁‖ ^ 2 + (2 * M₀ / μstar) * ‖f₂‖ ^ 2 := by
      have : 0 ≤ (μstar / 8) * (∫ p in (0 : ℝ)..1, ‖u p‖ ^ 2 / a p) := by positivity
      dsimp only [μstar, C_tr, θ, u', a] at hen this ⊢
      linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 4 / θ by positivity)
    have hcancel : (4 / θ) * ((θ / 4) * (∫ p in (0 : ℝ)..1, ‖u' p‖ ^ 2 / a p ^ 3)) =
        ∫ p in (0 : ℝ)..1, ‖u' p‖ ^ 2 / a p ^ 3 := by field_simp [hθ.ne']
    linarith
  have hu_bd : ∀ p ∈ Icc (0 : ℝ) 1, ‖u p‖ ≤ C_u * (‖n₁‖ + ‖f₂‖) := fun p hp ↦ by
    have hftc : (∫ τ in (0 : ℝ)..p, u' τ) = u p - u 0 := by
      have hcont : ContinuousOn u (Icc (0 : ℝ) p) := hu_cont.mono (Icc_subset_Icc_right hp.2)
      have hd : ∀ τ ∈ Ioo (0 : ℝ) p, HasDerivAt u (u' τ) τ := fun τ hτ ↦
        (hu_d τ ⟨hτ.1.le, hτ.2.le.trans hp.2⟩).hasDerivAt
          (Icc_mem_nhds hτ.1 (hτ.2.trans_le hp.2))
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp.1 hcont hd
        ((hu'_cont.mono (Icc_subset_Icc_right hp.2)).intervalIntegrable_of_Icc (μ := volume) hp.1)
    rw [hu0, sub_zero] at hftc
    have hnorm_le : ‖u p‖ ≤ ∫ τ in (0 : ℝ)..1, ‖u' τ‖ := by
      rw [← hftc]
      have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := u') hp.1
      have hi_sub : IntervalIntegrable (fun τ ↦ ‖u' τ‖) volume 0 p :=
        ((hu'_cont.norm).mono (Icc_subset_Icc_right hp.2)).intervalIntegrable_of_Icc
          (μ := volume) hp.1
      have hi_rest : IntervalIntegrable (fun τ ↦ ‖u' τ‖) volume p 1 :=
        ((hu'_cont.norm).mono (Icc_subset_Icc_left hp.1)).intervalIntegrable_of_Icc
          (μ := volume) hp.2
      have h2 : (∫ τ in (0 : ℝ)..p, ‖u' τ‖) ≤ ∫ τ in (0 : ℝ)..1, ‖u' τ‖ := by
        rw [← intervalIntegral.integral_add_adjacent_intervals hi_sub hi_rest]
        linarith [intervalIntegral.integral_nonneg (μ := volume) hp.2 fun τ _ ↦ norm_nonneg (u' τ)]
      exact h1.trans h2
    have hsq_u : ‖u p‖ ^ 2 ≤ M₀ ^ 3 * (∫ τ in (0 : ℝ)..1, ‖u' τ‖ ^ 2 / a τ ^ 3) := by
      have hcs := sq_integral_le_integral_sq hu'_cont.norm
      have hmono : (∫ τ in (0 : ℝ)..1, ‖u' τ‖ ^ 2) ≤
          M₀ ^ 3 * (∫ τ in (0 : ℝ)..1, ‖u' τ‖ ^ 2 / a τ ^ 3) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on zero_le_one
          (((hu'_cont.norm).pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
          ((((hu'_cont.norm).pow 2).div (ha_cont.pow 3) fun τ hτ ↦
            pow_ne_zero 3 (hm₀.trans_le (ha_bdd τ hτ).1).ne').intervalIntegrable_of_Icc
              (μ := volume) zero_le_one |>.const_mul _)
          fun τ hτ ↦ ?_
        have ha3 : 0 < a τ ^ 3 := pow_pos (hm₀.trans_le (ha_bdd τ hτ).1) 3
        have ha_le : a τ ^ 3 ≤ M₀ ^ 3 := pow_le_pow_left₀ (hm₀.trans_le (ha_bdd τ hτ).1).le
          (ha_bdd τ hτ).2 3
        rw [mul_div_assoc', le_div_iff₀ ha3]
        nlinarith [sq_nonneg ‖u' τ‖]
      exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans (hcs.trans hmono)
    have hsq_rhs : M₀ ^ 3 * (∫ τ in (0 : ℝ)..1, ‖u' τ‖ ^ 2 / a τ ^ 3) ≤
        (C_u * (‖n₁‖ + ‖f₂‖)) ^ 2 := by
      have hnn : 0 ≤ (4 * M₀ ^ 3 / θ) * max (M₀ ^ 3 / θ) (2 * M₀ / μstar) := by positivity
      have hCu_sq : C_u ^ 2 = (4 * M₀ ^ 3 / θ) * max (M₀ ^ 3 / θ) (2 * M₀ / μstar) :=
        Real.sq_sqrt hnn
      have hquad : (M₀ ^ 3 / θ) * ‖n₁‖ ^ 2 + (2 * M₀ / μstar) * ‖f₂‖ ^ 2 ≤
          max (M₀ ^ 3 / θ) (2 * M₀ / μstar) * (‖n₁‖ + ‖f₂‖) ^ 2 := by
        have h1 : (M₀ ^ 3 / θ) * ‖n₁‖ ^ 2 ≤ max (M₀ ^ 3 / θ) (2 * M₀ / μstar) * ‖n₁‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
        have h2 : (2 * M₀ / μstar) * ‖f₂‖ ^ 2 ≤ max (M₀ ^ 3 / θ) (2 * M₀ / μstar) * ‖f₂‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
        have h3 : ‖n₁‖ ^ 2 + ‖f₂‖ ^ 2 ≤ (‖n₁‖ + ‖f₂‖) ^ 2 := by
          nlinarith [norm_nonneg n₁, norm_nonneg f₂]
        have hm_nn : 0 ≤ max (M₀ ^ 3 / θ) (2 * M₀ / μstar) := by positivity
        nlinarith
      calc M₀ ^ 3 * (∫ τ in (0 : ℝ)..1, ‖u' τ‖ ^ 2 / a τ ^ 3)
          ≤ M₀ ^ 3 * ((4 / θ) * ((M₀ ^ 3 / θ) * ‖n₁‖ ^ 2 + (2 * M₀ / μstar) * ‖f₂‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hE_le (by positivity)
        _ = (4 * M₀ ^ 3 / θ) * ((M₀ ^ 3 / θ) * ‖n₁‖ ^ 2 + (2 * M₀ / μstar) * ‖f₂‖ ^ 2) := by ring
        _ ≤ (4 * M₀ ^ 3 / θ) * (max (M₀ ^ 3 / θ) (2 * M₀ / μstar) * (‖n₁‖ + ‖f₂‖) ^ 2) :=
            mul_le_mul_of_nonneg_left hquad (by positivity)
        _ = (C_u * (‖n₁‖ + ‖f₂‖)) ^ 2 := by rw [mul_pow, hCu_sq]; ring
    have hCu_nn : 0 ≤ C_u * (‖n₁‖ + ‖f₂‖) := mul_nonneg (Real.sqrt_nonneg _) (by positivity)
    nlinarith [sq_nonneg (‖u p‖ - C_u * (‖n₁‖ + ‖f₂‖)), norm_nonneg (u p)]
  refine ⟨hu_bd, fun p hp ↦ ?_⟩
  have hftc_w : (∫ τ in p..1, w' τ) = w 1 - w p := by
    have hcont : ContinuousOn w (Icc p 1) := hw_cont.mono (Icc_subset_Icc_left hp.1)
    have hd : ∀ τ ∈ Ioo p 1, HasDerivAt w (w' τ) τ := fun τ hτ ↦
      (hw_d τ ⟨hp.1.trans hτ.1.le, hτ.2.le⟩).hasDerivAt
        (Icc_mem_nhds (hp.1.trans_lt hτ.1) hτ.2)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp.2 hcont hd
      ((hw'_cont.mono (Icc_subset_Icc_left hp.1)).intervalIntegrable_of_Icc (μ := volume) hp.2)
  have hw_eq : w p = u 1 - ∫ τ in p..1, w' τ := by rw [← hw1]; linear_combination hftc_w
  set Bw : ℝ := (‖ζ‖ ^ 2 / m₀) * (C_u * (‖n₁‖ + ‖f₂‖)) + ‖f₂‖ + ‖c‖ * (Cφ / m₀)
  have hint_w : ‖∫ τ in p..1, w' τ‖ ≤ Bw := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := p) (b := 1) (C := Bw)
      (f := w') fun τ hτ ↦ by
        rw [Set.uIoc_of_le hp.2] at hτ
        have hτ' : τ ∈ Icc (0 : ℝ) 1 := ⟨hp.1.trans hτ.1.le, hτ.2⟩
        have haτ : m₀ ≤ a τ := (ha_bdd τ hτ').1
        have haτ_pos : 0 < a τ := hm₀.trans_le haτ
        have hφ_nn : 0 ≤ φ τ := le_trans (mul_nonneg hcφ.le hτ'.1) (hφ_bdd τ hτ').1
        have h1 : ‖(ζ ^ 2 / (a τ : ℂ)) * u τ‖ ≤ (‖ζ‖ ^ 2 / m₀) * (C_u * (‖n₁‖ + ‖f₂‖)) := by
          rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos haτ_pos]
          exact mul_le_mul (div_le_div_of_nonneg_left (sq_nonneg _) hm₀ haτ) (hu_bd τ hτ')
            (norm_nonneg _) (by positivity)
        have h2 : ‖evalClamped f₂ τ‖ ≤ ‖f₂‖ := norm_evalClamped_le f₂ τ
        have h3 : ‖c * ((φ τ / a τ : ℝ) : ℂ)‖ ≤ ‖c‖ * (Cφ / m₀) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (div_nonneg hφ_nn haτ_pos.le)]
          exact mul_le_mul_of_nonneg_left
            (div_le_div₀ hCφ_pos.le (hφ_bdd τ hτ').2.1 hm₀ haτ) (norm_nonneg _)
        calc ‖w' τ‖ ≤ ‖(ζ ^ 2 / (a τ : ℂ)) * u τ - evalClamped f₂ τ‖ +
              ‖c * ((φ τ / a τ : ℝ) : ℂ)‖ := norm_add_le _ _
          _ ≤ ‖(ζ ^ 2 / (a τ : ℂ)) * u τ‖ + ‖evalClamped f₂ τ‖ +
              ‖c * ((φ τ / a τ : ℝ) : ℂ)‖ := by
                linarith [norm_sub_le ((ζ ^ 2 / (a τ : ℂ)) * u τ) (evalClamped f₂ τ)]
          _ ≤ Bw := by dsimp only [Bw]; linarith
    have habs : |1 - p| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hp.2)]; linarith [hp.1]
    have hCu_nn : 0 ≤ C_u := Real.sqrt_nonneg _
    have hBw_nn : 0 ≤ Bw := by dsimp only [Bw]; positivity
    exact hle.trans (by nlinarith)
  have hu1_le : ‖u 1‖ ≤ C_u * (‖n₁‖ + ‖f₂‖) := hu_bd 1 (right_mem_Icc.mpr zero_le_one)
  calc ‖w p‖ = ‖u 1 - ∫ τ in p..1, w' τ‖ := by rw [hw_eq]
    _ ≤ ‖u 1‖ + ‖∫ τ in p..1, w' τ‖ := norm_sub_le _ _
    _ ≤ C_u * (‖n₁‖ + ‖f₂‖) + Bw := add_le_add hu1_le hint_w
    _ = (1 + ‖ζ‖ ^ 2 / m₀) * (C_u * (‖n₁‖ + ‖f₂‖)) + ‖f₂‖ + ‖c‖ * (Cφ / m₀) := by
      dsimp only [Bw]; ring

/-- Homogeneous uniqueness for the complex 1D strip BVP on `[0, 1]`. -/
theorem stripBvpSol_eq_zero_of_hom {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {s lam m₀ M₀ cφ Cφ : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s)
    (hm₀ : 0 < m₀) (hcφ : 0 < cφ) (hCφ : cφ ≤ Cφ)
    (ha_bdd : ∀ p ∈ Icc (0 : ℝ) 1,
      m₀ ≤ laminarDerivProfile Ω s p ∧ laminarDerivProfile Ω s p ≤ M₀)
    {φ : ℝ → ℝ} (hprinc : IsPrincipalDispersionEigenpair Ω s lam φ)
    (hφ_bdd : ∀ p ∈ Icc (0 : ℝ) 1, cφ * p ≤ φ p ∧ φ p ≤ Cφ ∧
      cφ ≤ derivWithin φ (Icc (0 : ℝ) 1) p ∧ derivWithin φ (Icc (0 : ℝ) 1) p ≤ Cφ)
    {σ k : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1)
    (hlam_sq : lam ^ 2 ≤ ((cφ ^ 4 * m₀ ^ 2) / (3 * M₀ ^ 4 * Cφ ^ 4)) / 10)
    {u w : ℝ → ℂ} (hsol : IsStripBvpSol Ω s lam φ σ k 0 0 u w) :
    ∀ p ∈ Icc (0 : ℝ) 1, u p = 0 ∧ w p = 0 := by
  have horth := stripBvpSol_orth hΩ hs hm₀ ha_bdd hprinc hσ.1 hσ1 hsol
  have hc0 : stripProjCoeff Ω s lam φ σ k 0 0 = 0 := by
    simp [stripProjCoeff, evalClamped]
  have hw_d : ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt w
        ((stripFreq lam σ k ^ 2 / (laminarDerivProfile Ω s p : ℂ)) * u p -
          evalClamped (0 : StripSlice) p +
          (0 : ℂ) * (((φ p / laminarDerivProfile Ω s p : ℝ) : ℂ)))
        (Icc (0 : ℝ) 1) p := fun p hp ↦ by
    simpa [hc0, evalClamped] using hsol.2.1 p hp
  have hbd := stripBvp_general_linf_bound hΩ hs hm₀ hcφ hCφ ha_bdd hprinc hφ_bdd hσ hlam_sq
    hsol.1 hw_d hsol.2.2.1 hsol.2.2.2 horth
  intro p hp
  have hu0 : ‖u p‖ ≤ 0 := by simpa using hbd.1 p hp
  have hw0 : ‖w p‖ ≤ 0 := by simpa using hbd.2 p hp
  exact ⟨norm_le_zero_iff.mp hu0, norm_le_zero_iff.mp hw0⟩

/-- Low-frequency uniform $L^\infty$ resolvent bound (Regime I: $2\pi\lambda|k| \le K_0$). -/
theorem stripBvpSol_linf_low_freq {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {s lam m₀ M₀ cφ Cφ m₁ K₀ : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s)
    (hm₀ : 0 < m₀) (hcφ : 0 < cφ) (hCφ : cφ ≤ Cφ) (hm₁ : 0 < m₁) (hK₀ : 1 ≤ K₀)
    (ha_bdd : ∀ p ∈ Icc (0 : ℝ) 1,
      m₀ ≤ laminarDerivProfile Ω s p ∧ laminarDerivProfile Ω s p ≤ M₀)
    {φ : ℝ → ℝ} (hprinc : IsPrincipalDispersionEigenpair Ω s lam φ)
    (hφ_bdd : ∀ p ∈ Icc (0 : ℝ) 1, cφ * p ≤ φ p ∧ φ p ≤ Cφ ∧
      cφ ≤ derivWithin φ (Icc (0 : ℝ) 1) p ∧ derivWithin φ (Icc (0 : ℝ) 1) p ≤ Cφ)
    (hM1_lo : m₁ ≤ ∫ p in (0 : ℝ)..1, φ p ^ 2 / laminarDerivProfile Ω s p)
    {σ k : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1)
    (hlam_sq : lam ^ 2 ≤ min (((cφ ^ 4 * m₀ ^ 2) / (3 * M₀ ^ 4 * Cφ ^ 4)) / 10) (1 / 4))
    (hlow : 2 * Real.pi * lam * |k| ≤ K₀)
    {n₁ m₂ : StripSlice} {u w : ℝ → ℂ}
    (hsol : IsStripBvpSol Ω s lam φ σ k n₁ m₂ u w) :
    let μstar := (cφ ^ 4 * m₀ ^ 2) / (3 * M₀ ^ 4 * Cφ ^ 4)
    let C_tr := M₀ + 2 * M₀ ^ 4
    let θ := μstar / (2 * (C_tr + μstar))
    let C_u := Real.sqrt ((4 * M₀ ^ 3 / θ) * max (M₀ ^ 3 / θ) (2 * M₀ / μstar))
    let C_low := (1 + K₀ + (1 + (2 * K₀) ^ 2 / m₀)) * (C_u * (2 * K₀)) +
      2 * K₀ + (Cφ / m₁) * (2 * K₀) * (Cφ / m₀)
    ∀ p ∈ Icc (0 : ℝ) 1, (1 + lam * |k|) * ‖u p‖ + ‖w p‖ ≤ C_low * (‖n₁‖ + ‖m₂‖) := by
  intro μstar C_tr θ C_u C_low p hp
  have horth := stripBvpSol_orth hΩ hs hm₀ ha_bdd hprinc hσ.1 hσ1 hsol
  have hlam_pos : 0 < lam := hprinc.lam_pos
  have hlam_le : lam ≤ 1 / 2 := by
    have : lam ^ 2 ≤ (1 / 2) ^ 2 := (hlam_sq.trans (min_le_right _ _)).trans (by norm_num)
    nlinarith
  have hζ_le : ‖stripFreq lam σ k‖ ≤ 2 * K₀ := by
    have hre : |(stripFreq lam σ k).re| ≤ K₀ := by
      rw [stripFreq_re]
      have : |2 * Real.pi * lam * k| = 2 * Real.pi * lam * |k| := by
        have hpi := Real.pi_pos
        rw [abs_mul, abs_of_pos (by positivity)]
      linarith
    have him : |(stripFreq lam σ k).im| ≤ 1 := by
      rw [stripFreq_im, abs_of_nonneg (mul_nonneg hlam_pos.le hσ.1)]
      nlinarith [hσ.2]
    calc ‖stripFreq lam σ k‖
        ≤ |(stripFreq lam σ k).re| + |(stripFreq lam σ k).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ K₀ + 1 := by linarith
      _ ≤ 2 * K₀ := by linarith
  set f₂ : StripSlice := (Complex.I * stripFreq lam σ k) • m₂
  have hf₂_norm : ‖f₂‖ ≤ 2 * K₀ * ‖m₂‖ := by
    calc ‖f₂‖ = ‖Complex.I * stripFreq lam σ k‖ * ‖m₂‖ := norm_smul _ _
      _ = ‖stripFreq lam σ k‖ * ‖m₂‖ := by rw [norm_mul, Complex.norm_I, one_mul]
      _ ≤ 2 * K₀ * ‖m₂‖ := mul_le_mul_of_nonneg_right hζ_le (norm_nonneg _)
  have hw_d : ∀ q ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt w
        ((stripFreq lam σ k ^ 2 / (laminarDerivProfile Ω s q : ℂ)) * u q -
          evalClamped f₂ q +
          stripProjCoeff Ω s lam φ σ k n₁ m₂ *
            (((φ q / laminarDerivProfile Ω s q : ℝ) : ℂ)))
        (Icc (0 : ℝ) 1) q := fun q hq ↦ by
    simpa [f₂, evalClamped] using hsol.2.1 q hq
  have hbd := stripBvp_general_linf_bound hΩ hs hm₀ hcφ hCφ ha_bdd hprinc hφ_bdd hσ
    (hlam_sq.trans (min_le_left _ _)) hsol.1 hw_d hsol.2.2.1 hsol.2.2.2 horth
  have hφ_hi : ∀ q ∈ Icc (0 : ℝ) 1, |φ q| ≤ Cφ ∧ |derivWithin φ (Icc (0 : ℝ) 1) q| ≤ Cφ :=
    fun q hq ↦ ⟨abs_le.mpr ⟨by nlinarith [(hφ_bdd q hq).1, hq.1], (hφ_bdd q hq).2.1⟩,
      abs_le.mpr ⟨by linarith [(hφ_bdd q hq).2.2.1, hcφ, hCφ], (hφ_bdd q hq).2.2.2⟩⟩
  have hc_bd := norm_stripProjCoeff_le (lam := lam) hm₁ (hcφ.trans_le hCφ).le hφ_hi hM1_lo σ k n₁ m₂
  have hnf : ‖n₁‖ + ‖f₂‖ ≤ 2 * K₀ * (‖n₁‖ + ‖m₂‖) := by
    have : ‖n₁‖ ≤ 2 * K₀ * ‖n₁‖ := by nlinarith [norm_nonneg n₁]
    linarith
  have hc_le : ‖stripProjCoeff Ω s lam φ σ k n₁ m₂‖ ≤ (Cφ / m₁) * (2 * K₀) * (‖n₁‖ + ‖m₂‖) := by
    have h1 : ‖n₁‖ + ‖stripFreq lam σ k‖ * ‖m₂‖ ≤ 2 * K₀ * (‖n₁‖ + ‖m₂‖) := by
      have : ‖n₁‖ ≤ 2 * K₀ * ‖n₁‖ := by nlinarith [norm_nonneg n₁]
      nlinarith [norm_nonneg m₂]
    have hcm : 0 ≤ Cφ / m₁ := div_nonneg (hcφ.trans_le hCφ).le hm₁.le
    calc ‖stripProjCoeff Ω s lam φ σ k n₁ m₂‖
        ≤ (Cφ / m₁) * (‖n₁‖ + ‖stripFreq lam σ k‖ * ‖m₂‖) := hc_bd
      _ ≤ (Cφ / m₁) * (2 * K₀ * (‖n₁‖ + ‖m₂‖)) := mul_le_mul_of_nonneg_left h1 hcm
      _ = (Cφ / m₁) * (2 * K₀) * (‖n₁‖ + ‖m₂‖) := by ring
  have hlk : lam * |k| ≤ K₀ := by
    have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    nlinarith [mul_nonneg hlam_pos.le (abs_nonneg k)]
  have hCu_nn : 0 ≤ C_u := Real.sqrt_nonneg _
  have hu_le : ‖u p‖ ≤ C_u * (2 * K₀) * (‖n₁‖ + ‖m₂‖) :=
    (hbd.1 p hp).trans ((mul_le_mul_of_nonneg_left hnf hCu_nn).trans (by ring_nf; rfl))
  have hw_le : ‖w p‖ ≤
      ((1 + (2 * K₀) ^ 2 / m₀) * (C_u * (2 * K₀)) + 2 * K₀ +
        (Cφ / m₁) * (2 * K₀) * (Cφ / m₀)) * (‖n₁‖ + ‖m₂‖) := by
    have hζ2 : ‖stripFreq lam σ k‖ ^ 2 / m₀ ≤ (2 * K₀) ^ 2 / m₀ :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hζ_le 2) hm₀.le
    have h1 : (1 + ‖stripFreq lam σ k‖ ^ 2 / m₀) * (C_u * (‖n₁‖ + ‖f₂‖)) ≤
        (1 + (2 * K₀) ^ 2 / m₀) * (C_u * (2 * K₀) * (‖n₁‖ + ‖m₂‖)) :=
      mul_le_mul (by linarith)
        ((mul_le_mul_of_nonneg_left hnf hCu_nn).trans (by ring_nf; rfl))
        (mul_nonneg hCu_nn (by positivity)) (by positivity)
    have h2 : ‖f₂‖ ≤ 2 * K₀ * (‖n₁‖ + ‖m₂‖) := hf₂_norm.trans (by nlinarith [norm_nonneg n₁])
    have h3 : ‖stripProjCoeff Ω s lam φ σ k n₁ m₂‖ * (Cφ / m₀) ≤
        (Cφ / m₁) * (2 * K₀) * (Cφ / m₀) * (‖n₁‖ + ‖m₂‖) := by
      have := mul_le_mul_of_nonneg_right hc_le (div_nonneg (hcφ.trans_le hCφ).le hm₀.le)
      linarith
    calc ‖w p‖
        ≤ (1 + ‖stripFreq lam σ k‖ ^ 2 / m₀) * (C_u * (‖n₁‖ + ‖f₂‖)) + ‖f₂‖ +
            ‖stripProjCoeff Ω s lam φ σ k n₁ m₂‖ * (Cφ / m₀) := hbd.2 p hp
      _ ≤ _ := by linarith
  have h1lk : (1 + lam * |k|) * ‖u p‖ ≤ (1 + K₀) * (C_u * (2 * K₀) * (‖n₁‖ + ‖m₂‖)) :=
    mul_le_mul (by linarith) hu_le (norm_nonneg _) (by positivity)
  dsimp only [C_low]
  linarith


end WaterWave
