module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Complex.ImplicitFunction

/-!
# Characteristic Stability, Hurwitz Continuation, and Hopf Branches for Delay Equations

Complex-analytic and linear-trajectory theory of distributed delay equations and their rescaled
characteristic functions $\Delta_\tau(z) = z + \tau a + \tau b\, G(z)$ (`Dynamics.delayCharFun`):

1. **Linear Distributed-Delay Equations & Characteristic Function**:
   `Dynamics.IsLinearMeasureDelaySol`, `Dynamics.IsComplexMeasureDelaySol`,
   `Dynamics.isComplexMeasureDelaySol_cexp_iff`,
   `Dynamics.exists_lyapunovUnstable_linearMeasureDelaySol`, `Dynamics.IsSpectrallyStable`, and
   `Dynamics.HasPosRealRoot`.
2. **Small-Delay Stability & Hurwitz Continuation**:
   `Dynamics.delayCharFun_zero_ne_zero`, `Dynamics.delayCharFun_mul_I_eq_zero_iff`,
   `Dynamics.norm_le_of_delayCharFun_eq_zero`, `Dynamics.isSpectrallyStable_of_le_inv`,
   `Dynamics.isSpectrallyStable_iff_of_no_imag_roots`,
   `Dynamics.isSpectrallyStable_of_lt_critical_delay`, and
   `Dynamics.isSpectrallyStable_forall_of_no_imag_roots`.
3. **Holomorphic Eigenvalue Branch Continuation, Transversality & Global Instability**:
   `Dynamics.deriv_delayCharFun_mul_I_ne_zero`, `Dynamics.exists_hopf_eigenvalue_branch`,
   `Dynamics.hasPosRealRoot_of_gt_of_all_crossings_neg`, and concrete witnesses
   `Dynamics.isSpectrallyStable_exp_neg_of_lt_pi_div_two`,
   `Dynamics.hasPosRealRoot_exp_neg_of_pi_div_two_lt`, and
   `Dynamics.isSpectrallyStable_inv_add_one`.

## Main declarations

- `Dynamics.IsLinearMeasureDelaySol`, `Dynamics.IsComplexMeasureDelaySol`,
  `Dynamics.isComplexMeasureDelaySol_cexp_iff`,
  `Dynamics.exists_lyapunovUnstable_linearMeasureDelaySol`
- `Dynamics.delayCharFun`, `Dynamics.IsSpectrallyStable`, `Dynamics.HasPosRealRoot`
- `Dynamics.isSpectrallyStable_of_le_inv`, `Dynamics.isSpectrallyStable_iff_of_no_imag_roots`,
  `Dynamics.isSpectrallyStable_of_lt_critical_delay`,
  `Dynamics.isSpectrallyStable_forall_of_no_imag_roots`
- `Dynamics.deriv_delayCharFun_mul_I_ne_zero`, `Dynamics.exists_hopf_eigenvalue_branch`,
  `Dynamics.hasPosRealRoot_of_gt_of_all_crossings_neg`
- `Dynamics.isSpectrallyStable_exp_neg_of_lt_pi_div_two`,
  `Dynamics.hasPosRealRoot_exp_neg_of_pi_div_two_lt`, `Dynamics.isSpectrallyStable_inv_add_one`
-/

@[expose] public section

namespace Dynamics

open Filter MeasureTheory Metric Set Topology

/-! ### Linear distributed-delay equations and exponential eigenmodes -/

/-- A real trajectory `u : ℝ → ℝ` solves $u'(t) = -a u(t) - b \int_{[0,\infty)} u(t-s) d\mu(s)$. -/
def IsLinearMeasureDelaySol (a b : ℝ) (μ : Measure ℝ) (u : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, IntegrableOn (fun s ↦ u (t - s)) (Ici 0) μ) ∧
    ∀ t : ℝ, HasDerivAt u (-a * u t - b * ∫ s in Ici (0 : ℝ), u (t - s) ∂μ) t

lemma isLinearMeasureDelaySol_def (a b : ℝ) (μ : Measure ℝ) (u : ℝ → ℝ) :
    IsLinearMeasureDelaySol a b μ u = ((∀ t : ℝ, IntegrableOn (fun s ↦ u (t - s)) (Ici 0) μ) ∧
      ∀ t : ℝ, HasDerivAt u (-a * u t - b * ∫ s in Ici (0 : ℝ), u (t - s) ∂μ) t) := rfl

@[simp, grind =]
lemma isLinearMeasureDelaySol_iff {a b : ℝ} {μ : Measure ℝ} {u : ℝ → ℝ} :
    IsLinearMeasureDelaySol a b μ u ↔ (∀ t : ℝ, IntegrableOn (fun s ↦ u (t - s)) (Ici 0) μ) ∧
      ∀ t : ℝ, HasDerivAt u (-a * u t - b * ∫ s in Ici (0 : ℝ), u (t - s) ∂μ) t := Iff.rfl

/-- A complex trajectory `w : ℝ → ℂ` solves
$w'(t) = -a w(t) - b \int_{[0,\infty)} w(t-s) d\mu(s)$. -/
def IsComplexMeasureDelaySol (a b : ℝ) (μ : Measure ℝ) (w : ℝ → ℂ) : Prop :=
  (∀ t : ℝ, IntegrableOn (fun s ↦ w (t - s)) (Ici 0) μ) ∧
    ∀ t : ℝ, HasDerivAt w (-(a : ℂ) * w t - (b : ℂ) * ∫ s in Ici (0 : ℝ), w (t - s) ∂μ) t

lemma isComplexMeasureDelaySol_def (a b : ℝ) (μ : Measure ℝ) (w : ℝ → ℂ) :
    IsComplexMeasureDelaySol a b μ w = ((∀ t : ℝ, IntegrableOn (fun s ↦ w (t - s)) (Ici 0) μ) ∧
      ∀ t : ℝ, HasDerivAt w
        (-(a : ℂ) * w t - (b : ℂ) * ∫ s in Ici (0 : ℝ), w (t - s) ∂μ) t) := rfl

@[simp, grind =]
lemma isComplexMeasureDelaySol_iff {a b : ℝ} {μ : Measure ℝ} {w : ℝ → ℂ} :
    IsComplexMeasureDelaySol a b μ w ↔ (∀ t : ℝ, IntegrableOn (fun s ↦ w (t - s)) (Ici 0) μ) ∧
      ∀ t : ℝ, HasDerivAt w
        (-(a : ℂ) * w t - (b : ℂ) * ∫ s in Ici (0 : ℝ), w (t - s) ∂μ) t := Iff.rfl

/-- The real part of a complex linear measure-delay solution solves the real equation. -/
lemma IsComplexMeasureDelaySol.re {a b : ℝ} {μ : Measure ℝ} {w : ℝ → ℂ}
    (hw : IsComplexMeasureDelaySol a b μ w) :
    IsLinearMeasureDelaySol a b μ (fun t ↦ (w t).re) := by
  refine ⟨fun t ↦ Complex.reCLM.integrable_comp (hw.1 t), fun t ↦ ?_⟩
  have hcomm : ∫ s in Ici (0 : ℝ), (w (t - s)).re ∂μ =
      (∫ s in Ici (0 : ℝ), w (t - s) ∂μ).re := Complex.reCLM.integral_comp_comm (hw.1 t)
  have hd : HasDerivAt (fun x ↦ (w x).re)
      ((-(a : ℂ) * w t - (b : ℂ) * ∫ s in Ici (0 : ℝ), w (t - s) ∂μ).re) t := by
    simpa [Function.comp_def] using
      (Complex.reCLM.hasFDerivAt.comp t (hw.2 t).hasFDerivAt).hasDerivAt
  dsimp only; rw [hcomm]
  simpa [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
    Complex.ofReal_im] using hd

private lemma hasDerivAt_cexp_mul_ofReal (c z : ℂ) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ c * Complex.exp (z * x)) (z * (c * Complex.exp (z * t))) t := by
  have hlin : HasDerivAt (fun x : ℝ ↦ z * (x : ℂ)) z t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul z
  have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp (z * x)) (z * Complex.exp (z * t)) t := by
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using
      (Complex.hasDerivAt_exp (z * (t : ℂ))).scomp t hlin
  simpa [mul_left_comm] using hexp.const_mul c

/-- **Exponential eigenmode equivalence.** For `c ≠ 0` and an integrable exponential kernel
`s ↦ exp (-z * s)` on `[0, ∞)`, `w(t) = c * exp (z * t)` solves the complex linear
measure-delay equation if and only if $z + a + b \int_{[0,\infty)} e^{-z s}\, d\mu(s) = 0$. -/
theorem isComplexMeasureDelaySol_cexp_iff {a b : ℝ} {μ : Measure ℝ} {c z : ℂ} (hc : c ≠ 0)
    (hint : IntegrableOn (fun s : ℝ ↦ Complex.exp (-z * s)) (Ici 0) μ) :
    IsComplexMeasureDelaySol a b μ (fun t : ℝ ↦ c * Complex.exp (z * t)) ↔
      z + (a : ℂ) + (b : ℂ) * ∫ s in Ici (0 : ℝ), Complex.exp (-z * s) ∂μ = 0 := by
  have hrewrite : ∀ t s : ℝ, c * Complex.exp (z * ((t - s : ℝ) : ℂ)) =
      (c * Complex.exp (z * t)) * Complex.exp (-z * s) := fun t s ↦ by
    rw [Complex.ofReal_sub, mul_sub, sub_eq_add_neg, Complex.exp_add, ← mul_assoc]
    congr 2; ring_nf
  have hint_shift : ∀ t : ℝ,
      IntegrableOn (fun s ↦ c * Complex.exp (z * ((t - s : ℝ) : ℂ))) (Ici 0) μ := fun t ↦ by
    rw [funext (hrewrite t)]; exact hint.const_mul (c * Complex.exp (z * t))
  have hint_eq : ∀ t : ℝ, ∫ s in Ici (0 : ℝ), c * Complex.exp (z * ((t - s : ℝ) : ℂ)) ∂μ =
      (c * Complex.exp (z * t)) * ∫ s in Ici (0 : ℝ), Complex.exp (-z * s) ∂μ :=
    fun t ↦ by simp only [hrewrite t, integral_const_mul]
  constructor
  · intro hw
    have heq := (hasDerivAt_cexp_mul_ofReal c z 0).unique (hw.2 0)
    rw [hint_eq 0] at heq
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at heq
    have hfac : (z + (a : ℂ) + (b : ℂ) * ∫ s in Ici (0 : ℝ), Complex.exp (-z * s) ∂μ) * c = 0 := by
      linear_combination heq
    exact (mul_eq_zero.mp hfac).resolve_right hc
  · intro hchar
    refine ⟨hint_shift, fun t ↦ ?_⟩; rw [hint_eq t]
    have hfac : (z + (a : ℂ) + (b : ℂ) * ∫ s in Ici (0 : ℝ), Complex.exp (-z * s) ∂μ) *
        (c * Complex.exp (z * t)) = 0 := by rw [hchar, zero_mul]
    rw [show -(a : ℂ) * (c * Complex.exp (z * t)) - (b : ℂ) *
        ((c * Complex.exp (z * t)) * ∫ s in Ici (0 : ℝ), Complex.exp (-z * s) ∂μ) =
        z * (c * Complex.exp (z * t)) by linear_combination -hfac]
    exact hasDerivAt_cexp_mul_ofReal c z t

/-- Explicit real exponential-cosine trajectory associated to a complex characteristic root `z`
with `0 < z.re`. -/
lemma isLinearMeasureDelaySol_exp_cos {a b : ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure (μ.restrict (Ici (0 : ℝ)))] {z : ℂ} (hz : 0 < z.re)
    (hchar : z + (a : ℂ) + (b : ℂ) * ∫ s in Ici (0 : ℝ), Complex.exp (-z * s) ∂μ = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    let u : ℝ → ℝ := fun t ↦ δ * Real.exp (z.re * t) * Real.cos (z.im * t)
    IsLinearMeasureDelaySol a b μ u ∧ (∀ s ≤ 0, |u s| ≤ δ) ∧ u 0 = δ ∧
      ∀ M : ℝ, ∃ t ≥ 0, M ≤ |u t| := by
  have hint : IntegrableOn (fun s : ℝ ↦ Complex.exp (-z * s)) (Ici 0) μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (by fun_prop : Continuous fun s : ℝ ↦ Complex.exp (-z * s)).aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ici fun s (hs : 0 ≤ s) ↦ ?_
    rw [Complex.norm_exp, neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hz.le hs))
  have hcw := (isComplexMeasureDelaySol_cexp_iff (Complex.ofReal_ne_zero.mpr hδ.ne') hint).mpr hchar
  have hre_eq : ∀ t : ℝ,
      ((δ : ℂ) * Complex.exp (z * t)).re = δ * Real.exp (z.re * t) * Real.cos (z.im * t) := by
    intro t
    rw [show z * (t : ℂ) = ((z.re * t : ℝ) : ℂ) + ((z.im * t : ℝ) : ℂ) * Complex.I by
      apply Complex.ext <;> simp, Complex.exp_add, Complex.exp_ofReal_mul_I, ← Complex.ofReal_exp]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.mul_im, Complex.add_im]; ring
  refine ⟨by simpa only [hre_eq] using hcw.re, fun s hs ↦ ?_, by simp, fun M ↦ ?_⟩
  · have hexp_le := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hz.le hs)
    have hcos_le := Real.abs_cos_le_one (z.im * s)
    rw [abs_mul, abs_mul, abs_of_pos hδ, abs_of_pos (Real.exp_pos _)]
    calc δ * Real.exp (z.re * s) * |Real.cos (z.im * s)| ≤ δ * 1 * 1 := by gcongr
      _ = δ := by ring
  · by_cases him : z.im = 0
    · have hlim := (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hz)).const_mul_atTop hδ
      obtain ⟨t, htM, ht0⟩ :=
        ((hlim.eventually (eventually_ge_atTop M)).and (eventually_ge_atTop (0 : ℝ))).exists
      exact ⟨t, ht0, by simpa [him, abs_of_pos hδ, abs_of_pos (Real.exp_pos _)] using htM⟩
    · have hstep : 0 < 2 * Real.pi / |z.im| := by positivity
      have hlim := (Real.tendsto_exp_atTop.comp
        ((tendsto_natCast_atTop_atTop.atTop_mul_const hstep).const_mul_atTop hz)).const_mul_atTop
          hδ
      obtain ⟨k, hk⟩ := (hlim.eventually (eventually_ge_atTop M)).exists
      refine ⟨(k : ℝ) * (2 * Real.pi / |z.im|), by positivity, ?_⟩
      have hcos_eq : Real.cos (z.im * ((k : ℝ) * (2 * Real.pi / |z.im|))) = 1 := by
        rcases lt_or_gt_of_ne him with hn | hp
        · rw [abs_of_neg hn, show z.im * ((k : ℝ) * (2 * Real.pi / -z.im)) =
              -((k : ℝ) * (2 * Real.pi)) by field_simp [hn.ne],
            Real.cos_neg, Real.cos_nat_mul_two_pi]
        · rw [abs_of_pos hp, show z.im * ((k : ℝ) * (2 * Real.pi / z.im)) =
              (k : ℝ) * (2 * Real.pi) by field_simp [hp.ne'], Real.cos_nat_mul_two_pi]
      dsimp only; rw [hcos_eq, mul_one, abs_of_pos (mul_pos hδ (Real.exp_pos _))]; exact hk

/-- **Real-trajectory Lyapunov instability.** Any characteristic root `z` with `0 < z.re`
produces, for every `δ > 0`, a real solution `u` with `|u s| ≤ δ` for all `s ≤ 0`, `u 0 = δ`,
and unbounded forward magnitude `|u t|`. -/
theorem exists_lyapunovUnstable_linearMeasureDelaySol {a b : ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure (μ.restrict (Ici (0 : ℝ)))] {z : ℂ} (hz : 0 < z.re)
    (hchar : z + (a : ℂ) + (b : ℂ) * ∫ s in Ici (0 : ℝ), Complex.exp (-z * s) ∂μ = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : ℝ → ℝ, u = (fun t ↦ δ * Real.exp (z.re * t) * Real.cos (z.im * t)) ∧
      IsLinearMeasureDelaySol a b μ u ∧ (∀ s ≤ 0, |u s| ≤ δ) ∧ u 0 = δ ∧
        ∀ M : ℝ, ∃ t ≥ 0, M ≤ |u t| :=
  ⟨_, rfl, isLinearMeasureDelaySol_exp_cos hz hchar hδ⟩

/-! ### Rescaled characteristic function and spectral stability -/

/-- The rescaled characteristic function $\Delta_\tau(z) = z + \tau a + \tau b\, G(z)$. -/
noncomputable def delayCharFun (a b τ : ℝ) (G : ℂ → ℂ) (z : ℂ) : ℂ :=
  z + (τ * a : ℂ) + (τ * b : ℂ) * G z

lemma delayCharFun_def (a b τ : ℝ) (G : ℂ → ℂ) :
    delayCharFun a b τ G = fun z ↦ z + (τ * a : ℂ) + (τ * b : ℂ) * G z := rfl

@[simp, grind =]
lemma delayCharFun_apply (a b τ : ℝ) (G : ℂ → ℂ) (z : ℂ) :
    delayCharFun a b τ G z = z + (τ * a : ℂ) + (τ * b : ℂ) * G z := rfl

/-- Conjugation equivariance of `Dynamics.delayCharFun` when `G` commutes with conjugation. -/
lemma delayCharFun_star {a b τ : ℝ} {G : ℂ → ℂ} {z : ℂ} (hG : G (star z) = star (G z)) :
    delayCharFun a b τ G (star z) = star (delayCharFun a b τ G z) := by
  simp only [delayCharFun_apply, Complex.star_def] at hG ⊢; simp [hG]

/-- Spectral stability: every root of `delayCharFun a b τ G` lies in `z.re < 0`. -/
def IsSpectrallyStable (a b τ : ℝ) (G : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, delayCharFun a b τ G z = 0 → z.re < 0

lemma isSpectrallyStable_def (a b τ : ℝ) (G : ℂ → ℂ) :
    IsSpectrallyStable a b τ G = (∀ z : ℂ, delayCharFun a b τ G z = 0 → z.re < 0) := rfl

@[simp, grind =]
lemma isSpectrallyStable_iff (a b τ : ℝ) (G : ℂ → ℂ) :
    IsSpectrallyStable a b τ G ↔ ∀ z : ℂ, delayCharFun a b τ G z = 0 → z.re < 0 := Iff.rfl

/-- Spectral stability is equivalent to having no characteristic roots in `0 ≤ z.re`. -/
lemma isSpectrallyStable_iff_forall_re_nonneg (a b τ : ℝ) (G : ℂ → ℂ) :
    IsSpectrallyStable a b τ G ↔ ∀ z : ℂ, 0 ≤ z.re → delayCharFun a b τ G z ≠ 0 := by
  simp only [isSpectrallyStable_iff]
  refine ⟨fun h z hz h0 ↦ (h z h0).not_ge hz, fun h z h0 ↦ ?_⟩
  by_contra hlt; exact h z (le_of_not_gt hlt) h0

/-- Existence of an unstable characteristic root in the open right half-plane `0 < z.re`. -/
def HasPosRealRoot (a b τ : ℝ) (G : ℂ → ℂ) : Prop :=
  ∃ z : ℂ, 0 < z.re ∧ delayCharFun a b τ G z = 0

lemma hasPosRealRoot_def (a b τ : ℝ) (G : ℂ → ℂ) :
    HasPosRealRoot a b τ G = (∃ z : ℂ, 0 < z.re ∧ delayCharFun a b τ G z = 0) := rfl

@[simp, grind =]
lemma hasPosRealRoot_iff (a b τ : ℝ) (G : ℂ → ℂ) :
    HasPosRealRoot a b τ G ↔ ∃ z : ℂ, 0 < z.re ∧ delayCharFun a b τ G z = 0 := Iff.rfl

/-- A characteristic root in the open right half-plane refutes spectral stability. -/
lemma HasPosRealRoot.not_isSpectrallyStable {a b τ : ℝ} {G : ℂ → ℂ}
    (h : HasPosRealRoot a b τ G) : ¬ IsSpectrallyStable a b τ G := fun hs ↦
  let ⟨z, hz, h0⟩ := h; hz.not_gt (hs z h0)

/-! ### Small-delay stability and Hurwitz continuation -/

/-- Value of `(delayCharFun a b τ G 0).re` when `G 0 = 1`. -/
lemma re_delayCharFun_zero (a b τ : ℝ) {G : ℂ → ℂ} (hG0 : G 0 = 1) :
    (delayCharFun a b τ G 0).re = τ * (a + b) := by simp [delayCharFun_apply, hG0, mul_add]

/-- Positivity of `(delayCharFun a b τ G 0).re` when `0 ≤ a`, `0 < b`, `0 < τ`, and `G 0 = 1`. -/
lemma re_delayCharFun_zero_pos {a b τ : ℝ} {G : ℂ → ℂ} (ha : 0 ≤ a) (hb : 0 < b) (hτ : 0 < τ)
    (hG0 : G 0 = 1) : 0 < (delayCharFun a b τ G 0).re := by
  rw [re_delayCharFun_zero a b τ hG0]; positivity

/-- Zero is never a characteristic root when `0 ≤ a`, `0 < b`, `0 < τ`, and `G 0 = 1`. -/
theorem delayCharFun_zero_ne_zero {a b τ : ℝ} {G : ℂ → ℂ} (ha : 0 ≤ a) (hb : 0 < b)
    (hτ : 0 < τ) (hG0 : G 0 = 1) : delayCharFun a b τ G 0 ≠ 0 := fun h0 ↦ by
  have hpos := re_delayCharFun_zero_pos ha hb hτ hG0
  rw [h0, Complex.zero_re] at hpos; exact hpos.false

/-- Real and imaginary separation of `delayCharFun a b τ G (Complex.I * ω) = 0`. -/
theorem delayCharFun_mul_I_eq_zero_iff {a b τ : ℝ} {G : ℂ → ℂ} {C S : ℝ → ℝ} {ω : ℝ}
    (hτ : 0 < τ) (hG : G (Complex.I * ω) = (C ω : ℂ) - Complex.I * (S ω : ℂ)) :
    delayCharFun a b τ G (Complex.I * ω) = 0 ↔ a + b * C ω = 0 ∧ ω = τ * b * S ω := by
  rw [delayCharFun_apply, hG, Complex.ext_iff]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.zero_re, Complex.zero_im, zero_mul, one_mul, sub_zero,
    zero_add, add_zero, sub_self, ← Complex.ofReal_mul]
  exact ⟨fun ⟨hre, him⟩ ↦
    ⟨(mul_eq_zero.mp (by linarith : τ * (a + b * C ω) = 0)).resolve_left hτ.ne', by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩

/-- *A priori* norm bound for closed right-half-plane characteristic roots when `‖G‖ ≤ 1` on
`{z : ℂ | 0 ≤ z.re}`. -/
theorem norm_le_of_delayCharFun_eq_zero {a b τ : ℝ} {G : ℂ → ℂ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hτ : 0 ≤ τ) (hG : ∀ z : ℂ, 0 ≤ z.re → ‖G z‖ ≤ 1) {z : ℂ} (hz : 0 ≤ z.re)
    (hroot : delayCharFun a b τ G z = 0) : ‖z‖ ≤ τ * (a + b) := by
  rw [delayCharFun_apply] at hroot
  have hz_eq : z = -((τ : ℂ) * (a : ℂ) + (τ : ℂ) * (b : ℂ) * G z) := by linear_combination hroot
  calc ‖z‖ = ‖(τ : ℂ) * (a : ℂ) + (τ : ℂ) * (b : ℂ) * G z‖ := by conv_lhs => rw [hz_eq, norm_neg]
    _ ≤ ‖(τ : ℂ) * (a : ℂ)‖ + ‖(τ : ℂ) * (b : ℂ) * G z‖ := norm_add_le _ _
    _ = τ * a + (τ * b) * ‖G z‖ := by
        simp [Real.norm_eq_abs, abs_of_nonneg hτ, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ τ * a + (τ * b) * 1 := by gcongr; exact hG z hz
    _ = τ * (a + b) := by ring

/-- **Small-delay spectral stability.** Under `0 ≤ a`, `0 < b`, `G 0 = 1`, and `‖G z - 1‖ ≤ ‖z‖`
on `0 ≤ z.re`, every delay `0 < τ ≤ 1 / b` is spectrally stable. -/
theorem isSpectrallyStable_of_le_inv {a b τ : ℝ} {G : ℂ → ℂ} (ha : 0 ≤ a) (hb : 0 < b)
    (hτ : 0 < τ) (hτ_le : τ ≤ 1 / b) (hG0 : G 0 = 1)
    (hLip : ∀ z : ℂ, 0 ≤ z.re → ‖G z - 1‖ ≤ ‖z‖) : IsSpectrallyStable a b τ G := by
  rw [isSpectrallyStable_iff_forall_re_nonneg]
  intro z hz hroot
  rcases eq_or_ne z 0 with rfl | _
  · exact delayCharFun_zero_ne_zero ha hb hτ hG0 hroot
  have hsplit : z + ((τ * (a + b) : ℝ) : ℂ) = -((τ * b : ℝ) : ℂ) * (G z - 1) := by
    rw [delayCharFun_apply] at hroot; push_cast; linear_combination hroot
  have hshift_pos : 0 < τ * (a + b) := by positivity
  have hsq_lt : ‖z‖ ^ 2 < ‖z + ((τ * (a + b) : ℝ) : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
    nlinarith [mul_nonneg hz hshift_pos.le, sq_pos_of_pos hshift_pos]
  have hlt : ‖z‖ < ‖z + ((τ * (a + b) : ℝ) : ℂ)‖ := by
    nlinarith [norm_nonneg z, norm_nonneg (z + ((τ * (a + b) : ℝ) : ℂ))]
  have hrhs : ‖-((τ * b : ℝ) : ℂ) * (G z - 1)‖ ≤ ‖z‖ := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hτ.le hb.le)]
    calc τ * b * ‖G z - 1‖ ≤ 1 * ‖z‖ :=
          mul_le_mul ((le_div_iff₀ hb).mp hτ_le) (hLip z hz) (norm_nonneg _) zero_le_one
      _ = ‖z‖ := one_mul _
  rw [hsplit] at hlt; exact hlt.not_ge hrhs

/-- Openness of positive delays admitting an open right-half-plane root, via Hurwitz's theorem. -/
lemma eventually_hasPosRealRoot_of_hasPosRealRoot {a b τ₀ : ℝ} {G : ℂ → ℂ} (ha : 0 ≤ a)
    (hb : 0 < b) (hτ₀ : 0 < τ₀) (hdiff : DifferentiableOn ℂ G {z : ℂ | 0 < z.re})
    (hbound : ∀ z : ℂ, 0 ≤ z.re → ‖G z‖ ≤ 1) (hroot : HasPosRealRoot a b τ₀ G) :
    ∀ᶠ τ in 𝓝 τ₀, HasPosRealRoot a b τ G := by
  obtain ⟨z₀, hz₀, hGz₀⟩ := hroot
  set Ω : Set ℂ := {z : ℂ | 0 < z.re}
  have hF_diff : ∀ᶠ τ in 𝓝 τ₀, DifferentiableOn ℂ (delayCharFun a b τ G) Ω :=
    Eventually.of_forall fun τ z hz ↦
      ((differentiableAt_id.add_const _).differentiableWithinAt.add
        ((hdiff z hz).const_mul (τ * b : ℂ))).congr
        (fun w _ ↦ delayCharFun_apply a b τ G w) (delayCharFun_apply a b τ G z)
  have hconv : TendstoLocallyUniformlyOn (fun τ z ↦ delayCharFun a b τ G z)
      (delayCharFun a b τ₀ G) (𝓝 τ₀) Ω := by
    refine TendstoUniformlyOn.tendstoLocallyUniformlyOn (Metric.tendstoUniformlyOn_iff.mpr ?_)
    intro ε hε
    have hM : 0 < a + b + 1 := by positivity
    refine Metric.eventually_nhds_iff.mpr ⟨ε / (a + b + 1), div_pos hε hM, fun {τ} hτ z hz ↦ ?_⟩
    rw [Real.dist_eq] at hτ; rw [dist_eq_norm]
    rw [show delayCharFun a b τ₀ G z - delayCharFun a b τ G z =
        ((τ₀ - τ : ℝ) : ℂ) * ((a : ℂ) + (b : ℂ) * G z) by
      simp only [delayCharFun_apply]; push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    have hfac : ‖(a : ℂ) + (b : ℂ) * G z‖ ≤ a + b := by
      calc ‖(a : ℂ) + (b : ℂ) * G z‖ ≤ ‖(a : ℂ)‖ + ‖(b : ℂ) * G z‖ := norm_add_le _ _
        _ = a + b * ‖G z‖ := by simp [Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb.le]
        _ ≤ a + b * 1 := by gcongr; exact hbound z hz.le
        _ = a + b := by ring
    calc |τ - τ₀| * ‖(a : ℂ) + (b : ℂ) * G z‖ ≤ |τ - τ₀| * (a + b) :=
          mul_le_mul_of_nonneg_left hfac (abs_nonneg _)
      _ < (ε / (a + b + 1)) * (a + b) := by
          rcases eq_or_ne (a + b) 0 with hab | hab
          · linarith
          · exact mul_lt_mul_of_pos_right hτ (lt_of_le_of_ne (by positivity) hab.symm)
      _ ≤ ε := by rw [div_mul_eq_mul_div, div_le_iff₀ hM]; nlinarith [hε.le]
  have hnc : ¬ ∀ z ∈ Ω, delayCharFun a b τ₀ G z = 0 := fun hall ↦ by
    let w : ℂ := ((τ₀ * (a + b) + 1 : ℝ) : ℂ)
    have hwΩ : w ∈ Ω := by simp only [Ω, Set.mem_ofPred_eq, w, Complex.ofReal_re]; positivity
    have hle := norm_le_of_delayCharFun_eq_zero ha hb.le hτ₀.le hbound hwΩ.le (hall w hwΩ)
    have hnorm : ‖w‖ = τ₀ * (a + b) + 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    linarith
  have hhur := TauCeti.hurwitz_eventually_exists_eq_zero
    (isOpen_lt continuous_const Complex.continuous_re) (convex_halfSpace_re_gt 0).isPreconnected
    hF_diff hconv hz₀ hGz₀ hnc one_pos
  exact hhur.mono fun τ ⟨z, hz, h0⟩ ↦ ⟨z, hz.1, h0⟩

private lemma delayCharFun_subseq_root_of_tendsto {a b τlim τbound : ℝ} {G : ℂ → ℂ}
    (ha : 0 ≤ a) (hb : 0 < b) (hcont : ContinuousOn G {z : ℂ | 0 ≤ z.re})
    (hbound : ∀ z : ℂ, 0 ≤ z.re → ‖G z‖ ≤ 1)
    {τseq : ℕ → ℝ} (hτ_nn : ∀ n, 0 ≤ τseq n) (hτ_le : ∀ n, τseq n ≤ τbound)
    (hτ_lim : Tendsto τseq atTop (𝓝 τlim))
    {zseq : ℕ → ℂ} (hz_re : ∀ n, 0 ≤ (zseq n).re)
    (hz_zero : ∀ n, delayCharFun a b (τseq n) G (zseq n) = 0) :
    ∃ z₀ : ℂ, 0 ≤ z₀.re ∧ delayCharFun a b τlim G z₀ = 0 ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n ↦ zseq (φ n)) atTop (𝓝 z₀) := by
  have hz_K : ∀ n : ℕ,
      zseq n ∈ {z : ℂ | 0 ≤ z.re} ∩ closedBall (0 : ℂ) (τbound * (a + b)) := fun n ↦ by
    have h1 := norm_le_of_delayCharFun_eq_zero ha hb.le (hτ_nn n) hbound (hz_re n) (hz_zero n)
    have h2 := h1.trans (mul_le_mul_of_nonneg_right (hτ_le n) (by positivity))
    exact ⟨hz_re n, by simpa [mem_closedBall, dist_zero_right] using h2⟩
  have hK_compact : IsCompact ({z : ℂ | 0 ≤ z.re} ∩ closedBall (0 : ℂ) (τbound * (a + b))) :=
    (isCompact_closedBall (0 : ℂ) (τbound * (a + b))).inter_left
      (isClosed_le continuous_const Complex.continuous_re)
  obtain ⟨z₀, hz₀_K, φ, hφ_mono, hz₀_lim⟩ := hK_compact.tendsto_subseq hz_K
  have hF_cont : ContinuousOn (fun p : ℝ × ℂ ↦ delayCharFun a b p.1 G p.2)
      (univ ×ˢ {z : ℂ | 0 ≤ z.re}) := by
    have hG_comp : ContinuousOn (fun p : ℝ × ℂ ↦ G p.2) (univ ×ˢ {z : ℂ | 0 ≤ z.re}) :=
      hcont.comp continuous_snd.continuousOn (fun _ hp ↦ hp.2)
    refine (continuous_snd.continuousOn.add ?_).add (ContinuousOn.mul ?_ hG_comp)
    · exact (Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul continuousOn_const
    · exact (Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul continuousOn_const
  have hchar_lim : Tendsto (fun n ↦ delayCharFun a b (τseq (φ n)) G (zseq (φ n))) atTop
      (𝓝 (delayCharFun a b τlim G z₀)) :=
    (hF_cont (τlim, z₀) ⟨mem_univ _, hz₀_K.1⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨(hτ_lim.comp hφ_mono.tendsto_atTop).prodMk_nhds hz₀_lim,
        Eventually.of_forall fun n ↦ ⟨mem_univ _, hz_re (φ n)⟩⟩)
  exact ⟨z₀, hz₀_K.1, tendsto_nhds_unique hchar_lim
    (by simpa only [hz_zero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℂ)) atTop _)),
    φ, hφ_mono, hz₀_lim⟩

/-- **Cooke–Grossman / Hurwitz-continuation stability persistence.** If `delayCharFun a b τ G`
has no purely imaginary roots for `τ ∈ [τ₁, τ₂]`, then spectral stability at `τ₁` is equivalent to
spectral stability at `τ₂`. -/
theorem isSpectrallyStable_iff_of_no_imag_roots {a b τ₁ τ₂ : ℝ} {G : ℂ → ℂ} (ha : 0 ≤ a)
    (hb : 0 < b) (hτ₁ : 0 < τ₁) (hτ : τ₁ ≤ τ₂) (hcont : ContinuousOn G {z : ℂ | 0 ≤ z.re})
    (hdiff : DifferentiableOn ℂ G {z : ℂ | 0 < z.re})
    (hbound : ∀ z : ℂ, 0 ≤ z.re → ‖G z‖ ≤ 1)
    (hno : ∀ τ ∈ Icc τ₁ τ₂, ∀ ω : ℝ, delayCharFun a b τ G (Complex.I * ω) ≠ 0) :
    IsSpectrallyStable a b τ₁ G ↔ IsSpectrallyStable a b τ₂ G := by
  let A : Set ℝ := {τ ∈ Icc τ₁ τ₂ | ¬ IsSpectrallyStable a b τ G}
  let B : Set (Icc τ₁ τ₂) := (↑) ⁻¹' A
  have hA_closed : IsClosed A := by
    refine IsSeqClosed.isClosed fun τseq zlim hτseq hlim ↦ ?_
    have hz_mem := isClosed_Icc.mem_of_tendsto hlim (Eventually.of_forall fun n ↦ (hτseq n).1)
    have hroot : ∀ n : ℕ, ∃ z : ℂ, 0 ≤ z.re ∧ delayCharFun a b (τseq n) G z = 0 := fun n ↦ by
      have hnst := (hτseq n).2; rw [isSpectrallyStable_iff_forall_re_nonneg] at hnst
      push Not at hnst; exact hnst
    choose zseq hz_re hz_zero using hroot
    obtain ⟨z₀, hz₀_re, hz₀_eq, _⟩ := delayCharFun_subseq_root_of_tendsto ha hb hcont hbound
      (fun n ↦ (hτ₁.trans_le (hτseq n).1.1).le) (fun n ↦ (hτseq n).1.2) hlim hz_re hz_zero
    refine ⟨hz_mem, ?_⟩
    rw [isSpectrallyStable_iff_forall_re_nonneg]; push Not; exact ⟨z₀, hz₀_re, hz₀_eq⟩
  have hB_open : IsOpen B := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨τ₀, hτ₀_mem⟩ hτ₀_B
    have hnst := hτ₀_B.2; rw [isSpectrallyStable_iff_forall_re_nonneg] at hnst; push Not at hnst
    obtain ⟨z₀, hz₀_re, hz₀_eq⟩ := hnst
    have hz₀_pos : 0 < z₀.re := lt_of_le_of_ne hz₀_re fun hzero ↦ by
      have hzI : z₀ = Complex.I * z₀.im := by apply Complex.ext <;> simp [← hzero]
      exact hno τ₀ hτ₀_mem z₀.im (hzI ▸ hz₀_eq)
    have hev := eventually_hasPosRealRoot_of_hasPosRealRoot ha hb (hτ₁.trans_le hτ₀_mem.1)
      hdiff hbound ⟨z₀, hz₀_pos, hz₀_eq⟩
    exact (continuous_subtype_val.continuousAt.tendsto.eventually hev).mono fun τ hpos ↦
      ⟨τ.2, hpos.not_isSpectrallyStable⟩
  have : PreconnectedSpace (Icc τ₁ τ₂) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  rcases isClopen_iff.mp ⟨hA_closed.preimage continuous_subtype_val, hB_open⟩ with hB | hB
  · have hstab : ∀ τ ∈ Icc τ₁ τ₂, IsSpectrallyStable a b τ G := fun τ hτm ↦ by
      by_contra hnst
      have hm : (⟨τ, hτm⟩ : Icc τ₁ τ₂) ∈ Subtype.val ⁻¹' A := ⟨hτm, hnst⟩
      rw [hB] at hm; exact hm
    exact iff_of_true (hstab τ₁ (left_mem_Icc.mpr hτ)) (hstab τ₂ (right_mem_Icc.mpr hτ))
  · have hm1 : (⟨τ₁, left_mem_Icc.mpr hτ⟩ : Icc τ₁ τ₂) ∈ Subtype.val ⁻¹' A := by
      rw [hB]; exact mem_univ _
    have hm2 : (⟨τ₂, right_mem_Icc.mpr hτ⟩ : Icc τ₁ τ₂) ∈ Subtype.val ⁻¹' A := by
      rw [hB]; exact mem_univ _
    exact ⟨fun h1 ↦ absurd h1 hm1.2, fun h2 ↦ absurd h2 hm2.2⟩

/-- **Stability up to the first imaginary crossing.** Under the small-delay Lipschitz condition,
if no imaginary roots appear on `(0, τ*)`, then every `τ ∈ (0, τ*)` is spectrally stable. -/
theorem isSpectrallyStable_of_lt_critical_delay {a b τStar : ℝ} {G : ℂ → ℂ} (ha : 0 ≤ a)
    (hb : 0 < b) (hG0 : G 0 = 1) (hbound : ∀ z : ℂ, 0 ≤ z.re → ‖G z‖ ≤ 1)
    (hLip : ∀ z : ℂ, 0 ≤ z.re → ‖G z - 1‖ ≤ ‖z‖)
    (hcont : ContinuousOn G {z : ℂ | 0 ≤ z.re}) (hdiff : DifferentiableOn ℂ G {z : ℂ | 0 < z.re})
    (hno : ∀ τ ∈ Ioo 0 τStar, ∀ ω : ℝ, delayCharFun a b τ G (Complex.I * ω) ≠ 0) :
    ∀ τ ∈ Ioo 0 τStar, IsSpectrallyStable a b τ G := fun τ hτ ↦ by
  let τ₁ : ℝ := min τ (1 / b)
  have hτ₁_pos : 0 < τ₁ := lt_min hτ.1 (one_div_pos.mpr hb)
  have hstab₁ := isSpectrallyStable_of_le_inv ha hb hτ₁_pos (min_le_right _ _) hG0 hLip
  exact (isSpectrallyStable_iff_of_no_imag_roots ha hb hτ₁_pos (min_le_left _ _) hcont hdiff
    hbound fun s hs ω ↦ hno s ⟨hτ₁_pos.trans_le hs.1, hs.2.trans_lt hτ.2⟩ ω).mp hstab₁

/-- **Delay-independent spectral stability.** Under the small-delay Lipschitz condition, if no
imaginary roots occur for any `τ > 0`, then `delayCharFun a b τ G` is spectrally stable for
every `τ > 0`. -/
theorem isSpectrallyStable_forall_of_no_imag_roots {a b : ℝ} {G : ℂ → ℂ} (ha : 0 ≤ a)
    (hb : 0 < b) (hG0 : G 0 = 1) (hbound : ∀ z : ℂ, 0 ≤ z.re → ‖G z‖ ≤ 1)
    (hLip : ∀ z : ℂ, 0 ≤ z.re → ‖G z - 1‖ ≤ ‖z‖)
    (hcont : ContinuousOn G {z : ℂ | 0 ≤ z.re}) (hdiff : DifferentiableOn ℂ G {z : ℂ | 0 < z.re})
    (hno : ∀ τ > 0, ∀ ω : ℝ, delayCharFun a b τ G (Complex.I * ω) ≠ 0) :
    ∀ τ > 0, IsSpectrallyStable a b τ G := fun τ hτ ↦
  isSpectrallyStable_of_lt_critical_delay ha hb hG0 hbound hLip hcont hdiff
    (fun s hs ω ↦ hno s hs.1 ω) τ ⟨hτ, lt_add_one τ⟩

/-! ### Holomorphic eigenvalue branch continuation and global instability -/

/-- Complex derivative of `delayCharFun a b τ G` at `Complex.I * ω₀` in terms of `G'`. -/
lemma hasDerivAt_delayCharFun_mul_I {a b τ ω₀ S' C' : ℝ} {G : ℂ → ℂ}
    (hG : HasDerivAt G (-(S' : ℂ) - Complex.I * (C' : ℂ)) (Complex.I * ω₀)) :
    HasDerivAt (delayCharFun a b τ G) (1 - (τ * b : ℂ) * ((S' : ℂ) + Complex.I * (C' : ℂ)))
      (Complex.I * ω₀) := by
  have hsum := ((hasDerivAt_id _).add_const (τ * a : ℂ)).add (hG.const_mul (τ * b : ℂ))
  rw [show (1 : ℂ) + (τ * b : ℂ) * (-(S' : ℂ) - Complex.I * (C' : ℂ)) =
      1 - (τ * b : ℂ) * ((S' : ℂ) + Complex.I * (C' : ℂ)) by ring] at hsum
  exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ delayCharFun_apply a b τ G z)

/-- **Automatic simplicity of imaginary crossings.** Whenever `0 < τ`, `0 < b`, and
`C' = -Im G'(iω₀) ≠ 0`, the characteristic derivative at `Complex.I * ω₀` is nonzero. -/
theorem deriv_delayCharFun_mul_I_ne_zero {a b τ ω₀ S' C' : ℝ} {G : ℂ → ℂ} (hτ : 0 < τ)
    (hb : 0 < b) (hG : HasDerivAt G (-(S' : ℂ) - Complex.I * (C' : ℂ)) (Complex.I * ω₀))
    (hC' : C' ≠ 0) : deriv (delayCharFun a b τ G) (Complex.I * ω₀) ≠ 0 := by
  rw [(hasDerivAt_delayCharFun_mul_I hG).deriv]
  intro h0
  have him := congrArg Complex.im h0
  simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, add_zero,
    mul_zero, one_mul, zero_add, Complex.zero_im, ← Complex.ofReal_mul] at him
  exact (mul_ne_zero (mul_ne_zero hτ.ne' hb.ne') hC') (by linarith)

private lemma hopf_implicit_branch_core {a b τStar ω₀ : ℝ} {G : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hz₀U : Complex.I * ω₀ ∈ U) (hGU : DifferentiableOn ℂ G U)
    (hroot : delayCharFun a b τStar G (Complex.I * ω₀) = 0)
    (hd₀ : deriv (delayCharFun a b τStar G) (Complex.I * ω₀) ≠ 0) :
    let d₀ : ℂ := deriv (delayCharFun a b τStar G) (Complex.I * ω₀)
    ∃ ε > 0, ∃ r₀ > 0, ∃ φ : ℂ → ℂ,
      φ (τStar : ℂ) = Complex.I * ω₀ ∧
      (∀ τ ∈ ball τStar ε,
        φ (τ : ℂ) ∈ ball (Complex.I * ω₀) r₀ ∧ delayCharFun a b τ G (φ (τ : ℂ)) = 0) ∧
      (∀ τ ∈ ball τStar ε, ∀ z ∈ ball (Complex.I * ω₀) r₀,
        delayCharFun a b τ G z = 0 → z = φ (τ : ℂ)) ∧
      HasDerivAt φ (-((a : ℂ) + (b : ℂ) * G (Complex.I * ω₀)) / d₀) (τStar : ℂ) := by
  intro d₀
  set z₀ : ℂ := Complex.I * (ω₀ : ℂ)
  let F : ℂ × ℂ → ℂ := fun p ↦ p.2 + p.1 * (a : ℂ) + p.1 * (b : ℂ) * G p.2
  have hFV : DifferentiableOn ℂ F ((univ : Set ℂ) ×ˢ U) :=
    (differentiable_snd.differentiableOn.add
      (differentiable_fst.differentiableOn.mul_const (a : ℂ))).add
      ((differentiable_fst.differentiableOn.mul_const (b : ℂ)).mul
        (hGU.comp differentiable_snd.differentiableOn (fun _ hp ↦ hp.2)))
  have hF_diff : ∀ᶠ x in 𝓝 ((τStar : ℂ), z₀), DifferentiableAt ℂ F x :=
    Eventually.mono ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hz₀U⟩)
      fun x hx ↦ hFV.differentiableAt ((isOpen_univ.prod hU).mem_nhds hx)
  set g' : ℂ := deriv G z₀
  have hGz₀ : HasDerivAt G g' z₀ := (hGU.differentiableAt (hU.mem_nhds hz₀U)).hasDerivAt
  have hd₀_eq : d₀ = 1 + (τStar : ℂ) * (b : ℂ) * g' :=
    ((((hasDerivAt_id _).add_const (τStar * a : ℂ)).add (hGz₀.const_mul _)).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ delayCharFun_apply a b τStar G z)).deriv
  let L : ℂ × ℂ →L[ℂ] ℂ :=
    ((a : ℂ) + (b : ℂ) * G z₀) • ContinuousLinearMap.fst ℂ ℂ ℂ +
      d₀ • ContinuousLinearMap.snd ℂ ℂ ℂ
  have hF_fderiv : HasFDerivAt F L ((τStar : ℂ), z₀) := by
    have h2 : HasFDerivAt (fun p : ℂ × ℂ ↦ p.1 * (a : ℂ))
        ((a : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ) ((τStar : ℂ), z₀) := by
      simpa [mul_comm, smul_eq_mul] using hasFDerivAt_fst.const_mul (a : ℂ)
    have h3a : HasFDerivAt (fun p : ℂ × ℂ ↦ p.1 * (b : ℂ))
        ((b : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ) ((τStar : ℂ), z₀) := by
      simpa [mul_comm, smul_eq_mul] using hasFDerivAt_fst.const_mul (b : ℂ)
    have h3b : HasFDerivAt (fun p : ℂ × ℂ ↦ G p.2)
        (g' • ContinuousLinearMap.snd ℂ ℂ ℂ) ((τStar : ℂ), z₀) :=
      (hGz₀.hasFDerivAt.comp ((τStar : ℂ), z₀) hasFDerivAt_snd).congr_fderiv
        (ContinuousLinearMap.ext fun p ↦ by simp [smul_eq_mul, mul_comm])
    refine ((hasFDerivAt_snd.add h2).add (h3a.mul h3b)).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun p ↦ by simp [L, hd₀_eq]; ring
  have hL_inr : fderiv ℂ F ((τStar : ℂ), z₀) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ =
      d₀ • ContinuousLinearMap.id ℂ ℂ := by
    rw [hF_fderiv.fderiv]; exact ContinuousLinearMap.ext fun v ↦ by simp [L]
  let e : ℂ ≃L[ℂ] ℂ :=
    { toFun := (d₀ * ·), invFun := (d₀⁻¹ * ·)
      left_inv := inv_mul_cancel_left₀ hd₀, right_inv := mul_inv_cancel_left₀ hd₀
      map_add' := mul_add d₀, map_smul' := fun c x ↦ by simp [smul_eq_mul]; ring
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  obtain ⟨ψ, hψ_an, hψ_self, hψ_eq, hψ_iff⟩ :=
    TauCeti.exists_jointImplicitFunction_of_eventually_differentiableAt hF_diff
      ⟨e, ContinuousLinearMap.ext fun v ↦ by simp [e, hL_inr]⟩
  have hFu : F ((τStar : ℂ), z₀) = 0 := hroot
  rw [hFu] at hψ_an hψ_self hψ_eq hψ_iff; rw [nhds_prod_eq] at hψ_iff
  obtain ⟨S₁, hS₁, S₂, hS₂, hS₁₂⟩ := Filter.mem_prod_iff.mp hψ_iff; rw [nhds_prod_eq] at hS₁
  obtain ⟨U₁, hU₁, U₂, hU₂, hU₁₂⟩ := Filter.mem_prod_iff.mp hS₁
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.mem_nhds_iff.mp hU₁
  obtain ⟨r₀, hr₀, hball₂⟩ := Metric.mem_nhds_iff.mp hU₂
  let φ : ℂ → ℂ := fun w ↦ ψ (w, 0)
  have hφ_self : φ (τStar : ℂ) = z₀ := hψ_self
  have hφ_an : AnalyticAt ℂ φ (τStar : ℂ) :=
    hψ_an.self_of_nhds.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have hφ_eq_ev : ∀ᶠ w in 𝓝 (τStar : ℂ), F (w, φ w) = 0 :=
    ((continuousAt_id : ContinuousAt id (τStar : ℂ)).prodMk
      (continuousAt_const : ContinuousAt (fun _ : ℂ ↦ (0 : ℂ)) (τStar : ℂ))).tendsto.eventually
      hψ_eq
  have hΛ_ball_ev : ∀ᶠ τ : ℝ in 𝓝 τStar, φ (τ : ℂ) ∈ ball z₀ r₀ :=
    (hφ_an.differentiableAt.continuousAt.comp Complex.continuous_ofReal.continuousAt).tendsto
      (by rw [Function.comp_apply, hφ_self]; exact ball_mem_nhds z₀ hr₀)
  have hΛ_eq_ev : ∀ᶠ τ : ℝ in 𝓝 τStar, delayCharFun a b τ G (φ (τ : ℂ)) = 0 :=
    (Complex.continuous_ofReal.continuousAt.tendsto.eventually hφ_eq_ev).mono
      fun τ hτ ↦ by simpa [F, φ] using hτ
  obtain ⟨ε₂, hε₂, hball_ev⟩ := Metric.mem_nhds_iff.mp (hΛ_ball_ev.and hΛ_eq_ev)
  have hφ_hasDeriv := hφ_an.differentiableAt.hasDerivAt
  have hF_fderiv' : HasFDerivAt F L ((τStar : ℂ), φ (τStar : ℂ)) := by rwa [hφ_self]
  have hcomp_deriv : HasDerivAt (fun w : ℂ ↦ F (w, φ w)) (L (1, deriv φ (τStar : ℂ)))
      (τStar : ℂ) := by
    simpa [Function.comp_def] using (hF_fderiv'.comp (τStar : ℂ)
      ((hasFDerivAt_id (τStar : ℂ)).prodMk hφ_hasDeriv.hasFDerivAt)).hasDerivAt
  have hL_zero : L (1, deriv φ (τStar : ℂ)) = 0 := hcomp_deriv.unique
    ((hasDerivAt_const (τStar : ℂ) (0 : ℂ)).congr_of_eventuallyEq hφ_eq_ev)
  have hφ'_eq : deriv φ (τStar : ℂ) = -((a : ℂ) + (b : ℂ) * G z₀) / d₀ := by
    simp [L] at hL_zero; rw [eq_div_iff hd₀]; linear_combination hL_zero
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, r₀, hr₀, φ, hφ_self,
    fun τ hτ ↦ hball_ev (ball_subset_ball (min_le_right _ _) hτ), fun τ hτ z hz hchar ↦ ?_,
    hφ'_eq ▸ hφ_hasDeriv⟩
  have hτ_ball₁ : (τ : ℂ) ∈ ball (τStar : ℂ) ε₁ := by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real]
    simpa [Real.norm_eq_abs, Real.dist_eq] using lt_of_lt_of_le hτ (min_le_left _ _)
  exact ((hS₁₂ (⟨hU₁₂ ⟨hball₁ hτ_ball₁, hball₂ hz⟩, mem_of_mem_nhds hS₂⟩ :
    (((τ : ℂ), z), (0 : ℂ)) ∈ S₁ ×ˢ S₂)).mp hchar).symm

/-- **Holomorphic Hopf eigenvalue branch and transversality.** Near a simple imaginary crossing
`(τ*, iω₀)` (`τ*, ω₀ > 0`), `delayCharFun a b τ G z = 0` is uniquely solved by a smooth branch
`Λ : ℝ → ℂ` with `Λ τ* = iω₀`, exact derivative `Λ'(τ*)`, reciprocal
`(Λ'(τ*))⁻¹ = -(iτ*/ω₀) Δ'(iω₀)`, and crossing-direction equivalence
`0 < (Re Λ)'(τ*) ↔ C'₀ < 0`. -/
theorem exists_hopf_eigenvalue_branch {a b τStar ω₀ : ℝ} {G : ℂ → ℂ} {U : Set ℂ}
    (hb : 0 < b) (hτStar : 0 < τStar) (hω₀ : 0 < ω₀)
    (hU : IsOpen U) (hz₀U : Complex.I * ω₀ ∈ U) (hGU : DifferentiableOn ℂ G U)
    (hroot : delayCharFun a b τStar G (Complex.I * ω₀) = 0)
    (hd₀ : deriv (delayCharFun a b τStar G) (Complex.I * ω₀) ≠ 0) :
    let d₀ : ℂ := deriv (delayCharFun a b τStar G) (Complex.I * ω₀)
    ∃ ε > 0, ∃ r₀ > 0, ∃ Λ : ℝ → ℂ,
      Λ τStar = Complex.I * ω₀ ∧
      (∀ τ ∈ ball τStar ε,
        Λ τ ∈ ball (Complex.I * ω₀) r₀ ∧ delayCharFun a b τ G (Λ τ) = 0) ∧
      (∀ τ ∈ ball τStar ε, ∀ z ∈ ball (Complex.I * ω₀) r₀,
        delayCharFun a b τ G z = 0 → z = Λ τ) ∧
      HasDerivAt Λ (-((a : ℂ) + (b : ℂ) * G (Complex.I * ω₀)) / d₀) τStar ∧
      deriv Λ τStar ≠ 0 ∧
      (deriv Λ τStar)⁻¹ = -(Complex.I * (τStar : ℂ) / (ω₀ : ℂ)) * d₀ ∧
      ∀ C₀ S₀ S'₀ C'₀ : ℝ,
        G (Complex.I * ω₀) = (C₀ : ℂ) - Complex.I * (S₀ : ℂ) →
        HasDerivAt G (-(S'₀ : ℂ) - Complex.I * (C'₀ : ℂ)) (Complex.I * ω₀) →
        S₀ = ω₀ / (τStar * b) ∧ 0 < S₀ ∧
        ((deriv Λ τStar)⁻¹).re = -τStar * C'₀ / S₀ ∧
        (0 < deriv (fun τ ↦ (Λ τ).re) τStar ↔ C'₀ < 0) ∧
        (deriv (fun τ ↦ (Λ τ).re) τStar < 0 ↔ 0 < C'₀) ∧
        (C'₀ < 0 → ∃ δ₁ ∈ Ioo 0 ε,
          (∀ τ ∈ Ioo τStar (τStar + δ₁), 0 < (Λ τ).re) ∧
          (∀ τ ∈ Ioo (τStar - δ₁) τStar, (Λ τ).re < 0)) := by
  intro d₀
  obtain ⟨ε, hε, r₀, hr₀, φ, hφ_self, hφ_in, hφ_uniq, hφ_deriv⟩ :=
    hopf_implicit_branch_core hU hz₀U hGU hroot hd₀
  let Λ : ℝ → ℂ := fun τ ↦ φ (τ : ℂ)
  have hΛ_hasDeriv : HasDerivAt Λ (-((a : ℂ) + (b : ℂ) * G (Complex.I * ω₀)) / d₀) τStar :=
    hφ_deriv.comp_ofReal
  have hΛ_deriv_eq := hΛ_hasDeriv.deriv
  have hnum_eq : -((a : ℂ) + (b : ℂ) * G (Complex.I * ω₀)) =
      Complex.I * (ω₀ : ℂ) / (τStar : ℂ) := by
    rw [delayCharFun_apply] at hroot
    rw [eq_div_iff (Complex.ofReal_ne_zero.mpr hτStar.ne')]; linear_combination -hroot
  have hΛ_deriv_ne : deriv Λ τStar ≠ 0 := by
    rw [hΛ_deriv_eq, hnum_eq]
    exact div_ne_zero (div_ne_zero (mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr hω₀.ne')) (Complex.ofReal_ne_zero.mpr hτStar.ne')) hd₀
  have hΛ_inv : (deriv Λ τStar)⁻¹ = -(Complex.I * (τStar : ℂ) / (ω₀ : ℂ)) * d₀ := by
    rw [hΛ_deriv_eq, hnum_eq, inv_div]
    have hωc : (ω₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω₀.ne'
    have hτc : (τStar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτStar.ne'
    field_simp; rw [← sub_eq_zero]; ring_nf; simp [Complex.I_sq]
  refine ⟨ε, hε, r₀, hr₀, Λ, hφ_self, hφ_in, hφ_uniq, hΛ_hasDeriv, hΛ_deriv_ne, hΛ_inv, ?_⟩
  intro C₀ S₀ S'₀ C'₀ hG_val hG_deriv
  have hCS := (delayCharFun_mul_I_eq_zero_iff (C := fun _ ↦ C₀) (S := fun _ ↦ S₀)
    hτStar hG_val).mp hroot
  have hS₀_eq : S₀ = ω₀ / (τStar * b) := by
    rw [eq_div_iff (mul_ne_zero hτStar.ne' hb.ne')]; linarith [hCS.2]
  have hS₀_pos : 0 < S₀ := by rw [hS₀_eq]; positivity
  have hd₀_val : d₀ = 1 - ((τStar : ℂ) * (b : ℂ)) * ((S'₀ : ℂ) + Complex.I * (C'₀ : ℂ)) :=
    (hasDerivAt_delayCharFun_mul_I hG_deriv).deriv
  have hinv_re : ((deriv Λ τStar)⁻¹).re = -τStar * C'₀ / S₀ := by
    rw [hΛ_inv, hd₀_val, show -(Complex.I * (τStar : ℂ) / (ω₀ : ℂ)) =
        Complex.I * ((-(τStar / ω₀) : ℝ) : ℂ) by push_cast; ring,
      show 1 - ((τStar : ℂ) * (b : ℂ)) * ((S'₀ : ℂ) + Complex.I * (C'₀ : ℂ)) =
        ((1 - τStar * b * S'₀ : ℝ) : ℂ) + Complex.I * ((-(τStar * b * C'₀) : ℝ) : ℂ) by
        push_cast; ring]
    simp only [Complex.mul_re, Complex.add_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.mul_im,
      zero_mul, one_mul, sub_zero, zero_sub, zero_add, add_zero]
    rw [hS₀_eq]; field_simp [hω₀.ne', hτStar.ne', hb.ne']
  have hre_hasDeriv : HasDerivAt (fun τ : ℝ ↦ (Λ τ).re) (deriv Λ τStar).re τStar := by
    simpa [Λ, hΛ_deriv_eq] using hφ_deriv.real_of_complex
  have hre_deriv := hre_hasDeriv.deriv
  have hnormSq_pos := Complex.normSq_pos.mpr hΛ_deriv_ne
  have hpos_iff : 0 < deriv (fun τ ↦ (Λ τ).re) τStar ↔ C'₀ < 0 := by
    rw [hre_deriv, ← div_pos_iff_of_pos_right hnormSq_pos, ← Complex.inv_re, hinv_re,
      div_pos_iff_of_pos_right hS₀_pos]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  have hneg_iff : deriv (fun τ ↦ (Λ τ).re) τStar < 0 ↔ 0 < C'₀ := by
    rw [hre_deriv, ← neg_pos, ← div_pos_iff_of_pos_right hnormSq_pos, neg_div,
      ← Complex.inv_re, hinv_re, show -(-τStar * C'₀ / S₀) = (τStar * C'₀) / S₀ by ring,
      div_pos_iff_of_pos_right hS₀_pos]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  refine ⟨hS₀_eq, hS₀_pos, hinv_re, hpos_iff, hneg_iff, fun hC'₀_neg ↦ ?_⟩
  obtain ⟨η, hη, hball_η⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    ((hasDerivAt_iff_tendsto_slope.mp hre_hasDeriv)
      (Ioi_mem_nhds (hre_deriv ▸ hpos_iff.mpr hC'₀_neg))))
  let δ₁ : ℝ := min (ε / 2) η
  have hzero_re : (φ (τStar : ℂ)).re = 0 := by simp [hφ_self]
  refine ⟨δ₁, ⟨lt_min (half_pos hε) hη, (min_le_left _ _).trans_lt (half_lt_self hε)⟩,
    fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · have hslope := hball_η (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hτ.1)]
      exact (by linarith [hτ.2] : τ - τStar < δ₁).trans_le (min_le_right _ _)) (ne_of_gt hτ.1)
    dsimp only [Λ] at hslope; rw [slope_def_field, hzero_re, sub_zero] at hslope
    exact (div_pos_iff_of_pos_right (sub_pos.mpr hτ.1)).mp hslope
  · have hslope := hball_η (by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hτ.2)]
      exact (by linarith [hτ.1] : -(τ - τStar) < δ₁).trans_le (min_le_right _ _)) (ne_of_lt hτ.2)
    dsimp only [Λ] at hslope
    rw [slope_def_field, hzero_re, sub_zero, mem_Ioi, ← neg_div_neg_eq,
      div_pos_iff_of_pos_right (neg_pos.mpr (sub_neg.mpr hτ.2)), neg_pos] at hslope
    exact hslope

private lemma hopf_local_sign_of_crossing {a b δ τ ω : ℝ} {G : ℂ → ℂ}
    (hb : 0 < b) (hδ : 0 < δ) (hdiff : DifferentiableOn ℂ G {z : ℂ | -δ < z.re})
    (hτ : 0 < τ) (hω : 0 < ω) (hroot : delayCharFun a b τ G (Complex.I * ω) = 0)
    (him : 0 < (deriv G (Complex.I * ω)).im) :
    ∃ δ₁ > 0, ∃ r₀ > 0,
      (∀ t ∈ Ioo τ (τ + δ₁), HasPosRealRoot a b t G) ∧
      (∀ t ∈ Ioo (τ - δ₁) τ, ∀ z ∈ ball (Complex.I * ω) r₀,
        delayCharFun a b t G z = 0 → z.re < 0) := by
  let U : Set ℂ := {z : ℂ | -δ < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hz₀U : Complex.I * ω ∈ U := by
    simp only [U, Set.mem_ofPred_eq, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_self]; linarith
  have hGd := (hdiff.differentiableAt (hU.mem_nhds hz₀U)).hasDerivAt
  let S'₀ : ℝ := -(deriv G (Complex.I * ω)).re
  let C'₀ : ℝ := -(deriv G (Complex.I * ω)).im
  have hG_deriv : HasDerivAt G (-(S'₀ : ℂ) - Complex.I * (C'₀ : ℂ)) (Complex.I * ω) := by
    convert hGd using 1; apply Complex.ext <;> simp [S'₀, C'₀]
  have hC'₀_neg : C'₀ < 0 := by simp [C'₀, him]
  obtain ⟨ε, _, r₀, hr₀, Λ, _, hΛ_in, hΛ_uniq, _, _, _, htrans⟩ :=
    exists_hopf_eigenvalue_branch hb hτ hω hU hz₀U hdiff hroot
      (deriv_delayCharFun_mul_I_ne_zero hτ hb hG_deriv hC'₀_neg.ne)
  obtain ⟨_, _, _, _, _, hsign⟩ := htrans (G (Complex.I * ω)).re (-(G (Complex.I * ω)).im) S'₀ C'₀
    (by apply Complex.ext <;> simp) hG_deriv
  obtain ⟨δ₁, hδ₁_mem, hpos, hneg⟩ := hsign hC'₀_neg
  refine ⟨δ₁, hδ₁_mem.1, r₀, hr₀, fun t ht ↦ ?_, fun t ht z hz hchar ↦ ?_⟩
  · have ht_ball : t ∈ ball τ ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
      exact (sub_lt_iff_lt_add'.mpr ht.2).trans hδ₁_mem.2
    exact ⟨Λ t, hpos t ht, (hΛ_in t ht_ball).2⟩
  · have ht_ball : t ∈ ball τ ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
      exact (by linarith [ht.1] : -(t - τ) < δ₁).trans hδ₁_mem.2
    rw [hΛ_uniq t ht_ball z hz hchar]; exact hneg t ht

/-- **Global instability persistence.** If `G` is holomorphic on `{z : ℂ | -δ < z.re}`, satisfies
Schwarz symmetry `G (star z) = star (G z)`, `G 0 = 1`, `‖G z‖ ≤ 1` for `0 ≤ z.re`, crosses the
imaginary axis at `(τ*, iω₀)` (`τ*, ω₀ > 0`) with `0 < (deriv G (iω₀)).im`, and every
positive-frequency crossing `(τ, iω)` (`τ, ω > 0`) satisfies `0 < (deriv G (iω)).im`, then
`delayCharFun a b τ G` has an open right-half-plane root for every `τ > τ*`. -/
theorem hasPosRealRoot_of_gt_of_all_crossings_neg {a b δ τStar ω₀ : ℝ} {G : ℂ → ℂ}
    (ha : 0 ≤ a) (hb : 0 < b) (hδ : 0 < δ)
    (hdiff : DifferentiableOn ℂ G {z : ℂ | -δ < z.re})
    (hG0 : G 0 = 1) (hbound : ∀ z : ℂ, 0 ≤ z.re → ‖G z‖ ≤ 1)
    (hconj : ∀ z : ℂ, -δ < z.re → G (star z) = star (G z))
    (hτStar : 0 < τStar) (hω₀ : 0 < ω₀)
    (hroot : delayCharFun a b τStar G (Complex.I * ω₀) = 0)
    (hcross₀ : 0 < (deriv G (Complex.I * ω₀)).im)
    (hcross : ∀ τ : ℝ, 0 < τ → ∀ ω : ℝ, 0 < ω →
      delayCharFun a b τ G (Complex.I * ω) = 0 → 0 < (deriv G (Complex.I * ω)).im) :
    ∀ τ > τStar, HasPosRealRoot a b τ G := by
  by_contra hcon; push Not at hcon
  obtain ⟨τ₁, hτ₁_gt, hτ₁_not⟩ := hcon
  obtain ⟨δ₀, hδ₀_pos, _, _, hpos₀, _⟩ :=
    hopf_local_sign_of_crossing hb hδ hdiff hτStar hω₀ hroot hcross₀
  let S : Set ℝ := {τ : ℝ | τStar < τ ∧ ¬ HasPosRealRoot a b τ G}
  have hS_ne : S.Nonempty := ⟨τ₁, hτ₁_gt, hτ₁_not⟩
  have hS_lb : ∀ τ ∈ S, τStar + δ₀ ≤ τ := fun τ hτ ↦ by
    by_contra hlt; exact hτ.2 (hpos₀ τ ⟨hτ.1, lt_of_not_ge hlt⟩)
  let τc : ℝ := sInf S
  have hτc_gt : τStar < τc := by linarith [le_csInf hS_ne hS_lb]
  have hτc_pos : 0 < τc := hτStar.trans hτc_gt
  have hbefore : ∀ τ ∈ Ioo τStar τc, HasPosRealRoot a b τ G := fun τ hτ ↦ by
    by_contra hnot; exact hτ.2.not_ge (csInf_le ⟨τStar + δ₀, hS_lb⟩ ⟨hτ.1, hnot⟩)
  have hτc_not : ¬ HasPosRealRoot a b τc G := fun hroot_c ↦ by
    obtain ⟨η, hη, hball_η⟩ := Metric.mem_nhds_iff.mp
      (eventually_hasPosRealRoot_of_hasPosRealRoot ha hb hτc_pos
        (hdiff.mono fun z hz ↦ lt_trans (neg_lt_zero.mpr hδ) hz) hbound hroot_c)
    obtain ⟨τ, hτ_S, hτ_lt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right τc hη)
    exact hτ_S.2 (hball_η (by
      rw [Metric.mem_ball, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (csInf_le ⟨τStar + δ₀, hS_lb⟩ hτ_S))]
      linarith))
  let step : ℝ := min (τc - τStar) 1
  have hstep_pos : 0 < step := lt_min (sub_pos.mpr hτc_gt) zero_lt_one
  let τseq : ℕ → ℝ := fun n ↦ τc - step / (n + 2 : ℝ)
  have hτseq_mem : ∀ n : ℕ, τseq n ∈ Ioo τStar τc := fun n ↦ by
    have hn2 : (1 : ℝ) < n + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨by dsimp only [τseq]; linarith [min_le_left (τc - τStar) 1, div_lt_self hstep_pos hn2],
      by dsimp only [τseq]; linarith [show 0 < step / (n + 2 : ℝ) by positivity]⟩
  have hτseq_lim : Tendsto τseq atTop (𝓝 τc) := by
    have hinv : Tendsto (fun n : ℕ ↦ step / (n + 2 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [τseq] using tendsto_const_nhds.sub hinv
  choose zseq hz_pos hz_zero using fun n ↦ hbefore (τseq n) (hτseq_mem n)
  obtain ⟨zc, hzc_re_ge, hzc_root, φ, hφ_mono, hzc_lim⟩ :=
    delayCharFun_subseq_root_of_tendsto ha hb
      (hdiff.continuousOn.mono fun z hz ↦ lt_of_lt_of_le (neg_lt_zero.mpr hδ) hz) hbound
      (fun n ↦ (hτStar.trans (hτseq_mem n).1).le) (fun n ↦ (hτseq_mem n).2.le)
      hτseq_lim (fun n ↦ (hz_pos n).le) hz_zero
  have hzc_re : zc.re = 0 := le_antisymm
    (by by_contra hgt; exact hτc_not ⟨zc, lt_of_not_ge hgt, hzc_root⟩) hzc_re_ge
  have hzc_im_ne : zc.im ≠ 0 := fun him0 ↦ by
    have hzc0 : zc = 0 := Complex.ext (by simp [hzc_re]) (by simp [him0])
    rw [hzc0] at hzc_root; exact delayCharFun_zero_ne_zero ha hb hτc_pos hG0 hzc_root
  have hcross_sign : ∃ ω₁ : ℝ, 0 < ω₁ ∧ ∃ z'seq : ℕ → ℂ,
      delayCharFun a b τc G (Complex.I * (ω₁ : ℂ)) = 0 ∧
      Tendsto z'seq atTop (𝓝 (Complex.I * (ω₁ : ℂ))) ∧
      (∀ n, 0 < (z'seq n).re ∧ delayCharFun a b (τseq (φ n)) G (z'seq n) = 0) := by
    rcases lt_or_gt_of_ne hzc_im_ne with him_neg | him_pos
    · have hstar_zc : star zc = Complex.I * ((-zc.im : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [hzc_re]
      refine ⟨-zc.im, neg_pos.mpr him_neg, fun n ↦ star (zseq (φ n)), ?_,
        by simpa only [hstar_zc, Function.comp_def] using
          continuous_star.continuousAt.tendsto.comp hzc_lim,
        fun n ↦ ⟨by simpa [Complex.star_def] using hz_pos (φ n), ?_⟩⟩
      · rw [← hstar_zc, delayCharFun_star (hconj zc (by linarith [hzc_re])), hzc_root, star_zero]
      · rw [delayCharFun_star (hconj _ (by linarith [hz_pos (φ n)])), hz_zero (φ n), star_zero]
    · have hzcI : zc = Complex.I * (zc.im : ℂ) := by apply Complex.ext <;> simp [hzc_re]
      exact ⟨zc.im, him_pos, fun n ↦ zseq (φ n), by simpa only [← hzcI] using hzc_root,
        by simpa only [← hzcI] using hzc_lim, fun n ↦ ⟨hz_pos (φ n), hz_zero (φ n)⟩⟩
  obtain ⟨ω₁, hω₁_pos, z'seq, hω₁_root, hz'seq_lim, hz'seq_prop⟩ := hcross_sign
  obtain ⟨δ₁, hδ₁_pos, r₀, hr₀_pos, _, hneg_branch⟩ :=
    hopf_local_sign_of_crossing hb hδ hdiff hτc_pos hω₁_pos hω₁_root
      (hcross τc hτc_pos ω₁ hω₁_pos hω₁_root)
  obtain ⟨n, hn_τ, hn_z⟩ := ((((hτseq_lim.comp hφ_mono.tendsto_atTop).eventually
    (Ioi_mem_nhds (sub_lt_self τc hδ₁_pos))).and
    (Eventually.of_forall fun n ↦ (hτseq_mem (φ n)).2)).and
    (hz'seq_lim (ball_mem_nhds _ hr₀_pos))).exists
  exact (hz'seq_prop n).1.not_gt
    (hneg_branch (τseq (φ n)) hn_τ (z'seq n) hn_z (hz'seq_prop n).2)

/-! ### Concrete under standard Lean axioms positive and sharpness witnesses -/

private lemma cexp_neg_I_mul (ω : ℝ) :
    Complex.exp (-(Complex.I * (ω : ℂ))) = (Real.cos ω : ℂ) - Complex.I * (Real.sin ω : ℂ) := by
  rw [show -(Complex.I * (ω : ℂ)) = ((-ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  simp [sub_eq_add_neg, mul_comm]

/-- The discrete-delay kernel $G(z) = e^{-z}$ satisfies `‖exp (-z) - 1‖ ≤ ‖z‖` on `0 ≤ z.re`. -/
lemma norm_cexp_neg_sub_one_le {z : ℂ} (hz : 0 ≤ z.re) : ‖Complex.exp (-z) - 1‖ ≤ ‖z‖ := by
  have hbound : ∀ w ∈ {w : ℂ | 0 ≤ w.re}, ‖deriv (fun u : ℂ ↦ Complex.exp (-u)) w‖ ≤ 1 :=
    fun w (hw : 0 ≤ w.re) ↦ by
      have hd : HasDerivAt (fun u : ℂ ↦ Complex.exp (-u)) (-Complex.exp (-w)) w := by
        simpa using (hasDerivAt_id w).neg.cexp
      rw [hd.deriv, norm_neg, Complex.norm_exp, Complex.neg_re]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw)
  simpa using (convex_halfSpace_re_ge 0).norm_image_sub_le_of_norm_deriv_le
    (fun _ _ ↦ (differentiable_id.neg.cexp).differentiableAt) hbound
    (by simp : (0 : ℂ) ∈ {w : ℂ | 0 ≤ w.re}) hz

/-- **Positive witness (discrete delay `G(z) = exp (-z)` at `a = 0, b = 1`).** For all
`0 < τ < π / 2`, `z + τ * exp (-z)` is spectrally stable. -/
theorem isSpectrallyStable_exp_neg_of_lt_pi_div_two :
    ∀ τ ∈ Ioo 0 (Real.pi / 2), IsSpectrallyStable 0 1 τ (fun z ↦ Complex.exp (-z)) := by
  refine isSpectrallyStable_of_lt_critical_delay le_rfl one_pos (by simp)
    (fun z hz ↦ by
      rw [Complex.norm_exp, Complex.neg_re]; exact Real.exp_le_one_iff.mpr (by linarith))
    (fun _ hz ↦ norm_cexp_neg_sub_one_le hz)
    (by fun_prop : Continuous fun z : ℂ ↦ Complex.exp (-z)).continuousOn
    (by fun_prop : Differentiable ℂ fun z : ℂ ↦ Complex.exp (-z)).differentiableOn ?_
  intro τ hτ ω hroot
  have hCS := (delayCharFun_mul_I_eq_zero_iff (a := 0) (b := 1) hτ.1 (cexp_neg_I_mul ω)).mp hroot
  rw [zero_add, one_mul, mul_one] at hCS
  have hω_ne : ω ≠ 0 := fun h0 ↦ by rw [h0, Real.cos_zero] at hCS; exact one_ne_zero hCS.1
  have habs_cs : Real.cos |ω| = 0 ∧ |ω| = τ * Real.sin |ω| := by
    rcases lt_or_gt_of_ne hω_ne with hneg | hpos
    · rw [abs_of_neg hneg, Real.cos_neg, Real.sin_neg]; exact ⟨hCS.1, by linarith [hCS.2]⟩
    · rw [abs_of_pos hpos]; exact hCS
  have hge : Real.pi / 2 ≤ |ω| := by
    by_contra hlt
    have hcos_pos := Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_pos.mpr hω_ne], lt_of_not_ge hlt⟩
    linarith [habs_cs.1]
  linarith [hτ.2, show |ω| ≤ τ by nlinarith [Real.sin_le_one |ω|, hτ.1, habs_cs.2]]

/-- **Sharpness witness (discrete delay `G(z) = exp (-z)` at `a = 0, b = 1`).** For all
`τ > π / 2`, `z + τ * exp (-z)` has an open right-half-plane root and fails spectral stability. -/
theorem hasPosRealRoot_exp_neg_of_pi_div_two_lt :
    ∀ τ > Real.pi / 2, HasPosRealRoot 0 1 τ (fun z ↦ Complex.exp (-z)) := by
  have hderiv_im : ∀ ω : ℝ,
      (deriv (fun z : ℂ ↦ Complex.exp (-z)) (Complex.I * (ω : ℂ))).im = Real.sin ω := fun ω ↦ by
    have hd : HasDerivAt (fun z : ℂ ↦ Complex.exp (-z)) (-Complex.exp (-(Complex.I * (ω : ℂ))))
        (Complex.I * (ω : ℂ)) := by simpa using (hasDerivAt_id (Complex.I * (ω : ℂ))).neg.cexp
    rw [hd.deriv, Complex.neg_im, cexp_neg_I_mul ω]
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re]; ring
  have hroot₀ : delayCharFun 0 1 (Real.pi / 2) (fun z ↦ Complex.exp (-z))
      (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = 0 := by
    rw [delayCharFun_apply, cexp_neg_I_mul (Real.pi / 2), Real.cos_pi_div_two,
      Real.sin_pi_div_two]; push_cast; ring
  refine hasPosRealRoot_of_gt_of_all_crossings_neg le_rfl one_pos zero_lt_one
    (by fun_prop : Differentiable ℂ fun z : ℂ ↦ Complex.exp (-z)).differentiableOn (by simp)
    (fun z hz ↦ by
      rw [Complex.norm_exp, Complex.neg_re]; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz))
    (fun z _ ↦ by simp [← Complex.exp_conj]) Real.pi_div_two_pos Real.pi_div_two_pos hroot₀
    (by rw [hderiv_im, Real.sin_pi_div_two]; exact zero_lt_one) ?_
  intro τ hτ ω hω hroot
  have hCS := (delayCharFun_mul_I_eq_zero_iff (a := 0) (b := 1) hτ (cexp_neg_I_mul ω)).mp hroot
  rw [hderiv_im]; nlinarith [hCS.2]

/-- **Global stability witness (weak exponential kernel `G(z) = 1 / (z + 1)`).** For every
`a ≥ 0`, `b > 0`, and `τ > 0`, `delayCharFun a b τ (fun z ↦ 1 / (z + 1))` has no imaginary-axis
roots and is spectrally stable. -/
theorem isSpectrallyStable_inv_add_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    ∀ τ > 0, IsSpectrallyStable a b τ (fun z : ℂ ↦ 1 / (z + 1)) := by
  have hne : ∀ z : ℂ, 0 ≤ z.re → z + 1 ≠ 0 := fun z hz h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre; linarith
  have hge1 : ∀ z : ℂ, 0 ≤ z.re → 1 ≤ ‖z + 1‖ := fun z hz ↦
    (by simp [hz] : 1 ≤ (z + 1).re).trans (Complex.re_le_norm (z + 1))
  refine isSpectrallyStable_forall_of_no_imag_roots ha hb (by simp)
    (fun z hz ↦ by rw [one_div, norm_inv]; exact inv_le_one_of_one_le₀ (hge1 z hz))
    (fun z hz ↦ by
      rw [show 1 / (z + 1) - 1 = -z / (z + 1) by field_simp [hne z hz]; ring, norm_div, norm_neg]
      exact div_le_self (norm_nonneg z) (hge1 z hz))
    (fun z hz ↦ (continuousAt_const.div (continuousAt_id.add continuousAt_const)
      (hne z hz)).continuousWithinAt)
    (fun z hz ↦ ((differentiableAt_const (1 : ℂ)).div (differentiableAt_id.add
      (differentiableAt_const (1 : ℂ))) (hne z hz.le)).differentiableWithinAt) fun τ hτ ω hroot ↦ ?_
  let C : ℝ → ℝ := fun t ↦ 1 / (1 + t ^ 2); let S : ℝ → ℝ := fun t ↦ t / (1 + t ^ 2)
  have hG_val : (1 : ℂ) / (Complex.I * ω + 1) = (C ω : ℂ) - Complex.I * (S ω : ℂ) := by
    have hdenom : (1 + (ω : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (by positivity : (1 + ω ^ 2 : ℝ) ≠ 0)
    rw [div_eq_iff (hne _ (by simp))]; dsimp only [C, S]; push_cast; field_simp; ring_nf
    simp [Complex.I_sq]
  linarith [(delayCharFun_mul_I_eq_zero_iff hτ hG_val).mp hroot |>.1,
    mul_pos hb (show 0 < C ω by dsimp only [C]; positivity)]

end Dynamics
