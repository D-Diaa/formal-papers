module

public import PaperLib.Analysis.Complex.SchottkyPrime
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import TauCeti.Analysis.Complex.Annulus.RealBoundaryKernel

import Mathlib.Analysis.Calculus.ParametricCircleIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Modified Schwarz Integral on Concentric Annuli

This module develops the modified Schwarz (Villat) integral formula for holomorphic functions on a
concentric annulus $D_\rho = \{\zeta \in \mathbb{C} : |\rho| < |\zeta| < 1\}$ ($0 < |\rho| < 1$)
with prescribed imaginary parts $\Psi_0, \Psi_1 : \mathbb{C} \to \mathbb{R}$ on the outer unit
circle $|\zeta'| = 1$ and inner circle $|\zeta'| = |\rho|$:

1. **Compatibility offset (`Complex.annulusCompatibilityOffset`)**:
   the real shift $d_1 = \mathrm{avg}_{C_0} \Psi_0 - \mathrm{avg}_{C_\rho} \Psi_1$ ensuring
   $\oint_{C_0} \Psi_0(\zeta')\,\frac{d\zeta'}{\zeta'}
   = \oint_{C_\rho} (\Psi_1(\zeta') + d_1)\,\frac{d\zeta'}{\zeta'}$.
2. **Outer and inner Schwarz kernels (`Complex.annulusSchwarzKernelOuter`,
   `Complex.annulusSchwarzKernelInner`)**:
   the boundary kernels $2 K_\rho(\zeta, \zeta') - 1$ (on $|\zeta'| = 1$) and
   $2 K_\rho(\zeta, \zeta')$ (on $|\zeta'| = |\rho|$), together with their identification with
   Crowdy's reflected-kernel difference
   $K_\rho(\zeta, \zeta') - K_\rho(\zeta^{-1}, \overline{\zeta'})$.
3. **Modified Schwarz integral (`Complex.annulusSchwarzIntegral`)**:
   definition, exact evaluation on constant boundary data, holomorphy on the open annulus
   $D_\rho$, uniqueness up to an additive real constant via
   `TauCeti.Complex.exists_eq_ofReal_of_im_eq_zero_on_annulus_boundary`, and degeneration to the
   unit-disc Schwarz integral as $\rho \to 0$.

## Main declarations

* `Complex.annulusCompatibilityOffset`, `Complex.annulusCompatibilityOffset_def`,
  `Complex.annulusCompatibilityOffset_const`, `Complex.annulusCompatibility_iff`:
  single-valuedness compatibility constant and characterization.
* `Complex.annulusSchwarzKernelOuter`, `Complex.annulusSchwarzKernelOuter_def`,
  `Complex.annulusSchwarzKernelOuter_zero`,
  `Complex.annulusSchwarzKernelInner`, `Complex.annulusSchwarzKernelInner_def`,
  `Complex.annulusSchwarzKernelInner_zero`: boundary Schwarz kernels and $\rho = 0$ limits.
* `Complex.annulusPrimeKernel_sub_inv_conj_of_norm_eq_one`,
  `Complex.annulusPrimeKernel_sub_inv_conj_of_norm_eq`:
  Crowdy reflected-kernel identities on the outer and inner circles.
* `Complex.annulusSchwarzIntegral`, `Complex.annulusSchwarzIntegral_def`,
  `Complex.annulusSchwarzIntegral_const`: modified Schwarz integral and evaluation on constants.
* `Complex.differentiableOn_annulusSchwarzIntegral`,
  `Complex.exists_eq_add_ofReal_of_annulusBoundary_im_eq`: holomorphy on $D_\rho$ and uniqueness
  up to an additive real constant.
* `Complex.tendsto_annulusSchwarzIntegral_zero`: unit-disc limit as $\rho \to 0$.
* `Complex.annulusSchwarzIntegral_zero_witness`, `Complex.annulusSchwarzIntegral_const_witness`:
  non-vacuity witnesses.
-/

@[expose] public section

namespace Complex

open Filter Metric Real Set Topology MeasureTheory
open scoped Interval

section Definitions

/-- The unique real compatibility constant $d_1$ making
$\oint_{C_0} \Psi_0(\zeta')\,\frac{d\zeta'}{\zeta'} =
\oint_{C_\rho} (\Psi_1(\zeta') + d_1)\,\frac{d\zeta'}{\zeta'}$. -/
noncomputable def annulusCompatibilityOffset (Ψ₀ Ψ₁ : ℂ → ℝ) (ρ : ℝ) : ℝ :=
  Real.circleAverage Ψ₀ 0 1 - Real.circleAverage Ψ₁ 0 ρ

/-- The defining formula for `annulusCompatibilityOffset`. -/
theorem annulusCompatibilityOffset_def (Ψ₀ Ψ₁ : ℂ → ℝ) (ρ : ℝ) :
    annulusCompatibilityOffset Ψ₀ Ψ₁ ρ =
      Real.circleAverage Ψ₀ 0 1 - Real.circleAverage Ψ₁ 0 ρ := rfl

/-- On constant boundary data, `annulusCompatibilityOffset` equals `c₀ - c₁`. -/
@[simp]
theorem annulusCompatibilityOffset_const (c₀ c₁ ρ : ℝ) :
    annulusCompatibilityOffset (fun _ ↦ c₀) (fun _ ↦ c₁) ρ = c₀ - c₁ := by
  rw [annulusCompatibilityOffset_def, Real.circleAverage_const, Real.circleAverage_const]

/-- The outer boundary Schwarz kernel $2 K_\rho(\zeta, \zeta') - 1$. -/
noncomputable def annulusSchwarzKernelOuter (ρ : ℝ) (ζ ζ' : ℂ) : ℂ :=
  2 * annulusPrimeKernel ρ ζ ζ' - 1

/-- The defining formula for `annulusSchwarzKernelOuter`. -/
theorem annulusSchwarzKernelOuter_def (ρ : ℝ) (ζ ζ' : ℂ) :
    annulusSchwarzKernelOuter ρ ζ ζ' = 2 * annulusPrimeKernel ρ ζ ζ' - 1 := rfl

/-- At `ρ = 0` with `ζ' ≠ 0` and `ζ ≠ ζ'`, `annulusSchwarzKernelOuter 0 ζ ζ'` reduces to the
classical unit-disc Schwarz kernel `(ζ' + ζ) / (ζ' - ζ)`. -/
@[simp]
theorem annulusSchwarzKernelOuter_zero {ζ ζ' : ℂ} (hζ' : ζ' ≠ 0) (hζζ' : ζ ≠ ζ') :
    annulusSchwarzKernelOuter 0 ζ ζ' = (ζ' + ζ) / (ζ' - ζ) := by
  rw [annulusSchwarzKernelOuter_def, annulusPrimeKernel_zero hζ']
  have h1 : ζ' - ζ ≠ 0 := sub_ne_zero.2 hζζ'.symm
  have h2 : ζ - ζ' ≠ 0 := sub_ne_zero.2 hζζ'
  field_simp; ring

/-- The inner boundary Schwarz kernel $2 K_\rho(\zeta, \zeta')$. -/
noncomputable def annulusSchwarzKernelInner (ρ : ℝ) (ζ ζ' : ℂ) : ℂ :=
  2 * annulusPrimeKernel ρ ζ ζ'

/-- The defining formula for `annulusSchwarzKernelInner`. -/
theorem annulusSchwarzKernelInner_def (ρ : ℝ) (ζ ζ' : ℂ) :
    annulusSchwarzKernelInner ρ ζ ζ' = 2 * annulusPrimeKernel ρ ζ ζ' := rfl

/-- At `ρ = 0` and `ζ' ≠ 0`, `annulusSchwarzKernelInner 0 ζ ζ'` reduces to
`-2 * ζ' / (ζ - ζ')`. -/
@[simp]
theorem annulusSchwarzKernelInner_zero {ζ ζ' : ℂ} (hζ' : ζ' ≠ 0) :
    annulusSchwarzKernelInner 0 ζ ζ' = -2 * ζ' / (ζ - ζ') := by
  rw [annulusSchwarzKernelInner_def, annulusPrimeKernel_zero hζ']; ring

/-- The modified Schwarz integral on the concentric annulus $D_\rho$ with imaginary-part boundary
data $\Psi_0$ on $|\zeta'| = 1$, $\Psi_1$ on $|\zeta'| = |\rho|$, and real constant $D$. -/
noncomputable def annulusSchwarzIntegral (Ψ₀ Ψ₁ : ℂ → ℝ) (D ρ : ℝ) (ζ : ℂ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) *
      (∮ ζ' in C(0, 1), (Ψ₀ ζ' : ℂ) * annulusSchwarzKernelOuter ρ ζ ζ' / ζ') -
    (1 / (2 * Real.pi : ℂ)) *
      (∮ ζ' in C(0, ρ),
        ((Ψ₁ ζ' + annulusCompatibilityOffset Ψ₀ Ψ₁ ρ : ℝ) : ℂ) *
          annulusSchwarzKernelInner ρ ζ ζ' / ζ') +
    (D : ℂ)

/-- The defining formula for `annulusSchwarzIntegral`. -/
theorem annulusSchwarzIntegral_def (Ψ₀ Ψ₁ : ℂ → ℝ) (D ρ : ℝ) (ζ : ℂ) :
    annulusSchwarzIntegral Ψ₀ Ψ₁ D ρ ζ =
      (1 / (2 * Real.pi : ℂ)) *
          (∮ ζ' in C(0, 1), (Ψ₀ ζ' : ℂ) * annulusSchwarzKernelOuter ρ ζ ζ' / ζ') -
        (1 / (2 * Real.pi : ℂ)) *
          (∮ ζ' in C(0, ρ),
            ((Ψ₁ ζ' + annulusCompatibilityOffset Ψ₀ Ψ₁ ρ : ℝ) : ℂ) *
              annulusSchwarzKernelInner ρ ζ ζ' / ζ') +
        (D : ℂ) := rfl

end Definitions

section Compatibility

private lemma circleIntegral_ofReal_div_id {f : ℂ → ℝ} {r : ℝ} (hr : r ≠ 0) :
    (∮ ζ in C(0, r), (f ζ : ℂ) / ζ) =
      (2 * Real.pi : ℂ) * Complex.I * ((Real.circleAverage f 0 r : ℝ) : ℂ) := by
  have h := Real.circleAverage_eq_circleIntegral (f := fun z : ℂ ↦ (f z : ℂ)) (c := 0) (R := r) hr
  have havg : Real.circleAverage (fun z : ℂ ↦ (f z : ℂ)) 0 r =
      ((Real.circleAverage f 0 r : ℝ) : ℂ) := by
    rw [Real.circleAverage_def, Real.circleAverage_def, Complex.real_smul, smul_eq_mul,
      intervalIntegral.integral_ofReal, Complex.ofReal_mul, Complex.ofReal_inv]
  rw [havg] at h
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hmul := congrArg ((2 * Real.pi * Complex.I : ℂ) * ·) h.symm
  simp only [sub_zero, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ h2pi, one_mul] at hmul
  simpa [div_eq_mul_inv, mul_comm, mul_assoc] using hmul

/-- Single-valuedness compatibility condition: for `ρ ≠ 0` and circle-integrable real boundary
data `Ψ₁` on `C(0, ρ)` (with arbitrary real `Ψ₀` on `C(0, 1)`), the contour integrals of
`Ψ₀ / ζ` and `(Ψ₁ + d) / ζ` match if and only if `d = annulusCompatibilityOffset Ψ₀ Ψ₁ ρ`. -/
theorem annulusCompatibility_iff {Ψ₀ Ψ₁ : ℂ → ℝ} {ρ : ℝ} (hρ : ρ ≠ 0)
    (h₁ : CircleIntegrable Ψ₁ 0 ρ) (d : ℝ) :
    (∮ ζ in C(0, 1), (Ψ₀ ζ : ℂ) / ζ =
        ∮ ζ in C(0, ρ), ((Ψ₁ ζ + d : ℝ) : ℂ) / ζ) ↔
      d = annulusCompatibilityOffset Ψ₀ Ψ₁ ρ := by
  rw [circleIntegral_ofReal_div_id one_ne_zero, circleIntegral_ofReal_div_id hρ,
    Real.circleAverage_fun_add h₁ (circleIntegrable_const d 0 ρ), Real.circleAverage_const]
  have h2piI : (2 * Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  refine ⟨fun h ↦ ?_, fun hd ↦ by rw [hd, annulusCompatibilityOffset_def]; congr 1; push_cast; ring⟩
  have hr := congrArg Complex.re (mul_left_cancel₀ h2piI h)
  simp only [Complex.ofReal_re] at hr
  rw [annulusCompatibilityOffset_def]; linarith

end Compatibility

section ReflectedKernels

private lemma star_eq_inv_of_norm_eq_one' {ζ : ℂ} (hζ : ‖ζ‖ = 1) : star ζ = ζ⁻¹ :=
  eq_inv_of_mul_eq_one_right <| by
    change ζ * (starRingEnd ℂ) ζ = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]; simp

private lemma star_eq_sq_mul_inv_of_norm_eq' {ρ : ℝ} {ζ : ℂ} (hζ : ‖ζ‖ = |ρ|)
    (hζ₀ : ζ ≠ 0) : star ζ = (ρ : ℂ) ^ 2 * ζ⁻¹ := by
  have hmul : ζ * star ζ = (ρ : ℂ) ^ 2 := by
    change ζ * (starRingEnd ℂ) ζ = (ρ : ℂ) ^ 2
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ, sq_abs]; push_cast; rfl
  exact (eq_div_of_mul_eq hζ₀ (by linear_combination hmul)).trans (div_eq_mul_inv _ _)

/-- Crowdy's reflected-kernel identity on the outer circle `‖ζ'‖ = 1`:
`K_ρ(ζ, ζ') - K_ρ(ζ⁻¹, star ζ') = 2 K_ρ(ζ, ζ') - 1 = annulusSchwarzKernelOuter ρ ζ ζ'`. -/
theorem annulusPrimeKernel_sub_inv_conj_of_norm_eq_one (ρ : ℝ) {ζ ζ' : ℂ} (hζ : ζ ≠ 0)
    (hζ' : ‖ζ'‖ = 1) (hζζ' : ζ ≠ ζ') :
    annulusPrimeKernel ρ ζ ζ' - annulusPrimeKernel ρ ζ⁻¹ (starRingEnd ℂ ζ') =
      annulusSchwarzKernelOuter ρ ζ ζ' := by
  have hζ'₀ : ζ' ≠ 0 := norm_pos_iff.1 (by linarith)
  have hst : starRingEnd ℂ ζ' = ζ'⁻¹ := star_eq_inv_of_norm_eq_one' hζ'
  rw [hst, annulusPrimeKernel_inv ρ hζ hζ'₀ hζζ', annulusSchwarzKernelOuter_def]; ring

/-- Crowdy's reflected-kernel identity on the inner circle `‖ζ'‖ = |ρ|`:
`K_ρ(ζ, ζ') - K_ρ(ζ⁻¹, star ζ') = 2 K_ρ(ζ, ζ') = annulusSchwarzKernelInner ρ ζ ζ'`. -/
theorem annulusPrimeKernel_sub_inv_conj_of_norm_eq {ρ : ℝ} (hρ₀ : ρ ≠ 0) (hρ₁ : |ρ| < 1)
    {ζ ζ' : ℂ} (hζ : ζ ≠ 0) (hζ' : ‖ζ'‖ = |ρ|) (hζζ' : ζ ≠ ζ')
    (hζq : ζ⁻¹ ≠ (ρ : ℂ) ^ 2 * ζ'⁻¹) :
    annulusPrimeKernel ρ ζ ζ' - annulusPrimeKernel ρ ζ⁻¹ (starRingEnd ℂ ζ') =
      annulusSchwarzKernelInner ρ ζ ζ' := by
  have hζ'₀ : ζ' ≠ 0 := norm_pos_iff.1 (hζ'.symm ▸ abs_pos.2 hρ₀)
  have hst : starRingEnd ℂ ζ' = (ρ : ℂ) ^ 2 * ζ'⁻¹ := star_eq_sq_mul_inv_of_norm_eq' hζ' hζ'₀
  rw [hst, annulusPrimeKernel_sq_mul_right hρ₀ hρ₁ (inv_ne_zero hζ) (inv_ne_zero hζ'₀)
      (fun h ↦ hζζ' (inv_inj.1 h)) hζq,
    annulusPrimeKernel_inv ρ hζ hζ'₀ hζζ', annulusSchwarzKernelInner_def]; ring

end ReflectedKernels

section KernelBounds

private lemma one_sub_div_inv_eq_div_sub {w z : ℂ} (hz : z ≠ 0) (hwz : z - w ≠ 0) :
    (1 - w / z)⁻¹ = z / (z - w) := by
  have hne : 1 - w / z ≠ 0 := sub_ne_zero.2 fun h0 ↦
    hwz (sub_eq_zero.2 ((div_eq_one_iff_eq hz).1 h0.symm).symm)
  field_simp

private lemma annulusTailRatio_bound {ρ : ℝ} (hρ : |ρ| < 1) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hρ_r₁ : |ρ| < r₁) (hr₂_nn : 0 ≤ r₂) (hr₂ : r₂ < 1) {r : ℝ} (hr0 : r ≠ 0)
    (hr : |r| = 1 ∨ |r| = |ρ|) :
    max (|ρ| ^ 2 * (|r| / r₁)) (|ρ| ^ 2 * (r₂ / |r|)) < 1 := by
  have hlt1 : |ρ| / r₁ < 1 := (div_lt_one hr₁).2 hρ_r₁
  have hq : |ρ| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg ρ) hρ.le
  refine max_lt ?_ ?_
  · rcases hr with h1 | h2
    · rw [h1, show |ρ| ^ 2 * (1 / r₁) = |ρ| * (|ρ| / r₁) by ring]
      exact (mul_le_mul_of_nonneg_right hρ.le (by positivity)).trans_lt (by linarith)
    · rw [h2]
      exact (mul_le_mul_of_nonneg_right hq (by positivity)).trans_lt (by linarith)
  · rcases hr with h1 | h2
    · rw [h1, div_one]
      exact (mul_le_mul_of_nonneg_right hq hr₂_nn).trans_lt (by linarith)
    · have hρ_pos : 0 < |ρ| := h2 ▸ abs_pos.2 hr0
      have hlt2 : |ρ| * (r₂ / |ρ|) < 1 := by rw [mul_div_cancel₀ _ hρ_pos.ne']; exact hr₂
      rw [h2, show |ρ| ^ 2 * (r₂ / |ρ|) = |ρ| * (|ρ| * (r₂ / |ρ|)) by ring]
      exact (mul_le_mul_of_nonneg_right hρ.le
        (mul_nonneg hρ_pos.le (div_nonneg hr₂_nn hρ_pos.le))).trans_lt (by linarith)

private lemma norm_annulusPrimeKernel_term_le {ρ : ℝ} (hρ : |ρ| < 1) {w z : ℂ}
    {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ : δ < 1)
    (h1 : |ρ| ^ 2 * ‖w / z‖ ≤ a) (h2 : |ρ| ^ 2 * ‖z / w‖ ≤ b)
    (haδ : a ≤ δ) (hbδ : b ≤ δ) (n : ℕ) :
    ‖(ρ : ℂ) ^ (2 * (n + 1)) * (w / z) / (1 - (ρ : ℂ) ^ (2 * (n + 1)) * (w / z)) -
      (ρ : ℂ) ^ (2 * (n + 1)) * (z / w) / (1 - (ρ : ℂ) ^ (2 * (n + 1)) * (z / w))‖ ≤
      ((a + b) / (1 - δ)) * (|ρ| ^ 2) ^ n := by
  have hq : |ρ| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg ρ) hρ.le
  have hbound : ∀ {u : ℂ} {c : ℝ}, 0 ≤ c → c ≤ δ → |ρ| ^ 2 * ‖u‖ ≤ c →
      ‖(ρ : ℂ) ^ (2 * (n + 1)) * u / (1 - (ρ : ℂ) ^ (2 * (n + 1)) * u)‖ ≤
        ((|ρ| ^ 2) ^ n * c) / (1 - δ) := fun {u c} hc hcδ hu ↦ by
    have hn : ‖(ρ : ℂ) ^ (2 * (n + 1)) * u‖ ≤ (|ρ| ^ 2) ^ n * c := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, pow_mul, pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left hu (pow_nonneg (sq_nonneg _) n)
    have hle : (|ρ| ^ 2) ^ n * c ≤ δ :=
      ((mul_le_mul_of_nonneg_right (pow_le_one₀ (sq_nonneg _) hq) hc).trans_eq (one_mul c)).trans
        hcδ
    have hd : 1 - δ ≤ ‖1 - (ρ : ℂ) ^ (2 * (n + 1)) * u‖ := by
      linarith [norm_sub_norm_le (1 : ℂ) ((ρ : ℂ) ^ (2 * (n + 1)) * u),
        norm_one (α := ℂ), hn.trans hle]
    rw [norm_div]
    exact div_le_div₀ (mul_nonneg (pow_nonneg (sq_nonneg _) n) hc) hn (sub_pos.2 hδ) hd
  calc _ ≤ _ + _ := norm_sub_le _ _
    _ ≤ ((|ρ| ^ 2) ^ n * a) / (1 - δ) + ((|ρ| ^ 2) ^ n * b) / (1 - δ) :=
          add_le_add (hbound ha haδ h1) (hbound hb hbδ h2)
    _ = ((a + b) / (1 - δ)) * (|ρ| ^ 2) ^ n := by ring

private lemma norm_annulusPrimeKernel_tail_le {ρ : ℝ} (hρ : |ρ| < 1) {w z : ℂ}
    {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ : δ < 1)
    (h1 : |ρ| ^ 2 * ‖w / z‖ ≤ a) (h2 : |ρ| ^ 2 * ‖z / w‖ ≤ b)
    (haδ : a ≤ δ) (hbδ : b ≤ δ) :
    ‖annulusPrimeKernel ρ w z - (1 - w / z)⁻¹‖ ≤
      ((a + b) / (1 - δ)) * (1 - |ρ| ^ 2)⁻¹ := by
  have hq : |ρ| ^ 2 < 1 := pow_lt_one₀ (abs_nonneg ρ) hρ two_ne_zero
  have hterm := norm_annulusPrimeKernel_term_le hρ ha hb hδ h1 h2 haδ hbδ
  have hsum_maj : Summable fun n : ℕ ↦ ((a + b) / (1 - δ)) * (|ρ| ^ 2) ^ n :=
    (summable_geometric_of_lt_one (sq_nonneg _) hq).mul_left _
  have hs := Summable.of_norm_bounded hsum_maj hterm
  rw [annulusPrimeKernel_def, add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm hs.norm).trans ((hs.norm.tsum_le_tsum hterm hsum_maj).trans_eq ?_)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg _) hq]

private lemma continuousOn_annulusTailSubterm {ρ : ℝ} (hρ : |ρ| < 1) {ζ : ℂ} {r η : ℝ}
    (hr0 : r ≠ 0) (hη_nn : 0 ≤ η) (hη : η < 1)
    (h1 : |ρ| ^ 2 * (‖ζ‖ / |r|) ≤ η) (h2 : |ρ| ^ 2 * (|r| / ‖ζ‖) ≤ η) (n : ℕ) :
    ContinuousOn (fun z : ℂ ↦
        (ρ : ℂ) ^ (2 * (n + 1)) * (ζ / z) / (1 - (ρ : ℂ) ^ (2 * (n + 1)) * (ζ / z)))
      (sphere 0 |r|) ∧
    ContinuousOn (fun z : ℂ ↦
        (ρ : ℂ) ^ (2 * (n + 1)) * (z / ζ) / (1 - (ρ : ℂ) ^ (2 * (n + 1)) * (z / ζ)))
      (sphere 0 |r|) := by
  have hq : |ρ| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg ρ) hρ.le
  have hle : (|ρ| ^ 2) ^ n * η ≤ η :=
    (mul_le_mul_of_nonneg_right (pow_le_one₀ (sq_nonneg _) hq) hη_nn).trans_eq (one_mul η)
  have hz_ne : ∀ z ∈ sphere (0 : ℂ) |r|, z ≠ 0 := fun z hz ↦
    norm_pos_iff.1 ((mem_sphere_zero_iff_norm.1 hz) ▸ abs_pos.2 hr0)
  have hne : ∀ {u : ℂ}, |ρ| ^ 2 * ‖u‖ ≤ η → 1 - (ρ : ℂ) ^ (2 * (n + 1)) * u ≠ 0 :=
    fun {u} hu h0 ↦ by
      have hn : ‖(ρ : ℂ) ^ (2 * (n + 1)) * u‖ ≤ η := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, pow_mul, pow_succ, mul_assoc]
        exact (mul_le_mul_of_nonneg_left hu (pow_nonneg (sq_nonneg _) n)).trans hle
      have hsub := norm_sub_norm_le (1 : ℂ) ((ρ : ℂ) ^ (2 * (n + 1)) * u)
      rw [h0, norm_zero, norm_one] at hsub; linarith
  refine ⟨(continuousOn_const.mul (continuousOn_const.div continuousOn_id hz_ne)).div
      (continuousOn_const.sub
        (continuousOn_const.mul (continuousOn_const.div continuousOn_id hz_ne))) fun z hz ↦
      hne (by rw [norm_div, mem_sphere_zero_iff_norm.1 hz]; exact h1),
    (continuousOn_const.mul (continuousOn_id.div_const ζ)).div
      (continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.div_const ζ))) fun z hz ↦
      hne (by rw [norm_div, mem_sphere_zero_iff_norm.1 hz]; exact h2)⟩

end KernelBounds

section ConstantBoundary

private lemma circleIntegral_neg_radius_eq (f : ℂ → ℂ) (c : ℂ) (R : ℝ) :
    (∮ z in C(c, -R), f z) = ∮ z in C(c, R), f z := by
  simp only [circleIntegral]
  have heq : (fun θ : ℝ ↦ deriv (circleMap c (-R)) θ • f (circleMap c (-R) θ)) =
      fun θ : ℝ ↦ deriv (circleMap c R) (θ + Real.pi) • f (circleMap c R (θ + Real.pi)) := by
    funext θ; simp only [deriv_circleMap, smul_eq_mul, circleMap_neg_radius]
  rw [heq, intervalIntegral.integral_comp_add_right
    (fun θ ↦ deriv (circleMap c R) θ • f (circleMap c R θ)) Real.pi]
  have hper : Function.Periodic (fun θ ↦ deriv (circleMap c R) θ • f (circleMap c R θ))
      (2 * Real.pi) := fun θ ↦ by
    simp only [deriv_circleMap, smul_eq_mul,
      show circleMap 0 R (θ + 2 * Real.pi) = circleMap 0 R θ from periodic_circleMap 0 R θ,
      show circleMap c R (θ + 2 * Real.pi) = circleMap c R θ from periodic_circleMap c R θ]
  have h := hper.intervalIntegral_add_eq 0 Real.pi
  rw [zero_add] at h
  rw [zero_add, add_comm (2 * Real.pi) Real.pi, h]

private lemma circleIntegral_eq_zero_of_differentiableOn {f : ℂ → ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (closedBall 0 |r|)) :
    (∮ z in C(0, r), f z) = 0 := by
  have hcauchy : (∮ z in C(0, |r|), f z) = 0 :=
    ((hf.mono closure_ball_subset_closedBall).diffContOnCl).circleIntegral_eq_zero (abs_nonneg r)
  rcases le_or_gt 0 r with hr_nn | hr_neg
  · rwa [abs_of_nonneg hr_nn] at hcauchy
  · rw [abs_of_neg hr_neg] at hcauchy
    rw [← circleIntegral_neg_radius_eq f 0 r, hcauchy]

private lemma circleIntegral_sub_inv_of_norm_lt {a : ℂ} {r : ℝ} (hr : r ≠ 0) (ha : ‖a‖ < |r|) :
    (∮ z in C(0, r), (z - a)⁻¹) = 2 * Real.pi * Complex.I := by
  rcases lt_or_gt_of_ne hr with hr_neg | hr_pos
  · rw [← circleIntegral_neg_radius_eq (fun z : ℂ ↦ (z - a)⁻¹) 0 r]
    exact circleIntegral.integral_sub_inv_of_mem_ball
      (by rwa [mem_ball_zero_iff, ← abs_of_neg hr_neg])
  · exact circleIntegral.integral_sub_inv_of_mem_ball
      (by rwa [mem_ball_zero_iff, ← abs_of_pos hr_pos])

private lemma circleIntegral_one_sub_div_inv_outer {ζ : ℂ} (h : ‖ζ‖ < 1) :
    (∮ z in C(0, 1), (1 - ζ / z)⁻¹ / z) = 2 * Real.pi * Complex.I := by
  have h1 : ∀ z ∈ sphere (0 : ℂ) 1, (1 - ζ / z)⁻¹ / z = (z - ζ)⁻¹ := fun z hz ↦ by
    have hz0 : z ≠ 0 := norm_pos_iff.1 (by rw [mem_sphere_zero_iff_norm.1 hz]; exact one_pos)
    have hsub : z - ζ ≠ 0 := sub_ne_zero.2 fun h0 ↦ by
      rw [h0, mem_sphere_zero_iff_norm] at hz; linarith
    rw [one_sub_div_inv_eq_div_sub hz0 hsub, div_div_cancel_left₀ hz0]
  rw [circleIntegral.integral_congr zero_le_one h1]
  exact circleIntegral_sub_inv_of_norm_lt one_ne_zero (by simpa using h)

private lemma circleIntegral_one_sub_div_inv_inner {ζ : ℂ} {r : ℝ} (hr : |r| < ‖ζ‖) :
    (∮ z in C(0, r), (1 - ζ / z)⁻¹ / z) = 0 := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  have hsub : ∀ z ∈ sphere (0 : ℂ) |r|, (1 - ζ / z)⁻¹ / z = (z - ζ)⁻¹ := fun z hz ↦ by
    have hz0 : z ≠ 0 := norm_pos_iff.1 ((mem_sphere_zero_iff_norm.1 hz) ▸ abs_pos.2 hr0)
    have hne : z - ζ ≠ 0 := sub_ne_zero.2 fun h0 ↦ by
      rw [h0, mem_sphere_zero_iff_norm] at hz; linarith
    rw [one_sub_div_inv_eq_div_sub hz0 hne, div_div_cancel_left₀ hz0]
  have hcongr : (∮ z in C(0, r), (1 - ζ / z)⁻¹ / z) = ∮ z in C(0, r), (z - ζ)⁻¹ :=
    intervalIntegral.integral_congr fun θ _ ↦ by
      dsimp only; rw [hsub _ (circleMap_mem_sphere' 0 r θ)]
  rw [hcongr]
  refine circleIntegral_eq_zero_of_differentiableOn fun z hz ↦ ?_
  have hne : z - ζ ≠ 0 := sub_ne_zero.2 fun h0 ↦ by
    rw [h0, mem_closedBall_zero_iff] at hz; linarith
  exact ((differentiableAt_id.sub_const ζ).inv hne).differentiableWithinAt

private lemma circleIntegral_pow_div_one_sub_eq_zero {q w : ℂ} {r : ℝ} (hr : r ≠ 0)
    (hq : ‖q‖ * (‖w‖ / |r|) < 1) :
    (∮ z in C(0, r), (q * (w / z) / (1 - q * (w / z))) / z) = 0 := by
  have hrpos : 0 < |r| := abs_pos.2 hr
  have hqw : ‖q * w‖ < |r| := by
    have h1 := mul_lt_mul_of_pos_right hq hrpos
    rwa [mul_assoc, div_mul_cancel₀ _ hrpos.ne', one_mul, ← norm_mul] at h1
  have hcongr : ∀ θ : ℝ, deriv (circleMap 0 r) θ •
      ((q * (w / circleMap 0 r θ) / (1 - q * (w / circleMap 0 r θ))) / circleMap 0 r θ) =
      deriv (circleMap 0 r) θ • ((circleMap 0 r θ - q * w)⁻¹ - (circleMap 0 r θ - 0)⁻¹) :=
    fun θ ↦ by
      set z := circleMap 0 r θ
      have hz0 : z ≠ 0 := circleMap_ne_center hr
      have hza : z - q * w ≠ 0 := sub_ne_zero.2 fun h0 ↦ by
        have : ‖z‖ = ‖q * w‖ := by rw [h0]
        rw [norm_circleMap_zero] at this; linarith
      have h1 : 1 - q * (w / z) ≠ 0 := sub_ne_zero.2 fun h0 ↦ hza (sub_eq_zero.2 (by
        have h0' : q * w / z = 1 := by rw [← mul_div_assoc] at h0; exact h0.symm
        exact ((div_eq_one_iff_eq hz0).1 h0').symm))
      congr 1; rw [sub_zero]; field_simp; ring
  have heq : (∮ z in C(0, r), (q * (w / z) / (1 - q * (w / z))) / z) =
      ∮ z in C(0, r), ((z - q * w)⁻¹ - (z - 0)⁻¹) :=
    intervalIntegral.integral_congr fun θ _ ↦ hcongr θ
  have hint : ∀ a : ℂ, ‖a‖ < |r| → CircleIntegrable (fun z : ℂ ↦ (z - a)⁻¹) 0 r := fun a ha ↦
    ContinuousOn.circleIntegrable' ((continuousOn_id.sub continuousOn_const).inv₀ fun z hz ↦
      sub_ne_zero.2 fun h0 ↦ by
        have h0' : z = a := h0
        rw [h0', mem_sphere_zero_iff_norm] at hz; linarith)
  rw [heq, circleIntegral.integral_sub (hint _ hqw) (hint 0 (by simpa using hrpos)),
    circleIntegral_sub_inv_of_norm_lt hr hqw,
    circleIntegral_sub_inv_of_norm_lt hr (by simpa using hrpos), sub_self]

private lemma circleIntegral_pow_mul_div_one_sub_eq_zero {q w : ℂ} {r : ℝ} (hr : r ≠ 0)
    (hq : ‖q‖ * (|r| / ‖w‖) < 1) :
    (∮ z in C(0, r), (q * (z / w) / (1 - q * (z / w))) / z) = 0 := by
  have heq : (∮ z in C(0, r), (q * (z / w) / (1 - q * (z / w))) / z) =
      ∮ z in C(0, r), (q / w) * (1 - (q / w) * z)⁻¹ :=
    intervalIntegral.integral_congr fun θ _ ↦ by
      have hz0 : circleMap 0 r θ ≠ 0 := circleMap_ne_center hr
      dsimp only; congr 1
      rw [show q * (circleMap 0 r θ / w) = (q / w) * circleMap 0 r θ by ring,
        div_div, mul_comm (1 - _), ← div_div, mul_div_cancel_right₀ _ hz0, div_eq_mul_inv]
  rw [heq]
  refine circleIntegral_eq_zero_of_differentiableOn fun z hz ↦ ?_
  have hnorm : ‖(q / w) * z‖ < 1 := by
    rw [norm_mul, norm_div]
    calc (‖q‖ / ‖w‖) * ‖z‖ ≤ (‖q‖ / ‖w‖) * |r| :=
          mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hz) (by positivity)
      _ = ‖q‖ * (|r| / ‖w‖) := by ring
      _ < 1 := hq
  have hne : 1 - (q / w) * z ≠ 0 := sub_ne_zero.2 fun h0 ↦ by
    have : ‖(q / w) * z‖ = 1 := by rw [← h0, norm_one]
    linarith
  exact (((differentiableAt_const 1).sub (differentiableAt_id.const_mul (q / w))).inv
    hne |>.const_mul (q / w)).differentiableWithinAt

private lemma continuousOn_annulusPrimeKernel_right_of_sphere {ρ : ℝ} (hρ : |ρ| < 1) {ζ : ℂ}
    (hζ_lo : |ρ| < ‖ζ‖) (hζ_hi : ‖ζ‖ < 1) {r : ℝ} (hr0 : r ≠ 0) (hr : |r| = 1 ∨ |r| = |ρ|) :
    ContinuousOn (fun z ↦ annulusPrimeKernel ρ ζ z) (sphere (0 : ℂ) |r|) := by
  have hq : |ρ| ^ 2 < 1 := pow_lt_one₀ (abs_nonneg ρ) hρ two_ne_zero
  have hrpos : 0 < |r| := abs_pos.2 hr0
  set η : ℝ := max (|ρ| ^ 2 * (|r| / ‖ζ‖)) (|ρ| ^ 2 * (‖ζ‖ / |r|))
  have hη_lt : η < 1 :=
    annulusTailRatio_bound hρ ((abs_nonneg ρ).trans_lt hζ_lo) hζ_lo (norm_nonneg ζ) hζ_hi hr0 hr
  have hη_nn : 0 ≤ η := by positivity
  have hz_ne : ∀ z ∈ sphere (0 : ℂ) |r|, z ≠ 0 := fun z hz ↦
    norm_pos_iff.1 ((mem_sphere_zero_iff_norm.1 hz) ▸ hrpos)
  have h0_cont : ContinuousOn (fun z : ℂ ↦ (1 - ζ / z)⁻¹) (sphere 0 |r|) :=
    (continuousOn_const.sub (continuousOn_const.div continuousOn_id hz_ne)).inv₀ fun z hz h0 ↦ by
      have hzn := mem_sphere_zero_iff_norm.1 hz
      have heq := (div_eq_one_iff_eq (hz_ne z hz)).1 (sub_eq_zero.1 h0).symm
      rw [← heq] at hzn; rcases hr with h1 | h2 <;> linarith
  have htsum : ContinuousOn (fun z : ℂ ↦ ∑' n : ℕ,
      ((ρ : ℂ) ^ (2 * (n + 1)) * (ζ / z) / (1 - (ρ : ℂ) ^ (2 * (n + 1)) * (ζ / z)) -
        (ρ : ℂ) ^ (2 * (n + 1)) * (z / ζ) / (1 - (ρ : ℂ) ^ (2 * (n + 1)) * (z / ζ))))
      (sphere 0 |r|) := by
    refine continuousOn_tsum (u := fun n ↦ (2 * η / (1 - η)) * (|ρ| ^ 2) ^ n) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (sq_nonneg _) hq).mul_left _) (fun n z hz ↦ ?_)
    · obtain ⟨hc1, hc2⟩ := continuousOn_annulusTailSubterm hρ hr0 hη_nn hη_lt
        (le_max_right _ _) (le_max_left _ _) n
      exact hc1.sub hc2
    · have hzn : ‖z‖ = |r| := mem_sphere_zero_iff_norm.1 hz
      simpa only [two_mul] using norm_annulusPrimeKernel_term_le hρ hη_nn hη_nn hη_lt
        (by rw [norm_div, hzn]; exact le_max_right _ _)
        (by rw [norm_div, hzn]; exact le_max_left _ _) le_rfl le_rfl n
  exact (h0_cont.add htsum).congr fun z _ ↦ (annulusPrimeKernel_def ρ ζ z).symm

private lemma circleIntegrable_annulusPrimeKernel_div {ρ : ℝ} (hρ : |ρ| < 1) {ζ : ℂ}
    (hζ_lo : |ρ| < ‖ζ‖) (hζ_hi : ‖ζ‖ < 1) {r : ℝ} (hr0 : r ≠ 0) (hr : |r| = 1 ∨ |r| = |ρ|) :
    CircleIntegrable (fun z ↦ annulusPrimeKernel ρ ζ z / z) 0 r :=
  ((continuousOn_annulusPrimeKernel_right_of_sphere hρ hζ_lo hζ_hi hr0 hr).div
    continuousOn_id fun z hz ↦ norm_pos_iff.1 (by
      simp [mem_sphere_zero_iff_norm.1 hz, abs_pos.2 hr0])).circleIntegrable'

private lemma circleIntegral_annulusPrimeKernel_div_eq {ρ : ℝ} (hρ : |ρ| < 1) {ζ : ℂ}
    (hζ_lo : |ρ| < ‖ζ‖) (hζ_hi : ‖ζ‖ < 1) {r : ℝ} (hr0 : r ≠ 0) (hr : |r| = 1 ∨ |r| = |ρ|) :
    (∮ z in C(0, r), annulusPrimeKernel ρ ζ z / z) =
      ∮ z in C(0, r), (1 - ζ / z)⁻¹ / z := by
  have hq : |ρ| ^ 2 < 1 := pow_lt_one₀ (abs_nonneg ρ) hρ two_ne_zero
  have hrpos : 0 < |r| := abs_pos.2 hr0
  set η : ℝ := max (|ρ| ^ 2 * (|r| / ‖ζ‖)) (|ρ| ^ 2 * (‖ζ‖ / |r|))
  have hη_lt : η < 1 :=
    annulusTailRatio_bound hρ ((abs_nonneg ρ).trans_lt hζ_lo) hζ_lo (norm_nonneg ζ) hζ_hi hr0 hr
  have hη_nn : 0 ≤ η := by positivity
  have hz_ne : ∀ z ∈ sphere (0 : ℂ) |r|, z ≠ 0 := fun z hz ↦
    norm_pos_iff.1 ((mem_sphere_zero_iff_norm.1 hz) ▸ hrpos)
  have hcont : ∀ n : ℕ, ContinuousOn (fun z : ℂ ↦
        (ρ : ℂ) ^ (2 * (n + 1)) * (ζ / z) / (1 - (ρ : ℂ) ^ (2 * (n + 1)) * (ζ / z)) / z)
      (sphere 0 |r|) ∧
      ContinuousOn (fun z : ℂ ↦
        (ρ : ℂ) ^ (2 * (n + 1)) * (z / ζ) / (1 - (ρ : ℂ) ^ (2 * (n + 1)) * (z / ζ)) / z)
      (sphere 0 |r|) := fun n ↦ by
    obtain ⟨hc1, hc2⟩ := continuousOn_annulusTailSubterm hρ hr0 hη_nn hη_lt
      (le_max_right _ _) (le_max_left _ _) n
    exact ⟨hc1.div continuousOn_id hz_ne, hc2.div continuousOn_id hz_ne⟩
  have hsum : HasSum (fun n : ℕ ↦ ∮ z in C(0, r),
        ((ρ : ℂ) ^ (2 * (n + 1)) * (ζ / z) / (1 - (ρ : ℂ) ^ (2 * (n + 1)) * (ζ / z)) -
          (ρ : ℂ) ^ (2 * (n + 1)) * (z / ζ) / (1 - (ρ : ℂ) ^ (2 * (n + 1)) * (z / ζ))) / z)
      (∮ z in C(0, r), (annulusPrimeKernel ρ ζ z - (1 - ζ / z)⁻¹) / z) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ ↦ (2 * η / (1 - η)) * (|ρ| ^ 2) ^ n) (fun n ↦ ?_)
      (fun n ↦ Eventually.of_forall fun θ _ ↦ ?_)
      (Eventually.of_forall fun _ _ ↦
        (summable_geometric_of_lt_one (sq_nonneg _) hq).mul_left _)
      intervalIntegrable_const (Eventually.of_forall fun θ _ ↦ ?_)
    · have hterm_cont : ContinuousOn (fun z : ℂ ↦
          ((ρ : ℂ) ^ (2 * (n + 1)) * (ζ / z) / (1 - (ρ : ℂ) ^ (2 * (n + 1)) * (ζ / z)) -
            (ρ : ℂ) ^ (2 * (n + 1)) * (z / ζ) / (1 - (ρ : ℂ) ^ (2 * (n + 1)) * (z / ζ))) / z)
          (sphere 0 |r|) :=
        ((hcont n).1.sub (hcont n).2).congr fun z _ ↦ by dsimp only [Pi.sub_apply]; ring
      simpa [uIoc_of_le Real.two_pi_pos.le] using
        hterm_cont.circleIntegrable'.out.aestronglyMeasurable
    · set z := circleMap 0 r θ
      have hz : ‖z‖ = |r| := norm_circleMap_zero r θ
      simp only [deriv_circleMap, norm_smul, norm_mul, norm_circleMap_zero, norm_I, mul_one,
        norm_div, hz, mul_div_cancel₀ _ hrpos.ne']
      simpa only [two_mul] using norm_annulusPrimeKernel_term_le hρ hη_nn hη_nn hη_lt
        (by rw [norm_div, hz]; exact le_max_right _ _)
        (by rw [norm_div, hz]; exact le_max_left _ _) le_rfl le_rfl n
    · have htail := ((summable_annulusPrimeKernel hρ ζ (circleMap 0 r θ)).hasSum.div_const
        (circleMap 0 r θ)).const_smul (deriv (circleMap 0 r) θ)
      simpa only [annulusPrimeKernel_def, add_sub_cancel_left] using htail
  have hzero : ∀ n : ℕ, (∮ z in C(0, r),
        ((ρ : ℂ) ^ (2 * (n + 1)) * (ζ / z) / (1 - (ρ : ℂ) ^ (2 * (n + 1)) * (ζ / z)) -
          (ρ : ℂ) ^ (2 * (n + 1)) * (z / ζ) / (1 - (ρ : ℂ) ^ (2 * (n + 1)) * (z / ζ))) / z) =
      0 := fun n ↦ by
    have hpow_le' : (|ρ| ^ 2) ^ (n + 1) ≤ |ρ| ^ 2 :=
      (pow_le_pow_of_le_one (sq_nonneg _) hq.le (Nat.succ_pos n)).trans_eq (pow_one _)
    have hqn1 : ‖(ρ : ℂ) ^ (2 * (n + 1))‖ * (‖ζ‖ / |r|) < 1 := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, pow_mul]
      exact (mul_le_mul_of_nonneg_right hpow_le' (by positivity)).trans_lt
        ((le_max_right _ _).trans_lt hη_lt)
    have hqn2 : ‖(ρ : ℂ) ^ (2 * (n + 1))‖ * (|r| / ‖ζ‖) < 1 := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, pow_mul]
      exact (mul_le_mul_of_nonneg_right hpow_le' (by positivity)).trans_lt
        ((le_max_left _ _).trans_lt hη_lt)
    have hsub : (fun z : ℂ ↦
          ((ρ : ℂ) ^ (2 * (n + 1)) * (ζ / z) / (1 - (ρ : ℂ) ^ (2 * (n + 1)) * (ζ / z)) -
            (ρ : ℂ) ^ (2 * (n + 1)) * (z / ζ) / (1 - (ρ : ℂ) ^ (2 * (n + 1)) * (z / ζ))) / z) =
        fun z ↦
          (ρ : ℂ) ^ (2 * (n + 1)) * (ζ / z) / (1 - (ρ : ℂ) ^ (2 * (n + 1)) * (ζ / z)) / z -
          (ρ : ℂ) ^ (2 * (n + 1)) * (z / ζ) / (1 - (ρ : ℂ) ^ (2 * (n + 1)) * (z / ζ)) / z := by
      funext z; ring
    rw [hsub, circleIntegral.integral_sub (hcont n).1.circleIntegrable'
        (hcont n).2.circleIntegrable',
      circleIntegral_pow_div_one_sub_eq_zero hr0 hqn1,
      circleIntegral_pow_mul_div_one_sub_eq_zero hr0 hqn2, sub_zero]
  simp only [hzero] at hsum
  have htail0 : (∮ z in C(0, r), (annulusPrimeKernel ρ ζ z - (1 - ζ / z)⁻¹) / z) = 0 :=
    hsum.unique hasSum_zero
  have h2 : CircleIntegrable (fun z ↦ (1 - ζ / z)⁻¹ / z) 0 r :=
    (((continuousOn_const.sub (continuousOn_const.div continuousOn_id hz_ne)).inv₀ fun z hz h0 ↦ by
      have hzn := mem_sphere_zero_iff_norm.1 hz
      have heq := (div_eq_one_iff_eq (hz_ne z hz)).1 (sub_eq_zero.1 h0).symm
      rw [← heq] at hzn; rcases hr with h1 | h2 <;> linarith).div
      continuousOn_id hz_ne).circleIntegrable'
  have h1 : CircleIntegrable (fun z ↦ (annulusPrimeKernel ρ ζ z - (1 - ζ / z)⁻¹) / z) 0 r :=
    ((circleIntegrable_annulusPrimeKernel_div hρ hζ_lo hζ_hi hr0 hr).sub h2).congr fun z _ ↦ by
      dsimp only [Pi.sub_apply]; ring
  rw [show (fun z : ℂ ↦ annulusPrimeKernel ρ ζ z / z) =
      fun z ↦ (annulusPrimeKernel ρ ζ z - (1 - ζ / z)⁻¹) / z + (1 - ζ / z)⁻¹ / z by funext z; ring,
    circleIntegral.integral_add h1 h2, htail0, zero_add]

/-- Exact evaluation on constant boundary data: for `0 < |ρ| < 1` and `|ρ| < ‖ζ‖ < 1`, if
`Ψ₀ = c₀` on `C(0, 1)` and `Ψ₁ = c₁` on `C(0, ρ)`, then
`annulusSchwarzIntegral Ψ₀ Ψ₁ D ρ ζ = Complex.I * c₀ + D`. -/
theorem annulusSchwarzIntegral_const {Ψ₀ Ψ₁ : ℂ → ℝ} {c₀ c₁ D ρ : ℝ}
    (hρ₀ : ρ ≠ 0) (hρ₁ : |ρ| < 1)
    (h₀ : ∀ z ∈ sphere (0 : ℂ) 1, Ψ₀ z = c₀)
    (h₁ : ∀ z ∈ sphere (0 : ℂ) |ρ|, Ψ₁ z = c₁)
    {ζ : ℂ} (hζ_lo : |ρ| < ‖ζ‖) (hζ_hi : ‖ζ‖ < 1) :
    annulusSchwarzIntegral Ψ₀ Ψ₁ D ρ ζ = Complex.I * (c₀ : ℂ) + (D : ℂ) := by
  have hoff : annulusCompatibilityOffset Ψ₀ Ψ₁ ρ = c₀ - c₁ := by
    rw [annulusCompatibilityOffset_def, Real.circleAverage_const_on_circle (by simpa using h₀),
      Real.circleAverage_const_on_circle h₁]
  have hout : (∮ z in C(0, 1), (Ψ₀ z : ℂ) * annulusSchwarzKernelOuter ρ ζ z / z) =
      (c₀ : ℂ) * (2 * Real.pi * Complex.I) := by
    have hcongr : Set.EqOn (fun z ↦ (Ψ₀ z : ℂ) * annulusSchwarzKernelOuter ρ ζ z / z)
        (fun z ↦ (c₀ : ℂ) * (2 * (annulusPrimeKernel ρ ζ z / z) - 1 / z)) (sphere 0 1) :=
      fun z hz ↦ by dsimp only; rw [h₀ z hz, annulusSchwarzKernelOuter_def]; ring
    rw [circleIntegral.integral_congr zero_le_one hcongr, circleIntegral.integral_const_mul]
    have hK2 : CircleIntegrable (fun z : ℂ ↦ 2 * (annulusPrimeKernel ρ ζ z / z)) 0 1 :=
      (circleIntegrable_annulusPrimeKernel_div hρ₁ hζ_lo hζ_hi one_ne_zero
        (Or.inl abs_one)).const_smul (a := (2 : ℂ))
    have hinv : CircleIntegrable (fun z : ℂ ↦ 1 / z) 0 1 :=
      ContinuousOn.circleIntegrable' (continuousOn_const.div continuousOn_id fun z hz ↦
        norm_pos_iff.1 (by simp [mem_sphere_zero_iff_norm.1 hz]))
    rw [circleIntegral.integral_sub hK2 hinv, circleIntegral.integral_const_mul,
      circleIntegral_annulusPrimeKernel_div_eq hρ₁ hζ_lo hζ_hi one_ne_zero (Or.inl abs_one),
      circleIntegral_one_sub_div_inv_outer hζ_hi,
      show (∮ z in C(0, 1), (1 : ℂ) / z) = 2 * Real.pi * Complex.I by
        simpa [one_div, sub_zero] using circleIntegral.integral_sub_center_inv 0 one_ne_zero]
    ring
  have hinn : (∮ z in C(0, ρ),
        ((Ψ₁ z + annulusCompatibilityOffset Ψ₀ Ψ₁ ρ : ℝ) : ℂ) *
          annulusSchwarzKernelInner ρ ζ z / z) = 0 := by
    have heq : (∮ z in C(0, ρ),
          ((Ψ₁ z + annulusCompatibilityOffset Ψ₀ Ψ₁ ρ : ℝ) : ℂ) *
            annulusSchwarzKernelInner ρ ζ z / z) =
        ∮ z in C(0, ρ), (2 * (c₀ : ℂ)) * (annulusPrimeKernel ρ ζ z / z) :=
      intervalIntegral.integral_congr fun θ _ ↦ by
        dsimp only
        rw [h₁ _ (circleMap_mem_sphere' 0 ρ θ), hoff, annulusSchwarzKernelInner_def]
        congr 1; push_cast; ring
    rw [heq, circleIntegral.integral_const_mul,
      circleIntegral_annulusPrimeKernel_div_eq hρ₁ hζ_lo hζ_hi hρ₀ (Or.inr rfl),
      circleIntegral_one_sub_div_inv_inner hζ_lo, mul_zero]
  rw [annulusSchwarzIntegral_def, hout, hinn, mul_zero, sub_zero]
  field_simp [mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]

end ConstantBoundary

section HolomorphyAndUniqueness

private lemma differentiableOn_circleIntegral_mul_annulusPrimeKernel {g : ℂ → ℝ} {ρ r : ℝ}
    (hρ : |ρ| < 1) (hr0 : r ≠ 0) (hr : |r| = 1 ∨ |r| = |ρ|) (hg : CircleIntegrable g 0 r)
    (c : ℂ) :
    DifferentiableOn ℂ
      (fun ζ ↦ ∮ z in C(0, r), (g z : ℂ) * (2 * annulusPrimeKernel ρ ζ z - c) / z)
      (ball 0 1 \ closedBall 0 |ρ|) := by
  intro ζ₀ hζ₀
  have hζ₀_hi : ‖ζ₀‖ < 1 := by simpa [mem_ball_zero_iff] using hζ₀.1
  have hζ₀_lo : |ρ| < ‖ζ₀‖ := not_le.1 (by simpa [mem_closedBall_zero_iff] using hζ₀.2)
  have hrpos : 0 < |r| := abs_pos.2 hr0
  set δ : ℝ := min (‖ζ₀‖ - |ρ|) (1 - ‖ζ₀‖) / 4
  have hδ : 0 < δ := by simp only [δ]; positivity [sub_pos.2 hζ₀_lo, sub_pos.2 hζ₀_hi]
  have hd_lo : 3 * δ < ‖ζ₀‖ - |ρ| := by
    simp only [δ]; linarith [min_le_left (‖ζ₀‖ - |ρ|) (1 - ‖ζ₀‖)]
  have hd_hi : 3 * δ < 1 - ‖ζ₀‖ := by
    simp only [δ]; linarith [min_le_right (‖ζ₀‖ - |ρ|) (1 - ‖ζ₀‖)]
  set r₁ : ℝ := |ρ| + δ
  set r₂ : ℝ := 1 - δ
  have hr₁_pos : 0 < r₁ := by linarith [abs_nonneg ρ]
  have hr₂_nn : 0 ≤ r₂ := by linarith [norm_nonneg ζ₀]
  have hw_ann : ∀ w ∈ closedBall ζ₀ (2 * δ), r₁ ≤ ‖w‖ ∧ ‖w‖ ≤ r₂ := fun w hw ↦ by
    have hdist : ‖w - ζ₀‖ ≤ 2 * δ := by simpa [mem_closedBall, dist_eq_norm] using hw
    have htri := norm_sub_norm_le ζ₀ w; rw [norm_sub_rev] at htri
    exact ⟨by linarith, by linarith [norm_le_insert' w ζ₀]⟩
  have hsub : closedBall ζ₀ (2 * δ) ⊆ ball 0 1 \ closedBall 0 |ρ| := fun w hw ↦ by
    obtain ⟨hw₁, hw₂⟩ := hw_ann w hw
    exact ⟨mem_ball_zero_iff.2 (by linarith), fun h ↦ by
      have := mem_closedBall_zero_iff.1 h; linarith⟩
  set η : ℝ := max (|ρ| ^ 2 * (|r| / r₁)) (|ρ| ^ 2 * (r₂ / |r|))
  have hη_lt : η < 1 :=
    annulusTailRatio_bound hρ hr₁_pos (by linarith) hr₂_nn (by linarith) hr0 hr
  have hη_nn : 0 ≤ η :=
    (mul_nonneg (sq_nonneg _) (div_nonneg hrpos.le hr₁_pos.le)).trans (le_max_left _ _)
  set K_bound : ℝ := |r| / δ + (2 * η / (1 - η)) * (1 - |ρ| ^ 2)⁻¹
  have hK_le : ∀ w ∈ closedBall ζ₀ (2 * δ), ∀ z ∈ sphere (0 : ℂ) |r|,
      ‖annulusPrimeKernel ρ w z‖ ≤ K_bound := fun w hw z hz ↦ by
    obtain ⟨hw₁, hw₂⟩ := hw_ann w hw
    have hzn : ‖z‖ = |r| := mem_sphere_zero_iff_norm.1 hz
    have hz0 : z ≠ 0 := norm_pos_iff.1 (hzn ▸ hrpos)
    have hfront : ‖(1 - w / z)⁻¹‖ ≤ |r| / δ := by
      have hwz : δ ≤ ‖z - w‖ := by
        rcases hr with h1 | h2
        · linarith [norm_sub_norm_le z w, hzn.trans h1]
        · have htri := norm_sub_norm_le w z; rw [norm_sub_rev] at htri; linarith [hzn.trans h2]
      rw [one_sub_div_inv_eq_div_sub hz0 (norm_pos_iff.1 (by linarith)), norm_div, hzn]
      exact div_le_div_of_nonneg_left hrpos.le hδ hwz
    have htsum_le : ‖annulusPrimeKernel ρ w z - (1 - w / z)⁻¹‖ ≤
        (2 * η / (1 - η)) * (1 - |ρ| ^ 2)⁻¹ := by
      simpa only [two_mul] using norm_annulusPrimeKernel_tail_le hρ hη_nn hη_nn hη_lt
        (by rw [norm_div, hzn]
            exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hw₂ hrpos.le)
              (sq_nonneg _)).trans (le_max_right _ _))
        (by rw [norm_div, hzn]
            exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hrpos.le hr₁_pos hw₁)
              (sq_nonneg _)).trans (le_max_left _ _))
        le_rfl le_rfl
    calc ‖annulusPrimeKernel ρ w z‖
        = ‖(1 - w / z)⁻¹ + (annulusPrimeKernel ρ w z - (1 - w / z)⁻¹)‖ := by ring_nf
      _ ≤ ‖(1 - w / z)⁻¹‖ + ‖annulusPrimeKernel ρ w z - (1 - w / z)⁻¹‖ := norm_add_le _ _
      _ ≤ K_bound := add_le_add hfront htsum_le
  have hg_c : CircleIntegrable (fun z ↦ (g z : ℂ)) 0 r := by
    simpa [CircleIntegrable, Complex.real_smul] using
      hg.smul_continuousOn (g := fun _ : ℂ ↦ (1 : ℂ)) continuousOn_const
  set F : ℂ → ℂ → ℂ := fun ζ z ↦ (g z : ℂ) * (2 * annulusPrimeKernel ρ ζ z - c) / z
  set F' : ℂ → ℂ → ℂ := fun ζ z ↦
    (g z : ℂ) * (2 * deriv (fun w ↦ annulusPrimeKernel ρ w z) ζ) / z
  have hd_ker : ∀ z ∈ sphere (0 : ℂ) |r|,
      DifferentiableOn ℂ (fun w ↦ annulusPrimeKernel ρ w z) {w : ℂ | |ρ| < ‖w‖ ∧ ‖w‖ < 1} :=
    fun z hz ↦ differentiableOn_annulusPrimeKernel_of_mem_sphere hρ
      (by rw [mem_sphere_zero_iff_norm.1 hz]; exact hr)
      (norm_pos_iff.1 ((mem_sphere_zero_iff_norm.1 hz) ▸ hrpos))
  have hsub_open : ball 0 1 \ closedBall 0 |ρ| = {w : ℂ | |ρ| < ‖w‖ ∧ ‖w‖ < 1} := by
    ext w; simp [and_comm]
  have hderiv_le : ∀ z ∈ sphere (0 : ℂ) |r|, ∀ x ∈ ball ζ₀ δ,
      ‖deriv (fun w ↦ annulusPrimeKernel ρ w z) x‖ ≤ K_bound / δ := fun z hz x hx ↦ by
    have hball_sub : closedBall x δ ⊆ closedBall ζ₀ (2 * δ) := fun y hy ↦ by
      rw [mem_closedBall] at hy ⊢; linarith [dist_triangle y x ζ₀, mem_ball.1 hx]
    have hdiff : DiffContOnCl ℂ (fun w ↦ annulusPrimeKernel ρ w z) (ball x δ) :=
      ((hd_ker z hz).mono (closure_ball_subset_closedBall.trans
        (hball_sub.trans (hsub_open ▸ hsub)))).diffContOnCl
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ hdiff fun y hy ↦
      hK_le y (hball_sub (sphere_subset_closedBall hy)) z hz
  have hF_int : ∀ x ∈ ball ζ₀ δ, CircleIntegrable (F x) 0 r := fun x hx ↦ by
    have hx_mem := hsub
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hx)
    have hx_lo : |ρ| < ‖x‖ := not_le.1 (by simpa [mem_closedBall_zero_iff] using hx_mem.2)
    have hx_hi : ‖x‖ < 1 := by simpa [mem_ball_zero_iff] using hx_mem.1
    have hcont : ContinuousOn (fun z ↦ (2 * annulusPrimeKernel ρ x z - c) / z) (sphere 0 |r|) :=
      (((continuousOn_const.mul
        (continuousOn_annulusPrimeKernel_right_of_sphere hρ hx_lo hx_hi hr0 hr)).sub
        continuousOn_const).div continuousOn_id fun z hz ↦
          norm_pos_iff.1 ((mem_sphere_zero_iff_norm.1 hz) ▸ hrpos))
    exact (hg_c.mul_continuousOn hcont).congr fun z _ ↦ by simp [F, mul_div_assoc]
  have hhasDeriv : ∀ z ∈ sphere (0 : ℂ) |r|, ∀ x ∈ ball ζ₀ δ, HasDerivAt (F · z) (F' x z) x :=
    fun z hz x hx ↦ by
      have hx_mem := hsub
        (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hx)
      have hopen : IsOpen {w : ℂ | |ρ| < ‖w‖ ∧ ‖w‖ < 1} :=
        hsub_open ▸ isOpen_ball.sdiff isClosed_closedBall
      have hd0 := ((hd_ker z hz).differentiableAt (hopen.mem_nhds (hsub_open ▸ hx_mem))).hasDerivAt
      simpa [F, F'] using (((hd0.const_mul 2).sub_const c).const_mul (g z : ℂ)).div_const z
  have hF'_meas : AEStronglyMeasurable (fun θ : ℝ ↦ F' ζ₀ (circleMap 0 r θ))
      (volume.restrict (Ι 0 (2 * π))) := by
    have h0_real : Tendsto (fun k : ℕ ↦ δ / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      have hinv := tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := δ)).mul hinv
    have h0_cplx : Tendsto (fun k : ℕ ↦ ((δ / ((k : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
      rw [← Complex.ofReal_zero]; exact (Complex.continuous_ofReal.tendsto 0).comp h0_real
    refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
      (f := fun (k : ℕ) (θ : ℝ) ↦ (((δ / ((k : ℝ) + 2) : ℝ) : ℂ))⁻¹ •
        (F (ζ₀ + ((δ / ((k : ℝ) + 2) : ℝ) : ℂ)) (circleMap 0 r θ) - F ζ₀ (circleMap 0 r θ)))
      (fun k ↦ ?_) (Eventually.of_forall fun θ ↦ ?_)
    · have hk_pos : 0 < δ / ((k : ℝ) + 2) := div_pos hδ (by positivity)
      have hk_mem : ζ₀ + ((δ / ((k : ℝ) + 2) : ℝ) : ℂ) ∈ ball ζ₀ δ := by
        rw [mem_ball, dist_self_add_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk_pos]
        exact div_lt_self hδ (by linarith [Nat.cast_nonneg (α := ℝ) k])
      exact ((intervalIntegrable_iff.1 (hF_int _ hk_mem)).aestronglyMeasurable.sub
        (intervalIntegrable_iff.1 (hF_int ζ₀ (mem_ball_self hδ))).aestronglyMeasurable).const_smul
        (((δ / ((k : ℝ) + 2) : ℝ) : ℂ))⁻¹
    · have hne : ∀ k : ℕ, ((δ / ((k : ℝ) + 2) : ℝ) : ℂ) ≠ 0 := fun k ↦
        Complex.ofReal_ne_zero.mpr (div_ne_zero hδ.ne' (by positivity))
      exact (hhasDeriv _ (circleMap_mem_sphere' 0 r θ) ζ₀
        (mem_ball_self hδ)).tendsto_slope_zero.comp
        (tendsto_nhdsWithin_iff.2 ⟨h0_cplx, Eventually.of_forall hne⟩)
  have hF_meas : ∀ᶠ x in 𝓝 ζ₀,
      AEStronglyMeasurable (fun θ : ℝ ↦ F x (circleMap 0 r θ))
        (volume.restrict (Ι 0 (2 * π))) := by
    filter_upwards [ball_mem_nhds ζ₀ hδ] with x hx
    exact (intervalIntegrable_iff.1 (hF_int x hx)).aestronglyMeasurable
  have hmain := (hasDerivAt_circleIntegral_of_dominated_loc_of_deriv_le (c := 0) (R := r)
    (F := F) (F' := F') (x₀ := ζ₀) (s := ball ζ₀ δ)
    (bound := fun z ↦ (2 * (K_bound / δ) / |r|) * |g z|)
    (ball_mem_nhds ζ₀ hδ) hF_meas (hF_int ζ₀ (mem_ball_self hδ)) hF'_meas
    (fun z hz x hx ↦ by
      simp only [F', norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat,
        mem_sphere_zero_iff_norm.1 hz]
      calc |g z| * (2 * ‖deriv (fun w ↦ annulusPrimeKernel ρ w z) x‖) / |r|
          ≤ |g z| * (2 * (K_bound / δ)) / |r| := by gcongr; exact hderiv_le z hz x hx
        _ = (2 * (K_bound / δ) / |r|) * |g z| := by ring)
    (hg.abs.const_smul (a := 2 * (K_bound / δ) / |r|)) hhasDeriv).2
  exact hmain.differentiableAt.differentiableWithinAt

/-- Interior holomorphy: for `|ρ| < 1` and circle-integrable real boundary functions `Ψ₀` on
`C(0, 1)` and `Ψ₁` on `C(0, ρ)`, `ζ ↦ annulusSchwarzIntegral Ψ₀ Ψ₁ D ρ ζ` is complex-differentiable
on the open annulus `{ζ : ℂ | |ρ| < ‖ζ‖ ∧ ‖ζ‖ < 1}`. -/
theorem differentiableOn_annulusSchwarzIntegral {Ψ₀ Ψ₁ : ℂ → ℝ} (D : ℝ) {ρ : ℝ} (hρ : |ρ| < 1)
    (h₀ : CircleIntegrable Ψ₀ 0 1) (h₁ : CircleIntegrable Ψ₁ 0 ρ) :
    DifferentiableOn ℂ (annulusSchwarzIntegral Ψ₀ Ψ₁ D ρ) {ζ : ℂ | |ρ| < ‖ζ‖ ∧ ‖ζ‖ < 1} := by
  have hdom : {ζ : ℂ | |ρ| < ‖ζ‖ ∧ ‖ζ‖ < 1} = ball 0 1 \ closedBall 0 |ρ| := by
    ext ζ; simp [and_comm]
  rw [hdom]
  have hd_out := differentiableOn_circleIntegral_mul_annulusPrimeKernel hρ one_ne_zero
    (Or.inl abs_one) h₀ 1
  have hd_inn : DifferentiableOn ℂ (fun ζ ↦ ∮ z in C(0, ρ),
      ((Ψ₁ z + annulusCompatibilityOffset Ψ₀ Ψ₁ ρ : ℝ) : ℂ) *
        annulusSchwarzKernelInner ρ ζ z / z) (ball 0 1 \ closedBall 0 |ρ|) := by
    rcases eq_or_ne ρ 0 with rfl | hρ₀
    · simp only [circleIntegral.integral_radius_zero]; exact differentiableOn_const 0
    · simpa [annulusSchwarzKernelInner_def] using
        differentiableOn_circleIntegral_mul_annulusPrimeKernel hρ hρ₀ (Or.inr rfl)
          (h₁.add (circleIntegrable_const _ 0 ρ)) 0
  have heq : annulusSchwarzIntegral Ψ₀ Ψ₁ D ρ = fun ζ ↦
      (1 / (2 * Real.pi : ℂ)) *
          (∮ z in C(0, 1), (Ψ₀ z : ℂ) * (2 * annulusPrimeKernel ρ ζ z - 1) / z) -
        (1 / (2 * Real.pi : ℂ)) *
          (∮ z in C(0, ρ), ((Ψ₁ z + annulusCompatibilityOffset Ψ₀ Ψ₁ ρ : ℝ) : ℂ) *
            annulusSchwarzKernelInner ρ ζ z / z) + (D : ℂ) := by
    funext ζ; simp [annulusSchwarzIntegral_def, annulusSchwarzKernelOuter_def]
  rw [heq]
  exact ((hd_out.const_mul _).sub (hd_inn.const_mul _)).add_const _

/-- Uniqueness up to an additive real constant: if two functions `f, g : ℂ → ℂ` are holomorphic
on the open annulus `ball 0 1 \ closedBall 0 |ρ|` (`|ρ| < 1`), continuous on the closed annulus
`closedBall 0 1 \ ball 0 |ρ|`, and have equal imaginary parts on both boundary circles
`sphere 0 |ρ| ∪ sphere 0 1`, then `f` and `g` differ by a global real constant on the closed
annulus. -/
theorem exists_eq_add_ofReal_of_annulusBoundary_im_eq {ρ : ℝ} (hρ : |ρ| < 1) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1 \ closedBall 0 |ρ|))
    (hg : DifferentiableOn ℂ g (ball 0 1 \ closedBall 0 |ρ|))
    (hfc : ContinuousOn f (closedBall 0 1 \ ball 0 |ρ|))
    (hgc : ContinuousOn g (closedBall 0 1 \ ball 0 |ρ|))
    (hbd : ∀ z ∈ sphere (0 : ℂ) |ρ| ∪ sphere 0 1, (f z).im = (g z).im) :
    ∃ c : ℝ, ∀ z ∈ closedBall (0 : ℂ) 1 \ ball 0 |ρ|, f z = g z + c := by
  obtain ⟨c, hc⟩ := TauCeti.Complex.exists_eq_ofReal_of_im_eq_zero_on_annulus_boundary
    (abs_nonneg ρ) hρ (hf.sub hg) (hfc.sub hgc) fun z hz ↦ by
      simp [Complex.sub_im, hbd z hz]
  refine ⟨c, fun z hz ↦ ?_⟩
  have hcz : f z - g z = (c : ℂ) := hc z hz
  linear_combination hcz

end HolomorphyAndUniqueness

section UnitDiscLimit

private lemma abs_circleAverage_le_of_le {f : ℂ → ℝ} {r M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ z ∈ sphere (0 : ℂ) |r|, |f z| ≤ M) :
    |Real.circleAverage f 0 r| ≤ M := by
  by_cases hi : CircleIntegrable f 0 r
  · exact Real.abs_circleAverage_le_circleAverage_abs.trans
      (Real.circleAverage_mono_on_of_le_circle hi.abs hf)
  · rw [Real.circleAverage.integral_undef hi, abs_zero]; exact hM

/-- Simply connected (`ρ → 0`) limit: if `Ψ₀` is continuous on `C(0, 1)` and `Ψ₁` is bounded on an
open disc around `0`, then for every `ζ` with `0 < ‖ζ‖ < 1`,
`annulusSchwarzIntegral Ψ₀ Ψ₁ D ρ ζ` converges as `ρ → 0` to the classical unit-disc Schwarz
integral `(1 / (2 * π)) * ∮ ζ' in C(0, 1), Ψ₀(ζ') * ((ζ' + ζ) / (ζ' - ζ)) / ζ' + D`. -/
theorem tendsto_annulusSchwarzIntegral_zero {Ψ₀ Ψ₁ : ℂ → ℝ} (D : ℝ)
    (h₀ : ContinuousOn Ψ₀ (sphere 0 1))
    (h₁ : ∃ R M : ℝ, 0 < R ∧ ∀ z ∈ ball (0 : ℂ) R, |Ψ₁ z| ≤ M)
    {ζ : ℂ} (hζ₀ : ζ ≠ 0) (hζ₁ : ‖ζ‖ < 1) :
    Tendsto (fun ρ ↦ annulusSchwarzIntegral Ψ₀ Ψ₁ D ρ ζ) (𝓝 0)
      (𝓝 ((1 / (2 * Real.pi : ℂ)) *
        (∮ ζ' in C(0, 1), (Ψ₀ ζ' : ℂ) * ((ζ' + ζ) / (ζ' - ζ)) / ζ') + (D : ℂ))) := by
  have hζ_pos : 0 < ‖ζ‖ := norm_pos_iff.2 hζ₀
  obtain ⟨M₀, hM₀⟩ := (isCompact_sphere (0 : ℂ) 1).bddAbove_image h₀.abs
  set K₀ : ℝ := max M₀ 0
  have hK₀_nn : 0 ≤ K₀ := le_max_right _ _
  have hΨ₀_le : ∀ z ∈ sphere (0 : ℂ) 1, |Ψ₀ z| ≤ K₀ := fun z hz ↦
    (hM₀ ⟨z, hz, rfl⟩).trans (le_max_left _ _)
  -- 1. Uniform convergence of the outer integrand on `sphere 0 1`.
  have hout : Tendsto
      (fun ρ : ℝ ↦ ∮ z in C(0, 1), (Ψ₀ z : ℂ) * annulusSchwarzKernelOuter ρ ζ z / z) (𝓝 0)
      (𝓝 (∮ z in C(0, 1), (Ψ₀ z : ℂ) * ((z + ζ) / (z - ζ)) / z)) := by
    apply TendstoUniformlyOn.tendsto_circleIntegral_of_continuousOn zero_le_one
    · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hζ_pos] with ρ hρ_ball
      have hρ_lt : |ρ| < ‖ζ‖ := by simpa [Metric.mem_ball, Real.dist_eq] using hρ_ball
      have hK_cont := continuousOn_annulusPrimeKernel_right_of_sphere (hρ_lt.trans hζ₁) hρ_lt hζ₁
        one_ne_zero (Or.inl abs_one)
      rw [abs_one] at hK_cont
      refine (((Complex.continuous_ofReal.comp_continuousOn h₀).mul
        ((continuousOn_const.mul hK_cont).sub continuousOn_const)).div
        continuousOn_id fun z hz ↦ norm_pos_iff.1 (by simp [mem_sphere_zero_iff_norm.1 hz])).congr
        fun z _ ↦ rfl
    · rw [Metric.tendstoUniformlyOn_iff]
      set C_out : ℝ := ‖ζ‖ + ‖ζ‖⁻¹
      have hq_lim : Tendsto (fun ρ : ℝ ↦ |ρ| ^ 2) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_abs.tendsto (0 : ℝ)).pow 2
      have hmaj_lim : Tendsto (fun ρ : ℝ ↦ 4 * K₀ * C_out * (|ρ| ^ 2 / (1 - |ρ| ^ 2)))
          (𝓝 0) (𝓝 0) := by
        have hdiv := hq_lim.div (tendsto_const_nhds.sub hq_lim) (by norm_num : (1 : ℝ) - 0 ≠ 0)
        simpa using (tendsto_const_nhds (x := 4 * K₀ * C_out)).mul hdiv
      intro ε hε
      have hev2 : ∀ᶠ ρ : ℝ in 𝓝 0, |ρ| ^ 2 * C_out ≤ 1 / 2 :=
        (by simpa using hq_lim.mul_const C_out :
          Tendsto (fun ρ : ℝ ↦ |ρ| ^ 2 * C_out) (𝓝 0) (𝓝 0)).eventually
          (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
      filter_upwards [hmaj_lim.eventually (gt_mem_nhds hε), hev2,
        Metric.ball_mem_nhds (0 : ℝ) one_pos] with ρ hε_lt hρC hρ1 z hz
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hρ1
      have hzn : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
      have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
      have hζz : ζ ≠ z := fun h ↦ by linarith [h ▸ hzn]
      have hdiff_eq : (Ψ₀ z : ℂ) * ((z + ζ) / (z - ζ)) / z -
          (Ψ₀ z : ℂ) * annulusSchwarzKernelOuter ρ ζ z / z =
          -(2 * (Ψ₀ z : ℂ) / z) * (annulusPrimeKernel ρ ζ z - (1 - ζ / z)⁻¹) := by
        rw [← annulusSchwarzKernelOuter_zero hz0 hζz, annulusSchwarzKernelOuter_def,
          annulusSchwarzKernelOuter_def, annulusPrimeKernel_zero hz0]
        have h1 : 1 - ζ / z ≠ 0 := sub_ne_zero.2 fun h0 ↦ hζz ((div_eq_one_iff_eq hz0).1 h0.symm)
        have h2 : ζ - z ≠ 0 := sub_ne_zero.2 hζz
        field_simp; ring
      rw [dist_eq_norm, hdiff_eq, norm_mul, norm_neg, norm_div, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_eq_abs, hzn, div_one]
      have htail_le : ‖annulusPrimeKernel ρ ζ z - (1 - ζ / z)⁻¹‖ ≤
          2 * C_out * (|ρ| ^ 2 / (1 - |ρ| ^ 2)) := by
        have hb := norm_annulusPrimeKernel_tail_le hρ1 (w := ζ) (z := z)
          (a := |ρ| ^ 2 * ‖ζ‖) (b := |ρ| ^ 2 * ‖ζ‖⁻¹) (δ := 1 / 2)
          (by positivity) (by positivity) (by norm_num)
          (by rw [norm_div, hzn, div_one]) (by rw [norm_div, hzn, one_div])
          ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (inv_nonneg.2 hζ_pos.le))
            (sq_nonneg _)).trans hρC)
          ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hζ_pos.le) (sq_nonneg _)).trans hρC)
        exact hb.trans_eq (by simp only [C_out]; ring)
      calc 2 * |Ψ₀ z| * ‖annulusPrimeKernel ρ ζ z - (1 - ζ / z)⁻¹‖
          ≤ 2 * K₀ * (2 * C_out * (|ρ| ^ 2 / (1 - |ρ| ^ 2))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hΨ₀_le z hz) zero_le_two) htail_le
              (norm_nonneg _) (by positivity)
        _ = 4 * K₀ * C_out * (|ρ| ^ 2 / (1 - |ρ| ^ 2)) := by ring
        _ < ε := hε_lt
  -- 2. Vanishing of the inner contour integral as `ρ → 0`.
  obtain ⟨R₁, M₁, hR₁_pos, hΨ₁_le⟩ := h₁
  set K₁ : ℝ := max M₁ 0
  have hK₁_nn : 0 ≤ K₁ := le_max_right _ _
  set L : ℝ := K₀ + 2 * K₁
  have hL_nn : 0 ≤ L := by positivity
  set δ₀ : ℝ := min (min R₁ (‖ζ‖ / 2)) (min (1 / 2) (1 / (4 * (‖ζ‖ + ‖ζ‖⁻¹))))
  have hδ₀_pos : 0 < δ₀ := by simp only [δ₀]; positivity
  have hinn : Tendsto (fun ρ : ℝ ↦ ∮ z in C(0, ρ),
      ((Ψ₁ z + annulusCompatibilityOffset Ψ₀ Ψ₁ ρ : ℝ) : ℂ) *
        annulusSchwarzKernelInner ρ ζ z / z) (𝓝 0) (𝓝 0) := by
    have hmaj_inn : Tendsto (fun ρ : ℝ ↦
        8 * Real.pi * L * (|ρ| / ‖ζ‖ + (‖ζ‖ + ‖ζ‖⁻¹) * (|ρ| / (1 - |ρ| ^ 2)))) (𝓝 0) (𝓝 0) := by
      have habs : Tendsto (fun ρ : ℝ ↦ |ρ|) (𝓝 (0 : ℝ)) (𝓝 0) :=
        by simpa using continuous_abs.tendsto (0 : ℝ)
      have hq : Tendsto (fun ρ : ℝ ↦ |ρ| ^ 2) (𝓝 (0 : ℝ)) (𝓝 0) := by simpa using habs.pow 2
      have h1 := habs.div_const ‖ζ‖
      have h2 := (tendsto_const_nhds (x := ‖ζ‖ + ‖ζ‖⁻¹)).mul
        (habs.div (tendsto_const_nhds.sub hq) (by norm_num : (1 : ℝ) - 0 ≠ 0))
      simpa using (tendsto_const_nhds (x := 8 * Real.pi * L)).mul (h1.add h2)
    refine tendsto_iff_norm_sub_tendsto_zero.2 <|
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj_inn
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ₀_pos] with ρ hρ_ball
    rw [sub_zero]
    rcases eq_or_ne ρ 0 with rfl | hρ₀
    · simp only [circleIntegral.integral_radius_zero, norm_zero, abs_zero, zero_div, zero_pow
        two_ne_zero, sub_zero, mul_zero, add_zero, le_refl]
    · have hρ_pos : 0 < |ρ| := abs_pos.2 hρ₀
      have hρ_δ : |ρ| < δ₀ := by simpa [Metric.mem_ball, Real.dist_eq] using hρ_ball
      have hρ_R₁ : |ρ| < R₁ := hρ_δ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hρ_ζ2 : |ρ| < ‖ζ‖ / 2 := hρ_δ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have hρ_half : |ρ| < 1 / 2 := hρ_δ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hρ_C : |ρ| < 1 / (4 * (‖ζ‖ + ‖ζ‖⁻¹)) :=
        hρ_δ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hρ1 : |ρ| < 1 := by linarith
      have hq1 : |ρ| ^ 2 < 1 := pow_lt_one₀ hρ_pos.le hρ1 two_ne_zero
      have hΨ₁_sph : ∀ z ∈ sphere (0 : ℂ) |ρ|, |Ψ₁ z| ≤ K₁ := fun z hz ↦
        (hΨ₁_le z (mem_ball_zero_iff.2 ((mem_sphere_zero_iff_norm.1 hz).trans_lt hρ_R₁))).trans
          (le_max_left _ _)
      have hoff_le : |annulusCompatibilityOffset Ψ₀ Ψ₁ ρ| ≤ K₀ + K₁ := by
        rw [annulusCompatibilityOffset_def]
        exact (abs_sub _ _).trans (add_le_add
          (abs_circleAverage_le_of_le hK₀_nn (by simpa using hΨ₀_le))
          (abs_circleAverage_le_of_le hK₁_nn hΨ₁_sph))
      have hK_inn : ∀ z ∈ sphere (0 : ℂ) |ρ|,
          ‖annulusPrimeKernel ρ ζ z‖ ≤
            2 * (|ρ| / ‖ζ‖ + (‖ζ‖ + ‖ζ‖⁻¹) * (|ρ| / (1 - |ρ| ^ 2))) := fun z hz ↦ by
        have hzn : ‖z‖ = |ρ| := mem_sphere_zero_iff_norm.1 hz
        have hz0 : z ≠ 0 := norm_pos_iff.1 (hzn ▸ hρ_pos)
        have hfront : ‖(1 - ζ / z)⁻¹‖ ≤ 2 * (|ρ| / ‖ζ‖) := by
          have hsub_ge : ‖ζ‖ / 2 ≤ ‖z - ζ‖ := by
            have htri := norm_sub_norm_le ζ z; rw [norm_sub_rev] at htri; linarith
          rw [one_sub_div_inv_eq_div_sub hz0 (norm_pos_iff.1 (by linarith)), norm_div, hzn]
          calc |ρ| / ‖z - ζ‖ ≤ |ρ| / (‖ζ‖ / 2) :=
                div_le_div_of_nonneg_left hρ_pos.le (by positivity) hsub_ge
            _ = 2 * (|ρ| / ‖ζ‖) := by ring
        have hC_mul : |ρ| * (‖ζ‖ + ‖ζ‖⁻¹) ≤ 1 / 2 := by
          have hlt := mul_lt_mul_of_pos_right hρ_C (by positivity : 0 < ‖ζ‖ + ‖ζ‖⁻¹)
          have heq : 1 / (4 * (‖ζ‖ + ‖ζ‖⁻¹)) * (‖ζ‖ + ‖ζ‖⁻¹) = 1 / 4 := by
            field_simp [(by positivity : ‖ζ‖ + ‖ζ‖⁻¹ ≠ 0)]
          linarith
        have htsum_le : ‖annulusPrimeKernel ρ ζ z - (1 - ζ / z)⁻¹‖ ≤
            2 * (‖ζ‖ + ‖ζ‖⁻¹) * (|ρ| / (1 - |ρ| ^ 2)) := by
          have hρ3_le : |ρ| ^ 2 * (|ρ| / ‖ζ‖) ≤ |ρ| * ‖ζ‖⁻¹ := by
            calc |ρ| ^ 2 * (|ρ| / ‖ζ‖) = |ρ| ^ 2 * (|ρ| * ‖ζ‖⁻¹) := by rw [div_eq_mul_inv]
              _ ≤ 1 * (|ρ| * ‖ζ‖⁻¹) := mul_le_mul_of_nonneg_right hq1.le (by positivity)
              _ = |ρ| * ‖ζ‖⁻¹ := one_mul _
          have hb := norm_annulusPrimeKernel_tail_le hρ1 (w := ζ) (z := z)
            (a := |ρ| * ‖ζ‖) (b := |ρ| * ‖ζ‖⁻¹) (δ := 1 / 2)
            (by positivity) (by positivity) (by norm_num)
            (by rw [norm_div, hzn]; exact le_of_eq (by field_simp [hρ_pos.ne']))
            (by rw [norm_div, hzn]; exact hρ3_le)
            ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (inv_nonneg.2 hζ_pos.le))
              hρ_pos.le).trans hC_mul)
            ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hζ_pos.le)
              hρ_pos.le).trans hC_mul)
          exact hb.trans_eq (by ring)
        calc ‖annulusPrimeKernel ρ ζ z‖
            = ‖(1 - ζ / z)⁻¹ + (annulusPrimeKernel ρ ζ z - (1 - ζ / z)⁻¹)‖ := by ring_nf
          _ ≤ ‖(1 - ζ / z)⁻¹‖ + ‖annulusPrimeKernel ρ ζ z - (1 - ζ / z)⁻¹‖ := norm_add_le _ _
          _ ≤ 2 * (|ρ| / ‖ζ‖) + 2 * (‖ζ‖ + ‖ζ‖⁻¹) * (|ρ| / (1 - |ρ| ^ 2)) :=
              add_le_add hfront htsum_le
          _ = 2 * (|ρ| / ‖ζ‖ + (‖ζ‖ + ‖ζ‖⁻¹) * (|ρ| / (1 - |ρ| ^ 2))) := by ring
      set B : ℝ := |ρ| / ‖ζ‖ + (‖ζ‖ + ‖ζ‖⁻¹) * (|ρ| / (1 - |ρ| ^ 2))
      have hint_le := circleIntegral.norm_integral_le_of_norm_le_const' (c := (0 : ℂ)) (R := ρ)
        (C := 4 * L * B / |ρ|)
        (f := fun z ↦ ((Ψ₁ z + annulusCompatibilityOffset Ψ₀ Ψ₁ ρ : ℝ) : ℂ) *
          annulusSchwarzKernelInner ρ ζ z / z)
        fun z hz ↦ by
          rw [annulusSchwarzKernelInner_def, norm_div, norm_mul, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, Complex.norm_ofNat, mem_sphere_zero_iff_norm.1 hz]
          have hψ_le : |Ψ₁ z + annulusCompatibilityOffset Ψ₀ Ψ₁ ρ| ≤ L :=
            (abs_add_le _ _).trans ((add_le_add (hΨ₁_sph z hz) hoff_le).trans_eq
              (by simp only [L]; ring))
          calc |Ψ₁ z + annulusCompatibilityOffset Ψ₀ Ψ₁ ρ| * (2 * ‖annulusPrimeKernel ρ ζ z‖) / |ρ|
              ≤ L * (2 * (2 * B)) / |ρ| :=
                div_le_div_of_nonneg_right (mul_le_mul hψ_le
                  (mul_le_mul_of_nonneg_left (hK_inn z hz) zero_le_two)
                  (by positivity) hL_nn) hρ_pos.le
            _ = 4 * L * B / |ρ| := by ring
      calc _ ≤ 2 * Real.pi * |ρ| * (4 * L * B / |ρ|) := hint_le
        _ = 8 * Real.pi * L * B := by field_simp [hρ_pos.ne']; ring
  have hlim := ((tendsto_const_nhds (x := (1 / (2 * Real.pi : ℂ)))).mul hout).sub
    ((tendsto_const_nhds (x := (1 / (2 * Real.pi : ℂ)))).mul hinn) |>.add
    (tendsto_const_nhds (x := (D : ℂ)))
  simpa only [← annulusSchwarzIntegral_def, mul_zero, sub_zero] using hlim

end UnitDiscLimit

section Examples

/-- Non-vacuity witness: at `ρ = 1 / 2`, `ζ = (3 / 4 : ℂ)`, and zero boundary data,
`annulusSchwarzIntegral 0 0 0 (1 / 2) (3 / 4) = 0`. -/
theorem annulusSchwarzIntegral_zero_witness :
    annulusSchwarzIntegral (fun _ ↦ 0) (fun _ ↦ 0) 0 (1 / 2) (3 / 4 : ℂ) = 0 := by
  have h := annulusSchwarzIntegral_const (Ψ₀ := fun _ ↦ 0) (Ψ₁ := fun _ ↦ 0)
    (c₀ := 0) (c₁ := 0) (D := 0) (ρ := 1 / 2) (ζ := (3 / 4 : ℂ))
    (by norm_num) (by norm_num) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (by norm_num) (by norm_num)
  simpa using h

/-- Non-vacuity witness on nontrivial constant boundary data: at `ρ = 1 / 2`, `ζ = (3 / 4 : ℂ)`,
`Ψ₀ = 2`, `Ψ₁ = -3`, and `D = 5`, the compatibility offset is `5` and
`annulusSchwarzIntegral (fun _ ↦ 2) (fun _ ↦ -3) 5 (1 / 2) (3 / 4) = 5 + 2 * I`. -/
theorem annulusSchwarzIntegral_const_witness :
    annulusCompatibilityOffset (fun _ ↦ (2 : ℝ)) (fun _ ↦ (-3 : ℝ)) (1 / 2) = 5 ∧
      annulusSchwarzIntegral (fun _ ↦ 2) (fun _ ↦ -3) 5 (1 / 2) (3 / 4 : ℂ) =
        5 + 2 * Complex.I := by
  refine ⟨by rw [annulusCompatibilityOffset_const]; norm_num, ?_⟩
  rw [annulusSchwarzIntegral_const (c₀ := 2) (c₁ := -3) (by norm_num) (by norm_num)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (by norm_num) (by norm_num)]
  push_cast; ring

end Examples

end Complex
