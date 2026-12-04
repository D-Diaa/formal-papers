module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp

import PaperLib.Analysis.ODE.PlanarStability
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Quadratic Delay Characteristic Quasipolynomials and Spectral Abscissa

This module develops the foundational spectral theory for second-order scalar linear delay
characteristic quasipolynomials
$$
  D_{p, q, r, s, \tau}(\lambda)
  = \lambda^2 + p \lambda + q + (r \lambda + s)\mathrm{e}^{-\tau \lambda}
$$
over $\mathbb{C}$ with real coefficients $p, q, r, s, \tau \in \mathbb{R}$, together with the
associated spectral abscissa $\alpha(p, q, r, s, \tau) = \sup\{\mathrm{Re}\,\lambda \mid
D_{p, q, r, s, \tau}(\lambda) = 0\}$ and a general cofinite envelope-attainment lemma, under
standard Lean axioms:

1. **Quadratic delay characteristic function (`PaperLib.ODE.quadDelayCharFun`)**: definition,
   `@[grind =]` application, boundary values, conjugation, regularity, and delay-free
   Routh–Hurwitz equivalence (`PaperLib.ODE.quadDelayCharFun_zero_delay_forall_re_neg_iff`).
2. **A priori root bounds**: right-half-plane modulus and real-part upper bounds for $\tau \ge 0$.
3. **Elementary contractive root existence (`PaperLib.ODE.exists_quadDelayCharFun_eq_zero`)**:
   quadratic formula when $\tau = 0$ or $r = s = 0$, and `ContractingWith.fixedPoint` when
   $\tau > 0$, $(r, s) \neq (0, 0)$.
4. **Spectral abscissa (`PaperLib.ODE.quadDelaySpectralAbscissa`)**: compactness attainment, upper
   bound, half-plane characterizations, and zero-delay Routh–Hurwitz equivalence.
5. **Cofinite envelope attainment (`PaperLib.ODE.exists_apply_eq_iSup_of_eventually_lt`)**.
6. **Concrete stability examples and delay-induced destabilization**: stable and unstable
   positive-delay examples and
   `PaperLib.ODE.exists_quadDelaySpectralAbscissa_delay_destabilization`.

## Main definitions

* `PaperLib.ODE.quadDelayCharFun`: quadratic delay characteristic quasipolynomial
  `lam ^ 2 + p * lam + q + (r * lam + s) * Complex.exp (-τ * lam)`.
* `PaperLib.ODE.quadDelaySpectralAbscissa`: spectral abscissa
  `sSup {σ : ℝ | ∃ lam : ℂ, quadDelayCharFun p q r s τ lam = 0 ∧ lam.re = σ}`.

## Main results

* `PaperLib.ODE.quadDelayCharFun_def`, `PaperLib.ODE.quadDelayCharFun_apply`,
  `PaperLib.ODE.quadDelayCharFun_zero`, `PaperLib.ODE.quadDelayCharFun_zero_delay`,
  `PaperLib.ODE.quadDelayCharFun_zero_coeff`, `PaperLib.ODE.quadDelayCharFun_conj`,
  `PaperLib.ODE.continuous_quadDelayCharFun`, `PaperLib.ODE.differentiable_quadDelayCharFun`,
  `PaperLib.ODE.quadDelayCharFun_zero_delay_forall_re_neg_iff`.
* `PaperLib.ODE.norm_le_of_quadDelayCharFun_eq_zero`,
  `PaperLib.ODE.re_le_of_quadDelayCharFun_eq_zero_of_nonneg`.
* `PaperLib.ODE.exists_quadDelayCharFun_eq_zero`.
* `PaperLib.ODE.quadDelaySpectralAbscissa_def`,
  `PaperLib.ODE.exists_quadDelayCharFun_eq_zero_re_eq_spectralAbscissa`,
  `PaperLib.ODE.re_le_quadDelaySpectralAbscissa`, `PaperLib.ODE.quadDelaySpectralAbscissa_lt_iff`,
  `PaperLib.ODE.quadDelaySpectralAbscissa_pos_iff`,
  `PaperLib.ODE.quadDelaySpectralAbscissa_zero_delay_neg_iff`.
* `PaperLib.ODE.exists_apply_eq_iSup_of_eventually_lt`.
* `PaperLib.ODE.exists_quadDelaySpectralAbscissa_delay_destabilization`.

## References

* J. K. Hale and S. M. Verduyn Lunel, *Introduction to Functional Differential Equations*, Springer,
  1993, `doi:10.1007/978-1-4612-4342-7`.
* K. Gu, V. L. Kharitonov, and J. Chen, *Stability of Time-Delay Systems*, Birkhäuser, 2003,
  `doi:10.1007/978-1-4612-0039-0`.
* E. Beretta and Y. Kuang, *Geometric Stability Switch Criteria in Delay Differential Systems with
  Delay Dependent Parameters*, SIAM J. Math. Anal. **33** (2002), 1144–1165,
  `doi:10.1137/s0036141000376086`.
* S. Ruan and J. Wei, *On the zeros of transcendental functions with applications to stability of
  delay differential equations with two delays*, Dyn. Contin. Discrete Impuls. Syst. Ser. A Math.
  Anal. (2003).
* H. W. Hethcote, *Error Bounds for Asymptotic Approximations of Zeros of Transcendental
  Functions*, SIAM J. Math. Anal. **1** (1970), `doi:10.1137/0501015`.
-/

public section

open Filter Metric Set
open scoped NNReal Topology

namespace PaperLib.ODE

/-! ### 1. Quadratic Delay Characteristic Function and Basic API -/

section QuadDelayCharFun

/-- The characteristic quasipolynomial
`lam ^ 2 + p * lam + q + (r * lam + s) * exp (-τ * lam)` of a second-order scalar linear
delay differential equation. -/
noncomputable def quadDelayCharFun (p q r s τ : ℝ) (lam : ℂ) : ℂ :=
  lam ^ 2 + (p : ℂ) * lam + (q : ℂ) +
    ((r : ℂ) * lam + (s : ℂ)) * Complex.exp (-(τ : ℂ) * lam)

/-- Explicit defining formula for `PaperLib.ODE.quadDelayCharFun`. -/
theorem quadDelayCharFun_def (p q r s τ : ℝ) :
    quadDelayCharFun p q r s τ = fun lam : ℂ ↦
      lam ^ 2 + (p : ℂ) * lam + (q : ℂ) +
        ((r : ℂ) * lam + (s : ℂ)) * Complex.exp (-(τ : ℂ) * lam) := by rfl

/-- Pointwise evaluation formula for `PaperLib.ODE.quadDelayCharFun`. -/
@[grind =]
theorem quadDelayCharFun_apply (p q r s τ : ℝ) (lam : ℂ) :
    quadDelayCharFun p q r s τ lam =
      lam ^ 2 + (p : ℂ) * lam + (q : ℂ) +
        ((r : ℂ) * lam + (s : ℂ)) * Complex.exp (-(τ : ℂ) * lam) := by rfl

/-- Evaluation of `PaperLib.ODE.quadDelayCharFun` at `lam = 0`. -/
theorem quadDelayCharFun_zero (p q r s τ : ℝ) :
    quadDelayCharFun p q r s τ 0 = (q : ℂ) + (s : ℂ) := by simp [quadDelayCharFun_apply]

/-- At zero delay `τ = 0`, `PaperLib.ODE.quadDelayCharFun` reduces to the quadratic polynomial
`lam ^ 2 + (p + r) * lam + (q + s)`. -/
theorem quadDelayCharFun_zero_delay (p q r s : ℝ) (lam : ℂ) :
    quadDelayCharFun p q r s 0 lam =
      lam ^ 2 + ((p + r : ℝ) : ℂ) * lam + ((q + s : ℝ) : ℂ) := by
  simp only [quadDelayCharFun_apply, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero,
    mul_one, Complex.ofReal_add]
  ring

/-- When both delay coefficients vanish (`r = 0`, `s = 0`), `PaperLib.ODE.quadDelayCharFun`
reduces to `lam ^ 2 + p * lam + q`. -/
theorem quadDelayCharFun_zero_coeff (p q τ : ℝ) (lam : ℂ) :
    quadDelayCharFun p q 0 0 τ lam = lam ^ 2 + (p : ℂ) * lam + (q : ℂ) := by
  simp [quadDelayCharFun_apply]

/-- Complex conjugation symmetry of `PaperLib.ODE.quadDelayCharFun` with real coefficients. -/
theorem quadDelayCharFun_conj (p q r s τ : ℝ) (lam : ℂ) :
    quadDelayCharFun p q r s τ (starRingEnd ℂ lam) =
      starRingEnd ℂ (quadDelayCharFun p q r s τ lam) := by
  have hexp : Complex.exp (-(τ : ℂ) * starRingEnd ℂ lam) =
      starRingEnd ℂ (Complex.exp (-(τ : ℂ) * lam)) := by
    rw [← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal]
  simp only [quadDelayCharFun_apply, map_add, map_mul, map_pow, Complex.conj_ofReal, hexp]

/-- Continuity of `PaperLib.ODE.quadDelayCharFun p q r s τ` on `ℂ`. -/
@[fun_prop]
theorem continuous_quadDelayCharFun (p q r s τ : ℝ) : Continuous (quadDelayCharFun p q r s τ) :=
  (((continuous_id.pow 2).add (continuous_const.mul continuous_id)).add continuous_const).add
    (((continuous_const.mul continuous_id).add continuous_const).mul
      (Complex.continuous_exp.comp (continuous_const.mul continuous_id)))

/-- Complex differentiability of `PaperLib.ODE.quadDelayCharFun p q r s τ` on `ℂ`. -/
@[fun_prop]
theorem differentiable_quadDelayCharFun (p q r s τ : ℝ) :
    Differentiable ℂ (quadDelayCharFun p q r s τ) :=
  (((differentiable_id.pow 2).add (differentiable_const _ |>.mul differentiable_id)).add
    (differentiable_const _)).add
    (((differentiable_const _ |>.mul differentiable_id).add (differentiable_const _)).mul
      (Complex.differentiable_exp.comp (differentiable_const _ |>.mul differentiable_id)))

/-- **Delay-free Routh–Hurwitz criterion**: at `τ = 0`, every root of
`PaperLib.ODE.quadDelayCharFun p q r s 0` has strictly negative real part iff
`0 < p + r ∧ 0 < q + s`. -/
theorem quadDelayCharFun_zero_delay_forall_re_neg_iff (p q r s : ℝ) :
    (∀ lam : ℂ, quadDelayCharFun p q r s 0 lam = 0 → lam.re < 0) ↔ 0 < p + r ∧ 0 < q + s := by
  simp_rw [quadDelayCharFun_zero_delay]
  exact _root_.ODE.forall_re_neg_of_quadratic_iff (p + r) (q + s)

end QuadDelayCharFun

/-! ### 2. A Priori Root Upper Bounds -/

section RootBounds

/-- **Half-plane modulus bound**: for `0 ≤ τ`, any root `lam` of `quadDelayCharFun p q r s τ`
lying in `{z | σ₀ ≤ z.re}` satisfies
`‖lam‖ ≤ 1 + |p| + |q| + (|r| + |s|) * Real.exp (-τ * σ₀)`. -/
theorem norm_le_of_quadDelayCharFun_eq_zero {p q r s τ σ₀ : ℝ} {lam : ℂ}
    (hτ : 0 ≤ τ) (hσ : σ₀ ≤ lam.re) (hroot : quadDelayCharFun p q r s τ lam = 0) :
    ‖lam‖ ≤ 1 + |p| + |q| + (|r| + |s|) * Real.exp (-τ * σ₀) := by
  rcases le_or_gt ‖lam‖ 1 with hle | hlt
  · have : 0 ≤ |p| + |q| + (|r| + |s|) * Real.exp (-τ * σ₀) := by positivity
    linarith
  · have hnorm_pos : 0 < ‖lam‖ := lt_trans zero_lt_one hlt
    have hsq : lam ^ 2 = -((p : ℂ) * lam + (q : ℂ) +
        ((r : ℂ) * lam + (s : ℂ)) * Complex.exp (-(τ : ℂ) * lam)) := by
      rw [quadDelayCharFun_apply] at hroot; linear_combination hroot
    have hexp_norm : ‖Complex.exp (-(τ : ℂ) * lam)‖ = Real.exp (-τ * lam.re) := by
      rw [Complex.norm_exp]; simp [neg_mul]
    have hnorm_sq : ‖lam‖ ^ 2 ≤
        |p| * ‖lam‖ + |q| + (|r| * ‖lam‖ + |s|) * Real.exp (-τ * lam.re) := calc
      ‖lam‖ ^ 2 = ‖lam ^ 2‖ := (Complex.norm_pow lam 2).symm
      _ = ‖(p : ℂ) * lam + (q : ℂ) +
            ((r : ℂ) * lam + (s : ℂ)) * Complex.exp (-(τ : ℂ) * lam)‖ := by rw [hsq, norm_neg]
      _ ≤ ‖(p : ℂ) * lam + (q : ℂ)‖ +
            ‖((r : ℂ) * lam + (s : ℂ)) * Complex.exp (-(τ : ℂ) * lam)‖ := norm_add_le _ _
      _ ≤ (‖(p : ℂ) * lam‖ + ‖(q : ℂ)‖) +
            (‖(r : ℂ) * lam‖ + ‖(s : ℂ)‖) * ‖Complex.exp (-(τ : ℂ) * lam)‖ := by
          rw [Complex.norm_mul]; gcongr <;> exact norm_add_le _ _
      _ = |p| * ‖lam‖ + |q| + (|r| * ‖lam‖ + |s|) * Real.exp (-τ * lam.re) := by
          simp only [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, hexp_norm]
    have hexp_le : Real.exp (-τ * lam.re) ≤ Real.exp (-τ * σ₀) := by
      simpa only [neg_mul] using Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hσ hτ))
    have hq_le : |q| ≤ |q| * ‖lam‖ := le_mul_of_one_le_right (abs_nonneg q) hlt.le
    have hs_le : |s| ≤ |s| * ‖lam‖ := le_mul_of_one_le_right (abs_nonneg s) hlt.le
    have hmul_le : ‖lam‖ * ‖lam‖ ≤ (|p| + |q| + (|r| + |s|) * Real.exp (-τ * σ₀)) * ‖lam‖ := by
      rw [← sq]
      calc ‖lam‖ ^ 2 ≤ |p| * ‖lam‖ + |q| + (|r| * ‖lam‖ + |s|) * Real.exp (-τ * lam.re) := hnorm_sq
        _ ≤ |p| * ‖lam‖ + |q| * ‖lam‖ + (|r| * ‖lam‖ + |s| * ‖lam‖) * Real.exp (-τ * σ₀) := by
            gcongr
        _ = (|p| + |q| + (|r| + |s|) * Real.exp (-τ * σ₀)) * ‖lam‖ := by ring
    linarith [le_of_mul_le_mul_right hmul_le hnorm_pos]

/-- **Closed right-half-plane root bound**: for `0 ≤ τ`, any root `lam` with `0 ≤ lam.re`
satisfies `‖lam‖ ≤ 1 + |p| + |q| + |r| + |s|` and `lam.re ≤ 1 + |p| + |q| + |r| + |s|`. -/
theorem re_le_of_quadDelayCharFun_eq_zero_of_nonneg {p q r s τ : ℝ} {lam : ℂ}
    (hτ : 0 ≤ τ) (hre : 0 ≤ lam.re) (hroot : quadDelayCharFun p q r s τ lam = 0) :
    ‖lam‖ ≤ 1 + |p| + |q| + |r| + |s| ∧ lam.re ≤ 1 + |p| + |q| + |r| + |s| :=
  have hnorm : ‖lam‖ ≤ 1 + |p| + |q| + |r| + |s| := by
    simpa only [mul_zero, Real.exp_zero, mul_one, add_assoc] using
      norm_le_of_quadDelayCharFun_eq_zero hτ hre hroot
  ⟨hnorm, (Complex.re_le_norm lam).trans hnorm⟩

end RootBounds

/-! ### 3. Elementary Contractive Root Existence -/

section RootExistence

private lemma exists_quadratic_eq_zero (P Q : ℂ) :
    ∃ lam : ℂ, lam ^ 2 + P * lam + Q = 0 := by
  let w : ℂ := Complex.sqrt (P ^ 2 - 4 * Q)
  refine ⟨(-P + w) / 2, ?_⟩
  have hw : w ^ 2 = P ^ 2 - 4 * Q := Complex.cpow_nat_inv_pow (P ^ 2 - 4 * Q) two_ne_zero
  linear_combination (1 / 4 : ℂ) * hw

private lemma norm_clog_le_of_norm_sub_one_le {u : ℂ} (hu : ‖u - 1‖ ≤ 1 / 2) :
    ‖Complex.log u‖ ≤ 2 * ‖u - 1‖ := by
  have hconv : Convex ℝ (Metric.closedBall (1 : ℂ) (1 / 2)) := convex_closedBall 1 (1 / 2)
  have hderiv : ∀ w ∈ Metric.closedBall (1 : ℂ) (1 / 2),
      HasDerivWithinAt Complex.log w⁻¹ (Metric.closedBall (1 : ℂ) (1 / 2)) w := fun w hw ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have hre : (1 - w).re ≤ ‖1 - w‖ := Complex.re_le_norm (1 - w)
    rw [Complex.sub_re, Complex.one_re, norm_sub_rev] at hre
    exact (Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr
      (Or.inl (by linarith)))).hasDerivWithinAt
  have hbound : ∀ w ∈ Metric.closedBall (1 : ℂ) (1 / 2), ‖w⁻¹‖ ≤ 2 := fun w hw ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have htri : ‖(1 : ℂ)‖ - ‖w‖ ≤ ‖(1 : ℂ) - w‖ := norm_sub_norm_le 1 w
    rw [norm_one, norm_sub_rev] at htri; rw [norm_inv]
    exact inv_le_of_inv_le₀ (by positivity) (by linarith)
  simpa only [Complex.log_one, sub_zero] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hconv
      (Metric.mem_closedBall_self (by norm_num)) (by rwa [Metric.mem_closedBall, dist_eq_norm])

private lemma fixedPoint_of_log_contraction {τ y₀ c₀ : ℝ} (hτ : 0 < τ) (hc₀ : 0 < c₀)
    {W W' : ℂ → ℂ}
    (hU : ∀ z ∈ Metric.closedBall (⟨-(Real.log c₀) / τ, y₀⟩ : ℂ) 1,
      ‖(c₀ : ℂ)⁻¹ * W z - 1‖ ≤ min (1 / 2) (τ / 2))
    (hW : ∀ z ∈ Metric.closedBall (⟨-(Real.log c₀) / τ, y₀⟩ : ℂ) 1, HasDerivAt W (W' z) z)
    (hW' : ∀ z ∈ Metric.closedBall (⟨-(Real.log c₀) / τ, y₀⟩ : ℂ) 1, ‖W' z / W z‖ ≤ τ / 2) :
    ∃ z ∈ Metric.closedBall (⟨-(Real.log c₀) / τ, y₀⟩ : ℂ) 1,
      Complex.exp (-(τ : ℂ) * z) = W z * Complex.exp (-Complex.I * ((τ * y₀ : ℝ) : ℂ)) := by
  let z₀ : ℂ := ⟨-(Real.log c₀) / τ, y₀⟩
  let s : Set ℂ := Metric.closedBall z₀ 1
  let T : ℂ → ℂ := fun z ↦ ⟨0, y₀⟩ - (τ : ℂ)⁻¹ * Complex.log (W z)
  have hW_slit : ∀ z ∈ s, W z ∈ Complex.slitPlane := fun z hz ↦ by
    have hu1 : ‖(c₀ : ℂ)⁻¹ * W z - 1‖ ≤ 1 / 2 := (hU z hz).trans (min_le_left _ _)
    have hre_sub : (1 - (c₀ : ℂ)⁻¹ * W z).re ≤ ‖1 - (c₀ : ℂ)⁻¹ * W z‖ := Complex.re_le_norm _
    rw [Complex.sub_re, Complex.one_re, norm_sub_rev] at hre_sub
    have hc_ne : (c₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₀.ne'
    have hW_re : 0 < (W z).re := by
      rw [← mul_inv_cancel_left₀ hc_ne (W z), Complex.re_ofReal_mul]
      exact mul_pos hc₀ (by linarith)
    exact Complex.mem_slitPlane_iff.mpr (Or.inl hW_re)
  have hsT : MapsTo T s s := fun z hz ↦ by
    have hu1 : ‖(c₀ : ℂ)⁻¹ * W z - 1‖ ≤ 1 / 2 := (hU z hz).trans (min_le_left _ _)
    have hu2 : ‖(c₀ : ℂ)⁻¹ * W z - 1‖ ≤ τ / 2 := (hU z hz).trans (min_le_right _ _)
    have hc_ne : (c₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₀.ne'
    have hu_ne : (c₀ : ℂ)⁻¹ * W z ≠ 0 :=
      mul_ne_zero (inv_ne_zero hc_ne) (Complex.slitPlane_ne_zero (hW_slit z hz))
    have hlog_eq : Complex.log (W z) =
        (Real.log c₀ : ℂ) + Complex.log ((c₀ : ℂ)⁻¹ * W z) := by
      conv_lhs => rw [← mul_inv_cancel_left₀ hc_ne (W z)]
      exact Complex.log_ofReal_mul hc₀ hu_ne
    have hz₀_eq : (⟨0, y₀⟩ : ℂ) - (τ : ℂ)⁻¹ * (Real.log c₀ : ℂ) = z₀ := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]
      apply Complex.ext <;> [simp only [z₀, Complex.sub_re, Complex.ofReal_re] ;
        simp only [z₀, Complex.sub_im, Complex.ofReal_im, sub_zero]]
      ring
    have hT_sub : T z - z₀ = -(τ : ℂ)⁻¹ * Complex.log ((c₀ : ℂ)⁻¹ * W z) := by
      dsimp [T]; rw [hlog_eq, mul_add, ← sub_sub, hz₀_eq]; ring
    rw [Metric.mem_closedBall, dist_eq_norm, hT_sub, norm_mul, norm_neg, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ]
    calc τ⁻¹ * ‖Complex.log ((c₀ : ℂ)⁻¹ * W z)‖ ≤ τ⁻¹ * (2 * ‖(c₀ : ℂ)⁻¹ * W z - 1‖) := by
          gcongr; exact norm_clog_le_of_norm_sub_one_le hu1
      _ ≤ τ⁻¹ * (2 * (τ / 2)) := by gcongr
      _ = 1 := by field_simp [hτ.ne']
  have hLip : LipschitzOnWith (1 / 2 : ℝ≥0) T s := by
    refine (convex_closedBall z₀ 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun z ↦ -(τ : ℂ)⁻¹ * (W' z / W z)) ?_ ?_
    · exact fun z hz ↦ by
        simpa only [zero_sub, neg_mul] using ((hasDerivAt_const z (⟨0, y₀⟩ : ℂ)).fun_sub
          (((hW z hz).clog (hW_slit z hz)).const_mul (τ : ℂ)⁻¹)).hasDerivWithinAt
    · exact fun z hz ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
          norm_mul, norm_neg, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ]
        calc τ⁻¹ * ‖W' z / W z‖ ≤ τ⁻¹ * (τ / 2) := by gcongr; exact hW' z hz
          _ = 1 / 2 := by field_simp [hτ.ne']
  have hcomplete : CompleteSpace s := Metric.isClosed_closedBall.isComplete.completeSpace_coe
  have hne : Nonempty s := ⟨⟨z₀, Metric.mem_closedBall_self zero_le_one⟩⟩
  have hContr : ContractingWith (1 / 2 : ℝ≥0) (hsT.restrict T s s) :=
    ⟨by norm_num, fun x y ↦ hLip x.2 y.2⟩
  let zStar : s := hContr.fixedPoint (hsT.restrict T s s)
  have hzStar_fix : T zStar = zStar := congrArg Subtype.val hContr.fixedPoint_isFixedPt
  refine ⟨zStar, zStar.2, ?_⟩
  have hτ_ne : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have h_im_eq : -(τ : ℂ) * (⟨0, y₀⟩ : ℂ) = -Complex.I * ((τ * y₀ : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  have hexp_arg : -(τ : ℂ) * (zStar : ℂ) =
      Complex.log (W zStar) + (-Complex.I * ((τ * y₀ : ℝ) : ℂ)) := calc
    -(τ : ℂ) * (zStar : ℂ) = -(τ : ℂ) * T zStar := by rw [hzStar_fix]
    _ = -(τ : ℂ) * ⟨0, y₀⟩ + Complex.log (W zStar) := by dsimp [T]; field_simp [hτ_ne]; ring
    _ = Complex.log (W zStar) + (-Complex.I * ((τ * y₀ : ℝ) : ℂ)) := by rw [h_im_eq, add_comm]
  rw [hexp_arg, Complex.exp_add,
    Complex.exp_log (Complex.slitPlane_ne_zero (hW_slit zStar zStar.2))]

private lemma asymp_freq_setup {τ a : ℝ} (hτ : 0 < τ) (ha : 0 < a) (θ : ℝ) (k : ℕ) (p q : ℝ) :
    let y : ℕ → ℝ := fun N ↦ (2 * Real.pi * (N : ℝ) + θ) / τ
    let x : ℕ → ℝ := fun N ↦ -(Real.log ((y N) ^ k / a)) / τ
    Tendsto y atTop atTop ∧ Tendsto (fun N ↦ |x N| / y N) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ (1 : ℝ) / y N) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ |x N| / y N + 1 + 1 / y N) atTop (𝓝 1) ∧
      Tendsto (fun N ↦ |p| * (|x N| / y N + 1 + 1 / y N) / y N) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ |q| / (y N) ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ 16 * (2 * (|x N| / y N + 1 + 1 / y N) / y N + |p| / (y N) ^ 2))
        atTop (𝓝 0) ∧
      (∀ᶠ N in atTop, 2 ≤ y N ∧ 4 * |p| ≤ y N ∧ 16 * |q| ≤ (y N) ^ 2) := by
  intro y x
  have hy_top : Tendsto y atTop atTop :=
    ((tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < 2 * Real.pi)).atTop_add
      tendsto_const_nhds).atTop_div_const hτ
  have hlog_pow : Tendsto (fun t : ℝ ↦ Real.log (t ^ k / a) / t) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ Real.log t / t) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Tendsto (fun t : ℝ ↦ (k : ℝ) * (Real.log t / t) - Real.log a / t) atTop (𝓝 0) := by
      simpa only [mul_zero, sub_zero, id_eq] using
        (tendsto_const_nhds.mul h1).sub (tendsto_const_nhds.div_atTop tendsto_id)
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.log_div (pow_pos ht k).ne' ha.ne', Real.log_pow]; ring
  have hx_div_y : Tendsto (fun N ↦ |x N| / y N) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ |Real.log (t ^ k / a)| / t / τ) atTop (𝓝 0) := by
      have ht := (hlog_pow.abs.congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [abs_div, abs_of_pos ht])).div_const τ
      simpa only [abs_zero, zero_div] using ht
    refine (h0.comp hy_top).congr' ?_
    filter_upwards [hy_top.eventually (eventually_gt_atTop (0 : ℝ))] with N _
    simp only [Function.comp_apply, x]; rw [abs_div, abs_neg, abs_of_pos hτ]; ring
  have hinv : Tendsto (fun N ↦ (1 : ℝ) / y N) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hy_top
  have h1 : Tendsto (fun N ↦ |x N| / y N + 1 + 1 / y N) atTop (𝓝 1) := by
    simpa only [zero_add, add_zero] using (hx_div_y.add tendsto_const_nhds).add hinv
  have hp_lim : Tendsto (fun N ↦ |p| * (|x N| / y N + 1 + 1 / y N) / y N) atTop (𝓝 0) := by
    simpa only [mul_one, zero_div] using (tendsto_const_nhds.mul h1).div_atTop hy_top
  have hq_lim : Tendsto (fun N ↦ |q| / (y N) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hy_top)
  have hD : Tendsto (fun N ↦ 16 * (2 * (|x N| / y N + 1 + 1 / y N) / y N + |p| / (y N) ^ 2))
      atTop (𝓝 0) := by
    have ha : Tendsto (fun N ↦ 2 * (|x N| / y N + 1 + 1 / y N) / y N) atTop (𝓝 0) := by
      simpa only [mul_one, zero_div] using (tendsto_const_nhds.mul h1).div_atTop hy_top
    have hb : Tendsto (fun N ↦ |p| / (y N) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hy_top)
    simpa only [add_zero, mul_zero] using tendsto_const_nhds.mul (ha.add hb)
  refine ⟨hy_top, hx_div_y, hinv, h1, hp_lim, hq_lim, hD, ?_⟩
  filter_upwards [hy_top.eventually (eventually_ge_atTop 2),
    hy_top.eventually (eventually_ge_atTop (4 * |p|)),
    hy_top.eventually (eventually_ge_atTop (max 1 (16 * |q|)))] with N h2 hp hq
  refine ⟨h2, hp, ?_⟩
  have h1_le : 1 ≤ y N := (le_max_left 1 _).trans hq
  have hq_le : 16 * |q| ≤ y N := (le_max_right 1 _).trans hq
  calc 16 * |q| ≤ y N := hq_le
    _ = 1 * y N := (one_mul _).symm
    _ ≤ y N * y N := mul_le_mul_of_nonneg_right h1_le (by linarith)
    _ = (y N) ^ 2 := (sq _).symm

private lemma closedBall_im_norm_bounds {x y : ℝ} {z : ℂ} (hy : 2 ≤ y)
    (hz : z ∈ Metric.closedBall (⟨x, y⟩ : ℂ) 1) :
    y / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ |x| + y + 1 ∧ ‖z - Complex.I * (y : ℂ)‖ ≤ |x| + 1 := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have him : (⟨x, y⟩ - z).im ≤ ‖⟨x, y⟩ - z‖ := Complex.im_le_norm _
  rw [Complex.sub_im, norm_sub_rev] at him
  have hyz : y / 2 ≤ ‖z‖ :=
    (le_trans (by linarith) (le_abs_self z.im)).trans (Complex.abs_im_le_norm z)
  have hnorm_z₀ : ‖(⟨x, y⟩ : ℂ)‖ ≤ |x| + y := calc
    ‖(⟨x, y⟩ : ℂ)‖ ≤ |(⟨x, y⟩ : ℂ).re| + |(⟨x, y⟩ : ℂ).im| := Complex.norm_le_abs_re_add_abs_im _
    _ = |x| + y := by simp only [abs_of_nonneg (by linarith : 0 ≤ y)]
  have hnorm_z : ‖z‖ ≤ |x| + y + 1 := calc
    ‖z‖ = ‖(z - ⟨x, y⟩) + ⟨x, y⟩‖ := by ring_nf
    _ ≤ ‖z - ⟨x, y⟩‖ + ‖(⟨x, y⟩ : ℂ)‖ := norm_add_le _ _
    _ ≤ 1 + (|x| + y) := add_le_add hz hnorm_z₀
    _ = |x| + y + 1 := by ring
  have hdiff : ‖z - Complex.I * (y : ℂ)‖ ≤ |x| + 1 := by
    rw [show z - Complex.I * (y : ℂ) = (x : ℂ) + (z - ⟨x, y⟩) by apply Complex.ext <;> simp]
    calc ‖(x : ℂ) + (z - ⟨x, y⟩)‖ ≤ ‖(x : ℂ)‖ + ‖z - ⟨x, y⟩‖ := norm_add_le _ _
      _ ≤ |x| + 1 := by simpa only [Complex.norm_real, Real.norm_eq_abs] using add_le_add le_rfl hz
  exact ⟨hyz, hnorm_z, hdiff⟩

private lemma norm_quad_logDeriv_le {p q x y : ℝ} {z : ℂ} (hy : 2 ≤ y) (hp : 4 * |p| ≤ y)
    (hq : 16 * |q| ≤ y ^ 2) (hz : z ∈ Metric.closedBall (⟨x, y⟩ : ℂ) 1) :
    z ^ 2 + (p : ℂ) * z + (q : ℂ) ≠ 0 ∧
      ‖(2 * z + (p : ℂ)) / (z ^ 2 + (p : ℂ) * z + (q : ℂ))‖ ≤
        16 * (2 * (|x| / y + 1 + 1 / y) / y + |p| / y ^ 2) := by
  obtain ⟨hyz, hznorm, _⟩ := closedBall_im_norm_bounds hy hz
  have h1 : ‖z ^ 2 + (p : ℂ) * z‖ ≤ ‖z ^ 2 + (p : ℂ) * z + (q : ℂ)‖ + |q| := calc
    ‖z ^ 2 + (p : ℂ) * z‖ = ‖(z ^ 2 + (p : ℂ) * z + (q : ℂ)) - (q : ℂ)‖ := by ring_nf
    _ ≤ ‖z ^ 2 + (p : ℂ) * z + (q : ℂ)‖ + ‖(q : ℂ)‖ := norm_sub_le _ _
    _ = ‖z ^ 2 + (p : ℂ) * z + (q : ℂ)‖ + |q| := by simp [Complex.norm_real]
  have h2 : ‖z‖ ^ 2 ≤ ‖z ^ 2 + (p : ℂ) * z‖ + |p| * ‖z‖ := calc
    ‖z‖ ^ 2 = ‖(z ^ 2 + (p : ℂ) * z) - (p : ℂ) * z‖ := by rw [← Complex.norm_pow]; ring_nf
    _ ≤ ‖z ^ 2 + (p : ℂ) * z‖ + ‖(p : ℂ) * z‖ := norm_sub_le _ _
    _ = ‖z ^ 2 + (p : ℂ) * z‖ + |p| * ‖z‖ := by simp [Complex.norm_real]
  have hmul : y ^ 2 / 8 ≤ ‖z‖ * (‖z‖ - |p|) := calc
    y ^ 2 / 8 = (y / 2) * (y / 4) := by ring
    _ ≤ ‖z‖ * (‖z‖ - |p|) := mul_le_mul hyz (by linarith) (by linarith) (norm_nonneg z)
  have hquad_lb : y ^ 2 / 16 ≤ ‖z ^ 2 + (p : ℂ) * z + (q : ℂ)‖ := by
    have : ‖z‖ * (‖z‖ - |p|) = ‖z‖ ^ 2 - |p| * ‖z‖ := by ring
    linarith
  have hquad_ne : z ^ 2 + (p : ℂ) * z + (q : ℂ) ≠ 0 := by
    rw [← norm_ne_zero_iff]; linarith [sq_pos_of_pos (by linarith : 0 < y)]
  have hy_ne : y ≠ 0 := by linarith
  refine ⟨hquad_ne, ?_⟩
  rw [norm_div]
  calc ‖2 * z + (p : ℂ)‖ / ‖z ^ 2 + (p : ℂ) * z + (q : ℂ)‖
      ≤ (2 * (|x| + y + 1) + |p|) / (y ^ 2 / 16) := by
        gcongr
        calc ‖2 * z + (p : ℂ)‖ ≤ ‖(2 : ℂ) * z‖ + ‖(p : ℂ)‖ := norm_add_le _ _
          _ = 2 * ‖z‖ + |p| := by simp [Complex.norm_real]
          _ ≤ 2 * (|x| + y + 1) + |p| := by gcongr
    _ = 16 * (2 * (|x| / y + 1 + 1 / y) / y + |p| / y ^ 2) := by field_simp [hy_ne]

private lemma hasDerivAt_quad (p q z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ w ^ 2 + p * w + q) (2 * z + p) z := by
  simpa using (((hasDerivAt_id z).fun_pow 2).fun_add
    ((hasDerivAt_id z).const_mul p)).fun_add (hasDerivAt_const z q)

private lemma sign_mul_abs_eq {a : ℝ} (ha : a ≠ 0) :
    (((if 0 < a then (1 : ℝ) else -1) : ℝ) : ℂ) * ((|a| : ℝ) : ℂ) = (a : ℂ) := by
  norm_cast
  split_ifs with hpos
  · simp [abs_of_pos hpos]
  · simp [abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) ha)]

private lemma exp_periodic_angle {τ θ : ℝ} (hτ : 0 < τ) (N : ℕ) :
    Complex.exp (Complex.I * ((τ * ((2 * Real.pi * (N : ℝ) + θ) / τ) : ℝ) : ℂ)) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [show τ * ((2 * Real.pi * (N : ℝ) + θ) / τ) = 2 * Real.pi * (N : ℝ) + θ by
      field_simp [hτ.ne'],
    show Complex.I * ((2 * Real.pi * (N : ℝ) + θ : ℝ) : ℂ) =
      (N : ℂ) * (2 * Real.pi * Complex.I) + (θ : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]

private lemma add_mul_neg_exp_div_eq_zero {A B w : ℂ} {a : ℝ} (hB : B ≠ 0)
    (hw : Complex.exp w =
      -Complex.exp (Complex.I * (a : ℂ)) * (A / B) * Complex.exp (-Complex.I * (a : ℂ))) :
    A + B * Complex.exp w = 0 := by
  have hexp_cancel :
      Complex.exp (Complex.I * (a : ℂ)) * Complex.exp (-Complex.I * (a : ℂ)) = 1 := by
    rw [← Complex.exp_add, show Complex.I * (a : ℂ) + -Complex.I * (a : ℂ) = 0 by ring,
      Complex.exp_zero]
  rw [hw]
  calc
    A + B * (-Complex.exp (Complex.I * (a : ℂ)) * (A / B) * Complex.exp (-Complex.I * (a : ℂ)))
      = A - (Complex.exp (Complex.I * (a : ℂ)) * Complex.exp (-Complex.I * (a : ℂ))) *
          (B * (A / B)) := by ring
    _ = A - 1 * A := by rw [hexp_cancel, mul_div_cancel₀ _ hB]
    _ = 0 := by ring

private lemma exists_quadDelayCharFun_eq_zero_of_r_ne_zero {p q r s τ : ℝ}
    (hτ : 0 < τ) (hr : r ≠ 0) :
    ∃ lam : ℂ, quadDelayCharFun p q r s τ lam = 0 := by
  let σ : ℝ := if 0 < r then 1 else -1
  let y : ℕ → ℝ := fun N ↦ (2 * Real.pi * (N : ℝ) + σ * (Real.pi / 2)) / τ
  let x : ℕ → ℝ := fun N ↦ -(Real.log ((y N) ^ 1 / |r|)) / τ
  have hr_abs_pos : 0 < |r| := abs_pos.mpr hr
  obtain ⟨hy_top, hx_div_y, hinv, h1, hp_lim, hq_lim, hD_lim, hev_y⟩ :=
    asymp_freq_setup hτ hr_abs_pos (σ * (Real.pi / 2)) 1 p q
  have hev_ys : ∀ᶠ N in atTop, 4 * |s| ≤ |r| * y N :=
    (hy_top.const_mul_atTop hr_abs_pos).eventually (eventually_ge_atTop (4 * |s|))
  let mU : ℕ → ℝ := fun N ↦
    ((|x N| / y N + 1 + 1 / y N) * (|x N| / y N + 1 / y N) +
      |p| * (|x N| / y N + 1 + 1 / y N) / y N + |q| / (y N) ^ 2 + |s| / (|r| * y N)) * 4
  have hmU_lim : Tendsto mU atTop (𝓝 0) := by
    have h2 : Tendsto (fun N ↦ |x N| / y N + 1 / y N) atTop (𝓝 0) := by
      simpa only [add_zero] using hx_div_y.add hinv
    have h5 := tendsto_const_nhds (x := |s|).div_atTop (hy_top.const_mul_atTop hr_abs_pos)
    simpa only [mU, mul_zero, add_zero, zero_mul, Function.comp_apply] using
      ((((h1.mul h2).add hp_lim).add hq_lim).add h5).mul tendsto_const_nhds
  let mD : ℕ → ℝ := fun N ↦
    16 * (2 * (|x N| / y N + 1 + 1 / y N) / y N + |p| / (y N) ^ 2) + 4 / y N
  have hmD_lim : Tendsto mD atTop (𝓝 0) := by
    simpa only [mD, add_zero] using hD_lim.add (tendsto_const_nhds.div_atTop hy_top)
  have hmin_pos : (0 : ℝ) < min (1 / 2) (τ / 2) := lt_min (by norm_num) (half_pos hτ)
  obtain ⟨N, ⟨hNy2, hNyp, hNyq⟩, hNys, hNU, hND⟩ := (hev_y.and (hev_ys.and
    ((hmU_lim.eventually (ge_mem_nhds hmin_pos)).and
      (hmD_lim.eventually (ge_mem_nhds (half_pos hτ)))))).exists
  have hyN_pos : 0 < y N := by linarith
  have hcN_pos : 0 < (y N) ^ 1 / |r| := div_pos (pow_pos hyN_pos 1) hr_abs_pos
  let W : ℂ → ℂ := fun z ↦ -Complex.exp (Complex.I * ((τ * y N : ℝ) : ℂ)) *
    ((z ^ 2 + (p : ℂ) * z + (q : ℂ)) / ((r : ℂ) * z + (s : ℂ)))
  let W' : ℂ → ℂ := fun z ↦ -Complex.exp (Complex.I * ((τ * y N : ℝ) : ℂ)) *
    (((2 * z + (p : ℂ)) * ((r : ℂ) * z + (s : ℂ)) -
      (z ^ 2 + (p : ℂ) * z + (q : ℂ)) * (r : ℂ)) / ((r : ℂ) * z + (s : ℂ)) ^ 2)
  have hexp_val : Complex.exp (Complex.I * ((τ * y N : ℝ) : ℂ)) = (σ : ℂ) * Complex.I := by
    rw [exp_periodic_angle hτ N]
    by_cases hpos : 0 < r
    · simp [σ, hpos, Complex.exp_pi_div_two_mul_I]
    · simp only [σ, hpos, ↓reduceIte, Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul,
        Complex.ofReal_div, Complex.ofReal_ofNat]
      rw [show -((Real.pi : ℂ) / 2 * Complex.I) = (-(Real.pi : ℂ) / 2) * Complex.I by ring]
      exact Complex.exp_neg_pi_div_two_mul_I
  have hrz_lb : ∀ z ∈ Metric.closedBall (⟨x N, y N⟩ : ℂ) 1,
      |r| * y N / 4 ≤ ‖(r : ℂ) * z + (s : ℂ)‖ := fun z hz ↦ by
    obtain ⟨hyz, _, _⟩ := closedBall_im_norm_bounds hNy2 hz
    have htri : ‖(r : ℂ) * z‖ ≤ ‖(r : ℂ) * z + (s : ℂ)‖ + ‖(s : ℂ)‖ := calc
      ‖(r : ℂ) * z‖ = ‖((r : ℂ) * z + (s : ℂ)) - (s : ℂ)‖ := by ring_nf
      _ ≤ ‖(r : ℂ) * z + (s : ℂ)‖ + ‖(s : ℂ)‖ := norm_sub_le _ _
    simp only [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs] at htri
    have := mul_le_mul_of_nonneg_left hyz hr_abs_pos.le; linarith
  have hrz_ne : ∀ z ∈ Metric.closedBall (⟨x N, y N⟩ : ℂ) 1, (r : ℂ) * z + (s : ℂ) ≠ 0 :=
    fun z hz ↦ by
      rw [← norm_ne_zero_iff]; have := hrz_lb z hz; linarith [mul_pos hr_abs_pos hyN_pos]
  have hW_deriv : ∀ z ∈ Metric.closedBall (⟨x N, y N⟩ : ℂ) 1, HasDerivAt W (W' z) z := fun z hz ↦ by
    have hden : HasDerivAt (fun w : ℂ ↦ (r : ℂ) * w + (s : ℂ)) (r : ℂ) z := by
      simpa using ((hasDerivAt_id z).const_mul (r : ℂ)).fun_add (hasDerivAt_const z (s : ℂ))
    exact ((hasDerivAt_quad p q z).div hden (hrz_ne z hz)).const_mul _
  have hU_bound : ∀ z ∈ Metric.closedBall (⟨x N, y N⟩ : ℂ) 1,
      ‖(((y N) ^ 1 / |r| : ℝ) : ℂ)⁻¹ * W z - 1‖ ≤ min (1 / 2) (τ / 2) := fun z hz ↦ by
    obtain ⟨_, hznorm, hzdiff⟩ := closedBall_im_norm_bounds hNy2 hz
    have hyN_ne : (y N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hyN_pos.ne'
    have hU_eq : (((y N) ^ 1 / |r| : ℝ) : ℂ)⁻¹ * W z - 1 =
        (-Complex.I * (r : ℂ) * z * (z - Complex.I * (y N : ℂ)) -
          Complex.I * (r : ℂ) * (p : ℂ) * z - Complex.I * (r : ℂ) * (q : ℂ) -
          (s : ℂ) * (y N : ℂ)) / ((y N : ℂ) * ((r : ℂ) * z + (s : ℂ))) := by
      have hc_eq : (((y N) ^ 1 / |r| : ℝ) : ℂ)⁻¹ *
          (-Complex.exp (Complex.I * ((τ * y N : ℝ) : ℂ))) = -Complex.I * (r : ℂ) / (y N : ℂ) := by
        rw [hexp_val, pow_one, Complex.ofReal_div, inv_div, div_mul_eq_mul_div,
          show ((|r| : ℝ) : ℂ) * (-((σ : ℂ) * Complex.I)) =
            -Complex.I * ((σ : ℂ) * ((|r| : ℝ) : ℂ)) by ring]
        dsimp only [σ]; rw [sign_mul_abs_eq hr]
      dsimp [W]; rw [← mul_assoc, hc_eq]; field_simp [hyN_ne, hrz_ne z hz]
      ring_nf; rw [Complex.I_sq]; ring
    have h12 := norm_sub_le (-Complex.I * (r : ℂ) * z * (z - Complex.I * (y N : ℂ)))
      (Complex.I * (r : ℂ) * (p : ℂ) * z)
    have h13 := norm_sub_le (-Complex.I * (r : ℂ) * z * (z - Complex.I * (y N : ℂ)) -
      Complex.I * (r : ℂ) * (p : ℂ) * z) (Complex.I * (r : ℂ) * (q : ℂ))
    have h14 := norm_sub_le (-Complex.I * (r : ℂ) * z * (z - Complex.I * (y N : ℂ)) -
      Complex.I * (r : ℂ) * (p : ℂ) * z - Complex.I * (r : ℂ) * (q : ℂ)) ((s : ℂ) * (y N : ℂ))
    simp only [norm_neg, Complex.norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hyN_pos] at h12 h13 h14
    have hmul1 := mul_le_mul_of_nonneg_left
      (mul_le_mul hznorm hzdiff (norm_nonneg _) (by positivity)) (abs_nonneg r)
    have hmul2 := mul_le_mul_of_nonneg_left hznorm (mul_nonneg (abs_nonneg r) (abs_nonneg p))
    have hden_ge : |r| * (y N) ^ 2 / 4 ≤ ‖(y N : ℂ) * ((r : ℂ) * z + (s : ℂ))‖ := by
      rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hyN_pos]
      have := mul_le_mul_of_nonneg_left (hrz_lb z hz) hyN_pos.le; linarith
    rw [hU_eq, norm_div]
    calc ‖_‖ / ‖(y N : ℂ) * ((r : ℂ) * z + (s : ℂ))‖
        ≤ (|r| * (|x N| + y N + 1) * (|x N| + 1) + |r| * |p| * (|x N| + y N + 1) +
            |r| * |q| + |s| * y N) / (|r| * (y N) ^ 2 / 4) := by gcongr; linarith
      _ = mU N := by dsimp [mU]; field_simp [hr_abs_pos.ne', hyN_pos.ne']
      _ ≤ min (1 / 2) (τ / 2) := hNU
  have hW'_bound : ∀ z ∈ Metric.closedBall (⟨x N, y N⟩ : ℂ) 1, ‖W' z / W z‖ ≤ τ / 2 := fun z hz ↦ by
    obtain ⟨hquad_ne, hquad_bd⟩ := norm_quad_logDeriv_le hNy2 hNyp hNyq hz
    have hdiv_eq : W' z / W z = (2 * z + (p : ℂ)) / (z ^ 2 + (p : ℂ) * z + (q : ℂ)) -
        (r : ℂ) / ((r : ℂ) * z + (s : ℂ)) := calc
      W' z / W z = (((2 * z + (p : ℂ)) * ((r : ℂ) * z + (s : ℂ)) -
            (z ^ 2 + (p : ℂ) * z + (q : ℂ)) * (r : ℂ)) / ((r : ℂ) * z + (s : ℂ)) ^ 2) /
          ((z ^ 2 + (p : ℂ) * z + (q : ℂ)) / ((r : ℂ) * z + (s : ℂ))) := by
        dsimp [W, W']; rw [neg_mul, neg_mul, div_neg, neg_div, neg_neg,
          mul_div_mul_left _ _ (Complex.exp_ne_zero _)]
      _ = ((2 * z + (p : ℂ)) * ((r : ℂ) * z + (s : ℂ)) -
            (z ^ 2 + (p : ℂ) * z + (q : ℂ)) * (r : ℂ)) /
          (((r : ℂ) * z + (s : ℂ)) * (z ^ 2 + (p : ℂ) * z + (q : ℂ))) := by
        rw [show ((r : ℂ) * z + (s : ℂ)) ^ 2 = ((r : ℂ) * z + (s : ℂ)) * ((r : ℂ) * z + (s : ℂ))
          from sq _, div_div, mul_assoc, mul_div_cancel₀ _ (hrz_ne z hz)]
      _ = (2 * z + (p : ℂ)) / (z ^ 2 + (p : ℂ) * z + (q : ℂ)) -
            (r : ℂ) / ((r : ℂ) * z + (s : ℂ)) := by
        rw [sub_div, mul_comm ((r : ℂ) * z + (s : ℂ)), mul_div_mul_right _ _ (hrz_ne z hz),
          mul_div_mul_left _ _ hquad_ne]
    rw [hdiv_eq]
    calc ‖(2 * z + (p : ℂ)) / (z ^ 2 + (p : ℂ) * z + (q : ℂ)) - (r : ℂ) / ((r : ℂ) * z + (s : ℂ))‖
        ≤ ‖(2 * z + (p : ℂ)) / (z ^ 2 + (p : ℂ) * z + (q : ℂ))‖ +
            ‖(r : ℂ) / ((r : ℂ) * z + (s : ℂ))‖ := norm_sub_le _ _
      _ ≤ 16 * (2 * (|x N| / y N + 1 + 1 / y N) / y N + |p| / (y N) ^ 2) +
            |r| / (|r| * y N / 4) := by
          refine add_le_add (by simpa only [x] using hquad_bd) ?_
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs]; gcongr; exact hrz_lb z hz
      _ = mD N := by dsimp [mD]; field_simp [hr_abs_pos.ne', hyN_pos.ne']
      _ ≤ τ / 2 := hND
  obtain ⟨z, hz, hexp_z⟩ := fixedPoint_of_log_contraction hτ hcN_pos
    (by simpa [x] using hU_bound) (by simpa [x] using hW_deriv) (by simpa [x] using hW'_bound)
  exact ⟨z, by rw [quadDelayCharFun_apply]
               exact add_mul_neg_exp_div_eq_zero (hrz_ne z (by simpa [x] using hz)) hexp_z⟩

private lemma exists_quadDelayCharFun_eq_zero_of_r_zero_s_ne_zero {p q s τ : ℝ}
    (hτ : 0 < τ) (hs : s ≠ 0) :
    ∃ lam : ℂ, quadDelayCharFun p q 0 s τ lam = 0 := by
  let σ : ℝ := if 0 < s then 1 else -1
  let θ₀ : ℝ := if 0 < s then 0 else Real.pi
  let y : ℕ → ℝ := fun N ↦ (2 * Real.pi * (N : ℝ) + θ₀) / τ
  let x : ℕ → ℝ := fun N ↦ -(Real.log ((y N) ^ 2 / |s|)) / τ
  have hs_abs_pos : 0 < |s| := abs_pos.mpr hs
  obtain ⟨_, hx_div_y, hinv, _, hp_lim, hq_lim, hmD_lim, hev_y⟩ :=
    asymp_freq_setup hτ hs_abs_pos θ₀ 2 p q
  let mU : ℕ → ℝ := fun N ↦
    (|x N| / y N + 1 / y N) * (|x N| / y N + 2 + 1 / y N) +
      |p| * (|x N| / y N + 1 + 1 / y N) / y N + |q| / (y N) ^ 2
  have hmU_lim : Tendsto mU atTop (𝓝 0) := by
    have ha : Tendsto (fun N ↦ |x N| / y N + 1 / y N) atTop (𝓝 0) := by
      simpa only [add_zero] using hx_div_y.add hinv
    have hb : Tendsto (fun N ↦ |x N| / y N + 2 + 1 / y N) atTop (𝓝 2) := by
      simpa only [zero_add, add_zero] using (hx_div_y.add tendsto_const_nhds).add hinv
    simpa only [mU, zero_mul, add_zero, Function.comp_apply] using
      ((ha.mul hb).add hp_lim).add hq_lim
  have hmin_pos : (0 : ℝ) < min (1 / 2) (τ / 2) := lt_min (by norm_num) (half_pos hτ)
  obtain ⟨N, ⟨hNy2, hNyp, hNyq⟩, hNU, hND⟩ := (hev_y.and
    ((hmU_lim.eventually (ge_mem_nhds hmin_pos)).and
      (hmD_lim.eventually (ge_mem_nhds (half_pos hτ))))).exists
  have hyN_pos : 0 < y N := by linarith
  have hcN_pos : 0 < (y N) ^ 2 / |s| := div_pos (sq_pos_of_pos hyN_pos) hs_abs_pos
  let W : ℂ → ℂ := fun z ↦
    -Complex.exp (Complex.I * ((τ * y N : ℝ) : ℂ)) * ((z ^ 2 + (p : ℂ) * z + (q : ℂ)) / (s : ℂ))
  let W' : ℂ → ℂ := fun z ↦
    -Complex.exp (Complex.I * ((τ * y N : ℝ) : ℂ)) * ((2 * z + (p : ℂ)) / (s : ℂ))
  have hexp_val : Complex.exp (Complex.I * ((τ * y N : ℝ) : ℂ)) = (σ : ℂ) := by
    rw [exp_periodic_angle hτ N]
    by_cases hpos : 0 < s
    · simp [σ, θ₀, hpos]
    · simp [σ, θ₀, hpos, Complex.exp_pi_mul_I]
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have hW_deriv : ∀ z ∈ Metric.closedBall (⟨x N, y N⟩ : ℂ) 1, HasDerivAt W (W' z) z := fun z _ ↦
    ((hasDerivAt_quad p q z).div_const (s : ℂ)).const_mul _
  have hU_bound : ∀ z ∈ Metric.closedBall (⟨x N, y N⟩ : ℂ) 1,
      ‖(((y N) ^ 2 / |s| : ℝ) : ℂ)⁻¹ * W z - 1‖ ≤ min (1 / 2) (τ / 2) := fun z hz ↦ by
    obtain ⟨_, hznorm, hzdiff⟩ := closedBall_im_norm_bounds hNy2 hz
    have hyN_ne : (y N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hyN_pos.ne'
    have hU_eq : (((y N) ^ 2 / |s| : ℝ) : ℂ)⁻¹ * W z - 1 =
        -((z - Complex.I * (y N : ℂ)) * (z + Complex.I * (y N : ℂ)) +
          (p : ℂ) * z + (q : ℂ)) / (y N : ℂ) ^ 2 := by
      have hc_eq : (((y N) ^ 2 / |s| : ℝ) : ℂ)⁻¹ *
          (-Complex.exp (Complex.I * ((τ * y N : ℝ) : ℂ))) * (s : ℂ)⁻¹ =
          -(1 : ℂ) / (y N : ℂ) ^ 2 := by
        rw [hexp_val, Complex.ofReal_div, Complex.ofReal_pow, inv_div]
        calc ((|s| : ℝ) : ℂ) / (y N : ℂ) ^ 2 * -(σ : ℂ) * (s : ℂ)⁻¹
            = -(((σ : ℂ) * ((|s| : ℝ) : ℂ)) * (s : ℂ)⁻¹) / (y N : ℂ) ^ 2 := by ring
          _ = -(1 : ℂ) / (y N : ℂ) ^ 2 := by
            dsimp only [σ]; rw [sign_mul_abs_eq hs, mul_inv_cancel₀ hs_ne]
      dsimp [W]
      rw [show (((y N) ^ 2 / |s| : ℝ) : ℂ)⁻¹ * (-Complex.exp (Complex.I * ((τ * y N : ℝ) : ℂ)) *
          ((z ^ 2 + (p : ℂ) * z + (q : ℂ)) / (s : ℂ))) =
        ((((y N) ^ 2 / |s| : ℝ) : ℂ)⁻¹ * (-Complex.exp (Complex.I * ((τ * y N : ℝ) : ℂ))) *
          (s : ℂ)⁻¹) * (z ^ 2 + (p : ℂ) * z + (q : ℂ)) by ring, hc_eq]
      field_simp [hyN_ne]; ring_nf; rw [Complex.I_sq]; ring
    have hz_plus : ‖z + Complex.I * (y N : ℂ)‖ ≤ |x N| + 2 * y N + 1 := calc
      ‖z + Complex.I * (y N : ℂ)‖ =
          ‖(z - Complex.I * (y N : ℂ)) + 2 * Complex.I * (y N : ℂ)‖ := by ring_nf
      _ ≤ ‖z - Complex.I * (y N : ℂ)‖ + ‖2 * Complex.I * (y N : ℂ)‖ := norm_add_le _ _
      _ ≤ (|x N| + 1) + 2 * y N := by gcongr; simp [abs_of_pos hyN_pos]
      _ = |x N| + 2 * y N + 1 := by ring
    have h12 := norm_add_le ((z - Complex.I * (y N : ℂ)) * (z + Complex.I * (y N : ℂ)))
      ((p : ℂ) * z)
    have h13 := norm_add_le ((z - Complex.I * (y N : ℂ)) * (z + Complex.I * (y N : ℂ)) +
      (p : ℂ) * z) (q : ℂ)
    simp only [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs] at h12 h13
    have hmul1 := mul_le_mul hzdiff hz_plus (norm_nonneg _) (by positivity)
    have hmul2 := mul_le_mul_of_nonneg_left hznorm (abs_nonneg p)
    rw [hU_eq, norm_div, norm_neg, Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hyN_pos]
    calc ‖_‖ / (y N) ^ 2 ≤ ((|x N| + 1) * (|x N| + 2 * y N + 1) +
          |p| * (|x N| + y N + 1) + |q|) / (y N) ^ 2 := by gcongr; linarith
      _ = mU N := by dsimp [mU]; field_simp [hyN_pos.ne']
      _ ≤ min (1 / 2) (τ / 2) := hNU
  have hW'_bound : ∀ z ∈ Metric.closedBall (⟨x N, y N⟩ : ℂ) 1, ‖W' z / W z‖ ≤ τ / 2 := fun z hz ↦ by
    obtain ⟨_, hquad_bd⟩ := norm_quad_logDeriv_le hNy2 hNyp hNyq hz
    have hdiv_eq : W' z / W z = (2 * z + (p : ℂ)) / (z ^ 2 + (p : ℂ) * z + (q : ℂ)) := by
      dsimp [W, W']; rw [neg_mul, neg_mul, div_neg, neg_div, neg_neg,
        mul_div_mul_left _ _ (Complex.exp_ne_zero _), div_div_div_cancel_right₀ hs_ne]
    have hbd : ‖(2 * z + (p : ℂ)) / (z ^ 2 + (p : ℂ) * z + (q : ℂ))‖ ≤
        16 * (2 * (|x N| / y N + 1 + 1 / y N) / y N + |p| / (y N) ^ 2) := by
      simpa only [x] using hquad_bd
    rw [hdiv_eq]; exact hbd.trans hND
  obtain ⟨z, _, hexp_z⟩ := fixedPoint_of_log_contraction hτ hcN_pos
    (by simpa [x] using hU_bound) (by simpa [x] using hW_deriv) (by simpa [x] using hW'_bound)
  exact ⟨z, by rw [quadDelayCharFun_apply, Complex.ofReal_zero, zero_mul, zero_add]
               exact add_mul_neg_exp_div_eq_zero hs_ne hexp_z⟩

/-- **Global root existence**: for all real coefficients `p, q, r, s : ℝ` and every
nonnegative delay `0 ≤ τ`, `PaperLib.ODE.quadDelayCharFun p q r s τ` admits at least one complex
root. -/
theorem exists_quadDelayCharFun_eq_zero (p q r s τ : ℝ) (hτ : 0 ≤ τ) :
    ∃ lam : ℂ, quadDelayCharFun p q r s τ lam = 0 := by
  rcases hτ.eq_or_lt with rfl | hτ_pos
  · simpa only [quadDelayCharFun_zero_delay] using
      exists_quadratic_eq_zero ((p + r : ℝ) : ℂ) ((q + s : ℝ) : ℂ)
  · by_cases hr : r = 0
    · by_cases hs : s = 0
      · subst hr hs
        simpa only [quadDelayCharFun_zero_coeff] using exists_quadratic_eq_zero (p : ℂ) (q : ℂ)
      · rw [hr]
        exact exists_quadDelayCharFun_eq_zero_of_r_zero_s_ne_zero hτ_pos hs
    · exact exists_quadDelayCharFun_eq_zero_of_r_ne_zero hτ_pos hr

end RootExistence

/-! ### 4. Spectral Abscissa and Half-Plane Stability Characterizations -/

section SpectralAbscissa

/-- The **spectral abscissa** of `PaperLib.ODE.quadDelayCharFun p q r s τ`, defined as the supremum
of the real parts of its complex roots. -/
noncomputable def quadDelaySpectralAbscissa (p q r s τ : ℝ) : ℝ :=
  sSup {σ : ℝ | ∃ lam : ℂ, quadDelayCharFun p q r s τ lam = 0 ∧ lam.re = σ}

/-- Explicit defining formula for `PaperLib.ODE.quadDelaySpectralAbscissa`. -/
theorem quadDelaySpectralAbscissa_def (p q r s τ : ℝ) :
    quadDelaySpectralAbscissa p q r s τ =
      sSup {σ : ℝ | ∃ lam : ℂ, quadDelayCharFun p q r s τ lam = 0 ∧ lam.re = σ} := by rfl

/-- **Attainment of the spectral abscissa**: for `0 ≤ τ`, there exists a complex root `lam`
of `PaperLib.ODE.quadDelayCharFun p q r s τ` whose real part equals
`PaperLib.ODE.quadDelaySpectralAbscissa p q r s τ`. -/
theorem exists_quadDelayCharFun_eq_zero_re_eq_spectralAbscissa
    (p q r s τ : ℝ) (hτ : 0 ≤ τ) :
    ∃ lam : ℂ, quadDelayCharFun p q r s τ lam = 0 ∧
      lam.re = quadDelaySpectralAbscissa p q r s τ := by
  obtain ⟨z₀, hz₀⟩ := exists_quadDelayCharFun_eq_zero p q r s τ hτ
  let σ₀ : ℝ := z₀.re
  let B : ℝ := 1 + |p| + |q| + (|r| + |s|) * Real.exp (-τ * σ₀)
  let K : Set ℂ := {z : ℂ | σ₀ ≤ z.re ∧ ‖z‖ ≤ B ∧ quadDelayCharFun p q r s τ z = 0}
  have hK_ne : K.Nonempty := ⟨z₀, le_rfl, norm_le_of_quadDelayCharFun_eq_zero hτ le_rfl hz₀, hz₀⟩
  have hK_eq : K = Metric.closedBall (0 : ℂ) B ∩
      (Complex.re ⁻¹' Set.Ici σ₀ ∩ quadDelayCharFun p q r s τ ⁻¹' {0}) := by
    ext z; simp only [K, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right,
      Set.mem_preimage, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_ofPred_eq]; tauto
  have hK_comp : IsCompact K := by
    rw [hK_eq]
    exact (isCompact_closedBall (0 : ℂ) B).inter_right
      ((isClosed_Ici.preimage Complex.continuous_re).inter
        (isClosed_singleton.preimage (continuous_quadDelayCharFun p q r s τ)))
  obtain ⟨lam, hlam_K, hlam_max⟩ :=
    hK_comp.exists_isMaxOn hK_ne Complex.continuous_re.continuousOn
  have hS_great : IsGreatest
      {σ : ℝ | ∃ w : ℂ, quadDelayCharFun p q r s τ w = 0 ∧ w.re = σ} lam.re := by
    refine ⟨⟨lam, hlam_K.2.2, rfl⟩, ?_⟩
    rintro σ ⟨w, hw, rfl⟩
    rcases lt_or_ge w.re σ₀ with hlt | hge
    · exact hlt.le.trans hlam_K.1
    · exact hlam_max ⟨hge, norm_le_of_quadDelayCharFun_eq_zero hτ hge hw, hw⟩
  exact ⟨lam, hlam_K.2.2, hS_great.csSup_eq.symm⟩

/-- Every root of `PaperLib.ODE.quadDelayCharFun p q r s τ` (`0 ≤ τ`) has real part at most
`PaperLib.ODE.quadDelaySpectralAbscissa p q r s τ`. -/
theorem re_le_quadDelaySpectralAbscissa {p q r s τ : ℝ} {lam : ℂ}
    (hτ : 0 ≤ τ) (hroot : quadDelayCharFun p q r s τ lam = 0) :
    lam.re ≤ quadDelaySpectralAbscissa p q r s τ := by
  have hbdd : BddAbove {σ : ℝ | ∃ w : ℂ, quadDelayCharFun p q r s τ w = 0 ∧ w.re = σ} := by
    refine ⟨1 + |p| + |q| + |r| + |s|, ?_⟩
    rintro σ ⟨w, hw, rfl⟩
    rcases le_or_gt 0 w.re with hge | hlt
    · exact (re_le_of_quadDelayCharFun_eq_zero_of_nonneg hτ hge hw).2
    · linarith [show 0 ≤ 1 + |p| + |q| + |r| + |s| by positivity]
  exact le_csSup hbdd ⟨lam, hroot, rfl⟩

/-- **Strict half-plane spectral characterization**: for `0 ≤ τ` and `σ : ℝ`,
`quadDelaySpectralAbscissa p q r s τ < σ` if and only if every root of
`quadDelayCharFun p q r s τ` has real part strictly less than `σ`. -/
theorem quadDelaySpectralAbscissa_lt_iff (p q r s τ σ : ℝ) (hτ : 0 ≤ τ) :
    quadDelaySpectralAbscissa p q r s τ < σ ↔
      ∀ lam : ℂ, quadDelayCharFun p q r s τ lam = 0 → lam.re < σ := by
  refine ⟨fun hlt lam hlam ↦ (re_le_quadDelaySpectralAbscissa hτ hlam).trans_lt hlt, fun hall ↦ ?_⟩
  obtain ⟨lam, hlam, hre⟩ := exists_quadDelayCharFun_eq_zero_re_eq_spectralAbscissa p q r s τ hτ
  exact hre ▸ hall lam hlam

/-- **Positive spectral abscissa criterion**: for `0 ≤ τ`, `0 < quadDelaySpectralAbscissa p q r s τ`
iff `quadDelayCharFun p q r s τ` admits a root with strictly positive real part. -/
theorem quadDelaySpectralAbscissa_pos_iff (p q r s τ : ℝ) (hτ : 0 ≤ τ) :
    0 < quadDelaySpectralAbscissa p q r s τ ↔
      ∃ lam : ℂ, quadDelayCharFun p q r s τ lam = 0 ∧ 0 < lam.re := by
  refine ⟨fun hpos ↦ ?_,
    fun ⟨lam, hlam, hpos⟩ ↦ hpos.trans_le (re_le_quadDelaySpectralAbscissa hτ hlam)⟩
  obtain ⟨lam, hlam, hre⟩ := exists_quadDelayCharFun_eq_zero_re_eq_spectralAbscissa p q r s τ hτ
  exact ⟨lam, hlam, hre.symm ▸ hpos⟩

/-- **Zero-delay spectral abscissa stability criterion**: at `τ = 0`,
`quadDelaySpectralAbscissa p q r s 0 < 0` if and only if `0 < p + r` and `0 < q + s`. -/
theorem quadDelaySpectralAbscissa_zero_delay_neg_iff (p q r s : ℝ) :
    quadDelaySpectralAbscissa p q r s 0 < 0 ↔ 0 < p + r ∧ 0 < q + s :=
  (quadDelaySpectralAbscissa_lt_iff p q r s 0 0 le_rfl).trans
    (quadDelayCharFun_zero_delay_forall_re_neg_iff p q r s)

end SpectralAbscissa

/-! ### 5. General Cofinite Envelope Attainment -/

section CofiniteEnvelope

/-- **Cofinite envelope attainment**: if `f : ι → ℝ` on a nonempty index type `ι` is
cofinitely strictly dominated by `f i₀` for some `i₀ : ι`, then `f` attains `⨆ i, f i`. -/
theorem exists_apply_eq_iSup_of_eventually_lt {ι : Type*} [Nonempty ι] (f : ι → ℝ)
    (h : ∃ i₀ : ι, ∀ᶠ i in Filter.cofinite, f i < f i₀) :
    ∃ iStar : ι, f iStar = ⨆ i, f i := by
  classical
  obtain ⟨i₀, hlt⟩ := h
  have hfin : {i : ι | ¬ f i < f i₀}.Finite := Filter.eventually_cofinite.mp hlt
  let T : Finset ι := hfin.toFinset
  have hi₀_mem : i₀ ∈ T := hfin.mem_toFinset.mpr (lt_irrefl (f i₀))
  obtain ⟨iStar, _, hiStar_max⟩ := T.exists_max_image f ⟨i₀, hi₀_mem⟩
  have hle : ∀ i : ι, f i ≤ f iStar := fun i ↦ by
    by_cases hi : i ∈ T
    · exact hiStar_max i hi
    · exact (not_not.mp (mt hfin.mem_toFinset.mpr hi)).le.trans (hiStar_max i₀ hi₀_mem)
  exact ⟨iStar, le_antisymm (le_ciSup ⟨f iStar, Set.forall_mem_range.mpr hle⟩ iStar)
    (ciSup_le hle)⟩

end CofiniteEnvelope

/-! ### 6. Concrete Stability, Instability, and Destabilization Witnesses -/

section Witnesses

-- **Stable positive-delay benchmark**: `quadDelaySpectralAbscissa 4 4 1 1 1 < 0`.
example : quadDelaySpectralAbscissa 4 4 1 1 1 < 0 := by
  rw [quadDelaySpectralAbscissa_lt_iff _ _ _ _ _ _ zero_le_one]
  intro lam hlam; by_contra! hre
  have heq : (lam + 2) ^ 2 = -(lam + 1) * Complex.exp (-lam) := by
    rw [quadDelayCharFun_apply] at hlam; norm_num at hlam; linear_combination hlam
  have hnorm_sq : ‖lam + 2‖ ^ 2 = ‖lam + 1‖ * Real.exp (-lam.re) := by
    rw [← Complex.norm_pow, heq, Complex.norm_mul, norm_neg, Complex.norm_exp, Complex.neg_re]
  have hcmp_sq : ‖lam + 1‖ ^ 2 ≤ ‖lam + 2‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, add_zero]
    linarith [mul_self_nonneg (lam.re + 1), mul_self_nonneg (lam.re + 2),
      show (lam.re + 2) * (lam.re + 2) - (lam.re + 1) * (lam.re + 1) = 2 * lam.re + 3 by ring]
  have h2_le : 2 ≤ ‖lam + 2‖ := by
    have := Complex.re_le_norm (lam + 2)
    simp only [Complex.add_re, Complex.re_ofNat] at this; linarith
  have hle_self : ‖lam + 2‖ ^ 2 ≤ ‖lam + 2‖ := calc
    ‖lam + 2‖ ^ 2 = ‖lam + 1‖ * Real.exp (-lam.re) := hnorm_sq
    _ ≤ ‖lam + 2‖ * 1 := mul_le_mul (le_of_sq_le_sq hcmp_sq (norm_nonneg _))
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hre)) (Real.exp_pos _).le (norm_nonneg _)
    _ = ‖lam + 2‖ := mul_one _
  linarith [mul_le_mul_of_nonneg_right h2_le (norm_nonneg (lam + 2)), sq ‖lam + (2 : ℂ)‖]

-- **Unstable positive-delay benchmark**: `0 < quadDelaySpectralAbscissa 0 (-2) 1 1 1`.
example : 0 < quadDelaySpectralAbscissa 0 (-2) 1 1 1 := by
  let g : ℝ → ℝ := fun x ↦ x ^ 2 - 2 + (x + 1) * Real.exp (-x)
  have hg_cont : Continuous g := ((continuous_id.pow 2).sub continuous_const).add
    ((continuous_id.add continuous_const).mul (Real.continuous_exp.comp continuous_neg))
  have hg0 : g 0 < 0 := by dsimp [g]; norm_num
  have hg2 : 0 < g 2 := by dsimp [g]; linarith [Real.exp_pos (-2 : ℝ)]
  obtain ⟨x, hx_mem, hgx⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2) hg_cont.continuousOn ⟨hg0.le, hg2.le⟩
  have hx_pos : 0 < x := lt_of_le_of_ne hx_mem.1 fun h0 ↦ by rw [← h0] at hgx; linarith
  refine (quadDelaySpectralAbscissa_pos_iff 0 (-2) 1 1 1 zero_le_one).mpr ⟨(x : ℂ), ?_,
    by simpa only [Complex.ofReal_re] using hx_pos⟩
  rw [quadDelayCharFun_apply]
  have hcast : (g x : ℂ) = 0 := by exact_mod_cast hgx
  dsimp [g] at hcast; push_cast at hcast; norm_num; linear_combination hcast

/-- **Delay-induced destabilization witness**: there exist `p, q, r, s, τ : ℝ` with `0 < τ`
such that the delay-free system is Hurwitz stable (`quadDelaySpectralAbscissa p q r s 0 < 0`)
whereas the delayed system is unstable (`0 < quadDelaySpectralAbscissa p q r s τ`). -/
theorem exists_quadDelaySpectralAbscissa_delay_destabilization :
    ∃ p q r s τ : ℝ, 0 < τ ∧
      quadDelaySpectralAbscissa p q r s 0 < 0 ∧
      0 < quadDelaySpectralAbscissa p q r s τ := by
  let σ : ℝ := Real.log 2
  have hσ_pos : 0 < σ := Real.log_pos one_lt_two
  have hσ_lt : σ < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  let p : ℝ := 1; let q : ℝ := 20
  let r : ℝ := 2 * (2 * σ + 1); let s : ℝ := 2 * (20 - σ ^ 2 - Real.pi ^ 2)
  have hs_pos : 0 < s := by
    have := pow_lt_pow_left₀ Real.pi_lt_four Real.pi_pos.le (by norm_num : 2 ≠ 0)
    have := pow_lt_pow_left₀ hσ_lt hσ_pos.le (by norm_num : 2 ≠ 0)
    dsimp [s]; linarith
  refine ⟨p, q, r, s, 1, zero_lt_one,
    (quadDelaySpectralAbscissa_zero_delay_neg_iff p q r s).mpr
      ⟨by dsimp [p, r]; linarith, by dsimp [q]; linarith⟩,
    (quadDelaySpectralAbscissa_pos_iff p q r s 1 zero_le_one).mpr
      ⟨(σ : ℂ) + (Real.pi : ℂ) * Complex.I, ?_, by simpa using hσ_pos⟩⟩
  have hexp : Complex.exp (-(1 : ℝ) * ((σ : ℂ) + (Real.pi : ℂ) * Complex.I)) = -(1 / 2 : ℂ) := by
    rw [show -(1 : ℝ) * ((σ : ℂ) + (Real.pi : ℂ) * Complex.I) =
        (((-σ : ℝ) : ℂ)) + (-(Real.pi * Complex.I)) by push_cast; ring,
      Complex.exp_add, Complex.exp_neg_pi_mul_I, ← Complex.ofReal_exp, Real.exp_neg,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [quadDelayCharFun_apply]; simp only [Complex.ofReal_one] at hexp ⊢
  rw [hexp]; dsimp [p, q, r, s]; push_cast; ring_nf; rw [Complex.I_sq]; ring

end Witnesses

end PaperLib.ODE

end
