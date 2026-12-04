module

public import PaperLib.AlgebraicGeometry.Real.KleinSchuh.PolarFrame

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Local Analytic and Polynomial Helpers for Generic Polar Frames

This module provides elementary local analytic and polynomial tools used in the discriminant order
matching (`PolarDisc.lean`) and polar 1-form index computation (`PolarCount.lean`): analyticity of
the local inverse of a complex analytic map with nonzero derivative, polynomial difference
quotients `diffQuot0` and `doubleQuot`, norm-comparison characterization of polynomial root
multiplicities, and the local analytic coordinate factorization `x z - x 0 = z ^ m * u z` at smooth
affine points in a `GenericPolarFrame`.

## Main declarations

* `PaperLib.AlgebraicGeometry.Real.KleinSchuh.analytic_localInverse`: analyticity of the local
  inverse of a complex analytic function with nonzero derivative.
* `PaperLib.AlgebraicGeometry.Real.KleinSchuh.rootMultiplicity_eq_of_norm_bounds`: exact root
  multiplicity from two-sided `‖u - x₀‖ ^ N` norm bounds.
* `PaperLib.AlgebraicGeometry.Real.KleinSchuh.diffQuot0` and
  `PaperLib.AlgebraicGeometry.Real.KleinSchuh.doubleQuot`:
  explicit algebraic divided differences for first and second derivatives.
* `PaperLib.AlgebraicGeometry.Real.KleinSchuh.smooth_affine_x_factorization`: local analytic
  factorization `x z - x 0 = z ^ m * u z` with `u 0 ≠ 0` at a smooth affine point.
-/

public section

noncomputable section

open Complex Filter Metric MvPolynomial Set Topology
open scoped ContDiff Manifold LinearAlgebra.Projectivization ComplexConjugate Polynomial

namespace PaperLib.AlgebraicGeometry.Real.KleinSchuh

/-! ### Elementary analytic and polynomial helpers -/

/-- Every univariate complex polynomial evaluation map is analytic everywhere. -/
theorem polynomial_analyticAt (p : Polynomial ℂ) (a : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ p.eval z) a := by
  have heq : (fun z : ℂ ↦ p.eval z) =
      fun z ↦ ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * z ^ k := by
    ext z; exact Polynomial.eval_eq_sum_range z
  rw [heq]
  exact Finset.analyticAt_fun_sum _ fun k _ ↦ analyticAt_const.mul (analyticAt_id.pow k)

/-- A complex analytic function `f : ℂ → ℂ` with `deriv f a ≠ 0` admits an analytic local inverse
`g` at `f a` with `g (f a) = a` and `deriv g (f a) = (deriv f a)⁻¹`. -/
theorem analytic_localInverse {f : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a)
    (hf' : deriv f a ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (f a) ∧ g (f a) = a ∧
      (∀ᶠ z in 𝓝 a, g (f z) = z) ∧ (∀ᶠ w in 𝓝 (f a), f (g w) = w) ∧
      deriv g (f a) = (deriv f a)⁻¹ := by
  have hsd : HasStrictDerivAt f (deriv f a) a := hf.hasStrictDerivAt
  let g := hsd.localInverse f (deriv f a) a hf'
  have hg_left : ∀ᶠ z in 𝓝 a, g (f z) = z := hsd.eventually_left_inverse hf'
  have hg_right : ∀ᶠ w in 𝓝 (f a), f (g w) = w := hsd.eventually_right_inverse hf'
  have hga : g (f a) = a := hg_left.self_of_nhds
  have hgd : HasStrictDerivAt g (deriv f a)⁻¹ (f a) := hsd.to_localInverse hf'
  have hg_cont : ContinuousAt g (f a) := hgd.hasDerivAt.continuousAt
  have hf_an_ev : ∀ᶠ z in 𝓝 a, AnalyticAt ℂ f z := hf.eventually_analyticAt
  have hf'_cont : ContinuousAt (deriv f) a := hf.deriv.continuousAt
  have hf'_ne_ev : ∀ᶠ z in 𝓝 a, deriv f z ≠ 0 := hf'_cont.eventually_ne hf'
  have hg_ev_cont : ∀ᶠ w in 𝓝 (f a), ContinuousAt g w := by
    let hsf := hsd.hasStrictFDerivAt_equiv hf'
    let hoph := hsf.toOpenPartialHomeomorph f
    have hsrc : a ∈ hoph.source := hsf.mem_toOpenPartialHomeomorph_source
    have hmem : f a ∈ hoph.target := hoph.map_source hsrc
    have heq : g =ᶠ[𝓝 (f a)] hoph.symm := by
      filter_upwards [hg_right, hoph.open_target.mem_nhds hmem,
        hg_cont.eventually (hoph.open_source.mem_nhds (hga.symm ▸ hsrc))] with w hfg hw hgw
      calc g w = hoph.symm (hoph (g w)) := (hoph.left_inv hgw).symm
        _ = hoph.symm (f (g w)) := rfl
        _ = hoph.symm w := by rw [hfg]
    filter_upwards [heq.eventuallyEq_nhds, hoph.open_target.mem_nhds hmem] with w hloc hw
    exact (hoph.continuousOn_symm.continuousAt (hoph.open_target.mem_nhds hw)).congr hloc.symm
  have hg_diff_ev : ∀ᶠ w in 𝓝 (f a), DifferentiableAt ℂ g w := by
    have h1 : ∀ᶠ w in 𝓝 (f a), AnalyticAt ℂ f (g w) ∧ deriv f (g w) ≠ 0 := by
      have hcomb := hf_an_ev.and hf'_ne_ev
      rw [← hga] at hcomb
      exact hg_cont.eventually hcomb
    filter_upwards [h1, hg_right.eventually_nhds, hg_ev_cont] with w ⟨hfan, hfnz⟩ hfg_loc hgc
    have hderiv_f : HasDerivAt f (deriv f (g w)) (g w) := hfan.differentiableAt.hasDerivAt
    have hderiv_g : HasDerivAt g (deriv f (g w))⁻¹ w :=
      hderiv_f.of_local_left_inverse hgc hfnz hfg_loc
    exact hderiv_g.differentiableAt
  have hg_an : AnalyticAt ℂ g (f a) :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr hg_diff_ev
  exact ⟨g, hg_an, hga, hg_left, hg_right, hgd.hasDerivAt.deriv⟩

/-- Factor out `(X - C a) ^ (p.rootMultiplicity a)` from a nonzero polynomial `p : ℂ[X]`. -/
theorem poly_factor_rootMultiplicity {p : Polynomial ℂ} (hp : p ≠ 0) (a : ℂ) :
    ∃ q : Polynomial ℂ,
      p = (Polynomial.X - Polynomial.C a) ^ (p.rootMultiplicity a) * q ∧ q.eval a ≠ 0 := by
  set m := p.rootMultiplicity a
  obtain ⟨q, hq⟩ := Polynomial.pow_rootMultiplicity_dvd p a
  refine ⟨q, hq, ?_⟩
  intro hqa
  obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hqa
  have hp_dvd : (Polynomial.X - Polynomial.C a) ^ (m + 1) ∣ p := by
    refine ⟨r, ?_⟩
    rw [hq, hr, pow_succ]
    ring
  have hle : m + 1 ≤ m := (Polynomial.le_rootMultiplicity_iff hp).mpr hp_dvd
  omega

/-- If `‖p.eval u‖` is bounded above and below by positive multiples of `‖u - x₀‖ ^ N` on a
punctured neighborhood of `x₀`, then `p.rootMultiplicity x₀ = N`. -/
theorem rootMultiplicity_eq_of_norm_bounds {p : Polynomial ℂ} (hp : p ≠ 0) (x₀ : ℂ)
    (N : ℕ) {c₁ c₂ δ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hδ : 0 < δ)
    (hbound : ∀ u : ℂ, 0 < ‖u - x₀‖ → ‖u - x₀‖ < δ →
      c₁ * ‖u - x₀‖ ^ N ≤ ‖p.eval u‖ ∧ ‖p.eval u‖ ≤ c₂ * ‖u - x₀‖ ^ N) :
    p.rootMultiplicity x₀ = N := by
  obtain ⟨q, hq_eq, hq_ne⟩ := poly_factor_rootMultiplicity hp x₀
  set k := p.rootMultiplicity x₀
  have hcont : ContinuousAt (fun u : ℂ ↦ ‖q.eval u‖) x₀ :=
    (Polynomial.continuous q).continuousAt.norm
  have hq_pos : 0 < ‖q.eval x₀‖ := norm_pos_iff.mpr hq_ne
  obtain ⟨δ₁, hδ₁, hq_near⟩ :=
    Metric.continuousAt_iff.mp hcont (‖q.eval x₀‖ / 2) (half_pos hq_pos)
  have hq_bounds : ∀ u : ℂ, ‖u - x₀‖ < δ₁ →
      ‖q.eval x₀‖ / 2 ≤ ‖q.eval u‖ ∧ ‖q.eval u‖ ≤ 3 * ‖q.eval x₀‖ / 2 := fun u hu ↦ by
    have h1 := hq_near (by simpa [dist_eq_norm] using hu)
    rw [Real.dist_eq, abs_lt] at h1
    constructor <;> linarith
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · set r : ℝ := min (min (δ / 2) (δ₁ / 2)) (min (1 / 2) (‖q.eval x₀‖ / (4 * c₂)))
    have hr_pos : 0 < r := by positivity
    have hr_lt_δ : r < δ := by
      have : r ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      linarith
    have hr_lt_δ₁ : r < δ₁ := by
      have : r ≤ δ₁ / 2 := (min_le_left _ _).trans (min_le_right _ _)
      linarith
    have hr_le_half : r ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hr_le_c : r ≤ ‖q.eval x₀‖ / (4 * c₂) :=
      (min_le_right _ _).trans (min_le_right _ _)
    let u : ℂ := x₀ + (r : ℂ)
    have hu_norm : ‖u - x₀‖ = r := by
      simp [u, Real.norm_of_nonneg hr_pos.le]
    have hupper := (hbound u (hu_norm.symm ▸ hr_pos) (hu_norm.symm ▸ hr_lt_δ)).2
    have hql := (hq_bounds u (hu_norm.symm ▸ hr_lt_δ₁)).1
    have hp_norm : ‖p.eval u‖ = r ^ k * ‖q.eval u‖ := by
      rw [hq_eq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, norm_mul, norm_pow, hu_norm]
    rw [hp_norm, hu_norm] at hupper
    have h1 : ‖q.eval x₀‖ / 2 * r ^ k ≤ c₂ * r ^ N :=
      (mul_le_mul_of_nonneg_right hql (pow_nonneg hr_pos.le k)).trans
        (by rw [mul_comm]; exact hupper)
    have hpow_le : r ^ N ≤ r ^ (k + 1) :=
      pow_le_pow_of_le_one hr_pos.le (by linarith) hlt
    have h2 : c₂ * r ^ N ≤ c₂ * (r ^ k * r) := by
      calc c₂ * r ^ N ≤ c₂ * r ^ (k + 1) := mul_le_mul_of_nonneg_left hpow_le hc₂.le
        _ = c₂ * (r ^ k * r) := by rw [pow_succ]
    have h3 : ‖q.eval x₀‖ / 2 * r ^ k ≤ (c₂ * r) * r ^ k := by linarith
    have h4 : ‖q.eval x₀‖ / 2 ≤ c₂ * r := le_of_mul_le_mul_right h3 (pow_pos hr_pos k)
    have h5 : c₂ * r ≤ ‖q.eval x₀‖ / 4 := by
      have hmul := mul_le_mul_of_nonneg_left hr_le_c hc₂.le
      have heq : c₂ * (‖q.eval x₀‖ / (4 * c₂)) = ‖q.eval x₀‖ / 4 := by
        field_simp [hc₂.ne']
      linarith
    linarith
  · set r : ℝ := min (min (δ / 2) (δ₁ / 2)) (min (1 / 2) (c₁ / (3 * ‖q.eval x₀‖)))
    have hr_pos : 0 < r := by positivity
    have hr_lt_δ : r < δ := by
      have : r ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      linarith
    have hr_lt_δ₁ : r < δ₁ := by
      have : r ≤ δ₁ / 2 := (min_le_left _ _).trans (min_le_right _ _)
      linarith
    have hr_le_half : r ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hr_le_c : r ≤ c₁ / (3 * ‖q.eval x₀‖) :=
      (min_le_right _ _).trans (min_le_right _ _)
    let u : ℂ := x₀ + (r : ℂ)
    have hu_norm : ‖u - x₀‖ = r := by
      simp [u, Real.norm_of_nonneg hr_pos.le]
    have hlower := (hbound u (hu_norm.symm ▸ hr_pos) (hu_norm.symm ▸ hr_lt_δ)).1
    have hqu := (hq_bounds u (hu_norm.symm ▸ hr_lt_δ₁)).2
    have hp_norm : ‖p.eval u‖ = r ^ k * ‖q.eval u‖ := by
      rw [hq_eq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, norm_mul, norm_pow, hu_norm]
    rw [hp_norm, hu_norm] at hlower
    have h1 : c₁ * r ^ N ≤ (3 * ‖q.eval x₀‖ / 2) * r ^ k :=
      hlower.trans (by
        rw [mul_comm (r ^ k)]
        exact mul_le_mul_of_nonneg_right hqu (pow_nonneg hr_pos.le k))
    have hpow_le : r ^ k ≤ r ^ (N + 1) :=
      pow_le_pow_of_le_one hr_pos.le (by linarith) hgt
    have h2 : (3 * ‖q.eval x₀‖ / 2) * r ^ k ≤ (3 * ‖q.eval x₀‖ / 2 * r) * r ^ N := by
      calc (3 * ‖q.eval x₀‖ / 2) * r ^ k
          ≤ (3 * ‖q.eval x₀‖ / 2) * r ^ (N + 1) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = (3 * ‖q.eval x₀‖ / 2 * r) * r ^ N := by rw [pow_succ]; ring
    have h3 : c₁ ≤ 3 * ‖q.eval x₀‖ / 2 * r :=
      le_of_mul_le_mul_right (h1.trans h2) (pow_pos hr_pos N)
    have h4 : 3 * ‖q.eval x₀‖ / 2 * r ≤ c₁ / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hr_le_c (by positivity : 0 ≤ 3 * ‖q.eval x₀‖ / 2)
      have heq : 3 * ‖q.eval x₀‖ / 2 * (c₁ / (3 * ‖q.eval x₀‖)) = c₁ / 2 := by
        field_simp [hq_pos.ne']
      linarith
    linarith

/-- Explicit polynomial difference quotient in the first variable of `Q(x, y, 1)`:
`Q(x, y, 1) - Q(x₀, y, 1) = (x - x₀) * diffQuot0 Q x₀ x y`. -/
def diffQuot0 (Q : MvPolynomial (Fin 3) ℂ) (x₀ x y : ℂ) : ℂ :=
  ∑ m ∈ Q.support, Q.coeff m * y ^ (m 1) *
    (∑ r ∈ Finset.range (m 0), x ^ r * x₀ ^ (m 0 - 1 - r))

/-- Algebraic identity
`(x - x₀) * diffQuot0 Q x₀ x y = eval ![x, y, 1] Q - eval ![x₀, y, 1] Q`. -/
theorem mul_diffQuot0_eq (Q : MvPolynomial (Fin 3) ℂ) (x₀ x y : ℂ) :
    (x - x₀) * diffQuot0 Q x₀ x y = eval ![x, y, 1] Q - eval ![x₀, y, 1] Q := by
  unfold diffQuot0
  rw [Finset.mul_sum, eval_eq', eval_eq', ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hgeom : (x - x₀) * ∑ r ∈ Finset.range (m 0), x ^ r * x₀ ^ (m 0 - 1 - r) =
      x ^ (m 0) - x₀ ^ (m 0) := by
    rw [mul_comm, geom_sum₂_mul]
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, one_pow, mul_one]
  set s := ∑ r ∈ Finset.range (m 0), x ^ r * x₀ ^ (m 0 - 1 - r)
  calc (x - x₀) * (Q.coeff m * y ^ (m 1) * s)
      = Q.coeff m * y ^ (m 1) * ((x - x₀) * s) := by ring
    _ = Q.coeff m * y ^ (m 1) * (x ^ (m 0) - x₀ ^ (m 0)) := by rw [hgeom]
    _ = Q.coeff m * (x ^ (m 0) * y ^ (m 1)) - Q.coeff m * (x₀ ^ (m 0) * y ^ (m 1)) := by ring

/-- At `x = x₀`, `diffQuot0 Q x₀ x₀ y` equals `eval ![x₀, y, 1] (pderiv 0 Q)`. -/
@[simp]
theorem diffQuot0_self (Q : MvPolynomial (Fin 3) ℂ) (x₀ y : ℂ) :
    diffQuot0 Q x₀ x₀ y = eval ![x₀, y, 1] (pderiv 0 Q) := by
  have hderiv : HasDerivAt (fun x : ℂ ↦ eval ![x, y, 1] Q)
      (eval ![x₀, y, 1] (pderiv 0 Q)) x₀ := by
    have hγ : ∀ k : Fin 3, HasDerivAt (fun x : ℂ ↦ (![x, y, 1] : Fin 3 → ℂ) k)
        (![(1 : ℂ), 0, 0] k) x₀ := fun k ↦ by
      fin_cases k
      · exact hasDerivAt_id' x₀
      · exact hasDerivAt_const x₀ y
      · exact hasDerivAt_const x₀ (1 : ℂ)
    have h := hasDerivAt_eval_comp (P := Q) hγ
    simpa [Fin.sum_univ_three] using h
  have hcont : ContinuousAt (fun x : ℂ ↦ diffQuot0 Q x₀ x y) x₀ := by
    unfold diffQuot0
    fun_prop
  have hslope : Tendsto
      (fun x : ℂ ↦ (x - x₀)⁻¹ * (eval ![x, y, 1] Q - eval ![x₀, y, 1] Q))
      (𝓝[≠] x₀) (𝓝 (eval ![x₀, y, 1] (pderiv 0 Q))) := by
    have h := hasDerivAt_iff_tendsto_slope.mp hderiv
    have heq : slope (fun x : ℂ ↦ eval ![x, y, 1] Q) x₀ =
        fun x : ℂ ↦ (x - x₀)⁻¹ * (eval ![x, y, 1] Q - eval ![x₀, y, 1] Q) := by
      ext x; simp [slope_def_field, div_eq_inv_mul]
    rwa [heq] at h
  have hslope' : Tendsto
      (fun x : ℂ ↦ (x - x₀)⁻¹ * (eval ![x, y, 1] Q - eval ![x₀, y, 1] Q))
      (𝓝[≠] x₀) (𝓝 (diffQuot0 Q x₀ x₀ y)) := by
    refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hne : x - x₀ ≠ 0 := sub_ne_zero.mpr hx
    rw [← mul_diffQuot0_eq, inv_mul_cancel_left₀ hne]
  exact tendsto_nhds_unique hslope' hslope

/-- Composition of `diffQuot0 Q x₀` with an analytic function `ψ` is analytic. -/
theorem analyticAt_diffQuot0 {Q : MvPolynomial (Fin 3) ℂ} {x₀ y₀ : ℂ} {ψ : ℂ → ℂ}
    (hψ : AnalyticAt ℂ ψ y₀) :
    AnalyticAt ℂ (fun y ↦ diffQuot0 Q x₀ (ψ y) y) y₀ := by
  unfold diffQuot0
  refine Finset.analyticAt_fun_sum _ fun m _ ↦ ?_
  refine (analyticAt_const.mul (analyticAt_id.pow _)).mul ?_
  refine Finset.analyticAt_fun_sum _ fun r _ ↦ ?_
  exact (hψ.pow _).mul analyticAt_const

/-- Explicit double divided difference of a polynomial `p : ℂ[X]` at `(a, b)`:
when `p.eval a = 0`, `p.eval b = 0`, and `a ≠ b`, we have
`p(y) = (y - a)(y - b) doubleQuot p a b y`, while at `(y₀, y₀, y₀)` we have
`2 * doubleQuot p y₀ y₀ y₀ = p''(y₀)`. -/
def doubleQuot (p : Polynomial ℂ) (a b y : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k *
    ∑ r ∈ Finset.range k, a ^ (k - 1 - r) *
      ∑ j ∈ Finset.range r, y ^ j * b ^ (r - 1 - j)

/-- Exact polynomial factorization `p.eval y = (y - a) * (y - b) * doubleQuot p a b y` when
`p.eval a = 0`, `p.eval b = 0`, and `a ≠ b`. -/
theorem eval_eq_mul_doubleQuot {p : Polynomial ℂ} {a b : ℂ}
    (ha : p.eval a = 0) (hb : p.eval b = 0) (hab : a ≠ b) (y : ℂ) :
    p.eval y = (y - a) * (y - b) * doubleQuot p a b y := by
  let q₁ : ℂ → ℂ := fun z ↦
    ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k *
      ∑ r ∈ Finset.range k, z ^ r * a ^ (k - 1 - r)
  have hq₁ : ∀ z, (z - a) * q₁ z = p.eval z := fun z ↦ by
    have hsub : p.eval z = p.eval z - p.eval a := by rw [ha, sub_zero]
    rw [hsub, Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range,
      ← Finset.sum_sub_distrib]
    dsimp only [q₁]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hg : (z - a) * ∑ r ∈ Finset.range k, z ^ r * a ^ (k - 1 - r) = z ^ k - a ^ k := by
      rw [mul_comm, geom_sum₂_mul]
    set s := ∑ r ∈ Finset.range k, z ^ r * a ^ (k - 1 - r)
    calc (z - a) * (p.coeff k * s) = p.coeff k * ((z - a) * s) := by ring
      _ = p.coeff k * (z ^ k - a ^ k) := by rw [hg]
      _ = p.coeff k * z ^ k - p.coeff k * a ^ k := by ring
  have hq₁_b : q₁ b = 0 := by
    have h := hq₁ b
    rw [hb] at h
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hab.symm)
  have hq₂ : (y - b) * doubleQuot p a b y = q₁ y - q₁ b := by
    unfold doubleQuot
    dsimp only [q₁]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hstep : (y - b) * (p.coeff k *
          ∑ r ∈ Finset.range k, a ^ (k - 1 - r) *
            ∑ j ∈ Finset.range r, y ^ j * b ^ (r - 1 - j)) =
        p.coeff k * ((y - b) *
          ∑ r ∈ Finset.range k, a ^ (k - 1 - r) *
            ∑ j ∈ Finset.range r, y ^ j * b ^ (r - 1 - j)) := by ring
    rw [hstep]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hg : (y - b) * ∑ j ∈ Finset.range r, y ^ j * b ^ (r - 1 - j) = y ^ r - b ^ r := by
      rw [mul_comm, geom_sum₂_mul]
    set t := ∑ j ∈ Finset.range r, y ^ j * b ^ (r - 1 - j)
    calc (y - b) * (a ^ (k - 1 - r) * t)
        = a ^ (k - 1 - r) * ((y - b) * t) := by ring
      _ = a ^ (k - 1 - r) * (y ^ r - b ^ r) := by rw [hg]
      _ = y ^ r * a ^ (k - 1 - r) - b ^ r * a ^ (k - 1 - r) := by ring
  rw [← hq₁ y, mul_assoc, hq₂, hq₁_b, sub_zero]

/-- Derivative of `p` at two distinct roots `a ≠ b` expressed via `doubleQuot`. -/
theorem derivative_eval_of_two_roots {p : Polynomial ℂ} {a b : ℂ}
    (ha : p.eval a = 0) (hb : p.eval b = 0) (hab : a ≠ b) :
    p.derivative.eval a = (a - b) * doubleQuot p a b a ∧
    p.derivative.eval b = (b - a) * doubleQuot p a b b := by
  have hcont : ∀ z, ContinuousAt (fun y ↦ doubleQuot p a b y) z := fun z ↦ by
    unfold doubleQuot
    fun_prop
  have hslope_at : ∀ c d : ℂ, (∀ y, p.eval y = (y - c) * (y - d) * doubleQuot p a b y) →
      p.eval c = 0 → p.derivative.eval c = (c - d) * doubleQuot p a b c := fun c d hfac hc ↦ by
    have hd : HasDerivAt (fun y ↦ p.eval y) (p.derivative.eval c) c := Polynomial.hasDerivAt p c
    have hs1 : Tendsto (fun y ↦ (y - c)⁻¹ * (p.eval y - p.eval c))
        (𝓝[≠] c) (𝓝 (p.derivative.eval c)) := by
      have h := hasDerivAt_iff_tendsto_slope.mp hd
      have heq : slope (fun y : ℂ ↦ p.eval y) c =
          fun y : ℂ ↦ (y - c)⁻¹ * (p.eval y - p.eval c) := by
        ext y; simp [slope_def_field, div_eq_inv_mul]
      rwa [heq] at h
    have hs2 : Tendsto (fun y ↦ (y - c)⁻¹ * (p.eval y - p.eval c))
        (𝓝[≠] c) (𝓝 ((c - d) * doubleQuot p a b c)) := by
      have hct : ContinuousAt (fun y ↦ (y - d) * doubleQuot p a b y) c :=
        (continuousAt_id.sub continuousAt_const).mul (hcont c)
      refine (hct.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hne : y - c ≠ 0 := sub_ne_zero.mpr hy
      rw [hc, sub_zero, hfac y, mul_assoc, inv_mul_cancel_left₀ hne]
    exact tendsto_nhds_unique hs1 hs2
  refine ⟨hslope_at a b (eval_eq_mul_doubleQuot ha hb hab) ha,
    hslope_at b a (fun y ↦ by rw [eval_eq_mul_doubleQuot ha hb hab y]; ring) hb⟩

/-- Diagonal value `2 * doubleQuot p y₀ y₀ y₀ = p.derivative.derivative.eval y₀`. -/
theorem two_mul_doubleQuot_diag (p : Polynomial ℂ) (y₀ : ℂ) :
    2 * doubleQuot p y₀ y₀ y₀ = p.derivative.derivative.eval y₀ := by
  have htri_nat : ∀ k : ℕ, 2 * ∑ r ∈ Finset.range k, r = k * (k - 1) := fun k ↦ by
    induction k with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      cases n with
      | zero => simp
      | succ m => simp; ring
  have hsum : ∀ k : ℕ,
      2 * (∑ r ∈ Finset.range k, y₀ ^ (k - 1 - r) *
        ∑ j ∈ Finset.range r, y₀ ^ j * y₀ ^ (r - 1 - j)) =
      (k : ℂ) * ((k - 1 : ℕ) : ℂ) * y₀ ^ (k - 2) := fun k ↦ by
    have hinner : ∀ r ∈ Finset.range k,
        y₀ ^ (k - 1 - r) * ∑ j ∈ Finset.range r, y₀ ^ j * y₀ ^ (r - 1 - j) =
        (r : ℂ) * y₀ ^ (k - 2) := fun r hr ↦ by
      cases r with
      | zero => simp
      | succ r' =>
        have hk2 : 2 ≤ k := by
          have := Finset.mem_range.mp hr
          omega
        have hterm : ∀ j ∈ Finset.range (r' + 1), y₀ ^ j * y₀ ^ (r' - j) = y₀ ^ r' :=
          fun j hj ↦ by
            rw [← pow_add, add_tsub_cancel_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
        simp only [Nat.add_sub_cancel]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hexp : k - 1 - (r' + 1) + r' = k - 2 := by
          have := Finset.mem_range.mp hr
          omega
        calc y₀ ^ (k - 1 - (r' + 1)) * ((r' + 1 : ℕ) * y₀ ^ r')
            = ((r' + 1 : ℕ) : ℂ) * (y₀ ^ (k - 1 - (r' + 1)) * y₀ ^ r') := by ring
          _ = ((r' + 1 : ℕ) : ℂ) * y₀ ^ (k - 2) := by rw [← pow_add, hexp]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, ← mul_assoc]
    congr 1
    have hc : ((2 * ∑ r ∈ Finset.range k, r : ℕ) : ℂ) = ((k * (k - 1) : ℕ) : ℂ) :=
      congrArg Nat.cast (htri_nat k)
    simpa [Nat.cast_mul, Nat.cast_sum] using hc
  have hdd : p.derivative.derivative.eval y₀ =
      ∑ k ∈ Finset.range (p.natDegree + 1),
        p.coeff k * ((k : ℂ) * ((k - 1 : ℕ) : ℂ) * y₀ ^ (k - 2)) := by
    have hdeg : p.derivative.derivative.natDegree ≤ p.natDegree := by
      have h1 := Polynomial.natDegree_derivative_le p.derivative
      have h2 := Polynomial.natDegree_derivative_le p
      omega
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    have hcoeff : ∀ m, p.derivative.derivative.coeff m =
        p.coeff (m + 2) * ((m + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) := fun m ↦ by
      rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative]
      push_cast; ring
    simp_rw [hcoeff]
    have hshift :
        ∑ k ∈ Finset.range (p.natDegree + 1),
          p.coeff k * ((k : ℂ) * ((k - 1 : ℕ) : ℂ) * y₀ ^ (k - 2)) =
        ∑ m ∈ Finset.range (p.natDegree + 1),
          p.coeff (m + 2) * ((m + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) * y₀ ^ m := by
      have hzero_hi : ∀ m, p.natDegree < m + 2 → p.coeff (m + 2) = 0 := fun m hm ↦
        Polynomial.coeff_eq_zero_of_natDegree_lt hm
      cases hnd : p.natDegree with
      | zero =>
        simp [hzero_hi 0 (by omega)]
      | succ n =>
        cases n with
        | zero =>
          simp [Finset.sum_range_succ, hzero_hi 0 (by omega), hzero_hi 1 (by omega)]
        | succ n' =>
          have h1 : ∑ k ∈ Finset.range (n' + 3),
              p.coeff k * ((k : ℂ) * ((k - 1 : ℕ) : ℂ) * y₀ ^ (k - 2)) =
              ∑ m ∈ Finset.range (n' + 1),
                p.coeff (m + 2) * (((m + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) * y₀ ^ m) := by
            rw [Finset.sum_range_succ', Finset.sum_range_succ']
            simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.sub_self,
              Nat.add_sub_cancel]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            have hsub2 : m + 1 + 1 - 2 = m := by omega
            have hadd2 : m + 1 + 1 = m + 2 := by omega
            rw [hsub2, hadd2]
          have h2 : ∑ m ∈ Finset.range (n' + 3),
              p.coeff (m + 2) * ((m + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) * y₀ ^ m =
              ∑ m ∈ Finset.range (n' + 1),
                p.coeff (m + 2) * ((m + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) * y₀ ^ m := by
            rw [Finset.sum_range_succ, Finset.sum_range_succ,
              hzero_hi (n' + 1) (by omega), hzero_hi (n' + 2) (by omega)]
            simp
          rw [h1, h2]
          refine Finset.sum_congr rfl fun m _ ↦ by ring
    exact hshift.symm
  rw [hdd, doubleQuot, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc 2 * (p.coeff k * ∑ r ∈ Finset.range k, y₀ ^ (k - 1 - r) *
        ∑ j ∈ Finset.range r, y₀ ^ j * y₀ ^ (r - 1 - j))
      = p.coeff k * (2 * ∑ r ∈ Finset.range k, y₀ ^ (k - 1 - r) *
          ∑ j ∈ Finset.range r, y₀ ^ j * y₀ ^ (r - 1 - j)) := by ring
    _ = p.coeff k * ((k : ℂ) * ((k - 1 : ℕ) : ℂ) * y₀ ^ (k - 2)) := by rw [hsum k]

/-- Continuity of `doubleQuot` for a polynomial family `f u = R.map (Polynomial.evalRingHom u)`
of constant degree `d`. -/
theorem continuousAt_doubleQuot_family {R : Polynomial (Polynomial ℂ)} {d : ℕ}
    (hdeg : ∀ u : ℂ, (R.map (Polynomial.evalRingHom u)).natDegree = d)
    {a b y : ℂ → ℂ} {x₀ : ℂ}
    (ha : ContinuousAt a x₀) (hb : ContinuousAt b x₀) (hy : ContinuousAt y x₀) :
    ContinuousAt
      (fun u ↦ doubleQuot (R.map (Polynomial.evalRingHom u)) (a u) (b u) (y u)) x₀ := by
  have heq : (fun u ↦ doubleQuot (R.map (Polynomial.evalRingHom u)) (a u) (b u) (y u)) =
      fun u ↦ ∑ k ∈ Finset.range (d + 1), (R.coeff k).eval u *
        ∑ r ∈ Finset.range k, (a u) ^ (k - 1 - r) *
          ∑ j ∈ Finset.range r, (y u) ^ j * (b u) ^ (r - 1 - j) := by
    ext u
    simp only [doubleQuot, hdeg u, Polynomial.coeff_map, Polynomial.coe_evalRingHom]
  rw [heq]
  have hpoly : ∀ k, ContinuousAt (fun u ↦ (R.coeff k).eval u) x₀ :=
    fun k ↦ (Polynomial.continuous (R.coeff k)).continuousAt
  fun_prop

/-! ### Frame helpers for `GenericPolarFrame` -/

/-- Discriminant contribution of `(x₀, y₀)` in a `GenericPolarFrame`: `2` at an ordinary node
and `m - 1` at a smooth point of vertical multiplicity `m`. -/
def polarBranchOrder (C : NodalPlaneCurve) (P : GenericPolarFrame C) (x₀ y₀ : ℂ) : ℕ := by
  classical
  let F₁C := MvPolynomial.map (algebraMap ℝ ℂ) P.F₁
  let fx₀ := (monicBivar F₁C).map (Polynomial.evalRingHom x₀)
  exact if IsSingularPoint F₁C ![x₀, y₀, 1] then 2 else fx₀.rootMultiplicity y₀ - 1

/-- Complex matrix associated to a `GenericPolarFrame`. -/
def GenericPolarFrame.MC {C : NodalPlaneCurve} (P : GenericPolarFrame C) :
    Matrix.GeneralLinearGroup (Fin 3) ℂ :=
  Matrix.GeneralLinearGroup.map (algebraMap ℝ ℂ) P.M

/-- Complexified polynomial `F₁C` of a `GenericPolarFrame`. -/
def GenericPolarFrame.F₁C {C : NodalPlaneCurve} (P : GenericPolarFrame C) :
    MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.map (algebraMap ℝ ℂ) P.F₁

theorem polarBranchOrder_of_isSingular {C : NodalPlaneCurve} (P : GenericPolarFrame C)
    {x₀ y₀ : ℂ} (h : IsSingularPoint P.F₁C ![x₀, y₀, 1]) :
    polarBranchOrder C P x₀ y₀ = 2 := by
  simp only [polarBranchOrder, GenericPolarFrame.F₁C] at h ⊢
  split_ifs
  rfl

theorem polarBranchOrder_of_not_isSingular {C : NodalPlaneCurve} (P : GenericPolarFrame C)
    {x₀ y₀ : ℂ} (h : ¬ IsSingularPoint P.F₁C ![x₀, y₀, 1]) :
    polarBranchOrder C P x₀ y₀ =
      ((monicBivar P.F₁C).map (Polynomial.evalRingHom x₀)).rootMultiplicity y₀ - 1 := by
  simp only [polarBranchOrder, GenericPolarFrame.F₁C] at h ⊢
  split_ifs
  rfl

theorem GenericPolarFrame.hnode_nonvert_F₁C {C : NodalPlaneCurve} (P : GenericPolarFrame C)
    (v : Fin 3 → ℂ) (hsing : IsSingularPoint P.F₁C v) (hv : v ≠ 0) :
    eval v (pderiv 1 (pderiv 1 P.F₁C)) ≠ 0 :=
  P.hnode_nonvert v hsing hv

theorem GenericPolarFrame.hinf_simple_F₁C {C : NodalPlaneCurve} (P : GenericPolarFrame C)
    (r : ℂ) (h0 : eval ![1, r, 0] P.F₁C = 0) :
    eval ![1, r, 0] (pderiv 1 P.F₁C) ≠ 0 :=
  P.hinf_simple r h0

theorem GenericPolarFrame.F₁C_eq {C : NodalPlaneCurve} (P : GenericPolarFrame C) :
    P.F₁C = transformPoly P.MC.1 C.FC := by
  simp only [GenericPolarFrame.F₁C, P.hF₁_eq, map_transformPoly, NodalPlaneCurve.FC_eq]
  rfl

theorem GenericPolarFrame.F₁C_isHomogeneous {C : NodalPlaneCurve} (P : GenericPolarFrame C) :
    P.F₁C.IsHomogeneous C.d := by
  rw [P.F₁C_eq]
  exact transformPoly_isHomogeneous P.MC.1 C.hFC

theorem GenericPolarFrame.eval_010_ne_zero {C : NodalPlaneCurve} (P : GenericPolarFrame C) :
    eval ![0, 1, 0] P.F₁C ≠ 0 := by
  have hvec : (![0, 1, 0] : Fin 3 → ℂ) = Complex.ofRealHom ∘ ![0, 1, 0] := by
    ext i; fin_cases i <;> simp
  rw [GenericPolarFrame.F₁C, hvec, eval_map_ofReal_comp]
  exact Complex.ofReal_ne_zero.mpr P.h010

theorem GenericPolarFrame.fiber_monic_and_natDegree {C : NodalPlaneCurve}
    (P : GenericPolarFrame C) (x : ℂ) :
    ((monicBivar P.F₁C).map (Polynomial.evalRingHom x)).Monic ∧
    ((monicBivar P.F₁C).map (Polynomial.evalRingHom x)).natDegree = C.d := by
  obtain ⟨hmon, hnd⟩ := monicBivar_monic_and_natDegree P.F₁C_isHomogeneous P.eval_010_ne_zero
  exact ⟨hmon.map _, by rw [hmon.natDegree_map, hnd]⟩

theorem GenericPolarFrame.eval_discPoly_eq_prod {C : NodalPlaneCurve} (P : GenericPolarFrame C)
    (x : ℂ) :
    (discPoly P.F₁C C.d).eval x =
      (((monicBivar P.F₁C).map (Polynomial.evalRingHom x)).roots.map
        ((monicBivar P.F₁C).map (Polynomial.evalRingHom x)).derivative.eval).prod :=
  eval_discPoly C.hd P.F₁C_isHomogeneous P.eval_010_ne_zero x

/-- At a smooth affine point `(x₀, y₀, 1)` of `P.F₁C`, if `pderiv 1 P.F₁C` vanishes then
`pderiv 0 P.F₁C` does not vanish. -/
theorem pderiv0_ne_zero_of_smooth_vertical {C : NodalPlaneCurve} (P : GenericPolarFrame C)
    {x₀ y₀ : ℂ} (h0 : eval ![x₀, y₀, 1] P.F₁C = 0)
    (hsmooth : ¬ IsSingularPoint P.F₁C ![x₀, y₀, 1])
    (h1 : eval ![x₀, y₀, 1] (pderiv 1 P.F₁C) = 0) :
    eval ![x₀, y₀, 1] (pderiv 0 P.F₁C) ≠ 0 := by
  intro hp0
  apply hsmooth
  refine ⟨h0, fun k ↦ ?_⟩
  fin_cases k
  · exact hp0
  · exact h1
  · have heuler := eval_firstPolar_self P.F₁C_isHomogeneous ![x₀, y₀, 1]
    rw [eval_firstPolar] at heuler
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, h0, hp0, h1, mul_zero, zero_add, one_mul] at heuler
    simpa using heuler

/-- Local analytic coordinate factorization at a smooth affine point `q ∈ C.SmoothLocus` in a
`GenericPolarFrame`: if `w z := P.MC⁻¹.1.mulVec (L.γ z)` has `w 0 2 ≠ 0`, `x z := w z 0 / w z 2`,
`y z := w z 1 / w z 2`, and `m` is the root multiplicity of `y 0` in the vertical fiber at `x 0`,
then `1 ≤ m` and `x z - x 0 = z ^ m * u z` locally with `u` analytic and `u 0 ≠ 0`. Moreover,
when `m ≥ 2`, `x` is locally an analytic function `ψ` of `y` with `ψ t - x 0 = (t - y 0) ^ m * h t`
and `h (y 0) ≠ 0`. -/
theorem smooth_affine_x_factorization {C : NodalPlaneCurve} (P : GenericPolarFrame C)
    {q : C.SmoothLocus} (L : C.LocalImmersion (TauCeti.PunctureFilling.incl C.branchMap q))
    (hw2 : (P.MC⁻¹.1.mulVec (L.γ 0)) 2 ≠ 0) :
    let w : ℂ → Fin 3 → ℂ := fun z ↦ P.MC⁻¹.1.mulVec (L.γ z)
    let x : ℂ → ℂ := fun z ↦ w z 0 / w z 2
    let y : ℂ → ℂ := fun z ↦ w z 1 / w z 2
    let m : ℕ := ((monicBivar P.F₁C).map (Polynomial.evalRingHom (x 0))).rootMultiplicity (y 0)
    1 ≤ m ∧
    (∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), x z - x 0 = z ^ m * u z) ∧
    (2 ≤ m → ∃ (ψ h : ℂ → ℂ), AnalyticAt ℂ ψ (y 0) ∧ AnalyticAt ℂ h (y 0) ∧
      ψ (y 0) = x 0 ∧ h (y 0) ≠ 0 ∧
      (∀ᶠ t in 𝓝 (y 0), eval ![ψ t, t, 1] P.F₁C = 0) ∧
      (∀ᶠ t in 𝓝 (y 0), ψ t - x 0 = (t - y 0) ^ m * h t)) := by
  intro w x y m
  have hw_anal : ∀ k : Fin 3, AnalyticAt ℂ (fun z ↦ w z k) 0 := fun k ↦ by
    have hrow : (fun z ↦ w z k) = fun z ↦ ∑ j : Fin 3, P.MC⁻¹.1 k j * L.γ z j := by
      ext z; simp [w, Matrix.mulVec, dotProduct]
    rw [hrow]
    exact Finset.analyticAt_fun_sum _ fun j _ ↦ analyticAt_const.mul (L.hγ_anal j)
  have hx_anal : AnalyticAt ℂ x 0 := (hw_anal 0).div (hw_anal 2) hw2
  have hy_anal : AnalyticAt ℂ y 0 := (hw_anal 1).div (hw_anal 2) hw2
  have hF₁_ev : ∀ᶠ z in 𝓝 (0 : ℂ), eval ![x z, y z, 1] P.F₁C = 0 := by
    have hw2_ev : ∀ᶠ z in 𝓝 (0 : ℂ), w z 2 ≠ 0 :=
      (hw_anal 2).continuousAt.eventually_ne hw2
    filter_upwards [L.hγ_ev, hw2_ev] with z ⟨_, hne, hres⟩ hw2z
    have hmem : Projectivization.mk ℂ (L.γ z) hne ∈ C.complexCurveSet := by
      rw [← hres]; exact C.resolve_mem_complexCurveSet _
    have hγ0 : eval (L.γ z) C.FC = 0 := (C.mem_complexCurveSet_mk (L.γ z) hne).mp hmem
    have hw0 : eval (w z) P.F₁C = 0 := by
      rw [P.F₁C_eq, eval_transformPoly]
      have hmul : P.MC.1.mulVec (w z) = L.γ z := by
        simp [w, Matrix.mulVec_mulVec]
      rwa [hmul]
    have hscale : (![x z, y z, 1] : Fin 3 → ℂ) = (w z 2)⁻¹ • w z := by
      ext k; fin_cases k <;> simp [x, y, div_eq_inv_mul, hw2z]
    rw [hscale, isHomogeneous_eval_smul P.F₁C_isHomogeneous, hw0, mul_zero]
  have hF₁_0 : eval ![x 0, y 0, 1] P.F₁C = 0 := hF₁_ev.self_of_nhds
  have hsmooth : ¬ IsSingularPoint P.F₁C ![x 0, y 0, 1] := by
    intro hsing
    have hscale : w 0 = w 0 2 • ![x 0, y 0, 1] := by
      ext k; fin_cases k
      · simp only [Pi.smul_apply, smul_eq_mul, x]
        exact (mul_div_cancel₀ _ hw2).symm
      · simp only [Pi.smul_apply, smul_eq_mul, y]
        exact (mul_div_cancel₀ _ hw2).symm
      · simp
    have hsing_w : IsSingularPoint P.F₁C (w 0) := by
      rw [hscale]
      exact (isSingularPoint_smul_of_isHomogeneous P.F₁C_isHomogeneous hw2).mpr hsing
    have hsing_γ : IsSingularPoint C.FC (L.γ 0) := by
      have hmul : P.MC.1.mulVec (w 0) = L.γ 0 := by simp [w, Matrix.mulVec_mulVec]
      rw [← hmul]
      exact (isSingularPoint_transformPoly_iff P.MC C.FC (w 0)).mp (P.F₁C_eq ▸ hsing_w)
    have hq_sing : q.1 ∈ _root_.AlgebraicGeometry.projComplexSingularSet C.F := by
      have hres : C.resolve (TauCeti.PunctureFilling.incl C.branchMap q) = q.1 :=
        C.resolve_incl q
      rw [← hres, ← L.hγ0_eq]
      rw [NodalPlaneCurve.FC_eq] at hsing_γ
      exact (_root_.AlgebraicGeometry.mem_projComplexSingularSet_mk C.hF (L.γ 0) L.hγ0_ne).mpr
        hsing_γ
    exact q.2.2 hq_sing
  let fx₀ := (monicBivar P.F₁C).map (Polynomial.evalRingHom (x 0))
  obtain ⟨hmon, _⟩ := P.fiber_monic_and_natDegree (x 0)
  have hfx₀_ne : fx₀ ≠ 0 := hmon.ne_zero
  have hroot0 : fx₀.IsRoot (y 0) := by
    rw [Polynomial.IsRoot, eval_map_monicBivar, hF₁_0, mul_zero]
  have hm1 : 1 ≤ m := by
    have hpos : 0 < m := (Polynomial.rootMultiplicity_pos hfx₀_ne).mpr hroot0
    omega
  -- Linear independence of `w 0` and `deriv w 0` yields `(deriv x 0, deriv y 0) ≠ (0, 0)`.
  have hxy'_ne : deriv x 0 ≠ 0 ∨ deriv y 0 ≠ 0 := by
    by_contra hboth
    push Not at hboth
    obtain ⟨hx'0, hy'0⟩ := hboth
    have hw_deriv : ∀ k, HasDerivAt (fun z ↦ w z k) (deriv (fun z ↦ w z k) 0) 0 :=
      fun k ↦ (hw_anal k).differentiableAt.hasDerivAt
    have hdx : deriv x 0 = (deriv (fun z ↦ w z 0) 0 * w 0 2 - w 0 0 * deriv (fun z ↦ w z 2) 0) /
        (w 0 2) ^ 2 := ((hw_deriv 0).div (hw_deriv 2) hw2).deriv
    have hdy : deriv y 0 = (deriv (fun z ↦ w z 1) 0 * w 0 2 - w 0 1 * deriv (fun z ↦ w z 2) 0) /
        (w 0 2) ^ 2 := ((hw_deriv 1).div (hw_deriv 2) hw2).deriv
    rw [hx'0] at hdx
    rw [hy'0] at hdy
    have h0' : deriv (fun z ↦ w z 0) 0 = (deriv (fun z ↦ w z 2) 0 / w 0 2) * w 0 0 := by
      have hnum : deriv (fun z ↦ w z 0) 0 * w 0 2 - w 0 0 * deriv (fun z ↦ w z 2) 0 = 0 :=
        (div_eq_zero_iff.mp hdx.symm).resolve_right (pow_ne_zero 2 hw2)
      have hmul : deriv (fun z ↦ w z 0) 0 * w 0 2 = deriv (fun z ↦ w z 2) 0 * w 0 0 := by
        linear_combination hnum
      rw [div_mul_eq_mul_div, eq_div_iff hw2]
      exact hmul
    have h1' : deriv (fun z ↦ w z 1) 0 = (deriv (fun z ↦ w z 2) 0 / w 0 2) * w 0 1 := by
      have hnum : deriv (fun z ↦ w z 1) 0 * w 0 2 - w 0 1 * deriv (fun z ↦ w z 2) 0 = 0 :=
        (div_eq_zero_iff.mp hdy.symm).resolve_right (pow_ne_zero 2 hw2)
      have hmul : deriv (fun z ↦ w z 1) 0 * w 0 2 = deriv (fun z ↦ w z 2) 0 * w 0 1 := by
        linear_combination hnum
      rw [div_mul_eq_mul_div, eq_div_iff hw2]
      exact hmul
    let c : ℂ := deriv (fun z ↦ w z 2) 0 / w 0 2
    have hdw_eq : ∀ k, deriv (fun z ↦ w z k) 0 = c * w 0 k := fun k ↦ by
      fin_cases k
      · exact h0'
      · exact h1'
      · exact (div_mul_cancel₀ _ hw2).symm
    have hdγ_eq : deriv L.γ 0 = c • L.γ 0 := by
      have hγ_row : ∀ k z, L.γ z k = ∑ j : Fin 3, P.MC.1 k j * w z j := fun k z ↦ by
        have h1 : P.MC.1.mulVec (w z) = L.γ z := by simp [w, Matrix.mulVec_mulVec]
        simpa [Matrix.mulVec, dotProduct] using (congr_fun h1 k).symm
      ext k
      rw [deriv_pi_apply (fun j ↦ (L.hγ_anal j).differentiableAt) k]
      have hd_row : HasDerivAt (fun z ↦ L.γ z k)
          (∑ j : Fin 3, P.MC.1 k j * deriv (fun z ↦ w z j) 0) 0 := by
        have heq : (fun z ↦ L.γ z k) = fun z ↦ ∑ j : Fin 3, P.MC.1 k j * w z j :=
          funext (hγ_row k)
        rw [heq]
        exact HasDerivAt.fun_sum fun j _ ↦ (hw_deriv j).const_mul (P.MC.1 k j)
      rw [hd_row.deriv]
      simp only [hdw_eq, Pi.smul_apply, smul_eq_mul, hγ_row k 0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hdep := Fintype.linearIndependent_iff.mp L.hγ_li ![c, -1] (by
      simp [Fin.sum_univ_two, hdγ_eq]) 1
    simp at hdep
  -- Differentiate `F₁C(x z, y z, 1) = 0` at `0`.
  have hchain0 : eval ![x 0, y 0, 1] (pderiv 0 P.F₁C) * deriv x 0 +
      eval ![x 0, y 0, 1] (pderiv 1 P.F₁C) * deriv y 0 = 0 := by
    have hγ' : ∀ k : Fin 3, HasDerivAt (fun z ↦ (![x z, y z, 1] : Fin 3 → ℂ) k)
        (![deriv x 0, deriv y 0, 0] k) 0 := fun k ↦ by
      fin_cases k
      · exact hx_anal.differentiableAt.hasDerivAt
      · exact hy_anal.differentiableAt.hasDerivAt
      · exact hasDerivAt_const 0 (1 : ℂ)
    have hcomp := hasDerivAt_eval_comp (P := P.F₁C) hγ'
    have hzero : HasDerivAt (fun _ : ℂ ↦ (0 : ℂ)) 0 0 := hasDerivAt_const 0 0
    have hsame : (fun z ↦ eval ![x z, y z, 1] P.F₁C) =ᶠ[𝓝 0] (fun _ ↦ 0) := hF₁_ev
    have hderiv0 := (hzero.congr_of_eventuallyEq hsame).unique hcomp
    simp [Fin.sum_univ_three] at hderiv0
    linear_combination -hderiv0
  have hfx₀_deriv_eq : ∀ t : ℂ,
      fx₀.derivative.eval t = (eval ![0, 1, 0] P.F₁C)⁻¹ * eval ![x 0, t, 1] (pderiv 1 P.F₁C) :=
    fun t ↦ by
      change ((monicBivar P.F₁C).map (Polynomial.evalRingHom (x 0))).derivative.eval t = _
      rw [Polynomial.derivative_map, eval_map_monicBivar_derivative]
  by_cases hm_eq1 : m = 1
  · have hp1_ne : eval ![x 0, y 0, 1] (pderiv 1 P.F₁C) ≠ 0 := by
      intro hp1
      have hfd0 : fx₀.derivative.eval (y 0) = 0 := by rw [hfx₀_deriv_eq, hp1, mul_zero]
      obtain ⟨q₀, hq₀_eq, hq₀_ne⟩ := poly_factor_rootMultiplicity hfx₀_ne (y 0)
      change fx₀ = (Polynomial.X - Polynomial.C (y 0)) ^ m * q₀ at hq₀_eq
      rw [hm_eq1, pow_one] at hq₀_eq
      have hd := congrArg (fun r : Polynomial ℂ ↦ r.derivative.eval (y 0)) hq₀_eq
      simp [Polynomial.derivative_mul, Polynomial.derivative_sub, hfd0] at hd
      exact hq₀_ne hd.symm
    have hx'_ne : deriv x 0 ≠ 0 := by
      intro hx'0
      rw [hx'0, mul_zero, zero_add] at hchain0
      have hy'0 : deriv y 0 = 0 := (mul_eq_zero.mp hchain0).resolve_left hp1_ne
      exact hxy'_ne.elim (fun h ↦ h hx'0) (fun h ↦ h hy'0)
    have hx_sub_an : AnalyticAt ℂ (fun z ↦ x z - x 0) 0 := hx_anal.sub analyticAt_const
    have hnot_ev0 : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), x z - x 0 = 0 := fun hev0 ↦ by
      have hd0 : deriv (fun z ↦ x z - x 0) 0 = 0 := by
        rw [Filter.EventuallyEq.deriv_eq hev0, deriv_const]
      rw [deriv_sub_const] at hd0
      exact hx'_ne hd0
    obtain ⟨n, u, hu_an, hu0, hfact⟩ :=
      hx_sub_an.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hnot_ev0
    have hfact' : (fun z ↦ x z - x 0) =ᶠ[𝓝 (0 : ℂ)] (fun z ↦ z ^ n * u z) := by
      filter_upwards [hfact] with z hz
      simpa [smul_eq_mul] using hz
    have hn1 : n = 1 := by
      have h0 : (0 : ℂ) ^ n * u 0 = 0 := by
        have := hfact'.self_of_nhds; simpa using this.symm
      have hn_pos : 0 < n := by
        by_contra h0'; push Not at h0'
        have hn0 : n = 0 := Nat.eq_zero_of_le_zero h0'
        rw [hn0, pow_zero, one_mul] at h0
        exact hu0 h0
      by_cases h1 : n = 1
      · exact h1
      · have hn2 : 2 ≤ n := by omega
        have hd_rhs : HasDerivAt (fun z ↦ z ^ n * u z) 0 0 := by
          have h1 := (hasDerivAt_pow n (0 : ℂ)).fun_mul hu_an.differentiableAt.hasDerivAt
          have hzero1 : (0 : ℂ) ^ (n - 1) = 0 := zero_pow (by omega)
          have hzero2 : (0 : ℂ) ^ n = 0 := zero_pow (by omega)
          simpa [hzero1, hzero2] using h1
        have hd_lhs : HasDerivAt (fun z ↦ x z - x 0) (deriv x 0) 0 :=
          hx_anal.differentiableAt.hasDerivAt.sub_const (x 0)
        have heq := hd_lhs.unique (hd_rhs.congr_of_eventuallyEq hfact')
        exact absurd heq hx'_ne
    refine ⟨hm1, ⟨u, hu_an, hu0, ?_⟩, fun h2 ↦ by omega⟩
    exact hfact'.mono fun z hz ↦ by simpa [hm_eq1, hn1] using hz
  · have hm2 : 2 ≤ m := by omega
    obtain ⟨q₀, hq₀_eq, hq₀_ne⟩ := poly_factor_rootMultiplicity hfx₀_ne (y 0)
    change fx₀ = (Polynomial.X - Polynomial.C (y 0)) ^ m * q₀ at hq₀_eq
    have hfd0 : fx₀.derivative.eval (y 0) = 0 := by
      have hd := congrArg Polynomial.derivative hq₀_eq
      rw [Polynomial.derivative_mul, Polynomial.derivative_pow] at hd
      have hev := congrArg (Polynomial.eval (y 0)) hd
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self,
        zero_pow (by omega : m ≠ 0), zero_pow (by omega : m - 1 ≠ 0),
        mul_zero, zero_mul, add_zero] at hev
      exact hev
    have hp1 : eval ![x 0, y 0, 1] (pderiv 1 P.F₁C) = 0 := by
      rw [hfx₀_deriv_eq] at hfd0
      exact (mul_eq_zero.mp hfd0).resolve_left (inv_ne_zero P.eval_010_ne_zero)
    have hp0 : eval ![x 0, y 0, 1] (pderiv 0 P.F₁C) ≠ 0 :=
      pderiv0_ne_zero_of_smooth_vertical P hF₁_0 hsmooth hp1
    have hx'0 : deriv x 0 = 0 := by
      rw [hp1, zero_mul, add_zero] at hchain0
      exact (mul_eq_zero.mp hchain0).resolve_left hp0
    have hy'_ne : deriv y 0 ≠ 0 := hxy'_ne.resolve_left (not_not.mpr hx'0)
    obtain ⟨φ, hφ_an, hφ0, hφ_left, hφ_right, _⟩ := analytic_localInverse hy_anal hy'_ne
    let ψ : ℂ → ℂ := fun t ↦ x (φ t)
    have hψ_an : AnalyticAt ℂ ψ (y 0) := by
      have hx_at : AnalyticAt ℂ x (φ (y 0)) := by rwa [hφ0]
      exact hx_at.comp hφ_an
    have hψ0 : ψ (y 0) = x 0 := by simp [ψ, hφ0]
    have hψ_F₁ : ∀ᶠ t in 𝓝 (y 0), eval ![ψ t, t, 1] P.F₁C = 0 := by
      have h1 : ∀ᶠ t in 𝓝 (y 0), eval ![x (φ t), y (φ t), 1] P.F₁C = 0 := by
        have hF_at : ∀ᶠ z in 𝓝 (φ (y 0)), eval ![x z, y z, 1] P.F₁C = 0 := by rwa [hφ0]
        exact hφ_an.continuousAt.eventually hF_at
      filter_upwards [h1, hφ_right] with t ht hyt
      simpa [ψ, hyt] using ht
    let G : ℂ → ℂ := fun t ↦ diffQuot0 P.F₁C (x 0) (ψ t) t
    have hG_an : AnalyticAt ℂ G (y 0) := analyticAt_diffQuot0 hψ_an
    have hG0 : G (y 0) ≠ 0 := by
      change diffQuot0 P.F₁C (x 0) (ψ (y 0)) (y 0) ≠ 0
      rw [hψ0, diffQuot0_self]
      exact hp0
    let h : ℂ → ℂ := fun t ↦ -(eval ![0, 1, 0] P.F₁C * q₀.eval t) / G t
    have hh_an : AnalyticAt ℂ h (y 0) :=
      ((analyticAt_const.mul (polynomial_analyticAt q₀ (y 0))).neg).div hG_an hG0
    have hh0 : h (y 0) ≠ 0 :=
      div_ne_zero (neg_ne_zero.mpr (mul_ne_zero P.eval_010_ne_zero hq₀_ne)) hG0
    have hψ_fact : ∀ᶠ t in 𝓝 (y 0), ψ t - x 0 = (t - y 0) ^ m * h t := by
      have hG_ne_ev : ∀ᶠ t in 𝓝 (y 0), G t ≠ 0 := hG_an.continuousAt.eventually_ne hG0
      filter_upwards [hψ_F₁, hG_ne_ev] with t ht hGt
      have hdiff := mul_diffQuot0_eq P.F₁C (x 0) (ψ t) t
      rw [ht, zero_sub] at hdiff
      have hfx : eval ![x 0, t, 1] P.F₁C = eval ![0, 1, 0] P.F₁C * fx₀.eval t := by
        rw [eval_map_monicBivar, mul_inv_cancel_left₀ P.eval_010_ne_zero]
      have hqev : fx₀.eval t = (t - y 0) ^ m * q₀.eval t := by
        have := congrArg (Polynomial.eval t) hq₀_eq
        simpa using this
      change (ψ t - x 0) * G t = -eval ![x 0, t, 1] P.F₁C at hdiff
      rw [hfx, hqev] at hdiff
      have : ψ t - x 0 = -(eval ![0, 1, 0] P.F₁C * ((t - y 0) ^ m * q₀.eval t)) / G t := by
        rw [eq_div_iff hGt]; exact hdiff
      rw [this]; simp only [h]; ring
    -- Pull back `ψ t - x 0 = (t - y 0) ^ m * h t` along `t = y z`.
    have hy_sub_an : AnalyticAt ℂ (fun z ↦ y z - y 0) 0 := hy_anal.sub analyticAt_const
    have hy_not_ev0 : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), y z - y 0 = 0 := fun hev0 ↦ by
      have hd0 : deriv (fun z ↦ y z - y 0) 0 = 0 := by
        rw [Filter.EventuallyEq.deriv_eq hev0, deriv_const]
      rw [deriv_sub_const] at hd0
      exact hy'_ne hd0
    obtain ⟨n, v, hv_an, hv0, hv_fact⟩ :=
      hy_sub_an.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hy_not_ev0
    have hv_fact' : (fun z ↦ y z - y 0) =ᶠ[𝓝 (0 : ℂ)] (fun z ↦ z ^ n * v z) := by
      filter_upwards [hv_fact] with z hz
      simpa [smul_eq_mul] using hz
    have hn1 : n = 1 := by
      have h0 : (0 : ℂ) ^ n * v 0 = 0 := by
        have := hv_fact'.self_of_nhds; simpa using this.symm
      have hn_pos : 0 < n := by
        by_contra h0'; push Not at h0'
        have hn0 : n = 0 := Nat.eq_zero_of_le_zero h0'
        rw [hn0, pow_zero, one_mul] at h0
        exact hv0 h0
      by_cases h1 : n = 1
      · exact h1
      · have hn2 : 2 ≤ n := by omega
        have hd_rhs : HasDerivAt (fun z ↦ z ^ n * v z) 0 0 := by
          have h1 := (hasDerivAt_pow n (0 : ℂ)).fun_mul hv_an.differentiableAt.hasDerivAt
          have hzero1 : (0 : ℂ) ^ (n - 1) = 0 := zero_pow (by omega)
          have hzero2 : (0 : ℂ) ^ n = 0 := zero_pow (by omega)
          simpa [hzero1, hzero2] using h1
        have hd_lhs : HasDerivAt (fun z ↦ y z - y 0) (deriv y 0) 0 :=
          hy_anal.differentiableAt.hasDerivAt.sub_const (y 0)
        have heq := hd_lhs.unique (hd_rhs.congr_of_eventuallyEq hv_fact')
        exact absurd heq hy'_ne
    let u : ℂ → ℂ := fun z ↦ (v z) ^ m * h (y z)
    have hu_an : AnalyticAt ℂ u 0 := (hv_an.pow m).mul (hh_an.comp hy_anal)
    have hu0 : u 0 ≠ 0 := mul_ne_zero (pow_ne_zero m hv0) hh0
    have hu_fact : ∀ᶠ z in 𝓝 (0 : ℂ), x z - x 0 = z ^ m * u z := by
      have hpull : ∀ᶠ z in 𝓝 (0 : ℂ), ψ (y z) - x 0 = (y z - y 0) ^ m * h (y z) :=
        hy_anal.continuousAt.eventually hψ_fact
      filter_upwards [hpull, hφ_left, hv_fact'] with z hz hφz hvz
      have hψy : ψ (y z) = x z := by simp [ψ, hφz]
      rw [← hψy, hz]
      have hyz : y z - y 0 = z * v z := by simpa [hn1] using hvz
      rw [hyz, mul_pow]
      simp only [u]; ring
    exact ⟨hm1, ⟨u, hu_an, hu0, hu_fact⟩,
      fun _ ↦ ⟨ψ, h, hψ_an, hh_an, hψ0, hh0, hψ_F₁, hψ_fact⟩⟩

end PaperLib.AlgebraicGeometry.Real.KleinSchuh
