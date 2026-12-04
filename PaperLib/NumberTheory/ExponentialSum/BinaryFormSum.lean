module

public import PaperLib.NumberTheory.ExponentialSum.PlanarWeyl
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import PaperLib.NumberTheory.ExponentialSum.PlanarNonstationary
import PaperLib.NumberTheory.ExponentialSum.PlanarSecondDeriv

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Binary Quadratic Form Exponential Sums via the 2D Second-Derivative Test

This module proves finiteness of integer lattice level sets for positive-definite binary
quadratic forms $\lVert m \omega_1 + n \omega_2 + z_0 \rVert^2$ and applies the smoothed
two-dimensional van der Corput second-derivative test (`norm_sum_exp_le_twoDim_secondDeriv`)
to bound dyadically smoothed logarithmic-phase exponential sums over such forms.

## Main results

* `PaperLib.ExponentialSum.finite_binaryQuadForm_le`: finiteness of the lattice level set
  $\{(m, n) \in \mathbb{Z}^2 : \lVert m \omega_1 + n \omega_2 + z_0 \rVert^2 \le X\}$.
* `PaperLib.ExponentialSum.norm_binaryQuadForm_dyadic_log_expSum_le`: quantitative bound
  $C (\lvert t \rvert + R^{1/2} + R / \lvert t \rvert)$ on the dyadically smoothed
  logarithmic-phase exponential sum over $\lVert m \omega_1 + n \omega_2 + z_0 \rVert^2 \asymp R$.

## References

* E. C. Titchmarsh, *On Epstein's Zeta-Function (I)*, Proc. London Math. Soc. (2) **36** (1934),
  485–500.
* S.-H. Min, *On the order of $\zeta(1/2 + it)$*, Trans. Amer. Math. Soc. **65** (1949), 448–472.
* S. W. Graham and G. Kolesnik, *Van der Corput's Method of Exponential Sums*, LMS Lecture Note
  Series **126**, Cambridge Univ. Press (1991), Ch. 6.
-/

public section
noncomputable section

open scoped BigOperators Real Topology
open Complex MeasureTheory Set

namespace PaperLib.ExponentialSum

private lemma det_ne_zero_of_linearIndependent {ω₁ ω₂ : ℂ}
    (hlin : LinearIndependent ℝ ![ω₁, ω₂]) :
    ω₁.re * ω₂.im - ω₁.im * ω₂.re ≠ 0 := by
  intro hdet
  have h01 : ω₁ ≠ 0 := hlin.ne_zero 0
  have hdep := Fintype.linearIndependent_iff.mp hlin
  by_cases him : ω₁.im = 0 ∧ ω₂.im = 0
  · have hre : ω₁.re ≠ 0 ∨ ω₂.re ≠ 0 := by
      by_contra h
      push Not at h
      exact h01 (Complex.ext h.1 him.1)
    let c : Fin 2 → ℝ := ![ω₂.re, -ω₁.re]
    have hsum : ∑ i : Fin 2, c i • ![ω₁, ω₂] i = 0 := by
      rw [Fin.sum_univ_two]
      apply Complex.ext
      · simp [c, Complex.add_re]; ring
      · simp [c, Complex.add_im, him.1, him.2]
    have hcz := hdep c hsum
    rcases hre with h1 | h2
    · exact h1 (neg_eq_zero.mp (hcz 1))
    · exact h2 (hcz 0)
  · have him' : ω₁.im ≠ 0 ∨ ω₂.im ≠ 0 := not_and_or.mp him
    let c : Fin 2 → ℝ := ![ω₂.im, -ω₁.im]
    have hsum : ∑ i : Fin 2, c i • ![ω₁, ω₂] i = 0 := by
      rw [Fin.sum_univ_two]
      apply Complex.ext
      · simp [c, Complex.add_re]; linarith
      · simp [c, Complex.add_im]; ring
    have hcz := hdep c hsum
    rcases him' with h1 | h2
    · exact h1 (neg_eq_zero.mp (hcz 1))
    · exact h2 (hcz 0)

private lemma exists_lower_bound_binaryQuadForm_linear {ω₁ ω₂ : ℂ}
    (hlin : LinearIndependent ℝ ![ω₁, ω₂]) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ x y : ℝ, κ * (x ^ 2 + y ^ 2) ≤ ‖x • ω₁ + y • ω₂‖ ^ 2 := by
  let Δ : ℝ := ω₁.re * ω₂.im - ω₁.im * ω₂.re
  have hΔ : Δ ≠ 0 := det_ne_zero_of_linearIndependent hlin
  let M : ℝ := ‖ω₁‖ ^ 2 + ‖ω₂‖ ^ 2 + 1
  have hM : 0 < M := by positivity
  refine ⟨Δ ^ 2 / M, by positivity, fun x y ↦ ?_⟩
  let u₁ : ℝ := x * ω₁.re + y * ω₂.re
  let u₂ : ℝ := x * ω₁.im + y * ω₂.im
  have hnorm : ‖x • ω₁ + y • ω₂‖ ^ 2 = u₁ ^ 2 + u₂ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [u₁, u₂, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    ring
  have hn1 : ‖ω₁‖ ^ 2 = ω₁.re ^ 2 + ω₁.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hn2 : ‖ω₂‖ ^ 2 = ω₂.re ^ 2 + ω₂.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have h1 : Δ * x = ω₂.im * u₁ - ω₂.re * u₂ := by simp only [Δ, u₁, u₂]; ring
  have h2 : Δ * y = -ω₁.im * u₁ + ω₁.re * u₂ := by simp only [Δ, u₁, u₂]; ring
  have hcs1 : (Δ * x) ^ 2 ≤ ‖ω₂‖ ^ 2 * (u₁ ^ 2 + u₂ ^ 2) := by
    rw [h1, hn2]
    nlinarith [sq_nonneg (ω₂.im * u₂ + ω₂.re * u₁)]
  have hcs2 : (Δ * y) ^ 2 ≤ ‖ω₁‖ ^ 2 * (u₁ ^ 2 + u₂ ^ 2) := by
    rw [h2, hn1]
    nlinarith [sq_nonneg (ω₁.im * u₂ + ω₁.re * u₁)]
  have hsum : Δ ^ 2 * (x ^ 2 + y ^ 2) ≤ M * ‖x • ω₁ + y • ω₂‖ ^ 2 := by
    rw [hnorm]
    calc Δ ^ 2 * (x ^ 2 + y ^ 2) = (Δ * x) ^ 2 + (Δ * y) ^ 2 := by ring
      _ ≤ ‖ω₂‖ ^ 2 * (u₁ ^ 2 + u₂ ^ 2) + ‖ω₁‖ ^ 2 * (u₁ ^ 2 + u₂ ^ 2) := add_le_add hcs1 hcs2
      _ = (‖ω₁‖ ^ 2 + ‖ω₂‖ ^ 2) * (u₁ ^ 2 + u₂ ^ 2) := by ring
      _ ≤ M * (u₁ ^ 2 + u₂ ^ 2) := by
          gcongr; simp only [M]; linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hM]
  linarith

/-- Finiteness of the integer lattice level set
`{(m, n) : ℤ × ℤ | ‖(m : ℝ) • ω₁ + (n : ℝ) • ω₂ + z₀‖ ^ 2 ≤ X}` when `ω₁, ω₂` are
`ℝ`-linearly independent in `ℂ`. -/
theorem finite_binaryQuadForm_le {ω₁ ω₂ z₀ : ℂ}
    (hlin : LinearIndependent ℝ ![ω₁, ω₂]) (X : ℝ) :
    {p : ℤ × ℤ | ‖(p.1 : ℝ) • ω₁ + (p.2 : ℝ) • ω₂ + z₀‖ ^ 2 ≤ X}.Finite := by
  obtain ⟨κ, hκ, hlb⟩ := exists_lower_bound_binaryQuadForm_linear hlin
  let B : ℝ := Real.sqrt (max 0 X) + ‖z₀‖
  let N : ℤ := Int.ceil (B / Real.sqrt κ)
  refine ((Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N : Finset (ℤ × ℤ)).finite_toSet).subset ?_
  intro p hp
  simp only [Set.mem_ofPred_eq] at hp
  have hnorm_add : ‖(p.1 : ℝ) • ω₁ + (p.2 : ℝ) • ω₂ + z₀‖ ≤ Real.sqrt (max 0 X) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (hp.trans (le_max_right 0 X))
  have hnorm_lin : ‖(p.1 : ℝ) • ω₁ + (p.2 : ℝ) • ω₂‖ ≤ B := by
    have htri := norm_sub_le ((p.1 : ℝ) • ω₁ + (p.2 : ℝ) • ω₂ + z₀) z₀
    rw [add_sub_cancel_right] at htri
    exact htri.trans (add_le_add hnorm_add le_rfl)
  have hsq : κ * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ≤ B ^ 2 :=
    (hlb p.1 p.2).trans (pow_le_pow_left₀ (norm_nonneg _) hnorm_lin 2)
  have hN_nonneg : 0 ≤ B / Real.sqrt κ := by positivity
  have h1 : |(p.1 : ℝ)| ≤ (N : ℝ) := by
    have hp1_sq : (p.1 : ℝ) ^ 2 ≤ (B / Real.sqrt κ) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hκ.le, le_div_iff₀ hκ]
      nlinarith [sq_nonneg (p.2 : ℝ)]
    have hp1 : |(p.1 : ℝ)| ≤ B / Real.sqrt κ := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hN_nonneg]
      exact Real.sqrt_le_sqrt hp1_sq
    exact hp1.trans (Int.le_ceil _)
  have h2 : |(p.2 : ℝ)| ≤ (N : ℝ) := by
    have hp2_sq : (p.2 : ℝ) ^ 2 ≤ (B / Real.sqrt κ) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hκ.le, le_div_iff₀ hκ]
      nlinarith [sq_nonneg (p.1 : ℝ)]
    have hp2 : |(p.2 : ℝ)| ≤ B / Real.sqrt κ := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hN_nonneg]
      exact Real.sqrt_le_sqrt hp2_sq
    exact hp2.trans (Int.le_ceil _)
  rcases abs_le.mp h1 with ⟨h1a, h1b⟩
  rcases abs_le.mp h2 with ⟨h2a, h2b⟩
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc]
  exact ⟨⟨Int.cast_le.mp (by exact_mod_cast h1a), Int.cast_le.mp h1b⟩,
    ⟨Int.cast_le.mp (by exact_mod_cast h2a), Int.cast_le.mp h2b⟩⟩

private lemma iteratedFDeriv_comp_const_smul_of_contDiffAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {a : ℝ} :
    ∀ (j : ℕ) (x : E), ContDiffAt ℝ j f (a • x) →
      iteratedFDeriv ℝ j (fun z ↦ f (a • z)) x = a ^ j • iteratedFDeriv ℝ j f (a • x) := by
  intro j
  induction j with
  | zero =>
    intro x _
    ext m
    simp [iteratedFDeriv_zero_apply]
  | succ k ih =>
    intro x hf
    have hcont : ContinuousAt (fun z : E ↦ a • z) x := continuous_const_smul a |>.continuousAt
    have hev : (fun z ↦ iteratedFDeriv ℝ k (fun w ↦ f (a • w)) z) =ᶠ[𝓝 x]
        fun z ↦ a ^ k • iteratedFDeriv ℝ k f (a • z) := by
      have hmem : ∀ᶠ y in 𝓝 (a • x), ContDiffAt ℝ k f y :=
        (hf.of_le (by exact_mod_cast Nat.le_succ k)).eventually (by norm_num)
      exact (hcont.eventually hmem).mono fun z hz ↦ ih z hz
    have hfd : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) (a • x) :=
      hf.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k)
    have hlin : HasFDerivAt (fun z : E ↦ a • z) (a • ContinuousLinearMap.id ℝ E) x :=
      (ContinuousLinearMap.id ℝ E).hasFDerivAt.const_smul a
    have hcomp : HasFDerivAt (fun z ↦ a ^ k • iteratedFDeriv ℝ k f (a • z))
        ((a ^ k • ContinuousLinearMap.id ℝ _) ∘L (fderiv ℝ (iteratedFDeriv ℝ k f) (a • x)) ∘L
          (a • ContinuousLinearMap.id ℝ E)) x := by
      have h1 : HasFDerivAt (fun z ↦ iteratedFDeriv ℝ k f (a • z))
          ((fderiv ℝ (iteratedFDeriv ℝ k f) (a • x)) ∘L (a • ContinuousLinearMap.id ℝ E)) x :=
        hfd.hasFDerivAt.comp x hlin
      exact h1.const_smul (a ^ k)
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left]
    simp only [Function.comp_apply, hev.fderiv_eq, hcomp.fderiv]
    ext m
    simp [pow_succ', mul_smul, ContinuousLinearMap.smul_comp]

private lemma unitQuadForm_hessian_det {A B C Δ : ℝ} (hΔ : A * C - B ^ 2 = Δ ^ 2)
    {x y : ℝ} (hQ : 0 < A * x ^ 2 + 2 * B * x * y + C * y ^ 2) :
    let h : ℝ × ℝ → ℝ := fun p ↦ Real.log (A * p.1 ^ 2 + 2 * B * p.1 * p.2 + C * p.2 ^ 2)
    |iteratedDeriv 2 (fun t ↦ h (t, y)) x * iteratedDeriv 2 (fun s ↦ h (x, s)) y -
      (deriv (fun s ↦ deriv (fun t ↦ h (t, s)) x) y) ^ 2| =
      4 * Δ ^ 2 / (A * x ^ 2 + 2 * B * x * y + C * y ^ 2) ^ 2 := by
  intro h
  let Q₀ : ℝ × ℝ → ℝ := fun p ↦ A * p.1 ^ 2 + 2 * B * p.1 * p.2 + C * p.2 ^ 2
  have hQ_pos : ∀ p : ℝ × ℝ, 0 < Q₀ p →
      HasDerivAt (fun t ↦ h (t, p.2)) (2 * (A * p.1 + B * p.2) / Q₀ p) p.1 ∧
      HasDerivAt (fun s ↦ h (p.1, s)) (2 * (B * p.1 + C * p.2) / Q₀ p) p.2 := by
    intro p hp
    have hd1 : HasDerivAt (fun t ↦ Q₀ (t, p.2)) (2 * (A * p.1 + B * p.2)) p.1 := by
      have h1 := (((hasDerivAt_pow 2 p.1).const_mul A).add
        (((hasDerivAt_id p.1).const_mul (2 * B)).mul_const p.2)).add
        (hasDerivAt_const p.1 (C * p.2 ^ 2))
      convert h1 using 1
      · ext t; dsimp [Q₀]
      · norm_num; ring
    have hd2 : HasDerivAt (fun s ↦ Q₀ (p.1, s)) (2 * (B * p.1 + C * p.2)) p.2 := by
      have h1 := ((hasDerivAt_const p.2 (A * p.1 ^ 2)).add
        ((hasDerivAt_id p.2).const_mul (2 * B * p.1))).add ((hasDerivAt_pow 2 p.2).const_mul C)
      convert h1 using 1
      · ext s; dsimp [Q₀]
      · norm_num; ring
    have hc1 : HasDerivAt (fun t ↦ h (t, p.2)) (2 * (A * p.1 + B * p.2) / Q₀ p) p.1 := by
      change HasDerivAt (Real.log ∘ fun t ↦ Q₀ (t, p.2)) _ p.1
      convert (Real.hasDerivAt_log hp.ne').comp p.1 hd1 using 1; ring
    have hc2 : HasDerivAt (fun s ↦ h (p.1, s)) (2 * (B * p.1 + C * p.2) / Q₀ p) p.2 := by
      change HasDerivAt (Real.log ∘ fun s ↦ Q₀ (p.1, s)) _ p.2
      convert (Real.hasDerivAt_log hp.ne').comp p.2 hd2 using 1; ring
    exact ⟨hc1, hc2⟩
  have hQ_cont : Continuous Q₀ := by unfold Q₀; fun_prop
  have hopen : IsOpen {p : ℝ × ℝ | 0 < Q₀ p} := isOpen_lt continuous_const hQ_cont
  have hnhds1 : ∀ᶠ t in 𝓝 x, 0 < Q₀ (t, y) :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually (hopen.mem_nhds hQ)
  have hnhds2 : ∀ᶠ s in 𝓝 y, 0 < Q₀ (x, s) :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually (hopen.mem_nhds hQ)
  have hd_xx :
      iteratedDeriv 2 (fun t ↦ h (t, y)) x =
        (2 * A * Q₀ (x, y) - 4 * (A * x + B * y) ^ 2) / Q₀ (x, y) ^ 2 := by
    have hev : deriv (fun t ↦ h (t, y)) =ᶠ[𝓝 x]
        fun t ↦ 2 * (A * t + B * y) / Q₀ (t, y) :=
      hnhds1.mono fun t ht ↦ (hQ_pos (t, y) ht).1.deriv
    have hnum : HasDerivAt (fun t ↦ 2 * (A * t + B * y)) (2 * A) x := by
      convert (((hasDerivAt_id x).const_mul A).add_const (B * y)).const_mul 2 using 1
      · ext t; simp
      · ring
    have hden : HasDerivAt (fun t ↦ Q₀ (t, y)) (2 * (A * x + B * y)) x := by
      have h1 := (((hasDerivAt_pow 2 x).const_mul A).add
        (((hasDerivAt_id x).const_mul (2 * B)).mul_const y)).add (hasDerivAt_const x (C * y ^ 2))
      convert h1 using 1
      · ext t; dsimp [Q₀]
      · norm_num; ring
    have hdiv := (hnum.div hden hQ.ne').deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
    change deriv ((fun t ↦ 2 * (A * t + B * y)) / (fun t ↦ Q₀ (t, y))) x = _
    rw [hdiv]; ring
  have hd_yy :
      iteratedDeriv 2 (fun s ↦ h (x, s)) y =
        (2 * C * Q₀ (x, y) - 4 * (B * x + C * y) ^ 2) / Q₀ (x, y) ^ 2 := by
    have hev : deriv (fun s ↦ h (x, s)) =ᶠ[𝓝 y]
        fun s ↦ 2 * (B * x + C * s) / Q₀ (x, s) :=
      hnhds2.mono fun s hs ↦ (hQ_pos (x, s) hs).2.deriv
    have hnum : HasDerivAt (fun s ↦ 2 * (B * x + C * s)) (2 * C) y := by
      convert (((hasDerivAt_id y).const_mul C).const_add (B * x)).const_mul 2 using 1
      · ext s; simp
      · ring
    have hden : HasDerivAt (fun s ↦ Q₀ (x, s)) (2 * (B * x + C * y)) y := by
      have h1 := ((hasDerivAt_const y (A * x ^ 2)).add
        ((hasDerivAt_id y).const_mul (2 * B * x))).add ((hasDerivAt_pow 2 y).const_mul C)
      convert h1 using 1
      · ext s; dsimp [Q₀]
      · norm_num; ring
    have hdiv := (hnum.div hden hQ.ne').deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
    change deriv ((fun s ↦ 2 * (B * x + C * s)) / (fun s ↦ Q₀ (x, s))) y = _
    rw [hdiv]; ring
  have hd_xy :
      deriv (fun s ↦ deriv (fun t ↦ h (t, s)) x) y =
        (2 * B * Q₀ (x, y) - 4 * (A * x + B * y) * (B * x + C * y)) / Q₀ (x, y) ^ 2 := by
    have hev : (fun s ↦ deriv (fun t ↦ h (t, s)) x) =ᶠ[𝓝 y]
        fun s ↦ 2 * (A * x + B * s) / Q₀ (x, s) :=
      hnhds2.mono fun s hs ↦ (hQ_pos (x, s) hs).1.deriv
    have hnum : HasDerivAt (fun s ↦ 2 * (A * x + B * s)) (2 * B) y := by
      convert (((hasDerivAt_id y).const_mul B).const_add (A * x)).const_mul 2 using 1
      · ext s; simp
      · ring
    have hden : HasDerivAt (fun s ↦ Q₀ (x, s)) (2 * (B * x + C * y)) y := by
      have h1 := ((hasDerivAt_const y (A * x ^ 2)).add
        ((hasDerivAt_id y).const_mul (2 * B * x))).add ((hasDerivAt_pow 2 y).const_mul C)
      convert h1 using 1
      · ext s; dsimp [Q₀]
      · norm_num; ring
    have hdiv := (hnum.div hden hQ.ne').deriv
    rw [hev.deriv_eq]
    change deriv ((fun s ↦ 2 * (A * x + B * s)) / (fun s ↦ Q₀ (x, s))) y = _
    rw [hdiv]; ring
  rw [hd_xx, hd_yy, hd_xy]
  let q : ℝ := Q₀ (x, y)
  let u : ℝ := A * x + B * y
  let v : ℝ := B * x + C * y
  change |(2 * A * q - 4 * u ^ 2) / q ^ 2 * ((2 * C * q - 4 * v ^ 2) / q ^ 2) -
      ((2 * B * q - 4 * u * v) / q ^ 2) ^ 2| = 4 * Δ ^ 2 / q ^ 2
  have hpol :
      (2 * A * q - 4 * u ^ 2) * (2 * C * q - 4 * v ^ 2) - (2 * B * q - 4 * u * v) ^ 2 =
        -(4 * (A * C - B ^ 2)) * q ^ 2 := by
    dsimp [q, u, v, Q₀]; ring
  have hid :
      (2 * A * q - 4 * u ^ 2) / q ^ 2 * ((2 * C * q - 4 * v ^ 2) / q ^ 2) -
        ((2 * B * q - 4 * u * v) / q ^ 2) ^ 2 = -(4 * (A * C - B ^ 2) / q ^ 2) := by
    have hq_ne : q ≠ 0 := hQ.ne'
    field_simp [hq_ne]; linear_combination hpol
  rw [hid, hΔ, abs_neg, abs_of_nonneg (by positivity)]

private lemma norm_iteratedFDeriv_dyadicShell_quad_le {A B C κ : ℝ} (hκ : 0 < κ)
    (hQ_lb : ∀ u : ℝ × ℝ, κ * (u.1 ^ 2 + u.2 ^ 2) ≤ A * u.1 ^ 2 + 2 * B * u.1 * u.2 + C * u.2 ^ 2) :
    ∃ M_sh : ℝ, 0 < M_sh ∧ ∀ j ≤ 3, ∀ u : ℝ × ℝ,
      ‖iteratedFDeriv ℝ j (fun v ↦ dyadicShell (A * v.1 ^ 2 + 2 * B * v.1 * v.2 + C * v.2 ^ 2))
        u‖ ≤ M_sh := by
  let Q₀ : ℝ × ℝ → ℝ := fun v ↦ A * v.1 ^ 2 + 2 * B * v.1 * v.2 + C * v.2 ^ 2
  let f : ℝ × ℝ → ℝ := fun v ↦ dyadicShell (Q₀ v)
  have hQ₀_cd : ContDiff ℝ 4 Q₀ := by unfold Q₀; fun_prop
  have hf_cd : ContDiff ℝ 4 f := contDiff_dyadicShell.comp hQ₀_cd
  let B_sh : Set (ℝ × ℝ) := Metric.closedBall 0 (Real.sqrt (3 / κ))
  have hB_comp : IsCompact B_sh := isCompact_closedBall 0 _
  have hbd : ∀ j ≤ 3, ∃ Mj : ℝ, ∀ u : ℝ × ℝ, ‖iteratedFDeriv ℝ j f u‖ ≤ Mj := fun j hj ↦ by
    have hcont : Continuous (iteratedFDeriv ℝ j f) :=
      hf_cd.continuous_iteratedFDeriv (by exact_mod_cast (by omega : j ≤ 4))
    obtain ⟨Mj, hMj⟩ := hB_comp.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max Mj 0, fun u ↦ ?_⟩
    by_cases hu : u ∈ B_sh
    · exact (hMj u hu).trans (le_max_left _ _)
    · have hu_gt : Real.sqrt (3 / κ) < ‖u‖ := by
        simpa [B_sh, Metric.mem_closedBall, dist_zero_right] using hu
      have hsq : 3 / κ < u.1 ^ 2 + u.2 ^ 2 := by
        have h1 : 3 / κ < ‖u‖ ^ 2 := by
          rw [← Real.sq_sqrt (by positivity : 0 ≤ 3 / κ)]
          exact sq_lt_sq' (by linarith [Real.sqrt_nonneg (3 / κ)]) hu_gt
        have h2 : ‖u‖ ^ 2 ≤ u.1 ^ 2 + u.2 ^ 2 := by
          rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
          rcases max_cases |u.1| |u.2| with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm, sq_abs]
          · linarith [sq_nonneg u.2]
          · linarith [sq_nonneg u.1]
        linarith
      have hQ_gt : 2 < Q₀ u := by
        have : 3 < κ * (u.1 ^ 2 + u.2 ^ 2) := by rwa [div_lt_iff₀ hκ, mul_comm] at hsq
        linarith [hQ_lb u]
      have hopen : IsOpen {v : ℝ × ℝ | 2 < Q₀ v} := isOpen_lt continuous_const hQ₀_cd.continuous
      have hev : f =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (hopen.mem_nhds hQ_gt) fun v hv ↦ by
          simp [f, dyadicShell_eq_zero_of_two_le (le_of_lt hv)]
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev j).eq_of_nhds]
      by_cases hj0 : j = 0
      · subst hj0
        have h0 : iteratedFDeriv ℝ 0 (fun _ : ℝ × ℝ ↦ (0 : ℝ)) u = 0 := by ext m; simp
        rw [h0, norm_zero]; exact le_max_right _ _
      · rw [iteratedFDeriv_const_of_ne hj0]; simp
  obtain ⟨M0, hM0⟩ := hbd 0 (by omega)
  obtain ⟨M1, hM1⟩ := hbd 1 (by omega)
  obtain ⟨M2, hM2⟩ := hbd 2 (by omega)
  obtain ⟨M3, hM3⟩ := hbd 3 (by omega)
  refine ⟨max 1 (max M0 (max M1 (max M2 M3))), by positivity, fun j hj u ↦ ?_⟩
  rcases Nat.le_iff_lt_or_eq.mp hj with hj3 | rfl
  · rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hj3) with hj2 | rfl
    · rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hj2) with hj1 | rfl
      · obtain rfl : j = 0 := Nat.lt_one_iff.mp hj1
        exact (hM0 u).trans ((le_max_left _ _).trans (le_max_right _ _))
      · exact (hM1 u).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    · exact (hM2 u).trans ((le_max_left _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  · exact (hM3 u).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))

private lemma norm_iteratedFDeriv_log_quad_le {A B C κ : ℝ} (hκ : 0 < κ)
    (hQ_lb : ∀ u : ℝ × ℝ, κ * (u.1 ^ 2 + u.2 ^ 2) ≤ A * u.1 ^ 2 + 2 * B * u.1 * u.2 + C * u.2 ^ 2) :
    ∃ M_log : ℝ, 0 < M_log ∧ ∀ j, 2 ≤ j → j ≤ 5 → ∀ u : ℝ × ℝ,
      1 / 8 ≤ A * u.1 ^ 2 + 2 * B * u.1 * u.2 + C * u.2 ^ 2 →
      A * u.1 ^ 2 + 2 * B * u.1 * u.2 + C * u.2 ^ 2 ≤ 8 →
      ‖iteratedFDeriv ℝ j (fun v ↦ Real.log (A * v.1 ^ 2 + 2 * B * v.1 * v.2 + C * v.2 ^ 2))
        u‖ ≤ M_log := by
  let Q₀ : ℝ × ℝ → ℝ := fun v ↦ A * v.1 ^ 2 + 2 * B * v.1 * v.2 + C * v.2 ^ 2
  let h : ℝ × ℝ → ℝ := fun v ↦ Real.log (Q₀ v)
  have hQ₀_cd : ContDiff ℝ 5 Q₀ := by unfold Q₀; fun_prop
  have hQ₀_cont : Continuous Q₀ := hQ₀_cd.continuous
  let K_ann : Set (ℝ × ℝ) := {u : ℝ × ℝ | 1 / 8 ≤ Q₀ u ∧ Q₀ u ≤ 8}
  have hK_closed : IsClosed K_ann := (isClosed_le continuous_const hQ₀_cont).inter
    (isClosed_le hQ₀_cont continuous_const)
  have hK_sub : K_ann ⊆ Metric.closedBall 0 (Real.sqrt (8 / κ)) := fun u hu ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : κ * ‖u‖ ^ 2 ≤ 8 := by
      have hnorm : ‖u‖ ^ 2 ≤ u.1 ^ 2 + u.2 ^ 2 := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        rcases max_cases |u.1| |u.2| with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm, sq_abs]
        · linarith [sq_nonneg u.2]
        · linarith [sq_nonneg u.1]
      exact (mul_le_mul_of_nonneg_left hnorm hκ.le).trans ((hQ_lb u).trans hu.2)
    have h2 : ‖u‖ ^ 2 ≤ 8 / κ := (le_div_iff₀ hκ).mpr (by linarith)
    rw [← Real.sqrt_sq (norm_nonneg u)]
    exact Real.sqrt_le_sqrt h2
  have hK_comp : IsCompact K_ann :=
    (isCompact_closedBall 0 (Real.sqrt (8 / κ))).of_isClosed_subset hK_closed hK_sub
  have hU_open : IsOpen {u : ℝ × ℝ | 0 < Q₀ u} := isOpen_lt continuous_const hQ₀_cont
  have hcd : ContDiffOn ℝ 5 h {u : ℝ × ℝ | 0 < Q₀ u} := fun u hu ↦
    ((Real.contDiffOn_log.contDiffAt (isOpen_ne.mem_nhds hu.ne')).comp u
      hQ₀_cd.contDiffAt).contDiffWithinAt
  have hbd : ∀ j, 2 ≤ j → j ≤ 5 → ∃ Mj : ℝ, ∀ u ∈ K_ann, ‖iteratedFDeriv ℝ j h u‖ ≤ Mj := by
    intro j _ hj5
    have hcont : ContinuousOn (iteratedFDeriv ℝ j h) K_ann := fun u hu ↦ by
      have hu_pos : 0 < Q₀ u := by linarith [hu.1]
      exact ((hcd.contDiffAt (hU_open.mem_nhds hu_pos)).continuousAt_iteratedFDeriv
        (by exact_mod_cast hj5)).continuousWithinAt
    exact hK_comp.exists_bound_of_continuousOn hcont
  obtain ⟨M2, hM2⟩ := hbd 2 (by omega) (by omega)
  obtain ⟨M3, hM3⟩ := hbd 3 (by omega) (by omega)
  obtain ⟨M4, hM4⟩ := hbd 4 (by omega) (by omega)
  obtain ⟨M5, hM5⟩ := hbd 5 (by omega) (by omega)
  refine ⟨max 1 (max M2 (max M3 (max M4 M5))), by positivity, fun j hj2 hj5 u hu1 hu2 ↦ ?_⟩
  have hu : u ∈ K_ann := ⟨hu1, hu2⟩
  rcases Nat.le_iff_lt_or_eq.mp hj5 with hj5' | rfl
  · rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hj5') with hj4 | rfl
    · rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hj4) with hj3 | rfl
      · have : j = 2 := by omega
        subst this
        exact (hM2 u hu).trans ((le_max_left _ _).trans (le_max_right _ _))
      · exact (hM3 u hu).trans
          ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    · exact (hM4 u hu).trans ((le_max_left _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  · exact (hM5 u hu).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))

private lemma iteratedFDeriv_comp_sub_smul_of_contDiffAt {f : ℝ × ℝ → ℝ} {a : ℝ} {p₀ : ℝ × ℝ} :
    ∀ (j : ℕ) (p : ℝ × ℝ), ContDiffAt ℝ j f (a • (p - p₀)) →
      iteratedFDeriv ℝ j (fun q ↦ f (a • (q - p₀))) p =
        a ^ j • iteratedFDeriv ℝ j f (a • (p - p₀)) := by
  intro j p hf
  have heq : (fun q ↦ f (a • (q - p₀))) = fun q ↦ (fun z ↦ f (a • z)) (q + (-p₀)) := by
    ext q; simp [sub_eq_add_neg]
  rw [heq, iteratedFDeriv_comp_add_right (f := fun z ↦ f (a • z)) j (-p₀) p]
  simpa [sub_eq_add_neg] using iteratedFDeriv_comp_const_smul_of_contDiffAt j (p + -p₀)
    (by simpa [sub_eq_add_neg] using hf)

private lemma abs_iteratedDeriv_prod_smoothBump_le {f : ℝ × ℝ → ℝ} {M_sh r₀ : ℝ}
    (hf : ContDiff ℝ 3 f) (hM_sh : 0 < M_sh) (hr₀ : 0 < r₀)
    (h1 : ∀ j ≤ 3, ∀ x y, |iteratedDeriv j (fun t ↦ f (t, y)) x| ≤ M_sh / (2 * r₀) ^ j)
    (h2 : ∀ j ≤ 3, ∀ x y, |iteratedDeriv j (fun s ↦ f (x, s)) y| ≤ M_sh / (2 * r₀) ^ j)
    (a b : ℝ) :
    ∀ j ≤ 3, ∀ x y,
      |iteratedDeriv j (fun t ↦ f (t, y) * smoothBump (t / r₀ - a) * smoothBump (y / r₀ - b)) x| ≤
          8 * M_sh * 241920 / (2 * r₀) ^ j ∧
      |iteratedDeriv j (fun s ↦ f (x, s) * smoothBump (x / r₀ - a) * smoothBump (s / r₀ - b)) y| ≤
          8 * M_sh * 241920 / (2 * r₀) ^ j := by
  intro j hj x y
  have hr2 : 0 < 2 * r₀ := by positivity
  have hbump_bd : ∀ (u₀ : ℝ) (k : ℕ), k ≤ 3 → ∀ z : ℝ,
      |iteratedDeriv k (fun t ↦ smoothBump (t / r₀ - u₀)) z| ≤ 241920 / (2 * r₀) ^ k := by
    intro u₀ k hk z
    have hcomp : (fun t ↦ smoothBump (t / r₀ - u₀)) =
        fun t ↦ (fun w ↦ smoothBump (w + (-u₀))) (r₀⁻¹ * t) := by
      ext t; simp [div_eq_mul_inv, mul_comm, sub_eq_add_neg]
    have hg : ContDiff ℝ k (fun w : ℝ ↦ smoothBump (w + (-u₀))) :=
      (contDiff_smoothBump.of_le (by exact_mod_cast (by omega : k ≤ 4))).comp
        (contDiff_id.add contDiff_const)
    rw [hcomp, iteratedDeriv_comp_const_mul hg r₀⁻¹]
    dsimp only
    rw [congr_fun (iteratedDeriv_comp_add_const k smoothBump (-u₀)) (r₀⁻¹ * z),
      abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hr₀)]
    have hsb := abs_iteratedDeriv_smoothBump_le k (by omega) (r₀⁻¹ * z - u₀)
    have h2k : (2 : ℝ) ^ k ≤ 8 := (pow_le_pow_right₀ (by norm_num) hk).trans (by norm_num)
    calc (r₀⁻¹) ^ k * |iteratedDeriv k smoothBump (r₀⁻¹ * z - u₀)|
        ≤ (r₀⁻¹) ^ k * 30240 := by gcongr
      _ = 30240 * 2 ^ k / (2 * r₀) ^ k := by
          rw [mul_pow, inv_pow]; field_simp [hr₀.ne']
      _ ≤ 30240 * 8 / (2 * r₀) ^ k := by gcongr
      _ = 241920 / (2 * r₀) ^ k := by norm_num
  have hmul_bd : ∀ (φ₁ φ₂ : ℝ → ℝ), ContDiff ℝ j φ₁ → ContDiff ℝ j φ₂ →
      (∀ k ≤ j, ∀ z, |iteratedDeriv k φ₁ z| ≤ M_sh / (2 * r₀) ^ k) →
      (∀ k ≤ j, ∀ z, |iteratedDeriv k φ₂ z| ≤ 241920 / (2 * r₀) ^ k) →
      ∀ z, |iteratedDeriv j (fun t ↦ φ₁ t * φ₂ t) z| ≤ 8 * M_sh * 241920 / (2 * r₀) ^ j := by
    intro φ₁ φ₂ hφ₁ hφ₂ b1 b2 z
    rw [show (fun t ↦ φ₁ t * φ₂ t) = φ₁ * φ₂ from rfl,
      iteratedDeriv_mul hφ₁.contDiffAt hφ₂.contDiffAt]
    have h2j : (2 : ℝ) ^ j ≤ 8 := (pow_le_pow_right₀ (by norm_num) hj).trans (by norm_num)
    have hterm : ∀ i ∈ Finset.range (j + 1),
        |↑(j.choose i) * iteratedDeriv i φ₁ z * iteratedDeriv (j - i) φ₂ z| ≤
          ↑(j.choose i) * (M_sh * 241920 / (2 * r₀) ^ j) := fun i hi ↦ by
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have ha := b1 i hij z
      have hb := b2 (j - i) (by omega) z
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      calc ↑(j.choose i) * |iteratedDeriv i φ₁ z| * |iteratedDeriv (j - i) φ₂ z|
          ≤ ↑(j.choose i) * (M_sh / (2 * r₀) ^ i) * (241920 / (2 * r₀) ^ (j - i)) := by gcongr
        _ = ↑(j.choose i) * (M_sh * 241920 / (2 * r₀) ^ j) := by
            have hpow : (2 * r₀) ^ i * (2 * r₀) ^ (j - i) = (2 * r₀) ^ j := by
              rw [← pow_add, Nat.add_sub_of_le hij]
            field_simp [hr2.ne']; rw [← hpow]; ring
    calc |∑ i ∈ Finset.range (j + 1),
            ↑(j.choose i) * iteratedDeriv i φ₁ z * iteratedDeriv (j - i) φ₂ z|
        ≤ ∑ i ∈ Finset.range (j + 1),
            |↑(j.choose i) * iteratedDeriv i φ₁ z * iteratedDeriv (j - i) φ₂ z| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (j + 1), ↑(j.choose i) * (M_sh * 241920 / (2 * r₀) ^ j) :=
          Finset.sum_le_sum hterm
      _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) * (M_sh * 241920 / (2 * r₀) ^ j) := by
          rw [Finset.sum_mul]
      _ = (2 : ℝ) ^ j * (M_sh * 241920 / (2 * r₀) ^ j) := by
          have hsum : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = (2 : ℝ) ^ j := by
            exact_mod_cast Nat.sum_range_choose j
          rw [hsum]
      _ ≤ 8 * (M_sh * 241920 / (2 * r₀) ^ j) := by gcongr
      _ = 8 * M_sh * 241920 / (2 * r₀) ^ j := by ring
  have hψy_le : |smoothBump (y / r₀ - b)| ≤ 1 := by
    rw [abs_of_nonneg (smoothBump_nonneg _)]; exact smoothBump_le_one _
  have hψx_le : |smoothBump (x / r₀ - a)| ≤ 1 := by
    rw [abs_of_nonneg (smoothBump_nonneg _)]; exact smoothBump_le_one _
  constructor
  · have heq : (fun t ↦ f (t, y) * smoothBump (t / r₀ - a) * smoothBump (y / r₀ - b)) =
        fun t ↦ smoothBump (y / r₀ - b) * (f (t, y) * smoothBump (t / r₀ - a)) := by
      ext t; ring
    have hcd_mul : ContDiff ℝ j (fun t ↦ f (t, y) * smoothBump (t / r₀ - a)) :=
      ((hf.of_le (by exact_mod_cast hj)).comp (contDiff_id.prodMk contDiff_const)).mul
        ((contDiff_smoothBump.of_le (by exact_mod_cast (by omega : j ≤ 4))).comp
          ((contDiff_id.div_const r₀).sub contDiff_const))
    rw [heq, iteratedDeriv_const_mul _ hcd_mul.contDiffAt, abs_mul]
    calc |smoothBump (y / r₀ - b)| *
            |iteratedDeriv j (fun t ↦ f (t, y) * smoothBump (t / r₀ - a)) x|
        ≤ 1 * (8 * M_sh * 241920 / (2 * r₀) ^ j) := by
          refine mul_le_mul hψy_le (hmul_bd (fun t ↦ f (t, y)) (fun t ↦ smoothBump (t / r₀ - a))
            ((hf.of_le (by exact_mod_cast hj)).comp (contDiff_id.prodMk contDiff_const))
            ((contDiff_smoothBump.of_le (by exact_mod_cast (by omega : j ≤ 4))).comp
              ((contDiff_id.div_const r₀).sub contDiff_const))
            (fun k hk t ↦ h1 k (by omega) t y) (fun k hk t ↦ hbump_bd a k (by omega) t) x)
            (abs_nonneg _) zero_le_one
      _ = 8 * M_sh * 241920 / (2 * r₀) ^ j := one_mul _
  · have heq : (fun s ↦ f (x, s) * smoothBump (x / r₀ - a) * smoothBump (s / r₀ - b)) =
        fun s ↦ smoothBump (x / r₀ - a) * (f (x, s) * smoothBump (s / r₀ - b)) := by
      ext s; ring
    have hcd_mul : ContDiff ℝ j (fun s ↦ f (x, s) * smoothBump (s / r₀ - b)) :=
      ((hf.of_le (by exact_mod_cast hj)).comp (contDiff_const.prodMk contDiff_id)).mul
        ((contDiff_smoothBump.of_le (by exact_mod_cast (by omega : j ≤ 4))).comp
          ((contDiff_id.div_const r₀).sub contDiff_const))
    rw [heq, iteratedDeriv_const_mul _ hcd_mul.contDiffAt, abs_mul]
    calc |smoothBump (x / r₀ - a)| *
            |iteratedDeriv j (fun s ↦ f (x, s) * smoothBump (s / r₀ - b)) y|
        ≤ 1 * (8 * M_sh * 241920 / (2 * r₀) ^ j) := by
          refine mul_le_mul hψx_le (hmul_bd (fun s ↦ f (x, s)) (fun s ↦ smoothBump (s / r₀ - b))
            ((hf.of_le (by exact_mod_cast hj)).comp (contDiff_const.prodMk contDiff_id))
            ((contDiff_smoothBump.of_le (by exact_mod_cast (by omega : j ≤ 4))).comp
              ((contDiff_id.div_const r₀).sub contDiff_const))
            (fun k hk s ↦ h2 k (by omega) x s) (fun k hk s ↦ hbump_bd b k (by omega) s) y)
            (abs_nonneg _) zero_le_one
      _ = 8 * M_sh * 241920 / (2 * r₀) ^ j := one_mul _

private lemma annulus_of_active_box_sum {ω₁ ω₂ z₀ : ℂ} {δ_box R a c_y : ℝ}
    (hR_pos : 0 < R) (hδ_norm : δ_box ≤ 1 / (64 * (‖ω₁‖ + ‖ω₂‖ + 1)))
    {p_star : ℝ × ℝ}
    (hp_box : p_star ∈ Icc a (a + 2 * (δ_box * Real.sqrt R)) ×ˢ
      Icc c_y (c_y + 2 * (δ_box * Real.sqrt R)))
    (hp_lo : R / 2 < ‖p_star.1 • ω₁ + p_star.2 • ω₂ + z₀‖ ^ 2)
    (hp_hi : ‖p_star.1 • ω₁ + p_star.2 • ω₂ + z₀‖ ^ 2 < 2 * R) :
    let r : ℝ := 2 * (δ_box * Real.sqrt R)
    ∀ q ∈ Ioo (a - r) (a + 2 * r) ×ˢ Ioo (c_y - r) (c_y + 2 * r),
      R / 8 ≤ ‖q.1 • ω₁ + q.2 • ω₂ + z₀‖ ^ 2 ∧ ‖q.1 • ω₁ + q.2 • ω₂ + z₀‖ ^ 2 ≤ 8 * R := by
  intro r q hq
  have hsqrtR_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR_pos
  have h1 : |q.1 - p_star.1| ≤ 2 * r :=
    abs_le.mpr ⟨by linarith [hq.1.1, hp_box.1.2], by linarith [hq.1.2, hp_box.1.1]⟩
  have h2 : |q.2 - p_star.2| ≤ 2 * r :=
    abs_le.mpr ⟨by linarith [hq.2.1, hp_box.2.2], by linarith [hq.2.2, hp_box.2.1]⟩
  have hL_diff : ‖(q.1 - p_star.1) • ω₁ + (q.2 - p_star.2) • ω₂‖ ≤ (3 / 16) * Real.sqrt R := by
    have hle : 4 * (1 / (64 * (‖ω₁‖ + ‖ω₂‖ + 1))) * (‖ω₁‖ + ‖ω₂‖) ≤ 1 / 16 := by
      have hd : (64 * (‖ω₁‖ + ‖ω₂‖ + 1)) ≠ 0 := by positivity
      have heq : 4 * (1 / (64 * (‖ω₁‖ + ‖ω₂‖ + 1))) * (‖ω₁‖ + ‖ω₂‖) =
          (‖ω₁‖ + ‖ω₂‖) / (16 * (‖ω₁‖ + ‖ω₂‖ + 1)) := by field_simp [hd]; ring
      rw [heq, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [norm_nonneg ω₁, norm_nonneg ω₂]
    calc ‖(q.1 - p_star.1) • ω₁ + (q.2 - p_star.2) • ω₂‖
        ≤ ‖(q.1 - p_star.1) • ω₁‖ + ‖(q.2 - p_star.2) • ω₂‖ := norm_add_le _ _
      _ = |q.1 - p_star.1| * ‖ω₁‖ + |q.2 - p_star.2| * ‖ω₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 2 * r * ‖ω₁‖ + 2 * r * ‖ω₂‖ := by gcongr
      _ = 4 * δ_box * (‖ω₁‖ + ‖ω₂‖) * Real.sqrt R := by dsimp [r]; ring
      _ ≤ 4 * (1 / (64 * (‖ω₁‖ + ‖ω₂‖ + 1))) * (‖ω₁‖ + ‖ω₂‖) * Real.sqrt R := by gcongr
      _ ≤ (1 / 16) * Real.sqrt R := mul_le_mul_of_nonneg_right hle hsqrtR_pos.le
      _ ≤ (3 / 16) * Real.sqrt R := by gcongr; norm_num
  let Lq := q.1 • ω₁ + q.2 • ω₂ + z₀; let Lp := p_star.1 • ω₁ + p_star.2 • ω₂ + z₀
  have hL_eq : Lq - Lp = (q.1 - p_star.1) • ω₁ + (q.2 - p_star.2) • ω₂ := by
    simp only [Lq, Lp, sub_smul]; abel
  have hLp_lo : Real.sqrt (R / 2) ≤ ‖Lp‖ := by
    rw [← Real.sqrt_sq (norm_nonneg Lp)]; exact Real.sqrt_le_sqrt hp_lo.le
  have hLp_hi : ‖Lp‖ ≤ Real.sqrt (2 * R) := by
    rw [← Real.sqrt_sq (norm_nonneg Lp)]; exact Real.sqrt_le_sqrt hp_hi.le
  have hLq_lo : Real.sqrt R / 2 ≤ ‖Lq‖ := by
    have htri : ‖Lp‖ - ‖Lq - Lp‖ ≤ ‖Lq‖ := by
      have := norm_sub_norm_le Lp Lq; rw [norm_sub_rev] at this; linarith
    have h1 : Real.sqrt (R / 2) = Real.sqrt (1 / 2 : ℝ) * Real.sqrt R := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), one_div, mul_comm, ← div_eq_mul_inv]
    have hhalf : (1 / 2 : ℝ) ≤ Real.sqrt (1 / 2 : ℝ) - 3 / 16 := by
      have : (11 / 16 : ℝ) ≤ Real.sqrt (1 / 2 : ℝ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 16)]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    rw [hL_eq] at htri
    calc Real.sqrt R / 2 = (1 / 2 : ℝ) * Real.sqrt R := by ring
      _ ≤ (Real.sqrt (1 / 2 : ℝ) - 3 / 16) * Real.sqrt R := by gcongr
      _ = Real.sqrt (R / 2) - (3 / 16) * Real.sqrt R := by rw [h1]; ring
      _ ≤ ‖Lp‖ - ‖(q.1 - p_star.1) • ω₁ + (q.2 - p_star.2) • ω₂‖ := sub_le_sub hLp_lo hL_diff
      _ ≤ ‖Lq‖ := htri
  have hLq_hi : ‖Lq‖ ≤ 2 * Real.sqrt R := by
    have htri : ‖Lq‖ ≤ ‖Lp‖ + ‖Lq - Lp‖ := by
      calc ‖Lq‖ = ‖Lp + (Lq - Lp)‖ := by simp
        _ ≤ ‖Lp‖ + ‖Lq - Lp‖ := norm_add_le _ _
    rw [hL_eq] at htri
    have hsqrt2 : Real.sqrt 2 + 3 / 16 ≤ 2 := by
      have : Real.sqrt 2 ≤ 3 / 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    calc ‖Lq‖ ≤ Real.sqrt (2 * R) + (3 / 16) * Real.sqrt R := htri.trans (add_le_add hLp_hi hL_diff)
      _ = (Real.sqrt 2 + 3 / 16) * Real.sqrt R := by rw [Real.sqrt_mul zero_le_two R]; ring
      _ ≤ 2 * Real.sqrt R := by gcongr
  exact ⟨by have h := pow_le_pow_left₀ (by positivity) hLq_lo 2
            rw [div_pow, Real.sq_sqrt hR_pos.le] at h; linarith,
    by have h := pow_le_pow_left₀ (norm_nonneg _) hLq_hi 2
       rw [mul_pow, Real.sq_sqrt hR_pos.le] at h; linarith⟩

private lemma norm_binaryQuadForm_box_le {ω₁ ω₂ z₀ : ℂ} {A B C_q Δ M_sh M_log C_bd δ_box t R : ℝ}
    {p_c : ℝ × ℝ} (hΔ : Δ ≠ 0) (hMsh : 0 < M_sh)
    (hC_bd : 0 < C_bd) (hδ_pos : 0 < δ_box)
    (hδ_cbox : 2 * δ_box ≤ min (1 / 2) ((Δ ^ 2 / (256 * π ^ 2)) / (2 * (M_log / (2 * π))) /
      (24 * (M_log / (2 * π)))))
    (hδ_norm : δ_box ≤ 1 / (64 * (‖ω₁‖ + ‖ω₂‖ + 1)))
    (hΔ_id : A * C_q - B ^ 2 = Δ ^ 2)
    (hQ_trans : ∀ p : ℝ × ℝ, ‖p.1 • ω₁ + p.2 • ω₂ + z₀‖ ^ 2 =
      A * (p - p_c).1 ^ 2 + 2 * B * (p - p_c).1 * (p - p_c).2 + C_q * (p - p_c).2 ^ 2)
    (hsh_bd : ∀ j ≤ 3, ∀ u : ℝ × ℝ,
      ‖iteratedFDeriv ℝ j (fun v ↦ dyadicShell (A * v.1 ^ 2 + 2 * B * v.1 * v.2 + C_q * v.2 ^ 2))
        u‖ ≤ M_sh)
    (hlog_bd : ∀ j, 2 ≤ j → j ≤ 5 → ∀ u : ℝ × ℝ,
      1 / 8 ≤ A * u.1 ^ 2 + 2 * B * u.1 * u.2 + C_q * u.2 ^ 2 →
      A * u.1 ^ 2 + 2 * B * u.1 * u.2 + C_q * u.2 ^ 2 ≤ 8 →
      ‖iteratedFDeriv ℝ j (fun v ↦ Real.log (A * v.1 ^ 2 + 2 * B * v.1 * v.2 + C_q * v.2 ^ 2))
        u‖ ≤ M_log)
    (hvdC : ∀ (a c r R_scale lam B_w : ℝ), 1 ≤ r →
      r ≤ min (1 / 2) ((Δ ^ 2 / (256 * π ^ 2)) / (2 * (M_log / (2 * π))) /
        (24 * (M_log / (2 * π)))) * R_scale →
      0 < lam → lam ≤ 1 → 0 ≤ B_w →
      ∀ (w g : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)), IsOpen U → Convex ℝ U →
        Icc (a - r / 2) (a + 3 * r / 2) ×ˢ Icc (c - r / 2) (c + 3 * r / 2) ⊆ U →
        ContDiff ℝ 3 w →
        (∀ x y, (x ∉ Icc a (a + r) ∨ y ∉ Icc c (c + r)) → w (x, y) = 0) →
        (∀ j ≤ 3, ∀ x y, |iteratedDeriv j (fun t ↦ w (t, y)) x| ≤ B_w / r ^ j ∧
          |iteratedDeriv j (fun s ↦ w (x, s)) y| ≤ B_w / r ^ j) →
        ContDiffOn ℝ 5 g U →
        (∀ p ∈ U, ‖iteratedFDeriv ℝ 2 g p‖ ≤ (M_log / (2 * π)) * lam) →
        (∀ p ∈ U, (Δ ^ 2 / (256 * π ^ 2)) * lam ^ 2 ≤
          |iteratedDeriv 2 (fun t ↦ g (t, p.2)) p.1 * iteratedDeriv 2 (fun s ↦ g (p.1, s)) p.2 -
            (deriv (fun s ↦ deriv (fun t ↦ g (t, s)) p.1) p.2) ^ 2|) →
        (∀ j, 3 ≤ j → j ≤ 5 → ∀ p ∈ U,
          ‖iteratedFDeriv ℝ j g p‖ ≤ (M_log / (2 * π)) * lam / R_scale ^ (j - 2)) →
        ∀ (M₁ M₂ N₁ N₂ : ℤ), (M₁ : ℝ) ≤ a → a + r ≤ (M₂ : ℝ) →
          (N₁ : ℝ) ≤ c → c + r ≤ (N₂ : ℝ) →
          ‖∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁ N₂,
              (w (m, n) : ℂ) * cexp (2 * π * I * (g (m, n) : ℂ))‖ ≤
            C_bd * B_w * (r ^ 2 * lam + r + 1 / lam))
    (ht_pos : 0 < |t|) (hR_pos : 0 < R) (ht_le_R : |t| ≤ R)
    (hR_large : (1 / (2 * δ_box)) ^ 2 ≤ R) (i j M₁ M₂ N₁ N₂ : ℤ)
    (hbox : ∀ m n : ℤ, ‖(m : ℝ) • ω₁ + (n : ℝ) • ω₂ + z₀‖ ^ 2 ≤ 2 * R →
      m ∈ Finset.Icc M₁ M₂ ∧ n ∈ Finset.Icc N₁ N₂) :
    let r₀ : ℝ := δ_box * Real.sqrt R
    ‖∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁ N₂,
        (dyadicShell (‖(m : ℝ) • ω₁ + (n : ℝ) • ω₂ + z₀‖ ^ 2 / R) *
          smoothBump ((m : ℝ) / r₀ - i) * smoothBump ((n : ℝ) / r₀ - j) : ℂ) *
          cexp (-I * (t : ℂ) * (Real.log (‖(m : ℝ) • ω₁ + (n : ℝ) • ω₂ + z₀‖ ^ 2) : ℂ))‖ ≤
      C_bd * (8 * M_sh * 241920) * ((2 * δ_box) ^ 2 + 2 * δ_box + 1) *
        (|t| + Real.sqrt R + R / |t|) := by
  intro r₀
  let Q : ℝ × ℝ → ℝ := fun p ↦ ‖p.1 • ω₁ + p.2 • ω₂ + z₀‖ ^ 2
  let Q₀ : ℝ × ℝ → ℝ := fun u ↦ A * u.1 ^ 2 + 2 * B * u.1 * u.2 + C_q * u.2 ^ 2
  let c₁ : ℝ := Δ ^ 2 / (256 * π ^ 2)
  let C₁ : ℝ := M_log / (2 * π)
  let C₂ : ℝ := M_log / (2 * π)
  let B_w : ℝ := 8 * M_sh * 241920
  let r : ℝ := 2 * r₀
  let lam : ℝ := |t| / R
  let a : ℝ := ((i : ℝ) - 1) * r₀
  let c_y : ℝ := ((j : ℝ) - 1) * r₀
  let Box : Set (ℝ × ℝ) := Icc a (a + r) ×ˢ Icc c_y (c_y + r)
  have hsqrtR_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR_pos
  have hr₀_pos : 0 < r₀ := by positivity
  have hr_ge1 : 1 ≤ r := by
    have h1 : 1 / (2 * δ_box) ≤ Real.sqrt R := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / (2 * δ_box))]
      exact Real.sqrt_le_sqrt hR_large
    calc 1 = 2 * δ_box * (1 / (2 * δ_box)) := by field_simp [hδ_pos.ne']
      _ ≤ 2 * δ_box * Real.sqrt R := by gcongr
      _ = r := by simp [r, r₀]; ring
  have hr_cbox : r ≤ min (1 / 2) (c₁ / (2 * C₁) / (24 * C₂)) * Real.sqrt R := by
    calc r = 2 * δ_box * Real.sqrt R := by simp [r, r₀]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hδ_cbox hsqrtR_pos.le
  have hlam_pos : 0 < lam := by positivity
  have hlam_le : lam ≤ 1 := (div_le_one hR_pos).mpr ht_le_R
  by_cases hnonempty : ∃ p ∈ Box, R / 2 < Q p ∧ Q p < 2 * R
  · rcases hnonempty with ⟨p_star, hp_star_box, hp_star_lo, hp_star_hi⟩
    let U : Set (ℝ × ℝ) := Ioo (a - r) (a + 2 * r) ×ˢ Ioo (c_y - r) (c_y + 2 * r)
    have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
    have hU_conv : Convex ℝ U := (convex_Ioo _ _).prod (convex_Ioo _ _)
    have hBU : Icc (a - r / 2) (a + 3 * r / 2) ×ˢ Icc (c_y - r / 2) (c_y + 3 * r / 2) ⊆ U :=
      fun q hq ↦ ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
        ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩
    have hU_ann : ∀ q ∈ U, R / 8 ≤ Q q ∧ Q q ≤ 8 * R :=
      annulus_of_active_box_sum hR_pos hδ_norm hp_star_box hp_star_lo hp_star_hi
    let S_sh : ℝ × ℝ → ℝ := fun p ↦ dyadicShell (Q p / R)
    let w : ℝ × ℝ → ℝ := fun p ↦
      S_sh p * smoothBump (p.1 / r₀ - i) * smoothBump (p.2 / r₀ - j)
    let g : ℝ × ℝ → ℝ := fun p ↦ -(t / (2 * π)) * Real.log (Q p)
    let shell_unit : ℝ × ℝ → ℝ := fun u ↦ dyadicShell (Q₀ u)
    have hQ_scale : ∀ p : ℝ × ℝ, Q p / R = Q₀ ((Real.sqrt R)⁻¹ • (p - p_c)) := fun p ↦ by
      have hp_eq : Q p = Q₀ (p - p_c) := hQ_trans p
      rw [hp_eq]
      simp only [Q₀, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have hsq : ((Real.sqrt R)⁻¹) ^ 2 = R⁻¹ := by rw [inv_pow, Real.sq_sqrt hR_pos.le]
      calc Q₀ (p - p_c) / R = R⁻¹ * Q₀ (p - p_c) := by ring
        _ = _ := by dsimp [Q₀]; rw [← hsq]; ring
    have hS_sh_eq : S_sh = fun p ↦ shell_unit ((Real.sqrt R)⁻¹ • (p - p_c)) := by
      ext p; simp [S_sh, shell_unit, hQ_scale p]
    have hQ₀_cd : ContDiff ℝ 4 Q₀ := by unfold Q₀; fun_prop
    have hshell_cd : ContDiff ℝ 4 shell_unit := contDiff_dyadicShell.comp hQ₀_cd
    have hS_sh_cd : ContDiff ℝ 3 S_sh := by
      rw [hS_sh_eq]
      exact (hshell_cd.of_le (by norm_num)).comp (by fun_prop)
    have hw_cd : ContDiff ℝ 3 w :=
      (hS_sh_cd.mul ((contDiff_smoothBump.of_le (by norm_num)).comp
        ((contDiff_fst.div_const r₀).sub contDiff_const))).mul
        ((contDiff_smoothBump.of_le (by norm_num)).comp
          ((contDiff_snd.div_const r₀).sub contDiff_const))
    have hw_supp : ∀ x y, (x ∉ Icc a (a + r) ∨ y ∉ Icc c_y (c_y + r)) → w (x, y) = 0 := by
      intro x y hxy
      have har : a + r = ((i : ℝ) + 1) * r₀ := by simp [a, r]; ring
      have hcr : c_y + r = ((j : ℝ) + 1) * r₀ := by simp [c_y, r]; ring
      rcases hxy with hx | hy
      · have h1 : x / r₀ - i ≤ -1 ∨ 1 ≤ x / r₀ - i := by
          by_contra h
          push Not at h
          apply hx
          exact ⟨by have := lt_sub_iff_add_lt'.mp h.1; nlinarith [div_mul_cancel₀ x hr₀_pos.ne'],
            by have := sub_lt_iff_lt_add'.mp h.2; nlinarith [div_mul_cancel₀ x hr₀_pos.ne', har]⟩
        rcases h1 with hle | hge
        · simp [w, smoothBump_eq_zero_of_le hle]
        · simp [w, smoothBump_eq_zero_of_ge hge]
      · have h1 : y / r₀ - j ≤ -1 ∨ 1 ≤ y / r₀ - j := by
          by_contra h
          push Not at h
          apply hy
          exact ⟨by have := lt_sub_iff_add_lt'.mp h.1; nlinarith [div_mul_cancel₀ y hr₀_pos.ne'],
            by have := sub_lt_iff_lt_add'.mp h.2; nlinarith [div_mul_cancel₀ y hr₀_pos.ne', hcr]⟩
        rcases h1 with hle | hge
        · simp [w, smoothBump_eq_zero_of_le hle]
        · simp [w, smoothBump_eq_zero_of_ge hge]
    have hS_sh_bd : ∀ k ≤ 3, ∀ x y,
        |iteratedDeriv k (fun t ↦ S_sh (t, y)) x| ≤ M_sh / r ^ k ∧
        |iteratedDeriv k (fun s ↦ S_sh (x, s)) y| ≤ M_sh / r ^ k := by
      intro k hk x y
      have h_ifd : ‖iteratedFDeriv ℝ k S_sh (x, y)‖ ≤ M_sh / r ^ k := by
        rw [hS_sh_eq, iteratedFDeriv_comp_sub_smul_of_contDiffAt k (x, y)
          (hshell_cd.contDiffAt.of_le (by exact_mod_cast (by omega : k ≤ 4)))]
        rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_of_pos (inv_pos.mpr hsqrtR_pos)]
        have hr_le : r ≤ Real.sqrt R := by
          have : min (1 / 2) (c₁ / (2 * C₁) / (24 * C₂)) ≤ 1 / 2 := min_le_left _ _
          nlinarith [hr_cbox, hsqrtR_pos]
        have hpow : (Real.sqrt R)⁻¹ ^ k ≤ r⁻¹ ^ k := by
          rw [inv_pow, inv_pow]
          exact inv_anti₀ (pow_pos (by linarith) k) (pow_le_pow_left₀ (by linarith) hr_le k)
        calc ((Real.sqrt R)⁻¹) ^ k * ‖iteratedFDeriv ℝ k shell_unit ((Real.sqrt R)⁻¹ • ((x, y) -
          p_c))‖
            ≤ (r⁻¹) ^ k * M_sh := mul_le_mul hpow (hsh_bd k hk _) (norm_nonneg _) (by positivity)
          _ = M_sh / r ^ k := by rw [inv_pow]; ring
      have hS_all : ContDiffOn ℝ k S_sh Set.univ :=
        (hS_sh_cd.of_le (by exact_mod_cast hk)).contDiffOn
      exact ⟨(norm_iteratedDeriv_slice_fst_le isOpen_univ hS_all le_rfl
          (Set.mem_univ _)).trans h_ifd,
        (norm_iteratedDeriv_slice_snd_le isOpen_univ hS_all le_rfl (Set.mem_univ _)).trans h_ifd⟩
    have hw_bd : ∀ k ≤ 3, ∀ x y,
        |iteratedDeriv k (fun t ↦ w (t, y)) x| ≤ B_w / r ^ k ∧
        |iteratedDeriv k (fun s ↦ w (x, s)) y| ≤ B_w / r ^ k := by
      intro k hk x y
      simpa [w, r, B_w] using abs_iteratedDeriv_prod_smoothBump_le hS_sh_cd hMsh hr₀_pos
        (fun l hl t s ↦ (hS_sh_bd l hl t s).1) (fun l hl t s ↦ (hS_sh_bd l hl t s).2) i j k hk x y
    let h_unit : ℝ × ℝ → ℝ := fun u ↦ Real.log (Q₀ u)
    have hQ₀_cd5 : ContDiff ℝ 5 Q₀ := by unfold Q₀; fun_prop
    have h_unit_cd : ∀ u ∈ U, ContDiffAt ℝ 5 h_unit ((Real.sqrt R)⁻¹ • (u - p_c)) := fun u hu ↦ by
      have hQu : 1 / 8 ≤ Q₀ ((Real.sqrt R)⁻¹ • (u - p_c)) := by
        rw [← hQ_scale u]
        exact (div_le_div_iff₀ (by norm_num) hR_pos).mpr (by linarith [(hU_ann u hu).1])
      have hne : Q₀ ((Real.sqrt R)⁻¹ • (u - p_c)) ≠ 0 := by linarith
      exact (Real.contDiffOn_log.contDiffAt (isOpen_ne.mem_nhds hne)).comp _
        hQ₀_cd5.contDiffAt
    have hg_eq : ∀ q ∈ U, g q = -(t / (2 * π)) * Real.log R +
        (-(t / (2 * π)) * h_unit ((Real.sqrt R)⁻¹ • (q - p_c))) := fun q hq ↦ by
      have hQp : 0 < Q q := by linarith [(hU_ann q hq).1]
      have hQu : 0 < Q₀ ((Real.sqrt R)⁻¹ • (q - p_c)) := by
        rw [← hQ_scale q]; exact div_pos hQp hR_pos
      have hlog : Real.log (Q q) = Real.log R + h_unit ((Real.sqrt R)⁻¹ • (q - p_c)) := by
        have hq_eq : Q q = R * Q₀ ((Real.sqrt R)⁻¹ • (q - p_c)) := by
          rw [← hQ_scale q]; field_simp [hR_pos.ne']
        rw [hq_eq, Real.log_mul hR_pos.ne' hQu.ne']
      simp only [g, hlog]; ring
    have hg_cd : ContDiffOn ℝ 5 g U := fun q hq ↦ by
      have hev : g =ᶠ[𝓝 q] fun p ↦ -(t / (2 * π)) * Real.log R +
          (-(t / (2 * π)) * h_unit ((Real.sqrt R)⁻¹ • (p - p_c))) :=
        Filter.eventually_of_mem (hU_open.mem_nhds hq) fun p hp ↦ hg_eq p hp
      have haff : ContDiffAt ℝ 5 (fun p : ℝ × ℝ ↦ (Real.sqrt R)⁻¹ • (p - p_c)) q := by fun_prop
      have hcomp : ContDiffAt ℝ 5 (fun p ↦ h_unit ((Real.sqrt R)⁻¹ • (p - p_c))) q :=
        ContDiffAt.comp (g := h_unit) q (h_unit_cd q hq) haff
      have hcd_q : ContDiffAt ℝ 5 (fun p ↦ -(t / (2 * π)) * Real.log R +
          (-(t / (2 * π)) * h_unit ((Real.sqrt R)⁻¹ • (p - p_c)))) q :=
        contDiffAt_const.add (contDiffAt_const.mul hcomp)
      exact (hcd_q.congr_of_eventuallyEq hev).contDiffWithinAt
    have hg_iter_bd : ∀ k, 2 ≤ k → k ≤ 5 → ∀ q ∈ U,
        ‖iteratedFDeriv ℝ k g q‖ ≤ (M_log / (2 * π)) * lam / (Real.sqrt R) ^ (k - 2) := by
      intro k hk2 hk5 q hq
      have hev : g =ᶠ[𝓝 q] fun p ↦ -(t / (2 * π)) * Real.log R +
          (-(t / (2 * π)) * h_unit ((Real.sqrt R)⁻¹ • (p - p_c))) :=
        Filter.eventually_of_mem (hU_open.mem_nhds hq) fun p hp ↦ hg_eq p hp
      have hq_cd : ContDiffAt ℝ k h_unit ((Real.sqrt R)⁻¹ • (q - p_c)) :=
        (h_unit_cd q hq).of_le (by exact_mod_cast hk5)
      have haff_k : ContDiffAt ℝ k (fun p : ℝ × ℝ ↦ (Real.sqrt R)⁻¹ • (p - p_c)) q := by fun_prop
      have hcomp_k : ContDiffAt ℝ k (fun p ↦ h_unit ((Real.sqrt R)⁻¹ • (p - p_c))) q :=
        ContDiffAt.comp (g := h_unit) q hq_cd haff_k
      have h_ifd : iteratedFDeriv ℝ k g q =
          (-(t / (2 * π)) * ((Real.sqrt R)⁻¹) ^ k) •
            iteratedFDeriv ℝ k h_unit ((Real.sqrt R)⁻¹ • (q - p_c)) := by
        rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev k).eq_of_nhds]
        have hadd : iteratedFDeriv ℝ k (fun p ↦ -(t / (2 * π)) * Real.log R +
            (-(t / (2 * π)) * h_unit ((Real.sqrt R)⁻¹ • (p - p_c)))) q =
            iteratedFDeriv ℝ k (fun p ↦ -(t / (2 * π)) * h_unit ((Real.sqrt R)⁻¹ • (p -
              p_c))) q := by
          have heq : (fun p ↦ -(t / (2 * π)) * Real.log R +
              (-(t / (2 * π)) * h_unit ((Real.sqrt R)⁻¹ • (p - p_c)))) =
              (fun _ ↦ -(t / (2 * π)) * Real.log R) +
                (fun p ↦ -(t / (2 * π)) * h_unit ((Real.sqrt R)⁻¹ • (p - p_c))) := rfl
          rw [heq, iteratedFDeriv_add_apply contDiffAt_const (contDiffAt_const.mul hcomp_k),
            iteratedFDeriv_const_of_ne (by omega : k ≠ 0), Pi.zero_apply, zero_add]
        rw [hadd]
        have hsmul_f : (fun p ↦ -(t / (2 * π)) * h_unit ((Real.sqrt R)⁻¹ • (p - p_c))) =
            (-(t / (2 * π))) • (fun p ↦ h_unit ((Real.sqrt R)⁻¹ • (p - p_c))) := rfl
        rw [hsmul_f, iteratedFDeriv_const_smul_apply hcomp_k,
          iteratedFDeriv_comp_sub_smul_of_contDiffAt k q hq_cd, smul_smul]
      rw [h_ifd, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_div,
        abs_of_pos (by positivity : 0 < 2 * π), abs_pow, abs_of_pos (inv_pos.mpr hsqrtR_pos)]
      have hQu_lo : 1 / 8 ≤ Q₀ ((Real.sqrt R)⁻¹ • (q - p_c)) := by
        rw [← hQ_scale q]
        exact (div_le_div_iff₀ (by norm_num) hR_pos).mpr (by linarith [(hU_ann q hq).1])
      have hQu_hi : Q₀ ((Real.sqrt R)⁻¹ • (q - p_c)) ≤ 8 := by
        rw [← hQ_scale q]; exact (div_le_iff₀ hR_pos).mpr (by linarith [(hU_ann q hq).2])
      have hlog_q := hlog_bd k hk2 hk5 _ hQu_lo hQu_hi
      have hpow_split : ((Real.sqrt R)⁻¹) ^ k = R⁻¹ * ((Real.sqrt R)⁻¹) ^ (k - 2) := by
        calc ((Real.sqrt R)⁻¹) ^ k = ((Real.sqrt R)⁻¹) ^ (2 + (k - 2)) := by congr 1; omega
          _ = ((Real.sqrt R)⁻¹) ^ 2 * ((Real.sqrt R)⁻¹) ^ (k - 2) := pow_add _ 2 (k - 2)
          _ = R⁻¹ * ((Real.sqrt R)⁻¹) ^ (k - 2) := by rw [inv_pow, Real.sq_sqrt hR_pos.le]
      calc (|t| / (2 * π) * ((Real.sqrt R)⁻¹) ^ k) *
              ‖iteratedFDeriv ℝ k h_unit ((Real.sqrt R)⁻¹ • (q - p_c))‖
          ≤ (|t| / (2 * π) * (R⁻¹ * ((Real.sqrt R)⁻¹) ^ (k - 2))) * M_log := by
              rw [hpow_split]; exact mul_le_mul_of_nonneg_left hlog_q (by positivity)
        _ = (M_log / (2 * π)) * lam / (Real.sqrt R) ^ (k - 2) := by
              simp only [lam, inv_pow]; ring
    have hg_d2 : ∀ q ∈ U, ‖iteratedFDeriv ℝ 2 g q‖ ≤ C₁ * lam := fun q hq ↦ by
      simpa [C₁] using hg_iter_bd 2 le_rfl (by omega) q hq
    have hg_dj : ∀ k, 3 ≤ k → k ≤ 5 → ∀ q ∈ U,
        ‖iteratedFDeriv ℝ k g q‖ ≤ C₂ * lam / (Real.sqrt R) ^ (k - 2) := fun k hk3 hk5 q hq ↦
      hg_iter_bd k (by omega) hk5 q hq
    have hg_det : ∀ q ∈ U, c₁ * lam ^ 2 ≤
        |iteratedDeriv 2 (fun s ↦ g (s, q.2)) q.1 *
          iteratedDeriv 2 (fun s ↦ g (q.1, s)) q.2 -
          (deriv (fun s ↦ deriv (fun z ↦ g (z, s)) q.1) q.2) ^ 2| := by
      intro q hq
      let u : ℝ × ℝ := (Real.sqrt R)⁻¹ • (q - p_c)
      have hQu_lo : 1 / 8 ≤ Q₀ u := by
        rw [← hQ_scale q]
        exact (div_le_div_iff₀ (by norm_num) hR_pos).mpr (by linarith [(hU_ann q hq).1])
      have hQu_hi : Q₀ u ≤ 8 := by
        rw [← hQ_scale q]; exact (div_le_iff₀ hR_pos).mpr (by linarith [(hU_ann q hq).2])
      have hdet_u := unitQuadForm_hessian_det hΔ_id (by linarith : 0 < Q₀ u)
      have hev_g : g =ᶠ[𝓝 q] fun p ↦ -(t / (2 * π)) * Real.log R +
          (-(t / (2 * π)) * h_unit ((Real.sqrt R)⁻¹ • (p - p_c))) :=
        Filter.eventually_of_mem (hU_open.mem_nhds hq) fun p hp ↦ hg_eq p hp
      have haff_2 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ (Real.sqrt R)⁻¹ • (p - p_c)) q := by fun_prop
      have hcomp_2 : ContDiffAt ℝ 2 (fun p ↦ h_unit ((Real.sqrt R)⁻¹ • (p - p_c))) q :=
        ContDiffAt.comp (g := h_unit) q ((h_unit_cd q hq).of_le (by norm_num)) haff_2
      have h_ifd_g : iteratedFDeriv ℝ 2 g q =
          (-(t / (2 * π)) * R⁻¹) • iteratedFDeriv ℝ 2 h_unit u := by
        rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev_g 2).eq_of_nhds]
        have hadd : iteratedFDeriv ℝ 2 (fun p ↦ -(t / (2 * π)) * Real.log R +
            (-(t / (2 * π)) * h_unit ((Real.sqrt R)⁻¹ • (p - p_c)))) q =
            iteratedFDeriv ℝ 2 (fun p ↦ -(t / (2 * π)) * h_unit ((Real.sqrt R)⁻¹ • (p -
              p_c))) q := by
          have heq : (fun p ↦ -(t / (2 * π)) * Real.log R +
              (-(t / (2 * π)) * h_unit ((Real.sqrt R)⁻¹ • (p - p_c)))) =
              (fun _ ↦ -(t / (2 * π)) * Real.log R) +
                (fun p ↦ -(t / (2 * π)) * h_unit ((Real.sqrt R)⁻¹ • (p - p_c))) := rfl
          rw [heq, iteratedFDeriv_add_apply contDiffAt_const (contDiffAt_const.mul hcomp_2),
            iteratedFDeriv_const_of_ne (by norm_num), Pi.zero_apply, zero_add]
        rw [hadd]
        have hsmul_f : (fun p ↦ -(t / (2 * π)) * h_unit ((Real.sqrt R)⁻¹ • (p - p_c))) =
            (-(t / (2 * π))) • (fun p ↦ h_unit ((Real.sqrt R)⁻¹ • (p - p_c))) := rfl
        rw [hsmul_f, iteratedFDeriv_const_smul_apply hcomp_2,
          iteratedFDeriv_comp_sub_smul_of_contDiffAt 2 q ((h_unit_cd q hq).of_le (by norm_num)),
          smul_smul, inv_pow, Real.sq_sqrt hR_pos.le]
      have hU_pos : IsOpen {v : ℝ × ℝ | 0 < Q₀ v} := isOpen_lt continuous_const hQ₀_cd5.continuous
      have hh_cd2 : ContDiffOn ℝ 2 h_unit {v : ℝ × ℝ | 0 < Q₀ v} := fun v hv ↦
        ((Real.contDiffOn_log.contDiffAt (isOpen_ne.mem_nhds hv.ne')).comp v
          (hQ₀_cd5.contDiffAt.of_le (by norm_num))).contDiffWithinAt
      have hg_cd2 : ContDiffOn ℝ 2 g U := hg_cd.of_le (by norm_num)
      have hu_pos : (u.1, u.2) ∈ {v : ℝ × ℝ | 0 < Q₀ v} := by
        change 0 < Q₀ (u.1, u.2); linarith
      have hxx : iteratedDeriv 2 (fun s ↦ g (s, q.2)) q.1 =
          (-(t / (2 * π)) * R⁻¹) * iteratedDeriv 2 (fun s ↦ h_unit (s, u.2)) u.1 := by
        have h1 := congrArg (fun M ↦ M (fun _ : Fin 2 ↦ ((1 : ℝ), (0 : ℝ)))) h_ifd_g
        simp only [smul_apply, smul_eq_mul] at h1
        rw [iteratedDeriv_slice_fst_eq hU_open hg_cd2 (j := 2) le_rfl hq,
          iteratedDeriv_slice_fst_eq hU_pos hh_cd2 (j := 2) le_rfl hu_pos]
        exact h1
      have hyy : iteratedDeriv 2 (fun s ↦ g (q.1, s)) q.2 =
          (-(t / (2 * π)) * R⁻¹) * iteratedDeriv 2 (fun s ↦ h_unit (u.1, s)) u.2 := by
        have h1 := congrArg (fun M ↦ M (fun _ : Fin 2 ↦ ((0 : ℝ), (1 : ℝ)))) h_ifd_g
        simp only [smul_apply, smul_eq_mul] at h1
        rw [iteratedDeriv_slice_snd_eq hU_open hg_cd2 (j := 2) le_rfl hq,
          iteratedDeriv_slice_snd_eq hU_pos hh_cd2 (j := 2) le_rfl hu_pos]
        exact h1
      have hxy : deriv (fun s ↦ deriv (fun z ↦ g (z, s)) q.1) q.2 =
          (-(t / (2 * π)) * R⁻¹) * deriv (fun s ↦ deriv (fun z ↦ h_unit (z, s)) u.1) u.2 := by
        have h1 := congrArg
          (fun M ↦ M ![((0 : ℝ), (1 : ℝ)), ((1 : ℝ), (0 : ℝ))]) h_ifd_g
        simp only [iteratedFDeriv_two_apply, smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
        rw [hessian_mixed_eq hU_open hg_cd2 hq,
          hessian_mixed_eq hU_pos hh_cd2 (by linarith : 0 < Q₀ u), h1]
      rw [hxx, hyy, hxy,
        show ((-(t / (2 * π)) * R⁻¹) * iteratedDeriv 2 (fun s ↦ h_unit (s, u.2)) u.1) *
              ((-(t / (2 * π)) * R⁻¹) * iteratedDeriv 2 (fun s ↦ h_unit (u.1, s)) u.2) -
            ((-(t / (2 * π)) * R⁻¹) * deriv (fun s ↦ deriv (fun z ↦ h_unit (z, s)) u.1) u.2) ^ 2 =
          (-(t / (2 * π)) * R⁻¹) ^ 2 *
            (iteratedDeriv 2 (fun s ↦ h_unit (s, u.2)) u.1 *
              iteratedDeriv 2 (fun s ↦ h_unit (u.1, s)) u.2 -
              (deriv (fun s ↦ deriv (fun z ↦ h_unit (z, s)) u.1) u.2) ^ 2) by ring,
        abs_mul, abs_pow, sq_abs, hdet_u]
      have hQu_sq : Q₀ u ^ 2 ≤ 64 := by
        have : Q₀ u ^ 2 ≤ 8 ^ 2 := pow_le_pow_left₀ (by linarith) hQu_hi 2
        linarith
      have h4_le : 4 * Δ ^ 2 / 64 ≤ 4 * Δ ^ 2 / Q₀ u ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hQu_sq
      calc (-(t / (2 * π)) * R⁻¹) ^ 2 * (4 * Δ ^ 2 / Q₀ u ^ 2)
          ≥ (-(t / (2 * π)) * R⁻¹) ^ 2 * (4 * Δ ^ 2 / 64) :=
            mul_le_mul_of_nonneg_left h4_le (by positivity)
        _ ≥ c₁ * lam ^ 2 := by
            have h4 : (-(t / (2 * π)) * R⁻¹) ^ 2 * (4 * Δ ^ 2 / 64) = 4 * (c₁ * lam ^ 2) := by
              simp only [c₁, lam]
              rw [mul_pow, neg_sq, div_pow, div_pow, inv_pow, sq_abs]
              field_simp [hR_pos.ne', Real.pi_ne_zero]; ring
            have hnn : 0 ≤ c₁ * lam ^ 2 := by positivity
            linarith
    let M₁' : ℤ := min M₁ (Int.floor a)
    let M₂' : ℤ := max M₂ (Int.ceil (a + r))
    let N₁' : ℤ := min N₁ (Int.floor c_y)
    let N₂' : ℤ := max N₂ (Int.ceil (c_y + r))
    have hM₁' : (M₁' : ℝ) ≤ a := (Int.cast_le.mpr (min_le_right _ _)).trans (Int.floor_le a)
    have hM₂' : a + r ≤ (M₂' : ℝ) :=
      (Int.le_ceil (a + r)).trans (Int.cast_le.mpr (le_max_right _ _))
    have hN₁' : (N₁' : ℝ) ≤ c_y := (Int.cast_le.mpr (min_le_right _ _)).trans (Int.floor_le c_y)
    have hN₂' : c_y + r ≤ (N₂' : ℝ) :=
      (Int.le_ceil (c_y + r)).trans (Int.cast_le.mpr (le_max_right _ _))
    have hS_eq :
        (∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁ N₂,
            (dyadicShell (Q (m, n) / R) * smoothBump ((m : ℝ) / r₀ - i) *
              smoothBump ((n : ℝ) / r₀ - j) : ℂ) *
              cexp (-I * (t : ℂ) * (Real.log (Q (m, n)) : ℂ))) =
          ∑ m ∈ Finset.Icc M₁' M₂', ∑ n ∈ Finset.Icc N₁' N₂',
            (w (m, n) : ℂ) * cexp (2 * π * I * (g (m, n) : ℂ)) := by
      have hsub1 : Finset.Icc M₁ M₂ ⊆ Finset.Icc M₁' M₂' :=
        Finset.Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)
      have hsub2 : Finset.Icc N₁ N₂ ⊆ Finset.Icc N₁' N₂' :=
        Finset.Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)
      have hterm_eq : ∀ m n : ℤ,
          (dyadicShell (Q (m, n) / R) * smoothBump ((m : ℝ) / r₀ - i) *
            smoothBump ((n : ℝ) / r₀ - j) : ℂ) *
            cexp (-I * (t : ℂ) * (Real.log (Q (m, n)) : ℂ)) =
            (w (m, n) : ℂ) * cexp (2 * π * I * (g (m, n) : ℂ)) := fun m n ↦ by
        simp only [w, S_sh, g]
        congr 1
        · push_cast; ring
        · congr 1; push_cast; field_simp [Real.pi_ne_zero]
      simp_rw [hterm_eq]
      rw [← Finset.sum_subset hsub1]
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← Finset.sum_subset hsub2]
        intro n _ hn_not
        have hQ_gt : 2 * R < Q (m, n) := by
          by_contra h
          exact hn_not (hbox m n (not_lt.mp h)).2
        have h2 : 2 ≤ Q (m, n) / R := (le_div_iff₀ hR_pos).mpr (by linarith)
        simp [w, S_sh, dyadicShell_eq_zero_of_two_le h2]
      · intro m _ hm_not
        exact Finset.sum_eq_zero fun n _ ↦ by
          have hQ_gt : 2 * R < Q (m, n) := by
            by_contra h
            exact hm_not (hbox m n (not_lt.mp h)).1
          have h2 : 2 ≤ Q (m, n) / R := (le_div_iff₀ hR_pos).mpr (by linarith)
          simp [w, S_sh, dyadicShell_eq_zero_of_two_le h2]
    rw [hS_eq]
    have hbox_vdc := hvdC a c_y r (Real.sqrt R) lam B_w hr_ge1 hr_cbox hlam_pos hlam_le
      (by dsimp only [B_w]; positivity) w g U hU_open hU_conv hBU hw_cd hw_supp hw_bd hg_cd
      hg_d2 hg_det hg_dj M₁' M₂' N₁' N₂' hM₁' hM₂' hN₁' hN₂'
    refine hbox_vdc.trans ?_
    have hr_sq : r ^ 2 * lam = (2 * δ_box) ^ 2 * |t| := by
      simp only [r, r₀, lam]
      rw [mul_pow, mul_pow, Real.sq_sqrt hR_pos.le]
      field_simp [hR_pos.ne']
    have hr_eq : r = (2 * δ_box) * Real.sqrt R := by simp [r, r₀]; ring
    have hlam_inv : 1 / lam = R / |t| := by simp only [lam]; rw [one_div_div]
    rw [hr_sq, hr_eq, hlam_inv]
    have h_lin : (2 * δ_box) ^ 2 * |t| + 2 * δ_box * Real.sqrt R + R / |t| ≤
        ((2 * δ_box) ^ 2 + 2 * δ_box + 1) * (|t| + Real.sqrt R + R / |t|) := by
      have hnn1 : 0 ≤ (2 * δ_box) ^ 2 := by positivity
      have hnn2 : 0 ≤ 2 * δ_box := by positivity
      have hnn3 : 0 ≤ R / |t| := by positivity
      have hnn4 : 0 ≤ |t| := abs_nonneg t
      have hnn5 : 0 ≤ Real.sqrt R := Real.sqrt_nonneg R
      nlinarith only [hnn1, hnn2, hnn3, hnn4, hnn5]
    calc C_bd * B_w * ((2 * δ_box) ^ 2 * |t| + 2 * δ_box * Real.sqrt R + R / |t|)
        ≤ C_bd * B_w * (((2 * δ_box) ^ 2 + 2 * δ_box + 1) * (|t| + Real.sqrt R + R / |t|)) :=
          mul_le_mul_of_nonneg_left h_lin (by dsimp only [B_w]; positivity)
      _ = _ := by dsimp only [B_w]; ring
  · have hzero : ∀ m n : ℤ,
        (dyadicShell (Q (m, n) / R) * smoothBump ((m : ℝ) / r₀ - i) *
          smoothBump ((n : ℝ) / r₀ - j) : ℂ) *
          cexp (-I * (t : ℂ) * (Real.log (Q (m, n)) : ℂ)) = 0 := fun m n ↦ by
      by_cases hmem : ((m : ℝ), (n : ℝ)) ∈ Box
      · rcases not_and_or.mp (fun h ↦ hnonempty ⟨_, hmem, h⟩) with h1 | h2
        · have hle : Q (m, n) / R ≤ 1 / 2 := (div_le_iff₀ hR_pos).mpr (by linarith [not_lt.mp h1])
          simp [dyadicShell_eq_zero_of_le_half hle]
        · have hge : 2 ≤ Q (m, n) / R := (le_div_iff₀ hR_pos).mpr (by linarith [not_lt.mp h2])
          simp [dyadicShell_eq_zero_of_two_le hge]
      · have har : a + r = ((i : ℝ) + 1) * r₀ := by dsimp only [a, r]; ring
        have hcr : c_y + r = ((j : ℝ) + 1) * r₀ := by dsimp only [c_y, r]; ring
        rcases (show (m : ℝ) ∉ Icc a (a + r) ∨ (n : ℝ) ∉ Icc c_y (c_y + r) by
          by_contra h; push Not at h; exact hmem ⟨h.1, h.2⟩) with hx | hy
        · rcases (show (m : ℝ) / r₀ - i ≤ -1 ∨ 1 ≤ (m : ℝ) / r₀ - i by
            by_contra h; push Not at h
            exact hx ⟨((lt_div_iff₀ hr₀_pos).mp (by linarith [h.1])).le,
              by rw [har]; exact ((div_lt_iff₀ hr₀_pos).mp (by linarith [h.2])).le⟩) with hle | hge
          · simp [smoothBump_eq_zero_of_le hle]
          · simp [smoothBump_eq_zero_of_ge hge]
        · rcases (show (n : ℝ) / r₀ - j ≤ -1 ∨ 1 ≤ (n : ℝ) / r₀ - j by
            by_contra h; push Not at h
            exact hy ⟨((lt_div_iff₀ hr₀_pos).mp (by linarith [h.1])).le,
              by rw [hcr]; exact ((div_lt_iff₀ hr₀_pos).mp (by linarith [h.2])).le⟩) with hle | hge
          · simp [smoothBump_eq_zero_of_le hle]
          · simp [smoothBump_eq_zero_of_ge hge]
    rw [Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun n _ ↦ hzero m n, norm_zero]
    positivity

/-- **Dyadically smoothed binary quadratic form logarithmic-phase bound**: for `ℝ`-linearly
independent `ω₁, ω₂ : ℂ` and `z₀ : ℂ`, there exist constants `C > 0` and `T₀ ≥ 1` such that for
all `|t| ≥ T₀` and all `R ≥ 1`,
`‖∑ m, ∑ n, dyadicShell (‖m ω₁ + n ω₂ + z₀‖² / R) · ‖m ω₁ + n ω₂ + z₀‖^{-2it}‖ ≤
  C (|t| + √R + R / |t|)`. -/
theorem norm_binaryQuadForm_dyadic_log_expSum_le
    {ω₁ ω₂ z₀ : ℂ} (hlin : LinearIndependent ℝ ![ω₁, ω₂]) :
    ∃ C T₀ : ℝ, 0 < C ∧ 1 ≤ T₀ ∧
      ∀ (t R : ℝ), T₀ ≤ |t| → 1 ≤ R →
        ∀ M₁ M₂ N₁ N₂ : ℤ,
          (∀ m n : ℤ, ‖(m : ℝ) • ω₁ + (n : ℝ) • ω₂ + z₀‖ ^ 2 ≤ 2 * R →
            m ∈ Finset.Icc M₁ M₂ ∧ n ∈ Finset.Icc N₁ N₂) →
          ‖∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁ N₂,
              (dyadicShell (‖(m : ℝ) • ω₁ + (n : ℝ) • ω₂ + z₀‖ ^ 2 / R) : ℂ) *
                cexp (-I * (t : ℂ) *
                  (Real.log (‖(m : ℝ) • ω₁ + (n : ℝ) • ω₂ + z₀‖ ^ 2) : ℂ))‖ ≤
            C * (|t| + Real.sqrt R + R / |t|) := by
  let Δ : ℝ := ω₁.re * ω₂.im - ω₁.im * ω₂.re
  have hΔ : Δ ≠ 0 := det_ne_zero_of_linearIndependent hlin
  let A : ℝ := ‖ω₁‖ ^ 2
  let B : ℝ := ω₁.re * ω₂.re + ω₁.im * ω₂.im
  let C_q : ℝ := ‖ω₂‖ ^ 2
  let Q₀ : ℝ × ℝ → ℝ := fun u ↦ A * u.1 ^ 2 + 2 * B * u.1 * u.2 + C_q * u.2 ^ 2
  have hΔ_id : A * C_q - B ^ 2 = Δ ^ 2 := by
    simp only [A, B, C_q, Δ]
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    ring
  have hQ₀_eq : ∀ u : ℝ × ℝ, ‖u.1 • ω₁ + u.2 • ω₂‖ ^ 2 = Q₀ u := fun u ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Q₀, A, B, C_q, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    ring
  obtain ⟨κ, hκ, hlb⟩ := exists_lower_bound_binaryQuadForm_linear hlin
  have hQ₀_lb : ∀ u : ℝ × ℝ, κ * (u.1 ^ 2 + u.2 ^ 2) ≤ Q₀ u := fun u ↦ by
    rw [← hQ₀_eq]; exact hlb u.1 u.2
  let p_c : ℝ × ℝ :=
    (((-z₀.re) * ω₂.im - (-z₀.im) * ω₂.re) / Δ,
      (ω₁.re * (-z₀.im) - ω₁.im * (-z₀.re)) / Δ)
  have hpc_zero : p_c.1 • ω₁ + p_c.2 • ω₂ + z₀ = 0 := by
    apply Complex.ext
    · simp only [p_c, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re]
      field_simp [hΔ]; ring
    · simp only [p_c, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im]
      field_simp [hΔ]; ring
  have hQ_trans : ∀ p : ℝ × ℝ, ‖p.1 • ω₁ + p.2 • ω₂ + z₀‖ ^ 2 = Q₀ (p - p_c) := fun p ↦ by
    have heq : p.1 • ω₁ + p.2 • ω₂ + z₀ = (p.1 - p_c.1) • ω₁ + (p.2 - p_c.2) • ω₂ := by
      calc p.1 • ω₁ + p.2 • ω₂ + z₀
          = (p.1 • ω₁ + p.2 • ω₂ + z₀) - (p_c.1 • ω₁ + p_c.2 • ω₂ + z₀) := by
            rw [hpc_zero, sub_zero]
        _ = (p.1 - p_c.1) • ω₁ + (p.2 - p_c.2) • ω₂ := by
            simp only [sub_smul]; abel
    rw [heq]
    exact hQ₀_eq (p - p_c)
  obtain ⟨M_sh, hMsh, hsh_bd⟩ := norm_iteratedFDeriv_dyadicShell_quad_le hκ hQ₀_lb
  obtain ⟨M_log, hMlog, hlog_bd⟩ := norm_iteratedFDeriv_log_quad_le hκ hQ₀_lb
  let c₁ : ℝ := Δ ^ 2 / (256 * π ^ 2)
  let C₁ : ℝ := M_log / (2 * π)
  let C₂ : ℝ := M_log / (2 * π)
  have hc₁ : 0 < c₁ := by positivity
  have hC₁ : 0 < C₁ := by positivity
  have hC₂ : 0 < C₂ := by positivity
  obtain ⟨C_bd, hC_bd, hvdC⟩ := norm_sum_exp_le_twoDim_secondDeriv hc₁ hC₁ hC₂
  let c_min : ℝ := c₁ / (2 * C₁)
  let c_box : ℝ := min (1 / 2) (c_min / (24 * C₂))
  let δ_box : ℝ := min (c_box / 2) (1 / (64 * (‖ω₁‖ + ‖ω₂‖ + 1)))
  have hδ_pos : 0 < δ_box := by positivity
  have hδ_cbox : 2 * δ_box ≤ c_box := by
    have : δ_box ≤ c_box / 2 := min_le_left _ _
    linarith
  have hδ_norm : δ_box ≤ 1 / (64 * (‖ω₁‖ + ‖ω₂‖ + 1)) := min_le_right _ _
  let B_w : ℝ := 8 * M_sh * 241920
  let K_max : ℕ := Nat.ceil ((Real.sqrt (2 / κ) + ‖p_c‖) / δ_box) + 2
  let T₀ : ℝ := max 1 (1 / (2 * δ_box)) ^ 2
  let N_triv : ℝ := 2 * ((Real.sqrt 2 + ‖z₀‖) / Real.sqrt κ + 2)
  let C_triv : ℝ := N_triv ^ 2
  let C_box : ℝ := C_bd * B_w * ((2 * δ_box) ^ 2 + 2 * δ_box + 1)
  let C : ℝ := max (C_triv * T₀) ((2 * (K_max : ℝ) + 1) ^ 2 * C_box) + 1
  have hT₀_ge1 : 1 ≤ T₀ := one_le_pow₀ (le_max_left 1 _)
  refine ⟨C, T₀, by positivity, hT₀_ge1, ?_⟩
  intro t R ht_ge hR1 M₁ M₂ N₁ N₂ hbox
  have ht_pos : 0 < |t| := lt_of_lt_of_le (by positivity) ht_ge
  have hR_pos : 0 < R := by linarith
  have hsqrtR : 1 ≤ Real.sqrt R := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hR1
  have hsqrtR_pos : 0 < Real.sqrt R := by linarith
  let Q : ℝ × ℝ → ℝ := fun p ↦ ‖p.1 • ω₁ + p.2 • ω₂ + z₀‖ ^ 2
  let F_term : ℤ × ℤ → ℂ := fun p ↦
    (dyadicShell (Q (p.1, p.2) / R) : ℂ) *
      cexp (-I * (t : ℂ) * (Real.log (Q (p.1, p.2)) : ℂ))
  have htriv_bound :
      ‖∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁ N₂, F_term (m, n)‖ ≤ C_triv * R := by
    let B_lat : ℝ := Real.sqrt (2 * R) + ‖z₀‖
    let N_lat : ℤ := Int.ceil (B_lat / Real.sqrt κ)
    let S_supp : Finset (ℤ × ℤ) :=
      (Finset.Icc (-N_lat) N_lat ×ˢ Finset.Icc (-N_lat) N_lat).filter fun p ↦
        Q (p.1, p.2) ≤ 2 * R
    have hsub :
        ∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁ N₂, F_term (m, n) =
          ∑ p ∈ S_supp, F_term p := by
      rw [← Finset.sum_product]
      refine Finset.sum_bij_ne_zero (fun p _ _ ↦ p) ?_ ?_ ?_ ?_
      · intro p _ hp0
        have hp_le : Q (p.1, p.2) ≤ 2 * R := by
          by_contra h
          push Not at h
          have h2 : 2 ≤ Q (p.1, p.2) / R := (le_div_iff₀ hR_pos).mpr (by linarith)
          exact hp0 (by simp [F_term, dyadicShell_eq_zero_of_two_le h2])
        simp only [S_supp, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        have hnorm_add : ‖(p.1 : ℝ) • ω₁ + (p.2 : ℝ) • ω₂ + z₀‖ ≤ Real.sqrt (2 * R) := by
          rw [← Real.sqrt_sq (norm_nonneg _)]
          exact Real.sqrt_le_sqrt hp_le
        have hnorm_lin : ‖(p.1 : ℝ) • ω₁ + (p.2 : ℝ) • ω₂‖ ≤ B_lat := by
          have htri := norm_sub_le ((p.1 : ℝ) • ω₁ + (p.2 : ℝ) • ω₂ + z₀) z₀
          rw [add_sub_cancel_right] at htri
          exact htri.trans (add_le_add_left hnorm_add _)
        have hsq : κ * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ≤ B_lat ^ 2 :=
          (hlb p.1 p.2).trans (pow_le_pow_left₀ (norm_nonneg _) hnorm_lin 2)
        have h1 : |(p.1 : ℝ)| ≤ (N_lat : ℝ) := by
          have hp1_sq : (p.1 : ℝ) ^ 2 ≤ (B_lat / Real.sqrt κ) ^ 2 := by
            rw [div_pow, Real.sq_sqrt hκ.le, le_div_iff₀ hκ]
            nlinarith [sq_nonneg (p.2 : ℝ)]
          have hp1 : |(p.1 : ℝ)| ≤ B_lat / Real.sqrt κ := by
            rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by positivity : 0 ≤ B_lat / Real.sqrt κ)]
            exact Real.sqrt_le_sqrt hp1_sq
          exact hp1.trans (Int.le_ceil _)
        have h2 : |(p.2 : ℝ)| ≤ (N_lat : ℝ) := by
          have hp2_sq : (p.2 : ℝ) ^ 2 ≤ (B_lat / Real.sqrt κ) ^ 2 := by
            rw [div_pow, Real.sq_sqrt hκ.le, le_div_iff₀ hκ]
            nlinarith [sq_nonneg (p.1 : ℝ)]
          have hp2 : |(p.2 : ℝ)| ≤ B_lat / Real.sqrt κ := by
            rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by positivity : 0 ≤ B_lat / Real.sqrt κ)]
            exact Real.sqrt_le_sqrt hp2_sq
          exact hp2.trans (Int.le_ceil _)
        rcases abs_le.mp h1 with ⟨h1a, h1b⟩
        rcases abs_le.mp h2 with ⟨h2a, h2b⟩
        exact ⟨⟨⟨Int.cast_le.mp (by exact_mod_cast h1a), Int.cast_le.mp h1b⟩,
          ⟨Int.cast_le.mp (by exact_mod_cast h2a), Int.cast_le.mp h2b⟩⟩, hp_le⟩
      · intro a _ _ b _ _ hab; exact hab
      · intro p hp hp0
        simp only [S_supp, Finset.mem_filter] at hp
        have hmem := hbox p.1 p.2 hp.2
        exact ⟨p, Finset.mem_product.mpr hmem, hp0, rfl⟩
      · intro p _ _; rfl
    rw [hsub]
    have hterm_le : ∀ p ∈ S_supp, ‖F_term p‖ ≤ 1 := fun p _ ↦ by
      have hsh : |dyadicShell (Q (p.1, p.2) / R)| ≤ 1 := by
        rw [abs_of_nonneg (dyadicShell_nonneg _)]; exact dyadicShell_le_one _
      have hexp : ‖cexp (-I * (t : ℂ) * (Real.log (Q (p.1, p.2)) : ℂ))‖ = 1 := by
        rw [show -I * (t : ℂ) * (Real.log (Q (p.1, p.2)) : ℂ) =
          ((-t * Real.log (Q (p.1, p.2)) : ℝ) : ℂ) * I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      simp only [F_term, norm_mul, hexp, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact hsh
    have hcard : (S_supp.card : ℝ) ≤ C_triv * R := by
      have hsub1 : S_supp ⊆ Finset.Icc (-N_lat) N_lat ×ˢ Finset.Icc (-N_lat) N_lat :=
        Finset.filter_subset _ _
      have hN_nonneg : 0 ≤ N_lat := Int.ceil_nonneg (by positivity)
      have hcard_le : S_supp.card ≤ (2 * N_lat.toNat + 1) ^ 2 := by
        refine (Finset.card_le_card hsub1).trans ?_
        rw [Finset.card_product, Int.card_Icc]
        have : (N_lat + 1 - -N_lat).toNat = 2 * N_lat.toNat + 1 := by omega
        rw [this, sq]
      have hN_real : (N_lat : ℝ) ≤ (Real.sqrt 2 + ‖z₀‖) / Real.sqrt κ * Real.sqrt R + 1 := by
        have h1 : (N_lat : ℝ) < B_lat / Real.sqrt κ + 1 := Int.ceil_lt_add_one _
        have h2 : B_lat ≤ (Real.sqrt 2 + ‖z₀‖) * Real.sqrt R := by
          simp only [B_lat, Real.sqrt_mul zero_le_two]
          linarith [le_mul_of_one_le_right (norm_nonneg z₀) hsqrtR]
        calc (N_lat : ℝ) ≤ B_lat / Real.sqrt κ + 1 := h1.le
          _ ≤ ((Real.sqrt 2 + ‖z₀‖) * Real.sqrt R) / Real.sqrt κ + 1 := by gcongr
          _ = (Real.sqrt 2 + ‖z₀‖) / Real.sqrt κ * Real.sqrt R + 1 := by ring
      have h2N : (2 * (N_lat.toNat : ℝ) + 1) ≤ N_triv * Real.sqrt R := by
        have hcast : (N_lat.toNat : ℝ) = (N_lat : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hN_nonneg
        rw [hcast]
        calc 2 * (N_lat : ℝ) + 1
            ≤ 2 * ((Real.sqrt 2 + ‖z₀‖) / Real.sqrt κ * Real.sqrt R + 1) + 1 := by gcongr
          _ ≤ 2 * ((Real.sqrt 2 + ‖z₀‖) / Real.sqrt κ + 2) * Real.sqrt R := by
              nlinarith [hsqrtR]
          _ = N_triv * Real.sqrt R := by simp [N_triv]
      calc (S_supp.card : ℝ) ≤ (2 * (N_lat.toNat : ℝ) + 1) ^ 2 := by exact_mod_cast hcard_le
        _ ≤ (N_triv * Real.sqrt R) ^ 2 := pow_le_pow_left₀ (by positivity) h2N 2
        _ = C_triv * R := by rw [mul_pow, Real.sq_sqrt hR_pos.le]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm_le).trans
      (by simpa [Finset.sum_const, nsmul_eq_mul] using hcard))
  by_cases hcond : R < |t| ∨ R < (1 / (2 * δ_box)) ^ 2
  · refine htriv_bound.trans ?_
    rcases hcond with hRt | hR_small
    · calc C_triv * R ≤ C_triv * |t| := by gcongr
        _ ≤ C_triv * T₀ * |t| := mul_le_mul_of_nonneg_right
              (le_mul_of_one_le_right (by positivity) hT₀_ge1) ht_pos.le
        _ ≤ C * (|t| + Real.sqrt R + R / |t|) := by
            have h1 : C_triv * T₀ ≤ C := by
              linarith [le_max_left (C_triv * T₀) ((2 * (K_max : ℝ) + 1) ^ 2 * C_box)]
            have h2 : |t| ≤ |t| + Real.sqrt R + R / |t| := by
              linarith [Real.sqrt_nonneg R, show 0 ≤ R / |t| by positivity]
            exact mul_le_mul h1 h2 ht_pos.le (by positivity)
    · calc C_triv * R ≤ C_triv * T₀ := by
            have : R ≤ T₀ :=
              hR_small.le.trans (pow_le_pow_left₀ (by positivity) (le_max_right 1 _) 2)
            gcongr
        _ ≤ C_triv * T₀ * |t| := le_mul_of_one_le_right (by positivity) (hT₀_ge1.trans ht_ge)
        _ ≤ C * (|t| + Real.sqrt R + R / |t|) := by
            have h1 : C_triv * T₀ ≤ C := by
              linarith [le_max_left (C_triv * T₀) ((2 * (K_max : ℝ) + 1) ^ 2 * C_box)]
            have h2 : |t| ≤ |t| + Real.sqrt R + R / |t| := by
              linarith [Real.sqrt_nonneg R, show 0 ≤ R / |t| by positivity]
            exact mul_le_mul h1 h2 ht_pos.le (by positivity)
  · push Not at hcond
    rcases hcond with ⟨ht_le_R, hR_large⟩
    let r₀ : ℝ := δ_box * Real.sqrt R
    have hr₀_pos : 0 < r₀ := by positivity
    let K_box : ℕ := Nat.ceil ((Real.sqrt (2 / κ) + ‖p_c‖) / δ_box) + 1
    have hK_le_max : (K_box : ℝ) ≤ (K_max : ℝ) := by exact_mod_cast (by omega : K_box ≤ K_max)
    have hK_bound : ∀ p : ℝ × ℝ, Q p ≤ 2 * R →
        |p.1 / r₀| ≤ (K_box : ℝ) ∧ |p.2 / r₀| ≤ (K_box : ℝ) := fun p hp ↦ by
      have hQp : κ * ((p.1 - p_c.1) ^ 2 + (p.2 - p_c.2) ^ 2) ≤ 2 * R := by
        dsimp only [Q] at hp; rw [hQ_trans] at hp; exact (hQ₀_lb (p - p_c)).trans hp
      have hnorm_sub : ‖p - p_c‖ ≤ Real.sqrt (2 / κ) * Real.sqrt R := by
        have h1 : ‖p - p_c‖ ^ 2 ≤ (2 / κ) * R := by
          have hnorm : ‖p - p_c‖ ^ 2 ≤ (p.1 - p_c.1) ^ 2 + (p.2 - p_c.2) ^ 2 := by
            rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
            simp only [Prod.fst_sub, Prod.snd_sub]
            rcases max_cases |p.1 - p_c.1| |p.2 - p_c.2| with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm, sq_abs]
            · linarith [sq_nonneg (p.2 - p_c.2)]
            · linarith [sq_nonneg (p.1 - p_c.1)]
          rw [div_mul_eq_mul_div, le_div_iff₀ hκ]
          linarith [mul_le_mul_of_nonneg_left hnorm hκ.le]
        rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_mul (by positivity : 0 ≤ 2 / κ)]
        exact Real.sqrt_le_sqrt h1
      have hp_norm : ‖p‖ ≤ (Real.sqrt (2 / κ) + ‖p_c‖) * Real.sqrt R := by
        calc ‖p‖ = ‖(p - p_c) + p_c‖ := by simp
          _ ≤ ‖p - p_c‖ + ‖p_c‖ := norm_add_le _ _
          _ ≤ Real.sqrt (2 / κ) * Real.sqrt R + ‖p_c‖ * Real.sqrt R :=
              add_le_add hnorm_sub (le_mul_of_one_le_right (norm_nonneg _) hsqrtR)
          _ = (Real.sqrt (2 / κ) + ‖p_c‖) * Real.sqrt R := by ring
      have hdiv_le : ‖p‖ / r₀ ≤ (K_box : ℝ) := by
        calc ‖p‖ / r₀ ≤ ((Real.sqrt (2 / κ) + ‖p_c‖) * Real.sqrt R) / (δ_box * Real.sqrt R) :=
              div_le_div_of_nonneg_right hp_norm hr₀_pos.le
          _ = (Real.sqrt (2 / κ) + ‖p_c‖) / δ_box := by field_simp [hsqrtR_pos.ne']
          _ ≤ (Nat.ceil ((Real.sqrt (2 / κ) + ‖p_c‖) / δ_box) : ℝ) := Nat.le_ceil _
          _ ≤ (K_box : ℝ) := by simp [K_box]
      simp only [abs_div, abs_of_pos hr₀_pos]
      have hx_le : |p.1| ≤ ‖p‖ := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact le_max_left _ _
      have hy_le : |p.2| ≤ ‖p‖ := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact le_max_right _ _
      exact ⟨(div_le_div_of_nonneg_right hx_le hr₀_pos.le).trans hdiv_le,
        (div_le_div_of_nonneg_right hy_le hr₀_pos.le).trans hdiv_le⟩
    let S_box (i j : ℤ) : ℂ :=
      ∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁ N₂,
        (dyadicShell (Q (m, n) / R) * smoothBump ((m : ℝ) / r₀ - i) *
          smoothBump ((n : ℝ) / r₀ - j) : ℂ) *
          cexp (-I * (t : ℂ) * (Real.log (Q (m, n)) : ℂ))
    have hdecomp :
        ∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁ N₂, F_term (m, n) =
          ∑ i ∈ Finset.Icc (-(K_box : ℤ)) K_box, ∑ j ∈ Finset.Icc (-(K_box : ℤ)) K_box,
            S_box i j := by
      have hterm_eq : ∀ m ∈ Finset.Icc M₁ M₂, ∀ n ∈ Finset.Icc N₁ N₂,
          F_term (m, n) =
            ∑ i ∈ Finset.Icc (-(K_box : ℤ)) K_box, ∑ j ∈ Finset.Icc (-(K_box : ℤ)) K_box,
              (dyadicShell (Q (m, n) / R) * smoothBump ((m : ℝ) / r₀ - i) *
                smoothBump ((n : ℝ) / r₀ - j) : ℂ) *
                cexp (-I * (t : ℂ) * (Real.log (Q (m, n)) : ℂ)) := fun m _ n _ ↦ by
        by_cases hQ : 2 * R ≤ Q (m, n)
        · have h2 : 2 ≤ Q (m, n) / R := (le_div_iff₀ hR_pos).mpr (by linarith)
          simp [F_term, dyadicShell_eq_zero_of_two_le h2]
        · have hQ_lt : Q (m, n) ≤ 2 * R := le_of_not_ge hQ
          have hmn := hK_bound (m, n) hQ_lt
          have hsum_x : ∑ i ∈ Finset.Icc (-(K_box : ℤ)) K_box,
              smoothBump ((m : ℝ) / r₀ - i) = 1 :=
            sum_smoothBump_Icc (-(K_box : ℤ)) K_box (by omega) ((m : ℝ) / r₀)
              (by simpa using (abs_le.mp hmn.1).1) (by simpa using (abs_le.mp hmn.1).2)
          have hsum_y : ∑ j ∈ Finset.Icc (-(K_box : ℤ)) K_box,
              smoothBump ((n : ℝ) / r₀ - j) = 1 :=
            sum_smoothBump_Icc (-(K_box : ℤ)) K_box (by omega) ((n : ℝ) / r₀)
              (by simpa using (abs_le.mp hmn.2).1) (by simpa using (abs_le.mp hmn.2).2)
          have hprod : ∑ i ∈ Finset.Icc (-(K_box : ℤ)) K_box,
              ∑ j ∈ Finset.Icc (-(K_box : ℤ)) K_box,
                smoothBump ((m : ℝ) / r₀ - i) * smoothBump ((n : ℝ) / r₀ - j) = 1 := by
            simp_rw [← Finset.mul_sum, hsum_y, mul_one, hsum_x]
          calc F_term (m, n) = F_term (m, n) * (1 : ℂ) := (mul_one _).symm
            _ = F_term (m, n) * ↑(∑ i ∈ Finset.Icc (-(K_box : ℤ)) K_box,
                  ∑ j ∈ Finset.Icc (-(K_box : ℤ)) K_box,
                    smoothBump ((m : ℝ) / r₀ - i) * smoothBump ((n : ℝ) / r₀ - j)) := by
                rw [hprod, Complex.ofReal_one]
            _ = _ := by
                push_cast
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                simp only [F_term]; ring
      let G : ℤ → ℤ → ℤ → ℤ → ℂ := fun m n i j ↦
        (dyadicShell (Q (m, n) / R) * smoothBump ((m : ℝ) / r₀ - i) *
          smoothBump ((n : ℝ) / r₀ - j) : ℂ) *
          cexp (-I * (t : ℂ) * (Real.log (Q (m, n)) : ℂ))
      calc ∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁ N₂, F_term (m, n)
          = ∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁ N₂,
              ∑ i ∈ Finset.Icc (-(K_box : ℤ)) K_box, ∑ j ∈ Finset.Icc (-(K_box : ℤ)) K_box,
                G m n i j :=
            Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun n hn ↦ hterm_eq m hm n hn
        _ = ∑ m ∈ Finset.Icc M₁ M₂, ∑ i ∈ Finset.Icc (-(K_box : ℤ)) K_box,
              ∑ n ∈ Finset.Icc N₁ N₂, ∑ j ∈ Finset.Icc (-(K_box : ℤ)) K_box, G m n i j :=
            Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm
        _ = ∑ i ∈ Finset.Icc (-(K_box : ℤ)) K_box, ∑ m ∈ Finset.Icc M₁ M₂,
              ∑ n ∈ Finset.Icc N₁ N₂, ∑ j ∈ Finset.Icc (-(K_box : ℤ)) K_box, G m n i j :=
            Finset.sum_comm
        _ = ∑ i ∈ Finset.Icc (-(K_box : ℤ)) K_box, ∑ m ∈ Finset.Icc M₁ M₂,
              ∑ j ∈ Finset.Icc (-(K_box : ℤ)) K_box, ∑ n ∈ Finset.Icc N₁ N₂, G m n i j :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm
        _ = ∑ i ∈ Finset.Icc (-(K_box : ℤ)) K_box, ∑ j ∈ Finset.Icc (-(K_box : ℤ)) K_box,
              S_box i j := Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    have hbox_bound : ∀ i ∈ Finset.Icc (-(K_box : ℤ)) K_box,
        ∀ j ∈ Finset.Icc (-(K_box : ℤ)) K_box,
          ‖S_box i j‖ ≤ C_box * (|t| + Real.sqrt R + R / |t|) := fun i _ j _ ↦
      norm_binaryQuadForm_box_le hΔ hMsh hC_bd hδ_pos hδ_cbox hδ_norm hΔ_id
        hQ_trans hsh_bd hlog_bd hvdC ht_pos hR_pos ht_le_R hR_large i j M₁ M₂ N₁ N₂ hbox
    rw [hdecomp]
    calc ‖∑ i ∈ Finset.Icc (-(K_box : ℤ)) K_box, ∑ j ∈ Finset.Icc (-(K_box : ℤ)) K_box, S_box i j‖
        ≤ ∑ i ∈ Finset.Icc (-(K_box : ℤ)) K_box, ∑ j ∈ Finset.Icc (-(K_box : ℤ)) K_box,
          ‖S_box i j‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
      _ ≤ ∑ _i ∈ Finset.Icc (-(K_box : ℤ)) K_box, ∑ _j ∈ Finset.Icc (-(K_box : ℤ)) K_box,
            C_box * (|t| + Real.sqrt R + R / |t|) :=
          Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hbox_bound i hi j hj
      _ = ((Finset.Icc (-(K_box : ℤ)) K_box).card : ℝ) ^ 2 * (C_box * (|t| + Real.sqrt R +
        R / |t|)) := by
          simp [Finset.sum_const, nsmul_eq_mul, sq]; ring
      _ ≤ (2 * (K_max : ℝ) + 1) ^ 2 * C_box * (|t| + Real.sqrt R + R / |t|) := by
          have hcard : ((Finset.Icc (-(K_box : ℤ)) K_box).card : ℝ) ≤ 2 * (K_max : ℝ) + 1 := by
            rw [Int.card_Icc]
            have : ((K_box : ℤ) + 1 - -(K_box : ℤ)).toNat = 2 * K_box + 1 := by omega
            rw [this]
            push_cast
            linarith [hK_le_max]
          have hsq : ((Finset.Icc (-(K_box : ℤ)) K_box).card : ℝ) ^ 2 ≤ (2 * (K_max : ℝ) + 1) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2
          calc ((Finset.Icc (-(K_box : ℤ)) K_box).card : ℝ) ^ 2 *
                  (C_box * (|t| + Real.sqrt R + R / |t|))
              ≤ (2 * (K_max : ℝ) + 1) ^ 2 * (C_box * (|t| + Real.sqrt R + R / |t|)) := by gcongr
            _ = _ := by ring
      _ ≤ C * (|t| + Real.sqrt R + R / |t|) := by
          have hC : (2 * (K_max : ℝ) + 1) ^ 2 * C_box ≤ C := by
            linarith [le_max_right (C_triv * T₀) ((2 * (K_max : ℝ) + 1) ^ 2 * C_box)]
          gcongr

end PaperLib.ExponentialSum
