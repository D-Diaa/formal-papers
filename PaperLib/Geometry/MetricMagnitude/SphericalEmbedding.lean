module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Geometry.MetricMagnitude.SeparableEmbedding
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Bochner.BochnerTheorem
import TauCeti.Analysis.SpecialFunctions.Integrals.CosinePower
import TauCeti.Analysis.SpecialFunctions.Integrals.HalfLineRational
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Spherical $L_1$-Representation of Positive-Semidefinite Norms (Lévy–Bolker)

This module proves under standard Lean axioms the finite-dimensional Lévy–Bolker spherical
integral representation for positively $1$-homogeneous functions whose negative exponential kernel
is positive semidefinite, together with its consequence that every finite-dimensional real normed
space with positive-semidefinite kernel $(x, y) \mapsto \mathrm{e}^{-\|x - y\|}$ embeds linearly
isometrically into $L_1([0, 1])$.

## Proof overview

Given a continuous, nonnegative, positively $1$-homogeneous function $N \colon \mathbb{R}^d \to
\mathbb{R}$ such that $(x, y) \mapsto \mathrm{e}^{-N(x - y)}$ is positive semidefinite ($d \ge 1$):
1. Bochner's theorem (`TauCeti.bochnerMeasure`) yields a Borel probability measure $\mu$ on
   $\mathbb{R}^d$ satisfying $1 - \mathrm{e}^{-N(u)} = \int_{\mathbb{R}^d}
   (1 - \cos(2\pi \langle u, \xi \rangle))\, d\mu(\xi)$.
2. Integrating against $a \mathrm{e}^{-a s}$ over $s \in (0, \infty)$ via Tonelli's theorem gives
   $\int_{\mathbb{R}^d} \frac{(2\pi \langle u, \xi \rangle)^2}{a^2 +
   (2\pi \langle u, \xi \rangle)^2}\, d\mu(\xi) = \frac{N(u)}{a + N(u)}$ for all $a > 0$,
   providing uniform radial tail control $\int_{\mathbb{R}^d} \min(R(\xi)^2 / M, M)\, d\mu(\xi) \le
   2 \sum_i N(e_i)$ ($R(\xi) = 2\pi \|\xi\|_2$).
3. Integrating over $a \in (0, M)$ gives $N(u) \log((M + N(u)) / N(u)) = \int_{\mathbb{R}^d}
   2\pi |\langle u, \xi \rangle| \arctan(M / (2\pi |\langle u, \xi \rangle|))\, d\mu(\xi)$.
4. Splitting radially at $M_n = \mathrm{e}^{n + 1}$, pushing forward to $S^{d - 1}$, and extracting
   a weak subsequential limit via Prokhorov's theorem (`TauCeti.finite_measure_subseq_limit`)
   yields a finite Borel measure $\sigma$ on $S^{d - 1}$ with
   $N(u) = \int_{S^{d - 1}} |\langle u, \theta \rangle|\, d\sigma(\theta)$.

## Main declarations

* `Metric.exists_sphere_measure_norm_eq_integral_abs_inner`: spherical $L_1$-representation of
  positively $1$-homogeneous functions on `EuclideanSpace ℝ (Fin d)` with positive-semidefinite
  exponential kernel.
* `Metric.nonempty_linearIsometry_L1_of_finiteDimensional_of_posSemidef_exp_neg_norm`: linear
  isometric embeddability into $L_1([0, 1])$ of any finite-dimensional real normed space whose
  kernel $(x, y) \mapsto \mathrm{e}^{-\|x - y\|}$ is positive semidefinite.

## Source correspondence

* Lévy (1937), *Théorie de l'addition des variables aléatoires*, §63; Bolker (1969), *A class of
  convex bodies*, Trans. Amer. Math. Soc. 145, 323–345; Meckes (2013), *Positive definite metric
  spaces*, Positivity 17(3), 733–757.
-/

@[expose] public section

open Filter MeasureTheory Real Set TopologicalSpace
open scoped ComplexOrder ENNReal NNReal Topology

namespace Metric

universe u

/-! ### Real-to-complex positive-semidefinite lift and elementary analytic lemmas -/

private lemma star_mul_ofReal_mul_re (z w : ℂ) (r : ℝ) :
    (star z * (r : ℂ) * w).re = star z.re * r * w.re + star z.im * r * w.im := by
  simp only [RCLike.star_def, star_trivial, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma star_mul_ofReal_mul_im (z w : ℂ) (r : ℝ) :
    (star z * (r : ℂ) * w).im = z.re * r * w.im - z.im * r * w.re := by
  simp only [RCLike.star_def, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma posSemidef_complex_of_real {α : Type*} {K : α → α → ℝ}
    (hK : Matrix.PosSemidef K) :
    Matrix.PosSemidef (fun a b : α ↦ (K a b : ℂ)) := by
  obtain ⟨hsymm, hpos⟩ := TauCeti.posSemidef_iff_finite_sum.mp hK
  refine TauCeti.posSemidef_iff_finite_sum.mpr ⟨fun a b ↦ ?_, fun {ι : Type} _ v z ↦ ?_⟩
  · have hab : K a b = K b a := by simpa using hsymm a b
    simp [hab]
  · have hsum_eq : (∑ i : ι, ∑ j : ι, star (z i) * (K (v i) (v j) : ℂ) * z j) =
        (((∑ i : ι, ∑ j : ι, star ((z i).re) * K (v i) (v j) * (z j).re) +
          ∑ i : ι, ∑ j : ι, star ((z i).im) * K (v i) (v j) * (z j).im : ℝ) : ℂ) := by
      apply Complex.ext
      · simp only [Complex.re_sum, Complex.ofReal_re, star_mul_ofReal_mul_re,
          ← Finset.sum_add_distrib]
      · simp only [Complex.im_sum, Complex.ofReal_im, star_mul_ofReal_mul_im,
          Finset.sum_sub_distrib]
        have hswap : (∑ x : ι, ∑ y : ι, (z x).im * K (v x) (v y) * (z y).re) =
            ∑ x : ι, ∑ y : ι, (z x).re * K (v x) (v y) * (z y).im := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have hk : K (v j) (v i) = K (v i) (v j) := by simpa using hsymm (v j) (v i)
          rw [hk]
          ring
        rw [hswap, sub_self]
    rw [hsum_eq]
    exact (RCLike.ofReal_nonneg (K := ℂ)).mpr
      (add_nonneg (hpos v fun i ↦ (z i).re) (hpos v fun i ↦ (z i).im))

private lemma arctan_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.arctan x := by
  simpa using Real.arctan_mono hx

private lemma arctan_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  let g : ℝ → ℝ := fun t ↦ t - Real.arctan t
  have hderiv : ∀ t : ℝ, HasDerivAt g (1 - 1 / (1 + t ^ 2)) t := fun t ↦
    (hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)
  have hdiff : Differentiable ℝ g := fun t ↦ (hderiv t).differentiableAt
  have hmono : Monotone g := monotone_of_deriv_nonneg hdiff fun t ↦ by
    rw [(hderiv t).deriv]
    have hle : 1 / (1 + t ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
    linarith
  have h0 : g 0 ≤ g x := hmono hx
  simpa [g] using h0

private lemma integral_Ioi_mul_exp_neg_mul_one_sub_exp_neg {a w : ℝ} (ha : 0 < a) (hw : 0 ≤ w) :
    ∫ s in Set.Ioi (0 : ℝ), a * Real.exp (-(a * s)) * (1 - Real.exp (-(w * s))) =
      w / (a + w) := by
  have haw : 0 < a + w := by linarith
  have hint₁ : IntegrableOn (fun s : ℝ ↦ Real.exp (-a * s)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0
  have hint₂ : IntegrableOn (fun s : ℝ ↦ Real.exp (-(a + w) * s)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr haw) 0
  have heq : (fun s : ℝ ↦ a * Real.exp (-(a * s)) * (1 - Real.exp (-(w * s)))) =
      fun s : ℝ ↦ a * Real.exp (-a * s) - a * Real.exp (-(a + w) * s) := by
    ext s
    have hmul : Real.exp (-(a * s)) * Real.exp (-(w * s)) = Real.exp (-(a + w) * s) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      a * Real.exp (-(a * s)) * (1 - Real.exp (-(w * s)))
          = a * Real.exp (-(a * s)) - a * (Real.exp (-(a * s)) * Real.exp (-(w * s))) := by ring
      _ = a * Real.exp (-a * s) - a * Real.exp (-(a + w) * s) := by rw [hmul, ← neg_mul]
  rw [heq, integral_sub (hint₁.const_mul a) (hint₂.const_mul a), integral_const_mul,
    integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr ha) 0,
    integral_exp_mul_Ioi (neg_lt_zero.mpr haw) 0]
  simp only [mul_zero, Real.exp_zero]
  field_simp [ha.ne', haw.ne']
  ring

private lemma integral_Ioi_mul_exp_neg_mul_one_sub_cos {a b : ℝ} (ha : 0 < a) :
    ∫ s in Set.Ioi (0 : ℝ), a * Real.exp (-(a * s)) * (1 - Real.cos (b * s)) =
      b ^ 2 / (a ^ 2 + b ^ 2) := by
  have heq : (fun s : ℝ ↦ a * Real.exp (-(a * s)) * (1 - Real.cos (b * s))) =
      fun s : ℝ ↦ a * (Real.exp (-(s * a)) * (1 - Real.cos (b * s))) := by
    ext s
    rw [mul_comm a s, mul_assoc]
  rw [heq, integral_const_mul, TauCeti.integral_Ioi_exp_neg_mul_mul_one_sub_cos ha b]
  have hpos : 0 < a ^ 2 + b ^ 2 := by positivity
  field_simp [ha.ne', hpos.ne']
  ring

private lemma integral_Ioc_div_add_const {M w : ℝ} (hM : 0 < M) (hw : 0 ≤ w) :
    ∫ a in Set.Ioc (0 : ℝ) M, w / (a + w) = w * Real.log ((M + w) / w) := by
  rcases hw.eq_or_lt with rfl | hw_pos
  · simp
  · rw [← intervalIntegral.integral_of_le hM.le]
    have hderiv : ∀ a ∈ Set.uIcc (0 : ℝ) M,
        HasDerivAt (fun x ↦ w * Real.log (x + w)) (w / (a + w)) a := by
      intro a ha
      rw [Set.uIcc_of_le hM.le] at ha
      have hapos : 0 < a + w := by linarith [ha.1]
      simpa [div_eq_mul_inv] using
        (((hasDerivAt_id a).add_const w).log hapos.ne').const_mul w
    have hcont : ContinuousOn (fun a : ℝ ↦ w / (a + w)) (Set.uIcc 0 M) := by
      rw [Set.uIcc_of_le hM.le]
      exact continuousOn_const.div (continuousOn_id.add continuousOn_const) fun a ha ↦ by
        linarith [ha.1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
      zero_add, ← mul_sub, ← Real.log_div (by positivity) hw_pos.ne']

private lemma integral_Ioc_sq_div_sq_add_sq {M b : ℝ} (hM : 0 < M) :
    ∫ a in Set.Ioc (0 : ℝ) M, b ^ 2 / (a ^ 2 + b ^ 2) = b * Real.arctan (M / b) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · rw [← intervalIntegral.integral_of_le hM.le]
    have hderiv : ∀ a ∈ Set.uIcc (0 : ℝ) M,
        HasDerivAt (fun y ↦ b * Real.arctan (y / b)) (b ^ 2 / (a ^ 2 + b ^ 2)) a :=
      fun a _ ↦ TauCeti.hasDerivAt_mul_arctan_div b a
    have hcont : ContinuousOn (fun a : ℝ ↦ b ^ 2 / (a ^ 2 + b ^ 2)) (Set.uIcc 0 M) :=
      continuousOn_const.div ((continuousOn_id.pow 2).add continuousOn_const) fun a _ ↦ by
        positivity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    simp

private lemma min_sum_sq_one_le_two_sum_sq_div_one_add_sq {d : ℕ} (y : Fin d → ℝ) :
    min (∑ i : Fin d, (y i) ^ 2) 1 ≤ 2 * ∑ i : Fin d, (y i) ^ 2 / (1 + (y i) ^ 2) := by
  by_cases hex : ∃ i : Fin d, 1 ≤ (y i) ^ 2
  · obtain ⟨i₀, hi₀⟩ := hex
    have hterm : (1 / 2 : ℝ) ≤ (y i₀) ^ 2 / (1 + (y i₀) ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have hsum : (1 / 2 : ℝ) ≤ ∑ i : Fin d, (y i) ^ 2 / (1 + (y i) ^ 2) :=
      hterm.trans (Finset.single_le_sum
        (f := fun i : Fin d ↦ (y i) ^ 2 / (1 + (y i) ^ 2))
        (fun i _ ↦ by positivity) (Finset.mem_univ i₀))
    calc
      min (∑ i : Fin d, (y i) ^ 2) 1 ≤ 1 := min_le_right _ _
      _ ≤ 2 * ∑ i : Fin d, (y i) ^ 2 / (1 + (y i) ^ 2) := by linarith
  · push Not at hex
    have hpoint : ∀ i : Fin d, (y i) ^ 2 ≤ 2 * ((y i) ^ 2 / (1 + (y i) ^ 2)) := by
      intro i
      have hden : 0 < 1 + (y i) ^ 2 := by positivity
      have hle2 : 1 + (y i) ^ 2 ≤ 2 := by linarith [hex i]
      rw [← mul_div_assoc, le_div_iff₀ hden]
      nlinarith [sq_nonneg (y i)]
    calc
      min (∑ i : Fin d, (y i) ^ 2) 1 ≤ ∑ i : Fin d, (y i) ^ 2 := min_le_left _ _
      _ ≤ ∑ i : Fin d, 2 * ((y i) ^ 2 / (1 + (y i) ^ 2)) :=
          Finset.sum_le_sum fun i _ ↦ hpoint i
      _ = 2 * ∑ i : Fin d, (y i) ^ 2 / (1 + (y i) ^ 2) := (Finset.mul_sum _ _ _).symm

private lemma arctan_radial_diff_bounds {M R α : ℝ} (hM : 0 < M) (hR : 0 < R)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    0 ≤ α * R * Real.arctan (M / (α * R)) - α * R * Real.arctan (M / R) ∧
      α * R * Real.arctan (M / (α * R)) - α * R * Real.arctan (M / R) ≤
        min (R ^ 2 / M) M := by
  rcases hα0.eq_or_lt with rfl | hα_pos
  · simp only [zero_mul, sub_self, le_refl, true_and]
    exact le_min (by positivity) hM.le
  · have hαR : 0 < α * R := mul_pos hα_pos hR
    have hmono_arg : M / R ≤ M / (α * R) :=
      div_le_div_of_nonneg_left hM.le hαR (mul_le_of_le_one_left hR.le hα1)
    have hnonneg : 0 ≤ α * R * Real.arctan (M / (α * R)) - α * R * Real.arctan (M / R) := by
      rw [← mul_sub]
      exact mul_nonneg hαR.le (sub_nonneg.mpr (Real.arctan_mono hmono_arg))
    refine ⟨hnonneg, le_min ?_ ?_⟩
    · have hinv₁ : Real.arctan (M / (α * R)) = Real.pi / 2 - Real.arctan (α * R / M) := by
        have h1 := Real.arctan_inv_of_pos (div_pos hαR hM)
        rwa [inv_div] at h1
      have hinv₂ : Real.arctan (M / R) = Real.pi / 2 - Real.arctan (R / M) := by
        have h2 := Real.arctan_inv_of_pos (div_pos hR hM)
        rwa [inv_div] at h2
      have hdiff : Real.arctan (M / (α * R)) - Real.arctan (M / R) ≤ R / M := by
        rw [hinv₁, hinv₂]
        have hge0 : 0 ≤ Real.arctan (α * R / M) := arctan_nonneg_of_nonneg (by positivity)
        have hle : Real.arctan (R / M) ≤ R / M := arctan_le_self_of_nonneg (by positivity)
        linarith
      calc
        α * R * Real.arctan (M / (α * R)) - α * R * Real.arctan (M / R)
            = α * R * (Real.arctan (M / (α * R)) - Real.arctan (M / R)) := by ring
        _ ≤ α * R * (R / M) := mul_le_mul_of_nonneg_left hdiff hαR.le
        _ = α * (R ^ 2 / M) := by ring
        _ ≤ 1 * (R ^ 2 / M) := mul_le_mul_of_nonneg_right hα1 (by positivity)
        _ = R ^ 2 / M := one_mul _
    · have hleM : α * R * Real.arctan (M / (α * R)) ≤ M := by
        calc
          α * R * Real.arctan (M / (α * R)) ≤ α * R * (M / (α * R)) :=
            mul_le_mul_of_nonneg_left (arctan_le_self_of_nonneg (by positivity)) hαR.le
          _ = M := mul_div_cancel₀ M hαR.ne'
      have hge0 : 0 ≤ α * R * Real.arctan (M / R) :=
        mul_nonneg hαR.le (arctan_nonneg_of_nonneg (by positivity))
      linarith

private lemma tendsto_div_mul_log_exp_add {w : ℝ} (hw : 0 ≤ w) :
    Tendsto (fun n : ℕ ↦
      ((n : ℝ) + 1)⁻¹ * (w * Real.log ((Real.exp ((n : ℝ) + 1) + w) / w))) atTop (𝓝 w) := by
  rcases hw.eq_or_lt with rfl | hw_pos
  · simp
  · have hL_top : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hexp_zero : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) + 1))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hL_top
    have hlog_lim : Tendsto (fun n : ℕ ↦ Real.log (w⁻¹ + Real.exp (-((n : ℝ) + 1))))
        atTop (𝓝 (Real.log (w⁻¹ + 0))) :=
      ((Real.continuousAt_log (by positivity)).tendsto).comp
        (tendsto_const_nhds.add hexp_zero)
    have hinv_zero : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hL_top
    have hprod_zero : Tendsto (fun n : ℕ ↦
        ((n : ℝ) + 1)⁻¹ * Real.log (w⁻¹ + Real.exp (-((n : ℝ) + 1)))) atTop (𝓝 0) := by
      simpa using hinv_zero.mul hlog_lim
    have hcomb : Tendsto (fun n : ℕ ↦
        w * (1 + ((n : ℝ) + 1)⁻¹ * Real.log (w⁻¹ + Real.exp (-((n : ℝ) + 1))))) atTop (𝓝 w) := by
      simpa using (tendsto_const_nhds (x := w)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).add hprod_zero)
    refine hcomb.congr fun n ↦ ?_
    set L : ℝ := (n : ℝ) + 1
    have hL_pos : 0 < L := by positivity
    have hfactor : (Real.exp L + w) / w = Real.exp L * (w⁻¹ + Real.exp (-L)) := by
      rw [div_eq_iff hw_pos.ne']
      have hexp : Real.exp L * Real.exp (-L) = 1 := by rw [← Real.exp_add, add_neg_cancel, exp_zero]
      have hwinv : w⁻¹ * w = 1 := inv_mul_cancel₀ hw_pos.ne'
      calc
        Real.exp L + w = Real.exp L * (w⁻¹ * w) + (Real.exp L * Real.exp (-L)) * w := by
          rw [hwinv, hexp, mul_one, one_mul]
        _ = Real.exp L * (w⁻¹ + Real.exp (-L)) * w := by ring
    have hpos₂ : 0 < w⁻¹ + Real.exp (-L) := by positivity
    rw [hfactor, Real.log_mul (Real.exp_pos L).ne' hpos₂.ne', Real.log_exp]
    field_simp [hL_pos.ne']

/-! ### Bochner representation and Lorentzian / arctan identities on `EuclideanSpace ℝ (Fin d)` -/

private lemma fourierAtom_re_eq_cos {d : ℕ} (u ξ : EuclideanSpace ℝ (Fin d)) :
    (TauCeti.fourierAtom u ξ).re = Real.cos (2 * Real.pi * inner ℝ u ξ) := by
  rw [TauCeti.fourierAtom_apply, real_inner_comm]
  have hexp : (-2 * (Real.pi : ℂ) * Complex.I * (inner ℝ u ξ : ℂ)) =
      ((-(2 * Real.pi * inner ℝ u ξ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.exp_ofReal_mul_I_re]
  exact Real.cos_neg _

private lemma bochner_one_sub_exp_eq_integral_one_sub_cos {d : ℕ}
    {N : EuclideanSpace ℝ (Fin d) → ℝ}
    (hN_cont : Continuous N) (hN_smul : ∀ (r : ℝ) (u : EuclideanSpace ℝ (Fin d)),
      N (r • u) = |r| * N u)
    (hN_pd : Matrix.PosSemidef (fun x y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-N (x - y)))) :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure μ ∧
      ∀ u : EuclideanSpace ℝ (Fin d),
        1 - Real.exp (-N u) = ∫ ξ, (1 - Real.cos (2 * Real.pi * inner ℝ u ξ)) ∂μ := by
  let F : EuclideanSpace ℝ (Fin d) → ℂ := fun u ↦ (Real.exp (-N u) : ℂ)
  have hF_cont : Continuous F :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp hN_cont.neg)
  have hF_pd : TauCeti.IsPositiveDefiniteSub F :=
    TauCeti.isPositiveDefiniteSub_iff_posSemidef.mpr (posSemidef_complex_of_real hN_pd)
  have hN0 : N 0 = 0 := by simpa using hN_smul 0 0
  have hF0 : F 0 = 1 := by simp [F, hN0]
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := TauCeti.bochnerMeasure F
  have hprob : IsProbabilityMeasure μ :=
    TauCeti.isProbabilityMeasure_bochnerMeasure hF_cont hF_pd hF0
  refine ⟨μ, hprob, fun u ↦ ?_⟩
  have hrep := TauCeti.integral_fourierAtom_bochnerMeasure hF_cont hF_pd u
  have hint_atom : Integrable (fun ξ ↦ TauCeti.fourierAtom u ξ) μ :=
    TauCeti.integrable_fourierAtom μ u
  have hre : ∫ ξ, (TauCeti.fourierAtom u ξ).re ∂μ = Real.exp (-N u) := by
    have h1 : (∫ ξ, TauCeti.fourierAtom u ξ ∂μ).re = (F u).re := congrArg Complex.re hrep
    have hcomm : (∫ ξ, TauCeti.fourierAtom u ξ ∂μ).re =
        ∫ ξ, (TauCeti.fourierAtom u ξ).re ∂μ :=
      (Complex.reCLM.integral_comp_comm hint_atom).symm
    have hFu : (F u).re = Real.exp (-N u) := Complex.ofReal_re _
    rw [hcomm, hFu] at h1
    exact h1
  have hcos_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      Real.cos (2 * Real.pi * inner ℝ u ξ)) μ :=
    hint_atom.re.congr (ae_of_all _ fun ξ ↦ fourierAtom_re_eq_cos u ξ)
  calc
    1 - Real.exp (-N u) = (∫ _ : EuclideanSpace ℝ (Fin d), (1 : ℝ) ∂μ) -
        ∫ ξ, Real.cos (2 * Real.pi * inner ℝ u ξ) ∂μ := by
      rw [integral_const, probReal_univ, one_smul, ← hre]
      congr 1
      exact integral_congr_ae (ae_of_all _ fun ξ ↦ fourierAtom_re_eq_cos u ξ)
    _ = ∫ ξ, (1 - Real.cos (2 * Real.pi * inner ℝ u ξ)) ∂μ :=
      (integral_sub (integrable_const 1) hcos_int).symm

private lemma integral_lorentzian_eq {d : ℕ}
    {N : EuclideanSpace ℝ (Fin d) → ℝ}
    (hN_nonneg : ∀ u, 0 ≤ N u)
    (hN_smul : ∀ (r : ℝ) (u : EuclideanSpace ℝ (Fin d)), N (r • u) = |r| * N u)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ_rep : ∀ u : EuclideanSpace ℝ (Fin d),
      1 - Real.exp (-N u) = ∫ ξ, (1 - Real.cos (2 * Real.pi * inner ℝ u ξ)) ∂μ)
    {a : ℝ} (ha : 0 < a) (u : EuclideanSpace ℝ (Fin d)) :
    ∫ ξ, (2 * Real.pi * inner ℝ u ξ) ^ 2 / (a ^ 2 + (2 * Real.pi * inner ℝ u ξ) ^ 2) ∂μ =
      N u / (a + N u) := by
  let μ_s : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let K : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s ξ ↦
    a * Real.exp (-(a * s)) * (1 - Real.cos (2 * Real.pi * inner ℝ u ξ * s))
  have hK_meas : Measurable (Function.uncurry K) := by
    change Measurable fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      a * Real.exp (-(a * p.1)) * (1 - Real.cos (2 * Real.pi * inner ℝ u p.2 * p.1))
    fun_prop
  have hswap : ∫⁻ s, (∫⁻ ξ, ENNReal.ofReal (K s ξ) ∂μ) ∂μ_s =
      ∫⁻ ξ, (∫⁻ s, ENNReal.ofReal (K s ξ) ∂μ_s) ∂μ :=
    lintegral_lintegral_swap hK_meas.ennreal_ofReal.aemeasurable
  have hlhs : ∫⁻ s, (∫⁻ ξ, ENNReal.ofReal (K s ξ) ∂μ) ∂μ_s =
      ENNReal.ofReal (N u / (a + N u)) := by
    have dinner : ∀ s : ℝ, 0 < s →
        ∫⁻ ξ, ENNReal.ofReal (K s ξ) ∂μ =
          ENNReal.ofReal (a * Real.exp (-(a * s)) * (1 - Real.exp (-(N u * s)))) := by
      intro s hs
      have hc_nonneg : 0 ≤ a * Real.exp (-(a * s)) := by positivity
      have hcos_nonneg : ∀ ξ, 0 ≤ 1 - Real.cos (2 * Real.pi * inner ℝ (s • u) ξ) :=
        fun ξ ↦ sub_nonneg.mpr (Real.cos_le_one _)
      have hcos_int : Integrable (fun ξ ↦ 1 - Real.cos (2 * Real.pi * inner ℝ (s • u) ξ)) μ := by
        refine (integrable_const (2 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun ξ ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (hcos_nonneg ξ)]
        linarith [Real.neg_one_le_cos (2 * Real.pi * inner ℝ (s • u) ξ)]
      have hK_eq : ∀ ξ, K s ξ =
          a * Real.exp (-(a * s)) * (1 - Real.cos (2 * Real.pi * inner ℝ (s • u) ξ)) := by
        intro ξ
        simp only [K, inner_smul_left, RCLike.conj_to_real]
        ring_nf
      simp_rw [hK_eq]
      rw [← ofReal_integral_eq_lintegral_ofReal (hcos_int.const_mul _)
        (ae_of_all _ fun ξ ↦ mul_nonneg hc_nonneg (hcos_nonneg ξ)),
        integral_const_mul, ← hμ_rep (s • u), hN_smul s u, abs_of_pos hs]
      ring_nf
    have hae : (fun s ↦ ∫⁻ ξ, ENNReal.ofReal (K s ξ) ∂μ) =ᵐ[μ_s]
        fun s ↦ ENNReal.ofReal (a * Real.exp (-(a * s)) * (1 - Real.exp (-(N u * s)))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact dinner s hs
    rw [lintegral_congr_ae hae]
    have hint_s : IntegrableOn
        (fun s : ℝ ↦ a * Real.exp (-(a * s)) * (1 - Real.exp (-(N u * s)))) (Set.Ioi 0) := by
      have hexp : IntegrableOn (fun s : ℝ ↦ a * Real.exp (-a * s)) (Set.Ioi 0) :=
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).const_mul a
      refine hexp.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := hs
      have h1 : 0 ≤ 1 - Real.exp (-(N u * s)) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hN_nonneg u]))
      have h2 : 1 - Real.exp (-(N u * s)) ≤ 1 := by linarith [Real.exp_pos (-(N u * s))]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) h1), neg_mul]
      exact mul_le_of_le_one_right (by positivity) h2
    have hnonneg_s : ∀ᵐ s ∂μ_s, 0 ≤ a * Real.exp (-(a * s)) * (1 - Real.exp (-(N u * s))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := hs
      exact mul_nonneg (by positivity)
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hN_nonneg u])))
    rw [← ofReal_integral_eq_lintegral_ofReal hint_s hnonneg_s,
      integral_Ioi_mul_exp_neg_mul_one_sub_exp_neg ha (hN_nonneg u)]
  have hrhs : ∫⁻ ξ, (∫⁻ s, ENNReal.ofReal (K s ξ) ∂μ_s) ∂μ =
      ENNReal.ofReal (∫ ξ, (2 * Real.pi * inner ℝ u ξ) ^ 2 /
        (a ^ 2 + (2 * Real.pi * inner ℝ u ξ) ^ 2) ∂μ) := by
    have dinner : ∀ ξ : EuclideanSpace ℝ (Fin d),
        ∫⁻ s, ENNReal.ofReal (K s ξ) ∂μ_s =
          ENNReal.ofReal ((2 * Real.pi * inner ℝ u ξ) ^ 2 /
            (a ^ 2 + (2 * Real.pi * inner ℝ u ξ) ^ 2)) := by
      intro ξ
      let b : ℝ := 2 * Real.pi * inner ℝ u ξ
      have hint_b : IntegrableOn (fun s : ℝ ↦ K s ξ) (Set.Ioi 0) := by
        have hexp : IntegrableOn (fun s : ℝ ↦ (2 * a) * Real.exp (-a * s)) (Set.Ioi 0) :=
          (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).const_mul (2 * a)
        refine hexp.mono' (by fun_prop) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
        have h1 : 0 ≤ 1 - Real.cos (b * s) := sub_nonneg.mpr (Real.cos_le_one _)
        have h2 : 1 - Real.cos (b * s) ≤ 2 := by linarith [Real.neg_one_le_cos (b * s)]
        change ‖a * Real.exp (-(a * s)) * (1 - Real.cos (b * s))‖ ≤ 2 * a * Real.exp (-a * s)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) h1)]
        calc
          a * Real.exp (-(a * s)) * (1 - Real.cos (b * s))
              ≤ a * Real.exp (-(a * s)) * 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = 2 * a * Real.exp (-a * s) := by rw [neg_mul]; ring
      have hnonneg_b : ∀ᵐ s ∂μ_s, 0 ≤ K s ξ :=
        ae_of_all _ fun s ↦ mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one _))
      rw [← ofReal_integral_eq_lintegral_ofReal hint_b hnonneg_b]
      exact congrArg ENNReal.ofReal (integral_Ioi_mul_exp_neg_mul_one_sub_cos ha)
    simp_rw [dinner]
    have hmeas_lor : Measurable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        (2 * Real.pi * inner ℝ u ξ) ^ 2 / (a ^ 2 + (2 * Real.pi * inner ℝ u ξ) ^ 2)) :=
      Measurable.div (by fun_prop) (by fun_prop)
    have hint_lor : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        (2 * Real.pi * inner ℝ u ξ) ^ 2 / (a ^ 2 + (2 * Real.pi * inner ℝ u ξ) ^ 2)) μ := by
      refine (integrable_const (1 : ℝ)).mono' hmeas_lor.aestronglyMeasurable
        (ae_of_all _ fun ξ ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_one (by positivity)]
      linarith [sq_pos_of_pos ha]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_lor (ae_of_all _ fun _ ↦ by positivity)]
  rw [hlhs, hrhs] at hswap
  have h1 := congrArg ENNReal.toReal hswap
  have hnn1 : 0 ≤ N u / (a + N u) := div_nonneg (hN_nonneg u) (by linarith [hN_nonneg u])
  have hnn2 : 0 ≤ ∫ ξ, (2 * Real.pi * inner ℝ u ξ) ^ 2 /
      (a ^ 2 + (2 * Real.pi * inner ℝ u ξ) ^ 2) ∂μ :=
    integral_nonneg fun _ ↦ by positivity
  rwa [ENNReal.toReal_ofReal hnn1, ENNReal.toReal_ofReal hnn2, eq_comm] at h1

private lemma integral_min_radial_le {d : ℕ}
    {N : EuclideanSpace ℝ (Fin d) → ℝ}
    (hN_nonneg : ∀ u, 0 ≤ N u)
    (hN_smul : ∀ (r : ℝ) (u : EuclideanSpace ℝ (Fin d)), N (r • u) = |r| * N u)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ_rep : ∀ u : EuclideanSpace ℝ (Fin d),
      1 - Real.exp (-N u) = ∫ ξ, (1 - Real.cos (2 * Real.pi * inner ℝ u ξ)) ∂μ)
    {M : ℝ} (hM : 0 < M) :
    ∫ ξ, min ((2 * Real.pi * ‖ξ‖) ^ 2 / M) M ∂μ ≤
      2 * ∑ i : Fin d, N (EuclideanSpace.single i 1) := by
  let t : ℝ := M⁻¹
  have ht : 0 < t := inv_pos.mpr hM
  let g : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i ξ ↦
    (2 * Real.pi * inner ℝ (t • EuclideanSpace.single i 1) ξ) ^ 2 /
      (1 + (2 * Real.pi * inner ℝ (t • EuclideanSpace.single i 1) ξ) ^ 2)
  have hg_int : ∀ i : Fin d, Integrable (g i) μ := fun i ↦ by
    have hm : Measurable (g i) := Measurable.div (by fun_prop) (by fun_prop)
    refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_one (by positivity)]
    linarith
  have hg_val : ∀ i : Fin d, ∫ ξ, g i ξ ∂μ ≤ t * N (EuclideanSpace.single i 1) := by
    intro i
    have hlor := integral_lorentzian_eq hN_nonneg hN_smul hμ_rep one_pos
      (t • EuclideanSpace.single i 1)
    simp only [one_pow] at hlor
    change ∫ ξ, g i ξ ∂μ ≤ t * N (EuclideanSpace.single i 1)
    rw [hlor, hN_smul t, abs_of_pos ht]
    exact div_le_self (mul_nonneg ht.le (hN_nonneg _))
      (by linarith [mul_nonneg ht.le (hN_nonneg (EuclideanSpace.single i 1))])
  have hpoint : ∀ ξ : EuclideanSpace ℝ (Fin d),
      min ((2 * Real.pi * ‖ξ‖) ^ 2 / M) M ≤ M * (2 * ∑ i : Fin d, g i ξ) := by
    intro ξ
    let y : Fin d → ℝ := fun i ↦ 2 * Real.pi * inner ℝ (t • EuclideanSpace.single i 1) ξ
    have hsum_sq : ∑ i : Fin d, (y i) ^ 2 = t ^ 2 * (2 * Real.pi * ‖ξ‖) ^ 2 := by
      have hy_eq : ∀ i : Fin d, (y i) ^ 2 = (2 * Real.pi * t) ^ 2 * ‖ξ.ofLp i‖ ^ 2 := by
        intro i
        simp only [y, inner_smul_left, EuclideanSpace.inner_single_left, RCLike.conj_to_real,
          one_mul, Real.norm_eq_abs, sq_abs]
        ring
      simp_rw [hy_eq, ← Finset.mul_sum, ← PiLp.norm_sq_eq_of_L2]
      ring
    have hmin_le := min_sum_sq_one_le_two_sum_sq_div_one_add_sq y
    rw [hsum_sq] at hmin_le
    have hmul := mul_le_mul_of_nonneg_left hmin_le hM.le
    have hmin_scale : M * min (t ^ 2 * (2 * Real.pi * ‖ξ‖) ^ 2) 1 =
        min ((2 * Real.pi * ‖ξ‖) ^ 2 / M) M := by
      rw [mul_min_of_nonneg _ _ hM.le, mul_one]
      congr 1
      dsimp only [t]
      field_simp [hM.ne']
    rwa [hmin_scale] at hmul
  have hmin_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      min ((2 * Real.pi * ‖ξ‖) ^ 2 / M) M) μ := by
    refine (integrable_const M).mono' (by fun_prop) (ae_of_all _ fun ξ ↦ ?_)
    have hnn : 0 ≤ min ((2 * Real.pi * ‖ξ‖) ^ 2 / M) M := le_min (by positivity) hM.le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact min_le_right _ _
  have hsum_int : Integrable (fun ξ ↦ M * (2 * ∑ i : Fin d, g i ξ)) μ :=
    ((integrable_finsetSum Finset.univ fun i _ ↦ hg_int i).const_mul 2).const_mul M
  calc
    ∫ ξ, min ((2 * Real.pi * ‖ξ‖) ^ 2 / M) M ∂μ
        ≤ ∫ ξ, M * (2 * ∑ i : Fin d, g i ξ) ∂μ :=
          integral_mono hmin_int hsum_int hpoint
    _ = M * (2 * ∑ i : Fin d, ∫ ξ, g i ξ ∂μ) := by
          rw [integral_const_mul, integral_const_mul,
            integral_finsetSum Finset.univ fun i _ ↦ hg_int i]
    _ ≤ M * (2 * ∑ i : Fin d, t * N (EuclideanSpace.single i 1)) := by
          gcongr with i
          exact hg_val i
    _ = 2 * ∑ i : Fin d, N (EuclideanSpace.single i 1) := by
          rw [← Finset.mul_sum]
          dsimp only [t]
          field_simp [hM.ne']

private lemma integral_arctan_eq_mul_log {d : ℕ}
    {N : EuclideanSpace ℝ (Fin d) → ℝ}
    (hN_nonneg : ∀ u, 0 ≤ N u)
    (hN_smul : ∀ (r : ℝ) (u : EuclideanSpace ℝ (Fin d)), N (r • u) = |r| * N u)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ_rep : ∀ u : EuclideanSpace ℝ (Fin d),
      1 - Real.exp (-N u) = ∫ ξ, (1 - Real.cos (2 * Real.pi * inner ℝ u ξ)) ∂μ)
    {M : ℝ} (hM : 0 < M) (u : EuclideanSpace ℝ (Fin d)) :
    ∫ ξ, (2 * Real.pi * |inner ℝ u ξ|) *
        Real.arctan (M / (2 * Real.pi * |inner ℝ u ξ|)) ∂μ =
      N u * Real.log ((M + N u) / N u) := by
  let μ_a : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) M)
  let b : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ 2 * Real.pi * |inner ℝ u ξ|
  let L : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun a ξ ↦ (b ξ) ^ 2 / (a ^ 2 + (b ξ) ^ 2)
  have hL_meas : Measurable (Function.uncurry L) :=
    Measurable.div (by
      change Measurable fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ (2 * Real.pi * |inner ℝ u p.2|) ^ 2
      fun_prop) (by
      change Measurable fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        p.1 ^ 2 + (2 * Real.pi * |inner ℝ u p.2|) ^ 2
      fun_prop)
  have hswap : ∫⁻ a, (∫⁻ ξ, ENNReal.ofReal (L a ξ) ∂μ) ∂μ_a =
      ∫⁻ ξ, (∫⁻ a, ENNReal.ofReal (L a ξ) ∂μ_a) ∂μ :=
    lintegral_lintegral_swap hL_meas.ennreal_ofReal.aemeasurable
  have hlhs : ∫⁻ a, (∫⁻ ξ, ENNReal.ofReal (L a ξ) ∂μ) ∂μ_a =
      ENNReal.ofReal (N u * Real.log ((M + N u) / N u)) := by
    have hae : (fun a ↦ ∫⁻ ξ, ENNReal.ofReal (L a ξ) ∂μ) =ᵐ[μ_a]
        fun a ↦ ENNReal.ofReal (N u / (a + N u)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
      have ha_pos : 0 < a := ha.1
      have hL_eq : ∀ ξ, L a ξ =
          (2 * Real.pi * inner ℝ u ξ) ^ 2 / (a ^ 2 + (2 * Real.pi * inner ℝ u ξ) ^ 2) := by
        intro ξ
        simp only [L, b, mul_pow, sq_abs]
      simp_rw [hL_eq]
      have hm_lor : Measurable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          (2 * Real.pi * inner ℝ u ξ) ^ 2 / (a ^ 2 + (2 * Real.pi * inner ℝ u ξ) ^ 2)) :=
        Measurable.div (by fun_prop) (by fun_prop)
      have hint_lor : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          (2 * Real.pi * inner ℝ u ξ) ^ 2 / (a ^ 2 + (2 * Real.pi * inner ℝ u ξ) ^ 2)) μ := by
        refine (integrable_const (1 : ℝ)).mono' hm_lor.aestronglyMeasurable
          (ae_of_all _ fun ξ ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_one (by positivity)]
        linarith [sq_pos_of_pos ha_pos]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_lor (ae_of_all _ fun _ ↦ by positivity),
        integral_lorentzian_eq hN_nonneg hN_smul hμ_rep ha_pos u]
    rw [lintegral_congr_ae hae]
    have hint_a : IntegrableOn (fun a : ℝ ↦ N u / (a + N u)) (Set.Ioc 0 M) := by
      rcases (hN_nonneg u).eq_or_lt with h0 | hpos
      · simp [← h0]
      · have hm_a : Measurable (fun a : ℝ ↦ N u / (a + N u)) :=
          Measurable.div measurable_const (measurable_id.add measurable_const)
        refine (integrableOn_const (C := 1) (hs := measure_Ioc_lt_top.ne)).mono'
          hm_a.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
        have ha_pos : 0 < a := ha.1
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_one (by positivity)]
        linarith
    have hnn_a : ∀ᵐ a ∂μ_a, 0 ≤ N u / (a + N u) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
      exact div_nonneg (hN_nonneg u) (by linarith [ha.1, hN_nonneg u])
    rw [← ofReal_integral_eq_lintegral_ofReal hint_a hnn_a,
      integral_Ioc_div_add_const hM (hN_nonneg u)]
  have hrhs : ∫⁻ ξ, (∫⁻ a, ENNReal.ofReal (L a ξ) ∂μ_a) ∂μ =
      ENNReal.ofReal (∫ ξ, b ξ * Real.arctan (M / b ξ) ∂μ) := by
    have dinner : ∀ ξ : EuclideanSpace ℝ (Fin d),
        ∫⁻ a, ENNReal.ofReal (L a ξ) ∂μ_a = ENNReal.ofReal (b ξ * Real.arctan (M / b ξ)) := by
      intro ξ
      have hm_b : Measurable (fun a : ℝ ↦ L a ξ) :=
        Measurable.div measurable_const ((measurable_id.pow_const 2).add measurable_const)
      have hint_b : IntegrableOn (fun a : ℝ ↦ L a ξ) (Set.Ioc 0 M) := by
        refine (integrableOn_const (C := 1) (hs := measure_Ioc_lt_top.ne)).mono'
          hm_b.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
        have ha_pos : 0 < a := ha.1
        dsimp only [L]
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_one (by positivity)]
        linarith [sq_pos_of_pos ha_pos]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_b (ae_of_all _ fun _ ↦ by positivity),
        integral_Ioc_sq_div_sq_add_sq hM]
    simp_rw [dinner]
    have hb_nonneg : ∀ ξ, 0 ≤ b ξ := fun ξ ↦ mul_nonneg (by positivity) (abs_nonneg _)
    have hatan_le : ∀ ξ, b ξ * Real.arctan (M / b ξ) ≤ M := by
      intro ξ
      rcases (hb_nonneg ξ).eq_or_lt with hb0 | hb_pos
      · simp [← hb0, hM.le]
      · calc
          b ξ * Real.arctan (M / b ξ) ≤ b ξ * (M / b ξ) :=
            mul_le_mul_of_nonneg_left (arctan_le_self_of_nonneg (by positivity)) hb_pos.le
          _ = M := mul_div_cancel₀ M hb_pos.ne'
    have hatan_nn : ∀ ξ, 0 ≤ b ξ * Real.arctan (M / b ξ) := fun ξ ↦
      mul_nonneg (hb_nonneg ξ) (arctan_nonneg_of_nonneg (div_nonneg hM.le (hb_nonneg ξ)))
    have hint_atan : Integrable (fun ξ ↦ b ξ * Real.arctan (M / b ξ)) μ := by
      refine (integrable_const M).mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
      · refine Measurable.aestronglyMeasurable ?_
        have hm : Measurable b := by fun_prop
        exact hm.mul (Real.continuous_arctan.measurable.comp (measurable_const.div hm))
      · rw [Real.norm_eq_abs, abs_of_nonneg (hatan_nn ξ)]
        exact hatan_le ξ
    rw [← ofReal_integral_eq_lintegral_ofReal hint_atan (ae_of_all _ hatan_nn)]
  rw [hlhs, hrhs] at hswap
  have h1 := congrArg ENNReal.toReal hswap
  have hnn1 : 0 ≤ N u * Real.log ((M + N u) / N u) := by
    rcases (hN_nonneg u).eq_or_lt with h0 | hpos
    · simp [← h0]
    · exact mul_nonneg hpos.le (Real.log_nonneg (by rw [le_div_iff₀ hpos]; linarith))
  have hnn2 : 0 ≤ ∫ ξ, b ξ * Real.arctan (M / b ξ) ∂μ :=
    integral_nonneg fun ξ ↦ mul_nonneg (by positivity)
      (arctan_nonneg_of_nonneg (div_nonneg hM.le (by positivity)))
  rwa [ENNReal.toReal_ofReal hnn1, ENNReal.toReal_ofReal hnn2, eq_comm] at h1

/-! ### Radial projection to the sphere and Lévy–Bolker measure extraction -/

private noncomputable def radialProjVec {d : ℕ} (hd : 0 < d)
    (ξ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if ξ = 0 then EuclideanSpace.single ⟨0, hd⟩ 1 else ‖ξ‖⁻¹ • ξ

private lemma radialProjVec_mem_sphere {d : ℕ} (hd : 0 < d)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    radialProjVec hd ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  unfold radialProjVec
  split_ifs with hξ
  · simp
  · simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)]

private noncomputable def radialProjSphere {d : ℕ} (hd : 0 < d)
    (ξ : EuclideanSpace ℝ (Fin d)) : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  ⟨radialProjVec hd ξ, radialProjVec_mem_sphere hd ξ⟩

private lemma measurable_radialProjSphere {d : ℕ} (hd : 0 < d) :
    Measurable (radialProjSphere hd) :=
  (Measurable.ite (MeasurableSet.singleton 0) measurable_const
    ((continuous_norm.measurable.inv).smul measurable_id)).subtype_mk

private noncomputable def radialWeight {d : ℕ} (n : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if ξ = 0 then 0
  else ((n : ℝ) + 1)⁻¹ * (2 * Real.pi * ‖ξ‖) *
    Real.arctan (Real.exp ((n : ℝ) + 1) / (2 * Real.pi * ‖ξ‖))

private lemma measurable_radialWeight {d : ℕ} (n : ℕ) :
    Measurable (radialWeight (d := d) n) := by
  refine Measurable.ite (MeasurableSet.singleton 0) measurable_const ?_
  have hR : Measurable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ 2 * Real.pi * ‖ξ‖) :=
    measurable_const.mul continuous_norm.measurable
  exact (measurable_const.mul hR).mul
    (Real.continuous_arctan.measurable.comp (measurable_const.div hR))

private lemma radialWeight_nonneg {d : ℕ} (n : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ radialWeight n ξ := by
  unfold radialWeight
  split_ifs with hξ
  · exact le_rfl
  · have hR : 0 < 2 * Real.pi * ‖ξ‖ := mul_pos Real.two_pi_pos (norm_pos_iff.mpr hξ)
    exact mul_nonneg (by positivity)
      (arctan_nonneg_of_nonneg (div_nonneg (Real.exp_pos _).le hR.le))

private lemma radialWeight_le {d : ℕ} (n : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    radialWeight n ξ ≤ ((n : ℝ) + 1)⁻¹ * Real.exp ((n : ℝ) + 1) := by
  unfold radialWeight
  split_ifs with hξ
  · positivity
  · have hR : 0 < 2 * Real.pi * ‖ξ‖ := mul_pos Real.two_pi_pos (norm_pos_iff.mpr hξ)
    have hatan : (2 * Real.pi * ‖ξ‖) *
        Real.arctan (Real.exp ((n : ℝ) + 1) / (2 * Real.pi * ‖ξ‖)) ≤ Real.exp ((n : ℝ) + 1) := by
      calc
        (2 * Real.pi * ‖ξ‖) * Real.arctan (Real.exp ((n : ℝ) + 1) / (2 * Real.pi * ‖ξ‖))
            ≤ (2 * Real.pi * ‖ξ‖) * (Real.exp ((n : ℝ) + 1) / (2 * Real.pi * ‖ξ‖)) :=
              mul_le_mul_of_nonneg_left (arctan_le_self_of_nonneg (by positivity)) hR.le
        _ = Real.exp ((n : ℝ) + 1) := mul_div_cancel₀ _ hR.ne'
    calc
      ((n : ℝ) + 1)⁻¹ * (2 * Real.pi * ‖ξ‖) *
          Real.arctan (Real.exp ((n : ℝ) + 1) / (2 * Real.pi * ‖ξ‖))
          = ((n : ℝ) + 1)⁻¹ * ((2 * Real.pi * ‖ξ‖) *
              Real.arctan (Real.exp ((n : ℝ) + 1) / (2 * Real.pi * ‖ξ‖))) := mul_assoc _ _ _
      _ ≤ ((n : ℝ) + 1)⁻¹ * Real.exp ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hatan (by positivity)

private lemma tendsto_sphere_stage_integral {d : ℕ} (hd : 0 < d)
    {N : EuclideanSpace ℝ (Fin d) → ℝ}
    (hN_nonneg : ∀ u, 0 ≤ N u)
    (hN_smul : ∀ (r : ℝ) (u : EuclideanSpace ℝ (Fin d)), N (r • u) = |r| * N u)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ_rep : ∀ u : EuclideanSpace ℝ (Fin d),
      1 - Real.exp (-N u) = ∫ ξ, (1 - Real.cos (2 * Real.pi * inner ℝ u ξ)) ∂μ) :
    let σ_seq : ℕ → Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := fun n ↦
      (μ.withDensity fun ξ ↦ ENNReal.ofReal (radialWeight n ξ)).map (radialProjSphere hd)
    ∀ u : EuclideanSpace ℝ (Fin d),
      Tendsto (fun n ↦ ∫ θ, |inner ℝ u (θ : EuclideanSpace ℝ (Fin d))| ∂σ_seq n)
        atTop (𝓝 (N u)) := by
  intro σ_seq
  have hunit : ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ 1 →
      Tendsto (fun n ↦ ∫ θ, |inner ℝ u (θ : EuclideanSpace ℝ (Fin d))| ∂σ_seq n)
        atTop (𝓝 (N u)) := by
    intro u hu
    let C : ℝ := 2 * ∑ i : Fin d, N (EuclideanSpace.single i 1)
    have hstage_eq : ∀ n : ℕ,
        ∫ θ, |inner ℝ u (θ : EuclideanSpace ℝ (Fin d))| ∂σ_seq n =
          ∫ ξ, radialWeight n ξ * |inner ℝ u (radialProjSphere hd ξ : EuclideanSpace ℝ (Fin d))|
            ∂μ := by
      intro n
      have hW_nn_meas : Measurable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          Real.toNNReal (radialWeight n ξ)) :=
        (measurable_radialWeight (d := d) n).real_toNNReal
      have hdens : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (radialWeight n ξ)) =
          fun ξ ↦ ((Real.toNNReal (radialWeight n ξ)) : ℝ≥0∞) := by
        ext ξ
        simp [ENNReal.ofReal]
      have hcont : Continuous (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          |inner ℝ u (θ : EuclideanSpace ℝ (Fin d))|) := by fun_prop
      dsimp only [σ_seq]
      rw [integral_map (measurable_radialProjSphere hd).aemeasurable hcont.aestronglyMeasurable,
        hdens, integral_withDensity_eq_integral_smul hW_nn_meas]
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      simp [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (radialWeight_nonneg n ξ)]
    have hdiff_le : ∀ n : ℕ,
        |((n : ℝ) + 1)⁻¹ * (N u * Real.log ((Real.exp ((n : ℝ) + 1) + N u) / N u)) -
          ∫ θ, |inner ℝ u (θ : EuclideanSpace ℝ (Fin d))| ∂σ_seq n| ≤
          ((n : ℝ) + 1)⁻¹ * C := by
      intro n
      set L : ℝ := (n : ℝ) + 1
      set M : ℝ := Real.exp L
      have hL_pos : 0 < L := by positivity
      have hL_inv_nn : 0 ≤ L⁻¹ := inv_nonneg.mpr hL_pos.le
      have hM_pos : 0 < M := Real.exp_pos L
      rw [hstage_eq n, ← integral_arctan_eq_mul_log hN_nonneg hN_smul hμ_rep hM_pos u,
        ← integral_const_mul]
      let f₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦
        L⁻¹ * ((2 * Real.pi * |inner ℝ u ξ|) * Real.arctan (M / (2 * Real.pi * |inner ℝ u ξ|)))
      let f₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦
        radialWeight n ξ * |inner ℝ u (radialProjSphere hd ξ : EuclideanSpace ℝ (Fin d))|
      have hf₁_int : Integrable f₁ μ := by
        refine (integrable_const (L⁻¹ * M)).mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
        · have hm : Measurable (fun ξ ↦ 2 * Real.pi * |inner ℝ u ξ|) := by fun_prop
          have hatan : Measurable (fun ξ ↦ Real.arctan (M / (2 * Real.pi * |inner ℝ u ξ|))) :=
            Real.continuous_arctan.measurable.comp (measurable_const.div hm)
          exact (measurable_const.mul (hm.mul hatan)).aestronglyMeasurable
        · dsimp only [f₁]
          set b := 2 * Real.pi * |inner ℝ u ξ|
          have hb0 : 0 ≤ b := by positivity
          have hnn : 0 ≤ L⁻¹ * (b * Real.arctan (M / b)) :=
            mul_nonneg hL_inv_nn (mul_nonneg hb0 (arctan_nonneg_of_nonneg (by positivity)))
          rw [Real.norm_eq_abs, abs_of_nonneg hnn]
          rcases hb0.eq_or_lt with hb_eq | hb_pos
          · simp only [← hb_eq, zero_mul, mul_zero]
            exact mul_nonneg hL_inv_nn hM_pos.le
          · refine mul_le_mul_of_nonneg_left ?_ hL_inv_nn
            calc
              b * Real.arctan (M / b) ≤ b * (M / b) :=
                mul_le_mul_of_nonneg_left (arctan_le_self_of_nonneg (by positivity)) hb_pos.le
              _ = M := mul_div_cancel₀ M hb_pos.ne'
      have hf₂_int : Integrable f₂ μ := by
        refine (integrable_const (L⁻¹ * M)).mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
        · exact ((measurable_radialWeight n).mul
            ((by fun_prop : Continuous fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
              |inner ℝ u (θ : EuclideanSpace ℝ (Fin d))|).measurable.comp
              (measurable_radialProjSphere hd))).aestronglyMeasurable
        · dsimp only [f₂]
          have hθ : |inner ℝ u (radialProjSphere hd ξ : EuclideanSpace ℝ (Fin d))| ≤ 1 := by
            calc
              |inner ℝ u (radialProjSphere hd ξ : EuclideanSpace ℝ (Fin d))|
                  ≤ ‖u‖ * ‖(radialProjSphere hd ξ : EuclideanSpace ℝ (Fin d))‖ :=
                    abs_real_inner_le_norm _ _
              _ = ‖u‖ * 1 := by simp
              _ ≤ 1 := by linarith
          have hnn_f₂ : 0 ≤ radialWeight n ξ *
              |inner ℝ u (radialProjSphere hd ξ : EuclideanSpace ℝ (Fin d))| :=
            mul_nonneg (radialWeight_nonneg n ξ) (abs_nonneg _)
          rw [Real.norm_eq_abs, abs_of_nonneg hnn_f₂]
          exact (mul_le_of_le_one_right (radialWeight_nonneg n ξ) hθ).trans (radialWeight_le n ξ)
      have hpt : ∀ ξ : EuclideanSpace ℝ (Fin d),
          0 ≤ f₁ ξ - f₂ ξ ∧ f₁ ξ - f₂ ξ ≤ L⁻¹ * min ((2 * Real.pi * ‖ξ‖) ^ 2 / M) M := by
        intro ξ
        by_cases hξ : ξ = 0
        · subst hξ
          have hf₁0 : f₁ 0 = 0 := by simp [f₁]
          have hf₂0 : f₂ 0 = 0 := by simp [f₂, radialWeight]
          rw [hf₁0, hf₂0, sub_self]
          exact ⟨le_rfl, mul_nonneg hL_inv_nn (le_min (by positivity) hM_pos.le)⟩
        · set R : ℝ := 2 * Real.pi * ‖ξ‖
          have hR_pos : 0 < R := mul_pos Real.two_pi_pos (norm_pos_iff.mpr hξ)
          set θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := radialProjSphere hd ξ
          have hθ_val : (θ : EuclideanSpace ℝ (Fin d)) = ‖ξ‖⁻¹ • ξ := by
            simp [θ, radialProjSphere, radialProjVec, hξ]
          set α : ℝ := |inner ℝ u (θ : EuclideanSpace ℝ (Fin d))|
          have hα0 : 0 ≤ α := abs_nonneg _
          have hα1 : α ≤ 1 := by
            calc
              α ≤ ‖u‖ * ‖(θ : EuclideanSpace ℝ (Fin d))‖ := abs_real_inner_le_norm _ _
              _ = ‖u‖ * 1 := by simp
              _ ≤ 1 := by linarith
          have hinner_eq : 2 * Real.pi * |inner ℝ u ξ| = α * R := by
            have h1 : inner ℝ u (θ : EuclideanSpace ℝ (Fin d)) = ‖ξ‖⁻¹ * inner ℝ u ξ := by
              rw [hθ_val, inner_smul_right]
            have h2 : α = ‖ξ‖⁻¹ * |inner ℝ u ξ| := by
              dsimp only [α]
              rw [h1, abs_mul, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hξ))]
            rw [h2]
            dsimp only [R]
            field_simp [(norm_ne_zero_iff.mpr hξ)]
          have hf₁_eq : f₁ ξ = L⁻¹ * (α * R * Real.arctan (M / (α * R))) := by
            dsimp only [f₁]
            rw [hinner_eq]
          have hf₂_eq : f₂ ξ = L⁻¹ * (α * R * Real.arctan (M / R)) := by
            have hrw : radialWeight n ξ = L⁻¹ * R * Real.arctan (M / R) := by
              simp [radialWeight, hξ, L, M, R]
            dsimp only [f₂]
            rw [hrw]
            change (L⁻¹ * R * Real.arctan (M / R)) * α = L⁻¹ * (α * R * Real.arctan (M / R))
            ring
          obtain ⟨h0, hle⟩ := arctan_radial_diff_bounds hM_pos hR_pos hα0 hα1
          rw [hf₁_eq, hf₂_eq, ← mul_sub]
          exact ⟨mul_nonneg hL_inv_nn h0, mul_le_mul_of_nonneg_left hle hL_inv_nn⟩
      have hmin_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          L⁻¹ * min ((2 * Real.pi * ‖ξ‖) ^ 2 / M) M) μ := by
        refine (integrable_const (L⁻¹ * M)).mono' (by fun_prop) (ae_of_all _ fun ξ ↦ ?_)
        have hnn : 0 ≤ L⁻¹ * min ((2 * Real.pi * ‖ξ‖) ^ 2 / M) M :=
          mul_nonneg hL_inv_nn (le_min (by positivity) hM_pos.le)
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        exact mul_le_mul_of_nonneg_left (min_le_right _ _) hL_inv_nn
      rw [← integral_sub hf₁_int hf₂_int, abs_of_nonneg (integral_nonneg fun ξ ↦ (hpt ξ).1)]
      calc
        ∫ ξ, f₁ ξ - f₂ ξ ∂μ ≤ ∫ ξ, L⁻¹ * min ((2 * Real.pi * ‖ξ‖) ^ 2 / M) M ∂μ :=
          integral_mono (hf₁_int.sub hf₂_int) hmin_int fun ξ ↦ (hpt ξ).2
        _ = L⁻¹ * ∫ ξ, min ((2 * Real.pi * ‖ξ‖) ^ 2 / M) M ∂μ := integral_const_mul _ _
        _ ≤ L⁻¹ * C :=
          mul_le_mul_of_nonneg_left (integral_min_radial_le hN_nonneg hN_smul hμ_rep hM_pos)
            hL_inv_nn
    have herr_zero : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * C) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const C
    have hdiff_zero : Tendsto (fun n : ℕ ↦
        ((n : ℝ) + 1)⁻¹ * (N u * Real.log ((Real.exp ((n : ℝ) + 1) + N u) / N u)) -
          ∫ θ, |inner ℝ u (θ : EuclideanSpace ℝ (Fin d))| ∂σ_seq n) atTop (𝓝 0) :=
      squeeze_zero_norm hdiff_le herr_zero
    have hmain := tendsto_div_mul_log_exp_add (hN_nonneg u)
    simpa using hmain.sub hdiff_zero
  intro u
  by_cases hu0 : u = 0
  · subst hu0
    have hN0 : N 0 = 0 := by simpa using hN_smul 0 0
    simp [hN0]
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    let u₀ : EuclideanSpace ℝ (Fin d) := ‖u‖⁻¹ • u
    have hu₀_norm : ‖u₀‖ ≤ 1 := by
      simp [u₀, norm_smul, inv_mul_cancel₀ hu_pos.ne']
    have hlim₀ := (hunit u₀ hu₀_norm).const_mul ‖u‖
    have hNu : ‖u‖ * N u₀ = N u := by
      dsimp only [u₀]
      rw [hN_smul, abs_of_pos (inv_pos.mpr hu_pos), ← mul_assoc, mul_inv_cancel₀ hu_pos.ne',
        one_mul]
    rw [hNu] at hlim₀
    refine hlim₀.congr fun n ↦ ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    dsimp only [u₀]
    rw [inner_smul_left, RCLike.conj_to_real, abs_mul, abs_of_pos (inv_pos.mpr hu_pos),
      ← mul_assoc, mul_inv_cancel₀ hu_pos.ne', one_mul]

private lemma tendsto_finset_sum_nat {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Spherical $L_1$-representation of positive-semidefinite norms (Lévy–Bolker)**: for every
$d \in \mathbb{N}$ and every continuous, nonnegative, positively $1$-homogeneous function
$N \colon \mathbb{R}^d \to \mathbb{R}$ whose exponential kernel $(x, y) \mapsto
\mathrm{e}^{-N(x - y)}$ is positive semidefinite, there exists a finite Borel measure $\sigma$ on
the Euclidean unit sphere $S^{d - 1}$ such that $N(u) = \int_{S^{d - 1}} |\langle u, \theta \rangle|
\, d\sigma(\theta)$ for all $u \in \mathbb{R}^d$. -/
theorem exists_sphere_measure_norm_eq_integral_abs_inner {d : ℕ}
    {N : EuclideanSpace ℝ (Fin d) → ℝ}
    (hN_cont : Continuous N)
    (hN_nonneg : ∀ u, 0 ≤ N u)
    (hN_smul : ∀ (r : ℝ) (u : EuclideanSpace ℝ (Fin d)), N (r • u) = |r| * N u)
    (hN_pd : Matrix.PosSemidef (fun x y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-N (x - y)))) :
    ∃ σ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
      IsFiniteMeasure σ ∧
      ∀ u : EuclideanSpace ℝ (Fin d),
        N u = ∫ θ, |inner ℝ u (θ : EuclideanSpace ℝ (Fin d))| ∂σ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨0, inferInstance, fun u ↦ ?_⟩
    have hu : u = 0 := Subsingleton.elim u 0
    subst hu
    have hN0 : N 0 = 0 := by simpa using hN_smul 0 0
    simp [hN0]
  · obtain ⟨μ, hμ_prob, hμ_rep⟩ :=
      bochner_one_sub_exp_eq_integral_one_sub_cos hN_cont hN_smul hN_pd
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
    let σ_seq : ℕ → Measure S := fun n ↦
      (μ.withDensity fun ξ ↦ ENNReal.ofReal (radialWeight n ξ)).map (radialProjSphere hd)
    have hσ_fin : ∀ n : ℕ, IsFiniteMeasure (σ_seq n) := by
      intro n
      have hdens_fin :
          IsFiniteMeasure (μ.withDensity fun ξ : EuclideanSpace ℝ (Fin d) ↦
            ENNReal.ofReal (radialWeight n ξ)) := by
        refine isFiniteMeasure_withDensity ?_
        have hle : ∀ ξ : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (radialWeight n ξ) ≤
            ENNReal.ofReal (((n : ℝ) + 1)⁻¹ * Real.exp ((n : ℝ) + 1)) :=
          fun ξ ↦ ENNReal.ofReal_le_ofReal (radialWeight_le n ξ)
        exact (calc
          ∫⁻ ξ, ENNReal.ofReal (radialWeight n ξ) ∂μ
              ≤ ∫⁻ _, ENNReal.ofReal (((n : ℝ) + 1)⁻¹ * Real.exp ((n : ℝ) + 1)) ∂μ :=
                lintegral_mono hle
          _ < ⊤ := by simp).ne
      exact Measure.isFiniteMeasure_map _ _
    have hlim : ∀ u : EuclideanSpace ℝ (Fin d),
        Tendsto (fun n ↦ ∫ θ : S, |inner ℝ u (θ : EuclideanSpace ℝ (Fin d))| ∂σ_seq n)
          atTop (𝓝 (N u)) :=
      tendsto_sphere_stage_integral hd hN_nonneg hN_smul hμ_rep
    have hsum_lim : Tendsto (fun n : ℕ ↦
        ∑ i : Fin d, ∫ θ : S,
          |inner ℝ (EuclideanSpace.single i 1) (θ : EuclideanSpace ℝ (Fin d))| ∂σ_seq n)
        atTop (𝓝 (∑ i : Fin d, N (EuclideanSpace.single i 1))) :=
      tendsto_finset_sum_nat Finset.univ fun i _ ↦ hlim (EuclideanSpace.single i 1)
    obtain ⟨B, hB⟩ := hsum_lim.bddAbove_range
    let C : ℝ≥0 := Real.toNNReal (max B 0)
    have hmass_le : ∀ n : ℕ, σ_seq n Set.univ ≤ (C : ℝ≥0∞) := by
      intro n
      have := hσ_fin n
      have hpt_one : ∀ θ : S,
          (1 : ℝ) ≤ ∑ i : Fin d,
            |inner ℝ (EuclideanSpace.single i 1) (θ : EuclideanSpace ℝ (Fin d))| := by
        intro θ
        have hnorm1 : ‖(θ : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
        have hsq : ∑ i : Fin d, ‖(θ : EuclideanSpace ℝ (Fin d)).ofLp i‖ ^ 2 = 1 := by
          rw [← PiLp.norm_sq_eq_of_L2, hnorm1, one_pow]
        calc
          (1 : ℝ) = ∑ i : Fin d, ‖(θ : EuclideanSpace ℝ (Fin d)).ofLp i‖ ^ 2 := hsq.symm
          _ ≤ ∑ i : Fin d,
                |inner ℝ (EuclideanSpace.single i 1) (θ : EuclideanSpace ℝ (Fin d))| := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hle1 : ‖(θ : EuclideanSpace ℝ (Fin d)).ofLp i‖ ≤ 1 := by
              have h1 : ‖(θ : EuclideanSpace ℝ (Fin d)).ofLp i‖ ≤
                  ‖(θ : EuclideanSpace ℝ (Fin d))‖ :=
                PiLp.norm_apply_le (θ : EuclideanSpace ℝ (Fin d)) i
              linarith
            have hnn : 0 ≤ ‖(θ : EuclideanSpace ℝ (Fin d)).ofLp i‖ := norm_nonneg _
            have hsq_le : ‖(θ : EuclideanSpace ℝ (Fin d)).ofLp i‖ ^ 2 ≤
                ‖(θ : EuclideanSpace ℝ (Fin d)).ofLp i‖ := by nlinarith
            have hinner_eq : |inner ℝ (EuclideanSpace.single i (1 : ℝ))
                (θ : EuclideanSpace ℝ (Fin d))| = ‖(θ : EuclideanSpace ℝ (Fin d)).ofLp i‖ := by
              rw [EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul, Real.norm_eq_abs]
            rwa [hinner_eq]
      have hint_i : ∀ i : Fin d, Integrable (fun θ : S ↦
          |inner ℝ (EuclideanSpace.single i 1) (θ : EuclideanSpace ℝ (Fin d))|) (σ_seq n) :=
        fun i ↦ Continuous.integrable_of_hasCompactSupport (by fun_prop)
          (HasCompactSupport.of_compactSpace _)
      have hreal_le : (σ_seq n).real Set.univ ≤ (C : ℝ) := by
        calc
          (σ_seq n).real Set.univ = ∫ _ : S, (1 : ℝ) ∂σ_seq n := by simp
          _ ≤ ∫ θ : S, ∑ i : Fin d,
                |inner ℝ (EuclideanSpace.single i 1) (θ : EuclideanSpace ℝ (Fin d))| ∂σ_seq n :=
              integral_mono (integrable_const 1)
                (integrable_finsetSum Finset.univ fun i _ ↦ hint_i i) hpt_one
          _ = ∑ i : Fin d, ∫ θ : S,
                |inner ℝ (EuclideanSpace.single i 1) (θ : EuclideanSpace ℝ (Fin d))| ∂σ_seq n :=
              integral_finsetSum Finset.univ fun i _ ↦ hint_i i
          _ ≤ B := hB (Set.mem_range_self n)
          _ ≤ max B 0 := le_max_left B 0
          _ = (C : ℝ) := (Real.coe_toNNReal _ (le_max_right B 0)).symm
      rw [← ENNReal.ofReal_toReal (measure_ne_top (σ_seq n) Set.univ), ← measureReal_def,
        ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hreal_le
    have htight : IsTightMeasureSet (Set.range σ_seq) := by
      rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
      intro ε _
      exact ⟨Set.univ, isCompact_univ, fun _ _ ↦ by simp⟩
    obtain ⟨σ, φ, hσ_fin_lim, hφ_mono, -, hweak⟩ :=
      TauCeti.finite_measure_subseq_limit σ_seq C hmass_le htight
    refine ⟨σ, hσ_fin_lim, fun u ↦ ?_⟩
    let ψ : BoundedContinuousFunction S ℝ :=
      BoundedContinuousFunction.mkOfCompact
        ⟨fun θ : S ↦ |inner ℝ u (θ : EuclideanSpace ℝ (Fin d))|, by fun_prop⟩
    have htend₁ :
        Tendsto (fun k ↦ ∫ θ : S, |inner ℝ u (θ : EuclideanSpace ℝ (Fin d))| ∂σ_seq (φ k))
          atTop (𝓝 (∫ θ : S, |inner ℝ u (θ : EuclideanSpace ℝ (Fin d))| ∂σ)) := hweak ψ
    have htend₂ :
        Tendsto (fun k ↦ ∫ θ : S, |inner ℝ u (θ : EuclideanSpace ℝ (Fin d))| ∂σ_seq (φ k))
          atTop (𝓝 (N u)) := (hlim u).comp hφ_mono.tendsto_atTop
    exact tendsto_nhds_unique htend₂ htend₁

/-- Every finite-dimensional real normed space $W$ whose negative-exponential distance kernel
$(x, y) \mapsto \mathrm{e}^{-\|x - y\|}$ is positive semidefinite admits a linear isometric
embedding into $L_1([0, 1])$. -/
theorem nonempty_linearIsometry_L1_of_finiteDimensional_of_posSemidef_exp_neg_norm
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (hpd : Matrix.PosSemidef (fun x y : W ↦ Real.exp (-‖x - y‖))) :
    Nonempty (W →ₗᵢ[ℝ]
      MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) := by
  let d : ℕ := Module.finrank ℝ W
  let B := Module.finBasis ℝ W
  let E := EuclideanSpace ℝ (Fin d)
  let e : E ≃ₗ[ℝ] W := (EuclideanSpace.equiv (Fin d) ℝ).toLinearEquiv.trans B.equivFun.symm
  have he_cont : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  let N : E → ℝ := fun u ↦ ‖e u‖
  have hN_cont : Continuous N := continuous_norm.comp he_cont
  have hN_nonneg : ∀ u : E, 0 ≤ N u := fun u ↦ norm_nonneg (e u)
  have hN_smul : ∀ (r : ℝ) (u : E), N (r • u) = |r| * N u := fun r u ↦ by
    simp [N, map_smul, norm_smul, Real.norm_eq_abs]
  have hN_pd : Matrix.PosSemidef (fun x y : E ↦ Real.exp (-N (x - y))) := by
    have heq : (fun x y : E ↦ Real.exp (-N (x - y))) =
        Matrix.submatrix (fun x y : W ↦ Real.exp (-‖x - y‖)) e e := by
      ext x y
      dsimp [Matrix.submatrix, N]
      rw [map_sub]
    rw [heq]
    exact hpd.submatrix e
  obtain ⟨σ, hσ_fin, hσ_rep⟩ :=
    exists_sphere_measure_norm_eq_integral_abs_inner hN_cont hN_nonneg hN_smul hN_pd
  let S := Metric.sphere (0 : E) 1
  let fn : W → S → ℝ := fun w θ ↦ inner ℝ (e.symm w) (θ : E)
  have hfn_memLp : ∀ w : W, MemLp (fn w) 1 σ := by
    intro w
    have hcont : Continuous (fn w) := by fun_prop
    refine MemLp.of_bound hcont.aestronglyMeasurable ‖e.symm w‖ (ae_of_all _ fun θ ↦ ?_)
    calc
      ‖fn w θ‖ = |inner ℝ (e.symm w) (θ : E)| := Real.norm_eq_abs _
      _ ≤ ‖e.symm w‖ * ‖(θ : E)‖ := abs_real_inner_le_norm _ _
      _ = ‖e.symm w‖ := by simp
  let toLpMap : W →ₗ[ℝ] Lp ℝ 1 σ :=
    { toFun := fun w ↦ (hfn_memLp w).toLp (fn w)
      map_add' := fun w₁ w₂ ↦ by
        rw [← MemLp.toLp_add (hfn_memLp w₁) (hfn_memLp w₂)]
        refine MemLp.toLp_congr _ _ (ae_of_all _ fun θ ↦ ?_)
        simp [fn, map_add, inner_add_left]
      map_smul' := fun r w ↦ by
        simp only [RingHom.id_apply]
        rw [← MemLp.toLp_const_smul r (hfn_memLp w)]
        refine MemLp.toLp_congr _ _ (ae_of_all _ fun θ ↦ ?_)
        simp [fn, map_smul, inner_smul_left] }
  let iso₁ : W →ₗᵢ[ℝ] Lp ℝ 1 σ :=
    { toLinearMap := toLpMap
      norm_map' := fun w ↦ by
        change ‖(hfn_memLp w).toLp (fn w)‖ = ‖w‖
        rw [L1.norm_eq_integral_norm]
        have hint : ∫ θ : S, ‖((hfn_memLp w).toLp (fn w)) θ‖ ∂σ =
            ∫ θ : S, |inner ℝ (e.symm w) (θ : E)| ∂σ := by
          refine integral_congr_ae ?_
          filter_upwards [(hfn_memLp w).coeFn_toLp] with θ hθ
          rw [Real.norm_eq_abs, hθ]
        rw [hint, ← hσ_rep (e.symm w)]
        simp [N] }
  obtain ⟨iso₂⟩ := MeasureTheory.Lp.nonempty_linearIsometry_Icc_of_standardBorel σ
  exact ⟨iso₂.comp iso₁⟩

end Metric
