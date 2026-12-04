module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.MellinTransform
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.SpecialFunctions.Gamma.Order

/-!
# 2D Lattice Epstein Zeta Function and Analytic Continuation

This module defines the 2D lattice Epstein zeta function on the upper half-plane $\mathbb{H}$,
proves its absolute convergence for $\mathrm{Re}(s) > 1$, and establishes its explicit
Fourier-Mellin analytic continuation to $\{\mathrm{Re}(s) > -1/2\} \setminus \{1/2, 1\}$ under
standard Lean axioms.

For $\tau = x + i y \in \mathbb{H}$ ($y > 0$) and $\mathrm{Re}(s) > 1$, the lattice Epstein zeta
series is
$$Z(\tau, s) := \sum_{(m, n) \in \mathbb{Z}^2 \setminus \{0\}} |m + n \tau|^{-2s}.$$
Mellin inversion and 1D Poisson summation on the inner $m$-sum produce the analytic continuation
$Z_{\mathrm{cont}}(\tau, s)$ via the Fourier-Mellin Bessel terms $K_{n,k}(\tau, s)$.

Compared with `TauCeti.LFunctions.epsteinZeta` on `mixedSpace K`, for an imaginary quadratic
field $K$ with ring of integers $\mathcal{O}_K = \mathbb{Z} + \mathbb{Z}\tau$, the mixed-space
Euclidean quadratic form scales $|m + n \tau|^2$ by the complex-place weight $2$, so
`TauCeti.LFunctions.epsteinZeta` agrees with `Complex.epsteinLatticeZeta τ s` up to $2^{-s}$.

## Main declarations

- `Real.integrableOn_rpow_mul_exp_neg_add_div`: integrability of
  $t^{\alpha} e^{-a t - b / t}$ on $(0, \infty)$ for $a, b > 0$.
- `Complex.epsteinLatticeZeta`, `Complex.epsteinLatticeZeta_def`,
  `Complex.summable_epsteinLatticeZeta`: 2D lattice Epstein zeta series on $\mathbb{H}$ and its
  absolute convergence on $\mathrm{Re}(s) > 1$.
- `Complex.epsteinLatticeZetaKTerm`, `Complex.epsteinLatticeZetaKTerm_def`,
  `Complex.differentiable_tsum_epsteinLatticeZetaKTerm`: Fourier-Mellin Bessel term $K_{n,k}$ and
  entire differentiability of the summed Bessel series in $s$.
- `Complex.epsteinLatticeZetaCont`, `Complex.epsteinLatticeZetaCont_def`,
  `Complex.analyticAt_epsteinLatticeZetaCont`, `Complex.analyticAt_epsteinLatticeZetaCont_zero`,
  `Complex.epsteinLatticeZetaCont_eq`: explicit Fourier-Mellin analytic continuation, its complex
  analyticity on $\{\mathrm{Re}(s) > -1/2\} \setminus \{1/2, 1\}$ and at $s = 0$, and its
  agreement with `Complex.epsteinLatticeZeta` on $\mathrm{Re}(s) > 1$.
- `Complex.epsteinLatticeZeta_int_vadd`, `Complex.epsteinLatticeZeta_one_vadd`,
  `Complex.epsteinLatticeZetaKTerm_int_vadd`, `Complex.epsteinLatticeZetaKTerm_one_vadd`,
  `Complex.epsteinLatticeZetaCont_int_vadd`, `Complex.epsteinLatticeZetaCont_one_vadd`:
  periodicity under horizontal integer and unit translations on $\mathbb{H}$.
-/

public section

noncomputable section

open Complex MeasureTheory Set Filter
open UpperHalfPlane hiding I
open scoped Real Topology

/-- For any $\alpha \in \mathbb{R}$ and $a, b > 0$, the function
$t \mapsto t^{\alpha} e^{-at - b/t}$ is integrable on $(0, \infty)$. -/
theorem Real.integrableOn_rpow_mul_exp_neg_add_div {α a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ t ^ α * Real.exp (-a * t - b / t)) (Ioi 0) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ α * Real.exp (-a * t - b / t)) (Ioi 0) := by
    refine ContinuousOn.mul (continuousOn_of_forall_continuousAt fun t ht ↦
      Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt ht))) ?_
    refine Real.continuous_exp.comp_continuousOn ?_
    exact ((continuousOn_const (c := -a)).mul continuousOn_id).sub
      ((continuousOn_const (c := b)).div continuousOn_id fun (t : ℝ) (ht : t ∈ Ioi 0) ↦
        ne_of_gt ht)
  have haesm : AEStronglyMeasurable (fun t : ℝ ↦ t ^ α * Real.exp (-a * t - b / t))
      (volume.restrict (Ioi 0)) :=
    hcont.aestronglyMeasurable measurableSet_Ioi
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    ext t
    simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro ht
      rcases le_or_gt t 1 with ht1 | ht1
      · exact Or.inl ⟨ht, ht1⟩
      · exact Or.inr ht1
    · rintro (⟨ht, _⟩ | ht) <;> linarith
  rw [hsplit, integrableOn_union]
  refine ⟨?_, ?_⟩
  · -- On `Ioc 0 1`, `exp (-b / t)` beats any negative power of `t`.
    let k : ℕ := Nat.ceil (max 0 (-α))
    have hk : 0 ≤ α + (k : ℝ) := by
      have h1 : -α ≤ (k : ℝ) := (le_max_right 0 (-α)).trans (Nat.le_ceil _)
      linarith
    let C : ℝ := (k.factorial : ℝ) / b ^ k
    have hbd : ∀ᵐ t : ℝ ∂volume.restrict (Ioc 0 1),
        ‖t ^ α * Real.exp (-a * t - b / t)‖ ≤ C := by
      refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
      have ht0 : 0 < t := ht.1
      have ht1 : t ≤ 1 := ht.2
      have hpow : (b / t) ^ k / (k.factorial : ℝ) ≤ Real.exp (b / t) :=
        Real.pow_div_factorial_le_exp (b / t) (div_pos hb ht0).le k
      have hexp : Real.exp (-b / t) ≤ C * t ^ (k : ℝ) := by
        have hpos : 0 < Real.exp (b / t) := Real.exp_pos _
        have hbk : 0 < b ^ k := pow_pos hb k
        have hfact : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
        have hinv : Real.exp (-b / t) = (Real.exp (b / t))⁻¹ := by
          rw [← Real.exp_neg, neg_div]
        rw [hinv, Real.rpow_natCast]
        rw [div_pow, div_div] at hpow
        have h1 : (Real.exp (b / t))⁻¹ ≤ (t ^ k * k.factorial) / b ^ k := by
          rw [inv_le_comm₀ hpos (by positivity)]
          calc
            ((t ^ k * k.factorial) / b ^ k)⁻¹ = b ^ k / (t ^ k * k.factorial) := by
              rw [inv_div]
            _ ≤ Real.exp (b / t) := hpow
        calc
          (Real.exp (b / t))⁻¹ ≤ (t ^ k * k.factorial) / b ^ k := h1
          _ = C * t ^ k := by simp only [C]; ring
      have hle : Real.exp (-a * t - b / t) ≤ Real.exp (-b / t) := by
        rw [Real.exp_le_exp, neg_mul, neg_div]
        have : 0 ≤ a * t := mul_nonneg ha.le ht0.le
        linarith
      have hnonneg : 0 ≤ t ^ α * Real.exp (-a * t - b / t) :=
        mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.exp_pos _).le
      rw [Real.norm_of_nonneg hnonneg]
      calc
        t ^ α * Real.exp (-a * t - b / t) ≤ t ^ α * (C * t ^ (k : ℝ)) :=
          mul_le_mul_of_nonneg_left (hle.trans hexp) (Real.rpow_nonneg ht0.le _)
        _ = C * (t ^ α * t ^ (k : ℝ)) := by ring
        _ = C * t ^ (α + (k : ℝ)) := by rw [← Real.rpow_add ht0]
        _ ≤ C * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Real.rpow_le_one ht0.le ht1 hk
        _ = C := mul_one C
    exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).mono'
      (haesm.mono_set Ioc_subset_Ioi_self) hbd
  · -- On `Ioi 1`, `exp (-a * t)` beats `t ^ α`, yielding a `t ^ (-2)` bound.
    let m : ℕ := Nat.ceil (max 0 (α + 2))
    have hm : α - (m : ℝ) ≤ -2 := by
      have h1 : α + 2 ≤ (m : ℝ) := (le_max_right 0 (α + 2)).trans (Nat.le_ceil _)
      linarith
    let C : ℝ := (m.factorial : ℝ) / a ^ m
    have hint2 : IntegrableOn (fun t : ℝ ↦ C * t ^ (-2 : ℝ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul C
    refine hint2.mono' (haesm.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_
    have ht1 : 1 < t := ht
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have hpow : (a * t) ^ m / (m.factorial : ℝ) ≤ Real.exp (a * t) :=
      Real.pow_div_factorial_le_exp (a * t) (mul_pos ha ht0).le m
    have hexp : Real.exp (-a * t) ≤ C * t ^ (-(m : ℝ)) := by
      have hpos : 0 < Real.exp (a * t) := Real.exp_pos _
      rw [Real.rpow_neg ht0.le, Real.rpow_natCast, neg_mul, Real.exp_neg]
      rw [inv_le_comm₀ hpos (by positivity)]
      calc
        (C * (t ^ m)⁻¹)⁻¹ = (a * t) ^ m / (m.factorial : ℝ) := by
          simp only [C, mul_pow]
          field_simp
        _ ≤ Real.exp (a * t) := hpow
    have hle : Real.exp (-a * t - b / t) ≤ Real.exp (-a * t) := by
      rw [Real.exp_le_exp]
      have : 0 ≤ b / t := div_nonneg hb.le ht0.le
      linarith
    have hnonneg : 0 ≤ t ^ α * Real.exp (-a * t - b / t) :=
      mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hnonneg]
    calc
      t ^ α * Real.exp (-a * t - b / t) ≤ t ^ α * (C * t ^ (-(m : ℝ))) :=
        mul_le_mul_of_nonneg_left (hle.trans hexp) (Real.rpow_nonneg ht0.le _)
      _ = C * (t ^ α * t ^ (-(m : ℝ))) := by ring
      _ = C * t ^ (α - (m : ℝ)) := by rw [← Real.rpow_add ht0, sub_eq_add_neg]
      _ ≤ C * t ^ (-2 : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le ht1.le hm

namespace Complex

/-- The 2D lattice Epstein zeta series on the upper half-plane $\mathbb{H}$, defined for
$\tau \in \mathbb{H}$ and $s \in \mathbb{C}$ by
$$Z(\tau, s) = \sum_{(m, n) \in \mathbb{Z}^2 \setminus \{0\}} |m + n\tau|^{-2s}.$$ -/
def epsteinLatticeZeta (τ : UpperHalfPlane) (s : ℂ) : ℂ :=
  ∑' v : {v : ℤ × ℤ // v ≠ 0},
    (‖(v.1.1 : ℂ) + (v.1.2 : ℂ) * (τ : ℂ)‖ ^ 2 : ℂ) ^ (-s)

/-- Definitional formula for `Complex.epsteinLatticeZeta`. -/
theorem epsteinLatticeZeta_def (τ : UpperHalfPlane) (s : ℂ) :
    epsteinLatticeZeta τ s =
      ∑' v : {v : ℤ × ℤ // v ≠ 0},
        (‖(v.1.1 : ℂ) + (v.1.2 : ℂ) * (τ : ℂ)‖ ^ 2 : ℂ) ^ (-s) :=
  (rfl)

/-- For $\mathrm{Re}(s) > 1$, the 2D lattice Epstein zeta series converges absolutely on
$\mathbb{H}$. -/
theorem summable_epsteinLatticeZeta (τ : UpperHalfPlane) {s : ℂ} (hs : 1 < s.re) :
    Summable fun v : {v : ℤ × ℤ // v ≠ 0} ↦
      (‖(v.1.1 : ℂ) + (v.1.2 : ℂ) * (τ : ℂ)‖ ^ 2 : ℂ) ^ (-s) := by
  let e : {v : ℤ × ℤ // v ≠ 0} ≃ {x : Fin 2 → ℤ // x ≠ 0} :=
    { toFun := fun v ↦ ⟨![v.1.2, v.1.1], fun h ↦ v.2 <| by
        ext
        · simpa using congrFun h 1
        · simpa using congrFun h 0⟩
      invFun := fun x ↦ ⟨(x.1 1, x.1 0), fun h ↦ x.2 <| by
        ext i
        fin_cases i
        · simpa using congrArg Prod.snd h
        · simpa using congrArg Prod.fst h⟩
      left_inv := fun v ↦ by ext <;> rfl
      right_inv := fun x ↦ by
        ext i
        fin_cases i <;> rfl }
  have hsum_norm : Summable fun x : {x : Fin 2 → ℤ // x ≠ 0} ↦
      (EisensteinSeries.r τ) ^ (-(2 * s.re)) * ‖x.1‖ ^ (-(2 * s.re)) :=
    ((EisensteinSeries.summable_one_div_norm_rpow (k := 2 * s.re) (by linarith)).subtype
      (· ≠ 0)).mul_left _
  refine (hsum_norm.comp_injective e.injective).of_norm_bounded fun v ↦ ?_
  have hne : (v.1.1 : ℂ) + (v.1.2 : ℂ) * (τ : ℂ) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re,
      zero_mul, add_zero, zero_add, UpperHalfPlane.coe_im, Complex.zero_im] at him
    have hv2 : v.1.2 = 0 := by
      rcases mul_eq_zero.mp him with hm | hτ
      · exact Int.cast_eq_zero.mp hm
      · exact absurd hτ τ.im_ne_zero
    have hre := congrArg Complex.re h0
    simp only [hv2, Int.cast_zero, zero_mul, add_zero, Complex.intCast_re, Complex.zero_re] at hre
    exact v.2 (Prod.ext (Int.cast_eq_zero.mp hre) hv2)
  have hpos : 0 < ‖(v.1.1 : ℂ) + (v.1.2 : ℂ) * (τ : ℂ)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hne)
  rw [← Complex.ofReal_pow, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re,
    ← Real.rpow_natCast ‖(v.1.1 : ℂ) + (v.1.2 : ℂ) * (τ : ℂ)‖ 2,
    ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat, mul_neg]
  have hcomm : ‖(v.1.1 : ℂ) + (v.1.2 : ℂ) * (τ : ℂ)‖ =
      ‖((e v).1 0 : ℂ) * (τ : ℂ) + ((e v).1 1 : ℂ)‖ := by
    simp only [e, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [add_comm]
  rw [hcomm]
  simpa only [Function.comp_def, mul_comm s.re 2] using
    EisensteinSeries.summand_bound τ (by linarith : (0 : ℝ) ≤ 2 * s.re) (e v).1

section AnalyticContinuation

/-- Fourier-Mellin Bessel-type term at frequency pair $(n, k) \in \mathbb{N}^+ \times \mathbb{N}^+$
in the analytic continuation of the lattice Epstein zeta function on $\mathbb{H}$:
$$K_{n,k}(\tau, s) := \cos(2\pi k n x) \int_0^\infty t^{s - 3/2}
\exp\!\left(-\pi t (n y)^2 - \frac{\pi k^2}{t}\right) dt.$$ -/
def epsteinLatticeZetaKTerm (τ : UpperHalfPlane) (s : ℂ) (n k : ℕ+) : ℂ :=
  (Real.cos (2 * Real.pi * (k : ℝ) * (n : ℝ) * τ.re) : ℂ) *
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 3 / 2 : ℂ) *
      (Real.exp (-Real.pi * t * ((n : ℝ) * τ.im) ^ 2 - Real.pi * (k : ℝ) ^ 2 / t) : ℂ)

/-- Definitional formula for `Complex.epsteinLatticeZetaKTerm`. -/
theorem epsteinLatticeZetaKTerm_def (τ : UpperHalfPlane) (s : ℂ) (n k : ℕ+) :
    epsteinLatticeZetaKTerm τ s n k =
      (Real.cos (2 * Real.pi * (k : ℝ) * (n : ℝ) * τ.re) : ℂ) *
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 3 / 2 : ℂ) *
          (Real.exp (-Real.pi * t * ((n : ℝ) * τ.im) ^ 2 -
            Real.pi * (k : ℝ) ^ 2 / t) : ℂ) :=
  (rfl)

private lemma epsteinKIntegrand_aestronglyMeasurable (τ : UpperHalfPlane) (s : ℂ) (n k : ℕ+) :
    AEStronglyMeasurable
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 3 / 2 : ℂ) *
        (Real.exp (-Real.pi * t * ((n : ℝ) * τ.im) ^ 2 - Real.pi * (k : ℝ) ^ 2 / t) : ℂ))
      (volume.restrict (Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  refine ContinuousOn.mul (continuousOn_of_forall_continuousAt fun t (ht : 0 < t) ↦
    continuousAt_ofReal_cpow_const _ _ (Or.inr ht.ne')) ?_
  refine Complex.continuous_ofReal.comp_continuousOn ?_
  refine Real.continuous_exp.comp_continuousOn ?_
  exact (((continuousOn_const (c := -Real.pi)).mul continuousOn_id).mul continuousOn_const).sub
    ((continuousOn_const (c := Real.pi * (k : ℝ) ^ 2)).div continuousOn_id
      fun (t : ℝ) (ht : t ∈ Ioi 0) ↦ ne_of_gt ht)

private lemma epsteinKIntegrand_integrable (τ : UpperHalfPlane) (s : ℂ) (n k : ℕ+) :
    IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 3 / 2 : ℂ) *
        (Real.exp (-Real.pi * t * ((n : ℝ) * τ.im) ^ 2 - Real.pi * (k : ℝ) ^ 2 / t) : ℂ))
      (Ioi 0) := by
  have ha : 0 < Real.pi * ((n : ℝ) * τ.im) ^ 2 := by positivity
  have hb : 0 < Real.pi * (k : ℝ) ^ 2 := by positivity
  refine (Real.integrableOn_rpow_mul_exp_neg_add_div (α := s.re - 3 / 2) ha hb).mono'
    (epsteinKIntegrand_aestronglyMeasurable τ s n k) ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ ?_
  have hre : (s - 3 / 2 : ℂ).re = s.re - 3 / 2 := by
    simp only [sub_re, div_ofNat_re]
    norm_num
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, hre, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  refine le_of_eq ?_
  congr 2
  ring

private lemma exp_neg_pnat_bound (y t : ℝ) (hy : 0 < y) (ht : 0 < t) (n k : ℕ+) :
    Real.exp (-Real.pi * t * ((n : ℝ) * y) ^ 2 - Real.pi * (k : ℝ) ^ 2 / t) ≤
      Real.exp (-Real.pi * (n : ℝ) * (k : ℝ) * y) *
        Real.exp (-(Real.pi * y ^ 2 / 2) * t - (Real.pi / 2) / t) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt n.pos
    nlinarith
  have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast Nat.succ_le_of_lt k.pos
    nlinarith
  have hsq : 0 ≤ (Real.pi / 2) * (√t * ((n : ℝ) * y) - (k : ℝ) / √t) ^ 2 := by positivity
  have hst : (√t) ^ 2 = t := Real.sq_sqrt ht.le
  have hdiff :
      (-Real.pi * (n : ℝ) * (k : ℝ) * y + (-(Real.pi * y ^ 2 / 2) * t - (Real.pi / 2) / t)) -
        (-Real.pi * t * ((n : ℝ) * y) ^ 2 - Real.pi * (k : ℝ) ^ 2 / t) =
      (Real.pi / 2) * (√t * ((n : ℝ) * y) - (k : ℝ) / √t) ^ 2 +
        (Real.pi * y ^ 2 / 2) * ((n : ℝ) ^ 2 - 1) * t +
        (Real.pi / 2) * ((k : ℝ) ^ 2 - 1) / t := by
    field_simp [ht.ne', (Real.sqrt_pos.mpr ht).ne']
    rw [hst]
    ring
  have hnonneg :
      0 ≤ (Real.pi / 2) * (√t * ((n : ℝ) * y) - (k : ℝ) / √t) ^ 2 +
        (Real.pi * y ^ 2 / 2) * ((n : ℝ) ^ 2 - 1) * t +
        (Real.pi / 2) * ((k : ℝ) ^ 2 - 1) / t := by
    have h2 : 0 ≤ (Real.pi * y ^ 2 / 2) * ((n : ℝ) ^ 2 - 1) * t := by
      have : 0 ≤ (n : ℝ) ^ 2 - 1 := sub_nonneg.mpr hn1
      positivity
    have h3 : 0 ≤ (Real.pi / 2) * ((k : ℝ) ^ 2 - 1) / t := by
      have : 0 ≤ (k : ℝ) ^ 2 - 1 := sub_nonneg.mpr hk1
      positivity
    linarith
  linarith

private def epsteinKStripBound (τ : UpperHalfPlane) (σ₀ σ₁ : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ),
    (t ^ (σ₀ - 3 / 2) + t ^ (σ₁ - 3 / 2)) *
      Real.exp (-(Real.pi * τ.im ^ 2 / 2) * t - (Real.pi / 2) / t)

private lemma epsteinKStripBound_integrable (τ : UpperHalfPlane) (σ₀ σ₁ : ℝ) :
    IntegrableOn (fun t : ℝ ↦
      (t ^ (σ₀ - 3 / 2) + t ^ (σ₁ - 3 / 2)) *
        Real.exp (-(Real.pi * τ.im ^ 2 / 2) * t - (Real.pi / 2) / t)) (Ioi 0) := by
  have ha : 0 < Real.pi * τ.im ^ 2 / 2 := by positivity
  have hb : 0 < Real.pi / 2 := by positivity
  have h0 := Real.integrableOn_rpow_mul_exp_neg_add_div (α := σ₀ - 3 / 2) ha hb
  have h1 := Real.integrableOn_rpow_mul_exp_neg_add_div (α := σ₁ - 3 / 2) ha hb
  refine (h0.add h1).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp only [Pi.add_apply]
  ring

private lemma integral_norm_epsteinKIntegrand_le (τ : UpperHalfPlane) {σ₀ σ₁ : ℝ}
    {s : ℂ} (hs₀ : σ₀ ≤ s.re) (hs₁ : s.re ≤ σ₁) (n k : ℕ+) :
    ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 3 / 2 : ℂ) *
      (Real.exp (-Real.pi * t * ((n : ℝ) * τ.im) ^ 2 - Real.pi * (k : ℝ) ^ 2 / t) : ℂ)‖ ≤
      epsteinKStripBound τ σ₀ σ₁ * Real.exp (-Real.pi * (n : ℝ) * (k : ℝ) * τ.im) := by
  have hint_l : IntegrableOn (fun t : ℝ ↦ ‖(t : ℂ) ^ (s - 3 / 2 : ℂ) *
      (Real.exp (-Real.pi * t * ((n : ℝ) * τ.im) ^ 2 - Real.pi * (k : ℝ) ^ 2 / t) : ℂ)‖)
      (Ioi 0) :=
    (epsteinKIntegrand_integrable τ s n k).norm
  have hint_r : IntegrableOn (fun t : ℝ ↦
      ((t ^ (σ₀ - 3 / 2) + t ^ (σ₁ - 3 / 2)) *
        Real.exp (-(Real.pi * τ.im ^ 2 / 2) * t - (Real.pi / 2) / t)) *
        Real.exp (-Real.pi * (n : ℝ) * (k : ℝ) * τ.im)) (Ioi 0) :=
    (epsteinKStripBound_integrable τ σ₀ σ₁).mul_const _
  calc
    ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 3 / 2 : ℂ) *
        (Real.exp (-Real.pi * t * ((n : ℝ) * τ.im) ^ 2 -
          Real.pi * (k : ℝ) ^ 2 / t) : ℂ)‖
      ≤ ∫ t in Ioi (0 : ℝ),
          ((t ^ (σ₀ - 3 / 2) + t ^ (σ₁ - 3 / 2)) *
            Real.exp (-(Real.pi * τ.im ^ 2 / 2) * t - (Real.pi / 2) / t)) *
            Real.exp (-Real.pi * (n : ℝ) * (k : ℝ) * τ.im) := by
      refine setIntegral_mono_on hint_l hint_r measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      have hre : (s - 3 / 2 : ℂ).re = s.re - 3 / 2 := by
        simp only [sub_re, div_ofNat_re]
        norm_num
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, hre, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have hrpow : t ^ (s.re - 3 / 2) ≤ t ^ (σ₀ - 3 / 2) + t ^ (σ₁ - 3 / 2) := by
        rcases le_or_gt t 1 with ht1 | ht1
        · exact le_add_of_le_of_nonneg
            (Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith))
            (Real.rpow_nonneg ht.le _)
        · exact le_add_of_nonneg_of_le (Real.rpow_nonneg ht.le _)
            (Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith))
      have hexp := exp_neg_pnat_bound τ.im t τ.im_pos ht n k
      have hmul := mul_le_mul hrpow hexp (Real.exp_pos _).le (by positivity)
      linarith [show (t ^ (σ₀ - 3 / 2) + t ^ (σ₁ - 3 / 2)) *
          (Real.exp (-Real.pi * (n : ℝ) * (k : ℝ) * τ.im) *
            Real.exp (-(Real.pi * τ.im ^ 2 / 2) * t - (Real.pi / 2) / t)) =
          ((t ^ (σ₀ - 3 / 2) + t ^ (σ₁ - 3 / 2)) *
            Real.exp (-(Real.pi * τ.im ^ 2 / 2) * t - (Real.pi / 2) / t)) *
            Real.exp (-Real.pi * (n : ℝ) * (k : ℝ) * τ.im) by ring]
    _ = epsteinKStripBound τ σ₀ σ₁ * Real.exp (-Real.pi * (n : ℝ) * (k : ℝ) * τ.im) := by
      rw [integral_mul_const]; rfl

private lemma norm_epsteinLatticeZetaKTerm_le (τ : UpperHalfPlane) {σ₀ σ₁ : ℝ}
    {s : ℂ} (hs₀ : σ₀ ≤ s.re) (hs₁ : s.re ≤ σ₁) (n k : ℕ+) :
    ‖epsteinLatticeZetaKTerm τ s n k‖ ≤
      epsteinKStripBound τ σ₀ σ₁ * Real.exp (-Real.pi * (n : ℝ) * (k : ℝ) * τ.im) := by
  rw [epsteinLatticeZetaKTerm_def, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hcos : |Real.cos (2 * Real.pi * (k : ℝ) * (n : ℝ) * τ.re)| ≤ 1 := Real.abs_cos_le_one _
  have hint := (norm_integral_le_integral_norm _).trans
    (integral_norm_epsteinKIntegrand_le τ hs₀ hs₁ n k)
  calc
    |Real.cos (2 * Real.pi * (k : ℝ) * (n : ℝ) * τ.re)| *
        ‖∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 3 / 2 : ℂ) *
          (Real.exp (-Real.pi * t * ((n : ℝ) * τ.im) ^ 2 -
            Real.pi * (k : ℝ) ^ 2 / t) : ℂ)‖
      ≤ 1 * (epsteinKStripBound τ σ₀ σ₁ * Real.exp (-Real.pi * (n : ℝ) * (k : ℝ) * τ.im)) :=
        mul_le_mul hcos hint (norm_nonneg _) zero_le_one
    _ = epsteinKStripBound τ σ₀ σ₁ * Real.exp (-Real.pi * (n : ℝ) * (k : ℝ) * τ.im) := one_mul _

private lemma summable_exp_neg_pnat {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℕ+ ↦ Real.exp (-c * (n : ℝ)) := by
  have hgeo : Summable fun m : ℕ ↦ (Real.exp (-c)) ^ m :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
  refine (hgeo.comp_injective PNat.coe_injective).congr fun n ↦ ?_
  simp only [Function.comp_def, ← Real.exp_nat_mul]
  congr 1
  ring

private lemma summable_exp_neg_pnat_prod {y : ℝ} (hy : 0 < y) :
    Summable fun p : ℕ+ × ℕ+ ↦ Real.exp (-Real.pi * (p.1 : ℝ) * (p.2 : ℝ) * y) := by
  have hsum := (summable_exp_neg_pnat (by positivity : 0 < Real.pi * y / 2)).mul_of_nonneg
    (summable_exp_neg_pnat (by positivity : 0 < Real.pi * y / 2))
    (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
  refine hsum.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) fun p ↦ ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have hp1 : (1 : ℝ) ≤ p.1 := by exact_mod_cast Nat.succ_le_of_lt p.1.pos
  have hp2 : (1 : ℝ) ≤ p.2 := by exact_mod_cast Nat.succ_le_of_lt p.2.pos
  have hmul : (p.1 : ℝ) + (p.2 : ℝ) ≤ 2 * (p.1 : ℝ) * (p.2 : ℝ) := by nlinarith
  have hpi : 0 ≤ Real.pi * y / 2 := by positivity
  nlinarith

private lemma summable_epsteinLatticeZetaKTerm (τ : UpperHalfPlane) (s : ℂ) :
    Summable fun p : ℕ+ × ℕ+ ↦ epsteinLatticeZetaKTerm τ s p.1 p.2 := by
  refine ((summable_exp_neg_pnat_prod τ.im_pos).mul_left
    (epsteinKStripBound τ s.re s.re)).of_norm_bounded fun p ↦ ?_
  exact norm_epsteinLatticeZetaKTerm_le τ le_rfl le_rfl p.1 p.2

private lemma differentiableAt_epsteinLatticeZetaKTerm (τ : UpperHalfPlane) (n k : ℕ+) (s : ℂ) :
    DifferentiableAt ℂ (fun z : ℂ ↦ epsteinLatticeZetaKTerm τ z n k) s := by
  let f : ℝ → ℂ := fun t ↦
    (Real.exp (-Real.pi * t * ((n : ℝ) * τ.im) ^ 2 - Real.pi * (k : ℝ) ^ 2 / t) : ℂ)
  have hfc : LocallyIntegrableOn f (Ioi 0) := by
    refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ioi
    refine Complex.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn ?_)
    exact (((continuousOn_const (c := -Real.pi)).mul continuousOn_id).mul
      continuousOn_const).sub ((continuousOn_const (c := Real.pi * (k : ℝ) ^ 2)).div
        continuousOn_id fun (t : ℝ) (ht : t ∈ Ioi 0) ↦ ne_of_gt ht)
  have ha : 0 < Real.pi * ((n : ℝ) * τ.im) ^ 2 := by positivity
  have hf_top : f =O[atTop] fun t : ℝ ↦ Real.exp (-(Real.pi * ((n : ℝ) * τ.im) ^ 2) * t) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    dsimp only [f]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    have hdiv : 0 ≤ Real.pi * (k : ℝ) ^ 2 / t := by positivity
    linarith
  let b : ℝ := s.re - 3 / 2
  have hf_bot : f =O[𝓝[>] 0] (· ^ (-b)) := by
    have hb0 := (isLittleO_exp_neg_mul_rpow_atTop
      (by positivity : 0 < Real.pi * (k : ℝ) ^ 2) b).isBigO.comp_tendsto tendsto_inv_nhdsGT_zero
    rw [Asymptotics.isBigO_iff] at hb0 ⊢
    obtain ⟨C, hC⟩ := hb0
    refine ⟨C, ?_⟩
    filter_upwards [hC, eventually_mem_nhdsWithin] with t htC (ht : 0 < t)
    dsimp only [Function.comp_def] at htC
    have hf_le : ‖f t‖ ≤ Real.exp (-(Real.pi * (k : ℝ) ^ 2) * t⁻¹) := by
      dsimp only [f]
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      have hterm : 0 ≤ Real.pi * t * ((n : ℝ) * τ.im) ^ 2 := by positivity
      linarith [show Real.pi * (k : ℝ) ^ 2 / t = (Real.pi * (k : ℝ) ^ 2) * t⁻¹ from
        div_eq_mul_inv _ _]
    have hpow : ‖(t⁻¹) ^ b‖ = ‖t ^ (-b)‖ := by
      rw [Real.inv_rpow ht.le, Real.rpow_neg ht.le]
    have hnorm : ‖Real.exp (-(Real.pi * (k : ℝ) ^ 2) * t⁻¹)‖ =
        Real.exp (-(Real.pi * (k : ℝ) ^ 2) * t⁻¹) :=
      Real.norm_of_nonneg (Real.exp_pos _).le
    rw [hnorm, hpow] at htC
    exact hf_le.trans htC
  have hs_bot : b < (s - 1 / 2).re := by
    simp only [b, sub_re, div_ofNat_re, one_re]
    norm_num
  have hm : DifferentiableAt ℂ (mellin f) (s - 1 / 2) :=
    mellin_differentiableAt_of_isBigO_rpow_exp ha hfc hf_top hf_bot hs_bot
  have hcomp : DifferentiableAt ℂ (mellin f ∘ fun z : ℂ ↦ z - 1 / 2) s :=
    hm.comp s ((differentiableAt_id (𝕜 := ℂ)).sub_const (1 / 2 : ℂ))
  have heq : (fun z : ℂ ↦ epsteinLatticeZetaKTerm τ z n k) =
      fun z : ℂ ↦ (Real.cos (2 * Real.pi * (k : ℝ) * (n : ℝ) * τ.re) : ℂ) *
        (mellin f ∘ fun z : ℂ ↦ z - 1 / 2) z := by
    ext z
    rw [epsteinLatticeZetaKTerm_def]
    congr 1
    simp only [Function.comp_apply, mellin, smul_eq_mul, f]
    congr 2
    ext t
    congr 1
    congr 1
    ring
  rw [heq]
  exact hcomp.const_mul _

/-- The summed Fourier-Mellin Bessel series
$s \mapsto \sum_{n, k \ge 1} K_{n,k}(\tau, s)$ is an entire function of $s \in \mathbb{C}$. -/
theorem differentiable_tsum_epsteinLatticeZetaKTerm (τ : UpperHalfPlane) :
    Differentiable ℂ (fun s : ℂ ↦ ∑' p : ℕ+ × ℕ+, epsteinLatticeZetaKTerm τ s p.1 p.2) := by
  intro s₀
  have hdiffOn : DifferentiableOn ℂ
      (fun s : ℂ ↦ ∑' p : ℕ+ × ℕ+, epsteinLatticeZetaKTerm τ s p.1 p.2)
      (Metric.ball s₀ 1) := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (u := fun p : ℕ+ × ℕ+ ↦
        epsteinKStripBound τ (s₀.re - 1) (s₀.re + 1) *
          Real.exp (-Real.pi * (p.1 : ℝ) * (p.2 : ℝ) * τ.im))
      ((summable_exp_neg_pnat_prod τ.im_pos).mul_left _)
      (fun p s _ ↦ (differentiableAt_epsteinLatticeZetaKTerm τ p.1 p.2 s).differentiableWithinAt)
      Metric.isOpen_ball fun p s hs ↦ ?_
    have hdist : |s.re - s₀.re| < 1 := by
      have h1 : |s.re - s₀.re| = |(s - s₀).re| := by rw [sub_re]
      rw [h1]
      exact (Complex.abs_re_le_norm (s - s₀)).trans_lt (mem_ball_iff_norm.mp hs)
    have hs0 : s₀.re - 1 ≤ s.re := by linarith [(abs_lt.mp hdist).1]
    have hs1 : s.re ≤ s₀.re + 1 := by linarith [(abs_lt.mp hdist).2]
    exact norm_epsteinLatticeZetaKTerm_le τ hs0 hs1 p.1 p.2
  exact hdiffOn.differentiableAt (Metric.ball_mem_nhds s₀ zero_lt_one)

/-- Explicit Fourier-Mellin analytic continuation of the 2D lattice Epstein zeta function on
$\mathbb{H}$ to $\{\mathrm{Re}(s) > -1/2\} \setminus \{1/2, 1\}$:
$$Z_{\mathrm{cont}}(\tau, s) = 2\zeta(2s) +
2\sqrt{\pi}\,\frac{\Gamma(s - 1/2)}{\Gamma(s)}\,y^{1 - 2s}\,\zeta(2s - 1) +
\frac{4\pi^s}{\Gamma(s)} \sum_{n, k \ge 1} K_{n,k}(\tau, s).$$ -/
def epsteinLatticeZetaCont (τ : UpperHalfPlane) (s : ℂ) : ℂ :=
  2 * riemannZeta (2 * s) +
    2 * (√Real.pi : ℂ) * (Complex.Gamma (s - 1 / 2) * (Complex.Gamma s)⁻¹) *
      (τ.im : ℂ) ^ (1 - 2 * s) * riemannZeta (2 * s - 1) +
    4 * ((Real.pi : ℂ) ^ s * (Complex.Gamma s)⁻¹) *
      ∑' p : ℕ+ × ℕ+, epsteinLatticeZetaKTerm τ s p.1 p.2

/-- Definitional formula for `Complex.epsteinLatticeZetaCont`. -/
theorem epsteinLatticeZetaCont_def (τ : UpperHalfPlane) (s : ℂ) :
    epsteinLatticeZetaCont τ s =
      2 * riemannZeta (2 * s) +
        2 * (√Real.pi : ℂ) * (Complex.Gamma (s - 1 / 2) * (Complex.Gamma s)⁻¹) *
          (τ.im : ℂ) ^ (1 - 2 * s) * riemannZeta (2 * s - 1) +
        4 * ((Real.pi : ℂ) ^ s * (Complex.Gamma s)⁻¹) *
          ∑' p : ℕ+ × ℕ+, epsteinLatticeZetaKTerm τ s p.1 p.2 :=
  (rfl)

private lemma analyticAt_epsteinMiddle (τ : UpperHalfPlane) {s : ℂ}
    (hs_re : -(1 / 2 : ℝ) < s.re) (hs_half : s ≠ 1 / 2) (hs_one : s ≠ 1) :
    AnalyticAt ℂ
      (fun z : ℂ ↦ 2 * (√Real.pi : ℂ) * (Complex.Gamma (z - 1 / 2) * (Complex.Gamma z)⁻¹) *
        (τ.im : ℂ) ^ (1 - 2 * z) * riemannZeta (2 * z - 1)) s := by
  have hG1 : AnalyticAt ℂ (fun z : ℂ ↦ Complex.Gamma (z - 1 / 2)) s := by
    refine (Complex.analyticAt_Gamma fun n h ↦ ?_).comp (analyticAt_id.sub analyticAt_const)
    rcases eq_or_ne n 0 with rfl | hn
    · apply hs_half
      rw [Nat.cast_zero, neg_zero, sub_eq_zero] at h
      exact h
    · have hre := congrArg Complex.re h
      simp only [sub_re, div_ofNat_re, one_re, neg_re, natCast_re] at hre
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
      linarith
  have hG2 : AnalyticAt ℂ (fun z : ℂ ↦ (Complex.Gamma z)⁻¹) s :=
    (Complex.differentiable_one_div_Gamma.analyticAt s)
  have hy : AnalyticAt ℂ (fun z : ℂ ↦ (τ.im : ℂ) ^ (1 - 2 * z)) s :=
    analyticAt_const.cpow (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
      (Complex.ofReal_mem_slitPlane.mpr τ.im_pos)
  have hz : AnalyticAt ℂ (fun z : ℂ ↦ riemannZeta (2 * z - 1)) s := by
    have h2 : 2 * s - 1 ≠ 1 := by
      intro h
      apply hs_one
      linear_combination h / 2
    have hlin : AnalyticAt ℂ (fun z : ℂ ↦ 2 * z - 1) s :=
      (analyticAt_const.mul analyticAt_id).sub analyticAt_const
    simpa only [Function.comp_def] using (analyticOn_riemannZeta (2 * s - 1) h2).comp_of_eq hlin rfl
  exact (((analyticAt_const.mul (hG1.mul hG2)).mul hy).mul hz)

/-- The analytic continuation `Complex.epsteinLatticeZetaCont τ` is complex analytic on
$\{\mathrm{Re}(s) > -1/2\} \setminus \{1/2, 1\}$. -/
theorem analyticAt_epsteinLatticeZetaCont (τ : UpperHalfPlane) {s : ℂ}
    (hs_re : -(1 / 2 : ℝ) < s.re) (hs_half : s ≠ 1 / 2) (hs_one : s ≠ 1) :
    AnalyticAt ℂ (epsteinLatticeZetaCont τ) s := by
  have heq : epsteinLatticeZetaCont τ = fun z : ℂ ↦
      2 * riemannZeta (2 * z) +
        2 * (√Real.pi : ℂ) * (Complex.Gamma (z - 1 / 2) * (Complex.Gamma z)⁻¹) *
          (τ.im : ℂ) ^ (1 - 2 * z) * riemannZeta (2 * z - 1) +
        4 * ((Real.pi : ℂ) ^ z * (Complex.Gamma z)⁻¹) *
          ∑' p : ℕ+ × ℕ+, epsteinLatticeZetaKTerm τ z p.1 p.2 :=
    funext (epsteinLatticeZetaCont_def τ)
  rw [heq]
  have h1 : AnalyticAt ℂ (fun z : ℂ ↦ 2 * riemannZeta (2 * z)) s := by
    have h2 : 2 * s ≠ 1 := by
      intro h
      apply hs_half
      linear_combination h / 2
    have hlin : AnalyticAt ℂ (fun z : ℂ ↦ 2 * z) s := analyticAt_const.mul analyticAt_id
    have hz : AnalyticAt ℂ (fun z : ℂ ↦ riemannZeta (2 * z)) s := by
      simpa only [Function.comp_def] using (analyticOn_riemannZeta (2 * s) h2).comp_of_eq hlin rfl
    exact analyticAt_const.mul hz
  have h2 := analyticAt_epsteinMiddle τ hs_re hs_half hs_one
  have hpi : AnalyticAt ℂ (fun z : ℂ ↦ (Real.pi : ℂ) ^ z) s :=
    analyticAt_const.cpow analyticAt_id (Complex.ofReal_mem_slitPlane.mpr Real.pi_pos)
  have hGinv : AnalyticAt ℂ (fun z : ℂ ↦ (Complex.Gamma z)⁻¹) s :=
    Complex.differentiable_one_div_Gamma.analyticAt s
  have hK : AnalyticAt ℂ
      (fun z : ℂ ↦ ∑' p : ℕ+ × ℕ+, epsteinLatticeZetaKTerm τ z p.1 p.2) s :=
    (differentiable_tsum_epsteinLatticeZetaKTerm τ).analyticAt s
  have h3 : AnalyticAt ℂ (fun z : ℂ ↦ 4 * ((Real.pi : ℂ) ^ z * (Complex.Gamma z)⁻¹) *
      ∑' p : ℕ+ × ℕ+, epsteinLatticeZetaKTerm τ z p.1 p.2) s :=
    (analyticAt_const.mul (hpi.mul hGinv)).mul hK
  exact (h1.add h2).add h3

/-- The analytic continuation `Complex.epsteinLatticeZetaCont τ` is complex analytic at $s = 0$. -/
theorem analyticAt_epsteinLatticeZetaCont_zero (τ : UpperHalfPlane) :
    AnalyticAt ℂ (epsteinLatticeZetaCont τ) 0 :=
  analyticAt_epsteinLatticeZetaCont τ (by norm_num) (by norm_num) (by norm_num)

private lemma summable_exp_neg_sq_int {c : ℝ} (hc : 0 < c) :
    Summable fun m : ℤ ↦ Real.exp (-c * (m : ℝ) ^ 2) := by
  have hnat : Summable fun n : ℕ ↦ Real.exp (-c * ((n : ℤ) : ℝ) ^ 2) := by
    have hgeo : Summable fun n : ℕ ↦ (Real.exp (-c)) ^ n :=
      summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
    refine hgeo.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) fun n ↦ ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h : n ≤ n ^ 2 := Nat.le_self_pow two_ne_zero n
      exact_mod_cast h
    simp only [Int.cast_natCast]
    nlinarith
  refine Summable.of_nat_of_neg hnat ?_
  simpa only [Int.cast_neg, neg_sq] using hnat

private lemma summable_exp_neg_lattice_row (τ : UpperHalfPlane) (n : ℕ+) {t : ℝ} (ht : 0 < t) :
    Summable fun m : ℤ ↦
      (Real.exp (-Real.pi * ‖(m : ℂ) + (n : ℂ) * (τ : ℂ)‖ ^ 2 * t) : ℂ) := by
  let x₀ : ℝ := (n : ℝ) * τ.re
  let y₀ : ℝ := (n : ℝ) * τ.im
  have hreal : Summable fun m : ℤ ↦
      Real.exp (-Real.pi * ‖(m : ℂ) + (n : ℂ) * (τ : ℂ)‖ ^ 2 * t) := by
    have hc : 0 < Real.pi * t / 2 := by positivity
    refine ((summable_exp_neg_sq_int hc).mul_left
      (Real.exp (Real.pi * t * x₀ ^ 2 - Real.pi * y₀ ^ 2 * t))).of_nonneg_of_le
      (fun _ ↦ (Real.exp_pos _).le) fun m ↦ ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have hnorm : ‖(m : ℂ) + (n : ℂ) * (τ : ℂ)‖ ^ 2 = ((m : ℝ) + x₀) ^ 2 + y₀ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [x₀, y₀]
      ring
    rw [hnorm]
    have hsq : 0 ≤ ((m : ℝ) + 2 * x₀) ^ 2 := sq_nonneg _
    have hineq : (m : ℝ) ^ 2 / 2 - x₀ ^ 2 ≤ ((m : ℝ) + x₀) ^ 2 := by linarith
    have hpi : 0 ≤ Real.pi * t := by positivity
    nlinarith
  exact Complex.summable_ofReal.mpr hreal

private lemma summable_cos_exp_neg_sq_pnat (θ : ℝ) {c : ℝ} (hc : 0 < c) :
    Summable fun k : ℕ+ ↦
      (Real.cos (θ * (k : ℝ)) : ℂ) * (Real.exp (-c * (k : ℝ) ^ 2) : ℂ) := by
  have hreal : Summable fun k : ℕ+ ↦ Real.exp (-c * ((k : ℤ) : ℝ) ^ 2) :=
    (summable_exp_neg_sq_int hc).comp_injective
      (fun a b (h : (a : ℤ) = (b : ℤ)) ↦ PNat.coe_injective (by omega))
  refine hreal.of_norm_bounded fun k ↦ ?_
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  simpa using mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)

private lemma tsum_exp_neg_lattice_row (τ : UpperHalfPlane) (n : ℕ+) {t : ℝ} (ht : 0 < t) :
    ∑' m : ℤ, (Real.exp (-Real.pi * ‖(m : ℂ) + (n : ℂ) * (τ : ℂ)‖ ^ 2 * t) : ℂ) =
      (t : ℂ) ^ (-(1 / 2 : ℂ)) * (Real.exp (-Real.pi * ((n : ℝ) * τ.im) ^ 2 * t) : ℂ) *
        (1 + 2 * ∑' k : ℕ+,
          (Real.cos (2 * Real.pi * (k : ℝ) * (n : ℝ) * τ.re) : ℂ) *
            (Real.exp (-Real.pi * (k : ℝ) ^ 2 / t) : ℂ)) := by
  let x₀ : ℝ := (n : ℝ) * τ.re
  let y₀ : ℝ := (n : ℝ) * τ.im
  have hnorm (m : ℤ) :
      ‖(m : ℂ) + (n : ℂ) * (τ : ℂ)‖ ^ 2 = ((m : ℝ) + x₀) ^ 2 + y₀ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [x₀, y₀]
    ring
  have hrewrite :
      (fun m : ℤ ↦ (Real.exp (-Real.pi * ‖(m : ℂ) + (n : ℂ) * (τ : ℂ)‖ ^ 2 * t) : ℂ)) =
        fun m : ℤ ↦ ((Real.exp (-Real.pi * y₀ ^ 2 * t) : ℂ) *
          Complex.exp (-(Real.pi : ℂ) * (t : ℂ) * (x₀ : ℂ) ^ 2)) *
          Complex.exp (-(Real.pi : ℂ) * (t : ℂ) * (m : ℂ) ^ 2 +
            2 * (Real.pi : ℂ) * (-((t * x₀ : ℝ) : ℂ)) * (m : ℂ)) := by
    ext m
    simp only [hnorm m, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hrewrite, tsum_mul_left]
  have hpoiss := Complex.tsum_exp_neg_quadratic (a := (t : ℂ)) (by simpa using ht)
    (-((t * x₀ : ℝ) : ℂ))
  have hcpow : (1 : ℂ) / (t : ℂ) ^ (1 / 2 : ℂ) = (t : ℂ) ^ (-(1 / 2 : ℂ)) := by
    rw [one_div, Complex.cpow_neg]
  rw [hpoiss, mul_assoc, hcpow]
  have hpush :
      Complex.exp (-(Real.pi : ℂ) * (t : ℂ) * (x₀ : ℂ) ^ 2) *
        ((t : ℂ) ^ (-(1 / 2 : ℂ)) *
          ∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) / (t : ℂ) *
            ((k : ℂ) + I * (-((t * x₀ : ℝ) : ℂ))) ^ 2)) =
      (t : ℂ) ^ (-(1 / 2 : ℂ)) *
        ∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) * (k : ℂ) ^ 2 / (t : ℂ) +
          2 * (Real.pi : ℂ) * I * (k : ℂ) * (x₀ : ℂ)) := by
    rw [mul_left_comm, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun k ↦ ?_
    rw [← Complex.exp_add]
    congr 1
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    push_cast
    field_simp [ht0]
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [hpush, mul_left_comm (Real.exp (-Real.pi * y₀ ^ 2 * t) : ℂ) ((t : ℂ) ^ (-(1 / 2 : ℂ)))]
  rw [← mul_assoc ((t : ℂ) ^ (-(1 / 2 : ℂ))) (Real.exp (-Real.pi * y₀ ^ 2 * t) : ℂ)]
  congr 1
  let g : ℤ → ℂ := fun k ↦
    Complex.exp (-(Real.pi : ℂ) * (k : ℂ) ^ 2 / (t : ℂ) +
      2 * (Real.pi : ℂ) * I * (k : ℂ) * (x₀ : ℂ))
  have hg_sum : Summable g := by
    refine (summable_exp_neg_sq_int (by positivity : 0 < Real.pi / t)).of_norm_bounded fun k ↦ ?_
    dsimp only [g]
    rw [Complex.norm_exp]
    have hre : (-(Real.pi : ℂ) * (k : ℂ) ^ 2 / (t : ℂ) +
        2 * (Real.pi : ℂ) * I * (k : ℂ) * (x₀ : ℂ)).re = -(Real.pi / t) * (k : ℝ) ^ 2 := by
      have h1 : -(Real.pi : ℂ) * (k : ℂ) ^ 2 / (t : ℂ) =
          ((-Real.pi * (k : ℝ) ^ 2 / t : ℝ) : ℂ) := by push_cast; rfl
      have h2 : 2 * (Real.pi : ℂ) * I * (k : ℂ) * (x₀ : ℂ) =
          ((2 * Real.pi * (k : ℝ) * x₀ : ℝ) : ℂ) * I := by push_cast; ring
      rw [add_re, h1, h2, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]
      ring
    rw [hre]
  change ∑' k : ℤ, g k = _
  have hg_pos : Summable fun k : ℕ+ ↦ g k :=
    hg_sum.comp_injective (fun a b (h : (a : ℤ) = (b : ℤ)) ↦ PNat.coe_injective (by omega))
  have hg_neg : Summable fun k : ℕ+ ↦ g (-k) :=
    hg_sum.comp_injective
      (neg_injective.comp fun a b (h : (a : ℤ) = (b : ℤ)) ↦ PNat.coe_injective (by omega))
  rw [tsum_int_eq_zero_add_tsum_pnat hg_sum, add_assoc, ← hg_pos.tsum_add hg_neg]
  have hg0 : g 0 = 1 := by simp [g]
  have hg_pair (k : ℕ+) : g k + g (-k) =
      2 * ((Real.cos (2 * Real.pi * (k : ℝ) * (n : ℝ) * τ.re) : ℂ) *
        (Real.exp (-Real.pi * (k : ℝ) ^ 2 / t) : ℂ)) := by
    have hk_arg : (-(Real.pi : ℂ) * ((k : ℤ) : ℂ) ^ 2 / (t : ℂ) +
        2 * (Real.pi : ℂ) * I * ((k : ℤ) : ℂ) * (x₀ : ℂ)) =
        ((-Real.pi * (k : ℝ) ^ 2 / t : ℝ) : ℂ) +
          ((2 * Real.pi * (k : ℝ) * x₀ : ℝ) : ℂ) * I := by
      push_cast; ring
    have hnegk_arg : (-(Real.pi : ℂ) * ((-k : ℤ) : ℂ) ^ 2 / (t : ℂ) +
        2 * (Real.pi : ℂ) * I * ((-k : ℤ) : ℂ) * (x₀ : ℂ)) =
        ((-Real.pi * (k : ℝ) ^ 2 / t : ℝ) : ℂ) +
          (-((2 * Real.pi * (k : ℝ) * x₀ : ℝ) : ℂ)) * I := by
      push_cast; ring
    dsimp only [g]
    rw [hk_arg, hnegk_arg, Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp, ← mul_add,
      ← Complex.two_cos, ← Complex.ofReal_cos]
    simp only [x₀, ← mul_assoc]
    ring
  rw [hg0, tsum_congr hg_pair, tsum_mul_left]


private def nzIntEquivPNatSum : {n : ℤ // n ≠ 0} ≃ ℕ+ ⊕ ℕ+ where
  toFun x := if h : 0 < x.1 then Sum.inl ⟨x.1.toNat, by omega⟩
    else Sum.inr ⟨(-x.1).toNat, by have := x.2; omega⟩
  invFun
    | Sum.inl k => ⟨(k : ℤ), Int.natCast_ne_zero.mpr k.ne_zero⟩
    | Sum.inr k => ⟨-(k : ℤ), neg_ne_zero.mpr (Int.natCast_ne_zero.mpr k.ne_zero)⟩
  left_inv x := by
    rcases x with ⟨n, hn⟩
    by_cases h : 0 < n
    · simp only [h, ↓reduceDIte]
      exact Subtype.ext (Int.toNat_of_nonneg h.le)
    · simp only [h, ↓reduceDIte]
      have hle : 0 ≤ -n := by omega
      exact Subtype.ext (by simp [Int.toNat_of_nonneg hle])
  right_inv s := by
    rcases s with k | k
    · have hk : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.mpr k.pos
      simp only [hk, ↓reduceDIte]
      congr 1
    · have hk : ¬ (0 : ℤ) < -(k : ℤ) := by have := k.pos; omega
      simp only [hk, ↓reduceDIte]
      congr 1
      exact PNat.coe_injective (by simp)

private def latticeNonzeroSplit :
    {v : ℤ × ℤ // v ≠ 0} ≃ {m : ℤ // m ≠ 0} ⊕ (ℤ × {n : ℤ // n ≠ 0}) where
  toFun v := if hn : v.1.2 = 0 then Sum.inl ⟨v.1.1, fun hm ↦ v.2 (Prod.ext hm hn)⟩
    else Sum.inr (v.1.1, ⟨v.1.2, hn⟩)
  invFun
    | Sum.inl m => ⟨(m.1, 0), fun h ↦ m.2 (congrArg Prod.fst h)⟩
    | Sum.inr p => ⟨(p.1, p.2.1), fun h ↦ p.2.2 (congrArg Prod.snd h)⟩
  left_inv v := by
    by_cases hn : v.1.2 = 0
    · simp only [hn, ↓reduceDIte]; ext <;> simp [hn]
    · simp only [hn, ↓reduceDIte]
  right_inv x := by
    rcases x with m | ⟨m, n⟩
    · simp
    · simp [n.2]

private lemma ofReal_sq_cpow_neg (x : ℝ) (hx : 0 < x) (s : ℂ) :
    ((x ^ 2 : ℝ) : ℂ) ^ (-s) = 1 / (x : ℂ) ^ (2 * s) := by
  have hx2 : ((x ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hx).ne'
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [Complex.cpow_def_of_ne_zero hx2, one_div, ← Complex.cpow_neg,
    Complex.cpow_def_of_ne_zero hx0]
  congr 1
  rw [← Complex.ofReal_log (sq_pos_of_pos hx).le, ← Complex.ofReal_log hx.le,
    Real.log_pow, Nat.cast_ofNat, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

private lemma tsum_pnat_one_div_cpow {z : ℂ} (hz : 1 < z.re) :
    ∑' n : ℕ+, 1 / (n : ℂ) ^ z = riemannZeta z := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hz]
  refine (tsum_congr fun n : ℕ+ ↦ ?_).trans
    (Equiv.pnatEquivNat.tsum_eq fun m : ℕ ↦ 1 / ((m : ℂ) + 1) ^ z)
  simp only [Equiv.pnatEquivNat_apply]
  have hn : ((n.natPred : ℂ) + 1) = ((n : ℕ) : ℂ) := by
    exact_mod_cast PNat.natPred_add_one n
  rw [hn]

private lemma lattice_row_tsum_mellin (τ : UpperHalfPlane) (n : ℕ+) {s : ℂ} (hs : 1 < s.re)
    (hrow_sum : Summable fun m : ℤ ↦
      (‖(m : ℂ) + (n : ℂ) * (τ : ℂ)‖ ^ 2 : ℂ) ^ (-s)) :
    ∑' m : ℤ, (‖(m : ℂ) + (n : ℂ) * (τ : ℂ)‖ ^ 2 : ℂ) ^ (-s) =
      (Real.pi : ℂ) ^ s * (Complex.Gamma s)⁻¹ *
        (mellin (fun t : ℝ ↦ ∑' m : ℤ,
          (Real.exp (-Real.pi * ‖(m : ℂ) + (n : ℂ) * (τ : ℂ)‖ ^ 2 * t) : ℂ)) s) := by
  let q : ℤ → ℝ := fun m ↦ ‖(m : ℂ) + (n : ℂ) * (τ : ℂ)‖ ^ 2
  have hq_pos (m : ℤ) : 0 < q m := by
    refine sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ ?_)
    have him := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, zero_mul, add_zero, zero_add,
      UpperHalfPlane.coe_im, Complex.zero_im, Complex.natCast_im, Complex.natCast_re] at him
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
    exact absurd him (mul_ne_zero hn τ.im_ne_zero)
  have hF : ∀ t ∈ Ioi (0 : ℝ),
      HasSum (fun m : ℤ ↦ (1 : ℂ) * Real.exp (-Real.pi * q m * t))
        (∑' m : ℤ, (Real.exp (-Real.pi * q m * t) : ℂ)) := by
    intro t ht
    simpa only [one_mul] using (summable_exp_neg_lattice_row τ n ht).hasSum
  have h_sum : Summable fun m : ℤ ↦ ‖(1 : ℂ)‖ / (q m) ^ s.re := by
    refine hrow_sum.norm.congr fun m ↦ ?_
    rw [← Complex.ofReal_pow, Complex.norm_cpow_eq_rpow_re_of_pos (hq_pos m), Complex.neg_re,
      Real.rpow_neg (hq_pos m).le, norm_one, inv_eq_one_div]
  have hm := hasSum_mellin_pi_mul (fun m ↦ Or.inr (hq_pos m)) (by linarith : 0 < s.re) hF h_sum
  have hm_mul : HasSum
      (fun m : ℤ ↦ ((Real.pi : ℂ) ^ (-s) * Complex.Gamma s) * ((q m : ℂ) ^ (-s)))
      (mellin (fun t : ℝ ↦ ∑' m : ℤ, (Real.exp (-Real.pi * q m * t) : ℂ)) s) := by
    refine hm.congr_fun fun m ↦ ?_
    rw [mul_one, div_eq_mul_inv, Complex.cpow_neg ((q m : ℂ)) s]
  have heq : ((Real.pi : ℂ) ^ (-s) * Complex.Gamma s) * ∑' m : ℤ, (q m : ℂ) ^ (-s) =
      mellin (fun t : ℝ ↦ ∑' m : ℤ, (Real.exp (-Real.pi * q m * t) : ℂ)) s := by
    rw [← tsum_mul_left]
    exact hm_mul.tsum_eq
  have hG_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hlhs : (∑' m : ℤ, (‖(m : ℂ) + (n : ℂ) * (τ : ℂ)‖ ^ 2 : ℂ) ^ (-s)) =
      ∑' m : ℤ, (q m : ℂ) ^ (-s) := by
    refine tsum_congr fun m ↦ ?_
    dsimp only [q]
    rw [Complex.ofReal_pow]
  rw [hlhs]
  calc
    ∑' m : ℤ, (q m : ℂ) ^ (-s)
      = ((Real.pi : ℂ) ^ s * (Real.pi : ℂ) ^ (-s)) *
          ((Complex.Gamma s)⁻¹ * Complex.Gamma s) * ∑' m : ℤ, (q m : ℂ) ^ (-s) := by
        rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), add_neg_cancel,
          Complex.cpow_zero, one_mul, inv_mul_cancel₀ hG_ne, one_mul]
    _ = (Real.pi : ℂ) ^ s * (Complex.Gamma s)⁻¹ *
          (((Real.pi : ℂ) ^ (-s) * Complex.Gamma s) * ∑' m : ℤ, (q m : ℂ) ^ (-s)) := by ring
    _ = (Real.pi : ℂ) ^ s * (Complex.Gamma s)⁻¹ *
          mellin (fun t : ℝ ↦ ∑' m : ℤ, (Real.exp (-Real.pi * q m * t) : ℂ)) s := by
        rw [heq]

private lemma mellin_lattice_row_eq (τ : UpperHalfPlane) (n : ℕ+) {s : ℂ} (hs : 1 < s.re) :
    mellin (fun t : ℝ ↦ ∑' m : ℤ,
        (Real.exp (-Real.pi * ‖(m : ℂ) + (n : ℂ) * (τ : ℂ)‖ ^ 2 * t) : ℂ)) s =
      (Real.pi : ℂ) ^ (-(s - 1 / 2)) * Complex.Gamma (s - 1 / 2) *
        ((n : ℂ) * (τ.im : ℂ)) ^ (1 - 2 * s) +
        2 * ∑' k : ℕ+, epsteinLatticeZetaKTerm τ s n k := by
  let a : ℝ := Real.pi * ((n : ℝ) * τ.im) ^ 2
  have ha : 0 < a := by positivity
  have hs_half : 0 < (s - 1 / 2).re := by
    rw [sub_re, div_ofNat_re, one_re]
    norm_num
    linarith
  let H : Unit ⊕ ℕ+ → ℝ → ℂ
    | Sum.inl () => fun t ↦ (t : ℂ) ^ (s - 3 / 2 : ℂ) * (Real.exp (-a * t) : ℂ)
    | Sum.inr k => fun t ↦ 2 * ((Real.cos (2 * Real.pi * (k : ℝ) * (n : ℝ) * τ.re) : ℂ) *
        ((t : ℂ) ^ (s - 3 / 2 : ℂ) *
          (Real.exp (-Real.pi * t * ((n : ℝ) * τ.im) ^ 2 - Real.pi * (k : ℝ) ^ 2 / t) : ℂ)))
  have hH0_int : IntegrableOn (H (Sum.inl ())) (Ioi 0) := by
    have hcont : ContinuousOn (H (Sum.inl ())) (Ioi 0) := by
      refine ContinuousOn.mul (continuousOn_of_forall_continuousAt fun t (ht : 0 < t) ↦
        continuousAt_ofReal_cpow_const _ _ (Or.inr ht.ne')) ?_
      exact Complex.continuous_ofReal.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id))
    have hreal : IntegrableOn (fun t : ℝ ↦ t ^ (s.re - 3 / 2) * Real.exp (-a * t)) (Ioi 0) := by
      have hg := Real.GammaIntegral_convergent hs_half
      have hre' : (s - 1 / 2).re - 1 = s.re - 3 / 2 := by
        simp only [sub_re, div_ofNat_re, one_re]
        ring
      rw [hre'] at hg
      rw [← mul_zero a, ← integrableOn_Ioi_comp_mul_left_iff _ _ ha] at hg
      have hg' : IntegrableOn
          (fun x : ℝ ↦ a ^ (-(s.re - 3 / 2)) * (Real.exp (-(a * x)) * (a * x) ^ (s.re - 3 / 2)))
          (Ioi 0) :=
        hg.const_mul (a ^ (-(s.re - 3 / 2)))
      refine hg'.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [mul_comm (Real.exp _), Real.mul_rpow ha.le ht.le, ← mul_assoc,
        Real.rpow_neg ha.le, ← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos ha _).ne',
        one_mul, neg_mul]
    refine hreal.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ ?_
    have hre : (s - 3 / 2 : ℂ).re = s.re - 3 / 2 := by
      simp only [sub_re, div_ofNat_re]; norm_num
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, hre, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have hH_int : ∀ i : Unit ⊕ ℕ+, Integrable (H i) (volume.restrict (Ioi 0))
    | Sum.inl () => hH0_int
    | Sum.inr k => ((epsteinKIntegrand_integrable τ s n k).const_mul _).const_mul 2
  have hH_sum : Summable fun i : Unit ⊕ ℕ+ ↦ ∫ t in Ioi (0 : ℝ), ‖H i t‖ := by
    refine Summable.sum _ Summable.of_finite ?_
    have hdom : Summable fun k : ℕ+ ↦
        2 * (epsteinKStripBound τ s.re s.re * Real.exp (-Real.pi * (n : ℝ) * (k : ℝ) * τ.im)) := by
      refine (((summable_exp_neg_pnat (by positivity : 0 < Real.pi * (n : ℝ) * τ.im)).mul_left
        (epsteinKStripBound τ s.re s.re)).mul_left 2).congr fun k ↦ ?_
      congr 3
      ring
    refine hdom.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have hbd (t : ℝ) : ‖H (Sum.inr k) t‖ ≤
        2 * ‖(t : ℂ) ^ (s - 3 / 2 : ℂ) *
          (Real.exp (-Real.pi * t * ((n : ℝ) * τ.im) ^ 2 -
            Real.pi * (k : ℝ) ^ 2 / t) : ℂ)‖ := by
      dsimp only [H]
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
      gcongr
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
    have hint_l : IntegrableOn (fun t : ℝ ↦ ‖H (Sum.inr k) t‖) (Ioi (0 : ℝ)) :=
      (hH_int (Sum.inr k)).norm
    have hint_r : IntegrableOn (fun t : ℝ ↦ 2 * ‖(t : ℂ) ^ (s - 3 / 2 : ℂ) *
        (Real.exp (-Real.pi * t * ((n : ℝ) * τ.im) ^ 2 -
          Real.pi * (k : ℝ) ^ 2 / t) : ℂ)‖) (Ioi (0 : ℝ)) :=
      (epsteinKIntegrand_integrable τ s n k).norm.const_mul 2
    calc
      ∫ t in Ioi (0 : ℝ), ‖H (Sum.inr k) t‖
        ≤ ∫ t in Ioi (0 : ℝ), 2 * ‖(t : ℂ) ^ (s - 3 / 2 : ℂ) *
            (Real.exp (-Real.pi * t * ((n : ℝ) * τ.im) ^ 2 -
              Real.pi * (k : ℝ) ^ 2 / t) : ℂ)‖ :=
          setIntegral_mono_on hint_l hint_r measurableSet_Ioi fun t _ ↦ hbd t
      _ = 2 * ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 3 / 2 : ℂ) *
            (Real.exp (-Real.pi * t * ((n : ℝ) * τ.im) ^ 2 -
              Real.pi * (k : ℝ) ^ 2 / t) : ℂ)‖ := integral_const_mul _ _
      _ ≤ 2 * (epsteinKStripBound τ s.re s.re *
            Real.exp (-Real.pi * (n : ℝ) * (k : ℝ) * τ.im)) :=
          mul_le_mul_of_nonneg_left (integral_norm_epsteinKIntegrand_le τ le_rfl le_rfl n k)
            zero_le_two
  have hswap := integral_tsum_of_summable_integral_norm hH_int hH_sum
  have hlhs : mellin (fun t : ℝ ↦ ∑' m : ℤ,
      (Real.exp (-Real.pi * ‖(m : ℂ) + (n : ℂ) * (τ : ℂ)‖ ^ 2 * t) : ℂ)) s =
      ∫ t in Ioi (0 : ℝ), ∑' i : Unit ⊕ ℕ+, H i t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    simp only [smul_eq_mul]
    rw [tsum_exp_neg_lattice_row τ n ht]
    have hsum_k : Summable fun k : ℕ+ ↦ H (Sum.inr k) t := by
      have h0 := (summable_cos_exp_neg_sq_pnat (2 * Real.pi * (n : ℝ) * τ.re)
        (by positivity : 0 < Real.pi / t)).mul_left
        (2 * ((t : ℂ) ^ (s - 3 / 2 : ℂ) * (Real.exp (-a * t) : ℂ)))
      refine h0.congr fun k ↦ ?_
      dsimp only [H]
      simp_rw [Complex.ofReal_exp]
      have harg : (-Real.pi * t * ((n : ℝ) * τ.im) ^ 2 - Real.pi * (k : ℝ) ^ 2 / t : ℝ) =
          (-a * t : ℝ) + (-(Real.pi / t) * (k : ℝ) ^ 2 : ℝ) := by
        simp only [a]; ring
      rw [show Complex.exp ((-Real.pi * t * ((n : ℝ) * τ.im) ^ 2 -
            Real.pi * (k : ℝ) ^ 2 / t : ℝ) : ℂ) =
          Complex.exp ((-a * t : ℝ) : ℂ) * Complex.exp ((-(Real.pi / t) * (k : ℝ) ^ 2 : ℝ) : ℂ)
        from by rw [← Complex.exp_add, ← Complex.ofReal_add, harg]]
      have hcos_arg : 2 * Real.pi * (k : ℝ) * (n : ℝ) * τ.re =
          2 * Real.pi * (n : ℝ) * τ.re * (k : ℝ) := by ring
      rw [hcos_arg]
      ring
    rw [Summable.tsum_sum Summable.of_finite hsum_k,
      tsum_eq_single () fun u hu ↦ absurd (Subsingleton.elim u ()) hu]
    have hcpow : (t : ℂ) ^ (s - 1) * (t : ℂ) ^ (-(1 / 2 : ℂ)) = (t : ℂ) ^ (s - 3 / 2 : ℂ) := by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.ne')]
      congr 1
      ring
    let S : ℂ := ∑' k : ℕ+,
      (Real.cos (2 * Real.pi * (k : ℝ) * (n : ℝ) * τ.re) : ℂ) *
        (Real.exp (-Real.pi * (k : ℝ) ^ 2 / t) : ℂ)
    have hpull : 2 * ((t : ℂ) ^ (s - 3 / 2 : ℂ) * (Real.exp (-a * t) : ℂ)) * S =
        ∑' k : ℕ+, H (Sum.inr k) t := by
      dsimp only [S]
      rw [← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      dsimp only [H]
      simp_rw [Complex.ofReal_exp]
      have harg : (-Real.pi * t * ((n : ℝ) * τ.im) ^ 2 - Real.pi * (k : ℝ) ^ 2 / t : ℝ) =
          (-a * t : ℝ) + (-Real.pi * (k : ℝ) ^ 2 / t : ℝ) := by
        simp only [a]; ring
      rw [show Complex.exp ((-Real.pi * t * ((n : ℝ) * τ.im) ^ 2 -
            Real.pi * (k : ℝ) ^ 2 / t : ℝ) : ℂ) =
          Complex.exp ((-a * t : ℝ) : ℂ) * Complex.exp ((-Real.pi * (k : ℝ) ^ 2 / t : ℝ) : ℂ)
        from by rw [← Complex.exp_add, ← Complex.ofReal_add, harg]]
      ring
    change (t : ℂ) ^ (s - 1) * ((t : ℂ) ^ (-(1 / 2 : ℂ)) *
        (Real.exp (-Real.pi * ((n : ℝ) * τ.im) ^ 2 * t) : ℂ) * (1 + 2 * S)) = _
    rw [show -Real.pi * ((n : ℝ) * τ.im) ^ 2 * t = -a * t from by simp only [a]; ring]
    calc
      (t : ℂ) ^ (s - 1) * ((t : ℂ) ^ (-(1 / 2 : ℂ)) * (Real.exp (-a * t) : ℂ) * (1 + 2 * S))
        = ((t : ℂ) ^ (s - 1) * (t : ℂ) ^ (-(1 / 2 : ℂ))) * (Real.exp (-a * t) : ℂ) *
            (1 + 2 * S) := by ring
      _ = H (Sum.inl ()) t + 2 * ((t : ℂ) ^ (s - 3 / 2 : ℂ) * (Real.exp (-a * t) : ℂ)) * S := by
            rw [hcpow]; dsimp only [H]; ring
      _ = H (Sum.inl ()) t + ∑' k : ℕ+, H (Sum.inr k) t := by rw [hpull]
  rw [hlhs, ← hswap]
  have hsum_int : Summable fun i : Unit ⊕ ℕ+ ↦ ∫ t in Ioi (0 : ℝ), H i t :=
    hH_sum.of_norm_bounded fun i ↦ norm_integral_le_integral_norm _
  rw [Summable.tsum_sum Summable.of_finite (hsum_int.comp_injective Sum.inr_injective),
    tsum_eq_single () fun u hu ↦ absurd (Subsingleton.elim u ()) hu]
  have h0_val : ∫ t in Ioi (0 : ℝ), H (Sum.inl ()) t =
      (Real.pi : ℂ) ^ (-(s - 1 / 2)) * Complex.Gamma (s - 1 / 2) *
        ((n : ℂ) * (τ.im : ℂ)) ^ (1 - 2 * s) := by
    have hint := integral_cpow_mul_exp_neg_mul_Ioi hs_half ha
    have hfun : (fun t : ℝ ↦ H (Sum.inl ()) t) =
        fun t : ℝ ↦ (t : ℂ) ^ (s - 1 / 2 - 1) * Complex.exp (-((a : ℂ) * (t : ℂ))) := by
      ext t
      dsimp only [H]
      rw [Complex.ofReal_exp]
      congr 2
      · ring
      · push_cast; ring
    rw [hfun, hint]
    have ha_pow : (1 / (a : ℂ)) ^ (s - 1 / 2) =
        (Real.pi : ℂ) ^ (-(s - 1 / 2)) * ((n : ℂ) * (τ.im : ℂ)) ^ (1 - 2 * s) := by
      have ha_eq : (a : ℂ) = (Real.pi : ℂ) * (((n : ℝ) * τ.im) ^ 2 : ℝ) := by
        simp only [a]; push_cast; rfl
      rw [one_div, Complex.inv_cpow_ofReal_nonneg ha.le, ← Complex.cpow_neg, ha_eq,
        Complex.mul_cpow_ofReal_nonneg Real.pi_pos.le (sq_nonneg _)]
      congr 1
      have hny : 0 < (n : ℝ) * τ.im := by positivity
      have hny2 : ((((n : ℝ) * τ.im) ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hny).ne'
      have hny0 : ((n : ℂ) * (τ.im : ℂ)) ≠ 0 := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
        exact Complex.ofReal_ne_zero.mpr hny.ne'
      rw [Complex.cpow_def_of_ne_zero hny2, Complex.cpow_def_of_ne_zero hny0]
      congr 1
      have hlog : Complex.log ((((n : ℝ) * τ.im) ^ 2 : ℝ) : ℂ) =
          2 * Complex.log ((n : ℂ) * (τ.im : ℂ)) := by
        rw [← Complex.ofReal_log (sq_pos_of_pos hny).le, Real.log_pow, Nat.cast_ofNat,
          Complex.ofReal_mul, Complex.ofReal_ofNat, ← Complex.ofReal_natCast,
          ← Complex.ofReal_mul, Complex.ofReal_log hny.le]
      rw [hlog]
      ring
    rw [ha_pow]
    ring
  have hk_val : ∑' k : ℕ+, ∫ t in Ioi (0 : ℝ), H (Sum.inr k) t =
      2 * ∑' k : ℕ+, epsteinLatticeZetaKTerm τ s n k := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    dsimp only [H]
    rw [integral_const_mul, integral_const_mul, epsteinLatticeZetaKTerm_def]
  rw [h0_val, hk_val]

private lemma summable_epstein_lattice_row (τ : UpperHalfPlane) (n : ℕ+) {s : ℂ}
    (hs : 1 < s.re) :
    Summable fun m : ℤ ↦ (‖(m : ℂ) + (n : ℂ) * (τ : ℂ)‖ ^ 2 : ℂ) ^ (-s) := by
  have h1 := (summable_epsteinLatticeZeta τ hs).comp_injective
    (i := fun m : ℤ ↦ (⟨(m, (n : ℤ)), fun h ↦
      (Int.natCast_ne_zero.mpr n.ne_zero) (congrArg Prod.snd h)⟩ : {v : ℤ × ℤ // v ≠ 0}))
    fun _ _ h ↦ congrArg (fun v : {v : ℤ × ℤ // v ≠ 0} ↦ v.1.1) h
  simpa only [Function.comp_def, Int.cast_natCast] using h1

private lemma epstein_left_tsum_eq (τ : UpperHalfPlane) {s : ℂ} (hs : 1 < s.re)
    (hleft_sum : Summable fun m : {m : ℤ // m ≠ 0} ↦
      (‖((latticeNonzeroSplit.symm (Sum.inl m)).1.1 : ℂ) +
        ((latticeNonzeroSplit.symm (Sum.inl m)).1.2 : ℂ) * (τ : ℂ)‖ ^ 2 : ℂ) ^ (-s)) :
    (∑' m : {m : ℤ // m ≠ 0},
      (‖((latticeNonzeroSplit.symm (Sum.inl m)).1.1 : ℂ) +
        ((latticeNonzeroSplit.symm (Sum.inl m)).1.2 : ℂ) * (τ : ℂ)‖ ^ 2 : ℂ) ^ (-s)) =
      2 * riemannZeta (2 * s) := by
  let g₁ : ℕ+ ⊕ ℕ+ → ℂ := fun x ↦
    (‖((latticeNonzeroSplit.symm (Sum.inl (nzIntEquivPNatSum.symm x))).1.1 : ℂ) +
      ((latticeNonzeroSplit.symm (Sum.inl (nzIntEquivPNatSum.symm x))).1.2 : ℂ) *
        (τ : ℂ)‖ ^ 2 : ℂ) ^ (-s)
  have hg₁_sum : Summable g₁ := (nzIntEquivPNatSum.symm.summable_iff).mpr hleft_sum
  have hg₁_eq : ∀ k : ℕ+, g₁ (Sum.inl k) = 1 / (k : ℂ) ^ (2 * s) ∧
      g₁ (Sum.inr k) = 1 / (k : ℂ) ^ (2 * s) := by
    intro k
    have hk : (0 : ℝ) < (k : ℝ) := by positivity
    have hterm (z : ℤ) (hz : (z : ℝ) ^ 2 = (k : ℝ) ^ 2) :
        (‖(z : ℂ) + ((0 : ℤ) : ℂ) * (τ : ℂ)‖ ^ 2 : ℂ) ^ (-s) = 1 / (k : ℂ) ^ (2 * s) := by
      rw [Int.cast_zero, zero_mul, add_zero, ← Complex.ofReal_intCast, Complex.norm_real,
        Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs, hz]
      exact ofReal_sq_cpow_neg k hk s
    refine ⟨hterm k (by simp), hterm (-k) (by simp)⟩
  rw [← nzIntEquivPNatSum.symm.tsum_eq,
    Summable.tsum_sum (hg₁_sum.comp_injective Sum.inl_injective)
      (hg₁_sum.comp_injective Sum.inr_injective)]
  have hl : ∑' k : ℕ+, g₁ (Sum.inl k) = riemannZeta (2 * s) := by
    rw [tsum_congr fun k ↦ (hg₁_eq k).1]
    exact tsum_pnat_one_div_cpow (by simpa using by linarith)
  have hr : ∑' k : ℕ+, g₁ (Sum.inr k) = riemannZeta (2 * s) := by
    rw [tsum_congr fun k ↦ (hg₁_eq k).2]
    exact tsum_pnat_one_div_cpow (by simpa using by linarith)
  rw [hl, hr, ← two_mul]

private lemma epstein_right_tsum_eq (τ : UpperHalfPlane) {s : ℂ}
    (hright_sum : Summable fun p : ℤ × {n : ℤ // n ≠ 0} ↦
      (‖((latticeNonzeroSplit.symm (Sum.inr p)).1.1 : ℂ) +
        ((latticeNonzeroSplit.symm (Sum.inr p)).1.2 : ℂ) * (τ : ℂ)‖ ^ 2 : ℂ) ^ (-s)) :
    (∑' p : ℤ × {n : ℤ // n ≠ 0},
      (‖((latticeNonzeroSplit.symm (Sum.inr p)).1.1 : ℂ) +
        ((latticeNonzeroSplit.symm (Sum.inr p)).1.2 : ℂ) * (τ : ℂ)‖ ^ 2 : ℂ) ^ (-s)) =
      2 * ∑' n : ℕ+, ∑' m : ℤ, (‖(m : ℂ) + (n : ℂ) * (τ : ℂ)‖ ^ 2 : ℂ) ^ (-s) := by
  let e2 : ℤ × {n : ℤ // n ≠ 0} ≃ (ℕ+ × ℤ) ⊕ (ℕ+ × ℤ) :=
    { toFun := fun p ↦
        Sum.elim (fun k ↦ Sum.inl (k, p.1)) (fun k ↦ Sum.inr (k, -p.1)) (nzIntEquivPNatSum p.2)
      invFun := Sum.elim (fun p ↦ (p.2, nzIntEquivPNatSum.symm (Sum.inl p.1)))
        (fun p ↦ (-p.2, nzIntEquivPNatSum.symm (Sum.inr p.1)))
      left_inv := fun ⟨m, n⟩ ↦ by
        dsimp only
        rcases h : nzIntEquivPNatSum n with k | k
        · simp only [Sum.elim_inl]
          rw [← h, Equiv.symm_apply_apply]
        · simp only [Sum.elim_inr, neg_neg]
          rw [← h, Equiv.symm_apply_apply]
      right_inv := fun x ↦ by
        rcases x with ⟨k, m⟩ | ⟨k, m⟩ <;> simp }
  let g₂ : (ℕ+ × ℤ) ⊕ (ℕ+ × ℤ) → ℂ := fun x ↦
    (‖((latticeNonzeroSplit.symm (Sum.inr (e2.symm x))).1.1 : ℂ) +
      ((latticeNonzeroSplit.symm (Sum.inr (e2.symm x))).1.2 : ℂ) * (τ : ℂ)‖ ^ 2 : ℂ) ^ (-s)
  have hg₂_sum : Summable g₂ := (e2.symm.summable_iff).mpr hright_sum
  have hg₂_inl (p : ℕ+ × ℤ) :
      g₂ (Sum.inl p) = (‖(p.2 : ℂ) + (p.1 : ℂ) * (τ : ℂ)‖ ^ 2 : ℂ) ^ (-s) := by
    dsimp only [g₂, e2, latticeNonzeroSplit, nzIntEquivPNatSum]
    simp only [Equiv.coe_fn_symm_mk, Sum.elim_inl, Int.cast_natCast]
  have hg₂_inr (p : ℕ+ × ℤ) :
      g₂ (Sum.inr p) = (‖(p.2 : ℂ) + (p.1 : ℂ) * (τ : ℂ)‖ ^ 2 : ℂ) ^ (-s) := by
    dsimp only [g₂, e2, latticeNonzeroSplit, nzIntEquivPNatSum]
    simp only [Equiv.coe_fn_symm_mk, Sum.elim_inr]
    have hneg : ‖((-p.2 : ℤ) : ℂ) + ((-(p.1 : ℤ) : ℤ) : ℂ) * (τ : ℂ)‖ =
        ‖(p.2 : ℂ) + (p.1 : ℂ) * (τ : ℂ)‖ := by
      rw [← norm_neg]
      congr 1
      push_cast
      ring
    rw [hneg]
  have hp_sum : Summable fun p : ℕ+ × ℤ ↦
      (‖(p.2 : ℂ) + (p.1 : ℂ) * (τ : ℂ)‖ ^ 2 : ℂ) ^ (-s) :=
    (hg₂_sum.comp_injective Sum.inl_injective).congr fun p ↦ hg₂_inl p
  rw [← e2.symm.tsum_eq,
    Summable.tsum_sum (hg₂_sum.comp_injective Sum.inl_injective)
      (hg₂_sum.comp_injective Sum.inr_injective)]
  have hl : (∑' p : ℕ+ × ℤ, g₂ (Sum.inl p)) =
      ∑' p : ℕ+ × ℤ, (‖(p.2 : ℂ) + (p.1 : ℂ) * (τ : ℂ)‖ ^ 2 : ℂ) ^ (-s) :=
    tsum_congr hg₂_inl
  have hr : (∑' p : ℕ+ × ℤ, g₂ (Sum.inr p)) =
      ∑' p : ℕ+ × ℤ, (‖(p.2 : ℂ) + (p.1 : ℂ) * (τ : ℂ)‖ ^ 2 : ℂ) ^ (-s) :=
    tsum_congr hg₂_inr
  rw [hl, hr, ← two_mul, hp_sum.tsum_prod' hp_sum.prod_factor]

/-- On the half-plane $\mathrm{Re}(s) > 1$, the analytic continuation
`Complex.epsteinLatticeZetaCont` agrees with the 2D lattice Epstein zeta series
`Complex.epsteinLatticeZeta`. -/
theorem epsteinLatticeZetaCont_eq (τ : UpperHalfPlane) {s : ℂ} (hs : 1 < s.re) :
    epsteinLatticeZetaCont τ s = epsteinLatticeZeta τ s := by
  let f : {v : ℤ × ℤ // v ≠ 0} → ℂ := fun v ↦
    (‖(v.1.1 : ℂ) + (v.1.2 : ℂ) * (τ : ℂ)‖ ^ 2 : ℂ) ^ (-s)
  have hf_sum : Summable f := summable_epsteinLatticeZeta τ hs
  have hf_split : Summable (f ∘ latticeNonzeroSplit.symm) :=
    (latticeNonzeroSplit.symm.summable_iff).mpr hf_sum
  have hleft_sum : Summable (f ∘ latticeNonzeroSplit.symm ∘ Sum.inl) :=
    hf_split.comp_injective Sum.inl_injective
  have hright_sum : Summable (f ∘ latticeNonzeroSplit.symm ∘ Sum.inr) :=
    hf_split.comp_injective Sum.inr_injective
  have hleft_eq := epstein_left_tsum_eq τ hs hleft_sum
  have hright_eq := epstein_right_tsum_eq τ hright_sum
  have hrows : ∀ n : ℕ+,
      ∑' m : ℤ, (‖(m : ℂ) + (n : ℂ) * (τ : ℂ)‖ ^ 2 : ℂ) ^ (-s) =
        (Real.pi : ℂ) ^ (1 / 2 : ℂ) * (Complex.Gamma (s - 1 / 2) * (Complex.Gamma s)⁻¹) *
          (τ.im : ℂ) ^ (1 - 2 * s) * (1 / (n : ℂ) ^ (2 * s - 1)) +
          2 * ((Real.pi : ℂ) ^ s * (Complex.Gamma s)⁻¹) *
            ∑' k : ℕ+, epsteinLatticeZetaKTerm τ s n k := by
    intro n
    have hp_row := summable_epstein_lattice_row τ n hs
    rw [lattice_row_tsum_mellin τ n hs hp_row, mellin_lattice_row_eq τ n hs]
    have hpi_comb : (Real.pi : ℂ) ^ s * (Real.pi : ℂ) ^ (-(s - 1 / 2)) =
        (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
      congr 1
      ring
    have hny_pow : ((n : ℂ) * (τ.im : ℂ)) ^ (1 - 2 * s) =
        (τ.im : ℂ) ^ (1 - 2 * s) * (1 / (n : ℂ) ^ (2 * s - 1)) := by
      calc
        ((n : ℂ) * (τ.im : ℂ)) ^ (1 - 2 * s)
          = (n : ℂ) ^ (1 - 2 * s) * (τ.im : ℂ) ^ (1 - 2 * s) := by
              rw [← Complex.ofReal_natCast,
                Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) τ.im_pos.le,
                Complex.ofReal_natCast]
        _ = (τ.im : ℂ) ^ (1 - 2 * s) * (n : ℂ) ^ (-(2 * s - 1)) := by
              rw [mul_comm, show 1 - 2 * s = -(2 * s - 1) by ring]
        _ = (τ.im : ℂ) ^ (1 - 2 * s) * (1 / (n : ℂ) ^ (2 * s - 1)) := by
              rw [Complex.cpow_neg, one_div]
    rw [mul_add]
    congr 1
    · calc
        (Real.pi : ℂ) ^ s * (Complex.Gamma s)⁻¹ *
            ((Real.pi : ℂ) ^ (-(s - 1 / 2)) * Complex.Gamma (s - 1 / 2) *
              ((n : ℂ) * (τ.im : ℂ)) ^ (1 - 2 * s))
          = ((Real.pi : ℂ) ^ s * (Real.pi : ℂ) ^ (-(s - 1 / 2))) *
              (Complex.Gamma (s - 1 / 2) * (Complex.Gamma s)⁻¹) *
              ((n : ℂ) * (τ.im : ℂ)) ^ (1 - 2 * s) := by ring
        _ = (Real.pi : ℂ) ^ (1 / 2 : ℂ) * (Complex.Gamma (s - 1 / 2) * (Complex.Gamma s)⁻¹) *
              (τ.im : ℂ) ^ (1 - 2 * s) * (1 / (n : ℂ) ^ (2 * s - 1)) := by
              rw [hpi_comb, hny_pow]; ring
    · ring
  have hsum_A : Summable fun n : ℕ+ ↦
      (Real.pi : ℂ) ^ (1 / 2 : ℂ) * (Complex.Gamma (s - 1 / 2) * (Complex.Gamma s)⁻¹) *
        (τ.im : ℂ) ^ (1 - 2 * s) * (1 / (n : ℂ) ^ (2 * s - 1)) := by
    have hzeta_sum : Summable fun n : ℕ+ ↦ 1 / (n : ℂ) ^ (2 * s - 1) := by
      have h1 : Summable fun m : ℕ ↦ 1 / (m : ℂ) ^ (2 * s - 1) :=
        Complex.summable_one_div_nat_cpow.mpr <| by
          simp only [sub_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, one_re]
          linarith
      simpa only [Function.comp_def] using h1.comp_injective PNat.coe_injective
    simpa only [mul_assoc] using hzeta_sum.mul_left
      ((Real.pi : ℂ) ^ (1 / 2 : ℂ) * (Complex.Gamma (s - 1 / 2) * (Complex.Gamma s)⁻¹) *
        (τ.im : ℂ) ^ (1 - 2 * s))
  have hsum_B : Summable fun n : ℕ+ ↦
      2 * ((Real.pi : ℂ) ^ s * (Complex.Gamma s)⁻¹) *
        ∑' k : ℕ+, epsteinLatticeZetaKTerm τ s n k :=
    (summable_epsteinLatticeZetaKTerm τ s).prod.mul_left _
  have hsqrt_pi : (√Real.pi : ℂ) = (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
    norm_num
  have hre_two : 1 < (2 * s - 1).re := by
    simp only [sub_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, one_re]
    linarith
  let S : ℂ := ∑' p : ℕ+ × ℕ+, epsteinLatticeZetaKTerm τ s p.1 p.2
  have hS : (∑' n : ℕ+, ∑' k : ℕ+, epsteinLatticeZetaKTerm τ s n k) = S :=
    ((summable_epsteinLatticeZetaKTerm τ s).tsum_prod'
      (summable_epsteinLatticeZetaKTerm τ s).prod_factor).symm
  rw [epsteinLatticeZeta_def]
  change epsteinLatticeZetaCont τ s = ∑' v, f v
  rw [← latticeNonzeroSplit.symm.tsum_eq, Summable.tsum_sum hleft_sum hright_sum, hleft_eq,
    hright_eq, tsum_congr hrows, hsum_A.tsum_add hsum_B, tsum_mul_left, tsum_mul_left,
    tsum_pnat_one_div_cpow hre_two, hS, epsteinLatticeZetaCont_def, ← hsqrt_pi]
  ring

end AnalyticContinuation

/-- The 2D lattice Epstein zeta series is invariant under integer horizontal translations
$\tau \mapsto \tau + m$ ($m \in \mathbb{Z}$). -/
@[simp]
theorem epsteinLatticeZeta_int_vadd (m : ℤ) (τ : UpperHalfPlane) (s : ℂ) :
    epsteinLatticeZeta ((m : ℝ) +ᵥ τ) s = epsteinLatticeZeta τ s := by
  let e : {v : ℤ × ℤ // v ≠ 0} ≃ {v : ℤ × ℤ // v ≠ 0} :=
    { toFun := fun v ↦ ⟨(v.1.1 - v.1.2 * m, v.1.2), fun h ↦ by
        have h2 : v.1.2 = 0 := congrArg Prod.snd h
        have h1 : v.1.1 = 0 := by
          have := congrArg Prod.fst h
          simp only [h2, zero_mul, sub_zero] at this
          exact this
        exact v.2 (Prod.ext h1 h2)⟩
      invFun := fun v ↦ ⟨(v.1.1 + v.1.2 * m, v.1.2), fun h ↦ by
        have h2 : v.1.2 = 0 := congrArg Prod.snd h
        have h1 : v.1.1 = 0 := by
          have := congrArg Prod.fst h
          simp only [h2, zero_mul, add_zero] at this
          exact this
        exact v.2 (Prod.ext h1 h2)⟩
      left_inv := fun v ↦ Subtype.ext (Prod.ext (by ring) rfl)
      right_inv := fun v ↦ Subtype.ext (Prod.ext (by ring) rfl) }
  rw [epsteinLatticeZeta_def, epsteinLatticeZeta_def, ← e.tsum_eq]
  refine tsum_congr fun v ↦ ?_
  have harg : ((e v).1.1 : ℂ) + ((e v).1.2 : ℂ) * (((m : ℝ) +ᵥ τ : UpperHalfPlane) : ℂ) =
      (v.1.1 : ℂ) + (v.1.2 : ℂ) * (τ : ℂ) := by
    rw [UpperHalfPlane.coe_vadd]
    dsimp only [e, Equiv.coe_fn_mk]
    push_cast
    ring
  rw [harg]

/-- The 2D lattice Epstein zeta series is invariant under unit horizontal translation
$\tau \mapsto \tau + 1$. -/
@[simp]
theorem epsteinLatticeZeta_one_vadd (τ : UpperHalfPlane) (s : ℂ) :
    epsteinLatticeZeta ((1 : ℝ) +ᵥ τ) s = epsteinLatticeZeta τ s := by
  simpa only [Int.cast_one] using epsteinLatticeZeta_int_vadd 1 τ s

/-- Each Fourier-Mellin Bessel term $K_{n,k}(\tau, s)$ is invariant under integer horizontal
translations $\tau \mapsto \tau + m$ ($m \in \mathbb{Z}$). -/
@[simp]
theorem epsteinLatticeZetaKTerm_int_vadd (m : ℤ) (τ : UpperHalfPlane) (s : ℂ) (n k : ℕ+) :
    epsteinLatticeZetaKTerm ((m : ℝ) +ᵥ τ) s n k = epsteinLatticeZetaKTerm τ s n k := by
  rw [epsteinLatticeZetaKTerm_def, epsteinLatticeZetaKTerm_def, UpperHalfPlane.vadd_re,
    UpperHalfPlane.vadd_im]
  have hcos : 2 * Real.pi * (k : ℝ) * (n : ℝ) * ((m : ℝ) + τ.re) =
      2 * Real.pi * (k : ℝ) * (n : ℝ) * τ.re +
        (((k : ℤ) * (n : ℤ) * m : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [hcos, Real.cos_add_int_mul_two_pi]

/-- Each Fourier-Mellin Bessel term $K_{n,k}(\tau, s)$ is invariant under unit horizontal
translation $\tau \mapsto \tau + 1$. -/
@[simp]
theorem epsteinLatticeZetaKTerm_one_vadd (τ : UpperHalfPlane) (s : ℂ) (n k : ℕ+) :
    epsteinLatticeZetaKTerm ((1 : ℝ) +ᵥ τ) s n k = epsteinLatticeZetaKTerm τ s n k := by
  simpa only [Int.cast_one] using epsteinLatticeZetaKTerm_int_vadd 1 τ s n k

/-- The analytic continuation `Complex.epsteinLatticeZetaCont` is invariant under integer
horizontal translations $\tau \mapsto \tau + m$ ($m \in \mathbb{Z}$). -/
@[simp]
theorem epsteinLatticeZetaCont_int_vadd (m : ℤ) (τ : UpperHalfPlane) (s : ℂ) :
    epsteinLatticeZetaCont ((m : ℝ) +ᵥ τ) s = epsteinLatticeZetaCont τ s := by
  rw [epsteinLatticeZetaCont_def, epsteinLatticeZetaCont_def, UpperHalfPlane.vadd_im]
  simp only [epsteinLatticeZetaKTerm_int_vadd]

/-- The analytic continuation `Complex.epsteinLatticeZetaCont` is invariant under unit horizontal
translation $\tau \mapsto \tau + 1$. -/
@[simp]
theorem epsteinLatticeZetaCont_one_vadd (τ : UpperHalfPlane) (s : ℂ) :
    epsteinLatticeZetaCont ((1 : ℝ) +ᵥ τ) s = epsteinLatticeZetaCont τ s := by
  simpa only [Int.cast_one] using epsteinLatticeZetaCont_int_vadd 1 τ s

end Complex
