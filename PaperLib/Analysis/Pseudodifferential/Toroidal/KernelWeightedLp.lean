module

public import PaperLib.Analysis.Pseudodifferential.Toroidal.Defs
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.Basic

import PaperLib.Analysis.Pseudodifferential.Toroidal.SpatialDecay
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Toroidal Pseudodifferential and Periodic FIOs: Kernels, Weighted $L^p$, and Sharpness

This module establishes the low-order kernel bounds, integral kernel representation, weak-type
$(1, 1)$ inequality, first-order kernel derivative estimates, weighted Muckenhoupt
$L^{p_0}_w(\mathbb{T}^n)$ boundedness ($m < -n$), $L^2(\mathbb{T}^n)$ boundedness of
Fourier-modulated toroidal operators via spatial Fourier decomposition ($m + (n + 1)\delta \le 0$),
and sharpness counterexamples refuting $L^2$ boundedness for degenerate constant phases at
orders $m \ge -n / 2$ ($n \ge 1$) and for positive-order symbols $m > 0$.

## Main declarations

* `PaperLib.UnitAddTorus.IsToroidalSymbol.exists_periodicFIOKernel_le_and_integral_eq`:
  for $m < -n$, uniform kernel bound $|K_{\phi,a}(x, y)| \le M$, integral representation
  $(A_{\phi,a} f)(x) = \int_{\mathbb{T}^n} K_{\phi,a}(x, y) f(y)\,\mathrm{d}y$ on
  $L^1(\mathbb{T}^n)$, and $L^1 \to L^\infty$ estimate.
* `PaperLib.UnitAddTorus.IsToroidalSymbol.weak_type_one_one_periodicFIO`:
  weak-type $(1, 1)$ bound
  $\mu\{x : \|(A_{\phi,a} f)(x)\| > \lambda\} \le (M / \lambda) \|f\|_{L^1}$ for $m < -n$.
* `PaperLib.UnitAddTorus.IsToroidalSymbol.exists_norm_torusPartialDeriv1_periodicFIOKernel_le`:
  termwise differentiation and uniform first-order spatial derivative bounds
  for $K_{\phi,a}(x, y)$ when $\delta \le 1$ and $m < -(n + 1)$.
* `PaperLib.UnitAddTorus.IsToroidalSymbol.exists_lintegral_periodicFIO_rpow_mul_weight_le`:
  weighted Muckenhoupt $L^{p_0}_w(\mathbb{T}^n)$ boundedness of `periodicFIO φ a` for $m < -n$,
  all $1 < p_0 < \infty$, and all $w \in A_{p_0}(\mathbb{T}^n)$, with sharp linear dependence on
  `muckenhouptConst volume p₀ w` (giving $[w]_{A_{p_0}}^{1/p_0}$ in seminorm form).
* `PaperLib.UnitAddTorus.modulatedToroidalOp`,
  `PaperLib.UnitAddTorus.IsToroidalSymbol.exists_L2_norm_modulatedToroidalOp_le`:
  Fourier-modulated toroidal pseudodifferential operator $T_{\psi,a}$, spatial Fourier multiplier
  decomposition, smoothness preservation $C^\infty(\mathbb{T}^n) \to C^\infty(\mathbb{T}^n)$, and
  uniform $L^2(\mathbb{T}^n)$ boundedness whenever $\delta \ge 0$ and $m + (n + 1)\delta \le 0$.
* `PaperLib.UnitAddTorus.not_exists_L2_bound_periodicFIO_zero_phase`,
  `PaperLib.UnitAddTorus.not_exists_L2_bound_modulatedToroidalOp_pos_order`:
  sharpness counterexamples refuting $L^2(\mathbb{T}^n)$ boundedness for the degenerate constant
  phase $\phi \equiv 0$ at orders $m \ge -n / 2$ ($n \ge 1$) and refuting $L^2(\mathbb{T}^n)$
  boundedness for positive order $m > 0$ ($n \ge 1$).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology UnitAddTorus
open scoped BigOperators ContDiff ENNReal NNReal Real

namespace PaperLib.UnitAddTorus

/-! ### 1. Low-Order Integral Kernels and Weak-Type `(1, 1)` -/

section LowOrderKernels

variable {n : ℕ}

/-- Uniform convergence and continuity of `periodicFIOKernel φ a` when `m < -n` and each
`x ↦ φ x ξ` is continuous. -/
theorem IsToroidalSymbol.continuous_periodicFIOKernel {m ρ δ : ℝ} (hm : m < -(n : ℝ))
    {a : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℂ} (ha : IsToroidalSymbol m ρ δ a)
    {φ : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℝ}
    (hφ : ∀ ξ : Fin n → ℤ, Continuous fun x ↦ φ x ξ) :
    Continuous fun p : UnitAddTorus (Fin n) × UnitAddTorus (Fin n) ↦
      periodicFIOKernel φ a p.1 p.2 := by
  obtain ⟨C₀, _, hC₀⟩ := ha.exists_norm_le
  have hsum : Summable fun ξ : Fin n → ℤ ↦ C₀ * japaneseBracket ξ ^ m :=
    (summable_japaneseBracket_rpow hm).mul_left C₀
  simp_rw [periodicFIOKernel_apply]
  refine continuous_tsum (fun ξ ↦ ?_) hsum (fun ξ p ↦ ?_)
  · have hca : Continuous fun x ↦ a x ξ :=
      TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions (ha.mem_smoothFunctions ξ)
    have hcexp : Continuous fun p : UnitAddTorus (Fin n) × UnitAddTorus (Fin n) ↦
        Complex.exp (2 * Real.pi * Complex.I * (φ p.1 ξ : ℂ)) :=
      Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp ((hφ ξ).comp continuous_fst)))
    exact (hcexp.mul ((mFourier (-ξ)).continuous.comp continuous_snd)).mul
      (hca.comp continuous_fst)
  · rw [norm_mul, norm_mul, norm_cexp_two_pi_I_mul_real, norm_mFourier_apply, one_mul, one_mul]
    exact hC₀ p.1 ξ

/-- **Low-order periodic FIO kernel bound and integral representation** ($m < -n$):
there exists a constant $M > 0$ depending only on $n$, $m$, and $a$ (independent of the phase
$\phi$) such that for every phase $\phi \colon \mathbb{T}^n \times \mathbb{Z}^n \to \mathbb{R}$,
(1) `‖periodicFIOKernel φ a x y‖ ≤ M` for all `x, y`,
(2) for every `f ∈ L¹(𝕋^n)` and `x ∈ 𝕋^n`,
`periodicFIO φ a f x = ∫ y, periodicFIOKernel φ a x y * f y`, and
(3) `‖periodicFIO φ a f x‖ ≤ M * ∫ y, ‖f y‖`. -/
theorem IsToroidalSymbol.exists_periodicFIOKernel_le_and_integral_eq {m ρ δ : ℝ}
    (hm : m < -(n : ℝ)) {a : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℂ}
    (ha : IsToroidalSymbol m ρ δ a) :
    ∃ M > 0, ∀ (φ : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℝ),
      (∀ x y : UnitAddTorus (Fin n), ‖periodicFIOKernel φ a x y‖ ≤ M) ∧
      ∀ {f : UnitAddTorus (Fin n) → ℂ}, Integrable f volume →
        ∀ x : UnitAddTorus (Fin n),
          periodicFIO φ a f x = (∫ y : UnitAddTorus (Fin n), periodicFIOKernel φ a x y * f y) ∧
          ‖periodicFIO φ a f x‖ ≤ M * ∫ y : UnitAddTorus (Fin n), ‖f y‖ := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := ha.exists_norm_le
  have hsum_jb : Summable fun ξ : Fin n → ℤ ↦ japaneseBracket ξ ^ m :=
    summable_japaneseBracket_rpow hm
  have htsum_pos : 0 < ∑' ξ : Fin n → ℤ, japaneseBracket ξ ^ m := by
    have h0 : japaneseBracket (0 : Fin n → ℤ) ^ m ≤ ∑' ξ : Fin n → ℤ, japaneseBracket ξ ^ m :=
      hsum_jb.le_tsum 0 fun ξ _ ↦ (japaneseBracket_rpow_pos ξ m).le
    rw [japaneseBracket_zero, Real.one_rpow] at h0
    exact zero_lt_one.trans_le h0
  set M : ℝ := C₀ * ∑' ξ : Fin n → ℤ, japaneseBracket ξ ^ m
  have hM_pos : 0 < M := mul_pos hC₀_pos htsum_pos
  refine ⟨M, hM_pos, fun φ ↦ ⟨fun x y ↦ ?_, fun {f} hf x ↦ ?_⟩⟩
  · have hterm : ∀ ξ : Fin n → ℤ,
        ‖Complex.exp (2 * Real.pi * Complex.I * φ x ξ) * mFourier (-ξ) y * a x ξ‖ ≤
          C₀ * japaneseBracket ξ ^ m := fun ξ ↦ by
      rw [norm_mul, norm_mul, norm_cexp_two_pi_I_mul_real, norm_mFourier_apply, one_mul, one_mul]
      exact hC₀ x ξ
    calc ‖periodicFIOKernel φ a x y‖
        ≤ ∑' ξ : Fin n → ℤ,
            ‖Complex.exp (2 * Real.pi * Complex.I * φ x ξ) * mFourier (-ξ) y * a x ξ‖ := by
          rw [periodicFIOKernel_apply]
          exact norm_tsum_le_tsum_norm ((hsum_jb.mul_left C₀).of_nonneg_of_le
            (fun _ ↦ norm_nonneg _) hterm)
      _ ≤ ∑' ξ : Fin n → ℤ, C₀ * japaneseBracket ξ ^ m :=
          Summable.tsum_le_tsum hterm
            ((hsum_jb.mul_left C₀).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm)
            (hsum_jb.mul_left C₀)
      _ = M := tsum_mul_left
  · let F : (Fin n → ℤ) → UnitAddTorus (Fin n) → ℂ := fun ξ y ↦
      (Complex.exp (2 * Real.pi * Complex.I * φ x ξ) * a x ξ) * (mFourier (-ξ) y * f y)
    have hF_int : ∀ ξ : Fin n → ℤ, Integrable (F ξ) volume := fun ξ ↦ by
      have hmf : Integrable (fun y ↦ mFourier (-ξ) y • f y) volume :=
        hf.bdd_smul 1 (mFourier (-ξ)).continuous.aestronglyMeasurable
          (.of_forall fun y ↦ (norm_mFourier_apply (-ξ) y).le)
      simpa only [F, smul_eq_mul] using hmf.const_mul
        (Complex.exp (2 * Real.pi * Complex.I * φ x ξ) * a x ξ)
    have hF_norm_le : ∀ ξ : Fin n → ℤ,
        (∫ y : UnitAddTorus (Fin n), ‖F ξ y‖) ≤
          (C₀ * japaneseBracket ξ ^ m) * ∫ y : UnitAddTorus (Fin n), ‖f y‖ := fun ξ ↦ by
      have hpt : ∀ y : UnitAddTorus (Fin n),
          ‖F ξ y‖ ≤ (C₀ * japaneseBracket ξ ^ m) * ‖f y‖ := fun y ↦ by
        dsimp [F]
        rw [norm_mul, norm_mul, norm_mul, norm_cexp_two_pi_I_mul_real, one_mul,
          norm_mFourier_apply, one_mul]
        exact mul_le_mul_of_nonneg_right (hC₀ x ξ) (norm_nonneg _)
      calc (∫ y : UnitAddTorus (Fin n), ‖F ξ y‖)
          ≤ ∫ y : UnitAddTorus (Fin n), (C₀ * japaneseBracket ξ ^ m) * ‖f y‖ :=
            integral_mono (hF_int ξ).norm (hf.norm.const_mul _) hpt
        _ = (C₀ * japaneseBracket ξ ^ m) * ∫ y : UnitAddTorus (Fin n), ‖f y‖ :=
            integral_const_mul _ _
    have hF_sum : Summable fun ξ : Fin n → ℤ ↦ ∫ y : UnitAddTorus (Fin n), ‖F ξ y‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_norm_le
        (((hsum_jb.mul_left C₀)).mul_right (∫ y, ‖f y‖))
    have hker_mul : ∀ y : UnitAddTorus (Fin n),
        periodicFIOKernel φ a x y * f y = ∑' ξ : Fin n → ℤ, F ξ y := fun y ↦ by
      rw [periodicFIOKernel_apply, ← tsum_mul_right]
      refine tsum_congr fun ξ ↦ ?_
      dsimp [F]; ring
    have hint_eq :
        (∫ y : UnitAddTorus (Fin n), periodicFIOKernel φ a x y * f y) =
          periodicFIO φ a f x := by
      simp_rw [hker_mul]
      rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum, periodicFIO_apply]
      refine tsum_congr fun ξ ↦ ?_
      dsimp [F]
      rw [integral_const_mul, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
      simp only [smul_eq_mul, mul_assoc]
    have hnorm_bound :
        ‖periodicFIO φ a f x‖ ≤ M * ∫ y : UnitAddTorus (Fin n), ‖f y‖ := by
      have hterm_fio : ∀ ξ : Fin n → ℤ,
          ‖Complex.exp (2 * Real.pi * Complex.I * φ x ξ) * a x ξ * mFourierCoeff f ξ‖ ≤
            (C₀ * japaneseBracket ξ ^ m) * ∫ y : UnitAddTorus (Fin n), ‖f y‖ := fun ξ ↦ by
        rw [norm_mul, norm_mul, norm_cexp_two_pi_I_mul_real, one_mul]
        have hmc : ‖mFourierCoeff f ξ‖ ≤ ∫ y : UnitAddTorus (Fin n), ‖f y‖ := by
          rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
          calc ‖∫ y, mFourier (-ξ) y • f y‖
              ≤ ∫ y, ‖mFourier (-ξ) y • f y‖ := norm_integral_le_integral_norm _
            _ = ∫ y, ‖f y‖ := by
                refine integral_congr_ae (.of_forall fun y ↦ ?_)
                dsimp only
                rw [norm_smul, norm_mFourier_apply, one_mul]
        exact mul_le_mul (hC₀ x ξ) hmc (norm_nonneg _)
          (mul_nonneg hC₀_pos.le (japaneseBracket_rpow_pos ξ m).le)
      have hsum_maj : Summable fun ξ : Fin n → ℤ ↦
          (C₀ * japaneseBracket ξ ^ m) * ∫ y : UnitAddTorus (Fin n), ‖f y‖ :=
        (hsum_jb.mul_left C₀).mul_right _
      calc ‖periodicFIO φ a f x‖
          ≤ ∑' ξ : Fin n → ℤ,
              ‖Complex.exp (2 * Real.pi * Complex.I * φ x ξ) * a x ξ * mFourierCoeff f ξ‖ := by
            rw [periodicFIO_apply]
            exact norm_tsum_le_tsum_norm
              (hsum_maj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_fio)
        _ ≤ ∑' ξ : Fin n → ℤ,
              (C₀ * japaneseBracket ξ ^ m) * ∫ y : UnitAddTorus (Fin n), ‖f y‖ :=
            Summable.tsum_le_tsum hterm_fio
              (hsum_maj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_fio) hsum_maj
        _ = M * ∫ y : UnitAddTorus (Fin n), ‖f y‖ := by
            rw [tsum_mul_right, tsum_mul_left]
    exact ⟨hint_eq.symm, hnorm_bound⟩

/-- **Weak-type `(1, 1)` inequality for low-order periodic FIOs** ($m < -n$):
there exists $M > 0$ (independent of $\phi$) such that for every phase $\phi$, every
`f ∈ L¹(𝕋^n)`, and every threshold `λ > 0`,
`volume {x : UnitAddTorus (Fin n) | λ < ‖periodicFIO φ a f x‖} ≤
ENNReal.ofReal (M / λ * ∫ y, ‖f y‖)`. -/
theorem IsToroidalSymbol.weak_type_one_one_periodicFIO {m ρ δ : ℝ} (hm : m < -(n : ℝ))
    {a : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℂ} (ha : IsToroidalSymbol m ρ δ a) :
    ∃ M > 0, ∀ (φ : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℝ)
      {f : UnitAddTorus (Fin n) → ℂ}, Integrable f volume →
      ∀ {lam : ℝ}, 0 < lam →
        volume {x : UnitAddTorus (Fin n) | lam < ‖periodicFIO φ a f x‖} ≤
          ENNReal.ofReal (M / lam * ∫ y : UnitAddTorus (Fin n), ‖f y‖) := by
  obtain ⟨M, hM_pos, hM⟩ := ha.exists_periodicFIOKernel_le_and_integral_eq hm
  refine ⟨M, hM_pos, fun φ {f} hf {lam} hlam ↦ ?_⟩
  set S := {x : UnitAddTorus (Fin n) | lam < ‖periodicFIO φ a f x‖}
  by_cases hne : S.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hlt : lam < M * ∫ y : UnitAddTorus (Fin n), ‖f y‖ :=
      hx₀.trans_le ((hM φ).2 hf x₀).2
    have hone_le : 1 ≤ M / lam * ∫ y : UnitAddTorus (Fin n), ‖f y‖ := by
      rw [div_mul_eq_mul_div, one_le_div hlam]
      exact hlt.le
    calc volume S
        ≤ volume (Set.univ : Set (UnitAddTorus (Fin n))) := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (M / lam * ∫ y : UnitAddTorus (Fin n), ‖f y‖) :=
          ENNReal.ofReal_le_ofReal hone_le
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, measure_empty]
    exact bot_le

end LowOrderKernels

/-! ### 2. First-Order Kernel Derivatives for `m < -(n + 1)` -/

section KernelDerivatives

variable {n : ℕ}

/-- **Termwise differentiation and first-order kernel derivative bounds** ($\delta \le 1$,
$m < -(n + 1)$): if each real phase slice `x ↦ φ x ξ` is smooth on `UnitAddTorus (Fin n)` with
first-order coordinate partial derivatives satisfying the canonical FIO phase growth bound
`‖torusPartialDeriv1 j (fun z ↦ (φ z ξ : ℂ)) x‖ ≤ Cφ j * japaneseBracket ξ`, then there exists
`M₁ > 0` such that for all `j : Fin n` and `x, y : UnitAddTorus (Fin n)`, both
`torusPartialDeriv1 j (fun x' ↦ periodicFIOKernel φ a x' y) x` and
`torusPartialDeriv1 j (fun y' ↦ periodicFIOKernel φ a x y') y` are bounded by `M₁`. -/
theorem IsToroidalSymbol.exists_norm_torusPartialDeriv1_periodicFIOKernel_le
    {m ρ δ : ℝ} (hδ₁ : δ ≤ 1) (hm : m < -(n + 1 : ℝ))
    {a : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℂ} (ha : IsToroidalSymbol m ρ δ a)
    {φ : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℝ}
    (hφ_smooth : ∀ ξ : Fin n → ℤ,
      ContDiff ℝ ∞ fun x : Fin n → ℝ ↦ φ (fun i ↦ (x i : UnitAddCircle)) ξ)
    {Cφ : Fin n → ℝ} (hCφ_pos : ∀ j : Fin n, 0 < Cφ j)
    (hCφ : ∀ (j : Fin n) (x : UnitAddTorus (Fin n)) (ξ : Fin n → ℤ),
      ‖torusPartialDeriv1 j (fun z ↦ (φ z ξ : ℂ)) x‖ ≤ Cφ j * japaneseBracket ξ) :
    ∃ M₁ > 0, ∀ (j : Fin n) (x y : UnitAddTorus (Fin n)),
      ‖torusPartialDeriv1 j (fun x' ↦ periodicFIOKernel φ a x' y) x‖ ≤ M₁ ∧
      ‖torusPartialDeriv1 j (fun y' ↦ periodicFIOKernel φ a x y') y‖ ≤ M₁ := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := ha.exists_norm_le
  choose C₁ hC₁_pos hC₁ using fun j : Fin n ↦ ha.2 0 (Pi.single j 1)
  have hm1 : m + 1 < -(n : ℝ) := by linarith
  have hsum_m1 : Summable fun ξ : Fin n → ℤ ↦ japaneseBracket ξ ^ (m + 1) :=
    summable_japaneseBracket_rpow hm1
  have htsum_pos : 0 < ∑' ξ : Fin n → ℤ, japaneseBracket ξ ^ (m + 1) := by
    have h0 := hsum_m1.le_tsum 0 fun ξ _ ↦ (japaneseBracket_rpow_pos ξ (m + 1)).le
    rw [japaneseBracket_zero, Real.one_rpow] at h0
    exact zero_lt_one.trans_le h0
  set K_coef : ℝ :=
    (2 * Real.pi * (∑ j : Fin n, Cφ j + 1) * C₀ + ∑ j : Fin n, C₁ j)
  have hK_pos : 0 < K_coef := by
    have hsum_φ : 0 ≤ ∑ j : Fin n, Cφ j := Finset.sum_nonneg fun j _ ↦ (hCφ_pos j).le
    have hsum_C1 : 0 ≤ ∑ j : Fin n, C₁ j := Finset.sum_nonneg fun j _ ↦ (hC₁_pos j).le
    dsimp [K_coef]
    positivity
  set M₁ : ℝ := K_coef * ∑' ξ : Fin n → ℤ, japaneseBracket ξ ^ (m + 1)
  have hM₁_pos : 0 < M₁ := mul_pos hK_pos htsum_pos
  refine ⟨M₁, hM₁_pos, fun j x y ↦ ?_⟩
  let projT : (Fin n → ℝ) → UnitAddTorus (Fin n) := fun z i ↦ (z i : UnitAddCircle)
  have hsurj : ∀ z : UnitAddTorus (Fin n), ∃ z₀ : Fin n → ℝ, projT z₀ = z := by
    intro z
    choose z₀ hz₀ using fun i : Fin n ↦ QuotientAddGroup.mk_surjective (z i)
    exact ⟨z₀, funext hz₀⟩
  obtain ⟨x₀, hx₀⟩ := hsurj x
  obtain ⟨y₀, hy₀⟩ := hsurj y
  have hfderiv_single : ∀ {f : UnitAddTorus (Fin n) → ℂ},
      f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n) →
      ∀ (i : Fin n) (z₀ : Fin n → ℝ),
        fderiv ℝ (fun z : Fin n → ℝ ↦ f (projT z)) z₀ (Pi.single i 1) =
          torusPartialDeriv1 i f (projT z₀) := by
    intro f hf i z₀
    have hdiff : DifferentiableAt ℝ (fun z : Fin n → ℝ ↦ f (projT z)) z₀ :=
      ((TauCeti.UnitAddTorus.mem_smoothFunctions.1 hf).differentiable (by simp)) z₀
    rw [torusPartialDeriv1_def, UnitAddTorus.lineDeriv_coe z₀ (Pi.single i 1) hdiff]
  have hopNorm_le : ∀ (L : (Fin n → ℝ) →L[ℝ] ℂ) {B : ℝ}, 0 ≤ B →
      (∀ i : Fin n, ‖L (Pi.single i 1)‖ ≤ B / (max (n : ℝ) 1)) → ‖L‖ ≤ B := by
    intro L B hB_nn hL
    refine ContinuousLinearMap.opNorm_le_bound L hB_nn fun v ↦ ?_
    have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : ℝ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    have hLv : L v = ∑ i : Fin n, v i • L (Pi.single i 1) := by
      conv_lhs => rw [hv]
      simp [map_sum, map_smul]
    rw [hLv]
    calc ‖∑ i : Fin n, v i • L (Pi.single i 1)‖
        ≤ ∑ i : Fin n, ‖v i • L (Pi.single i 1)‖ := norm_sum_le _ _
      _ = ∑ i : Fin n, ‖v i‖ * ‖L (Pi.single i 1)‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul]
      _ ≤ ∑ _ : Fin n, ‖v‖ * (B / max (n : ℝ) 1) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul (norm_le_pi_norm v i) (hL i) (norm_nonneg _) (norm_nonneg _)
      _ = (n : ℝ) * (‖v‖ * (B / max (n : ℝ) 1)) := by simp
      _ ≤ (max (n : ℝ) 1) * (‖v‖ * (B / max (n : ℝ) 1)) := by
          gcongr; exact le_max_left _ _
      _ = B * ‖v‖ := by
          have hpos : (0 : ℝ) < max (n : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
          field_simp [hpos.ne']
  have hdx : ‖torusPartialDeriv1 j (fun x' ↦ periodicFIOKernel φ a x' y) x‖ ≤ M₁ := by
    let F : (Fin n → ℤ) → (Fin n → ℝ) → ℂ := fun ξ z ↦
      Complex.exp (2 * Real.pi * Complex.I * φ (projT z) ξ) * mFourier (-ξ) y * a (projT z) ξ
    let F' : (Fin n → ℤ) → (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℂ := fun ξ z ↦ fderiv ℝ (F ξ) z
    let u : (Fin n → ℤ) → ℝ := fun ξ ↦ (max (n : ℝ) 1 * K_coef) * japaneseBracket ξ ^ (m + 1)
    have hu_sum : Summable u := hsum_m1.mul_left _
    have hF_diff : ∀ (ξ : Fin n → ℤ) (z : Fin n → ℝ), DifferentiableAt ℝ (F ξ) z := by
      intro ξ z
      have hd_φ : DifferentiableAt ℝ (fun w : Fin n → ℝ ↦ (φ (projT w) ξ : ℂ)) z :=
        ((Complex.ofRealCLM.contDiff.comp (hφ_smooth ξ)).differentiable (by simp)) z
      have hd_a : DifferentiableAt ℝ (fun w : Fin n → ℝ ↦ a (projT w) ξ) z :=
        ((TauCeti.UnitAddTorus.mem_smoothFunctions.1 (ha.mem_smoothFunctions ξ)).differentiable
          (by simp)) z
      exact ((hd_φ.const_mul (2 * Real.pi * Complex.I)).cexp.mul_const (mFourier (-ξ) y)).mul hd_a
    have hF'_single : ∀ (ξ : Fin n → ℤ) (z : Fin n → ℝ) (i : Fin n),
        F' ξ z (Pi.single i 1) =
          Complex.exp (2 * Real.pi * Complex.I * φ (projT z) ξ) * mFourier (-ξ) y *
            (2 * Real.pi * Complex.I *
                torusPartialDeriv1 i (fun w ↦ (φ w ξ : ℂ)) (projT z) * a (projT z) ξ +
              torusPartialDeriv1 i (fun w ↦ a w ξ) (projT z)) := by
      intro ξ z i
      have hφ_sm : (fun w ↦ (φ w ξ : ℂ)) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n) :=
        TauCeti.UnitAddTorus.mem_smoothFunctions.2 (Complex.ofRealCLM.contDiff.comp (hφ_smooth ξ))
      have ha_sm := ha.mem_smoothFunctions ξ
      have hd_φ : HasFDerivAt (fun w : Fin n → ℝ ↦ (φ (projT w) ξ : ℂ))
          (fderiv ℝ (fun w : Fin n → ℝ ↦ (φ (projT w) ξ : ℂ)) z) z :=
        ((TauCeti.UnitAddTorus.mem_smoothFunctions.1 hφ_sm).differentiable (by simp) z).hasFDerivAt
      have hd_a : HasFDerivAt (fun w : Fin n → ℝ ↦ a (projT w) ξ)
          (fderiv ℝ (fun w : Fin n → ℝ ↦ a (projT w) ξ) z) z :=
        ((TauCeti.UnitAddTorus.mem_smoothFunctions.1 ha_sm).differentiable (by simp) z).hasFDerivAt
      have hd_exp : HasFDerivAt
          (fun w : Fin n → ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (φ (projT w) ξ : ℂ)))
          ((Complex.exp (2 * Real.pi * Complex.I * (φ (projT z) ξ : ℂ))) •
            ((2 * Real.pi * Complex.I) • fderiv ℝ (fun w ↦ (φ (projT w) ξ : ℂ)) z)) z :=
        (hd_φ.const_mul (2 * Real.pi * Complex.I)).cexp
      have hd_F := (hd_exp.mul_const (mFourier (-ξ) y)).mul hd_a
      dsimp [F']
      rw [show F ξ = (fun w ↦ Complex.exp (2 * Real.pi * Complex.I * φ (projT w) ξ) *
            mFourier (-ξ) y) * (fun w ↦ a (projT w) ξ) from rfl, hd_F.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, hfderiv_single hφ_sm, hfderiv_single ha_sm]
      ring
    have hF'_single_le : ∀ (ξ : Fin n → ℤ) (z : Fin n → ℝ) (i : Fin n),
        ‖F' ξ z (Pi.single i 1)‖ ≤ K_coef * japaneseBracket ξ ^ (m + 1) := by
      intro ξ z i
      rw [hF'_single ξ z i, norm_mul, norm_mul, norm_cexp_two_pi_I_mul_real, norm_mFourier_apply,
        one_mul, one_mul]
      have h1 : ‖2 * (Real.pi : ℂ) * Complex.I *
            torusPartialDeriv1 i (fun w ↦ (φ w ξ : ℂ)) (projT z) * a (projT z) ξ‖ ≤
          2 * Real.pi * Cφ i * C₀ * japaneseBracket ξ ^ (m + 1) := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          norm_I, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
        have h2p_nn : 0 ≤ 2 * Real.pi * (Cφ i * japaneseBracket ξ) :=
          mul_nonneg (by positivity) (mul_nonneg (hCφ_pos i).le (japaneseBracket_pos ξ).le)
        calc 2 * Real.pi * ‖torusPartialDeriv1 i (fun w ↦ (φ w ξ : ℂ)) (projT z)‖ *
              ‖a (projT z) ξ‖
            ≤ 2 * Real.pi * (Cφ i * japaneseBracket ξ) * (C₀ * japaneseBracket ξ ^ m) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hCφ i (projT z) ξ) (by positivity))
                (hC₀ (projT z) ξ) (norm_nonneg _) h2p_nn
          _ = 2 * Real.pi * Cφ i * C₀ * (japaneseBracket ξ ^ m * japaneseBracket ξ ^ (1 : ℝ)) := by
              rw [Real.rpow_one]; ring
          _ = 2 * Real.pi * Cφ i * C₀ * japaneseBracket ξ ^ (m + 1) := by
              rw [← Real.rpow_add (japaneseBracket_pos ξ)]
      have h2 : ‖torusPartialDeriv1 i (fun w ↦ a w ξ) (projT z)‖ ≤
          C₁ i * japaneseBracket ξ ^ (m + 1) := by
        have hb := hC₁ i (projT z) ξ
        have hsum1 : ∑ k : Fin n, ((Pi.single i 1 : Fin n → ℕ) k : ℝ) = 1 := by
          rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki]) (by simp)]
          simp
        simp only [fwdDiff_zero, torusPartialDeriv_single, hsum1, mul_one] at hb
        have hexp : m - ρ * ∑ _ : Fin n, ((0 : ℕ) : ℝ) + δ ≤ m + 1 := by simp; linarith
        exact hb.trans (mul_le_mul_of_nonneg_left
          (japaneseBracket_rpow_mono ξ hexp) (hC₁_pos i).le)
      have hcoef_le : 2 * Real.pi * Cφ i * C₀ + C₁ i ≤ K_coef := by
        have hφ_le : Cφ i ≤ ∑ k : Fin n, Cφ k + 1 :=
          (Finset.single_le_sum (fun k _ ↦ (hCφ_pos k).le) (Finset.mem_univ i)).trans
            (le_add_of_nonneg_right zero_le_one)
        have hC1_le : C₁ i ≤ ∑ k : Fin n, C₁ k :=
          Finset.single_le_sum (fun k _ ↦ (hC₁_pos k).le) (Finset.mem_univ i)
        dsimp [K_coef]; gcongr
      calc ‖2 * (Real.pi : ℂ) * Complex.I *
              torusPartialDeriv1 i (fun w ↦ (φ w ξ : ℂ)) (projT z) * a (projT z) ξ +
            torusPartialDeriv1 i (fun w ↦ a w ξ) (projT z)‖
          ≤ (2 * Real.pi * Cφ i * C₀ + C₁ i) * japaneseBracket ξ ^ (m + 1) :=
            (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
        _ ≤ K_coef * japaneseBracket ξ ^ (m + 1) :=
            mul_le_mul_of_nonneg_right hcoef_le (japaneseBracket_rpow_pos ξ _).le
    have hF'_norm_le : ∀ (ξ : Fin n → ℤ) (z : Fin n → ℝ), ‖F' ξ z‖ ≤ u ξ := fun ξ z ↦ by
      refine hopNorm_le (F' ξ z) (mul_nonneg (mul_nonneg (le_trans zero_le_one (le_max_right _ _))
        hK_pos.le) (japaneseBracket_rpow_pos ξ _).le) fun i ↦ ?_
      have hpos : (0 : ℝ) < max (n : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      rw [show u ξ / max (n : ℝ) 1 = K_coef * japaneseBracket ξ ^ (m + 1) by
        dsimp [u]; field_simp [hpos.ne']]
      exact hF'_single_le ξ z i
    have hF0 : Summable fun ξ : Fin n → ℤ ↦ F ξ x₀ :=
      Summable.of_norm_bounded ((summable_japaneseBracket_rpow (hm.trans (by linarith))).mul_left
        C₀) fun ξ ↦ by
        dsimp [F]
        rw [norm_mul, norm_mul, norm_cexp_two_pi_I_mul_real, norm_mFourier_apply, one_mul, one_mul]
        exact hC₀ (projT x₀) ξ
    have htsum_fd := hasFDerivAt_tsum hu_sum (fun ξ z ↦ (hF_diff ξ z).hasFDerivAt)
      hF'_norm_le hF0 x₀
    have hsum_F' : Summable fun ξ : Fin n → ℤ ↦ F' ξ x₀ :=
      Summable.of_norm_bounded hu_sum fun ξ ↦ hF'_norm_le ξ x₀
    have hK_eq : (fun z : Fin n → ℝ ↦ periodicFIOKernel φ a (projT z) y) =
        fun z ↦ ∑' ξ : Fin n → ℤ, F ξ z := by
      funext z; exact periodicFIOKernel_apply φ a (projT z) y
    have hderiv_eval : torusPartialDeriv1 j (fun x' ↦ periodicFIOKernel φ a x' y) x =
        ∑' ξ : Fin n → ℤ, F' ξ x₀ (Pi.single j 1) := by
      have htsum_K : HasFDerivAt (fun z : Fin n → ℝ ↦ periodicFIOKernel φ a (projT z) y)
          (∑' ξ : Fin n → ℤ, F' ξ x₀) x₀ := hK_eq ▸ htsum_fd
      rw [← hx₀, torusPartialDeriv1_def,
        UnitAddTorus.lineDeriv_coe x₀ (Pi.single j 1) htsum_K.differentiableAt, htsum_K.fderiv]
      simpa only [ContinuousLinearMap.apply_apply] using
        (ContinuousLinearMap.apply ℝ ℂ (Pi.single j 1)).map_tsum hsum_F'
    rw [hderiv_eval]
    have hu1_sum : Summable fun ξ : Fin n → ℤ ↦ K_coef * japaneseBracket ξ ^ (m + 1) :=
      hsum_m1.mul_left K_coef
    calc ‖∑' ξ : Fin n → ℤ, F' ξ x₀ (Pi.single j 1)‖
        ≤ ∑' ξ : Fin n → ℤ, ‖F' ξ x₀ (Pi.single j 1)‖ :=
          norm_tsum_le_tsum_norm (hu1_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
            fun ξ ↦ hF'_single_le ξ x₀ j)
      _ ≤ ∑' ξ : Fin n → ℤ, K_coef * japaneseBracket ξ ^ (m + 1) :=
          Summable.tsum_le_tsum (fun ξ ↦ hF'_single_le ξ x₀ j)
            (hu1_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ξ ↦ hF'_single_le ξ x₀ j)
            hu1_sum
      _ = M₁ := tsum_mul_left
  have hdy : ‖torusPartialDeriv1 j (fun y' ↦ periodicFIOKernel φ a x y') y‖ ≤ M₁ := by
    let G : (Fin n → ℤ) → (Fin n → ℝ) → ℂ := fun ξ z ↦
      (Complex.exp (2 * Real.pi * Complex.I * φ x ξ) * a x ξ) * mFourier (-ξ) (projT z)
    let G' : (Fin n → ℤ) → (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℂ := fun ξ z ↦ fderiv ℝ (G ξ) z
    let u : (Fin n → ℤ) → ℝ := fun ξ ↦ (max (n : ℝ) 1 * (2 * Real.pi * C₀)) *
      japaneseBracket ξ ^ (m + 1)
    have hu_sum : Summable u := hsum_m1.mul_left _
    have hG_diff : ∀ (ξ : Fin n → ℤ) (z : Fin n → ℝ), DifferentiableAt ℝ (G ξ) z := fun ξ z ↦
      (((TauCeti.UnitAddTorus.mem_smoothFunctions.1
        (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions (-ξ))).differentiable (by simp))
        z).const_mul _
    have hG'_single : ∀ (ξ : Fin n → ℤ) (z : Fin n → ℝ) (i : Fin n),
        G' ξ z (Pi.single i 1) =
          (Complex.exp (2 * Real.pi * Complex.I * φ x ξ) * a x ξ) *
            ((-2 * Real.pi * Complex.I * (ξ i : ℂ)) * mFourier (-ξ) (projT z)) := by
      intro ξ z i
      have hmf_sm := TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions (-ξ)
      have hd_mf : HasFDerivAt (fun w : Fin n → ℝ ↦ mFourier (-ξ) (projT w))
          (fderiv ℝ (fun w : Fin n → ℝ ↦ mFourier (-ξ) (projT w)) z) z :=
        ((TauCeti.UnitAddTorus.mem_smoothFunctions.1 hmf_sm).differentiable (by simp) z).hasFDerivAt
      have hd_G : HasFDerivAt (G ξ)
          ((Complex.exp (2 * Real.pi * Complex.I * φ x ξ) * a x ξ) •
            fderiv ℝ (fun w : Fin n → ℝ ↦ mFourier (-ξ) (projT w)) z) z :=
        hd_mf.const_mul (Complex.exp (2 * Real.pi * Complex.I * φ x ξ) * a x ξ)
      have hmf_deriv : torusPartialDeriv1 i (⇑(mFourier (-ξ))) =
          fun w ↦ (-2 * Real.pi * Complex.I * (ξ i : ℂ)) * mFourier (-ξ) w := by
        refine TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq
          (torusPartialDeriv1_mem_smoothFunctions hmf_sm i)
          (Submodule.smul_mem _ (-2 * Real.pi * Complex.I * (ξ i : ℂ)) hmf_sm) fun η ↦ ?_
        rw [mFourierCoeff_torusPartialDeriv1 hmf_sm i η,
          show (fun w ↦ (-2 * (Real.pi : ℂ) * Complex.I * (ξ i : ℂ)) * mFourier (-ξ) w) =
            (-2 * Real.pi * Complex.I * (ξ i : ℂ)) • ⇑(mFourier (-ξ)) from rfl,
          mFourierCoeff_smul, TauCeti.UnitAddTorus.mFourierCoeff_mFourier]
        by_cases hη : -ξ = η
        · subst hη; simp
        · simp [hη]
      dsimp [G']; rw [hd_G.fderiv]
      simp only [smul_apply, smul_eq_mul, hfderiv_single hmf_sm i z, hmf_deriv]
    have hG'_single_le : ∀ (ξ : Fin n → ℤ) (z : Fin n → ℝ) (i : Fin n),
        ‖G' ξ z (Pi.single i 1)‖ ≤ (2 * Real.pi * C₀) * japaneseBracket ξ ^ (m + 1) := by
      intro ξ z i
      rw [hG'_single ξ z i]
      have h_pref : ‖(-2 * (Real.pi : ℂ) * Complex.I * (ξ i : ℂ))‖ = 2 * Real.pi * |(ξ i : ℝ)| := by
        rw [show (-2 * (Real.pi : ℂ) * Complex.I * (ξ i : ℂ)) =
          -(2 * (Real.pi : ℂ) * Complex.I * (ξ i : ℂ)) by ring, norm_neg,
          norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          norm_I, Complex.norm_intCast, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
      rw [norm_mul, norm_mul, norm_mul, norm_cexp_two_pi_I_mul_real, one_mul,
        norm_mFourier_apply, mul_one, h_pref]
      calc ‖a x ξ‖ * (2 * Real.pi * |(ξ i : ℝ)|)
          ≤ (C₀ * japaneseBracket ξ ^ m) * (2 * Real.pi * japaneseBracket ξ) :=
            mul_le_mul (hC₀ x ξ) (mul_le_mul_of_nonneg_left (abs_cast_le_japaneseBracket ξ i)
              (by positivity)) (by positivity) (mul_nonneg hC₀_pos.le
                (japaneseBracket_rpow_pos ξ m).le)
        _ = (2 * Real.pi * C₀) * (japaneseBracket ξ ^ m * japaneseBracket ξ ^ (1 : ℝ)) := by
            rw [Real.rpow_one]; ring
        _ = (2 * Real.pi * C₀) * japaneseBracket ξ ^ (m + 1) := by
            rw [← Real.rpow_add (japaneseBracket_pos ξ)]
    have hG'_norm_le : ∀ (ξ : Fin n → ℤ) (z : Fin n → ℝ), ‖G' ξ z‖ ≤ u ξ := fun ξ z ↦ by
      refine hopNorm_le (G' ξ z) (mul_nonneg (mul_nonneg (le_trans zero_le_one (le_max_right _ _))
        (by positivity)) (japaneseBracket_rpow_pos ξ _).le) fun i ↦ ?_
      have hpos : (0 : ℝ) < max (n : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      rw [show u ξ / max (n : ℝ) 1 = (2 * Real.pi * C₀) * japaneseBracket ξ ^ (m + 1) by
        dsimp [u]; field_simp [hpos.ne']]
      exact hG'_single_le ξ z i
    have hG0 : Summable fun ξ : Fin n → ℤ ↦ G ξ y₀ :=
      Summable.of_norm_bounded ((summable_japaneseBracket_rpow (hm.trans (by linarith))).mul_left
        C₀) fun ξ ↦ by
        dsimp [G]
        rw [norm_mul, norm_mul, norm_cexp_two_pi_I_mul_real, one_mul, norm_mFourier_apply, mul_one]
        exact hC₀ x ξ
    have htsum_fd := hasFDerivAt_tsum hu_sum (fun ξ z ↦ (hG_diff ξ z).hasFDerivAt)
      hG'_norm_le hG0 y₀
    have hsum_G' : Summable fun ξ : Fin n → ℤ ↦ G' ξ y₀ :=
      Summable.of_norm_bounded hu_sum fun ξ ↦ hG'_norm_le ξ y₀
    have hK_eq : (fun z : Fin n → ℝ ↦ periodicFIOKernel φ a x (projT z)) =
        fun z ↦ ∑' ξ : Fin n → ℤ, G ξ z := by
      funext z; rw [periodicFIOKernel_apply]
      exact tsum_congr fun ξ ↦ by dsimp [G]; ring
    have hderiv_eval : torusPartialDeriv1 j (fun y' ↦ periodicFIOKernel φ a x y') y =
        ∑' ξ : Fin n → ℤ, G' ξ y₀ (Pi.single j 1) := by
      have htsum_K : HasFDerivAt (fun z : Fin n → ℝ ↦ periodicFIOKernel φ a x (projT z))
          (∑' ξ : Fin n → ℤ, G' ξ y₀) y₀ := hK_eq ▸ htsum_fd
      rw [← hy₀, torusPartialDeriv1_def,
        UnitAddTorus.lineDeriv_coe y₀ (Pi.single j 1) htsum_K.differentiableAt, htsum_K.fderiv]
      simpa only [ContinuousLinearMap.apply_apply] using
        (ContinuousLinearMap.apply ℝ ℂ (Pi.single j 1)).map_tsum hsum_G'
    rw [hderiv_eval]
    have hcoef_le : 2 * Real.pi * C₀ ≤ K_coef := by
      have hsum_φ : 0 ≤ ∑ i : Fin n, Cφ i := Finset.sum_nonneg fun i _ ↦ (hCφ_pos i).le
      have hsum_C1 : 0 ≤ ∑ i : Fin n, C₁ i := Finset.sum_nonneg fun i _ ↦ (hC₁_pos i).le
      dsimp [K_coef]; nlinarith [Real.pi_pos, hC₀_pos]
    have hu1_sum : Summable fun ξ : Fin n → ℤ ↦ (2 * Real.pi * C₀) * japaneseBracket ξ ^ (m + 1) :=
      hsum_m1.mul_left _
    calc ‖∑' ξ : Fin n → ℤ, G' ξ y₀ (Pi.single j 1)‖
        ≤ ∑' ξ : Fin n → ℤ, ‖G' ξ y₀ (Pi.single j 1)‖ :=
          norm_tsum_le_tsum_norm (hu1_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
            fun ξ ↦ hG'_single_le ξ y₀ j)
      _ ≤ ∑' ξ : Fin n → ℤ, (2 * Real.pi * C₀) * japaneseBracket ξ ^ (m + 1) :=
          Summable.tsum_le_tsum (fun ξ ↦ hG'_single_le ξ y₀ j)
            (hu1_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ξ ↦ hG'_single_le ξ y₀ j)
            hu1_sum
      _ = (2 * Real.pi * C₀) * ∑' ξ : Fin n → ℤ, japaneseBracket ξ ^ (m + 1) := tsum_mul_left
      _ ≤ M₁ := mul_le_mul_of_nonneg_right hcoef_le htsum_pos.le
  exact ⟨hdx, hdy⟩

end KernelDerivatives

/-! ### 3. Weighted $L^{p_0}_w(\mathbb{T}^n)$ Boundedness for Low-Order Periodic FIOs -/

section WeightedLpBoundedness

variable {n : ℕ}

/-- **Weighted Muckenhoupt $L^{p_0}_w(\mathbb{T}^n)$ boundedness of low-order periodic FIOs**
($m < -n$): there exists $M > 0$ depending only on $n$, $m$, and $a$ (independent of $\phi$,
$p_0$, and $w$) such that for every phase $\phi$, every $1 < p_0 < \infty$, every Muckenhoupt
weight `w` satisfying `IsMuckenhouptWeight volume p₀ w`, and every strongly measurable
`f : UnitAddTorus (Fin n) → ℂ`,
`∫⁻ x, ‖periodicFIO φ a f x‖ₑ ^ p₀ * w x ≤
  ENNReal.ofReal (M ^ p₀) * muckenhouptConst volume p₀ w * ∫⁻ x, ‖f x‖ₑ ^ p₀ * w x`. -/
theorem IsToroidalSymbol.exists_lintegral_periodicFIO_rpow_mul_weight_le
    {m ρ δ : ℝ} (hm : m < -(n : ℝ))
    {a : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℂ} (ha : IsToroidalSymbol m ρ δ a) :
    ∃ M > 0, ∀ (φ : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℝ)
      {p₀ : ℝ}, 1 < p₀ →
      ∀ {w : UnitAddTorus (Fin n) → ℝ≥0∞}, IsMuckenhouptWeight volume p₀ w →
      ∀ {f : UnitAddTorus (Fin n) → ℂ}, AEStronglyMeasurable f volume →
        ∫⁻ x : UnitAddTorus (Fin n), ‖periodicFIO φ a f x‖ₑ ^ p₀ * w x ≤
          ENNReal.ofReal (M ^ p₀) * muckenhouptConst volume p₀ w *
            ∫⁻ x : UnitAddTorus (Fin n), ‖f x‖ₑ ^ p₀ * w x := by
  obtain ⟨M, hM_pos, hM_ker⟩ := ha.exists_periodicFIOKernel_le_and_integral_eq hm
  refine ⟨M, hM_pos, fun φ {p₀} hp₀ {w} hw {f} hf_meas ↦ ?_⟩
  have hp₀_pos : 0 < p₀ := zero_lt_one.trans hp₀
  have hp₀1_pos : 0 < p₀ - 1 := sub_pos.2 hp₀
  have hap_ball := mul_rpow_setLAverage_le_muckenhouptConst
    (μ := (volume : Measure (UnitAddTorus (Fin n)))) p₀ w 0 zero_lt_one
  rw [ball_zero_one_eq_univ, setLAverage_eq, setLAverage_eq, Measure.restrict_univ,
    measure_univ, div_one, div_one] at hap_ball
  have hw_pos_int : 0 < ∫⁻ x : UnitAddTorus (Fin n), w x := by
    by_contra hle
    have h0 : ∫⁻ x : UnitAddTorus (Fin n), w x = 0 := nonpos_iff_eq_zero.1 (not_lt.1 hle)
    have hae0 := (lintegral_eq_zero_iff' hw.1).1 h0
    have hae_false : ∀ᵐ _ : UnitAddTorus (Fin n), False :=
      (hw.2.1.and hae0).mono fun x ⟨⟨hx_pos, _⟩, hx0⟩ ↦ hx_pos.ne' hx0
    exact absurd (ae_iff.1 hae_false) (by simp)
  have hdual_pos_int : 0 < ∫⁻ y : UnitAddTorus (Fin n), w y ^ (-(1 / (p₀ - 1))) := by
    have hdm : AEMeasurable (fun y ↦ w y ^ (-(1 / (p₀ - 1)))) volume := hw.1.pow_const _
    by_contra hle
    have h0 : ∫⁻ y : UnitAddTorus (Fin n), w y ^ (-(1 / (p₀ - 1))) = 0 :=
      nonpos_iff_eq_zero.1 (not_lt.1 hle)
    have hae0 := (lintegral_eq_zero_iff' hdm).1 h0
    have hae_false : ∀ᵐ _ : UnitAddTorus (Fin n), False :=
      (hw.2.1.and hae0).mono fun y ⟨⟨_, hy_top⟩, hy0⟩ ↦ by
        dsimp only at hy0
        rw [ENNReal.rpow_neg] at hy0
        exact ENNReal.inv_ne_zero.2 (ENNReal.rpow_ne_top_of_nonneg (by positivity) hy_top.ne) hy0
    exact absurd (ae_iff.1 hae_false) (by simp)
  have hap_pos : 0 < ENNReal.ofReal (M ^ p₀) * muckenhouptConst volume p₀ w := by
    have hMp_pos : 0 < ENNReal.ofReal (M ^ p₀) :=
      ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hM_pos p₀)
    have hmc_pos : 0 < muckenhouptConst volume p₀ w :=
      (ENNReal.mul_pos hw_pos_int.ne'
        (ENNReal.rpow_pos hdual_pos_int
          (by
            intro htop
            have htop_mul := ENNReal.mul_eq_top.2 (.inr ⟨ENNReal.rpow_eq_top_iff.2
              (.inr ⟨htop, hp₀1_pos⟩), hw_pos_int.ne'⟩)
            rw [mul_comm] at hap_ball
            exact hw.2.2.ne (top_unique (htop_mul ▸ hap_ball)))).ne').trans_le hap_ball
    exact ENNReal.mul_pos hMp_pos.ne' hmc_pos.ne'
  rcases eq_or_ne (∫⁻ x : UnitAddTorus (Fin n), ‖f x‖ₑ ^ p₀ * w x) ∞ with htop | hfin
  · rw [htop, ENNReal.mul_top hap_pos.ne']
    exact le_top
  let q₀ : ℝ := p₀ / (p₀ - 1)
  have hpq₀ : p₀.HolderConjugate q₀ := (Real.holderConjugate_iff_eq_conjExponent hp₀).2 rfl
  have h_l1_hold :
      ∫⁻ y : UnitAddTorus (Fin n), ‖f y‖ₑ ≤
        (∫⁻ y : UnitAddTorus (Fin n), ‖f y‖ₑ ^ p₀ * w y) ^ (1 / p₀) *
          (∫⁻ y : UnitAddTorus (Fin n), w y ^ (-(1 / (p₀ - 1)))) ^ (1 / q₀) := by
    let u₁ : UnitAddTorus (Fin n) → ℝ≥0∞ := fun y ↦ ‖f y‖ₑ * w y ^ (1 / p₀)
    let u₂ : UnitAddTorus (Fin n) → ℝ≥0∞ := fun y ↦ w y ^ (-(1 / p₀))
    have hae_eq : (fun y ↦ ‖f y‖ₑ) =ᵐ[volume] fun y ↦ u₁ y * u₂ y := by
      filter_upwards [hw.2.1] with y ⟨hy0, hytop⟩
      dsimp [u₁, u₂]
      rw [mul_assoc, ← ENNReal.rpow_add _ _ hy0.ne' hytop.ne, add_neg_cancel,
        ENNReal.rpow_zero, mul_one]
    have hu₁_p : (fun y ↦ u₁ y ^ p₀) = fun y ↦ ‖f y‖ₑ ^ p₀ * w y := by
      funext y; dsimp [u₁]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀_pos.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp₀_pos.ne', ENNReal.rpow_one]
    have hu₂_q : (fun y ↦ u₂ y ^ q₀) = fun y ↦ w y ^ (-(1 / (p₀ - 1))) := by
      funext y; dsimp [u₂]
      rw [← ENNReal.rpow_mul]
      congr 1
      dsimp [q₀]
      field_simp [hp₀_pos.ne', hp₀1_pos.ne']
    calc ∫⁻ y : UnitAddTorus (Fin n), ‖f y‖ₑ
        = ∫⁻ y : UnitAddTorus (Fin n), u₁ y * u₂ y := lintegral_congr_ae hae_eq
      _ ≤ (∫⁻ y, u₁ y ^ p₀) ^ (1 / p₀) * (∫⁻ y, u₂ y ^ q₀) ^ (1 / q₀) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq₀
            (hf_meas.eNorm.mul (hw.1.pow_const _)) (hw.1.pow_const _)
      _ = (∫⁻ y, ‖f y‖ₑ ^ p₀ * w y) ^ (1 / p₀) *
            (∫⁻ y, w y ^ (-(1 / (p₀ - 1)))) ^ (1 / q₀) := by
          rw [hu₁_p, hu₂_q]
  have hdual_lt_top : (∫⁻ y : UnitAddTorus (Fin n), w y ^ (-(1 / (p₀ - 1)))) < (∞ : ℝ≥0∞) := by
    by_contra hge
    rw [not_lt, top_le_iff] at hge
    have hmul_top :
        (∫⁻ x, w x) * (∫⁻ y, w y ^ (-(1 / (p₀ - 1)))) ^ (p₀ - 1) = (∞ : ℝ≥0∞) := by
      rw [hge, ENNReal.top_rpow_of_pos hp₀1_pos, ENNReal.mul_top hw_pos_int.ne']
    exact hw.2.2.ne (top_unique (hmul_top ▸ hap_ball))
  have hf_int : Integrable f volume := by
    refine ⟨hf_meas, ?_⟩
    rw [hasFiniteIntegral_def]
    exact h_l1_hold.trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin)
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hdual_lt_top.ne))
  have hpt_fio : ∀ x : UnitAddTorus (Fin n),
      ‖periodicFIO φ a f x‖ₑ ≤ ENNReal.ofReal M * ∫⁻ y : UnitAddTorus (Fin n), ‖f y‖ₑ := by
    intro x
    have hb := ((hM_ker φ).2 hf_int x).2
    have h_ofReal_int : ENNReal.ofReal (∫ y : UnitAddTorus (Fin n), ‖f y‖) =
        ∫⁻ y : UnitAddTorus (Fin n), ‖f y‖ₑ := by
      rw [ofReal_integral_norm_eq_lintegral_eNorm hf_int]
    calc ‖periodicFIO φ a f x‖ₑ
        = ENNReal.ofReal ‖periodicFIO φ a f x‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal (M * ∫ y : UnitAddTorus (Fin n), ‖f y‖) := ENNReal.ofReal_le_ofReal hb
      _ = ENNReal.ofReal M * ENNReal.ofReal (∫ y : UnitAddTorus (Fin n), ‖f y‖) :=
          ENNReal.ofReal_mul hM_pos.le
      _ = ENNReal.ofReal M * ∫⁻ y : UnitAddTorus (Fin n), ‖f y‖ₑ := by rw [h_ofReal_int]
  have h_l1_pow :
      (∫⁻ y : UnitAddTorus (Fin n), ‖f y‖ₑ) ^ p₀ ≤
        (∫⁻ y : UnitAddTorus (Fin n), ‖f y‖ₑ ^ p₀ * w y) *
          (∫⁻ y : UnitAddTorus (Fin n), w y ^ (-(1 / (p₀ - 1)))) ^ (p₀ - 1) := by
    have hp := ENNReal.rpow_le_rpow h_l1_hold hp₀_pos.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀_pos.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp₀_pos.ne', ENNReal.rpow_one, ← ENNReal.rpow_mul] at hp
    have hexp_q : 1 / q₀ * p₀ = p₀ - 1 := by
      dsimp [q₀]
      field_simp [hp₀_pos.ne', hp₀1_pos.ne']
    rwa [hexp_q] at hp
  have hMp_eq : ENNReal.ofReal M ^ p₀ = ENNReal.ofReal (M ^ p₀) := by
    rw [ENNReal.ofReal_rpow_of_pos hM_pos]
  calc ∫⁻ x : UnitAddTorus (Fin n), ‖periodicFIO φ a f x‖ₑ ^ p₀ * w x
      ≤ ∫⁻ x : UnitAddTorus (Fin n),
          (ENNReal.ofReal M * ∫⁻ y : UnitAddTorus (Fin n), ‖f y‖ₑ) ^ p₀ * w x :=
        lintegral_mono fun x ↦ by gcongr; exact hpt_fio x
    _ = (ENNReal.ofReal M ^ p₀ * (∫⁻ y : UnitAddTorus (Fin n), ‖f y‖ₑ) ^ p₀) *
          ∫⁻ x : UnitAddTorus (Fin n), w x := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀_pos.le, lintegral_const_mul'']
        exact hw.1
    _ ≤ (ENNReal.ofReal (M ^ p₀) *
          ((∫⁻ y, ‖f y‖ₑ ^ p₀ * w y) *
            (∫⁻ y, w y ^ (-(1 / (p₀ - 1)))) ^ (p₀ - 1))) *
          ∫⁻ x, w x := by
        rw [hMp_eq]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_l1_pow zero_le) zero_le
    _ = ENNReal.ofReal (M ^ p₀) *
          ((∫⁻ x, w x) * (∫⁻ y, w y ^ (-(1 / (p₀ - 1)))) ^ (p₀ - 1)) *
          ∫⁻ y, ‖f y‖ₑ ^ p₀ * w y := by ring
    _ ≤ ENNReal.ofReal (M ^ p₀) * muckenhouptConst volume p₀ w *
          ∫⁻ y, ‖f y‖ₑ ^ p₀ * w y := by
        gcongr

end WeightedLpBoundedness

/-! ### 4. $L^2(\mathbb{T}^n)$ Boundedness of Modulated Toroidal Operators via Spatial Decay -/

section VolumeBridge

private def lpCastMeasure {d : Type*} {μ₁ μ₂ : Measure (UnitAddTorus d)} (h : μ₁ = μ₂) :
    Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₂ :=
  h ▸ LinearIsometryEquiv.refl ℂ (Lp ℂ 2 μ₁)

private theorem mFourierCoeff_lpCastMeasure {d : Type*} [Fintype d]
    {μ₁ μ₂ : Measure (UnitAddTorus d)} (h : μ₁ = μ₂) (f : Lp ℂ 2 μ₁) (k : d → ℤ) :
    mFourierCoeff (lpCastMeasure h f) k = mFourierCoeff f k := by
  subst h; rfl

private theorem integral_norm_sq_lpCastMeasure {d : Type*}
    {μ₁ μ₂ : Measure (UnitAddTorus d)} (h : μ₁ = μ₂) (f : Lp ℂ 2 μ₁) :
    ∫ t, ‖(lpCastMeasure h f) t‖ ^ 2 ∂μ₂ = ∫ t, ‖f t‖ ^ 2 ∂μ₁ := by
  subst h; rfl

private theorem hasSum_sq_mFourierCoeff_cont {d : Type*} [Fintype d]
    (f : C(UnitAddTorus d, ℂ)) :
    HasSum (fun k : d → ℤ ↦ ‖mFourierCoeff f k‖ ^ 2) (∫ t : UnitAddTorus d, ‖f t‖ ^ 2) := by
  let e := lpCastMeasure (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := d))
  let fLp := ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus d)) ℂ f
  have hp := UnitAddTorus.hasSum_sq_mFourierCoeff (e fLp)
  have hae_vol : (fLp : UnitAddTorus d → ℂ) =ᵐ[volume] f := f.coeFn_toLp (p := 2) volume
  have hL : (fun k ↦ ‖mFourierCoeff (e fLp : UnitAddTorus d → ℂ) k‖ ^ 2) =
      fun k ↦ ‖mFourierCoeff f k‖ ^ 2 := by
    funext k
    congr 2
    rw [mFourierCoeff_lpCastMeasure]
    have hae : (fLp : UnitAddTorus d → ℂ) =ᵐ[Measure.pi fun _ ↦ AddCircle.haarAddCircle] f := by
      rwa [← TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    refine integral_congr_ae ?_
    filter_upwards [hae] with t ht
    rw [ht]
  have hR : (∫ t : UnitAddTorus d,
      ‖(e fLp) t‖ ^ 2 ∂(Measure.pi fun _ : d ↦ AddCircle.haarAddCircle)) =
      ∫ t : UnitAddTorus d, ‖f t‖ ^ 2 := by
    rw [integral_norm_sq_lpCastMeasure]
    refine integral_congr_ae ?_
    filter_upwards [hae_vol] with t ht
    rw [ht]
  exact hL ▸ hR ▸ hp

end VolumeBridge

section ModulatedL2Boundedness

variable {n : ℕ}

/-- **Fourier-modulated toroidal pseudodifferential operator** `T_{ψ, a}` associated to a real
frequency phase `ψ : (Fin n → ℤ) → ℝ` and toroidal symbol `a`:
`modulatedToroidalOp ψ a f x = ∑' ξ, mFourier ξ x * exp(2πi ψ ξ) * a x ξ * mFourierCoeff f ξ`.
When `ψ = 0`, this is the standard toroidal quantization `Op(a)` of Ruzhansky–Turunen. -/
def modulatedToroidalOp (ψ : (Fin n → ℤ) → ℝ)
    (a : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℂ)
    (f : UnitAddTorus (Fin n) → ℂ) (x : UnitAddTorus (Fin n)) : ℂ :=
  ∑' ξ : Fin n → ℤ,
    mFourier ξ x * Complex.exp (2 * Real.pi * Complex.I * ψ ξ) * a x ξ * mFourierCoeff f ξ

theorem modulatedToroidalOp_def (ψ : (Fin n → ℤ) → ℝ)
    (a : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℂ)
    (f : UnitAddTorus (Fin n) → ℂ) (x : UnitAddTorus (Fin n)) :
    modulatedToroidalOp ψ a f x =
      ∑' ξ : Fin n → ℤ,
        mFourier ξ x * Complex.exp (2 * Real.pi * Complex.I * ψ ξ) * a x ξ * mFourierCoeff f ξ := by
  rfl

@[simp, grind =]
theorem modulatedToroidalOp_apply (ψ : (Fin n → ℤ) → ℝ)
    (a : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℂ)
    (f : UnitAddTorus (Fin n) → ℂ) (x : UnitAddTorus (Fin n)) :
    modulatedToroidalOp ψ a f x =
      ∑' ξ : Fin n → ℤ,
        mFourier ξ x * Complex.exp (2 * Real.pi * Complex.I * ψ ξ) * a x ξ * mFourierCoeff f ξ := by
  rfl

/-- **Spatial Fourier multiplier decomposition, smoothness preservation, and $L^2(\mathbb{T}^n)$
boundedness of modulated toroidal operators**: if `0 ≤ δ`, `m + (n + 1) * δ ≤ 0`, and
`a ∈ IsToroidalSymbol m ρ δ`, then there exists `C > 0` (independent of `ψ` and `f`) such that for
every real sequence `ψ : (Fin n → ℤ) → ℝ` and every `f ∈ smoothFunctions (Fin n)`:
1. `modulatedToroidalOp ψ a f ∈ smoothFunctions (Fin n)`,
2. `modulatedToroidalOp ψ a f x = ∑' η, mFourier η x * ∑' ξ, (mFourierCoeff (a · ξ) η *
   exp(2πi ψ ξ) * mFourierCoeff f ξ) * mFourier ξ x`, and
3. `∫ x, ‖modulatedToroidalOp ψ a f x‖^2 ≤ C^2 * ∫ x, ‖f x‖^2`. -/
theorem IsToroidalSymbol.exists_L2_norm_modulatedToroidalOp_le
    {m ρ δ : ℝ} (hδ : 0 ≤ δ) (hmδ : m + (n + 1 : ℝ) * δ ≤ 0)
    {a : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℂ} (ha : IsToroidalSymbol m ρ δ a) :
    ∃ C > 0, ∀ (ψ : (Fin n → ℤ) → ℝ)
      {f : UnitAddTorus (Fin n) → ℂ}, f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n) →
        modulatedToroidalOp ψ a f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n) ∧
        (∀ x : UnitAddTorus (Fin n),
          modulatedToroidalOp ψ a f x =
            ∑' η : Fin n → ℤ, mFourier η x *
              ∑' ξ : Fin n → ℤ,
                (mFourierCoeff (fun y ↦ a y ξ) η *
                  Complex.exp (2 * Real.pi * Complex.I * ψ ξ) * mFourierCoeff f ξ) *
                  mFourier ξ x) ∧
        (∫ x : UnitAddTorus (Fin n), ‖modulatedToroidalOp ψ a f x‖ ^ 2) ≤
          C ^ 2 * ∫ x : UnitAddTorus (Fin n), ‖f x‖ ^ 2 := by
  obtain ⟨Cr, hCr_pos, hCr⟩ := ha.exists_fwdDiff_mFourierCoeff_le hδ (n + 1) 0
  have ha_hat_le : ∀ η ξ : Fin n → ℤ,
      ‖mFourierCoeff (fun y ↦ a y ξ) η‖ ≤ Cr * japaneseBracket η ^ (-(n + 1 : ℝ)) := by
    intro η ξ
    have hb := hCr η ξ
    simp only [fwdDiff_zero, Nat.cast_add, Nat.cast_one] at hb
    have hxi_le :
        japaneseBracket ξ ^ (m - ρ * ∑ _ : Fin n, ((0 : ℕ) : ℝ) + (n + 1 : ℝ) * δ) ≤ 1 := by
      have hexp : m - ρ * ∑ _ : Fin n, ((0 : ℕ) : ℝ) + (n + 1 : ℝ) * δ ≤ 0 := by simpa using hmδ
      simpa only [Real.rpow_zero] using japaneseBracket_rpow_mono ξ hexp
    exact hb.trans ((mul_le_mul_of_nonneg_left hxi_le
      (mul_nonneg hCr_pos.le (japaneseBracket_rpow_pos η _).le)).trans_eq (mul_one _))
  have hsum_eta : Summable fun η : Fin n → ℤ ↦ japaneseBracket η ^ (-(n + 1 : ℝ)) :=
    summable_japaneseBracket_rpow (by linarith)
  have htsum_eta_pos : 0 < ∑' η : Fin n → ℤ, japaneseBracket η ^ (-(n + 1 : ℝ)) := by
    have h0 := hsum_eta.le_tsum 0 fun η _ ↦ (japaneseBracket_rpow_pos η _).le
    rw [japaneseBracket_zero, Real.one_rpow] at h0
    exact zero_lt_one.trans_le h0
  set C : ℝ := Cr * ∑' η : Fin n → ℤ, japaneseBracket η ^ (-(n + 1 : ℝ))
  have hC_pos : 0 < C := mul_pos hCr_pos htsum_eta_pos
  refine ⟨C, hC_pos, fun ψ {f} hf ↦ ?_⟩
  let c : (Fin n → ℤ) → (Fin n → ℤ) → ℂ := fun η ξ ↦
    mFourierCoeff (fun y ↦ a y ξ) η *
      Complex.exp (2 * Real.pi * Complex.I * ψ ξ) * mFourierCoeff f ξ
  let g : (Fin n → ℤ) → UnitAddTorus (Fin n) → ℂ := fun η x ↦
    ∑' ξ : Fin n → ℤ, c η ξ * mFourier ξ x
  have hc_norm : ∀ η ξ : Fin n → ℤ,
      ‖c η ξ‖ ≤ (Cr * japaneseBracket η ^ (-(n + 1 : ℝ))) * ‖mFourierCoeff f ξ‖ := by
    intro η ξ
    dsimp [c]
    rw [norm_mul, norm_mul, norm_cexp_two_pi_I_mul_real, mul_one]
    exact mul_le_mul_of_nonneg_right (ha_hat_le η ξ) (norm_nonneg _)
  have hf_sum_pow : ∀ k : ℕ, Summable fun ξ : Fin n → ℤ ↦ ‖mFourierCoeff f ξ‖ * ‖ξ‖ ^ k := by
    intro k
    refine (TauCeti.UnitAddTorus.summable_norm_mFourierCoeff_mul_pow hf zero_le_one
      k).of_nonneg_of_le (fun _ ↦ by positivity) fun ξ ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_nonneg ξ]) k) (norm_nonneg _)
  have hf_sum : Summable fun ξ : Fin n → ℤ ↦ ‖mFourierCoeff f ξ‖ := by
    simpa using hf_sum_pow 0
  have hg_smooth : ∀ η : Fin n → ℤ, g η ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n) := by
    intro η
    exact TauCeti.UnitAddTorus.tsum_smul_mFourier_mem_smoothFunctions (c := c η) fun k ↦ by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun ξ ↦ ?_)
        ((hf_sum_pow k).mul_left (Cr * japaneseBracket η ^ (-(n + 1 : ℝ))))
      calc ‖c η ξ‖ * ‖ξ‖ ^ k
          ≤ ((Cr * japaneseBracket η ^ (-(n + 1 : ℝ))) * ‖mFourierCoeff f ξ‖) * ‖ξ‖ ^ k :=
            mul_le_mul_of_nonneg_right (hc_norm η ξ) (by positivity)
        _ = (Cr * japaneseBracket η ^ (-(n + 1 : ℝ))) * (‖mFourierCoeff f ξ‖ * ‖ξ‖ ^ k) := by ring
  have hc_norm_sum : ∀ η : Fin n → ℤ, Summable fun ξ : Fin n → ℤ ↦ ‖c η ξ‖ := fun η ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hc_norm η) (hf_sum.mul_left _)
  have hg_coeff : ∀ η ξ : Fin n → ℤ, mFourierCoeff (g η) ξ = c η ξ := fun η ξ ↦ by
    simpa only [g, smul_eq_mul] using
      TauCeti.UnitAddTorus.mFourierCoeff_tsum_smul_mFourier (hc_norm_sum η) ξ
  have hdecomp : ∀ x : UnitAddTorus (Fin n),
      modulatedToroidalOp ψ a f x = ∑' η : Fin n → ℤ, mFourier η x * g η x := by
    intro x
    let F : (Fin n → ℤ) × (Fin n → ℤ) → ℂ := fun p ↦
      mFourier p.1 x * (c p.1 p.2 * mFourier p.2 x)
    have hF_norm : ∀ p : (Fin n → ℤ) × (Fin n → ℤ),
        ‖F p‖ ≤ (Cr * japaneseBracket p.1 ^ (-(n + 1 : ℝ))) * ‖mFourierCoeff f p.2‖ := by
      intro p
      dsimp [F]
      rw [norm_mul, norm_mFourier_apply, one_mul, norm_mul, norm_mFourier_apply, mul_one]
      exact hc_norm p.1 p.2
    have hprod_sum : Summable fun p : (Fin n → ℤ) × (Fin n → ℤ) ↦
        (Cr * japaneseBracket p.1 ^ (-(n + 1 : ℝ))) * ‖mFourierCoeff f p.2‖ :=
      (hsum_eta.mul_left Cr).mul_of_nonneg hf_sum
        (fun _ ↦ mul_nonneg hCr_pos.le (japaneseBracket_rpow_pos _ _).le)
        (fun _ ↦ norm_nonneg _)
    have hF_sum : Summable F :=
      Summable.of_norm (hprod_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hF_norm)
    have hlhs : modulatedToroidalOp ψ a f x = ∑' ξ : Fin n → ℤ, ∑' η : Fin n → ℤ, F (η, ξ) := by
      rw [modulatedToroidalOp_apply]
      refine tsum_congr fun ξ ↦ ?_
      rw [ha.spatial_mFourier_expansion x ξ]
      rw [show mFourier ξ x * Complex.exp (2 * Real.pi * Complex.I * ψ ξ) *
            (∑' η : Fin n → ℤ, mFourier η x * mFourierCoeff (fun y ↦ a y ξ) η) *
            mFourierCoeff f ξ =
          (mFourier ξ x * Complex.exp (2 * Real.pi * Complex.I * ψ ξ) * mFourierCoeff f ξ) *
            ∑' η : Fin n → ℤ, mFourier η x * mFourierCoeff (fun y ↦ a y ξ) η by ring,
        ← tsum_mul_left]
      refine tsum_congr fun η ↦ ?_
      dsimp [F, c]; ring
    have hrhs : (∑' η : Fin n → ℤ, mFourier η x * g η x) =
        ∑' η : Fin n → ℤ, ∑' ξ : Fin n → ℤ, F (η, ξ) := by
      refine tsum_congr fun η ↦ ?_
      dsimp [g, F]
      rw [← tsum_mul_left]
    rw [hlhs, hF_sum.tsum_comm, hrhs]
  have hT_smooth : modulatedToroidalOp ψ a f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n) := by
    let G : (Fin n → ℤ) × (Fin n → ℤ) → ℂ := fun q ↦ c q.1 (q.2 - q.1)
    have hG_bound_k : ∀ k : ℕ, Summable fun q : (Fin n → ℤ) × (Fin n → ℤ) ↦
        ‖G q‖ * ‖q.2‖ ^ k := by
      intro k
      set r_k : ℕ := k + n + 2
      obtain ⟨Crk, hCrk_pos, hCrk⟩ := ha.exists_fwdDiff_mFourierCoeff_le hδ r_k 0
      set s_xi : ℝ := m + (r_k : ℝ) * δ
      set N_k : ℕ := Nat.ceil (max s_xi 0) + k + n + 2
      obtain ⟨Cfk, hCfk_pos, hCfk⟩ := exists_norm_mFourierCoeff_le_japaneseBracket_rpow hf N_k
      have hexp_eta : (k : ℝ) - (r_k : ℝ) < -(n : ℝ) := by
        dsimp [r_k]; push_cast; linarith
      have hexp_xi : s_xi + (k : ℝ) - (N_k : ℝ) < -(n : ℝ) := by
        have hle : s_xi ≤ Nat.ceil (max s_xi 0) := (le_max_left s_xi 0).trans (Nat.le_ceil _)
        dsimp [N_k]; push_cast; linarith
      have hsum_prod : Summable fun p : (Fin n → ℤ) × (Fin n → ℤ) ↦
          (2 ^ ((k : ℝ) / 2) * Crk * Cfk * japaneseBracket p.1 ^ ((k : ℝ) - r_k)) *
            japaneseBracket p.2 ^ (s_xi + (k : ℝ) - N_k) :=
        ((summable_japaneseBracket_rpow hexp_eta).mul_left _).mul_of_nonneg
          (summable_japaneseBracket_rpow hexp_xi)
          (fun _ ↦ mul_nonneg (by positivity) (japaneseBracket_rpow_pos _ _).le)
          (fun _ ↦ (japaneseBracket_rpow_pos _ _).le)
      let shear : (Fin n → ℤ) × (Fin n → ℤ) ≃ (Fin n → ℤ) × (Fin n → ℤ) :=
        { toFun := fun q ↦ (q.1, q.2 - q.1)
          invFun := fun p ↦ (p.1, p.2 + p.1)
          left_inv := fun q ↦ by simp
          right_inv := fun p ↦ by simp }
      have hsum_shear := shear.summable_iff.2 hsum_prod
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun q ↦ ?_) hsum_shear
      have h_ahat : ‖mFourierCoeff (fun y ↦ a y (q.2 - q.1)) q.1‖ ≤
          Crk * japaneseBracket q.1 ^ (-(r_k : ℝ)) * japaneseBracket (q.2 - q.1) ^ s_xi := by
        simpa [s_xi] using hCrk q.1 (q.2 - q.1)
      have h_peetre : japaneseBracket q.2 ^ (k : ℝ) ≤
          2 ^ ((k : ℝ) / 2) * japaneseBracket q.1 ^ (k : ℝ) *
            japaneseBracket (q.2 - q.1) ^ (k : ℝ) := by
        have hp := japaneseBracket_peetre (k : ℝ) q.1 (q.2 - q.1)
        have hadd : q.1 + (q.2 - q.1) = q.2 := by abel
        rwa [hadd, abs_of_nonneg (Nat.cast_nonneg k)] at hp
      have hnorm_jb : ‖q.2‖ ^ k ≤ japaneseBracket q.2 ^ (k : ℝ) := by
        rw [Real.rpow_natCast]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_japaneseBracket q.2) k
      have hGq : ‖G q‖ ≤
          (Crk * japaneseBracket q.1 ^ (-(r_k : ℝ)) * japaneseBracket (q.2 - q.1) ^ s_xi) *
            (Cfk * japaneseBracket (q.2 - q.1) ^ (-(N_k : ℝ))) := by
        dsimp [G, c]
        rw [norm_mul, norm_mul, norm_cexp_two_pi_I_mul_real, mul_one]
        exact mul_le_mul h_ahat (hCfk (q.2 - q.1)) (norm_nonneg _)
          (mul_nonneg (mul_nonneg hCrk_pos.le (japaneseBracket_rpow_pos _ _).le)
            (japaneseBracket_rpow_pos _ _).le)
      have hCfk_nn : 0 ≤ Cfk * japaneseBracket (q.2 - q.1) ^ (-(N_k : ℝ)) :=
        mul_nonneg hCfk_pos.le (japaneseBracket_rpow_pos _ _).le
      have hCrk_nn : 0 ≤ Crk * japaneseBracket q.1 ^ (-(r_k : ℝ)) *
          japaneseBracket (q.2 - q.1) ^ s_xi :=
        mul_nonneg (mul_nonneg hCrk_pos.le (japaneseBracket_rpow_pos _ _).le)
          (japaneseBracket_rpow_pos _ _).le
      calc ‖G q‖ * ‖q.2‖ ^ k
          ≤ ((Crk * japaneseBracket q.1 ^ (-(r_k : ℝ)) * japaneseBracket (q.2 - q.1) ^ s_xi) *
              (Cfk * japaneseBracket (q.2 - q.1) ^ (-(N_k : ℝ)))) *
            (2 ^ ((k : ℝ) / 2) * japaneseBracket q.1 ^ (k : ℝ) *
              japaneseBracket (q.2 - q.1) ^ (k : ℝ)) :=
            mul_le_mul hGq (hnorm_jb.trans h_peetre) (by positivity)
              (mul_nonneg hCrk_nn hCfk_nn)
        _ = (2 ^ ((k : ℝ) / 2) * Crk * Cfk *
              (japaneseBracket q.1 ^ (k : ℝ) * japaneseBracket q.1 ^ (-(r_k : ℝ)))) *
              (japaneseBracket (q.2 - q.1) ^ s_xi * japaneseBracket (q.2 - q.1) ^ (k : ℝ) *
                japaneseBracket (q.2 - q.1) ^ (-(N_k : ℝ))) := by ring
        _ = (2 ^ ((k : ℝ) / 2) * Crk * Cfk * japaneseBracket q.1 ^ ((k : ℝ) - r_k)) *
              japaneseBracket (q.2 - q.1) ^ (s_xi + (k : ℝ) - N_k) := by
            rw [← Real.rpow_add (japaneseBracket_pos q.1),
              ← Real.rpow_add (japaneseBracket_pos (q.2 - q.1)),
              ← Real.rpow_add (japaneseBracket_pos (q.2 - q.1))]
            congr 3
    let d_coeff : (Fin n → ℤ) → ℂ := fun ζ ↦ ∑' η : Fin n → ℤ, G (η, ζ)
    have hd_decay : ∀ k : ℕ, Summable fun ζ : Fin n → ℤ ↦ ‖d_coeff ζ‖ * ‖ζ‖ ^ k := by
      intro k
      have hswap : Summable fun p : (Fin n → ℤ) × (Fin n → ℤ) ↦ ‖G (p.2, p.1)‖ * ‖p.1‖ ^ k :=
        (Equiv.prodComm (Fin n → ℤ) (Fin n → ℤ)).summable_iff.2 (hG_bound_k k)
      have htsum_zeta : Summable fun ζ : Fin n → ℤ ↦ ∑' η : Fin n → ℤ, ‖G (η, ζ)‖ * ‖ζ‖ ^ k :=
        hswap.prod
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun ζ ↦ ?_) htsum_zeta
      have h0 : Summable fun p : (Fin n → ℤ) × (Fin n → ℤ) ↦ ‖G (p.2, p.1)‖ := by
        refine ((Equiv.prodComm (Fin n → ℤ) (Fin n → ℤ)).summable_iff.2 (hG_bound_k 0)).congr
          fun p ↦ ?_
        rcases p with ⟨a, b⟩
        simp [Equiv.prodComm]
      have hG_eta : Summable fun η : Fin n → ℤ ↦ ‖G (η, ζ)‖ := h0.prod_factor ζ
      rw [tsum_mul_right]
      exact mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hG_eta) (by positivity)
    have hsm_d := TauCeti.UnitAddTorus.tsum_smul_mFourier_mem_smoothFunctions hd_decay
    have heq_fn : modulatedToroidalOp ψ a f =
        fun x ↦ ∑' ζ : Fin n → ℤ, d_coeff ζ • mFourier ζ x := by
      funext x
      rw [hdecomp x]
      let H : (Fin n → ℤ) × (Fin n → ℤ) → ℂ := fun q ↦ G q * mFourier q.2 x
      have hH_sum : Summable H := by
        refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_)
          (hG_bound_k 0))
        dsimp [H]
        rw [norm_mul, norm_mFourier_apply, mul_one, pow_zero, mul_one]
      have hl : (∑' η : Fin n → ℤ, mFourier η x * g η x) =
          ∑' η : Fin n → ℤ, ∑' ζ : Fin n → ℤ, H (η, ζ) := by
        refine tsum_congr fun η ↦ ?_
        dsimp [g, H, G]
        rw [← tsum_mul_left]
        let e : (Fin n → ℤ) ≃ (Fin n → ℤ) := Equiv.subRight η
        rw [← e.tsum_eq]
        refine tsum_congr fun ζ ↦ ?_
        have hmf : mFourier η x * mFourier (ζ - η) x = mFourier ζ x := by
          rw [← mFourier_add]
          congr 2; abel
        simp only [e, Equiv.subRight_apply]
        calc mFourier η x * (c η (ζ - η) * mFourier (ζ - η) x)
            = c η (ζ - η) * (mFourier η x * mFourier (ζ - η) x) := by ring
          _ = c η (ζ - η) * mFourier ζ x := by rw [hmf]
      have hr : (∑' ζ : Fin n → ℤ, d_coeff ζ • mFourier ζ x) =
          ∑' ζ : Fin n → ℤ, ∑' η : Fin n → ℤ, H (η, ζ) := by
        refine tsum_congr fun ζ ↦ ?_
        dsimp [d_coeff, H]
        exact (tsum_mul_right (f := fun η ↦ G (η, ζ)) (a := mFourier ζ x)).symm
      have hcomm : (∑' η : Fin n → ℤ, ∑' ζ : Fin n → ℤ, H (η, ζ)) =
          ∑' ζ : Fin n → ℤ, ∑' η : Fin n → ℤ, H (η, ζ) :=
        (Summable.tsum_comm (f := fun η ζ ↦ H (η, ζ)) hH_sum).symm
      rw [hl, hcomm, hr]
    rwa [heq_fn]
  refine ⟨hT_smooth, hdecomp, ?_⟩
  set w_eta : (Fin n → ℤ) → ℝ := fun η ↦ japaneseBracket η ^ (-(n + 1 : ℝ))
  set S_eta : ℝ := ∑' η : Fin n → ℤ, w_eta η
  have hf_cont : Continuous f := TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions hf
  have hf_planch : HasSum (fun ξ : Fin n → ℤ ↦ ‖mFourierCoeff f ξ‖ ^ 2)
      (∫ x : UnitAddTorus (Fin n), ‖f x‖ ^ 2) :=
    hasSum_sq_mFourierCoeff_cont ⟨f, hf_cont⟩
  have hg_l2 : ∀ η : Fin n → ℤ,
      (∫ x : UnitAddTorus (Fin n), ‖g η x‖ ^ 2) ≤
        (Cr * w_eta η) ^ 2 * ∫ x : UnitAddTorus (Fin n), ‖f x‖ ^ 2 := by
    intro η
    have hg_cont : Continuous (g η) :=
      TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions (hg_smooth η)
    have hp : HasSum (fun ξ : Fin n → ℤ ↦ ‖mFourierCoeff (g η) ξ‖ ^ 2)
        (∫ x : UnitAddTorus (Fin n), ‖g η x‖ ^ 2) :=
      hasSum_sq_mFourierCoeff_cont ⟨g η, hg_cont⟩
    rw [← hp.tsum_eq, ← hf_planch.tsum_eq, ← tsum_mul_left]
    have hmaj : Summable fun ξ : Fin n → ℤ ↦ (Cr * w_eta η) ^ 2 * ‖mFourierCoeff f ξ‖ ^ 2 :=
      hf_planch.summable.mul_left _
    refine Summable.tsum_le_tsum (fun ξ ↦ ?_) hp.summable hmaj
    rw [hg_coeff η ξ, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hc_norm η ξ) 2
  have hg_sup : ∀ (η : Fin n → ℤ) (x : UnitAddTorus (Fin n)),
      ‖g η x‖ ≤ (Cr * w_eta η) * ∑' ξ : Fin n → ℤ, ‖mFourierCoeff f ξ‖ := by
    intro η x
    have hterm : ∀ ξ : Fin n → ℤ,
        ‖c η ξ * mFourier ξ x‖ ≤ (Cr * w_eta η) * ‖mFourierCoeff f ξ‖ := fun ξ ↦ by
      rw [norm_mul, norm_mFourier_apply, mul_one]
      exact hc_norm η ξ
    have hmaj := hf_sum.mul_left (Cr * w_eta η)
    calc ‖g η x‖
        ≤ ∑' ξ : Fin n → ℤ, ‖c η ξ * mFourier ξ x‖ :=
          norm_tsum_le_tsum_norm (hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm)
      _ ≤ ∑' ξ : Fin n → ℤ, (Cr * w_eta η) * ‖mFourierCoeff f ξ‖ :=
          Summable.tsum_le_tsum hterm
            (hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm) hmaj
      _ = (Cr * w_eta η) * ∑' ξ : Fin n → ℤ, ‖mFourierCoeff f ξ‖ := tsum_mul_left
  let Q : (Fin n → ℤ) → UnitAddTorus (Fin n) → ℝ := fun η x ↦ ‖g η x‖ ^ 2 / w_eta η
  have hQ_le_const : ∀ (η : Fin n → ℤ) (x : UnitAddTorus (Fin n)),
      Q η x ≤ (Cr ^ 2 * (∑' ξ : Fin n → ℤ, ‖mFourierCoeff f ξ‖) ^ 2) * w_eta η := by
    intro η x
    have hw_pos : 0 < w_eta η := japaneseBracket_rpow_pos η _
    dsimp [Q]
    rw [div_le_iff₀ hw_pos]
    calc ‖g η x‖ ^ 2
        ≤ ((Cr * w_eta η) * ∑' ξ : Fin n → ℤ, ‖mFourierCoeff f ξ‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hg_sup η x) 2
      _ = (Cr ^ 2 * (∑' ξ : Fin n → ℤ, ‖mFourierCoeff f ξ‖) ^ 2) * w_eta η * w_eta η := by ring
  have hQ_sum_pt : ∀ x : UnitAddTorus (Fin n), Summable fun η : Fin n → ℤ ↦ Q η x := fun x ↦
    Summable.of_nonneg_of_le (fun η ↦ div_nonneg (sq_nonneg _) (japaneseBracket_rpow_pos η _).le)
      (fun η ↦ hQ_le_const η x) (hsum_eta.mul_left _)
  have hpt_cs : ∀ x : UnitAddTorus (Fin n),
      ‖modulatedToroidalOp ψ a f x‖ ^ 2 ≤ S_eta * ∑' η : Fin n → ℤ, Q η x := by
    intro x
    have hg_sum_x : Summable fun η : Fin n → ℤ ↦ ‖g η x‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun η ↦ hg_sup η x)
        ((hsum_eta.mul_left Cr).mul_right _)
    have hT_le_sum : ‖modulatedToroidalOp ψ a f x‖ ≤ ∑' η : Fin n → ℤ, ‖g η x‖ := by
      rw [hdecomp x]
      refine (norm_tsum_le_tsum_norm ?_).trans_eq ?_
      · refine hg_sum_x.congr fun η ↦ ?_
        rw [norm_mul, norm_mFourier_apply, one_mul]
      · refine tsum_congr fun η ↦ ?_
        rw [norm_mul, norm_mFourier_apply, one_mul]
    have hsum_sq_le : (∑' η : Fin n → ℤ, ‖g η x‖) ^ 2 ≤ S_eta * ∑' η : Fin n → ℤ, Q η x := by
      have hfin : ∀ s : Finset (Fin n → ℤ),
          (∑ η ∈ s, ‖g η x‖) ^ 2 ≤ S_eta * ∑' η : Fin n → ℤ, Q η x := by
        intro s
        have hrew : ∑ η ∈ s, ‖g η x‖ =
            ∑ η ∈ s, Real.sqrt (w_eta η) * (‖g η x‖ / Real.sqrt (w_eta η)) := by
          refine Finset.sum_congr rfl fun η _ ↦ ?_
          have hpos : 0 < Real.sqrt (w_eta η) := Real.sqrt_pos.2 (japaneseBracket_rpow_pos η _)
          rw [mul_div_cancel₀ _ hpos.ne']
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
          (fun η ↦ Real.sqrt (w_eta η)) (fun η ↦ ‖g η x‖ / Real.sqrt (w_eta η))
        rw [← hrew] at hcs
        have hsq1 : (∑ η ∈ s, Real.sqrt (w_eta η) ^ 2) = ∑ η ∈ s, w_eta η :=
          Finset.sum_congr rfl fun η _ ↦ Real.sq_sqrt (japaneseBracket_rpow_pos η _).le
        have hsq2 : (∑ η ∈ s, (‖g η x‖ / Real.sqrt (w_eta η)) ^ 2) = ∑ η ∈ s, Q η x := by
          refine Finset.sum_congr rfl fun η _ ↦ ?_
          rw [div_pow, Real.sq_sqrt (japaneseBracket_rpow_pos η _).le]
        rw [hsq1, hsq2] at hcs
        have hle1 : ∑ η ∈ s, w_eta η ≤ S_eta :=
          hsum_eta.sum_le_tsum s fun η _ ↦ (japaneseBracket_rpow_pos η _).le
        have hle2 : ∑ η ∈ s, Q η x ≤ ∑' η : Fin n → ℤ, Q η x :=
          (hQ_sum_pt x).sum_le_tsum s fun η _ ↦
            div_nonneg (sq_nonneg _) (japaneseBracket_rpow_pos η _).le
        exact hcs.trans (mul_le_mul hle1 hle2
          (Finset.sum_nonneg fun η _ ↦ div_nonneg (sq_nonneg _) (japaneseBracket_rpow_pos η _).le)
          htsum_eta_pos.le)
      have htend_sum : Tendsto (fun s : Finset (Fin n → ℤ) ↦ ∑ η ∈ s, ‖g η x‖)
          atTop (𝓝 (∑' η : Fin n → ℤ, ‖g η x‖)) := by
        simpa only [HasSum, SummationFilter.unconditional_filter] using hg_sum_x.hasSum
      exact le_of_tendsto (htend_sum.pow 2) (Eventually.of_forall hfin)
    exact (pow_le_pow_left₀ (norm_nonneg _) hT_le_sum 2).trans hsum_sq_le
  have hQ_int : ∀ η : Fin n → ℤ, Integrable (Q η) volume := fun η ↦
    ((TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions (hg_smooth η)).norm.pow 2).div_const _
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hQ_int_sum : Summable fun η : Fin n → ℤ ↦ ∫ x : UnitAddTorus (Fin n), ‖Q η x‖ := by
    have hmaj : Summable fun η : Fin n → ℤ ↦
        (Cr ^ 2 * (∑' ξ : Fin n → ℤ, ‖mFourierCoeff f ξ‖) ^ 2) * w_eta η :=
      hsum_eta.mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun η ↦ ?_) hmaj
    have hpt : ∀ x : UnitAddTorus (Fin n),
        ‖Q η x‖ ≤ (Cr ^ 2 * (∑' ξ : Fin n → ℤ, ‖mFourierCoeff f ξ‖) ^ 2) * w_eta η := fun x ↦ by
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (japaneseBracket_rpow_pos η _).le)]
      exact hQ_le_const η x
    calc ∫ x : UnitAddTorus (Fin n), ‖Q η x‖
        ≤ ∫ _x : UnitAddTorus (Fin n),
            (Cr ^ 2 * (∑' ξ : Fin n → ℤ, ‖mFourierCoeff f ξ‖) ^ 2) * w_eta η :=
          integral_mono (hQ_int η).norm (integrable_const _) hpt
      _ = (Cr ^ 2 * (∑' ξ : Fin n → ℤ, ‖mFourierCoeff f ξ‖) ^ 2) * w_eta η := by simp
  have htsum_Q_int :
      Integrable (fun x : UnitAddTorus (Fin n) ↦ ∑' η : Fin n → ℤ, Q η x) volume := by
    have hcont_tsum_Q : Continuous fun x : UnitAddTorus (Fin n) ↦ ∑' η : Fin n → ℤ, Q η x := by
      refine continuous_tsum (fun η ↦ ((TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
          (hg_smooth η)).norm.pow 2).div_const _)
        (hsum_eta.mul_left (Cr ^ 2 * (∑' ξ : Fin n → ℤ, ‖mFourierCoeff f ξ‖) ^ 2))
        fun η x ↦ by
          rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (japaneseBracket_rpow_pos η _).le)]
          exact hQ_le_const η x
    exact hcont_tsum_Q.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hT_int : Integrable (fun x : UnitAddTorus (Fin n) ↦ ‖modulatedToroidalOp ψ a f x‖ ^ 2)
      volume :=
    ((TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions hT_smooth).norm.pow 2)
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have heq_w : (fun η : Fin n → ℤ ↦
      ((Cr * w_eta η) ^ 2 * ∫ x : UnitAddTorus (Fin n), ‖f x‖ ^ 2) / w_eta η) =
      fun η ↦ (Cr ^ 2 * ∫ x : UnitAddTorus (Fin n), ‖f x‖ ^ 2) * w_eta η := by
    funext η
    have hw_ne : w_eta η ≠ 0 := (japaneseBracket_rpow_pos η _).ne'
    field_simp [hw_ne]
  calc ∫ x : UnitAddTorus (Fin n), ‖modulatedToroidalOp ψ a f x‖ ^ 2
      ≤ ∫ x : UnitAddTorus (Fin n), S_eta * ∑' η : Fin n → ℤ, Q η x :=
        integral_mono hT_int (htsum_Q_int.const_mul S_eta) hpt_cs
    _ = S_eta * ∫ x : UnitAddTorus (Fin n), ∑' η : Fin n → ℤ, Q η x :=
        integral_const_mul _ _
    _ = S_eta * ∑' η : Fin n → ℤ, ∫ x : UnitAddTorus (Fin n), Q η x := by
        rw [integral_tsum_of_summable_integral_norm hQ_int hQ_int_sum]
    _ = S_eta * ∑' η : Fin n → ℤ, (∫ x : UnitAddTorus (Fin n), ‖g η x‖ ^ 2) / w_eta η := by
        refine congrArg (S_eta * ·) (tsum_congr fun η ↦ integral_div _ _)
    _ ≤ S_eta * ∑' η : Fin n → ℤ,
          ((Cr * w_eta η) ^ 2 * ∫ x : UnitAddTorus (Fin n), ‖f x‖ ^ 2) / w_eta η := by
        refine mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum (fun η ↦ ?_) ?_ ?_)
          htsum_eta_pos.le
        · exact div_le_div_of_nonneg_right (hg_l2 η) (japaneseBracket_rpow_pos η _).le
        · refine hQ_int_sum.congr fun η ↦ ?_
          rw [integral_congr_ae (.of_forall fun x ↦
            Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (japaneseBracket_rpow_pos η _).le)),
            ← integral_div]
        · rw [heq_w]; exact hsum_eta.mul_left _
    _ = C ^ 2 * ∫ x : UnitAddTorus (Fin n), ‖f x‖ ^ 2 := by
        rw [heq_w, tsum_mul_left]
        dsimp [C, S_eta]; ring

end ModulatedL2Boundedness

/-! ### 5. Sharpness Counterexamples: Constant Phase and Positive Order -/

section SharpnessCounterexamples

/-- **Constant-phase $L^2(\mathbb{T}^n)$ unboundedness at orders $m \ge -n / 2$**:
for any dimension `n ≥ 1` and any order `m ≥ -(n : ℝ) / 2`, the frequency symbol
`a(x, ξ) = ⟨ξ⟩^m` belongs to `IsToroidalSymbol m 1 0` on
`UnitAddTorus (Fin n) × (Fin n → ℤ)`, yet for the constant zero phase `φ ≡ 0` there is no
constant `C ≥ 0` satisfying `∫ x, ‖periodicFIO 0 a f x‖^2 ≤ C^2 * ∫ x, ‖f x‖^2` for all
`f ∈ smoothFunctions (Fin n)`. -/
theorem not_exists_L2_bound_periodicFIO_zero_phase
    {n : ℕ} (hn : 0 < n) {m : ℝ} (hm : -(n : ℝ) / 2 ≤ m) :
    let a : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℂ :=
      fun _x ξ ↦ ((japaneseBracket ξ ^ m : ℝ) : ℂ)
    IsToroidalSymbol m 1 0 a ∧
      ¬∃ C : ℝ, 0 ≤ C ∧ ∀ f : UnitAddTorus (Fin n) → ℂ,
        f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n) →
          (∫ x : UnitAddTorus (Fin n), ‖periodicFIO (fun _ _ ↦ 0) a f x‖ ^ 2) ≤
            C ^ 2 * ∫ x : UnitAddTorus (Fin n), ‖f x‖ ^ 2 := by
  intro a
  refine ⟨isToroidalSymbol_japaneseBracket_rpow n m, ?_⟩
  rintro ⟨C, _, hC⟩
  let shell : ℕ → Finset (Fin n → ℤ) := fun k ↦
    Fintype.piFinset fun _ : Fin n ↦ Finset.Ico ((2 : ℤ) ^ k) ((2 : ℤ) ^ (k + 1))
  have hshell_card : ∀ k : ℕ, (shell k).card = 2 ^ (n * k) := fun k ↦ by
    have hIco : (Finset.Ico ((2 : ℤ) ^ k) ((2 : ℤ) ^ (k + 1))).card = 2 ^ k := by
      rw [Int.card_Ico]
      have hsub : (2 : ℤ) ^ (k + 1) - (2 : ℤ) ^ k = ((2 ^ k : ℕ) : ℤ) := by
        rw [pow_succ]; push_cast; ring
      rw [hsub, Int.toNat_natCast]
    simp [shell, Fintype.card_piFinset, hIco, ← pow_mul, mul_comm]
  have hshell_disj : ∀ k₁ k₂ : ℕ, k₁ ≠ k₂ → Disjoint (shell k₁) (shell k₂) := by
    intro k₁ k₂ hne
    rw [Finset.disjoint_left]
    intro ξ h₁ h₂
    let j₀ : Fin n := ⟨0, hn⟩
    have hm₁ := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 h₁ j₀)
    have hm₂ := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 h₂ j₀)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hle : (2 : ℤ) ^ (k₁ + 1) ≤ (2 : ℤ) ^ k₂ :=
        pow_le_pow_right₀ (by norm_num) hlt
      linarith [hm₁.2, hm₂.1]
    · have hle : (2 : ℤ) ^ (k₂ + 1) ≤ (2 : ℤ) ^ k₁ :=
        pow_le_pow_right₀ (by norm_num) hlt
      linarith [hm₂.2, hm₁.1]
  have hshell_jb : ∀ (k : ℕ) {ξ : Fin n → ℤ}, ξ ∈ shell k →
      japaneseBracket ξ ≤ (4 * ((n : ℝ) + 1)) * (2 : ℝ) ^ k := by
    intro k ξ hξ
    have hnorm : ‖ξ‖ ≤ (2 : ℝ) ^ (k + 1) := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
      have hi := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hξ i)
      have h0 : (0 : ℝ) ≤ (ξ i : ℝ) := by
        exact_mod_cast le_trans (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ k) hi.1
      have hlt : (ξ i : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
        exact_mod_cast hi.2.le
      rw [Int.norm_eq_abs, abs_of_nonneg h0]
      exact hlt
    have h1 : 1 + (2 : ℝ) ^ (k + 1) ≤ 4 * (2 : ℝ) ^ k := by
      have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
      calc 1 + (2 : ℝ) ^ (k + 1) ≤ 2 * (2 : ℝ) ^ (k + 1) := by linarith
        _ = 4 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
    calc japaneseBracket ξ
        ≤ ((n : ℝ) + 1) * (1 + ‖ξ‖) := japaneseBracket_le_mul_one_add_norm ξ
      _ ≤ ((n : ℝ) + 1) * (1 + (2 : ℝ) ^ (k + 1)) := by gcongr
      _ ≤ ((n : ℝ) + 1) * (4 * (2 : ℝ) ^ k) := by gcongr
      _ = (4 * ((n : ℝ) + 1)) * (2 : ℝ) ^ k := by ring
  set c₀ : ℝ := ((4 * ((n : ℝ) + 1)) ^ n)⁻¹
  have hc₀_pos : 0 < c₀ := by positivity
  have hshell_sum : ∀ k : ℕ, c₀ ≤ ∑ ξ ∈ shell k, japaneseBracket ξ ^ (-(n : ℝ)) := fun k ↦ by
    have hterm : ∀ ξ ∈ shell k,
        c₀ * ((2 : ℝ) ^ (n * k))⁻¹ ≤ japaneseBracket ξ ^ (-(n : ℝ)) := fun ξ hξ ↦ by
      rw [Real.rpow_neg (japaneseBracket_pos ξ).le, Real.rpow_natCast]
      have hpow : japaneseBracket ξ ^ n ≤ (4 * ((n : ℝ) + 1)) ^ n * (2 : ℝ) ^ (n * k) := by
        calc japaneseBracket ξ ^ n
            ≤ ((4 * ((n : ℝ) + 1)) * (2 : ℝ) ^ k) ^ n :=
              pow_le_pow_left₀ (japaneseBracket_pos ξ).le (hshell_jb k hξ) n
          _ = (4 * ((n : ℝ) + 1)) ^ n * ((2 : ℝ) ^ k) ^ n := mul_pow _ _ _
          _ = (4 * ((n : ℝ) + 1)) ^ n * (2 : ℝ) ^ (n * k) := by rw [← pow_mul, mul_comm k n]
      have hinv := inv_anti₀ (pow_pos (japaneseBracket_pos ξ) n) hpow
      rwa [mul_inv] at hinv
    calc c₀
        = ((2 : ℝ) ^ (n * k)) * (c₀ * ((2 : ℝ) ^ (n * k))⁻¹) := by
          have h2ne : (2 : ℝ) ^ (n * k) ≠ 0 := by positivity
          field_simp [h2ne]
      _ = ((shell k).card : ℝ) * (c₀ * ((2 : ℝ) ^ (n * k))⁻¹) := by
          rw [hshell_card]; push_cast; rfl
      _ = ∑ _ξ ∈ shell k, (c₀ * ((2 : ℝ) ^ (n * k))⁻¹) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ξ ∈ shell k, japaneseBracket ξ ^ (-(n : ℝ)) :=
          Finset.sum_le_sum hterm
  obtain ⟨K, hK⟩ := exists_nat_gt (C ^ 2 / c₀)
  let S : Finset (Fin n → ℤ) := (Finset.range (K + 1)).biUnion shell
  have hS_ne : S.Nonempty := by
    refine ⟨fun _ ↦ 1, Finset.mem_biUnion.2 ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ K), ?_⟩⟩
    exact Fintype.mem_piFinset.2 fun _ ↦ Finset.mem_Ico.2 (by norm_num)
  have hS_gt : C ^ 2 < ∑ ξ ∈ S, japaneseBracket ξ ^ (2 * m) := by
    have hK_mul : C ^ 2 < ((K + 1 : ℕ) : ℝ) * c₀ := by
      have h1 : C ^ 2 < (K : ℝ) * c₀ := (div_lt_iff₀ hc₀_pos).1 hK
      have h2 : (K : ℝ) * c₀ < ((K + 1 : ℕ) : ℝ) * c₀ := by
        push_cast
        exact mul_lt_mul_of_pos_right (by linarith) hc₀_pos
      exact h1.trans h2
    have hdisj : Set.PairwiseDisjoint (Finset.range (K + 1) : Set ℕ) shell :=
      fun k₁ _ k₂ _ hne ↦ hshell_disj k₁ k₂ hne
    calc C ^ 2
        < ((K + 1 : ℕ) : ℝ) * c₀ := hK_mul
      _ = ∑ _k ∈ Finset.range (K + 1), c₀ := by simp
      _ ≤ ∑ k ∈ Finset.range (K + 1), ∑ ξ ∈ shell k, japaneseBracket ξ ^ (-(n : ℝ)) :=
          Finset.sum_le_sum fun k _ ↦ hshell_sum k
      _ = ∑ ξ ∈ S, japaneseBracket ξ ^ (-(n : ℝ)) := (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ ξ ∈ S, japaneseBracket ξ ^ (2 * m) :=
          Finset.sum_le_sum fun ξ _ ↦ japaneseBracket_rpow_mono ξ (by linarith)
  let f : UnitAddTorus (Fin n) → ℂ := fun x ↦
    ∑ ξ ∈ S, ((japaneseBracket ξ ^ m : ℝ) : ℂ) • mFourier ξ x
  have hf_smooth : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n) := by
    rw [show f = ∑ ξ ∈ S, ((japaneseBracket ξ ^ m : ℝ) : ℂ) •
        (mFourier ξ : UnitAddTorus (Fin n) → ℂ) from by funext x; simp [f]]
    exact Submodule.sum_mem _ fun ξ _ ↦
      Submodule.smul_mem _ _ (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions ξ)
  have hf_coeff : ∀ η : Fin n → ℤ,
      mFourierCoeff f η = if η ∈ S then ((japaneseBracket η ^ m : ℝ) : ℂ) else 0 := by
    intro η
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    have hsm : ∀ ξ : Fin n → ℤ, Integrable (fun x : UnitAddTorus (Fin n) ↦
        mFourier (-η) x • (((japaneseBracket ξ ^ m : ℝ) : ℂ) • mFourier ξ x)) volume := fun ξ ↦ by
      have hmem : ((japaneseBracket ξ ^ m : ℝ) : ℂ) •
          ⇑(mFourier (ξ - η)) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n) :=
        Submodule.smul_mem _ _ (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions (ξ - η))
      refine (TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions hmem).congr
        (.of_forall fun x ↦ ?_)
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [show ξ - η = -η + ξ from sub_eq_neg_add _ _, mFourier_add]
      ring
    simp_rw [f, Finset.smul_sum]
    rw [integral_finsetSum _ fun ξ _ ↦ hsm ξ]
    have hswap_sum : (∑ ξ ∈ S, ∫ x : UnitAddTorus (Fin n),
        mFourier (-η) x • (((japaneseBracket ξ ^ m : ℝ) : ℂ) • mFourier ξ x)) =
        ∑ ξ ∈ S, if ξ = η then ((japaneseBracket ξ ^ m : ℝ) : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      have hint := TauCeti.UnitAddTorus.mFourierCoeff_mFourier (d := Fin n) ξ η
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume] at hint
      have hswap : (∫ x : UnitAddTorus (Fin n), mFourier (-η) x •
          (((japaneseBracket ξ ^ m : ℝ) : ℂ) • mFourier ξ x)) =
          ((japaneseBracket ξ ^ m : ℝ) : ℂ) •
            ∫ x : UnitAddTorus (Fin n), mFourier (-η) x • mFourier ξ x := by
        rw [← integral_smul]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        simp [smul_eq_mul]; ring
      rw [hswap, hint]
      simp [smul_eq_mul, Pi.single_apply, eq_comm]
    rw [hswap_sum]
    by_cases hη : η ∈ S
    · simp only [hη, ↓reduceIte]
      rw [Finset.sum_eq_single η (fun ξ _ hne ↦ by simp [hne]) (fun h ↦ absurd hη h)]
      simp
    · simp only [hη, ↓reduceIte]
      refine Finset.sum_eq_zero fun ξ hξ ↦ ?_
      have hne : ξ ≠ η := fun h ↦ hη (h ▸ hξ)
      simp [hne]
  have hf_l2 : (∫ x : UnitAddTorus (Fin n), ‖f x‖ ^ 2) =
      ∑ ξ ∈ S, japaneseBracket ξ ^ (2 * m) := by
    have hf_cont : Continuous f :=
      TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions hf_smooth
    have hp : HasSum (fun ξ : Fin n → ℤ ↦ ‖mFourierCoeff f ξ‖ ^ 2)
        (∫ x : UnitAddTorus (Fin n), ‖f x‖ ^ 2) :=
      hasSum_sq_mFourierCoeff_cont ⟨f, hf_cont⟩
    have hsupp : (∑' ξ : Fin n → ℤ, ‖mFourierCoeff f ξ‖ ^ 2) =
        ∑ ξ ∈ S, ‖mFourierCoeff f ξ‖ ^ 2 :=
      tsum_eq_sum fun ξ hξ ↦ by simp [hf_coeff ξ, hξ]
    rw [← hp.tsum_eq, hsupp]
    refine Finset.sum_congr rfl fun ξ hξ ↦ ?_
    simp only [hf_coeff ξ, hξ, ↓reduceIte]
    rw [Complex.norm_real, Real.norm_of_nonneg (japaneseBracket_rpow_pos _ _).le,
      ← Real.rpow_natCast, ← Real.rpow_mul (japaneseBracket_pos _).le]
    congr 1; ring
  have h_fio_val : ∀ x : UnitAddTorus (Fin n),
      periodicFIO (fun _ _ ↦ 0) a f x =
        ((∑ ξ ∈ S, japaneseBracket ξ ^ (2 * m) : ℝ) : ℂ) := by
    intro x
    rw [periodicFIO_apply]
    have hsupp : (∑' ξ : Fin n → ℤ,
          Complex.exp (2 * Real.pi * Complex.I * ((0 : ℝ) : ℂ)) * a x ξ *
            mFourierCoeff f ξ) =
        ∑ ξ ∈ S,
          Complex.exp (2 * Real.pi * Complex.I * ((0 : ℝ) : ℂ)) * a x ξ *
            mFourierCoeff f ξ :=
      tsum_eq_sum fun ξ hξ ↦ by simp [hf_coeff ξ, hξ]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hsupp ⊢
    rw [hsupp, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun ξ hξ ↦ ?_
    simp only [hf_coeff ξ, hξ, ↓reduceIte]
    dsimp [a]
    rw [← Complex.ofReal_mul, ← Real.rpow_add (japaneseBracket_pos _)]
    congr 2; ring
  have h_lhs_eq : (∫ x : UnitAddTorus (Fin n), ‖periodicFIO (fun _ _ ↦ 0) a f x‖ ^ 2) =
      (∑ ξ ∈ S, japaneseBracket ξ ^ (2 * m)) ^ 2 := by
    have hpt : ∀ x : UnitAddTorus (Fin n),
        ‖periodicFIO (fun _ _ ↦ 0) a f x‖ ^ 2 =
          (∑ ξ ∈ S, japaneseBracket ξ ^ (2 * m)) ^ 2 := fun x ↦ by
      rw [h_fio_val x, Complex.norm_real, Real.norm_of_nonneg
        (Finset.sum_nonneg fun ξ _ ↦ (japaneseBracket_rpow_pos _ _).le)]
    simp_rw [hpt]
    simp
  have h_test := hC f hf_smooth
  rw [h_lhs_eq, hf_l2] at h_test
  set T : ℝ := ∑ ξ ∈ S, japaneseBracket ξ ^ (2 * m)
  have hT_pos : 0 < T :=
    Finset.sum_pos (fun ξ _ ↦ japaneseBracket_rpow_pos ξ (2 * m)) hS_ne
  have hT_le : T ≤ C ^ 2 := le_of_mul_le_mul_right (by simpa [sq] using h_test) hT_pos
  linarith


/-- **Positive-order $L^2(\mathbb{T}^n)$ unboundedness**:
for any dimension `n ≥ 1` and positive order `m > 0`, the symbol `a_m(x, ξ) = ⟨ξ⟩^m` belongs to
`IsToroidalSymbol m 1 0`, yet `modulatedToroidalOp 0 a_m` is unbounded on `L²(𝕋^n)`: there is no
`C ≥ 0` such that `∫ x, ‖modulatedToroidalOp 0 a_m f x‖^2 ≤ C^2 * ∫ x, ‖f x‖^2` for all
`f ∈ smoothFunctions (Fin n)`. -/
theorem not_exists_L2_bound_modulatedToroidalOp_pos_order
    {n : ℕ} (hn : 0 < n) {m : ℝ} (hm : 0 < m) :
    let a : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℂ :=
      fun _x ξ ↦ ((japaneseBracket ξ ^ m : ℝ) : ℂ)
    IsToroidalSymbol m 1 0 a ∧
      ¬∃ C : ℝ, 0 ≤ C ∧ ∀ f : UnitAddTorus (Fin n) → ℂ,
        f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n) →
          (∫ x : UnitAddTorus (Fin n), ‖modulatedToroidalOp (fun _ ↦ 0) a f x‖ ^ 2) ≤
            C ^ 2 * ∫ x : UnitAddTorus (Fin n), ‖f x‖ ^ 2 := by
  intro a
  refine ⟨isToroidalSymbol_japaneseBracket_rpow n m, ?_⟩
  rintro ⟨C, hC_nn, hC⟩
  let j₀ : Fin n := ⟨0, hn⟩
  obtain ⟨K, hK⟩ := (tendsto_rpow_atTop hm).eventually_gt_atTop C |>.and
    (Filter.eventually_ge_atTop (1 : ℝ)) |>.exists
  set k : ℕ := Nat.ceil K
  have hk_ge_K : K ≤ k := Nat.le_ceil K
  have hkm_gt : C < (k : ℝ) ^ m := by
    have hpow : K ^ m ≤ (k : ℝ) ^ m :=
      Real.rpow_le_rpow (by linarith [hK.2]) hk_ge_K hm.le
    exact hK.1.trans_le hpow
  let ξ₀ : Fin n → ℤ := (k : ℤ) • latticeBasisVec j₀
  let u : UnitAddTorus (Fin n) → ℂ := mFourier ξ₀
  have hu_smooth : u ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n) :=
    TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions ξ₀
  have hu_l2 : (∫ x : UnitAddTorus (Fin n), ‖u x‖ ^ 2) = 1 := by
    simp [u]
  have hu_op : ∀ x : UnitAddTorus (Fin n),
      modulatedToroidalOp (fun _ ↦ 0) a u x = ((japaneseBracket ξ₀ ^ m : ℝ) : ℂ) * u x := fun x ↦ by
    rw [modulatedToroidalOp_apply, tsum_eq_single ξ₀ (fun ξ hne ↦ by
      simp [u, TauCeti.UnitAddTorus.mFourierCoeff_mFourier, hne.symm])]
    simp [u, a, TauCeti.UnitAddTorus.mFourierCoeff_mFourier, mul_comm]
  have h_op_l2 : (∫ x : UnitAddTorus (Fin n), ‖modulatedToroidalOp (fun _ ↦ 0) a u x‖ ^ 2) =
      (japaneseBracket ξ₀ ^ m) ^ 2 := by
    have hpt : ∀ x : UnitAddTorus (Fin n),
        ‖modulatedToroidalOp (fun _ ↦ 0) a u x‖ ^ 2 = (japaneseBracket ξ₀ ^ m) ^ 2 := fun x ↦ by
      rw [hu_op x, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (japaneseBracket_rpow_pos _ _).le,
        show ‖u x‖ = 1 from norm_mFourier_apply _ _, mul_one]
    simp_rw [hpt]
    simp
  have hjb_ge : (k : ℝ) ≤ japaneseBracket ξ₀ := by
    have h := abs_cast_le_japaneseBracket ξ₀ j₀
    simpa [ξ₀] using h
  have hjb_m_gt : C < japaneseBracket ξ₀ ^ m :=
    hkm_gt.trans_le (Real.rpow_le_rpow (Nat.cast_nonneg k) hjb_ge hm.le)
  have h_test := hC u hu_smooth
  rw [h_op_l2, hu_l2, mul_one] at h_test
  nlinarith [hjb_m_gt, hC_nn]

end SharpnessCounterexamples

end PaperLib.UnitAddTorus

end
