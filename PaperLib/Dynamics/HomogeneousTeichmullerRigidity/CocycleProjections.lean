module

public import PaperLib.Analysis.Spectral.TransferCocycle.Defs
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Weyl Equidistribution and Real $\mathrm{SL}(2, \mathbb{R})$ Singular-Value Projections

Elementary foundations under standard Lean axioms supporting the construction of continuous
invariant stable and
unstable line bundles for uniformly hyperbolic quasiperiodic $\mathrm{SL}(2, \mathbb{R})$ cocycles:

- Uniform Weyl equidistribution for continuous $1$-periodic observables along irrational rotations.
- Closed-form $2 \times 2$ real $\mathrm{SL}(2, \mathbb{R})$ singular values `lamPlus`/`lamMinus`,
  minimal-singular-value rank-one orthogonal projection `minProj`, and exact complex $L^2$ operator
  norm identity `‖realToComplexMat M‖ ^ 2 = lamPlus M`.
- Quantitative perturbation bounds `frobSq_minProj_step_le` and `frobSq_invariance_step_le`
  governing convergence and cocycle invariance of minimal projections.

## Main declarations

- `Dynamics.tendsto_uniformly_birkhoff_irrational`: uniform Birkhoff ergodic convergence for
  continuous $1$-periodic real functions under an irrational rotation.
- `Dynamics.vecSq`, `Dynamics.det2`, `Dynamics.frobSq`, `Dynamics.realToComplexMat`,
  `Dynamics.realPartMat`, `Dynamics.lamPlus`, `Dynamics.lamMinus`, `Dynamics.minProj`,
  `Dynamics.IsRankOneProj`, `Dynamics.projUnitVec`: $2 \times 2$ real matrix and projection API.
- `Dynamics.opNorm_realToComplexMat_sq`, `Dynamics.frobSq_minProj_step_le`,
  `Dynamics.frobSq_invariance_step_le`: operator-norm and projection-perturbation estimates.

## Source correspondence

Under standard Lean axioms, algebraic and equidistribution foundations supporting
`Dynamics.exists_exponential_dichotomy_of_uniformlyHyperbolic` and
`Dynamics.johnson_hyperbolicity_iff_notMem_spectrum`.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Matrix Matrix.Norms.L2Operator

local notation "SL2ℂ" => Matrix.SpecialLinearGroup (Fin 2) ℂ
local notation "Mat2ℂ" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Mat2ℝ" => Matrix (Fin 2) (Fin 2) ℝ

namespace Dynamics

/-! ### 1. Weyl's Uniform Equidistribution for Irrational Rotations -/

section WeylEquidistribution

private lemma birkhoff_fourier_tendsto_zero {α : ℝ} (hα : Irrational α) {m : ℤ} (hm : m ≠ 0) :
    ∀ ε > 0, ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ x : AddCircle (1 : ℝ),
      ‖((n : ℂ)⁻¹ * ∑ k ∈ Finset.range n,
          fourier (T := (1 : ℝ)) m (x + (k : ℤ) • (α : AddCircle (1 : ℝ)))) -
        ∫ t : AddCircle (1 : ℝ), fourier (T := (1 : ℝ)) m t ∂AddCircle.haarAddCircle‖ < ε := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hint0 :
      ∫ t : AddCircle (1 : ℝ), fourier (T := (1 : ℝ)) m t ∂AddCircle.haarAddCircle = 0 := by
    have h := fourierCoeff_fourier (T := (1 : ℝ)) m
    have h0 : fourierCoeff (T := (1 : ℝ)) (fourier m) 0 = 0 := by
      rw [h, Pi.single_eq_of_ne (Ne.symm hm)]
    simpa [fourierCoeff] using h0
  let ω : ℂ := fourier (T := (1 : ℝ)) m (α : AddCircle (1 : ℝ))
  have hω_ne : ω ≠ 1 := by
    intro h1
    rw [show ω = Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ) / ((1 : ℝ) : ℂ)) from
      fourier_coe_apply (T := (1 : ℝ)) (n := m) (x := α), Complex.ofReal_one, div_one,
      Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hma : (m : ℂ) * (α : ℂ) = (k : ℂ) := by
      apply mul_left_cancel₀ h2pi
      calc (2 * Real.pi * Complex.I) * ((m : ℂ) * (α : ℂ))
          = 2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ) := by ring
        _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
        _ = (2 * Real.pi * Complex.I) * (k : ℂ) := by ring
    have hmaR : (m : ℝ) * α = (k : ℝ) := by
      have := congrArg Complex.re hma
      simpa using this
    have hrat : (((k : ℚ) / (m : ℚ) : ℚ) : ℝ) = α := by
      have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
      push_cast
      exact (div_eq_iff hmR).mpr (by linarith)
    exact hα ⟨(k : ℚ) / (m : ℚ), hrat⟩
  have hω_norm : ‖ω‖ = 1 := Circle.norm_coe _
  have hωsub_pos : 0 < ‖ω - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hω_ne)
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (ε * ‖ω - 1‖))
  refine ⟨max N 1, le_max_right N 1, fun n hn x ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hN_lt : 2 / (ε * ‖ω - 1‖) < (n : ℝ) :=
    hN.trans_le (by exact_mod_cast (le_max_left N 1).trans hn)
  rw [hint0, sub_zero]
  have hterm : ∀ k : ℕ,
      fourier (T := (1 : ℝ)) m (x + (k : ℤ) • (α : AddCircle (1 : ℝ))) =
        fourier (T := (1 : ℝ)) m x * ω ^ k := fun k ↦ by
    induction k with
    | zero => simp [fourier_apply]
    | succ k ih =>
      have hadd : x + ((k + 1 : ℕ) : ℤ) • (α : AddCircle (1 : ℝ)) =
          (x + (k : ℤ) • (α : AddCircle (1 : ℝ))) + (α : AddCircle (1 : ℝ)) := by
        push_cast; rw [add_zsmul, one_zsmul, add_assoc]
      rw [hadd, fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul, ← fourier_apply,
        ← fourier_apply, ih, pow_succ, mul_assoc]
  have hsum : ∑ k ∈ Finset.range n,
      fourier (T := (1 : ℝ)) m (x + (k : ℤ) • (α : AddCircle (1 : ℝ))) =
      fourier (T := (1 : ℝ)) m x * ((ω ^ n - 1) / (ω - 1)) := by
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.mul_sum, geom_sum_eq hω_ne n]
  rw [hsum, norm_mul, norm_inv, Complex.norm_natCast, norm_mul,
    show ‖fourier (T := (1 : ℝ)) m x‖ = 1 from Circle.norm_coe _, one_mul, norm_div]
  have hnum : ‖ω ^ n - 1‖ ≤ 2 := by
    calc ‖ω ^ n - 1‖ ≤ ‖ω ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [norm_pow, hω_norm, one_pow, norm_one]
      _ = 2 := by norm_num
  calc (n : ℝ)⁻¹ * (‖ω ^ n - 1‖ / ‖ω - 1‖)
      ≤ (n : ℝ)⁻¹ * (2 / ‖ω - 1‖) := by gcongr
    _ = 2 / ((n : ℝ) * ‖ω - 1‖) := by ring
    _ < ε := by
        rw [div_lt_iff₀ (mul_pos hn_pos hωsub_pos)]
        have := (div_lt_iff₀ (mul_pos hε hωsub_pos)).mp hN_lt
        linarith

private lemma tendsto_uniformly_birkhoff_addCircle {α : ℝ} (hα : Irrational α)
    (g : C(AddCircle (1 : ℝ), ℂ)) :
    ∀ ε > 0, ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ x : AddCircle (1 : ℝ),
      ‖((n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, g (x + (k : ℤ) • (α : AddCircle (1 : ℝ)))) -
        ∫ t : AddCircle (1 : ℝ), g t ∂AddCircle.haarAddCircle‖ < ε := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let B : ℕ → C(AddCircle (1 : ℝ), ℂ) → AddCircle (1 : ℝ) → ℂ :=
    fun n f x ↦ (n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, f (x + (k : ℤ) • (α : AddCircle (1 : ℝ)))
  let I : C(AddCircle (1 : ℝ), ℂ) → ℂ :=
    fun f ↦ ∫ t : AddCircle (1 : ℝ), f t ∂AddCircle.haarAddCircle
  let S : Submodule ℂ C(AddCircle (1 : ℝ), ℂ) :=
    { carrier := {f | ∀ ε > 0, ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ x, ‖B n f x - I f‖ < ε}
      add_mem' := fun {f₁ f₂} hf₁ hf₂ ε hε ↦ by
        obtain ⟨N₁, hN₁, hf₁'⟩ := hf₁ (ε / 2) (half_pos hε)
        obtain ⟨N₂, hN₂, hf₂'⟩ := hf₂ (ε / 2) (half_pos hε)
        refine ⟨max N₁ N₂, hN₁.trans (le_max_left _ _), fun n hn x ↦ ?_⟩
        have hB : B n (f₁ + f₂) x = B n f₁ x + B n f₂ x := by
          simp [B, Finset.sum_add_distrib, mul_add]
        have hI : I (f₁ + f₂) = I f₁ + I f₂ :=
          integral_add (f₁.continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
            (f₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        rw [hB, hI, show B n f₁ x + B n f₂ x - (I f₁ + I f₂) =
            (B n f₁ x - I f₁) + (B n f₂ x - I f₂) by ring]
        calc ‖(B n f₁ x - I f₁) + (B n f₂ x - I f₂)‖
            ≤ ‖B n f₁ x - I f₁‖ + ‖B n f₂ x - I f₂‖ := norm_add_le _ _
          _ < ε / 2 + ε / 2 := add_lt_add (hf₁' n ((le_max_left _ _).trans hn) x)
              (hf₂' n ((le_max_right _ _).trans hn) x)
          _ = ε := add_halves ε
      zero_mem' := fun ε hε ↦ ⟨1, le_rfl, fun n _ x ↦ by simp [B, I, hε]⟩
      smul_mem' := fun c f hf ε hε ↦ by
        rcases eq_or_ne c 0 with rfl | hc
        · exact ⟨1, le_rfl, fun n _ x ↦ by simp [B, I, hε]⟩
        · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
          obtain ⟨N, hN, hf'⟩ := hf (ε / ‖c‖) (div_pos hε hcpos)
          refine ⟨N, hN, fun n hn x ↦ ?_⟩
          have hB : B n (c • f) x = c * B n f x := by
            simp only [B, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
            ring
          have hI : I (c • f) = c * I f := by
            simpa [I, smul_eq_mul] using
              integral_smul c (f : AddCircle (1 : ℝ) → ℂ) (μ := AddCircle.haarAddCircle)
          rw [hB, hI, ← mul_sub, norm_mul]
          exact (mul_lt_mul_of_pos_left (hf' n hn x) hcpos).trans_eq (mul_div_cancel₀ ε hcpos.ne') }
  have hspan : Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ)))) ≤ S := by
    rw [Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    rcases eq_or_ne m 0 with rfl | hm
    · intro ε hε
      refine ⟨1, le_rfl, fun n hn x ↦ ?_⟩
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
      have hB : B n (fourier 0) x = 1 := by simp [B, inv_mul_cancel₀ hn0]
      have hI : I (fourier 0) = 1 := by simp [I]
      rw [hB, hI, sub_self, norm_zero]; exact hε
    · exact birkhoff_fourier_tendsto_zero hα hm
  have hdense := span_fourier_closure_eq_top (T := (1 : ℝ))
  have hg_mem : g ∈ (Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ))))).topologicalClosure := by
    rw [hdense]; trivial
  intro ε hε
  obtain ⟨h, hh_span, hgh⟩ := Metric.mem_closure_iff.mp hg_mem (ε / 3) (by linarith)
  obtain ⟨N, hN, hh'⟩ := hspan hh_span (ε / 3) (by linarith)
  refine ⟨N, hN, fun n hn x ↦ ?_⟩
  have hn1 : 1 ≤ n := hN.trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hdist_le : ∀ y : AddCircle (1 : ℝ), ‖g y - h y‖ ≤ dist g h := fun y ↦ by
    rw [dist_eq_norm]; exact ContinuousMap.norm_coe_le_norm (g - h) y
  have hBdiff : ‖B n g x - B n h x‖ ≤ dist g h := by
    have heq : B n g x - B n h x =
        (n : ℂ)⁻¹ * ∑ k ∈ Finset.range n,
          (g (x + (k : ℤ) • (α : AddCircle (1 : ℝ))) -
            h (x + (k : ℤ) • (α : AddCircle (1 : ℝ)))) := by
      simp only [B, ← mul_sub, ← Finset.sum_sub_distrib]
    rw [heq, norm_mul, norm_inv, Complex.norm_natCast]
    calc (n : ℝ)⁻¹ * ‖∑ k ∈ Finset.range n,
            (g (x + (k : ℤ) • (α : AddCircle (1 : ℝ))) -
              h (x + (k : ℤ) • (α : AddCircle (1 : ℝ))))‖
        ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
            ‖g (x + (k : ℤ) • (α : AddCircle (1 : ℝ))) -
              h (x + (k : ℤ) • (α : AddCircle (1 : ℝ)))‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ (n : ℝ)⁻¹ * ∑ _k ∈ Finset.range n, dist g h := by
          gcongr with k _; exact hdist_le _
      _ = dist g h := by simp [inv_mul_cancel_left₀ hn_pos.ne']
  have hIdiff : ‖I g - I h‖ ≤ dist g h := by
    have hsub : I g - I h = ∫ t : AddCircle (1 : ℝ), (g t - h t) ∂AddCircle.haarAddCircle :=
      (integral_sub
        (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm
    rw [hsub]
    calc ‖∫ t : AddCircle (1 : ℝ), (g t - h t) ∂AddCircle.haarAddCircle‖
        ≤ ∫ t : AddCircle (1 : ℝ), ‖g t - h t‖ ∂AddCircle.haarAddCircle :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _t : AddCircle (1 : ℝ), dist g h ∂AddCircle.haarAddCircle :=
          integral_mono
            ((g - h).continuous.norm.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            (integrable_const _) hdist_le
      _ = dist g h := by simp
  have hsplit : B n g x - I g = (B n g x - B n h x) + (B n h x - I h) + (I h - I g) := by ring
  rw [hsplit]
  calc ‖(B n g x - B n h x) + (B n h x - I h) + (I h - I g)‖
      ≤ ‖(B n g x - B n h x) + (B n h x - I h)‖ + ‖I h - I g‖ := norm_add_le _ _
    _ ≤ ‖B n g x - B n h x‖ + ‖B n h x - I h‖ + ‖I g - I h‖ := by
        rw [norm_sub_rev (I h) (I g)]; gcongr; exact norm_add_le _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        have h1 : ‖B n g x - B n h x‖ < ε / 3 := hBdiff.trans_lt hgh
        have h2 : ‖B n h x - I h‖ < ε / 3 := hh' n hn x
        have h3 : ‖I g - I h‖ < ε / 3 := hIdiff.trans_lt hgh
        linarith
    _ = ε := by ring

/-- **Weyl's Uniform Equidistribution**: Birkhoff averages of any continuous $1$-periodic real
function along an irrational rotation converge uniformly to its integral over $[0, 1]$. -/
theorem tendsto_uniformly_birkhoff_irrational {α : ℝ} (hα : Irrational α)
    {f : ℝ → ℝ} (hf : Continuous f) (hper : Function.Periodic f 1) :
    ∀ ε > 0, ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ x : ℝ,
      |(∑ k ∈ Finset.range n, f (x + (k : ℝ) * α)) / (n : ℝ) - ∫ t in (0 : ℝ)..1, f t| < ε := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hperC : Function.Periodic (fun t : ℝ ↦ (f t : ℂ)) 1 := fun t ↦ by
    simpa using congrArg Complex.ofReal (hper t)
  let g : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨hperC.lift, (Complex.continuous_ofReal.comp hf).quotient_liftOn' _⟩
  have hg_apply : ∀ t : ℝ, g (t : AddCircle (1 : ℝ)) = (f t : ℂ) := fun t ↦ hperC.lift_coe t
  have hI_eq : ∫ t : AddCircle (1 : ℝ), g t ∂AddCircle.haarAddCircle =
      ((∫ t in (0 : ℝ)..1, f t : ℝ) : ℂ) := by
    have h0 := fourierCoeff_eq_intervalIntegral (T := (1 : ℝ)) g 0 0
    have hL : fourierCoeff (T := (1 : ℝ)) g 0 =
        ∫ t : AddCircle (1 : ℝ), g t ∂AddCircle.haarAddCircle := by
      simp [fourierCoeff]
    rw [hL] at h0
    rw [h0]
    simp only [zero_add, neg_zero, fourier_zero, one_smul, div_one]
    have hcongr : (fun x : ℝ ↦ g (x : AddCircle (1 : ℝ))) = fun x : ℝ ↦ (f x : ℂ) :=
      funext hg_apply
    rw [hcongr, intervalIntegral.integral_ofReal]
  intro ε hε
  obtain ⟨N, hN, hbound⟩ := tendsto_uniformly_birkhoff_addCircle hα g ε hε
  refine ⟨N, hN, fun n hn x ↦ ?_⟩
  have hstep := hbound n hn (x : AddCircle (1 : ℝ))
  have hsum_eq : ∑ k ∈ Finset.range n,
      g ((x : AddCircle (1 : ℝ)) + (k : ℤ) • (α : AddCircle (1 : ℝ))) =
      ((∑ k ∈ Finset.range n, f (x + (k : ℝ) * α) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcoe : (x : AddCircle (1 : ℝ)) + (k : ℤ) • (α : AddCircle (1 : ℝ)) =
        ((x + (k : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) := by
      rw [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_add]
      congr 1; simp [zsmul_eq_mul]
    rw [hcoe, hg_apply]
  rw [hsum_eq, hI_eq, show (n : ℂ)⁻¹ * ((∑ k ∈ Finset.range n, f (x + (k : ℝ) * α) : ℝ) : ℂ) -
      ((∫ t in (0 : ℝ)..1, f t : ℝ) : ℂ) =
      (((∑ k ∈ Finset.range n, f (x + (k : ℝ) * α)) / (n : ℝ) -
        ∫ t in (0 : ℝ)..1, f t : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs] at hstep
  exact hstep

end WeylEquidistribution

/-! ### 2. Real $\mathrm{SL}(2, \mathbb{R})$ Singular Values and Minimal Projections -/

section RealSL2Algebra

/-- Squared Euclidean norm $\|v\|_2^2 = v_0^2 + v_1^2$ in $\mathbb{R}^2$. -/
def vecSq (v : Fin 2 → ℝ) : ℝ := (v 0) ^ 2 + (v 1) ^ 2

/-- Definitional formula for `vecSq`. -/
lemma vecSq_def (v : Fin 2 → ℝ) : vecSq v = (v 0) ^ 2 + (v 1) ^ 2 := by rfl

/-- Nonnegativity of `vecSq`. -/
lemma vecSq_nonneg (v : Fin 2 → ℝ) : 0 ≤ vecSq v := by
  rw [vecSq_def]; positivity

/-- `vecSq` equals the self dot product. -/
lemma vecSq_eq_dot (v : Fin 2 → ℝ) : vecSq v = dotProduct v v := by
  simp [vecSq_def, dotProduct, Fin.sum_univ_two, sq]

/-- Planar $2 \times 2$ determinant $u_0 w_1 - u_1 w_0$. -/
def det2 (u w : Fin 2 → ℝ) : ℝ := u 0 * w 1 - u 1 * w 0

/-- Definitional formula for `det2`. -/
lemma det2_def (u w : Fin 2 → ℝ) : det2 u w = u 0 * w 1 - u 1 * w 0 := by rfl

/-- Squared Frobenius norm $\sum_{i,j} A_{ij}^2$ of a $2 \times 2$ real matrix. -/
def frobSq (A : Mat2ℝ) : ℝ :=
  (A 0 0) ^ 2 + (A 0 1) ^ 2 + (A 1 0) ^ 2 + (A 1 1) ^ 2

/-- Definitional formula for `frobSq`. -/
lemma frobSq_def (A : Mat2ℝ) :
    frobSq A = (A 0 0) ^ 2 + (A 0 1) ^ 2 + (A 1 0) ^ 2 + (A 1 1) ^ 2 := by rfl

/-- Nonnegativity of `frobSq`. -/
lemma frobSq_nonneg (A : Mat2ℝ) : 0 ≤ frobSq A := by
  rw [frobSq_def]; positivity

/-- `frobSq A = tr(Aᵀ A)`. -/
lemma frobSq_eq_trace (A : Mat2ℝ) : frobSq A = (Aᵀ * A).trace := by
  simp [frobSq_def, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- `frobSq A = 0` iff `A = 0`. -/
lemma frobSq_eq_zero_iff (A : Mat2ℝ) : frobSq A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h, frobSq_def]⟩
  have hsum : (A 0 0) ^ 2 + (A 0 1) ^ 2 + (A 1 0) ^ 2 + (A 1 1) ^ 2 = 0 := h
  have hs00 := sq_nonneg (A 0 0)
  have hs01 := sq_nonneg (A 0 1)
  have hs10 := sq_nonneg (A 1 0)
  have hs11 := sq_nonneg (A 1 1)
  have h00 : A 0 0 = 0 := sq_eq_zero_iff.mp (by linarith)
  have h01 : A 0 1 = 0 := sq_eq_zero_iff.mp (by linarith)
  have h10 : A 1 0 = 0 := sq_eq_zero_iff.mp (by linarith)
  have h11 : A 1 1 = 0 := sq_eq_zero_iff.mp (by linarith)
  ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

/-- Each squared entry is bounded by `frobSq A`. -/
lemma entry_sq_le_frobSq (A : Mat2ℝ) (i j : Fin 2) : (A i j) ^ 2 ≤ frobSq A := by
  have hs00 := sq_nonneg (A 0 0)
  have hs01 := sq_nonneg (A 0 1)
  have hs10 := sq_nonneg (A 1 0)
  have hs11 := sq_nonneg (A 1 1)
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, frobSq_def] <;> linarith

/-- Each entry's absolute value is bounded by `√(frobSq A)`. -/
lemma abs_entry_le_sqrt_frobSq (A : Mat2ℝ) (i j : Fin 2) :
    |A i j| ≤ Real.sqrt (frobSq A) := by
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (entry_sq_le_frobSq A i j)

/-- Triangle inequality for the Frobenius norm `√(frobSq ·)`. -/
lemma frobSq_add_le (A B : Mat2ℝ) :
    Real.sqrt (frobSq (A + B)) ≤ Real.sqrt (frobSq A) + Real.sqrt (frobSq B) := by
  have hsq : frobSq (A + B) ≤ (Real.sqrt (frobSq A) + Real.sqrt (frobSq B)) ^ 2 := by
    have hcs : (A 0 0 * B 0 0 + A 0 1 * B 0 1 + A 1 0 * B 1 0 + A 1 1 * B 1 1) ^ 2 ≤
        frobSq A * frobSq B := by
      rw [frobSq_def, frobSq_def]
      nlinarith [sq_nonneg (A 0 0 * B 0 1 - A 0 1 * B 0 0),
        sq_nonneg (A 0 0 * B 1 0 - A 1 0 * B 0 0),
        sq_nonneg (A 0 0 * B 1 1 - A 1 1 * B 0 0),
        sq_nonneg (A 0 1 * B 1 0 - A 1 0 * B 0 1),
        sq_nonneg (A 0 1 * B 1 1 - A 1 1 * B 0 1),
        sq_nonneg (A 1 0 * B 1 1 - A 1 1 * B 1 0)]
    have hinner : A 0 0 * B 0 0 + A 0 1 * B 0 1 + A 1 0 * B 1 0 + A 1 1 * B 1 1 ≤
        Real.sqrt (frobSq A) * Real.sqrt (frobSq B) := by
      rw [← Real.sqrt_mul (frobSq_nonneg A)]
      exact le_trans (le_abs_self _) (Real.sqrt_sq_eq_abs _ ▸ Real.sqrt_le_sqrt hcs)
    rw [add_sq, Real.sq_sqrt (frobSq_nonneg A), Real.sq_sqrt (frobSq_nonneg B)]
    simp only [frobSq_def, Matrix.add_apply] at hinner ⊢
    linarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

/-- Entrywise real-to-complex embedding of $2 \times 2$ matrices. -/
def realToComplexMat (M : Mat2ℝ) : Mat2ℂ := M.map Complex.ofReal

/-- Definitional formula for `realToComplexMat`. -/
lemma realToComplexMat_def (M : Mat2ℝ) : realToComplexMat M = M.map Complex.ofReal := by rfl

/-- Entrywise evaluation of `realToComplexMat`. -/
@[simp] lemma realToComplexMat_apply (M : Mat2ℝ) (i j : Fin 2) :
    realToComplexMat M i j = (M i j : ℂ) := by rfl

/-- Multiplicativity of `realToComplexMat`. -/
lemma realToComplexMat_mul (M N : Mat2ℝ) :
    realToComplexMat (M * N) = realToComplexMat M * realToComplexMat N := by
  ext i j; simp [realToComplexMat_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- `realToComplexMat 1 = 1`. -/
lemma realToComplexMat_one : realToComplexMat (1 : Mat2ℝ) = (1 : Mat2ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Entrywise real part of a $2 \times 2$ complex matrix. -/
def realPartMat (M : Mat2ℂ) : Mat2ℝ := M.map Complex.re

/-- Definitional formula for `realPartMat`. -/
lemma realPartMat_def (M : Mat2ℂ) : realPartMat M = M.map Complex.re := by rfl

/-- Entrywise evaluation of `realPartMat`. -/
@[simp] lemma realPartMat_apply (M : Mat2ℂ) (i j : Fin 2) :
    realPartMat M i j = (M i j).re := by rfl

/-- `realPartMat 1 = 1`. -/
lemma realPartMat_one : realPartMat (1 : Mat2ℂ) = (1 : Mat2ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Round-trip identity for complex matrices with vanishing imaginary parts. -/
lemma realToComplexMat_realPartMat {M : Mat2ℂ}
    (hreal : ∀ i j : Fin 2, (M i j).im = 0) :
    realToComplexMat (realPartMat M) = M := by
  ext i j; exact Complex.ext rfl (hreal i j).symm

/-- Determinant $1$ is preserved by `realPartMat` on real-entry $\mathrm{SL}(2,\mathbb{C})$
matrices. -/
lemma det_realPartMat_of_sl2 {M : SL2ℂ}
    (hreal : ∀ i j : Fin 2, ((M : Mat2ℂ) i j).im = 0) :
    (realPartMat (M : Mat2ℂ)).det = 1 := by
  have hdet : (M : Mat2ℂ).det = 1 := M.2
  rw [Matrix.det_fin_two] at hdet ⊢
  have hre := congrArg Complex.re hdet
  simpa [Complex.sub_re, Complex.mul_re, hreal] using hre

/-- Multiplicativity of `realPartMat` on real-entry complex matrices. -/
lemma realPartMat_mul {M₁ M₂ : Mat2ℂ}
    (h₁ : ∀ i j : Fin 2, (M₁ i j).im = 0) (h₂ : ∀ i j : Fin 2, (M₂ i j).im = 0) :
    realPartMat (M₁ * M₂) = realPartMat M₁ * realPartMat M₂ := by
  ext i j
  simp only [realPartMat_apply, Matrix.mul_apply, Fin.sum_univ_two, Complex.add_re,
    Complex.mul_re, h₁, h₂, mul_zero, sub_zero]

/-- Product of real-entry complex matrices has real entries. -/
lemma isReal_mul {M₁ M₂ : Mat2ℂ}
    (h₁ : ∀ i j : Fin 2, (M₁ i j).im = 0) (h₂ : ∀ i j : Fin 2, (M₂ i j).im = 0) :
    ∀ i j : Fin 2, ((M₁ * M₂) i j).im = 0 := fun i j ↦ by
  simp [Matrix.mul_apply, Fin.sum_univ_two, h₁, h₂]

/-- Inverse of a real-entry $\mathrm{SL}(2, \mathbb{C})$ matrix has real entries. -/
lemma isReal_inv_sl2 {M : SL2ℂ} (h : ∀ i j : Fin 2, ((M : Mat2ℂ) i j).im = 0) :
    ∀ i j : Fin 2, (((M⁻¹ : SL2ℂ) : Mat2ℂ) i j).im = 0 := fun i j ↦ by
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, h]

/-- All two-sided cocycle iterates of a real-slice cocycle have real entries. -/
lemma isReal_qpIterate {α : ℝ} {A : ℝ → SL2ℂ}
    (hreal : ∀ x : ℝ, ∀ i j : Fin 2, ((A x : Mat2ℂ) i j).im = 0) :
    ∀ (m : ℤ) (x : ℝ) (i j : Fin 2), ((TransferCocycle.qpIterate α A m x : Mat2ℂ) i j).im = 0 := by
  have hnat : ∀ (n : ℕ) (x : ℝ) (i j : Fin 2),
      ((TransferCocycle.qpIterate α A (n : ℤ) x : Mat2ℂ) i j).im = 0 := by
    intro n
    induction n with
    | zero => intro x i j; fin_cases i <;> fin_cases j <;> simp
    | succ n ih =>
      intro x i j
      rw [TransferCocycle.qpIterate_succ_natCast, Matrix.SpecialLinearGroup.coe_mul]
      exact isReal_mul (hreal _) (ih x) i j
  intro m x i j
  cases m with
  | ofNat n => exact hnat n x i j
  | negSucc n =>
    have heq : TransferCocycle.qpIterate α A (Int.negSucc n) x =
        (TransferCocycle.qpIterate α A ((n + 1 : ℕ) : ℤ) (x - ((n + 1 : ℕ) : ℝ) * α))⁻¹ :=
      TransferCocycle.qpIterate_neg_natCast α A (n + 1) x
    rw [heq]
    exact isReal_inv_sl2 (hnat (n + 1) _) i j

/-- Continuity of positive cocycle iterates into `Mat2ℂ`. -/
lemma continuous_qpIterate_nat {α : ℝ} {A : ℝ → SL2ℂ} (hA : Continuous A) :
    ∀ n : ℕ, Continuous fun x : ℝ ↦ (TransferCocycle.qpIterate α A (n : ℤ) x : Mat2ℂ)
  | 0 => continuous_const
  | n + 1 => by
    simp only [TransferCocycle.qpIterate_succ_natCast, Matrix.SpecialLinearGroup.coe_mul]
    exact ((continuous_subtype_val.comp hA).comp (continuous_id.add continuous_const)).mul
      (continuous_qpIterate_nat hA n)

/-- Periodicity of positive cocycle iterates. -/
lemma periodic_qpIterate_nat {α : ℝ} {A : ℝ → SL2ℂ} (hper : Function.Periodic A 1) :
    ∀ n : ℕ, Function.Periodic (TransferCocycle.qpIterate α A (n : ℤ)) 1
  | 0 => fun _ ↦ rfl
  | n + 1 => fun x ↦ by
    rw [TransferCocycle.qpIterate_succ_natCast, TransferCocycle.qpIterate_succ_natCast,
      periodic_qpIterate_nat hper n x,
      show x + 1 + (n : ℝ) * α = (x + (n : ℝ) * α) + 1 by ring, hper]

/-- Any real $2 \times 2$ matrix with determinant $1$ satisfies `2 ≤ frobSq M`. -/
lemma frobSq_ge_two_of_det_one {M : Mat2ℝ} (hdet : M.det = 1) : 2 ≤ frobSq M := by
  have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdet
  rw [frobSq_def]
  nlinarith [sq_nonneg (M 0 0 - M 1 1), sq_nonneg (M 0 1 + M 1 0)]

/-- Discriminant nonnegativity `(frobSq M) ^ 2 - 4 ≥ 0` when `M.det = 1`. -/
lemma frobSq_sq_sub_four_nonneg {M : Mat2ℝ} (hdet : M.det = 1) :
    0 ≤ (frobSq M) ^ 2 - 4 := by
  have h2 := frobSq_ge_two_of_det_one hdet; nlinarith

/-- Larger eigenvalue $\lambda_+(M)$ of $M^\top M$. -/
noncomputable def lamPlus (M : Mat2ℝ) : ℝ :=
  (frobSq M + Real.sqrt ((frobSq M) ^ 2 - 4)) / 2

/-- Definitional formula for `lamPlus`. -/
lemma lamPlus_def (M : Mat2ℝ) :
    lamPlus M = (frobSq M + Real.sqrt ((frobSq M) ^ 2 - 4)) / 2 := by rfl

/-- Smaller eigenvalue $\lambda_-(M)$ of $M^\top M$. -/
noncomputable def lamMinus (M : Mat2ℝ) : ℝ :=
  (frobSq M - Real.sqrt ((frobSq M) ^ 2 - 4)) / 2

/-- Definitional formula for `lamMinus`. -/
lemma lamMinus_def (M : Mat2ℝ) :
    lamMinus M = (frobSq M - Real.sqrt ((frobSq M) ^ 2 - 4)) / 2 := by rfl

/-- Sum of eigenvalues of $M^\top M$ equals `frobSq M`. -/
lemma lamPlus_add_lamMinus (M : Mat2ℝ) : lamPlus M + lamMinus M = frobSq M := by
  rw [lamPlus_def, lamMinus_def]; ring

/-- Gap between eigenvalues of $M^\top M$. -/
lemma lamPlus_sub_lamMinus (M : Mat2ℝ) :
    lamPlus M - lamMinus M = Real.sqrt ((frobSq M) ^ 2 - 4) := by
  rw [lamPlus_def, lamMinus_def]; ring

/-- Product of eigenvalues of $M^\top M$ equals $1$ when `M.det = 1`. -/
lemma lamPlus_mul_lamMinus {M : Mat2ℝ} (hdet : M.det = 1) :
    lamPlus M * lamMinus M = 1 := by
  rw [lamPlus_def, lamMinus_def]
  have hsq : Real.sqrt ((frobSq M) ^ 2 - 4) ^ 2 = (frobSq M) ^ 2 - 4 :=
    Real.sq_sqrt (frobSq_sq_sub_four_nonneg hdet)
  linear_combination -(1 / 4 : ℝ) * hsq

/-- `1 ≤ lamPlus M` when `M.det = 1`. -/
lemma one_le_lamPlus {M : Mat2ℝ} (hdet : M.det = 1) : 1 ≤ lamPlus M := by
  have h2 := frobSq_ge_two_of_det_one hdet
  have hs := Real.sqrt_nonneg ((frobSq M) ^ 2 - 4)
  rw [lamPlus_def]; linarith

/-- Positivity of `lamMinus M` when `M.det = 1`. -/
lemma lamMinus_pos {M : Mat2ℝ} (hdet : M.det = 1) : 0 < lamMinus M := by
  have hm := lamPlus_mul_lamMinus hdet
  have hp : 0 < lamPlus M := lt_of_lt_of_le zero_lt_one (one_le_lamPlus hdet)
  nlinarith

/-- `lamMinus M = (lamPlus M)⁻¹` when `M.det = 1`. -/
lemma lamMinus_eq_inv_lamPlus {M : Mat2ℝ} (hdet : M.det = 1) :
    lamMinus M = (lamPlus M)⁻¹ :=
  eq_inv_of_mul_eq_one_right (lamPlus_mul_lamMinus hdet)

/-- Cayley–Hamilton identity $(M^\top M)^2 = \|M\|_F^2 (M^\top M) - I$ for `M.det = 1`. -/
lemma cayley_hamilton_gram {M : Mat2ℝ} (hdet : M.det = 1) :
    (Mᵀ * M) * (Mᵀ * M) = frobSq M • (Mᵀ * M) - (1 : Mat2ℝ) := by
  have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdet
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Fin.sum_univ_two, frobSq_def, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte] <;>
    first | (ring; done) | linear_combination -(M 0 0 * M 1 1 - M 0 1 * M 1 0 + 1) * hd

/-- Spectral projection onto the minimal singular direction of $M \in \mathrm{SL}(2,\mathbb{R})$. -/
noncomputable def minProj (M : Mat2ℝ) : Mat2ℝ :=
  (lamPlus M - lamMinus M)⁻¹ • (lamPlus M • (1 : Mat2ℝ) - Mᵀ * M)

/-- Definitional formula for `minProj`. -/
lemma minProj_def (M : Mat2ℝ) :
    minProj M = (lamPlus M - lamMinus M)⁻¹ • (lamPlus M • (1 : Mat2ℝ) - Mᵀ * M) := by rfl

/-- Predicate that a real $2 \times 2$ matrix is a rank-one orthogonal projection. -/
def IsRankOneProj (P : Mat2ℝ) : Prop := Pᵀ = P ∧ P * P = P ∧ P.trace = 1

/-- Definitional characterization of `IsRankOneProj`. -/
lemma isRankOneProj_iff {P : Mat2ℝ} : IsRankOneProj P ↔ Pᵀ = P ∧ P * P = P ∧ P.trace = 1 := by
  rfl

/-- `minProj M` is a rank-one orthogonal projection whenever `M.det = 1` and `2 < frobSq M`. -/
lemma isRankOneProj_minProj {M : Mat2ℝ} (hdet : M.det = 1) (ht : 2 < frobSq M) :
    IsRankOneProj (minProj M) := by
  have hdiff_pos : 0 < lamPlus M - lamMinus M := by
    rw [lamPlus_sub_lamMinus]; exact Real.sqrt_pos.mpr (by nlinarith)
  have hdiff_ne : lamPlus M - lamMinus M ≠ 0 := hdiff_pos.ne'
  have hsum := lamPlus_add_lamMinus M
  have hprod := lamPlus_mul_lamMinus hdet
  have hch := cayley_hamilton_gram hdet
  refine ⟨?_, ?_, ?_⟩
  · rw [minProj_def, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose]
  · rw [minProj_def, smul_mul_smul_comm]
    have hsq : (lamPlus M • (1 : Mat2ℝ) - Mᵀ * M) * (lamPlus M • (1 : Mat2ℝ) - Mᵀ * M) =
        (lamPlus M - lamMinus M) • (lamPlus M • (1 : Mat2ℝ) - Mᵀ * M) := by
      calc (lamPlus M • (1 : Mat2ℝ) - Mᵀ * M) * (lamPlus M • (1 : Mat2ℝ) - Mᵀ * M)
          = (lamPlus M * lamPlus M) • (1 : Mat2ℝ) - (2 * lamPlus M) • (Mᵀ * M) +
              (Mᵀ * M) * (Mᵀ * M) := by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
        _ = (lamPlus M * lamPlus M - 1) • (1 : Mat2ℝ) +
              (frobSq M - 2 * lamPlus M) • (Mᵀ * M) := by
            rw [hch]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
        _ = (lamPlus M - lamMinus M) • (lamPlus M • (1 : Mat2ℝ) - Mᵀ * M) := by
            have h1 : lamPlus M * lamPlus M - 1 = (lamPlus M - lamMinus M) * lamPlus M := by
              linear_combination hprod
            have h2 : frobSq M - 2 * lamPlus M = -(lamPlus M - lamMinus M) := by linarith
            ext i j; fin_cases i <;> fin_cases j <;> simp [h1, h2] <;> ring
    rw [hsq, smul_smul, show (lamPlus M - lamMinus M)⁻¹ * (lamPlus M - lamMinus M)⁻¹ *
        (lamPlus M - lamMinus M) = (lamPlus M - lamMinus M)⁻¹ by field_simp [hdiff_ne]]
  · rw [minProj_def, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
      ← frobSq_eq_trace M]
    simp only [Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
    have h1 : lamPlus M * 2 - frobSq M = lamPlus M - lamMinus M := by linarith
    rw [h1, inv_mul_cancel₀ hdiff_ne]

/-- Complementary projection `1 - P` of a rank-one orthogonal projection is also rank-one. -/
lemma isRankOneProj_one_sub {P : Mat2ℝ} (hP : IsRankOneProj P) :
    IsRankOneProj (1 - P) := by
  obtain ⟨hT, hsq, htr⟩ := hP
  refine ⟨by rw [Matrix.transpose_sub, Matrix.transpose_one, hT], ?_, ?_⟩
  · calc (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hsq]; abel
  · rw [Matrix.trace_sub, Matrix.trace_one, htr]; norm_num

/-- Spectral decomposition of $M^\top M$ in terms of `minProj M`. -/
lemma gram_eq_spectral {M : Mat2ℝ} (ht : 2 < frobSq M) :
    Mᵀ * M = lamMinus M • minProj M + lamPlus M • ((1 : Mat2ℝ) - minProj M) := by
  have hdiff_pos : 0 < lamPlus M - lamMinus M := by
    rw [lamPlus_sub_lamMinus]; exact Real.sqrt_pos.mpr (by nlinarith)
  have hdiff_ne : lamPlus M - lamMinus M ≠ 0 := hdiff_pos.ne'
  ext i j
  simp only [minProj_def, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [hdiff_ne]; ring

/-- Quadratic-form spectral decomposition for `M *ᵥ v` in terms of `minProj M`. -/
lemma vecSq_mulVec_decomp {M : Mat2ℝ} (hdet : M.det = 1) (ht : 2 < frobSq M)
    (v : Fin 2 → ℝ) :
    vecSq (M *ᵥ v) =
      lamMinus M * vecSq (minProj M *ᵥ v) + lamPlus M * vecSq (((1 : Mat2ℝ) - minProj M) *ᵥ v) := by
  have hP := isRankOneProj_minProj hdet ht
  have hQ := isRankOneProj_one_sub hP
  have hproj_dot : ∀ {P : Mat2ℝ}, IsRankOneProj P →
      dotProduct v (P *ᵥ v) = vecSq (P *ᵥ v) := fun {P} ⟨hT, hsq, _⟩ ↦ by
    have h10 : P 1 0 = P 0 1 := by simpa using congrFun (congrFun hT 0) 1
    have h00 : P 0 0 * P 0 0 + P 0 1 * P 0 1 = P 0 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, h10] using congrFun (congrFun hsq 0) 0
    have h01 : P 0 0 * P 0 1 + P 0 1 * P 1 1 = P 0 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, h10] using congrFun (congrFun hsq 0) 1
    have h11 : P 0 1 * P 0 1 + P 1 1 * P 1 1 = P 1 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, h10] using congrFun (congrFun hsq 1) 1
    simp only [vecSq_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two, h10]
    linear_combination -(v 0) ^ 2 * h00 - 2 * v 0 * v 1 * h01 - (v 1) ^ 2 * h11
  have hgram : vecSq (M *ᵥ v) = dotProduct v ((Mᵀ * M) *ᵥ v) := by
    simp only [vecSq_def, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two]
    ring
  rw [hgram, gram_eq_spectral ht, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    hproj_dot hP, hproj_dot hQ]

/-- Canonical unit spanning vector of a rank-one orthogonal projection in $\mathbb{R}^2$. -/
noncomputable def projUnitVec (P : Mat2ℝ) : Fin 2 → ℝ :=
  if 0 < P 0 0 then
    ![Real.sqrt (P 0 0), P 0 1 / Real.sqrt (P 0 0)]
  else
    ![0, 1]

/-- Definitional formula for `projUnitVec`. -/
lemma projUnitVec_def (P : Mat2ℝ) :
    projUnitVec P =
      if 0 < P 0 0 then ![Real.sqrt (P 0 0), P 0 1 / Real.sqrt (P 0 0)] else ![0, 1] := by rfl

/-- Specification of `projUnitVec P`: unit norm, outer-product formula `P = v vᵀ`, and `P v = v`. -/
lemma projUnitVec_spec {P : Mat2ℝ} (hP : IsRankOneProj P) :
    vecSq (projUnitVec P) = 1 ∧
      (∀ i j : Fin 2, P i j = projUnitVec P i * projUnitVec P j) ∧
      P *ᵥ projUnitVec P = projUnitVec P := by
  obtain ⟨hT, hsq, htr⟩ := hP
  have h10 : P 1 0 = P 0 1 := by simpa using congrFun (congrFun hT 0) 1
  have htr' : P 0 0 + P 1 1 = 1 := by simpa [Matrix.trace, Fin.sum_univ_two] using htr
  have h00 : (P 0 0) ^ 2 + (P 0 1) ^ 2 = P 0 0 := by
    have := congrFun (congrFun hsq 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h10] at this; linarith
  have h11 : (P 0 1) ^ 2 + (P 1 1) ^ 2 = P 1 1 := by
    have := congrFun (congrFun hsq 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h10] at this; linarith
  have h00_nn : 0 ≤ P 0 0 := by nlinarith [sq_nonneg (P 0 0), sq_nonneg (P 0 1)]
  have hprod : (P 0 1) ^ 2 = P 0 0 * P 1 1 := by linear_combination h00 - P 0 0 * htr'
  have hunit : vecSq (projUnitVec P) = 1 ∧
      ∀ i j : Fin 2, P i j = projUnitVec P i * projUnitVec P j := by
    by_cases hpos : 0 < P 0 0
    · have hs_pos : 0 < Real.sqrt (P 0 0) := Real.sqrt_pos.mpr hpos
      have hs_sq : Real.sqrt (P 0 0) ^ 2 = P 0 0 := Real.sq_sqrt hpos.le
      refine ⟨?_, fun i j ↦ ?_⟩
      · simp only [vecSq_def, projUnitVec_def, hpos, ↓reduceIte, Matrix.cons_val_zero,
          Matrix.cons_val_one, div_pow, hs_sq]
        field_simp [hpos.ne']
        linarith
      · fin_cases i <;> fin_cases j <;>
          simp only [projUnitVec_def, hpos, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
            Matrix.cons_val_zero, Matrix.cons_val_one, h10]
        · exact (Real.mul_self_sqrt hpos.le).symm
        · exact (mul_div_cancel₀ (P 0 1) hs_pos.ne').symm
        · exact (div_mul_cancel₀ (P 0 1) hs_pos.ne').symm
        · rw [div_mul_div_comm, Real.mul_self_sqrt hpos.le]
          exact (eq_div_iff hpos.ne').mpr (by linarith)
    · have h00_eq : P 0 0 = 0 := le_antisymm (not_lt.mp hpos) h00_nn
      have h01_eq : P 0 1 = 0 := by nlinarith [sq_nonneg (P 0 1)]
      have h11_eq : P 1 1 = 1 := by linarith
      refine ⟨by simp [vecSq_def, projUnitVec_def, hpos], fun i j ↦ ?_⟩
      fin_cases i <;> fin_cases j <;>
        simp [projUnitVec_def, h10, h00_eq, h01_eq, h11_eq]
  refine ⟨hunit.1, hunit.2, ?_⟩
  ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hunit.2 i 0, hunit.2 i 1]
  have h1 : (projUnitVec P 0) ^ 2 + (projUnitVec P 1) ^ 2 = 1 := hunit.1
  linear_combination projUnitVec P i * h1

/-- Distance formulas between two rank-one orthogonal projections. -/
lemma frobSq_sub_rankOneProj {P Q : Mat2ℝ} (hP : IsRankOneProj P) (hQ : IsRankOneProj Q) :
    frobSq (P - Q) = 2 * vecSq (((1 : Mat2ℝ) - Q) *ᵥ projUnitVec P) ∧
      frobSq (P - Q) = 2 * (det2 (projUnitVec P) (projUnitVec Q)) ^ 2 := by
  obtain ⟨hv_sq, hv_eq, _⟩ := projUnitVec_spec hP
  obtain ⟨hw_sq, hw_eq, _⟩ := projUnitVec_spec hQ
  set v := projUnitVec P
  set w := projUnitVec Q
  have hv1 : (v 0) ^ 2 + (v 1) ^ 2 = 1 := hv_sq
  have hw1 : (w 0) ^ 2 + (w 1) ^ 2 = 1 := hw_sq
  have hfrob : frobSq (P - Q) = 2 * (1 - (v 0 * w 0 + v 1 * w 1) ^ 2) := by
    simp only [frobSq_def, Matrix.sub_apply, hv_eq, hw_eq]
    linear_combination ((v 0) ^ 2 + (v 1) ^ 2 + 1) * hv1 + ((w 0) ^ 2 + (w 1) ^ 2 + 1) * hw1
  have hlagr : (v 0 * w 0 + v 1 * w 1) ^ 2 + (det2 v w) ^ 2 = 1 := by
    rw [det2_def]; linear_combination ((w 0) ^ 2 + (w 1) ^ 2) * hv1 + hw1
  have hvec : vecSq (((1 : Mat2ℝ) - Q) *ᵥ v) = 1 - (v 0 * w 0 + v 1 * w 1) ^ 2 := by
    simp only [vecSq_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply,
      Matrix.one_apply, ↓reduceIte, zero_ne_one, one_ne_zero, hw_eq]
    linear_combination hv1 + (v 0 * w 0 + v 1 * w 1) ^ 2 * hw1
  exact ⟨by linarith, by linarith⟩

/-- Frobenius norm of `X * P` for a rank-one projection `P`. -/
lemma frobSq_mul_rankOneProj (X : Mat2ℝ) {P : Mat2ℝ} (hP : IsRankOneProj P) :
    frobSq (X * P) = vecSq (X *ᵥ projUnitVec P) := by
  obtain ⟨hv_sq, hv_eq, _⟩ := projUnitVec_spec hP
  set v := projUnitVec P
  have hv1 : (v 0) ^ 2 + (v 1) ^ 2 = 1 := hv_sq
  simp only [frobSq_def, vecSq_def, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    hv_eq]
  linear_combination ((X 0 0 * v 0 + X 0 1 * v 1) ^ 2 + (X 1 0 * v 0 + X 1 1 * v 1) ^ 2) * hv1

/-- Trace identity `tr(Xᵀ X P) = ‖X v‖²` for a rank-one projection `P = v vᵀ`. -/
lemma trace_gram_mul_rankOneProj (X : Mat2ℝ) {P : Mat2ℝ} (hP : IsRankOneProj P) :
    (Xᵀ * X * P).trace = vecSq (X *ᵥ projUnitVec P) := by
  obtain ⟨_, hv_eq, _⟩ := projUnitVec_spec hP
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    vecSq_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv_eq]
  ring

/-- Exact complex $L^2$ operator norm formula `‖realToComplexMat M‖ ^ 2 = lamPlus M`. -/
theorem opNorm_realToComplexMat_sq {M : Mat2ℝ} (hdet : M.det = 1) :
    ‖realToComplexMat M‖ ^ 2 = lamPlus M := by
  have hlp_ge1 := one_le_lamPlus hdet
  have hlp_pos : 0 < lamPlus M := lt_of_lt_of_le zero_lt_one hlp_ge1
  have hle : ‖realToComplexMat M‖ ≤ Real.sqrt (lamPlus M) := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    have hsq : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (realToComplexMat M) x‖ ^ 2 ≤
        lamPlus M * ‖x‖ ^ 2 := by
      have hL : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (realToComplexMat M) x‖ ^ 2 =
          ((M 0 0) ^ 2 + (M 1 0) ^ 2) * ‖x 0‖ ^ 2 +
            2 * (M 0 0 * M 0 1 + M 1 0 * M 1 1) * (starRingEnd ℂ (x 0) * x 1).re +
            ((M 0 1) ^ 2 + (M 1 1) ^ 2) * ‖x 1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Matrix.toEuclideanCLM_apply_apply, realToComplexMat_apply, Fin.sum_univ_two,
          Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
          Complex.conj_im]
        ring
      have hR : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      rw [hL, hR]
      set a := (M 0 0) ^ 2 + (M 1 0) ^ 2
      set b := M 0 0 * M 0 1 + M 1 0 * M 1 1
      set c := (M 0 1) ^ 2 + (M 1 1) ^ 2
      have hac : a + c = frobSq M := by dsimp [a, c]; rw [frobSq_def]; ring
      have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdet
      have hdetB : a * c - b ^ 2 = 1 := by
        dsimp [a, b, c]; linear_combination (M 0 0 * M 1 1 - M 0 1 * M 1 0 + 1) * hd
      have hdisc : (frobSq M) ^ 2 - 4 = (a - c) ^ 2 + 4 * b ^ 2 := by
        rw [← hac]; linear_combination 4 * hdetB
      have hsq_disc : Real.sqrt ((frobSq M) ^ 2 - 4) ^ 2 = (a - c) ^ 2 + 4 * b ^ 2 := by
        rw [Real.sq_sqrt (frobSq_sq_sub_four_nonneg hdet), hdisc]
      have hsr_nn : 0 ≤ Real.sqrt ((frobSq M) ^ 2 - 4) := Real.sqrt_nonneg _
      have hlp_a : 0 ≤ lamPlus M - a := by
        have h2 : lamPlus M - a = (c - a + Real.sqrt ((frobSq M) ^ 2 - 4)) / 2 := by
          rw [lamPlus_def]; linarith
        rw [h2]
        have hca : (c - a) ^ 2 ≤ Real.sqrt ((frobSq M) ^ 2 - 4) ^ 2 := by
          rw [hsq_disc]; linarith [sq_nonneg b]
        have habs : |c - a| ≤ Real.sqrt ((frobSq M) ^ 2 - 4) := by
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hsr_nn]; exact Real.sqrt_le_sqrt hca
        linarith [neg_abs_le (c - a)]
      have hlp_c : 0 ≤ lamPlus M - c := by
        have h2 : lamPlus M - c = (a - c + Real.sqrt ((frobSq M) ^ 2 - 4)) / 2 := by
          rw [lamPlus_def]; linarith
        rw [h2]
        have hac' : (a - c) ^ 2 ≤ Real.sqrt ((frobSq M) ^ 2 - 4) ^ 2 := by
          rw [hsq_disc]; linarith [sq_nonneg b]
        have habs : |a - c| ≤ Real.sqrt ((frobSq M) ^ 2 - 4) := by
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hsr_nn]; exact Real.sqrt_le_sqrt hac'
        linarith [neg_abs_le (a - c)]
      have hprod_ac : (lamPlus M - a) * (lamPlus M - c) = b ^ 2 := by
        have h1 := lamPlus_add_lamMinus M
        have h2 := lamPlus_mul_lamMinus hdet
        have hq : (lamPlus M) ^ 2 - (a + c) * lamPlus M + 1 = 0 := by
          rw [hac]; linear_combination lamPlus M * h1 - h2
        linear_combination hq + hdetB
      have hre : |(starRingEnd ℂ (x 0) * x 1).re| ≤ ‖x 0‖ * ‖x 1‖ := by
        calc |(starRingEnd ℂ (x 0) * x 1).re| ≤ ‖starRingEnd ℂ (x 0) * x 1‖ :=
              Complex.abs_re_le_norm _
          _ = ‖x 0‖ * ‖x 1‖ := by rw [norm_mul, RingHomIsometric.norm_map]
      have hcross : |b * (starRingEnd ℂ (x 0) * x 1).re| ≤
          Real.sqrt (lamPlus M - a) * ‖x 0‖ * (Real.sqrt (lamPlus M - c) * ‖x 1‖) := by
        rw [abs_mul]
        calc |b| * |(starRingEnd ℂ (x 0) * x 1).re|
            ≤ |b| * (‖x 0‖ * ‖x 1‖) := by gcongr
          _ = Real.sqrt (b ^ 2) * (‖x 0‖ * ‖x 1‖) := by rw [Real.sqrt_sq_eq_abs]
          _ = Real.sqrt (lamPlus M - a) * ‖x 0‖ * (Real.sqrt (lamPlus M - c) * ‖x 1‖) := by
              rw [← hprod_ac, Real.sqrt_mul hlp_a]; ring
      have hcs : 2 * b * (starRingEnd ℂ (x 0) * x 1).re ≤
          2 * (Real.sqrt (lamPlus M - a) * ‖x 0‖ * (Real.sqrt (lamPlus M - c) * ‖x 1‖)) := by
        have := le_abs_self (b * (starRingEnd ℂ (x 0) * x 1).re); linarith
      have hdiff_nn : 0 ≤ (Real.sqrt (lamPlus M - a) * ‖x 0‖ -
          Real.sqrt (lamPlus M - c) * ‖x 1‖) ^ 2 := sq_nonneg _
      have hsq_a : Real.sqrt (lamPlus M - a) ^ 2 = lamPlus M - a := Real.sq_sqrt hlp_a
      have hsq_c : Real.sqrt (lamPlus M - c) ^ 2 = lamPlus M - c := Real.sq_sqrt hlp_c
      have hid : lamPlus M * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) -
          (a * ‖x 0‖ ^ 2 + 2 * b * (starRingEnd ℂ (x 0) * x 1).re + c * ‖x 1‖ ^ 2) =
          (Real.sqrt (lamPlus M - a) * ‖x 0‖ - Real.sqrt (lamPlus M - c) * ‖x 1‖) ^ 2 +
          (2 * (Real.sqrt (lamPlus M - a) * ‖x 0‖ * (Real.sqrt (lamPlus M - c) * ‖x 1‖)) -
            2 * b * (starRingEnd ℂ (x 0) * x 1).re) := by
        linear_combination -(‖x 0‖ ^ 2) * hsq_a - (‖x 1‖ ^ 2) * hsq_c
      linarith
    have hnorm_sq : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (realToComplexMat M) x‖ ^ 2 ≤
        (Real.sqrt (lamPlus M) * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hlp_pos.le]; exact hsq
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hnorm_sq
  have hge : Real.sqrt (lamPlus M) ≤ ‖realToComplexMat M‖ := by
    by_cases ht : 2 < frobSq M
    · have hQ := isRankOneProj_one_sub (isRankOneProj_minProj hdet ht)
      set v := projUnitVec ((1 : Mat2ℝ) - minProj M)
      obtain ⟨hv_sq, _, hv_fix⟩ := projUnitVec_spec hQ
      have hP0 : minProj M *ᵥ v = 0 := by
        have h := congrArg (fun u ↦ v - u) hv_fix
        simpa [Matrix.sub_mulVec, Matrix.one_mulVec] using h
      have hMv_sq : vecSq (M *ᵥ v) = lamPlus M := by
        rw [vecSq_mulVec_decomp hdet ht v, hP0, hv_fix, hv_sq]
        simp [vecSq_def]
      let vc : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 fun i ↦ (v i : ℂ)
      have hvc_norm : ‖vc‖ = 1 := by
        have h1 : ‖vc‖ ^ 2 = 1 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, one_pow]
          simpa [vc, vecSq_def] using hv_sq
        exact (sq_eq_sq₀ (norm_nonneg vc) zero_le_one).mp h1
      have hMvc_sq : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (realToComplexMat M) vc‖ ^ 2 =
          lamPlus M := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, ← hMv_sq]
        simp only [vecSq_def, Matrix.toEuclideanCLM_apply_apply, realToComplexMat_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, vc]
        norm_cast
        simp only [Real.norm_eq_abs, sq_abs]
      have hbound := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (realToComplexMat M)).le_opNorm vc
      rw [hvc_norm, mul_one, Matrix.l2_opNorm_toEuclideanCLM] at hbound
      have : Real.sqrt (lamPlus M) =
          ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (realToComplexMat M) vc‖ := by
        rw [← hMvc_sq, Real.sqrt_sq (norm_nonneg _)]
      linarith
    · have h2 : frobSq M = 2 := le_antisymm (not_lt.mp ht) (frobSq_ge_two_of_det_one hdet)
      have hlp1 : lamPlus M = 1 := by rw [lamPlus_def, h2]; norm_num
      rw [hlp1, Real.sqrt_one]
      let Msl : SL2ℂ := ⟨realToComplexMat M, by
        rw [Matrix.det_fin_two]
        simp only [realToComplexMat_apply]
        rw [Matrix.det_fin_two] at hdet
        exact_mod_cast hdet⟩
      exact Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe Msl
  have heq : ‖realToComplexMat M‖ = Real.sqrt (lamPlus M) := le_antisymm hle hge
  rw [heq, Real.sq_sqrt hlp_pos.le]

/-- Vector norm bound `vecSq (M *ᵥ v) ≤ lamPlus M * vecSq v` for `M.det = 1`. -/
lemma vecSq_mulVec_le {M : Mat2ℝ} (hdet : M.det = 1) (v : Fin 2 → ℝ) :
    vecSq (M *ᵥ v) ≤ lamPlus M * vecSq v := by
  let vc : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 fun i ↦ (v i : ℂ)
  have hvc : ‖vc‖ ^ 2 = vecSq v := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [vc, vecSq_def]
  have hMvc : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (realToComplexMat M) vc‖ ^ 2 =
      vecSq (M *ᵥ v) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [vecSq_def, Matrix.toEuclideanCLM_apply_apply, realToComplexMat_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, vc]
    norm_cast
    simp only [Real.norm_eq_abs, sq_abs]
  have hle := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (realToComplexMat M)).le_opNorm vc
  rw [Matrix.l2_opNorm_toEuclideanCLM] at hle
  have hsq : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (realToComplexMat M) vc‖ ^ 2 ≤
      (‖realToComplexMat M‖ * ‖vc‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hle
  rw [hMvc, mul_pow, opNorm_realToComplexMat_sq hdet, hvc] at hsq
  exact hsq

/-- Strict inequality `1 < ‖realToComplexMat M‖` implies `2 < frobSq M` when `M.det = 1`. -/
lemma two_lt_frobSq_of_one_lt_norm {M : Mat2ℝ} (hdet : M.det = 1)
    (hgt : 1 < ‖realToComplexMat M‖) : 2 < frobSq M := by
  by_contra hle
  have h2 : frobSq M = 2 := le_antisymm (not_lt.mp hle) (frobSq_ge_two_of_det_one hdet)
  have hsq := opNorm_realToComplexMat_sq hdet
  have hlp1 : lamPlus M = 1 := by rw [lamPlus_def, h2]; norm_num
  rw [hlp1] at hsq
  nlinarith

/-- One-step perturbation bound for minimal singular-value projections under left multiplication. -/
theorem frobSq_minProj_step_le {M₁ M₂ C : Mat2ℝ} (hd₁ : M₁.det = 1) (hd₂ : M₂.det = 1)
    (hdC : C.det = 1) (hgt₁ : 1 < ‖realToComplexMat M₁‖) (hgt₂ : 1 < ‖realToComplexMat M₂‖)
    (hprod : M₂ = C * M₁) :
    frobSq (minProj M₂ - minProj M₁) ≤
      2 * lamPlus C / (lamPlus M₁ * lamPlus M₂) := by
  have ht₁ := two_lt_frobSq_of_one_lt_norm hd₁ hgt₁
  have ht₂ := two_lt_frobSq_of_one_lt_norm hd₂ hgt₂
  have hP₁ := isRankOneProj_minProj hd₁ ht₁
  have hP₂ := isRankOneProj_minProj hd₂ ht₂
  set v := projUnitVec (minProj M₁)
  obtain ⟨hv_sq, _, hv_fix⟩ := projUnitVec_spec hP₁
  have hQ0 : ((1 : Mat2ℝ) - minProj M₁) *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hv_fix, sub_self]
  have hM₁v : vecSq (M₁ *ᵥ v) = lamMinus M₁ := by
    rw [vecSq_mulVec_decomp hd₁ ht₁ v, hv_fix, hQ0, hv_sq]; simp [vecSq_def]
  have hM₂v_hi : vecSq (M₂ *ᵥ v) ≤ lamPlus C * lamMinus M₁ := by
    rw [hprod, ← Matrix.mulVec_mulVec]
    exact (vecSq_mulVec_le hdC (M₁ *ᵥ v)).trans_eq (by rw [hM₁v])
  have hM₂v_lo : lamPlus M₂ * vecSq (((1 : Mat2ℝ) - minProj M₂) *ᵥ v) ≤ vecSq (M₂ *ᵥ v) := by
    rw [vecSq_mulVec_decomp hd₂ ht₂ v]
    have := mul_nonneg (lamMinus_pos hd₂).le (vecSq_nonneg (minProj M₂ *ᵥ v))
    linarith
  have hdiff : frobSq (minProj M₁ - minProj M₂) =
      2 * vecSq (((1 : Mat2ℝ) - minProj M₂) *ᵥ v) := (frobSq_sub_rankOneProj hP₁ hP₂).1
  have hsymm : frobSq (minProj M₂ - minProj M₁) = frobSq (minProj M₁ - minProj M₂) := by
    simp only [frobSq_def, Matrix.sub_apply]; ring
  have hlp₁ : 0 < lamPlus M₁ := lt_of_lt_of_le zero_lt_one (one_le_lamPlus hd₁)
  have hlp₂ : 0 < lamPlus M₂ := lt_of_lt_of_le zero_lt_one (one_le_lamPlus hd₂)
  rw [hsymm, hdiff]
  rw [lamMinus_eq_inv_lamPlus hd₁] at hM₂v_hi
  rw [le_div_iff₀ (mul_pos hlp₁ hlp₂)]
  have hcomb : lamPlus M₂ * vecSq (((1 : Mat2ℝ) - minProj M₂) *ᵥ v) ≤ lamPlus C * (lamPlus M₁)⁻¹ :=
    hM₂v_lo.trans hM₂v_hi
  have hmul := mul_le_mul_of_nonneg_left hcomb hlp₁.le
  have hrhs : lamPlus M₁ * (lamPlus C * (lamPlus M₁)⁻¹) = lamPlus C := by field_simp [hlp₁.ne']
  rw [hrhs] at hmul
  linarith

/-- Approximate invariance bound for minimal singular projections under right multiplication. -/
theorem frobSq_invariance_step_le {M₁ M₂ C : Mat2ℝ} (hd₁ : M₁.det = 1) (hd₂ : M₂.det = 1)
    (hgt₁ : 1 < ‖realToComplexMat M₁‖) (hgt₂ : 1 < ‖realToComplexMat M₂‖)
    (hprod : M₂ = M₁ * C) :
    frobSq (((1 : Mat2ℝ) - minProj M₁) * C * minProj M₂) ≤
      1 / (lamPlus M₁ * lamPlus M₂) := by
  have ht₁ := two_lt_frobSq_of_one_lt_norm hd₁ hgt₁
  have ht₂ := two_lt_frobSq_of_one_lt_norm hd₂ hgt₂
  have hP₂ := isRankOneProj_minProj hd₂ ht₂
  set v := projUnitVec (minProj M₂)
  obtain ⟨hv_sq, _, hv_fix⟩ := projUnitVec_spec hP₂
  have hQ0 : ((1 : Mat2ℝ) - minProj M₂) *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hv_fix, sub_self]
  have hM₂v : vecSq (M₂ *ᵥ v) = lamMinus M₂ := by
    rw [vecSq_mulVec_decomp hd₂ ht₂ v, hv_fix, hQ0, hv_sq]; simp [vecSq_def]
  rw [frobSq_mul_rankOneProj _ hP₂, ← Matrix.mulVec_mulVec]
  have hlo : lamPlus M₁ * vecSq (((1 : Mat2ℝ) - minProj M₁) *ᵥ (C *ᵥ v)) ≤
      vecSq (M₁ *ᵥ (C *ᵥ v)) := by
    rw [vecSq_mulVec_decomp hd₁ ht₁ (C *ᵥ v)]
    have := mul_nonneg (lamMinus_pos hd₁).le (vecSq_nonneg (minProj M₁ *ᵥ (C *ᵥ v)))
    linarith
  have hM₁C : M₁ *ᵥ (C *ᵥ v) = M₂ *ᵥ v := by rw [Matrix.mulVec_mulVec, ← hprod]
  rw [hM₁C, hM₂v, lamMinus_eq_inv_lamPlus hd₂] at hlo
  have hlp₁ : 0 < lamPlus M₁ := lt_of_lt_of_le zero_lt_one (one_le_lamPlus hd₁)
  have hlp₂ : 0 < lamPlus M₂ := lt_of_lt_of_le zero_lt_one (one_le_lamPlus hd₂)
  rw [le_div_iff₀ (mul_pos hlp₁ hlp₂)]
  have hmul := mul_le_mul_of_nonneg_right hlo hlp₂.le
  have hrhs : (lamPlus M₂)⁻¹ * lamPlus M₂ = 1 := inv_mul_cancel₀ hlp₂.ne'
  linarith

end RealSL2Algebra

end Dynamics
