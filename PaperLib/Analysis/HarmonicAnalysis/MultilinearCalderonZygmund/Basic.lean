module

public import PaperLib.Analysis.Interpolation.MultilinearWeighted
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Multilinear Convolution-Type Calderón–Zygmund Kernels and Operators

Multilinear convolution-type Calderón–Zygmund kernels and operators on finite-dimensional real inner
product spaces `E`, together with truncated operators, maximal truncations, constructors from
Euclidean radial/Hölder and `C¹` bounds, and positive/negative non-vacuity witnesses.

## Main declarations

* `MeasureTheory.IsMultilinearCZKernel`, `MeasureTheory.isMultilinearCZKernel_def`,
  `MeasureTheory.isMultilinearCZKernel_iff`: size and coordinatewise Hölder smoothness predicate
  for multilinear convolution kernels, with closure under `0`, `mono`, `add`, `const_smul`,
  `tendsto`, Euclidean Hölder bounds (`isMultilinearCZKernel_of_norm_bounds`), `C¹` gradient bounds
  (`isMultilinearCZKernel_of_fderiv_bound`), and a negative constant-kernel witness
  (`not_isMultilinearCZKernel_const_of_ne_zero`).
* `MeasureTheory.multilinearTruncatedCZ`, `MeasureTheory.multilinearTruncatedCZ_def`,
  `MeasureTheory.multilinearMaximalCZ`, `MeasureTheory.multilinearMaximalCZ_def`: the `ε`-truncated
  operator `T^{(ε)}` and maximal truncation `T*` on `E`, with integrability, continuity in `ε > 0`,
  countable rational supremum reduction, and `AEStronglyMeasurable` / `AEMeasurable` APIs.
* `MeasureTheory.IsMultilinearCalderonZygmundOp`,
  `MeasureTheory.isMultilinearCalderonZygmundOp_def`,
  `MeasureTheory.isMultilinearCalderonZygmundOp_iff`: predicate for `m`-linear Calderón–Zygmund
  operators associated with a kernel `K`, constants `A, B`, Hölder exponent `ε₀`, and initial
  exponents `q : Fin m → ℝ` (`1 < q j`), together with zero-operator positive witness and
  nonzero-constant negative witness.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Multilinear Calderón–Zygmund Kernels -/

section Kernel

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- An `m`-linear convolution kernel `K : PiLp 2 (fun _ : Fin m ↦ E) → ℂ` on `E` is a **multilinear
Calderón–Zygmund kernel** with constant `A` and Hölder exponent `ε₀ > 0` if `K` is `volume`-a.e.
strongly measurable and obeys standard size and coordinatewise Hölder smoothness bounds. -/
def IsMultilinearCZKernel (K : PiLp 2 (fun _ : Fin m ↦ E) → ℂ) (A : ℝ≥0) (ε₀ : ℝ) : Prop :=
  0 < ε₀ ∧ AEStronglyMeasurable K volume ∧
    (∀ y, y ≠ 0 → ‖K y‖ ≤ (A : ℝ) / (∑ k : Fin m, ‖y k‖) ^ (m * Module.finrank ℝ E)) ∧
    (∀ (j : Fin m) (y : PiLp 2 (fun _ : Fin m ↦ E)) (y' : E),
      y ≠ 0 → (∃ k : Fin m, 2 * ‖y j - y'‖ ≤ ‖y k‖) →
      ‖K y - K (WithLp.toLp 2 (Function.update y.ofLp j y'))‖ ≤
        (A : ℝ) * ‖y j - y'‖ ^ ε₀ / (∑ k : Fin m, ‖y k‖) ^ ((m * Module.finrank ℝ E : ℝ) + ε₀))

/-- Definitional unfolding of `MeasureTheory.IsMultilinearCZKernel`. -/
theorem isMultilinearCZKernel_def (K : PiLp 2 (fun _ : Fin m ↦ E) → ℂ) (A : ℝ≥0) (ε₀ : ℝ) :
    IsMultilinearCZKernel K A ε₀ = (0 < ε₀ ∧ AEStronglyMeasurable K volume ∧
      (∀ y, y ≠ 0 → ‖K y‖ ≤ (A : ℝ) / (∑ k : Fin m, ‖y k‖) ^ (m * Module.finrank ℝ E)) ∧
      (∀ (j : Fin m) (y : PiLp 2 (fun _ : Fin m ↦ E)) (y' : E),
        y ≠ 0 → (∃ k : Fin m, 2 * ‖y j - y'‖ ≤ ‖y k‖) →
        ‖K y - K (WithLp.toLp 2 (Function.update y.ofLp j y'))‖ ≤
          (A : ℝ) * ‖y j - y'‖ ^ ε₀ /
            (∑ k : Fin m, ‖y k‖) ^ ((m * Module.finrank ℝ E : ℝ) + ε₀))) := rfl

@[simp, grind =]
theorem isMultilinearCZKernel_iff {K : PiLp 2 (fun _ : Fin m ↦ E) → ℂ} {A : ℝ≥0} {ε₀ : ℝ} :
    IsMultilinearCZKernel K A ε₀ ↔ 0 < ε₀ ∧ AEStronglyMeasurable K volume ∧
      (∀ y, y ≠ 0 → ‖K y‖ ≤ (A : ℝ) / (∑ k : Fin m, ‖y k‖) ^ (m * Module.finrank ℝ E)) ∧
      (∀ (j : Fin m) (y : PiLp 2 (fun _ : Fin m ↦ E)) (y' : E),
        y ≠ 0 → (∃ k : Fin m, 2 * ‖y j - y'‖ ≤ ‖y k‖) →
        ‖K y - K (WithLp.toLp 2 (Function.update y.ofLp j y'))‖ ≤
          (A : ℝ) * ‖y j - y'‖ ^ ε₀ /
            (∑ k : Fin m, ‖y k‖) ^ ((m * Module.finrank ℝ E : ℝ) + ε₀)) := Iff.rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_le_sum_norm_piLp (y : PiLp 2 (fun _ : Fin m ↦ E)) :
    ‖y‖ ≤ ∑ k : Fin m, ‖y k‖ := by
  have hsq : ‖y‖ ^ 2 ≤ (∑ k : Fin m, ‖y k‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simpa [Real.norm_eq_abs, sq_abs] using
      Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun k : Fin m ↦ ‖y k‖)
        fun _ _ ↦ norm_nonneg _
  nlinarith [norm_nonneg y, Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ norm_nonneg (y k)]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma sum_norm_piLp_le_sqrt_mul_norm (y : PiLp 2 (fun _ : Fin m ↦ E)) :
    ∑ k : Fin m, ‖y k‖ ≤ Real.sqrt m * ‖y‖ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun _ ↦ (1 : ℝ)) (fun k ↦ ‖y k‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  have hsq : (∑ k : Fin m, ‖y k‖) ^ 2 ≤ (Real.sqrt m * ‖y‖) ^ 2 := by
    rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), PiLp.norm_sq_eq_of_L2]
  nlinarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ norm_nonneg (y k),
    mul_nonneg (Real.sqrt_nonneg m) (norm_nonneg y)]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma sum_norm_piLp_pos {y : PiLp 2 (fun _ : Fin m ↦ E)} (hy : y ≠ 0) :
    0 < ∑ k : Fin m, ‖y k‖ := (norm_pos_iff.mpr hy).trans_le (norm_le_sum_norm_piLp y)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_sub_update_piLp (y : PiLp 2 (fun _ : Fin m ↦ E)) (j : Fin m) (y' : E) :
    ‖y - WithLp.toLp 2 (Function.update y.ofLp j y')‖ = ‖y j - y'‖ := by
  have hsq : ‖y - WithLp.toLp 2 (Function.update y.ofLp j y')‖ ^ 2 = ‖y j - y'‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Function.update_of_ne hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  nlinarith [norm_nonneg (y - WithLp.toLp 2 (Function.update y.ofLp j y')), norm_nonneg (y j - y')]

/-- The zero kernel is a multilinear Calderón–Zygmund kernel for any `A : ℝ≥0` and `ε₀ > 0`. -/
theorem isMultilinearCZKernel_zero (A : ℝ≥0) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    IsMultilinearCZKernel (0 : PiLp 2 (fun _ : Fin m ↦ E) → ℂ) A ε₀ :=
  ⟨hε₀, aestronglyMeasurable_zero, fun _ _ ↦ by simp only [Pi.zero_apply, norm_zero]; positivity,
    fun _ _ _ _ _ ↦ by simp only [Pi.zero_apply, sub_self, norm_zero]; positivity⟩

/-- Monotonicity of `IsMultilinearCZKernel` in the constant `A`. -/
theorem IsMultilinearCZKernel.mono {K : PiLp 2 (fun _ : Fin m ↦ E) → ℂ} {A A' : ℝ≥0} {ε₀ : ℝ}
    (hK : IsMultilinearCZKernel K A ε₀) (hA : A ≤ A') : IsMultilinearCZKernel K A' ε₀ := by
  rcases hK with ⟨hε₀, hmeas, hsize, hsmooth⟩
  exact ⟨hε₀, hmeas, fun y hy ↦ (hsize y hy).trans (by gcongr),
    fun j y y' hy h2 ↦ (hsmooth j y y' hy h2).trans (by gcongr)⟩

/-- Addition preserves `IsMultilinearCZKernel`, adding constants. -/
theorem IsMultilinearCZKernel.add {K₁ K₂ : PiLp 2 (fun _ : Fin m ↦ E) → ℂ} {A₁ A₂ : ℝ≥0} {ε₀ : ℝ}
    (hK₁ : IsMultilinearCZKernel K₁ A₁ ε₀) (hK₂ : IsMultilinearCZKernel K₂ A₂ ε₀) :
    IsMultilinearCZKernel (K₁ + K₂) (A₁ + A₂) ε₀ := by
  rcases hK₁ with ⟨hε₀, hm₁, hs₁, hsm₁⟩; rcases hK₂ with ⟨_, hm₂, hs₂, hsm₂⟩
  refine ⟨hε₀, hm₁.add hm₂, fun y hy ↦ ?_, fun j y y' hy h2 ↦ ?_⟩
  · exact (norm_add_le _ _).trans ((add_le_add (hs₁ y hy) (hs₂ y hy)).trans_eq (by push_cast; ring))
  · set y₁ := WithLp.toLp 2 (Function.update y.ofLp j y')
    rw [show (K₁ + K₂) y - (K₁ + K₂) y₁ = (K₁ y - K₁ y₁) + (K₂ y - K₂ y₁) by
      simp only [Pi.add_apply]; ring]
    exact (norm_add_le _ _).trans ((add_le_add (hsm₁ j y y' hy h2) (hsm₂ j y y' hy h2)).trans_eq
      (by push_cast; ring))

/-- Scalar multiplication preserves `IsMultilinearCZKernel`. -/
theorem IsMultilinearCZKernel.const_smul {K : PiLp 2 (fun _ : Fin m ↦ E) → ℂ} {A : ℝ≥0} {ε₀ : ℝ}
    (hK : IsMultilinearCZKernel K A ε₀) (c : ℂ) : IsMultilinearCZKernel (c • K) (‖c‖₊ * A) ε₀ := by
  rcases hK with ⟨hε₀, hm, hs, hsm⟩
  refine ⟨hε₀, hm.const_smul c, fun y hy ↦ ?_, fun j y y' hy h2 ↦ ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_left (hs y hy) (norm_nonneg c)).trans_eq (by push_cast; ring)
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, norm_mul]
    exact (mul_le_mul_of_nonneg_left (hsm j y y' hy h2) (norm_nonneg c)).trans_eq
      (by push_cast; ring)

/-- Pointwise sequential limits preserve `IsMultilinearCZKernel` with the uniform constant `A`. -/
theorem isMultilinearCZKernel_of_tendsto {Kseq : ℕ → PiLp 2 (fun _ : Fin m ↦ E) → ℂ}
    {K : PiLp 2 (fun _ : Fin m ↦ E) → ℂ} {A : ℝ≥0} {ε₀ : ℝ}
    (hK : ∀ r, IsMultilinearCZKernel (Kseq r) A ε₀)
    (htend : ∀ y, Tendsto (fun r ↦ Kseq r y) atTop (𝓝 (K y))) : IsMultilinearCZKernel K A ε₀ :=
  ⟨(hK 0).1, aestronglyMeasurable_of_tendsto_ae atTop (fun r ↦ (hK r).2.1) (.of_forall htend),
    fun y hy ↦ le_of_tendsto (htend y).norm (.of_forall fun r ↦ (hK r).2.2.1 y hy),
    fun j y y' hy h2 ↦ le_of_tendsto ((htend y).sub (htend _)).norm
      (.of_forall fun r ↦ (hK r).2.2.2 j y y' hy h2)⟩

/-- **Euclidean radial/Hölder constructor**: Euclidean size `‖K y‖ ≤ A₀ / ‖y‖^(m * n)` and
joint Hölder smoothness `‖K y - K y'‖ ≤ A₁ * ‖y - y'‖ ^ ε₀ / ‖y‖ ^ (m * n + ε₀)` when
`2 * ‖y - y'‖ ≤ ‖y‖` imply `IsMultilinearCZKernel K A ε₀` with
`A = max (A₀ * (√m)^(m * n)) (Real.toNNReal (A₁ * (√m)^((m * n : ℝ) + ε₀)))`. -/
theorem isMultilinearCZKernel_of_norm_bounds {K : PiLp 2 (fun _ : Fin m ↦ E) → ℂ}
    {A₀ A₁ : ℝ≥0} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hmeas : AEStronglyMeasurable K volume)
    (hsize : ∀ y, y ≠ 0 → ‖K y‖ ≤ (A₀ : ℝ) / ‖y‖ ^ (m * Module.finrank ℝ E))
    (hsmooth : ∀ y y' : PiLp 2 (fun _ : Fin m ↦ E), y ≠ 0 → 2 * ‖y - y'‖ ≤ ‖y‖ →
      ‖K y - K y'‖ ≤ (A₁ : ℝ) * ‖y - y'‖ ^ ε₀ / ‖y‖ ^ ((m * Module.finrank ℝ E : ℝ) + ε₀)) :
    IsMultilinearCZKernel K (max (A₀ * (NNReal.sqrt m) ^ (m * Module.finrank ℝ E))
      (Real.toNNReal ((A₁ : ℝ) * (Real.sqrt m) ^ ((m * Module.finrank ℝ E : ℝ) + ε₀)))) ε₀ := by
  set N : ℕ := m * Module.finrank ℝ E
  set p : ℝ := (m : ℝ) * (Module.finrank ℝ E : ℝ) + ε₀
  set A : ℝ≥0 := max (A₀ * (NNReal.sqrt m) ^ N)
    (Real.toNNReal ((A₁ : ℝ) * (Real.sqrt m) ^ p))
  have hp_pos : 0 < p := by positivity
  have hsqrt_coe : ((NNReal.sqrt m : ℝ≥0) : ℝ) = Real.sqrt m := by
    rw [← Real.sqrt_sq (NNReal.coe_nonneg _), ← NNReal.coe_pow, NNReal.sq_sqrt, NNReal.coe_natCast]
  refine ⟨hε₀, hmeas, fun y hy ↦ ?_, fun j y y' hy h2 ↦ ?_⟩
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hsum_pos : 0 < ∑ k : Fin m, ‖y k‖ := sum_norm_piLp_pos hy
    have hpow : (∑ k : Fin m, ‖y k‖) ^ N ≤ (Real.sqrt m) ^ N * ‖y‖ ^ N := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hsum_pos.le (sum_norm_piLp_le_sqrt_mul_norm y) N
    have hA0 : (A₀ : ℝ) * (Real.sqrt m) ^ N ≤ (A : ℝ) := by
      simpa only [NNReal.coe_mul, NNReal.coe_pow, hsqrt_coe] using
        NNReal.coe_le_coe.mpr (le_max_left _ _ : _ ≤ A)
    have hm0 : 0 < m := Nat.pos_of_ne_zero fun hm ↦ by subst hm; exact hy (Subsingleton.elim y 0)
    have hsq_ne : (Real.sqrt m) ^ N ≠ 0 := (pow_pos (Real.sqrt_pos.mpr (by positivity)) N).ne'
    calc ‖K y‖ ≤ (A₀ : ℝ) / ‖y‖ ^ N := hsize y hy
      _ = (A₀ : ℝ) * (Real.sqrt m) ^ N / ((Real.sqrt m) ^ N * ‖y‖ ^ N) := by field_simp
      _ ≤ (A : ℝ) / (∑ k : Fin m, ‖y k‖) ^ N :=
          div_le_div₀ (by positivity) hA0 (pow_pos hsum_pos N) hpow
  · rcases h2 with ⟨k₀, hk₀⟩
    set y₁ : PiLp 2 (fun _ : Fin m ↦ E) := WithLp.toLp 2 (Function.update y.ofLp j y')
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hsum_pos : 0 < ∑ k : Fin m, ‖y k‖ := sum_norm_piLp_pos hy
    have hdiff_norm : ‖y - y₁‖ = ‖y j - y'‖ := norm_sub_update_piLp y j y'
    have h2y : 2 * ‖y - y₁‖ ≤ ‖y‖ := by linarith [PiLp.norm_apply_le y k₀]
    have hsm := hsmooth y y₁ hy h2y
    rw [hdiff_norm] at hsm
    have hm0 : 0 < m := Fin.pos j
    have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by positivity)
    have hpow : (∑ k : Fin m, ‖y k‖) ^ p ≤ (Real.sqrt m) ^ p * ‖y‖ ^ p := by
      rw [← Real.mul_rpow hsqrt_pos.le hy_pos.le]
      exact Real.rpow_le_rpow hsum_pos.le (sum_norm_piLp_le_sqrt_mul_norm y) hp_pos.le
    have hA1 : (A₁ : ℝ) * (Real.sqrt m) ^ p ≤ (A : ℝ) := by
      have hnn : 0 ≤ (A₁ : ℝ) * (Real.sqrt m) ^ p := by positivity
      calc (A₁ : ℝ) * (Real.sqrt m) ^ p
          = ((Real.toNNReal ((A₁ : ℝ) * (Real.sqrt m) ^ p) : ℝ≥0) : ℝ) :=
            (Real.coe_toNNReal _ hnn).symm
        _ ≤ (A : ℝ) := NNReal.coe_le_coe.mpr (le_max_right _ _)
    have hsq_ne : (Real.sqrt m) ^ p ≠ 0 := (Real.rpow_pos_of_pos hsqrt_pos p).ne'
    have hyn_ne : ‖y‖ ^ p ≠ 0 := (Real.rpow_pos_of_pos hy_pos p).ne'
    calc ‖K y - K y₁‖ ≤ (A₁ : ℝ) * ‖y j - y'‖ ^ ε₀ / ‖y‖ ^ p := hsm
      _ = ((A₁ : ℝ) * (Real.sqrt m) ^ p) * ‖y j - y'‖ ^ ε₀ / ((Real.sqrt m) ^ p * ‖y‖ ^ p) := by
          field_simp
      _ ≤ (A : ℝ) * ‖y j - y'‖ ^ ε₀ / (∑ k : Fin m, ‖y k‖) ^ p :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_right hA1 (Real.rpow_nonneg (norm_nonneg _) _))
            (Real.rpow_pos_of_pos hsum_pos p) hpow

/-- **`C¹` gradient-to-Hölder constructor**: Euclidean size `‖K y‖ ≤ C₀ / ‖y‖^(m * n)` and Fréchet
derivative bound `‖fderiv ℝ K y‖ ≤ C₁ / ‖y‖^(m * n + 1)` on `{0}ᶜ` yield `IsMultilinearCZKernel`
with Hölder exponent `1` and constant `max (C₀ * (√m)^(m * n)) (C₁ * (2 * √m)^(m * n + 1))`. -/
theorem isMultilinearCZKernel_of_fderiv_bound {K : PiLp 2 (fun _ : Fin m ↦ E) → ℂ}
    {C₀ C₁ : ℝ≥0} (hmeas : AEStronglyMeasurable K volume)
    (hsize : ∀ y, y ≠ 0 → ‖K y‖ ≤ (C₀ : ℝ) / ‖y‖ ^ (m * Module.finrank ℝ E))
    (hdiff : ∀ y, y ≠ 0 → DifferentiableAt ℝ K y ∧
      ‖fderiv ℝ K y‖ ≤ (C₁ : ℝ) / ‖y‖ ^ (m * Module.finrank ℝ E + 1)) :
    IsMultilinearCZKernel K (max (C₀ * (NNReal.sqrt m) ^ (m * Module.finrank ℝ E))
      (C₁ * (2 * NNReal.sqrt m) ^ (m * Module.finrank ℝ E + 1))) 1 := by
  set N : ℕ := m * Module.finrank ℝ E
  set A : ℝ≥0 := max (C₀ * (NNReal.sqrt m) ^ N) (C₁ * (2 * NNReal.sqrt m) ^ (N + 1))
  have hsqrt_coe : ((NNReal.sqrt m : ℝ≥0) : ℝ) = Real.sqrt m := by
    rw [← Real.sqrt_sq (NNReal.coe_nonneg _), ← NNReal.coe_pow, NNReal.sq_sqrt, NNReal.coe_natCast]
  refine ⟨one_pos, hmeas, fun y hy ↦ ?_, fun j y y' hy h2 ↦ ?_⟩
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hsum_pos : 0 < ∑ k : Fin m, ‖y k‖ := sum_norm_piLp_pos hy
    have hpow : (∑ k : Fin m, ‖y k‖) ^ N ≤ (Real.sqrt m) ^ N * ‖y‖ ^ N := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hsum_pos.le (sum_norm_piLp_le_sqrt_mul_norm y) N
    have hA0 : (C₀ : ℝ) * (Real.sqrt m) ^ N ≤ (A : ℝ) := by
      simpa only [NNReal.coe_mul, NNReal.coe_pow, hsqrt_coe] using
        NNReal.coe_le_coe.mpr (le_max_left _ _ : _ ≤ A)
    have hm0 : 0 < m := Nat.pos_of_ne_zero fun hm ↦ by subst hm; exact hy (Subsingleton.elim y 0)
    have hsq_ne : (Real.sqrt m) ^ N ≠ 0 := (pow_pos (Real.sqrt_pos.mpr (by positivity)) N).ne'
    calc ‖K y‖ ≤ (C₀ : ℝ) / ‖y‖ ^ N := hsize y hy
      _ = (C₀ : ℝ) * (Real.sqrt m) ^ N / ((Real.sqrt m) ^ N * ‖y‖ ^ N) := by field_simp
      _ ≤ (A : ℝ) / (∑ k : Fin m, ‖y k‖) ^ N :=
          div_le_div₀ (by positivity) hA0 (pow_pos hsum_pos N) hpow
  · rcases h2 with ⟨k₀, hk₀⟩
    set y₁ : PiLp 2 (fun _ : Fin m ↦ E) := WithLp.toLp 2 (Function.update y.ofLp j y')
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hsum_pos : 0 < ∑ k : Fin m, ‖y k‖ := sum_norm_piLp_pos hy
    have hdiff_norm : ‖y - y₁‖ = ‖y j - y'‖ := norm_sub_update_piLp y j y'
    have h2y : 2 * ‖y - y₁‖ ≤ ‖y‖ := by linarith [PiLp.norm_apply_le y k₀]
    have hseg_norm : ∀ z ∈ segment ℝ y y₁, ‖y‖ / 2 ≤ ‖z‖ := fun z hz ↦ by
      rcases segment_eq_image ℝ y y₁ ▸ hz with ⟨t, ⟨ht0, ht1⟩, rfl⟩; dsimp only
      rw [show (1 - t) • y + t • y₁ = y - t • (y - y₁) by rw [sub_smul, one_smul, smul_sub]; abel]
      have htri := norm_sub_norm_le y (t • (y - y₁))
      rw [norm_smul, Real.norm_of_nonneg ht0] at htri
      linarith [mul_le_of_le_one_left (norm_nonneg (y - y₁)) ht1]
    have hseg_ne : ∀ z ∈ segment ℝ y y₁, z ≠ 0 := fun z hz h0 ↦ by
      have := hseg_norm z hz; rw [h0, norm_zero] at this; linarith
    set M : ℝ := (C₁ : ℝ) * 2 ^ (N + 1) / ‖y‖ ^ (N + 1)
    have hseg_bound : ∀ z ∈ segment ℝ y y₁, ‖fderiv ℝ K z‖ ≤ M := fun z hz ↦
      (hdiff z (hseg_ne z hz)).2.trans <| (div_le_div_of_nonneg_left C₁.coe_nonneg (by positivity)
        (pow_le_pow_left₀ (by positivity) (hseg_norm z hz) (N + 1))).trans_eq
        (by simp only [M, div_pow]; field_simp)
    have hmvt := (convex_segment y y₁).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz ↦ (hdiff z (hseg_ne z hz)).1.hasFDerivAt.hasFDerivWithinAt) hseg_bound
      (right_mem_segment ℝ y y₁) (left_mem_segment ℝ y y₁)
    rw [hdiff_norm] at hmvt
    have hm0 : 0 < m := Fin.pos j
    have hpow : (∑ k : Fin m, ‖y k‖) ^ (N + 1) ≤ (Real.sqrt m) ^ (N + 1) * ‖y‖ ^ (N + 1) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hsum_pos.le (sum_norm_piLp_le_sqrt_mul_norm y) (N + 1)
    have hA1 : (C₁ : ℝ) * (2 * Real.sqrt m) ^ (N + 1) ≤ (A : ℝ) := by
      simpa only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat, hsqrt_coe] using
        NNReal.coe_le_coe.mpr (le_max_right _ _ : _ ≤ A)
    rw [Real.rpow_one, show (∑ k : Fin m, ‖y k‖) ^ ((m : ℝ) * (Module.finrank ℝ E : ℝ) + 1) =
        (∑ k : Fin m, ‖y k‖) ^ (N + 1) by
      rw [show (m : ℝ) * (Module.finrank ℝ E : ℝ) + 1 = ((N + 1 : ℕ) : ℝ) by
        push_cast [N]; ring, Real.rpow_natCast]]
    have hsq_ne : (Real.sqrt m) ^ (N + 1) ≠ 0 :=
      (pow_pos (Real.sqrt_pos.mpr (by positivity)) (N + 1)).ne'
    calc ‖K y - K y₁‖ ≤ M * ‖y j - y'‖ := hmvt
      _ = (C₁ : ℝ) * (2 * Real.sqrt m) ^ (N + 1) * ‖y j - y'‖ /
            ((Real.sqrt m) ^ (N + 1) * ‖y‖ ^ (N + 1)) := by simp only [M, mul_pow]; field_simp
      _ ≤ (A : ℝ) * ‖y j - y'‖ / (∑ k : Fin m, ‖y k‖) ^ (N + 1) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hA1 (norm_nonneg _))
            (pow_pos hsum_pos (N + 1)) hpow

/-- Negative witness: for `0 < m` on any `[Nontrivial E]`, a nonzero constant kernel is never a
multilinear Calderón–Zygmund kernel. -/
theorem not_isMultilinearCZKernel_const_of_ne_zero [Nontrivial E] (hm : 0 < m)
    {c : ℂ} (hc : c ≠ 0) (A : ℝ≥0) (ε₀ : ℝ) :
    ¬ IsMultilinearCZKernel (fun _ : PiLp 2 (fun _ : Fin m ↦ E) ↦ c) A ε₀ := by
  rintro ⟨_, _, hsize, _⟩
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  have he_pos : 0 < ‖e‖ := norm_pos_iff.mpr he
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  let j₀ : Fin m := ⟨0, hm⟩
  let u : PiLp 2 (fun _ : Fin m ↦ E) := WithLp.toLp 2 (Function.update 0 j₀ e)
  have hu_ne : u ≠ 0 := fun h ↦ he (by simpa [u] using congr_arg (fun v : PiLp 2 _ ↦ v j₀) h)
  have hsum_u : ∑ k : Fin m, ‖u k‖ = ‖e‖ := by
    rw [Finset.sum_eq_single j₀]; · simp [u]
    · intro k _ hkj; simp [u, Function.update_of_ne hkj]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  let t : ℝ := max (1 / ‖e‖) (((A : ℝ) + 1) / (‖c‖ * ‖e‖))
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have h1 : 1 ≤ t * ‖e‖ := (div_le_iff₀ he_pos).mp (le_max_left _ _)
  have h2 : (A : ℝ) + 1 ≤ ‖c‖ * (t * ‖e‖) := by
    linarith [(div_le_iff₀ (mul_pos hc_pos he_pos)).mp (le_max_right _ _ : _ ≤ t)]
  have hbound := hsize (t • u) (smul_ne_zero ht_pos.ne' hu_ne)
  simp_rw [PiLp.smul_apply, norm_smul, Real.norm_of_nonneg ht_pos.le, ← Finset.mul_sum,
    hsum_u] at hbound
  have hle : ‖c‖ ≤ (A : ℝ) / (t * ‖e‖) :=
    hbound.trans (div_le_div_of_nonneg_left A.coe_nonneg (by positivity)
      (by simpa using pow_le_pow_right₀ h1 (Nat.mul_pos hm (Module.finrank_pos (R := ℝ)))))
  rw [le_div_iff₀ (by positivity)] at hle; linarith

end Kernel

/-! ### 2. Truncated Operators, Maximal Truncation, and `IsMultilinearCalderonZygmundOp` -/

section TruncatedAndOp

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The `ε`-truncated `m`-linear convolution operator associated with kernel `K`:
`T^{(ε)}(f₁, …, fₘ)(x) = ∫_{‖y‖ > ε} K(y) ∏_j f_j(x - y_j) dy`. -/
noncomputable def multilinearTruncatedCZ (K : PiLp 2 (fun _ : Fin m ↦ E) → ℂ) (ε : ℝ)
    (f : Fin m → E → ℂ) (x : E) : ℂ :=
  ∫ y in {y : PiLp 2 (fun _ : Fin m ↦ E) | ε < ‖y‖}, K y * ∏ j : Fin m, f j (x - y j)

/-- Definitional unfolding of `MeasureTheory.multilinearTruncatedCZ`. -/
theorem multilinearTruncatedCZ_def (K : PiLp 2 (fun _ : Fin m ↦ E) → ℂ) (ε : ℝ)
    (f : Fin m → E → ℂ) (x : E) :
    multilinearTruncatedCZ K ε f x =
      ∫ y in {y : PiLp 2 (fun _ : Fin m ↦ E) | ε < ‖y‖}, K y * ∏ j : Fin m, f j (x - y j) := rfl

@[simp, grind =]
theorem multilinearTruncatedCZ_zero_kernel (ε : ℝ) (f : Fin m → E → ℂ) (x : E) :
    multilinearTruncatedCZ (0 : PiLp 2 (fun _ : Fin m ↦ E) → ℂ) ε f x = 0 := by
  simp [multilinearTruncatedCZ]

/-- The maximal truncated `m`-linear Calderón–Zygmund operator
`T*(f₁, …, fₘ)(x) = ⨆ ε > 0, ‖T^{(ε)}(f₁, …, fₘ)(x)‖ₑ`. -/
noncomputable def multilinearMaximalCZ (K : PiLp 2 (fun _ : Fin m ↦ E) → ℂ)
    (f : Fin m → E → ℂ) (x : E) : ℝ≥0∞ :=
  ⨆ (ε : ℝ) (_ : 0 < ε), ‖multilinearTruncatedCZ K ε f x‖ₑ

/-- Definitional unfolding of `MeasureTheory.multilinearMaximalCZ`. -/
theorem multilinearMaximalCZ_def (K : PiLp 2 (fun _ : Fin m ↦ E) → ℂ) (f : Fin m → E → ℂ) (x : E) :
    multilinearMaximalCZ K f x = ⨆ (ε : ℝ) (_ : 0 < ε), ‖multilinearTruncatedCZ K ε f x‖ₑ := rfl

@[simp, grind =]
theorem multilinearMaximalCZ_zero_kernel (f : Fin m → E → ℂ) (x : E) :
    multilinearMaximalCZ (0 : PiLp 2 (fun _ : Fin m ↦ E) → ℂ) f x = 0 := by
  simp [multilinearMaximalCZ]

private lemma integrable_prod_shift_piLp {f : Fin m → E → ℂ}
    (hf : ∀ j, f j ∈ boundedCompactSupportSubmodule (volume : Measure E)) (x : E) :
    Integrable (fun y : PiLp 2 (fun _ : Fin m ↦ E) ↦ ∏ j : Fin m, f j (x - y j)) volume :=
  ((PiLp.volume_preserving_symm_measurableEquiv_toLp (fun _ : Fin m ↦ E)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin m → E)).symm.measurableEmbedding).mpr
    (Integrable.fintype_prod fun j ↦ ((memLp_one_iff_integrable).mp
      (memLp_of_mem_boundedCompactSupportSubmodule (volume : Measure E) (hf j)
        one_ne_zero)).comp_sub_left x)

/-- For a multilinear Calderón–Zygmund kernel `K`, `ε > 0`, and bounded compactly supported inputs
`f`, the truncated integrand `y ↦ K y * ∏ j, f j (x - y j)` is integrable on `{y | ε < ‖y‖}`. -/
theorem integrableOn_multilinearTruncatedCZ {K : PiLp 2 (fun _ : Fin m ↦ E) → ℂ} {A : ℝ≥0}
    {ε₀ : ℝ} (hK : IsMultilinearCZKernel K A ε₀) {ε : ℝ} (hε : 0 < ε)
    {f : Fin m → E → ℂ} (hf : ∀ j, f j ∈ boundedCompactSupportSubmodule volume) (x : E) :
    IntegrableOn (fun y : PiLp 2 (fun _ : Fin m ↦ E) ↦ K y * ∏ j : Fin m, f j (x - y j))
      {y | ε < ‖y‖} volume := by
  have hprod := integrable_prod_shift_piLp hf x
  refine Integrable.mono'
    ((hprod.norm.const_mul ((A : ℝ) / ε ^ (m * Module.finrank ℝ E))).integrableOn)
    (hK.2.1.restrict.mul hprod.aestronglyMeasurable.restrict) ?_
  filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const continuous_norm.measurable)]
    with y hy
  have hy_ne : y ≠ 0 := fun h ↦ by simp [h] at hy; linarith
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((hK.2.2.1 y hy_ne).trans
    (div_le_div_of_nonneg_left A.coe_nonneg (pow_pos hε _)
      (pow_le_pow_left₀ hε.le (hy.le.trans (norm_le_sum_norm_piLp y)) _))) (norm_nonneg _)

/-- For a multilinear Calderón–Zygmund kernel `K` and bounded compactly supported inputs `f`,
the truncation map `ε ↦ multilinearTruncatedCZ K ε f x` is continuous on `(0, ∞)`. -/
theorem continuousOn_multilinearTruncatedCZ {K : PiLp 2 (fun _ : Fin m ↦ E) → ℂ} {A : ℝ≥0}
    {ε₀ : ℝ} (hK : IsMultilinearCZKernel K A ε₀)
    {f : Fin m → E → ℂ} (hf : ∀ j, f j ∈ boundedCompactSupportSubmodule volume) (x : E) :
    ContinuousOn (fun ε : ℝ ↦ multilinearTruncatedCZ K ε f x) (Ioi 0) := by
  intro r hr
  have hr_pos : 0 < r := hr
  by_cases hnt : Nontrivial (PiLp 2 (fun _ : Fin m ↦ E))
  · refine ContinuousAt.continuousWithinAt ?_
    have hprod := integrable_prod_shift_piLp hf x
    let F : ℝ → PiLp 2 (fun _ : Fin m ↦ E) → ℂ := fun ε ↦
      ({y : PiLp 2 (fun _ : Fin m ↦ E) | ε < ‖y‖}).indicator
        (fun y ↦ K y * ∏ j : Fin m, f j (x - y j))
    have hEq : ∀ ε, multilinearTruncatedCZ K ε f x = ∫ y, F ε y := fun ε ↦ by
      rw [multilinearTruncatedCZ, integral_indicator
        (measurableSet_lt measurable_const continuous_norm.measurable)]
    simp_rw [ContinuousAt, hEq]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y ↦ ((A : ℝ) / (r / 2) ^ (m * Module.finrank ℝ E)) * ‖∏ j : Fin m, f j (x - y j)‖)
      (.of_forall fun ε ↦ (hK.2.1.mul hprod.aestronglyMeasurable).indicator
        (measurableSet_lt measurable_const continuous_norm.measurable)) ?_
      (hprod.norm.const_mul _) ?_
    · filter_upwards [eventually_gt_nhds (half_lt_self hr_pos)] with ε hε
      refine .of_forall fun y ↦ ?_
      by_cases hy : ε < ‖y‖
      · have hy' : y ∈ {y : PiLp 2 (fun _ : Fin m ↦ E) | ε < ‖y‖} := hy
        have hy_pos : r / 2 < ‖y‖ := hε.trans hy
        have hy_ne : y ≠ 0 := fun h ↦ by simp [h] at hy_pos; linarith
        simp only [F, indicator_of_mem hy', norm_mul]
        exact mul_le_mul_of_nonneg_right ((hK.2.2.1 y hy_ne).trans
          (div_le_div_of_nonneg_left A.coe_nonneg (pow_pos (half_pos hr_pos) _)
            (pow_le_pow_left₀ (half_pos hr_pos).le
              (hy_pos.le.trans (norm_le_sum_norm_piLp y)) _))) (norm_nonneg _)
      · have hy' : y ∉ {y : PiLp 2 (fun _ : Fin m ↦ E) | ε < ‖y‖} := hy
        simp only [F, indicator_of_notMem hy', norm_zero]; positivity
    · filter_upwards [compl_mem_ae_iff.mpr
        (Measure.addHaar_sphere volume (0 : PiLp 2 (fun _ : Fin m ↦ E)) r)] with y hy
      rcases lt_or_gt_of_ne (by simpa [mem_sphere_zero_iff_norm] using hy) with hlt | hgt
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_nhds hlt] with ε hε
        simp [F, not_lt.mpr hlt.le, not_lt.mpr hε.le]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_lt_nhds hgt] with ε hε; simp [F, hgt, hε]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ((continuousOn_const (c := (0 : ℂ))).congr fun ε hε ↦ ?_) r hr
    have hε_pos : 0 < ε := hε
    simp [multilinearTruncatedCZ, show {y : PiLp 2 (fun _ : Fin m ↦ E) | ε < ‖y‖} = ∅ by
      ext y; simp [Subsingleton.elim y 0, hε_pos.le]]

/-- Rational-supremum reduction for `multilinearMaximalCZ`: on bounded compactly supported inputs,
the supremum over all `ε > 0` equals the countable supremum over positive rationals. -/
theorem multilinearMaximalCZ_eq_iSup_rat {K : PiLp 2 (fun _ : Fin m ↦ E) → ℂ} {A : ℝ≥0} {ε₀ : ℝ}
    (hK : IsMultilinearCZKernel K A ε₀)
    {f : Fin m → E → ℂ} (hf : ∀ j, f j ∈ boundedCompactSupportSubmodule volume) (x : E) :
    multilinearMaximalCZ K f x =
      ⨆ q : {q : ℚ // 0 < q}, ‖multilinearTruncatedCZ K (q : ℝ) f x‖ₑ := by
  refine le_antisymm ?_ (iSup_le fun q ↦ by
    rw [multilinearMaximalCZ]
    exact le_iSup₂ (f := fun ε (_ : 0 < ε) ↦ ‖multilinearTruncatedCZ K ε f x‖ₑ) (q.1 : ℝ)
      (by exact_mod_cast q.2))
  rw [multilinearMaximalCZ]; refine iSup₂_le fun ε hε ↦ ?_
  have hcont : ContinuousWithinAt (fun r : ℝ ↦ ‖multilinearTruncatedCZ K r f x‖ₑ) (Ioi 0) ε :=
    continuous_eNorm.continuousAt.comp_continuousWithinAt
      (continuousOn_multilinearTruncatedCZ hK hf x ε hε)
  have hq_seq : ∀ k : ℕ, ∃ q : ℚ, 0 < q ∧ |(q : ℝ) - ε| < 1 / (k + 1 : ℝ) := fun k ↦ by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show ε - min ε (1 / (k + 1 : ℝ)) < ε by
      linarith [lt_min hε (show (0 : ℝ) < 1 / (k + 1 : ℝ) by positivity)])
    have hq_pos : (0 : ℝ) < q := lt_of_le_of_lt (by linarith [min_le_left ε (1 / (k + 1 : ℝ))]) hq1
    exact ⟨q, by exact_mod_cast hq_pos, abs_lt.mpr ⟨by linarith [min_le_right ε (1 / (k + 1 : ℝ))],
      by linarith [show (0 : ℝ) < 1 / (k + 1 : ℝ) by positivity]⟩⟩
  choose q hq_pos hq_dist using hq_seq
  have htend_q : Tendsto (fun k : ℕ ↦ (q k : ℝ)) atTop (𝓝[Ioi 0] ε) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_,
      .of_forall fun k ↦ mem_Ioi.mpr (Rat.cast_pos.mpr (hq_pos k))⟩
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    exact ⟨N, fun k hk ↦ (Real.dist_eq _ _).trans_lt ((hq_dist k).trans (lt_of_le_of_lt
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)) hN))⟩
  exact le_of_tendsto (hcont.tendsto.comp htend_q) (.of_forall fun k ↦ le_iSup
    (fun r : {q : ℚ // 0 < q} ↦ ‖multilinearTruncatedCZ K (r : ℝ) f x‖ₑ) ⟨q k, hq_pos k⟩)

/-- Each `ε`-truncated operator is `AEStronglyMeasurable` on bounded compactly supported inputs. -/
theorem aestronglyMeasurable_multilinearTruncatedCZ {K : PiLp 2 (fun _ : Fin m ↦ E) → ℂ}
    {A : ℝ≥0} {ε₀ : ℝ} (hK : IsMultilinearCZKernel K A ε₀) {ε : ℝ}
    {f : Fin m → E → ℂ} (hf : ∀ j, f j ∈ boundedCompactSupportSubmodule (volume : Measure E)) :
    AEStronglyMeasurable (multilinearTruncatedCZ K ε f) volume := by
  refine AEStronglyMeasurable.integral_prod_right'
    (f := fun p : E × PiLp 2 (fun _ : Fin m ↦ E) ↦ K p.2 * ∏ j : Fin m, f j (p.1 - p.2 j)) <|
    ((hK.2.1.restrict (s := {y | ε < ‖y‖})).comp_snd (μ := (volume : Measure E))).mul
      (Finset.aestronglyMeasurable_fun_prod (Finset.univ : Finset (Fin m)) fun j _ ↦ ?_)
  have hmeas_sub : Measurable (fun p : E × PiLp 2 (fun _ : Fin m ↦ E) ↦ p.1 - p.2 j) :=
    (continuous_fst.sub ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ E) j).comp
      continuous_snd)).measurable
  have hmp : MeasurePreserving (fun p : PiLp 2 (fun _ : Fin m ↦ E) × E ↦ (p.1, p.2 - p.1 j))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id (volume : Measure (PiLp 2 (fun _ : Fin m ↦ E)))).skew_product
      (g := fun y z ↦ z - y j)
      ((continuous_snd.sub ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ E) j).comp
        continuous_fst)).measurable)
      (.of_forall fun y ↦ (measurePreserving_sub_right (volume : Measure E) (y j)).map_eq)
  exact ((mem_boundedCompactSupportSubmodule_iff (volume : Measure E)).mp
    (hf j)).1.comp_quasiMeasurePreserving ⟨hmeas_sub.aemeasurable,
      Measure.AbsolutelyContinuous.trans
      (Measure.absolutelyContinuous_of_le
        (Measure.map_mono (Measure.prod_mono le_rfl Measure.restrict_le_self) hmeas_sub))
      ((Measure.quasiMeasurePreserving_snd.comp hmp.quasiMeasurePreserving).comp
        (Measure.measurePreserving_swap (μ := (volume : Measure E))
          (ν := (volume : Measure (PiLp 2 (fun _ : Fin m ↦ E))))).quasiMeasurePreserving
        |>.absolutelyContinuous)⟩

/-- The maximal truncated operator `multilinearMaximalCZ K f` is `AEMeasurable` on bounded
compactly supported inputs. -/
theorem aemeasurable_multilinearMaximalCZ {K : PiLp 2 (fun _ : Fin m ↦ E) → ℂ}
    {A : ℝ≥0} {ε₀ : ℝ} (hK : IsMultilinearCZKernel K A ε₀)
    {f : Fin m → E → ℂ} (hf : ∀ j, f j ∈ boundedCompactSupportSubmodule (volume : Measure E)) :
    AEMeasurable (multilinearMaximalCZ K f) volume := by
  rw [funext fun x ↦ multilinearMaximalCZ_eq_iSup_rat hK hf x]
  exact AEMeasurable.iSup fun _ ↦ (aestronglyMeasurable_multilinearTruncatedCZ hK hf).eNorm

/-- An operator `T : (Fin m → E → ℂ) → E → ℂ` is an **`m`-linear Calderón–Zygmund operator**
associated with kernel `K`, constants `A, B : ℝ≥0`, Hölder exponent `ε₀ > 0`, and initial
exponents `q : Fin m → ℝ` (`1 < q j`) if `0 < m`, `K` is a multilinear Calderón–Zygmund kernel
with `(A, ε₀)`, and on `L_c^∞(E)^m`, `T` is `AEStronglyMeasurable`, coordinatewise `ℂ`-multilinear
a.e., represented off `⋂ j, tsupport (f j)` by `K`, and bounded `L^{q₁} × … × L^{qₘ} → L^{q₀}`. -/
def IsMultilinearCalderonZygmundOp (T : (Fin m → E → ℂ) → E → ℂ)
    (K : PiLp 2 (fun _ : Fin m ↦ E) → ℂ) (A B : ℝ≥0) (ε₀ : ℝ) (q : Fin m → ℝ) : Prop :=
  0 < m ∧ IsMultilinearCZKernel K A ε₀ ∧ (∀ j, 1 < q j) ∧
    (∀ f, (∀ j, f j ∈ boundedCompactSupportSubmodule volume) → AEStronglyMeasurable (T f) volume) ∧
    (∀ f j g₁ g₂, (∀ k ≠ j, f k ∈ boundedCompactSupportSubmodule volume) →
      g₁ ∈ boundedCompactSupportSubmodule volume → g₂ ∈ boundedCompactSupportSubmodule volume →
      T (Function.update f j (g₁ + g₂)) =ᵐ[volume]
        T (Function.update f j g₁) + T (Function.update f j g₂)) ∧
    (∀ f j (c : ℂ) g, (∀ k ≠ j, f k ∈ boundedCompactSupportSubmodule volume) →
      g ∈ boundedCompactSupportSubmodule volume →
      T (Function.update f j (c • g)) =ᵐ[volume] c • T (Function.update f j g)) ∧
    (∀ f, (∀ j, f j ∈ boundedCompactSupportSubmodule volume) →
      ∀ᵐ x : E, x ∉ ⋂ j : Fin m, tsupport (f j) →
        T f x = ∫ y : PiLp 2 (fun _ : Fin m ↦ E), K y * ∏ j : Fin m, f j (x - y j)) ∧
    (∀ f, (∀ j, f j ∈ boundedCompactSupportSubmodule volume) →
      eLpNorm (T f) (ENNReal.ofReal (∑ j : Fin m, (q j)⁻¹)⁻¹) volume ≤
        (B : ℝ≥0∞) * ∏ j : Fin m, eLpNorm (f j) (ENNReal.ofReal (q j)) volume)

/-- Definitional unfolding of `MeasureTheory.IsMultilinearCalderonZygmundOp`. -/
theorem isMultilinearCalderonZygmundOp_def (T : (Fin m → E → ℂ) → E → ℂ)
    (K : PiLp 2 (fun _ : Fin m ↦ E) → ℂ) (A B : ℝ≥0) (ε₀ : ℝ) (q : Fin m → ℝ) :
    IsMultilinearCalderonZygmundOp T K A B ε₀ q =
      (0 < m ∧ IsMultilinearCZKernel K A ε₀ ∧ (∀ j, 1 < q j) ∧
        (∀ f, (∀ j, f j ∈ boundedCompactSupportSubmodule volume) →
          AEStronglyMeasurable (T f) volume) ∧
        (∀ f j g₁ g₂, (∀ k ≠ j, f k ∈ boundedCompactSupportSubmodule volume) →
          g₁ ∈ boundedCompactSupportSubmodule volume → g₂ ∈ boundedCompactSupportSubmodule volume →
          T (Function.update f j (g₁ + g₂)) =ᵐ[volume]
            T (Function.update f j g₁) + T (Function.update f j g₂)) ∧
        (∀ f j (c : ℂ) g, (∀ k ≠ j, f k ∈ boundedCompactSupportSubmodule volume) →
          g ∈ boundedCompactSupportSubmodule volume →
          T (Function.update f j (c • g)) =ᵐ[volume] c • T (Function.update f j g)) ∧
        (∀ f, (∀ j, f j ∈ boundedCompactSupportSubmodule volume) →
          ∀ᵐ x : E, x ∉ ⋂ j : Fin m, tsupport (f j) →
            T f x = ∫ y : PiLp 2 (fun _ : Fin m ↦ E), K y * ∏ j : Fin m, f j (x - y j)) ∧
        (∀ f, (∀ j, f j ∈ boundedCompactSupportSubmodule volume) →
          eLpNorm (T f) (ENNReal.ofReal (∑ j : Fin m, (q j)⁻¹)⁻¹) volume ≤
            (B : ℝ≥0∞) * ∏ j : Fin m, eLpNorm (f j) (ENNReal.ofReal (q j)) volume)) := rfl

@[simp, grind =]
theorem isMultilinearCalderonZygmundOp_iff {T : (Fin m → E → ℂ) → E → ℂ}
    {K : PiLp 2 (fun _ : Fin m ↦ E) → ℂ} {A B : ℝ≥0} {ε₀ : ℝ} {q : Fin m → ℝ} :
    IsMultilinearCalderonZygmundOp T K A B ε₀ q ↔
      0 < m ∧ IsMultilinearCZKernel K A ε₀ ∧ (∀ j, 1 < q j) ∧
        (∀ f, (∀ j, f j ∈ boundedCompactSupportSubmodule volume) →
          AEStronglyMeasurable (T f) volume) ∧
        (∀ f j g₁ g₂, (∀ k ≠ j, f k ∈ boundedCompactSupportSubmodule volume) →
          g₁ ∈ boundedCompactSupportSubmodule volume → g₂ ∈ boundedCompactSupportSubmodule volume →
          T (Function.update f j (g₁ + g₂)) =ᵐ[volume]
            T (Function.update f j g₁) + T (Function.update f j g₂)) ∧
        (∀ f j (c : ℂ) g, (∀ k ≠ j, f k ∈ boundedCompactSupportSubmodule volume) →
          g ∈ boundedCompactSupportSubmodule volume →
          T (Function.update f j (c • g)) =ᵐ[volume] c • T (Function.update f j g)) ∧
        (∀ f, (∀ j, f j ∈ boundedCompactSupportSubmodule volume) →
          ∀ᵐ x : E, x ∉ ⋂ j : Fin m, tsupport (f j) →
            T f x = ∫ y : PiLp 2 (fun _ : Fin m ↦ E), K y * ∏ j : Fin m, f j (x - y j)) ∧
        (∀ f, (∀ j, f j ∈ boundedCompactSupportSubmodule volume) →
          eLpNorm (T f) (ENNReal.ofReal (∑ j : Fin m, (q j)⁻¹)⁻¹) volume ≤
            (B : ℝ≥0∞) * ∏ j : Fin m, eLpNorm (f j) (ENNReal.ofReal (q j)) volume) := Iff.rfl

/-- Positive witness: the zero operator with the zero kernel is an `m`-linear Calderón–Zygmund
operator for any `0 < m`, `A, B : ℝ≥0`, `0 < ε₀`, and `1 < q j`. -/
theorem isMultilinearCalderonZygmundOp_zero (hm : 0 < m) (A B : ℝ≥0) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {q : Fin m → ℝ} (hq : ∀ j, 1 < q j) :
    IsMultilinearCalderonZygmundOp (fun _ _ ↦ (0 : ℂ))
      (0 : PiLp 2 (fun _ : Fin m ↦ E) → ℂ) A B ε₀ q :=
  ⟨hm, isMultilinearCZKernel_zero A hε₀, hq, fun _ _ ↦ aestronglyMeasurable_zero,
    fun _ _ _ _ _ _ _ ↦ EventuallyEq.of_eq (by ext; simp),
    fun _ _ _ _ _ _ ↦ EventuallyEq.of_eq (by ext; simp),
    fun _ _ ↦ .of_forall fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Negative witness: on any finite-dimensional real inner product space `E`, a nonzero constant
operator is never an `m`-linear Calderón–Zygmund operator. -/
theorem not_isMultilinearCalderonZygmundOp_const_of_ne_zero
    {c : ℂ} (hc : c ≠ 0) (K : PiLp 2 (fun _ : Fin m ↦ E) → ℂ) (A B : ℝ≥0) (ε₀ : ℝ)
    (q : Fin m → ℝ) :
    ¬ IsMultilinearCalderonZygmundOp (fun _ _ ↦ c) K A B ε₀ q := by
  rintro ⟨hm, _, hq, _, _, _, _, hbound⟩
  let j₀ : Fin m := ⟨0, hm⟩
  have hle := hbound (fun _ ↦ 0) (fun _ ↦ Submodule.zero_mem _)
  have hq0_pos : 0 < (∑ j : Fin m, (q j)⁻¹)⁻¹ :=
    inv_pos.mpr (Finset.sum_pos (fun j _ ↦ inv_pos.mpr (zero_lt_one.trans (hq j)))
      ⟨j₀, Finset.mem_univ _⟩)
  rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp), mul_zero, le_zero_iff] at hle
  have hvol_pos : 0 < (volume : Measure E) univ :=
    (isOpen_ball.measure_pos volume ⟨0, mem_ball_self one_pos⟩).trans_le
      (measure_mono (subset_univ _))
  rw [eLpNorm_const c (ENNReal.ofReal_pos.mpr hq0_pos).ne'
    (fun h ↦ by simp [h] at hvol_pos), mul_eq_zero] at hle
  rcases hle with hc0 | hpow0
  · exact hc (eNorm_eq_zero.mp hc0)
  · rw [ENNReal.rpow_eq_zero_iff, ENNReal.toReal_ofReal hq0_pos.le] at hpow0
    exact hpow0.elim (fun h ↦ hvol_pos.ne' h.1) (fun h ↦ (not_lt.mpr h.2.le) (by positivity))

/-- Coordinatewise subtraction a.e. for an `m`-linear Calderón–Zygmund operator on `L_c^∞(E)`. -/
theorem IsMultilinearCalderonZygmundOp.ae_eq_update_sub {T : (Fin m → E → ℂ) → E → ℂ}
    {K : PiLp 2 (fun _ : Fin m ↦ E) → ℂ} {A B : ℝ≥0} {ε₀ : ℝ} {q : Fin m → ℝ}
    (hT : IsMultilinearCalderonZygmundOp T K A B ε₀ q)
    {f : Fin m → E → ℂ} (j : Fin m) {g₁ g₂ : E → ℂ}
    (hf : ∀ k ≠ j, f k ∈ boundedCompactSupportSubmodule volume)
    (hg₁ : g₁ ∈ boundedCompactSupportSubmodule volume)
    (hg₂ : g₂ ∈ boundedCompactSupportSubmodule volume) :
    T (Function.update f j (g₁ - g₂)) =ᵐ[volume]
      T (Function.update f j g₁) - T (Function.update f j g₂) := by
  have hneg : T (Function.update f j (-g₂)) =ᵐ[volume] -T (Function.update f j g₂) := by
    simpa [neg_one_smul] using hT.2.2.2.2.2.1 f j (-1) g₂ hf hg₂
  filter_upwards [hT.2.2.2.2.1 f j g₁ (-g₂) hf hg₁ (Submodule.neg_mem _ hg₂), hneg] with x hx1 hx2
  simp [sub_eq_add_neg, hx1, hx2]

/-- Coordinatewise finite-sum expansion a.e. for an `m`-linear Calderón–Zygmund operator. -/
theorem IsMultilinearCalderonZygmundOp.ae_eq_update_sum {T : (Fin m → E → ℂ) → E → ℂ}
    {K : PiLp 2 (fun _ : Fin m ↦ E) → ℂ} {A B : ℝ≥0} {ε₀ : ℝ} {q : Fin m → ℝ}
    (hT : IsMultilinearCalderonZygmundOp T K A B ε₀ q)
    {ι : Type*} (s : Finset ι) {f : Fin m → E → ℂ} (j : Fin m)
    {g : ι → E → ℂ} (hf : ∀ k ≠ j, f k ∈ boundedCompactSupportSubmodule volume)
    (hg : ∀ i ∈ s, g i ∈ boundedCompactSupportSubmodule volume) :
    T (Function.update f j (∑ i ∈ s, g i)) =ᵐ[volume]
      fun x ↦ ∑ i ∈ s, T (Function.update f j (g i)) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      filter_upwards [hT.2.2.2.2.2.1 f j 0 0 hf (Submodule.zero_mem _)] with x hx
      simpa using hx
  | @insert a s ha ih =>
      have hgs : ∀ i ∈ s, g i ∈ boundedCompactSupportSubmodule volume :=
        fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
      have hadd := hT.2.2.2.2.1 f j (g a) (∑ i ∈ s, g i) hf (hg a (Finset.mem_insert_self a s))
        (Submodule.sum_mem _ hgs)
      rw [Finset.sum_insert ha]
      filter_upwards [hadd, ih hgs] with x hx1 hx2
      rw [hx1, Pi.add_apply, hx2, Finset.sum_insert ha]

/-- Simultaneous coordinatewise scalar homogeneity a.e. for an `m`-linear Calderón–Zygmund
operator. -/
theorem IsMultilinearCalderonZygmundOp.ae_eq_smul_prod {T : (Fin m → E → ℂ) → E → ℂ}
    {K : PiLp 2 (fun _ : Fin m ↦ E) → ℂ} {A B : ℝ≥0} {ε₀ : ℝ} {q : Fin m → ℝ}
    (hT : IsMultilinearCalderonZygmundOp T K A B ε₀ q)
    (c : Fin m → ℂ) {g : Fin m → E → ℂ}
    (hg : ∀ j, g j ∈ boundedCompactSupportSubmodule volume) :
    T (fun j ↦ c j • g j) =ᵐ[volume] (∏ j : Fin m, c j) • T g := by
  suffices h : ∀ s : Finset (Fin m),
      T (fun j ↦ if j ∈ s then c j • g j else g j) =ᵐ[volume] (∏ j ∈ s, c j) • T g by
    simpa using h Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      let u : Fin m → E → ℂ := fun j ↦ if j ∈ s then c j • g j else g j
      have hu : ∀ k ≠ a, u k ∈ boundedCompactSupportSubmodule volume := fun k _ ↦ by
        dsimp [u]; split_ifs; exacts [Submodule.smul_mem _ _ (hg k), hg k]
      have hupd1 : (fun j ↦ if j ∈ insert a s then c j • g j else g j) =
          Function.update u a (c a • g a) := by
        ext j x; by_cases hj : j = a <;> simp [u, hj]
      have hupd2 : Function.update u a (g a) = u := by
        ext j x; by_cases hj : j = a <;> simp [u, hj, ha]
      rw [hupd1]
      filter_upwards [hT.2.2.2.2.2.1 u a (c a) (g a) hu (hg a), ih] with x hx1 hx2
      rw [hx1, hupd2, Pi.smul_apply, hx2, Pi.smul_apply, Finset.prod_insert ha, mul_smul]
      rfl

/-- Multilinear `2^m`-term Boolean expansion `T(g₁ + g₂) =ᵐ ∑_{σ : Fin m → Bool} T(g_σ)`. -/
theorem IsMultilinearCalderonZygmundOp.ae_eq_sum_bool {T : (Fin m → E → ℂ) → E → ℂ}
    {K : PiLp 2 (fun _ : Fin m ↦ E) → ℂ} {A B : ℝ≥0} {ε₀ : ℝ} {q : Fin m → ℝ}
    (hT : IsMultilinearCalderonZygmundOp T K A B ε₀ q)
    {g₁ g₂ : Fin m → E → ℂ}
    (hg₁ : ∀ j, g₁ j ∈ boundedCompactSupportSubmodule volume)
    (hg₂ : ∀ j, g₂ j ∈ boundedCompactSupportSubmodule volume) :
    T (fun j ↦ g₁ j + g₂ j) =ᵐ[volume]
      fun x ↦ ∑ σ : Fin m → Bool, T (fun j ↦ if σ j then g₁ j else g₂ j) x := by
  suffices h : ∀ (k : ℕ), k ≤ m → ∀ (w : Fin m → E → ℂ),
      (∀ j : Fin m, k ≤ j.1 → w j ∈ boundedCompactSupportSubmodule volume) →
      T (fun j ↦ if j.1 < k then g₁ j + g₂ j else w j) =ᵐ[volume]
        fun x ↦ ∑ σ : Fin k → Bool,
          T (fun j ↦ if hj : j.1 < k then (if σ ⟨j.1, hj⟩ then g₁ j else g₂ j) else w j) x by
    filter_upwards [h m le_rfl (fun _ ↦ 0) (fun j hj ↦ absurd j.2 (not_lt.mpr hj))] with x hx
    simpa [Fin.is_lt] using hx
  intro k; induction k with
  | zero => intro _ w _; simp
  | succ k ih =>
      intro hkm w hw
      let a : Fin m := ⟨k, hkm⟩
      let u : Fin m → E → ℂ := fun j ↦ if j.1 < k + 1 then g₁ j + g₂ j else w j
      have hu : ∀ j ≠ a, u j ∈ boundedCompactSupportSubmodule volume := fun j _ ↦ by
        dsimp [u]; split_ifs with hj
        · exact Submodule.add_mem _ (hg₁ j) (hg₂ j)
        · exact hw j (not_lt.mp hj)
      have h_lhs : u = Function.update u a (g₁ a + g₂ a) := by
        ext j x; by_cases hj : j = a <;> simp [u, a, hj]
      have h_u1 : Function.update u a (g₁ a) =
          fun j ↦ if j.1 < k then g₁ j + g₂ j else Function.update w a (g₁ a) j := by
        ext j x; by_cases hj : j = a
        · subst hj; simp [u, a]
        · have hne : j.1 ≠ k := Fin.val_ne_of_ne hj
          have hiff : j.1 ≤ k ↔ j.1 < k := by omega
          simp [u, hj, hiff]
      have h_u2 : Function.update u a (g₂ a) =
          fun j ↦ if j.1 < k then g₁ j + g₂ j else Function.update w a (g₂ a) j := by
        ext j x; by_cases hj : j = a
        · subst hj; simp [u, a]
        · have hne : j.1 ≠ k := Fin.val_ne_of_ne hj
          have hiff : j.1 ≤ k ↔ j.1 < k := by omega
          simp [u, hj, hiff]
      have hw1 : ∀ j : Fin m, k ≤ j.1 →
          Function.update w a (g₁ a) j ∈ boundedCompactSupportSubmodule volume := fun j hj ↦ by
        by_cases hja : j = a
        · subst hja; simpa using hg₁ a
        · simpa [hja] using hw j (Nat.succ_le_of_lt (lt_of_le_of_ne hj (Fin.val_ne_of_ne hja).symm))
      have hw2 : ∀ j : Fin m, k ≤ j.1 →
          Function.update w a (g₂ a) j ∈ boundedCompactSupportSubmodule volume := fun j hj ↦ by
        by_cases hja : j = a
        · subst hja; simpa using hg₂ a
        · simpa [hja] using hw j (Nat.succ_le_of_lt (lt_of_le_of_ne hj (Fin.val_ne_of_ne hja).symm))
      change T u =ᵐ[volume] _
      rw [h_lhs]
      filter_upwards [hT.2.2.2.2.1 u a (g₁ a) (g₂ a) hu (hg₁ a) (hg₂ a),
        ih (Nat.le_of_succ_le hkm) _ hw1, ih (Nat.le_of_succ_le hkm) _ hw2] with x hx hx1 hx2
      rw [hx, Pi.add_apply, h_u1, h_u2, hx1, hx2,
        ← Equiv.sum_comp (Fin.snocEquiv fun _ : Fin (k + 1) ↦ Bool), Fintype.sum_prod_type,
        Fintype.sum_bool]
      have hterm : ∀ (b : Bool) (σ : Fin k → Bool),
          T (fun j ↦ if hj : j.1 < k then
            (if σ ⟨j.1, hj⟩ then g₁ j else g₂ j)
            else Function.update w a (if b then g₁ a else g₂ a) j) x =
          T (fun j ↦ if hj : j.1 < k + 1 then
            (if (Fin.snocEquiv fun _ : Fin (k + 1) ↦ Bool) (b, σ) ⟨j.1, hj⟩ then g₁ j else g₂ j)
            else w j) x := fun b σ ↦ by
        congr 2; ext j y
        change (if hj : j.1 < k then (if σ ⟨j.1, hj⟩ then g₁ j else g₂ j)
          else Function.update w a (if b then g₁ a else g₂ a) j) y =
          (if hj : j.1 < k + 1 then
            (if Fin.snoc (α := fun _ : Fin (k + 1) ↦ Bool) σ b ⟨j.1, hj⟩ then g₁ j else g₂ j)
            else w j) y
        by_cases hja : j = a
        · subst hja
          have hk1 : ¬ k < k := lt_irrefl k
          have hk2 : k < k + 1 := Nat.lt_succ_self k
          have hsnoc : Fin.snoc (α := fun _ : Fin (k + 1) ↦ Bool) σ b (Fin.last k) = b :=
            Fin.snoc_last (α := fun _ : Fin (k + 1) ↦ Bool) b σ
          rw [dite_eq_right_of_eq_false (eq_false hk1), dite_eq_left_of_eq_true (eq_true hk2),
            show (⟨k, hk2⟩ : Fin (k + 1)) = Fin.last k from rfl, hsnoc, Function.update_self]
        · have hne : j.1 ≠ k := Fin.val_ne_of_ne hja
          by_cases hjk : j.1 < k
          · have hlt : j.1 < k + 1 := Nat.lt_succ_of_lt hjk
            have hsnoc : Fin.snoc (α := fun _ : Fin (k + 1) ↦ Bool) σ b
                (Fin.castSucc ⟨j.1, hjk⟩) = σ ⟨j.1, hjk⟩ :=
              Fin.snoc_castSucc (α := fun _ : Fin (k + 1) ↦ Bool) b σ ⟨j.1, hjk⟩
            rw [dite_eq_left_of_eq_true (eq_true hjk), dite_eq_left_of_eq_true (eq_true hlt),
              show (⟨j.1, hlt⟩ : Fin (k + 1)) = Fin.castSucc ⟨j.1, hjk⟩ from rfl, hsnoc]
          · have hnlt : ¬ j.1 < k + 1 := by omega
            rw [dite_eq_right_of_eq_false (eq_false hjk), dite_eq_right_of_eq_false (eq_false hnlt),
              Function.update_of_ne hja]
      congr 1
      · exact Finset.sum_congr rfl fun σ _ ↦ hterm true σ
      · exact Finset.sum_congr rfl fun σ _ ↦ hterm false σ

end TruncatedAndOp

end MeasureTheory
