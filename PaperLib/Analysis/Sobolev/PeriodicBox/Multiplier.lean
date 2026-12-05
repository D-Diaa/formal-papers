module

public import PaperLib.Analysis.Sobolev.PeriodicBox.PeriodicCalculus
public import PaperLib.Analysis.Sobolev.PeriodicBox.Embedding
public import PaperLib.Analysis.Sobolev.PeriodicBox.Schrodinger
public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.PhiSeries

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Periodic Fourier Multipliers, Derivative Calculus Extensions, and Spectral `φ`-Operators

Diagonal Fourier multiplier calculus on `PeriodicBoxSobolev L s` (`PeriodicBox.Basic`,
`PeriodicBox.Embedding`, `PeriodicBox.Schrodinger`, and `PeriodicBox.partialDeriv` from
`PeriodicCalculus`): general bounded symbols (`multiplierCLM`), conjugation, Schrödinger, and
pointwise classical differentiability (`hasDerivAt_eval_coord`) for coordinate partial derivatives,
fractional negative Laplacian (`fracNegLaplacian`, `absGrad`, and `splitSobolevNorm` equivalence),
and spectral `NumericalAnalysis.phiSeries` operators (`phiDelta1`, `phiDelta2`, `phiAbsGrad1`,
`tauPhiAbsGrad1`) with Bochner `intervalIntegral` identities for `schrodinger`.

## Main declarations

* Multipliers & derivative extensions: `PeriodicBox.multiplierCLM`,
  `PeriodicBox.norm_multiplierCLM_le`, `PeriodicBox.opNorm_multiplierCLM_le`,
  `PeriodicBox.conj_partialDeriv`, `PeriodicBox.schrodinger_partialDeriv`,
  `PeriodicBox.hasDerivAt_eval_coord`.
* Fractional Laplacian & split norm: `PeriodicBox.fracNegLaplacian`, `PeriodicBox.absGrad`,
  `PeriodicBox.splitSobolevNorm`, `PeriodicBox.hasSum_splitSobolevNorm_sq`,
  `PeriodicBox.le_splitSobolevNorm`, `PeriodicBox.splitSobolevNorm_le`.
* Spectral `φ`-operators & benchmarks: `PeriodicBox.phiSeries_one_mul_I_eq_integral`,
  `PeriodicBox.phiSeries_two_mul_I_eq_integral`, `PeriodicBox.phiDelta1`, `PeriodicBox.phiDelta2`,
  `PeriodicBox.integral_schrodinger_eq_phiDelta1`,
  `PeriodicBox.integral_mul_schrodinger_eq_phiDelta2`,
  `PeriodicBox.integral_mul_schrodinger_sub_eq_phiDelta2`,
  `PeriodicBox.integral_mul_schrodinger_eq_phiDelta1_sub_phiDelta2`, `PeriodicBox.phiAbsGrad1`,
  `PeriodicBox.tauPhiAbsGrad1`, `PeriodicBox.norm_tauPhiAbsGrad1_le`,
  `PeriodicBox.norm_sub_phiAbsGrad1_le`, `PeriodicBox.partialDeriv_single_ne_zero`,
  `PeriodicBox.splitSobolevNorm_lt_norm_single`,
  `PeriodicBox.integral_mul_schrodinger_ne_phiDelta2`,
  `PeriodicBox.exists_norm_tauPhiAbsGrad1_gt_naive_bound`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology PaperLib.PeriodicBox
open scoped ENNReal InnerProductSpace NNReal

namespace PeriodicBox

/-! ### 1. General Diagonal Fourier Multipliers -/

section DiagonalMultiplier

variable {d : ℕ}

private theorem memℓp_multiplier {L : Fin d → ℝ} {s t : ℝ} {m : (Fin d → ℤ) → ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hm : ∀ k, ‖m k‖ * normWeight L t k ≤ C * normWeight L s k)
    (u : PeriodicBoxSobolev L s) : Memℓp (fun k ↦ normWeight L t k • (m k * u.coeff k)) 2 := by
  refine (u.memℓp.const_smul C).mono' fun k ↦ ?_
  rw [Pi.smul_apply, norm_smul, norm_smul, norm_smul, norm_mul,
    Real.norm_of_nonneg (normWeight_nonneg L t k), Real.norm_of_nonneg (normWeight_nonneg L s k),
    Real.norm_of_nonneg hC]
  exact (by ring : normWeight L t k * (‖m k‖ * ‖u.coeff k‖) =
      (‖m k‖ * normWeight L t k) * ‖u.coeff k‖).trans_le
    ((mul_le_mul_of_nonneg_right (hm k) (norm_nonneg _)).trans_eq (by ring))

private theorem norm_multiplier_aux_le {L : Fin d → ℝ} {s t : ℝ} {m : (Fin d → ℤ) → ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hm : ∀ k, ‖m k‖ * normWeight L t k ≤ C * normWeight L s k)
    (u : PeriodicBoxSobolev L s) :
    ‖(⟨fun k ↦ m k * u.coeff k, memℓp_multiplier hC hm u⟩ : PeriodicBoxSobolev L t)‖ ≤ C * ‖u‖ := by
  let v : PeriodicBoxSobolev L t := ⟨fun k ↦ m k * u.coeff k, memℓp_multiplier hC hm u⟩
  have hsq : ‖v‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun k ↦ ?_) (hasSum_norm_sq v) ((hasSum_norm_sq u).mul_left (C ^ 2))
    change boxVol L * (1 + freqSq L k) ^ t * ‖m k * u.coeff k‖ ^ 2 ≤
      C ^ 2 * (boxVol L * (1 + freqSq L k) ^ s * ‖u.coeff k‖ ^ 2)
    rw [← normWeight_sq, ← normWeight_sq, norm_mul]
    have h2 := pow_le_pow_left₀
      (mul_nonneg (mul_nonneg (norm_nonneg _) (normWeight_nonneg L t k)) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (hm k) (norm_nonneg (u.coeff k))) 2
    linarith [show ((‖m k‖ * normWeight L t k) * ‖u.coeff k‖) ^ 2 =
        normWeight L t k ^ 2 * (‖m k‖ * ‖u.coeff k‖) ^ 2 by ring,
      show ((C * normWeight L s k) * ‖u.coeff k‖) ^ 2 =
        C ^ 2 * (normWeight L s k ^ 2 * ‖u.coeff k‖ ^ 2) by ring]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)) two_ne_zero).1 hsq

/-- Continuous diagonal Fourier multiplier operator `T_m : Hˢ(Ω) →L[ℂ] Hᵗ(Ω)` associated to a
symbol `m : (Fin d → ℤ) → ℂ` satisfying `‖m k‖ * normWeight L t k ≤ C * normWeight L s k` (`0 ≤ C`),
acting on mode `k` via `(T_m u).coeff k = m k * u.coeff k`. -/
def multiplierCLM (L : Fin d → ℝ) (s t : ℝ) (m : (Fin d → ℤ) → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hm : ∀ k, ‖m k‖ * normWeight L t k ≤ C * normWeight L s k) :
    PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L t :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun k ↦ m k * u.coeff k, memℓp_multiplier hC hm u⟩
      map_add' := fun u v ↦ by ext k; exact _root_.mul_add (m k) (u.coeff k) (v.coeff k)
      map_smul' := fun c u ↦ by ext k; exact mul_left_comm (m k) c (u.coeff k) }
    C (norm_multiplier_aux_le hC hm)

theorem multiplierCLM_def (L : Fin d → ℝ) (s t : ℝ) (m : (Fin d → ℤ) → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hm : ∀ k, ‖m k‖ * normWeight L t k ≤ C * normWeight L s k) (u : PeriodicBoxSobolev L s) :
    (multiplierCLM L s t m C hC hm u).coeff = fun k ↦ m k * u.coeff k := by rfl

@[simp, grind =] theorem multiplierCLM_coeff (L : Fin d → ℝ) (s t : ℝ) (m : (Fin d → ℤ) → ℂ)
    (C : ℝ) (hC : 0 ≤ C) (hm : ∀ k, ‖m k‖ * normWeight L t k ≤ C * normWeight L s k)
    (u : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    (multiplierCLM L s t m C hC hm u).coeff k = m k * u.coeff k := by rfl

/-- Sobolev norm bound `‖T_m u‖_{Hᵗ} ≤ C * ‖u‖_{Hˢ}` for `multiplierCLM`. -/
theorem norm_multiplierCLM_le (L : Fin d → ℝ) (s t : ℝ) (m : (Fin d → ℤ) → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hm : ∀ k, ‖m k‖ * normWeight L t k ≤ C * normWeight L s k) (u : PeriodicBoxSobolev L s) :
    ‖multiplierCLM L s t m C hC hm u‖ ≤ C * ‖u‖ := norm_multiplier_aux_le hC hm u

/-- Operator norm bound `‖T_m‖ ≤ C` for `multiplierCLM`. -/
theorem opNorm_multiplierCLM_le (L : Fin d → ℝ) (s t : ℝ) (m : (Fin d → ℤ) → ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hm : ∀ k, ‖m k‖ * normWeight L t k ≤ C * normWeight L s k) :
    ‖multiplierCLM L s t m C hC hm‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC (norm_multiplierCLM_le L s t m C hC hm)

/-- Diagonal Fourier multipliers with the same symbol `m` commute with canonical inclusions. -/
theorem inclusion_multiplierCLM (L : Fin d → ℝ) {s s' t t' : ℝ} (hs : s' ≤ s) (ht : t' ≤ t)
    (m : (Fin d → ℤ) → ℂ) (C C' : ℝ) (hC : 0 ≤ C) (hC' : 0 ≤ C')
    (hm : ∀ k, ‖m k‖ * normWeight L t k ≤ C * normWeight L s k)
    (hm' : ∀ k, ‖m k‖ * normWeight L t' k ≤ C' * normWeight L s' k) (u : PeriodicBoxSobolev L s) :
    inclusion ht (multiplierCLM L s t m C hC hm u) =
      multiplierCLM L s' t' m C' hC' hm' (inclusion hs u) := by ext k; simp

/-- Every diagonal Fourier multiplier commutes with the free Schrödinger group `schrodinger`. -/
theorem schrodinger_multiplierCLM (L : Fin d → ℝ) (s t τ : ℝ) (m : (Fin d → ℤ) → ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hm : ∀ k, ‖m k‖ * normWeight L t k ≤ C * normWeight L s k)
    (u : PeriodicBoxSobolev L s) :
    schrodinger L t τ (multiplierCLM L s t m C hC hm u) =
      multiplierCLM L s t m C hC hm (schrodinger L s τ u) := by ext k; simp [mul_left_comm]

end DiagonalMultiplier

/-! ### 2. Coordinate Partial Derivative Extensions (`conj`, `schrodinger`, `eval`) -/

section PartialDeriv

variable {d : ℕ}

private theorem normWeight_add_one (L : Fin d → ℝ) (s : ℝ) (k : Fin d → ℤ) :
    normWeight L (s + 1) k = Real.sqrt (1 + freqSq L k) * normWeight L s k := by
  rw [normWeight_def, normWeight_def, sobolevWeight_add, sobolevWeight_def L 1 k,
    ← Real.sqrt_eq_rpow]; ring

/-- Coordinate partial differentiation commutes with conjugation: `conj (∂_j u) = ∂_j (conj u)`. -/
theorem conj_partialDeriv (L : Fin d → ℝ) (j : Fin d) (s : ℝ) (u : PeriodicBoxSobolev L (s + 1)) :
    conj (partialDeriv L j s u) = partialDeriv L j s (conj u) := by ext k; simp [freq_neg]

/-- The free Schrödinger group `schrodinger` commutes with `partialDeriv`. -/
theorem schrodinger_partialDeriv (L : Fin d → ℝ) (j : Fin d) (s t : ℝ)
    (u : PeriodicBoxSobolev L (s + 1)) : schrodinger L s t (partialDeriv L j s u) =
      partialDeriv L j s (schrodinger L (s + 1) t u) := by ext k; simp [mul_left_comm]

private theorem hasDerivAt_boxChar_coord (a b : Fin d → ℝ) (k : Fin d → ℤ) (x : Fin d → ℝ)
    (j : Fin d) (ξ : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ boxChar a b k (Function.update x j τ))
      (Complex.I * (freq (fun i ↦ b i - a i) k j : ℂ) *
        boxChar a b k (Function.update x j ξ)) ξ := by
  let L := fun i ↦ b i - a i
  let c₀ : ℝ := ∑ i ∈ Finset.univ.erase j, freq L k i * (x i - a i)
  have hsum_eq (τ : ℝ) : (∑ i : Fin d, freq L k i * (Function.update x j τ i - a i)) =
      freq L k j * (τ - a j) + c₀ := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    exact congrArg (freq L k j * (τ - a j) + ·) <| Finset.sum_congr rfl fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hreal : HasDerivAt (fun τ : ℝ ↦ freq L k j * (τ - a j) + c₀) (freq L k j) ξ := by
    simpa using (((hasDerivAt_id ξ).sub_const (a j)).const_mul (freq L k j)).add_const c₀
  have hlin : HasDerivAt (fun τ : ℝ ↦ Complex.I * ((freq L k j * (τ - a j) + c₀ : ℝ) : ℂ))
      (Complex.I * (freq L k j : ℂ)) ξ := by
    simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt ξ hreal).const_mul Complex.I
  have heq : (fun τ : ℝ ↦ boxChar a b k (Function.update x j τ)) =
      fun τ : ℝ ↦ Complex.exp (Complex.I * ((freq L k j * (τ - a j) + c₀ : ℝ) : ℂ)) := by
    ext τ; rw [boxChar_def, hsum_eq τ]
  rw [heq]; exact hlin.cexp.congr_deriv (by rw [← congrFun heq ξ, _root_.mul_comm])

/-- **Classical coordinate partial differentiability**: for `s > d / 2` and `u ∈ H^{s+1}(Ω)`,
`eval a b u` is classically partially differentiable in `x j` with derivative
`eval a b (partialDeriv (b - a) j s u) x`. -/
theorem hasDerivAt_eval_coord (a b : Fin d → ℝ) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u : PeriodicBoxSobolev (fun i ↦ b i - a i) (s + 1)) (x : Fin d → ℝ) (j : Fin d) :
    HasDerivAt (fun ξ : ℝ ↦ eval a b u (Function.update x j ξ))
      (eval a b (partialDeriv (fun i ↦ b i - a i) j s u) x) (x j) := by
  let L := fun i ↦ b i - a i
  let g : (Fin d → ℤ) → ℝ → ℂ := fun k ξ ↦ u.coeff k * boxChar a b k (Function.update x j ξ)
  let g' : (Fin d → ℤ) → ℝ → ℂ := fun k ξ ↦
    (partialDeriv L j s u).coeff k * boxChar a b k (Function.update x j ξ)
  have hg (k : Fin d → ℤ) (ξ : ℝ) : HasDerivAt (g k) (g' k ξ) ξ :=
    ((hasDerivAt_boxChar_coord a b k x j ξ).const_mul (u.coeff k)).congr_deriv
      (by simp only [g', L, partialDeriv_coeff]; ring)
  have hg0 : Summable fun k : Fin d → ℤ ↦ g k (x j) := by
    simpa only [g, Function.update_eq_self] using
      (hasSum_eval a b (by linarith : (d : ℝ) / 2 < s + 1) u x).summable
  simpa only [g, g', L, Function.update_eq_self, ← eval_def] using
    hasDerivAt_tsum (summable_norm_coeff hs (partialDeriv L j s u)) hg
      (fun k ξ ↦ by simp [g']) hg0 (x j)

end PartialDeriv

/-! ### 3. Fractional Negative Laplacian `(-Δ)^{r/2}`, `|∇|`, and Split Sobolev Norm -/

section FractionalLaplacian

variable {d : ℕ}

private theorem fracNegLaplacian_symbol_bound (L : Fin d → ℝ) {s t r : ℝ} (hr : 0 ≤ r)
    (hst : t + r ≤ s) (k : Fin d → ℤ) :
    ‖(((freqSq L k) ^ (r / 2) : ℝ) : ℂ)‖ * normWeight L t k ≤ 1 * normWeight L s k := by
  rw [one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (freqSq_nonneg L k) _)]
  have hle1 : (freqSq L k) ^ (r / 2) ≤ sobolevWeight L r k := by
    rw [sobolevWeight_def]
    exact Real.rpow_le_rpow (freqSq_nonneg L k) (by linarith [freqSq_nonneg L k]) (by linarith)
  have hle2 : sobolevWeight L r k * normWeight L t k = normWeight L (t + r) k := by
    rw [normWeight_def, normWeight_def, sobolevWeight_add]; ring
  exact (mul_le_mul_of_nonneg_right hle1 (normWeight_nonneg L t k)).trans
    (hle2.trans_le (normWeight_le_of_le L hst k))

/-- The fractional negative Laplacian `(-Δ)^{r/2} : Hˢ(Ω) →L[ℂ] Hᵗ(Ω)` for `0 ≤ r` and `t + r ≤ s`,
multiplying Fourier mode `k` by `(freqSq L k) ^ (r / 2)`. -/
def fracNegLaplacian (L : Fin d → ℝ) {s t r : ℝ} (hr : 0 ≤ r) (hst : t + r ≤ s) :
    PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L t :=
  multiplierCLM L s t (fun k ↦ (((freqSq L k) ^ (r / 2) : ℝ) : ℂ)) 1 zero_le_one
    (fracNegLaplacian_symbol_bound L hr hst)

theorem fracNegLaplacian_def (L : Fin d → ℝ) {s t r : ℝ} (hr : 0 ≤ r) (hst : t + r ≤ s)
    (u : PeriodicBoxSobolev L s) : (fracNegLaplacian L hr hst u).coeff =
      fun k ↦ (((freqSq L k) ^ (r / 2) : ℝ) : ℂ) * u.coeff k := by rfl

@[simp, grind =] theorem fracNegLaplacian_coeff (L : Fin d → ℝ) {s t r : ℝ} (hr : 0 ≤ r)
    (hst : t + r ≤ s) (u : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    (fracNegLaplacian L hr hst u).coeff k = (((freqSq L k) ^ (r / 2) : ℝ) : ℂ) * u.coeff k := by rfl

/-- The fractional negative Laplacian `(-Δ)^{r/2} : Hˢ → Hᵗ` (`t + r ≤ s`) is a contraction. -/
theorem norm_fracNegLaplacian_le (L : Fin d → ℝ) {s t r : ℝ} (hr : 0 ≤ r) (hst : t + r ≤ s)
    (u : PeriodicBoxSobolev L s) : ‖fracNegLaplacian L hr hst u‖ ≤ ‖u‖ :=
  (norm_multiplierCLM_le L s t _ 1 zero_le_one (fracNegLaplacian_symbol_bound L hr hst) u).trans_eq
    (one_mul ‖u‖)

/-- `fracNegLaplacian` commutes with complex conjugation `conj`. -/
theorem conj_fracNegLaplacian (L : Fin d → ℝ) {s t r : ℝ} (hr : 0 ≤ r) (hst : t + r ≤ s)
    (u : PeriodicBoxSobolev L s) :
    conj (fracNegLaplacian L hr hst u) = fracNegLaplacian L hr hst (conj u) := by ext k; simp

/-- At `r = 2`, `fracNegLaplacian` coincides with `negLaplacian`. -/
theorem negLaplacian_eq_fracNegLaplacian (L : Fin d → ℝ) (s : ℝ) :
    negLaplacian L s = fracNegLaplacian L zero_le_two (le_rfl : s + 2 ≤ s + 2) := by
  ext u k; simp only [negLaplacian_coeff, fracNegLaplacian_coeff]
  rw [div_self (two_ne_zero : (2 : ℝ) ≠ 0), Real.rpow_one]

private theorem absGrad_symbol_bound (L : Fin d → ℝ) (s : ℝ) (k : Fin d → ℤ) :
    ‖(Real.sqrt (freqSq L k) : ℂ)‖ * normWeight L s k ≤ 1 * normWeight L (s + 1) k := by
  rw [one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), normWeight_add_one]
  exact mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one)) (normWeight_nonneg L s k)

/-- The first-order gradient-modulus multiplier `|∇| = (-Δ)^{1/2} : H^{s+1}(Ω) →L[ℂ] Hˢ(Ω)`,
multiplying Fourier mode `k` by `√(freqSq L k)`. -/
def absGrad (L : Fin d → ℝ) (s : ℝ) :
    PeriodicBoxSobolev L (s + 1) →L[ℂ] PeriodicBoxSobolev L s :=
  multiplierCLM L (s + 1) s (fun k ↦ (Real.sqrt (freqSq L k) : ℂ)) 1 zero_le_one
    (absGrad_symbol_bound L s)

theorem absGrad_def (L : Fin d → ℝ) (s : ℝ) (u : PeriodicBoxSobolev L (s + 1)) :
    (absGrad L s u).coeff = fun k ↦ (Real.sqrt (freqSq L k) : ℂ) * u.coeff k := by rfl

@[simp, grind =] theorem absGrad_coeff (L : Fin d → ℝ) (s : ℝ) (u : PeriodicBoxSobolev L (s + 1))
    (k : Fin d → ℤ) : (absGrad L s u).coeff k = (Real.sqrt (freqSq L k) : ℂ) * u.coeff k := by rfl

/-- `absGrad` equals `fracNegLaplacian` at exponent `r = 1`. -/
theorem absGrad_eq_fracNegLaplacian (L : Fin d → ℝ) (s : ℝ) :
    absGrad L s = fracNegLaplacian L zero_le_one (le_rfl : s + 1 ≤ s + 1) := by
  ext u k; simp only [absGrad_coeff, fracNegLaplacian_coeff, Real.sqrt_eq_rpow]

/-- `absGrad L s : H^{s+1} → Hˢ` is a contraction. -/
theorem norm_absGrad_le (L : Fin d → ℝ) (s : ℝ) (u : PeriodicBoxSobolev L (s + 1)) :
    ‖absGrad L s u‖ ≤ ‖u‖ :=
  (norm_multiplierCLM_le L (s + 1) s _ 1 zero_le_one (absGrad_symbol_bound L s) u).trans_eq
    (one_mul ‖u‖)

/-- `absGrad` commutes with complex conjugation `conj`. -/
theorem conj_absGrad (L : Fin d → ℝ) (s : ℝ) (u : PeriodicBoxSobolev L (s + 1)) :
    conj (absGrad L s u) = absGrad L s (conj u) := by ext k; simp

/-- Canonical Sobolev inclusions commute with `absGrad`. -/
theorem inclusion_absGrad (L : Fin d → ℝ) {t s : ℝ} (h : t ≤ s) (u : PeriodicBoxSobolev L (s + 1)) :
    inclusion h (absGrad L s u) = absGrad L t (inclusion (by linarith : t + 1 ≤ s + 1) u) := by
  ext k; simp

/-- The free Schrödinger group `schrodinger` commutes with `absGrad`. -/
theorem schrodinger_absGrad (L : Fin d → ℝ) (s t : ℝ) (u : PeriodicBoxSobolev L (s + 1)) :
    schrodinger L s t (absGrad L s u) = absGrad L s (schrodinger L (s + 1) t u) := by
  ext k; simp [mul_left_comm]

/-- The split (homogeneous-plus-`L²`) Sobolev norm
`√(‖u‖_{H⁰}² + ‖(-Δ)^{r/2} u‖_{H⁰}²)` on `PeriodicBoxSobolev L r` for `0 ≤ r`. -/
def splitSobolevNorm (L : Fin d → ℝ) {r : ℝ} (hr : 0 ≤ r) (u : PeriodicBoxSobolev L r) : ℝ :=
  Real.sqrt (‖inclusion hr u‖ ^ 2 + ‖fracNegLaplacian L hr (by linarith : 0 + r ≤ r) u‖ ^ 2)

theorem splitSobolevNorm_def (L : Fin d → ℝ) {r : ℝ} (hr : 0 ≤ r) (u : PeriodicBoxSobolev L r) :
    splitSobolevNorm L hr u = Real.sqrt (‖inclusion hr u‖ ^ 2 +
      ‖fracNegLaplacian L hr (by linarith : 0 + r ≤ r) u‖ ^ 2) := by rfl

@[simp, grind =] theorem splitSobolevNorm_zero (L : Fin d → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    splitSobolevNorm L hr 0 = 0 := by simp [splitSobolevNorm_def]

/-- `splitSobolevNorm L hr u` is nonnegative. -/
theorem splitSobolevNorm_nonneg (L : Fin d → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (u : PeriodicBoxSobolev L r) : 0 ≤ splitSobolevNorm L hr u := Real.sqrt_nonneg _

/-- Parseval series representation of `splitSobolevNorm L hr u ^ 2`. -/
theorem hasSum_splitSobolevNorm_sq (L : Fin d → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (u : PeriodicBoxSobolev L r) :
    HasSum (fun k ↦ boxVol L * (1 + (freqSq L k) ^ r) * ‖u.coeff k‖ ^ 2)
      (splitSobolevNorm L hr u ^ 2) := by
  rw [splitSobolevNorm_def, Real.sq_sqrt (by positivity)]
  convert (hasSum_norm_sq (inclusion hr u)).add
    (hasSum_norm_sq (fracNegLaplacian L hr (by linarith : 0 + r ≤ r) u)) using 2 with k
  simp only [Real.rpow_zero, mul_one, inclusion_coeff, fracNegLaplacian_coeff, norm_mul,
    Complex.norm_real]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (freqSq_nonneg L k) _), mul_pow,
    ← Real.rpow_natCast ((freqSq L k) ^ (r / 2)) 2, ← Real.rpow_mul (freqSq_nonneg L k),
    show r / 2 * (2 : ℕ) = r by push_cast; ring]; ring

private theorem rpow_min_mul_one_add_rpow_le {r x : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) :
    ((2 : ℝ) ^ min (0 : ℝ) ((1 - r) / 2)) ^ 2 * (1 + x) ^ r ≤ 1 + x ^ r := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two,
    show min (0 : ℝ) ((1 - r) / 2) * (2 : ℕ) = 2 * min (0 : ℝ) ((1 - r) / 2) by push_cast; ring]
  rcases le_or_gt r 1 with hr1 | hr1
  · rw [min_eq_left (by linarith), MulZeroClass.mul_zero, Real.rpow_zero, one_mul]
    simpa only [Real.one_rpow] using Real.rpow_add_le_add_rpow zero_le_one hx hr hr1
  · rw [min_eq_right (by linarith), show 2 * ((1 - r) / 2) = 1 - r by ring]
    lift x to ℝ≥0 using hx
    have hreal : (1 + (x : ℝ)) ^ r ≤ (2 : ℝ) ^ (r - 1) * (1 + (x : ℝ) ^ r) := by
      simpa only [NNReal.coe_add, NNReal.coe_one, NNReal.coe_rpow, NNReal.coe_mul,
        NNReal.coe_ofNat, Real.one_rpow] using
        NNReal.coe_le_coe.2 (NNReal.rpow_add_le_mul_rpow_add_rpow 1 x hr1.le)
    refine (mul_le_mul_of_nonneg_left hreal (by positivity)).trans_eq ?_
    rw [← _root_.mul_assoc, ← Real.rpow_add two_pos, sub_add_sub_cancel, sub_self,
      Real.rpow_zero, one_mul]

/-- Sharp lower equivalence bound `2 ^ min 0 ((1 - r) / 2) * ‖u‖ ≤ splitSobolevNorm L hr u`. -/
theorem le_splitSobolevNorm (L : Fin d → ℝ) {r : ℝ} (hr : 0 ≤ r) (u : PeriodicBoxSobolev L r) :
    (2 : ℝ) ^ min (0 : ℝ) ((1 - r) / 2) * ‖u‖ ≤ splitSobolevNorm L hr u := by
  set c : ℝ := (2 : ℝ) ^ min (0 : ℝ) ((1 - r) / 2)
  have hsq : (c * ‖u‖) ^ 2 ≤ splitSobolevNorm L hr u ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun k ↦ ?_) ((hasSum_norm_sq u).mul_left (c ^ 2))
      (hasSum_splitSobolevNorm_sq L hr u)
    refine (by ring : c ^ 2 * (boxVol L * (1 + freqSq L k) ^ r * ‖u.coeff k‖ ^ 2) =
        boxVol L * (c ^ 2 * (1 + freqSq L k) ^ r) * ‖u.coeff k‖ ^ 2).trans_le ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (rpow_min_mul_one_add_rpow_le hr (freqSq_nonneg L k))
        (boxVol_pos L).le) (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (mul_nonneg (by positivity) (norm_nonneg _))
    (splitSobolevNorm_nonneg L hr u) two_ne_zero).1 hsq

/-- Sharp upper equivalence bound `splitSobolevNorm L hr u ≤ √2 * ‖u‖`. -/
theorem splitSobolevNorm_le (L : Fin d → ℝ) {r : ℝ} (hr : 0 ≤ r) (u : PeriodicBoxSobolev L r) :
    splitSobolevNorm L hr u ≤ Real.sqrt 2 * ‖u‖ := by
  have hsq : splitSobolevNorm L hr u ^ 2 ≤ (Real.sqrt 2 * ‖u‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    refine hasSum_le (fun k ↦ ?_) (hasSum_splitSobolevNorm_sq L hr u)
      ((hasSum_norm_sq u).mul_left 2)
    have h1 := Real.one_le_rpow (by linarith [freqSq_nonneg L k] : 1 ≤ 1 + freqSq L k) hr
    have h2 := Real.rpow_le_rpow (freqSq_nonneg L k) (by linarith : freqSq L k ≤ 1 + freqSq L k) hr
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith : 1 + (freqSq L k) ^ r ≤ 2 * (1 + freqSq L k) ^ r)
        (boxVol_pos L).le) (sq_nonneg _)).trans_eq (by ring)
  exact (pow_le_pow_iff_left₀ (splitSobolevNorm_nonneg L hr u)
    (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg _)) two_ne_zero).1 hsq

end FractionalLaplacian

/-! ### 4. Spectral `φ₁, φ₂` Multipliers and Oscillatory Integral Identities -/

section SpectralPhi

variable {d : ℕ}

/-- Oscillatory integral representation `phiSeries 1 (I * θ) = ∫ σ in 0..1, exp(I * (θ * σ))`. -/
theorem phiSeries_one_mul_I_eq_integral (θ : ℝ) :
    NumericalAnalysis.phiSeries 1 (Complex.I * (θ : ℂ)) =
      ∫ σ in (0 : ℝ)..1, Complex.exp (Complex.I * ((θ * σ : ℝ) : ℂ)) := by
  rw [NumericalAnalysis.phiSeries_succ_eq_integral_sub 0 (Complex.I * (θ : ℂ))]
  refine intervalIntegral.integral_congr fun σ _ ↦ ?_
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul,
    ← Complex.exp_eq_exp_ℂ, Complex.real_smul, Complex.ofReal_mul]; congr 1; ring

/-- Uniform bound `‖φ₁(iθ)‖ ≤ 1` along the imaginary axis (`θ : ℝ`). -/
theorem norm_phiSeries_one_mul_I_le (θ : ℝ) :
    ‖NumericalAnalysis.phiSeries 1 (Complex.I * (θ : ℂ))‖ ≤ 1 := by
  rw [phiSeries_one_mul_I_eq_integral θ]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
    (f := fun σ : ℝ ↦ Complex.exp (Complex.I * ((θ * σ : ℝ) : ℂ))) (a := 0) (b := 1)
    fun σ _ ↦ by rw [_root_.mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

/-- Oscillatory integral `phiSeries 2 (I * θ) = ∫ σ in 0..1, (1 - σ) * exp(I * (θ * σ))`. -/
theorem phiSeries_two_mul_I_eq_integral (θ : ℝ) :
    NumericalAnalysis.phiSeries 2 (Complex.I * (θ : ℂ)) =
      ∫ σ in (0 : ℝ)..1, ((1 - σ : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ * σ : ℝ) : ℂ)) := by
  rw [NumericalAnalysis.phiSeries_succ_eq_integral_sub 1 (Complex.I * (θ : ℂ))]
  refine intervalIntegral.integral_congr fun σ _ ↦ ?_
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, ← Complex.exp_eq_exp_ℂ,
    Complex.real_smul, Complex.ofReal_mul]; congr 2; ring

/-- Uniform bound `‖φ₂(iθ)‖ ≤ 1 / 2` along the imaginary axis (`θ : ℝ`). -/
theorem norm_phiSeries_two_mul_I_le (θ : ℝ) :
    ‖NumericalAnalysis.phiSeries 2 (Complex.I * (θ : ℂ))‖ ≤ 1 / 2 := by
  rw [phiSeries_two_mul_I_eq_integral θ]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  have hcongr : ∫ σ in (0 : ℝ)..1,
        ‖((1 - σ : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ * σ : ℝ) : ℂ))‖ =
      ∫ σ in (0 : ℝ)..1, (1 - σ) :=
    intervalIntegral.integral_congr fun σ hσ ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hσ
      rw [norm_mul, _root_.mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 hσ.2)]
  rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_const
    (continuous_id'.intervalIntegrable 0 1), intervalIntegral.integral_const, integral_id]
  norm_num

private theorem norm_exp_I_mul_ofReal_sub_one_le (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ ≤ |x| := by
  have hder (y : ℝ) : HasDerivAt (fun τ : ℝ ↦ Complex.exp (Complex.I * (τ : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (y : ℂ))) y := by
    simpa [_root_.mul_comm] using
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_id y)).const_mul Complex.I).cexp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := x)
    (fun y _ ↦ hder y) ((by fun_prop : Continuous _).intervalIntegrable 0 x)
  rw [Complex.ofReal_zero, MulZeroClass.mul_zero, Complex.exp_zero] at hftc; rw [← hftc]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
    (f := fun y : ℝ ↦ Complex.I * Complex.exp (Complex.I * (y : ℂ))) (a := 0) (b := x)
    fun y _ ↦ by rw [norm_mul, Complex.norm_I, one_mul, _root_.mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I]

/-- First-order consistency bound `‖1 - φ₁(iθ)‖ ≤ |θ|` for `θ : ℝ`. -/
theorem norm_one_sub_phiSeries_one_mul_I_le (θ : ℝ) :
    ‖(1 : ℂ) - NumericalAnalysis.phiSeries 1 (Complex.I * (θ : ℂ))‖ ≤ |θ| := by
  have hint : IntervalIntegrable
      (fun σ : ℝ ↦ Complex.exp (Complex.I * ((θ * σ : ℝ) : ℂ))) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  rw [phiSeries_one_mul_I_eq_integral θ]
  conv_lhs => rw [show (1 : ℂ) = ∫ _σ in (0 : ℝ)..1, (1 : ℂ) by simp]
  rw [← intervalIntegral.integral_sub intervalIntegrable_const hint]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (C := |θ|)
    (f := fun σ : ℝ ↦ (1 : ℂ) - Complex.exp (Complex.I * ((θ * σ : ℝ) : ℂ))) (a := 0) (b := 1)
    fun σ hσ ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hσ; rw [norm_sub_rev]
      exact (norm_exp_I_mul_ofReal_sub_one_le (θ * σ)).trans
        (by rw [abs_mul, abs_of_pos hσ.1]; exact mul_le_of_le_one_right (abs_nonneg θ) hσ.2)

private theorem self_symbol_bound {L : Fin d → ℝ} {s C : ℝ} {m : (Fin d → ℤ) → ℂ}
    (hm : ∀ k, ‖m k‖ ≤ C) (k : Fin d → ℤ) : ‖m k‖ * normWeight L s k ≤ C * normWeight L s k :=
  mul_le_mul_of_nonneg_right (hm k) (normWeight_nonneg L s k)

private theorem norm_phiDelta1_sym_le (L : Fin d → ℝ) (η : ℝ) (k : Fin d → ℤ) :
    ‖NumericalAnalysis.phiSeries 1 (-Complex.I * ((η * freqSq L k : ℝ) : ℂ))‖ ≤ 1 := by
  rw [show -Complex.I * ((η * freqSq L k : ℝ) : ℂ) =
      Complex.I * ((-(η * freqSq L k) : ℝ) : ℂ) by push_cast; ring]
  exact norm_phiSeries_one_mul_I_le _

/-- Spectral multiplier `φ₁(iηΔ)` on `PeriodicBoxSobolev L s`, multiplying mode `k` by
`phiSeries 1 (-I * (η * freqSq L k))`. -/
def phiDelta1 (L : Fin d → ℝ) (s : ℝ) (η : ℝ) :
    PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L s :=
  multiplierCLM L s s
    (fun k ↦ NumericalAnalysis.phiSeries 1 (-Complex.I * ((η * freqSq L k : ℝ) : ℂ)))
    1 zero_le_one (self_symbol_bound (norm_phiDelta1_sym_le L η))

theorem phiDelta1_def (L : Fin d → ℝ) (s η : ℝ) (u : PeriodicBoxSobolev L s) :
    (phiDelta1 L s η u).coeff = fun k ↦
      NumericalAnalysis.phiSeries 1 (-Complex.I * ((η * freqSq L k : ℝ) : ℂ)) * u.coeff k := by rfl

@[simp, grind =] theorem phiDelta1_coeff (L : Fin d → ℝ) (s η : ℝ) (u : PeriodicBoxSobolev L s)
    (k : Fin d → ℤ) : (phiDelta1 L s η u).coeff k =
      NumericalAnalysis.phiSeries 1 (-Complex.I * ((η * freqSq L k : ℝ) : ℂ)) * u.coeff k := by rfl

/-- Contraction bound `‖φ₁(iηΔ) u‖ ≤ ‖u‖` on `PeriodicBoxSobolev L s`. -/
theorem norm_phiDelta1_le (L : Fin d → ℝ) (s η : ℝ) (u : PeriodicBoxSobolev L s) :
    ‖phiDelta1 L s η u‖ ≤ ‖u‖ :=
  (norm_multiplierCLM_le L s s _ 1 zero_le_one
    (self_symbol_bound (norm_phiDelta1_sym_le L η)) u).trans_eq (one_mul ‖u‖)

/-- Canonical Sobolev inclusions commute with `phiDelta1`. -/
theorem inclusion_phiDelta1 (L : Fin d → ℝ) {t s : ℝ} (h : t ≤ s) (η : ℝ)
    (u : PeriodicBoxSobolev L s) :
    inclusion h (phiDelta1 L s η u) = phiDelta1 L t η (inclusion h u) := by ext k; simp

/-- The free Schrödinger group `schrodinger` commutes with `phiDelta1`. -/
theorem schrodinger_phiDelta1 (L : Fin d → ℝ) (s τ η : ℝ) (u : PeriodicBoxSobolev L s) :
    schrodinger L s τ (phiDelta1 L s η u) = phiDelta1 L s η (schrodinger L s τ u) := by
  ext k; simp [mul_left_comm]

/-- Coordinate partial derivatives commute with `phiDelta1`. -/
theorem partialDeriv_phiDelta1 (L : Fin d → ℝ) (j : Fin d) (s η : ℝ)
    (u : PeriodicBoxSobolev L (s + 1)) :
    partialDeriv L j s (phiDelta1 L (s + 1) η u) = phiDelta1 L s η (partialDeriv L j s u) := by
  ext k; simp [mul_left_comm]

private theorem norm_phiDelta2_sym_le (L : Fin d → ℝ) (η : ℝ) (k : Fin d → ℤ) :
    ‖NumericalAnalysis.phiSeries 2 (-Complex.I * ((η * freqSq L k : ℝ) : ℂ))‖ ≤ 1 / 2 := by
  rw [show -Complex.I * ((η * freqSq L k : ℝ) : ℂ) =
      Complex.I * ((-(η * freqSq L k) : ℝ) : ℂ) by push_cast; ring]
  exact norm_phiSeries_two_mul_I_le _

/-- Spectral multiplier `φ₂(iηΔ)` on `PeriodicBoxSobolev L s`, multiplying mode `k` by
`phiSeries 2 (-I * (η * freqSq L k))`. -/
def phiDelta2 (L : Fin d → ℝ) (s : ℝ) (η : ℝ) :
    PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L s :=
  multiplierCLM L s s
    (fun k ↦ NumericalAnalysis.phiSeries 2 (-Complex.I * ((η * freqSq L k : ℝ) : ℂ)))
    (1 / 2) (by norm_num) (self_symbol_bound (norm_phiDelta2_sym_le L η))

theorem phiDelta2_def (L : Fin d → ℝ) (s η : ℝ) (u : PeriodicBoxSobolev L s) :
    (phiDelta2 L s η u).coeff = fun k ↦
      NumericalAnalysis.phiSeries 2 (-Complex.I * ((η * freqSq L k : ℝ) : ℂ)) * u.coeff k := by rfl

@[simp, grind =] theorem phiDelta2_coeff (L : Fin d → ℝ) (s η : ℝ) (u : PeriodicBoxSobolev L s)
    (k : Fin d → ℤ) : (phiDelta2 L s η u).coeff k =
      NumericalAnalysis.phiSeries 2 (-Complex.I * ((η * freqSq L k : ℝ) : ℂ)) * u.coeff k := by rfl

/-- Sharp operator bound `‖φ₂(iηΔ) u‖ ≤ (1 / 2) * ‖u‖` on `PeriodicBoxSobolev L s`. -/
theorem norm_phiDelta2_le (L : Fin d → ℝ) (s η : ℝ) (u : PeriodicBoxSobolev L s) :
    ‖phiDelta2 L s η u‖ ≤ (1 / 2) * ‖u‖ :=
  norm_multiplierCLM_le L s s _ (1 / 2) (by norm_num)
    (self_symbol_bound (norm_phiDelta2_sym_le L η)) u

/-- Canonical Sobolev inclusions commute with `phiDelta2`. -/
theorem inclusion_phiDelta2 (L : Fin d → ℝ) {t s : ℝ} (h : t ≤ s) (η : ℝ)
    (u : PeriodicBoxSobolev L s) :
    inclusion h (phiDelta2 L s η u) = phiDelta2 L t η (inclusion h u) := by ext k; simp

/-- The free Schrödinger group `schrodinger` commutes with `phiDelta2`. -/
theorem schrodinger_phiDelta2 (L : Fin d → ℝ) (s τ η : ℝ) (u : PeriodicBoxSobolev L s) :
    schrodinger L s τ (phiDelta2 L s η u) = phiDelta2 L s η (schrodinger L s τ u) := by
  ext k; simp [mul_left_comm]

/-- Coordinate partial derivatives commute with `phiDelta2`. -/
theorem partialDeriv_phiDelta2 (L : Fin d → ℝ) (j : Fin d) (s η : ℝ)
    (u : PeriodicBoxSobolev L (s + 1)) :
    partialDeriv L j s (phiDelta2 L (s + 1) η u) = phiDelta2 L s η (partialDeriv L j s u) := by
  ext k; simp [mul_left_comm]

private theorem integral_zero_to_tau_eq {τ : ℝ} (hτ : τ ≠ 0) (f : ℝ → ℂ) :
    ∫ ζ in (0 : ℝ)..τ, f ζ = (τ : ℂ) * ∫ σ in (0 : ℝ)..1, f (τ * σ) := by
  have hcomp := intervalIntegral.integral_comp_mul_left f (a := (0 : ℝ)) (b := (1 : ℝ)) hτ
  simp only [MulZeroClass.mul_zero, mul_one, Complex.real_smul, Complex.ofReal_inv] at hcomp
  rw [← mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hτ) (∫ ζ in (0 : ℝ)..τ, f ζ), ← hcomp]

/-- **First oscillatory Bochner integral identity**:
`∫ ζ in 0..τ, schrodinger L s (c * ζ) u = (τ : ℂ) • phiDelta1 L s (c * τ) u` for all `c τ : ℝ`. -/
theorem integral_schrodinger_eq_phiDelta1 (L : Fin d → ℝ) (s c τ : ℝ)
    (u : PeriodicBoxSobolev L s) :
    ∫ ζ in (0 : ℝ)..τ, schrodinger L s (c * ζ) u = (τ : ℂ) • phiDelta1 L s (c * τ) u := by
  rcases eq_or_ne τ 0 with rfl | hτ
  · simp
  have hint : IntervalIntegrable (fun ζ : ℝ ↦ schrodinger L s (c * ζ) u) volume 0 τ :=
    ((continuous_schrodinger_apply u).comp (continuous_const.mul continuous_id)).intervalIntegrable
      0 τ
  ext k; rw [← coeffCLM_apply L s k, ← (coeffCLM L s k).intervalIntegral_comp_comm hint]
  simp only [coeffCLM_apply, schrodinger_coeff, smul_coeff, phiDelta1_coeff]
  rw [intervalIntegral.integral_mul_const, integral_zero_to_tau_eq hτ,
    show -Complex.I * ((c * τ * freqSq L k : ℝ) : ℂ) =
      Complex.I * ((-(c * τ * freqSq L k) : ℝ) : ℂ) by push_cast; ring,
    phiSeries_one_mul_I_eq_integral, _root_.mul_assoc]
  congr 2; refine intervalIntegral.integral_congr fun σ _ ↦ ?_
  rw [schrodingerPhase_def]; congr 1; push_cast; ring

/-- **Second oscillatory Bochner integral identity** (`τ - ζ` weight):
`∫ ζ in 0..τ, ((τ - ζ : ℝ) : ℂ) • schrodinger L s (c * ζ) u =`
`((τ ^ 2 : ℝ) : ℂ) • phiDelta2 L s (c * τ) u`. -/
theorem integral_mul_schrodinger_eq_phiDelta2 (L : Fin d → ℝ) (s c τ : ℝ)
    (u : PeriodicBoxSobolev L s) :
    ∫ ζ in (0 : ℝ)..τ, ((τ - ζ : ℝ) : ℂ) • schrodinger L s (c * ζ) u =
      ((τ ^ 2 : ℝ) : ℂ) • phiDelta2 L s (c * τ) u := by
  rcases eq_or_ne τ 0 with rfl | hτ
  · simp
  have hint : IntervalIntegrable
      (fun ζ : ℝ ↦ ((τ - ζ : ℝ) : ℂ) • schrodinger L s (c * ζ) u) volume 0 τ :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul
      ((continuous_schrodinger_apply u).comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 τ
  ext k; rw [← coeffCLM_apply L s k, ← (coeffCLM L s k).intervalIntegral_comp_comm hint]
  simp only [coeffCLM_apply, smul_coeff, schrodinger_coeff, phiDelta2_coeff, ← _root_.mul_assoc]
  rw [intervalIntegral.integral_mul_const, integral_zero_to_tau_eq hτ]
  have hpull : ∫ σ in (0 : ℝ)..1, ((τ - τ * σ : ℝ) : ℂ) * schrodingerPhase L (c * (τ * σ)) k =
      (τ : ℂ) * ∫ σ in (0 : ℝ)..1,
        ((1 - σ : ℝ) : ℂ) * Complex.exp (Complex.I * (((-(c * τ * freqSq L k)) * σ : ℝ) : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun σ _ ↦ ?_
    rw [schrodingerPhase_def, show -Complex.I * ((c * (τ * σ) * freqSq L k : ℝ) : ℂ) =
      Complex.I * (((-(c * τ * freqSq L k)) * σ : ℝ) : ℂ) by push_cast; ring]; push_cast; ring
  rw [hpull, show -Complex.I * ((c * τ * freqSq L k : ℝ) : ℂ) =
      Complex.I * ((-(c * τ * freqSq L k) : ℝ) : ℂ) by push_cast; ring,
    phiSeries_two_mul_I_eq_integral]; push_cast; ring

/-- **Duhamel-kernel form of the second oscillatory integral identity**:
`∫ ζ in 0..τ, (ζ : ℂ) • schrodinger L s (c * (τ - ζ)) u =`
`((τ ^ 2 : ℝ) : ℂ) • phiDelta2 L s (c * τ) u`. -/
theorem integral_mul_schrodinger_sub_eq_phiDelta2 (L : Fin d → ℝ) (s c τ : ℝ)
    (u : PeriodicBoxSobolev L s) :
    ∫ ζ in (0 : ℝ)..τ, (ζ : ℂ) • schrodinger L s (c * (τ - ζ)) u =
      ((τ ^ 2 : ℝ) : ℂ) • phiDelta2 L s (c * τ) u := by
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun ζ : ℝ ↦ ((τ - ζ : ℝ) : ℂ) • schrodinger L s (c * ζ) u) τ (a := (0 : ℝ)) (b := τ)
  simp only [sub_self, sub_zero, sub_sub_cancel] at hsub
  exact hsub.trans (integral_mul_schrodinger_eq_phiDelta2 L s c τ u)

/-- **Unshifted `ζ`-weighted oscillatory Bochner integral identity**:
`∫ ζ in 0..τ, (ζ : ℂ) • schrodinger L s (c * ζ) u =`
`((τ ^ 2 : ℝ) : ℂ) • (phiDelta1 L s (c * τ) u - phiDelta2 L s (c * τ) u)`. -/
theorem integral_mul_schrodinger_eq_phiDelta1_sub_phiDelta2 (L : Fin d → ℝ) (s c τ : ℝ)
    (u : PeriodicBoxSobolev L s) :
    ∫ ζ in (0 : ℝ)..τ, (ζ : ℂ) • schrodinger L s (c * ζ) u =
      ((τ ^ 2 : ℝ) : ℂ) • (phiDelta1 L s (c * τ) u - phiDelta2 L s (c * τ) u) := by
  have hint1 : IntervalIntegrable (fun ζ : ℝ ↦ (τ : ℂ) • schrodinger L s (c * ζ) u) volume 0 τ :=
    (((continuous_schrodinger_apply u).comp (continuous_const.mul continuous_id)).const_smul
      (τ : ℂ)).intervalIntegrable 0 τ
  have hint2 : IntervalIntegrable
      (fun ζ : ℝ ↦ ((τ - ζ : ℝ) : ℂ) • schrodinger L s (c * ζ) u) volume 0 τ :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul
      ((continuous_schrodinger_apply u).comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 τ
  have heq : (fun ζ : ℝ ↦ (ζ : ℂ) • schrodinger L s (c * ζ) u) = fun ζ ↦
      (τ : ℂ) • schrodinger L s (c * ζ) u - ((τ - ζ : ℝ) : ℂ) • schrodinger L s (c * ζ) u := by
    ext ζ k; simp only [smul_coeff, sub_coeff, Complex.ofReal_sub]; ring
  rw [heq, intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_smul,
    integral_schrodinger_eq_phiDelta1, integral_mul_schrodinger_eq_phiDelta2,
    smul_sub, smul_smul, Complex.ofReal_pow, sq]

/-- Spectral multiplier `φ₁(iη|∇|)` on `PeriodicBoxSobolev L s`, multiplying mode `k` by
`phiSeries 1 (I * (η * √(freqSq L k)))`. -/
def phiAbsGrad1 (L : Fin d → ℝ) (s : ℝ) (η : ℝ) :
    PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L s :=
  multiplierCLM L s s
    (fun k ↦ NumericalAnalysis.phiSeries 1 (Complex.I * ((η * Real.sqrt (freqSq L k) : ℝ) : ℂ)))
    1 zero_le_one (self_symbol_bound fun _ ↦ norm_phiSeries_one_mul_I_le _)

theorem phiAbsGrad1_def (L : Fin d → ℝ) (s η : ℝ) (u : PeriodicBoxSobolev L s) :
    (phiAbsGrad1 L s η u).coeff = fun k ↦ NumericalAnalysis.phiSeries 1
      (Complex.I * ((η * Real.sqrt (freqSq L k) : ℝ) : ℂ)) * u.coeff k := by rfl

@[simp, grind =] theorem phiAbsGrad1_coeff (L : Fin d → ℝ) (s η : ℝ) (u : PeriodicBoxSobolev L s)
    (k : Fin d → ℤ) : (phiAbsGrad1 L s η u).coeff k = NumericalAnalysis.phiSeries 1
      (Complex.I * ((η * Real.sqrt (freqSq L k) : ℝ) : ℂ)) * u.coeff k := by rfl

/-- Contraction bound `‖φ₁(iη|∇|) u‖ ≤ ‖u‖` on `PeriodicBoxSobolev L s`. -/
theorem norm_phiAbsGrad1_le (L : Fin d → ℝ) (s η : ℝ) (u : PeriodicBoxSobolev L s) :
    ‖phiAbsGrad1 L s η u‖ ≤ ‖u‖ :=
  (norm_multiplierCLM_le L s s _ 1 zero_le_one
    (self_symbol_bound fun _ ↦ norm_phiSeries_one_mul_I_le _) u).trans_eq (one_mul ‖u‖)

/-- Canonical Sobolev inclusions commute with `phiAbsGrad1`. -/
theorem inclusion_phiAbsGrad1 (L : Fin d → ℝ) {t s : ℝ} (h : t ≤ s) (η : ℝ)
    (u : PeriodicBoxSobolev L s) :
    inclusion h (phiAbsGrad1 L s η u) = phiAbsGrad1 L t η (inclusion h u) := by ext k; simp

/-- The free Schrödinger group `schrodinger` commutes with `phiAbsGrad1`. -/
theorem schrodinger_phiAbsGrad1 (L : Fin d → ℝ) (s τ η : ℝ) (u : PeriodicBoxSobolev L s) :
    schrodinger L s τ (phiAbsGrad1 L s η u) = phiAbsGrad1 L s η (schrodinger L s τ u) := by
  ext k; simp [mul_left_comm]

/-- Coordinate partial derivatives commute with `phiAbsGrad1`. -/
theorem partialDeriv_phiAbsGrad1 (L : Fin d → ℝ) (j : Fin d) (s η : ℝ)
    (u : PeriodicBoxSobolev L (s + 1)) :
    partialDeriv L j s (phiAbsGrad1 L (s + 1) η u) =
      phiAbsGrad1 L s η (partialDeriv L j s u) := by ext k; simp [mul_left_comm]

private theorem two_pi_div_maxLen_sq_le_freqSq (L : Fin d → ℝ) {k : Fin d → ℤ} (hk : k ≠ 0) :
    0 < maxLen L ∧ (2 * Real.pi / maxLen L) ^ 2 ≤ freqSq L k := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hk
  have hLmax : 0 < maxLen L := (safeLen_pos (L j)).trans_le (le_maxLen L j)
  have hkj : (1 : ℝ) ≤ |(k j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
  have hfreq : 2 * Real.pi / maxLen L ≤ |freq L k j| := by
    rw [freq_def, abs_div, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos,
      abs_of_pos (safeLen_pos (L j)), show 2 * Real.pi / maxLen L = (2 * Real.pi * 1) / maxLen L by
        ring]
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left hkj (by positivity : (0 : ℝ) ≤ 2 * Real.pi))
      (safeLen_pos (L j)) (le_maxLen L j)
  refine ⟨hLmax, (pow_le_pow_left₀ (by positivity) hfreq 2).trans ?_⟩
  rw [sq_abs, freqSq_def]; exact Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)

private theorem mul_phiSeries_one_mul_I_eq {τ μ : ℝ} (hτ : τ ≠ 0) (hμ : μ ≠ 0) :
    (τ : ℂ) * NumericalAnalysis.phiSeries 1 (Complex.I * ((τ * μ : ℝ) : ℂ)) =
      (Complex.exp (Complex.I * ((τ * μ : ℝ) : ℂ)) - 1) / (Complex.I * (μ : ℂ)) := by
  have hz : Complex.I * ((τ * μ : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 (mul_ne_zero hτ hμ))
  rw [NumericalAnalysis.phiSeries_succ_eq_div 0 hz, NumericalAnalysis.phiSeries_zero,
    ← Complex.exp_eq_exp_ℂ, Nat.factorial_zero, Nat.cast_one, inv_one]
  have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτ
  have hμC : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hμ
  have hIC : Complex.I ≠ 0 := Complex.I_ne_zero
  push_cast; field_simp

private theorem tauPhiAbsGrad1_symbol_bound (L : Fin d → ℝ) (s τ : ℝ) (k : Fin d → ℤ) :
    ‖(τ : ℂ) * NumericalAnalysis.phiSeries 1
        (Complex.I * ((τ * Real.sqrt (freqSq L k) : ℝ) : ℂ))‖ * normWeight L s k ≤
      max |τ| (2 * Real.sqrt (1 + (maxLen L / (2 * Real.pi)) ^ 2)) * normWeight L (s - 1) k := by
  have hw : normWeight L s k = Real.sqrt (1 + freqSq L k) * normWeight L (s - 1) k := by
    simpa only [sub_add_cancel] using normWeight_add_one L (s - 1) k
  rw [hw, ← _root_.mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ (normWeight_nonneg L (s - 1) k)
  rcases eq_or_ne k 0 with rfl | hk; · simp
  rcases eq_or_ne τ 0 with rfl | hτ; · simp
  obtain ⟨hLmax, hfreqSq⟩ := two_pi_div_maxLen_sq_le_freqSq L hk
  set μ : ℝ := Real.sqrt (freqSq L k)
  have hbase_pos : 0 < 2 * Real.pi / maxLen L := by positivity
  have hμ_pos : 0 < μ := Real.sqrt_pos.2 ((pow_pos hbase_pos 2).trans_le hfreqSq)
  have hμ_sq : μ ^ 2 = freqSq L k := Real.sq_sqrt (freqSq_nonneg L k)
  have hnorm_le : ‖(τ : ℂ) * NumericalAnalysis.phiSeries 1
      (Complex.I * ((τ * μ : ℝ) : ℂ))‖ ≤ 2 / μ := by
    rw [mul_phiSeries_one_mul_I_eq hτ hμ_pos.ne', norm_div, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg hμ_pos.le]
    refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans_eq ?_) hμ_pos.le
    rw [_root_.mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
  refine le_trans ?_ (le_max_right |τ| _)
  calc ‖(τ : ℂ) * NumericalAnalysis.phiSeries 1 (Complex.I * ((τ * μ : ℝ) : ℂ))‖ *
        Real.sqrt (1 + freqSq L k)
      ≤ (2 / μ) * Real.sqrt (1 + μ ^ 2) := by
        rw [hμ_sq]; exact mul_le_mul_of_nonneg_right hnorm_le (Real.sqrt_nonneg _)
    _ = 2 * Real.sqrt ((1 + μ ^ 2) / μ ^ 2) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_sq hμ_pos.le]; ring
    _ = 2 * Real.sqrt (1 + 1 / μ ^ 2) := by congr 2; field_simp [hμ_pos.ne']; ring
    _ ≤ 2 * Real.sqrt (1 + (maxLen L / (2 * Real.pi)) ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (add_le_add_right ?_ 1)) zero_le_two
        rw [hμ_sq]; exact (one_div_le_one_div_of_le (pow_pos hbase_pos 2) hfreqSq).trans_eq
          (by field_simp [hLmax.ne', Real.pi_pos.ne'])

/-- One-derivative smoothing operator `τ φ₁(iτ|∇|) : H^{s-1}(Ω) →L[ℂ] Hˢ(Ω)`, multiplying mode `k`
by `(τ : ℂ) * phiSeries 1 (I * (τ * √(freqSq L k)))`. -/
def tauPhiAbsGrad1 (L : Fin d → ℝ) (s : ℝ) (τ : ℝ) :
    PeriodicBoxSobolev L (s - 1) →L[ℂ] PeriodicBoxSobolev L s :=
  multiplierCLM L (s - 1) s
    (fun k ↦ (τ : ℂ) * NumericalAnalysis.phiSeries 1
      (Complex.I * ((τ * Real.sqrt (freqSq L k) : ℝ) : ℂ)))
    (max |τ| (2 * Real.sqrt (1 + (maxLen L / (2 * Real.pi)) ^ 2)))
    ((abs_nonneg τ).trans (le_max_left _ _)) (tauPhiAbsGrad1_symbol_bound L s τ)

theorem tauPhiAbsGrad1_def (L : Fin d → ℝ) (s τ : ℝ) (w : PeriodicBoxSobolev L (s - 1)) :
    (tauPhiAbsGrad1 L s τ w).coeff = fun k ↦ (τ : ℂ) * NumericalAnalysis.phiSeries 1
      (Complex.I * ((τ * Real.sqrt (freqSq L k) : ℝ) : ℂ)) * w.coeff k := by rfl

@[simp, grind =] theorem tauPhiAbsGrad1_coeff (L : Fin d → ℝ) (s τ : ℝ)
    (w : PeriodicBoxSobolev L (s - 1)) (k : Fin d → ℤ) : (tauPhiAbsGrad1 L s τ w).coeff k =
      (τ : ℂ) * NumericalAnalysis.phiSeries 1
        (Complex.I * ((τ * Real.sqrt (freqSq L k) : ℝ) : ℂ)) * w.coeff k := by rfl

/-- Compatibility of `tauPhiAbsGrad1` with `phiAbsGrad1` upon including `Hˢ → H^{s-1}`. -/
theorem inclusion_tauPhiAbsGrad1 (L : Fin d → ℝ) (s τ : ℝ) (w : PeriodicBoxSobolev L (s - 1)) :
    inclusion (by linarith : s - 1 ≤ s) (tauPhiAbsGrad1 L s τ w) =
      (τ : ℂ) • phiAbsGrad1 L (s - 1) τ w := by ext k; simp [_root_.mul_assoc]

/-- Uniform `H^{s-1} → Hˢ` smoothing bound for `tauPhiAbsGrad1` whenever `|τ| ≤ τ₀`. -/
theorem norm_tauPhiAbsGrad1_le (L : Fin d → ℝ) (s : ℝ) {τ τ₀ : ℝ} (hτ : |τ| ≤ τ₀)
    (w : PeriodicBoxSobolev L (s - 1)) : ‖tauPhiAbsGrad1 L s τ w‖ ≤
      max τ₀ (2 * Real.sqrt (1 + (maxLen L / (2 * Real.pi)) ^ 2)) * ‖w‖ :=
  (norm_multiplierCLM_le L (s - 1) s _ _ _ (tauPhiAbsGrad1_symbol_bound L s τ) w).trans
    (mul_le_mul_of_nonneg_right (max_le_max_right _ hτ) (norm_nonneg w))

private theorem sub_phiAbsGrad1_symbol_bound (L : Fin d → ℝ) (s τ : ℝ) (k : Fin d → ℤ) :
    ‖(1 : ℂ) - NumericalAnalysis.phiSeries 1
        (Complex.I * ((τ * Real.sqrt (freqSq L k) : ℝ) : ℂ))‖ * normWeight L s k ≤
      |τ| * normWeight L (s + 1) k := by
  rw [normWeight_add_one, ← _root_.mul_assoc]
  refine mul_le_mul_of_nonneg_right ((norm_one_sub_phiSeries_one_mul_I_le _).trans ?_)
    (normWeight_nonneg L s k)
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one))
    (abs_nonneg τ)

/-- First-order consistency bound `‖(I - φ₁(iτ|∇|)) w‖_{Hˢ} ≤ |τ| * ‖w‖_{H^{s+1}}`. -/
theorem norm_sub_phiAbsGrad1_le (L : Fin d → ℝ) (s τ : ℝ) (w : PeriodicBoxSobolev L (s + 1)) :
    ‖inclusion (by linarith : s ≤ s + 1) w -
        phiAbsGrad1 L s τ (inclusion (by linarith : s ≤ s + 1) w)‖ ≤ |τ| * ‖w‖ := by
  have heq : inclusion (by linarith : s ≤ s + 1) w -
        phiAbsGrad1 L s τ (inclusion (by linarith : s ≤ s + 1) w) =
      multiplierCLM L (s + 1) s
        (fun k ↦ (1 : ℂ) - NumericalAnalysis.phiSeries 1
          (Complex.I * ((τ * Real.sqrt (freqSq L k) : ℝ) : ℂ)))
        |τ| (abs_nonneg τ) (sub_phiAbsGrad1_symbol_bound L s τ) w := by
    ext k; simp only [sub_coeff, inclusion_coeff, phiAbsGrad1_coeff, multiplierCLM_coeff]; ring
  rw [heq]; exact norm_multiplierCLM_le L (s + 1) s _ |τ| (abs_nonneg τ)
    (sub_phiAbsGrad1_symbol_bound L s τ) w
end SpectralPhi

/-! ### 5. Concrete Benchmarks and Sharpness Witnesses -/

section Benchmarks

variable {d : ℕ}

/-- Action of `partialDeriv` on a single-mode Fourier monomial `single`. -/
@[simp, grind =] theorem partialDeriv_single (L : Fin d → ℝ) (j : Fin d) (s : ℝ) (k : Fin d → ℤ)
    (c : ℂ) : partialDeriv L j s (single L (s + 1) k c) =
      single L s k (Complex.I * (freq L k j : ℂ) * c) := by
  ext m; simp only [partialDeriv_coeff, single_coeff]
  split_ifs with hm; · subst hm; rfl
  · simp

/-- Nonvanishing benchmark: on any box of dimension `d + 1 ≥ 1`, `partialDeriv` is nonzero on
`single L (s + 1) k c` whenever `k j ≠ 0` and `c ≠ 0`. -/
theorem partialDeriv_single_ne_zero (L : Fin (d + 1) → ℝ) (j : Fin (d + 1)) (s : ℝ)
    {k : Fin (d + 1) → ℤ} (hk : k j ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    partialDeriv L j s (single L (s + 1) k c) ≠ 0 := by
  intro h
  have hcoeff := congrArg (fun u : PeriodicBoxSobolev L s ↦ u.coeff k) h
  simp only [partialDeriv_coeff, single_coeff, ↓reduceIte, zero_coeff] at hcoeff
  have hfreq_ne : freq L k j ≠ 0 := by
    rw [freq_def]; exact div_ne_zero
      (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.2 hk))
      (safeLen_pos (L j)).ne'
  exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hfreq_ne)) hc hcoeff

/-- Strict inequality benchmark for `splitSobolevNorm` at `r = 2` on any nonzero mode `k ≠ 0` and
amplitude `c ≠ 0` in dimension `d + 1 ≥ 1`. -/
theorem splitSobolevNorm_lt_norm_single (L : Fin (d + 1) → ℝ) {k : Fin (d + 1) → ℤ} (hk : k ≠ 0)
    {c : ℂ} (hc : c ≠ 0) :
    splitSobolevNorm L zero_le_two (single L 2 k c) < ‖single L 2 k c‖ := by
  set u := single L 2 k c
  have hsplit_sq : splitSobolevNorm L zero_le_two u ^ 2 =
      boxVol L * (1 + (freqSq L k) ^ (2 : ℝ)) * ‖c‖ ^ 2 := by
    rw [← (hasSum_splitSobolevNorm_sq L zero_le_two u).tsum_eq,
      tsum_eq_single k fun m hm ↦ by simp [u, hm]]; simp [u]
  have hnorm_sq : ‖u‖ ^ 2 = boxVol L * (1 + freqSq L k) ^ (2 : ℝ) * ‖c‖ ^ 2 := by
    rw [norm_single, mul_pow, normWeight_sq]
  obtain ⟨_, hfreq_pos⟩ := two_pi_div_maxLen_sq_le_freqSq L hk
  have hf_pos : 0 < freqSq L k := (pow_pos (by positivity) 2).trans_le hfreq_pos
  have hlt : splitSobolevNorm L zero_le_two u ^ 2 < ‖u‖ ^ 2 := by
    rw [hsplit_sq, hnorm_sq, Real.rpow_two, Real.rpow_two]
    exact mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_left (by nlinarith : 1 + freqSq L k ^ 2 < (1 + freqSq L k) ^ 2)
        (boxVol_pos L)) (sq_pos_of_ne_zero (norm_ne_zero_iff.2 hc))
  nlinarith [splitSobolevNorm_nonneg L zero_le_two u, norm_nonneg u]

/-- Concrete 1D counterexample witnessing that `∫ ζ in 0..τ, (ζ : ℂ) • schrodinger L 0 (c * ζ) u`
is distinct from `τ² • phiDelta2 L 0 (c * τ) u` (at `L = 2π`, `c = -1`, `τ = π`, mode `k = 1`). -/
theorem integral_mul_schrodinger_ne_phiDelta2 :
    (∫ ζ in (0 : ℝ)..Real.pi, (ζ : ℂ) • schrodinger (fun _ : Fin 1 ↦ 2 * Real.pi) 0 ((-1) * ζ)
        (single (fun _ : Fin 1 ↦ 2 * Real.pi) 0 (fun _ ↦ 1) 1)) ≠
      ((Real.pi ^ 2 : ℝ) : ℂ) • phiDelta2 (fun _ : Fin 1 ↦ 2 * Real.pi) 0 ((-1) * Real.pi)
        (single (fun _ : Fin 1 ↦ 2 * Real.pi) 0 (fun _ ↦ 1) 1) := by
  set L : Fin 1 → ℝ := fun _ ↦ 2 * Real.pi
  set u : PeriodicBoxSobolev L 0 := single L 0 (fun _ ↦ 1) 1
  intro h
  rw [integral_mul_schrodinger_eq_phiDelta1_sub_phiDelta2] at h
  have hcoeff := congrArg (fun w : PeriodicBoxSobolev L 0 ↦ w.coeff (fun _ ↦ 1)) h
  simp only [smul_coeff, sub_coeff, phiDelta1_coeff, phiDelta2_coeff, u, single_coeff, ↓reduceIte,
    mul_one] at hcoeff
  have hfreq : freqSq L (fun _ ↦ 1) = 1 := by
    rw [freqSq_def, Fintype.sum_unique, freq_of_pos (by positivity : 0 < 2 * Real.pi)]; simp [L]
  rw [hfreq] at hcoeff
  have hsub := mul_left_cancel₀
    (Complex.ofReal_ne_zero.2 (pow_ne_zero 2 Real.pi_ne_zero) : ((Real.pi ^ 2 : ℝ) : ℂ) ≠ 0) hcoeff
  set z : ℂ := -Complex.I * (((-1) * Real.pi * 1 : ℝ) : ℂ)
  have hexp : Complex.exp z = -1 := by
    rw [show z = (Real.pi : ℂ) * Complex.I by dsimp only [z]; push_cast; ring, Complex.exp_pi_mul_I]
  have hm1 := NumericalAnalysis.mul_phiSeries_succ 0 z
  have hm2 := NumericalAnalysis.mul_phiSeries_succ 1 z
  simp only [NumericalAnalysis.phiSeries_zero, ← Complex.exp_eq_exp_ℂ, hexp,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul] at hm1 hm2
  have heq2 : z * NumericalAnalysis.phiSeries 1 z = 2 * (z * NumericalAnalysis.phiSeries 2 z) := by
    rw [show NumericalAnalysis.phiSeries 1 z = 2 * NumericalAnalysis.phiSeries 2 z by
      linear_combination hsub]; ring
  rw [hm1, hm2] at heq2
  have hphi1_zero : NumericalAnalysis.phiSeries 1 z = 0 := by linear_combination -heq2 / 2
  rw [hphi1_zero, MulZeroClass.mul_zero] at hm1; norm_num at hm1

/-- Concrete small-box sharpness witness (`L = π / 2`, `τ = τ₀ = π / 4`) showing that
`‖tauPhiAbsGrad1 L 0 τ w‖` strictly exceeds `max τ₀ (2 * √2 * maxLen L / (2 * π)) * ‖w‖`. -/
theorem exists_norm_tauPhiAbsGrad1_gt_naive_bound :
    ∃ (L : Fin 1 → ℝ) (τ τ₀ : ℝ) (w : PeriodicBoxSobolev L (0 - 1)),
      (∀ j, 0 < L j) ∧ 0 < τ₀ ∧ |τ| ≤ τ₀ ∧
        max τ₀ (2 * Real.sqrt 2 * maxLen L / (2 * Real.pi)) * ‖w‖ <
          ‖tauPhiAbsGrad1 L 0 τ w‖ := by
  let L : Fin 1 → ℝ := fun _ ↦ Real.pi / 2
  let k : Fin 1 → ℤ := fun _ ↦ 1
  let τ : ℝ := Real.pi / 4
  let w : PeriodicBoxSobolev L (0 - 1) := single L (0 - 1) k 1
  refine ⟨L, τ, τ, w, fun _ ↦ by positivity, by positivity, (abs_of_pos (by positivity)).le, ?_⟩
  have hmaxLen : maxLen L = Real.pi / 2 := by
    rw [maxLen_def, dite_eq_left zero_lt_one]
    refine le_antisymm (Finset.sup'_le _ _ fun _ _ ↦
      (safeLen_of_pos (by positivity : 0 < Real.pi / 2)).le) ?_
    have hmem := Finset.le_sup' (fun j : Fin 1 ↦ safeLen (L j)) (Finset.mem_univ 0)
    rwa [safeLen_of_pos (by positivity : 0 < L 0)] at hmem
  have hfreq : freqSq L k = 16 := by
    rw [freqSq_def, Fintype.sum_unique, freq_of_pos (by positivity : 0 < Real.pi / 2)]
    simp only [L, k, Int.cast_one, mul_one]; field_simp [Real.pi_pos.ne']; ring
  have hsqrt16 : Real.sqrt (freqSq L k) = 4 := by
    rw [hfreq, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hnorm_tw : normWeight L 0 k / 2 ≤ ‖tauPhiAbsGrad1 L 0 τ w‖ := by
    have h1 := norm_coeff_le (tauPhiAbsGrad1 L 0 τ w) k
    rw [tauPhiAbsGrad1_coeff, hsqrt16, show w.coeff k = 1 by simp [w], mul_one,
      mul_phiSeries_one_mul_I_eq (by positivity) (by norm_num),
      show Complex.I * ((τ * 4 : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I by dsimp [τ]; push_cast; ring,
      Complex.exp_pi_mul_I, norm_div, norm_mul, Complex.norm_I, one_mul] at h1
    norm_num at h1; linarith
  have hnorm_w : ‖w‖ = normWeight L 0 k / Real.sqrt 17 := by
    have hw_rel := normWeight_add_one L (0 - 1) k
    rw [sub_add_cancel, hfreq, show (1 : ℝ) + 16 = 17 by norm_num] at hw_rel
    rw [show ‖w‖ = normWeight L (0 - 1) k by simp [w], eq_div_iff (by positivity)]; linarith
  have hnaive_le_one : max τ (2 * Real.sqrt 2 * maxLen L / (2 * Real.pi)) ≤ 1 := by
    refine max_le (by dsimp [τ]; linarith [Real.pi_le_four]) ?_
    rw [hmaxLen, show 2 * Real.sqrt 2 * (Real.pi / 2) / (2 * Real.pi) = Real.sqrt 2 / 2 by
      field_simp [Real.pi_pos.ne']]
    have hsqrt2 : Real.sqrt 2 ≤ 2 :=
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2) ▸ Real.sqrt_le_sqrt (by norm_num)
    linarith
  have htwo_lt_sqrt17 : (2 : ℝ) < Real.sqrt 17 :=
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpos : 0 < normWeight L 0 k := normWeight_pos L 0 k
  rw [hnorm_w]
  exact ((mul_le_mul_of_nonneg_right hnaive_le_one (div_nonneg hpos.le (by positivity))).trans_lt
    ((one_mul _).trans_lt (div_lt_div_of_pos_left hpos two_pos htwo_lt_sqrt17))).trans_le hnorm_tw

end Benchmarks

end PeriodicBox
