module

public import PaperLib.Analysis.TorusSobolev.Operators
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay

/-!
# Complex Periodic Sobolev Spaces on Scaled Tori: Algebra, Embedding, and Exponential

This module develops the Sobolev embedding and Banach-algebra calculus on the complex periodic
Sobolev spaces `UnitAddTorus.TorusSobolev d L m` ($H^m(\mathbb{T}^d_L; \mathbb{C})$) in the
subcritical regularity regime $d < 2m$: arbitrary-dimension lattice summability of
$(1 + |2\pi k / L|^2)^{-m}$, the $\ell^1$ Fourier embedding and continuous embedding
`toCont : TorusSobolev d L m →L[ℂ] C(UnitAddTorus (Fin d), ℂ)`, complex conjugation `conj` and
constants `const`/`constOne` (all orders $m$), the Peetre frequency inequality, pointwise Banach
algebra multiplication `mul` with higher-order tame Moser-type estimates, complex-Ginzburg--Landau
power nonlinearities `powerNonlin`, the Sobolev exponential `exp` with continuity and directional
differentiation, and concrete non-vacuity witnesses on $\mathbb{T}^1_{2\pi}$.

## Main declarations

* `UnitAddTorus.summable_inv_one_add_periodicFreqSq_pow`,
  `UnitAddTorus.TorusSobolev.sobolevSupConst`,
  `UnitAddTorus.TorusSobolev.summable_norm_mFourierCoeff`,
  `UnitAddTorus.TorusSobolev.tsum_norm_mFourierCoeff_le`: lattice summability and $\ell^1$
  Fourier coefficient bound for $d < 2m$.
* `UnitAddTorus.TorusSobolev.toCont`, `UnitAddTorus.TorusSobolev.norm_toCont_le`,
  `UnitAddTorus.TorusSobolev.coeFn_toCont`, `UnitAddTorus.TorusSobolev.mFourierCoeff_toCont`,
  `UnitAddTorus.TorusSobolev.toCont_injective`, `UnitAddTorus.TorusSobolev.toCont_monomial`,
  `UnitAddTorus.TorusSobolev.toCont_toLower`: continuous embedding into
  $C(\mathbb{T}^d; \mathbb{C})$.
* `UnitAddTorus.TorusSobolev.conj`, `UnitAddTorus.TorusSobolev.coeFn_conj`,
  `UnitAddTorus.TorusSobolev.toCont_conj`, `UnitAddTorus.TorusSobolev.const`,
  `UnitAddTorus.TorusSobolev.constOne`: complex conjugation and constant functions.
* `UnitAddTorus.sqrt_one_add_periodicFreqSq_pow_add_le`,
  `UnitAddTorus.TorusSobolev.sobolevAlgConst`, `UnitAddTorus.TorusSobolev.mul`,
  `UnitAddTorus.TorusSobolev.norm_mul_le`, `UnitAddTorus.TorusSobolev.norm_mul_tame_le`,
  `UnitAddTorus.TorusSobolev.toCont_mul`, `UnitAddTorus.TorusSobolev.coeFn_mul`,
  `UnitAddTorus.TorusSobolev.mul_monomial_eq_mulCharSobolev`: Peetre inequality, algebra
  multiplication, and tame product estimates.
* `UnitAddTorus.TorusSobolev.absSq`, `UnitAddTorus.TorusSobolev.pow`,
  `UnitAddTorus.TorusSobolev.powerNonlin`, `UnitAddTorus.TorusSobolev.norm_powerNonlin_sub_le`,
  `UnitAddTorus.TorusSobolev.exp`, `UnitAddTorus.TorusSobolev.toCont_exp`,
  `UnitAddTorus.TorusSobolev.exp_add`, `UnitAddTorus.TorusSobolev.norm_exp_le`,
  `UnitAddTorus.TorusSobolev.continuous_exp`, `UnitAddTorus.TorusSobolev.hasDerivAt_exp_smul`:
  powers, locally Lipschitz power nonlinearities, and Sobolev exponential calculus.
* `UnitAddTorus.TorusSobolev.witness_sobolevAlgebra_two_pi_dim1`: concrete spectral and
  pointwise evaluation witnesses on $\mathbb{T}^1_{2\pi}$ for $m = 1$.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace UnitAddTorus

/-! ### 1. Lattice Summability and Peetre Frequency Inequality -/

section LatticeBounds

/-- Arbitrary-dimension Sobolev lattice summability: for `d < 2 * m` and `0 < L`,
`∑_{k ∈ ℤ^d} (1 + |2π k / L|²)^{-m} < ∞`. -/
theorem summable_inv_one_add_periodicFreqSq_pow {d m : ℕ} (hm : d < 2 * m) {L : ℝ}
    (hL : 0 < L) : Summable fun k : Fin d → ℤ ↦ ((1 + periodicFreqSq L k) ^ m)⁻¹ := by
  have hr : -(2 * m : ℝ) < -(Fintype.card (Fin d) : ℝ) := by
    rw [Fintype.card_fin]; linarith [show (d : ℝ) < (2 * m : ℝ) by exact_mod_cast hm]
  let c : ℝ := (2 * Real.pi / L) ^ 2
  have hc_pos : 0 < c := sq_pos_of_pos (div_pos (by positivity) hL)
  refine Summable.of_norm_bounded_eventually
    ((TauCeti.summable_pi_int_norm_rpow (d := Fin d) (-(2 * m : ℝ)) hr).mul_left (c ^ m)⁻¹) ?_
  filter_upwards [(Set.finite_singleton (0 : Fin d → ℤ)).compl_mem_cofinite] with k hk
  have hkn : 0 < ‖k‖ := norm_pos_iff.2 hk
  have hfreq : c * ‖k‖ ^ 2 ≤ 1 + periodicFreqSq L k :=
    (two_pi_div_sq_mul_norm_sq_le_periodicFreqSq L k).trans (by linarith)
  have hpow : c ^ m * ‖k‖ ^ (2 * m) ≤ (1 + periodicFreqSq L k) ^ m := by
    rw [pow_mul, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hfreq m
  rw [Real.norm_of_nonneg (inv_nonneg.2 (one_add_periodicFreqSq_pow_pos L m k).le),
    Real.rpow_neg hkn.le, show (2 : ℝ) * (m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, ← mul_inv]
  exact inv_anti₀ (mul_pos (pow_pos hc_pos m) (pow_pos hkn (2 * m)))
    (by simpa only [_root_.mul_comm (c ^ m)] using hpow)

/-- Peetre frequency weight inequality on `(Fin d → ℤ)`:
`√((1 + |2π(k₁ + k₂)/L|²)^r) ≤ 2^r (√((1 + |2π k₁/L|²)^r) + √((1 + |2π k₂/L|²)^r))`. -/
theorem sqrt_one_add_periodicFreqSq_pow_add_le {d : ℕ} (L : ℝ) (r : ℕ) (k₁ k₂ : Fin d → ℤ) :
    Real.sqrt ((1 + periodicFreqSq L (k₁ + k₂)) ^ r) ≤
      2 ^ r * (Real.sqrt ((1 + periodicFreqSq L k₁) ^ r) +
        Real.sqrt ((1 + periodicFreqSq L k₂) ^ r)) := by
  let a₁ : ℝ := 1 + periodicFreqSq L k₁
  let a₂ : ℝ := 1 + periodicFreqSq L k₂
  have ha₁ : 1 ≤ a₁ := one_le_one_add_periodicFreqSq L k₁
  have ha₂ : 1 ≤ a₂ := one_le_one_add_periodicFreqSq L k₂
  have hfreq : periodicFreqSq L (k₁ + k₂) ≤ 2 * periodicFreqSq L k₁ + 2 * periodicFreqSq L k₂ := by
    rw [periodicFreqSq_def, periodicFreqSq_def, periodicFreqSq_def, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Pi.add_apply, Int.cast_add]
    rw [show 2 * Real.pi * ((k₁ i : ℝ) + (k₂ i : ℝ)) / L =
      2 * Real.pi * (k₁ i : ℝ) / L + 2 * Real.pi * (k₂ i : ℝ) / L by ring]
    nlinarith [sq_nonneg (2 * Real.pi * (k₁ i : ℝ) / L - 2 * Real.pi * (k₂ i : ℝ) / L)]
  have hsum : 1 + periodicFreqSq L (k₁ + k₂) ≤ 4 * max a₁ a₂ := by
    have hm1 : a₁ ≤ max a₁ a₂ := le_max_left _ _; have hm2 : a₂ ≤ max a₁ a₂ := le_max_right _ _
    dsimp [a₁, a₂] at hm1 hm2; linarith
  have hmax : (max a₁ a₂) ^ r ≤ a₁ ^ r + a₂ ^ r := by
    rcases le_total a₁ a₂ with h | h
    · rw [max_eq_right h]; linarith [pow_nonneg (zero_le_one.trans ha₁) r]
    · rw [max_eq_left h]; linarith [pow_nonneg (zero_le_one.trans ha₂) r]
  have h4max : 4 ^ r * (max a₁ a₂) ^ r ≤ (2 ^ r) ^ 2 * (a₁ ^ r + a₂ ^ r) := by
    rw [show (4 : ℝ) ^ r = (2 ^ r) ^ 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, _root_.mul_comm 2 r, pow_mul]]
    exact mul_le_mul_of_nonneg_left hmax (by positivity)
  have hpow : (1 + periodicFreqSq L (k₁ + k₂)) ^ r ≤ (2 ^ r) ^ 2 * (a₁ ^ r + a₂ ^ r) :=
    (pow_le_pow_left₀ (by linarith [periodicFreqSq_nonneg L (k₁ + k₂)]) hsum r).trans <|
      (mul_pow 4 (max a₁ a₂) r).trans_le h4max
  refine (Real.sqrt_le_sqrt hpow).trans ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hx : 0 ≤ a₁ ^ r := pow_nonneg (zero_le_one.trans ha₁) r
  have hy : 0 ≤ a₂ ^ r := pow_nonneg (zero_le_one.trans ha₂) r
  nlinarith [Real.sqrt_nonneg (a₁ ^ r), Real.sqrt_nonneg (a₂ ^ r),
    Real.sqrt_nonneg (a₁ ^ r + a₂ ^ r), Real.sq_sqrt hx, Real.sq_sqrt hy,
    Real.sq_sqrt (add_nonneg hx hy)]

end LatticeBounds

namespace TorusSobolev

/-! ### 2. $\ell^1$ Fourier Embedding and Continuous Embedding `H^m ↪ C(𝕋^d; ℂ)` -/

section ContinuousEmbedding

/-- Sobolev supremum embedding constant
`C_sup(d, L, m) = (L^{-d} ∑_{k ∈ ℤ^d} (1 + |2π k / L|²)^{-m})^{1/2}`. -/
def sobolevSupConst (d : ℕ) (L : ℝ) (m : ℕ) : ℝ :=
  Real.sqrt ((L ^ d)⁻¹ * ∑' k : Fin d → ℤ, ((1 + periodicFreqSq L k) ^ m)⁻¹)

/-- Definitional unfolding of `sobolevSupConst`. -/
theorem sobolevSupConst_def (d : ℕ) (L : ℝ) (m : ℕ) :
    sobolevSupConst d L m =
      Real.sqrt ((L ^ d)⁻¹ * ∑' k : Fin d → ℤ, ((1 + periodicFreqSq L k) ^ m)⁻¹) := by rfl

/-- `sobolevSupConst d L m` is nonnegative. -/
theorem sobolevSupConst_nonneg (d : ℕ) (L : ℝ) (m : ℕ) : 0 ≤ sobolevSupConst d L m :=
  Real.sqrt_nonneg _

/-- `sobolevSupConst d L m` is strictly positive when `0 < L` and `d < 2 * m`. -/
theorem sobolevSupConst_pos {d m : ℕ} (hm : d < 2 * m) {L : ℝ} (hL : 0 < L) :
    0 < sobolevSupConst d L m := by
  rw [sobolevSupConst_def, Real.sqrt_pos]; refine mul_pos (inv_pos.2 (pow_pos hL d)) ?_
  have hle := (summable_inv_one_add_periodicFreqSq_pow hm hL).le_tsum 0 fun k _ ↦
    inv_nonneg.2 (one_add_periodicFreqSq_pow_pos L m k).le
  simp only [periodicFreqSq_zero, add_zero, one_pow, inv_one] at hle; linarith

/-- Squared `sobolevSupConst d L m` when `0 ≤ L`. -/
theorem sobolevSupConst_sq {d : ℕ} {L : ℝ} (hL : 0 ≤ L) (m : ℕ) :
    sobolevSupConst d L m ^ 2 =
      (L ^ d)⁻¹ * ∑' k : Fin d → ℤ, ((1 + periodicFreqSq L k) ^ m)⁻¹ :=
  Real.sq_sqrt (mul_nonneg (inv_nonneg.2 (pow_nonneg hL d))
    (tsum_nonneg fun k ↦ inv_nonneg.2 (one_add_periodicFreqSq_pow_pos L m k).le))

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {m : ℕ}

private theorem summable_and_tsum_norm_mFourierCoeff_le (hm : d < 2 * m) (u : TorusSobolev d L m) :
    (Summable fun k : Fin d → ℤ ↦ ‖mFourierCoeff u.val k‖) ∧
      ∑' k : Fin d → ℤ, ‖mFourierCoeff u.val k‖ ≤ sobolevSupConst d L m * ‖u‖ := by
  let f : (Fin d → ℤ) → ℝ := fun k ↦ Real.sqrt ((L ^ d)⁻¹ * ((1 + periodicFreqSq L k) ^ m)⁻¹)
  let g : (Fin d → ℤ) → ℝ := fun k ↦
    Real.sqrt (L ^ d * (1 + periodicFreqSq L k) ^ m) * ‖mFourierCoeff u.val k‖
  have hf_sq (k : Fin d → ℤ) : f k ^ (2 : ℝ) = (L ^ d)⁻¹ * ((1 + periodicFreqSq L k) ^ m)⁻¹ := by
    rw [Real.rpow_two]; exact Real.sq_sqrt (mul_nonneg (inv_nonneg.2 (pow_nonneg hL.out.le d))
      (inv_nonneg.2 (one_add_periodicFreqSq_pow_pos L m k).le))
  have hg_sq (k : Fin d → ℤ) :
      g k ^ (2 : ℝ) = L ^ d * (1 + periodicFreqSq L k) ^ m * ‖mFourierCoeff u.val k‖ ^ 2 := by
    rw [Real.rpow_two, mul_pow, Real.sq_sqrt (mul_nonneg (pow_nonneg hL.out.le d)
      (one_add_periodicFreqSq_pow_pos L m k).le)]
  have hfg (k : Fin d → ℤ) : f k * g k = ‖mFourierCoeff u.val k‖ := by
    have ha := mul_pos (pow_pos hL.out d) (one_add_periodicFreqSq_pow_pos L m k)
    rw [show f k = (Real.sqrt (L ^ d * (1 + periodicFreqSq L k) ^ m))⁻¹ by
      dsimp [f]; rw [← mul_inv, Real.sqrt_inv], ← mul_assoc,
      inv_mul_cancel₀ (Real.sqrt_pos.2 ha).ne', one_mul]
  obtain ⟨hs, hle⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    Real.HolderConjugate.two_two (fun _ ↦ Real.sqrt_nonneg _)
    (fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (((summable_inv_one_add_periodicFreqSq_pow hm hL.out).mul_left _).congr
      fun k ↦ (hf_sq k).symm)
    ((hasSum_norm_sq u).summable.congr fun k ↦ (hg_sq k).symm)
  refine ⟨hs.congr hfg, (tsum_congr hfg).symm.trans_le (hle.trans_eq ?_)⟩
  rw [tsum_congr hf_sq, tsum_congr hg_sq, tsum_mul_left, ← Real.sqrt_eq_rpow,
    (hasSum_norm_sq u).tsum_eq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg u),
    sobolevSupConst_def]

/-- For `d < 2 * m`, the Fourier coefficients of `u : TorusSobolev d L m` are absolutely
summable over `ℤ^d`. -/
theorem summable_norm_mFourierCoeff (hm : d < 2 * m) (u : TorusSobolev d L m) :
    Summable fun k : Fin d → ℤ ↦ ‖mFourierCoeff u.val k‖ :=
  (summable_and_tsum_norm_mFourierCoeff_le hm u).1

/-- $\ell^1$ Fourier norm bound for `d < 2 * m`:
`∑' k, ‖mFourierCoeff u.val k‖ ≤ sobolevSupConst d L m * ‖u‖`. -/
theorem tsum_norm_mFourierCoeff_le (hm : d < 2 * m) (u : TorusSobolev d L m) :
    ∑' k : Fin d → ℤ, ‖mFourierCoeff u.val k‖ ≤ sobolevSupConst d L m * ‖u‖ :=
  (summable_and_tsum_norm_mFourierCoeff_le hm u).2

private theorem summable_smul_mFourier (hm : d < 2 * m) (u : TorusSobolev d L m)
    (z : UnitAddTorus (Fin d)) :
    Summable fun k : Fin d → ℤ ↦ mFourierCoeff u.val k • mFourier k z :=
  Summable.of_norm <| (summable_norm_mFourierCoeff hm u).congr fun k ↦ by
    rw [norm_smul, norm_mFourier_apply, mul_one]

private def toContLinear (hm : d < 2 * m) :
    TorusSobolev d L m →ₗ[ℂ] C(UnitAddTorus (Fin d), ℂ) where
  toFun u :=
    { toFun := fun z ↦ ∑' k : Fin d → ℤ, mFourierCoeff u.val k • mFourier k z
      continuous_toFun := continuous_tsum (fun k ↦ by fun_prop)
        (summable_norm_mFourierCoeff hm u) fun k z ↦ by
          rw [norm_smul, norm_mFourier_apply, mul_one] }
  map_add' u v := by
    ext z; simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply]
    simp_rw [val_add, mFourierCoeff_add_periodic hL.out, add_smul]
    exact (summable_smul_mFourier hm u z).tsum_add (summable_smul_mFourier hm v z)
  map_smul' c u := by
    ext z; simp only [ContinuousMap.coe_mk, RingHom.id_apply, ContinuousMap.smul_apply]
    simp_rw [val_smul, mFourierCoeff_smul_periodic hL.out, smul_eq_mul, mul_assoc]
    exact (summable_smul_mFourier hm u z).tsum_const_smul c

private theorem norm_toContLinear_le (hm : d < 2 * m) (u : TorusSobolev d L m) :
    ‖toContLinear hm u‖ ≤ sobolevSupConst d L m * ‖u‖ := by
  rw [ContinuousMap.norm_le _ (mul_nonneg (sobolevSupConst_nonneg d L m) (norm_nonneg u))]
  intro z
  exact (norm_tsum_le_tsum_norm (summable_smul_mFourier hm u z).norm).trans <|
    (tsum_congr fun k ↦ by rw [norm_smul, norm_mFourier_apply, mul_one]).trans_le
      (tsum_norm_mFourierCoeff_le hm u)

/-- Continuous Sobolev embedding `H^m(𝕋^d_L; ℂ) →L[ℂ] C(𝕋^d; ℂ)` for `d < 2 * m`. -/
def toCont (hm : d < 2 * m) : TorusSobolev d L m →L[ℂ] C(UnitAddTorus (Fin d), ℂ) :=
  LinearMap.mkContinuous (toContLinear hm) (sobolevSupConst d L m) (norm_toContLinear_le hm)

/-- Pointwise evaluation of `toCont hm u` as its Fourier series. -/
theorem toCont_apply (hm : d < 2 * m) (u : TorusSobolev d L m) (z : UnitAddTorus (Fin d)) :
    toCont hm u z = ∑' k : Fin d → ℤ, mFourierCoeff u.val k • mFourier k z := by rfl

/-- Supremum norm bound `‖toCont hm u‖ ≤ sobolevSupConst d L m * ‖u‖`. -/
theorem norm_toCont_le (hm : d < 2 * m) (u : TorusSobolev d L m) :
    ‖toCont hm u‖ ≤ sobolevSupConst d L m * ‖u‖ := norm_toContLinear_le hm u

/-- Pointwise bound `‖toCont hm u z‖ ≤ sobolevSupConst d L m * ‖u‖`. -/
theorem norm_toCont_apply_le (hm : d < 2 * m) (u : TorusSobolev d L m)
    (z : UnitAddTorus (Fin d)) : ‖toCont hm u z‖ ≤ sobolevSupConst d L m * ‖u‖ :=
  (ContinuousMap.norm_coe_le_norm (toCont hm u) z).trans (norm_toCont_le hm u)

/-- Fourier coefficients of `toCont hm u` recover `mFourierCoeff u.val`. -/
@[simp] theorem mFourierCoeff_toCont (hm : d < 2 * m) (u : TorusSobolev d L m) (k : Fin d → ℤ) :
    mFourierCoeff (toCont hm u) k = mFourierCoeff u.val k := by
  rw [show (toCont hm u : UnitAddTorus (Fin d) → ℂ) =
      fun z ↦ ∑' n : Fin d → ℤ, mFourierCoeff u.val n • mFourier n z from
    funext fun z ↦ toCont_apply hm u z]
  exact TauCeti.UnitAddTorus.mFourierCoeff_tsum_smul_mFourier (summable_norm_mFourierCoeff hm u) k

/-- The continuous representative `toCont hm u` agrees almost everywhere with `u.val`. -/
theorem coeFn_toCont (hm : d < 2 * m) (u : TorusSobolev d L m) :
    (u.val : UnitAddTorus (Fin d) → ℂ) =ᵐ[periodicBoxMeasure d L] toCont hm u := by
  let fLp : Lp ℂ 2 (periodicBoxMeasure d L) :=
    ContinuousMap.toLp (E := ℂ) 2 (periodicBoxMeasure d L) ℂ (toCont hm u)
  have hf_ae : (fLp : UnitAddTorus (Fin d) → ℂ) =ᵐ[periodicBoxMeasure d L] toCont hm u :=
    ContinuousMap.coeFn_toLp (periodicBoxMeasure d L) (toCont hm u)
  have heq : u.val = fLp := by
    refine eq_of_mFourierCoeff_eq_periodic hL.out fun k ↦ ?_
    rw [mFourierCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL.out).1 hf_ae) k,
      mFourierCoeff_toCont hm u k]
  exact heq ▸ hf_ae

/-- `toCont hm` is injective. -/
theorem toCont_injective (hm : d < 2 * m) :
    Function.Injective (toCont (d := d) (L := L) hm) := by
  intro u v huv; apply TorusSobolev.ext; refine eq_of_mFourierCoeff_eq_periodic hL.out fun k ↦ ?_
  rw [← mFourierCoeff_toCont hm u k, ← mFourierCoeff_toCont hm v k, huv]

/-- `toCont hm` maps `monomial d L m k` to `mFourier k`. -/
@[simp] theorem toCont_monomial (hm : d < 2 * m) (k : Fin d → ℤ) :
    toCont hm (monomial d L m k) = mFourier k := by
  ext z; rw [toCont_apply]
  have hsum : (fun n : Fin d → ℤ ↦ mFourierCoeff (monomial d L m k).val n • mFourier n z) =
      fun n ↦ if n = k then mFourier k z else 0 := by
    funext n; rw [mFourierCoeff_monomial]
    by_cases h : n = k
    · subst h; simp [Pi.single_eq_same]
    · simp [h]
  rw [hsum, tsum_ite_eq]

/-- `toCont` commutes with `toLower`. -/
theorem toCont_toLower (hm : d < 2 * m) {m₂ : ℕ} (h : m ≤ m₂) (u : TorusSobolev d L m₂) :
    toCont hm (toLower h u) = toCont (lt_of_lt_of_le hm (Nat.mul_le_mul_left 2 h)) u := by
  ext z; simp only [toCont_apply, val_toLower]

end ContinuousEmbedding

/-! ### 3. Complex Conjugation and Constant Functions -/

section ConjugationAndConstants

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {m : ℕ}

omit hL in
private theorem summable_conj_coeffs (u : TorusSobolev d L m) :
    Summable fun k : Fin d → ℤ ↦
      (1 + periodicFreqSq L k) ^ m * ‖starRingEnd ℂ (mFourierCoeff u.val (-k))‖ ^ 2 := by
  rw [← (Equiv.neg (Fin d → ℤ)).summable_iff]
  exact ((memTorusSobolev_iff L m u.val).1 u.mem).congr fun k ↦ by simp [periodicFreqSq_neg]

private def conjLinear : TorusSobolev d L m →ₗ[ℝ] TorusSobolev d L m where
  toFun u :=
    ofFourierCoeffs (fun k ↦ starRingEnd ℂ (mFourierCoeff u.val (-k))) (summable_conj_coeffs u)
  map_add' u v := TorusSobolev.ext <| eq_of_mFourierCoeff_eq_periodic hL.out fun k ↦ by
    rw [mFourierCoeff_ofFourierCoeffs, val_add, mFourierCoeff_add_periodic hL.out, map_add,
      val_add, mFourierCoeff_add_periodic hL.out, mFourierCoeff_ofFourierCoeffs,
      mFourierCoeff_ofFourierCoeffs]
  map_smul' r u := TorusSobolev.ext <| eq_of_mFourierCoeff_eq_periodic hL.out fun k ↦ by
    dsimp only [RingHom.id_apply]
    rw [mFourierCoeff_ofFourierCoeffs, ← algebraMap_smul ℂ r u,
      ← algebraMap_smul ℂ r (ofFourierCoeffs _ _), val_smul, val_smul,
      mFourierCoeff_smul_periodic hL.out, mFourierCoeff_smul_periodic hL.out,
      mFourierCoeff_ofFourierCoeffs, map_mul]
    change starRingEnd ℂ (r : ℂ) * _ = (r : ℂ) * _
    rw [Complex.conj_ofReal]

private theorem norm_conjLinear (u : TorusSobolev d L m) : ‖conjLinear u‖ = ‖u‖ := by
  have hsq : ‖conjLinear u‖ ^ 2 = ‖u‖ ^ 2 := by
    refine (hasSum_norm_sq (conjLinear u)).unique ?_
    rw [← (Equiv.neg (Fin d → ℤ)).hasSum_iff]
    exact (hasSum_norm_sq u).congr_fun fun k ↦ by simp [conjLinear, periodicFreqSq_neg]
  nlinarith [norm_nonneg (conjLinear u), norm_nonneg u]

/-- Pointwise complex conjugation on `TorusSobolev d L m` as an `ℝ`-linear continuous operator. -/
def conj : TorusSobolev d L m →L[ℝ] TorusSobolev d L m :=
  LinearMap.mkContinuous conjLinear 1 fun u ↦ by rw [one_mul, norm_conjLinear]

/-- Fourier coefficients of `conj u`. -/
@[simp] theorem mFourierCoeff_conj (u : TorusSobolev d L m) (k : Fin d → ℤ) :
    mFourierCoeff (conj u).val k = starRingEnd ℂ (mFourierCoeff u.val (-k)) :=
  mFourierCoeff_ofFourierCoeffs _ _ k

/-- `conj` is isometric: `‖conj u‖ = ‖u‖`. -/
theorem norm_conj (u : TorusSobolev d L m) : ‖conj u‖ = ‖u‖ := norm_conjLinear u

/-- `conj` is an involution: `conj (conj u) = u`. -/
@[simp] theorem conj_conj (u : TorusSobolev d L m) : conj (conj u) = u := by
  apply TorusSobolev.ext; refine eq_of_mFourierCoeff_eq_periodic hL.out fun k ↦ ?_; simp

/-- `conj` is conjugate-linear over `ℂ`. -/
theorem conj_smul (c : ℂ) (u : TorusSobolev d L m) : conj (c • u) = starRingEnd ℂ c • conj u := by
  apply TorusSobolev.ext; refine eq_of_mFourierCoeff_eq_periodic hL.out fun k ↦ ?_
  simp [mFourierCoeff_smul_periodic hL.out]

/-- `toLower` commutes with `conj`. -/
@[simp] theorem toLower_conj {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (u : TorusSobolev d L m₂) :
    toLower h (conj u) = conj (toLower h u) := by
  apply TorusSobolev.ext; refine eq_of_mFourierCoeff_eq_periodic hL.out fun k ↦ ?_; simp

/-- Pointwise a.e. characterization of `conj u`. -/
theorem coeFn_conj (u : TorusSobolev d L m) :
    ((conj u).val : UnitAddTorus (Fin d) → ℂ) =ᵐ[periodicBoxMeasure d L]
      fun z ↦ star (u.val z) := by
  let uVol : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
    torusComplexL2ToVolCLE d hL.out u.val
  let uConjVol : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
    Complex.conjCLE.toContinuousLinearMap.compLpL 2 volume uVol
  have hEq : (torusComplexL2ToVolCLE d hL.out).symm uConjVol = (conj u).val := by
    refine eq_of_mFourierCoeff_eq_periodic hL.out fun k ↦ ?_
    rw [mFourierCoeff_torusComplexL2ToVolCLE_symm, mFourierCoeff_conj,
      ← mFourierCoeff_torusComplexL2ToVolCLE hL.out u.val (-k),
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    have h1 : ∫ x, mFourier (-k) x • uConjVol x =
        ∫ x, starRingEnd ℂ (mFourier (- -k) x • uVol x) :=
      integral_congr_ae ((Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL uVol).mono
        fun x hx ↦ by
          dsimp only at hx ⊢
          rw [show uConjVol x = starRingEnd ℂ (uVol x) from hx, neg_neg, smul_eq_mul,
            smul_eq_mul, map_mul, ← mFourier_neg])
    rw [h1]
    exact Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
      (((Lp.memLp uVol).integrable one_le_two).bdd_smul 1
        (mFourier (- -k)).continuous.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ (norm_mFourier_apply _ x).le))
  rw [← hEq]
  filter_upwards [coeFn_torusComplexL2ToVolCLE_symm hL.out uConjVol,
    (ae_periodicBoxMeasure_iff hL.out).2
      (Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL uVol),
    (ae_periodicBoxMeasure_iff hL.out).2
      (coeFn_torusComplexL2ToVolCLE hL.out u.val)] with z hz1 hz2 hz3
  rw [hz1, hz2]; change starRingEnd ℂ (uVol z) = star (u.val z); rw [hz3]; rfl

/-- `toCont` commutes with complex conjugation when `d < 2 * m`. -/
@[simp] theorem toCont_conj (hm : d < 2 * m) (u : TorusSobolev d L m)
    (z : UnitAddTorus (Fin d)) : toCont hm (conj u) z = star (toCont hm u z) := by
  rw [toCont_apply, toCont_apply]
  have hconj : ∑' k : Fin d → ℤ, mFourierCoeff (conj u).val k • mFourier k z =
      ∑' k : Fin d → ℤ, Complex.conjCLE.toContinuousLinearMap
        (mFourierCoeff u.val k • mFourier k z) := by
    rw [← (Equiv.neg (Fin d → ℤ)).tsum_eq]; refine tsum_congr fun k ↦ ?_
    rw [Equiv.neg_apply, mFourierCoeff_conj, neg_neg, smul_eq_mul]
    change starRingEnd ℂ (mFourierCoeff u.val k) * mFourier (-k) z =
      starRingEnd ℂ (mFourierCoeff u.val k * mFourier k z)
    rw [map_mul, ← mFourier_neg]
  rw [hconj]
  exact (Complex.conjCLE.toContinuousLinearMap.map_tsum (summable_smul_mFourier hm u z)).symm

end ConjugationAndConstants

section Constants

/-- Constant function `c` embedded into `TorusSobolev d L m`. -/
def const (d : ℕ) (L : ℝ) [Fact (0 < L)] (m : ℕ) (c : ℂ) : TorusSobolev d L m :=
  c • monomial d L m 0

/-- Definitional unfolding of `TorusSobolev.const`. -/
theorem const_def (d : ℕ) (L : ℝ) [Fact (0 < L)] (m : ℕ) (c : ℂ) :
    const d L m c = c • monomial d L m 0 := by rfl

/-- Constant function `1` embedded into `TorusSobolev d L m`. -/
def constOne (d : ℕ) (L : ℝ) [Fact (0 < L)] (m : ℕ) : TorusSobolev d L m := const d L m 1

/-- Definitional unfolding of `TorusSobolev.constOne`. -/
theorem constOne_def (d : ℕ) (L : ℝ) [Fact (0 < L)] (m : ℕ) :
    constOne d L m = const d L m 1 := by rfl

/-- Fourier coefficients of `const d L m c`. -/
@[simp] theorem mFourierCoeff_const (d : ℕ) (L : ℝ) [hL : Fact (0 < L)] (m : ℕ) (c : ℂ)
    (k : Fin d → ℤ) : mFourierCoeff (const d L m c).val k = if k = 0 then c else 0 := by
  rw [const_def, val_smul, mFourierCoeff_smul_periodic hL.out, mFourierCoeff_monomial]
  by_cases hk : k = 0 <;> simp [hk]

/-- Fourier coefficients of `constOne d L m`. -/
@[simp] theorem mFourierCoeff_constOne (d : ℕ) (L : ℝ) [Fact (0 < L)] (m : ℕ) (k : Fin d → ℤ) :
    mFourierCoeff (constOne d L m).val k = if k = 0 then 1 else 0 := mFourierCoeff_const d L m 1 k

/-- Squared Sobolev norm of `const d L m c`. -/
theorem norm_sq_const (d : ℕ) (L : ℝ) [Fact (0 < L)] (m : ℕ) (c : ℂ) :
    ‖const d L m c‖ ^ 2 = L ^ d * ‖c‖ ^ 2 := by
  rw [const_def, norm_smul, mul_pow, norm_sq_monomial, periodicFreqSq_zero, add_zero, one_pow,
    mul_one, _root_.mul_comm]

/-- Sobolev norm of `constOne d L m`. -/
theorem norm_constOne (d : ℕ) (L : ℝ) [hL : Fact (0 < L)] (m : ℕ) :
    ‖constOne d L m‖ = Real.sqrt (L ^ d) := by
  have hsq : ‖constOne d L m‖ ^ 2 = Real.sqrt (L ^ d) ^ 2 := by
    rw [constOne_def, norm_sq_const, norm_one, one_pow, mul_one,
      Real.sq_sqrt (pow_nonneg hL.out.le d)]
  nlinarith [norm_nonneg (constOne d L m), Real.sqrt_nonneg (L ^ d)]

/-- Continuous representative of `const d L m c`. -/
@[simp] theorem toCont_const {d : ℕ} {L : ℝ} [Fact (0 < L)] {m : ℕ} (hm : d < 2 * m) (c : ℂ) :
    toCont hm (const d L m c) = ContinuousMap.const (UnitAddTorus (Fin d)) c := by
  ext z; simp [const_def, mFourier_zero]

/-- Continuous representative of `constOne d L m`. -/
@[simp] theorem toCont_constOne {d : ℕ} {L : ℝ} [Fact (0 < L)] {m : ℕ} (hm : d < 2 * m) :
    toCont hm (constOne d L m) = 1 := by
  rw [constOne_def, toCont_const]; rfl

/-- Pointwise a.e. characterization of `const d L m c`. -/
theorem coeFn_const (d : ℕ) (L : ℝ) [hL : Fact (0 < L)] (m : ℕ) (c : ℂ) :
    ((const d L m c).val : UnitAddTorus (Fin d) → ℂ) =ᵐ[periodicBoxMeasure d L] fun _ ↦ c := by
  filter_upwards [Lp.coeFn_smul c (monomial d L m 0).val, coeFn_monomial d L m 0] with z hz1 hz2
  simp only [const_def, val_smul, Pi.smul_apply, smul_eq_mul] at hz1 ⊢
  rw [hz1, hz2, mFourier_zero, ContinuousMap.one_apply, mul_one]

/-- `toLower` maps `const d L m₂ c` to `const d L m₁ c`. -/
@[simp] theorem toLower_const {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    (c : ℂ) : toLower h (const d L m₂ c) = const d L m₁ c := by
  apply TorusSobolev.ext; refine eq_of_mFourierCoeff_eq_periodic hL.out fun k ↦ ?_; simp

/-- `toLower` maps `constOne d L m₂` to `constOne d L m₁`. -/
@[simp] theorem toLower_constOne {d : ℕ} {L : ℝ} [Fact (0 < L)] {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    toLower h (constOne d L m₂) = constOne d L m₁ := toLower_const h 1

/-- `conj` conjugates `const d L m c`. -/
@[simp] theorem conj_const {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {m : ℕ} (c : ℂ) :
    conj (const d L m c) = const d L m (starRingEnd ℂ c) := by
  apply TorusSobolev.ext; refine eq_of_mFourierCoeff_eq_periodic hL.out fun k ↦ ?_
  by_cases hk : k = 0 <;> simp [hk]

/-- `conj` preserves `constOne d L m`. -/
@[simp] theorem conj_constOne {d : ℕ} {L : ℝ} [Fact (0 < L)] {m : ℕ} :
    conj (constOne d L m) = constOne d L m := by
  rw [constOne_def, conj_const, map_one]

end Constants

/-! ### 4. Banach Algebra Multiplication and Higher-Order Tame Estimates -/

section Multiplication

private theorem summable_mul_shift_sq {d : ℕ} {α β : (Fin d → ℤ) → ℝ}
    (hα0 : ∀ k, 0 ≤ α k) (hα : Summable α) (hβ : Summable fun k ↦ β k ^ 2) (k : Fin d → ℤ) :
    Summable fun j ↦ α j * β (k - j) ^ 2 :=
  Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (hα0 j) (sq_nonneg _))
    (fun j ↦ mul_le_mul_of_nonneg_left (hβ.le_tsum (k - j) fun _ _ ↦ sq_nonneg _) (hα0 j))
    (hα.mul_right (∑' n, β n ^ 2))

private theorem conv_term_sq_le {d : ℕ} {α β : (Fin d → ℤ) → ℝ}
    (hα0 : ∀ k, 0 ≤ α k) (hβ0 : ∀ k, 0 ≤ β k)
    (hα : Summable α) (hβ : Summable fun k ↦ β k ^ 2) (k : Fin d → ℤ) :
    Summable (fun j ↦ α j * β (k - j)) ∧
      (∑' j, α j * β (k - j)) ^ 2 ≤ (∑' j, α j) * ∑' j, α j * β (k - j) ^ 2 := by
  let f : (Fin d → ℤ) → ℝ := fun j ↦ Real.sqrt (α j)
  let g : (Fin d → ℤ) → ℝ := fun j ↦ Real.sqrt (α j) * β (k - j)
  have hf_sq (j : Fin d → ℤ) : f j ^ (2 : ℝ) = α j := by
    rw [Real.rpow_two]; exact Real.sq_sqrt (hα0 j)
  have hg_sq (j : Fin d → ℤ) : g j ^ (2 : ℝ) = α j * β (k - j) ^ 2 := by
    rw [Real.rpow_two, mul_pow, Real.sq_sqrt (hα0 j)]
  obtain ⟨hs, hle⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    Real.HolderConjugate.two_two (fun _ ↦ Real.sqrt_nonneg _)
    (fun j ↦ mul_nonneg (Real.sqrt_nonneg _) (hβ0 _))
    (hα.congr fun j ↦ (hf_sq j).symm)
    ((summable_mul_shift_sq hα0 hα hβ k).congr fun j ↦ (hg_sq j).symm)
  have hfg (j : Fin d → ℤ) : f j * g j = α j * β (k - j) := by
    dsimp [f, g]; rw [← mul_assoc, Real.mul_self_sqrt (hα0 j)]
  have hle' : ∑' j, α j * β (k - j) ≤
      (∑' j, α j) ^ (1 / 2 : ℝ) * (∑' j, α j * β (k - j) ^ 2) ^ (1 / 2 : ℝ) := by
    refine (tsum_congr hfg).symm.trans_le (hle.trans_eq ?_)
    rw [tsum_congr hf_sq, tsum_congr hg_sq]
  have hrhs : ((∑' j, α j) ^ (1 / 2 : ℝ) * (∑' j, α j * β (k - j) ^ 2) ^ (1 / 2 : ℝ)) ^ 2 =
      (∑' j, α j) * ∑' j, α j * β (k - j) ^ 2 := by
    rw [mul_pow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sq_sqrt (tsum_nonneg hα0),
      Real.sq_sqrt (tsum_nonneg fun j ↦ mul_nonneg (hα0 j) (sq_nonneg _))]
  exact ⟨hs.congr hfg,
    (pow_le_pow_left₀ (tsum_nonneg fun j ↦ mul_nonneg (hα0 j) (hβ0 _)) hle' 2).trans_eq hrhs⟩

private theorem discrete_young_conv {d : ℕ} {α β : (Fin d → ℤ) → ℝ}
    (hα0 : ∀ k, 0 ≤ α k) (hβ0 : ∀ k, 0 ≤ β k)
    (hα : Summable α) (hβ : Summable fun k ↦ β k ^ 2) :
    (∀ k, Summable fun j ↦ α j * β (k - j)) ∧
      (Summable fun k ↦ (∑' j, α j * β (k - j)) ^ 2) ∧
        ∑' k, (∑' j, α j * β (k - j)) ^ 2 ≤ (∑' j, α j) ^ 2 * ∑' n, β n ^ 2 := by
  let e : (Fin d → ℤ) × (Fin d → ℤ) ≃ (Fin d → ℤ) × (Fin d → ℤ) :=
    { toFun := fun p ↦ (p.2, p.1 - p.2), invFun := fun p ↦ (p.1 + p.2, p.1),
      left_inv := fun ⟨k, j⟩ ↦ Prod.ext (add_sub_cancel j k) rfl,
      right_inv := fun ⟨j, n⟩ ↦ Prod.ext rfl (add_sub_cancel_left j n) }
  have hαn : Summable fun j ↦ ‖α j‖ := hα.congr fun j ↦ (Real.norm_of_nonneg (hα0 j)).symm
  have hβn : Summable fun n ↦ ‖β n ^ 2‖ := hβ.congr fun n ↦ (Real.norm_of_nonneg (sq_nonneg _)).symm
  have hprod : Summable fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦ α p.2 * β (p.1 - p.2) ^ 2 :=
    e.summable_iff.2 (summable_mul_of_summable_norm hαn hβn)
  have htsum_eq : ∑' k, ∑' j, α j * β (k - j) ^ 2 = (∑' j, α j) * ∑' n, β n ^ 2 :=
    (hprod.tsum_prod' (summable_mul_shift_sq hα0 hα hβ)).symm.trans <|
      (e.tsum_eq (fun p ↦ α p.1 * β p.2 ^ 2)).trans (tsum_mul_tsum_of_summable_norm hαn hβn).symm
  have houter : Summable fun k ↦ (∑' j, α j) * ∑' j, α j * β (k - j) ^ 2 := hprod.prod.mul_left _
  have hmaj : Summable fun k ↦ (∑' j, α j * β (k - j)) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun k ↦ (conv_term_sq_le hα0 hβ0 hα hβ k).2) houter
  refine ⟨fun k ↦ (conv_term_sq_le hα0 hβ0 hα hβ k).1, hmaj, ?_⟩
  exact (hmaj.tsum_le_tsum (fun k ↦ (conv_term_sq_le hα0 hβ0 hα hβ k).2) houter).trans_eq
    (by rw [tsum_mul_left, htsum_eq]; ring)

/-- Sobolev algebra multiplication constant `2 ^ (r + 1) * sobolevSupConst d L m`. -/
def sobolevAlgConst (d : ℕ) (L : ℝ) (m r : ℕ) : ℝ := 2 ^ (r + 1) * sobolevSupConst d L m

/-- Definitional unfolding of `sobolevAlgConst`. -/
theorem sobolevAlgConst_def (d : ℕ) (L : ℝ) (m r : ℕ) :
    sobolevAlgConst d L m r = 2 ^ (r + 1) * sobolevSupConst d L m := by rfl

/-- `sobolevAlgConst d L m r` is nonnegative. -/
theorem sobolevAlgConst_nonneg (d : ℕ) (L : ℝ) (m r : ℕ) : 0 ≤ sobolevAlgConst d L m r :=
  mul_nonneg (by positivity) (sobolevSupConst_nonneg d L m)

/-- `sobolevAlgConst d L m r` is strictly positive when `0 < L` and `d < 2 * m`. -/
theorem sobolevAlgConst_pos {d m : ℕ} (hm : d < 2 * m) {L : ℝ} (hL : 0 < L) (r : ℕ) :
    0 < sobolevAlgConst d L m r :=
  mul_pos (by positivity) (sobolevSupConst_pos hm hL)

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]

private theorem weighted_l2_summable {r : ℕ} (u : TorusSobolev d L r) :
    Summable fun k : Fin d → ℤ ↦
      (Real.sqrt ((1 + periodicFreqSq L k) ^ r) * ‖mFourierCoeff u.val k‖) ^ 2 := by
  refine ((hasSum_norm_sq u).summable.mul_left (L ^ d)⁻¹).congr fun k ↦ ?_
  simp only [mul_pow, Real.sq_sqrt (one_add_periodicFreqSq_pow_pos L r k).le]
  field_simp [(pow_pos hL.out d).ne']

private theorem memLp_two_of_sq_summable {S : (Fin d → ℤ) → ℝ}
    (hS : Summable fun k ↦ S k ^ 2) : Memℓp S 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hS

private theorem lp_two_norm_sq (x : lp (fun _ : Fin d → ℤ ↦ ℝ) 2) : ‖x‖ ^ 2 = ∑' k, x k ^ 2 := by
  have hp := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hp

private theorem conv_lp_norm_le {m r : ℕ} (hm : d < 2 * m) (hmr : m ≤ r)
    (u v : TorusSobolev d L r) (S : (Fin d → ℤ) → ℝ)
    (hS_def : S = fun k ↦ ∑' n : Fin d → ℤ,
      ‖mFourierCoeff u.val n‖ *
        (Real.sqrt ((1 + periodicFreqSq L (k - n)) ^ r) * ‖mFourierCoeff v.val (k - n)‖))
    (hS_mem : Memℓp S 2) :
    Real.sqrt (L ^ d) * ‖(⟨S, hS_mem⟩ : lp (fun _ : Fin d → ℤ ↦ ℝ) 2)‖ ≤
      sobolevSupConst d L m * ‖toLower hmr u‖ * ‖v‖ := by
  let x : lp (fun _ : Fin d → ℤ ↦ ℝ) 2 := ⟨S, hS_mem⟩
  let a : (Fin d → ℤ) → ℝ := fun k ↦ ‖mFourierCoeff u.val k‖
  let wb : (Fin d → ℤ) → ℝ := fun k ↦
    Real.sqrt ((1 + periodicFreqSq L k) ^ r) * ‖mFourierCoeff v.val k‖
  have ha_l1 : Summable a := by
    simpa only [val_toLower] using summable_norm_mFourierCoeff hm (toLower hmr u)
  have ha_bd : ∑' k, a k ≤ sobolevSupConst d L m * ‖toLower hmr u‖ := by
    simpa only [val_toLower] using tsum_norm_mFourierCoeff_le hm (toLower hmr u)
  have hwb_sum : L ^ d * ∑' k, wb k ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_eq_tsum v]; refine congrArg (L ^ d * ·) (tsum_congr fun k ↦ ?_)
    simp only [wb, mul_pow, Real.sq_sqrt (one_add_periodicFreqSq_pow_pos L r k).le]
  obtain ⟨-, -, hY_bd⟩ := discrete_young_conv (fun _ ↦ norm_nonneg _)
    (fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) ha_l1 (weighted_l2_summable v)
  have hsq : (Real.sqrt (L ^ d) * ‖x‖) ^ 2 ≤
      (sobolevSupConst d L m * ‖toLower hmr u‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (pow_nonneg hL.out.le d), lp_two_norm_sq x]
    change L ^ d * ∑' k, S k ^ 2 ≤ _; rw [hS_def]
    calc
      L ^ d * ∑' k, (∑' n, a n * wb (k - n)) ^ 2
          ≤ L ^ d * ((∑' j, a j) ^ 2 * ∑' n, wb n ^ 2) :=
            mul_le_mul_of_nonneg_left hY_bd (pow_nonneg hL.out.le d)
      _ = (∑' j, a j) ^ 2 * (L ^ d * ∑' n, wb n ^ 2) := by ring
      _ ≤ (sobolevSupConst d L m * ‖toLower hmr u‖) ^ 2 * ‖v‖ ^ 2 := by
            rw [hwb_sum]; exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (tsum_nonneg fun _ ↦ norm_nonneg _) ha_bd 2) (sq_nonneg _)
      _ = (sobolevSupConst d L m * ‖toLower hmr u‖ * ‖v‖) ^ 2 := by ring
  nlinarith [mul_nonneg (Real.sqrt_nonneg (L ^ d)) (norm_nonneg x),
    mul_nonneg (mul_nonneg (sobolevSupConst_nonneg d L m) (norm_nonneg (toLower hmr u)))
      (norm_nonneg v)]

private theorem conv_coeffs_mem_and_tame {m r : ℕ} (hm : d < 2 * m) (hmr : m ≤ r)
    (u v : TorusSobolev d L r) :
    (∀ k, Summable fun j : Fin d → ℤ ↦ ‖mFourierCoeff u.val j * mFourierCoeff v.val (k - j)‖) ∧
    (Summable fun k : Fin d → ℤ ↦ (1 + periodicFreqSq L k) ^ r *
      ‖∑' j, mFourierCoeff u.val j * mFourierCoeff v.val (k - j)‖ ^ 2) ∧
    Real.sqrt (L ^ d * ∑' k : Fin d → ℤ, (1 + periodicFreqSq L k) ^ r *
      ‖∑' j, mFourierCoeff u.val j * mFourierCoeff v.val (k - j)‖ ^ 2) ≤
      2 ^ r * sobolevSupConst d L m * (‖u‖ * ‖toLower hmr v‖ + ‖toLower hmr u‖ * ‖v‖) := by
  let a : (Fin d → ℤ) → ℝ := fun k ↦ ‖mFourierCoeff u.val k‖
  let b : (Fin d → ℤ) → ℝ := fun k ↦ ‖mFourierCoeff v.val k‖
  let w : (Fin d → ℤ) → ℝ := fun k ↦ Real.sqrt ((1 + periodicFreqSq L k) ^ r)
  have ha_l1 : Summable a := by
    simpa only [val_toLower] using summable_norm_mFourierCoeff hm (toLower hmr u)
  have hb_l1 : Summable b := by
    simpa only [val_toLower] using summable_norm_mFourierCoeff hm (toLower hmr v)
  have hprod_k (k : Fin d → ℤ) : Summable fun j ↦ a j * b (k - j) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun j ↦ mul_le_mul_of_nonneg_left (hb_l1.le_tsum (k - j) fun _ _ ↦ norm_nonneg _)
        (norm_nonneg _)) (ha_l1.mul_right (∑' n, b n))
  obtain ⟨hS1_k, hS1_sum, _⟩ := discrete_young_conv (fun _ ↦ norm_nonneg _)
    (fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hb_l1 (weighted_l2_summable u)
  obtain ⟨hS2_k, hS2_sum, _⟩ := discrete_young_conv (fun _ ↦ norm_nonneg _)
    (fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) ha_l1 (weighted_l2_summable v)
  let S₁ : (Fin d → ℤ) → ℝ := fun k ↦ ∑' n, b n * (w (k - n) * a (k - n))
  let S₂ : (Fin d → ℤ) → ℝ := fun k ↦ ∑' j, a j * (w (k - j) * b (k - j))
  let x₁ : lp (fun _ : Fin d → ℤ ↦ ℝ) 2 := ⟨S₁, memLp_two_of_sq_summable hS1_sum⟩
  let x₂ : lp (fun _ : Fin d → ℤ ↦ ℝ) 2 := ⟨S₂, memLp_two_of_sq_summable hS2_sum⟩
  have hx_sum : Summable fun k ↦ (S₁ k + S₂ k) ^ 2 := by
    have hmem : Memℓp (⇑(x₁ + x₂)) 2 := (x₁ + x₂).2
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)] at hmem
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, lp.coeFn_add, Pi.add_apply,
      Real.norm_eq_abs, sq_abs] using hmem
  have hw_bound (k : Fin d → ℤ) :
      w k * ‖∑' j, mFourierCoeff u.val j * mFourierCoeff v.val (k - j)‖ ≤
        2 ^ r * (S₁ k + S₂ k) := by
    have h1 : Summable fun j ↦ (w j * a j) * b (k - j) := by
      rw [← (Equiv.subLeft k).summable_iff]
      exact (hS1_k k).congr fun n ↦ by
        simp only [Equiv.subLeft_apply, Function.comp_apply, sub_sub_cancel]; ring
    have hts1 : ∑' j, (w j * a j) * b (k - j) = S₁ k := by
      rw [← (Equiv.subLeft k).tsum_eq]
      exact tsum_congr fun n ↦ by simp only [Equiv.subLeft_apply, sub_sub_cancel]; ring
    calc
      w k * ‖∑' j, mFourierCoeff u.val j * mFourierCoeff v.val (k - j)‖
          ≤ w k * ∑' j, a j * b (k - j) :=
            mul_le_mul_of_nonneg_left
              ((norm_tsum_le_tsum_norm ((hprod_k k).congr fun j ↦ (norm_mul _ _).symm)).trans_eq
                (tsum_congr fun j ↦ norm_mul _ _)) (Real.sqrt_nonneg _)
      _ = ∑' j, w k * (a j * b (k - j)) := tsum_mul_left.symm
      _ ≤ ∑' j, 2 ^ r * ((w j * a j) * b (k - j) + a j * (w (k - j) * b (k - j))) := by
            refine ((hprod_k k).mul_left (w k)).tsum_le_tsum (fun j ↦ ?_)
              ((h1.add (hS2_k k)).mul_left _)
            have hp : w k ≤ 2 ^ r * (w j + w (k - j)) := by
              simpa only [w, add_sub_cancel] using
                sqrt_one_add_periodicFreqSq_pow_add_le L r j (k - j)
            exact (mul_le_mul_of_nonneg_right hp
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)
      _ = 2 ^ r * (S₁ k + S₂ k) := by rw [tsum_mul_left, h1.tsum_add (hS2_k k), hts1]
  have hsq_k (k : Fin d → ℤ) :
      (1 + periodicFreqSq L k) ^ r *
          ‖∑' j, mFourierCoeff u.val j * mFourierCoeff v.val (k - j)‖ ^ 2 ≤
        (2 ^ r) ^ 2 * (S₁ k + S₂ k) ^ 2 := by
    have hsq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (hw_bound k) 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt (one_add_periodicFreqSq_pow_pos L r k).le] at hsq
  have hSob : Summable fun k : Fin d → ℤ ↦ (1 + periodicFreqSq L k) ^ r *
      ‖∑' j, mFourierCoeff u.val j * mFourierCoeff v.val (k - j)‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (one_add_periodicFreqSq_pow_pos L r k).le
      (sq_nonneg _)) hsq_k (hx_sum.mul_left _)
  have htsum_le : L ^ d * ∑' k, (1 + periodicFreqSq L k) ^ r *
        ‖∑' j, mFourierCoeff u.val j * mFourierCoeff v.val (k - j)‖ ^ 2 ≤
      (2 ^ r * Real.sqrt (L ^ d) * ‖x₁ + x₂‖) ^ 2 := by
    rw [show (2 ^ r * Real.sqrt (L ^ d) * ‖x₁ + x₂‖) ^ 2 =
        L ^ d * ∑' k, (2 ^ r) ^ 2 * (S₁ k + S₂ k) ^ 2 by
      rw [mul_pow, mul_pow, Real.sq_sqrt (pow_nonneg hL.out.le d), lp_two_norm_sq, tsum_mul_left]
      simp only [lp.coeFn_add, Pi.add_apply]; ring]
    exact mul_le_mul_of_nonneg_left (hSob.tsum_le_tsum hsq_k (hx_sum.mul_left _))
      (pow_nonneg hL.out.le d)
  refine ⟨fun k ↦ (hprod_k k).congr fun j ↦ (norm_mul _ _).symm, hSob, ?_⟩
  calc
    Real.sqrt (L ^ d * ∑' k, (1 + periodicFreqSq L k) ^ r *
        ‖∑' j, mFourierCoeff u.val j * mFourierCoeff v.val (k - j)‖ ^ 2)
        ≤ Real.sqrt ((2 ^ r * Real.sqrt (L ^ d) * ‖x₁ + x₂‖) ^ 2) := Real.sqrt_le_sqrt htsum_le
    _ = 2 ^ r * (Real.sqrt (L ^ d) * ‖x₁ + x₂‖) := by rw [Real.sqrt_sq (by positivity), mul_assoc]
    _ ≤ 2 ^ r * (Real.sqrt (L ^ d) * (‖x₁‖ + ‖x₂‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_add_le x₁ x₂)
            (Real.sqrt_nonneg _)) (by positivity)
    _ ≤ 2 ^ r * (sobolevSupConst d L m * ‖toLower hmr v‖ * ‖u‖ +
          sobolevSupConst d L m * ‖toLower hmr u‖ * ‖v‖) := by
          rw [mul_add]; exact mul_le_mul_of_nonneg_left
            (add_le_add (conv_lp_norm_le hm hmr v u S₁ rfl x₁.2)
              (conv_lp_norm_le hm hmr u v S₂ rfl x₂.2)) (by positivity)
    _ = 2 ^ r * sobolevSupConst d L m * (‖u‖ * ‖toLower hmr v‖ + ‖toLower hmr u‖ * ‖v‖) := by ring

/-- Pointwise multiplication on `TorusSobolev d L m` for `d < 2 * m`, defined via discrete Fourier
convolution. -/
def mul {m : ℕ} (hm : d < 2 * m) (u v : TorusSobolev d L m) : TorusSobolev d L m :=
  ofFourierCoeffs (fun k ↦ ∑' j : Fin d → ℤ, mFourierCoeff u.val j * mFourierCoeff v.val (k - j))
    (conv_coeffs_mem_and_tame hm le_rfl u v).2.1

/-- Fourier coefficients of `mul hm u v` equal the discrete convolution. -/
@[simp] theorem mFourierCoeff_mul {m : ℕ} (hm : d < 2 * m) (u v : TorusSobolev d L m)
    (k : Fin d → ℤ) :
    mFourierCoeff (mul hm u v).val k =
      ∑' j : Fin d → ℤ, mFourierCoeff u.val j * mFourierCoeff v.val (k - j) :=
  mFourierCoeff_ofFourierCoeffs _ _ k

/-- Higher-order tame Moser product bound: for `d < 2 * m` and `m ≤ r`,
`‖mul hr u v‖ ≤ 2 ^ r * sobolevSupConst d L m * (‖u‖ * ‖toLower hmr v‖ + ‖toLower hmr u‖ * ‖v‖)`. -/
theorem norm_mul_tame_le {m r : ℕ} (hm : d < 2 * m) (hmr : m ≤ r) (u v : TorusSobolev d L r) :
    ‖mul (lt_of_lt_of_le hm (Nat.mul_le_mul_left 2 hmr)) u v‖ ≤
      2 ^ r * sobolevSupConst d L m * (‖u‖ * ‖toLower hmr v‖ + ‖toLower hmr u‖ * ‖v‖) := by
  have hr : d < 2 * r := lt_of_lt_of_le hm (Nat.mul_le_mul_left 2 hmr)
  have hnorm : ‖mul hr u v‖ = Real.sqrt (L ^ d * ∑' k : Fin d → ℤ, (1 + periodicFreqSq L k) ^ r *
      ‖∑' j, mFourierCoeff u.val j * mFourierCoeff v.val (k - j)‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_eq_tsum (mul hr u v)]; simp_rw [mFourierCoeff_mul]
  rw [hnorm]; exact (conv_coeffs_mem_and_tame hm hmr u v).2.2

/-- Banach-algebra product estimate in `TorusSobolev d L m` (`d < 2 * m`):
`‖mul hm u v‖ ≤ 2 ^ (m + 1) * sobolevSupConst d L m * ‖u‖ * ‖v‖`. -/
theorem norm_mul_le {m : ℕ} (hm : d < 2 * m) (u v : TorusSobolev d L m) :
    ‖mul hm u v‖ ≤ 2 ^ (m + 1) * sobolevSupConst d L m * ‖u‖ * ‖v‖ := by
  have ht := norm_mul_tame_le hm le_rfl u v
  simp only [toLower_refl] at ht; exact ht.trans_eq (by rw [pow_succ]; ring)

/-- Continuous representative of `mul hm u v` equals the pointwise product. -/
@[simp] theorem toCont_mul {m : ℕ} (hm : d < 2 * m) (u v : TorusSobolev d L m)
    (x : UnitAddTorus (Fin d)) : toCont hm (mul hm u v) x = toCont hm u x * toCont hm v x := by
  rw [toCont_apply, toCont_apply, toCont_apply]
  let f : (Fin d → ℤ) → ℂ := fun j ↦ mFourierCoeff u.val j • mFourier j x
  let g : (Fin d → ℤ) → ℂ := fun n ↦ mFourierCoeff v.val n • mFourier n x
  have hf : Summable fun j ↦ ‖f j‖ :=
    (summable_norm_mFourierCoeff hm u).congr fun j ↦ by simp [f, norm_mFourier_apply]
  have hg : Summable fun n ↦ ‖g n‖ :=
    (summable_norm_mFourierCoeff hm v).congr fun n ↦ by simp [g, norm_mFourier_apply]
  rw [tsum_mul_tsum_of_summable_norm hf hg]
  let e : (Fin d → ℤ) × (Fin d → ℤ) ≃ (Fin d → ℤ) × (Fin d → ℤ) :=
    { toFun := fun p ↦ (p.2, p.1 - p.2), invFun := fun p ↦ (p.1 + p.2, p.1),
      left_inv := fun ⟨k, j⟩ ↦ Prod.ext (add_sub_cancel j k) rfl,
      right_inv := fun ⟨j, n⟩ ↦ Prod.ext rfl (add_sub_cancel_left j n) }
  have hprod : Summable fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦ f p.2 * g (p.1 - p.2) :=
    e.summable_iff.2 (summable_mul_of_summable_norm hf hg)
  have hrow (k : Fin d → ℤ) : Summable fun j ↦ f j * g (k - j) :=
    Summable.of_norm <| ((conv_coeffs_mem_and_tame hm le_rfl u v).1 k).congr fun j ↦ by
      simp [f, g, norm_mFourier_apply]
  rw [(e.tsum_eq (fun p ↦ f p.1 * g p.2)).symm.trans (hprod.tsum_prod' hrow)]
  refine tsum_congr fun k ↦ ?_
  have hk_sum : Summable fun j ↦ mFourierCoeff u.val j * mFourierCoeff v.val (k - j) :=
    Summable.of_norm ((conv_coeffs_mem_and_tame hm le_rfl u v).1 k)
  have hterm (j : Fin d → ℤ) :
      f j * g (k - j) = (mFourierCoeff u.val j * mFourierCoeff v.val (k - j)) • mFourier k x := by
    simp only [f, g, smul_eq_mul]
    calc
      mFourierCoeff u.val j * mFourier j x * (mFourierCoeff v.val (k - j) * mFourier (k - j) x)
          = (mFourierCoeff u.val j * mFourierCoeff v.val (k - j)) *
              (mFourier j x * mFourier (k - j) x) := by ring
      _ = (mFourierCoeff u.val j * mFourierCoeff v.val (k - j)) * mFourier k x := by
            rw [← mFourier_add, add_sub_cancel]
  simp_rw [hterm, mFourierCoeff_mul]; exact (hk_sum.tsum_smul_const (mFourier k x)).symm

/-- Pointwise a.e. characterization of `mul hm u v`. -/
theorem coeFn_mul {m : ℕ} (hm : d < 2 * m) (u v : TorusSobolev d L m) :
    ((mul hm u v).val : UnitAddTorus (Fin d) → ℂ) =ᵐ[periodicBoxMeasure d L]
      fun x ↦ u.val x * v.val x := by
  filter_upwards [coeFn_toCont hm (mul hm u v), coeFn_toCont hm u, coeFn_toCont hm v]
    with x hx huv hv
  rw [hx, toCont_mul, ← huv, ← hv]

/-- `toLower` commutes with `mul`. -/
theorem toLower_mul {m₁ m₂ : ℕ} (hm : d < 2 * m₁) (h : m₁ ≤ m₂) (u v : TorusSobolev d L m₂) :
    toLower h (mul (lt_of_lt_of_le hm (Nat.mul_le_mul_left 2 h)) u v) =
      mul hm (toLower h u) (toLower h v) := by
  apply TorusSobolev.ext; refine eq_of_mFourierCoeff_eq_periodic hL.out fun k ↦ ?_
  simp only [val_toLower, mFourierCoeff_mul]

/-- Commutativity of `mul`. -/
theorem mul_comm {m : ℕ} (hm : d < 2 * m) (u v : TorusSobolev d L m) : mul hm u v = mul hm v u := by
  apply toCont_injective hm; ext x; simp only [toCont_mul, _root_.mul_comm]

/-- Associativity of `mul`. -/
theorem mul_assoc {m : ℕ} (hm : d < 2 * m) (u v w : TorusSobolev d L m) :
    mul hm (mul hm u v) w = mul hm u (mul hm v w) := by
  apply toCont_injective hm; ext x; simp only [toCont_mul, _root_.mul_assoc]

/-- Right zero of `mul`. -/
@[simp] theorem mul_zero {m : ℕ} (hm : d < 2 * m) (u : TorusSobolev d L m) : mul hm u 0 = 0 := by
  apply toCont_injective hm; ext x; simp only [toCont_mul, map_zero, ContinuousMap.zero_apply]; ring

/-- Left zero of `mul`. -/
@[simp] theorem zero_mul {m : ℕ} (hm : d < 2 * m) (u : TorusSobolev d L m) : mul hm 0 u = 0 := by
  apply toCont_injective hm; ext x; simp only [toCont_mul, map_zero, ContinuousMap.zero_apply]; ring

/-- Right distributivity of `mul`. -/
theorem add_mul {m : ℕ} (hm : d < 2 * m) (u v w : TorusSobolev d L m) :
    mul hm (u + v) w = mul hm u w + mul hm v w := by
  apply toCont_injective hm; ext x
  simp only [toCont_mul, map_add, ContinuousMap.add_apply, _root_.add_mul]

/-- Left distributivity of `mul`. -/
theorem mul_add {m : ℕ} (hm : d < 2 * m) (u v w : TorusSobolev d L m) :
    mul hm u (v + w) = mul hm u v + mul hm u w := by
  apply toCont_injective hm; ext x
  simp only [toCont_mul, map_add, ContinuousMap.add_apply, _root_.mul_add]

/-- Left `ℂ`-scalar compatibility of `mul`. -/
theorem smul_mul_assoc {m : ℕ} (hm : d < 2 * m) (c : ℂ) (u v : TorusSobolev d L m) :
    mul hm (c • u) v = c • mul hm u v := by
  apply toCont_injective hm; ext x
  simp only [toCont_mul, map_smul, ContinuousMap.smul_apply, smul_eq_mul, _root_.mul_assoc]

/-- Right `ℂ`-scalar compatibility of `mul`. -/
theorem mul_smul_comm {m : ℕ} (hm : d < 2 * m) (c : ℂ) (u v : TorusSobolev d L m) :
    mul hm u (c • v) = c • mul hm u v := by
  apply toCont_injective hm; ext x
  simp only [toCont_mul, map_smul, ContinuousMap.smul_apply, smul_eq_mul]; ring

/-- Left multiplicative identity `constOne d L m` for `mul`. -/
@[simp] theorem constOne_mul {m : ℕ} (hm : d < 2 * m) (u : TorusSobolev d L m) :
    mul hm (constOne d L m) u = u := by
  apply toCont_injective hm; ext x
  simp only [toCont_mul, toCont_constOne, ContinuousMap.one_apply, _root_.one_mul]

/-- Right multiplicative identity `constOne d L m` for `mul`. -/
@[simp] theorem mul_constOne {m : ℕ} (hm : d < 2 * m) (u : TorusSobolev d L m) :
    mul hm u (constOne d L m) = u := by
  apply toCont_injective hm; ext x
  simp only [toCont_mul, toCont_constOne, ContinuousMap.one_apply, _root_.mul_one]

/-- `conj` distributes over `mul`. -/
@[simp] theorem conj_mul {m : ℕ} (hm : d < 2 * m) (u v : TorusSobolev d L m) :
    conj (mul hm u v) = mul hm (conj u) (conj v) := by
  apply toCont_injective hm; ext x; simp only [toCont_conj, toCont_mul, star_mul, _root_.mul_comm]

/-- Multiplication by a Fourier monomial coincides with `mulCharSobolev`. -/
theorem mul_monomial_eq_mulCharSobolev {m : ℕ} (hm : d < 2 * m) (k₀ : Fin d → ℤ)
    (u : TorusSobolev d L m) : mul hm (monomial d L m k₀) u = mulCharSobolev d L m k₀ u := by
  apply TorusSobolev.ext; refine eq_of_mFourierCoeff_eq_periodic hL.out fun k ↦ ?_
  rw [mFourierCoeff_mul, mFourierCoeff_mulCharSobolev]
  have hsingle : (fun j : Fin d → ℤ ↦
        mFourierCoeff (monomial d L m k₀).val j * mFourierCoeff u.val (k - j)) =
      fun j ↦ if j = k₀ then mFourierCoeff u.val (k - k₀) else 0 := by
    funext j; rw [mFourierCoeff_monomial]
    by_cases hj : j = k₀
    · subst hj; simp [Pi.single_eq_same]
    · simp [hj]
  rw [hsingle, tsum_ite_eq]

private theorem isBoundedBilinearMap_mul {m : ℕ} (hm : d < 2 * m) :
    IsBoundedBilinearMap ℂ (fun p : TorusSobolev d L m × TorusSobolev d L m ↦ mul hm p.1 p.2) where
  add_left := add_mul hm
  smul_left := smul_mul_assoc hm
  add_right := mul_add hm
  smul_right := mul_smul_comm hm
  bound := ⟨sobolevAlgConst d L m m, sobolevAlgConst_pos hm hL.out m, fun u v ↦ by
    simpa only [sobolevAlgConst_def] using norm_mul_le hm u v⟩

/-- Continuity of multiplication `(u, v) ↦ mul hm u v` on `TorusSobolev d L m`. -/
theorem continuous_mul {m : ℕ} (hm : d < 2 * m) :
    Continuous (fun p : TorusSobolev d L m × TorusSobolev d L m ↦ mul hm p.1 p.2) :=
  (isBoundedBilinearMap_mul hm).continuous

private def mulCLM {m : ℕ} (hm : d < 2 * m) (a : TorusSobolev d L m) :
    TorusSobolev d L m →L[ℂ] TorusSobolev d L m :=
  (isBoundedBilinearMap_mul hm).toContinuousLinearMap a

private theorem mulCLM_apply {m : ℕ} (hm : d < 2 * m) (a u : TorusSobolev d L m) :
    mulCLM hm a u = mul hm a u := rfl

end Multiplication

/-! ### 5. Powers, CGL Power Nonlinearity, and Sobolev Exponential -/

section NonlinearAndExponential

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {m : ℕ}

/-- Pointwise squared modulus `|u|² = conj u * u` in `TorusSobolev d L m` (`d < 2 * m`). -/
def absSq (hm : d < 2 * m) (u : TorusSobolev d L m) : TorusSobolev d L m := mul hm (conj u) u

/-- Definitional unfolding of `absSq`. -/
theorem absSq_def (hm : d < 2 * m) (u : TorusSobolev d L m) :
    absSq hm u = mul hm (conj u) u := by rfl

/-- Continuous representative of `absSq hm u`. -/
@[simp] theorem toCont_absSq (hm : d < 2 * m) (u : TorusSobolev d L m)
    (x : UnitAddTorus (Fin d)) : toCont hm (absSq hm u) x = ((‖toCont hm u x‖ ^ 2 : ℝ) : ℂ) := by
  rw [absSq_def, toCont_mul, toCont_conj, RCLike.star_def,
    ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

/-- Pointwise a.e. characterization of `absSq hm u`. -/
theorem coeFn_absSq (hm : d < 2 * m) (u : TorusSobolev d L m) :
    ((absSq hm u).val : UnitAddTorus (Fin d) → ℂ) =ᵐ[periodicBoxMeasure d L]
      fun x ↦ ((‖u.val x‖ ^ 2 : ℝ) : ℂ) := by
  filter_upwards [coeFn_toCont hm (absSq hm u), coeFn_toCont hm u] with x hx1 hx2
  rw [hx1, toCont_absSq, ← hx2]

/-- Norm bound for `absSq hm u`. -/
theorem norm_absSq_le (hm : d < 2 * m) (u : TorusSobolev d L m) :
    ‖absSq hm u‖ ≤ sobolevAlgConst d L m m * ‖u‖ ^ 2 := by
  rw [absSq_def, sobolevAlgConst_def]; exact (norm_mul_le hm _ _).trans_eq (by rw [norm_conj]; ring)

/-- `toLower` commutes with `absSq`. -/
theorem toLower_absSq (hm : d < 2 * m) {m₂ : ℕ} (h : m ≤ m₂) (u : TorusSobolev d L m₂) :
    toLower h (absSq (lt_of_lt_of_le hm (Nat.mul_le_mul_left 2 h)) u) =
      absSq hm (toLower h u) := by
  rw [absSq_def, absSq_def, toLower_mul hm h, toLower_conj]

/-- Integer powers `u^n` in `TorusSobolev d L m` (`d < 2 * m`). -/
def pow (hm : d < 2 * m) (u : TorusSobolev d L m) : ℕ → TorusSobolev d L m
  | 0 => constOne d L m
  | n + 1 => mul hm u (pow hm u n)

/-- Zeroth power equals `constOne d L m`. -/
@[simp] theorem pow_zero (hm : d < 2 * m) (u : TorusSobolev d L m) :
    pow hm u 0 = constOne d L m := by rfl

/-- Inductive step for `pow hm u (n + 1)`. -/
@[simp] theorem pow_succ (hm : d < 2 * m) (u : TorusSobolev d L m) (n : ℕ) :
    pow hm u (n + 1) = mul hm u (pow hm u n) := by rfl

/-- First power equals `u`. -/
theorem pow_one (hm : d < 2 * m) (u : TorusSobolev d L m) : pow hm u 1 = u := by
  rw [pow_succ, pow_zero, mul_constOne]

/-- Continuous representative of `pow hm u n`. -/
@[simp] theorem toCont_pow (hm : d < 2 * m) (u : TorusSobolev d L m) (n : ℕ)
    (x : UnitAddTorus (Fin d)) : toCont hm (pow hm u n) x = toCont hm u x ^ n := by
  induction n with
  | zero => simp only [pow_zero, toCont_constOne, ContinuousMap.one_apply, _root_.pow_zero]
  | succ n ih => simp only [pow_succ, toCont_mul, ih, _root_.pow_succ']

/-- Multiplicativity of `pow` in the exponent. -/
theorem pow_add (hm : d < 2 * m) (u : TorusSobolev d L m) (a b : ℕ) :
    pow hm u (a + b) = mul hm (pow hm u a) (pow hm u b) := by
  apply toCont_injective hm; ext x; simp only [toCont_pow, toCont_mul, _root_.pow_add]

/-- Homogeneous scaling of `pow`. -/
theorem pow_smul (hm : d < 2 * m) (c : ℂ) (u : TorusSobolev d L m) (n : ℕ) :
    pow hm (c • u) n = c ^ n • pow hm u n := by
  apply toCont_injective hm; ext x
  simp only [toCont_pow, map_smul, ContinuousMap.smul_apply, smul_eq_mul, mul_pow]

/-- Norm bound for positive powers `0 < n`:
`‖pow hm u n‖ ≤ (sobolevAlgConst d L m m) ^ (n - 1) * ‖u‖ ^ n`. -/
theorem norm_pow_le_of_pos (hm : d < 2 * m) (u : TorusSobolev d L m) {n : ℕ} (hn : 0 < n) :
    ‖pow hm u n‖ ≤ sobolevAlgConst d L m m ^ (n - 1) * ‖u‖ ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction k with
  | zero => simp
  | succ k ih =>
      have ih' := ih (Nat.succ_pos k); rw [pow_succ]
      calc
        ‖mul hm u (pow hm u (k + 1))‖
            ≤ sobolevAlgConst d L m m * ‖u‖ * ‖pow hm u (k + 1)‖ := by
              rw [sobolevAlgConst_def]; exact norm_mul_le hm _ _
        _ ≤ sobolevAlgConst d L m m * ‖u‖ * (sobolevAlgConst d L m m ^ k * ‖u‖ ^ (k + 1)) :=
              mul_le_mul_of_nonneg_left ih' (mul_nonneg (sobolevAlgConst_nonneg d L m m)
                (norm_nonneg _))
        _ = sobolevAlgConst d L m m ^ (k + 1) * ‖u‖ ^ (k + 2) := by
              rw [_root_.pow_succ, _root_.pow_succ]; ring

/-- `toLower` commutes with `pow`. -/
theorem toLower_pow (hm : d < 2 * m) {m₂ : ℕ} (h : m ≤ m₂) (u : TorusSobolev d L m₂) (n : ℕ) :
    toLower h (pow (lt_of_lt_of_le hm (Nat.mul_le_mul_left 2 h)) u n) =
      pow hm (toLower h u) n := by
  induction n with
  | zero => simp
  | succ n ih => simp [toLower_mul hm h, ih]

private theorem continuous_pow (hm : d < 2 * m) (n : ℕ) :
    Continuous (fun u : TorusSobolev d L m ↦ pow hm u n) := by
  induction n with
  | zero => simpa only [pow_zero] using continuous_const
  | succ n ih => exact (continuous_mul hm).comp (continuous_id.prodMk ih)

/-- Complex Ginzburg--Landau power nonlinearity `|u|^{2σ} u` in `TorusSobolev d L m`. -/
def powerNonlin (hm : d < 2 * m) (σ : ℕ) (u : TorusSobolev d L m) : TorusSobolev d L m :=
  mul hm (pow hm (absSq hm u) σ) u

/-- Definitional unfolding of `powerNonlin`. -/
theorem powerNonlin_def (hm : d < 2 * m) (σ : ℕ) (u : TorusSobolev d L m) :
    powerNonlin hm σ u = mul hm (pow hm (absSq hm u) σ) u := by rfl

/-- Continuous representative of `powerNonlin hm σ u`. -/
@[simp] theorem toCont_powerNonlin (hm : d < 2 * m) (σ : ℕ) (u : TorusSobolev d L m)
    (x : UnitAddTorus (Fin d)) :
    toCont hm (powerNonlin hm σ u) x = ((‖toCont hm u x‖ ^ (2 * σ) : ℝ) : ℂ) * toCont hm u x := by
  rw [powerNonlin_def, toCont_mul, toCont_pow, toCont_absSq]
  push_cast; rw [← _root_.pow_mul, _root_.mul_comm 2 σ]

/-- Pointwise a.e. characterization of `powerNonlin hm σ u`. -/
theorem coeFn_powerNonlin (hm : d < 2 * m) (σ : ℕ) (u : TorusSobolev d L m) :
    ((powerNonlin hm σ u).val : UnitAddTorus (Fin d) → ℂ) =ᵐ[periodicBoxMeasure d L]
      fun x ↦ ((‖u.val x‖ ^ (2 * σ) : ℝ) : ℂ) * u.val x := by
  filter_upwards [coeFn_toCont hm (powerNonlin hm σ u), coeFn_toCont hm u] with x hx1 hx2
  rw [hx1, toCont_powerNonlin, ← hx2]

/-- `powerNonlin hm σ 0 = 0`. -/
@[simp] theorem powerNonlin_zero (hm : d < 2 * m) (σ : ℕ) :
    powerNonlin hm σ (0 : TorusSobolev d L m) = 0 := by rw [powerNonlin_def, mul_zero]

/-- `toLower` commutes with `powerNonlin`. -/
theorem toLower_powerNonlin (hm : d < 2 * m) {m₂ : ℕ} (h : m ≤ m₂) (σ : ℕ)
    (u : TorusSobolev d L m₂) :
    toLower h (powerNonlin (lt_of_lt_of_le hm (Nat.mul_le_mul_left 2 h)) σ u) =
      powerNonlin hm σ (toLower h u) := by
  rw [powerNonlin_def, powerNonlin_def, toLower_mul hm h, toLower_pow hm h, toLower_absSq hm h]

/-- Norm estimate `‖powerNonlin hm σ u‖ ≤ sobolevAlgConst d L m m ^ (2 * σ) * ‖u‖ ^ (2 * σ + 1)`. -/
theorem norm_powerNonlin_le (hm : d < 2 * m) (σ : ℕ) (u : TorusSobolev d L m) :
    ‖powerNonlin hm σ u‖ ≤ sobolevAlgConst d L m m ^ (2 * σ) * ‖u‖ ^ (2 * σ + 1) := by
  rcases σ with _ | σ
  · simp [powerNonlin_def]
  · have hpow := norm_pow_le_of_pos hm (absSq hm u) (Nat.succ_pos σ)
    have habs : ‖absSq hm u‖ ^ (σ + 1) ≤ (sobolevAlgConst d L m m * ‖u‖ ^ 2) ^ (σ + 1) :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_absSq_le hm u) (σ + 1)
    rw [powerNonlin_def]
    calc
      ‖mul hm (pow hm (absSq hm u) (σ + 1)) u‖
          ≤ sobolevAlgConst d L m m * ‖pow hm (absSq hm u) (σ + 1)‖ * ‖u‖ := by
            rw [sobolevAlgConst_def]; exact norm_mul_le hm _ _
      _ ≤ sobolevAlgConst d L m m *
            (sobolevAlgConst d L m m ^ σ * (sobolevAlgConst d L m m * ‖u‖ ^ 2) ^ (σ + 1)) *
            ‖u‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg u)
          exact mul_le_mul_of_nonneg_left (hpow.trans (mul_le_mul_of_nonneg_left habs
            (by positivity [sobolevAlgConst_nonneg d L m m]))) (sobolevAlgConst_nonneg d L m m)
      _ = sobolevAlgConst d L m m ^ (2 * (σ + 1)) * ‖u‖ ^ (2 * (σ + 1) + 1) := by
          rw [mul_pow, ← _root_.pow_mul]; ring

private theorem norm_pow_le_uniform (hm : d < 2 * m) (w : TorusSobolev d L m) (k : ℕ) :
    ‖pow hm w k‖ ≤ max ‖constOne d L m‖ 1 * (max (sobolevAlgConst d L m m) 1) ^ k * ‖w‖ ^ k := by
  let M : ℝ := max ‖constOne d L m‖ 1
  let C : ℝ := max (sobolevAlgConst d L m m) 1
  have hC : 0 ≤ C := zero_le_one.trans (le_max_right _ _)
  induction k with
  | zero => simp
  | succ k ih =>
      have hmul : ‖mul hm w (pow hm w k)‖ ≤ C * ‖w‖ * ‖pow hm w k‖ := by
        calc
          ‖mul hm w (pow hm w k)‖ ≤ sobolevAlgConst d L m m * ‖w‖ * ‖pow hm w k‖ := by
            rw [sobolevAlgConst_def]; exact norm_mul_le hm _ _
          _ ≤ C * ‖w‖ * ‖pow hm w k‖ := by gcongr; exact le_max_left _ _
      calc
        ‖pow hm w (k + 1)‖ = ‖mul hm w (pow hm w k)‖ := rfl
        _ ≤ C * ‖w‖ * (M * C ^ k * ‖w‖ ^ k) :=
            hmul.trans (mul_le_mul_of_nonneg_left ih (mul_nonneg hC (norm_nonneg w)))
        _ = M * C ^ (k + 1) * ‖w‖ ^ (k + 1) := by rw [_root_.pow_succ, _root_.pow_succ]; ring

private theorem pow_sub_pow_eq (hm : d < 2 * m) (a b : TorusSobolev d L m) (n : ℕ) :
    pow hm a n - pow hm b n =
      mul hm (a - b) (∑ i ∈ Finset.range n, mul hm (pow hm a i) (pow hm b (n - 1 - i))) := by
  apply toCont_injective hm; ext x
  simp only [map_sub, map_sum, ContinuousMap.sub_apply, ContinuousMap.coe_sum, Finset.sum_apply,
    toCont_pow, toCont_mul]
  exact ((_root_.mul_comm _ _).trans (geom_sum₂_mul (toCont hm a x) (toCont hm b x) n)).symm

/-- Local Lipschitz estimate for `powerNonlin` on `TorusSobolev d L m`. -/
theorem norm_powerNonlin_sub_le (hm : d < 2 * m) (σ : ℕ) :
    ∃ K > 0, ∀ u v : TorusSobolev d L m,
      ‖powerNonlin hm σ u - powerNonlin hm σ v‖ ≤
        K * ‖u - v‖ * ∑ j ∈ Finset.range (2 * σ + 1), ‖u‖ ^ j * ‖v‖ ^ (2 * σ - j) := by
  let M : ℝ := max ‖constOne d L m‖ 1
  let C : ℝ := max (sobolevAlgConst d L m m) 1
  have hM : 1 ≤ M := le_max_right _ _; have hC : 1 ≤ C := le_max_right _ _
  let K₀ : ℝ := C ^ (2 * σ + 4) * M ^ 2
  refine ⟨(2 * σ + 1 : ℝ) * K₀, by positivity, fun u v ↦ ?_⟩
  let S : ℝ := ∑ j ∈ Finset.range (2 * σ + 1), ‖u‖ ^ j * ‖v‖ ^ (2 * σ - j)
  have hS_term (j : ℕ) (hj : j ≤ 2 * σ) : ‖u‖ ^ j * ‖v‖ ^ (2 * σ - j) ≤ S :=
    Finset.single_le_sum (f := fun k ↦ ‖u‖ ^ k * ‖v‖ ^ (2 * σ - k))
      (fun _ _ ↦ mul_nonneg (pow_nonneg (norm_nonneg u) _) (pow_nonneg (norm_nonneg v) _))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  have hmul_C (x y : TorusSobolev d L m) : ‖mul hm x y‖ ≤ C * ‖x‖ * ‖y‖ :=
    (norm_mul_le hm x y).trans (by rw [← sobolevAlgConst_def]; gcongr; exact le_max_left _ _)
  have hpow_abs (w : TorusSobolev d L m) (k : ℕ) :
      ‖pow hm (absSq hm w) k‖ ≤ M * C ^ (2 * k) * ‖w‖ ^ (2 * k) := by
    have habs : ‖absSq hm w‖ ≤ C * ‖w‖ ^ 2 :=
      (norm_absSq_le hm w).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    refine (norm_pow_le_uniform hm _ k).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) habs k) (by positivity : 0 ≤ M * C ^ k)).trans_eq ?_)
    rw [mul_pow, ← _root_.pow_mul, two_mul, _root_.pow_add]; ring
  have habs_diff : ‖absSq hm u - absSq hm v‖ ≤ C * ‖u - v‖ * (‖u‖ + ‖v‖) := by
    have hsplit : absSq hm u - absSq hm v =
        mul hm (conj (u - v)) u + mul hm (conj v) (u - v) := by
      apply toCont_injective hm; ext x; rw [absSq_def, absSq_def]
      simp only [toCont_mul, toCont_conj, map_sub, map_add, ContinuousMap.sub_apply,
        ContinuousMap.add_apply]; ring
    rw [hsplit]; exact (norm_add_le _ _).trans <| (add_le_add (hmul_C _ _) (hmul_C _ _)).trans_eq
      (by rw [norm_conj, norm_conj]; ring)
  have hsplit_P : powerNonlin hm σ u - powerNonlin hm σ v =
      mul hm (pow hm (absSq hm u) σ - pow hm (absSq hm v) σ) u +
        mul hm (pow hm (absSq hm v) σ) (u - v) := by
    apply toCont_injective hm; ext x
    simp only [powerNonlin_def, toCont_mul, map_sub, map_add, ContinuousMap.sub_apply,
      ContinuousMap.add_apply]; ring
  have hterm2 : ‖mul hm (pow hm (absSq hm v) σ) (u - v)‖ ≤ K₀ * ‖u - v‖ * S := by
    have hCpow : C * (M * C ^ (2 * σ)) ≤ K₀ := by
      calc C * (M * C ^ (2 * σ)) = C ^ (2 * σ + 1) * M := by rw [_root_.pow_succ]; ring
        _ ≤ C ^ (2 * σ + 4) * M ^ 2 := mul_le_mul (pow_le_pow_right₀ hC (by omega))
            (by nlinarith) (by positivity) (by positivity)
    exact (hmul_C _ _).trans <|
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow_abs v σ) (by positivity))
        (norm_nonneg _)).trans <|
      (by simp only [_root_.pow_zero, one_mul, Nat.sub_zero]; ring :
        C * (M * C ^ (2 * σ) * ‖v‖ ^ (2 * σ)) * ‖u - v‖ =
          (C * (M * C ^ (2 * σ))) * ‖u - v‖ * (‖u‖ ^ 0 * ‖v‖ ^ (2 * σ - 0))).symm ▸
      mul_le_mul (mul_le_mul_of_nonneg_right hCpow (norm_nonneg _))
        (hS_term 0 (Nat.zero_le _)) (by positivity) (by positivity)
  have hterm1 : ‖mul hm (pow hm (absSq hm u) σ - pow hm (absSq hm v) σ) u‖ ≤
      (2 * σ : ℝ) * K₀ * ‖u - v‖ * S := by
    rw [pow_sub_pow_eq]
    let Q := ∑ i ∈ Finset.range σ,
      mul hm (pow hm (absSq hm u) i) (pow hm (absSq hm v) (σ - 1 - i))
    have hsum_bd : ‖Q‖ * (‖u‖ * (‖u‖ + ‖v‖)) ≤
        ∑ i ∈ Finset.range σ, (C * M ^ 2 * C ^ (2 * σ - 2) * (2 * S)) := by
      refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi' : i < σ := Finset.mem_range.1 hi
      have hc_i : C * (M * C ^ (2 * i)) * (M * C ^ (2 * (σ - 1 - i))) =
          C * M ^ 2 * C ^ (2 * σ - 2) := by
        rw [← show 2 * i + 2 * (σ - 1 - i) = 2 * σ - 2 by omega, _root_.pow_add]; ring
      have huv_S : ‖u‖ ^ (2 * i) * ‖v‖ ^ (2 * (σ - 1 - i)) * (‖u‖ * (‖u‖ + ‖v‖)) ≤ 2 * S := by
        calc
          ‖u‖ ^ (2 * i) * ‖v‖ ^ (2 * (σ - 1 - i)) * (‖u‖ * (‖u‖ + ‖v‖))
              = ‖u‖ ^ (2 * i + 2) * ‖v‖ ^ (2 * σ - (2 * i + 2)) +
                  ‖u‖ ^ (2 * i + 1) * ‖v‖ ^ (2 * σ - (2 * i + 1)) := by
                rw [← show 2 * (σ - 1 - i) = 2 * σ - (2 * i + 2) by omega,
                  ← show 2 * (σ - 1 - i) + 1 = 2 * σ - (2 * i + 1) by omega,
                  _root_.pow_succ, _root_.pow_succ, _root_.pow_succ]; ring
          _ ≤ S + S := add_le_add (hS_term (2 * i + 2) (by omega)) (hS_term (2 * i + 1) (by omega))
          _ = 2 * S := by ring
      have hm_i : ‖mul hm (pow hm (absSq hm u) i) (pow hm (absSq hm v) (σ - 1 - i))‖ ≤
          C * M ^ 2 * C ^ (2 * σ - 2) * (‖u‖ ^ (2 * i) * ‖v‖ ^ (2 * (σ - 1 - i))) :=
        (hmul_C _ _).trans <| (mul_le_mul (mul_le_mul_of_nonneg_left (hpow_abs u i) (by positivity))
          (hpow_abs v (σ - 1 - i)) (norm_nonneg _) (by positivity)).trans_eq (by rw [← hc_i]; ring)
      exact (mul_le_mul_of_nonneg_right hm_i (by positivity)).trans <|
        (mul_le_mul_of_nonneg_left huv_S (by positivity)).trans_eq' (by ring)
    have hC_step : C ^ 2 * (C * (C * M ^ 2 * C ^ (2 * σ - 2))) ≤ K₀ := by
      rw [show C ^ 2 * (C * (C * M ^ 2 * C ^ (2 * σ - 2))) = C ^ (4 + (2 * σ - 2)) * M ^ 2 by
        rw [_root_.pow_add]; ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC (by omega)) (by positivity)
    calc
      ‖mul hm (mul hm (absSq hm u - absSq hm v) Q) u‖
          ≤ C * (C * (C * ‖u - v‖ * (‖u‖ + ‖v‖)) * ‖Q‖) * ‖u‖ := by
            refine (hmul_C _ _).trans ?_; gcongr; exact (hmul_C _ _).trans (by gcongr)
      _ = C ^ 3 * ‖u - v‖ * (‖Q‖ * (‖u‖ * (‖u‖ + ‖v‖))) := by ring
      _ ≤ C ^ 3 * ‖u - v‖ * ∑ i ∈ Finset.range σ, (C * M ^ 2 * C ^ (2 * σ - 2) * (2 * S)) :=
          mul_le_mul_of_nonneg_left hsum_bd (by positivity)
      _ = (2 * σ : ℝ) * (C ^ 2 * (C * (C * M ^ 2 * C ^ (2 * σ - 2)))) * ‖u - v‖ * S := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ (2 * σ : ℝ) * K₀ * ‖u - v‖ * S := by gcongr
  rw [hsplit_P]; exact (norm_add_le _ _).trans <| (add_le_add hterm1 hterm2).trans_eq (by ring)

private theorem norm_exp_succ_term_le (hm : d < 2 * m) (R : ℝ) {u : TorusSobolev d L m}
    (hu : ‖u‖ ≤ R) (n : ℕ) :
    ‖((Nat.factorial (n + 1) : ℂ)⁻¹) • pow hm u (n + 1)‖ ≤
      (sobolevAlgConst d L m m)⁻¹ *
        ((sobolevAlgConst d L m m * R) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) := by
  let C : ℝ := sobolevAlgConst d L m m
  have hC : 0 < C := sobolevAlgConst_pos hm hL.out m
  have hR : 0 ≤ R := (norm_nonneg u).trans hu
  have hpow := norm_pow_le_of_pos hm u (Nat.succ_pos n)
  rw [Nat.succ_sub_one] at hpow; rw [norm_smul, norm_inv, Complex.norm_natCast]
  calc
    (Nat.factorial (n + 1) : ℝ)⁻¹ * ‖pow hm u (n + 1)‖
        ≤ (Nat.factorial (n + 1) : ℝ)⁻¹ * (C ^ n * ‖u‖ ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ (Nat.factorial (n + 1) : ℝ)⁻¹ * (C ^ n * R ^ (n + 1)) := by gcongr
    _ = C⁻¹ * ((C * R) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) := by
          rw [_root_.pow_succ, mul_pow, _root_.pow_succ, _root_.pow_succ]; field_simp [hC.ne']

private theorem norm_exp_term_le (hm : d < 2 * m) (R : ℝ) {u : TorusSobolev d L m} (hu : ‖u‖ ≤ R)
    (n : ℕ) : ‖((Nat.factorial n : ℂ)⁻¹) • pow hm u n‖ ≤
      max ‖constOne d L m‖ (sobolevAlgConst d L m m)⁻¹ *
        ((sobolevAlgConst d L m m * R) ^ n / (Nat.factorial n : ℝ)) := by
  have hR : 0 ≤ R := (norm_nonneg u).trans hu
  have hC := sobolevAlgConst_nonneg d L m m
  rcases n with _ | n
  · simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero,
      _root_.pow_zero, div_one, mul_one]; exact le_max_left _ _
  · exact (norm_exp_succ_term_le hm R hu n).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

private theorem summable_exp_term (hm : d < 2 * m) (u : TorusSobolev d L m) :
    Summable fun n : ℕ ↦ ((Nat.factorial n : ℂ)⁻¹) • pow hm u n :=
  Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ norm_exp_term_le hm ‖u‖ le_rfl n)
    ((Real.summable_pow_div_factorial (sobolevAlgConst d L m m * ‖u‖)).mul_left _)

/-- Sobolev exponential `exp(u) = ∑' n, (n!)⁻¹ • u^n` on `TorusSobolev d L m` (`d < 2 * m`). -/
def exp (hm : d < 2 * m) (u : TorusSobolev d L m) : TorusSobolev d L m :=
  ∑' n : ℕ, ((Nat.factorial n : ℂ)⁻¹) • pow hm u n

/-- Definitional unfolding of `TorusSobolev.exp`. -/
theorem exp_def (hm : d < 2 * m) (u : TorusSobolev d L m) :
    exp hm u = ∑' n : ℕ, ((Nat.factorial n : ℂ)⁻¹) • pow hm u n := by rfl

/-- Continuous representative of `exp hm u` equals `Complex.exp (toCont hm u x)`. -/
@[simp] theorem toCont_exp (hm : d < 2 * m) (u : TorusSobolev d L m) (x : UnitAddTorus (Fin d)) :
    toCont hm (exp hm u) x = Complex.exp (toCont hm u x) := by
  let Lx : TorusSobolev d L m →L[ℂ] ℂ := (ContinuousMap.evalCLM ℂ x).comp (toCont hm)
  have hsum : toCont hm (exp hm u) x = ∑' n : ℕ, Lx (((Nat.factorial n : ℂ)⁻¹) • pow hm u n) := by
    change Lx (exp hm u) = _; rw [exp_def]; exact Lx.map_tsum (summable_exp_term hm u)
  rw [hsum, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  refine tsum_congr fun n ↦ ?_
  simp only [Lx, ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply, map_smul,
    smul_eq_mul, toCont_pow, div_eq_inv_mul]

/-- Pointwise a.e. characterization of `exp hm u`. -/
theorem coeFn_exp (hm : d < 2 * m) (u : TorusSobolev d L m) :
    ((exp hm u).val : UnitAddTorus (Fin d) → ℂ) =ᵐ[periodicBoxMeasure d L]
      fun x ↦ Complex.exp (u.val x) := by
  filter_upwards [coeFn_toCont hm (exp hm u), coeFn_toCont hm u] with x hx1 hx2
  rw [hx1, toCont_exp, ← hx2]

/-- `exp hm 0 = constOne d L m`. -/
@[simp] theorem exp_zero (hm : d < 2 * m) : exp hm (0 : TorusSobolev d L m) = constOne d L m := by
  apply toCont_injective hm; ext x
  simp only [toCont_exp, map_zero, ContinuousMap.zero_apply, Complex.exp_zero,
    toCont_constOne, ContinuousMap.one_apply]

/-- Functional equation `mul hm (exp hm u) (exp hm v) = exp hm (u + v)`. -/
theorem exp_add (hm : d < 2 * m) (u v : TorusSobolev d L m) :
    mul hm (exp hm u) (exp hm v) = exp hm (u + v) := by
  apply toCont_injective hm; ext x
  simp only [toCont_mul, toCont_exp, map_add, ContinuousMap.add_apply, Complex.exp_add]

/-- Inverse property `mul hm (exp hm u) (exp hm (-u)) = constOne d L m`. -/
@[simp] theorem mul_exp_neg_self (hm : d < 2 * m) (u : TorusSobolev d L m) :
    mul hm (exp hm u) (exp hm (-u)) = constOne d L m := by rw [exp_add, add_neg_cancel, exp_zero]

/-- `toLower` commutes with `exp`. -/
theorem toLower_exp (hm : d < 2 * m) {m₂ : ℕ} (h : m ≤ m₂) (u : TorusSobolev d L m₂) :
    toLower h (exp (lt_of_lt_of_le hm (Nat.mul_le_mul_left 2 h)) u) = exp hm (toLower h u) := by
  apply toCont_injective hm; ext x
  rw [toCont_toLower hm h, toCont_exp, toCont_exp, toCont_toLower hm h]

/-- Norm bound for `exp hm u`, bounded by
`‖constOne d L m‖ + (sobolevAlgConst d L m m)⁻¹ * (Real.exp (sobolevAlgConst d L m m * ‖u‖) - 1)`.
-/
theorem norm_exp_le (hm : d < 2 * m) (u : TorusSobolev d L m) :
    ‖exp hm u‖ ≤ ‖constOne d L m‖ +
      (sobolevAlgConst d L m m)⁻¹ * (Real.exp (sobolevAlgConst d L m m * ‖u‖) - 1) := by
  let C : ℝ := sobolevAlgConst d L m m
  have hnorm_sum : Summable fun n : ℕ ↦ ‖((Nat.factorial n : ℂ)⁻¹) • pow hm u n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ norm_exp_term_le hm ‖u‖ le_rfl n)
      ((Real.summable_pow_div_factorial (C * ‖u‖)).mul_left _)
  have hexp_tail :
      ∑' n : ℕ, (C * ‖u‖) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) = Real.exp (C * ‖u‖) - 1 := by
    have hfull : HasSum (fun n : ℕ ↦ (C * ‖u‖) ^ n / (Nat.factorial n : ℝ))
        (Real.exp (C * ‖u‖)) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (C * ‖u‖)
    have hsplit := hfull.summable.tsum_eq_zero_add; rw [hfull.tsum_eq] at hsplit
    simp only [_root_.pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hsplit; linarith
  have h0 : ((Nat.factorial 0 : ℂ)⁻¹) • pow hm u 0 = constOne d L m := by
    rw [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero]
    apply toCont_injective hm; ext x
    simp only [map_smul, ContinuousMap.smul_apply, smul_eq_mul, one_mul]
  calc
    ‖exp hm u‖ ≤ ∑' n : ℕ, ‖((Nat.factorial n : ℂ)⁻¹) • pow hm u n‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ = ‖constOne d L m‖ + ∑' n : ℕ, ‖((Nat.factorial (n + 1) : ℂ)⁻¹) • pow hm u (n + 1)‖ := by
        rw [hnorm_sum.tsum_eq_zero_add, h0]
    _ ≤ ‖constOne d L m‖ +
          ∑' n : ℕ, C⁻¹ * ((C * ‖u‖) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) :=
        add_le_add le_rfl ((hnorm_sum.comp_injective Nat.succ_injective).tsum_le_tsum
          (norm_exp_succ_term_le hm ‖u‖ le_rfl)
          (((Real.summable_pow_div_factorial (C * ‖u‖)).comp_injective
            Nat.succ_injective).mul_left C⁻¹))
    _ = ‖constOne d L m‖ + C⁻¹ * (Real.exp (C * ‖u‖) - 1) := by rw [tsum_mul_left, hexp_tail]

/-- Continuity of `TorusSobolev.exp hm`. -/
theorem continuous_exp (hm : d < 2 * m) : Continuous (exp (d := d) (L := L) hm) := by
  rw [continuous_iff_continuousAt]; intro u₀
  let M₀ : ℝ := max ‖constOne d L m‖ (sobolevAlgConst d L m m)⁻¹
  let maj : ℕ → ℝ := fun n ↦
    M₀ * ((sobolevAlgConst d L m m * (‖u₀‖ + 1)) ^ n / (Nat.factorial n : ℝ))
  have hcon : ContinuousOn (exp hm) (Metric.ball u₀ 1) := by
    refine continuousOn_tsum (u := maj)
      (fun n ↦ (continuous_const_smul ((Nat.factorial n : ℂ)⁻¹)).comp (continuous_pow hm n)
        |>.continuousOn)
      ((Real.summable_pow_div_factorial (sobolevAlgConst d L m m * (‖u₀‖ + 1))).mul_left M₀)
      fun n u hu ↦ ?_
    have hd : ‖u - u₀‖ < 1 := by simpa [dist_eq_norm] using hu
    exact norm_exp_term_le hm (‖u₀‖ + 1) (by linarith [norm_sub_norm_le u u₀]) n
  exact hcon.continuousAt (Metric.ball_mem_nhds u₀ zero_lt_one)

/-- Directional differentiability of `s ↦ exp hm ((s : ℂ) • a)`:
`HasDerivAt (fun s : ℝ ↦ exp hm ((s : ℂ) • a)) (mul hm a (exp hm ((t : ℂ) • a))) t`. -/
theorem hasDerivAt_exp_smul (hm : d < 2 * m) (a : TorusSobolev d L m) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ exp hm ((s : ℂ) • a)) (mul hm a (exp hm ((t : ℂ) • a))) t := by
  let g : ℕ → ℝ → TorusSobolev d L m := fun n s ↦
    (((Nat.factorial n : ℂ)⁻¹) * (s : ℂ) ^ n) • pow hm a n
  let g' : ℕ → ℝ → TorusSobolev d L m := fun n s ↦
    if n = 0 then 0 else (((Nat.factorial (n - 1) : ℂ)⁻¹) * (s : ℂ) ^ (n - 1)) • pow hm a n
  have hfun : (fun s : ℝ ↦ exp hm ((s : ℂ) • a)) = fun s ↦ ∑' n : ℕ, g n s := by
    funext s; rw [exp_def]; exact tsum_congr fun n ↦ by rw [pow_smul, smul_smul]
  have hderiv (n : ℕ) (s : ℝ) (_ : s ∈ Metric.ball t 1) : HasDerivAt (g n) (g' n s) s := by
    rcases n with _ | n
    · simp only [g, g', ↓reduceIte, _root_.pow_zero, mul_one]; exact hasDerivAt_const s _
    · simp only [g, g', Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
      have hpow : HasDerivAt (fun r : ℝ ↦ (r : ℂ) ^ (n + 1))
          (((n + 1 : ℕ) : ℂ) * (s : ℂ) ^ n * 1) s :=
        (hasDerivAt_pow (n + 1) (s : ℂ)).comp s Complex.ofRealCLM.hasDerivAt
      have hfac : ((Nat.factorial (n + 1) : ℂ)⁻¹) * (((n + 1 : ℕ) : ℂ) * (s : ℂ) ^ n * 1) =
          ((Nat.factorial n : ℂ)⁻¹) * (s : ℂ) ^ n := by
        rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
        have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
        calc
          ((n + 1 : ℕ) : ℂ)⁻¹ * (Nat.factorial n : ℂ)⁻¹ * (((n + 1 : ℕ) : ℂ) * (s : ℂ) ^ n * 1)
              = (((n + 1 : ℕ) : ℂ)⁻¹ * ((n + 1 : ℕ) : ℂ)) *
                  ((Nat.factorial n : ℂ)⁻¹ * (s : ℂ) ^ n) := by ring
          _ = (Nat.factorial n : ℂ)⁻¹ * (s : ℂ) ^ n := by rw [inv_mul_cancel₀ hn1, one_mul]
      exact (hfac ▸ hpow.const_mul ((Nat.factorial (n + 1) : ℂ)⁻¹)).smul_const (pow hm a (n + 1))
  let C : ℝ := max (sobolevAlgConst d L m m) 1
  let M : ℝ := max ‖constOne d L m‖ 1
  let R : ℝ := |t| + 1
  let u_bd : ℕ → ℝ := fun n ↦ if n = 0 then 0 else
    M * C * ‖a‖ * ((C * R * ‖a‖) ^ (n - 1) / (Nat.factorial (n - 1) : ℝ))
  have hu_sum : Summable u_bd := by
    rw [← summable_nat_add_iff 1]
    exact ((Real.summable_pow_div_factorial (C * R * ‖a‖)).mul_left (M * C * ‖a‖)).congr fun k ↦ by
      simp only [u_bd, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  have hbd (n : ℕ) (s : ℝ) (hs : s ∈ Metric.ball t 1) : ‖g' n s‖ ≤ u_bd n := by
    rcases n with _ | n
    · simp [g', u_bd]
    · simp only [g', u_bd, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
      have hd : |s - t| < 1 := by simpa [Real.dist_eq] using hs
      have htri : |s| ≤ |s - t| + |t| := by simpa using abs_add_le (s - t) t
      have hs_le : |s| ≤ R := by linarith
      have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      rw [norm_smul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, Complex.norm_real,
        Real.norm_eq_abs]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg s) hs_le n)
        (by positivity)) (norm_pow_le_uniform hm a (n + 1)) (norm_nonneg _)
        (by positivity)).trans_eq (by rw [mul_pow, mul_pow, _root_.pow_succ, _root_.pow_succ]; ring)
  have hg0 : Summable fun n : ℕ ↦ g n t := by
    rw [show (fun n : ℕ ↦ g n t) = fun n ↦ ((Nat.factorial n : ℂ)⁻¹) • pow hm ((t : ℂ) • a) n from
      funext fun n ↦ by
        change (((Nat.factorial n : ℂ)⁻¹) * (t : ℂ) ^ n) • pow hm a n = _; rw [pow_smul, smul_smul]]
    exact summable_exp_term hm ((t : ℂ) • a)
  have htsum_deriv := hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_ball
    (convex_ball t 1).isPreconnected hderiv hbd (mem_ball_self zero_lt_one) hg0
    (mem_ball_self zero_lt_one)
  rw [← hfun] at htsum_deriv
  have hsum_eq : ∑' n : ℕ, g' n t = mul hm a (exp hm ((t : ℂ) • a)) := by
    have hsum_g' : Summable fun n : ℕ ↦ g' n t :=
      Summable.of_norm_bounded hu_sum fun n ↦ hbd n t (mem_ball_self zero_lt_one)
    rw [hsum_g'.tsum_eq_zero_add, show g' 0 t = 0 by simp [g'], zero_add]
    simp_rw [show ∀ k : ℕ, g' (k + 1) t =
        mulCLM hm a (((Nat.factorial k : ℂ)⁻¹) • pow hm ((t : ℂ) • a) k) from fun k ↦ by
      simp only [g', Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, mulCLM_apply, pow_succ,
        pow_smul, mul_smul_comm, smul_smul]]
    rw [← (mulCLM hm a).map_tsum (summable_exp_term hm ((t : ℂ) • a)), mulCLM_apply, exp_def]
  rwa [hsum_eq] at htsum_deriv

end NonlinearAndExponential

/-! ### 6. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete evaluation of `mul`, `conj`, `absSq`, `powerNonlin 1`, and `exp` on
`TorusSobolev 1 (2 * Real.pi) 1` (`1 < 2`). -/
theorem witness_sobolevAlgebra_two_pi_dim1 :
    let _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
    let hm : 1 < 2 * 1 := by omega
    let e₁ : TorusSobolev 1 (2 * Real.pi) 1 := monomial 1 (2 * Real.pi) 1 ![1]
    let e₂ : TorusSobolev 1 (2 * Real.pi) 1 := monomial 1 (2 * Real.pi) 1 ![2]
    let eNeg₁ : TorusSobolev 1 (2 * Real.pi) 1 := monomial 1 (2 * Real.pi) 1 ![-1]
    let one : TorusSobolev 1 (2 * Real.pi) 1 := constOne 1 (2 * Real.pi) 1
    mul hm e₁ e₁ = e₂ ∧ conj e₁ = eNeg₁ ∧ absSq hm e₁ = one ∧
      powerNonlin hm 1 ((2 : ℂ) • e₁) = (8 : ℂ) • e₁ ∧
      toCont hm (powerNonlin hm 1 (e₁ + one)) 0 = 8 ∧
      mFourierCoeff (exp hm e₁).val ![2] = (2 : ℂ)⁻¹ ∧
      mFourierCoeff (exp hm e₁).val ![-1] = 0 ∧
      toCont hm (exp hm e₁) 0 = Complex.exp 1 := by
  have h2pi : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hm : 1 < 2 * 1 := by omega
  let e₁ : TorusSobolev 1 (2 * Real.pi) 1 := monomial 1 (2 * Real.pi) 1 ![1]
  have hpow_e₁ (n : ℕ) : pow hm e₁ n = monomial 1 (2 * Real.pi) 1 ![n] := by
    induction n with
    | zero =>
        rw [pow_zero, constOne_def, const_def, one_smul]
        congr 1; ext i; fin_cases i; rfl
    | succ n ih =>
        rw [pow_succ, ih]; dsimp only [e₁]; apply toCont_injective hm; ext x
        simp only [toCont_mul, toCont_monomial]; rw [← mFourier_add]
        refine congrArg (fun k : Fin 1 → ℤ ↦ mFourier k x) (funext fun i ↦ ?_)
        fin_cases i; change (1 : ℤ) + (n : ℤ) = ((n + 1 : ℕ) : ℤ); push_cast; ring
  have hexp_coeff (k : Fin 1 → ℤ) : mFourierCoeff (exp hm e₁).val k =
      ∑' n : ℕ, ((Nat.factorial n : ℂ)⁻¹) * mFourierCoeff (pow hm e₁ n).val k := by
    simpa only [coeffCLM_apply, map_smul, smul_eq_mul] using
      (congrArg (coeffCLM k) (exp_def hm e₁)).trans
        ((coeffCLM k).map_tsum (summable_exp_term hm e₁))
  have hm0 : mFourier (![1] : Fin 1 → ℤ) (0 : UnitAddTorus (Fin 1)) = 1 := by
    change mFourier (![1] : Fin 1 → ℤ) (fun i ↦ ((0 : Fin 1 → ℝ) i : UnitAddCircle)) = 1
    rw [TauCeti.UnitAddTorus.mFourier_coe_apply]; simp
  have hne1 {a b : ℤ} (h : a ≠ b) : (![a] : Fin 1 → ℤ) ≠ ![b] :=
    fun eq ↦ h (by simpa only [Matrix.cons_val_zero] using congrFun eq 0)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply toCont_injective hm; ext x
    simp only [toCont_mul, toCont_monomial]; rw [← mFourier_add,
      show (![1] + ![1] : Fin 1 → ℤ) = ![2] from funext fun i ↦ by fin_cases i; norm_num]
  · apply TorusSobolev.ext; refine eq_of_mFourierCoeff_eq_periodic h2pi.out fun k ↦ ?_
    simp only [mFourierCoeff_conj, mFourierCoeff_monomial]
    have hneg : -k = ![1] ↔ k = ![-1] := by
      constructor <;> intro h <;> ext i <;> fin_cases i <;> have h0 := congrFun h 0 <;>
        simp only [Pi.neg_apply, Fin.zero_eta, Matrix.cons_val_zero] at h0 ⊢ <;> omega
    by_cases hk : k = ![-1]
    · rw [hneg.2 hk, hk, Pi.single_eq_same, Pi.single_eq_same, map_one]
    · rw [Pi.single_eq_of_ne (mt hneg.1 hk), Pi.single_eq_of_ne hk, map_zero]
  · apply toCont_injective hm; ext x
    simp only [toCont_absSq, toCont_monomial, toCont_constOne, ContinuousMap.one_apply,
      norm_mFourier_apply]; norm_num
  · apply toCont_injective hm; ext x
    simp only [toCont_powerNonlin, map_smul, ContinuousMap.smul_apply, toCont_monomial,
      smul_eq_mul, norm_mul, norm_mFourier_apply, mul_one]; norm_num; ring
  · simp only [toCont_powerNonlin, map_add, ContinuousMap.add_apply, toCont_monomial,
      toCont_constOne, ContinuousMap.one_apply, hm0]; norm_num
  · rw [hexp_coeff]; simp_rw [show ∀ n : ℕ, ((Nat.factorial n : ℂ)⁻¹) *
        mFourierCoeff (pow hm e₁ n).val ![2] = if n = 2 then (2 : ℂ)⁻¹ else 0 from fun n ↦ by
      rw [hpow_e₁, mFourierCoeff_monomial]
      by_cases hn : n = 2
      · subst hn; norm_num [Nat.factorial, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne (hne1 (by omega)), MulZeroClass.mul_zero,
          ite_eq_right_iff.2 fun h ↦ absurd h hn], tsum_ite_eq]
  · rw [hexp_coeff]; simp_rw [show ∀ n : ℕ,
        ((Nat.factorial n : ℂ)⁻¹) * mFourierCoeff (pow hm e₁ n).val ![-1] = 0 from fun n ↦ by
      rw [hpow_e₁, mFourierCoeff_monomial, Pi.single_eq_of_ne (hne1 (by omega)),
        MulZeroClass.mul_zero], tsum_zero]
  · simp only [toCont_exp, toCont_monomial, hm0]
end Witnesses
end TorusSobolev
end UnitAddTorus
