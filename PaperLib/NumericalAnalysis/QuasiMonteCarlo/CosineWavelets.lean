module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Fourier.CosineSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Half-Period Cosine Scaling Functions and Wavelets

This module develops the foundational Hilbert-space and reproducing-kernel theory of half-period
cosine scaling functions and interpolating kernels on a bounded interval `[a, b]` (`a < b`),
following Fischer and Prestin (1997) and Chau and Oosterlee (2018).

On `[a, b]`, the normalized half-period cosine functions
`φ_0(y) = 1 / √2` and `φ_k(y) = cos(k π (y - a) / (b - a))` (`k ≥ 1`) form an orthonormal family
with respect to the normalized inner product `⟨f, g⟩_{a,b} = (2 / (b - a)) ∫_a^b f(y) g(y) dy`.
For `N' ≥ 1`, their span `V_{N'}` is an `N'`-dimensional reproducing kernel Hilbert space whose
reproducing kernel at the midpoint-type nodes `x_r = a + ((2r - 1) / (2N')) (b - a)` (`1 ≤ r ≤ N'`)
satisfies the cardinal interpolation property `K_{N'}(x_r, x_q) = (N' / 2) δ_{r,q}`, yields the
unique minimum-norm interpolant in `V_{N'}`, and forms an orthogonal basis of `V_{N'}`.

## Main declarations

- `QMC.halfPeriodInner`, `QMC.halfPeriodNorm`: the normalized half-period inner product and induced
  norm on `[a, b]`, with linearity, symmetry, nonnegativity, and Cauchy–Schwarz inequality.
- `QMC.halfPeriodBasisFun`, `QMC.halfPeriodSubspace`: the orthonormal half-period cosine basis
  and its `N'`-dimensional span `V_{N'}`.
- `QMC.cosineWaveletNode`, `QMC.cosineWaveletKernel`: the midpoint-type quadrature/interpolation
  nodes `x_r ∈ (a, b)` and the half-period Dirichlet-type reproducing kernel `K_{N'}(x, x_r)`.
- `QMC.cosineWaveletKernel_eq_sum_cos`, `QMC.cosineWaveletKernel_eq_sin_div`,
  `QMC.cosineWaveletKernel_at_node`: product-to-sum expansion, closed-form Dirichlet quotient
  formula, and cardinal orthogonality at the nodes `x_r`.
- `QMC.halfPeriodInner_eq_eval_node`, `QMC.halfPeriodInner_cosineWaveletKernel`,
  `QMC.cosineWaveletKernel_min_norm`, `QMC.cosineWaveletKernel_linearIndependent`,
  `QMC.span_cosineWaveletKernel_eq`: the reproducing property on `V_{N'}`, mutual inner products
  of kernels, minimal norm of the Lagrange interpolant `(2 / N') K_{N'}(·, x_r)`, and the kernel
  basis theorem for `V_{N'}`.
- `QMC.cosineWavelet_witness_nontrivial`: explicit non-degeneracy verification on `[0, 1]` with
  `N' = 2`.

## References

- P. Fischer and J. Prestin, *Wavelets Based on Orthogonal Polynomials*, Math. Comp. 66 (1997),
  no. 220, 1593–1618.
- K. W. Chau and C. W. Oosterlee, *On the wavelet-based SWIFT method for backward stochastic
  differential equations*, Int. J. Comput. Math. 95 (2018), no. 9, 1791–1815.
-/

public section

open scoped BigOperators
open MeasureTheory Set

namespace QMC

/-! ### 1. Half-Period Inner Product and Norm -/

/-- The normalized half-period inner product `(2 / (b - a)) ∫_a^b f(y) g(y) dy` on `[a, b]`. -/
@[expose] noncomputable def halfPeriodInner (a b : ℝ) (f g : ℝ → ℝ) : ℝ :=
  (2 / (b - a)) * ∫ y in a..b, f y * g y

/-- Definitional unfolding of `QMC.halfPeriodInner`. -/
theorem halfPeriodInner_def (a b : ℝ) (f g : ℝ → ℝ) :
    halfPeriodInner a b f g = (2 / (b - a)) * ∫ y in a..b, f y * g y := rfl

/-- Symmetry of the half-period inner product. -/
theorem halfPeriodInner_symm (a b : ℝ) (f g : ℝ → ℝ) :
    halfPeriodInner a b f g = halfPeriodInner a b g f := by
  simp only [halfPeriodInner_def]
  congr 1
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  ring

/-- Left additivity of `QMC.halfPeriodInner` under interval integrability. -/
theorem halfPeriodInner_add_left (a b : ℝ) {f₁ f₂ g : ℝ → ℝ}
    (hf₁ : IntervalIntegrable (fun y ↦ f₁ y * g y) volume a b)
    (hf₂ : IntervalIntegrable (fun y ↦ f₂ y * g y) volume a b) :
    halfPeriodInner a b (f₁ + f₂) g = halfPeriodInner a b f₁ g + halfPeriodInner a b f₂ g := by
  simp only [halfPeriodInner_def, Pi.add_apply, add_mul]
  rw [intervalIntegral.integral_add hf₁ hf₂, mul_add]

/-- Right additivity of `QMC.halfPeriodInner` under interval integrability. -/
theorem halfPeriodInner_add_right (a b : ℝ) {f g₁ g₂ : ℝ → ℝ}
    (hg₁ : IntervalIntegrable (fun y ↦ f y * g₁ y) volume a b)
    (hg₂ : IntervalIntegrable (fun y ↦ f y * g₂ y) volume a b) :
    halfPeriodInner a b f (g₁ + g₂) = halfPeriodInner a b f g₁ + halfPeriodInner a b f g₂ := by
  rw [halfPeriodInner_symm a b f (g₁ + g₂), halfPeriodInner_symm a b f g₁,
    halfPeriodInner_symm a b f g₂]
  refine halfPeriodInner_add_left a b ?_ ?_
  · simpa only [mul_comm] using hg₁
  · simpa only [mul_comm] using hg₂

/-- Left scalar multiplication compatibility of `QMC.halfPeriodInner`. -/
@[simp]
theorem halfPeriodInner_smul_left (a b c : ℝ) (f g : ℝ → ℝ) :
    halfPeriodInner a b (c • f) g = c * halfPeriodInner a b f g := by
  simp only [halfPeriodInner_def, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  ring

/-- Right scalar multiplication compatibility of `QMC.halfPeriodInner`. -/
@[simp]
theorem halfPeriodInner_smul_right (a b c : ℝ) (f g : ℝ → ℝ) :
    halfPeriodInner a b f (c • g) = c * halfPeriodInner a b f g := by
  rw [halfPeriodInner_symm a b f (c • g), halfPeriodInner_smul_left, halfPeriodInner_symm]

/-- Nonnegativity of the diagonal half-period inner product when `a ≤ b`. -/
theorem halfPeriodInner_self_nonneg {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    0 ≤ halfPeriodInner a b f f := by
  rw [halfPeriodInner_def]
  refine mul_nonneg (div_nonneg zero_le_two (sub_nonneg.mpr hab)) ?_
  exact intervalIntegral.integral_nonneg hab fun y _ ↦ mul_self_nonneg (f y)

/-- Cauchy–Schwarz inequality for `QMC.halfPeriodInner` on `[a, b]` (`a ≤ b`). -/
theorem halfPeriodInner_cauchy_schwarz {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable (fun y ↦ f y ^ 2) volume a b)
    (hg : IntervalIntegrable (fun y ↦ g y ^ 2) volume a b)
    (hfg : IntervalIntegrable (fun y ↦ f y * g y) volume a b) :
    (halfPeriodInner a b f g) ^ 2 ≤ halfPeriodInner a b f f * halfPeriodInner a b g g := by
  set A : ℝ := halfPeriodInner a b f f
  set B : ℝ := halfPeriodInner a b f g
  set C : ℝ := halfPeriodInner a b g g
  have hA : 0 ≤ A := halfPeriodInner_self_nonneg hab f
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * B + C := by
    intro t
    have hnonneg := halfPeriodInner_self_nonneg hab (t • f + g)
    have hexp : halfPeriodInner a b (t • f + g) (t • f + g) = t ^ 2 * A + 2 * t * B + C := by
      have hi1 : IntervalIntegrable (fun y ↦ (t • f) y * (t • f) y) volume a b := by
        have h1 : (fun y ↦ (t • f) y * (t • f) y) = fun y ↦ (t ^ 2) * f y ^ 2 := by
          ext y; simp only [Pi.smul_apply, smul_eq_mul]; ring
        rw [h1]
        exact hf.const_mul (t ^ 2)
      have hi2 : IntervalIntegrable (fun y ↦ (t • f) y * g y) volume a b := by
        have h2 : (fun y ↦ (t • f) y * g y) = fun y ↦ t * (f y * g y) := by
          ext y; simp only [Pi.smul_apply, smul_eq_mul]; ring
        rw [h2]
        exact hfg.const_mul t
      have hi3 : IntervalIntegrable (fun y ↦ g y * (t • f) y) volume a b := by
        simpa only [mul_comm] using hi2
      have hi4 : IntervalIntegrable (fun y ↦ g y * g y) volume a b := by
        simpa only [sq] using hg
      have hi_l : IntervalIntegrable (fun y ↦ (t • f) y * (t • f + g) y) volume a b := by
        simpa only [Pi.add_apply, mul_add] using hi1.add hi2
      have hi_r : IntervalIntegrable (fun y ↦ g y * (t • f + g) y) volume a b := by
        simpa only [Pi.add_apply, mul_add] using hi3.add hi4
      rw [halfPeriodInner_add_left a b hi_l hi_r,
        halfPeriodInner_add_right a b hi1 hi2, halfPeriodInner_add_right a b hi3 hi4,
        halfPeriodInner_smul_left, halfPeriodInner_smul_right,
        halfPeriodInner_smul_left, halfPeriodInner_smul_right,
        halfPeriodInner_symm a b g f]
      simp only [A, B, C]
      ring
    linarith
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · have hB0 : B = 0 := by
      by_contra hBne
      have hval := hquad (-(C + 1) / (2 * B))
      have h2B : 2 * B ≠ 0 := mul_ne_zero two_ne_zero hBne
      rw [← hA0, mul_zero, zero_add] at hval
      have hcancel : 2 * (-(C + 1) / (2 * B)) * B + C = -1 := by
        field_simp [h2B]
        ring
      linarith
    rw [hB0, ← hA0]
    norm_num
  · have hval := hquad (-B / A)
    have hAne : A ≠ 0 := ne_of_gt hApos
    have hcalc : ((-B / A) ^ 2 * A + 2 * (-B / A) * B + C) * A = A * C - B ^ 2 := by
      field_simp [hAne]
      ring
    have hmul : 0 ≤ ((-B / A) ^ 2 * A + 2 * (-B / A) * B + C) * A :=
      mul_nonneg hval hA
    linarith

/-- The half-period `L^2` norm `√(⟨f, f⟩_{a,b})` induced by `QMC.halfPeriodInner`. -/
@[expose] noncomputable def halfPeriodNorm (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  Real.sqrt (halfPeriodInner a b f f)

/-- Definitional unfolding of `QMC.halfPeriodNorm`. -/
theorem halfPeriodNorm_def (a b : ℝ) (f : ℝ → ℝ) :
    halfPeriodNorm a b f = Real.sqrt (halfPeriodInner a b f f) := rfl

/-- Nonnegativity of `QMC.halfPeriodNorm`. -/
theorem halfPeriodNorm_nonneg (a b : ℝ) (f : ℝ → ℝ) : 0 ≤ halfPeriodNorm a b f :=
  Real.sqrt_nonneg _

/-- Square of `QMC.halfPeriodNorm` when `a ≤ b`. -/
theorem halfPeriodNorm_sq {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    halfPeriodNorm a b f ^ 2 = halfPeriodInner a b f f :=
  Real.sq_sqrt (halfPeriodInner_self_nonneg hab f)

/-! ### 2. Half-Period Cosine Basis and Subspace -/

/-- The `k`-th normalized half-period cosine basis function on `[a, b]`: `1 / √2` for `k = 0` and
`cos(k π (y - a) / (b - a))` for `k ≥ 1`. -/
@[expose] noncomputable def halfPeriodBasisFun (a b : ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  if k = 0 then 1 / Real.sqrt 2 else Real.cos ((k : ℝ) * Real.pi * ((y - a) / (b - a)))

/-- Definitional unfolding of `QMC.halfPeriodBasisFun`. -/
theorem halfPeriodBasisFun_def (a b : ℝ) (k : ℕ) (y : ℝ) :
    halfPeriodBasisFun a b k y =
      if k = 0 then 1 / Real.sqrt 2 else Real.cos ((k : ℝ) * Real.pi * ((y - a) / (b - a))) :=
  rfl

/-- Evaluation of `QMC.halfPeriodBasisFun` at `k = 0`. -/
@[simp]
theorem halfPeriodBasisFun_zero (a b y : ℝ) :
    halfPeriodBasisFun a b 0 y = 1 / Real.sqrt 2 := by
  rw [halfPeriodBasisFun_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- Evaluation of `QMC.halfPeriodBasisFun` for positive frequency `k ≠ 0`. -/
@[simp]
theorem halfPeriodBasisFun_of_ne_zero (a b : ℝ) {k : ℕ} (hk : k ≠ 0) (y : ℝ) :
    halfPeriodBasisFun a b k y = Real.cos ((k : ℝ) * Real.pi * ((y - a) / (b - a))) := by
  rw [halfPeriodBasisFun_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hk

private theorem continuous_halfPeriodBasisFun (a b : ℝ) (k : ℕ) :
    Continuous (halfPeriodBasisFun a b k) := by
  by_cases hk : k = 0
  · subst hk
    rw [show halfPeriodBasisFun a b 0 = fun _ ↦ 1 / Real.sqrt 2 from
      funext (halfPeriodBasisFun_zero a b)]
    exact continuous_const
  · have hfn : halfPeriodBasisFun a b k =
        fun y ↦ Real.cos ((k : ℝ) * Real.pi * ((y - a) / (b - a))) :=
      funext (halfPeriodBasisFun_of_ne_zero a b hk)
    rw [hfn]
    fun_prop

/-- Orthonormality of the half-period cosine basis functions on `[a, b]` (`a < b`). -/
theorem halfPeriodBasisFun_orthonormal {a b : ℝ} (hab : a < b) (j k : ℕ) :
    halfPeriodInner a b (halfPeriodBasisFun a b j) (halfPeriodBasisFun a b k) =
      if j = k then 1 else 0 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
  have hsqrt2 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt zero_le_two]
  by_cases hj : j = 0 <;> by_cases hk : k = 0
  · subst hj; subst hk
    simp only [↓reduceIte, halfPeriodInner_def, halfPeriodBasisFun_zero, hsqrt2,
      intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hba]
  · subst hj
    have hjk : (0 : ℕ) ≠ k := Ne.symm hk
    simp only [hjk, ↓reduceIte, halfPeriodInner_def, halfPeriodBasisFun_zero,
      halfPeriodBasisFun_of_ne_zero a b hk, intervalIntegral.integral_const_mul]
    have horth := TauCeti.integral_cos_mul_cos_eq_zero (a := a) (b := b) hjk
    have horth' : ∫ x in a..b, Real.cos ((k : ℝ) * Real.pi * ((x - a) / (b - a))) = 0 := by
      refine Eq.trans ?_ horth
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [Nat.cast_zero, zero_mul, zero_div, Real.cos_zero, one_mul]
      ring_nf
    rw [horth', mul_zero, mul_zero]
  · subst hk
    have hjk : j ≠ 0 := hj
    rw [halfPeriodInner_symm]
    simp only [hjk, ↓reduceIte, halfPeriodInner_def, halfPeriodBasisFun_zero,
      halfPeriodBasisFun_of_ne_zero a b hj, intervalIntegral.integral_const_mul]
    have horth := TauCeti.integral_cos_mul_cos_eq_zero (a := a) (b := b) (Ne.symm hjk)
    have horth' : ∫ x in a..b, Real.cos ((j : ℝ) * Real.pi * ((x - a) / (b - a))) = 0 := by
      refine Eq.trans ?_ horth
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [Nat.cast_zero, zero_mul, zero_div, Real.cos_zero, one_mul]
      ring_nf
    rw [horth', mul_zero, mul_zero]
  · by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, halfPeriodInner_def, halfPeriodBasisFun_of_ne_zero a b hj]
      have hsq := TauCeti.integral_cos_sq_pos (a := a) (b := b) (Nat.pos_of_ne_zero hj)
      have hsq' : ∫ x in a..b,
          Real.cos ((j : ℝ) * Real.pi * ((x - a) / (b - a))) *
            Real.cos ((j : ℝ) * Real.pi * ((x - a) / (b - a))) = (b - a) / 2 := by
        refine Eq.trans ?_ hsq
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        rw [← sq]
        ring_nf
      rw [hsq']
      field_simp [hba]
    · simp only [hjk, ↓reduceIte, halfPeriodInner_def, halfPeriodBasisFun_of_ne_zero a b hj,
        halfPeriodBasisFun_of_ne_zero a b hk]
      have horth := TauCeti.integral_cos_mul_cos_eq_zero (a := a) (b := b) hjk
      have horth' : ∫ x in a..b,
          Real.cos ((j : ℝ) * Real.pi * ((x - a) / (b - a))) *
            Real.cos ((k : ℝ) * Real.pi * ((x - a) / (b - a))) = 0 := by
        refine Eq.trans ?_ horth
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        ring_nf
      rw [horth', mul_zero]

/-- The `N'`-dimensional half-period cosine approximation subspace `V_{N'}` spanned by
`halfPeriodBasisFun a b k` for `k < N'`. -/
@[expose] noncomputable def halfPeriodSubspace (a b : ℝ) (N' : ℕ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ (Set.range fun k : Fin N' ↦ halfPeriodBasisFun a b k)

/-- Definitional unfolding of `QMC.halfPeriodSubspace`. -/
theorem halfPeriodSubspace_def (a b : ℝ) (N' : ℕ) :
    halfPeriodSubspace a b N' =
      Submodule.span ℝ (Set.range fun k : Fin N' ↦ halfPeriodBasisFun a b k) :=
  rfl

/-- Every basis function of index `k < N'` lies in `QMC.halfPeriodSubspace a b N'`. -/
theorem halfPeriodBasisFun_mem_halfPeriodSubspace (a b : ℝ) {N' k : ℕ} (hk : k < N') :
    halfPeriodBasisFun a b k ∈ halfPeriodSubspace a b N' :=
  Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩

private theorem continuous_of_mem_halfPeriodSubspace {a b : ℝ} {N' : ℕ} {v : ℝ → ℝ}
    (hv : v ∈ halfPeriodSubspace a b N') : Continuous v := by
  rw [halfPeriodSubspace_def] at hv
  refine Submodule.span_induction (p := fun u _ ↦ Continuous u) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨k, rfl⟩
    exact continuous_halfPeriodBasisFun a b k
  · exact continuous_zero
  · intro u w _ _ hu hw
    exact hu.add hw
  · intro c u _ hu
    exact hu.const_smul c

private theorem halfPeriodInner_sum_right {ι : Type*} (s : Finset ι) (a b : ℝ)
    (f : ℝ → ℝ) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, IntervalIntegrable (fun y ↦ f y * g i y) volume a b) :
    halfPeriodInner a b f (∑ i ∈ s, g i) = ∑ i ∈ s, halfPeriodInner a b f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [halfPeriodInner_def]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hgi : IntervalIntegrable (fun y ↦ f y * g i y) volume a b :=
      hg i (Finset.mem_insert_self i s)
    have hgs : IntervalIntegrable (fun y ↦ f y * (∑ j ∈ s, g j) y) volume a b := by
      have hfn : (fun y ↦ f y * (∑ j ∈ s, g j) y) = ∑ j ∈ s, fun y ↦ f y * g j y := by
        ext y; simp [Finset.mul_sum]
      rw [hfn]
      exact IntervalIntegrable.sum s fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    rw [halfPeriodInner_add_right a b hgi hgs,
      ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)]

/-- Linear independence of the first `N'` half-period cosine basis functions on `[a, b]`
(`a < b`). -/
theorem halfPeriodBasisFun_linearIndependent {a b : ℝ} (hab : a < b) (N' : ℕ) :
    LinearIndependent ℝ (fun k : Fin N' ↦ halfPeriodBasisFun a b k) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h0 : halfPeriodInner a b (halfPeriodBasisFun a b j)
      (∑ k : Fin N', c k • halfPeriodBasisFun a b k) = 0 := by
    rw [hc]
    simp [halfPeriodInner_def]
  rw [halfPeriodInner_sum_right] at h0
  · simp only [halfPeriodInner_smul_right, halfPeriodBasisFun_orthonormal hab, Fin.val_eq_val,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h0
    exact h0
  · intro k _
    have hcont : Continuous (fun y ↦ halfPeriodBasisFun a b j y *
        (c k • halfPeriodBasisFun a b k) y) :=
      (continuous_halfPeriodBasisFun a b j).mul
        ((continuous_halfPeriodBasisFun a b k).const_smul (c k))
    exact hcont.intervalIntegrable a b

/-! ### 3. Cosine Wavelet Nodes and Reproducing Kernel -/

/-- The `r`-th midpoint-type cosine wavelet node `a + ((2r - 1) / (2N')) (b - a)` on `[a, b]`. -/
@[expose] noncomputable def cosineWaveletNode (a b : ℝ) (N' r : ℕ) : ℝ :=
  a + ((2 * (r : ℝ) - 1) / (2 * (N' : ℝ))) * (b - a)

/-- Definitional unfolding of `QMC.cosineWaveletNode`. -/
theorem cosineWaveletNode_def (a b : ℝ) (N' r : ℕ) :
    cosineWaveletNode a b N' r = a + ((2 * (r : ℝ) - 1) / (2 * (N' : ℝ))) * (b - a) := rfl

/-- For `1 ≤ r ≤ N'` and `a < b`, the node `QMC.cosineWaveletNode a b N' r` lies strictly in
`(a, b)`. -/
theorem cosineWaveletNode_mem_Ioo {a b : ℝ} {N' r : ℕ} (hN : 0 < N') (hr1 : 1 ≤ r) (hrN : r ≤ N')
    (hab : a < b) :
    cosineWaveletNode a b N' r ∈ Set.Ioo a b := by
  rw [cosineWaveletNode_def, Set.mem_Ioo]
  have hNpos : (0 : ℝ) < N' := Nat.cast_pos.mpr hN
  have hr1' : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr1
  have hrN' : (r : ℝ) ≤ N' := Nat.cast_le.mpr hrN
  have hbapos : 0 < b - a := sub_pos.mpr hab
  have hfrac_pos : 0 < (2 * (r : ℝ) - 1) / (2 * (N' : ℝ)) :=
    div_pos (by linarith) (by linarith)
  have hfrac_lt : (2 * (r : ℝ) - 1) / (2 * (N' : ℝ)) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  constructor
  · linarith [mul_pos hfrac_pos hbapos]
  · nlinarith

/-- The half-period cosine reproducing kernel centered at `QMC.cosineWaveletNode a b N' r`:
`K_{N'}(x, x_r) = 1/2 + ∑_{k=1}^{N'-1} cos(k π (x - a) / (b - a)) cos(k π (2r - 1) / (2N'))`. -/
@[expose] noncomputable def cosineWaveletKernel (a b : ℝ) (N' r : ℕ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) +
    ∑ k ∈ Finset.Icc 1 (N' - 1),
      Real.cos ((k : ℝ) * Real.pi * ((x - a) / (b - a))) *
        Real.cos ((k : ℝ) * Real.pi * ((2 * (r : ℝ) - 1) / (2 * (N' : ℝ))))

/-- Definitional unfolding of `QMC.cosineWaveletKernel`. -/
theorem cosineWaveletKernel_def (a b : ℝ) (N' r : ℕ) (x : ℝ) :
    cosineWaveletKernel a b N' r x =
      (1 / 2 : ℝ) +
        ∑ k ∈ Finset.Icc 1 (N' - 1),
          Real.cos ((k : ℝ) * Real.pi * ((x - a) / (b - a))) *
            Real.cos ((k : ℝ) * Real.pi * ((2 * (r : ℝ) - 1) / (2 * (N' : ℝ)))) :=
  rfl

private theorem cosineWaveletKernel_eq_span_comb (a b : ℝ) (N' r : ℕ) :
    cosineWaveletKernel a b N' r =
      (1 / Real.sqrt 2) • halfPeriodBasisFun a b 0 +
        ∑ k ∈ Finset.Icc 1 (N' - 1),
          Real.cos ((k : ℝ) * Real.pi * ((2 * (r : ℝ) - 1) / (2 * (N' : ℝ)))) •
            halfPeriodBasisFun a b k := by
  ext x
  simp only [cosineWaveletKernel_def, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul, halfPeriodBasisFun_zero]
  have h0 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt zero_le_two]
  rw [h0]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk0 : k ≠ 0 := by
    rw [Finset.mem_Icc] at hk
    omega
  rw [halfPeriodBasisFun_of_ne_zero a b hk0, mul_comm]

/-- For `0 < N'`, `QMC.cosineWaveletKernel a b N' r` belongs to `QMC.halfPeriodSubspace a b N'`. -/
theorem cosineWaveletKernel_mem_halfPeriodSubspace (a b : ℝ) {N' : ℕ} (hN : 0 < N') (r : ℕ) :
    cosineWaveletKernel a b N' r ∈ halfPeriodSubspace a b N' := by
  rw [cosineWaveletKernel_eq_span_comb a b N' r]
  refine Submodule.add_mem _
    (Submodule.smul_mem _ _ (halfPeriodBasisFun_mem_halfPeriodSubspace a b hN)) ?_
  refine Submodule.sum_mem _ fun k hk ↦ ?_
  have hkN : k < N' := by
    rw [Finset.mem_Icc] at hk
    omega
  exact Submodule.smul_mem _ _ (halfPeriodBasisFun_mem_halfPeriodSubspace a b hkN)

/-- Product-to-sum expansion of `QMC.cosineWaveletKernel a b N' r x` into two half-open cosine
sums in difference and sum angles. -/
theorem cosineWaveletKernel_eq_sum_cos (a b : ℝ) (N' r : ℕ) (x : ℝ) :
    cosineWaveletKernel a b N' r x =
      (1 / 2 : ℝ) +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 (N' - 1),
          Real.cos ((k : ℝ) * Real.pi * ((x - a) / (b - a) - (2 * (r : ℝ) - 1) / (2 * (N' : ℝ)))) +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 (N' - 1),
          Real.cos
            ((k : ℝ) * Real.pi * ((x - a) / (b - a) + (2 * (r : ℝ) - 1) / (2 * (N' : ℝ)))) := by
  rw [cosineWaveletKernel_def]
  have hterm : ∀ k ∈ Finset.Icc 1 (N' - 1),
      Real.cos ((k : ℝ) * Real.pi * ((x - a) / (b - a))) *
        Real.cos ((k : ℝ) * Real.pi * ((2 * (r : ℝ) - 1) / (2 * (N' : ℝ)))) =
      (1 / 2 : ℝ) *
        Real.cos ((k : ℝ) * Real.pi * ((x - a) / (b - a) - (2 * (r : ℝ) - 1) / (2 * (N' : ℝ)))) +
      (1 / 2 : ℝ) *
        Real.cos
          ((k : ℝ) * Real.pi * ((x - a) / (b - a) + (2 * (r : ℝ) - 1) / (2 * (N' : ℝ)))) := by
    intro k _
    have hprod := Real.two_mul_cos_mul_cos
      ((k : ℝ) * Real.pi * ((x - a) / (b - a)))
      ((k : ℝ) * Real.pi * ((2 * (r : ℝ) - 1) / (2 * (N' : ℝ))))
    have hsub : (k : ℝ) * Real.pi * ((x - a) / (b - a)) -
        (k : ℝ) * Real.pi * ((2 * (r : ℝ) - 1) / (2 * (N' : ℝ))) =
        (k : ℝ) * Real.pi * ((x - a) / (b - a) - (2 * (r : ℝ) - 1) / (2 * (N' : ℝ))) := by ring
    have hadd : (k : ℝ) * Real.pi * ((x - a) / (b - a)) +
        (k : ℝ) * Real.pi * ((2 * (r : ℝ) - 1) / (2 * (N' : ℝ))) =
        (k : ℝ) * Real.pi * ((x - a) / (b - a) + (2 * (r : ℝ) - 1) / (2 * (N' : ℝ))) := by ring
    rw [hsub, hadd] at hprod
    linarith
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

private noncomputable def halfOpenDirichlet (N' : ℕ) (z : ℝ) : ℝ :=
  (1 / 2 : ℝ) + ∑ k ∈ Finset.Icc 1 (N' - 1), Real.cos ((k : ℝ) * Real.pi * z)

private theorem two_sin_mul_halfOpenDirichlet {N' : ℕ} (hN : 0 < N') (z : ℝ) :
    2 * Real.sin (Real.pi * z / 2) * halfOpenDirichlet N' z =
      Real.sin ((2 * (N' : ℝ) - 1) * Real.pi * z / 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  simp only [halfOpenDirichlet, Nat.succ_sub_one]
  induction m with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.sum_empty, add_zero,
      Nat.cast_one]
    ring_nf
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnotmem]
    have hmul : 2 * Real.sin (Real.pi * z / 2) *
        ((1 / 2 : ℝ) + (Real.cos (((m + 1 : ℕ) : ℝ) * Real.pi * z) +
          ∑ k ∈ Finset.Icc 1 m, Real.cos ((k : ℝ) * Real.pi * z))) =
        2 * Real.sin (Real.pi * z / 2) *
          ((1 / 2 : ℝ) + ∑ k ∈ Finset.Icc 1 m, Real.cos ((k : ℝ) * Real.pi * z)) +
          2 * Real.sin (Real.pi * z / 2) * Real.cos (((m + 1 : ℕ) : ℝ) * Real.pi * z) := by
      ring
    rw [hmul, ih (Nat.succ_pos m)]
    set A : ℝ := Real.pi * z / 2
    set B : ℝ := ((m + 1 : ℕ) : ℝ) * Real.pi * z
    have hprod : 2 * Real.sin A * Real.cos B = Real.sin (B + A) - Real.sin (B - A) := by
      rw [Real.sin_add, Real.sin_sub]
      ring
    have hBA_sub : B - A = (2 * ((m.succ : ℕ) : ℝ) - 1) * Real.pi * z / 2 := by
      simp only [A, B, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
      ring
    have hBA_add : B + A = (2 * (((m + 1).succ : ℕ) : ℝ) - 1) * Real.pi * z / 2 := by
      simp only [A, B, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
      ring
    rw [hprod, ← hBA_sub, ← hBA_add]
    ring

private theorem cos_nat_mul_pi_mul_eq_one {z : ℝ} (hz : Real.sin (Real.pi * z / 2) = 0) (k : ℕ) :
    Real.cos ((k : ℝ) * Real.pi * z) = 1 := by
  have hcos_sq : Real.cos (Real.pi * z / 2) ^ 2 = 1 := by
    have hpyth := Real.sin_sq_add_cos_sq (Real.pi * z / 2)
    rw [hz] at hpyth
    linarith
  have hcos1 : Real.cos (Real.pi * z) = 1 := by
    have h2 := Real.cos_two_mul (Real.pi * z / 2)
    have harg : 2 * (Real.pi * z / 2) = Real.pi * z := by ring
    rw [harg] at h2
    linarith
  have hsin1 : Real.sin (Real.pi * z) = 0 := by
    have h2 := Real.sin_two_mul (Real.pi * z / 2)
    have harg : 2 * (Real.pi * z / 2) = Real.pi * z := by ring
    rw [harg, hz] at h2
    linarith
  induction k with
  | zero => simp
  | succ k ih =>
    have harg : ((k + 1 : ℕ) : ℝ) * Real.pi * z = (k : ℝ) * Real.pi * z + Real.pi * z := by
      push_cast; ring
    rw [harg, Real.cos_add, ih, hcos1, hsin1]
    ring

private theorem halfOpenDirichlet_eq_piecewise {N' : ℕ} (hN : 0 < N') (z : ℝ) :
    halfOpenDirichlet N' z =
      if Real.sin (Real.pi * z / 2) = 0 then (2 * (N' : ℝ) - 1) / 2
      else Real.sin ((2 * (N' : ℝ) - 1) * Real.pi * z / 2) / (2 * Real.sin (Real.pi * z / 2)) := by
  split_ifs with hz
  · simp only [halfOpenDirichlet]
    have hsum : ∑ k ∈ Finset.Icc 1 (N' - 1), Real.cos ((k : ℝ) * Real.pi * z) =
        ((N' - 1 : ℕ) : ℝ) := by
      rw [Finset.sum_congr rfl fun k _ ↦ cos_nat_mul_pi_mul_eq_one hz k, Finset.sum_const,
        Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    rw [hsum, Nat.cast_sub (Nat.succ_le_of_lt hN), Nat.cast_one]
    ring
  · have h2sin : 2 * Real.sin (Real.pi * z / 2) ≠ 0 := mul_ne_zero two_ne_zero hz
    apply mul_left_cancel₀ h2sin
    rw [two_sin_mul_halfOpenDirichlet hN z, mul_div_cancel₀ _ h2sin]

/-- Closed-form piecewise Dirichlet quotient representation of `QMC.cosineWaveletKernel` for
`0 < N'`. -/
theorem cosineWaveletKernel_eq_sin_div (a b : ℝ) {N' : ℕ} (hN : 0 < N') (r : ℕ) (x : ℝ) :
    cosineWaveletKernel a b N' r x =
      (1 / 2 : ℝ) *
        ((if Real.sin (Real.pi * ((x - a) / (b - a) -
              (2 * (r : ℝ) - 1) / (2 * (N' : ℝ))) / 2) = 0 then
            (2 * (N' : ℝ) - 1) / 2
          else
            Real.sin ((2 * (N' : ℝ) - 1) * Real.pi *
              ((x - a) / (b - a) - (2 * (r : ℝ) - 1) / (2 * (N' : ℝ))) / 2) /
              (2 * Real.sin (Real.pi *
                ((x - a) / (b - a) - (2 * (r : ℝ) - 1) / (2 * (N' : ℝ))) / 2))) +
         (if Real.sin (Real.pi * ((x - a) / (b - a) +
              (2 * (r : ℝ) - 1) / (2 * (N' : ℝ))) / 2) = 0 then
            (2 * (N' : ℝ) - 1) / 2
          else
            Real.sin ((2 * (N' : ℝ) - 1) * Real.pi *
              ((x - a) / (b - a) + (2 * (r : ℝ) - 1) / (2 * (N' : ℝ))) / 2) /
              (2 * Real.sin (Real.pi *
                ((x - a) / (b - a) + (2 * (r : ℝ) - 1) / (2 * (N' : ℝ))) / 2)))) := by
  set u : ℝ := (x - a) / (b - a)
  set tr : ℝ := (2 * (r : ℝ) - 1) / (2 * (N' : ℝ))
  have hsum := cosineWaveletKernel_eq_sum_cos a b N' r x
  have hcombine : cosineWaveletKernel a b N' r x =
      (1 / 2 : ℝ) * (halfOpenDirichlet N' (u - tr) + halfOpenDirichlet N' (u + tr)) := by
    simp only [halfOpenDirichlet, u, tr]
    linarith
  rw [hcombine, halfOpenDirichlet_eq_piecewise hN (u - tr),
    halfOpenDirichlet_eq_piecewise hN (u + tr)]

private theorem sin_pi_mul_int_sub_eq {m : ℤ} (α : ℝ) :
    Real.sin ((m : ℝ) * Real.pi - α) = (-1 : ℝ) ^ (m + 1) * Real.sin α := by
  rw [Real.sin_sub, Real.sin_int_mul_pi, Real.cos_int_mul_pi, zero_mul, zero_sub,
    zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]
  ring

private theorem halfOpenDirichlet_int_div {N' : ℕ} (hN : 0 < N') {m : ℤ}
    (hm_ne : m ≠ 0) (hm_lt : |m| < 2 * (N' : ℤ)) :
    halfOpenDirichlet N' ((m : ℝ) / (N' : ℝ)) = (-1 : ℝ) ^ (m + 1) / 2 := by
  have hNpos : (0 : ℝ) < N' := Nat.cast_pos.mpr hN
  have hNne : (N' : ℝ) ≠ 0 := ne_of_gt hNpos
  set α : ℝ := Real.pi * ((m : ℝ) / (N' : ℝ)) / 2
  have hsin_ne : Real.sin α ≠ 0 := by
    intro h0
    rw [Real.sin_eq_zero_iff] at h0
    obtain ⟨n, hn⟩ := h0
    have hmn : (m : ℝ) = 2 * (n : ℝ) * (N' : ℝ) := by
      have h1 : (m : ℝ) * Real.pi = 2 * (n : ℝ) * (N' : ℝ) * Real.pi := by
        calc
          (m : ℝ) * Real.pi = 2 * (N' : ℝ) * α := by simp only [α]; field_simp [hNne]
          _ = 2 * (N' : ℝ) * ((n : ℝ) * Real.pi) := by rw [hn]
          _ = 2 * (n : ℝ) * (N' : ℝ) * Real.pi := by ring
      exact mul_right_cancel₀ Real.pi_ne_zero h1
    have hmnZ : m = 2 * n * (N' : ℤ) := by exact_mod_cast hmn
    have habs : |m| = 2 * |n| * (N' : ℤ) := by
      rw [hmnZ, abs_mul, abs_mul, abs_of_pos (by omega : (0 : ℤ) < 2),
        abs_of_pos (Int.natCast_pos.mpr hN)]
    have hn0 : n = 0 := by
      by_contra hn_ne
      have hn1 : 1 ≤ |n| := Int.one_le_abs hn_ne
      nlinarith [Int.natCast_pos.mpr hN]
    subst hn0
    simp only [mul_zero, zero_mul] at hmnZ
    exact hm_ne hmnZ
  rw [halfOpenDirichlet_eq_piecewise hN ((m : ℝ) / (N' : ℝ)),
    ite_eq_right_iff.mpr fun h ↦ absurd h hsin_ne]
  have hnum_arg : (2 * (N' : ℝ) - 1) * Real.pi * ((m : ℝ) / (N' : ℝ)) / 2 =
      (m : ℝ) * Real.pi - α := by
    simp only [α]
    field_simp [hNne]
  rw [hnum_arg, sin_pi_mul_int_sub_eq]
  simp only [α]
  field_simp [hsin_ne]
  have hsin_ne' : Real.sin (Real.pi * (m : ℝ) / ((N' : ℝ) * 2)) ≠ 0 := by
    convert hsin_ne using 2
    ring
  exact div_self hsin_ne'

/-- Cardinal interpolation and orthogonality of `QMC.cosineWaveletKernel` at the wavelet nodes
`QMC.cosineWaveletNode a b N' r` (`1 ≤ r, q ≤ N'`). -/
theorem cosineWaveletKernel_at_node {a b : ℝ} {N' r q : ℕ} (hN : 0 < N')
    (hr1 : 1 ≤ r) (hrN : r ≤ N') (hq1 : 1 ≤ q) (hqN : q ≤ N') (hab : a ≠ b) :
    cosineWaveletKernel a b N' q (cosineWaveletNode a b N' r) =
      if r = q then (N' : ℝ) / 2 else 0 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hNpos : (0 : ℝ) < N' := Nat.cast_pos.mpr hN
  have hNne : (N' : ℝ) ≠ 0 := ne_of_gt hNpos
  have hu : (cosineWaveletNode a b N' r - a) / (b - a) =
      (2 * (r : ℝ) - 1) / (2 * (N' : ℝ)) := by
    rw [cosineWaveletNode_def, add_sub_cancel_left, mul_div_cancel_right₀ _ hba]
  have hsum := cosineWaveletKernel_eq_sum_cos a b N' q (cosineWaveletNode a b N' r)
  rw [hu] at hsum
  have hdiff : (2 * (r : ℝ) - 1) / (2 * (N' : ℝ)) - (2 * (q : ℝ) - 1) / (2 * (N' : ℝ)) =
      (((r : ℤ) - (q : ℤ) : ℤ) : ℝ) / (N' : ℝ) := by
    push_cast
    field_simp [hNne]
    ring
  have hplus : (2 * (r : ℝ) - 1) / (2 * (N' : ℝ)) + (2 * (q : ℝ) - 1) / (2 * (N' : ℝ)) =
      (((r : ℤ) + (q : ℤ) - 1 : ℤ) : ℝ) / (N' : ℝ) := by
    push_cast
    field_simp [hNne]
    ring
  have hcombine : cosineWaveletKernel a b N' q (cosineWaveletNode a b N' r) =
      (1 / 2 : ℝ) *
        (halfOpenDirichlet N' ((((r : ℤ) - (q : ℤ) : ℤ) : ℝ) / (N' : ℝ)) +
         halfOpenDirichlet N' ((((r : ℤ) + (q : ℤ) - 1 : ℤ) : ℝ) / (N' : ℝ))) := by
    simp only [halfOpenDirichlet, ← hdiff, ← hplus]
    linarith
  have hplus_ne : (r : ℤ) + (q : ℤ) - 1 ≠ 0 := by omega
  have hplus_lt : |(r : ℤ) + (q : ℤ) - 1| < 2 * (N' : ℤ) := by
    rw [abs_of_pos (by omega)]
    omega
  rw [hcombine, halfOpenDirichlet_int_div hN hplus_ne hplus_lt]
  by_cases hrq : r = q
  · subst hrq
    simp only [↓reduceIte, sub_self, Int.cast_zero, zero_div]
    rw [halfOpenDirichlet_eq_piecewise hN 0]
    simp only [mul_zero, zero_div, Real.sin_zero, ↓reduceIte]
    have heven : Even ((r : ℤ) + (r : ℤ) - 1 + 1) := ⟨(r : ℤ), by ring⟩
    rw [heven.neg_one_zpow]
    ring
  · simp only [hrq, ↓reduceIte]
    have hdiff_ne : (r : ℤ) - (q : ℤ) ≠ 0 := by omega
    have hdiff_lt : |(r : ℤ) - (q : ℤ)| < 2 * (N' : ℤ) := by
      rw [abs_lt]
      constructor <;> omega
    rw [halfOpenDirichlet_int_div hN hdiff_ne hdiff_lt]
    have hneg_pow : (-1 : ℝ) ^ ((r : ℤ) + (q : ℤ) - 1 + 1) =
        -((-1 : ℝ) ^ ((r : ℤ) - (q : ℤ) + 1)) := by
      have hrel : (r : ℤ) + (q : ℤ) - 1 + 1 = ((r : ℤ) - (q : ℤ) + 1) + (2 * (q : ℤ) - 1) := by
        ring
      rw [hrel, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
      have hodd : Odd (2 * (q : ℤ) - 1) := ⟨(q : ℤ) - 1, by ring⟩
      rw [hodd.neg_one_zpow]
      ring
    rw [hneg_pow]
    ring

/-! ### 4. Reproducing Property, Minimum-Norm Property, and Basis Theorem -/

private theorem halfPeriodInner_basis_kernel {a b : ℝ} (hab : a < b) {N' r j : ℕ}
    (hN : 0 < N') (hj : j < N') :
    halfPeriodInner a b (halfPeriodBasisFun a b j) (cosineWaveletKernel a b N' r) =
      halfPeriodBasisFun a b j (cosineWaveletNode a b N' r) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
  have hnode : (cosineWaveletNode a b N' r - a) / (b - a) =
      (2 * (r : ℝ) - 1) / (2 * (N' : ℝ)) := by
    rw [cosineWaveletNode_def, add_sub_cancel_left, mul_div_cancel_right₀ _ hba]
  rw [cosineWaveletKernel_eq_span_comb a b N' r]
  have hint0 : IntervalIntegrable
      (fun y ↦ halfPeriodBasisFun a b j y * ((1 / Real.sqrt 2) • halfPeriodBasisFun a b 0) y)
      volume a b :=
    ((continuous_halfPeriodBasisFun a b j).mul
      ((continuous_halfPeriodBasisFun a b 0).const_smul (1 / Real.sqrt 2))).intervalIntegrable a b
  have hints : IntervalIntegrable
      (fun y ↦ halfPeriodBasisFun a b j y *
        (∑ k ∈ Finset.Icc 1 (N' - 1),
          Real.cos ((k : ℝ) * Real.pi * ((2 * (r : ℝ) - 1) / (2 * (N' : ℝ)))) •
            halfPeriodBasisFun a b k) y) volume a b := by
    have hcont : Continuous (fun y ↦ halfPeriodBasisFun a b j y *
        (∑ k ∈ Finset.Icc 1 (N' - 1),
          Real.cos ((k : ℝ) * Real.pi * ((2 * (r : ℝ) - 1) / (2 * (N' : ℝ)))) •
            halfPeriodBasisFun a b k) y) := by
      refine (continuous_halfPeriodBasisFun a b j).mul ?_
      rw [show (∑ k ∈ Finset.Icc 1 (N' - 1),
          Real.cos ((k : ℝ) * Real.pi * ((2 * (r : ℝ) - 1) / (2 * (N' : ℝ)))) •
            halfPeriodBasisFun a b k) =
          fun y ↦ ∑ k ∈ Finset.Icc 1 (N' - 1),
            Real.cos ((k : ℝ) * Real.pi * ((2 * (r : ℝ) - 1) / (2 * (N' : ℝ)))) *
              halfPeriodBasisFun a b k y by ext y; simp]
      refine Finset.induction_on (Finset.Icc 1 (N' - 1)) continuous_const fun k s hk ih ↦ ?_
      simp only [Finset.sum_insert hk]
      exact (continuous_const.mul (continuous_halfPeriodBasisFun a b k)).add ih
    exact hcont.intervalIntegrable a b
  rw [halfPeriodInner_add_right a b hint0 hints, halfPeriodInner_smul_right,
    halfPeriodInner_sum_right]
  · simp only [halfPeriodInner_smul_right, halfPeriodBasisFun_orthonormal hab, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_Icc]
    by_cases hj0 : j = 0
    · subst hj0
      simp
    · have hjmem : 1 ≤ j ∧ j ≤ N' - 1 := by omega
      simp [hj0, hjmem, hnode]
  · intro k _
    have hcont : Continuous (fun y ↦ halfPeriodBasisFun a b j y *
        (Real.cos ((k : ℝ) * Real.pi * ((2 * (r : ℝ) - 1) / (2 * (N' : ℝ)))) •
          halfPeriodBasisFun a b k) y) :=
      (continuous_halfPeriodBasisFun a b j).mul
        ((continuous_halfPeriodBasisFun a b k).const_smul _)
    exact hcont.intervalIntegrable a b

/-- **Reproducing kernel property**: for every `v ∈ halfPeriodSubspace a b N'`, taking the
half-period inner product with `QMC.cosineWaveletKernel a b N' r` evaluates `v` at
`QMC.cosineWaveletNode a b N' r`. -/
theorem halfPeriodInner_eq_eval_node {a b : ℝ} (hab : a < b) {N' r : ℕ} (hN : 0 < N')
    {v : ℝ → ℝ} (hv : v ∈ halfPeriodSubspace a b N') :
    halfPeriodInner a b v (cosineWaveletKernel a b N' r) = v (cosineWaveletNode a b N' r) := by
  have hcontK : Continuous (cosineWaveletKernel a b N' r) :=
    continuous_of_mem_halfPeriodSubspace (cosineWaveletKernel_mem_halfPeriodSubspace a b hN r)
  rw [halfPeriodSubspace_def] at hv
  refine Submodule.span_induction
    (p := fun u _ ↦ halfPeriodInner a b u (cosineWaveletKernel a b N' r) =
      u (cosineWaveletNode a b N' r)) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨k, rfl⟩
    exact halfPeriodInner_basis_kernel hab hN k.2
  · simp [halfPeriodInner_def]
  · intro u w hu_mem hw_mem hu hw
    have hu_int : IntervalIntegrable (fun y ↦ u y * cosineWaveletKernel a b N' r y) volume a b :=
      ((continuous_of_mem_halfPeriodSubspace hu_mem).mul hcontK).intervalIntegrable a b
    have hw_int : IntervalIntegrable (fun y ↦ w y * cosineWaveletKernel a b N' r y) volume a b :=
      ((continuous_of_mem_halfPeriodSubspace hw_mem).mul hcontK).intervalIntegrable a b
    rw [halfPeriodInner_add_left a b hu_int hw_int, Pi.add_apply, hu, hw]
  · intro c u _ hu
    rw [halfPeriodInner_smul_left, Pi.smul_apply, smul_eq_mul, hu]

/-- Mutual half-period inner product of two cosine wavelet kernels equals kernel evaluation at the
corresponding node. -/
theorem halfPeriodInner_cosineWaveletKernel {a b : ℝ} (hab : a < b) {N' r q : ℕ} (hN : 0 < N') :
    halfPeriodInner a b (cosineWaveletKernel a b N' r) (cosineWaveletKernel a b N' q) =
      cosineWaveletKernel a b N' q (cosineWaveletNode a b N' r) := by
  rw [halfPeriodInner_symm]
  exact halfPeriodInner_eq_eval_node hab hN (cosineWaveletKernel_mem_halfPeriodSubspace a b hN q)

/-- Diagonal and off-diagonal inner products of `QMC.cosineWaveletKernel` at nodes
`1 ≤ r, q ≤ N'`. -/
theorem halfPeriodInner_cosineWaveletKernel_eq_ite {a b : ℝ} (hab : a < b) {N' r q : ℕ}
    (hN : 0 < N') (hr1 : 1 ≤ r) (hrN : r ≤ N') (hq1 : 1 ≤ q) (hqN : q ≤ N') :
    halfPeriodInner a b (cosineWaveletKernel a b N' r) (cosineWaveletKernel a b N' q) =
      if r = q then (N' : ℝ) / 2 else 0 := by
  rw [halfPeriodInner_cosineWaveletKernel hab hN,
    cosineWaveletKernel_at_node hN hr1 hrN hq1 hqN (ne_of_lt hab)]

/-- **Minimum-norm property**: the normalized kernel `φ = (2 / N') • K_{N'}(·, x_r)` lies in
`V_{N'}`, satisfies `φ(x_r) = 1`, and minimizes `halfPeriodNorm a b` among all functions in
`V_{N'}` taking value `1` at `x_r`. -/
theorem cosineWaveletKernel_min_norm {a b : ℝ} (hab : a < b) {N' r : ℕ}
    (hN : 0 < N') (hr1 : 1 ≤ r) (hrN : r ≤ N') :
    let φ := (2 / (N' : ℝ)) • cosineWaveletKernel a b N' r
    φ ∈ halfPeriodSubspace a b N' ∧
      φ (cosineWaveletNode a b N' r) = 1 ∧
      ∀ f ∈ halfPeriodSubspace a b N', f (cosineWaveletNode a b N' r) = 1 →
        halfPeriodNorm a b φ ≤ halfPeriodNorm a b f := by
  intro φ
  have hNpos : (0 : ℝ) < N' := Nat.cast_pos.mpr hN
  have hNne : (N' : ℝ) ≠ 0 := ne_of_gt hNpos
  have hφ_mem : φ ∈ halfPeriodSubspace a b N' :=
    Submodule.smul_mem _ _ (cosineWaveletKernel_mem_halfPeriodSubspace a b hN r)
  have hφ_val : φ (cosineWaveletNode a b N' r) = 1 := by
    simp only [φ, Pi.smul_apply, smul_eq_mul,
      cosineWaveletKernel_at_node hN hr1 hrN hr1 hrN (ne_of_lt hab), ↓reduceIte]
    field_simp [hNne]
  refine ⟨hφ_mem, hφ_val, fun f hf hf_val ↦ ?_⟩
  rw [halfPeriodNorm_def, halfPeriodNorm_def]
  refine Real.sqrt_le_sqrt ?_
  have hcont_φ : Continuous φ := continuous_of_mem_halfPeriodSubspace hφ_mem
  have hcont_f : Continuous f := continuous_of_mem_halfPeriodSubspace hf
  have hcont_diff : Continuous (f - φ) := hcont_f.sub hcont_φ
  have horth : halfPeriodInner a b (f - φ) φ = 0 := by
    have hdiff_eq : f - φ = f + (-1 : ℝ) • φ := by ext y; simp [sub_eq_add_neg]
    have hi1 : IntervalIntegrable (fun y ↦ f y * φ y) volume a b :=
      (hcont_f.mul hcont_φ).intervalIntegrable a b
    have hi2 : IntervalIntegrable (fun y ↦ ((-1 : ℝ) • φ) y * φ y) volume a b :=
      ((hcont_φ.const_smul (-1 : ℝ)).mul hcont_φ).intervalIntegrable a b
    rw [hdiff_eq, halfPeriodInner_add_left a b hi1 hi2, halfPeriodInner_smul_left]
    have h_inner_φ : ∀ u ∈ halfPeriodSubspace a b N',
        halfPeriodInner a b u φ = (2 / (N' : ℝ)) * u (cosineWaveletNode a b N' r) := by
      intro u hu
      simp only [φ, halfPeriodInner_smul_right, halfPeriodInner_eq_eval_node hab hN hu]
    rw [h_inner_φ f hf, h_inner_φ φ hφ_mem, hf_val, hφ_val]
    ring
  have hpyth : halfPeriodInner a b f f =
      halfPeriodInner a b (f - φ) (f - φ) + halfPeriodInner a b φ φ := by
    have hf_decomp : f = (f - φ) + φ := (sub_add_cancel f φ).symm
    have hi_dd : IntervalIntegrable (fun y ↦ (f - φ) y * (f - φ) y) volume a b :=
      (hcont_diff.mul hcont_diff).intervalIntegrable a b
    have hi_dφ : IntervalIntegrable (fun y ↦ (f - φ) y * φ y) volume a b :=
      (hcont_diff.mul hcont_φ).intervalIntegrable a b
    have hi_φd : IntervalIntegrable (fun y ↦ φ y * (f - φ) y) volume a b :=
      (hcont_φ.mul hcont_diff).intervalIntegrable a b
    have hi_φφ : IntervalIntegrable (fun y ↦ φ y * φ y) volume a b :=
      (hcont_φ.mul hcont_φ).intervalIntegrable a b
    have hi_l : IntervalIntegrable (fun y ↦ (f - φ) y * (f - φ + φ) y) volume a b := by
      simpa only [Pi.add_apply, mul_add] using hi_dd.add hi_dφ
    have hi_r : IntervalIntegrable (fun y ↦ φ y * (f - φ + φ) y) volume a b := by
      simpa only [Pi.add_apply, mul_add] using hi_φd.add hi_φφ
    conv_lhs => rw [hf_decomp]
    rw [halfPeriodInner_add_left a b hi_l hi_r,
      halfPeriodInner_add_right a b hi_dd hi_dφ,
      halfPeriodInner_add_right a b hi_φd hi_φφ,
      halfPeriodInner_symm a b φ (f - φ), horth]
    ring
  have hdiff_nonneg : 0 ≤ halfPeriodInner a b (f - φ) (f - φ) :=
    halfPeriodInner_self_nonneg hab.le (f - φ)
  linarith

/-- Linear independence of the `N'` nodal cosine wavelet kernels `K_{N'}(·, x_{r+1})`
(`r : Fin N'`) when `a < b` and `0 < N'`. -/
theorem cosineWaveletKernel_linearIndependent {a b : ℝ} (hab : a < b) {N' : ℕ} (hN : 0 < N') :
    LinearIndependent ℝ (fun r : Fin N' ↦ cosineWaveletKernel a b N' (r + 1)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc q
  have hNpos : (0 : ℝ) < N' := Nat.cast_pos.mpr hN
  have hNhalf : (N' : ℝ) / 2 ≠ 0 := by linarith
  have heval := congr_fun hc (cosineWaveletNode a b N' (q + 1))
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at heval
  have hterm : ∀ r : Fin N',
      c r * cosineWaveletKernel a b N' (r + 1) (cosineWaveletNode a b N' (q + 1)) =
        if r = q then c q * ((N' : ℝ) / 2) else 0 := by
    intro r
    rw [cosineWaveletKernel_at_node hN (by omega) (by omega) (by omega) (by omega) (ne_of_lt hab)]
    by_cases hrq : r = q
    · subst hrq
      simp
    · have hne : (q : ℕ) + 1 ≠ (r : ℕ) + 1 := by
        intro h
        exact hrq (Fin.ext (by omega))
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero,
        ite_eq_right_iff.mpr fun h ↦ absurd h hrq]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at heval
  exact (mul_eq_zero.mp heval).resolve_right hNhalf

/-- The `N'` nodal cosine wavelet kernels `K_{N'}(·, x_{r+1})` (`r : Fin N'`) span the full
half-period cosine subspace `QMC.halfPeriodSubspace a b N'`. -/
theorem span_cosineWaveletKernel_eq {a b : ℝ} (hab : a < b) {N' : ℕ} (hN : 0 < N') :
    Submodule.span ℝ (Set.range fun r : Fin N' ↦ cosineWaveletKernel a b N' (r + 1)) =
      halfPeriodSubspace a b N' := by
  have hle : Submodule.span ℝ (Set.range fun r : Fin N' ↦ cosineWaveletKernel a b N' (r + 1)) ≤
      halfPeriodSubspace a b N' := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨r, rfl⟩
    exact cosineWaveletKernel_mem_halfPeriodSubspace a b hN (r + 1)
  have hfin : FiniteDimensional ℝ ↥(halfPeriodSubspace a b N') :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [finrank_span_eq_card (cosineWaveletKernel_linearIndependent hab hN), halfPeriodSubspace_def,
    finrank_span_eq_card (halfPeriodBasisFun_linearIndependent hab N')]

/-- Explicit non-degeneracy witness on `[0, 1]` with `N' = 2`: verifies the nodes `1/4` and
`3/4`, cardinal interpolation `K_2(x_1, x_1) = 1` and `K_2(x_2, x_1) = 0`, and unit norm
`‖K_2(·, x_1)‖_{0,1} = 1`. -/
theorem cosineWavelet_witness_nontrivial :
    cosineWaveletNode 0 1 2 1 = 1 / 4 ∧
    cosineWaveletNode 0 1 2 2 = 3 / 4 ∧
    cosineWaveletKernel 0 1 2 1 (cosineWaveletNode 0 1 2 1) = 1 ∧
    cosineWaveletKernel 0 1 2 1 (cosineWaveletNode 0 1 2 2) = 0 ∧
    halfPeriodInner 0 1 (cosineWaveletKernel 0 1 2 1) (cosineWaveletKernel 0 1 2 1) = 1 ∧
    halfPeriodNorm 0 1 (cosineWaveletKernel 0 1 2 1) = 1 := by
  have hn1 : cosineWaveletNode 0 1 2 1 = 1 / 4 := by
    rw [cosineWaveletNode_def]; norm_num
  have hn2 : cosineWaveletNode 0 1 2 2 = 3 / 4 := by
    rw [cosineWaveletNode_def]; norm_num
  have hk11 : cosineWaveletKernel 0 1 2 1 (cosineWaveletNode 0 1 2 1) = 1 := by
    rw [cosineWaveletKernel_at_node (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num)]
    norm_num
  have hk12 : cosineWaveletKernel 0 1 2 1 (cosineWaveletNode 0 1 2 2) = 0 := by
    rw [cosineWaveletKernel_at_node (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num)]
    norm_num
  have hinner :
      halfPeriodInner 0 1 (cosineWaveletKernel 0 1 2 1) (cosineWaveletKernel 0 1 2 1) = 1 := by
    rw [halfPeriodInner_cosineWaveletKernel (by norm_num) (by omega), hk11]
  have hnorm : halfPeriodNorm 0 1 (cosineWaveletKernel 0 1 2 1) = 1 := by
    rw [halfPeriodNorm_def, hinner, Real.sqrt_one]
  exact ⟨hn1, hn2, hk11, hk12, hinner, hnorm⟩

end QMC
