module

public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Unconditional

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Orthonormal Systems on the Unit Interval

Foundational $L^2$ theory of countable real-valued orthonormal systems on the unit interval
`unitInterval = Set.Icc (0 : ℝ) 1` equipped with Lebesgue measure `volume : Measure unitInterval`,
developing Fourier coefficients, orthogonal partial sums, Bessel's inequality, primitive functions
$\Phi_k(x) = \int_{[0, x]} \varphi_k(u)\,du$, almost-everywhere square-average decay, and the two
classical benchmark systems (rescaled positive-frequency cosines and the normalized Haar system).

## Main declarations

* `PaperLib.unitInterval.setIntegral_Iic_eq_intervalIntegral`: bridge from set integrals over
  `Set.Iic x` in `unitInterval` to real interval integrals `∫ t in (0 : ℝ)..(x : ℝ), G t`.
* `PaperLib.unitInterval.IsOrthonormalSystem`, `PaperLib.unitInterval.isOrthonormalSystem_def`,
  `PaperLib.unitInterval.isOrthonormalSystem_iff`,
  `PaperLib.unitInterval.isOrthonormalSystem_iff_orthonormal`,
  `PaperLib.unitInterval.IsOrthonormalSystem.orthonormal`: function-level $L^2([0, 1])$
  orthonormality and its equivalence with `Orthonormal ℝ` in
  `Lp ℝ 2 (volume : Measure unitInterval)`.
* `PaperLib.MeasureTheory.orthFourierCoeff`, `PaperLib.MeasureTheory.orthPartialSum`,
  `PaperLib.unitInterval.IsOrthonormalSystem.integral_sq_sum`,
  `PaperLib.unitInterval.IsOrthonormalSystem.integral_sq_orthPartialSum`,
  `PaperLib.unitInterval.IsOrthonormalSystem.sum_sq_orthFourierCoeff_le`,
  `PaperLib.unitInterval.IsOrthonormalSystem.summable_sq_orthFourierCoeff`,
  `PaperLib.unitInterval.IsOrthonormalSystem.tsum_sq_orthFourierCoeff_le`: Fourier coefficients,
  partial sums, finite Parseval identities, and finite/infinite Bessel inequalities.
* `PaperLib.MeasureTheory.orthPrimitive`,
  `PaperLib.unitInterval.IsOrthonormalSystem.continuous_orthPrimitive`,
  `PaperLib.unitInterval.IsOrthonormalSystem.sum_sq_orthPrimitive_le`,
  `PaperLib.unitInterval.IsOrthonormalSystem.sum_sq_orthPrimitive_le_one`,
  `PaperLib.unitInterval.IsOrthonormalSystem.tsum_sq_orthPrimitive_le`: primitives of orthonormal
  functions on `[0, 1]`, continuity, and Bessel bounds.
* `PaperLib.unitInterval.IsOrthonormalSystem.isBigO_inv_sq_sum_sq_ae`,
  `PaperLib.unitInterval.IsOrthonormalSystem.tendsto_inv_sq_sum_sq_zero_ae`: almost-everywhere
  $O(n^{-1/2})$ decay and convergence to zero of $\frac{1}{n^2} \sum_{k < n} \varphi_k(x)^2$.
* `PaperLib.unitInterval.cosOrthonormal`,
  `PaperLib.unitInterval.isOrthonormalSystem_cosOrthonormal`,
  `PaperLib.unitInterval.integral_cosOrthonormal`,
  `PaperLib.unitInterval.orthPrimitive_cosOrthonormal`,
  `PaperLib.unitInterval.abs_integral_Iic_orthPrimitive_cosOrthonormal_le`: the positive-frequency
  cosine orthonormal system $\varphi_k(x) = \sqrt{2}\cos(2\pi(k+1)x)$ and its primitive bounds.
* `PaperLib.unitInterval.haarOrthonormal`,
  `PaperLib.unitInterval.isOrthonormalSystem_haarOrthonormal`,
  `PaperLib.unitInterval.haarOrthonormal_eq_zero_of_notMem_dyadicCell`,
  `PaperLib.unitInterval.orthPrimitive_haarOrthonormal_eq_zero_of_notMem_dyadicCell_closure`,
  `PaperLib.unitInterval.abs_orthPrimitive_haarOrthonormal_le`,
  `PaperLib.unitInterval.abs_sum_Ico_haarOrthonormal_orthPrimitive_le`: the $L^2$-normalized Haar
  orthonormal system on `[0, 1]`, localized primitive support, and dyadic block bounds.
-/

public section

open Filter MeasureTheory Set
open scoped Asymptotics ENNReal RealInnerProductSpace Topology unitInterval

/-! ### Interval-integral bridge on `unitInterval` -/

namespace PaperLib.unitInterval

/-- Integrating the restriction of a function `G : ℝ → ℝ` over `Set.Iic x` in `unitInterval`
agrees with the real interval integral `∫ t in (0 : ℝ)..(x : ℝ), G t`. -/
theorem setIntegral_Iic_eq_intervalIntegral (G : ℝ → ℝ) (x : unitInterval) :
    (∫ u : unitInterval in Set.Iic x, G u) = ∫ t in (0 : ℝ)..(x : ℝ), G t := by
  have hsub : Subtype.val '' (Set.Iic x : Set unitInterval) ⊆ (unitInterval : Set ℝ) := by
    rintro t ⟨u, -, rfl⟩
    exact u.2
  rw [← unitInterval.measurePreserving_coe.setIntegral_image_emb
    unitInterval.measurableEmbedding_coe G (Set.Iic x),
    Measure.restrict_restrict_of_subset hsub, image_subtype_val_Icc_Iic,
    intervalIntegral.integral_of_le x.2.1, integral_Icc_eq_integral_Ioc]

/-! ### Orthonormal systems on `unitInterval` and `Lp ℝ 2` bridge -/

/-- A sequence `φ : ℕ → unitInterval → ℝ` is an orthonormal system on `[0, 1]` if every `φ n`
belongs to `L²([0, 1])` and `∫ x, φ m x * φ n x = δ_{m, n}` for all `m, n : ℕ`. -/
def IsOrthonormalSystem (φ : ℕ → unitInterval → ℝ) : Prop :=
  (∀ n, MemLp (φ n) 2 (volume : Measure unitInterval)) ∧
    ∀ m n, (∫ x : unitInterval, φ m x * φ n x) = if m = n then 1 else 0

/-- Definitional unfolding of `PaperLib.unitInterval.IsOrthonormalSystem`. -/
theorem isOrthonormalSystem_def (φ : ℕ → unitInterval → ℝ) :
    IsOrthonormalSystem φ = ((∀ n, MemLp (φ n) 2 (volume : Measure unitInterval)) ∧
      ∀ m n, (∫ x : unitInterval, φ m x * φ n x) = if m = n then 1 else 0) := by rfl

@[grind =] theorem isOrthonormalSystem_iff {φ : ℕ → unitInterval → ℝ} :
    IsOrthonormalSystem φ ↔ (∀ n, MemLp (φ n) 2 (volume : Measure unitInterval)) ∧
      ∀ m n, (∫ x : unitInterval, φ m x * φ n x) = if m = n then 1 else 0 := Iff.rfl

private lemma inner_toLp_eq_integral_mul {f g : unitInterval → ℝ}
    (hf : MemLp f 2 (volume : Measure unitInterval))
    (hg : MemLp g 2 (volume : Measure unitInterval)) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ x : unitInterval, f x * g x := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  simp only [RCLike.inner_apply, conj_trivial, hfx, hgx, mul_comm]

private lemma integrable_mul_of_memLp_two {f g : unitInterval → ℝ}
    (hf : MemLp f 2 (volume : Measure unitInterval))
    (hg : MemLp g 2 (volume : Measure unitInterval)) :
    Integrable (fun x ↦ f x * g x) (volume : Measure unitInterval) := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  simp only [RCLike.inner_apply, conj_trivial, hfx, hgx, mul_comm]

namespace IsOrthonormalSystem

/-- Each member of an orthonormal system on `unitInterval` lies in `L²([0, 1])`. -/
theorem memLp {φ : ℕ → unitInterval → ℝ} (hφ : IsOrthonormalSystem φ) (n : ℕ) :
    MemLp (φ n) 2 (volume : Measure unitInterval) := hφ.1 n

/-- Kronecker-delta orthogonality relation for an orthonormal system on `unitInterval`. -/
theorem integral_mul {φ : ℕ → unitInterval → ℝ} (hφ : IsOrthonormalSystem φ) (m n : ℕ) :
    (∫ x : unitInterval, φ m x * φ n x) = if m = n then 1 else 0 := hφ.2 m n

/-- Since `volume` on `unitInterval` is a probability measure, every member of an orthonormal
system is Bochner integrable. -/
theorem integrable {φ : ℕ → unitInterval → ℝ} (hφ : IsOrthonormalSystem φ) (n : ℕ) :
    Integrable (φ n) (volume : Measure unitInterval) := (hφ.memLp n).integrable one_le_two

/-- The square of each member of an orthonormal system on `unitInterval` is integrable. -/
theorem integrable_sq {φ : ℕ → unitInterval → ℝ} (hφ : IsOrthonormalSystem φ) (n : ℕ) :
    Integrable (fun x ↦ (φ n x) ^ 2) (volume : Measure unitInterval) := (hφ.memLp n).integrable_sq

/-- Pairwise products of members of an orthonormal system on `unitInterval` are integrable. -/
theorem integrable_mul {φ : ℕ → unitInterval → ℝ} (hφ : IsOrthonormalSystem φ) (m n : ℕ) :
    Integrable (fun x ↦ φ m x * φ n x) (volume : Measure unitInterval) :=
  integrable_mul_of_memLp_two (hφ.memLp m) (hφ.memLp n)

/-- Self-inner-product normalization `∫ x, φ n x * φ n x = 1`. -/
theorem integral_mul_self {φ : ℕ → unitInterval → ℝ} (hφ : IsOrthonormalSystem φ) (n : ℕ) :
    (∫ x : unitInterval, φ n x * φ n x) = 1 := by simpa using hφ.2 n n

/-- Unit $L^2$-norm normalization `∫ x, (φ n x) ^ 2 = 1`. -/
theorem integral_sq {φ : ℕ → unitInterval → ℝ} (hφ : IsOrthonormalSystem φ) (n : ℕ) :
    (∫ x : unitInterval, (φ n x) ^ 2) = 1 := by simpa [sq] using hφ.integral_mul_self n

/-- Distinct members of an orthonormal system on `unitInterval` have zero inner product. -/
theorem integral_mul_of_ne {φ : ℕ → unitInterval → ℝ} (hφ : IsOrthonormalSystem φ)
    {m n : ℕ} (hmn : m ≠ n) : (∫ x : unitInterval, φ m x * φ n x) = 0 := by
  simpa [hmn] using hφ.2 m n

/-- Lifting an `IsOrthonormalSystem` to `Lp ℝ 2 (volume : Measure unitInterval)` yields a Hilbert
`Orthonormal ℝ` family. -/
theorem orthonormal {φ : ℕ → unitInterval → ℝ} (hφ : IsOrthonormalSystem φ) :
    Orthonormal ℝ (fun n ↦ (hφ.memLp n).toLp (φ n)) := by
  rw [orthonormal_iff_ite]; intro m n
  rw [inner_toLp_eq_integral_mul (hφ.memLp m) (hφ.memLp n), hφ.integral_mul m n]

end IsOrthonormalSystem

/-- Equivalence between `IsOrthonormalSystem φ` on `unitInterval` and `Orthonormal ℝ` of the
associated `Lp ℝ 2` equivalence classes. -/
theorem isOrthonormalSystem_iff_orthonormal {φ : ℕ → unitInterval → ℝ} :
    IsOrthonormalSystem φ ↔
      ∃ hLp : ∀ n, MemLp (φ n) 2 (volume : Measure unitInterval),
        Orthonormal ℝ (fun n ↦ (hLp n).toLp (φ n)) := by
  refine ⟨fun hφ ↦ ⟨hφ.memLp, hφ.orthonormal⟩, fun ⟨hLp, horth⟩ ↦ ⟨hLp, fun m n ↦ ?_⟩⟩
  rw [orthonormal_iff_ite] at horth
  rw [← inner_toLp_eq_integral_mul (hLp m) (hLp n), horth m n]

end PaperLib.unitInterval

namespace PaperLib.MeasureTheory

/-! ### Fourier coefficients, partial sums, Bessel's inequality, and primitives -/

/-- The `k`-th Fourier coefficient `∫ x : unitInterval, f x * φ k x` of `f` with respect to a
system `φ` on `[0, 1]`. -/
noncomputable def orthFourierCoeff (φ : ℕ → unitInterval → ℝ) (f : unitInterval → ℝ) (k : ℕ) : ℝ :=
  ∫ x : unitInterval, f x * φ k x

/-- Definitional unfolding of `PaperLib.MeasureTheory.orthFourierCoeff`. -/
theorem orthFourierCoeff_def (φ : ℕ → unitInterval → ℝ) (f : unitInterval → ℝ) (k : ℕ) :
    orthFourierCoeff φ f k = ∫ x : unitInterval, f x * φ k x := by rfl

@[simp, grind =] theorem orthFourierCoeff_zero (φ : ℕ → unitInterval → ℝ) (k : ℕ) :
    orthFourierCoeff φ 0 k = 0 := by simp [orthFourierCoeff]

@[simp, grind =]
theorem orthFourierCoeff_neg (φ : ℕ → unitInterval → ℝ) (f : unitInterval → ℝ) (k : ℕ) :
    orthFourierCoeff φ (-f) k = -orthFourierCoeff φ f k := by
  simp [orthFourierCoeff, neg_mul, integral_neg]

@[simp]
theorem orthFourierCoeff_const_mul (φ : ℕ → unitInterval → ℝ) (c : ℝ) (f : unitInterval → ℝ)
    (k : ℕ) : orthFourierCoeff φ (fun x ↦ c * f x) k = c * orthFourierCoeff φ f k := by
  simp [orthFourierCoeff, mul_assoc, integral_const_mul]

@[simp, grind =]
theorem orthFourierCoeff_smul (φ : ℕ → unitInterval → ℝ) (c : ℝ) (f : unitInterval → ℝ) (k : ℕ) :
    orthFourierCoeff φ (c • f) k = c * orthFourierCoeff φ f k :=
  orthFourierCoeff_const_mul φ c f k

/-- Additivity of `orthFourierCoeff` for functions whose products with `φ k` are integrable. -/
@[simp]
theorem orthFourierCoeff_add {φ : ℕ → unitInterval → ℝ} {f g : unitInterval → ℝ} {k : ℕ}
    (hf : Integrable (fun x ↦ f x * φ k x) (volume : Measure unitInterval))
    (hg : Integrable (fun x ↦ g x * φ k x) (volume : Measure unitInterval)) :
    orthFourierCoeff φ (f + g) k = orthFourierCoeff φ f k + orthFourierCoeff φ g k := by
  simp only [orthFourierCoeff, Pi.add_apply, add_mul]; exact integral_add hf hg

/-- Subtractivity of `orthFourierCoeff` for functions whose products with `φ k` are integrable. -/
@[simp]
theorem orthFourierCoeff_sub {φ : ℕ → unitInterval → ℝ} {f g : unitInterval → ℝ} {k : ℕ}
    (hf : Integrable (fun x ↦ f x * φ k x) (volume : Measure unitInterval))
    (hg : Integrable (fun x ↦ g x * φ k x) (volume : Measure unitInterval)) :
    orthFourierCoeff φ (f - g) k = orthFourierCoeff φ f k - orthFourierCoeff φ g k := by
  simp only [orthFourierCoeff, Pi.sub_apply, sub_mul]; exact integral_sub hf hg

/-- Almost-everywhere congruence of `orthFourierCoeff`. -/
theorem orthFourierCoeff_congr_ae {φ : ℕ → unitInterval → ℝ} {f g : unitInterval → ℝ}
    (hfg : f =ᵐ[volume] g) (k : ℕ) : orthFourierCoeff φ f k = orthFourierCoeff φ g k := by
  refine integral_congr_ae ?_; filter_upwards [hfg] with x hx; rw [hx]

/-- The `k`-th Fourier coefficient of `φ k` itself with respect to an orthonormal system `φ`
is `1`. -/
theorem orthFourierCoeff_self {φ : ℕ → unitInterval → ℝ}
    (hφ : unitInterval.IsOrthonormalSystem φ) (k : ℕ) :
    orthFourierCoeff φ (φ k) k = 1 := hφ.integral_mul_self k

/-- For `m ≠ k`, the `k`-th Fourier coefficient of `φ m` with respect to an orthonormal system `φ`
vanishes. -/
theorem orthFourierCoeff_of_ne {φ : ℕ → unitInterval → ℝ}
    (hφ : unitInterval.IsOrthonormalSystem φ) {m k : ℕ} (hmk : m ≠ k) :
    orthFourierCoeff φ (φ m) k = 0 := hφ.integral_mul_of_ne hmk

/-- Kronecker-delta evaluation of `orthFourierCoeff φ (φ m) k` for an orthonormal system `φ`. -/
theorem orthFourierCoeff_basis {φ : ℕ → unitInterval → ℝ}
    (hφ : unitInterval.IsOrthonormalSystem φ) (m k : ℕ) :
    orthFourierCoeff φ (φ m) k = if m = k then 1 else 0 := hφ.integral_mul m k

/-- The `n`-th orthogonal partial sum `∑ k ∈ Finset.range n, orthFourierCoeff φ f k * φ k x`. -/
noncomputable def orthPartialSum (φ : ℕ → unitInterval → ℝ) (f : unitInterval → ℝ) (n : ℕ)
    (x : unitInterval) : ℝ :=
  ∑ k ∈ Finset.range n, orthFourierCoeff φ f k * φ k x

/-- Definitional unfolding of `PaperLib.MeasureTheory.orthPartialSum`. -/
theorem orthPartialSum_def (φ : ℕ → unitInterval → ℝ) (f : unitInterval → ℝ) (n : ℕ)
    (x : unitInterval) :
    orthPartialSum φ f n x = ∑ k ∈ Finset.range n, orthFourierCoeff φ f k * φ k x := by rfl

@[simp, grind =]
theorem orthPartialSum_zero (φ : ℕ → unitInterval → ℝ) (f : unitInterval → ℝ) (x : unitInterval) :
    orthPartialSum φ f 0 x = 0 := by simp [orthPartialSum]

@[simp, grind =]
theorem orthPartialSum_zero_fun (φ : ℕ → unitInterval → ℝ) (n : ℕ) (x : unitInterval) :
    orthPartialSum φ 0 n x = 0 := by simp [orthPartialSum]

/-- Stepwise recurrence for `orthPartialSum`. -/
theorem orthPartialSum_succ (φ : ℕ → unitInterval → ℝ) (f : unitInterval → ℝ) (n : ℕ)
    (x : unitInterval) :
    orthPartialSum φ f (n + 1) x = orthPartialSum φ f n x + orthFourierCoeff φ f n * φ n x := by
  rw [orthPartialSum, Finset.sum_range_succ, orthPartialSum]

@[simp, grind =]
theorem orthPartialSum_neg (φ : ℕ → unitInterval → ℝ) (f : unitInterval → ℝ) (n : ℕ)
    (x : unitInterval) : orthPartialSum φ (-f) n x = -orthPartialSum φ f n x := by
  simp [orthPartialSum, Finset.sum_neg_distrib]

@[simp]
theorem orthPartialSum_const_mul (φ : ℕ → unitInterval → ℝ) (c : ℝ) (f : unitInterval → ℝ)
    (n : ℕ) (x : unitInterval) :
    orthPartialSum φ (fun y ↦ c * f y) n x = c * orthPartialSum φ f n x := by
  simp [orthPartialSum, mul_assoc, Finset.mul_sum]

@[simp, grind =]
theorem orthPartialSum_smul (φ : ℕ → unitInterval → ℝ) (c : ℝ) (f : unitInterval → ℝ) (n : ℕ)
    (x : unitInterval) : orthPartialSum φ (c • f) n x = c * orthPartialSum φ f n x :=
  orthPartialSum_const_mul φ c f n x

/-- The primitive `Φ_k(x) = ∫ u in Set.Iic x, φ k u` of the `k`-th function of `φ` on `[0, 1]`. -/
noncomputable def orthPrimitive (φ : ℕ → unitInterval → ℝ) (k : ℕ) (x : unitInterval) : ℝ :=
  ∫ u : unitInterval in Set.Iic x, φ k u

/-- Definitional unfolding of `PaperLib.MeasureTheory.orthPrimitive`. -/
theorem orthPrimitive_def (φ : ℕ → unitInterval → ℝ) (k : ℕ) (x : unitInterval) :
    orthPrimitive φ k x = ∫ u : unitInterval in Set.Iic x, φ k u := by
  rfl

@[simp, grind =]
theorem orthPrimitive_zero_right (φ : ℕ → unitInterval → ℝ) (k : ℕ) :
    orthPrimitive φ k 0 = 0 := by
  have hzero : (volume : Measure unitInterval).restrict (Set.Iic (0 : unitInterval)) = 0 := by
    rw [Measure.restrict_eq_zero, unitInterval.volume_Iic]
    simp
  rw [orthPrimitive, hzero, integral_zero_measure]

/-- At the right endpoint `1`, `orthPrimitive φ k 1` equals `orthFourierCoeff φ 1 k`. -/
theorem orthPrimitive_one_right (φ : ℕ → unitInterval → ℝ) (k : ℕ) :
    orthPrimitive φ k 1 = orthFourierCoeff φ 1 k := by
  have huniv : (Set.Iic (1 : unitInterval) : Set unitInterval) = Set.univ :=
    Set.eq_univ_of_forall fun u ↦ u.2.2
  rw [orthPrimitive, huniv, Measure.restrict_univ, orthFourierCoeff]
  simp

/-- Representation of `orthPrimitive φ k u` as the `k`-th Fourier coefficient of the indicator
function `(Set.Iic u).indicator 1`. -/
theorem orthPrimitive_eq_orthFourierCoeff_indicator (φ : ℕ → unitInterval → ℝ) (k : ℕ)
    (u : unitInterval) :
    orthPrimitive φ k u = orthFourierCoeff φ ((Set.Iic u).indicator 1) k := by
  rw [orthPrimitive, ← integral_indicator measurableSet_Iic, orthFourierCoeff]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Set.Iic u <;> simp [hx]

/-- Interval-integral representation of `orthPrimitive φ k x` via `Set.IccExtend`. -/
theorem orthPrimitive_eq_intervalIntegral_IccExtend (φ : ℕ → unitInterval → ℝ) (k : ℕ)
    (x : unitInterval) :
    orthPrimitive φ k x =
      ∫ t in (0 : ℝ)..(x : ℝ), Set.IccExtend zero_le_one (φ k) t := by
  rw [orthPrimitive, ← unitInterval.setIntegral_Iic_eq_intervalIntegral
    (Set.IccExtend zero_le_one (φ k)) x]
  refine setIntegral_congr_fun measurableSet_Iic fun u _ ↦ ?_
  exact (Set.IccExtend_val zero_le_one (φ k) u).symm

end PaperLib.MeasureTheory

open PaperLib.MeasureTheory

namespace PaperLib.unitInterval

/-- Finite Parseval identity for inner products of linear combinations of an orthonormal system
on `unitInterval`. -/
theorem IsOrthonormalSystem.integral_mul_sum {φ : ℕ → unitInterval → ℝ}
    (hφ : IsOrthonormalSystem φ) (c d : ℕ → ℝ) (s : Finset ℕ) :
    (∫ x : unitInterval, (∑ k ∈ s, c k * φ k x) * (∑ k ∈ s, d k * φ k x)) =
      ∑ k ∈ s, c k * d k := by
  let v : ℕ → Lp ℝ 2 (volume : Measure unitInterval) := fun k ↦ (hφ.memLp k).toLp (φ k)
  have hcoe (w : ℕ → ℝ) :
      (⇑(∑ k ∈ s, w k • v k) : unitInterval → ℝ) =ᵐ[volume] fun x ↦ ∑ k ∈ s, w k * φ k x := by
    filter_upwards [Lp.coeFn_finsetSum s (fun k ↦ w k • v k),
      ae_all_iff.2 fun k ↦ (Lp.coeFn_smul (w k) (v k)).trans
        ((hφ.memLp k).coeFn_toLp.const_smul (w k))] with x hsum hterm
    rw [hsum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by simpa [smul_eq_mul] using hterm k
  have hin := hφ.orthonormal.inner_sum c d s
  rw [L2.inner_def] at hin
  simp only [conj_trivial] at hin
  rw [← hin]; symm; refine integral_congr_ae ?_
  filter_upwards [hcoe c, hcoe d] with x hcx hdx
  dsimp only [v] at hcx hdx
  simp only [RCLike.inner_apply, conj_trivial]
  rw [hcx, hdx, mul_comm]

/-- Finite Parseval identity `∫ x, (∑ k ∈ s, c k * φ k x) ^ 2 = ∑ k ∈ s, (c k) ^ 2` for an
orthonormal system on `unitInterval`. -/
theorem IsOrthonormalSystem.integral_sq_sum {φ : ℕ → unitInterval → ℝ}
    (hφ : IsOrthonormalSystem φ) (c : ℕ → ℝ) (s : Finset ℕ) :
    (∫ x : unitInterval, (∑ k ∈ s, c k * φ k x) ^ 2) = ∑ k ∈ s, (c k) ^ 2 := by
  simpa [sq] using hφ.integral_mul_sum c c s

private lemma norm_sq_toLp_eq_integral_sq {f : unitInterval → ℝ}
    (hf : MemLp f 2 (volume : Measure unitInterval)) :
    ‖hf.toLp f‖ ^ 2 = ∫ x : unitInterval, (f x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_eq_integral_mul hf hf]
  simp_rw [sq]

private lemma inner_basis_toLp_eq_orthFourierCoeff {φ : ℕ → unitInterval → ℝ}
    (hφ : IsOrthonormalSystem φ) {f : unitInterval → ℝ}
    (hf : MemLp f 2 (volume : Measure unitInterval)) (k : ℕ) :
    ⟪(hφ.memLp k).toLp (φ k), hf.toLp f⟫ = orthFourierCoeff φ f k := by
  rw [inner_toLp_eq_integral_mul (hφ.memLp k) hf, orthFourierCoeff]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)

/-- **Bessel's inequality (finite subsets)**: for an orthonormal system `φ` on `unitInterval` and
any `f ∈ L²([0, 1])`, the sum of squared Fourier coefficients over any `s : Finset ℕ` is bounded
by `∫ x, (f x) ^ 2`. -/
theorem IsOrthonormalSystem.sum_sq_orthFourierCoeff_le {φ : ℕ → unitInterval → ℝ}
    (hφ : IsOrthonormalSystem φ) {f : unitInterval → ℝ}
    (hf : MemLp f 2 (volume : Measure unitInterval)) (s : Finset ℕ) :
    ∑ k ∈ s, (orthFourierCoeff φ f k) ^ 2 ≤ ∫ x : unitInterval, (f x) ^ 2 := by
  have h := hφ.orthonormal.sum_inner_products_le (s := s) (x := hf.toLp f)
  rwa [norm_sq_toLp_eq_integral_sq hf, Finset.sum_congr rfl fun k _ ↦ by
    rw [inner_basis_toLp_eq_orthFourierCoeff hφ hf k, Real.norm_eq_abs, sq_abs]] at h

/-- **Bessel summability**: for an orthonormal system `φ` on `unitInterval` and `f ∈ L²([0, 1])`,
the sequence of squared Fourier coefficients `k ↦ (orthFourierCoeff φ f k) ^ 2` is summable. -/
theorem IsOrthonormalSystem.summable_sq_orthFourierCoeff {φ : ℕ → unitInterval → ℝ}
    (hφ : IsOrthonormalSystem φ) {f : unitInterval → ℝ}
    (hf : MemLp f 2 (volume : Measure unitInterval)) :
    Summable (fun k ↦ (orthFourierCoeff φ f k) ^ 2) := by
  have h := hφ.orthonormal.inner_products_summable (x := hf.toLp f)
  refine h.congr fun k ↦ ?_
  rw [inner_basis_toLp_eq_orthFourierCoeff hφ hf k, Real.norm_eq_abs, sq_abs]

/-- **Bessel's inequality (infinite series)**: for an orthonormal system `φ` on `unitInterval` and
`f ∈ L²([0, 1])`, `∑' k, (orthFourierCoeff φ f k) ^ 2 ≤ ∫ x, (f x) ^ 2`. -/
theorem IsOrthonormalSystem.tsum_sq_orthFourierCoeff_le {φ : ℕ → unitInterval → ℝ}
    (hφ : IsOrthonormalSystem φ) {f : unitInterval → ℝ}
    (hf : MemLp f 2 (volume : Measure unitInterval)) :
    ∑' k, (orthFourierCoeff φ f k) ^ 2 ≤ ∫ x : unitInterval, (f x) ^ 2 := by
  have h := hφ.orthonormal.tsum_inner_products_le (x := hf.toLp f)
  rwa [norm_sq_toLp_eq_integral_sq hf, tsum_congr fun k ↦ by
    rw [inner_basis_toLp_eq_orthFourierCoeff hφ hf k, Real.norm_eq_abs, sq_abs]] at h

/-- Each orthogonal partial sum of `f` with respect to an orthonormal system `φ` lies in
`L²([0, 1])`. -/
theorem IsOrthonormalSystem.memLp_orthPartialSum {φ : ℕ → unitInterval → ℝ}
    (hφ : IsOrthonormalSystem φ) (f : unitInterval → ℝ) (n : ℕ) :
    MemLp (orthPartialSum φ f n) 2 (volume : Measure unitInterval) := by
  induction n with
  | zero =>
    have h0 : orthPartialSum φ f 0 = 0 := funext (orthPartialSum_zero φ f)
    rw [h0]
    exact MemLp.zero
  | succ m ih =>
    have hsucc : orthPartialSum φ f (m + 1) =
        fun x ↦ orthPartialSum φ f m x + orthFourierCoeff φ f m * φ m x :=
      funext (orthPartialSum_succ φ f m)
    rw [hsucc]
    exact ih.add ((hφ.memLp m).const_mul (orthFourierCoeff φ f m))

/-- Each orthogonal partial sum of `f` with respect to an orthonormal system `φ` is integrable on
`unitInterval`. -/
theorem IsOrthonormalSystem.integrable_orthPartialSum {φ : ℕ → unitInterval → ℝ}
    (hφ : IsOrthonormalSystem φ) (f : unitInterval → ℝ) (n : ℕ) :
    Integrable (orthPartialSum φ f n) (volume : Measure unitInterval) :=
  (hφ.memLp_orthPartialSum f n).integrable one_le_two

/-- The squared $L^2$ norm of the `n`-th partial sum `orthPartialSum φ f n` equals
`∑ k ∈ Finset.range n, (orthFourierCoeff φ f k) ^ 2`. -/
theorem IsOrthonormalSystem.integral_sq_orthPartialSum {φ : ℕ → unitInterval → ℝ}
    (hφ : IsOrthonormalSystem φ) (f : unitInterval → ℝ) (n : ℕ) :
    (∫ x : unitInterval, (orthPartialSum φ f n x) ^ 2) =
      ∑ k ∈ Finset.range n, (orthFourierCoeff φ f k) ^ 2 :=
  hφ.integral_sq_sum (orthFourierCoeff φ f) (Finset.range n)

/-- For any orthonormal system `φ` on `unitInterval`, each primitive `orthPrimitive φ k` is
continuous on `unitInterval`. -/
theorem IsOrthonormalSystem.continuous_orthPrimitive {φ : ℕ → unitInterval → ℝ}
    (hφ : IsOrthonormalSystem φ) (k : ℕ) :
    Continuous (orthPrimitive φ k) := by
  let G : ℝ → ℝ := Set.IccExtend zero_le_one (φ k)
  have hG_int : IntegrableOn G (Set.Icc (0 : ℝ) 1) volume :=
    (unitInterval.measurePreserving_coe.integrable_comp_emb
      unitInterval.measurableEmbedding_coe).1
      (by simpa [G, Function.comp_def] using hφ.integrable k)
  have hcont : ContinuousOn (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, G s) (Set.Icc (0 : ℝ) 1) := by
    refine (intervalIntegral.continuousOn_primitive_Icc hG_int).congr fun t ht ↦ ?_
    change (∫ s in (0 : ℝ)..t, G s) = ∫ s in Set.Icc (0 : ℝ) t, G s
    rw [intervalIntegral.integral_of_le ht.1, integral_Icc_eq_integral_Ioc]
  have heq : orthPrimitive φ k = fun x : unitInterval ↦ ∫ s in (0 : ℝ)..(x : ℝ), G s := by
    ext x
    exact orthPrimitive_eq_intervalIntegral_IccExtend φ k x
  rw [heq]
  exact hcont.comp_continuous continuous_subtype_val fun x ↦ x.2

private lemma memLp_indicator_Iic (u : unitInterval) :
    MemLp ((Set.Iic u).indicator (1 : unitInterval → ℝ)) 2 (volume : Measure unitInterval) :=
  MemLp.of_bound (measurable_const.indicator measurableSet_Iic).aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ Set.Iic u <;> simp [hx])

private lemma integral_sq_indicator_Iic (u : unitInterval) :
    (∫ x : unitInterval, ((Set.Iic u).indicator (1 : unitInterval → ℝ) x) ^ 2) = (u : ℝ) := by
  have hsq : (fun x : unitInterval ↦ ((Set.Iic u).indicator (1 : unitInterval → ℝ) x) ^ 2) =
      (Set.Iic u).indicator 1 := by
    ext x
    by_cases hx : x ∈ Set.Iic u <;> simp [hx]
  rw [hsq, integral_indicator_one measurableSet_Iic, measureReal_def, unitInterval.volume_Iic,
    ENNReal.toReal_ofReal u.2.1]

/-- **Bessel bound for primitives**: for an orthonormal system `φ` on `unitInterval`, every
`n : ℕ`, and every `u : unitInterval`, `∑ k ∈ Finset.range n, (orthPrimitive φ k u) ^ 2 ≤ u`. -/
theorem IsOrthonormalSystem.sum_sq_orthPrimitive_le {φ : ℕ → unitInterval → ℝ}
    (hφ : IsOrthonormalSystem φ) (n : ℕ) (u : unitInterval) :
    ∑ k ∈ Finset.range n, (orthPrimitive φ k u) ^ 2 ≤ (u : ℝ) := by
  simp_rw [orthPrimitive_eq_orthFourierCoeff_indicator]
  exact (hφ.sum_sq_orthFourierCoeff_le (memLp_indicator_Iic u) (Finset.range n)).trans_eq
    (integral_sq_indicator_Iic u)

/-- Uniform Bessel bound `∑ k ∈ Finset.range n, (orthPrimitive φ k u) ^ 2 ≤ 1` on `unitInterval`. -/
theorem IsOrthonormalSystem.sum_sq_orthPrimitive_le_one {φ : ℕ → unitInterval → ℝ}
    (hφ : IsOrthonormalSystem φ) (n : ℕ) (u : unitInterval) :
    ∑ k ∈ Finset.range n, (orthPrimitive φ k u) ^ 2 ≤ 1 :=
  (hφ.sum_sq_orthPrimitive_le n u).trans u.2.2

/-- Summability of squared primitives `k ↦ (orthPrimitive φ k u) ^ 2` at each `u : unitInterval`. -/
theorem IsOrthonormalSystem.summable_sq_orthPrimitive {φ : ℕ → unitInterval → ℝ}
    (hφ : IsOrthonormalSystem φ) (u : unitInterval) :
    Summable (fun k ↦ (orthPrimitive φ k u) ^ 2) := by
  simp_rw [orthPrimitive_eq_orthFourierCoeff_indicator]
  exact hφ.summable_sq_orthFourierCoeff (memLp_indicator_Iic u)

/-- Infinite-series Bessel bound `∑' k, (orthPrimitive φ k u) ^ 2 ≤ u` on `unitInterval`. -/
theorem IsOrthonormalSystem.tsum_sq_orthPrimitive_le {φ : ℕ → unitInterval → ℝ}
    (hφ : IsOrthonormalSystem φ) (u : unitInterval) :
    ∑' k, (orthPrimitive φ k u) ^ 2 ≤ (u : ℝ) := by
  simp_rw [orthPrimitive_eq_orthFourierCoeff_indicator]
  exact (hφ.tsum_sq_orthFourierCoeff_le (memLp_indicator_Iic u)).trans_eq
    (integral_sq_indicator_Iic u)

/-- Uniform infinite-series Bessel bound `∑' k, (orthPrimitive φ k u) ^ 2 ≤ 1` on `unitInterval`. -/
theorem IsOrthonormalSystem.tsum_sq_orthPrimitive_le_one {φ : ℕ → unitInterval → ℝ}
    (hφ : IsOrthonormalSystem φ) (u : unitInterval) :
    ∑' k, (orthPrimitive φ k u) ^ 2 ≤ 1 :=
  (hφ.tsum_sq_orthPrimitive_le u).trans u.2.2

/-! ### Almost-everywhere square-average decay -/

private lemma inv_sq_le_rpow_mul_rpow {n k : ℕ} (hk : k < n) :
    (1 / (n : ℝ) ^ 2) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hkn : (k : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hk
  have hrpow_le : (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
    rw [Real.rpow_neg hn_pos.le, Real.rpow_neg hk1_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hk1_pos _)
      (Real.rpow_le_rpow hk1_pos.le hkn (by positivity))
  have hsplit : 1 / (n : ℝ) ^ 2 = (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [one_div, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_neg hn_pos.le,
      ← Real.rpow_add hn_pos]
    norm_num
  rw [hsplit]
  exact mul_le_mul_of_nonneg_left hrpow_le (Real.rpow_nonneg hn_pos.le _)

/-- **Almost-everywhere $O(n^{-1/2})$ decay of square averages**: for any orthonormal system `φ`
on `unitInterval`, at almost every `x`,
`(1 / n ^ 2) * ∑ k ∈ Finset.range n, (φ k x) ^ 2 = O(n ^ (-1/2))` as `n → ∞`. -/
theorem IsOrthonormalSystem.isBigO_inv_sq_sum_sq_ae {φ : ℕ → unitInterval → ℝ}
    (hφ : IsOrthonormalSystem φ) :
    ∀ᵐ x ∂(volume : Measure unitInterval),
      (fun n : ℕ ↦ (1 / (n : ℝ) ^ 2) * ∑ k ∈ Finset.range n, (φ k x) ^ 2) =O[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
  let w : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ))
  let g : ℕ → unitInterval → ℝ≥0∞ := fun k x ↦ ENNReal.ofReal (w k * (φ k x) ^ 2)
  have hw_nonneg : ∀ k, 0 ≤ w k := fun k ↦ Real.rpow_nonneg (by positivity) _
  have hg_meas : ∀ k, AEMeasurable (g k) (volume : Measure unitInterval) := fun k ↦
    (((hφ.memLp k).aestronglyMeasurable.aemeasurable.pow_const 2).const_mul (w k)).ennreal_ofReal
  have hg_lint : ∀ k, (∫⁻ x : unitInterval, g k x) = ENNReal.ofReal (w k) := by
    intro k
    rw [← ofReal_integral_eq_lintegral_ofReal ((hφ.integrable_sq k).const_mul (w k))
      (Eventually.of_forall fun x ↦ mul_nonneg (hw_nonneg k) (sq_nonneg _)),
      integral_const_mul, hφ.integral_sq k, mul_one]
  have hw_sum : Summable w := by
    have hp : Summable (fun m : ℕ ↦ (m : ℝ) ^ (-(3 / 2 : ℝ))) :=
      Real.summable_nat_rpow.2 (by norm_num)
    exact ((_root_.summable_nat_add_iff 1).2 hp).congr fun k ↦ by simp [w]
  have hlt_top : (∫⁻ x : unitInterval, ∑' k, g k x) < ⊤ := by
    rw [lintegral_tsum hg_meas]
    simp_rw [hg_lint]
    rw [← ENNReal.ofReal_tsum_of_nonneg hw_nonneg hw_sum]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hg_meas) hlt_top.ne] with x hx
  rw [Asymptotics.isBigO_iff]
  refine ⟨(∑' k, g k x).toReal, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_nonneg : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
  have hsum_nonneg : 0 ≤ (1 / (n : ℝ) ^ 2) * ∑ k ∈ Finset.range n, (φ k x) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
  have hpart_le : ∑ k ∈ Finset.range n, w k * (φ k x) ^ 2 ≤ (∑' k, g k x).toReal := by
    have hofReal : ENNReal.ofReal (∑ k ∈ Finset.range n, w k * (φ k x) ^ 2) ≤ ∑' k, g k x := by
      rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (hw_nonneg k) (sq_nonneg _)]
      exact sum_le_tsum (Finset.range n)
    exact (ENNReal.ofReal_le_iff_le_toReal hx.ne).mp hofReal
  rw [Real.norm_of_nonneg hsum_nonneg, Real.norm_of_nonneg hn_nonneg, Finset.mul_sum]
  calc
    ∑ k ∈ Finset.range n, 1 / (n : ℝ) ^ 2 * (φ k x) ^ 2
      ≤ ∑ k ∈ Finset.range n,
          (n : ℝ) ^ (-(1 / 2 : ℝ)) * (w k * (φ k x) ^ 2) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (inv_sq_le_rpow_mul_rpow (Finset.mem_range.1 hk))
          (sq_nonneg _)
    _ = (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ k ∈ Finset.range n, w k * (φ k x) ^ 2 := by
        rw [← Finset.mul_sum]
    _ ≤ (∑' k, g k x).toReal * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [mul_comm ((∑' k, g k x).toReal)]
        exact mul_le_mul_of_nonneg_left hpart_le hn_nonneg

/-- **Almost-everywhere convergence to zero of square averages**: for any orthonormal system `φ`
on `unitInterval`, `(1 / n ^ 2) * ∑ k ∈ Finset.range n, (φ k x) ^ 2 → 0` almost everywhere as
`n → ∞`. -/
theorem IsOrthonormalSystem.tendsto_inv_sq_sum_sq_zero_ae {φ : ℕ → unitInterval → ℝ}
    (hφ : IsOrthonormalSystem φ) :
    ∀ᵐ x ∂(volume : Measure unitInterval),
      Filter.Tendsto (fun n : ℕ ↦ (1 / (n : ℝ) ^ 2) * ∑ k ∈ Finset.range n, (φ k x) ^ 2)
        Filter.atTop (𝓝 0) := by
  have hrpow : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) Filter.atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hφ.isBigO_inv_sq_sum_sq_ae] with x hx
  exact hx.trans_tendsto hrpow

/-! ### Classical concrete orthonormal systems on `unitInterval` -/

/-! #### Positive-frequency cosine orthonormal system -/

/-- The positive-frequency cosine system `φ_k(x) = √2 * cos(2π(k + 1)x)` on `unitInterval`. -/
noncomputable def cosOrthonormal (k : ℕ) (x : unitInterval) : ℝ :=
  √2 * Real.cos (2 * Real.pi * ((k : ℝ) + 1) * (x : ℝ))

/-- Definitional unfolding of `PaperLib.unitInterval.cosOrthonormal`. -/
theorem cosOrthonormal_def (k : ℕ) (x : unitInterval) :
    cosOrthonormal k x = √2 * Real.cos (2 * Real.pi * ((k : ℝ) + 1) * (x : ℝ)) := by
  rfl

/-- Each `cosOrthonormal k` is continuous on `unitInterval`. -/
theorem continuous_cosOrthonormal (k : ℕ) : Continuous (cosOrthonormal k) :=
  continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val))

private lemma intervalIntegral_cos_two_pi_int_mul (z : ℤ) :
    (∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * (z : ℝ) * t)) = if z = 0 then 1 else 0 := by
  split_ifs with hz
  · subst hz
    simp
  · let c : ℝ := 2 * Real.pi * (z : ℝ)
    have hc : c ≠ 0 := mul_ne_zero Real.two_pi_pos.ne' (Int.cast_ne_zero.2 hz)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ Real.sin (c * s) / c) (Real.cos (c * t)) t := by
      intro t _
      have hd := ((Real.hasDerivAt_sin (c * t)).comp t
        ((hasDerivAt_id t).const_mul c)).div_const c
      simpa [mul_comm, hc] using hd
    have hcont : IntervalIntegrable (fun t : ℝ ↦ Real.cos (c * t)) volume 0 1 :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id')).intervalIntegrable 0 1
    rw [show (fun t : ℝ ↦ Real.cos (2 * Real.pi * (z : ℝ) * t)) = fun t ↦ Real.cos (c * t) from rfl,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont]
    have hsin1 : Real.sin c = 0 := by
      rw [show c = ((2 * z : ℤ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_int_mul_pi (2 * z)
    rw [mul_one, mul_zero, Real.sin_zero, hsin1, zero_div, sub_zero]

/-- The positive-frequency cosine family `cosOrthonormal` is an orthonormal system on
`unitInterval`. -/
theorem isOrthonormalSystem_cosOrthonormal : IsOrthonormalSystem cosOrthonormal := by
  refine ⟨fun n ↦ MemLp.of_bound (continuous_cosOrthonormal n).aestronglyMeasurable √2
    (Eventually.of_forall fun x ↦ ?_), fun m n ↦ ?_⟩
  · rw [Real.norm_eq_abs, cosOrthonormal_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)
  have hrew : (∫ x : unitInterval, cosOrthonormal m x * cosOrthonormal n x) =
      ∫ t in (0 : ℝ)..1,
        2 * Real.cos (2 * Real.pi * ((m : ℝ) + 1) * t) *
          Real.cos (2 * Real.pi * ((n : ℝ) + 1) * t) := by
    simp_rw [cosOrthonormal_def]
    rw [← TauCeti.intervalIntegral_eq_integral_unitInterval
      (fun t : ℝ ↦ √2 * Real.cos (2 * Real.pi * ((m : ℝ) + 1) * t) *
        (√2 * Real.cos (2 * Real.pi * ((n : ℝ) + 1) * t)))]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    calc
      √2 * Real.cos (2 * Real.pi * ((m : ℝ) + 1) * t) *
          (√2 * Real.cos (2 * Real.pi * ((n : ℝ) + 1) * t))
        = (√2 * √2) * Real.cos (2 * Real.pi * ((m : ℝ) + 1) * t) *
            Real.cos (2 * Real.pi * ((n : ℝ) + 1) * t) := by ring
      _ = 2 * Real.cos (2 * Real.pi * ((m : ℝ) + 1) * t) *
            Real.cos (2 * Real.pi * ((n : ℝ) + 1) * t) := by
            rw [Real.mul_self_sqrt zero_le_two]
  rw [hrew]
  let z₁ : ℤ := (m : ℤ) - (n : ℤ)
  let z₂ : ℤ := (m : ℤ) + (n : ℤ) + 2
  have hprod : ∀ t : ℝ,
      2 * Real.cos (2 * Real.pi * ((m : ℝ) + 1) * t) *
        Real.cos (2 * Real.pi * ((n : ℝ) + 1) * t) =
      Real.cos (2 * Real.pi * (z₁ : ℝ) * t) + Real.cos (2 * Real.pi * (z₂ : ℝ) * t) := by
    intro t
    have ha : 2 * Real.pi * (z₁ : ℝ) * t =
        2 * Real.pi * ((m : ℝ) + 1) * t - 2 * Real.pi * ((n : ℝ) + 1) * t := by
      simp only [z₁, Int.cast_sub, Int.cast_natCast]
      ring
    have hb : 2 * Real.pi * (z₂ : ℝ) * t =
        2 * Real.pi * ((m : ℝ) + 1) * t + 2 * Real.pi * ((n : ℝ) + 1) * t := by
      simp only [z₂, Int.cast_add, Int.cast_natCast, Int.cast_ofNat]
      ring
    rw [ha, hb, Real.cos_sub, Real.cos_add]
    ring
  simp_rw [hprod]
  have hint₁ : IntervalIntegrable (fun t : ℝ ↦ Real.cos (2 * Real.pi * (z₁ : ℝ) * t)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id')).intervalIntegrable 0 1
  have hint₂ : IntervalIntegrable (fun t : ℝ ↦ Real.cos (2 * Real.pi * (z₂ : ℝ) * t)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id')).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add hint₁ hint₂,
    intervalIntegral_cos_two_pi_int_mul z₁, intervalIntegral_cos_two_pi_int_mul z₂]
  have hz₂ : z₂ ≠ 0 := by omega
  have hz₁ : z₁ = 0 ↔ m = n := by omega
  simp [hz₂, hz₁]

/-- Every positive-frequency cosine `cosOrthonormal k` integrates to `0` on `unitInterval`. -/
theorem integral_cosOrthonormal (k : ℕ) : (∫ x : unitInterval, cosOrthonormal k x) = 0 := by
  have heq : (∫ x : unitInterval, cosOrthonormal k x) =
      √2 * ∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * (((k : ℤ) + 1 : ℤ) : ℝ) * t) := by
    rw [← intervalIntegral.integral_const_mul,
      TauCeti.intervalIntegral_eq_integral_unitInterval]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [cosOrthonormal]
  rw [heq, intervalIntegral_cos_two_pi_int_mul ((k : ℤ) + 1)]
  have hk : ((k : ℤ) + 1) ≠ 0 := by omega
  simp [hk]

/-- Explicit closed form of the primitive `orthPrimitive cosOrthonormal k x` on `unitInterval`. -/
theorem orthPrimitive_cosOrthonormal (k : ℕ) (x : unitInterval) :
    MeasureTheory.orthPrimitive cosOrthonormal k x =
      √2 * Real.sin (2 * Real.pi * ((k : ℝ) + 1) * (x : ℝ)) /
        (2 * Real.pi * ((k : ℝ) + 1)) := by
  let c : ℝ := 2 * Real.pi * ((k : ℝ) + 1)
  have hc : c ≠ 0 := by positivity
  have hrew : MeasureTheory.orthPrimitive cosOrthonormal k x =
      ∫ t in (0 : ℝ)..(x : ℝ), √2 * Real.cos (c * t) := by
    rw [MeasureTheory.orthPrimitive,
      ← setIntegral_Iic_eq_intervalIntegral (fun t : ℝ ↦ √2 * Real.cos (c * t)) x]
    exact setIntegral_congr_fun measurableSet_Iic fun u _ ↦ rfl
  rw [hrew]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (x : ℝ),
      HasDerivAt (fun s : ℝ ↦ √2 * Real.sin (c * s) / c) (√2 * Real.cos (c * t)) t := by
    intro t _
    have hd := (((Real.hasDerivAt_sin (c * t)).comp t
      ((hasDerivAt_id t).const_mul c)).const_mul √2).div_const c
    refine hd.congr_deriv ?_
    field_simp [hc]
  have hint : IntervalIntegrable (fun t : ℝ ↦ √2 * Real.cos (c * t)) volume 0 (x : ℝ) :=
    (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id'))).intervalIntegrable 0 (x : ℝ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [c]

/-- Uniform $O((k + 1)^{-2})$ bound on the integrated primitive of `cosOrthonormal k`. -/
theorem abs_integral_Iic_orthPrimitive_cosOrthonormal_le (k : ℕ) (t : unitInterval) :
    |∫ u : unitInterval in Set.Iic t, MeasureTheory.orthPrimitive cosOrthonormal k u| ≤
      1 / (Real.pi ^ 2 * ((k : ℝ) + 1) ^ 2) := by
  let c : ℝ := 2 * Real.pi * ((k : ℝ) + 1)
  have hc_pos : 0 < c := by positivity
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hrew : (∫ u : unitInterval in Set.Iic t, MeasureTheory.orthPrimitive cosOrthonormal k u) =
      ∫ s in (0 : ℝ)..(t : ℝ), √2 * Real.sin (c * s) / c := by
    rw [← setIntegral_Iic_eq_intervalIntegral (fun s : ℝ ↦ √2 * Real.sin (c * s) / c) t]
    exact setIntegral_congr_fun measurableSet_Iic fun u _ ↦ orthPrimitive_cosOrthonormal k u
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) (t : ℝ),
      HasDerivAt (fun r : ℝ ↦ -√2 * Real.cos (c * r) / c ^ 2)
        (√2 * Real.sin (c * s) / c) s := by
    intro s _
    have hd := (((Real.hasDerivAt_cos (c * s)).comp s
      ((hasDerivAt_id s).const_mul c)).const_mul (-√2)).div_const (c ^ 2)
    refine hd.congr_deriv ?_
    field_simp [hc_ne]
  have hint : IntervalIntegrable (fun s : ℝ ↦ √2 * Real.sin (c * s) / c) volume 0 (t : ℝ) :=
    ((continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id'))).div_const c).intervalIntegrable 0 (t : ℝ)
  rw [hrew, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hval : -√2 * Real.cos (c * (t : ℝ)) / c ^ 2 - -√2 * Real.cos (c * 0) / c ^ 2 =
      √2 * (1 - Real.cos (c * (t : ℝ))) / c ^ 2 := by
    simp only [mul_zero, Real.cos_zero]
    ring
  rw [hval]
  have h1m_nonneg : 0 ≤ 1 - Real.cos (c * (t : ℝ)) := sub_nonneg.2 (Real.cos_le_one _)
  have h1m_le : 1 - Real.cos (c * (t : ℝ)) ≤ 2 := by linarith [Real.neg_one_le_cos (c * (t : ℝ))]
  have hnonneg : 0 ≤ √2 * (1 - Real.cos (c * (t : ℝ))) / c ^ 2 := by positivity
  have hsqrt2_le : √2 ≤ 2 := by
    rw [Real.sqrt_le_left zero_le_two]
    norm_num
  rw [abs_of_nonneg hnonneg]
  calc
    √2 * (1 - Real.cos (c * (t : ℝ))) / c ^ 2
      ≤ 2 * 2 / c ^ 2 := by gcongr
    _ = 1 / (Real.pi ^ 2 * ((k : ℝ) + 1) ^ 2) := by
      simp only [c]
      field_simp [Real.pi_ne_zero]

/-! #### $L^2$-normalized Haar orthonormal system -/

/-- The $L^2$-normalized Haar system on `unitInterval`: `haarOrthonormal 0 = 1`, and for `n ≥ 1`,
`haarOrthonormal n x = √(2 ^ Nat.log 2 n) * TauCeti.unitInterval.haarFun n x`. -/
noncomputable def haarOrthonormal (n : ℕ) (x : unitInterval) : ℝ :=
  if n = 0 then 1 else √((2 : ℝ) ^ Nat.log 2 n) * TauCeti.unitInterval.haarFun n x

/-- Definitional unfolding of `PaperLib.unitInterval.haarOrthonormal`. -/
theorem haarOrthonormal_def (n : ℕ) (x : unitInterval) :
    haarOrthonormal n x =
      if n = 0 then 1 else √((2 : ℝ) ^ Nat.log 2 n) * TauCeti.unitInterval.haarFun n x := by
  rfl

@[simp, grind =]
theorem haarOrthonormal_zero (x : unitInterval) : haarOrthonormal 0 x = 1 := by
  rfl

/-- Evaluation of `haarOrthonormal n` for `n ≠ 0`. -/
theorem haarOrthonormal_of_ne_zero {n : ℕ} (hn : n ≠ 0) (x : unitInterval) :
    haarOrthonormal n x = √((2 : ℝ) ^ Nat.log 2 n) * TauCeti.unitInterval.haarFun n x :=
  ite_eq_right_iff.2 fun h ↦ absurd h hn

/-- Evaluation of `haarOrthonormal m` on the `s`-th dyadic block `2 ^ s ≤ m < 2 ^ (s + 1)`. -/
theorem haarOrthonormal_of_two_pow_le {s m : ℕ} (hlo : 2 ^ s ≤ m) (hhi : m < 2 ^ (s + 1))
    (x : unitInterval) :
    haarOrthonormal m x = √((2 : ℝ) ^ s) * TauCeti.unitInterval.haarFun m x := by
  have hm : m ≠ 0 := (Nat.two_pow_pos s |>.trans_le hlo).ne'
  rw [haarOrthonormal_of_ne_zero hm, Nat.log_eq_of_pow_le_of_lt_pow hlo hhi]

private lemma memLp_haarOrthonormal (p : ℝ≥0∞) (n : ℕ) :
    MemLp (haarOrthonormal n) p (volume : Measure unitInterval) := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact memLp_const 1
  · have hfn : haarOrthonormal n =
        fun x ↦ √((2 : ℝ) ^ Nat.log 2 n) * TauCeti.unitInterval.haarFun n x :=
      funext (haarOrthonormal_of_ne_zero hn)
    rw [hfn]
    exact (TauCeti.unitInterval.memLp_haarFun p n).const_mul _

private lemma integral_haarFun_mul_of_lt {m n : ℕ} (hmn : m < n) :
    (∫ x : unitInterval, TauCeti.unitInterval.haarFun m x *
      TauCeti.unitInterval.haarFun n x) = 0 := by
  have hn : 0 < n := Nat.zero_lt_of_lt hmn
  have hm_meas : StronglyMeasurable[TauCeti.unitInterval.dyadicFiltration n]
      (TauCeti.unitInterval.haarFun m) :=
    (TauCeti.unitInterval.measurable_haarFun_dyadicFiltration m).stronglyMeasurable.mono
      (TauCeti.unitInterval.dyadicFiltration.mono (Nat.succ_le_of_lt hmn))
  have hint_n : Integrable (TauCeti.unitInterval.haarFun n) (volume : Measure unitInterval) :=
    (TauCeti.unitInterval.memLp_haarFun 1 n).integrable le_rfl
  have hint_prod : Integrable
      (TauCeti.unitInterval.haarFun m * TauCeti.unitInterval.haarFun n)
      (volume : Measure unitInterval) :=
    Integrable.of_bound
      ((TauCeti.unitInterval.measurable_haarFun m).mul
        (TauCeti.unitInterval.measurable_haarFun n)).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by
        rw [Pi.mul_apply, norm_mul]
        nlinarith [norm_nonneg (TauCeti.unitInterval.haarFun m x),
          norm_nonneg (TauCeti.unitInterval.haarFun n x),
          TauCeti.unitInterval.norm_haarFun_le m x,
          TauCeti.unitInterval.norm_haarFun_le n x])
  have hce : (volume : Measure unitInterval)[TauCeti.unitInterval.haarFun m *
      TauCeti.unitInterval.haarFun n | TauCeti.unitInterval.dyadicFiltration n] =ᵐ[volume] 0 := by
    refine (condExp_mul_of_stronglyMeasurable_left hm_meas hint_prod hint_n).trans ?_
    filter_upwards [TauCeti.unitInterval.condExp_haarFun hn] with x hx
    simp [hx]
  have hle := TauCeti.unitInterval.dyadicFiltration.le n
  have : SigmaFinite ((volume : Measure unitInterval).trim hle) :=
    (inferInstance : IsFiniteMeasure ((volume : Measure unitInterval).trim hle)).toSigmaFinite
  calc
    (∫ x : unitInterval, TauCeti.unitInterval.haarFun m x * TauCeti.unitInterval.haarFun n x)
      = ∫ x : unitInterval, (volume : Measure unitInterval)[TauCeti.unitInterval.haarFun m *
          TauCeti.unitInterval.haarFun n | TauCeti.unitInterval.dyadicFiltration n] x :=
        (integral_condExp hle).symm
    _ = 0 := by
        rw [integral_congr_ae hce]
        simp

private lemma integral_haarFun_sq {n : ℕ} (hn : 0 < n) :
    (∫ x : unitInterval, (TauCeti.unitInterval.haarFun n x) ^ 2) =
      ((2 : ℝ) ^ Nat.log 2 n)⁻¹ := by
  have hsq : (fun x : unitInterval ↦ (TauCeti.unitInterval.haarFun n x) ^ 2) =
      (TauCeti.unitInterval.dyadicCell n).indicator 1 := by
    ext x
    by_cases hx : x ∈ TauCeti.unitInterval.dyadicCell n
    · rw [TauCeti.unitInterval.dyadicCell_eq_union hn] at hx
      rcases hx with hx0 | hx1
      · simp [hx0, TauCeti.unitInterval.dyadicCell_eq_union hn,
          TauCeti.unitInterval.haarFun_eq_one hn hx0]
      · simp [hx1, TauCeti.unitInterval.dyadicCell_eq_union hn,
          TauCeti.unitInterval.haarFun_eq_neg_one hn hx1]
    · simp [hx, TauCeti.unitInterval.haarFun_eq_zero hn hx]
  rw [hsq, integral_indicator_one (TauCeti.unitInterval.measurableSet_dyadicCell n),
    measureReal_def, TauCeti.unitInterval.volume_dyadicCell hn, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat]

/-- The $L^2$-normalized Haar family `haarOrthonormal` is an orthonormal system on
`unitInterval`. -/
theorem isOrthonormalSystem_haarOrthonormal :
    IsOrthonormalSystem haarOrthonormal := by
  refine ⟨memLp_haarOrthonormal 2, fun m n ↦ ?_⟩
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hrew : (fun x : unitInterval ↦ haarOrthonormal m x * haarOrthonormal m x) =
          fun x ↦ (2 : ℝ) ^ Nat.log 2 m * (TauCeti.unitInterval.haarFun m x) ^ 2 := by
        ext x
        rw [haarOrthonormal_of_ne_zero hm.ne']
        calc
          √((2 : ℝ) ^ Nat.log 2 m) * TauCeti.unitInterval.haarFun m x *
              (√((2 : ℝ) ^ Nat.log 2 m) * TauCeti.unitInterval.haarFun m x)
            = (√((2 : ℝ) ^ Nat.log 2 m) * √((2 : ℝ) ^ Nat.log 2 m)) *
                (TauCeti.unitInterval.haarFun m x) ^ 2 := by ring
          _ = (2 : ℝ) ^ Nat.log 2 m * (TauCeti.unitInterval.haarFun m x) ^ 2 := by
              rw [Real.mul_self_sqrt (by positivity)]
      rw [hrew, integral_const_mul, integral_haarFun_sq hm,
        mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero)]
  · simp only [hmn, ↓reduceIte]
    have hhaar_orth : (∫ x : unitInterval,
        TauCeti.unitInterval.haarFun m x * TauCeti.unitInterval.haarFun n x) = 0 := by
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · exact integral_haarFun_mul_of_lt hlt
      · exact absurd rfl hmn
      · simpa [mul_comm] using integral_haarFun_mul_of_lt hgt
    let c : ℕ → ℝ := fun k ↦ if k = 0 then 1 else √((2 : ℝ) ^ Nat.log 2 k)
    have hfac : ∀ k x, haarOrthonormal k x = c k * TauCeti.unitInterval.haarFun k x := by
      intro k x
      rcases eq_or_ne k 0 with rfl | hk
      · simp [c]
      · simp [c, hk, haarOrthonormal_of_ne_zero hk]
    have hprod : (fun x : unitInterval ↦ haarOrthonormal m x * haarOrthonormal n x) =
        fun x ↦ (c m * c n) *
          (TauCeti.unitInterval.haarFun m x * TauCeti.unitInterval.haarFun n x) := by
      ext x
      rw [hfac m x, hfac n x]
      ring
    rw [hprod, integral_const_mul, hhaar_orth, mul_zero]

/-- For `m ≥ 1`, `haarOrthonormal m` integrates to `0` on `unitInterval`. -/
theorem integral_haarOrthonormal_of_pos {m : ℕ} (hm : 0 < m) :
    (∫ x : unitInterval, haarOrthonormal m x) = 0 := by
  have hfn : haarOrthonormal m =
      fun x ↦ √((2 : ℝ) ^ Nat.log 2 m) * TauCeti.unitInterval.haarFun m x :=
    funext (haarOrthonormal_of_ne_zero hm.ne')
  rw [hfn, integral_const_mul, TauCeti.unitInterval.integral_haarFun hm, mul_zero]

/-- For `m ≥ 1` (in particular for `2 ^ s ≤ m < 2 ^ (s + 1)`), `haarOrthonormal m` vanishes
outside `TauCeti.unitInterval.dyadicCell m`. -/
theorem haarOrthonormal_eq_zero_of_notMem_dyadicCell {m : ℕ} (hm : 0 < m) {x : unitInterval}
    (hx : x ∉ TauCeti.unitInterval.dyadicCell m) :
    haarOrthonormal m x = 0 := by
  rw [haarOrthonormal_of_ne_zero hm.ne', TauCeti.unitInterval.haarFun_eq_zero hm hx, mul_zero]

private lemma mem_dyadicCell_bounds {s m : ℕ} (hlo : 2 ^ s ≤ m) (hhi : m < 2 ^ (s + 1))
    {y : unitInterval} (hy : y ∈ TauCeti.unitInterval.dyadicCell m) :
    ((m : ℝ) - (2 : ℝ) ^ s) / (2 : ℝ) ^ s ≤ (y : ℝ) ∧
      (y : ℝ) ≤ ((m : ℝ) - (2 : ℝ) ^ s + 1) / (2 : ℝ) ^ s := by
  have hm : 0 < m := (Nat.two_pow_pos s).trans_le hlo
  have hlog : Nat.log 2 m = s := Nat.log_eq_of_pow_le_of_lt_pow hlo hhi
  rw [TauCeti.unitInterval.dyadicCell_eq_preimage_cellIdx hm, hlog, Set.mem_preimage,
    Set.mem_singleton_iff] at hy
  have h1 := TauCeti.unitInterval.cellIdx_div_le (2 ^ s) y
  have h2 := TauCeti.unitInterval.le_cellIdx_add_one_div (Nat.two_pow_pos s) y
  rw [hy, Nat.cast_sub hlo, Nat.cast_pow, Nat.cast_ofNat] at h1 h2
  exact ⟨h1, h2⟩

/-- For `2 ^ s ≤ m < 2 ^ (s + 1)`, `orthPrimitive haarOrthonormal m u = 0` whenever
`(u : ℝ) ≤ (m - 2 ^ s) / 2 ^ s`. -/
theorem orthPrimitive_haarOrthonormal_eq_zero_of_le {s m : ℕ} (hlo : 2 ^ s ≤ m)
    (hhi : m < 2 ^ (s + 1)) {u : unitInterval}
    (hu : (u : ℝ) ≤ ((m : ℝ) - (2 : ℝ) ^ s) / (2 : ℝ) ^ s) :
    MeasureTheory.orthPrimitive haarOrthonormal m u = 0 := by
  have hm : 0 < m := (Nat.two_pow_pos s).trans_le hlo
  rw [MeasureTheory.orthPrimitive]
  have hae : ∀ᵐ y : unitInterval ∂(volume : Measure unitInterval).restrict (Set.Iic u),
      haarOrthonormal m y = 0 := by
    rw [ae_restrict_iff' measurableSet_Iic]
    have hne : ∀ᵐ y : unitInterval ∂(volume : Measure unitInterval), y ≠ u := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with y hyu hy_le
    have hlt : (y : ℝ) < (u : ℝ) := lt_of_le_of_ne hy_le fun h ↦ hyu (Subtype.ext h)
    refine haarOrthonormal_eq_zero_of_notMem_dyadicCell hm fun hym ↦ ?_
    linarith [(mem_dyadicCell_bounds hlo hhi hym).1]
  rw [integral_congr_ae hae, integral_zero]

/-- For `2 ^ s ≤ m < 2 ^ (s + 1)`, `orthPrimitive haarOrthonormal m u = 0` whenever
`(m - 2 ^ s + 1) / 2 ^ s ≤ (u : ℝ)`. -/
theorem orthPrimitive_haarOrthonormal_eq_zero_of_ge {s m : ℕ} (hlo : 2 ^ s ≤ m)
    (hhi : m < 2 ^ (s + 1)) {u : unitInterval}
    (hu : ((m : ℝ) - (2 : ℝ) ^ s + 1) / (2 : ℝ) ^ s ≤ (u : ℝ)) :
    MeasureTheory.orthPrimitive haarOrthonormal m u = 0 := by
  have hm : 0 < m := (Nat.two_pow_pos s).trans_le hlo
  rw [MeasureTheory.orthPrimitive,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_,
    integral_haarOrthonormal_of_pos hm]
  refine haarOrthonormal_eq_zero_of_notMem_dyadicCell hm fun hym ↦ hy ?_
  change (y : ℝ) ≤ (u : ℝ)
  exact (mem_dyadicCell_bounds hlo hhi hym).2.trans hu

/-- For `m ≥ 1` (in particular for `2 ^ s ≤ m < 2 ^ (s + 1)`), `orthPrimitive haarOrthonormal m`
vanishes outside `closure (TauCeti.unitInterval.dyadicCell m)`. -/
theorem orthPrimitive_haarOrthonormal_eq_zero_of_notMem_dyadicCell_closure {m : ℕ} (hm : 0 < m)
    {u : unitInterval} (hu : u ∉ closure (TauCeti.unitInterval.dyadicCell m)) :
    MeasureTheory.orthPrimitive haarOrthonormal m u = 0 := by
  let s := Nat.log 2 m
  have hlo : 2 ^ s ≤ m := Nat.pow_log_le_self 2 hm.ne'
  have hhi : m < 2 ^ (s + 1) := Nat.lt_pow_succ_log_self one_lt_two m
  by_cases hleft : (u : ℝ) ≤ ((m : ℝ) - (2 : ℝ) ^ s) / (2 : ℝ) ^ s
  · exact orthPrimitive_haarOrthonormal_eq_zero_of_le hlo hhi hleft
  · by_cases hright : ((m : ℝ) - (2 : ℝ) ^ s + 1) / (2 : ℝ) ^ s ≤ (u : ℝ)
    · exact orthPrimitive_haarOrthonormal_eq_zero_of_ge hlo hhi hright
    · push Not at hleft hright
      exfalso
      refine hu (subset_closure ?_)
      rw [TauCeti.unitInterval.dyadicCell_eq_preimage_cellIdx hm, Set.mem_preimage,
        Set.mem_singleton_iff]
      change TauCeti.unitInterval.cellIdx (2 ^ s) u = m - 2 ^ s
      rcases lt_or_eq_of_le (show m - 2 ^ s + 1 ≤ 2 ^ s by rw [pow_succ] at hhi; omega) with
        hlt | heq
      · rw [TauCeti.unitInterval.cellIdx_eq_iff_of_succ_lt hlt]
        rw [Nat.cast_sub hlo, Nat.cast_pow, Nat.cast_ofNat]
        exact ⟨hleft.le, hright⟩
      · have hsub : m - 2 ^ s = 2 ^ s - 1 := by omega
        rw [hsub, TauCeti.unitInterval.cellIdx_eq_sub_one_iff (Nat.two_pow_pos s)]
        rw [← hsub, Nat.cast_sub hlo, Nat.cast_pow, Nat.cast_ofNat]
        exact hleft.le

/-- Pointwise bound on `orthPrimitive haarOrthonormal m` on the `s`-th dyadic block:
`|orthPrimitive haarOrthonormal m u| ≤ (1 / 2) * ((2 : ℝ) ^ s)⁻¹.sqrt`. -/
theorem abs_orthPrimitive_haarOrthonormal_le_sqrt_inv {s m : ℕ} (hlo : 2 ^ s ≤ m)
    (hhi : m < 2 ^ (s + 1)) (u : unitInterval) :
    |MeasureTheory.orthPrimitive haarOrthonormal m u| ≤ (1 / 2) * √(((2 : ℝ) ^ s)⁻¹) := by
  have hm : 0 < m := (Nat.two_pow_pos s).trans_le hlo
  have hlog : Nat.log 2 m = s := Nat.log_eq_of_pow_le_of_lt_pow hlo hhi
  have hint (k : ℕ) : IntegrableOn ((TauCeti.unitInterval.dyadicCell k).indicator
      (1 : unitInterval → ℝ)) (Set.Iic u) volume :=
    ((integrable_const (1 : ℝ)).indicator
      (TauCeti.unitInterval.measurableSet_dyadicCell k)).integrableOn
  have hhaar : (∫ y : unitInterval in Set.Iic u, TauCeti.unitInterval.haarFun m y) =
      volume.real (TauCeti.unitInterval.dyadicCell (2 * m) ∩ Set.Iic u) -
        volume.real (TauCeti.unitInterval.dyadicCell (2 * m + 1) ∩ Set.Iic u) := by
    rw [TauCeti.unitInterval.haarFun_of_ne_zero hm.ne', Pi.sub_def,
      integral_sub (hint (2 * m)) (hint (2 * m + 1))]
    congr 1 <;>
    · rw [← integral_indicator measurableSet_Iic, Set.indicator_indicator, Set.inter_comm,
        integral_indicator_one ((TauCeti.unitInterval.measurableSet_dyadicCell _).inter
          measurableSet_Iic)]
  have hvol_half (e : ℕ) (he : e < 2) :
      volume.real (TauCeti.unitInterval.dyadicCell (2 * m + e) ∩ Set.Iic u) ≤
        (1 / 2) * ((2 : ℝ) ^ s)⁻¹ := by
    calc
      volume.real (TauCeti.unitInterval.dyadicCell (2 * m + e) ∩ Set.Iic u)
        ≤ volume.real (TauCeti.unitInterval.dyadicCell (2 * m + e)) :=
          measureReal_mono Set.inter_subset_left (measure_ne_top _ _)
      _ = (1 / 2) * ((2 : ℝ) ^ s)⁻¹ := by
          rw [measureReal_def, TauCeti.unitInterval.volume_dyadicCell_two_mul_add hm he,
            TauCeti.unitInterval.volume_dyadicCell hm, hlog, ENNReal.toReal_div,
            ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_ofNat, Nat.cast_pow,
            Nat.cast_ofNat]
          ring
  have h0_le := hvol_half 0 two_pos
  rw [Nat.add_zero] at h0_le
  have h1_le := hvol_half 1 one_lt_two
  have h0_nonneg : 0 ≤ volume.real (TauCeti.unitInterval.dyadicCell (2 * m) ∩ Set.Iic u) :=
    measureReal_nonneg
  have h1_nonneg : 0 ≤ volume.real (TauCeti.unitInterval.dyadicCell (2 * m + 1) ∩ Set.Iic u) :=
    measureReal_nonneg
  have habs_haar : |∫ y : unitInterval in Set.Iic u, TauCeti.unitInterval.haarFun m y| ≤
      (1 / 2) * ((2 : ℝ) ^ s)⁻¹ := by
    rw [hhaar, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hprim : MeasureTheory.orthPrimitive haarOrthonormal m u =
      √((2 : ℝ) ^ s) * ∫ y : unitInterval in Set.Iic u, TauCeti.unitInterval.haarFun m y := by
    rw [MeasureTheory.orthPrimitive, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Iic fun y _ ↦ haarOrthonormal_of_two_pow_le hlo hhi y
  rw [hprim, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    √((2 : ℝ) ^ s) * |∫ y : unitInterval in Set.Iic u, TauCeti.unitInterval.haarFun m y|
      ≤ √((2 : ℝ) ^ s) * ((1 / 2) * ((2 : ℝ) ^ s)⁻¹) :=
        mul_le_mul_of_nonneg_left habs_haar (Real.sqrt_nonneg _)
    _ = (1 / 2) * √(((2 : ℝ) ^ s)⁻¹) := by
        have hpos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
        rw [Real.sqrt_inv]
        field_simp [hpos.ne', (Real.sqrt_pos.2 hpos).ne']
        rw [Real.sq_sqrt hpos.le]

/-- Pointwise bound on `orthPrimitive haarOrthonormal m` on the `s`-th dyadic block in `rpow` form:
`|orthPrimitive haarOrthonormal m u| ≤ (1 / 2) * (2 : ℝ) ^ (-(s : ℝ) / 2)`. -/
theorem abs_orthPrimitive_haarOrthonormal_le {s m : ℕ} (hlo : 2 ^ s ≤ m) (hhi : m < 2 ^ (s + 1))
    (u : unitInterval) :
    |MeasureTheory.orthPrimitive haarOrthonormal m u| ≤ (1 / 2) * (2 : ℝ) ^ (-(s : ℝ) / 2) := by
  refine (abs_orthPrimitive_haarOrthonormal_le_sqrt_inv hlo hhi u).trans_eq ?_
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) s, ← Real.rpow_neg zero_le_two,
    ← Real.rpow_mul zero_le_two]
  ring_nf

/-- Integrated primitive bound on the `s`-th dyadic block:
`|∫ u in Set.Iic t, orthPrimitive haarOrthonormal m u| ≤ (1 / 2) * √((2 ^ s)⁻¹) * (2 ^ s)⁻¹`. -/
theorem abs_integral_Iic_orthPrimitive_haarOrthonormal_le {s m : ℕ} (hlo : 2 ^ s ≤ m)
    (hhi : m < 2 ^ (s + 1)) (t : unitInterval) :
    |∫ u : unitInterval in Set.Iic t, MeasureTheory.orthPrimitive haarOrthonormal m u| ≤
      (1 / 2) * √(((2 : ℝ) ^ s)⁻¹) * ((2 : ℝ) ^ s)⁻¹ := by
  have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have hm_sub : m - 2 ^ s + 1 ≤ 2 ^ s := by rw [pow_succ] at hhi; omega
  let a : ℝ := ((m : ℝ) - (2 : ℝ) ^ s) / (2 : ℝ) ^ s
  let b : ℝ := ((m : ℝ) - (2 : ℝ) ^ s + 1) / (2 : ℝ) ^ s
  have ha_mem : a ∈ unitInterval := by
    have hsub_nonneg : (0 : ℝ) ≤ (m : ℝ) - (2 : ℝ) ^ s :=
      sub_nonneg.2 (by exact_mod_cast hlo)
    have hsub_le : (m : ℝ) - (2 : ℝ) ^ s ≤ (2 : ℝ) ^ s := by
      have : (m : ℝ) < (2 : ℝ) ^ (s + 1) := by exact_mod_cast hhi
      rw [pow_succ] at this
      linarith
    exact ⟨div_nonneg hsub_nonneg h2s_pos.le, (div_le_one h2s_pos).2 hsub_le⟩
  have hb_mem : b ∈ unitInterval := by
    have hsub1_nonneg : (0 : ℝ) ≤ (m : ℝ) - (2 : ℝ) ^ s + 1 := by
      have : (2 : ℝ) ^ s ≤ (m : ℝ) := by exact_mod_cast hlo
      linarith
    have hsub1_le : (m : ℝ) - (2 : ℝ) ^ s + 1 ≤ (2 : ℝ) ^ s := by
      have : ((m - 2 ^ s + 1 : ℕ) : ℝ) ≤ ((2 ^ s : ℕ) : ℝ) := by exact_mod_cast hm_sub
      rwa [Nat.cast_add, Nat.cast_sub hlo, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at this
    exact ⟨div_nonneg hsub1_nonneg h2s_pos.le, (div_le_one h2s_pos).2 hsub1_le⟩
  let aI : unitInterval := ⟨a, ha_mem⟩
  let bI : unitInterval := ⟨b, hb_mem⟩
  have hsupp : (∫ u : unitInterval in Set.Iic t,
      MeasureTheory.orthPrimitive haarOrthonormal m u) =
      ∫ u : unitInterval in Set.Iic t ∩ Set.Icc aI bI,
        MeasureTheory.orthPrimitive haarOrthonormal m u := by
    rw [← integral_indicator measurableSet_Iic,
      ← integral_indicator (measurableSet_Iic.inter measurableSet_Icc)]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    by_cases hut : u ∈ Set.Iic t
    · by_cases hub : u ∈ Set.Icc aI bI
      · simp [hut, hub]
      · have hzero : MeasureTheory.orthPrimitive haarOrthonormal m u = 0 := by
          rw [Set.mem_Icc, ← Subtype.coe_le_coe, ← Subtype.coe_le_coe, not_and_or] at hub
          rcases hub with hlt | hgt
          · exact orthPrimitive_haarOrthonormal_eq_zero_of_le hlo hhi (le_of_not_ge hlt)
          · exact orthPrimitive_haarOrthonormal_eq_zero_of_ge hlo hhi (le_of_not_ge hgt)
        simp [hut, hub, hzero]
    · simp [hut]
  rw [hsupp, ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const_ae (C := (1 / 2) * √(((2 : ℝ) ^ s)⁻¹))
    (measure_lt_top _ _) (Eventually.of_forall fun u ↦ ?_)).trans ?_
  · rw [Real.norm_eq_abs]
    exact abs_orthPrimitive_haarOrthonormal_le_sqrt_inv hlo hhi u
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      volume.real (Set.Iic t ∩ Set.Icc aI bI)
        ≤ volume.real (Set.Icc aI bI) :=
          measureReal_mono Set.inter_subset_right (measure_ne_top _ _)
      _ = ((2 : ℝ) ^ s)⁻¹ := by
          have hba : b - a = ((2 : ℝ) ^ s)⁻¹ := by
            simp only [a, b]
            field_simp [h2s_pos.ne']
            ring
          rw [measureReal_def, unitInterval.volume_Icc, Subtype.coe_mk, Subtype.coe_mk, hba,
            ENNReal.toReal_ofReal (by positivity)]

/-- **Dyadic block bound for integrated Haar primitives**: for any level `s : ℕ`, points
`t x : unitInterval`, and weights `w : ℕ → ℝ` satisfying `∀ m, |w m| ≤ 1`,
`|∑ m ∈ Finset.Ico (2 ^ s) (2 ^ (s + 1)),
    w m * (∫ u in Set.Iic t, orthPrimitive haarOrthonormal m u) * haarOrthonormal m x|
  ≤ 2 ^ (-s)`. -/
theorem abs_sum_Ico_haarOrthonormal_orthPrimitive_le (s : ℕ) (t x : unitInterval)
    {w : ℕ → ℝ} (hw : ∀ m, |w m| ≤ 1) :
    |∑ m ∈ Finset.Ico (2 ^ s) (2 ^ (s + 1)),
        w m * (∫ u : unitInterval in Set.Iic t,
          MeasureTheory.orthPrimitive haarOrthonormal m u) * haarOrthonormal m x| ≤
      (2 : ℝ) ^ (-(s : ℝ)) := by
  let m₀ : ℕ := TauCeti.unitInterval.dyadicNum s x
  have hm₀_lo : 2 ^ s ≤ m₀ := TauCeti.unitInterval.two_pow_le_dyadicNum s x
  have hm₀_hi : m₀ < 2 ^ (s + 1) := TauCeti.unitInterval.dyadicNum_lt_two_pow_succ s x
  have hm₀_mem : m₀ ∈ Finset.Ico (2 ^ s) (2 ^ (s + 1)) := Finset.mem_Ico.2 ⟨hm₀_lo, hm₀_hi⟩
  have hsum : (∑ m ∈ Finset.Ico (2 ^ s) (2 ^ (s + 1)),
      w m * (∫ u : unitInterval in Set.Iic t,
        MeasureTheory.orthPrimitive haarOrthonormal m u) * haarOrthonormal m x) =
      w m₀ * (∫ u : unitInterval in Set.Iic t,
        MeasureTheory.orthPrimitive haarOrthonormal m₀ u) * haarOrthonormal m₀ x := by
    refine Finset.sum_eq_single_of_mem m₀ hm₀_mem fun m hm hne ↦ ?_
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.1 hm
    have hm_pos : 0 < m := (Nat.two_pow_pos s).trans_le hlo
    have hnotMem : x ∉ TauCeti.unitInterval.dyadicCell m := by
      rw [TauCeti.unitInterval.mem_dyadicCell, Nat.log_eq_of_pow_le_of_lt_pow hlo hhi]
      exact fun heq ↦ hne heq.symm
    rw [haarOrthonormal_eq_zero_of_notMem_dyadicCell hm_pos hnotMem, mul_zero]
  rw [hsum, abs_mul, abs_mul]
  have hhaar_le : |haarOrthonormal m₀ x| ≤ √((2 : ℝ) ^ s) := by
    rw [haarOrthonormal_of_two_pow_le hm₀_lo hm₀_hi, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _), ← Real.norm_eq_abs]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _)
      (TauCeti.unitInterval.norm_haarFun_le m₀ x)
  have hint_le := abs_integral_Iic_orthPrimitive_haarOrthonormal_le hm₀_lo hm₀_hi t
  have hw_le : |w m₀| ≤ 1 := hw m₀
  have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  calc
    |w m₀| * |∫ u : unitInterval in Set.Iic t,
        MeasureTheory.orthPrimitive haarOrthonormal m₀ u| * |haarOrthonormal m₀ x|
      ≤ 1 * ((1 / 2) * √(((2 : ℝ) ^ s)⁻¹) * ((2 : ℝ) ^ s)⁻¹) * √((2 : ℝ) ^ s) := by
        refine mul_le_mul (mul_le_mul hw_le hint_le (abs_nonneg _) zero_le_one) hhaar_le
          (abs_nonneg _) (by positivity)
    _ = (1 / 2) * ((2 : ℝ) ^ s)⁻¹ := by
        rw [Real.sqrt_inv, one_mul]
        field_simp [h2s_pos.ne', (Real.sqrt_pos.2 h2s_pos).ne']
    _ ≤ ((2 : ℝ) ^ s)⁻¹ := by linarith [inv_nonneg.2 h2s_pos.le]
    _ = (2 : ℝ) ^ (-(s : ℝ)) := by
        rw [← Real.rpow_natCast (2 : ℝ) s, ← Real.rpow_neg zero_le_two]

end PaperLib.unitInterval
