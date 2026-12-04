module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import TauCeti.Algebra.Module.ZLattice.Dual
import TauCeti.Algebra.Module.ZLattice.Scaling
import TauCeti.Analysis.Distribution.SchwartzSpace.ZLattice
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.PoissonSummation

/-!
# Continuous Physical Fourier Transform, Lattice Sampling, and Schwartz Aliasing

This module defines the angular-frequency continuous physical Fourier transform
`MeasureTheory.continuousFourierPhys`, scaled orthonormal-basis lattices
`MeasureTheory.latticePoint`, and the semi-discrete lattice Fourier transform
`MeasureTheory.semiDiscreteFourier`, establishes their basic algebraic and decay properties
along with `EuclideanSpace ℝ (Fin d)` coordinate specializations, and proves the Schwartz aliasing
identity by applying `SchwartzMap.tsum_eq_tsum_dual_fourier` to the scaled lattice
`h • span ℤ (Set.range b)`.

## Main declarations

* `MeasureTheory.continuousFourierPhys`, `MeasureTheory.continuousFourierPhys_def`,
  `MeasureTheory.continuousFourierPhys_apply`, `MeasureTheory.continuousFourierPhys_eq_fourier`,
  `MeasureTheory.pow_mul_norm_continuousFourierPhys_le`: angular-frequency physical continuous
  Fourier transform, relation to Mathlib's `𝓕`, linearity, and `C^N` decay bounds.
* `MeasureTheory.latticePoint`, `MeasureTheory.semiDiscreteFourier`,
  `MeasureTheory.latticePoint_basisFun_apply`, `MeasureTheory.semiDiscreteFourier_basisFun_apply`:
  scaled orthonormal-basis lattice points, semi-discrete Fourier transform, and `EuclideanSpace`
  specializations.
* `MeasureTheory.summable_schwartz_latticePoint`,
  `MeasureTheory.summable_continuousFourierPhys_schwartz_latticePoint`,
  `MeasureTheory.schwartz_semiDiscreteFourier_eq_tsum_continuousFourierPhys`: absolute lattice and
  dual-lattice summability and the Schwartz aliasing identity.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Module Set
open scoped FourierTransform InnerProductSpace Pointwise SchwartzMap Topology

namespace MeasureTheory

section ContinuousFourierPhys

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The angular-frequency physical continuous Fourier transform on a finite-dimensional real inner
product space `E`: `continuousFourierPhys u ξ = ∫ x, exp (-i ⟪x, ξ⟫) * u x`. -/
@[expose] def continuousFourierPhys (u : E → ℂ) (ξ : E) : ℂ :=
  ∫ x : E, Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) * u x

/-- Definitional unfolding of `continuousFourierPhys`. -/
theorem continuousFourierPhys_def (u : E → ℂ) (ξ : E) :
    continuousFourierPhys u ξ =
      ∫ x : E, Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) * u x :=
  rfl

/-- Evaluation formula for `continuousFourierPhys`. -/
@[grind =]
theorem continuousFourierPhys_apply (u : E → ℂ) (ξ : E) :
    continuousFourierPhys u ξ =
      ∫ x : E, Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) * u x :=
  rfl

/-- Comparison between `continuousFourierPhys` and Mathlib's `𝓕` (`Real.fourierIntegral`):
`continuousFourierPhys u ξ = 𝓕 u ((2π)⁻¹ • ξ)`. -/
theorem continuousFourierPhys_eq_fourier (u : E → ℂ) (ξ : E) :
    continuousFourierPhys u ξ = 𝓕 u ((2 * Real.pi)⁻¹ • ξ) := by
  rw [continuousFourierPhys_def, ← TauCeti.integral_exp_smul_eq_fourier]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [smul_eq_mul]

/-- `continuousFourierPhys` sends the zero function to zero. -/
@[simp]
theorem continuousFourierPhys_zero (ξ : E) : continuousFourierPhys (0 : E → ℂ) ξ = 0 := by
  simp [continuousFourierPhys_def]

/-- `continuousFourierPhys` commutes with negation. -/
@[simp]
theorem continuousFourierPhys_neg (u : E → ℂ) (ξ : E) :
    continuousFourierPhys (-u) ξ = -continuousFourierPhys u ξ := by
  simp [continuousFourierPhys_def, integral_neg]

/-- `continuousFourierPhys` commutes with complex scalar multiplication. -/
@[simp]
theorem continuousFourierPhys_smul (c : ℂ) (u : E → ℂ) (ξ : E) :
    continuousFourierPhys (c • u) ξ = c * continuousFourierPhys u ξ := by
  simp only [continuousFourierPhys_def, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  ring

private lemma integrable_cexp_neg_inner_mul {u : E → ℂ} (hu : Integrable u) (ξ : E) :
    Integrable fun x : E ↦ Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) * u x := by
  simpa [smul_eq_mul] using TauCeti.integrable_exp_neg_inner_smul hu ξ

/-- `continuousFourierPhys` is additive on integrable functions. -/
theorem continuousFourierPhys_add {u v : E → ℂ} (hu : Integrable u) (hv : Integrable v) (ξ : E) :
    continuousFourierPhys (u + v) ξ =
      continuousFourierPhys u ξ + continuousFourierPhys v ξ := by
  simp only [continuousFourierPhys_def, Pi.add_apply, mul_add]
  exact integral_add (integrable_cexp_neg_inner_mul hu ξ) (integrable_cexp_neg_inner_mul hv ξ)

/-- `continuousFourierPhys` respects subtraction of integrable functions. -/
theorem continuousFourierPhys_sub {u v : E → ℂ} (hu : Integrable u) (hv : Integrable v) (ξ : E) :
    continuousFourierPhys (u - v) ξ =
      continuousFourierPhys u ξ - continuousFourierPhys v ξ := by
  rw [sub_eq_add_neg, continuousFourierPhys_add hu hv.neg, continuousFourierPhys_neg,
    ← sub_eq_add_neg]

/-- `L¹ → L^∞` bound: `‖continuousFourierPhys u ξ‖ ≤ ∫ x, ‖u x‖`. -/
theorem norm_continuousFourierPhys_le_integral_norm (u : E → ℂ) (ξ : E) :
    ‖continuousFourierPhys u ξ‖ ≤ ∫ x : E, ‖u x‖ := by
  rw [continuousFourierPhys_eq_fourier]
  exact Real.norm_fourier_le_integral_norm u ((2 * Real.pi)⁻¹ • ξ)

/-- The physical Fourier transform of an integrable function is continuous. -/
theorem continuous_continuousFourierPhys {u : E → ℂ} (hu : Integrable u) :
    Continuous (continuousFourierPhys u) := by
  have hc : Continuous (𝓕 u) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hu
  rw [funext (continuousFourierPhys_eq_fourier u)]
  exact hc.comp (continuous_const_smul (2 * Real.pi)⁻¹)

/-- Fourier decay bound for `C^N` functions with integrable derivatives up to order `N`:
`‖ξ‖ ^ N * ‖continuousFourierPhys u ξ‖ ≤ ∫ x, ‖iteratedFDeriv ℝ N u x‖`. -/
theorem pow_mul_norm_continuousFourierPhys_le {N : ℕ} {u : E → ℂ} (hu : ContDiff ℝ N u)
    (hu' : ∀ n ≤ N, Integrable (iteratedFDeriv ℝ n u)) (ξ : E) :
    ‖ξ‖ ^ N * ‖continuousFourierPhys u ξ‖ ≤ ∫ x : E, ‖iteratedFDeriv ℝ N u x‖ := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hdec := TauCeti.pow_mul_norm_fourier_le_integral_norm_iteratedFDeriv
    (fun n hn ↦ hu.differentiable_iteratedFDeriv (Nat.cast_lt.mpr hn)) hu'
    ((2 * Real.pi)⁻¹ • ξ)
  have hnorm : 2 * Real.pi * ‖(2 * Real.pi)⁻¹ • ξ‖ = ‖ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpi.le)]
    field_simp
  rwa [hnorm, ← continuousFourierPhys_eq_fourier] at hdec

end ContinuousFourierPhys

section LatticeAndSemiDiscrete

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The scaled integer lattice point associated to an orthonormal basis `b`, step size `h : ℝ`,
and multi-index `m : ι → ℤ`: `latticePoint b h m = h • b.repr.symm (WithLp.toLp 2 (m · : ℝ))`. -/
@[expose] def latticePoint (b : OrthonormalBasis ι ℝ E) (h : ℝ) (m : ι → ℤ) : E :=
  h • b.repr.symm (WithLp.toLp 2 fun i ↦ (m i : ℝ))

/-- Definitional unfolding of `latticePoint`. -/
theorem latticePoint_def (b : OrthonormalBasis ι ℝ E) (h : ℝ) (m : ι → ℤ) :
    latticePoint b h m = h • b.repr.symm (WithLp.toLp 2 fun i ↦ (m i : ℝ)) :=
  rfl

/-- Coordinate expansion of `latticePoint` in the orthonormal basis `b`. -/
@[simp, grind =]
theorem latticePoint_apply (b : OrthonormalBasis ι ℝ E) (h : ℝ) (m : ι → ℤ) (i : ι) :
    b.repr (latticePoint b h m) i = h * (m i : ℝ) := by
  simp [latticePoint_def, PiLp.smul_apply]

/-- Zero lattice point. -/
@[simp]
theorem latticePoint_zero (b : OrthonormalBasis ι ℝ E) (h : ℝ) :
    latticePoint b h 0 = 0 := by
  apply b.repr.injective
  ext i
  simp

/-- Additivity of `latticePoint` in the integer multi-index. -/
@[simp]
theorem latticePoint_add (b : OrthonormalBasis ι ℝ E) (h : ℝ) (m n : ι → ℤ) :
    latticePoint b h (m + n) = latticePoint b h m + latticePoint b h n := by
  apply b.repr.injective
  ext i
  simp [mul_add]

/-- Negation of `latticePoint` in the integer multi-index. -/
@[simp]
theorem latticePoint_neg (b : OrthonormalBasis ι ℝ E) (h : ℝ) (m : ι → ℤ) :
    latticePoint b h (-m) = -latticePoint b h m := by
  apply b.repr.injective
  ext i
  simp

/-- Subtraction of `latticePoint` in the integer multi-index. -/
@[simp]
theorem latticePoint_sub (b : OrthonormalBasis ι ℝ E) (h : ℝ) (m n : ι → ℤ) :
    latticePoint b h (m - n) = latticePoint b h m - latticePoint b h n := by
  rw [sub_eq_add_neg, latticePoint_add, latticePoint_neg, ← sub_eq_add_neg]

/-- Inner product with `latticePoint` in the orthonormal basis coordinates. -/
@[simp]
theorem inner_latticePoint_left (b : OrthonormalBasis ι ℝ E) (h : ℝ) (m : ι → ℤ) (ξ : E) :
    ⟪latticePoint b h m, ξ⟫_ℝ = ∑ i : ι, (h * (m i : ℝ)) * b.repr ξ i := by
  rw [← b.repr.inner_map_map, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [RCLike.inner_apply, mul_comm]

/-- Inner product with `latticePoint` on the right in the orthonormal basis coordinates. -/
@[simp]
theorem inner_latticePoint_right (b : OrthonormalBasis ι ℝ E) (h : ℝ) (ξ : E) (m : ι → ℤ) :
    ⟪ξ, latticePoint b h m⟫_ℝ = ∑ i : ι, b.repr ξ i * (h * (m i : ℝ)) := by
  rw [real_inner_comm, inner_latticePoint_left]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- `latticePoint b h` is injective for `h ≠ 0`. -/
theorem latticePoint_injective (b : OrthonormalBasis ι ℝ E) {h : ℝ} (hh : h ≠ 0) :
    Function.Injective (latticePoint b h) := fun m n hmn ↦ by
  ext i
  have hi := congrArg (fun x ↦ b.repr x i) hmn
  simp only [latticePoint_apply] at hi
  exact_mod_cast mul_left_cancel₀ hh hi

/-- `latticePoint` in terms of `span ℤ (Set.range b)` and scaling. -/
theorem latticePoint_eq_smul_sum (b : OrthonormalBasis ι ℝ E) (h : ℝ) (m : ι → ℤ) :
    latticePoint b h m = h • ∑ i : ι, (m i : ℝ) • b i := by
  rw [latticePoint_def]
  congr 1
  have hrepr := (b.sum_repr' (b.repr.symm (WithLp.toLp 2 fun i ↦ (m i : ℝ)))).symm
  simpa [← b.repr_apply_apply] using hrepr

/-- The semi-discrete Fourier transform of `u : E → ℂ` on the scaled lattice of `b` with step
`h : ℝ`: `semiDiscreteFourier b u h ξ = h ^ d * ∑' m, u (x_m) * exp (-i ⟪x_m, ξ⟫)`. -/
@[expose] def semiDiscreteFourier (b : OrthonormalBasis ι ℝ E) (u : E → ℂ) (h : ℝ) (ξ : E) : ℂ :=
  ((h ^ Fintype.card ι : ℝ) : ℂ) *
    ∑' m : ι → ℤ, u (latticePoint b h m) *
      Complex.exp (-((⟪latticePoint b h m, ξ⟫_ℝ : ℂ) * Complex.I))

/-- Definitional unfolding of `semiDiscreteFourier`. -/
theorem semiDiscreteFourier_def (b : OrthonormalBasis ι ℝ E) (u : E → ℂ) (h : ℝ) (ξ : E) :
    semiDiscreteFourier b u h ξ =
      ((h ^ Fintype.card ι : ℝ) : ℂ) *
        ∑' m : ι → ℤ, u (latticePoint b h m) *
          Complex.exp (-((⟪latticePoint b h m, ξ⟫_ℝ : ℂ) * Complex.I)) :=
  rfl

/-- Evaluation formula for `semiDiscreteFourier`. -/
@[grind =]
theorem semiDiscreteFourier_apply (b : OrthonormalBasis ι ℝ E) (u : E → ℂ) (h : ℝ) (ξ : E) :
    semiDiscreteFourier b u h ξ =
      ((h ^ Fintype.card ι : ℝ) : ℂ) *
        ∑' m : ι → ℤ, u (latticePoint b h m) *
          Complex.exp (-((⟪latticePoint b h m, ξ⟫_ℝ : ℂ) * Complex.I)) :=
  rfl

/-- `semiDiscreteFourier` sends the zero function to zero. -/
@[simp]
theorem semiDiscreteFourier_zero (b : OrthonormalBasis ι ℝ E) (h : ℝ) (ξ : E) :
    semiDiscreteFourier b (0 : E → ℂ) h ξ = 0 := by
  simp [semiDiscreteFourier_def]

/-- `semiDiscreteFourier` commutes with complex scalar multiplication. -/
@[simp]
theorem semiDiscreteFourier_smul (b : OrthonormalBasis ι ℝ E) (c : ℂ) (u : E → ℂ) (h : ℝ)
    (ξ : E) :
    semiDiscreteFourier b (c • u) h ξ = c * semiDiscreteFourier b u h ξ := by
  simp only [semiDiscreteFourier_def, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]
  ring

/-- `semiDiscreteFourier` is additive on functions that are summable on the lattice. -/
theorem semiDiscreteFourier_add (b : OrthonormalBasis ι ℝ E) {u v : E → ℂ} {h : ℝ}
    (hu : Summable fun m : ι → ℤ ↦ ‖u (latticePoint b h m)‖)
    (hv : Summable fun m : ι → ℤ ↦ ‖v (latticePoint b h m)‖) (ξ : E) :
    semiDiscreteFourier b (u + v) h ξ =
      semiDiscreteFourier b u h ξ + semiDiscreteFourier b v h ξ := by
  have hsum : ∀ {w : E → ℂ}, Summable (fun m : ι → ℤ ↦ ‖w (latticePoint b h m)‖) →
      Summable fun m : ι → ℤ ↦
        w (latticePoint b h m) * Complex.exp (-((⟪latticePoint b h m, ξ⟫_ℝ : ℂ) * Complex.I)) :=
    fun {w} hw ↦ Summable.of_norm (by simpa [norm_mul, Complex.norm_exp] using hw)
  simp only [semiDiscreteFourier_def, Pi.add_apply, add_mul, (hsum hu).tsum_add (hsum hv),
    mul_add]

/-- Specialization of `latticePoint` to `EuclideanSpace ℝ (Fin d)` and `EuclideanSpace.basisFun`. -/
@[simp]
theorem latticePoint_basisFun_apply (d : ℕ) (h : ℝ) (m : Fin d → ℤ) (i : Fin d) :
    latticePoint (EuclideanSpace.basisFun (Fin d) ℝ) h m i = h * (m i : ℝ) := by
  simpa [EuclideanSpace.basisFun_repr] using
    latticePoint_apply (EuclideanSpace.basisFun (Fin d) ℝ) h m i

/-- Explicit vector formula for `latticePoint` on `EuclideanSpace ℝ (Fin d)`. -/
theorem latticePoint_basisFun_eq (d : ℕ) (h : ℝ) (m : Fin d → ℤ) :
    latticePoint (EuclideanSpace.basisFun (Fin d) ℝ) h m =
      WithLp.toLp 2 (fun i ↦ h * (m i : ℝ)) := by
  ext i
  simp

/-- Specialization of `semiDiscreteFourier` to `EuclideanSpace ℝ (Fin d)` with the standard
orthonormal basis `EuclideanSpace.basisFun (Fin d) ℝ`. -/
theorem semiDiscreteFourier_basisFun_apply (d : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℂ) (h : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    semiDiscreteFourier (EuclideanSpace.basisFun (Fin d) ℝ) u h ξ =
      ((h ^ d : ℝ) : ℂ) *
        ∑' m : Fin d → ℤ, u (WithLp.toLp 2 (fun i ↦ h * (m i : ℝ))) *
          Complex.exp (-(((∑ i : Fin d, (h * (m i : ℝ)) * ξ i : ℝ) : ℂ) * Complex.I)) := by
  simp only [semiDiscreteFourier_def, Fintype.card_fin]
  refine congrArg _ (tsum_congr fun m ↦ ?_)
  have hinner : ⟪latticePoint (EuclideanSpace.basisFun (Fin d) ℝ) h m, ξ⟫_ℝ =
      ∑ i : Fin d, (h * (m i : ℝ)) * ξ i := by
    simp [inner_latticePoint_left, EuclideanSpace.basisFun_repr]
  rw [hinner, latticePoint_basisFun_eq]

end LatticeAndSemiDiscrete

section SchwartzAliasing

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def latticeEquivSpan (b : OrthonormalBasis ι ℝ E) (h : ℝ) (hh : h ≠ 0) :
    (ι → ℤ) ≃ (h • Submodule.span ℤ (Set.range b) : Submodule ℤ E) :=
  ((ZLattice.basisSmul (ZLattice.basisSpanOrthonormalBasis b) hh).equivFun.symm :
    (ι → ℤ) ≃ₗ[ℤ] (h • Submodule.span ℤ (Set.range b) : Submodule ℤ E)).toEquiv

private lemma coe_latticeEquivSpan (b : OrthonormalBasis ι ℝ E) {h : ℝ} (hh : h ≠ 0)
    (m : ι → ℤ) : ((latticeEquivSpan b h hh m :
      ↥(h • Submodule.span ℤ (Set.range b) : Submodule ℤ E)) : E) = latticePoint b h m := by
  rw [latticePoint_eq_smul_sum, latticeEquivSpan]
  simp only [LinearEquiv.coe_toEquiv, Basis.equivFun_symm_apply, Finset.smul_sum]
  rw [Submodule.coe_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Submodule.coe_smul_of_tower, ZLattice.coe_basisSmul_apply,
    ZLattice.coe_basisSpanOrthonormalBasis_apply, ← Int.cast_smul_eq_zsmul ℝ, smul_comm]

variable [FiniteDimensional ℝ E]

/-- A Schwartz function is absolutely summable over any scaled orthonormal-basis lattice. -/
theorem summable_schwartz_latticePoint (b : OrthonormalBasis ι ℝ E) (f : 𝓢(E, ℂ)) {h : ℝ}
    (hh : 0 < h) : Summable fun m : ι → ℤ ↦ ‖f (latticePoint b h m)‖ := by
  let : NeZero h := ⟨hh.ne'⟩
  have hs := ZLattice.summable_norm_poisson_left (h • Submodule.span ℤ (Set.range b)) f 0
  refine (hs.comp_injective (latticeEquivSpan b h hh.ne').injective).congr fun m ↦ ?_
  simp only [Function.comp_apply, coe_latticeEquivSpan b hh.ne' m, zero_add]

variable [MeasurableSpace E] [BorelSpace E]

/-- The physical continuous Fourier transform of a Schwartz function is absolutely summable over
the dual scaled lattice shifted by any `ξ : E`. -/
theorem summable_continuousFourierPhys_schwartz_latticePoint (b : OrthonormalBasis ι ℝ E)
    (f : 𝓢(E, ℂ)) {h : ℝ} (hh : 0 < h) (ξ : E) :
    Summable fun j : ι → ℤ ↦
      ‖continuousFourierPhys f (ξ + latticePoint b (2 * Real.pi / h) j)‖ := by
  have h2pi : 0 < 2 * Real.pi / h := by positivity
  let L : Submodule ℤ E := (2 * Real.pi / h) • Submodule.span ℤ (Set.range b)
  let : NeZero (2 * Real.pi / h) := ⟨h2pi.ne'⟩
  let A : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi)⁻¹ (by positivity))
  let g : 𝓢(E, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A (𝓕 f)
  have hs := ZLattice.summable_norm_poisson_left L g ξ
  refine (hs.comp_injective (latticeEquivSpan b (2 * Real.pi / h) h2pi.ne').injective).congr
    fun j ↦ ?_
  have hj : (latticeEquivSpan b (2 * Real.pi / h) h2pi.ne' j : E) =
      latticePoint b (2 * Real.pi / h) j := coe_latticeEquivSpan b h2pi.ne' j
  have hA (x : E) : A x = (2 * Real.pi)⁻¹ • x := by
    simp [A, ContinuousLinearEquiv.smulLeft, Units.smul_def]
  simp only [Function.comp_apply, g, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    SchwartzMap.fourier_coe, hA, hj, continuousFourierPhys_eq_fourier]

/-- **Schwartz aliasing formula**: for `f : 𝓢(E, ℂ)`, `0 < h`, and `ξ : E`,
`semiDiscreteFourier b f h ξ = ∑' j, continuousFourierPhys f (ξ + latticePoint b (2π / h) j)`. -/
theorem schwartz_semiDiscreteFourier_eq_tsum_continuousFourierPhys (b : OrthonormalBasis ι ℝ E)
    (f : 𝓢(E, ℂ)) {h : ℝ} (hh : 0 < h) (ξ : E) :
    semiDiscreteFourier b f h ξ =
      ∑' j : ι → ℤ, continuousFourierPhys f (ξ + latticePoint b (2 * Real.pi / h) j) := by
  have hxp : (fun x : E ↦ Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I))).HasTemperateGrowth := by
    have hinner : (fun x : E ↦ -⟪x, ξ⟫_ℝ).HasTemperateGrowth := by fun_prop
    simpa [Function.comp_def, Complex.ofReal_neg, neg_mul] using
      Complex.hasTemperateGrowth_exp_mul_I.comp hinner
  let g : 𝓢(E, ℂ) := SchwartzMap.smulLeftCLM ℂ
    (fun x : E ↦ Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I))) f
  have hg (x : E) : g x = Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) * f x := by
    simp [g, SchwartzMap.smulLeftCLM_apply_apply hxp]
  let : NeZero h := ⟨hh.ne'⟩
  let L₀ : Submodule ℤ E := Submodule.span ℤ (Set.range b)
  let L : Submodule ℤ E := h • L₀
  have hpoisson := SchwartzMap.tsum_eq_tsum_dual_fourier g L 0
  have hcov : ZLattice.covolume L volume = h ^ Fintype.card ι := by
    have hu := ZLattice.isUnimodular_span_orthonormalBasis b
    rw [← b.coe_toBasis] at hu
    have hcov0 : ZLattice.covolume L₀ volume = 1 := by
      simpa [L₀, b.coe_toBasis] using hu.covolume_eq_one
    rw [ZLattice.covolume_smul L₀ volume, hcov0, mul_one, abs_of_pos hh,
      Module.finrank_eq_card_basis b.toBasis]
  have hdual : ZLattice.dual L = h⁻¹ • L₀ := by
    rw [ZLattice.dual_smul L₀ hh.ne', ZLattice.dual_span_orthonormalBasis b]
  have hL_sum : (∑' ℓ : L, g (0 + ℓ)) =
      ∑' m : ι → ℤ, f (latticePoint b h m) *
        Complex.exp (-((⟪latticePoint b h m, ξ⟫_ℝ : ℂ) * Complex.I)) := by
    rw [← (latticeEquivSpan b h hh.ne').tsum_eq]
    refine tsum_congr fun m ↦ ?_
    have hm : ((latticeEquivSpan b h hh.ne' m :
        ↥(h • Submodule.span ℤ (Set.range b) : Submodule ℤ E)) : E) = latticePoint b h m :=
      coe_latticeEquivSpan b hh.ne' m
    rw [zero_add, hm, hg, mul_comm]
  have hR_sum : (∑' m : ZLattice.dual L, 𝓕 (g : E → ℂ) m *
        Complex.exp (2 * Real.pi * Complex.I * ⟪0, (m : E)⟫_ℝ)) =
      ∑' j : ι → ℤ, continuousFourierPhys f (ξ + latticePoint b (2 * Real.pi / h) j) := by
    let eD : (ι → ℤ) ≃ ZLattice.dual L :=
      (latticeEquivSpan b h⁻¹ (inv_ne_zero hh.ne')).trans
        (Equiv.subtypeEquivRight fun _ ↦ by rw [hdual])
    rw [← eD.tsum_eq]
    refine tsum_congr fun j ↦ ?_
    have hm : (eD j : E) = latticePoint b h⁻¹ j := coe_latticeEquivSpan b (inv_ne_zero hh.ne') j
    have h2pi_lat : (2 * Real.pi) • latticePoint b h⁻¹ j = latticePoint b (2 * Real.pi / h) j := by
      apply b.repr.injective
      ext i
      simp [PiLp.smul_apply, div_eq_mul_inv, mul_assoc]
    simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, hm]
    rw [Real.fourier_eq', continuousFourierPhys_def]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [hg x, smul_eq_mul, ← mul_assoc, ← Complex.exp_add,
      inner_add_right, ← h2pi_lat, real_inner_smul_right]
    congr 2
    push_cast
    ring
  rw [hL_sum, hR_sum, hcov] at hpoisson
  rw [semiDiscreteFourier_def, hpoisson, ← mul_assoc]
  have hfin' : ((h ^ Fintype.card ι : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hh _).ne'
  rw [mul_inv_cancel₀ hfin', one_mul]

end SchwartzAliasing

end MeasureTheory
