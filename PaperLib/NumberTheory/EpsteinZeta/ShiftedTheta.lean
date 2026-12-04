module

public import PaperLib.NumberTheory.EpsteinZeta.EpsteinZeta

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.Algebra.Module.ZLattice.Dual
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.PoissonSummation
import TauCeti.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Shifted and Modulated Lattice Theta Functions, Poisson Summation, and Torus Heat Kernels

This module develops shifted and modulated Gaussian lattice theta functions on Euclidean lattices
`L : Submodule ℤ E`, their Poisson summation duality, global extrema over the quotient torus, the
flat-torus heat kernel, and general shifted lattice potential sums:

1. **Shifted lattice theta function** (`ZLattice.shiftedLatticeTheta`): the translated Gaussian
   sum `θ_L(z; α) = ∑_{q ∈ L} exp (-π α ‖q + z‖²)`, with lattice periodicity
   (`shiftedLatticeTheta_add_mem`, `shiftedLatticeTheta_mem_add`), evenness
   (`shiftedLatticeTheta_neg`), summability (`summable_shiftedLatticeTheta`), strict positivity
   (`shiftedLatticeTheta_pos`), linear-isometry equivariance
   (`IsIsometric.shiftedLatticeTheta_eq`), and scaling (`shiftedLatticeTheta_smul`).
2. **Modulated lattice theta function** (`ZLattice.modulatedLatticeTheta`): the cosine-modulated
   Fourier dual sum `∑_{q ∈ L} exp (-π α ‖q‖²) cos (2 π ⟪q, z⟫)`, together with complex
   exponential identification (`ofReal_modulatedLatticeTheta`), domination by `latticeTheta`
   (`modulatedLatticeTheta_le_latticeTheta`), and continuity in `z`
   (`continuous_modulatedLatticeTheta`).
3. **Shifted Poisson summation** (`ZLattice.shiftedLatticeTheta_poisson`): for every full discrete
   lattice `L` in a `d`-dimensional real inner product space, `z : E`, and `α > 0`,
   `shiftedLatticeTheta L z α` equals
   `(covolume L)⁻¹ * α ^ (-d / 2) * modulatedLatticeTheta (dual L) z α⁻¹`.
   As immediate consequences, `z ↦ shiftedLatticeTheta L z α` is continuous and attains its global
   maximum at `0`.
4. **Global extremal values** (`ZLattice.shiftedLatticeThetaMin`,
   `ZLattice.shiftedLatticeThetaMax`): global infimum and supremum over `E`, showing that the
   maximum equals `latticeTheta L α`, the minimum is attained and strictly positive via compactness
   of a fundamental parallelepiped, and both extrema are invariant under `ZLattice.IsIsometric`
   and transform homogeneously under nonzero lattice scaling.
5. **Flat-torus heat kernel** (`ZLattice.flatTorusHeatKernel`): the spectral expansion
   `K_{E/L}(z, t) = modulatedLatticeTheta (dual L) z (4 π t)`, its Poisson summation equivalence
   with `shiftedLatticeTheta L z (1 / (4 π t))`, and strict positivity for `t > 0`.
6. **Shifted potential sums** (`ZLattice.shiftedPotentialSum`): general shifted lattice sums
   `∑_{q ∈ L} p (‖q + z‖²)` with periodicity, Gaussian specialization, and linear-isometry
   equivariance.

## Main declarations

* `ZLattice.shiftedLatticeTheta`: shifted Gaussian lattice theta function.
* `ZLattice.modulatedLatticeTheta`: cosine-modulated dual lattice theta function.
* `ZLattice.shiftedLatticeTheta_poisson`: shifted Poisson summation formula.
* `ZLattice.shiftedLatticeThetaMin`, `ZLattice.shiftedLatticeThetaMax`: global extrema over `E`,
  with attainment (`ZLattice.exists_isMinOn_shiftedLatticeTheta`) and isometric invariance.
* `ZLattice.flatTorusHeatKernel`: heat kernel on the flat torus `E / L`.
* `ZLattice.shiftedPotentialSum`: general shifted potential sum over a lattice.
-/

public section

open Filter MeasureTheory Module Submodule Topology
open scoped FourierTransform Pointwise Real RealInnerProductSpace SchwartzMap

namespace ZLattice

open PaperLib.ZLattice

/-! ### Shifted lattice theta function -/

section ShiftedTheta

/-- The shifted lattice theta function
`θ_L(z; α) = ∑_{q ∈ L} exp (-π α ‖q + z‖²)`. -/
noncomputable def shiftedLatticeTheta {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E)
    (z : E) (α : ℝ) : ℝ :=
  ∑' q : L, Real.exp (-Real.pi * α * ‖(q : E) + z‖ ^ 2)

/-- Definitional expansion of `ZLattice.shiftedLatticeTheta`. -/
theorem shiftedLatticeTheta_def {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E)
    (z : E) (α : ℝ) :
    shiftedLatticeTheta L z α = ∑' q : L, Real.exp (-Real.pi * α * ‖(q : E) + z‖ ^ 2) := by
  rfl

/-- `ZLattice.shiftedLatticeTheta` is always nonnegative. -/
theorem shiftedLatticeTheta_nonneg {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E)
    (z : E) (α : ℝ) : 0 ≤ shiftedLatticeTheta L z α :=
  tsum_nonneg fun _ ↦ (Real.exp_pos _).le

/-- At `z = 0`, `ZLattice.shiftedLatticeTheta` reduces to `ZLattice.latticeTheta`. -/
@[simp]
theorem shiftedLatticeTheta_zero {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E)
    (α : ℝ) : shiftedLatticeTheta L 0 α = latticeTheta L α := by
  rw [shiftedLatticeTheta_def, latticeTheta_def]
  refine tsum_congr fun q ↦ ?_
  rw [add_zero]; congr 1; ring

/-- Shifting the argument by an element of `L` leaves `ZLattice.shiftedLatticeTheta` unchanged. -/
theorem shiftedLatticeTheta_add_mem {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E)
    (z : E) {q : E} (hq : q ∈ L) (α : ℝ) :
    shiftedLatticeTheta L (z + q) α = shiftedLatticeTheta L z α := by
  let σ : L ≃ L := Equiv.addRight ⟨q, hq⟩
  rw [shiftedLatticeTheta_def, shiftedLatticeTheta_def]
  conv_rhs => rw [← σ.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  have hval : (p : E) + (z + q) = ((σ p : L) : E) + z := by
    change (p : E) + (z + q) = (p : E) + q + z
    abel
  rw [hval]

/-- Shifting the argument on the left by an element of `L` leaves `ZLattice.shiftedLatticeTheta`
unchanged. -/
theorem shiftedLatticeTheta_mem_add {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E)
    {q : E} (hq : q ∈ L) (z : E) (α : ℝ) :
    shiftedLatticeTheta L (q + z) α = shiftedLatticeTheta L z α := by
  rw [add_comm, shiftedLatticeTheta_add_mem L z hq α]

/-- `ZLattice.shiftedLatticeTheta` is even in the shift vector `z`. -/
@[simp]
theorem shiftedLatticeTheta_neg {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E)
    (z : E) (α : ℝ) : shiftedLatticeTheta L (-z) α = shiftedLatticeTheta L z α := by
  let σ : L ≃ L := Equiv.neg L
  rw [shiftedLatticeTheta_def, shiftedLatticeTheta_def]
  conv_rhs => rw [← σ.tsum_eq]
  refine tsum_congr fun q ↦ ?_
  have hnorm : ‖(q : E) + -z‖ = ‖((σ q : L) : E) + z‖ := by
    change ‖(q : E) + -z‖ = ‖-(q : E) + z‖
    rw [← norm_neg (-(q : E) + z), neg_add, neg_neg]
  rw [hnorm]

/-- For `α > 0` and a discrete `ℤ`-submodule `L` of a finite-dimensional real normed space, the
shifted Gaussian theta series is summable for every shift `z : E`. -/
theorem summable_shiftedLatticeTheta {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] (z : E) {α : ℝ}
    (hα : 0 < α) :
    Summable fun q : L ↦ Real.exp (-Real.pi * α * ‖(q : E) + z‖ ^ 2) := by
  refine (summable_exp_neg_mul_norm_add_sq L (c := Real.pi * α)
    (mul_pos Real.pi_pos hα) z).congr fun q ↦ ?_
  rw [add_comm z (q : E)]; congr 1; ring

/-- For `α > 0` and a discrete `ℤ`-submodule `L` of a finite-dimensional real normed space,
`ZLattice.shiftedLatticeTheta L z α` is strictly positive for every `z : E`. -/
theorem shiftedLatticeTheta_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] (z : E) {α : ℝ}
    (hα : 0 < α) : 0 < shiftedLatticeTheta L z α := by
  rw [shiftedLatticeTheta_def]
  have hle : Real.exp (-Real.pi * α * ‖((0 : L) : E) + z‖ ^ 2) ≤
      ∑' q : L, Real.exp (-Real.pi * α * ‖(q : E) + z‖ ^ 2) :=
    (summable_shiftedLatticeTheta L z hα).le_tsum (0 : L) fun _ _ ↦ (Real.exp_pos _).le
  exact lt_of_lt_of_le (Real.exp_pos _) hle

/-- A linear isometry `e : E ≃ₗᵢ[ℝ] F` mapping `L` onto `M` equates `shiftedLatticeTheta L z α`
with `shiftedLatticeTheta M (e z) α`. -/
theorem IsIsometric.shiftedLatticeTheta_eq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {L : Submodule ℤ E} {M : Submodule ℤ F}
    (e : E ≃ₗᵢ[ℝ] F) (he : L.map (e.toLinearEquiv.toLinearMap.restrictScalars ℤ) = M)
    (z : E) (α : ℝ) :
    shiftedLatticeTheta L z α = shiftedLatticeTheta M (e z) α := by
  have hmem : ∀ x : E, e x ∈ M ↔ x ∈ L := by
    intro x
    rw [← he, Submodule.mem_map]
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact (e.injective hyx) ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  let σ : L ≃ M :=
    { toFun := fun q ↦ ⟨e q.1, (hmem q.1).mpr q.2⟩
      invFun := fun p ↦ ⟨e.symm p.1, (hmem (e.symm p.1)).mp (by simp)⟩
      left_inv := fun q ↦ by ext; simp
      right_inv := fun p ↦ by ext; simp }
  rw [shiftedLatticeTheta_def, shiftedLatticeTheta_def]
  conv_rhs => rw [← σ.tsum_eq]
  refine tsum_congr fun q ↦ ?_
  have hnorm : ‖((σ q : M) : F) + e z‖ = ‖(q : E) + z‖ := by
    change ‖e (q : E) + e z‖ = ‖(q : E) + z‖
    rw [← map_add, e.norm_map]
  rw [hnorm]

/-- Scaling both the lattice `L` and the shift vector `z` by a nonzero scalar `c : ℝ` multiplies
the parameter `α` by `c ^ 2`. -/
theorem shiftedLatticeTheta_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) (z : E) {c : ℝ} (hc : c ≠ 0) (α : ℝ) :
    shiftedLatticeTheta (c • L) (c • z) α = shiftedLatticeTheta L z (c ^ 2 * α) := by
  let σ : L ≃ (c • L : Submodule ℤ E) :=
    { toFun := fun q ↦ ⟨c • (q : E), Submodule.smul_mem_pointwise_smul _ _ _ q.2⟩
      invFun := fun p ↦ ⟨c⁻¹ • (p : E), by
        obtain ⟨y, hy, hyx⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp p.2
        simpa [← hyx, inv_smul_smul₀ hc] using hy⟩
      left_inv := fun q ↦ by ext; simp [inv_smul_smul₀ hc]
      right_inv := fun p ↦ by ext; simp [smul_inv_smul₀ hc] }
  rw [shiftedLatticeTheta_def, shiftedLatticeTheta_def, ← σ.tsum_eq]
  refine tsum_congr fun q ↦ ?_
  congr 1
  change -Real.pi * α * ‖c • (q : E) + c • z‖ ^ 2 = -Real.pi * (c ^ 2 * α) * ‖(q : E) + z‖ ^ 2
  rw [← smul_add, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

end ShiftedTheta

/-! ### Modulated lattice theta function -/

section ModulatedTheta

/-- The cosine-modulated lattice theta function
`∑_{q ∈ L} exp (-π α ‖q‖²) cos (2 π ⟪q, z⟫)`. -/
noncomputable def modulatedLatticeTheta {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (L : Submodule ℤ E) (z : E) (α : ℝ) : ℝ :=
  ∑' q : L, Real.exp (-Real.pi * α * ‖(q : E)‖ ^ 2) * Real.cos (2 * Real.pi * ⟪(q : E), z⟫)

/-- Definitional expansion of `ZLattice.modulatedLatticeTheta`. -/
theorem modulatedLatticeTheta_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) (z : E) (α : ℝ) :
    modulatedLatticeTheta L z α =
      ∑' q : L,
        Real.exp (-Real.pi * α * ‖(q : E)‖ ^ 2) * Real.cos (2 * Real.pi * ⟪(q : E), z⟫) := by
  rfl

/-- At `z = 0`, `ZLattice.modulatedLatticeTheta` reduces to `ZLattice.latticeTheta`. -/
@[simp]
theorem modulatedLatticeTheta_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) (α : ℝ) : modulatedLatticeTheta L 0 α = latticeTheta L α := by
  rw [modulatedLatticeTheta_def, latticeTheta_def]
  refine tsum_congr fun q ↦ ?_
  simp only [inner_zero_right, mul_zero, Real.cos_zero, mul_one]
  congr 1; ring

/-- `ZLattice.modulatedLatticeTheta` is even in the modulation vector `z`. -/
@[simp]
theorem modulatedLatticeTheta_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) (z : E) (α : ℝ) :
    modulatedLatticeTheta L (-z) α = modulatedLatticeTheta L z α := by
  rw [modulatedLatticeTheta_def, modulatedLatticeTheta_def]
  refine tsum_congr fun q ↦ ?_
  rw [inner_neg_right, mul_neg, Real.cos_neg]

section ModulatedFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- For `α > 0` and a discrete `ℤ`-submodule `L`, the modulated theta series is summable. -/
theorem summable_modulatedLatticeTheta (L : Submodule ℤ E) [DiscreteTopology L] (z : E)
    {α : ℝ} (hα : 0 < α) :
    Summable fun q : L ↦
      Real.exp (-Real.pi * α * ‖(q : E)‖ ^ 2) * Real.cos (2 * Real.pi * ⟪(q : E), z⟫) := by
  have hdom : Summable fun q : L ↦ Real.exp (-Real.pi * α * ‖(q : E)‖ ^ 2) := by
    refine (summable_latticeTheta L hα).congr fun q ↦ ?_
    congr 1; ring
  refine Summable.of_norm_bounded hdom fun q ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (-Real.pi * α * ‖(q : E)‖ ^ 2) * |Real.cos (2 * Real.pi * ⟪(q : E), z⟫)|
        ≤ Real.exp (-Real.pi * α * ‖(q : E)‖ ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
    _ = Real.exp (-Real.pi * α * ‖(q : E)‖ ^ 2) := mul_one _

/-- Complex exponential representation of `ZLattice.modulatedLatticeTheta`: the sine terms cancel
by `q ↦ -q` symmetry of `L`. -/
theorem ofReal_modulatedLatticeTheta (L : Submodule ℤ E) [DiscreteTopology L] (z : E)
    {α : ℝ} (hα : 0 < α) :
    ((modulatedLatticeTheta L z α : ℝ) : ℂ) =
      ∑' q : L,
        Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * ((‖(q : E)‖ ^ 2 : ℝ) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (⟪(q : E), z⟫ : ℂ)) := by
  have hdom : Summable fun q : L ↦ Real.exp (-Real.pi * α * ‖(q : E)‖ ^ 2) := by
    refine (summable_latticeTheta L hα).congr fun q ↦ ?_
    congr 1; ring
  have hsin_sum : Summable fun q : L ↦
      Real.exp (-Real.pi * α * ‖(q : E)‖ ^ 2) * Real.sin (2 * Real.pi * ⟪(q : E), z⟫) := by
    refine Summable.of_norm_bounded hdom fun q ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (-Real.pi * α * ‖(q : E)‖ ^ 2) * |Real.sin (2 * Real.pi * ⟪(q : E), z⟫)|
          ≤ Real.exp (-Real.pi * α * ‖(q : E)‖ ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.exp_pos _).le
      _ = Real.exp (-Real.pi * α * ‖(q : E)‖ ^ 2) := mul_one _
  have hsin_zero :
      (∑' q : L,
        Real.exp (-Real.pi * α * ‖(q : E)‖ ^ 2) * Real.sin (2 * Real.pi * ⟪(q : E), z⟫)) = 0 := by
    let σ : L ≃ L := Equiv.neg L
    have hneg :
        (∑' q : L,
          Real.exp (-Real.pi * α * ‖(q : E)‖ ^ 2) * Real.sin (2 * Real.pi * ⟪(q : E), z⟫)) =
        -(∑' q : L,
          Real.exp (-Real.pi * α * ‖(q : E)‖ ^ 2) * Real.sin (2 * Real.pi * ⟪(q : E), z⟫)) := by
      conv_lhs => rw [← σ.tsum_eq]
      rw [← tsum_neg]
      refine tsum_congr fun q ↦ ?_
      simp only [σ, Equiv.neg_apply, Submodule.coe_neg, norm_neg, inner_neg_left, mul_neg,
        Real.sin_neg]
    linarith
  have hcos_c : Summable fun q : L ↦
      ((Real.exp (-Real.pi * α * ‖(q : E)‖ ^ 2) *
        Real.cos (2 * Real.pi * ⟪(q : E), z⟫) : ℝ) : ℂ) :=
    Complex.ofRealCLM.summable (summable_modulatedLatticeTheta L z hα)
  have hsin_c : Summable fun q : L ↦
      ((Real.exp (-Real.pi * α * ‖(q : E)‖ ^ 2) *
        Real.sin (2 * Real.pi * ⟪(q : E), z⟫) : ℝ) : ℂ) * Complex.I :=
    (Complex.ofRealCLM.summable hsin_sum).mul_right Complex.I
  have hsplit :
      (∑' q : L,
        Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * ((‖(q : E)‖ ^ 2 : ℝ) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (⟪(q : E), z⟫ : ℂ))) =
      (∑' q : L,
        ((Real.exp (-Real.pi * α * ‖(q : E)‖ ^ 2) *
          Real.cos (2 * Real.pi * ⟪(q : E), z⟫) : ℝ) : ℂ)) +
      (∑' q : L,
        ((Real.exp (-Real.pi * α * ‖(q : E)‖ ^ 2) *
          Real.sin (2 * Real.pi * ⟪(q : E), z⟫) : ℝ) : ℂ) * Complex.I) := by
    rw [← hcos_c.tsum_add hsin_c]
    refine tsum_congr fun q ↦ ?_
    have hexp_r :
        Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * ((‖(q : E)‖ ^ 2 : ℝ) : ℂ)) =
          ((Real.exp (-Real.pi * α * ‖(q : E)‖ ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    have hexp_i :
        Complex.exp (2 * Real.pi * Complex.I * (⟪(q : E), z⟫ : ℂ)) =
          (Real.cos (2 * Real.pi * ⟪(q : E), z⟫) : ℂ) +
            (Real.sin (2 * Real.pi * ⟪(q : E), z⟫) : ℂ) * Complex.I := by
      rw [show (2 : ℂ) * Real.pi * Complex.I * (⟪(q : E), z⟫ : ℂ) =
        ((2 * Real.pi * ⟪(q : E), z⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    rw [hexp_r, hexp_i]
    push_cast; ring
  rw [hsplit, tsum_mul_right, ← Complex.ofReal_tsum, ← Complex.ofReal_tsum, hsin_zero,
    Complex.ofReal_zero, zero_mul, add_zero, modulatedLatticeTheta_def]

/-- For `α > 0`, `modulatedLatticeTheta L z α ≤ latticeTheta L α`. -/
theorem modulatedLatticeTheta_le_latticeTheta (L : Submodule ℤ E) [DiscreteTopology L] (z : E)
    {α : ℝ} (hα : 0 < α) : modulatedLatticeTheta L z α ≤ latticeTheta L α := by
  rw [modulatedLatticeTheta_def, latticeTheta_def]
  refine (summable_modulatedLatticeTheta L z hα).tsum_le_tsum (fun q ↦ ?_)
    (summable_latticeTheta L hα)
  have hEq : Real.exp (-Real.pi * ‖(q : E)‖ ^ 2 * α) = Real.exp (-Real.pi * α * ‖(q : E)‖ ^ 2) := by
    congr 1; ring
  rw [hEq]
  calc
    Real.exp (-Real.pi * α * ‖(q : E)‖ ^ 2) * Real.cos (2 * Real.pi * ⟪(q : E), z⟫)
        ≤ Real.exp (-Real.pi * α * ‖(q : E)‖ ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left (Real.cos_le_one _) (Real.exp_pos _).le
    _ = Real.exp (-Real.pi * α * ‖(q : E)‖ ^ 2) := mul_one _

/-- For `α > 0` and a discrete `ℤ`-submodule `L`, `z ↦ modulatedLatticeTheta L z α` is continuous
on `E`. -/
theorem continuous_modulatedLatticeTheta (L : Submodule ℤ E) [DiscreteTopology L]
    {α : ℝ} (hα : 0 < α) : Continuous fun z : E ↦ modulatedLatticeTheta L z α := by
  have hdom : Summable fun q : L ↦ Real.exp (-Real.pi * α * ‖(q : E)‖ ^ 2) := by
    refine (summable_latticeTheta L hα).congr fun q ↦ ?_
    congr 1; ring
  have hcont : ∀ q : L, Continuous fun z : E ↦
      Real.exp (-Real.pi * α * ‖(q : E)‖ ^ 2) * Real.cos (2 * Real.pi * ⟪(q : E), z⟫) := by
    intro q
    exact continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul (continuous_const.inner continuous_id)))
  refine continuous_tsum hcont hdom fun q z ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (-Real.pi * α * ‖(q : E)‖ ^ 2) * |Real.cos (2 * Real.pi * ⟪(q : E), z⟫)|
        ≤ Real.exp (-Real.pi * α * ‖(q : E)‖ ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
    _ = Real.exp (-Real.pi * α * ‖(q : E)‖ ^ 2) := mul_one _

end ModulatedFiniteDim

end ModulatedTheta

/-! ### Shifted Poisson summation -/

section ShiftedPoisson

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Shifted Lattice Theta Poisson Summation**: for every full discrete lattice `L` in a
`d`-dimensional real inner product space, every shift `z : E`, and every `α > 0`,
`θ_L(z; α) = (covolume L)⁻¹ * α^(-d/2) * ∑_{m ∈ L^∨} exp (-π α⁻¹ ‖m‖²) cos (2 π ⟪m, z⟫)`. -/
theorem shiftedLatticeTheta_poisson (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (z : E) {α : ℝ} (hα : 0 < α) :
    shiftedLatticeTheta L z α =
      (covolume L)⁻¹ * α ^ (-(finrank ℝ E : ℝ) / 2) *
        modulatedLatticeTheta (dual L) z α⁻¹ := by
  have hb : (0 : ℝ) < ((Real.pi * α : ℝ) : ℂ).re := by
    simpa using mul_pos Real.pi_pos hα
  let g : 𝓢(E, ℂ) := SchwartzMap.gaussian hb
  let τ : ℂ := Complex.I * (α : ℂ)
  have hτ : 0 < τ.im := by simpa [τ] using hα
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hg_eq : (g : E → ℂ) = fun x : E ↦
      Complex.exp ((Real.pi : ℂ) * Complex.I * (‖x‖ ^ 2 : ℝ) * τ) := by
    ext x
    rw [SchwartzMap.gaussian_apply]
    congr 1
    simp only [τ]; push_cast
    rw [show (Real.pi : ℂ) * Complex.I * (‖x‖ : ℂ) ^ 2 * (Complex.I * (α : ℂ)) =
        (Real.pi : ℂ) * (α : ℂ) * (‖x‖ : ℂ) ^ 2 * Complex.I ^ 2 by ring, Complex.I_sq]
    ring
  have hneg_inv_τ : (-1 / τ) = Complex.I * ((α⁻¹ : ℝ) : ℂ) := by
    simp only [τ]; push_cast
    field_simp [Complex.I_ne_zero, hαc]
    rw [Complex.I_sq]
  have hpow_eq : (τ / Complex.I) ^ (-(finrank ℝ E : ℂ) / 2) =
      ((α ^ (-(finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) := by
    rw [show τ / Complex.I = (α : ℂ) by simp [τ, Complex.I_ne_zero],
      show -(finrank ℝ E : ℂ) / 2 = ((-(finrank ℝ E : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hα.le]
  have hF (m : E) :
      𝓕 (g : E → ℂ) m = ((α ^ (-(finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-(Real.pi : ℂ) * ((α⁻¹ : ℝ) : ℂ) * ((‖m‖ ^ 2 : ℝ) : ℂ)) := by
    rw [hg_eq, TauCeti.fourier_cexp_pi_mul_I_mul_norm_sq_mul hτ m, hpow_eq, hneg_inv_τ]
    congr 2; push_cast
    rw [show (Real.pi : ℂ) * Complex.I * (‖m‖ : ℂ) ^ 2 * (Complex.I * (α : ℂ)⁻¹) =
        (Real.pi : ℂ) * (α : ℂ)⁻¹ * (‖m‖ : ℂ) ^ 2 * Complex.I ^ 2 by ring, Complex.I_sq]
    ring
  have hpoisson := SchwartzMap.tsum_eq_tsum_dual_fourier g L z
  have hlhs : ∑' q : L, (g : E → ℂ) (z + q) = (shiftedLatticeTheta L z α : ℂ) := by
    rw [shiftedLatticeTheta_def, Complex.ofReal_tsum]
    refine tsum_congr fun q ↦ ?_
    rw [SchwartzMap.gaussian_apply, Complex.ofReal_exp, add_comm z (q : E)]
    congr 1; push_cast; ring
  have hrhs :
      (covolume L : ℂ)⁻¹ * ∑' m : dual L, 𝓕 (g : E → ℂ) m *
          Complex.exp (2 * Real.pi * Complex.I * ⟪z, (m : E)⟫) =
        (((covolume L)⁻¹ * α ^ (-(finrank ℝ E : ℝ) / 2) *
            modulatedLatticeTheta (dual L) z α⁻¹ : ℝ) : ℂ) := by
    have hinner :
        (∑' m : dual L, 𝓕 (g : E → ℂ) m *
            Complex.exp (2 * Real.pi * Complex.I * ⟪z, (m : E)⟫)) =
          ((α ^ (-(finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
            ((modulatedLatticeTheta (dual L) z α⁻¹ : ℝ) : ℂ) := by
      rw [ofReal_modulatedLatticeTheta (dual L) z (inv_pos.mpr hα), ← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      rw [hF (m : E), real_inner_comm z (m : E), mul_assoc]
    rw [hinner]
    push_cast; ring
  rw [hlhs, hrhs] at hpoisson
  exact Complex.ofReal_injective hpoisson

/-- For every full discrete lattice `L` and `α > 0`, `z ↦ shiftedLatticeTheta L z α` is
continuous on `E`. -/
theorem continuous_shiftedLatticeTheta (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {α : ℝ} (hα : 0 < α) : Continuous fun z : E ↦ shiftedLatticeTheta L z α := by
  have heq : (fun z : E ↦ shiftedLatticeTheta L z α) =
      fun z : E ↦ (covolume L)⁻¹ * α ^ (-(finrank ℝ E : ℝ) / 2) *
        modulatedLatticeTheta (dual L) z α⁻¹ := by
    ext z; exact shiftedLatticeTheta_poisson L z hα
  rw [heq]
  exact continuous_const.mul (continuous_modulatedLatticeTheta (dual L) (inv_pos.mpr hα))

/-- For every full discrete lattice `L`, shift `z : E`, and `α > 0`,
`shiftedLatticeTheta L z α ≤ latticeTheta L α`. -/
theorem shiftedLatticeTheta_le_latticeTheta (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (z : E) {α : ℝ} (hα : 0 < α) :
    shiftedLatticeTheta L z α ≤ latticeTheta L α := by
  have hzero : latticeTheta L α =
      (covolume L)⁻¹ * α ^ (-(finrank ℝ E : ℝ) / 2) * latticeTheta (dual L) α⁻¹ := by
    have h0 := shiftedLatticeTheta_poisson L 0 hα
    simpa only [shiftedLatticeTheta_zero, modulatedLatticeTheta_zero] using h0
  rw [shiftedLatticeTheta_poisson L z hα, hzero]
  have hfac : 0 ≤ (covolume L)⁻¹ * α ^ (-(finrank ℝ E : ℝ) / 2) :=
    mul_nonneg (inv_nonneg.mpr (ZLattice.covolume_pos L volume).le)
      (Real.rpow_nonneg hα.le _)
  exact mul_le_mul_of_nonneg_left
    (modulatedLatticeTheta_le_latticeTheta (dual L) z (inv_pos.mpr hα)) hfac

/-- For every full discrete lattice `L`, shift `z : E`, and `α > 0`,
`shiftedLatticeTheta L z α ≤ shiftedLatticeTheta L 0 α`. -/
theorem shiftedLatticeTheta_le_zero (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (z : E) {α : ℝ} (hα : 0 < α) :
    shiftedLatticeTheta L z α ≤ shiftedLatticeTheta L 0 α := by
  rw [shiftedLatticeTheta_zero]
  exact shiftedLatticeTheta_le_latticeTheta L z hα

/-- For every full discrete lattice `L` and `α > 0`, the origin `0` is a global maximizer of
`z ↦ shiftedLatticeTheta L z α`. -/
theorem isMaxOn_shiftedLatticeTheta_zero (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {α : ℝ} (hα : 0 < α) :
    IsMaxOn (fun z : E ↦ shiftedLatticeTheta L z α) Set.univ 0 :=
  fun z _ ↦ shiftedLatticeTheta_le_zero L z hα

end ShiftedPoisson

/-! ### Global extremal values over `E` -/

section Extrema

/-- The global minimum value `inf_{z ∈ E} θ_L(z; α)` of the shifted lattice theta function. -/
noncomputable def shiftedLatticeThetaMin {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E)
    (α : ℝ) : ℝ :=
  sInf (Set.range fun z : E ↦ shiftedLatticeTheta L z α)

/-- The global maximum value `sup_{z ∈ E} θ_L(z; α)` of the shifted lattice theta function. -/
noncomputable def shiftedLatticeThetaMax {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E)
    (α : ℝ) : ℝ :=
  sSup (Set.range fun z : E ↦ shiftedLatticeTheta L z α)

/-- Definitional expansion of `ZLattice.shiftedLatticeThetaMin`. -/
theorem shiftedLatticeThetaMin_def {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E)
    (α : ℝ) :
    shiftedLatticeThetaMin L α = sInf (Set.range fun z : E ↦ shiftedLatticeTheta L z α) := by
  rfl

/-- Definitional expansion of `ZLattice.shiftedLatticeThetaMax`. -/
theorem shiftedLatticeThetaMax_def {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E)
    (α : ℝ) :
    shiftedLatticeThetaMax L α = sSup (Set.range fun z : E ↦ shiftedLatticeTheta L z α) := by
  rfl

/-- The range of `z ↦ shiftedLatticeTheta L z α` is bounded below by `0`. -/
theorem bddBelow_range_shiftedLatticeTheta {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E)
    (α : ℝ) : BddBelow (Set.range fun z : E ↦ shiftedLatticeTheta L z α) :=
  ⟨0, by rintro _ ⟨z, rfl⟩; exact shiftedLatticeTheta_nonneg L z α⟩

/-- For every `z : E`, `shiftedLatticeThetaMin L α ≤ shiftedLatticeTheta L z α`. -/
theorem shiftedLatticeThetaMin_le {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E)
    (z : E) (α : ℝ) : shiftedLatticeThetaMin L α ≤ shiftedLatticeTheta L z α :=
  csInf_le (bddBelow_range_shiftedLatticeTheta L α) ⟨z, rfl⟩

/-- Isometric lattices have equal global shifted-theta minima at every parameter `α`. -/
theorem IsIsometric.shiftedLatticeThetaMin_eq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {L : Submodule ℤ E} {M : Submodule ℤ F} (h : IsIsometric L M) (α : ℝ) :
    shiftedLatticeThetaMin L α = shiftedLatticeThetaMin M α := by
  obtain ⟨e, he⟩ := isIsometric_iff_exists_map.mp h
  rw [shiftedLatticeThetaMin_def, shiftedLatticeThetaMin_def]
  congr 1
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨e z, (IsIsometric.shiftedLatticeTheta_eq e he z α).symm⟩
  · rintro ⟨w, rfl⟩
    refine ⟨e.symm w, ?_⟩
    simpa using IsIsometric.shiftedLatticeTheta_eq e he (e.symm w) α

/-- Isometric lattices have equal global shifted-theta maxima at every parameter `α`. -/
theorem IsIsometric.shiftedLatticeThetaMax_eq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {L : Submodule ℤ E} {M : Submodule ℤ F} (h : IsIsometric L M) (α : ℝ) :
    shiftedLatticeThetaMax L α = shiftedLatticeThetaMax M α := by
  obtain ⟨e, he⟩ := isIsometric_iff_exists_map.mp h
  rw [shiftedLatticeThetaMax_def, shiftedLatticeThetaMax_def]
  congr 1
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨e z, (IsIsometric.shiftedLatticeTheta_eq e he z α).symm⟩
  · rintro ⟨w, rfl⟩
    refine ⟨e.symm w, ?_⟩
    simpa using IsIsometric.shiftedLatticeTheta_eq e he (e.symm w) α

/-- Scaling a lattice by `c ≠ 0` transforms `shiftedLatticeThetaMin` via `α ↦ c ^ 2 * α`. -/
theorem shiftedLatticeThetaMin_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) {c : ℝ} (hc : c ≠ 0) (α : ℝ) :
    shiftedLatticeThetaMin (c • L) α = shiftedLatticeThetaMin L (c ^ 2 * α) := by
  rw [shiftedLatticeThetaMin_def, shiftedLatticeThetaMin_def]
  congr 1
  ext y
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨c⁻¹ • w, ?_⟩
    have h := shiftedLatticeTheta_smul L (c⁻¹ • w) hc α
    simpa [smul_inv_smul₀ hc] using h.symm
  · rintro ⟨z, rfl⟩
    exact ⟨c • z, shiftedLatticeTheta_smul L z hc α⟩

/-- Scaling a lattice by `c ≠ 0` transforms `shiftedLatticeThetaMax` via `α ↦ c ^ 2 * α`. -/
theorem shiftedLatticeThetaMax_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) {c : ℝ} (hc : c ≠ 0) (α : ℝ) :
    shiftedLatticeThetaMax (c • L) α = shiftedLatticeThetaMax L (c ^ 2 * α) := by
  rw [shiftedLatticeThetaMax_def, shiftedLatticeThetaMax_def]
  congr 1
  ext y
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨c⁻¹ • w, ?_⟩
    have h := shiftedLatticeTheta_smul L (c⁻¹ • w) hc α
    simpa [smul_inv_smul₀ hc] using h.symm
  · rintro ⟨z, rfl⟩
    exact ⟨c • z, shiftedLatticeTheta_smul L z hc α⟩

section ExtremaFullLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For a full discrete lattice `L` and `α > 0`, the range of `z ↦ shiftedLatticeTheta L z α` is
bounded above by `latticeTheta L α`. -/
theorem bddAbove_range_shiftedLatticeTheta (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {α : ℝ} (hα : 0 < α) :
    BddAbove (Set.range fun z : E ↦ shiftedLatticeTheta L z α) :=
  ⟨latticeTheta L α, by rintro _ ⟨z, rfl⟩; exact shiftedLatticeTheta_le_latticeTheta L z hα⟩

/-- For a full discrete lattice `L` and `α > 0`, the global maximum of `shiftedLatticeTheta L · α`
equals `latticeTheta L α`. -/
theorem shiftedLatticeThetaMax_eq_latticeTheta (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {α : ℝ} (hα : 0 < α) :
    shiftedLatticeThetaMax L α = latticeTheta L α := by
  rw [shiftedLatticeThetaMax_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨z, rfl⟩
    exact shiftedLatticeTheta_le_latticeTheta L z hα
  · refine le_csSup (bddAbove_range_shiftedLatticeTheta L hα) ?_
    exact ⟨0, shiftedLatticeTheta_zero L α⟩

/-- For a full discrete lattice `L` and `α > 0`, `z ↦ shiftedLatticeTheta L z α` attains its global
minimum on `E`. -/
theorem exists_isMinOn_shiftedLatticeTheta (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {α : ℝ} (hα : 0 < α) :
    ∃ z₀ : E, IsMinOn (fun z : E ↦ shiftedLatticeTheta L z α) Set.univ z₀ := by
  let bℤ : Basis (Free.ChooseBasisIndex ℤ L) ℤ L := Free.chooseBasis ℤ L
  let b : Basis (Free.ChooseBasisIndex ℤ L) ℝ E := bℤ.ofZLatticeBasis ℝ L
  have hspan : Submodule.span ℤ (Set.range b) = L := bℤ.ofZLatticeBasis_span ℝ
  have hcomp : IsCompact (parallelepiped b) := by
    rw [← Basis.coe_parallelepiped]
    exact b.parallelepiped.isCompact
  have hne : (parallelepiped b).Nonempty := by
    refine ⟨ZSpan.fract b 0, ZSpan.fundamentalDomain_subset_parallelepiped b ?_⟩
    exact ZSpan.fract_mem_fundamentalDomain b 0
  obtain ⟨z₀, _, hz₀⟩ :=
    hcomp.exists_isMinOn hne (continuous_shiftedLatticeTheta L hα).continuousOn
  refine ⟨z₀, fun z _ ↦ ?_⟩
  have hfrac_mem : ZSpan.fract b z ∈ parallelepiped b :=
    ZSpan.fundamentalDomain_subset_parallelepiped b (ZSpan.fract_mem_fundamentalDomain b z)
  have hfloor_mem : (ZSpan.floor b z : E) ∈ L := hspan.le (ZSpan.floor b z).2
  have hshift : shiftedLatticeTheta L (ZSpan.fract b z) α = shiftedLatticeTheta L z α := by
    have hadd := shiftedLatticeTheta_add_mem L (ZSpan.fract b z) hfloor_mem α
    rw [ZSpan.fract_apply, sub_add_cancel] at hadd
    exact hadd.symm
  change shiftedLatticeTheta L z₀ α ≤ shiftedLatticeTheta L z α
  rw [← hshift]
  exact hz₀ hfrac_mem

/-- For a full discrete lattice `L` and `α > 0`, there exists `z₀ : E` attaining
`shiftedLatticeThetaMin L α`. -/
theorem exists_shiftedLatticeTheta_eq_min (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {α : ℝ} (hα : 0 < α) :
    ∃ z₀ : E, shiftedLatticeTheta L z₀ α = shiftedLatticeThetaMin L α := by
  obtain ⟨z₀, hz₀⟩ := exists_isMinOn_shiftedLatticeTheta L hα
  refine ⟨z₀, le_antisymm ?_ (shiftedLatticeThetaMin_le L z₀ α)⟩
  rw [shiftedLatticeThetaMin_def]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨z, rfl⟩
  exact hz₀ (Set.mem_univ z)

/-- For a full discrete lattice `L` and `α > 0`, the global minimum `shiftedLatticeThetaMin L α`
is strictly positive. -/
theorem shiftedLatticeThetaMin_pos (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {α : ℝ} (hα : 0 < α) : 0 < shiftedLatticeThetaMin L α := by
  obtain ⟨z₀, hz₀⟩ := exists_shiftedLatticeTheta_eq_min L hα
  rw [← hz₀]
  exact shiftedLatticeTheta_pos L z₀ hα

end ExtremaFullLattice

end Extrema

/-! ### Flat-torus heat kernel -/

section FlatTorusHeatKernel

/-- The heat kernel on the flat torus `E / L` (normalized with respect to the Haar probability
measure on `E / L`, coinciding with the Riemannian heat kernel when `covolume L = 1`), given by
its spectral Fourier expansion
`K_{E/L}(z, t) = ∑_{m ∈ L^∨} exp (-4 π² t ‖m‖²) cos (2 π ⟪m, z⟫)`. -/
noncomputable def flatTorusHeatKernel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) (z : E) (t : ℝ) : ℝ :=
  modulatedLatticeTheta (dual L) z (4 * Real.pi * t)

/-- Definitional expansion of `ZLattice.flatTorusHeatKernel`. -/
theorem flatTorusHeatKernel_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) (z : E) (t : ℝ) :
    flatTorusHeatKernel L z t = modulatedLatticeTheta (dual L) z (4 * Real.pi * t) := by
  rfl

section FlatTorusHeatKernelFull

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Heat-kernel Poisson identity**: for every full discrete lattice `L`, `z : E`, and `t > 0`,
`flatTorusHeatKernel L z t` equals
`covolume L * (4 π t)^(-d/2) * shiftedLatticeTheta L z (1 / (4 π t))`. -/
theorem flatTorusHeatKernel_eq_shiftedLatticeTheta (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (z : E) {t : ℝ} (ht : 0 < t) :
    flatTorusHeatKernel L z t =
      covolume L * (4 * Real.pi * t) ^ (-(finrank ℝ E : ℝ) / 2) *
        shiftedLatticeTheta L z (1 / (4 * Real.pi * t)) := by
  have h4 : 0 < 4 * Real.pi * t := by positivity
  have hα : 0 < 1 / (4 * Real.pi * t) := div_pos one_pos h4
  have hpois := shiftedLatticeTheta_poisson L z hα
  rw [one_div, inv_inv] at hpois
  have hcov : covolume L ≠ 0 := (ZLattice.covolume_pos L volume).ne'
  have hpow_ne : (4 * Real.pi * t) ^ (-(finrank ℝ E : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos h4 _).ne'
  have hpow_inv :
      ((4 * Real.pi * t)⁻¹) ^ (-(finrank ℝ E : ℝ) / 2) =
        ((4 * Real.pi * t) ^ (-(finrank ℝ E : ℝ) / 2))⁻¹ := by
    rw [Real.inv_rpow h4.le]
  rw [hpow_inv] at hpois
  rw [flatTorusHeatKernel_def]
  have hmul :
      covolume L * (4 * Real.pi * t) ^ (-(finrank ℝ E : ℝ) / 2) *
        shiftedLatticeTheta L z (4 * Real.pi * t)⁻¹ =
      modulatedLatticeTheta (dual L) z (4 * Real.pi * t) := by
    rw [hpois]
    field_simp [hcov, hpow_ne]
  simpa [one_div] using hmul.symm

/-- For every full discrete lattice `L`, `z : E`, and `t > 0`, the flat-torus heat kernel is
strictly positive. -/
theorem flatTorusHeatKernel_pos (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (z : E) {t : ℝ} (ht : 0 < t) : 0 < flatTorusHeatKernel L z t := by
  rw [flatTorusHeatKernel_eq_shiftedLatticeTheta L z ht]
  have h4 : 0 < 4 * Real.pi * t := by positivity
  exact mul_pos
    (mul_pos (ZLattice.covolume_pos L volume) (Real.rpow_pos_of_pos h4 _))
    (shiftedLatticeTheta_pos L z (div_pos one_pos h4))

end FlatTorusHeatKernelFull

end FlatTorusHeatKernel

/-! ### Shifted potential sums -/

section ShiftedPotentialSum

/-- The shifted lattice potential sum `∑_{q ∈ L} p (‖q + z‖²)` for a radial squared-distance
profile `p : ℝ → ℝ`. -/
noncomputable def shiftedPotentialSum {E : Type*} [NormedAddCommGroup E] (p : ℝ → ℝ)
    (L : Submodule ℤ E) (z : E) : ℝ :=
  ∑' q : L, p (‖(q : E) + z‖ ^ 2)

/-- Definitional expansion of `ZLattice.shiftedPotentialSum`. -/
theorem shiftedPotentialSum_def {E : Type*} [NormedAddCommGroup E] (p : ℝ → ℝ)
    (L : Submodule ℤ E) (z : E) :
    shiftedPotentialSum p L z = ∑' q : L, p (‖(q : E) + z‖ ^ 2) := by
  rfl

/-- `ZLattice.shiftedPotentialSum` is periodic under shifts by elements of `L`. -/
theorem shiftedPotentialSum_add_mem {E : Type*} [NormedAddCommGroup E] (p : ℝ → ℝ)
    (L : Submodule ℤ E) (z : E) {q : E} (hq : q ∈ L) :
    shiftedPotentialSum p L (z + q) = shiftedPotentialSum p L z := by
  let σ : L ≃ L := Equiv.addRight ⟨q, hq⟩
  rw [shiftedPotentialSum_def, shiftedPotentialSum_def]
  conv_rhs => rw [← σ.tsum_eq]
  refine tsum_congr fun v ↦ ?_
  have hval : (v : E) + (z + q) = ((σ v : L) : E) + z := by
    change (v : E) + (z + q) = (v : E) + q + z
    abel
  rw [hval]

/-- For the exponential profile `r ↦ exp (-π α r)`, `ZLattice.shiftedPotentialSum` recovers
`ZLattice.shiftedLatticeTheta`. -/
theorem shiftedPotentialSum_exp_eq_shiftedLatticeTheta {E : Type*} [NormedAddCommGroup E]
    (L : Submodule ℤ E) (z : E) (α : ℝ) :
    shiftedPotentialSum (fun r ↦ Real.exp (-Real.pi * α * r)) L z =
      shiftedLatticeTheta L z α := by
  rfl

/-- A linear isometry `e : E ≃ₗᵢ[ℝ] F` mapping `L` onto `M` equates `shiftedPotentialSum p L z`
with `shiftedPotentialSum p M (e z)`. -/
theorem IsIsometric.shiftedPotentialSum_eq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {L : Submodule ℤ E} {M : Submodule ℤ F}
    (e : E ≃ₗᵢ[ℝ] F) (he : L.map (e.toLinearEquiv.toLinearMap.restrictScalars ℤ) = M)
    (p : ℝ → ℝ) (z : E) :
    shiftedPotentialSum p L z = shiftedPotentialSum p M (e z) := by
  have hmem : ∀ x : E, e x ∈ M ↔ x ∈ L := by
    intro x
    rw [← he, Submodule.mem_map]
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact (e.injective hyx) ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  let σ : L ≃ M :=
    { toFun := fun q ↦ ⟨e q.1, (hmem q.1).mpr q.2⟩
      invFun := fun v ↦ ⟨e.symm v.1, (hmem (e.symm v.1)).mp (by simp)⟩
      left_inv := fun q ↦ by ext; simp
      right_inv := fun v ↦ by ext; simp }
  rw [shiftedPotentialSum_def, shiftedPotentialSum_def]
  conv_rhs => rw [← σ.tsum_eq]
  refine tsum_congr fun q ↦ ?_
  have hnorm : ‖((σ q : M) : F) + e z‖ = ‖(q : E) + z‖ := by
    change ‖e (q : E) + e z‖ = ‖(q : E) + z‖
    rw [← map_add, e.norm_map]
  rw [hnorm]

/-- Isometric lattices have equal global infima of `z ↦ shiftedPotentialSum p L z`. -/
theorem IsIsometric.sInf_range_shiftedPotentialSum_eq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {L : Submodule ℤ E} {M : Submodule ℤ F} (h : IsIsometric L M) (p : ℝ → ℝ) :
    sInf (Set.range fun z : E ↦ shiftedPotentialSum p L z) =
      sInf (Set.range fun w : F ↦ shiftedPotentialSum p M w) := by
  obtain ⟨e, he⟩ := isIsometric_iff_exists_map.mp h
  congr 1
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨e z, (IsIsometric.shiftedPotentialSum_eq e he p z).symm⟩
  · rintro ⟨w, rfl⟩
    refine ⟨e.symm w, ?_⟩
    simpa using IsIsometric.shiftedPotentialSum_eq e he p (e.symm w)

end ShiftedPotentialSum

end ZLattice
