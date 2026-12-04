module

public import PaperLib.Analysis.FractionalEvolution.HelmholtzKernel

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Singular-Integral Half-Laplacian, Peierls–Nabarro Evaluations, and 2D-to-1D Slice Reduction

Unnormalized singular-integral half-Laplacian $\mathcal{A} = -(-\Delta)^{1/2}$ in one and $n$
Euclidean dimensions, its exact bridge to `FractionalEvolution.fracLaplacian1D (1 / 2)`, explicit
evaluations on $\arctan(x / \alpha)$ and $\alpha^2 / (\alpha^2 + x^2)$, and the exact 2D-to-1D
slice reduction identity.

## Main declarations

* `secondDiffKernel1D`, `halfLaplacian1D`, `halfLaplacian1DInner`, `halfLaplacian1DOuter`,
  `halfLaplacianDecomp1D`: 1D kernel, half-Laplacian, cutoff pieces, and decomposed form.
* `fracLaplacianConst1D_half`, `halfLaplacian1D_eq_neg_pi_mul_fracLaplacian1D`:
  $c_{1, 1/2} = \pi^{-1}$ and $\mathcal{A} u(x) = -\pi (-\Delta)^{1/2} u(x)$.
* `halfLaplacian1D_rescale`, `halfLaplacianDecomp1D_eq_halfLaplacian1D`,
  `halfLaplacianDecomp1D_eq_of_pos`, `halfLaplacian1D_nonpos_of_isMaxOn`,
  `halfLaplacian1D_nonneg_of_isMinOn`, `halfLaplacian1D_le_of_le_of_eq`,
  `abs_halfLaplacian1D_le_two_mul_add_four_div`: symmetries, $\rho$-independence, extremum signs,
  monotonicity, and $C^2 + L^\infty$ cutoff interpolation.
* `halfLaplacian1D_arctan`, `halfLaplacian1D_arctan_div`, `halfLaplacian1D_inv_one_add_sq`,
  `halfLaplacian1D_rescaled_inv_sq`: exact Hilbert-transform / Peierls–Nabarro evaluations.
* `secondDiffKernelND`, `halfLaplacianND`, `halfLaplacianDecomp`,
  `halfLaplacianND_nonpos_of_isMaxOn`, `halfLaplacianND_nonneg_of_isMinOn`,
  `halfLaplacianND_le_of_le_of_eq`, `halfLaplacianND_comp_linearIsometryEquiv`: $n$D
  half-Laplacian, decomposed form, extremum signs, monotonicity, and orthogonal invariance.
* `sliceExtension2D`, `integral_fiber_rpow_neg_three_halves`,
  `integral_fiber_add_sq_rpow_neg_three_halves`, `halfLaplacianND_sliceExtension2D`: planar slice
  extension, fiber integral $\int_{\mathbb{R}} (1 + s^2)^{-3/2}\,ds = 2$, and 2D-to-1D reduction.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace FractionalEvolution

/-! ### 1D singular-integral half-Laplacian and bridge to `fracLaplacian1D` -/

/-- The 1D symmetric second-difference kernel `(u (x + t) + u (x - t) - 2 * u x) / t ^ 2` of the
singular-integral half-Laplacian `𝒜 = -(-Δ)^{1/2}`. -/
def secondDiffKernel1D (u : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (u (x + t) + u (x - t) - 2 * u x) / t ^ 2

theorem secondDiffKernel1D_def (u : ℝ → ℝ) (x t : ℝ) :
    secondDiffKernel1D u x t = (u (x + t) + u (x - t) - 2 * u x) / t ^ 2 := by rfl

/-- The unnormalized 1D singular-integral half-Laplacian
`𝒜 u(x) = ∫ t in Ioi 0, (u (x + t) + u (x - t) - 2 * u x) / t ^ 2`. -/
def halfLaplacian1D (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in Ioi 0, secondDiffKernel1D u x t

theorem halfLaplacian1D_def (u : ℝ → ℝ) (x : ℝ) :
    halfLaplacian1D u x = ∫ t in Ioi 0, secondDiffKernel1D u x t := by rfl

/-- The inner cutoff integral `∫ t in Ioc 0 L, secondDiffKernel1D u x t` at radius `L`. -/
def halfLaplacian1DInner (L : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in Ioc 0 L, secondDiffKernel1D u x t

theorem halfLaplacian1DInner_def (L : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    halfLaplacian1DInner L u x = ∫ t in Ioc 0 L, secondDiffKernel1D u x t := by rfl

/-- The outer cutoff integral `∫ t in Ioi L, secondDiffKernel1D u x t` at radius `L`. -/
def halfLaplacian1DOuter (L : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in Ioi L, secondDiffKernel1D u x t

theorem halfLaplacian1DOuter_def (L : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    halfLaplacian1DOuter L u x = ∫ t in Ioi L, secondDiffKernel1D u x t := by rfl

/-- Folded 1D decomposed singular-integral half-Laplacian at cutoff radius `ρ`, pairing `x + t`
and `x - t` with linear cancellation `deriv u x * (±t)` on `(0, ρ]` and without cancellation on
`(ρ, ∞)`. -/
def halfLaplacianDecomp1D (ρ : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ t in Ioc 0 ρ,
    ((u (x + t) - u x - deriv u x * t) / t ^ 2 +
      (u (x - t) - u x - deriv u x * (-t)) / t ^ 2)) +
  ∫ t in Ioi ρ, ((u (x + t) - u x) / t ^ 2 + (u (x - t) - u x) / t ^ 2)

theorem halfLaplacianDecomp1D_def (ρ : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    halfLaplacianDecomp1D ρ u x =
      (∫ t in Ioc 0 ρ,
        ((u (x + t) - u x - deriv u x * t) / t ^ 2 +
          (u (x - t) - u x - deriv u x * (-t)) / t ^ 2)) +
      ∫ t in Ioi ρ, ((u (x + t) - u x) / t ^ 2 + (u (x - t) - u x) / t ^ 2) := by rfl

@[simp, grind =] theorem secondDiffKernel1D_zero_right (u : ℝ → ℝ) (x : ℝ) :
    secondDiffKernel1D u x 0 = 0 := by simp [secondDiffKernel1D_def]

/-- Even symmetry of `secondDiffKernel1D u x` in the increment `t`. -/
theorem secondDiffKernel1D_even (u : ℝ → ℝ) (x t : ℝ) :
    secondDiffKernel1D u x (-t) = secondDiffKernel1D u x t := by
  simp only [secondDiffKernel1D_def, neg_sq, ← sub_eq_add_neg, sub_neg_eq_add]; ring

@[simp] theorem secondDiffKernel1D_const (c x t : ℝ) :
    secondDiffKernel1D (fun _ ↦ c) x t = 0 := by rw [secondDiffKernel1D_def]; ring

@[simp, grind =] theorem secondDiffKernel1D_zero (x t : ℝ) :
    secondDiffKernel1D 0 x t = 0 := by rw [secondDiffKernel1D_def]; simp

@[simp] theorem secondDiffKernel1D_add_const (u : ℝ → ℝ) (c x t : ℝ) :
    secondDiffKernel1D (fun y ↦ u y + c) x t = secondDiffKernel1D u x t := by
  rw [secondDiffKernel1D_def, secondDiffKernel1D_def]; ring

@[simp] theorem secondDiffKernel1D_smul (a : ℝ) (u : ℝ → ℝ) (x t : ℝ) :
    secondDiffKernel1D (fun y ↦ a * u y) x t = a * secondDiffKernel1D u x t := by
  rw [secondDiffKernel1D_def, secondDiffKernel1D_def]; ring

@[simp] theorem secondDiffKernel1D_neg (u : ℝ → ℝ) (x t : ℝ) :
    secondDiffKernel1D (fun y ↦ -u y) x t = -secondDiffKernel1D u x t := by
  rw [secondDiffKernel1D_def, secondDiffKernel1D_def]; ring

theorem secondDiffKernel1D_add (u v : ℝ → ℝ) (x t : ℝ) :
    secondDiffKernel1D (fun y ↦ u y + v y) x t =
      secondDiffKernel1D u x t + secondDiffKernel1D v x t := by
  rw [secondDiffKernel1D_def, secondDiffKernel1D_def, secondDiffKernel1D_def]; ring

theorem secondDiffKernel1D_sub (u v : ℝ → ℝ) (x t : ℝ) :
    secondDiffKernel1D (fun y ↦ u y - v y) x t =
      secondDiffKernel1D u x t - secondDiffKernel1D v x t := by
  rw [secondDiffKernel1D_def, secondDiffKernel1D_def, secondDiffKernel1D_def]; ring

@[simp] theorem secondDiffKernel1D_translate (u : ℝ → ℝ) (h x t : ℝ) :
    secondDiffKernel1D (fun y ↦ u (y + h)) x t = secondDiffKernel1D u (x + h) t := by
  simp only [secondDiffKernel1D_def]
  rw [show x + t + h = x + h + t by ring, show x - t + h = x + h - t by ring]

@[simp] theorem secondDiffKernel1D_sub_const (u : ℝ → ℝ) (h x t : ℝ) :
    secondDiffKernel1D (fun y ↦ u (y - h)) x t = secondDiffKernel1D u (x - h) t := by
  simp [sub_eq_add_neg]

@[simp] theorem secondDiffKernel1D_reflect (u : ℝ → ℝ) (x t : ℝ) :
    secondDiffKernel1D (fun y ↦ u (-y)) x t = secondDiffKernel1D u (-x) t := by
  simp only [secondDiffKernel1D_def]
  rw [show -(x + t) = -x - t by ring, show -(x - t) = -x + t by ring,
    add_comm (u (-x - t)) (u (-x + t))]

theorem secondDiffKernel1D_rescale {ε : ℝ} (hε : ε ≠ 0) (u : ℝ → ℝ) (x t : ℝ) :
    secondDiffKernel1D (fun y ↦ u (y / ε)) x t =
      (ε ^ 2)⁻¹ * secondDiffKernel1D u (x / ε) (ε⁻¹ * t) := by
  simp only [secondDiffKernel1D_def]
  rw [show (x + t) / ε = x / ε + ε⁻¹ * t by ring, show (x - t) / ε = x / ε - ε⁻¹ * t by ring]
  field_simp [hε]

@[simp] theorem halfLaplacian1D_const (c x : ℝ) : halfLaplacian1D (fun _ ↦ c) x = 0 := by
  simp [halfLaplacian1D_def]

@[simp, grind =] theorem halfLaplacian1D_zero (x : ℝ) : halfLaplacian1D 0 x = 0 := by
  simp [halfLaplacian1D_def]

@[simp] theorem halfLaplacian1D_add_const (u : ℝ → ℝ) (c x : ℝ) :
    halfLaplacian1D (fun y ↦ u y + c) x = halfLaplacian1D u x := by simp [halfLaplacian1D_def]

@[simp] theorem halfLaplacian1D_smul (a : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    halfLaplacian1D (fun y ↦ a * u y) x = a * halfLaplacian1D u x := by
  simp only [halfLaplacian1D_def, secondDiffKernel1D_smul]; exact integral_const_mul a _

@[simp] theorem halfLaplacian1D_neg (u : ℝ → ℝ) (x : ℝ) :
    halfLaplacian1D (fun y ↦ -u y) x = -halfLaplacian1D u x := by
  simp only [halfLaplacian1D_def, secondDiffKernel1D_neg]; exact integral_neg _

/-- Additivity of `halfLaplacian1D` for functions with integrable kernels on `(0, ∞)`. -/
theorem halfLaplacian1D_add {u v : ℝ → ℝ} {x : ℝ}
    (hu : IntegrableOn (secondDiffKernel1D u x) (Ioi 0))
    (hv : IntegrableOn (secondDiffKernel1D v x) (Ioi 0)) :
    halfLaplacian1D (fun y ↦ u y + v y) x = halfLaplacian1D u x + halfLaplacian1D v x := by
  simp only [halfLaplacian1D_def, secondDiffKernel1D_add]; exact integral_add hu hv

/-- Subtractivity of `halfLaplacian1D` for functions with integrable kernels on `(0, ∞)`. -/
theorem halfLaplacian1D_sub {u v : ℝ → ℝ} {x : ℝ}
    (hu : IntegrableOn (secondDiffKernel1D u x) (Ioi 0))
    (hv : IntegrableOn (secondDiffKernel1D v x) (Ioi 0)) :
    halfLaplacian1D (fun y ↦ u y - v y) x = halfLaplacian1D u x - halfLaplacian1D v x := by
  simp only [halfLaplacian1D_def, secondDiffKernel1D_sub]; exact integral_sub hu hv

@[simp] theorem halfLaplacian1D_translate (u : ℝ → ℝ) (h x : ℝ) :
    halfLaplacian1D (fun y ↦ u (y + h)) x = halfLaplacian1D u (x + h) := by
  simp [halfLaplacian1D_def]

@[simp] theorem halfLaplacian1D_sub_const (u : ℝ → ℝ) (h x : ℝ) :
    halfLaplacian1D (fun y ↦ u (y - h)) x = halfLaplacian1D u (x - h) := by
  simp [halfLaplacian1D_def]

@[simp] theorem halfLaplacian1D_reflect (u : ℝ → ℝ) (x : ℝ) :
    halfLaplacian1D (fun y ↦ u (-y)) x = halfLaplacian1D u (-x) := by
  simp [halfLaplacian1D_def]

/-- Spatial rescaling of the 1D half-Laplacian: for `ε > 0`,
`halfLaplacian1D (fun y ↦ u (y / ε)) x = ε⁻¹ * halfLaplacian1D u (x / ε)`. -/
theorem halfLaplacian1D_rescale {ε : ℝ} (hε : 0 < ε) (u : ℝ → ℝ) (x : ℝ) :
    halfLaplacian1D (fun y ↦ u (y / ε)) x = ε⁻¹ * halfLaplacian1D u (x / ε) := by
  rw [halfLaplacian1D_def, halfLaplacian1D_def]
  simp_rw [secondDiffKernel1D_rescale hε.ne']
  rw [integral_const_mul, integral_comp_mul_left_Ioi (secondDiffKernel1D u (x / ε)) 0
    (inv_pos.mpr hε)]
  simp only [mul_zero, inv_inv, smul_eq_mul]; field_simp [hε.ne']

@[simp] theorem halfLaplacianDecomp1D_const (ρ c x : ℝ) :
    halfLaplacianDecomp1D ρ (fun _ ↦ c) x = 0 := by simp [halfLaplacianDecomp1D_def]

@[simp, grind =] theorem halfLaplacianDecomp1D_zero (ρ x : ℝ) :
    halfLaplacianDecomp1D ρ 0 x = 0 := by simp [halfLaplacianDecomp1D_def]

/-- Exact evaluation of the 1D fractional Laplacian normalization constant at `α = 1 / 2`:
`fracLaplacianConst1D (1 / 2) = π⁻¹`. -/
theorem fracLaplacianConst1D_half : fracLaplacianConst1D (1 / 2) = Real.pi⁻¹ := by
  rw [fracLaplacianConst1D_def, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring,
    Real.sin_pi_div_two, show 2 * (1 / 2 : ℝ) + 1 = (1 : ℝ) + 1 by norm_num,
    Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
  simp [one_div]

private lemma preimage_neg_Ioi_zero : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio 0 := by
  ext t; simp only [mem_preimage, mem_Ioi, mem_Iio]; constructor <;> intro h <;> linarith

private lemma ae_eq_set_Iio_union_Ioi_univ : (Iio (0 : ℝ) ∪ Ioi 0 : Set ℝ) =ᵐ[volume] univ := by
  refine ae_eq_set.mpr ⟨by rw [sdiff_eq_empty.mpr (subset_univ _), measure_empty], ?_⟩
  refine measure_mono_null (t := ({0} : Set ℝ)) (fun t ht ↦ ?_) (by simp)
  simp only [Set.mem_sdiff, mem_univ, mem_union, mem_Iio, mem_Ioi, true_and, not_or, not_lt,
    mem_singleton_iff] at ht ⊢
  exact le_antisymm ht.2 ht.1

/-- Because `secondDiffKernel1D u x` is even, it is integrable on `ℝ` if and only if it is
integrable on `(0, ∞)`. -/
theorem integrable_secondDiffKernel1D_iff_integrableOn_Ioi (u : ℝ → ℝ) (x : ℝ) :
    Integrable (secondDiffKernel1D u x) ↔ IntegrableOn (secondDiffKernel1D u x) (Ioi 0) := by
  refine ⟨fun h ↦ h.integrableOn, fun hpos ↦ ?_⟩
  have hneg : IntegrableOn (secondDiffKernel1D u x) (Iio 0) := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (s := Ioi (0 : ℝ)) (f := secondDiffKernel1D u x)
    rw [preimage_neg_Ioi_zero] at hmp
    exact (hmp.mpr hpos).congr_fun
      (fun t _ ↦ by dsimp only [Function.comp_apply]; exact secondDiffKernel1D_even u x t)
      measurableSet_Iio
  rw [← integrableOn_univ]
  exact (hneg.union hpos).congr_set_ae ae_eq_set_Iio_union_Ioi_univ.symm

private lemma integral_even_eq_two_mul_Ioi {f : ℝ → ℝ} (heven : ∀ t, f (-t) = f t)
    (hf : Integrable f) : ∫ t : ℝ, f t = 2 * ∫ t in Ioi (0 : ℝ), f t := by
  have hneg : ∫ t in Iio (0 : ℝ), f t = ∫ t in Ioi (0 : ℝ), f t := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding f (Ioi (0 : ℝ))
    rw [preimage_neg_Ioi_zero] at hmp
    rw [← hmp]; exact setIntegral_congr_fun measurableSet_Iio fun t _ ↦ (heven t).symm
  have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi 0) :=
    Set.disjoint_left.mpr fun t h1 h2 ↦ not_lt.mpr h1.le h2
  calc ∫ t : ℝ, f t
      = ∫ t in (univ : Set ℝ), f t := setIntegral_univ.symm
    _ = ∫ t in Iio (0 : ℝ) ∪ Ioi 0, f t :=
          (setIntegral_congr_set ae_eq_set_Iio_union_Ioi_univ).symm
    _ = (∫ t in Iio (0 : ℝ), f t) + ∫ t in Ioi (0 : ℝ), f t :=
          setIntegral_union hdisj measurableSet_Ioi hf.integrableOn hf.integrableOn
    _ = 2 * ∫ t in Ioi (0 : ℝ), f t := by rw [hneg]; ring

/-- Exact bridge between `halfLaplacian1D` and the normalized Kato–Balakrishnan fractional
Laplacian `fracLaplacian1D (1 / 2)`: under integrability of `secondDiffKernel1D u x` on `ℝ`,
`halfLaplacian1D u x = -π * fracLaplacian1D (1 / 2) u x`. -/
theorem halfLaplacian1D_eq_neg_pi_mul_fracLaplacian1D {u : ℝ → ℝ} {x : ℝ}
    (hu : Integrable (secondDiffKernel1D u x)) :
    halfLaplacian1D u x = -Real.pi * fracLaplacian1D (1 / 2) u x := by
  rw [fracLaplacian1D_def, fracLaplacianConst1D_half]
  have hint :
      (∫ h : ℝ, (2 * u x - u (x + h) - u (x - h)) / |h| ^ (1 + 2 * (1 / 2 : ℝ))) =
        -(∫ h : ℝ, secondDiffKernel1D u x h) := by
    rw [← integral_neg]
    refine integral_congr_ae (.of_forall fun h ↦ ?_); dsimp only
    rw [secondDiffKernel1D_def, show (1 + 2 * (1 / 2 : ℝ)) = 2 by norm_num, Real.rpow_two, sq_abs]
    ring
  rw [hint, integral_even_eq_two_mul_Ioi (secondDiffKernel1D_even u x) hu, ← halfLaplacian1D_def]
  field_simp [Real.pi_ne_zero]

/-! ### Cutoff decomposition, extremum signs, monotonicity, and $C^2 + L^\infty$ bounds -/

/-- Splitting `halfLaplacian1D` into inner and outer integrals at cutoff radius `L > 0`. -/
theorem halfLaplacian1D_eq_inner_add_outer {L : ℝ} (hL : 0 < L) {u : ℝ → ℝ} {x : ℝ}
    (hu : IntegrableOn (secondDiffKernel1D u x) (Ioi 0)) :
    halfLaplacian1D u x = halfLaplacian1DInner L u x + halfLaplacian1DOuter L u x := by
  rw [halfLaplacian1D_def, halfLaplacian1DInner_def, halfLaplacian1DOuter_def,
    ← Ioc_union_Ioi_eq_Ioi hL.le]
  exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hu.mono_set Ioc_subset_Ioi_self) (hu.mono_set (Ioi_subset_Ioi hL.le))

/-- Cancellation of the antisymmetric linear term `deriv u x * (±t)` identifies
`halfLaplacianDecomp1D ρ u x` with `halfLaplacian1DInner ρ u x + halfLaplacian1DOuter ρ u x`. -/
theorem halfLaplacianDecomp1D_eq_inner_add_outer (ρ : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    halfLaplacianDecomp1D ρ u x = halfLaplacian1DInner ρ u x + halfLaplacian1DOuter ρ u x := by
  rw [halfLaplacianDecomp1D_def, halfLaplacian1DInner_def, halfLaplacian1DOuter_def]
  have h1 : (fun t : ℝ ↦ (u (x + t) - u x - deriv u x * t) / t ^ 2 +
      (u (x - t) - u x - deriv u x * (-t)) / t ^ 2) = secondDiffKernel1D u x := by
    ext t; rw [secondDiffKernel1D_def]; ring
  have h2 : (fun t : ℝ ↦ (u (x + t) - u x) / t ^ 2 + (u (x - t) - u x) / t ^ 2) =
      secondDiffKernel1D u x := by
    ext t; rw [secondDiffKernel1D_def]; ring
  rw [h1, h2]

/-- For every cutoff radius `ρ > 0` and integrable second-difference kernel on `(0, ∞)`,
`halfLaplacianDecomp1D ρ u x = halfLaplacian1D u x`. -/
theorem halfLaplacianDecomp1D_eq_halfLaplacian1D {ρ : ℝ} (hρ : 0 < ρ) {u : ℝ → ℝ} {x : ℝ}
    (hu : IntegrableOn (secondDiffKernel1D u x) (Ioi 0)) :
    halfLaplacianDecomp1D ρ u x = halfLaplacian1D u x := by
  rw [halfLaplacianDecomp1D_eq_inner_add_outer, ← halfLaplacian1D_eq_inner_add_outer hρ hu]

/-- Cutoff-radius independence of `halfLaplacianDecomp1D` for `ρ₁, ρ₂ > 0`. -/
theorem halfLaplacianDecomp1D_eq_of_pos {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    {u : ℝ → ℝ} {x : ℝ} (hu : IntegrableOn (secondDiffKernel1D u x) (Ioi 0)) :
    halfLaplacianDecomp1D ρ₁ u x = halfLaplacianDecomp1D ρ₂ u x := by
  rw [halfLaplacianDecomp1D_eq_halfLaplacian1D hρ₁ hu,
    halfLaplacianDecomp1D_eq_halfLaplacian1D hρ₂ hu]

theorem secondDiffKernel1D_nonpos_of_isMaxOn {u : ℝ → ℝ} {x₀ : ℝ}
    (hmax : IsMaxOn u univ x₀) (t : ℝ) : secondDiffKernel1D u x₀ t ≤ 0 := by
  rw [secondDiffKernel1D_def]
  have h1 : u (x₀ + t) ≤ u x₀ := hmax (mem_univ _)
  have h2 : u (x₀ - t) ≤ u x₀ := hmax (mem_univ _)
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg t)

theorem secondDiffKernel1D_nonneg_of_isMinOn {u : ℝ → ℝ} {x₀ : ℝ}
    (hmin : IsMinOn u univ x₀) (t : ℝ) : 0 ≤ secondDiffKernel1D u x₀ t := by
  rw [secondDiffKernel1D_def]
  have h1 : u x₀ ≤ u (x₀ + t) := hmin (mem_univ _)
  have h2 : u x₀ ≤ u (x₀ - t) := hmin (mem_univ _)
  exact div_nonneg (by linarith) (sq_nonneg t)

/-- Global maximum sign for the 1D half-Laplacian: `halfLaplacian1D u x₀ ≤ 0`. -/
theorem halfLaplacian1D_nonpos_of_isMaxOn {u : ℝ → ℝ} {x₀ : ℝ} (hmax : IsMaxOn u univ x₀) :
    halfLaplacian1D u x₀ ≤ 0 := by
  rw [halfLaplacian1D_def]
  exact integral_nonpos fun t ↦ secondDiffKernel1D_nonpos_of_isMaxOn hmax t

/-- Global minimum sign for the 1D half-Laplacian: `0 ≤ halfLaplacian1D u x₀`. -/
theorem halfLaplacian1D_nonneg_of_isMinOn {u : ℝ → ℝ} {x₀ : ℝ} (hmin : IsMinOn u univ x₀) :
    0 ≤ halfLaplacian1D u x₀ := by
  rw [halfLaplacian1D_def]
  exact integral_nonneg fun t ↦ secondDiffKernel1D_nonneg_of_isMinOn hmin t

/-- Global maximum sign for `halfLaplacianDecomp1D` at any cutoff `ρ`. -/
theorem halfLaplacianDecomp1D_nonpos_of_isMaxOn {u : ℝ → ℝ} {x₀ : ℝ}
    (hmax : IsMaxOn u univ x₀) (ρ : ℝ) : halfLaplacianDecomp1D ρ u x₀ ≤ 0 := by
  rw [halfLaplacianDecomp1D_eq_inner_add_outer, halfLaplacian1DInner_def, halfLaplacian1DOuter_def]
  exact add_nonpos (integral_nonpos fun t ↦ secondDiffKernel1D_nonpos_of_isMaxOn hmax t)
    (integral_nonpos fun t ↦ secondDiffKernel1D_nonpos_of_isMaxOn hmax t)

/-- Global minimum sign for `halfLaplacianDecomp1D` at any cutoff `ρ`. -/
theorem halfLaplacianDecomp1D_nonneg_of_isMinOn {u : ℝ → ℝ} {x₀ : ℝ}
    (hmin : IsMinOn u univ x₀) (ρ : ℝ) : 0 ≤ halfLaplacianDecomp1D ρ u x₀ := by
  rw [halfLaplacianDecomp1D_eq_inner_add_outer, halfLaplacian1DInner_def, halfLaplacian1DOuter_def]
  exact add_nonneg (integral_nonneg fun t ↦ secondDiffKernel1D_nonneg_of_isMinOn hmin t)
    (integral_nonneg fun t ↦ secondDiffKernel1D_nonneg_of_isMinOn hmin t)

/-- Contact-point monotonicity for the 1D half-Laplacian: if `u ≤ v` everywhere and `u x = v x`,
then `halfLaplacian1D u x ≤ halfLaplacian1D v x` under integrability on `(0, ∞)`. -/
theorem halfLaplacian1D_le_of_le_of_eq {u v : ℝ → ℝ} {x : ℝ}
    (hle : ∀ y, u y ≤ v y) (heq : u x = v x)
    (hu : IntegrableOn (secondDiffKernel1D u x) (Ioi 0))
    (hv : IntegrableOn (secondDiffKernel1D v x) (Ioi 0)) :
    halfLaplacian1D u x ≤ halfLaplacian1D v x := by
  rw [halfLaplacian1D_def, halfLaplacian1D_def]
  refine setIntegral_mono_on hu hv measurableSet_Ioi fun t _ ↦ ?_
  rw [secondDiffKernel1D_def, secondDiffKernel1D_def, heq]
  exact div_le_div_of_nonneg_right (by linarith [hle (x + t), hle (x - t)]) (sq_nonneg t)

private lemma integrableOn_Ioi_inv_sq {L : ℝ} (hL : 0 < L) :
    IntegrableOn (fun t : ℝ ↦ (t ^ 2)⁻¹) (Ioi L) :=
  (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hL).congr_fun
    (fun t ht ↦ by
      dsimp only
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hL.trans ht).le,
        Real.rpow_natCast])
    measurableSet_Ioi

private lemma integral_Ioi_inv_sq {L : ℝ} (hL : 0 < L) :
    ∫ t : ℝ in Ioi L, (t ^ 2)⁻¹ = L⁻¹ := by
  have hcongr : ∫ t : ℝ in Ioi L, (t ^ 2)⁻¹ = ∫ t : ℝ in Ioi L, t ^ (-2 : ℝ) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hL.trans ht).le,
        Real.rpow_natCast]
  rw [hcongr, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hL,
    show (-2 : ℝ) + 1 = -1 by ring, Real.rpow_neg_one]; ring

/-- Inner cutoff estimate: if `|u (x + t) + u (x - t) - 2 * u x| ≤ M₂ * t ^ 2` on `(0, L]`, then
`|halfLaplacian1DInner L u x| ≤ M₂ * L`. -/
theorem abs_halfLaplacian1DInner_le {L M₂ : ℝ} (hL : 0 ≤ L) {u : ℝ → ℝ} {x : ℝ}
    (hinner : ∀ t ∈ Ioc 0 L, |u (x + t) + u (x - t) - 2 * u x| ≤ M₂ * t ^ 2) :
    |halfLaplacian1DInner L u x| ≤ M₂ * L := by
  rw [halfLaplacian1DInner_def, ← Real.norm_eq_abs]
  have hbound : ∀ t ∈ Ioc 0 L, ‖secondDiffKernel1D u x t‖ ≤ M₂ := fun t ht ↦ by
    rw [secondDiffKernel1D_def, Real.norm_eq_abs, abs_div, abs_sq, div_le_iff₀ (sq_pos_of_pos ht.1)]
    exact hinner t ht
  simpa [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal hL] using
    norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ioc_lt_top hbound

/-- Outer cutoff estimate: if `|u (x + t) + u (x - t) - 2 * u x| ≤ 4 * M₀` on `(L, ∞)`, then
`|halfLaplacian1DOuter L u x| ≤ 4 * M₀ / L`. -/
theorem abs_halfLaplacian1DOuter_le {L M₀ : ℝ} (hL : 0 < L) {u : ℝ → ℝ} {x : ℝ}
    (houter_int : IntegrableOn (secondDiffKernel1D u x) (Ioi L))
    (houter : ∀ t ∈ Ioi L, |u (x + t) + u (x - t) - 2 * u x| ≤ 4 * M₀) :
    |halfLaplacian1DOuter L u x| ≤ 4 * M₀ / L := by
  rw [halfLaplacian1DOuter_def, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hbound : ∀ t ∈ Ioi L, ‖secondDiffKernel1D u x t‖ ≤ 4 * M₀ * (t ^ 2)⁻¹ := fun t ht ↦ by
    rw [secondDiffKernel1D_def, Real.norm_eq_abs, abs_div, abs_sq, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (houter t ht) (by positivity)
  have hmono := setIntegral_mono_on houter_int.norm
    ((integrableOn_Ioi_inv_sq hL).const_mul (4 * M₀)) measurableSet_Ioi hbound
  rwa [integral_const_mul, integral_Ioi_inv_sq hL, ← div_eq_mul_inv] at hmono

/-- Sharp `C² + L∞` cutoff interpolation bound: `|halfLaplacian1D u x| ≤ M₂ * L + 4 * M₀ / L`. -/
theorem abs_halfLaplacian1D_le_of_secondDiff_of_outer {L M₂ M₀ : ℝ} (hL : 0 < L)
    {u : ℝ → ℝ} {x : ℝ} (hu : IntegrableOn (secondDiffKernel1D u x) (Ioi 0))
    (hinner : ∀ t ∈ Ioc 0 L, |u (x + t) + u (x - t) - 2 * u x| ≤ M₂ * t ^ 2)
    (houter : ∀ t ∈ Ioi L, |u (x + t) + u (x - t) - 2 * u x| ≤ 4 * M₀) :
    |halfLaplacian1D u x| ≤ M₂ * L + 4 * M₀ / L := by
  rw [halfLaplacian1D_eq_inner_add_outer hL hu]
  exact (abs_add_le _ _).trans (add_le_add (abs_halfLaplacian1DInner_le hL.le hinner)
    (abs_halfLaplacian1DOuter_le hL (hu.mono_set (Ioi_subset_Ioi hL.le)) houter))

/-- Two-sided `C² + L∞` cutoff interpolation bound: if `|u (x + t) + u (x - t) - 2 * u x| ≤ M₂ t²`
on `(0, L]` and `|u y - u x| ≤ 2 * M₀` for `|y - x| > L`, then
`|halfLaplacian1D u x| ≤ 2 * M₂ * L + 4 * M₀ / L`. -/
theorem abs_halfLaplacian1D_le_two_mul_add_four_div {L M₂ M₀ : ℝ} (hL : 0 < L)
    (hM₂ : 0 ≤ M₂) {u : ℝ → ℝ} {x : ℝ} (hu : IntegrableOn (secondDiffKernel1D u x) (Ioi 0))
    (hinner : ∀ t ∈ Ioc 0 L, |u (x + t) + u (x - t) - 2 * u x| ≤ M₂ * t ^ 2)
    (houter : ∀ y : ℝ, L < |y - x| → |u y - u x| ≤ 2 * M₀) :
    |halfLaplacian1D u x| ≤ 2 * M₂ * L + 4 * M₀ / L := by
  have houter' : ∀ t ∈ Ioi L, |u (x + t) + u (x - t) - 2 * u x| ≤ 4 * M₀ := fun t ht ↦ by
    have ht0 : 0 < t := hL.trans ht
    have h1 : |u (x + t) - u x| ≤ 2 * M₀ := houter (x + t) (by simpa [abs_of_pos ht0] using ht)
    have h2 : |u (x - t) - u x| ≤ 2 * M₀ := houter (x - t) (by
      rw [show x - t - x = -t by ring, abs_neg, abs_of_pos ht0]; exact ht)
    rw [show u (x + t) + u (x - t) - 2 * u x = (u (x + t) - u x) + (u (x - t) - u x) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  linarith [abs_halfLaplacian1D_le_of_secondDiff_of_outer hL hu hinner houter',
    mul_nonneg hM₂ hL.le]

/-! ### Exact Hilbert-transform / Peierls–Nabarro evaluations -/

private def arctanSecondDiff (x t : ℝ) : ℝ :=
  Real.arctan (x + t) + Real.arctan (x - t) - 2 * Real.arctan x

private def arctanKernelAntideriv (x t : ℝ) : ℝ :=
  -(arctanSecondDiff x t / t) -
    (1 / (2 * (1 + x ^ 2))) * Real.log ((1 + (x + t) ^ 2) / (1 + (x - t) ^ 2)) -
    (x / (1 + x ^ 2)) * (Real.arctan (x + t) + Real.arctan (t - x))

private lemma hasDerivAt_arctanSecondDiff (x t : ℝ) :
    HasDerivAt (arctanSecondDiff x)
      (-4 * x * t / ((1 + (x + t) ^ 2) * (1 + (x - t) ^ 2))) t := by
  unfold arctanSecondDiff
  have ha1 : HasDerivAt (fun s : ℝ ↦ Real.arctan (x + s)) (1 / (1 + (x + t) ^ 2)) t := by
    simpa using ((hasDerivAt_id t).const_add x).arctan
  have ha2 : HasDerivAt (fun s : ℝ ↦ Real.arctan (x - s)) (-(1 / (1 + (x - t) ^ 2))) t := by
    simpa using ((hasDerivAt_id t).const_sub x).arctan
  have h1 : (1 + (x + t) ^ 2 : ℝ) ≠ 0 := by positivity
  have h2 : (1 + (x - t) ^ 2 : ℝ) ≠ 0 := by positivity
  convert (ha1.add ha2).sub_const (2 * Real.arctan x) using 1; field_simp [h1, h2]; ring

private lemma secondDiffKernel1D_arctan_nonpos {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    secondDiffKernel1D Real.arctan x t ≤ 0 := by
  have hanti : AntitoneOn (arctanSecondDiff x) (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s _ ↦ (hasDerivAt_arctanSecondDiff x s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hasDerivAt_arctanSecondDiff x s).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [interior_Ici] at hs; rw [(hasDerivAt_arctanSecondDiff x s).deriv]
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [hs.out]) (by positivity))
  have hnonpos : ∀ s : ℝ, 0 ≤ s → arctanSecondDiff x s ≤ 0 := fun s hs ↦ by
    have h := hanti self_mem_Ici hs hs
    have h0 : arctanSecondDiff x 0 = 0 := by unfold arctanSecondDiff; simp; ring
    rwa [h0] at h
  rcases le_total 0 t with ht | ht
  · rw [secondDiffKernel1D_def]
    exact div_nonpos_of_nonpos_of_nonneg (hnonpos t ht) (sq_nonneg t)
  · rw [← secondDiffKernel1D_even, secondDiffKernel1D_def]
    exact div_nonpos_of_nonpos_of_nonneg (hnonpos (-t) (neg_nonneg.mpr ht)) (sq_nonneg (-t))

private lemma hasDerivAt_log_quadRatio (x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.log ((1 + (x + s) ^ 2) / (1 + (x - s) ^ 2)))
      (2 * (x + t) / (1 + (x + t) ^ 2) + 2 * (x - t) / (1 + (x - t) ^ 2)) t := by
  rw [show (fun s : ℝ ↦ Real.log ((1 + (x + s) ^ 2) / (1 + (x - s) ^ 2))) =
      fun s ↦ Real.log (1 + (x + s) ^ 2) - Real.log (1 + (x - s) ^ 2) from
    funext fun s ↦ Real.log_div (by positivity) (by positivity)]
  have h1 : HasDerivAt (fun s : ℝ ↦ x + s) 1 t := by simpa using (hasDerivAt_id t).const_add x
  have h2 : HasDerivAt (fun s : ℝ ↦ x - s) (-1) t := by simpa using (hasDerivAt_id t).const_sub x
  have hq1 : HasDerivAt (fun s : ℝ ↦ 1 + (x + s) ^ 2) (2 * (x + t)) t := by
    simpa using (h1.pow 2).const_add 1
  have hq2 : HasDerivAt (fun s : ℝ ↦ 1 + (x - s) ^ 2) (-2 * (x - t)) t := by
    convert (h2.pow 2).const_add 1 using 1; ring
  convert (hq1.log (by positivity)).sub (hq2.log (by positivity)) using 1; ring

private lemma hasDerivAt_arctan_sum (x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.arctan (x + s) + Real.arctan (s - x))
      (1 / (1 + (x + t) ^ 2) + 1 / (1 + (x - t) ^ 2)) t := by
  have ha1 : HasDerivAt (fun s : ℝ ↦ Real.arctan (x + s)) (1 / (1 + (x + t) ^ 2)) t := by
    simpa using ((hasDerivAt_id t).const_add x).arctan
  have ha3 : HasDerivAt (fun s : ℝ ↦ Real.arctan (s - x)) (1 / (1 + (t - x) ^ 2)) t := by
    simpa using ((hasDerivAt_id t).sub_const x).arctan
  convert ha1.add ha3 using 1; rw [show (t - x) ^ 2 = (x - t) ^ 2 by ring]

private lemma tendsto_log_quadRatio_atTop (x : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.log ((1 + (x + t) ^ 2) / (1 + (x - t) ^ 2))) atTop (𝓝 0) := by
  have hnum : Tendsto (fun t : ℝ ↦ 4 * x * t⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (4 * x)
  have hden : Tendsto (fun t : ℝ ↦ (t⁻¹) ^ 2 + (x * t⁻¹ - 1) ^ 2) atTop (𝓝 1) := by
    simpa using (tendsto_inv_atTop_zero.pow 2).add
      (((tendsto_inv_atTop_zero.const_mul x).sub_const 1).pow 2)
  have hrat : Tendsto (fun t : ℝ ↦ (1 + (x + t) ^ 2) / (1 + (x - t) ^ 2)) atTop (𝓝 1) := by
    have hfrac : Tendsto
        (fun t : ℝ ↦ 1 + (4 * x * t⁻¹) / ((t⁻¹) ^ 2 + (x * t⁻¹ - 1) ^ 2)) atTop (𝓝 1) := by
      simpa using (hnum.div hden one_ne_zero).const_add 1
    refine hfrac.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h2 : (1 + (x - t) ^ 2 : ℝ) ≠ 0 := by positivity
    have h3 : ((t⁻¹) ^ 2 + (x * t⁻¹ - 1) ^ 2 : ℝ) ≠ 0 := by
      rw [show (t⁻¹) ^ 2 + (x * t⁻¹ - 1) ^ 2 = (1 + (x - t) ^ 2) / t ^ 2 by field_simp [ht.ne']]
      positivity
    field_simp [ht.ne', h2, h3]; ring
  have hl := (Real.continuousAt_log one_ne_zero).tendsto.comp hrat
  rwa [Real.log_one] at hl

private lemma tendsto_arctan_sum_atTop (x : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.arctan (x + t) + Real.arctan (t - x)) atTop (𝓝 Real.pi) := by
  have harc_top : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
    tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop
  have hplus : Tendsto (fun t : ℝ ↦ Real.arctan (x + t)) atTop (𝓝 (Real.pi / 2)) :=
    harc_top.comp (tendsto_atTop_add_const_left atTop x tendsto_id)
  have hminus : Tendsto (fun t : ℝ ↦ Real.arctan (t - x)) atTop (𝓝 (Real.pi / 2)) := by
    rw [show (fun t : ℝ ↦ Real.arctan (t - x)) = fun t ↦ Real.arctan (t + -x) from
      funext fun t ↦ by ring_nf]
    exact harc_top.comp (tendsto_atTop_add_const_right atTop (-x) tendsto_id)
  simpa [add_halves] using hplus.add hminus

private lemma continuous_log_quadRatio (x : ℝ) :
    Continuous (fun t : ℝ ↦ Real.log ((1 + (x + t) ^ 2) / (1 + (x - t) ^ 2))) :=
  Continuous.log (Continuous.div₀ (by fun_prop) (by fun_prop) fun _ ↦ by positivity)
    fun _ ↦ by positivity

private lemma continuous_arctan_sum (x : ℝ) :
    Continuous (fun t : ℝ ↦ Real.arctan (x + t) + Real.arctan (t - x)) :=
  (Real.continuous_arctan.comp (by fun_prop)).add (Real.continuous_arctan.comp (by fun_prop))

private lemma hasDerivAt_arctanKernelAntideriv {x t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (arctanKernelAntideriv x) (secondDiffKernel1D Real.arctan x t) t := by
  unfold arctanKernelAntideriv
  have hquot := ((hasDerivAt_arctanSecondDiff x t).div (hasDerivAt_id' t) ht).neg
  have hlog := (hasDerivAt_log_quadRatio x t).const_mul (1 / (2 * (1 + x ^ 2)))
  have harc := (hasDerivAt_arctan_sum x t).const_mul (x / (1 + x ^ 2))
  convert (hquot.sub hlog).sub harc using 1
  rw [secondDiffKernel1D_def]; unfold arctanSecondDiff; field_simp; ring

private lemma continuousAt_arctanKernelAntideriv_zero (x : ℝ) :
    ContinuousAt (arctanKernelAntideriv x) 0 := by
  unfold arctanKernelAntideriv
  have hd0 : HasDerivAt (arctanSecondDiff x) 0 0 := by simpa using hasDerivAt_arctanSecondDiff x 0
  have h0 : arctanSecondDiff x 0 = 0 := by unfold arctanSecondDiff; simp; ring
  have hslope : ContinuousAt (fun t : ℝ ↦ arctanSecondDiff x t / t) 0 := by
    rw [continuousAt_iff_punctured_nhds]
    have hsl := hd0.tendsto_slope_zero
    simp only [h0, sub_zero, zero_add] at hsl; simpa [div_eq_inv_mul] using hsl
  exact (hslope.neg.sub (continuous_const.mul (continuous_log_quadRatio x)).continuousAt).sub
    (continuous_const.mul (continuous_arctan_sum x)).continuousAt

private lemma tendsto_arctanKernelAntideriv_atTop (x : ℝ) :
    Tendsto (arctanKernelAntideriv x) atTop (𝓝 (-Real.pi * x / (1 + x ^ 2))) := by
  unfold arctanKernelAntideriv
  have harc_top : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
    tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop
  have hplus : Tendsto (fun t : ℝ ↦ Real.arctan (x + t)) atTop (𝓝 (Real.pi / 2)) :=
    harc_top.comp (tendsto_atTop_add_const_left atTop x tendsto_id)
  have hminus' : Tendsto (fun t : ℝ ↦ Real.arctan (x - t)) atTop (𝓝 (-(Real.pi / 2))) := by
    rw [show (fun t : ℝ ↦ Real.arctan (x - t)) = fun t ↦ -Real.arctan (t + -x) from
      funext fun t ↦ by rw [← Real.arctan_neg]; congr 1; ring]
    exact (harc_top.comp (tendsto_atTop_add_const_right atTop (-x) tendsto_id)).neg
  have hdiff : Tendsto (arctanSecondDiff x) atTop (𝓝 (-2 * Real.arctan x)) := by
    unfold arctanSecondDiff
    have hsum := (hplus.add hminus').sub_const (2 * Real.arctan x)
    rwa [show Real.pi / 2 + -(Real.pi / 2) - 2 * Real.arctan x = -2 * Real.arctan x by ring] at hsum
  have hterm1 : Tendsto (fun t : ℝ ↦ -(arctanSecondDiff x t / t)) atTop (𝓝 0) := by
    simpa using (hdiff.div_atTop tendsto_id).neg
  have hlog := (tendsto_log_quadRatio_atTop x).const_mul (1 / (2 * (1 + x ^ 2)))
  rw [mul_zero] at hlog
  convert (hterm1.sub hlog).sub ((tendsto_arctan_sum_atTop x).const_mul (x / (1 + x ^ 2))) using 2
  ring

/-- Integrability of `secondDiffKernel1D Real.arctan x` on `(0, ∞)` for every `x : ℝ`. -/
theorem integrableOn_secondDiffKernel1D_arctan (x : ℝ) :
    IntegrableOn (secondDiffKernel1D Real.arctan x) (Ioi 0) := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → IntegrableOn (secondDiffKernel1D Real.arctan y) (Ioi 0) :=
    fun y hy ↦ integrableOn_Ioi_deriv_of_nonpos
      (continuousAt_arctanKernelAntideriv_zero y).continuousWithinAt
      (fun t ht ↦ hasDerivAt_arctanKernelAntideriv ht.out.ne')
      (fun t _ ↦ secondDiffKernel1D_arctan_nonpos hy t) (tendsto_arctanKernelAntideriv_atTop y)
  rcases le_total 0 x with hx | hx
  · exact hnonneg x hx
  · have heq : secondDiffKernel1D Real.arctan x = fun t ↦ -secondDiffKernel1D Real.arctan (-x) t :=
      funext fun t ↦ by
        have href := secondDiffKernel1D_reflect Real.arctan (-x) t
        rw [neg_neg, show (fun y : ℝ ↦ Real.arctan (-y)) = fun y ↦ -Real.arctan y from
          funext Real.arctan_neg, secondDiffKernel1D_neg] at href; linarith
    rw [heq]; exact (hnonneg (-x) (neg_nonneg.mpr hx)).neg

/-- Exact evaluation of the 1D half-Laplacian on `Real.arctan`:
`halfLaplacian1D Real.arctan x = -π * x / (1 + x ^ 2)` for all `x : ℝ`. -/
theorem halfLaplacian1D_arctan (x : ℝ) :
    halfLaplacian1D Real.arctan x = -Real.pi * x / (1 + x ^ 2) := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → halfLaplacian1D Real.arctan y = -Real.pi * y / (1 + y ^ 2) := by
    intro y hy; rw [halfLaplacian1D_def]
    have h0 : arctanKernelAntideriv y 0 = 0 := by
      unfold arctanKernelAntideriv; simp [Real.arctan_neg]
    have h := integral_Ioi_of_hasDerivAt_of_nonpos
      (continuousAt_arctanKernelAntideriv_zero y).continuousWithinAt
      (fun t ht ↦ hasDerivAt_arctanKernelAntideriv ht.out.ne')
      (fun t _ ↦ secondDiffKernel1D_arctan_nonpos hy t) (tendsto_arctanKernelAntideriv_atTop y)
    rwa [h0, sub_zero] at h
  rcases le_total 0 x with hx | hx
  · exact hnonneg x hx
  · have href := halfLaplacian1D_reflect Real.arctan (-x)
    rw [neg_neg, show (fun y : ℝ ↦ Real.arctan (-y)) = fun y ↦ -Real.arctan y from
      funext Real.arctan_neg, halfLaplacian1D_neg] at href
    rw [show halfLaplacian1D Real.arctan x = -halfLaplacian1D Real.arctan (-x) by linarith,
      hnonneg (-x) (neg_nonneg.mpr hx)]; ring

/-- Exact evaluation of the 1D half-Laplacian on `t ↦ arctan (t / α)` for `α > 0`:
`halfLaplacian1D (fun t ↦ Real.arctan (t / α)) x = -π * x / (α ^ 2 + x ^ 2)`. -/
theorem halfLaplacian1D_arctan_div {α : ℝ} (hα : 0 < α) (x : ℝ) :
    halfLaplacian1D (fun t ↦ Real.arctan (t / α)) x = -Real.pi * x / (α ^ 2 + x ^ 2) := by
  rw [halfLaplacian1D_rescale hα Real.arctan x, halfLaplacian1D_arctan]; field_simp

private lemma secondDiffKernel1D_inv_one_add_sq {x t : ℝ} (ht : t ≠ 0) :
    secondDiffKernel1D (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) x t =
      2 * (3 * x ^ 2 - 1 - t ^ 2) / ((1 + x ^ 2) * (1 + (x + t) ^ 2) * (1 + (x - t) ^ 2)) := by
  rw [secondDiffKernel1D_def]; field_simp; ring

/-- Integrability of `secondDiffKernel1D (fun t ↦ (1 + t ^ 2)⁻¹) x` on `(0, ∞)`. -/
theorem integrableOn_secondDiffKernel1D_inv_one_add_sq (x : ℝ) :
    IntegrableOn (secondDiffKernel1D (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) x) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have hcont : Continuous (fun t : ℝ ↦ 2 * (3 * x ^ 2 - 1 - t ^ 2) /
        ((1 + x ^ 2) * (1 + (x + t) ^ 2) * (1 + (x - t) ^ 2))) :=
      Continuous.div₀ (by fun_prop) (by fun_prop) fun _ ↦ by positivity
    exact (hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
      (fun t ht ↦ (secondDiffKernel1D_inv_one_add_sq ht.1.ne').symm) measurableSet_Ioc
  · have hcont_f : Continuous (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) :=
      Continuous.inv₀ (by fun_prop) fun _ ↦ by positivity
    have hmeas : ContinuousOn (secondDiffKernel1D (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) x) (Ioi 1) :=
      ContinuousOn.div (((hcont_f.comp (by fun_prop)).add (hcont_f.comp (by fun_prop))).sub
        continuous_const).continuousOn (by fun_prop) fun t ht ↦
          (sq_pos_of_pos (zero_lt_one.trans ht)).ne'
    refine ((integrableOn_Ioi_inv_sq zero_lt_one).const_mul 2).mono'
      (hmeas.aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_)
    rw [secondDiffKernel1D_def, Real.norm_eq_abs, abs_div, abs_sq, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hb : ∀ y : ℝ, 0 ≤ (1 + y ^ 2)⁻¹ ∧ (1 + y ^ 2)⁻¹ ≤ 1 := fun y ↦
      ⟨by positivity, inv_le_one_of_one_le₀ (by linarith [sq_nonneg y])⟩
    exact abs_le.mpr ⟨by linarith [(hb (x + t)).1, (hb (x - t)).1, (hb x).2],
      by linarith [(hb (x + t)).2, (hb (x - t)).2, (hb x).1]⟩

/-- Exact evaluation of the 1D half-Laplacian on the Lorentzian profile `t ↦ (1 + t ^ 2)⁻¹`:
`halfLaplacian1D (fun t ↦ (1 + t ^ 2)⁻¹) x = π * (x ^ 2 - 1) / (1 + x ^ 2) ^ 2`. -/
theorem halfLaplacian1D_inv_one_add_sq (x : ℝ) :
    halfLaplacian1D (fun t ↦ (1 + t ^ 2)⁻¹) x = Real.pi * (x ^ 2 - 1) / (1 + x ^ 2) ^ 2 := by
  rw [halfLaplacian1D_def]
  let F : ℝ → ℝ := fun t ↦
    ((x ^ 2 - 1) / (1 + x ^ 2) ^ 2) * (Real.arctan (x + t) + Real.arctan (t - x)) +
      (x / (1 + x ^ 2) ^ 2) * Real.log ((1 + (x + t) ^ 2) / (1 + (x - t) ^ 2))
  have hcont : Continuous F :=
    (continuous_const.mul (continuous_arctan_sum x)).add
      (continuous_const.mul (continuous_log_quadRatio x))
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt F (secondDiffKernel1D (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) x t) t := fun t ht ↦ by
    rw [secondDiffKernel1D_inv_one_add_sq ht.out.ne']
    convert ((hasDerivAt_arctan_sum x t).const_mul ((x ^ 2 - 1) / (1 + x ^ 2) ^ 2)).add
      ((hasDerivAt_log_quadRatio x t).const_mul (x / (1 + x ^ 2) ^ 2)) using 1
    field_simp; ring
  have htend : Tendsto F atTop (𝓝 (Real.pi * (x ^ 2 - 1) / (1 + x ^ 2) ^ 2)) := by
    have hlog := (tendsto_log_quadRatio_atTop x).const_mul (x / (1 + x ^ 2) ^ 2)
    rw [mul_zero] at hlog
    convert ((tendsto_arctan_sum_atTop x).const_mul ((x ^ 2 - 1) / (1 + x ^ 2) ^ 2)).add hlog
      using 2; ring
  have h0 : F 0 = 0 := by simp [F, Real.arctan_neg]
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont.continuousWithinAt hderiv
    (integrableOn_secondDiffKernel1D_inv_one_add_sq x) htend
  rwa [h0, sub_zero] at h

/-- Exact evaluation of the 1D half-Laplacian on `t ↦ α ^ 2 / (α ^ 2 + t ^ 2)` for `α > 0`:
`halfLaplacian1D (fun t ↦ α ^ 2 / (α ^ 2 + t ^ 2)) x =
  π * α * (x ^ 2 - α ^ 2) / (α ^ 2 + x ^ 2) ^ 2`. -/
theorem halfLaplacian1D_rescaled_inv_sq {α : ℝ} (hα : 0 < α) (x : ℝ) :
    halfLaplacian1D (fun t ↦ α ^ 2 / (α ^ 2 + t ^ 2)) x =
      Real.pi * α * (x ^ 2 - α ^ 2) / (α ^ 2 + x ^ 2) ^ 2 := by
  have hfun : (fun t : ℝ ↦ α ^ 2 / (α ^ 2 + t ^ 2)) = fun t ↦ (1 + (t / α) ^ 2)⁻¹ :=
    funext fun t ↦ by field_simp
  rw [hfun, halfLaplacian1D_rescale hα (fun t ↦ (1 + t ^ 2)⁻¹) x, halfLaplacian1D_inv_one_add_sq]
  field_simp

/-! ### $n$-dimensional half-Laplacian and 2D-to-1D slice reduction -/

/-- The `n`-dimensional symmetric second-difference kernel
`(u (x + z) + u (x - z) - 2 * u x) / ‖z‖ ^ (n + 1)` on `ℝⁿ`. -/
def secondDiffKernelND (n : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (u (x + z) + u (x - z) - 2 * u x) / ‖z‖ ^ (n + 1)

theorem secondDiffKernelND_def (n : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x z : EuclideanSpace ℝ (Fin n)) :
    secondDiffKernelND n u x z = (u (x + z) + u (x - z) - 2 * u x) / ‖z‖ ^ (n + 1) := by rfl

/-- The `n`-dimensional unnormalized symmetric second-difference half-Laplacian
`(1 / 2) * ∫ z, (u (x + z) + u (x - z) - 2 * u x) / ‖z‖ ^ (n + 1)` on `ℝⁿ`. -/
def halfLaplacianND (n : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2) * ∫ z : EuclideanSpace ℝ (Fin n),
    (u (x + z) + u (x - z) - 2 * u x) / ‖z‖ ^ (n + 1)

theorem halfLaplacianND_def (n : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    halfLaplacianND n u x =
      (1 / 2) * ∫ z : EuclideanSpace ℝ (Fin n),
        (u (x + z) + u (x - z) - 2 * u x) / ‖z‖ ^ (n + 1) := by rfl

theorem halfLaplacianND_eq_integral_secondDiffKernelND (n : ℕ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    halfLaplacianND n u x =
      (1 / 2) * ∫ z : EuclideanSpace ℝ (Fin n), secondDiffKernelND n u x z := by rfl

/-- The `n`-dimensional decomposed singular-integral half-Laplacian at cutoff radius `ρ`:
`∫ y in ball x ρ, (u y - u x - fderiv ℝ u x (y - x)) / ‖y - x‖ ^ (n + 1) +
  ∫ y in (ball x ρ)ᶜ, (u y - u x) / ‖y - x‖ ^ (n + 1)`. -/
def halfLaplacianDecomp (n : ℕ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∫ y in Metric.ball x ρ, (u y - u x - fderiv ℝ u x (y - x)) / ‖y - x‖ ^ (n + 1)) +
    ∫ y in (Metric.ball x ρ)ᶜ, (u y - u x) / ‖y - x‖ ^ (n + 1)

theorem halfLaplacianDecomp_def (n : ℕ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    halfLaplacianDecomp n ρ u x =
      (∫ y in Metric.ball x ρ, (u y - u x - fderiv ℝ u x (y - x)) / ‖y - x‖ ^ (n + 1)) +
        ∫ y in (Metric.ball x ρ)ᶜ, (u y - u x) / ‖y - x‖ ^ (n + 1) := by rfl

section HalfLaplacianNDAPI

variable (n : ℕ)

@[simp] theorem halfLaplacianND_const (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    halfLaplacianND n (fun _ ↦ c) x = 0 := by
  have h : (fun z : EuclideanSpace ℝ (Fin n) ↦ (c + c - 2 * c) / ‖z‖ ^ (n + 1)) = 0 := by
    ext z; simp only [Pi.zero_apply]; ring
  simp [halfLaplacianND_def, h]

@[simp, grind =] theorem halfLaplacianND_zero (x : EuclideanSpace ℝ (Fin n)) :
    halfLaplacianND n 0 x = 0 := by simp [halfLaplacianND_def]

@[simp] theorem halfLaplacianND_add_const (u : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    halfLaplacianND n (fun y ↦ u y + c) x = halfLaplacianND n u x := by
  simp only [halfLaplacianND_def]; congr 1; exact integral_congr_ae (.of_forall fun _ ↦ by ring)

@[simp] theorem halfLaplacianND_smul (a : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    halfLaplacianND n (fun y ↦ a * u y) x = a * halfLaplacianND n u x := by
  simp only [halfLaplacianND_def]
  rw [show (fun z : EuclideanSpace ℝ (Fin n) ↦
      (a * u (x + z) + a * u (x - z) - 2 * (a * u x)) / ‖z‖ ^ (n + 1)) =
      fun z ↦ a * ((u (x + z) + u (x - z) - 2 * u x) / ‖z‖ ^ (n + 1)) from funext fun _ ↦ by ring,
    integral_const_mul]; ring

@[simp] theorem halfLaplacianND_neg (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    halfLaplacianND n (fun y ↦ -u y) x = -halfLaplacianND n u x := by
  simp only [halfLaplacianND_def]
  rw [show (fun z : EuclideanSpace ℝ (Fin n) ↦
      (-u (x + z) + -u (x - z) - 2 * -u x) / ‖z‖ ^ (n + 1)) =
      fun z ↦ -((u (x + z) + u (x - z) - 2 * u x) / ‖z‖ ^ (n + 1)) from funext fun _ ↦ by ring,
    integral_neg]; ring

@[simp] theorem halfLaplacianND_translate (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (h x : EuclideanSpace ℝ (Fin n)) :
    halfLaplacianND n (fun y ↦ u (y + h)) x = halfLaplacianND n u (x + h) := by
  simp only [halfLaplacianND_def, add_right_comm x _ h, sub_add_eq_add_sub]

@[simp] theorem halfLaplacianDecomp_const (ρ c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    halfLaplacianDecomp n ρ (fun _ ↦ c) x = 0 := by simp [halfLaplacianDecomp_def]

@[simp, grind =] theorem halfLaplacianDecomp_zero (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    halfLaplacianDecomp n ρ 0 x = 0 := by simp [halfLaplacianDecomp_def]

@[simp] theorem halfLaplacianDecomp_add_const (ρ : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    halfLaplacianDecomp n ρ (fun y ↦ u y + c) x = halfLaplacianDecomp n ρ u x := by
  simp only [halfLaplacianDecomp_def, fderiv_add_const, add_sub_add_right_eq_sub]

end HalfLaplacianNDAPI

/-- Additivity of `halfLaplacianND` under integrability of both second-difference kernels. -/
theorem halfLaplacianND_add {n : ℕ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : Integrable (secondDiffKernelND n u x))
    (hv : Integrable (secondDiffKernelND n v x)) :
    halfLaplacianND n (fun y ↦ u y + v y) x = halfLaplacianND n u x + halfLaplacianND n v x := by
  simp only [halfLaplacianND_eq_integral_secondDiffKernelND]
  rw [show secondDiffKernelND n (fun y ↦ u y + v y) x =
      fun z ↦ secondDiffKernelND n u x z + secondDiffKernelND n v x z from
      funext fun _ ↦ by simp only [secondDiffKernelND_def]; ring,
    integral_add hu hv]; ring

/-- Subtractivity of `halfLaplacianND` under integrability of both second-difference kernels. -/
theorem halfLaplacianND_sub {n : ℕ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : Integrable (secondDiffKernelND n u x))
    (hv : Integrable (secondDiffKernelND n v x)) :
    halfLaplacianND n (fun y ↦ u y - v y) x = halfLaplacianND n u x - halfLaplacianND n v x := by
  simp only [halfLaplacianND_eq_integral_secondDiffKernelND]
  rw [show secondDiffKernelND n (fun y ↦ u y - v y) x =
      fun z ↦ secondDiffKernelND n u x z - secondDiffKernelND n v x z from
      funext fun _ ↦ by simp only [secondDiffKernelND_def]; ring,
    integral_sub hu hv]; ring

/-- Global maximum sign for `halfLaplacianND`: `halfLaplacianND n u x₀ ≤ 0`. -/
theorem halfLaplacianND_nonpos_of_isMaxOn (n : ℕ) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hmax : IsMaxOn u univ x₀) :
    halfLaplacianND n u x₀ ≤ 0 := by
  rw [halfLaplacianND_def]
  refine mul_nonpos_of_nonneg_of_nonpos (by norm_num) (integral_nonpos fun z ↦ ?_)
  have h1 : u (x₀ + z) ≤ u x₀ := hmax (mem_univ _)
  have h2 : u (x₀ - z) ≤ u x₀ := hmax (mem_univ _)
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg (norm_nonneg z) _)

/-- Global minimum sign for `halfLaplacianND`: `0 ≤ halfLaplacianND n u x₀`. -/
theorem halfLaplacianND_nonneg_of_isMinOn (n : ℕ) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hmin : IsMinOn u univ x₀) :
    0 ≤ halfLaplacianND n u x₀ := by
  rw [halfLaplacianND_def]
  refine mul_nonneg (by norm_num) (integral_nonneg fun z ↦ ?_)
  have h1 : u x₀ ≤ u (x₀ + z) := hmin (mem_univ _)
  have h2 : u x₀ ≤ u (x₀ - z) := hmin (mem_univ _)
  exact div_nonneg (by linarith) (pow_nonneg (norm_nonneg z) _)

/-- Contact-point monotonicity for `halfLaplacianND`: if `u ≤ v` everywhere and `u x = v x`,
then `halfLaplacianND n u x ≤ halfLaplacianND n v x` under integrability. -/
theorem halfLaplacianND_le_of_le_of_eq {n : ℕ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hle : ∀ y, u y ≤ v y) (heq : u x = v x)
    (hu : Integrable (secondDiffKernelND n u x))
    (hv : Integrable (secondDiffKernelND n v x)) :
    halfLaplacianND n u x ≤ halfLaplacianND n v x := by
  simp only [halfLaplacianND_eq_integral_secondDiffKernelND]
  refine mul_le_mul_of_nonneg_left (integral_mono hu hv fun z ↦ ?_) (by norm_num)
  rw [secondDiffKernelND_def, secondDiffKernelND_def, heq]
  exact div_le_div_of_nonneg_right (by linarith [hle (x + z), hle (x - z)])
    (pow_nonneg (norm_nonneg z) _)

/-- Orthogonal invariance of `halfLaplacianND`: for every linear isometry equivalence
`T : ℝⁿ ≃ₗᵢ[ℝ] ℝⁿ`, `halfLaplacianND n (fun y ↦ u (T y)) x = halfLaplacianND n u (T x)`. -/
theorem halfLaplacianND_comp_linearIsometryEquiv {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    halfLaplacianND n (fun y ↦ u (T y)) x = halfLaplacianND n u (T x) := by
  simp only [halfLaplacianND_eq_integral_secondDiffKernelND]; congr 1
  rw [show secondDiffKernelND n (fun y ↦ u (T y)) x = fun z ↦ secondDiffKernelND n u (T x) (T z)
    from funext fun z ↦ by simp only [secondDiffKernelND_def, map_add, map_sub, T.norm_map]]
  exact T.measurePreserving.integral_comp' (f := T.toHomeomorph.toMeasurableEquiv)
    (secondDiffKernelND n u (T x))

/-- Planar constant-in-`x₂` slice extension `x ↦ g (x 0)` of a 1D function `g : ℝ → ℝ`. -/
def sliceExtension2D (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ := g (x 0)

@[simp, grind =] theorem sliceExtension2D_apply (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    sliceExtension2D g x = g (x 0) := by rfl

/-- Exact vertical-fiber integral `∫ s : ℝ, (1 + s ^ 2) ^ (-(3 / 2 : ℝ)) = 2`. -/
theorem integral_fiber_rpow_neg_three_halves :
    ∫ s : ℝ, (1 + s ^ 2) ^ (-(3 / 2 : ℝ)) = 2 := by
  have hint_fn : Integrable (fun s : ℝ ↦ (1 + s ^ 2) ^ (-(3 / 2 : ℝ))) := by
    simpa [neg_div] using (integrable_rpow_neg_one_add_norm_sq (E := ℝ) (by simp))
  have hderiv : ∀ s : ℝ,
      HasDerivAt (fun t : ℝ ↦ t / Real.sqrt (1 + t ^ 2)) ((1 + s ^ 2) ^ (-(3 / 2 : ℝ))) s := by
    intro s
    have hpos : 0 < 1 + s ^ 2 := by positivity
    have hsq : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr hpos
    have hpoly : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s).const_add 1
    convert (hasDerivAt_id' s).div (hpoly.sqrt hpos.ne') hsq.ne' using 1
    rw [Real.rpow_neg hpos.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add hpos,
      Real.rpow_one, ← Real.sqrt_eq_rpow, Real.sq_sqrt hpos.le]
    field_simp [hpos.ne', hsq.ne']; nlinarith [Real.sq_sqrt hpos.le]
  have htop : Tendsto (fun t : ℝ ↦ t / Real.sqrt (1 + t ^ 2)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ ↦ (t⁻¹) ^ 2 + 1) atTop (𝓝 (0 ^ 2 + 1)) :=
      (tendsto_inv_atTop_zero.pow 2).add tendsto_const_nhds
    refine (by simpa using h1.sqrt.inv₀ (by norm_num) :
      Tendsto (fun t : ℝ ↦ (Real.sqrt ((t⁻¹) ^ 2 + 1))⁻¹) atTop (𝓝 1)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [show 1 + t ^ 2 = t ^ 2 * ((t⁻¹) ^ 2 + 1) by field_simp [ht.ne'],
      Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]; field_simp [ht.ne']
  have hbot : Tendsto (fun t : ℝ ↦ t / Real.sqrt (1 + t ^ 2)) atBot (𝓝 (-1)) :=
    (htop.comp tendsto_neg_atBot_atTop).neg.congr fun t ↦ by
      dsimp only [Function.comp_apply]; rw [neg_sq, neg_div, neg_neg]
  linarith [integral_of_hasDerivAt_of_tendsto hderiv hint_fn hbot htop]

/-- Scaled vertical-fiber reduction of the 2D inverse-cube kernel: for `a ≠ 0`,
`∫ t : ℝ, (a ^ 2 + t ^ 2) ^ (-(3 / 2 : ℝ)) = 2 / a ^ 2`. -/
theorem integral_fiber_add_sq_rpow_neg_three_halves {a : ℝ} (ha : a ≠ 0) :
    ∫ t : ℝ, (a ^ 2 + t ^ 2) ^ (-(3 / 2 : ℝ)) = 2 / a ^ 2 := by
  have ha_abs : 0 < |a| := abs_pos.mpr ha
  have hrew : ∀ t : ℝ, (a ^ 2 + t ^ 2) ^ (-(3 / 2 : ℝ)) =
      (a ^ 2)⁻¹ * (|a|⁻¹ * (1 + (|a|⁻¹ * t) ^ 2) ^ (-(3 / 2 : ℝ))) := fun t ↦ by
    have hfac : a ^ 2 + t ^ 2 = a ^ 2 * (1 + (|a|⁻¹ * t) ^ 2) := by
      rw [mul_pow, inv_pow, sq_abs]; field_simp [ha]
    rw [hfac, Real.mul_rpow (sq_nonneg a) (by positivity),
      show a ^ 2 = |a| ^ (2 : ℝ) by rw [Real.rpow_two, sq_abs], ← Real.rpow_mul ha_abs.le,
      show (2 : ℝ) * -(3 / 2 : ℝ) = -2 + -1 by ring, Real.rpow_add ha_abs,
      Real.rpow_neg ha_abs.le, Real.rpow_two, sq_abs, Real.rpow_neg_one, mul_assoc]
  simp_rw [hrew]
  rw [integral_const_mul, integral_const_mul,
    Measure.integral_comp_mul_left (fun s : ℝ ↦ (1 + s ^ 2) ^ (-(3 / 2 : ℝ))) |a|⁻¹,
    integral_fiber_rpow_neg_three_halves]
  simp only [inv_inv, abs_abs, smul_eq_mul]; field_simp [ha_abs.ne', ha]

/-- Exact 2D-to-1D slice reduction identity for the half-Laplacian: under integrability of the 2D
second-difference kernel of `sliceExtension2D g` at `x`,
`halfLaplacianND 2 (sliceExtension2D g) x = 2 * halfLaplacian1D g (x 0)`. -/
theorem halfLaplacianND_sliceExtension2D {g : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hg : Integrable (secondDiffKernelND 2 (sliceExtension2D g) x)) :
    halfLaplacianND 2 (sliceExtension2D g) x = 2 * halfLaplacian1D g (x 0) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have hcomp_int : Integrable (fun p : ℝ × ℝ ↦
      secondDiffKernelND 2 (sliceExtension2D g) x (e.symm p)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hg
  have hpt : ∀ p : ℝ × ℝ, secondDiffKernelND 2 (sliceExtension2D g) x (e.symm p) =
      (g (x 0 + p.1) + g (x 0 - p.1) - 2 * g (x 0)) * (p.1 ^ 2 + p.2 ^ 2) ^ (-(3 / 2 : ℝ)) := by
    intro p
    have hnn : 0 ≤ p.1 ^ 2 + p.2 ^ 2 := by positivity
    have hnorm : ‖e.symm p‖ = Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [e, MeasurableEquiv.finTwoArrow, Real.norm_eq_abs, sq_abs]
    rw [secondDiffKernelND_def, div_eq_mul_inv, show (‖e.symm p‖ ^ 3)⁻¹ =
      (p.1 ^ 2 + p.2 ^ 2) ^ (-(3 / 2 : ℝ)) by
        rw [hnorm, Real.rpow_neg hnn, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hnn]
        norm_num]
    simp [e, MeasurableEquiv.finTwoArrow, sliceExtension2D_apply]
  have hae_nz : ∀ᵐ z₁ : ℝ ∂volume, z₁ ≠ 0 := by rw [ae_iff]; simp
  have hinner_eq :
      (fun z₁ : ℝ ↦ ∫ z₂ : ℝ, secondDiffKernelND 2 (sliceExtension2D g) x (e.symm (z₁, z₂)))
        =ᵐ[volume] fun z₁ : ℝ ↦ 2 * secondDiffKernel1D g (x 0) z₁ := by
    filter_upwards [hae_nz] with z₁ hz₁
    have hcongr : (∫ z₂ : ℝ, secondDiffKernelND 2 (sliceExtension2D g) x (e.symm (z₁, z₂))) =
        ∫ z₂ : ℝ, (g (x 0 + z₁) + g (x 0 - z₁) - 2 * g (x 0)) *
          (z₁ ^ 2 + z₂ ^ 2) ^ (-(3 / 2 : ℝ)) :=
      integral_congr_ae (.of_forall fun z₂ ↦ hpt (z₁, z₂))
    rw [hcongr, integral_const_mul, integral_fiber_add_sq_rpow_neg_three_halves hz₁,
      secondDiffKernel1D_def]; ring
  have h1d_int : Integrable (secondDiffKernel1D g (x 0)) := by
    have h2 := (hcomp_int.integral_prod_left).congr hinner_eq
    simpa [inv_mul_cancel_left₀ (two_ne_zero : (2 : ℝ) ≠ 0)] using h2.const_mul (2 : ℝ)⁻¹
  rw [halfLaplacianND_eq_integral_secondDiffKernelND,
    ← he.symm.integral_comp' (f := e.symm) (secondDiffKernelND 2 (sliceExtension2D g) x),
    Measure.volume_eq_prod, integral_prod _ hcomp_int, integral_congr_ae hinner_eq,
    integral_const_mul, integral_even_eq_two_mul_Ioi (secondDiffKernel1D_even g (x 0)) h1d_int,
    ← halfLaplacian1D_def]; ring

end FractionalEvolution
