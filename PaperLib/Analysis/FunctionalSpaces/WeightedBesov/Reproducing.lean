/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Distribution.Regularization
import TauCeti.Analysis.Distribution.TestFunction.Convergence
import TauCeti.Analysis.Distribution.TestFunction.Integral

/-!
# Vanishing-moment test functions and Rychkov's local reproducing formula

Vanishing-moment test functions $\mathcal{D}_L$, dyadic rescaling
$\varphi_j(x) = 2^{dj} \varphi(2^j x)$, Rychkov admissible kernels, distributional convolution
with test functions, Rychkov's local reproducing formula, and Taylor decay estimates for
rescaled convolutions on `EuclideanSpace ℝ (Fin d)`.

## Main declarations

* `TestFunction.monomial`, `TestFunction.HasVanishingMoments`: multi-index monomials and the
  vanishing-moment predicate $\mathcal{D}_L$.
* `TestFunction.reflect`, `TestFunction.translate`, `TestFunction.conv`: reflection,
  translation, and convolution of scalar test functions.
* `TestFunction.rescale`, `TestFunction.dyadicRescale`, `TestFunction.halfRescale`:
  $L^1$-normalized dilation, dyadic rescaling $\varphi_j$, and half-rescaling $\varphi_{-1}$.
* `TestFunction.rychkovDiff`, `TestFunction.rychkovBlock`, `TestFunction.IsRychkovKernel`:
  Rychkov difference kernel, dyadic blocks, and admissibility predicate.
* `TestFunction.hasVanishingMoments_sub_conv`, `TestFunction.exists_isRychkovKernel`,
  `TestFunction.tendsto_conv_dyadicRescale`: moment-raising, kernel existence, and LF-topology
  approximate identities.
* `Distribution.testConv`: convolution of a test function with a distribution on $\mathbb{R}^d$.
* `TestFunction.exists_localReproducingFormula`: Rychkov's local reproducing formula.
* `TestFunction.abs_integral_mul_comp_le_of_hasVanishingMoments`,
  `TestFunction.exists_eLpNorm_dyadicRescale_conv_le`,
  `TestFunction.exists_eLpNorm_dyadicRescale_conv_le_pow_L`: vanishing-moment Taylor decay and
  $L^r$ rescaled convolution estimates.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Convolution Distributions ENNReal Pointwise Topology

namespace TestFunction

variable {d : ℕ}

/-! ### Multi-index monomials and vanishing moments -/

/-- Multi-index monomial `∏ i, (x i) ^ (r i)` on `EuclideanSpace ℝ (Fin d)`. -/
def monomial (r : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := ∏ i, (x i) ^ (r i)

theorem monomial_def (r : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    monomial r x = ∏ i, (x i) ^ (r i) := (rfl)

@[simp, grind =]
theorem monomial_zero (x : EuclideanSpace ℝ (Fin d)) : monomial (0 : Fin d → ℕ) x = 1 := by
  simp [monomial_def]

theorem monomial_add (r₁ r₂ : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    monomial (r₁ + r₂) x = monomial r₁ x * monomial r₂ x := by
  simp only [monomial_def, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem monomial_smul (r : Fin d → ℕ) (a : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    monomial r (a • x) = a ^ (∑ i, r i) * monomial r x := by
  simp only [monomial_def, PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]

/-- Every multi-index monomial is continuous on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_monomial (r : Fin d → ℕ) : Continuous (monomial r) := by
  unfold monomial
  exact continuous_finsetProd _ fun i _ ↦ ((EuclideanSpace.proj i).continuous).pow (r i)

private theorem monomial_add_eq_sum (r : Fin d → ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    monomial r (x + y) =
      ∑ α ∈ Fintype.piFinset fun i : Fin d ↦ Finset.range (r i + 1),
        (∏ i, ((r i).choose (α i) : ℝ)) * monomial α x * monomial (r - α) y := by
  rw [monomial_def]
  have hcoord (i : Fin d) : ((x + y) i) ^ (r i) =
      ∑ k ∈ Finset.range (r i + 1), ((r i).choose k : ℝ) * (x i) ^ k * (y i) ^ (r i - k) := by
    rw [PiLp.add_apply, add_pow]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hcoord]; rw [Finset.prod_univ_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by
    simp only [monomial_def, Pi.sub_apply, Finset.prod_mul_distrib]

/-- Predicate asserting that a test function `φ` on `EuclideanSpace ℝ (Fin d)` has vanishing
moments of all multi-index orders `∑ i, r i ≤ L`. -/
def HasVanishingMoments (L : ℕ)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) : Prop :=
  ∀ r : Fin d → ℕ, (∑ i, r i) ≤ L → ∫ x, monomial r x * φ x = 0

@[grind =]
theorem hasVanishingMoments_iff {L : ℕ} {φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)} :
    HasVanishingMoments L φ ↔
      ∀ r : Fin d → ℕ, (∑ i, r i) ≤ L → ∫ x, monomial r x * φ x = 0 := Iff.rfl

private theorem integrable_monomial_mul (r : Fin d → ℕ)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    Integrable (fun x ↦ monomial r x * φ x) volume :=
  ((continuous_monomial r).mul φ.continuous).integrable_of_hasCompactSupport
    φ.hasCompactSupport.mul_left

section VanishingMoments

variable {L L₁ L₂ : ℕ} {φ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)}

/-- Vanishing moments are monotone downward in the order `L`. -/
theorem HasVanishingMoments.mono (hL : L₁ ≤ L₂) (hφ : HasVanishingMoments L₂ φ) :
    HasVanishingMoments L₁ φ := fun r hr ↦ hφ r (hr.trans hL)

@[simp]
theorem HasVanishingMoments.zero (L : ℕ) :
    HasVanishingMoments L (0 : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) := fun _ _ ↦ by simp

/-- Sums of test functions with vanishing moments of order `L` retain vanishing moments. -/
theorem HasVanishingMoments.add (hφ : HasVanishingMoments L φ) (hψ : HasVanishingMoments L ψ) :
    HasVanishingMoments L (φ + ψ) := fun r hr ↦ by
  rw [show (fun x ↦ monomial r x * (φ + ψ) x) =
      fun x ↦ monomial r x * φ x + monomial r x * ψ x by ext x; simp [mul_add],
    integral_add (integrable_monomial_mul r φ) (integrable_monomial_mul r ψ),
    hφ r hr, hψ r hr, add_zero]

/-- Scalar multiples of test functions with vanishing moments retain vanishing moments. -/
theorem HasVanishingMoments.smul (c : ℝ) (hφ : HasVanishingMoments L φ) :
    HasVanishingMoments L (c • φ) := fun r hr ↦ by
  rw [show (fun x ↦ monomial r x * (c • φ) x) = fun x ↦ c * (monomial r x * φ x) by
      ext x; simp [mul_left_comm],
    integral_const_mul, hφ r hr, mul_zero]

/-- Negation preserves vanishing moments. -/
theorem HasVanishingMoments.neg (hφ : HasVanishingMoments L φ) :
    HasVanishingMoments L (-φ) := by simpa only [neg_one_smul] using hφ.smul (-1)

/-- Differences of test functions with vanishing moments retain vanishing moments. -/
theorem HasVanishingMoments.sub (hφ : HasVanishingMoments L φ) (hψ : HasVanishingMoments L ψ) :
    HasVanishingMoments L (φ - ψ) := by rw [sub_eq_add_neg]; exact hφ.add hψ.neg

/-- Finite sums of test functions with vanishing moments retain vanishing moments. -/
theorem HasVanishingMoments.sum {ι : Type*} (s : Finset ι)
    {φ : ι → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)}
    (hφ : ∀ i ∈ s, HasVanishingMoments L (φ i)) : HasVanishingMoments L (∑ i ∈ s, φ i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hφ a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi))

/-- Any test function with vanishing moments of order `L` has integral zero. -/
theorem integral_eq_zero_of_hasVanishingMoments (hφ : HasVanishingMoments L φ) :
    ∫ x, φ x = 0 := by simpa only [monomial_zero, one_mul] using hφ 0 (by simp)

/-- A test function with nonzero integral cannot satisfy `HasVanishingMoments L`. -/
theorem not_hasVanishingMoments_of_integral_ne_zero (hφ : ∫ x, φ x ≠ 0) :
    ¬ HasVanishingMoments L φ := fun h ↦ hφ (integral_eq_zero_of_hasVanishingMoments h)

end VanishingMoments

/-! ### Reflection, translation, and convolution of test functions -/

section Reflect

variable (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ))

/-- Spatial reflection `x ↦ φ (-x)` of a scalar test function on `EuclideanSpace ℝ (Fin d)`. -/
def reflect : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) where
  toFun x := φ (-x)
  contDiff' := φ.contDiff.comp contDiff_neg
  hasCompactSupport' := φ.hasCompactSupport.comp_homeomorph (Homeomorph.neg _)
  tsupport_subset' _ _ := trivial

theorem reflect_def : (reflect φ : EuclideanSpace ℝ (Fin d) → ℝ) = fun x ↦ φ (-x) := (rfl)

@[simp, grind =] theorem reflect_apply (x : EuclideanSpace ℝ (Fin d)) :
    reflect φ x = φ (-x) := (rfl)

@[simp] theorem reflect_reflect : reflect (reflect φ) = φ := by ext x; simp

@[simp] theorem reflect_zero :
    reflect (0 : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) = 0 := by ext x; simp

theorem reflect_sum {ι : Type*} (s : Finset ι)
    (φ : ι → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    reflect (∑ i ∈ s, φ i) = ∑ i ∈ s, reflect (φ i) := by ext x; simp

/-- Reflection preserves the integral of a test function. -/
theorem integral_reflect : ∫ x, reflect φ x = ∫ x, φ x :=
  integral_neg_eq_self (fun x ↦ φ x) volume

/-- Reflection negates the topological support of a test function. -/
theorem tsupport_reflect :
    tsupport (reflect φ : EuclideanSpace ℝ (Fin d) → ℝ) =
      -tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ) := by
  rw [reflect_def]
  exact tsupport_comp_eq_preimage (φ : EuclideanSpace ℝ (Fin d) → ℝ) (Homeomorph.neg _)

end Reflect

section Translate

variable (x : EuclideanSpace ℝ (Fin d)) (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ))

/-- Spatial translation `y ↦ φ (y - x)` of a scalar test function on
`EuclideanSpace ℝ (Fin d)`. -/
def translate : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) :=
  TauCeti.translateTestFunction (h := x) (mapsTo_univ _ _) φ

theorem translate_def : (translate x φ : EuclideanSpace ℝ (Fin d) → ℝ) = fun y ↦ φ (y - x) :=
  funext fun y ↦ TauCeti.translateTestFunction_apply (mapsTo_univ _ _) φ y

@[simp, grind =] theorem translate_apply (y : EuclideanSpace ℝ (Fin d)) :
    translate x φ y = φ (y - x) :=
  TauCeti.translateTestFunction_apply (mapsTo_univ _ _) φ y

@[simp] theorem translate_zero :
    translate x (0 : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) = 0 := by ext y; simp

@[simp] theorem translate_zero_vec : translate 0 φ = φ := by ext y; simp

theorem translate_sum {ι : Type*} (s : Finset ι)
    (φ : ι → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    translate x (∑ i ∈ s, φ i) = ∑ i ∈ s, translate x (φ i) := by ext y; simp

end Translate

section Conv

variable (φ ψ χ φ₁ φ₂ ψ₁ ψ₂ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ))

/-- Convolution `φ ⋆[mul ℝ ℝ, volume] ψ` of two scalar test functions on
`EuclideanSpace ℝ (Fin d)`. -/
def conv : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) where
  toFun := (φ : EuclideanSpace ℝ (Fin d) → ℝ) ⋆[mul ℝ ℝ, volume]
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
  contDiff' := ψ.hasCompactSupport.contDiff_convolution_right (mul ℝ ℝ)
    φ.continuous.locallyIntegrable ψ.contDiff
  hasCompactSupport' := φ.hasCompactSupport.convolution (mul ℝ ℝ) ψ.hasCompactSupport
  tsupport_subset' _ _ := trivial

theorem conv_def : (conv φ ψ : EuclideanSpace ℝ (Fin d) → ℝ) =
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) ⋆[mul ℝ ℝ, volume] (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :=
  (rfl)

@[simp, grind =] theorem conv_apply (x : EuclideanSpace ℝ (Fin d)) :
    conv φ ψ x = ((φ : EuclideanSpace ℝ (Fin d) → ℝ) ⋆[mul ℝ ℝ, volume]
      (ψ : EuclideanSpace ℝ (Fin d) → ℝ)) x := (rfl)

theorem conv_apply_eq_integral (x : EuclideanSpace ℝ (Fin d)) :
    conv φ ψ x = ∫ t, φ t * ψ (x - t) := (rfl)

/-- Convolution of scalar test functions on `EuclideanSpace ℝ (Fin d)` is commutative. -/
theorem conv_comm : conv φ ψ = conv ψ φ := by
  ext x; exact congrFun (convolution_symm (mul ℝ ℝ) (by ext; simp)) x

/-- Convolution of scalar test functions on `EuclideanSpace ℝ (Fin d)` is associative. -/
theorem conv_assoc : conv (conv φ ψ) χ = conv φ (conv ψ χ) := by
  have hassoc := MeasureTheory.convolution_assoc_of_integrable_of_ae_norm_le
    (mul ℝ ℝ) (mul ℝ ℝ) (mul ℝ ℝ) (mul ℝ ℝ) (fun _ _ _ ↦ by simp [mul_assoc])
    (φ.continuous.integrable_of_hasCompactSupport (μ := volume) φ.hasCompactSupport)
    (ψ.continuous.integrable_of_hasCompactSupport (μ := volume) ψ.hasCompactSupport)
    χ.continuous.aestronglyMeasurable
    (ae_of_all _ fun x ↦ (χ : EuclideanSpace ℝ (Fin d) →ᵇ ℝ).norm_coe_le_norm x)
  ext x; exact congrFun hassoc x

@[simp] theorem conv_zero : conv φ 0 = 0 := by ext x; simp

@[simp] theorem zero_conv : conv 0 ψ = 0 := by ext x; simp

/-- Convolution distributes over addition in the right argument. -/
theorem conv_add : conv φ (ψ₁ + ψ₂) = conv φ ψ₁ + conv φ ψ₂ := by
  ext x; simp only [conv_apply, FunLike.coe_add, add_apply]
  exact (ψ₁.hasCompactSupport.convolutionExists_right (mul ℝ ℝ)
    φ.continuous.locallyIntegrable ψ₁.continuous x).distrib_add
    (ψ₂.hasCompactSupport.convolutionExists_right (mul ℝ ℝ)
      φ.continuous.locallyIntegrable ψ₂.continuous x)

/-- Convolution distributes over addition in the left argument. -/
theorem add_conv : conv (φ₁ + φ₂) ψ = conv φ₁ ψ + conv φ₂ ψ := by
  rw [conv_comm, conv_add, conv_comm ψ φ₁, conv_comm ψ φ₂]

/-- Convolution commutes with scalar multiplication in the right argument. -/
theorem conv_smul (c : ℝ) : conv φ (c • ψ) = c • conv φ ψ := by ext x; simp [convolution_smul]

/-- Convolution commutes with scalar multiplication in the left argument. -/
theorem smul_conv (c : ℝ) : conv (c • φ) ψ = c • conv φ ψ := by ext x; simp [smul_convolution]

theorem conv_sub : conv φ (ψ₁ - ψ₂) = conv φ ψ₁ - conv φ ψ₂ := by
  rw [sub_eq_add_neg, conv_add, ← neg_one_smul ℝ ψ₂, conv_smul, neg_one_smul, sub_eq_add_neg]

theorem sub_conv : conv (φ₁ - φ₂) ψ = conv φ₁ ψ - conv φ₂ ψ := by
  rw [conv_comm, conv_sub, conv_comm ψ φ₁, conv_comm ψ φ₂]

theorem conv_sum {ι : Type*} (s : Finset ι)
    (ψ : ι → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    conv φ (∑ i ∈ s, ψ i) = ∑ i ∈ s, conv φ (ψ i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, conv_add, ih, Finset.sum_insert ha]

theorem sum_conv {ι : Type*} (s : Finset ι)
    (φ : ι → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    conv (∑ i ∈ s, φ i) ψ = ∑ i ∈ s, conv (φ i) ψ := by
  rw [conv_comm, conv_sum]; exact Finset.sum_congr rfl fun i _ ↦ conv_comm _ _

/-- The integral of a convolution of test functions equals the product of their integrals. -/
theorem integral_conv : ∫ x, conv φ ψ x = (∫ x, φ x) * (∫ x, ψ x) := by
  simpa only [conv_apply, mul_apply'] using integral_convolution (mul ℝ ℝ)
    (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)
    (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport)

/-- The topological support of `conv φ ψ` is contained in `tsupport φ + tsupport ψ`. -/
theorem tsupport_conv_subset :
    tsupport (conv φ ψ : EuclideanSpace ℝ (Fin d) → ℝ) ⊆
      tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ) +
        tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :=
  closure_minimal ((support_convolution_subset (mul ℝ ℝ)).trans
    (add_subset_add (subset_tsupport _) (subset_tsupport _)))
    (φ.hasCompactSupport.isCompact.add ψ.hasCompactSupport.isCompact).isClosed

/-- Reflection commutes with convolution of test functions. -/
theorem reflect_conv : reflect (conv φ ψ) = conv (reflect φ) (reflect ψ) := by
  ext x; simp only [reflect_apply, conv_apply_eq_integral]
  rw [← integral_neg_eq_self (fun t ↦ φ t * ψ (-x - t)) volume]
  exact integral_congr_ae (ae_of_all _ fun t ↦ by dsimp only; congr 2; abel)

/-- Translating a reflected convolution transfers translation onto one factor. -/
theorem translate_reflect_conv (x : EuclideanSpace ℝ (Fin d)) :
    translate x (reflect (conv φ ψ)) = conv (reflect φ) (translate x (reflect ψ)) := by
  ext z; simp only [translate_apply, reflect_apply, conv_apply_eq_integral]
  rw [← integral_neg_eq_self (fun t ↦ φ t * ψ (-(z - x) - t)) volume]
  exact integral_congr_ae (ae_of_all _ fun t ↦ by dsimp only; congr 2; abel)

private theorem integral_monomial_mul_conv (r : Fin d → ℕ) :
    ∫ z, monomial r z * conv φ ψ z = ∫ x, φ x * ∫ y, monomial r (x + y) * ψ y := by
  have hint : Integrable (Function.uncurry fun z x ↦ monomial r z * (φ x * ψ (z - x)))
      (volume.prod volume) := by
    have hcont : Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        monomial r p.1 * (φ p.2 * ψ (p.1 - p.2)) :=
      ((continuous_monomial r).comp continuous_fst).mul
        ((φ.continuous.comp continuous_snd).mul
          (ψ.continuous.comp (continuous_fst.sub continuous_snd)))
    refine hcont.integrable_of_hasCompactSupport (HasCompactSupport.intro
      ((φ.hasCompactSupport.isCompact.add ψ.hasCompactSupport.isCompact).prod
        φ.hasCompactSupport.isCompact) fun p hp ↦ ?_)
    by_cases hφx : p.2 ∈ tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    · have hψz : p.1 - p.2 ∉ tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℝ) := fun h ↦
        hp ⟨⟨p.2, hφx, p.1 - p.2, h, add_sub_cancel p.2 p.1⟩, hφx⟩
      simp [image_eq_zero_of_notMem_tsupport hψz]
    · simp [image_eq_zero_of_notMem_tsupport hφx]
  calc ∫ z, monomial r z * conv φ ψ z
      = ∫ z, ∫ x, monomial r z * (φ x * ψ (z - x)) :=
        integral_congr_ae (ae_of_all _ fun z ↦ by
          dsimp only; rw [conv_apply_eq_integral, ← integral_const_mul])
    _ = ∫ x, ∫ z, monomial r z * (φ x * ψ (z - x)) := integral_integral_swap hint
    _ = ∫ x, φ x * ∫ y, monomial r (x + y) * ψ y := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [show (fun z ↦ monomial r z * (φ x * ψ (z - x))) =
            fun z ↦ φ x * (monomial r z * ψ (z - x)) by ext z; ring,
          ← integral_add_left_eq_self (fun z ↦ φ x * (monomial r z * ψ (z - x))) x (μ := volume),
          integral_const_mul]
        congr 1; exact integral_congr_ae (ae_of_all _ fun y ↦ by simp)

end Conv

private theorem integral_monomial_add_mul (r : Fin d → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (h : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    ∫ y, monomial r (x + y) * h y =
      ∑ α ∈ Fintype.piFinset fun i : Fin d ↦ Finset.range (r i + 1),
        (∏ i, ((r i).choose (α i) : ℝ)) * monomial α x * ∫ y, monomial (r - α) y * h y := by
  simp_rw [monomial_add_eq_sum, Finset.sum_mul]
  have hterm (α : Fin d → ℕ) :
      (fun y ↦ (∏ i, ((r i).choose (α i) : ℝ)) * monomial α x * monomial (r - α) y * h y) =
        fun y ↦ ((∏ i, ((r i).choose (α i) : ℝ)) * monomial α x) *
          (monomial (r - α) y * h y) := by ext y; ring
  have hint : ∀ α ∈ Fintype.piFinset fun i : Fin d ↦ Finset.range (r i + 1),
      Integrable (fun y ↦ (∏ i, ((r i).choose (α i) : ℝ)) * monomial α x *
        monomial (r - α) y * h y) volume := fun α _ ↦ by
    rw [hterm α]; exact (integrable_monomial_mul _ h).const_mul _
  rw [integral_finsetSum _ hint]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [hterm α, integral_const_mul]

/-- Convolution preserves vanishing moments from the right factor. -/
theorem hasVanishingMoments_conv_right {L : ℕ}
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ))
    {ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)} (hψ : HasVanishingMoments L ψ) :
    HasVanishingMoments L (conv φ ψ) := fun r hr ↦ by
  rw [integral_monomial_mul_conv]
  have hinner (x : EuclideanSpace ℝ (Fin d)) : ∫ y, monomial r (x + y) * ψ y = 0 := by
    rw [integral_monomial_add_mul]
    exact Finset.sum_eq_zero fun α _ ↦ by
      rw [hψ (r - α) ((Finset.sum_le_sum fun i _ ↦ Nat.sub_le (r i) (α i)).trans hr), mul_zero]
  simp [hinner]

/-- Convolution preserves vanishing moments from the left factor. -/
theorem hasVanishingMoments_conv_left {L : ℕ}
    {φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)} (hφ : HasVanishingMoments L φ)
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    HasVanishingMoments L (conv φ ψ) := by
  rw [conv_comm]; exact hasVanishingMoments_conv_right ψ hφ

/-- Convolving a test function `h` whose moments of order `< k` vanish against an integral-one
test function `g` leaves the moments of order `≤ k` unchanged, so `h - conv g h` has vanishing
moments of order `≤ k`. -/
theorem hasVanishingMoments_sub_conv {k : ℕ}
    {g h : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)} (hg : ∫ x, g x = 1)
    (hh : ∀ r : Fin d → ℕ, (∑ i, r i) < k → ∫ x, monomial r x * h x = 0) :
    ∀ r : Fin d → ℕ, (∑ i, r i) ≤ k → ∫ x, monomial r x * (h - conv g h) x = 0 := by
  classical
  intro r hr
  rw [show (fun x ↦ monomial r x * (h - conv g h) x) =
      fun x ↦ monomial r x * h x - monomial r x * conv g h x by ext x; simp [mul_sub],
    integral_sub (integrable_monomial_mul r h) (integrable_monomial_mul r (conv g h)),
    sub_eq_zero, integral_monomial_mul_conv]
  have hinner (x : EuclideanSpace ℝ (Fin d)) :
      ∫ y, monomial r (x + y) * h y = ∫ y, monomial r y * h y := by
    rw [integral_monomial_add_mul, Finset.sum_eq_single (0 : Fin d → ℕ)]
    · simp [show r - (0 : Fin d → ℕ) = r from funext fun i ↦ Nat.sub_zero (r i)]
    · intro α hα hα0
      have hαle : ∀ i, α i ≤ r i := fun i ↦
        Nat.lt_succ_iff.1 (Finset.mem_range.1 ((Fintype.mem_piFinset.1 hα) i))
      have hαex : ∃ i, 0 < α i := by
        by_contra hall; push Not at hall
        exact hα0 (funext fun i ↦ Nat.eq_zero_of_le_zero (hall i))
      obtain ⟨i₀, hi₀⟩ := hαex
      have hlt : (∑ i, (r - α) i) < ∑ i, r i :=
        Finset.sum_lt_sum (fun i _ ↦ Nat.sub_le (r i) (α i))
          ⟨i₀, Finset.mem_univ i₀, Nat.sub_lt (lt_of_lt_of_le hi₀ (hαle i₀)) hi₀⟩
      rw [hh (r - α) (lt_of_lt_of_le hlt hr), mul_zero]
    · exact fun hnot ↦ absurd
        (Fintype.mem_piFinset.2 fun i ↦ Finset.mem_range.2 (Nat.succ_pos _)) hnot
  simp_rw [hinner]; rw [integral_mul_const, hg, one_mul]

/-! ### Rescaling, dyadic rescaling, and Rychkov kernels -/

section Rescale

variable (a : ℝ) (ha : a ≠ 0) (φ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ))

/-- $L^1$-normalized rescaling `x ↦ |a| ^ d * φ (a • x)` of a test function on
`EuclideanSpace ℝ (Fin d)` for `a ≠ 0`. -/
def rescale : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) where
  toFun x := |a| ^ d * φ (a • x)
  contDiff' := contDiff_const.mul (φ.contDiff.comp (contDiff_const_smul a))
  hasCompactSupport' :=
    (φ.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero a ha)).mul_left
  tsupport_subset' _ _ := trivial

theorem rescale_def :
    (rescale a ha φ : EuclideanSpace ℝ (Fin d) → ℝ) = fun x ↦ |a| ^ d * φ (a • x) := (rfl)

@[simp, grind =] theorem rescale_apply (x : EuclideanSpace ℝ (Fin d)) :
    rescale a ha φ x = |a| ^ d * φ (a • x) := (rfl)

theorem rescale_sub : rescale a ha (φ - ψ) = rescale a ha φ - rescale a ha ψ := by
  ext x; simp [mul_sub]

theorem rescale_rescale (b : ℝ) (hb : b ≠ 0) :
    rescale a ha (rescale b hb φ) = rescale (b * a) (mul_ne_zero hb ha) φ := by
  ext x; simp only [rescale_apply, smul_smul, abs_mul, mul_pow]; ring

theorem reflect_rescale : reflect (rescale a ha φ) = rescale a ha (reflect φ) := by
  ext x; simp [smul_neg]

/-- $L^1$-normalized rescaling preserves the integral of a test function. -/
theorem integral_rescale : ∫ x, rescale a ha φ x = ∫ x, φ x := by
  simp only [rescale_apply, integral_const_mul]
  rw [Measure.integral_comp_smul volume (φ : EuclideanSpace ℝ (Fin d) → ℝ) a]
  simp only [finrank_euclideanSpace_fin, smul_eq_mul, abs_inv, abs_pow]
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d (abs_ne_zero.2 ha)), one_mul]

/-- $L^1$-normalized rescaling commutes with convolution of test functions. -/
theorem rescale_conv : rescale a ha (conv φ ψ) = conv (rescale a ha φ) (rescale a ha ψ) := by
  ext x; simp only [rescale_apply, conv_apply_eq_integral]
  rw [show (fun t ↦ (|a| ^ d * φ (a • t)) * (|a| ^ d * ψ (a • (x - t)))) =
      fun t ↦ |a| ^ d * (|a| ^ d * (φ (a • t) * ψ (a • x - a • t))) by ext t; rw [smul_sub]; ring,
    integral_const_mul, integral_const_mul,
    Measure.integral_comp_smul volume (fun u ↦ φ u * ψ (a • x - u)) a]
  simp only [finrank_euclideanSpace_fin, smul_eq_mul, abs_inv, abs_pow]
  rw [← mul_assoc (|a| ^ d) ((|a| ^ d)⁻¹), mul_inv_cancel₀ (pow_ne_zero d (abs_ne_zero.2 ha)),
    one_mul]

/-- Scaling identity for the `Lᵖ` seminorm of a rescaled test function. -/
theorem eLpNorm_rescale (p : ℝ≥0∞) :
    eLpNorm (rescale a ha φ : EuclideanSpace ℝ (Fin d) → ℝ) p volume =
      ENNReal.ofReal ((|a| ^ d) ^ (1 - p.toReal⁻¹)) *
        eLpNorm (φ : EuclideanSpace ℝ (Fin d) → ℝ) p volume := by
  have ha_pos : 0 < |a| ^ d := pow_pos (abs_pos.2 ha) d
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [eLpNorm_exponent_zero (rescale a ha φ).continuous.aestronglyMeasurable,
      eLpNorm_exponent_zero φ.continuous.aestronglyMeasurable, mul_zero]
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    (Homeomorph.smul (Units.mk0 a ha)).toMeasurableEquiv
  have hmap : Measure.map e volume = ENNReal.ofReal ((|a| ^ d)⁻¹) • volume := by
    rw [show (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = fun x ↦ a • x from rfl,
      Measure.map_addHaar_smul volume ha]; simp [abs_inv, abs_pow]
  rw [show (rescale a ha φ : EuclideanSpace ℝ (Fin d) → ℝ) =
      (|a| ^ d) • ((φ : EuclideanSpace ℝ (Fin d) → ℝ) ∘ e) by ext x; simp [e, rescale_apply],
    eLpNorm_const_smul, ← e.measurableEmbedding.eLpNorm_map_measure, hmap,
    eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.2 (inv_pos.2 ha_pos)).ne',
    smul_eq_mul, ← mul_assoc, Real.eNorm_eq_ofReal ha_pos.le, one_div, ENNReal.toReal_inv,
    ENNReal.ofReal_rpow_of_pos (inv_pos.2 ha_pos), ← ENNReal.ofReal_mul ha_pos.le]
  congr 2
  rw [Real.rpow_sub ha_pos, Real.rpow_one, div_eq_mul_inv, Real.inv_rpow ha_pos.le]

end Rescale

theorem rescale_smul (a : ℝ) (ha : a ≠ 0) (c : ℝ)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    rescale a ha (c • φ) = c • rescale a ha φ := by ext x; simp [mul_left_comm]

/-- Rescaling preserves vanishing moments of any order `L`. -/
theorem hasVanishingMoments_rescale {L : ℕ} (a : ℝ) (ha : a ≠ 0)
    {φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)} (hφ : HasVanishingMoments L φ) :
    HasVanishingMoments L (rescale a ha φ) := fun r hr ↦ by
  rw [show (fun x ↦ monomial r x * rescale a ha φ x) =
      fun x ↦ (|a| ^ d * (a⁻¹) ^ (∑ i, r i)) * (monomial r (a • x) * φ (a • x)) by
      ext x
      have hm : monomial r x = (a⁻¹) ^ (∑ i, r i) * monomial r (a • x) := by
        rw [monomial_smul, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha, one_pow, one_mul]
      rw [rescale_apply, hm]; ring,
    integral_const_mul, Measure.integral_comp_smul volume (fun y ↦ monomial r y * φ y) a,
    hφ r hr, smul_zero, mul_zero]

/-- Rescaling by `a ≠ 0` shrinks a closed-ball support bound by `|a|⁻¹`. -/
theorem tsupport_rescale_subset (a : ℝ) (ha : a ≠ 0)
    {φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)} {R : ℝ}
    (hφ : tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ closedBall 0 R) :
    tsupport (rescale a ha φ : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ closedBall 0 (|a|⁻¹ * R) := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
  have hφx : φ (a • x) ≠ 0 := fun h0 ↦ hx (by simp [rescale_apply, h0])
  have hmem := mem_closedBall_zero_iff.1 (hφ (subset_tsupport _ hφx))
  rw [norm_smul, Real.norm_eq_abs] at hmem; rw [mem_closedBall_zero_iff]
  have ha0 : 0 < |a| := abs_pos.2 ha
  calc ‖x‖ = |a|⁻¹ * (|a| * ‖x‖) := by rw [← mul_assoc, inv_mul_cancel₀ ha0.ne', one_mul]
    _ ≤ |a|⁻¹ * R := mul_le_mul_of_nonneg_left hmem (inv_nonneg.2 ha0.le)

section DyadicRescale

variable (j : ℕ) (φ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ))

/-- Dyadic rescaling `x ↦ (2 : ℝ) ^ (d * j) * φ ((2 : ℝ) ^ j • x)` of a test function. -/
def dyadicRescale : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) :=
  rescale ((2 : ℝ) ^ j) (by positivity) φ

theorem dyadicRescale_def : dyadicRescale j φ = rescale ((2 : ℝ) ^ j) (by positivity) φ := (rfl)

@[simp, grind =] theorem dyadicRescale_apply (x : EuclideanSpace ℝ (Fin d)) :
    dyadicRescale j φ x = (2 : ℝ) ^ (d * j) * φ ((2 : ℝ) ^ j • x) := by
  rw [dyadicRescale_def, rescale_apply, abs_of_nonneg (by positivity), ← pow_mul, mul_comm j d]

@[simp] theorem dyadicRescale_zero : dyadicRescale 0 φ = φ := by ext x; simp

theorem dyadicRescale_add (k : ℕ) :
    dyadicRescale (j + k) φ = dyadicRescale j (dyadicRescale k φ) := by
  ext x; simp only [dyadicRescale_apply, smul_smul, ← pow_add, ← mul_assoc]
  congr 1
  · rw [mul_add]
  · rw [add_comm j k]

theorem dyadicRescale_sub : dyadicRescale j (φ - ψ) = dyadicRescale j φ - dyadicRescale j ψ :=
  rescale_sub _ _ φ ψ

/-- Dyadic rescaling preserves the integral of a test function. -/
theorem integral_dyadicRescale : ∫ x, dyadicRescale j φ x = ∫ x, φ x := integral_rescale _ _ φ

/-- Scaling identity for the `Lᵖ` seminorm of a dyadically rescaled test function. -/
theorem eLpNorm_dyadicRescale (p : ℝ≥0∞) :
    eLpNorm (dyadicRescale j φ : EuclideanSpace ℝ (Fin d) → ℝ) p volume =
      ENNReal.ofReal ((2 : ℝ) ^ ((d * j : ℝ) * (1 - p.toReal⁻¹))) *
        eLpNorm (φ : EuclideanSpace ℝ (Fin d) → ℝ) p volume := by
  rw [dyadicRescale_def, eLpNorm_rescale]
  congr 2
  rw [abs_of_nonneg (by positivity), ← pow_mul, mul_comm j d, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity), Nat.cast_mul]

/-- Dyadic rescaling preserves the `L¹` seminorm of a test function. -/
theorem eLpNorm_one_dyadicRescale :
    eLpNorm (dyadicRescale j φ : EuclideanSpace ℝ (Fin d) → ℝ) 1 volume =
      eLpNorm (φ : EuclideanSpace ℝ (Fin d) → ℝ) 1 volume := by rw [eLpNorm_dyadicRescale]; simp

/-- Dyadic rescaling commutes with convolution of test functions. -/
theorem dyadicRescale_conv :
    dyadicRescale j (conv φ ψ) = conv (dyadicRescale j φ) (dyadicRescale j ψ) :=
  rescale_conv _ _ φ ψ

theorem reflect_dyadicRescale : reflect (dyadicRescale j φ) = dyadicRescale j (reflect φ) :=
  reflect_rescale _ _ φ

end DyadicRescale

/-- Dyadic rescaling preserves vanishing moments of any order `L`. -/
theorem hasVanishingMoments_dyadicRescale {L : ℕ} (j : ℕ)
    {φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)} (hφ : HasVanishingMoments L φ) :
    HasVanishingMoments L (dyadicRescale j φ) := hasVanishingMoments_rescale _ _ hφ

/-- Dyadic rescaling by `2^j` shrinks a closed-ball support bound by `2^(-j)`. -/
theorem tsupport_dyadicRescale_subset (j : ℕ)
    {φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)} {R : ℝ}
    (hφ : tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ closedBall 0 R) :
    tsupport (dyadicRescale j φ : EuclideanSpace ℝ (Fin d) → ℝ) ⊆
      closedBall 0 ((2 : ℝ) ^ (-(j : ℤ)) * R) := by
  have h := tsupport_rescale_subset ((2 : ℝ) ^ j) (by positivity) hφ
  rw [abs_of_nonneg (by positivity)] at h
  simpa only [dyadicRescale_def, zpow_neg, zpow_natCast] using h

/-- Dyadic rescaling stays inside any closed ball around `0` containing `tsupport φ`. -/
theorem tsupport_dyadicRescale_subset_closedBall (j : ℕ)
    {φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)} {R : ℝ}
    (hφ : tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ closedBall 0 R) :
    tsupport (dyadicRescale j φ : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ closedBall 0 R := by
  refine (tsupport_dyadicRescale_subset j hφ).trans fun x hx ↦ ?_
  rw [mem_closedBall_zero_iff] at hx ⊢
  have hpow_le : (2 : ℝ) ^ (-(j : ℤ)) ≤ 1 := by
    rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hR : 0 ≤ R := by
    by_contra hlt; push Not at hlt
    exact (norm_nonneg x).not_gt (hx.trans_lt (mul_neg_of_pos_of_neg (by positivity) hlt))
  exact hx.trans (mul_le_of_le_one_left hR hpow_le)

section HalfAndRychkov

variable (φ ψ φ₀ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ))

/-- Half-rescaling `x ↦ (2⁻¹)^d * φ (2⁻¹ • x)` of a test function. -/
def halfRescale : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) :=
  rescale (2 : ℝ)⁻¹ (by positivity) φ

theorem halfRescale_def : halfRescale φ = rescale (2 : ℝ)⁻¹ (by positivity) φ := (rfl)

@[simp, grind =] theorem halfRescale_apply (x : EuclideanSpace ℝ (Fin d)) :
    halfRescale φ x = ((2 : ℝ)⁻¹) ^ d * φ ((2 : ℝ)⁻¹ • x) := by
  rw [halfRescale_def, rescale_apply, abs_of_nonneg (by positivity)]

theorem halfRescale_sub : halfRescale (φ - ψ) = halfRescale φ - halfRescale ψ :=
  rescale_sub _ _ φ ψ

theorem halfRescale_smul (c : ℝ) : halfRescale (c • φ) = c • halfRescale φ :=
  rescale_smul _ _ c φ

theorem halfRescale_conv : halfRescale (conv φ ψ) = conv (halfRescale φ) (halfRescale ψ) :=
  rescale_conv _ _ φ ψ

theorem integral_halfRescale : ∫ x, halfRescale φ x = ∫ x, φ x := integral_rescale _ _ φ

/-- The Rychkov difference kernel `φ₀ - halfRescale φ₀`. -/
def rychkovDiff : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) := φ₀ - halfRescale φ₀

theorem rychkovDiff_def : rychkovDiff φ₀ = φ₀ - halfRescale φ₀ := (rfl)

@[simp, grind =] theorem rychkovDiff_apply (x : EuclideanSpace ℝ (Fin d)) :
    rychkovDiff φ₀ x = φ₀ x - halfRescale φ₀ x := (rfl)

/-- The `j`-th dyadic Rychkov block: `φ₀` for `j = 0`, and `dyadicRescale j (rychkovDiff φ₀)`
for `j ≥ 1`. -/
def rychkovBlock (j : ℕ) : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) :=
  if j = 0 then φ₀ else dyadicRescale j (rychkovDiff φ₀)

theorem rychkovBlock_def (j : ℕ) :
    rychkovBlock φ₀ j = if j = 0 then φ₀ else dyadicRescale j (rychkovDiff φ₀) := (rfl)

@[simp, grind =] theorem rychkovBlock_zero : rychkovBlock φ₀ 0 = φ₀ := by simp [rychkovBlock_def]

@[simp, grind =] theorem rychkovBlock_succ (j : ℕ) :
    rychkovBlock φ₀ (j + 1) = dyadicRescale (j + 1) (rychkovDiff φ₀) := by simp [rychkovBlock_def]

end HalfAndRychkov

/-- Dyadic rescaling at level `j + 1` cancels a `halfRescale` to level `j`. -/
theorem dyadicRescale_succ_halfRescale (j : ℕ)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    dyadicRescale (j + 1) (halfRescale φ) = dyadicRescale j φ := by
  rw [dyadicRescale_def, halfRescale_def, rescale_rescale, dyadicRescale_def]
  congr 1; rw [pow_succ']; field_simp

/-- A test function `φ₀` is a Rychkov admissible kernel of order `L` if it has nonzero integral
and its difference kernel `rychkovDiff φ₀` has vanishing moments up to order `L`. -/
def IsRychkovKernel (L : ℕ) (φ₀ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) : Prop :=
  (∫ x, φ₀ x ≠ 0) ∧ HasVanishingMoments L (rychkovDiff φ₀)

@[simp, grind =]
theorem isRychkovKernel_iff {L : ℕ}
    {φ₀ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)} :
    IsRychkovKernel L φ₀ ↔ (∫ x, φ₀ x ≠ 0) ∧ HasVanishingMoments L (rychkovDiff φ₀) := Iff.rfl

/-- The zero test function is not a Rychkov admissible kernel. -/
theorem not_isRychkovKernel_zero (L : ℕ) :
    ¬ IsRychkovKernel L (0 : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) := by simp

/-! ### Rychkov's algebraic identity and approximate identities -/

private def subConv (g h : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) := h - conv g h

private theorem iterate_subConv_sub (g : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) (n : ℕ)
    (h₁ h₂ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    (subConv g)^[n] (h₁ - h₂) = (subConv g)^[n] h₁ - (subConv g)^[n] h₂ := by
  induction n generalizing h₁ h₂ with
  | zero => rfl
  | succ n ih =>
    have hsub : subConv g (h₁ - h₂) = subConv g h₁ - subConv g h₂ := by
      simp only [subConv, conv_sub]; abel
    simp only [Function.iterate_succ_apply, hsub, ih]

private theorem iterate_subConv_comm (g₁ g₂ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ))
    (n : ℕ) (h : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    (subConv g₁)^[n] (subConv g₂ h) = subConv g₂ ((subConv g₁)^[n] h) := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    have hcomm : subConv g₁ (subConv g₂ h) = subConv g₂ (subConv g₁ h) := by
      simp only [subConv, conv_sub, ← conv_assoc, conv_comm g₁ g₂]; abel
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hcomm, ih]

private theorem iterate_subConv_halfRescale (g h : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ))
    (n : ℕ) : halfRescale ((subConv g)^[n] h) = (subConv (halfRescale g))^[n] (halfRescale h) := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply, ih, subConv, halfRescale_sub, halfRescale_conv]

private theorem abel_sum_fwd {M : Type*} [AddCommGroup M] [Module ℝ M] (f : ℕ → M) (m : ℕ) :
    ∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ) • (f k - f (k + 1)) =
      (∑ k ∈ Finset.range m, f k) - (m : ℝ) • f m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, smul_sub, Nat.cast_succ, add_smul,
      one_smul]; abel

private theorem abel_sum_bwd {M : Type*} [AddCommGroup M] [Module ℝ M] (f : ℕ → M) (m : ℕ) :
    ∑ k ∈ Finset.range m, ((m - k : ℕ) : ℝ) • (f k - f (k + 1)) =
      (m : ℝ) • f 0 - ∑ k ∈ Finset.range m, f (k + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel_left]
    have hcongr : ∑ k ∈ Finset.range m, ((m + 1 - k : ℕ) : ℝ) • (f k - f (k + 1)) =
        (∑ k ∈ Finset.range m, ((m - k : ℕ) : ℝ) • (f k - f (k + 1))) +
        ∑ k ∈ Finset.range m, (f k - f (k + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k < m := Finset.mem_range.1 hk
      rw [show ((m + 1 - k : ℕ) : ℝ) = ((m - k : ℕ) : ℝ) + 1 by
        rw [show m + 1 - k = (m - k) + 1 by omega, Nat.cast_add, Nat.cast_one], add_smul, one_smul]
    rw [hcongr, ih, show ∑ k ∈ Finset.range m, (f k - f (k + 1)) = f 0 - f m by
        simpa using Finset.sum_range_sub' f m,
      Finset.sum_range_succ, Nat.cast_one, one_smul, Nat.cast_succ, add_smul, one_smul]; abel

private theorem subConv_diff_expand (a b : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ))
    {m k : ℕ} (hk : k < m) :
    (subConv a)^[k] ((subConv b)^[m - 1 - k] (a - b)) =
      (subConv a)^[k] ((subConv b)^[m - k] a) -
      (subConv a)^[k + 1] ((subConv b)^[m - (k + 1)] b) := by
  rw [show a - b = subConv b a - subConv a b by simp only [subConv, conv_comm b a]; abel,
    iterate_subConv_sub, iterate_subConv_sub]
  congr 1
  · rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, show m - 1 - k + 1 = m - k by omega]
  · rw [iterate_subConv_comm, ← Function.iterate_succ_apply, Nat.succ_eq_add_one,
      show m - (k + 1) = m - 1 - k by omega]

private theorem sum_subConv_diff (a b : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) (m : ℕ) :
    ∑ k ∈ Finset.range m, (subConv a)^[k] ((subConv b)^[m - 1 - k] (a - b)) =
      ∑ j ∈ Finset.range m, ((subConv a)^[j] a - (subConv b)^[j] b) := by
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ n =>
      let A (k : ℕ) := (subConv a)^[k] ((subConv b)^[n + 1 - k] a)
      let B (k : ℕ) := (subConv a)^[k] ((subConv b)^[n + 1 - k] b)
      have hLHS : ∑ k ∈ Finset.range (n + 2),
            (subConv a)^[k] ((subConv b)^[n + 1 - k] (a - b)) =
          (∑ k ∈ Finset.range (n + 2), A k) - ∑ k ∈ Finset.range (n + 2), B k := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [iterate_subConv_sub, iterate_subConv_sub]
      have hRHS : ∑ k ∈ Finset.range (n + 1),
            (subConv a)^[k] ((subConv b)^[n - k] (a - b)) =
          (∑ k ∈ Finset.range (n + 1), A k) - ∑ k ∈ Finset.range (n + 1), B (k + 1) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k hk ↦ subConv_diff_expand a b (Finset.mem_range.1 hk)
      simp only [Nat.add_sub_cancel] at ih ⊢
      rw [hLHS, Finset.sum_range_succ A (n + 1), Finset.sum_range_succ' B (n + 1),
        Finset.sum_range_succ (fun j ↦ (subConv a)^[j] a - (subConv b)^[j] b) (n + 1),
        ← ih, hRHS, show A (n + 1) = (subConv a)^[n + 1] a by simp [A],
        show B 0 = (subConv b)^[n + 1] b by simp [B]]; abel

private theorem hasVanishingMoments_iterate_subConv {k n : ℕ}
    {g h : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)} (hg : ∫ x, g x = 1)
    (hh : ∀ r : Fin d → ℕ, (∑ i, r i) < k → ∫ x, monomial r x * h x = 0) :
    ∀ r : Fin d → ℕ, (∑ i, r i) < k + n →
      ∫ x, monomial r x * ((subConv g)^[n] h) x = 0 := by
  induction n with
  | zero => simpa using hh
  | succ n ih =>
    intro r hr; rw [Function.iterate_succ_apply']
    exact hasVanishingMoments_sub_conv hg ih r (Nat.lt_succ_iff.1 hr)

private theorem exists_rychkov_duals (L : ℕ)
    {φ₀ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)} (hφ₀ : ∫ x, φ₀ x ≠ 0) :
    ∃ ψ₀ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ),
      HasVanishingMoments L ψ ∧
      ∫ x, conv φ₀ ψ₀ x = 1 ∧
      conv φ₀ ψ₀ - halfRescale (conv φ₀ ψ₀) = conv (rychkovDiff φ₀) ψ := by
  set c : ℝ := (∫ x, φ₀ x)⁻¹
  set a : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) := c • φ₀
  set b : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) := halfRescale a
  have ha : ∫ x, a x = 1 := by
    change ∫ x, c * φ₀ x = 1; rw [integral_const_mul]; exact inv_mul_cancel₀ hφ₀
  have hb : ∫ x, b x = 1 := by rw [integral_halfRescale, ha]
  set m : ℕ := L + 2
  let ψ₀ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) :=
    c • ∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ) • (subConv a)^[k] a
  let ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) :=
    c • ∑ k ∈ Finset.range m,
      (((m - k : ℕ) : ℝ) • ((subConv a)^[k] ((subConv b)^[L + 1 - k] b)) +
        ((k + 1 : ℕ) : ℝ) • ((subConv a)^[k] ((subConv b)^[L + 1 - k] a)))
  have hvm (h : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) (k : ℕ) (hk : k ∈ Finset.range m) :
      HasVanishingMoments L ((subConv a)^[k] ((subConv b)^[L + 1 - k] h)) := by
    have hkle : k ≤ L + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hab := hasVanishingMoments_iterate_subConv (n := k) ha
      (hasVanishingMoments_iterate_subConv (n := L + 1 - k) hb
        (fun _ h0 ↦ absurd h0 (Nat.not_lt_zero _)) (h := h))
    rw [show 0 + (L + 1 - k) + k = L + 1 by omega] at hab
    exact fun r hr ↦ hab r (Nat.lt_succ_of_le hr)
  have hψ_vm : HasVanishingMoments L ψ :=
    HasVanishingMoments.smul c (HasVanishingMoments.sum _ fun k hk ↦
      (HasVanishingMoments.smul _ (hvm b k hk)).add (HasVanishingMoments.smul _ (hvm a k hk)))
  have hΦ₀_eq : conv φ₀ ψ₀ =
      (∑ k ∈ Finset.range m, (subConv a)^[k] a) - (m : ℝ) • (subConv a)^[m] a := by
    rw [show conv φ₀ ψ₀ = conv a (∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ) • (subConv a)^[k] a) by
        simp only [ψ₀, a, conv_smul, smul_conv], conv_sum]
    have hterm (k : ℕ) : conv a (((k + 1 : ℕ) : ℝ) • (subConv a)^[k] a) =
        ((k + 1 : ℕ) : ℝ) • ((subConv a)^[k] a - (subConv a)^[k + 1] a) := by
      rw [conv_smul, Function.iterate_succ_apply']; congr 1; simp only [subConv]; abel
    simp_rw [hterm]; exact abel_sum_fwd (fun k ↦ (subConv a)^[k] a) m
  have hΦ₀_int : ∫ x, conv φ₀ ψ₀ x = 1 := by
    have hint_iter (k : ℕ) (hk : 0 < k) : ∫ x, ((subConv a)^[k] a) x = 0 := by
      simpa using hasVanishingMoments_iterate_subConv (n := k) ha
        (fun _ h0 ↦ absurd h0 (Nat.not_lt_zero _)) (h := a) 0 (by simpa using hk)
    have hi (ψ' : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
        Integrable (ψ' : EuclideanSpace ℝ (Fin d) → ℝ) volume :=
      ψ'.continuous.integrable_of_hasCompactSupport ψ'.hasCompactSupport
    rw [show (fun x ↦ conv φ₀ ψ₀ x) = fun x ↦
        (∑ k ∈ Finset.range m, ((subConv a)^[k] a) x) - (m : ℝ) * ((subConv a)^[m] a) x by
        ext x; rw [hΦ₀_eq]; simp,
      integral_sub (integrable_finsetSum _ fun k _ ↦ hi _) ((hi _).const_mul _),
      integral_finsetSum _ fun k _ ↦ hi _, integral_const_mul, hint_iter m (by omega),
      mul_zero, sub_zero, Finset.sum_eq_single 0]
    · simpa using ha
    · exact fun k _ hk0 ↦ hint_iter k (Nat.pos_of_ne_zero hk0)
    · exact fun h0 ↦ absurd (Finset.mem_range.2 (by omega)) h0
  have hdiff : conv φ₀ ψ₀ - halfRescale (conv φ₀ ψ₀) = conv (rychkovDiff φ₀) ψ := by
    have hhalf_eq : halfRescale (conv φ₀ ψ₀) =
        (∑ k ∈ Finset.range m, (subConv b)^[k] b) - (m : ℝ) • (subConv b)^[m] b := by
      rw [hΦ₀_eq, halfRescale_sub, halfRescale_smul, iterate_subConv_halfRescale]
      congr 1; ext x; simp only [halfRescale_apply, sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [← halfRescale_apply, iterate_subConv_halfRescale]
    let B (k : ℕ) := (subConv a)^[k] ((subConv b)^[m - k] b)
    let A (k : ℕ) := (subConv a)^[k] ((subConv b)^[m - k] a)
    have hstep (h : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) (k : ℕ)
        (hk : k ∈ Finset.range m) :
        conv (a - b) ((subConv a)^[k] ((subConv b)^[L + 1 - k] h)) =
          (subConv a)^[k] ((subConv b)^[m - k] h) -
          (subConv a)^[k + 1] ((subConv b)^[m - (k + 1)] h) := by
      have hk' : k ≤ L + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      rw [show conv (a - b) ((subConv a)^[k] ((subConv b)^[L + 1 - k] h)) =
          subConv b ((subConv a)^[k] ((subConv b)^[L + 1 - k] h)) -
          subConv a ((subConv a)^[k] ((subConv b)^[L + 1 - k] h)) by
        simp only [subConv, sub_conv]; abel,
        ← iterate_subConv_comm, ← Function.iterate_succ_apply' (subConv b), Nat.succ_eq_add_one,
        show L + 1 - k + 1 = m - k by omega, ← Function.iterate_succ_apply' (subConv a),
        Nat.succ_eq_add_one, show m - (k + 1) = L + 1 - k by omega]
    rw [show conv (rychkovDiff φ₀) ψ = conv (a - b) (∑ k ∈ Finset.range m,
          (((m - k : ℕ) : ℝ) • ((subConv a)^[k] ((subConv b)^[L + 1 - k] b)) +
            ((k + 1 : ℕ) : ℝ) • ((subConv a)^[k] ((subConv b)^[L + 1 - k] a)))) by
        rw [show a - b = c • rychkovDiff φ₀ by
          simp only [a, b, rychkovDiff_def, smul_sub, halfRescale_smul], smul_conv, conv_smul],
      conv_sum, Finset.sum_congr rfl fun k hk ↦ by
        rw [conv_add, conv_smul, conv_smul, hstep b k hk, hstep a k hk],
      Finset.sum_add_distrib, abel_sum_bwd B m, abel_sum_fwd A m, hhalf_eq, hΦ₀_eq,
      show B 0 = (subConv b)^[m] b by simp [B], show A m = (subConv a)^[m] a by simp [A]]
    have hdiff_sum : (∑ k ∈ Finset.range m, A k) - ∑ k ∈ Finset.range m, B (k + 1) =
        (∑ k ∈ Finset.range m, (subConv a)^[k] a) - ∑ k ∈ Finset.range m, (subConv b)^[k] b := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← sum_subConv_diff a b m]
      exact Finset.sum_congr rfl fun k hk ↦ (subConv_diff_expand a b (Finset.mem_range.1 hk)).symm
    calc (∑ k ∈ Finset.range m, (subConv a)^[k] a) - (m : ℝ) • (subConv a)^[m] a -
          ((∑ k ∈ Finset.range m, (subConv b)^[k] b) - (m : ℝ) • (subConv b)^[m] b)
        = ((∑ k ∈ Finset.range m, (subConv a)^[k] a) - ∑ k ∈ Finset.range m, (subConv b)^[k] b) +
          ((m : ℝ) • (subConv b)^[m] b - (m : ℝ) • (subConv a)^[m] a) := by abel
      _ = ((∑ k ∈ Finset.range m, A k) - ∑ k ∈ Finset.range m, B (k + 1)) +
          ((m : ℝ) • (subConv b)^[m] b - (m : ℝ) • (subConv a)^[m] a) := by rw [← hdiff_sum]
      _ = _ := by abel
  exact ⟨ψ₀, ψ, hψ_vm, hΦ₀_int, hdiff⟩

private theorem integral_comp_two_pow_smul (N : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    (2 : ℝ) ^ (d * N) * ∫ y, f ((2 : ℝ) ^ N • y) = ∫ y, f y := by
  rw [Measure.integral_comp_smul volume f ((2 : ℝ) ^ N)]
  simp only [finrank_euclideanSpace_fin, smul_eq_mul, abs_inv, abs_pow, abs_two, ← pow_mul,
    mul_comm N d]
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- Existence of a Rychkov admissible kernel of any vanishing-moment order `L` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem exists_isRychkovKernel (d L : ℕ) :
    ∃ φ₀ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ), IsRychkovKernel L φ₀ := by
  obtain ⟨g, -, -, hg1⟩ := TestFunction.exists_nonneg_integral_eq_one
    (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) (μ := volume) isOpen_univ
    ⟨0, mem_univ 0⟩ subset_rfl
  obtain ⟨ψ₀, ψ, hψ, hΦ1, hdiff⟩ := exists_rychkov_duals L (by rw [hg1]; exact one_ne_zero)
  exact ⟨conv g ψ₀, by rw [hΦ1]; exact one_ne_zero,
    by rw [rychkovDiff_def, hdiff]; exact hasVanishingMoments_conv_right (rychkovDiff g) hψ⟩

/-- Existence of a test function on `EuclideanSpace ℝ (Fin d)` failing `HasVanishingMoments L`. -/
theorem exists_not_hasVanishingMoments (d L : ℕ) :
    ∃ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ), ¬ HasVanishingMoments L φ := by
  obtain ⟨g, -, -, hg1⟩ := TestFunction.exists_nonneg_integral_eq_one
    (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) (μ := volume) isOpen_univ
    ⟨0, mem_univ 0⟩ subset_rfl
  exact ⟨g, not_hasVanishingMoments_of_integral_ne_zero (by rw [hg1]; exact one_ne_zero)⟩

/-- **Approximate identity convergence in $\mathcal{D}(\mathbb{R}^d)$.** If `Φ₀` is a test
function with `∫ x, Φ₀ x = 1`, then `conv (dyadicRescale N Φ₀) χ → χ` in the LF topology as
`N → ∞` for every test function `χ`. -/
theorem tendsto_conv_dyadicRescale
    {Φ₀ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)} (hΦ₀ : ∫ x, Φ₀ x = 1)
    (χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    Tendsto (fun N ↦ conv (dyadicRescale N Φ₀) χ) atTop (𝓝 χ) := by
  obtain ⟨R₀, hR₀⟩ := Φ₀.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  set R : ℝ := max R₀ 0
  have hΦ₀R : tsupport (Φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ closedBall 0 R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left R₀ 0))
  refine tendsto_of_tendstoUniformly_iteratedFDeriv
    ((isCompact_closedBall 0 R).add χ.hasCompactSupport.isCompact) (subset_univ _)
    (fun N ↦ (tsupport_conv_subset _ _).trans
      (add_subset_add (tsupport_dyadicRescale_subset_closedBall N hΦ₀R) Subset.rfl))
    fun k _ ↦ ?_
  set G := iteratedFDeriv ℝ k (χ : EuclideanSpace ℝ (Fin d) → ℝ)
  have hG_cont : Continuous G := χ.contDiff.continuous_iteratedFDeriv (by simp)
  have hD (N : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
      iteratedFDeriv ℝ k (conv (dyadicRescale N Φ₀) χ : EuclideanSpace ℝ (Fin d) → ℝ) x =
        ∫ y, dyadicRescale N Φ₀ y • G (x - y) := by
    rw [conv_def, χ.hasCompactSupport.iteratedFDeriv_convolution_right (n := k) (L := mul ℝ ℝ)
      (μ := volume) (dyadicRescale N Φ₀).continuous.locallyIntegrable χ.contDiff
      (by exact_mod_cast le_top), convolution_def]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by ext m; simp [G])
  set I : ℝ := ∫ y, |Φ₀ y|
  have hI_nonneg : 0 ≤ I := integral_nonneg fun y ↦ abs_nonneg _
  have hI_eq (N : ℕ) : ∫ y, |dyadicRescale N Φ₀ y| = I := by
    rw [show (fun y ↦ |dyadicRescale N Φ₀ y|) =
        fun y ↦ (2 : ℝ) ^ (d * N) * |Φ₀ ((2 : ℝ) ^ N • y)| by
      ext y; rw [dyadicRescale_apply, abs_mul, abs_of_nonneg (by positivity)],
      integral_const_mul, integral_comp_two_pow_smul N (fun y ↦ |Φ₀ y|)]
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  obtain ⟨δ, hδ, hδG⟩ := Metric.uniformContinuous_iff.1
    ((χ.hasCompactSupport.iteratedFDeriv k).uniformContinuous_of_continuous hG_cont)
    (ε / (I + 1)) (div_pos hε (by linarith))
  have htend : Tendsto (fun N : ℕ ↦ ((2 : ℝ)⁻¹) ^ N * R) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const R
  filter_upwards [htend.eventually (gt_mem_nhds hδ)] with N hN x
  rw [dist_comm, dist_eq_norm, hD N x]
  have hint1 : Integrable (fun y ↦ dyadicRescale N Φ₀ y • G (x - y)) volume :=
    ((dyadicRescale N Φ₀).continuous.smul
      (hG_cont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (dyadicRescale N Φ₀).hasCompactSupport.smul_right
  have hint2 : Integrable (fun y ↦ dyadicRescale N Φ₀ y • G x) volume :=
    ((dyadicRescale N Φ₀).continuous.integrable_of_hasCompactSupport
      (dyadicRescale N Φ₀).hasCompactSupport).smul_const (G x)
  have hint_abs : Integrable (fun y ↦ |dyadicRescale N Φ₀ y| * (ε / (I + 1))) volume :=
    ((dyadicRescale N Φ₀).continuous.abs.integrable_of_hasCompactSupport
      (dyadicRescale N Φ₀).hasCompactSupport.norm).mul_const _
  calc ‖(∫ y, dyadicRescale N Φ₀ y • G (x - y)) - G x‖
      = ‖∫ y, dyadicRescale N Φ₀ y • (G (x - y) - G x)‖ := by
        conv_lhs => rw [show G x = ∫ y, dyadicRescale N Φ₀ y • G x by
          rw [integral_smul_const, integral_dyadicRescale, hΦ₀, one_smul]]
        rw [← integral_sub hint1 hint2]
        congr 1; exact integral_congr_ae (ae_of_all _ fun y ↦ (smul_sub _ _ _).symm)
    _ ≤ ∫ y, |dyadicRescale N Φ₀ y| * (ε / (I + 1)) := by
        refine norm_integral_le_of_norm_le hint_abs (ae_of_all _ fun y ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs]
        by_cases hy : y ∈ tsupport (dyadicRescale N Φ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
        · have hyR : ‖y‖ ≤ ((2 : ℝ)⁻¹) ^ N * R := by
            have hm := tsupport_dyadicRescale_subset N hΦ₀R hy
            rwa [mem_closedBall_zero_iff, zpow_neg, zpow_natCast, ← inv_pow] at hm
          have hdist : dist (x - y) x < δ := by
            rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hyR.trans_lt hN
          exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact (hδG hdist).le)
            (abs_nonneg _)
        · simp [image_eq_zero_of_notMem_tsupport hy]
    _ = I * (ε / (I + 1)) := by rw [integral_mul_const, hI_eq N]
    _ < ε := by
        calc I * (ε / (I + 1)) = (I / (I + 1)) * ε := by ring
          _ < 1 * ε := mul_lt_mul_of_pos_right ((div_lt_one (by linarith)).2 (by linarith)) hε
          _ = ε := one_mul ε

end TestFunction

/-! ### Convolution of test functions with distributions -/

namespace Distribution

section TestConv

variable {d : ℕ} (φ ψ χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ))
  (f g : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ))

/-- Convolution of a test function `φ` with a distribution `f` on `EuclideanSpace ℝ (Fin d)`,
defined pointwise by `x ↦ f (y ↦ φ (x - y)) = f (translate x (reflect φ))`. -/
def testConv (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f (TestFunction.translate x (TestFunction.reflect φ))

theorem testConv_def :
    testConv φ f = fun x ↦ f (TestFunction.translate x (TestFunction.reflect φ)) := (rfl)

@[simp, grind =] theorem testConv_apply (x : EuclideanSpace ℝ (Fin d)) :
    testConv φ f x = f (TestFunction.translate x (TestFunction.reflect φ)) := (rfl)

private theorem testConv_eq_translatePairing :
    testConv φ f = f.translatePairing (TestFunction.reflect φ) := by
  ext x
  exact (translatePairing_eq f (ρ := TestFunction.reflect φ)
    (φ := TestFunction.translate x (TestFunction.reflect φ))
    fun y ↦ TestFunction.translate_apply x (TestFunction.reflect φ) y).symm

@[simp] theorem testConv_zero :
    testConv φ (0 : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) = 0 := by ext x; simp

theorem testConv_add : testConv φ (f + g) = testConv φ f + testConv φ g := by ext x; simp

theorem testConv_sub : testConv φ (f - g) = testConv φ f - testConv φ g := by ext x; simp

theorem testConv_smul (c : ℝ) : testConv φ (c • f) = c • testConv φ f := by ext x; simp

theorem sum_testConv {ι : Type*} (s : Finset ι)
    (φ : ι → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    testConv (∑ i ∈ s, φ i) f = ∑ i ∈ s, testConv (φ i) f := by
  ext x; simp [TestFunction.reflect_sum, TestFunction.translate_sum, map_sum]

/-- For a locally integrable function `g`, `testConv φ (ofFun ⊤ g volume ⊤)` agrees with
the classical convolution `φ ⋆[mul ℝ ℝ, volume] g`. -/
theorem testConv_ofFun {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : LocallyIntegrable g volume) :
    testConv φ (ofFun (⊤ : Opens (EuclideanSpace ℝ (Fin d))) g volume ⊤) =
      (φ : EuclideanSpace ℝ (Fin d) → ℝ) ⋆[mul ℝ ℝ, volume] g := by
  ext x
  rw [testConv_apply, ofFun_apply (hg.locallyIntegrableOn _), convolution_mul_swap]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [neg_sub])

/-- The convolution of a distribution with a test function is continuous (in fact smooth). -/
theorem continuous_testConv : Continuous (testConv φ f) := by
  rw [testConv_eq_translatePairing]
  have hcd := f.contDiffOn_translatePairing (TestFunction.reflect φ)
  rw [show {x : EuclideanSpace ℝ (Fin d) | MapsTo (· + x)
      (tsupport (TestFunction.reflect φ : EuclideanSpace ℝ (Fin d) → ℝ))
      (⊤ : Opens (EuclideanSpace ℝ (Fin d)))} = univ from
    eq_univ_of_forall fun _ _ _ ↦ trivial, contDiffOn_univ] at hcd
  exact hcd.continuous

/-- The convolution of a distribution with a test function is locally integrable. -/
theorem locallyIntegrable_testConv : LocallyIntegrable (testConv φ f) volume :=
  (continuous_testConv φ f).locallyIntegrable

/-- Pairing `testConv φ f` against a test function `χ` transfers `φ` onto `χ` as
`f (conv (reflect φ) χ)`. -/
theorem ofFun_testConv_apply :
    ∫ x, testConv φ f x * χ x = f (TestFunction.conv (TestFunction.reflect φ) χ) := by
  have hconv : (TestFunction.conv (TestFunction.reflect φ) χ :
      EuclideanSpace ℝ (Fin d) → ℝ) =
      (χ : EuclideanSpace ℝ (Fin d) → ℝ) ⋆[lsmul ℝ ℝ, volume]
        (TestFunction.reflect φ : EuclideanSpace ℝ (Fin d) → ℝ) := by
    rw [TestFunction.conv_comm, TestFunction.conv_def]; ext x; simp [convolution_def]
  rw [Distribution.apply_eq_integral_smul_translatePairing f (TestFunction.reflect φ)
    (χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport) χ.hasCompactSupport
    (fun _ _ _ _ ↦ trivial) hconv, testConv_eq_translatePairing]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [mul_comm])

/-- Associativity of convolution between two test functions and a distribution:
`(ψ ⋆ testConv φ f) x = testConv (conv ψ φ) f x`. -/
theorem testConv_conv (x : EuclideanSpace ℝ (Fin d)) :
    ((ψ : EuclideanSpace ℝ (Fin d) → ℝ) ⋆[mul ℝ ℝ, volume] testConv φ f) x =
      testConv (TestFunction.conv ψ φ) f x := by
  rw [convolution_mul_swap,
    show (fun t ↦ ψ (x - t) * testConv φ f t) =
      fun t ↦ testConv φ f t * (TestFunction.translate x (TestFunction.reflect ψ)) t by
      ext t; simp [neg_sub, mul_comm],
    ofFun_testConv_apply, ← TestFunction.translate_reflect_conv, TestFunction.conv_comm]; rfl

end TestConv

end Distribution

/-! ### Rychkov's local reproducing formula -/

namespace TestFunction

variable {d : ℕ}

/-- **Rychkov's local reproducing formula.** Given any test function `φ₀` on
`EuclideanSpace ℝ (Fin d)` with nonzero integral and any moment order `L`, there exist test
functions `ψ₀, ψ` such that `ψ` has vanishing moments up to order `L`, the dyadic blocks
`ψBlock j` satisfy the exact telescoping identity
`∑ j ∈ range (N + 1), conv (rychkovBlock φ₀ j) (ψBlock j) = dyadicRescale N (conv φ₀ ψ₀)` with
`∫ conv φ₀ ψ₀ = 1`, and both the distributional pairing and the pointwise regularized series
converge for every distribution `f`. -/
theorem exists_localReproducingFormula (L : ℕ)
    {φ₀ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)} (hφ₀ : ∫ x, φ₀ x ≠ 0) :
    ∃ ψ₀ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ),
      let ψBlock : ℕ → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) :=
        fun j ↦ if j = 0 then ψ₀ else dyadicRescale j ψ
      HasVanishingMoments L ψ ∧
      ∫ x, conv φ₀ ψ₀ x = 1 ∧
      (∀ N, ∑ j ∈ Finset.range (N + 1), conv (rychkovBlock φ₀ j) (ψBlock j) =
        dyadicRescale N (conv φ₀ ψ₀)) ∧
      (∀ (f : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ))
        (χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)),
        Tendsto (fun N ↦ ∑ j ∈ Finset.range (N + 1),
          ∫ x, Distribution.testConv (conv (rychkovBlock φ₀ j) (ψBlock j)) f x * χ x)
          atTop (𝓝 (f χ))) ∧
      (∀ (f : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ))
        (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ))
        (x : EuclideanSpace ℝ (Fin d)),
        Tendsto (fun N ↦ ∑ j ∈ Finset.range (N + 1),
          ((conv η (ψBlock j) : EuclideanSpace ℝ (Fin d) → ℝ) ⋆[mul ℝ ℝ, volume]
            Distribution.testConv (rychkovBlock φ₀ j) f) x)
          atTop (𝓝 (Distribution.testConv η f x))) := by
  obtain ⟨ψ₀, ψ, hψ_vm, hΦ₀_int, hdiff⟩ := exists_rychkov_duals L hφ₀
  let ψBlock : ℕ → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) :=
    fun j ↦ if j = 0 then ψ₀ else dyadicRescale j ψ
  have htelesc (N : ℕ) :
      ∑ j ∈ Finset.range (N + 1), conv (rychkovBlock φ₀ j) (ψBlock j) =
        dyadicRescale N (conv φ₀ ψ₀) := by
    induction N with
    | zero => simp [ψBlock]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, rychkovBlock_succ]
      simp only [ψBlock, Nat.succ_ne_zero, ↓reduceIte]
      rw [← dyadicRescale_conv, ← hdiff, dyadicRescale_sub, dyadicRescale_succ_halfRescale,
        add_sub_cancel]
  have href_int : ∫ x, reflect (conv φ₀ ψ₀) x = 1 := by rw [integral_reflect, hΦ₀_int]
  refine ⟨ψ₀, ψ, hψ_vm, hΦ₀_int, htelesc, fun f χ ↦ ?_, fun f η x ↦ ?_⟩
  · have hsum_eq :
        (fun N ↦ ∑ j ∈ Finset.range (N + 1),
          ∫ x, Distribution.testConv (conv (rychkovBlock φ₀ j) (ψBlock j)) f x * χ x) =
          fun N ↦ f (conv (dyadicRescale N (reflect (conv φ₀ ψ₀))) χ) := funext fun N ↦ by
      simp_rw [Distribution.ofFun_testConv_apply]
      rw [← map_sum, ← sum_conv, ← reflect_sum, htelesc N, reflect_dyadicRescale]
    change Tendsto (fun N ↦ ∑ j ∈ Finset.range (N + 1),
      ∫ x, Distribution.testConv (conv (rychkovBlock φ₀ j) (ψBlock j)) f x * χ x) atTop (𝓝 (f χ))
    rw [hsum_eq]; exact (f.continuous.tendsto χ).comp (tendsto_conv_dyadicRescale href_int χ)
  · have hsum_eq :
        (fun N ↦ ∑ j ∈ Finset.range (N + 1),
          ((conv η (ψBlock j) : EuclideanSpace ℝ (Fin d) → ℝ) ⋆[mul ℝ ℝ, volume]
            Distribution.testConv (rychkovBlock φ₀ j) f) x) =
          fun N ↦ f (conv (dyadicRescale N (reflect (conv φ₀ ψ₀))) (translate x (reflect η))) :=
        funext fun N ↦ by
      simp_rw [Distribution.testConv_conv]
      have hreord (j : ℕ) : conv (conv η (ψBlock j)) (rychkovBlock φ₀ j) =
          conv (conv (rychkovBlock φ₀ j) (ψBlock j)) η := by
        rw [conv_assoc, conv_comm (ψBlock j), conv_comm η]
      simp_rw [hreord]
      rw [← Finset.sum_apply, ← Distribution.sum_testConv, ← sum_conv, htelesc N,
        Distribution.testConv_apply, translate_reflect_conv, reflect_dyadicRescale]
    change Tendsto (fun N ↦ ∑ j ∈ Finset.range (N + 1),
      ((conv η (ψBlock j) : EuclideanSpace ℝ (Fin d) → ℝ) ⋆[mul ℝ ℝ, volume]
        Distribution.testConv (rychkovBlock φ₀ j) f) x) atTop (𝓝 (Distribution.testConv η f x))
    rw [hsum_eq]
    exact (f.continuous.tendsto (translate x (reflect η))).comp
      (tendsto_conv_dyadicRescale href_int (translate x (reflect η)))

/-! ### Vanishing-moment Taylor decay and rescaled convolution estimates -/

private theorem iteratedDeriv_comp_add_smul {k : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ k F)
    (x v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ F (x + s • v)) t =
      iteratedFDeriv ℝ k F (x + t • v) (fun _ ↦ v) := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) := toSpanSingleton ℝ v
  have hcomp : (fun s : ℝ ↦ F (x + s • v)) = (fun z ↦ F (x + z)) ∘ L := by ext s; simp [L]
  have hFadd : ContDiff ℝ k (fun z ↦ F (x + z)) := hF.comp (contDiff_const.add contDiff_id)
  rw [iteratedDeriv_eq_iteratedFDeriv, hcomp,
    L.iteratedFDeriv_comp_right hFadd t (le_refl _), iteratedFDeriv_comp_add_left]
  simp [L]

private theorem continuousMultilinearMap_apply_const_eq_sum_monomial {k : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)) ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    A (fun _ ↦ y) =
      ∑ α : Fin k → Fin d,
        monomial (fun i ↦ (Finset.univ.filter fun m : Fin k ↦ α m = i).card) y *
          A (fun m ↦ EuclideanSpace.single (α m) (1 : ℝ)) := by
  conv_lhs => rw [show y = ∑ i : Fin d, y i • EuclideanSpace.single i (1 : ℝ) by
    ext j; simp [Pi.single_apply]]
  change A.toMultilinearMap (fun _ : Fin k ↦ ∑ i : Fin d, y i • EuclideanSpace.single i (1 : ℝ)) = _
  rw [MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [MultilinearMap.map_smul_univ]
  simp only [RingHom.id_apply, smul_eq_mul, ContinuousMultilinearMap.coe_coe]
  congr 1
  rw [monomial_def, ← Finset.prod_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin k))) (t := (Finset.univ : Finset (Fin d)))
    (g := α) (f := fun m ↦ y (α m)) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  calc ∏ m ∈ Finset.univ.filter (fun m ↦ α m = i), y (α m)
      = ∏ _m ∈ Finset.univ.filter (fun m ↦ α m = i), y i :=
        Finset.prod_congr rfl fun m hm ↦ by rw [(Finset.mem_filter.1 hm).2]
    _ = (y i) ^ (Finset.univ.filter (fun m ↦ α m = i)).card := Finset.prod_const _

/-- **Quantitative vanishing-moment Taylor decay bound.** If `ψ` has vanishing moments up to
order `L` and is supported in `closedBall 0 R`, and `F` is `C^{L+1}` with `(L+1)`-th Fréchet
derivative bounded by `M` on `closedBall x (h * R)` for `0 ≤ h`, then
`|∫ y, ψ y * F (x - h • y)| ≤ ((L + 1)!)⁻¹ * M * R^(L+1) * (∫ y, |ψ y|) * h^(L+1)`. -/
theorem abs_integral_mul_comp_le_of_hasVanishingMoments {L : ℕ}
    {ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)} (hψ : HasVanishingMoments L ψ)
    {R : ℝ} (hsupp : tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ closedBall 0 R)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ (L + 1 : ℕ) F)
    {x : EuclideanSpace ℝ (Fin d)} {h M : ℝ} (hh : 0 ≤ h)
    (hbound : ∀ z ∈ closedBall x (h * R), ‖iteratedFDeriv ℝ (L + 1) F z‖ ≤ M) :
    |∫ y, ψ y * F (x - h • y)| ≤
      ((L + 1).factorial : ℝ)⁻¹ * M * R ^ (L + 1) * (∫ y, |ψ y|) * h ^ (L + 1) := by
  let P (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
    ∑ k ∈ Finset.range (L + 1), (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k F x (fun _ ↦ (-h) • y)
  have hP_int_zero : ∫ y, ψ y * P y = 0 := by
    simp_rw [P, Finset.mul_sum]
    have hintk : ∀ k ∈ Finset.range (L + 1),
        Integrable (fun y ↦ ψ y * ((k.factorial : ℝ)⁻¹ *
          iteratedFDeriv ℝ k F x (fun _ ↦ (-h) • y))) volume := fun k _ ↦
      (ψ.continuous.mul (continuous_const.mul ((iteratedFDeriv ℝ k F x).cont.comp
        (continuous_pi fun _ ↦ continuous_const_smul (-h))))).integrable_of_hasCompactSupport
        ψ.hasCompactSupport.mul_right
    rw [integral_finsetSum (Finset.range (L + 1)) hintk]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkL : k ≤ L := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [show (fun y ↦ ψ y * ((k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k F x (fun _ ↦ (-h) • y))) =
        fun y ↦ ∑ α : Fin k → Fin d,
          ((k.factorial : ℝ)⁻¹ * (-h) ^ k *
            iteratedFDeriv ℝ k F x (fun m ↦ EuclideanSpace.single (α m) (1 : ℝ))) *
          (monomial (fun i ↦ (Finset.univ.filter fun m : Fin k ↦ α m = i).card) y * ψ y) by
        ext y
        rw [show iteratedFDeriv ℝ k F x (fun _ ↦ (-h) • y) =
            (-h) ^ k * iteratedFDeriv ℝ k F x (fun _ ↦ y) by
            rw [ContinuousMultilinearMap.map_smul_univ]; simp,
          continuousMultilinearMap_apply_const_eq_sum_monomial, Finset.mul_sum, Finset.mul_sum,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ ↦ by ring,
      integral_finsetSum _ fun α _ ↦ (integrable_monomial_mul _ ψ).const_mul _]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    have hcard := Finset.sum_card_fiberwise_eq_card_filter
      (s := (Finset.univ : Finset (Fin k))) (t := (Finset.univ : Finset (Fin d))) (g := α)
    simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin] at hcard
    rw [integral_const_mul, hψ _ (by omega), mul_zero]
  have hsub_eq : ∫ y, ψ y * F (x - h • y) = ∫ y, ψ y * (F (x - h • y) - P y) := by
    have hP_cont : Continuous P := continuous_finsetSum _ fun k _ ↦ continuous_const.mul
      ((iteratedFDeriv ℝ k F x).cont.comp (continuous_pi fun _ ↦ continuous_const_smul (-h)))
    have hintF : Integrable (fun y ↦ ψ y * F (x - h • y)) volume :=
      (ψ.continuous.mul (hF.continuous.comp
        (continuous_const.sub (continuous_const_smul h)))).integrable_of_hasCompactSupport
        ψ.hasCompactSupport.mul_right
    have hintP : Integrable (fun y ↦ ψ y * P y) volume :=
      (ψ.continuous.mul hP_cont).integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_right
    rw [show (fun y ↦ ψ y * (F (x - h • y) - P y)) = fun y ↦ ψ y * F (x - h • y) - ψ y * P y by
      ext y; ring, integral_sub hintF hintP, hP_int_zero, sub_zero]
  have hrem (y : EuclideanSpace ℝ (Fin d)) (hy : ‖y‖ ≤ R) :
      |F (x - h • y) - P y| ≤ ((L + 1).factorial : ℝ)⁻¹ * M * R ^ (L + 1) * h ^ (L + 1) := by
    let g : ℝ → ℝ := fun t ↦ F (x + t • ((-h) • y))
    have hg : ContDiff ℝ (L + 1 : ℕ) g :=
      hF.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    obtain ⟨t', ht', htaylor⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (x := 1) (x₀ := 0) (n := L) zero_ne_one
        hg.contDiffOn
    have htayP : taylorWithinEval g L (uIcc 0 1) 0 1 = P y := by
      rw [taylor_within_apply, uIcc_of_le zero_le_one]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkL : k ≤ L + 1 := Nat.le_succ_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
          (hg.of_le (by exact_mod_cast hkL)).contDiffAt (left_mem_Icc.2 zero_le_one),
        iteratedDeriv_comp_add_smul (hF := hF.of_le (by exact_mod_cast hkL))]
      simp [sub_zero, one_pow, smul_eq_mul]
    rw [show g 1 = F (x - h • y) by simp [g, sub_eq_add_neg], htayP, sub_zero, one_pow,
      mul_one] at htaylor
    rw [htaylor, abs_div, Nat.abs_cast, div_eq_inv_mul,
      iteratedDeriv_comp_add_smul hF x ((-h) • y) t']
    have ht'_Ioo : t' ∈ Ioo (0 : ℝ) 1 := by rwa [uIoo_of_le zero_le_one] at ht'
    have hz_mem : x + t' • ((-h) • y) ∈ closedBall x (h * R) := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht'_Ioo.1, abs_neg, abs_of_nonneg hh]
      exact (mul_le_mul ht'_Ioo.2.le (mul_le_mul_of_nonneg_left hy hh)
        (mul_nonneg hh (norm_nonneg y)) zero_le_one).trans_eq (one_mul _)
    have hnorm : |iteratedFDeriv ℝ (L + 1) F (x + t' • ((-h) • y)) (fun _ ↦ (-h) • y)| ≤
        M * R ^ (L + 1) * h ^ (L + 1) := by
      rw [← Real.norm_eq_abs]
      calc ‖iteratedFDeriv ℝ (L + 1) F (x + t' • ((-h) • y)) (fun _ ↦ (-h) • y)‖
          ≤ ‖iteratedFDeriv ℝ (L + 1) F (x + t' • ((-h) • y))‖ *
              ∏ _i : Fin (L + 1), ‖(-h) • y‖ := ContinuousMultilinearMap.le_opNorm _ _
        _ ≤ M * (h * R) ^ (L + 1) := by
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_smul,
              Real.norm_eq_abs, abs_neg, abs_of_nonneg hh]
            exact mul_le_mul (hbound _ hz_mem)
              (pow_le_pow_left₀ (mul_nonneg hh (norm_nonneg y))
                (mul_le_mul_of_nonneg_left hy hh) _)
              (pow_nonneg (mul_nonneg hh (norm_nonneg y)) _)
              ((norm_nonneg _).trans (hbound _ hz_mem))
        _ = M * R ^ (L + 1) * h ^ (L + 1) := by rw [mul_pow]; ring
    exact (mul_le_mul_of_nonneg_left hnorm (by positivity)).trans_eq (by ring)
  rw [hsub_eq, ← Real.norm_eq_abs]
  calc ‖∫ y, ψ y * (F (x - h • y) - P y)‖
      ≤ ∫ y, |ψ y| * (((L + 1).factorial : ℝ)⁻¹ * M * R ^ (L + 1) * h ^ (L + 1)) := by
        refine norm_integral_le_of_norm_le
          ((ψ.continuous.abs.integrable_of_hasCompactSupport ψ.hasCompactSupport.norm).mul_const _)
          (ae_of_all _ fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        by_cases hy : y ∈ tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
        · exact mul_le_mul_of_nonneg_left
            (hrem y (mem_closedBall_zero_iff.1 (hsupp hy))) (abs_nonneg _)
        · simp [image_eq_zero_of_notMem_tsupport hy]
    _ = ((L + 1).factorial : ℝ)⁻¹ * M * R ^ (L + 1) * (∫ y, |ψ y|) * h ^ (L + 1) := by
        rw [integral_mul_const]; ring

private theorem eLpNorm_le_of_support_subset_of_norm_le
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hKm : MeasurableSet K) (hKfin : volume K ≠ ⊤)
    (hsupp : ∀ x, x ∉ K → g x = 0) {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ x, ‖g x‖ ≤ B)
    {r : ℝ≥0∞} (hr : 1 ≤ r) :
    eLpNorm g r volume ≤ ENNReal.ofReal (max 1 (volume.real K) * B) := by
  have hV1 : (1 : ℝ) ≤ max 1 (volume.real K) := le_max_left _ _
  rcases eq_or_ne r ⊤ with rfl | hr_top
  · rw [eLpNorm_exponent_top hg.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun x ↦ ?_)
    rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal ((hbound x).trans (le_mul_of_one_le_left hB hV1))
  · have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
    have hr_real : 1 ≤ r.toReal := by simpa using ENNReal.toReal_mono hr_top hr
    have hr_pos : 0 < r.toReal := zero_lt_one.trans_le hr_real
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr_top hg.aestronglyMeasurable]
    have hlint : ∫⁻ x, ‖g x‖ₑ ^ r.toReal ≤ ENNReal.ofReal B ^ r.toReal * volume K := by
      calc ∫⁻ x, ‖g x‖ₑ ^ r.toReal
          ≤ ∫⁻ x, K.indicator (fun _ ↦ ENNReal.ofReal B ^ r.toReal) x := lintegral_mono fun x ↦ by
            by_cases hx : x ∈ K
            · rw [indicator_of_mem hx, Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs]
              exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hbound x)) hr_pos.le
            · rw [indicator_of_notMem hx, hsupp x hx, eNorm_zero, ENNReal.zero_rpow_of_pos hr_pos]
        _ = ENNReal.ofReal B ^ r.toReal * volume K := by
            rw [lintegral_indicator hKm, setLIntegral_const]
    have hpow_le : (volume K) ^ (1 / r.toReal) ≤ ENNReal.ofReal (max 1 (volume.real K)) := by
      have hvol : volume K = ENNReal.ofReal (volume.real K) := by
        rw [Measure.real, ENNReal.ofReal_toReal hKfin]
      rw [hvol, ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases le_total (volume.real K) 1 with hle | hge
      · exact (Real.rpow_le_one measureReal_nonneg hle (by positivity)).trans hV1
      · exact (Real.rpow_le_rpow_of_exponent_le hge (div_le_one_of_le₀ hr_real hr_pos.le)).trans
          (by rw [Real.rpow_one]; exact le_max_right _ _)
    calc (∫⁻ x, ‖g x‖ₑ ^ r.toReal) ^ (1 / r.toReal)
        ≤ (ENNReal.ofReal B ^ r.toReal * volume K) ^ (1 / r.toReal) :=
          ENNReal.rpow_le_rpow hlint (by positivity)
      _ = ENNReal.ofReal B * (volume K) ^ (1 / r.toReal) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hr_pos.ne', ENNReal.rpow_one]
      _ ≤ ENNReal.ofReal B * ENNReal.ofReal (max 1 (volume.real K)) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = ENNReal.ofReal (max 1 (volume.real K) * B) := by
          rw [← ENNReal.ofReal_mul hB, mul_comm]

/-- **Rescaled convolution decay.** For `φ, ψ ∈ 𝓓(⊤, ℝ)` with `HasVanishingMoments L ψ`, there
exists `C ≥ 0` such that for all `j ≤ ℓ` and all `1 ≤ r ≤ ∞`,
`‖φ_j ⋆ ψ_ℓ‖_{L^r} ≤ C · 2^{dj (1 - 1/r)} · 2^{-(L + 1)(ℓ - j)}`. -/
theorem exists_eLpNorm_dyadicRescale_conv_le {L : ℕ}
    (φ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) (hψ : HasVanishingMoments L ψ) :
    ∃ C ≥ 0, ∀ (j ℓ : ℕ), j ≤ ℓ → ∀ r : ℝ≥0∞, 1 ≤ r →
      eLpNorm (conv (dyadicRescale j φ) (dyadicRescale ℓ ψ) :
        EuclideanSpace ℝ (Fin d) → ℝ) r volume ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ ((d * j : ℝ) * (1 - r.toReal⁻¹)) *
          (2 : ℝ) ^ (-((L + 1 : ℕ) : ℝ) * ((ℓ - j : ℕ) : ℝ))) := by
  obtain ⟨R₁₀, hR₁₀⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  obtain ⟨R₂₀, hR₂₀⟩ := ψ.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  set R₁ : ℝ := max R₁₀ 0; set R₂ : ℝ := max R₂₀ 0
  have hR₂_nonneg : 0 ≤ R₂ := le_max_right _ _
  have hφR₁ : tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ closedBall 0 R₁ :=
    hR₁₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hψR₂ : tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ closedBall 0 R₂ :=
    hR₂₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨M₀, hM₀⟩ := (φ.hasCompactSupport.iteratedFDeriv (L + 1)).norm.exists_bound_of_continuous
    (φ.contDiff.continuous_iteratedFDeriv (by simp)).norm
  set M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hMbound (z : EuclideanSpace ℝ (Fin d)) :
      ‖iteratedFDeriv ℝ (L + 1) (φ : EuclideanSpace ℝ (Fin d) → ℝ) z‖ ≤ M := by
    simpa only [norm_norm] using (hM₀ z).trans (le_max_left _ _)
  set K : Set (EuclideanSpace ℝ (Fin d)) := closedBall 0 (R₁ + R₂)
  set C₀ : ℝ := ((L + 1).factorial : ℝ)⁻¹ * M * R₂ ^ (L + 1) * (∫ y, |ψ y|)
  have hC₀_nonneg : 0 ≤ C₀ := by
    have hI : 0 ≤ ∫ y, |ψ y| := integral_nonneg fun y ↦ abs_nonneg _
    positivity
  set V : ℝ := max 1 (volume.real K)
  refine ⟨V * C₀, mul_nonneg (zero_le_one.trans (le_max_left _ _)) hC₀_nonneg,
    fun j ℓ hjℓ r hr ↦ ?_⟩
  set m : ℕ := ℓ - j
  rw [show conv (dyadicRescale j φ) (dyadicRescale ℓ ψ) =
      dyadicRescale j (conv φ (dyadicRescale m ψ)) by
    rw [← Nat.add_sub_of_le hjℓ, dyadicRescale_add, dyadicRescale_conv], eLpNorm_dyadicRescale]
  have hsupp_m : ∀ x, x ∉ K → conv φ (dyadicRescale m ψ) x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ hx <| by
      rcases tsupport_conv_subset φ (dyadicRescale m ψ) hmem with ⟨u, hu, v, hv, rfl⟩
      rw [mem_closedBall_zero_iff]
      exact (norm_add_le u v).trans (add_le_add (mem_closedBall_zero_iff.1 (hφR₁ hu))
        (mem_closedBall_zero_iff.1 (tsupport_dyadicRescale_subset_closedBall m hψR₂ hv)))
  have hpt_m (x : EuclideanSpace ℝ (Fin d)) :
      ‖conv φ (dyadicRescale m ψ) x‖ ≤ C₀ * (2 : ℝ) ^ (-((L + 1 : ℕ) : ℝ) * (m : ℝ)) := by
    have hchange : conv φ (dyadicRescale m ψ) x = ∫ y, ψ y * φ (x - ((2 : ℝ) ^ m)⁻¹ • y) := by
      rw [conv_comm, conv_apply_eq_integral, show (fun t ↦ dyadicRescale m ψ t * φ (x - t)) =
          fun t ↦ (2 : ℝ) ^ (d * m) * (ψ ((2 : ℝ) ^ m • t) *
            φ (x - ((2 : ℝ) ^ m)⁻¹ • ((2 : ℝ) ^ m • t))) by
        ext t; rw [dyadicRescale_apply, inv_smul_smul₀ (by positivity : (2 : ℝ) ^ m ≠ 0)]; ring,
        integral_const_mul,
        integral_comp_two_pow_smul m (fun y ↦ ψ y * φ (x - ((2 : ℝ) ^ m)⁻¹ • y))]
    rw [Real.norm_eq_abs, hchange]
    have hpow : (((2 : ℝ) ^ m)⁻¹) ^ (L + 1) = (2 : ℝ) ^ (-((L + 1 : ℕ) : ℝ) * (m : ℝ)) := by
      rw [inv_pow, ← pow_mul, mul_comm m (L + 1), ← Real.rpow_natCast,
        ← Real.rpow_neg (by positivity), Nat.cast_mul, neg_mul]
    exact (abs_integral_mul_comp_le_of_hasVanishingMoments hψ hψR₂
      (φ.contDiff.of_le (by exact_mod_cast le_top)) (x := x) (h := ((2 : ℝ) ^ m)⁻¹)
      (by positivity) (fun z _ ↦ hMbound z)).trans_eq (by rw [hpow])
  have hnorm_m := eLpNorm_le_of_support_subset_of_norm_le
    (conv φ (dyadicRescale m ψ)).continuous isClosed_closedBall.measurableSet
    measure_closedBall_lt_top.ne hsupp_m (mul_nonneg hC₀_nonneg (by positivity)) hpt_m hr
  calc ENNReal.ofReal ((2 : ℝ) ^ ((d * j : ℝ) * (1 - r.toReal⁻¹))) *
        eLpNorm (conv φ (dyadicRescale m ψ) : EuclideanSpace ℝ (Fin d) → ℝ) r volume
      ≤ ENNReal.ofReal ((2 : ℝ) ^ ((d * j : ℝ) * (1 - r.toReal⁻¹))) *
          ENNReal.ofReal (V * (C₀ * (2 : ℝ) ^ (-((L + 1 : ℕ) : ℝ) * (m : ℝ)))) :=
        mul_le_mul_of_nonneg_left hnorm_m (by positivity)
    _ = ENNReal.ofReal (V * C₀ * (2 : ℝ) ^ ((d * j : ℝ) * (1 - r.toReal⁻¹)) *
          (2 : ℝ) ^ (-((L + 1 : ℕ) : ℝ) * (m : ℝ))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-- Corollary of `exists_eLpNorm_dyadicRescale_conv_le` with decay exponent `-L (ℓ - j)`. -/
theorem exists_eLpNorm_dyadicRescale_conv_le_pow_L {L : ℕ}
    (φ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) (hψ : HasVanishingMoments L ψ) :
    ∃ C ≥ 0, ∀ (j ℓ : ℕ), j ≤ ℓ → ∀ r : ℝ≥0∞, 1 ≤ r →
      eLpNorm (conv (dyadicRescale j φ) (dyadicRescale ℓ ψ) :
        EuclideanSpace ℝ (Fin d) → ℝ) r volume ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ ((d * j : ℝ) * (1 - r.toReal⁻¹)) *
          (2 : ℝ) ^ (-(L : ℝ) * ((ℓ - j : ℕ) : ℝ))) := by
  obtain ⟨C, hC, hle⟩ := exists_eLpNorm_dyadicRescale_conv_le φ ψ hψ
  refine ⟨C, hC, fun j ℓ hjℓ r hr ↦ (hle j ℓ hjℓ r hr).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hexp : -((L + 1 : ℕ) : ℝ) * ((ℓ - j : ℕ) : ℝ) ≤ -(L : ℝ) * ((ℓ - j : ℕ) : ℝ) := by
    have hL : (L : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ L
    nlinarith [Nat.cast_nonneg (α := ℝ) (ℓ - j)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) (by positivity)

end TestFunction
