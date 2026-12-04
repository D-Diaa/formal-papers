/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Fourier.Inversion
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Multilinear Spherical Averages and Radial-Slice Fourier Inversion

This module develops multilinear spherical averages, lacunary and general-set multilinear
spherical maximal operators on Euclidean spaces `EuclideanSpace ℝ (Fin d)`, and the radial-slice
Fourier inversion formula expressing spherical averages in terms of quadratic-phase Fourier
integrals.

## Main declarations

* `PaperLib.MeasureTheory.multilinearSphericalAverage`,
  `PaperLib.MeasureTheory.bilinearSphericalAverage`:
  normalized spherical averages over the unit sphere of
  `WithLp 2 (Fin k → EuclideanSpace ℝ (Fin d))`.
* `PaperLib.MeasureTheory.dyadicRadiiSet`, `PaperLib.MeasureTheory.sphericalMaximalSet`,
  `PaperLib.MeasureTheory.lacunaryMultilinearSphericalMaximal`,
  `PaperLib.MeasureTheory.bilinearSphericalMaximalSet`,
  `PaperLib.MeasureTheory.lacunaryBilinearSphericalMaximal`:
  maximal operators over arbitrary radius sets `E : Set ℝ` and over dyadic scales `2 ^ ℓ`.
* `PaperLib.MeasureTheory.bilinearSphericalMaximalSet_zero_left`,
  `PaperLib.MeasureTheory.bilinearSphericalMaximalSet_zero_right`:
  vanishing of the bilinear spherical maximal operator when either input vanishes identically.
* `PaperLib.MeasureTheory.multilinearSphericalAverage_sum_pi`,
  `PaperLib.MeasureTheory.bilinearSphericalAverage_sum_sum`,
  `PaperLib.MeasureTheory.multilinearSphericalAverage_comp_sub`,
  `PaperLib.MeasureTheory.multilinearSphericalAverage_comp_smul`,
  `PaperLib.MeasureTheory.abs_multilinearSphericalAverage_le`,
  `PaperLib.MeasureTheory.multilinearSphericalAverage_eq_zero_of_support`:
  multilinearity, translation/dilation covariance, pointwise domination, and large-radius
  vanishing for compactly supported inputs.
* `PaperLib.MeasureTheory.integral_uniformSphereMeasure_eq_fourier_slice`: radial-slice Fourier
  inversion on the unit sphere of any nontrivial finite-dimensional real inner product space.
* `PaperLib.MeasureTheory.integral_withLp_prod_eq_prod_integral`: factorization of the Lebesgue
  integral of a product of coordinate functions on
  `WithLp 2 (Fin k → EuclideanSpace ℝ (Fin d))`.
* `PaperLib.MeasureTheory.multilinearSphericalAverage_eq_fourier_slice`: quadratic-phase
  Fourier-slice representation of `multilinearSphericalAverage`.
* `PaperLib.MeasureTheory.bilinearSphericalAverage_fin_one_eq_intervalIntegral`: explicit circular
  integral formula for `d = 1, k = 2`.

## References

* E. M. Stein, *Maximal functions: Spherical means*, Proc. Natl. Acad. Sci. U.S.A. **73**
  (1976), no. 7, 2174–2175, `doi:10.1073/pnas.73.7.2174`.
* J. Bourgain, *Averages in the plane over convex curves and maximal operators*, J. Anal. Math.
  **47** (1986), 69–85, `doi:10.1007/bf02792533`.
* E.-H. Jeong and S. Lee, *Maximal estimates for the bilinear spherical averages and the bilinear
  Bochner–Riesz operators*, J. Funct. Anal. **279** (2020), no. 7, Paper No. 108629,
  `doi:10.1016/j.jfa.2020.108629`.
-/

public section

open scoped ENNReal NNReal Real FourierTransform InnerProductSpace
open MeasureTheory Metric Set Filter Topology TauCeti TauCeti.Probability

namespace PaperLib.MeasureTheory

section CoreDefs

/-- The `k`-linear spherical average of `f : Fin k → EuclideanSpace ℝ (Fin d) → ℝ` at radius
`R : ℝ` and base point `x : EuclideanSpace ℝ (Fin d)`, taken with respect to the normalized
uniform probability measure on the unit sphere of `WithLp 2 (Fin k → EuclideanSpace ℝ (Fin d))`. -/
noncomputable def multilinearSphericalAverage {k d : ℕ} (R : ℝ)
    (f : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y : sphere (0 : WithLp 2 (Fin k → EuclideanSpace ℝ (Fin d))) 1,
    ∏ i : Fin k, f i (x - R • y.1.ofLp i)
    ∂uniformSphereMeasure (WithLp 2 (Fin k → EuclideanSpace ℝ (Fin d)))

/-- The bilinear spherical average of `f, g : EuclideanSpace ℝ (Fin d) → ℝ` at radius `R` and
base point `x`. -/
noncomputable def bilinearSphericalAverage {d : ℕ} (R : ℝ)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  multilinearSphericalAverage R ![f, g] x

/-- The set of integer dyadic radii `{2 ^ ℓ : ℓ ∈ ℤ}`. -/
noncomputable def dyadicRadiiSet : Set ℝ :=
  Set.range fun ℓ : ℤ ↦ (2 : ℝ) ^ ℓ

/-- The multilinear spherical maximal operator associated with a set of radii `E : Set ℝ`. -/
noncomputable def sphericalMaximalSet {k d : ℕ} (E : Set ℝ)
    (f : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ⨆ R ∈ E, ‖multilinearSphericalAverage R f x‖ₑ

/-- The lacunary multilinear spherical maximal operator over the dyadic radii `2 ^ ℓ` (`ℓ ∈ ℤ`). -/
noncomputable def lacunaryMultilinearSphericalMaximal {k d : ℕ}
    (f : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  sphericalMaximalSet dyadicRadiiSet f x

/-- The bilinear spherical maximal operator associated with a set of radii `E : Set ℝ`. -/
noncomputable def bilinearSphericalMaximalSet {d : ℕ} (E : Set ℝ)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  sphericalMaximalSet E ![f, g] x

/-- The lacunary bilinear spherical maximal operator over the dyadic radii `2 ^ ℓ` (`ℓ ∈ ℤ`). -/
noncomputable def lacunaryBilinearSphericalMaximal {d : ℕ}
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  lacunaryMultilinearSphericalMaximal ![f, g] x

/-- Definitional unfolding lemma for `multilinearSphericalAverage`. -/
theorem multilinearSphericalAverage_def {k d : ℕ} (R : ℝ)
    (f : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    multilinearSphericalAverage R f x =
      ∫ y : sphere (0 : WithLp 2 (Fin k → EuclideanSpace ℝ (Fin d))) 1,
        ∏ i : Fin k, f i (x - R • y.1.ofLp i)
        ∂uniformSphereMeasure (WithLp 2 (Fin k → EuclideanSpace ℝ (Fin d))) := by
  rw [multilinearSphericalAverage]

/-- Definitional unfolding lemma for `bilinearSphericalAverage`. -/
theorem bilinearSphericalAverage_def {d : ℕ} (R : ℝ)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    bilinearSphericalAverage R f g x = multilinearSphericalAverage R ![f, g] x := by
  rw [bilinearSphericalAverage]

/-- Definitional unfolding lemma for `dyadicRadiiSet`. -/
theorem dyadicRadiiSet_def :
    dyadicRadiiSet = Set.range fun ℓ : ℤ ↦ (2 : ℝ) ^ ℓ := by
  rw [dyadicRadiiSet]

/-- Definitional unfolding lemma for `sphericalMaximalSet`. -/
theorem sphericalMaximalSet_def {k d : ℕ} (E : Set ℝ)
    (f : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    sphericalMaximalSet E f x = ⨆ R ∈ E, ‖multilinearSphericalAverage R f x‖ₑ := by
  rw [sphericalMaximalSet]

/-- Definitional unfolding lemma for `lacunaryMultilinearSphericalMaximal`. -/
theorem lacunaryMultilinearSphericalMaximal_def {k d : ℕ}
    (f : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    lacunaryMultilinearSphericalMaximal f x = sphericalMaximalSet dyadicRadiiSet f x := by
  rw [lacunaryMultilinearSphericalMaximal]

/-- Definitional unfolding lemma for `bilinearSphericalMaximalSet`. -/
theorem bilinearSphericalMaximalSet_def {d : ℕ} (E : Set ℝ)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    bilinearSphericalMaximalSet E f g x = sphericalMaximalSet E ![f, g] x := by
  rw [bilinearSphericalMaximalSet]

/-- Definitional unfolding lemma for `lacunaryBilinearSphericalMaximal`. -/
theorem lacunaryBilinearSphericalMaximal_def {d : ℕ}
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    lacunaryBilinearSphericalMaximal f g x = lacunaryMultilinearSphericalMaximal ![f, g] x := by
  rw [lacunaryBilinearSphericalMaximal]

/-- Membership characterization for `dyadicRadiiSet`. -/
theorem mem_dyadicRadiiSet_iff {R : ℝ} :
    R ∈ dyadicRadiiSet ↔ ∃ ℓ : ℤ, (2 : ℝ) ^ ℓ = R := by
  rw [dyadicRadiiSet_def, Set.mem_range]

/-- The set of integer dyadic radii `dyadicRadiiSet` is countable. -/
theorem countable_dyadicRadiiSet : dyadicRadiiSet.Countable := by
  rw [dyadicRadiiSet_def]; exact Set.countable_range _

@[simp]
theorem sphericalMaximalSet_empty {k d : ℕ}
    (f : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    sphericalMaximalSet ∅ f x = 0 := by simp [sphericalMaximalSet_def]

@[simp]
theorem bilinearSphericalMaximalSet_empty {d : ℕ}
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    bilinearSphericalMaximalSet ∅ f g x = 0 := by simp [bilinearSphericalMaximalSet_def]

/-- The bilinear spherical maximal operator vanishes identically when the first input is zero. -/
@[simp]
theorem bilinearSphericalMaximalSet_zero_left {d : ℕ} (E : Set ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    bilinearSphericalMaximalSet E 0 g x = 0 := by
  rw [bilinearSphericalMaximalSet_def, sphericalMaximalSet_def]
  simp [multilinearSphericalAverage_def, Fin.prod_univ_two]

/-- The bilinear spherical maximal operator vanishes identically when the second input is zero. -/
@[simp]
theorem bilinearSphericalMaximalSet_zero_right {d : ℕ} (E : Set ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    bilinearSphericalMaximalSet E f 0 x = 0 := by
  rw [bilinearSphericalMaximalSet_def, sphericalMaximalSet_def]
  simp [multilinearSphericalAverage_def, Fin.prod_univ_two]

@[simp]
theorem sphericalMaximalSet_singleton {k d : ℕ} (R : ℝ)
    (f : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    sphericalMaximalSet {R} f x = ‖multilinearSphericalAverage R f x‖ₑ := by
  simp [sphericalMaximalSet_def]

/-- Monotonicity of `sphericalMaximalSet` in the radius set `E`. -/
theorem sphericalMaximalSet_mono {k d : ℕ} {E₁ E₂ : Set ℝ} (hE : E₁ ⊆ E₂)
    (f : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    sphericalMaximalSet E₁ f x ≤ sphericalMaximalSet E₂ f x := by
  rw [sphericalMaximalSet_def, sphericalMaximalSet_def]
  exact biSup_mono hE

/-- Any spherical maximal operator over a subset of `dyadicRadiiSet` is bounded by
`lacunaryMultilinearSphericalMaximal`. -/
theorem sphericalMaximalSet_le_lacunary {k d : ℕ} {E : Set ℝ} (hE : E ⊆ dyadicRadiiSet)
    (f : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    sphericalMaximalSet E f x ≤ lacunaryMultilinearSphericalMaximal f x := by
  rw [lacunaryMultilinearSphericalMaximal_def]
  exact sphericalMaximalSet_mono hE f x

/-- Each multilinear spherical average at radius `R ∈ E` is dominated by
`sphericalMaximalSet E`. -/
theorem enorm_multilinearSphericalAverage_le_sphericalMaximalSet {k d : ℕ}
    {E : Set ℝ} {R : ℝ} (hR : R ∈ E)
    (f : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖multilinearSphericalAverage R f x‖ₑ ≤ sphericalMaximalSet E f x := by
  rw [sphericalMaximalSet_def]
  exact le_biSup (fun r ↦ ‖multilinearSphericalAverage r f x‖ₑ) hR

/-- Expresses `bilinearSphericalAverage` directly as a two-factor spherical integral. -/
theorem bilinearSphericalAverage_eq_integral {d : ℕ} (R : ℝ)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    bilinearSphericalAverage R f g x =
      ∫ y : sphere (0 : WithLp 2 (Fin 2 → EuclideanSpace ℝ (Fin d))) 1,
        f (x - R • y.1.ofLp 0) * g (x - R • y.1.ofLp 1)
        ∂uniformSphereMeasure (WithLp 2 (Fin 2 → EuclideanSpace ℝ (Fin d))) := by
  simp [bilinearSphericalAverage_def, multilinearSphericalAverage_def, Fin.prod_univ_two]

/-- The spherical integrand `(x, y) ↦ ∏ i, f i (x - R • y.1.ofLp i)` is continuous on
`EuclideanSpace ℝ (Fin d) × sphere 0 1` whenever each `f i` is continuous. -/
private lemma continuous_multilinearSphericalIntegrand {k d : ℕ} (R : ℝ)
    {f : Fin k → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) ×
        sphere (0 : WithLp 2 (Fin k → EuclideanSpace ℝ (Fin d))) 1 ↦
      ∏ i : Fin k, f i (p.1 - R • p.2.1.ofLp i)) := by
  refine continuous_finsetProd Finset.univ fun i _ ↦ (hf i).comp ?_
  have hcoord : Continuous (fun y : sphere (0 : WithLp 2 (Fin k → EuclideanSpace ℝ (Fin d))) 1 ↦
      y.1.ofLp i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)) i).comp
      continuous_subtype_val
  exact continuous_fst.sub (continuous_const.smul (f := fun _ ↦ R) (hcoord.comp continuous_snd))

/-- If each `f i` is continuous, then the multilinear spherical average
`x ↦ multilinearSphericalAverage R f x` is continuous. -/
@[continuity]
theorem continuous_multilinearSphericalAverage {k d : ℕ} (R : ℝ)
    {f : Fin k → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (multilinearSphericalAverage R f) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  have hcomp : IsCompact (closedBall x₀ 1 ×ˢ
      (univ : Set (sphere (0 : WithLp 2 (Fin k → EuclideanSpace ℝ (Fin d))) 1))) :=
    (isCompact_closedBall x₀ 1).prod isCompact_univ
  have hcont := continuous_multilinearSphericalIntegrand R hf
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
  rw [show multilinearSphericalAverage R f = fun x ↦
      ∫ y : sphere (0 : WithLp 2 (Fin k → EuclideanSpace ℝ (Fin d))) 1,
        ∏ i : Fin k, f i (x - R • y.1.ofLp i)
        ∂uniformSphereMeasure (WithLp 2 (Fin k → EuclideanSpace ℝ (Fin d))) from
      funext (multilinearSphericalAverage_def R f)]
  refine continuousAt_of_dominated (bound := fun _ ↦ C)
    (Filter.Eventually.of_forall fun x ↦
      (hcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.mono (closedBall_mem_nhds x₀ one_pos) fun x hx ↦
      ae_of_all _ fun y ↦ hC (x, y) ⟨hx, mem_univ y⟩)
    (integrable_const C)
    (ae_of_all _ fun y ↦ (hcont.comp (continuous_id.prodMk continuous_const)).continuousAt)

/-- For a countable radius set `E` and continuous inputs `f i`, the maximal function
`sphericalMaximalSet E f` is Borel measurable. -/
theorem measurable_sphericalMaximalSet {k d : ℕ} {E : Set ℝ} (hE : E.Countable)
    {f : Fin k → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i, Continuous (f i)) :
    Measurable (sphericalMaximalSet E f) := by
  have : Countable E := hE.to_subtype
  rw [show sphericalMaximalSet E f = fun x ↦ ⨆ R : E, ‖multilinearSphericalAverage R.1 f x‖ₑ
    from funext fun x ↦ by rw [sphericalMaximalSet_def, iSup_subtype']]
  exact Measurable.iSup fun R ↦
    (continuous_multilinearSphericalAverage R.1 hf).measurable.eNorm

/-- The lacunary multilinear spherical maximal function of continuous inputs is Borel measurable. -/
theorem measurable_lacunaryMultilinearSphericalMaximal {k d : ℕ}
    {f : Fin k → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i, Continuous (f i)) :
    Measurable (lacunaryMultilinearSphericalMaximal f) := by
  rw [show lacunaryMultilinearSphericalMaximal f = sphericalMaximalSet dyadicRadiiSet f from
    funext (lacunaryMultilinearSphericalMaximal_def f)]
  exact measurable_sphericalMaximalSet countable_dyadicRadiiSet hf

end CoreDefs

section AlgebraicProperties

/-- Multilinearity of `multilinearSphericalAverage` over finite sums in every slot. -/
theorem multilinearSphericalAverage_sum_pi {k d : ℕ} {ι : Fin k → Type*}
    [∀ m, Fintype (ι m)] (R : ℝ)
    (F : (m : Fin k) → ι m → EuclideanSpace ℝ (Fin d) → ℝ)
    (hF : ∀ m j, Continuous (F m j)) (x : EuclideanSpace ℝ (Fin d)) :
    multilinearSphericalAverage R (fun m z ↦ ∑ j : ι m, F m j z) x =
      ∑ α : ((m : Fin k) → ι m), multilinearSphericalAverage R (fun m ↦ F m (α m)) x := by
  classical
  simp only [multilinearSphericalAverage_def, Fintype.prod_sum]
  refine integral_finsetSum Finset.univ fun α _ ↦ ?_
  have hcont : Continuous (fun y : sphere (0 : WithLp 2 (Fin k → EuclideanSpace ℝ (Fin d))) 1 ↦
      ∏ m : Fin k, F m (α m) (x - R • y.1.ofLp m)) :=
    (continuous_multilinearSphericalIntegrand R (fun m ↦ hF m (α m))).comp
      (continuous_const.prodMk continuous_id)
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Bilinearity of `bilinearSphericalAverage` over finite sums in both slots. -/
theorem bilinearSphericalAverage_sum_sum {d : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (R : ℝ) (F : ι₁ → EuclideanSpace ℝ (Fin d) → ℝ) (G : ι₂ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hF : ∀ i, Continuous (F i)) (hG : ∀ j, Continuous (G j)) (x : EuclideanSpace ℝ (Fin d)) :
    bilinearSphericalAverage R (fun z ↦ ∑ i, F i z) (fun z ↦ ∑ j, G j z) x =
      ∑ i : ι₁, ∑ j : ι₂, bilinearSphericalAverage R (F i) (G j) x := by
  classical
  simp only [bilinearSphericalAverage_eq_integral, Finset.sum_mul, Finset.mul_sum]
  have hint : ∀ i j,
      Integrable (fun y : sphere (0 : WithLp 2 (Fin 2 → EuclideanSpace ℝ (Fin d))) 1 ↦
        F i (x - R • y.1.ofLp 0) * G j (x - R • y.1.ofLp 1))
        (uniformSphereMeasure (WithLp 2 (Fin 2 → EuclideanSpace ℝ (Fin d)))) := fun i j ↦ by
    have hcont : Continuous (fun y : sphere (0 : WithLp 2 (Fin 2 → EuclideanSpace ℝ (Fin d))) 1 ↦
        ∏ m : Fin 2, (![F i, G j] m) (x - R • y.1.ofLp m)) :=
      (continuous_multilinearSphericalIntegrand R (Fin.forall_fin_two.mpr ⟨hF i, hG j⟩)).comp
        (continuous_const.prodMk continuous_id)
    simpa [Fin.prod_univ_two] using
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [Finset.sum_comm]
  rw [integral_finsetSum Finset.univ fun j _ ↦
    integrable_finsetSum Finset.univ fun i _ ↦ hint i j]
  exact Finset.sum_congr rfl fun j _ ↦ integral_finsetSum Finset.univ fun i _ ↦ hint i j

/-- Translation covariance of `multilinearSphericalAverage`. -/
theorem multilinearSphericalAverage_comp_sub {k d : ℕ} (R : ℝ)
    (f : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) (z x : EuclideanSpace ℝ (Fin d)) :
    multilinearSphericalAverage R (fun i y ↦ f i (y - z)) x =
      multilinearSphericalAverage R f (x - z) := by
  simp only [multilinearSphericalAverage_def, sub_right_comm]

/-- Dilation covariance of `multilinearSphericalAverage`: rescaling every input by `a`
scales both the radius `R` and evaluation point `x` by `a`. -/
theorem multilinearSphericalAverage_comp_smul {k d : ℕ} (a R : ℝ)
    (f : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    multilinearSphericalAverage R (fun i y ↦ f i (a • y)) x =
      multilinearSphericalAverage (a * R) f (a • x) := by
  simp only [multilinearSphericalAverage_def, smul_sub, smul_smul]

/-- Pointwise domination of `|multilinearSphericalAverage R f x|` by the spherical average of the
pointwise absolute values `|f i ·|`. -/
theorem abs_multilinearSphericalAverage_le {k d : ℕ} (R : ℝ)
    (f : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    |multilinearSphericalAverage R f x| ≤
      multilinearSphericalAverage R (fun i y ↦ |f i y|) x := by
  rw [multilinearSphericalAverage_def, multilinearSphericalAverage_def, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [Real.norm_eq_abs, Finset.abs_prod]

/-- Large-radius vanishing: if each `f i` vanishes outside the closed ball `closedBall 0 M`
(`0 ≤ M`) and `√k * (‖x‖ + M) < |R|`, then `multilinearSphericalAverage R f x = 0`. -/
theorem multilinearSphericalAverage_eq_zero_of_support {k d : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {R : ℝ} {f : Fin k → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsupp : ∀ i y, M < ‖y‖ → f i y = 0) {x : EuclideanSpace ℝ (Fin d)}
    (hR : Real.sqrt k * (‖x‖ + M) < |R|) :
    multilinearSphericalAverage R f x = 0 := by
  rw [multilinearSphericalAverage_def]
  have hvanish : ∀ y : sphere (0 : WithLp 2 (Fin k → EuclideanSpace ℝ (Fin d))) 1,
      (∏ i : Fin k, f i (x - R • y.1.ofLp i)) = 0 := fun y ↦ by
    by_contra hne
    have hle : ∀ i : Fin k, ‖x - R • y.1.ofLp i‖ ≤ M := fun i ↦ by
      by_contra hgt; push Not at hgt
      exact hne (Finset.prod_eq_zero (Finset.mem_univ i) (hsupp i _ hgt))
    have hcoord : ∀ i : Fin k, |R| * ‖y.1.ofLp i‖ ≤ ‖x‖ + M := fun i ↦ by
      have htri : ‖R • y.1.ofLp i‖ ≤ ‖x‖ + ‖x - R • y.1.ofLp i‖ := by
        simpa [sub_sub_cancel] using norm_sub_le x (x - R • y.1.ofLp i)
      rw [norm_smul, Real.norm_eq_abs] at htri
      linarith [hle i]
    have hsq : ∀ i : Fin k, |R| ^ 2 * ‖y.1.ofLp i‖ ^ 2 ≤ (‖x‖ + M) ^ 2 := fun i ↦ by
      have h2 := mul_self_le_mul_self (by positivity : 0 ≤ |R| * ‖y.1.ofLp i‖) (hcoord i)
      nlinarith
    have hsum : ∑ i : Fin k, |R| ^ 2 * ‖y.1.ofLp i‖ ^ 2 ≤
        ∑ _i : Fin k, (‖x‖ + M) ^ 2 := Finset.sum_le_sum fun i _ ↦ hsq i
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      at hsum
    have hy : ∑ i : Fin k, ‖y.1.ofLp i‖ ^ 2 = 1 := by
      have hsq_eq := PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)) y.1
      rw [mem_sphere_zero_iff_norm.mp y.2, one_pow] at hsq_eq
      simpa using hsq_eq.symm
    rw [hy, mul_one] at hsum
    have hnonneg : 0 ≤ Real.sqrt k * (‖x‖ + M) := by positivity
    have hstrict : (Real.sqrt k * (‖x‖ + M)) ^ 2 < |R| ^ 2 := sq_lt_sq' (by linarith) hR
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)] at hstrict
    linarith
  simp_rw [hvanish, integral_zero]

end AlgebraicProperties

section RadialSliceFourier

/-- For `E` a nontrivial finite-dimensional real inner product space and `F : E → ℝ` continuous with
compact support vanishing on a ball of radius `r₀ > 0` around the origin, define the radial-slice
profile `ψ(ρ) = (1/2) * ρ ^ ((dim E - 2)/2) * ∫ y ∈ S, F(√ρ • y) ∂volume.toSphere` for `ρ > 0`
and `0` for `ρ ≤ 0`. -/
private noncomputable def radialSliceProfile {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (F : E → ℝ) (ρ : ℝ) : ℝ :=
  if 0 < ρ then
    (2 : ℝ)⁻¹ * ρ ^ (((Module.finrank ℝ E : ℝ) - 2) / 2) *
      ∫ y : sphere (0 : E) 1, F (Real.sqrt ρ • (y : E)) ∂(volume : Measure E).toSphere
  else 0

private lemma radialSliceProfile_eq_zero_of_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {F : E → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hF0 : ∀ w, ‖w‖ < r₀ → F w = 0)
    {ρ : ℝ} (hρ : ρ < r₀ ^ 2) :
    radialSliceProfile F ρ = 0 := by
  unfold radialSliceProfile
  split_ifs with hpos
  · have hzero : ∀ y : sphere (0 : E) 1, F (Real.sqrt ρ • (y : E)) = 0 := fun y ↦ by
      apply hF0
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_eq_of_mem_sphere y, mul_one,
        Real.sqrt_lt' hr₀]
      exact hρ
    simp [hzero]
  · rfl

private lemma continuous_radialSliceProfile {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {F : E → ℝ} (hFcont : Continuous F) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hF0 : ∀ w, ‖w‖ < r₀ → F w = 0) :
    Continuous (radialSliceProfile F) := by
  rw [continuous_iff_continuousAt]
  intro ρ
  by_cases hρ : ρ < r₀ ^ 2
  · exact continuousAt_const.congr
      (Filter.Eventually.mono (Iio_mem_nhds hρ) fun t ht ↦
        (radialSliceProfile_eq_zero_of_le hr₀ hF0 ht).symm)
  · push Not at hρ
    have hρ_pos : 0 < ρ := lt_of_lt_of_le (sq_pos_of_pos hr₀) hρ
    have hI : Continuous (fun r : ℝ ↦
        ∫ y : sphere (0 : E) 1, F (r • (y : E)) ∂(volume : Measure E).toSphere) := by
      rw [continuous_iff_continuousAt]
      intro r
      have hc : Continuous (fun p : ℝ × sphere (0 : E) 1 ↦ F (p.1 • (p.2 : E))) :=
        hFcont.comp (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))
      obtain ⟨C, hC⟩ := ((isCompact_closedBall r 1).prod
        isCompact_univ).exists_bound_of_continuousOn hc.continuousOn
      refine continuousAt_of_dominated (bound := fun _ ↦ C)
        (Filter.Eventually.of_forall fun s ↦
          (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (Filter.Eventually.mono (closedBall_mem_nhds r one_pos) fun s hs ↦
          ae_of_all _ fun y ↦ hC (s, y) ⟨hs, mem_univ y⟩)
        (integrable_const C)
        (ae_of_all _ fun y ↦ (hc.comp (continuous_id.prodMk continuous_const)).continuousAt)
    have hcont_pos : ContinuousAt
        (fun t : ℝ ↦ (2 : ℝ)⁻¹ * t ^ (((Module.finrank ℝ E : ℝ) - 2) / 2) *
          ∫ y : sphere (0 : E) 1, F (Real.sqrt t • (y : E)) ∂(volume : Measure E).toSphere) ρ :=
      (continuousAt_const.mul (ContinuousAt.rpow_const continuousAt_id (Or.inl hρ_pos.ne'))).mul
        (hI.comp Real.continuous_sqrt).continuousAt
    exact hcont_pos.congr (Filter.Eventually.mono (Ioi_mem_nhds hρ_pos) fun t ht ↦ by
      simp [radialSliceProfile, mem_Ioi.mp ht])

private lemma hasCompactSupport_radialSliceProfile {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {F : E → ℝ} (hFsupp : HasCompactSupport F) :
    HasCompactSupport (radialSliceProfile F) := by
  obtain ⟨M, hM⟩ := hFsupp.isBounded.subset_closedBall (0 : E)
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := 0) (b := (max M 0) ^ 2)) fun ρ hρ ↦ ?_
  rw [Function.mem_support] at hρ
  have hpos : 0 < ρ := by by_contra hle; exact hρ (by simp [radialSliceProfile, hle])
  refine ⟨hpos.le, ?_⟩
  by_contra hgt; push Not at hgt
  have hsqrt : max M 0 < Real.sqrt ρ := (Real.lt_sqrt (le_max_right M 0)).mpr hgt
  have hzero : ∀ y : sphere (0 : E) 1, F (Real.sqrt ρ • (y : E)) = 0 := fun y ↦ by
    by_contra hne
    have hmem := mem_closedBall_zero_iff.mp (hM (subset_tsupport F hne))
    have hnorm : ‖Real.sqrt ρ • (y : E)‖ = Real.sqrt ρ := by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_eq_of_mem_sphere y, mul_one]
    linarith [le_max_left M 0]
  exact hρ (by simp [radialSliceProfile, hpos, hzero])

private lemma fourier_radialSliceProfile_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] {F : E → ℝ} (hFcont : Continuous F) (hFsupp : HasCompactSupport F) (τ : ℝ) :
    𝓕 (fun ρ : ℝ ↦ (radialSliceProfile F ρ : ℂ)) τ =
      ∫ w : E, Complex.exp (-2 * Real.pi * Complex.I * ((‖w‖ ^ 2 : ℝ) * τ)) * (F w : ℂ) := by
  set d := Module.finrank ℝ E
  have hd : 1 ≤ d := Module.finrank_pos
  have hphase_eq : ∀ ρ : ℝ, Real.fourierChar (-⟪ρ, τ⟫_ℝ) • (radialSliceProfile F ρ : ℂ) =
      Complex.exp (-2 * Real.pi * Complex.I * (ρ * τ)) * (radialSliceProfile F ρ : ℂ) := fun ρ ↦ by
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    congr 2; simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring
  rw [Real.fourier_eq]
  simp_rw [hphase_eq]
  have hIoi : ∫ ρ : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (ρ * τ)) *
        (radialSliceProfile F ρ : ℂ) =
      ∫ ρ in Ioi (0 : ℝ), Complex.exp (-2 * Real.pi * Complex.I * (ρ * τ)) *
        (radialSliceProfile F ρ : ℂ) := by
    rw [← integral_indicator measurableSet_Ioi]
    congr 1; funext ρ; by_cases hρ : 0 < ρ <;> simp [hρ, radialSliceProfile]
  rw [hIoi, ← integral_comp_rpow_Ioi_of_pos
    (g := fun ρ : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (ρ * τ)) *
      (radialSliceProfile F ρ : ℂ)) (p := 2) zero_lt_two]
  have hFint : Integrable (fun w : E ↦
      Complex.exp (-2 * Real.pi * Complex.I * ((‖w‖ ^ 2 : ℝ) * τ)) * (F w : ℂ)) :=
    ((Complex.continuous_exp.comp (continuous_const.mul
      ((Complex.continuous_ofReal.comp (continuous_norm.pow 2)).mul continuous_const))).mul
      (Complex.continuous_ofReal.comp hFcont)).integrable_of_hasCompactSupport
      ((hFsupp.comp_left Complex.ofReal_zero).mul_left)
  rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hFint]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr_pos : 0 < r := mem_Ioi.mp hr
  have hr_sq_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
  have hpow_r : (2 : ℝ) * r ^ ((2 : ℝ) - 1) * ((2 : ℝ)⁻¹ * (r ^ 2) ^ (((d : ℝ) - 2) / 2)) =
      r ^ (d - 1) := by
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    calc (2 : ℝ) * r * ((2 : ℝ)⁻¹ * (r ^ 2) ^ (((d : ℝ) - 2) / 2))
        = (2 * (2 : ℝ)⁻¹) * (r * (r ^ 2) ^ (((d : ℝ) - 2) / 2)) := by ring
      _ = r * (r ^ 2) ^ (((d : ℝ) - 2) / 2) := by rw [mul_inv_cancel₀ two_ne_zero, one_mul]
      _ = r * r ^ ((d : ℝ) - 2) := by
          congr 1; rw [← Real.rpow_two r, ← Real.rpow_mul hr_pos.le]; congr 1; ring
      _ = r ^ (1 + ((d : ℝ) - 2)) := by rw [Real.rpow_add hr_pos, Real.rpow_one]
      _ = r ^ (d - 1) := by
          rw [show (1 : ℝ) + ((d : ℝ) - 2) = ((d - 1 : ℕ) : ℝ) by
            rw [Nat.cast_sub hd, Nat.cast_one]; ring, Real.rpow_natCast]
  have hpull : (∫ u : sphere (0 : E) 1,
        Complex.exp (-2 * Real.pi * Complex.I * ((‖r • (u : E)‖ ^ 2 : ℝ) * τ)) *
          (F (r • (u : E)) : ℂ) ∂(volume : Measure E).toSphere) =
      Complex.exp (-2 * Real.pi * Complex.I * ((r ^ 2 : ℝ) * τ)) *
        ((∫ u : sphere (0 : E) 1, F (r • (u : E)) ∂(volume : Measure E).toSphere : ℝ) : ℂ) := by
    have hnorm : ∀ u : sphere (0 : E) 1, ‖r • (u : E)‖ = r := fun u ↦ by
      rw [norm_smul, Real.norm_of_nonneg hr_pos.le, norm_eq_of_mem_sphere u, mul_one]
    simp_rw [hnorm]; rw [integral_const_mul]; congr 1
    exact Complex.ofRealCLM.integral_comp_comm
      ((hFcont.comp (continuous_const.smul (f := fun _ ↦ r)
        continuous_subtype_val)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  rw [hpull, Real.rpow_two]
  simp only [radialSliceProfile, hr_sq_pos, ↓reduceIte, Real.sqrt_sq hr_pos.le, Complex.real_smul]
  have hpow_c : (((2 : ℝ) * r ^ ((2 : ℝ) - 1) : ℝ) : ℂ) *
      (((2 : ℝ)⁻¹ * (r ^ 2) ^ (((d : ℝ) - 2) / 2) : ℝ) : ℂ) = (((r ^ (d - 1) : ℝ)) : ℂ) := by
    rw [← Complex.ofReal_mul, hpow_r]
  rw [Complex.ofReal_mul (r := (2 : ℝ)⁻¹ * (r ^ 2) ^ (((d : ℝ) - 2) / 2))]
  calc (((2 : ℝ) * r ^ ((2 : ℝ) - 1) : ℝ) : ℂ) *
        (Complex.exp (-2 * Real.pi * Complex.I * ((r ^ 2 : ℝ) * τ)) *
          ((((2 : ℝ)⁻¹ * (r ^ 2) ^ (((d : ℝ) - 2) / 2) : ℝ) : ℂ) *
            ((∫ u : sphere (0 : E) 1, F (r • (u : E)) ∂(volume : Measure E).toSphere : ℝ) : ℂ)))
      = ((((2 : ℝ) * r ^ ((2 : ℝ) - 1) : ℝ) : ℂ) *
          (((2 : ℝ)⁻¹ * (r ^ 2) ^ (((d : ℝ) - 2) / 2) : ℝ) : ℂ)) *
        (Complex.exp (-2 * Real.pi * Complex.I * ((r ^ 2 : ℝ) * τ)) *
          ((∫ u : sphere (0 : E) 1, F (r • (u : E)) ∂(volume : Measure E).toSphere : ℝ) : ℂ)) := by
        ring
    _ = (((r ^ (d - 1) : ℝ)) : ℂ) *
        (Complex.exp (-2 * Real.pi * Complex.I * ((r ^ 2 : ℝ) * τ)) *
          ((∫ u : sphere (0 : E) 1, F (r • (u : E)) ∂(volume : Measure E).toSphere : ℝ) : ℂ)) := by
        rw [hpow_c]

/-- **Radial-slice Fourier inversion formula on spheres.** Let `E` be a nontrivial
finite-dimensional real inner product space, and let `F : E → ℝ` be continuous with compact
support vanishing in a neighborhood of the origin. If the quadratic-phase Fourier integral
`G(τ) = ∫ w : E, exp(-2 π i ‖w‖² τ) F(w) dw` is integrable on `ℝ`, then for every radius `R > 0`,
the uniform spherical average of `F` over the sphere of radius `R` is recovered by inverse
Fourier transformation of `G` at `R²`. -/
theorem integral_uniformSphereMeasure_eq_fourier_slice {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] {F : E → ℝ} (hFcont : Continuous F) (hFsupp : HasCompactSupport F)
    (hF0 : ∃ r₀ > 0, ∀ w : E, ‖w‖ < r₀ → F w = 0)
    (hG : Integrable (fun τ : ℝ ↦
      ∫ w : E, Complex.exp (-2 * Real.pi * Complex.I * ((‖w‖ ^ 2 : ℝ) * τ)) * (F w : ℂ)) volume)
    {R : ℝ} (hR : 0 < R) :
    ∫ y : sphere (0 : E) 1, F (R • (y : E)) ∂uniformSphereMeasure E =
      (2 / (((volume : Measure E).toSphere univ).toReal *
        R ^ ((Module.finrank ℝ E : ℝ) - 2))) *
      (∫ τ : ℝ, Complex.exp (2 * Real.pi * Complex.I * (R ^ 2 * τ)) *
        ∫ w : E, Complex.exp (-2 * Real.pi * Complex.I * ((‖w‖ ^ 2 : ℝ) * τ)) * (F w : ℂ)).re := by
  obtain ⟨r₀, hr₀, hFzero⟩ := hF0
  set ψ : ℝ → ℝ := radialSliceProfile F
  have hψ_cont : Continuous ψ := continuous_radialSliceProfile hFcont hr₀ hFzero
  have hψ_int : Integrable (fun ρ : ℝ ↦ (ψ ρ : ℂ)) volume :=
    (Complex.continuous_ofReal.comp hψ_cont).integrable_of_hasCompactSupport
      ((hasCompactSupport_radialSliceProfile hFsupp).comp_left Complex.ofReal_zero)
  have hFψ : 𝓕 (fun ρ : ℝ ↦ (ψ ρ : ℂ)) = fun τ : ℝ ↦
      ∫ w : E, Complex.exp (-2 * Real.pi * Complex.I * ((‖w‖ ^ 2 : ℝ) * τ)) * (F w : ℂ) :=
    funext fun τ ↦ fourier_radialSliceProfile_eq hFcont hFsupp τ
  have hinv := hψ_int.fourierInv_fourier_eq (hFψ ▸ hG)
    (Complex.continuous_ofReal.comp hψ_cont).continuousAt (v := R ^ 2)
  rw [hFψ] at hinv
  have hinv_re : (∫ τ : ℝ, Complex.exp (2 * Real.pi * Complex.I * (R ^ 2 * τ)) *
        ∫ w : E, Complex.exp (-2 * Real.pi * Complex.I * ((‖w‖ ^ 2 : ℝ) * τ)) * (F w : ℂ)).re =
      ψ (R ^ 2) := by
    have hform : 𝓕⁻ (fun τ : ℝ ↦
        ∫ w : E, Complex.exp (-2 * Real.pi * Complex.I * ((‖w‖ ^ 2 : ℝ) * τ)) * (F w : ℂ)) (R ^ 2) =
        ∫ τ : ℝ, Complex.exp (2 * Real.pi * Complex.I * (R ^ 2 * τ)) *
          ∫ w : E, Complex.exp (-2 * Real.pi * Complex.I * ((‖w‖ ^ 2 : ℝ) * τ)) * (F w : ℂ) := by
      rw [Real.fourierInv_eq]
      refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
      dsimp only
      rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
      congr 2; simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring
    rw [← hform, hinv, Complex.ofReal_re]
  have hψ_val : ψ (R ^ 2) =
      (2 : ℝ)⁻¹ * R ^ ((Module.finrank ℝ E : ℝ) - 2) *
        ∫ y : sphere (0 : E) 1, F (R • (y : E)) ∂(volume : Measure E).toSphere := by
    simp only [ψ, radialSliceProfile, sq_pos_of_pos hR, ↓reduceIte, Real.sqrt_sq hR.le]
    congr 2
    rw [← Real.rpow_two R, ← Real.rpow_mul hR.le]
    congr 1; ring
  rw [hinv_re, hψ_val, uniformSphereMeasure_def, integral_smul_measure, ENNReal.toReal_inv,
    smul_eq_mul]
  have hvol_pos : 0 < ((volume : Measure E).toSphere univ).toReal :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _))
      (measure_ne_top _ _)
  have hRpow_pos : 0 < R ^ ((Module.finrank ℝ E : ℝ) - 2) := Real.rpow_pos_of_pos hR _
  field_simp [hvol_pos.ne', hRpow_pos.ne']

/-- The canonical coordinate map `WithLp.ofLp : WithLp 2 (Fin k → EuclideanSpace ℝ (Fin d)) →
(Fin k → EuclideanSpace ℝ (Fin d))` is volume-preserving with respect to the product Lebesgue
measure on `Fin k → EuclideanSpace ℝ (Fin d)`. -/
theorem measurePreserving_ofLp_pi_euclideanSpace (k d : ℕ) :
    MeasurePreserving
      (WithLp.ofLp : WithLp 2 (Fin k → EuclideanSpace ℝ (Fin d)) →
        (Fin k → EuclideanSpace ℝ (Fin d)))
      volume volume := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let B := (Pi.orthonormalBasis (fun _ : Fin k ↦ b)).reindex (Equiv.sigmaEquivProd (Fin k) (Fin d))
  let eCLE := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d))).symm
  have he_mp : MeasurePreserving eCLE volume volume := by
    have hpar : (volume : Measure (Fin k → EuclideanSpace ℝ (Fin d)))
        (eCLE ⁻¹' (parallelepiped (B.toBasis : Fin k × Fin d → _))) = 1 := by
      have hset : eCLE ⁻¹' (parallelepiped (B.toBasis : Fin k × Fin d → _)) =
          Set.univ.pi (fun _ : Fin k ↦ parallelepiped (b.toBasis : Fin d → _)) := by
        ext x
        rw [mem_preimage, mem_univ_pi, parallelepiped_basis_eq B.toBasis]
        simp only [mem_ofPred_eq, parallelepiped_basis_eq b.toBasis]
        exact ⟨fun hx i j ↦ by
            simpa [B, b, eCLE, OrthonormalBasis.coe_toBasis_repr_apply,
              Pi.orthonormalBasis_repr] using hx (i, j),
          fun hx ⟨i, j⟩ ↦ by
            simpa [B, b, eCLE, OrthonormalBasis.coe_toBasis_repr_apply,
              Pi.orthonormalBasis_repr] using hx i j⟩
      rw [hset]
      change Measure.pi (fun _ : Fin k ↦ (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (Set.univ.pi (fun _ : Fin k ↦ parallelepiped (b.toBasis : Fin d → _))) = 1
      rw [Measure.pi_pi]
      simp [b.volume_parallelepiped]
    have : (volume.map eCLE).IsAddHaarMeasure := eCLE.isAddHaarMeasure_map volume
    have hmap_par : (volume.map eCLE) (B.toBasis.parallelepiped : Set _) = 1 := by
      rw [Measure.map_apply eCLE.continuous.measurable
        B.toBasis.parallelepiped.isCompact.measurableSet]
      exact hpar
    have hmap_eq : volume.map eCLE = volume := by
      rw [← B.addHaar_eq_volume, Module.Basis.addHaar_def]
      calc volume.map eCLE
          = (volume.map eCLE) (B.toBasis.parallelepiped : Set _) •
              Measure.addHaarMeasure B.toBasis.parallelepiped :=
            Measure.addHaarMeasure_unique (volume.map eCLE) B.toBasis.parallelepiped
        _ = Measure.addHaarMeasure B.toBasis.parallelepiped := by rw [hmap_par, one_smul]
    exact ⟨eCLE.continuous.measurable, hmap_eq⟩
  exact (show MeasurePreserving (MeasurableEquiv.toLp 2 (Fin k → EuclideanSpace ℝ (Fin d)))
    volume volume from he_mp).symm

/-- Factorization of the Lebesgue integral of a product of coordinate functions on
`WithLp 2 (Fin k → EuclideanSpace ℝ (Fin d))`. -/
theorem integral_withLp_prod_eq_prod_integral {k d : ℕ}
    (g : Fin k → EuclideanSpace ℝ (Fin d) → ℂ) :
    ∫ w : WithLp 2 (Fin k → EuclideanSpace ℝ (Fin d)), ∏ i : Fin k, g i (w.ofLp i) =
      ∏ i : Fin k, ∫ v : EuclideanSpace ℝ (Fin d), g i v := by
  have hm : MeasurePreserving
      (MeasurableEquiv.toLp 2 (Fin k → EuclideanSpace ℝ (Fin d))).symm volume volume :=
    measurePreserving_ofLp_pi_euclideanSpace k d
  have hcomp := hm.integral_comp' (g := fun x : Fin k → EuclideanSpace ℝ (Fin d) ↦ ∏ i, g i (x i))
  exact hcomp.trans (integral_fintype_prod_volume_eq_prod
    (E := fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)) g)

/-- **Radial-slice Fourier representation of the multilinear spherical average.** For continuous
compactly supported functions `f i : EuclideanSpace ℝ (Fin d) → ℝ` (`k ≥ 1, d ≥ 1`) whose
translated tensor product `w ↦ ∏ j, f j (x - w.ofLp j)` vanishes on a neighborhood of the origin
and whose quadratic-phase Fourier slice is integrable, the multilinear spherical average at radius
`R > 0` equals the normalized inverse Fourier integral of the product of one-factor quadratic-phase
integrals. -/
theorem multilinearSphericalAverage_eq_fourier_slice {k d : ℕ} (hk : 0 < k) (hd : 0 < d)
    {f : Fin k → EuclideanSpace ℝ (Fin d) → ℝ} (hfcont : ∀ i, Continuous (f i))
    (hfsupp : ∀ i, HasCompactSupport (f i)) {x : EuclideanSpace ℝ (Fin d)}
    (hvanish : ∃ r₀ > 0, ∀ w : WithLp 2 (Fin k → EuclideanSpace ℝ (Fin d)),
      ‖w‖ < r₀ → (∏ j : Fin k, f j (x - w.ofLp j)) = 0)
    (hG : Integrable (fun τ : ℝ ↦
      ∏ j : Fin k, ∫ v : EuclideanSpace ℝ (Fin d),
        Complex.exp (-2 * Real.pi * Complex.I * ((‖v‖ ^ 2 : ℝ) * τ)) * (f j (x - v) : ℂ)) volume)
    {R : ℝ} (hR : 0 < R) :
    multilinearSphericalAverage R f x =
      (2 / (((volume : Measure (WithLp 2 (Fin k → EuclideanSpace ℝ (Fin d)))).toSphere
          univ).toReal * R ^ (((k * d : ℕ) : ℝ) - 2))) *
      (∫ τ : ℝ, Complex.exp (2 * Real.pi * Complex.I * (R ^ 2 * τ)) *
        ∏ j : Fin k, ∫ v : EuclideanSpace ℝ (Fin d),
          Complex.exp (-2 * Real.pi * Complex.I * ((‖v‖ ^ 2 : ℝ) * τ)) * (f j (x - v) : ℂ)).re := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nontrivial (WithLp 2 (Fin k → EuclideanSpace ℝ (Fin d))) :=
    ⟨⟨WithLp.toLp 2 (fun _ ↦ EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)), 0, fun h ↦ by
      simpa using congrArg (fun w : WithLp 2 (Fin k → EuclideanSpace ℝ (Fin d)) ↦
        (w.ofLp ⟨0, hk⟩).ofLp ⟨0, hd⟩) h⟩⟩
  set F : WithLp 2 (Fin k → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun w ↦ ∏ j : Fin k, f j (x - w.ofLp j)
  have hFcont : Continuous F :=
    continuous_finsetProd Finset.univ fun j _ ↦ (hfcont j).comp
      (continuous_const.sub (PiLp.continuous_apply 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)) j))
  have hFsupp : HasCompactSupport F := by
    choose M hM using fun j ↦ (hfsupp j).isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    set B : ℝ := ‖x‖ + (Finset.univ.sup' Finset.univ_nonempty (fun j ↦ max (M j) 0))
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : WithLp 2 (Fin k → EuclideanSpace ℝ (Fin d))) (Real.sqrt k * B)) ?_
    intro w hw
    rw [Function.mem_support] at hw; rw [mem_closedBall_zero_iff]
    have hcoord : ∀ j : Fin k, ‖w.ofLp j‖ ≤ B := fun j ↦ by
      have hne : f j (x - w.ofLp j) ≠ 0 := fun h0 ↦ hw (Finset.prod_eq_zero (Finset.mem_univ j) h0)
      have hmem := mem_closedBall_zero_iff.mp (hM j (subset_tsupport (f j) hne))
      have htri : ‖w.ofLp j‖ ≤ ‖x‖ + ‖x - w.ofLp j‖ := by
        calc ‖w.ofLp j‖ = ‖x - (x - w.ofLp j)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖x‖ + ‖x - w.ofLp j‖ := norm_sub_le _ _
      have hle_sup := Finset.le_sup' (fun j ↦ max (M j) 0) (Finset.mem_univ j)
      linarith [le_max_left (M j) 0]
    have hB0 : 0 ≤ B := by
      have h0 := le_trans (le_max_right (M ⟨0, hk⟩) 0)
        (Finset.le_sup' (fun j ↦ max (M j) 0) (Finset.mem_univ ⟨0, hk⟩))
      linarith [norm_nonneg x]
    have hsq : ‖w‖ ^ 2 ≤ (Real.sqrt k * B) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
      calc ∑ j : Fin k, ‖w.ofLp j‖ ^ 2
          ≤ ∑ _j : Fin k, B ^ 2 := Finset.sum_le_sum fun j _ ↦
              sq_le_sq' (by linarith [norm_nonneg (w.ofLp j)]) (hcoord j)
        _ = (k : ℝ) * B ^ 2 := by simp
    nlinarith [norm_nonneg w, mul_nonneg (Real.sqrt_nonneg k) hB0]
  have hfactor : ∀ τ : ℝ,
      (∫ w : WithLp 2 (Fin k → EuclideanSpace ℝ (Fin d)),
        Complex.exp (-2 * Real.pi * Complex.I * ((‖w‖ ^ 2 : ℝ) * τ)) * (F w : ℂ)) =
      ∏ j : Fin k, ∫ v : EuclideanSpace ℝ (Fin d),
        Complex.exp (-2 * Real.pi * Complex.I * ((‖v‖ ^ 2 : ℝ) * τ)) * (f j (x - v) : ℂ) := by
    intro τ
    have hpoint : ∀ w : WithLp 2 (Fin k → EuclideanSpace ℝ (Fin d)),
        Complex.exp (-2 * Real.pi * Complex.I * ((‖w‖ ^ 2 : ℝ) * τ)) * (F w : ℂ) =
          ∏ j : Fin k,
            (Complex.exp (-2 * Real.pi * Complex.I * ((‖w.ofLp j‖ ^ 2 : ℝ) * τ)) *
              (f j (x - w.ofLp j) : ℂ)) := fun w ↦ by
      rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
      congr 1
      · congr 1; rw [PiLp.norm_sq_eq_of_L2]
        simp only [Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
      · simp [F, Complex.ofReal_prod]
    simp_rw [hpoint]
    exact integral_withLp_prod_eq_prod_integral
      (fun j v ↦ Complex.exp (-2 * Real.pi * Complex.I * ((‖v‖ ^ 2 : ℝ) * τ)) * (f j (x - v) : ℂ))
  have hfinrank : Module.finrank ℝ (WithLp 2 (Fin k → EuclideanSpace ℝ (Fin d))) = k * d := by
    rw [(WithLp.linearEquiv 2 ℝ (Fin k → EuclideanSpace ℝ (Fin d))).finrank_eq,
      Module.finrank_pi_fintype]
    simp
  have hmain := integral_uniformSphereMeasure_eq_fourier_slice hFcont hFsupp hvanish
    (hG.congr (ae_of_all _ fun τ ↦ (hfactor τ).symm)) hR
  simp_rw [hfactor, hfinrank] at hmain
  simpa [multilinearSphericalAverage_def, F] using hmain

end RadialSliceFourier

section CircleFormula

/-- Linear isometric equivalence between `WithLp 2 (Fin 2 → EuclideanSpace ℝ (Fin 1))` and
`EuclideanSpace ℝ (Fin 2)`. -/
private noncomputable def withLpFin2Fin1Equiv :
    WithLp 2 (Fin 2 → EuclideanSpace ℝ (Fin 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun y := WithLp.toLp 2 ![y.ofLp 0 0, y.ofLp 1 0]
  invFun z := WithLp.toLp 2 ![EuclideanSpace.single 0 (z.ofLp 0),
    EuclideanSpace.single 0 (z.ofLp 1)]
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp
  left_inv _ := by ext i j; fin_cases i <;> fin_cases j <;> simp
  right_inv _ := by ext i; fin_cases i <;> simp
  norm_map' y := by
    change ‖(WithLp.toLp 2 ![y.ofLp 0 0, y.ofLp 1 0] : EuclideanSpace ℝ (Fin 2))‖ = ‖y‖
    have h1 : ‖y‖ ^ 2 = (y.ofLp 0 0) ^ 2 + (y.ofLp 1 0) ^ 2 := by
      simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    have h2 : ‖(WithLp.toLp 2 ![y.ofLp 0 0, y.ofLp 1 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
        (y.ofLp 0 0) ^ 2 + (y.ofLp 1 0) ^ 2 := by
      simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    nlinarith [norm_nonneg y,
      norm_nonneg (WithLp.toLp 2 ![y.ofLp 0 0, y.ofLp 1 0] : EuclideanSpace ℝ (Fin 2))]

/-- Parametrization of the unit circle in `EuclideanSpace ℝ (Fin 2)` by `(cos t, sin t)`. -/
private noncomputable def circleUnitVec (t : ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨WithLp.toLp 2 ![Real.cos t, Real.sin t], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(WithLp.toLp 2 ![Real.cos t, Real.sin t] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos t, Real.sin t] : EuclideanSpace ℝ (Fin 2))]⟩

private lemma circleUnitVec_periodic : Function.Periodic circleUnitVec (2 * Real.pi) := fun t ↦ by
  ext i
  fin_cases i
  · simp [circleUnitVec, Real.cos_add_two_pi]
  · simp [circleUnitVec, Real.sin_add_two_pi]

private lemma integral_uniformSphereMeasure_fin_two
    (h : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ) (hh : Continuous h) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, h u
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) =
      (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), h (circleUnitVec t) := by
  let e0 : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := circleUnitVec 0
  set g : EuclideanSpace ℝ (Fin 2) → ℝ :=
    (ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator fun w ↦ h (sphereDirection e0 w)
  have hg_int : Integrable g (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
    have hcomp : IsCompact (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) := isCompact_univ
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hh.continuousOn
    refine (IntegrableOn.of_bound measure_ball_lt_top
      (hh.measurable.comp (measurable_sphereDirection e0)).aestronglyMeasurable C
      (ae_of_all _ fun w ↦ hC (sphereDirection e0 w) (mem_univ _))).integrable_indicator
      measurableSet_ball
  have hint_r : ∫ r in Ioo (0 : ℝ) 1, r = (2 : ℝ)⁻¹ := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    simp
  have hlhs_polar : ∫ w : EuclideanSpace ℝ (Fin 2), g w =
      (2 : ℝ)⁻¹ * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, h u
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere := by
    rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere g hg_int,
      show Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1 = 1 by simp]
    have hinner : ∀ r ∈ Ioi (0 : ℝ),
        r ^ 1 • ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
              g (r • (u : EuclideanSpace ℝ (Fin 2)))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere =
          (Iio (1 : ℝ)).indicator (fun r : ℝ ↦ r * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
            h u ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere) r := by
      intro r hr
      have hr_pos : 0 < r := mem_Ioi.mp hr
      have hnorm : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          ‖r • (u : EuclideanSpace ℝ (Fin 2))‖ = r := fun u ↦ by
        rw [norm_smul, Real.norm_of_nonneg hr_pos.le, norm_eq_of_mem_sphere u, mul_one]
      by_cases hr1 : r < 1
      · rw [indicator_of_mem (mem_Iio.mpr hr1), pow_one, smul_eq_mul]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        have hmem : r • (u : EuclideanSpace ℝ (Fin 2)) ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
          rw [mem_ball_zero_iff, hnorm u]; exact hr1
        simp only [g, indicator_of_mem hmem, sphereDirection_smul_of_pos e0 hr_pos]
      · rw [indicator_of_notMem (by simpa using hr1)]
        have hzero : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
            g (r • (u : EuclideanSpace ℝ (Fin 2))) = 0 := fun u ↦ by
          have hnmem : r • (u : EuclideanSpace ℝ (Fin 2)) ∉
              ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
            rw [mem_ball_zero_iff, hnorm u]; exact hr1
          simp [g, indicator_of_notMem hnmem]
        simp [hzero]
    rw [setIntegral_congr_fun measurableSet_Ioi hinner, setIntegral_indicator measurableSet_Iio,
      Ioi_inter_Iio, integral_mul_const, hint_r]
  have hrhs_polar : ∫ w : EuclideanSpace ℝ (Fin 2), g w =
      (2 : ℝ)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), h (circleUnitVec t) := by
    let me : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
      (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm.trans
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
    have hme_mp : MeasurePreserving me volume volume :=
      (PiLp.volume_preserving_toLp (Fin 2)).comp
        (volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm
    have hme_polar : ∀ r t : ℝ,
        me (polarCoord.symm (r, t)) = r • (circleUnitVec t : EuclideanSpace ℝ (Fin 2)) :=
      fun r t ↦ by ext i; fin_cases i <;> simp [me, MeasurableEquiv.piFinTwo, circleUnitVec]
    rw [← hme_mp.integral_comp' (g := g),
      ← integral_comp_polarCoord_symm (fun p : ℝ × ℝ ↦ g (me p))]
    have hcongr : ∀ p ∈ polarCoord.target, p.1 • g (me (polarCoord.symm p)) =
        ((Iio (1 : ℝ)).indicator (fun r : ℝ ↦ r) p.1) * h (circleUnitVec p.2) := by
      rintro ⟨r, t⟩ ⟨hr, _⟩
      have hr_pos : 0 < r := mem_Ioi.mp hr
      rw [hme_polar r t]
      have hnorm : ‖r • (circleUnitVec t : EuclideanSpace ℝ (Fin 2))‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr_pos.le, norm_eq_of_mem_sphere (circleUnitVec t),
          mul_one]
      by_cases hr1 : r < 1
      · have hmem : r • (circleUnitVec t : EuclideanSpace ℝ (Fin 2)) ∈
            ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
          rw [mem_ball_zero_iff, hnorm]; exact hr1
        simp only [g, indicator_of_mem hmem, indicator_of_mem (mem_Iio.mpr hr1),
          sphereDirection_smul_of_pos e0 hr_pos, smul_eq_mul]
      · have hnmem : r • (circleUnitVec t : EuclideanSpace ℝ (Fin 2)) ∉
            ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
          rw [mem_ball_zero_iff, hnorm]; exact hr1
        have hnotIio : r ∉ Iio (1 : ℝ) := by simpa using hr1
        simp only [g, indicator_of_notMem hnmem, indicator_of_notMem hnotIio, smul_zero, zero_mul]
    rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hcongr, polarCoord_target,
      Measure.volume_eq_prod, setIntegral_prod_mul
        (f := (Iio (1 : ℝ)).indicator (fun r : ℝ ↦ r))
        (g := fun t : ℝ ↦ h (circleUnitVec t)) (Ioi (0 : ℝ)) (Ioo (-Real.pi) Real.pi),
      setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, hint_r,
      ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hper : Function.Periodic (fun t : ℝ ↦ h (circleUnitVec t)) (2 * Real.pi) :=
      fun t ↦ congrArg h (circleUnitVec_periodic t)
    have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
    rw [show (-Real.pi) + 2 * Real.pi = Real.pi by ring, zero_add] at hshift
    rw [hshift]
  have hvol_univ : ((volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere univ).toReal =
      2 * Real.pi := by
    rw [TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin]
    norm_num [Real.Gamma_one]
    exact Real.pi_pos.le
  rw [uniformSphereMeasure_def, integral_smul_measure, ENNReal.toReal_inv, hvol_univ, smul_eq_mul]
  have hEq : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, h u
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere =
      ∫ t in (0 : ℝ)..(2 * Real.pi), h (circleUnitVec t) := by
    linarith [hlhs_polar.symm.trans hrhs_polar]
  rw [hEq]

/-- **Circular average formula in dimension `d = 1, k = 2`.** For continuous functions
`f, g : EuclideanSpace ℝ (Fin 1) → ℝ` and any radius `R : ℝ`, the bilinear spherical average
equals the normalized angular integral over `[0, 2π]`. -/
theorem bilinearSphericalAverage_fin_one_eq_intervalIntegral (R : ℝ)
    {f g : EuclideanSpace ℝ (Fin 1) → ℝ} (hf : Continuous f) (hg : Continuous g)
    (x : EuclideanSpace ℝ (Fin 1)) :
    bilinearSphericalAverage R f g x =
      (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
        f (x - R • EuclideanSpace.single 0 (Real.cos t)) *
          g (x - R • EuclideanSpace.single 0 (Real.sin t)) := by
  rw [bilinearSphericalAverage_eq_integral]
  set Φ := withLpFin2Fin1Equiv
  let h : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ := fun u ↦
    f (x - R • EuclideanSpace.single 0 (u.1.ofLp 0)) *
      g (x - R • EuclideanSpace.single 0 (u.1.ofLp 1))
  have hsingle : Continuous (fun a : ℝ ↦ (EuclideanSpace.single (0 : Fin 1) a :
      EuclideanSpace ℝ (Fin 1))) := by
    have heq : (fun a : ℝ ↦ (EuclideanSpace.single (0 : Fin 1) a : EuclideanSpace ℝ (Fin 1))) =
        fun a : ℝ ↦ a • (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
      funext a; ext i; fin_cases i; simp
    rw [heq]
    exact continuous_id.smul continuous_const
  have hh : Continuous h := by
    have h0 : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ u.1.ofLp 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_subtype_val
    have h1 : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ u.1.ofLp 1) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_subtype_val
    exact (hf.comp (continuous_const.sub (continuous_const.smul (f := fun _ ↦ R)
      (hsingle.comp h0)))).mul
      (hg.comp (continuous_const.sub (continuous_const.smul (f := fun _ ↦ R) (hsingle.comp h1))))
  let Φsphere : sphere (0 : WithLp 2 (Fin 2 → EuclideanSpace ℝ (Fin 1))) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Subtype.map Φ fun y hy ↦ by simpa using hy
  have hmeas : Measurable Φsphere := Φ.continuous.measurable.subtype_map _
  have hint := integral_map
    (μ := uniformSphereMeasure (WithLp 2 (Fin 2 → EuclideanSpace ℝ (Fin 1))))
    hmeas.aemeasurable hh.aestronglyMeasurable
  have hmap' : (uniformSphereMeasure (WithLp 2 (Fin 2 → EuclideanSpace ℝ (Fin 1)))).map Φsphere =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) := Φ.map_uniformSphereMeasure
  rw [hmap'] at hint
  have hcomp : ∀ y : sphere (0 : WithLp 2 (Fin 2 → EuclideanSpace ℝ (Fin 1))) 1,
      h (Φsphere y) = f (x - R • y.1.ofLp 0) * g (x - R • y.1.ofLp 1) := fun y ↦ by
    have hy0 : EuclideanSpace.single (0 : Fin 1) ((y.1.ofLp 0).ofLp 0) = y.1.ofLp 0 := by
      ext j; fin_cases j; simp
    have hy1 : EuclideanSpace.single (0 : Fin 1) ((y.1.ofLp 1).ofLp 0) = y.1.ofLp 1 := by
      ext j; fin_cases j; simp
    change f (x - R • EuclideanSpace.single 0 ((Φsphere y).1.ofLp 0)) *
        g (x - R • EuclideanSpace.single 0 ((Φsphere y).1.ofLp 1)) = _
    have hcoe0 : (Φsphere y).1.ofLp 0 = (y.1.ofLp 0).ofLp 0 := rfl
    have hcoe1 : (Φsphere y).1.ofLp 1 = (y.1.ofLp 1).ofLp 0 := rfl
    rw [hcoe0, hcoe1, hy0, hy1]
  have hlhs : (∫ y : sphere (0 : WithLp 2 (Fin 2 → EuclideanSpace ℝ (Fin 1))) 1,
        f (x - R • y.1.ofLp 0) * g (x - R • y.1.ofLp 1)
        ∂uniformSphereMeasure (WithLp 2 (Fin 2 → EuclideanSpace ℝ (Fin 1)))) =
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, h u
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) := by
    rw [hint]
    exact integral_congr_ae (ae_of_all _ fun y ↦ (hcomp y).symm)
  rw [hlhs, integral_uniformSphereMeasure_fin_two h hh]
  simp [h, circleUnitVec]

end CircleFormula

section Witnesses

/-- Non-vacuity witness: on `EuclideanSpace ℝ (Fin 1)`, the bilinear spherical average of the
constant-one functions equals `1` at every radius and center. -/
theorem bilinearSphericalAverage_const_one_fin_one (R : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    bilinearSphericalAverage R (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) x = 1 := by
  rw [bilinearSphericalAverage_fin_one_eq_intervalIntegral R continuous_const continuous_const]
  simp [mul_assoc]

/-- Non-vacuity witness: on `EuclideanSpace ℝ (Fin 2)`, the lacunary bilinear spherical maximal
operator on constant-one functions equals `1`. -/
theorem lacunaryBilinearSphericalMaximal_const_one_fin_two (x : EuclideanSpace ℝ (Fin 2)) :
    lacunaryBilinearSphericalMaximal (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) x = 1 := by
  have : Nontrivial (WithLp 2 (Fin 2 → EuclideanSpace ℝ (Fin 2))) :=
    ⟨⟨WithLp.toLp 2 (fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)), 0, fun h ↦ by
      simpa using congrArg (fun w : WithLp 2 (Fin 2 → EuclideanSpace ℝ (Fin 2)) ↦
        (w.ofLp 0).ofLp 0) h⟩⟩
  have havg : ∀ R : ℝ, multilinearSphericalAverage R ![fun _ ↦ (1 : ℝ), fun _ ↦ (1 : ℝ)] x = 1 :=
    fun R ↦ by simp [multilinearSphericalAverage_def, Fin.prod_univ_two]
  rw [lacunaryBilinearSphericalMaximal_def, lacunaryMultilinearSphericalMaximal_def,
    sphericalMaximalSet_def]
  refine le_antisymm (iSup₂_le fun R _ ↦ by simp [havg R]) ?_
  simpa [havg 1] using le_biSup
    (fun R ↦ ‖multilinearSphericalAverage R ![fun _ ↦ (1 : ℝ), fun _ ↦ (1 : ℝ)] x‖ₑ)
    (show (1 : ℝ) ∈ dyadicRadiiSet from ⟨0, by simp⟩)

/-- Negative witness: on `EuclideanSpace ℝ (Fin 2)`, the lacunary bilinear spherical maximal
operator on zero functions equals `0`. -/
theorem lacunaryBilinearSphericalMaximal_zero_fin_two (x : EuclideanSpace ℝ (Fin 2)) :
    lacunaryBilinearSphericalMaximal (fun _ ↦ (0 : ℝ)) (fun _ ↦ (0 : ℝ)) x = 0 := by
  rw [lacunaryBilinearSphericalMaximal_def, lacunaryMultilinearSphericalMaximal_def,
    sphericalMaximalSet_def]
  simp [multilinearSphericalAverage_def, Fin.prod_univ_two]

end Witnesses
end PaperLib.MeasureTheory
