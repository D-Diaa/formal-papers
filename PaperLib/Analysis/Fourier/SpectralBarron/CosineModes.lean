module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.Basic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Multidimensional Cosine Modes and Differential Calculus on the Unit Cube

This module defines the closed and open unit cubes $[0, 1]^d$ and $(0, 1)^d$ in
`EuclideanSpace ℝ (Fin d)` and develops the unnormalized multidimensional Fourier-cosine modes
`cosineMode k x = ∏ i : Fin d, Real.cos (Real.pi * (k i : ℝ) * x i)` together with their
regularity, symmetries, Neumann boundary derivatives, Fréchet derivatives, Euclidean Laplacian,
and product-to-sum algebra.

## Main declarations

* `unitClosedCube`, `unitOpenCube`, `unitOpenCubeOpens`: the closed and open unit cubes
  $[0, 1]^d$ and $(0, 1)^d$ in `EuclideanSpace ℝ (Fin d)`, together with compactness,
  volume `volume_unitOpenCube`, probability measure instance, and Fubini factorization
  `setIntegral_unitOpenCube_prod`.
* `cosineMode`, `cosineMode_zero`, `abs_cosineMode_le_one`, `cosineMode_apply_zero`,
  `contDiff_cosineMode`, `continuous_cosineMode`: unnormalized multidimensional cosine modes,
  smoothness, bounds, coordinatewise evenness (`cosineMode_update_neg`) and $2$-periodicity
  (`cosineMode_update_add_two`).
* `hasDerivAt_cosineMode_update`, `deriv_cosineMode_update_zero`, `deriv_cosineMode_update_one`,
  `iteratedDeriv_two_cosineMode_update`, `sum_iteratedDeriv_two_cosineMode`,
  `hasFDerivAt_cosineMode`, `gradient_cosineMode_apply`, `norm_fderiv_cosineMode_le`,
  `norm_fderiv_fderiv_cosineMode_le`, `laplacian_cosineMode`: exact first- and second-order
  differential calculus and uniform derivative bounds.
* `cosineModeCombine`, `cosineMode_mul_cosineMode`: multidimensional product-to-sum formula.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Gradient Laplacian Real

namespace SpectralBarron

section UnitCube

/-- The closed unit cube $[0, 1]^d$ in `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def unitClosedCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Icc (0 : ℝ) 1}

/-- Definitional expansion of `unitClosedCube`. -/
lemma unitClosedCube_def (d : ℕ) :
    unitClosedCube d = {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Icc (0 : ℝ) 1} := rfl

/-- Membership characterization for `unitClosedCube`. -/
@[simp, grind =]
lemma mem_unitClosedCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitClosedCube d ↔ ∀ i, x i ∈ Icc (0 : ℝ) 1 := Iff.rfl

/-- The open unit cube $(0, 1)^d$ in `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def unitOpenCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Ioo (0 : ℝ) 1}

/-- Definitional expansion of `unitOpenCube`. -/
lemma unitOpenCube_def (d : ℕ) :
    unitOpenCube d = {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Ioo (0 : ℝ) 1} := rfl

/-- Membership characterization for `unitOpenCube`. -/
@[simp, grind =]
lemma mem_unitOpenCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitOpenCube d ↔ ∀ i, x i ∈ Ioo (0 : ℝ) 1 := Iff.rfl

/-- The open unit cube $(0, 1)^d$ is open in `EuclideanSpace ℝ (Fin d)`. -/
lemma isOpen_unitOpenCube (d : ℕ) : IsOpen (unitOpenCube d) := by
  have heq : unitOpenCube d =
      ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' Ioo 0 1 := by
    ext x; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)

/-- The open unit cube $(0, 1)^d$ bundled as an `Opens (EuclideanSpace ℝ (Fin d))`. -/
@[expose] def unitOpenCubeOpens (d : ℕ) : Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨unitOpenCube d, isOpen_unitOpenCube d⟩

/-- Carrier of `unitOpenCubeOpens`. -/
@[simp, grind =]
lemma coe_unitOpenCubeOpens (d : ℕ) :
    (unitOpenCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) = unitOpenCube d := rfl

/-- The closed unit cube $[0, 1]^d$ is closed. -/
lemma isClosed_unitClosedCube (d : ℕ) : IsClosed (unitClosedCube d) := by
  have heq : unitClosedCube d =
      ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' Icc 0 1 := by
    ext x; simp
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)

/-- The closed unit cube $[0, 1]^d$ is compact. -/
lemma isCompact_unitClosedCube (d : ℕ) : IsCompact (unitClosedCube d) := by
  have himg : unitClosedCube d =
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm '' Set.univ.pi (fun _ : Fin d ↦ Icc (0 : ℝ) 1) := by
    ext x
    simp only [mem_unitClosedCube_iff, mem_image, mem_univ_pi]
    exact ⟨fun hx ↦ ⟨WithLp.ofLp x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ by subst hyx; exact hy⟩
  rw [himg]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ))

/-- Compactness typeclass instance on the subtype `unitClosedCube d`. -/
instance instCompactSpaceUnitClosedCube (d : ℕ) : CompactSpace (unitClosedCube d) :=
  isCompact_iff_compactSpace.mp (isCompact_unitClosedCube d)

/-- The origin belongs to `unitClosedCube d`. -/
lemma zero_mem_unitClosedCube (d : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ unitClosedCube d :=
  fun _ ↦ ⟨le_rfl, zero_le_one⟩

/-- The closed unit cube $[0, 1]^d$ is nonempty. -/
lemma nonempty_unitClosedCube (d : ℕ) : (unitClosedCube d).Nonempty :=
  ⟨0, zero_mem_unitClosedCube d⟩

/-- The midpoint $(1/2, \dots, 1/2)$ belongs to `unitOpenCube d`. -/
lemma half_mem_unitOpenCube (d : ℕ) :
    (WithLp.toLp 2 fun _ : Fin d ↦ (1 / 2 : ℝ)) ∈ unitOpenCube d :=
  fun _ ↦ ⟨by norm_num, by norm_num⟩

/-- The open unit cube $(0, 1)^d$ is nonempty. -/
lemma nonempty_unitOpenCube (d : ℕ) : (unitOpenCube d).Nonempty :=
  ⟨_, half_mem_unitOpenCube d⟩

/-- The open unit cube is contained in the closed unit cube. -/
lemma unitOpenCube_subset_unitClosedCube (d : ℕ) : unitOpenCube d ⊆ unitClosedCube d :=
  fun _ hx i ↦ Ioo_subset_Icc_self (hx i)

/-- The closure of the open unit cube $(0, 1)^d$ is $[0, 1]^d$. -/
lemma closure_unitOpenCube (d : ℕ) : closure (unitOpenCube d) = unitClosedCube d := by
  refine Subset.antisymm (closure_minimal (unitOpenCube_subset_unitClosedCube d)
    (isClosed_unitClosedCube d)) fun x hx ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  let δ : ℝ := min (1 / 2) (ε / (2 * (d + 1 : ℝ)))
  have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδhalf : δ ≤ 1 / 2 := min_le_left _ _
  let y : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun i ↦ (1 - δ) * x i + δ * (1 / 2 : ℝ)
  refine ⟨y, fun i ↦ ?_, ?_⟩
  · have hxi := hx i
    change 0 < (1 - δ) * x i + δ * (1 / 2 : ℝ) ∧ (1 - δ) * x i + δ * (1 / 2 : ℝ) < 1
    constructor <;> nlinarith [hxi.1, hxi.2]
  · rw [dist_eq_norm, EuclideanSpace.norm_eq]
    have hcoord : ∀ i : Fin d, ‖x i - y i‖ ≤ δ := fun i ↦ by
      have hxi := hx i
      have hdiff : x i - y i = δ * (x i - 1 / 2) := by
        change x i - ((1 - δ) * x i + δ * (1 / 2 : ℝ)) = δ * (x i - 1 / 2); ring
      rw [hdiff, Real.norm_eq_abs, abs_mul, abs_of_pos hδpos]
      have habs : |x i - 1 / 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hxi.1, hxi.2]
      exact mul_le_of_le_one_right hδpos.le habs
    have hsum : ∑ i : Fin d, ‖x i - y i‖ ^ 2 ≤ (d : ℝ) * δ ^ 2 := by
      calc ∑ i : Fin d, ‖x i - y i‖ ^ 2
          ≤ ∑ _i : Fin d, δ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            gcongr; exact hcoord i
        _ = (d : ℝ) * δ ^ 2 := by simp
    have hsq : Real.sqrt (∑ i : Fin d, ‖x i - y i‖ ^ 2) ≤ (d + 1 : ℝ) * δ := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      calc ∑ i : Fin d, ‖x i - y i‖ ^ 2 ≤ (d : ℝ) * δ ^ 2 := hsum
        _ ≤ (d + 1 : ℝ) ^ 2 * δ ^ 2 := by
            gcongr; nlinarith [Nat.cast_nonneg (α := ℝ) d]
        _ = ((d + 1 : ℝ) * δ) ^ 2 := by ring
    have hδle : δ ≤ ε / (2 * (d + 1 : ℝ)) := min_le_right _ _
    have hprod : (d + 1 : ℝ) * δ ≤ ε / 2 := by
      calc (d + 1 : ℝ) * δ ≤ (d + 1 : ℝ) * (ε / (2 * (d + 1 : ℝ))) := by gcongr
        _ = ε / 2 := by field_simp
    have hnorm : √(∑ i : Fin d, ‖(x - y) i‖ ^ 2) = √(∑ i : Fin d, ‖x i - y i‖ ^ 2) := rfl
    rw [hnorm]
    linarith

/-- Measure-preserving identification of `volume.restrict (unitOpenCube d)` with the product
measure `Measure.pi (fun _ : Fin d ↦ volume.restrict (Ioo 0 1))`. -/
lemma measurePreserving_ofLp_unitOpenCube (d : ℕ) :
    MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
      (volume.restrict (unitOpenCube d))
      (Measure.pi fun _ : Fin d ↦ volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hpre : (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
      (Set.univ.pi fun _ : Fin d ↦ Ioo (0 : ℝ) 1) = unitOpenCube d := by
    ext x; simp
  rw [← Measure.restrict_pi_pi, ← volume_pi, ← hpre]
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).restrict_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)

/-- The Lebesgue measure of `unitOpenCube d` is `1`. -/
@[simp]
lemma volume_unitOpenCube (d : ℕ) : volume (unitOpenCube d) = 1 := by
  have h := (measurePreserving_ofLp_unitOpenCube d).measure_preimage
    (MeasurableSet.univ (α := Fin d → ℝ)).nullMeasurableSet
  simp only [preimage_univ, Measure.restrict_apply_univ] at h
  rw [h, show (univ : Set (Fin d → ℝ)) = univ.pi fun _ ↦ univ by simp, Measure.pi_pi]
  simp [Real.volume_Ioo]

/-- `volume.restrict (unitOpenCube d)` is a probability measure. -/
instance instIsProbabilityMeasureUnitOpenCube (d : ℕ) :
    IsProbabilityMeasure (volume.restrict (unitOpenCube d)) where
  measure_univ := by simp

/-- Fubini factorization of an integral of a coordinate product over `unitOpenCube d`. -/
lemma setIntegral_unitOpenCube_prod {d : ℕ} (f : Fin d → ℝ → ℝ) :
    ∫ x in unitOpenCube d, ∏ i : Fin d, f i (x i) =
      ∏ i : Fin d, ∫ t in Ioo (0 : ℝ) 1, f i t := by
  rw [← integral_fintype_prod_eq_prod
      (μ := fun _ : Fin d ↦ volume.restrict (Ioo (0 : ℝ) 1)) f,
    ← (measurePreserving_ofLp_unitOpenCube d).integral_comp
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding]
  rfl

end UnitCube

/-! ### Multidimensional cosine modes and differential calculus -/

section CosineModes

/-- Unnormalized multidimensional cosine mode
$\Phi_k(x) = \prod_{i=1}^d \cos(\pi k_i x_i)$ on `EuclideanSpace ℝ (Fin d)`. -/
def cosineMode {d : ℕ} (k : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, Real.cos (π * (k i : ℝ) * x i)

/-- Definitional expansion of `cosineMode`. -/
lemma cosineMode_def {d : ℕ} (k : Fin d → ℕ) :
    cosineMode k = fun x ↦ ∏ i : Fin d, Real.cos (π * (k i : ℝ) * x i) := (rfl)

/-- Pointwise evaluation of `cosineMode`. -/
@[grind =]
lemma cosineMode_apply {d : ℕ} (k : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    cosineMode k x = ∏ i : Fin d, Real.cos (π * (k i : ℝ) * x i) := (rfl)

/-- The zero-frequency cosine mode is identically `1`. -/
@[simp, grind =]
lemma cosineMode_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    cosineMode (0 : Fin d → ℕ) x = 1 := by
  simp [cosineMode]

/-- Every cosine mode evaluates to `1` at the origin. -/
@[simp, grind =]
lemma cosineMode_apply_zero {d : ℕ} (k : Fin d → ℕ) :
    cosineMode k 0 = 1 := by
  simp [cosineMode]

/-- Uniform bound $|\Phi_k(x)| \le 1$ on $\mathbb{R}^d$. -/
lemma abs_cosineMode_le_one {d : ℕ} (k : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    |cosineMode k x| ≤ 1 := by
  rw [cosineMode_apply, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ Real.abs_cos_le_one _)

/-- Uniform norm bound $\|\Phi_k(x)\| \le 1$ on $\mathbb{R}^d$. -/
lemma norm_cosineMode_le_one {d : ℕ} (k : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖cosineMode k x‖ ≤ 1 := by
  simpa only [Real.norm_eq_abs] using abs_cosineMode_le_one k x

/-- Every multidimensional cosine mode is globally $C^\infty$. -/
lemma contDiff_cosineMode {d : ℕ} (k : Fin d → ℕ) : ContDiff ℝ ∞ (cosineMode k) :=
  contDiff_prod fun i _ ↦ by
    have hc : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    exact Real.contDiff_cos.comp (contDiff_const.mul hc)

/-- Every multidimensional cosine mode is continuous on $\mathbb{R}^d$. -/
lemma continuous_cosineMode {d : ℕ} (k : Fin d → ℕ) : Continuous (cosineMode k) :=
  (contDiff_cosineMode k).continuous

/-- Coordinatewise evenness of `cosineMode`: negating the `i`-th coordinate leaves `cosineMode k`
unchanged. -/
lemma cosineMode_update_neg {d : ℕ} (k : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) (t : ℝ) :
    cosineMode k (WithLp.toLp 2 (Function.update x.ofLp i (-t))) =
      cosineMode k (WithLp.toLp 2 (Function.update x.ofLp i t)) := by
  classical
  simp only [cosineMode_apply]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hji : j = i
  · subst hji; simp [Function.update_self, Real.cos_neg]
  · simp [Function.update_of_ne hji]

/-- Coordinatewise $2$-periodicity of `cosineMode`: shifting the `i`-th coordinate by $2$ leaves
`cosineMode k` unchanged. -/
lemma cosineMode_update_add_two {d : ℕ} (k : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) (t : ℝ) :
    cosineMode k (WithLp.toLp 2 (Function.update x.ofLp i (t + 2))) =
      cosineMode k (WithLp.toLp 2 (Function.update x.ofLp i t)) := by
  classical
  simp only [cosineMode_apply]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hji : j = i
  · subst hji
    simp only [Function.update_self]
    have harg : π * (k j : ℝ) * (t + 2) = π * (k j : ℝ) * t + (k j : ℕ) * (2 * π) := by ring
    rw [harg, Real.cos_add_nat_mul_two_pi]
  · simp [Function.update_of_ne hji]

/-- Factor out the `i`-th coordinate from `cosineMode k`. -/
lemma cosineMode_split {d : ℕ} (k : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    cosineMode k x =
      (∏ j ∈ Finset.univ.erase i, Real.cos (π * (k j : ℝ) * x j)) *
        Real.cos (π * (k i : ℝ) * x i) := by
  rw [cosineMode_apply, mul_comm, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]

/-- Evaluation of `cosineMode k` along a coordinate slice `t ↦ update x i t`. -/
lemma cosineMode_update {d : ℕ} (k : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) (t : ℝ) :
    cosineMode k (WithLp.toLp 2 (Function.update x.ofLp i t)) =
      (∏ j ∈ Finset.univ.erase i, Real.cos (π * (k j : ℝ) * x j)) *
        Real.cos (π * (k i : ℝ) * t) := by
  classical
  rw [cosineMode_split k _ i]
  congr 1
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    change Real.cos (π * (k j : ℝ) * Function.update x.ofLp i t j) = _
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  · change Real.cos (π * (k i : ℝ) * Function.update x.ofLp i t i) = _
    rw [Function.update_self]

/-- Exact first partial derivative of `cosineMode k` along coordinate `i`. -/
lemma hasDerivAt_cosineMode_update {d : ℕ} (k : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ cosineMode k (WithLp.toLp 2 (Function.update x.ofLp i s)))
      (-(π * (k i : ℝ)) *
        (∏ j ∈ Finset.univ.erase i, Real.cos (π * (k j : ℝ) * x j)) *
          Real.sin (π * (k i : ℝ) * t)) t := by
  simp_rw [cosineMode_update]
  have h1 : HasDerivAt (fun s : ℝ ↦ π * (k i : ℝ) * s) (π * (k i : ℝ)) t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul (π * (k i : ℝ))
  have h2 := ((Real.hasDerivAt_cos (π * (k i : ℝ) * t)).comp t h1).const_mul
    (∏ j ∈ Finset.univ.erase i, Real.cos (π * (k j : ℝ) * x j))
  have hfn : (fun y ↦ (∏ j ∈ Finset.univ.erase i, Real.cos (π * (k j : ℝ) * x j)) *
      (Real.cos ∘ fun s ↦ π * (k i : ℝ) * s) y) =
      fun s ↦ (∏ j ∈ Finset.univ.erase i, Real.cos (π * (k j : ℝ) * x j)) *
        Real.cos (π * (k i : ℝ) * s) := rfl
  rw [hfn] at h2
  convert h2 using 1; ring

/-- First partial derivative formula for `cosineMode k`. -/
lemma deriv_cosineMode_update {d : ℕ} (k : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) (t : ℝ) :
    deriv (fun s : ℝ ↦ cosineMode k (WithLp.toLp 2 (Function.update x.ofLp i s))) t =
      -(π * (k i : ℝ)) *
        (∏ j ∈ Finset.univ.erase i, Real.cos (π * (k j : ℝ) * x j)) *
          Real.sin (π * (k i : ℝ) * t) :=
  (hasDerivAt_cosineMode_update k x i t).deriv

/-- Homogeneous Neumann boundary condition at $x_i = 0$. -/
@[simp]
lemma deriv_cosineMode_update_zero {d : ℕ} (k : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) :
    deriv (fun s : ℝ ↦ cosineMode k (WithLp.toLp 2 (Function.update x.ofLp i s))) 0 = 0 := by
  rw [deriv_cosineMode_update, mul_zero, Real.sin_zero, mul_zero]

/-- Homogeneous Neumann boundary condition at $x_i = 1$. -/
@[simp]
lemma deriv_cosineMode_update_one {d : ℕ} (k : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) :
    deriv (fun s : ℝ ↦ cosineMode k (WithLp.toLp 2 (Function.update x.ofLp i s))) 1 = 0 := by
  rw [deriv_cosineMode_update, mul_one, mul_comm π _, Real.sin_nat_mul_pi, mul_zero]

/-- Exact second partial derivative of `cosineMode k` along coordinate `i`. -/
lemma iteratedDeriv_two_cosineMode_update {d : ℕ} (k : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) :
    iteratedDeriv 2 (fun s : ℝ ↦ cosineMode k (WithLp.toLp 2 (Function.update x.ofLp i s))) (x i) =
      -(π ^ 2 * (k i : ℝ) ^ 2) * cosineMode k x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have heq : deriv (fun s : ℝ ↦ cosineMode k (WithLp.toLp 2 (Function.update x.ofLp i s))) =
      fun s : ℝ ↦ -(π * (k i : ℝ)) *
        (∏ j ∈ Finset.univ.erase i, Real.cos (π * (k j : ℝ) * x j)) *
          Real.sin (π * (k i : ℝ) * s) :=
    funext (deriv_cosineMode_update k x i)
  rw [heq]
  have h1 : HasDerivAt (fun s : ℝ ↦ π * (k i : ℝ) * s) (π * (k i : ℝ)) (x i) := by
    simpa [mul_one] using (hasDerivAt_id (x i)).const_mul (π * (k i : ℝ))
  have h2 := ((Real.hasDerivAt_sin (π * (k i : ℝ) * x i)).comp (x i) h1).const_mul
    (-(π * (k i : ℝ)) * ∏ j ∈ Finset.univ.erase i, Real.cos (π * (k j : ℝ) * x j))
  have hfn : (fun y ↦ (-(π * (k i : ℝ)) *
        ∏ j ∈ Finset.univ.erase i, Real.cos (π * (k j : ℝ) * x j)) *
      (Real.sin ∘ fun s ↦ π * (k i : ℝ) * s) y) =
      fun s ↦ -(π * (k i : ℝ)) *
        (∏ j ∈ Finset.univ.erase i, Real.cos (π * (k j : ℝ) * x j)) *
          Real.sin (π * (k i : ℝ) * s) := rfl
  rw [hfn] at h2
  rw [h2.deriv, cosineMode_split k x i]
  ring

/-- Sum of second partial derivatives (coordinate Laplacian) of `cosineMode k`. -/
theorem sum_iteratedDeriv_two_cosineMode {d : ℕ} (k : Fin d → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d,
        iteratedDeriv 2 (fun s : ℝ ↦ cosineMode k (WithLp.toLp 2 (Function.update x.ofLp i s)))
          (x i) =
      -(π ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2) * cosineMode k x := by
  simp_rw [iteratedDeriv_two_cosineMode_update, ← Finset.sum_mul, neg_mul, Finset.sum_neg_distrib,
    ← Finset.mul_sum, ← neg_mul]

/-- Product rule for `HasFDerivAt` over a finite set of real-valued functions. -/
private lemma hasFDerivAt_finset_prod {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset ι) (f : ι → E → ℝ) (f' : ι → E →L[ℝ] ℝ) (x : E)
    (hf : ∀ i ∈ s, HasFDerivAt (f i) (f' i) x) :
    HasFDerivAt (fun y ↦ ∏ i ∈ s, f i y)
      (∑ i ∈ s, (∏ j ∈ s.erase i, f j x) • f' i) x := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact hasFDerivAt_const 1 x
  | @insert a s ha ih =>
    have hfa : HasFDerivAt (f a) (f' a) x := hf a (Finset.mem_insert_self a s)
    have hfs := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hmul := hfa.mul hfs
    have hfn : (fun y ↦ ∏ i ∈ insert a s, f i y) =
        fun y ↦ f a y * ∏ i ∈ s, f i y := by
      ext y; exact Finset.prod_insert ha
    rw [hfn]
    convert hmul using 1
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.smul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha]), smul_smul]

/-- Exact Fréchet derivative of `cosineMode k` at `x`. -/
lemma hasFDerivAt_cosineMode {d : ℕ} (k : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (cosineMode k)
      (∑ i : Fin d,
        (-(π * (k i : ℝ)) *
          (∏ j ∈ Finset.univ.erase i, Real.cos (π * (k j : ℝ) * x j)) *
            Real.sin (π * (k i : ℝ) * x i)) •
          EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  have hcoord : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.cos (π * (k i : ℝ) * y i))
        ((-Real.sin (π * (k i : ℝ) * x i) * (π * (k i : ℝ))) •
          EuclideanSpace.proj (𝕜 := ℝ) i) x := fun i _ ↦ by
    have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ π * (k i : ℝ) * y i)
        ((π * (k i : ℝ)) • EuclideanSpace.proj (𝕜 := ℝ) i) x :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt).const_mul (π * (k i : ℝ))
    have hcos := (Real.hasDerivAt_cos (π * (k i : ℝ) * x i)).comp_hasFDerivAt x hlin
    have hfn : (Real.cos ∘ fun y : EuclideanSpace ℝ (Fin d) ↦ π * (k i : ℝ) * y i) =
        fun y ↦ Real.cos (π * (k i : ℝ) * y i) := rfl
    rw [hfn, smul_smul] at hcos
    exact hcos
  have hprod := hasFDerivAt_finset_prod Finset.univ
    (fun i (y : EuclideanSpace ℝ (Fin d)) ↦ Real.cos (π * (k i : ℝ) * y i))
    (fun i ↦ (-Real.sin (π * (k i : ℝ) * x i) * (π * (k i : ℝ))) •
      EuclideanSpace.proj (𝕜 := ℝ) i) x hcoord
  have heq : (∑ i : Fin d,
        (-(π * (k i : ℝ)) *
          (∏ j ∈ Finset.univ.erase i, Real.cos (π * (k j : ℝ) * x j)) *
            Real.sin (π * (k i : ℝ) * x i)) •
          EuclideanSpace.proj (𝕜 := ℝ) i) =
      ∑ i : Fin d,
        (∏ j ∈ Finset.univ.erase i, Real.cos (π * (k j : ℝ) * x j)) •
          ((-Real.sin (π * (k i : ℝ) * x i) * (π * (k i : ℝ))) •
            EuclideanSpace.proj (𝕜 := ℝ) i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul]; congr 1; ring
  rw [heq]
  exact hprod

/-- Coordinate formula for the Euclidean gradient of `cosineMode k`. -/
lemma gradient_cosineMode_apply {d : ℕ} (k : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) :
    (∇ (cosineMode k) x) i =
      -(π * (k i : ℝ)) *
        (∏ j ∈ Finset.univ.erase i, Real.cos (π * (k j : ℝ) * x j)) *
          Real.sin (π * (k i : ℝ) * x i) := by
  have hfd := (hasFDerivAt_cosineMode k x).fderiv
  have hinner : ⟪∇ (cosineMode k) x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
      (fderiv ℝ (cosineMode k) x) (EuclideanSpace.single i (1 : ℝ)) := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  have hlhs : ⟪∇ (cosineMode k) x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
      (∇ (cosineMode k) x) i := by
    rw [EuclideanSpace.inner_single_right]; simp
  rw [← hlhs, hinner, hfd, FunLike.coe_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single i]
  · simp [EuclideanSpace.proj, PiLp.proj_apply, EuclideanSpace.single]
  · intro j _ hji
    simp [EuclideanSpace.proj, PiLp.proj_apply, EuclideanSpace.single, Ne.symm hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Uniform bound on the operator norm of the Fréchet derivative of `cosineMode k`. -/
lemma norm_fderiv_cosineMode_le {d : ℕ} (k : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (cosineMode k) x‖ ≤ π * ∑ i : Fin d, (k i : ℝ) := by
  rw [(hasFDerivAt_cosineMode k x).fderiv]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [norm_smul, Real.norm_eq_abs]
  have hproj : ‖EuclideanSpace.proj (𝕜 := ℝ) i‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul, EuclideanSpace.proj, PiLp.proj_apply]
    exact PiLp.norm_apply_le v i
  have hcoeff :
      |-(π * (k i : ℝ)) *
          (∏ j ∈ Finset.univ.erase i, Real.cos (π * (k j : ℝ) * x j)) *
            Real.sin (π * (k i : ℝ) * x i)| ≤ π * (k i : ℝ) := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ π * (k i : ℝ)),
      Finset.abs_prod]
    have hp : ∏ j ∈ Finset.univ.erase i, |Real.cos (π * (k j : ℝ) * x j)| ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ Real.abs_cos_le_one _)
    have hs : |Real.sin (π * (k i : ℝ) * x i)| ≤ 1 := Real.abs_sin_le_one _
    calc π * (k i : ℝ) * (∏ j ∈ Finset.univ.erase i, |Real.cos (π * (k j : ℝ) * x j)|) *
            |Real.sin (π * (k i : ℝ) * x i)|
        ≤ π * (k i : ℝ) * 1 * 1 := by gcongr
      _ = π * (k i : ℝ) := by ring
  calc _ ≤ (π * (k i : ℝ)) * 1 := mul_le_mul hcoeff hproj (norm_nonneg _) (by positivity)
    _ = π * (k i : ℝ) := mul_one _

/-- Uniform bound on the Euclidean norm of the gradient of `cosineMode k`. -/
lemma norm_gradient_cosineMode_le {d : ℕ} (k : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖∇ (cosineMode k) x‖ ≤ π * ∑ i : Fin d, (k i : ℝ) := by
  rw [gradient, LinearIsometryEquiv.norm_map]
  exact norm_fderiv_cosineMode_le k x

/-- Uniform bound on the second Fréchet derivative of `cosineMode k`. -/
lemma norm_fderiv_fderiv_cosineMode_le {d : ℕ} (k : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (fderiv ℝ (cosineMode k)) x‖ ≤ (π * ∑ i : Fin d, (k i : ℝ)) ^ 2 := by
  have hfun : fderiv ℝ (cosineMode k) = fun y : EuclideanSpace ℝ (Fin d) ↦
      ∑ i : Fin d,
        (-(π * (k i : ℝ)) *
          (∏ j ∈ Finset.univ.erase i, Real.cos (π * (k j : ℝ) * y j)) *
            Real.sin (π * (k i : ℝ) * y i)) •
          EuclideanSpace.proj (𝕜 := ℝ) i :=
    funext fun y ↦ (hasFDerivAt_cosineMode k y).fderiv
  have hterm : ∀ i : Fin d, ∃ L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ,
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦
        (-(π * (k i : ℝ)) *
          (∏ j ∈ Finset.univ.erase i, Real.cos (π * (k j : ℝ) * y j)) *
            Real.sin (π * (k i : ℝ) * y i)) •
          EuclideanSpace.proj (𝕜 := ℝ) i) L x ∧
        ‖L‖ ≤ (π * (k i : ℝ)) * (π * ∑ j : Fin d, (k j : ℝ)) := fun i ↦ by
    have hprod_fd : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin d) ↦
          ∏ j ∈ Finset.univ.erase i, Real.cos (π * (k j : ℝ) * y j))
        (∑ j ∈ Finset.univ.erase i,
          (∏ m ∈ (Finset.univ.erase i).erase j, Real.cos (π * (k m : ℝ) * x m)) •
            ((-Real.sin (π * (k j : ℝ) * x j) * (π * (k j : ℝ))) •
              EuclideanSpace.proj (𝕜 := ℝ) j)) x := by
      refine hasFDerivAt_finset_prod (Finset.univ.erase i)
        (fun j (y : EuclideanSpace ℝ (Fin d)) ↦ Real.cos (π * (k j : ℝ) * y j))
        (fun j ↦ (-Real.sin (π * (k j : ℝ) * x j) * (π * (k j : ℝ))) •
          EuclideanSpace.proj (𝕜 := ℝ) j) x fun j _ ↦ ?_
      have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ π * (k j : ℝ) * y j)
          ((π * (k j : ℝ)) • EuclideanSpace.proj (𝕜 := ℝ) j) x :=
        ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt).const_mul (π * (k j : ℝ))
      have hcos := (Real.hasDerivAt_cos (π * (k j : ℝ) * x j)).comp_hasFDerivAt x hlin
      have hfn : (Real.cos ∘ fun y : EuclideanSpace ℝ (Fin d) ↦ π * (k j : ℝ) * y j) =
          fun y ↦ Real.cos (π * (k j : ℝ) * y j) := rfl
      rw [hfn, smul_smul] at hcos
      exact hcos
    have hsin_fd : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.sin (π * (k i : ℝ) * y i))
        ((Real.cos (π * (k i : ℝ) * x i) * (π * (k i : ℝ))) •
          EuclideanSpace.proj (𝕜 := ℝ) i) x := by
      have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ π * (k i : ℝ) * y i)
          ((π * (k i : ℝ)) • EuclideanSpace.proj (𝕜 := ℝ) i) x :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt).const_mul (π * (k i : ℝ))
      have hsin := (Real.hasDerivAt_sin (π * (k i : ℝ) * x i)).comp_hasFDerivAt x hlin
      have hfn : (Real.sin ∘ fun y : EuclideanSpace ℝ (Fin d) ↦ π * (k i : ℝ) * y i) =
          fun y ↦ Real.sin (π * (k i : ℝ) * y i) := rfl
      rw [hfn, smul_smul] at hsin
      exact hsin
    have hscal_fd := (hprod_fd.mul hsin_fd).const_mul (-(π * (k i : ℝ)))
    have hsmul_fd : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin d) ↦
          (-(π * (k i : ℝ)) *
            (∏ j ∈ Finset.univ.erase i, Real.cos (π * (k j : ℝ) * y j)) *
              Real.sin (π * (k i : ℝ) * y i)) •
            EuclideanSpace.proj (𝕜 := ℝ) i)
        ((-(π * (k i : ℝ)) •
            ((∏ j ∈ Finset.univ.erase i, Real.cos (π * (k j : ℝ) * x j)) •
                ((Real.cos (π * (k i : ℝ) * x i) * (π * (k i : ℝ))) •
                  EuclideanSpace.proj (𝕜 := ℝ) i) +
              Real.sin (π * (k i : ℝ) * x i) •
                ∑ j ∈ Finset.univ.erase i,
                  (∏ m ∈ (Finset.univ.erase i).erase j, Real.cos (π * (k m : ℝ) * x m)) •
                    ((-Real.sin (π * (k j : ℝ) * x j) * (π * (k j : ℝ))) •
                      EuclideanSpace.proj (𝕜 := ℝ) j))).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) i)) x := by
      have h1 := hscal_fd.smul_const (EuclideanSpace.proj (𝕜 := ℝ) i)
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
      simp only [Pi.mul_apply, mul_assoc]
    refine ⟨_, hsmul_fd, ?_⟩
    have hproj_le : ∀ j : Fin d, ‖EuclideanSpace.proj (𝕜 := ℝ) j‖ ≤ 1 := fun j ↦
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
        rw [one_mul, EuclideanSpace.proj, PiLp.proj_apply]; exact PiLp.norm_apply_le v j
    rw [ContinuousLinearMap.norm_smulRight_apply]
    refine (mul_le_mul_of_nonneg_left (hproj_le i) (norm_nonneg _)).trans ?_
    rw [mul_one, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ π * (k i : ℝ))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖(∏ j ∈ Finset.univ.erase i, Real.cos (π * (k j : ℝ) * x j)) •
        ((Real.cos (π * (k i : ℝ) * x i) * (π * (k i : ℝ))) •
          EuclideanSpace.proj (𝕜 := ℝ) i)‖ ≤ π * (k i : ℝ) := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Finset.abs_prod, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ π * (k i : ℝ))]
      have hp : ∏ j ∈ Finset.univ.erase i, |Real.cos (π * (k j : ℝ) * x j)| ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ Real.abs_cos_le_one _)
      have hc : |Real.cos (π * (k i : ℝ) * x i)| ≤ 1 := Real.abs_cos_le_one _
      calc _ ≤ 1 * (1 * (π * (k i : ℝ)) * 1) := by
            gcongr; exact hproj_le i
        _ = π * (k i : ℝ) := by ring
    have h2 : ‖Real.sin (π * (k i : ℝ) * x i) •
        ∑ j ∈ Finset.univ.erase i,
          (∏ m ∈ (Finset.univ.erase i).erase j, Real.cos (π * (k m : ℝ) * x m)) •
            ((-Real.sin (π * (k j : ℝ) * x j) * (π * (k j : ℝ))) •
              EuclideanSpace.proj (𝕜 := ℝ) j)‖ ≤
        ∑ j ∈ Finset.univ.erase i, π * (k j : ℝ) := by
      rw [norm_smul, Real.norm_eq_abs]
      calc _ ≤ 1 * ‖∑ j ∈ Finset.univ.erase i,
            (∏ m ∈ (Finset.univ.erase i).erase j, Real.cos (π * (k m : ℝ) * x m)) •
              ((-Real.sin (π * (k j : ℝ) * x j) * (π * (k j : ℝ))) •
                EuclideanSpace.proj (𝕜 := ℝ) j)‖ := by
            gcongr; exact Real.abs_sin_le_one _
        _ = _ := one_mul _
        _ ≤ ∑ j ∈ Finset.univ.erase i,
            ‖(∏ m ∈ (Finset.univ.erase i).erase j, Real.cos (π * (k m : ℝ) * x m)) •
              ((-Real.sin (π * (k j : ℝ) * x j) * (π * (k j : ℝ))) •
                EuclideanSpace.proj (𝕜 := ℝ) j)‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.univ.erase i, π * (k j : ℝ) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Finset.abs_prod,
              abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ π * (k j : ℝ))]
            have hp : ∏ m ∈ (Finset.univ.erase i).erase j, |Real.cos (π * (k m : ℝ) * x m)| ≤ 1 :=
              Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ Real.abs_cos_le_one _)
            have hs : |Real.sin (π * (k j : ℝ) * x j)| ≤ 1 := Real.abs_sin_le_one _
            calc _ ≤ 1 * (1 * (π * (k j : ℝ)) * 1) := by
                  gcongr; exact hproj_le j
              _ = π * (k j : ℝ) := by ring
    calc _ ≤ π * (k i : ℝ) + ∑ j ∈ Finset.univ.erase i, π * (k j : ℝ) := add_le_add h1 h2
      _ = ∑ j : Fin d, π * (k j : ℝ) :=
          Finset.add_sum_erase Finset.univ (fun j : Fin d ↦ π * (k j : ℝ)) (Finset.mem_univ i)
      _ = π * ∑ j : Fin d, (k j : ℝ) := (Finset.mul_sum _ _ _).symm
  choose L hLfd hLnorm using hterm
  have hsum_fd : HasFDerivAt (fderiv ℝ (cosineMode k)) (∑ i : Fin d, L i) x := by
    rw [hfun]
    exact HasFDerivAt.fun_sum fun i _ ↦ hLfd i
  rw [hsum_fd.fderiv]
  calc ‖∑ i : Fin d, L i‖ ≤ ∑ i : Fin d, ‖L i‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin d, (π * (k i : ℝ)) * (π * ∑ j : Fin d, (k j : ℝ)) :=
        Finset.sum_le_sum fun i _ ↦ hLnorm i
    _ = (∑ i : Fin d, π * (k i : ℝ)) * (π * ∑ j : Fin d, (k j : ℝ)) := (Finset.sum_mul _ _ _).symm
    _ = (π * ∑ i : Fin d, (k i : ℝ)) ^ 2 := by rw [← Finset.mul_sum, sq]

/-- Exact Euclidean Laplacian of `cosineMode k` (bridging to `Δ` from `Mathlib`/`TauCeti`). -/
theorem laplacian_cosineMode {d : ℕ} (k : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    Δ (cosineMode k) x = -(π ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2) * cosineMode k x := by
  classical
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have hsmooth := contDiff_cosineMode k
  have hdf2 : DifferentiableAt ℝ (fderiv ℝ (cosineMode k)) x :=
    ((hsmooth.of_le (by simp) : ContDiff ℝ 2 _).fderiv_right (m := 1) (by norm_num)).differentiable
      one_ne_zero x
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply e hdf2]
  have hdir : ∀ i : Fin d,
      fderiv ℝ (fun y ↦ fderiv ℝ (cosineMode k) y (e i)) x (e i) =
        -(π ^ 2 * (k i : ℝ) ^ 2) * cosineMode k x := fun i ↦ by
    have hline : ∀ y : EuclideanSpace ℝ (Fin d),
        HasDerivAt (fun t : ℝ ↦ y + t • e i) (e i) 0 := fun y ↦ by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e i)).const_add y
    have hupd : ∀ (y : EuclideanSpace ℝ (Fin d)) (t : ℝ),
        y + t • e i = WithLp.toLp 2 (Function.update y.ofLp i (y i + t)) := fun y t ↦ by
      ext j
      by_cases hji : j = i
      · subst hji; simp [e, EuclideanSpace.basisFun_apply]
      · simp [e, EuclideanSpace.basisFun_apply, hji]
    have hf1 : ∀ y : EuclideanSpace ℝ (Fin d),
        fderiv ℝ (cosineMode k) y (e i) =
          -(π * (k i : ℝ)) *
            (∏ j ∈ Finset.univ.erase i, Real.cos (π * (k j : ℝ) * y j)) *
              Real.sin (π * (k i : ℝ) * y i) := fun y ↦ by
      have h1 := HasFDerivAt.comp_hasDerivAt_of_eq 0
        (hsmooth.differentiable (by simp) y).hasFDerivAt (hline y) (by simp)
      have hshift : HasDerivAt (fun t : ℝ ↦ y i + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (y i)
      have h2 := (hasDerivAt_cosineMode_update k y i (y i)).comp_of_eq 0 hshift (by simp)
      rw [mul_one] at h2
      exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
        change cosineMode k (WithLp.toLp 2 (Function.update y.ofLp i (y i + t))) =
          cosineMode k (y + t • e i)
        rw [hupd])).unique h2
    have h1 := HasFDerivAt.comp_hasDerivAt_of_eq 0
      (hdf2.clm_apply (differentiableAt_const (e i))).hasFDerivAt (hline x) (by simp)
    have hshift : HasDerivAt (fun t : ℝ ↦ x i + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x i)
    have hd2 : HasDerivAt (fun s : ℝ ↦
          -(π * (k i : ℝ)) *
            (∏ j ∈ Finset.univ.erase i, Real.cos (π * (k j : ℝ) * x j)) *
              Real.sin (π * (k i : ℝ) * s))
        (-(π ^ 2 * (k i : ℝ) ^ 2) * cosineMode k x) (x i) := by
      have hlin : HasDerivAt (fun s : ℝ ↦ π * (k i : ℝ) * s) (π * (k i : ℝ)) (x i) := by
        simpa [mul_one] using (hasDerivAt_id (x i)).const_mul (π * (k i : ℝ))
      have hc := ((Real.hasDerivAt_sin (π * (k i : ℝ) * x i)).comp (x i) hlin).const_mul
        (-(π * (k i : ℝ)) * ∏ j ∈ Finset.univ.erase i, Real.cos (π * (k j : ℝ) * x j))
      have hfn : (fun y ↦ (-(π * (k i : ℝ)) *
            ∏ j ∈ Finset.univ.erase i, Real.cos (π * (k j : ℝ) * x j)) *
          (Real.sin ∘ fun s ↦ π * (k i : ℝ) * s) y) =
          fun s ↦ -(π * (k i : ℝ)) *
            (∏ j ∈ Finset.univ.erase i, Real.cos (π * (k j : ℝ) * x j)) *
              Real.sin (π * (k i : ℝ) * s) := rfl
      rw [hfn] at hc
      convert hc using 1
      rw [cosineMode_split k x i]; ring
    have h2 := hd2.comp_of_eq 0 hshift (by simp)
    rw [mul_one] at h2
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      dsimp only [Function.comp_apply]
      rw [hf1, hupd]
      congr 1
      · congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        change _ = Real.cos (π * (k j : ℝ) * Function.update x.ofLp i (x i + t) j)
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      · change _ = Real.sin (π * (k i : ℝ) * Function.update x.ofLp i (x i + t) i)
        rw [Function.update_self])).unique h2
  simp_rw [hdir, ← Finset.sum_mul, neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum, ← neg_mul]

/-- Product-to-sum index combination for two cosine frequency multi-indices `j, k : Fin d → ℕ` and
sign pattern `σ : Fin d → Bool`. -/
def cosineModeCombine {d : ℕ} (j k : Fin d → ℕ) (σ : Fin d → Bool) : Fin d → ℕ :=
  fun i ↦ if σ i then j i + k i else Int.natAbs ((j i : ℤ) - (k i : ℤ))

/-- Definitional expansion of `cosineModeCombine`. -/
lemma cosineModeCombine_def {d : ℕ} (j k : Fin d → ℕ) (σ : Fin d → Bool) :
    cosineModeCombine j k σ =
      fun i ↦ if σ i then j i + k i else Int.natAbs ((j i : ℤ) - (k i : ℤ)) := (rfl)

/-- Coordinate evaluation of `cosineModeCombine`. -/
@[simp, grind =]
lemma cosineModeCombine_apply {d : ℕ} (j k : Fin d → ℕ) (σ : Fin d → Bool) (i : Fin d) :
    cosineModeCombine j k σ i =
      if σ i then j i + k i else Int.natAbs ((j i : ℤ) - (k i : ℤ)) := (rfl)

/-- Each coordinate of `cosineModeCombine j k σ` is bounded by `j i + k i`. -/
lemma cosineModeCombine_le_add {d : ℕ} (j k : Fin d → ℕ) (σ : Fin d → Bool) (i : Fin d) :
    cosineModeCombine j k σ i ≤ j i + k i := by
  simp only [cosineModeCombine_apply]
  split_ifs <;> omega

/-- The $\ell^1$ frequency norm of `cosineModeCombine j k σ` is at most the sum of the $\ell^1$
frequency norms of `j` and `k`. -/
lemma sum_cosineModeCombine_le {d : ℕ} (j k : Fin d → ℕ) (σ : Fin d → Bool) :
    (∑ i : Fin d, (cosineModeCombine j k σ i : ℝ)) ≤
      (∑ i : Fin d, (j i : ℝ)) + (∑ i : Fin d, (k i : ℝ)) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact_mod_cast cosineModeCombine_le_add j k σ i

/-- One-dimensional product-to-sum formula for cosine modes. -/
private lemma cos_mul_cos_eq_half_sum (a b : ℕ) (t : ℝ) :
    Real.cos (π * (a : ℝ) * t) * Real.cos (π * (b : ℝ) * t) =
      (2 : ℝ)⁻¹ * (Real.cos (π * ((a + b : ℕ) : ℝ) * t) +
        Real.cos (π * ((Int.natAbs ((a : ℤ) - (b : ℤ)) : ℕ) : ℝ) * t)) := by
  have hcos_abs : Real.cos (π * ((Int.natAbs ((a : ℤ) - (b : ℤ)) : ℕ) : ℝ) * t) =
      Real.cos (π * (a : ℝ) * t - π * (b : ℝ) * t) := by
    have hdiff : π * (a : ℝ) * t - π * (b : ℝ) * t = π * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * t := by
      push_cast; ring
    rw [hdiff]
    rcases Int.natAbs_eq ((a : ℤ) - (b : ℤ)) with h | h
    · rw [← Int.cast_natCast, ← h]
    · have hcast : (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) = -((Int.natAbs ((a : ℤ) - (b : ℤ)) : ℕ) : ℝ) := by
        exact_mod_cast h
      rw [hcast, mul_neg, neg_mul, Real.cos_neg]
  have hsum : π * ((a + b : ℕ) : ℝ) * t = π * (a : ℝ) * t + π * (b : ℝ) * t := by
    push_cast; ring
  rw [hcos_abs, hsum]
  linarith [Real.cos_add (π * (a : ℝ) * t) (π * (b : ℝ) * t),
    Real.cos_sub (π * (a : ℝ) * t) (π * (b : ℝ) * t)]

/-- Multidimensional product-to-sum formula for `cosineMode`:
$\Phi_j(x) \Phi_k(x) = 2^{-d} \sum_{\sigma \in \{\mathrm{false}, \mathrm{true}\}^d}
\Phi_{\mathrm{combine}(j, k, \sigma)}(x)$. -/
theorem cosineMode_mul_cosineMode {d : ℕ} (j k : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    cosineMode j x * cosineMode k x =
      (2 : ℝ)⁻¹ ^ d * ∑ σ : Fin d → Bool, cosineMode (cosineModeCombine j k σ) x := by
  simp only [cosineMode_apply, ← Finset.prod_mul_distrib]
  have hterm : ∀ i : Fin d,
      Real.cos (π * (j i : ℝ) * x i) * Real.cos (π * (k i : ℝ) * x i) =
        (2 : ℝ)⁻¹ * ∑ b : Bool,
          Real.cos (π * ((if b then j i + k i else Int.natAbs ((j i : ℤ) - (k i : ℤ)) : ℕ) : ℝ) *
            x i) := fun i ↦ by
    rw [Fintype.sum_bool]
    simpa only [↓reduceIte, Bool.false_eq_true] using
      cos_mul_cos_eq_half_sum (j i) (k i) (x i)
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Fintype.prod_sum]
  rfl

end CosineModes

end SpectralBarron
