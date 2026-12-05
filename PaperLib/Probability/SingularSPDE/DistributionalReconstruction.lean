module

public import PaperLib.Probability.SingularSPDE.RegularityStructure
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Probability.SingularSPDE.PosReconstructionProof
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Hairer's Distributional Reconstruction Theorem on $\mathbb{R}^d$

This module develops anisotropic scalings $\mathfrak{s} \in \mathbb{N}_{>0}^d$, scaled distances
$d_{\mathfrak{s}}(x, y) = \sum_{i=1}^d |x_i - y_i|^{1/\mathfrak{s}_i}$, rescaled test functions
$\varphi_x^\lambda(y) = \lambda^{-|\mathfrak{s}|} \varphi(\Lambda_{\mathfrak{s},\lambda}^{-1}(y-x))$
in $\mathcal{D}(\mathbb{R}^d, \mathbb{R})$, distributional models $(\Pi, \Gamma)$ in
$\mathcal{D}'(\mathbb{R}^d, \mathbb{R})$, modelled distributions $\mathcal{D}^\gamma(\Gamma)$,
reconstruction bounds, local $\mathcal{C}_{\mathfrak{s}}^\alpha$ spaces, Hairer's distributional
reconstruction theorem (`hairer_distributional_reconstruction`) with its uniqueness, linearity, and
regularity corollaries, explicit base cases, and sharp non-uniqueness for
$\gamma \le 0$.

## Main declarations

* `PaperLib.ProbabilityTheory.IsScaling`, `PaperLib.ProbabilityTheory.scalingDim`,
  `PaperLib.ProbabilityTheory.scaledDist`, `PaperLib.ProbabilityTheory.scalingInvApply`,
  `PaperLib.ProbabilityTheory.scaledTestFunction`,
  `PaperLib.ProbabilityTheory.integral_scaledTestFunction`,
  `PaperLib.ProbabilityTheory.IsUnitBallTestFunction`,
  `PaperLib.ProbabilityTheory.exists_nonneg_isUnitBallTestFunction_integral_pos`: anisotropic
  scaling geometry and unit-ball test functions on $\mathbb{R}^d$.
* `PaperLib.ProbabilityTheory.IsDistributionalModel`,
  `PaperLib.ProbabilityTheory.IsDistModelledDistribution`,
  `PaperLib.ProbabilityTheory.HasReconstructionBound`,
  `PaperLib.ProbabilityTheory.HasLocalHolderRegularity`: distributional models, modelled
  distributions, reconstruction bounds, and local $\mathcal{C}_{\mathfrak{s}}^\alpha$ regularity.
* `PaperLib.ProbabilityTheory.hairer_distributional_reconstruction`,
  `PaperLib.ProbabilityTheory.distributionalReconstruct`,
  `PaperLib.ProbabilityTheory.hasReconstructionBound_distributionalReconstruct`,
  `PaperLib.ProbabilityTheory.eq_distributionalReconstruct_of_hasReconstructionBound`,
  `PaperLib.ProbabilityTheory.distributionalReconstruct_zero`,
  `PaperLib.ProbabilityTheory.distributionalReconstruct_add`,
  `PaperLib.ProbabilityTheory.distributionalReconstruct_smul`,
  `PaperLib.ProbabilityTheory.distributionalReconstruct_sub`,
  `PaperLib.ProbabilityTheory.distributionalReconstruct_transported_const`,
  `PaperLib.ProbabilityTheory.hasLocalHolderRegularity_distributionalReconstruct`: Hairer's
  distributional reconstruction theorem and its uniqueness, linearity, and regularity corollaries.
* `PaperLib.ProbabilityTheory.hasReconstructionBound_transported_const`,
  `PaperLib.ProbabilityTheory.zeroOrderModelPi`, `PaperLib.ProbabilityTheory.zeroOrderModelGamma`,
  `PaperLib.ProbabilityTheory.isDistributionalModel_zeroOrder`,
  `PaperLib.ProbabilityTheory.existsUnique_zeroOrderFunction_reconstruction`:
  transported-constant and zero-order base cases.
* `PaperLib.ProbabilityTheory.constOneDist`, `PaperLib.ProbabilityTheory.constOneDist_ne_zero`,
  `PaperLib.ProbabilityTheory.hasLocalHolderRegularity_constOneDist`,
  `PaperLib.ProbabilityTheory.exists_ne_distributionalReconstruction_of_nonpos`:
  $\gamma \le 0$ non-uniqueness counterexample.

## References

* M. Gubinelli, "Controlling rough paths", *J. Funct. Anal.* 216(1) (2004), 86–140.
* M. Hairer, "A theory of regularity structures", *Invent. Math.* 198(2) (2014), 269–504.
* P. K. Friz and M. Hairer, *A Course on Rough Paths*, 2nd ed., Springer, 2020.
* F. Caravenna and L. Zambotti, "Hairer's reconstruction theorem without regularity structures",
  *EMS Surv. Math. Sci.* 7(2) (2021), 207–251.
-/

public section

open Finset MeasureTheory TopologicalSpace ProbabilityTheory
open scoped Distributions Topology

namespace PaperLib.ProbabilityTheory

/-! ### Anisotropic scalings and rescaled test functions on $\mathbb{R}^d$ -/

section AnisotropicScaling

/-- An **anisotropic scaling** $\mathfrak{s} \in \mathbb{N}_{>0}^d$ assigns a strictly positive
integer scaling weight $\mathfrak{s}_i > 0$ to each coordinate $i \in \mathrm{Fin}\, d$. -/
@[expose] def IsScaling {d : ℕ} (s : Fin d → ℕ) : Prop := ∀ i, 0 < s i

/-- Characterization of `IsScaling` by positivity of each coordinate weight. -/
@[grind =] theorem isScaling_iff {d : ℕ} {s : Fin d → ℕ} :
    IsScaling s ↔ ∀ i, 0 < s i := Iff.rfl

/-- Positive witness: the isotropic scaling $\mathfrak{s} \equiv 1$ satisfies `IsScaling`. -/
theorem isScaling_ones (d : ℕ) : IsScaling (fun _ : Fin d ↦ 1) := fun _ ↦ Nat.zero_lt_one

/-- Negative witness: the all-zero weight tuple fails `IsScaling` whenever $d > 0$. -/
theorem not_isScaling_zero {d : ℕ} (hd : 0 < d) : ¬ IsScaling (fun _ : Fin d ↦ 0) :=
  fun h ↦ lt_irrefl 0 (h ⟨0, hd⟩)

/-- The **effective scaling dimension** $|\mathfrak{s}| = \sum_{i=1}^d \mathfrak{s}_i$. -/
@[expose] def scalingDim {d : ℕ} (s : Fin d → ℕ) : ℕ := ∑ i : Fin d, s i

/-- The effective scaling dimension equals the sum of the scaling weights. -/
@[simp, grind =] theorem scalingDim_eq_sum {d : ℕ} (s : Fin d → ℕ) :
    scalingDim s = ∑ i : Fin d, s i := rfl

/-- The effective scaling dimension $|\mathfrak{s}|$ is positive when $d > 0$ and `IsScaling s`. -/
theorem scalingDim_pos {d : ℕ} {s : Fin d → ℕ} (hd : 0 < d) (hs : IsScaling s) :
    0 < scalingDim s := Finset.sum_pos (fun i _ ↦ hs i) ⟨⟨0, hd⟩, mem_univ _⟩

/-- Hairer's **anisotropic scaled distance**
$d_{\mathfrak{s}}(x, y) = \sum_{i=1}^d |x_i - y_i|^{1/\mathfrak{s}_i}$ on $\mathbb{R}^d$. -/
noncomputable def scaledDist {d : ℕ} (s : Fin d → ℕ) (x y : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, |x i - y i| ^ ((s i : ℝ)⁻¹)

/-- Definitional unfolding of `scaledDist`. -/
lemma scaledDist_def {d : ℕ} (s : Fin d → ℕ) (x y : Fin d → ℝ) :
    scaledDist s x y = ∑ i : Fin d, |x i - y i| ^ ((s i : ℝ)⁻¹) := by rfl

/-- Nonnegativity of `scaledDist`. -/
theorem scaledDist_nonneg {d : ℕ} (s : Fin d → ℕ) (x y : Fin d → ℝ) :
    0 ≤ scaledDist s x y := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _

/-- Diagonal vanishing $d_{\mathfrak{s}}(x, x) = 0$ for any valid scaling $\mathfrak{s}$. -/
@[simp, grind =] theorem scaledDist_self {d : ℕ} {s : Fin d → ℕ} (hs : IsScaling s)
    (x : Fin d → ℝ) : scaledDist s x x = 0 := by
  rw [scaledDist_def]
  exact Finset.sum_eq_zero fun i _ ↦ by
    simp [Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr (hs i).ne'))]

/-- Symmetry $d_{\mathfrak{s}}(x, y) = d_{\mathfrak{s}}(y, x)$. -/
theorem scaledDist_comm {d : ℕ} (s : Fin d → ℕ) (x y : Fin d → ℝ) :
    scaledDist s x y = scaledDist s y x := by simp only [scaledDist_def, abs_sub_comm]

/-- Definiteness $d_{\mathfrak{s}}(x, y) = 0 \iff x = y$ for any valid scaling $\mathfrak{s}$. -/
theorem scaledDist_eq_zero_iff {d : ℕ} {s : Fin d → ℕ} (hs : IsScaling s) {x y : Fin d → ℝ} :
    scaledDist s x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ h ▸ scaledDist_self hs x⟩
  rw [scaledDist_def, Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _)] at h
  have hi := h i (mem_univ i)
  have habs : |x i - y i| = 0 := by
    by_contra hne
    exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)) _).ne' hi
  exact sub_eq_zero.mp (abs_eq_zero.mp habs)

private lemma add_rpow_le_rpow_add_of_le_one {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp0 : 0 < p) (hp1 : p ≤ 1) : (a + b) ^ p ≤ a ^ p + b ^ p := by
  have h1 := Real.add_rpow_le_rpow_add (Real.rpow_nonneg ha p) (Real.rpow_nonneg hb p)
    (one_le_inv₀ hp0 |>.mpr hp1)
  rw [← Real.rpow_mul ha, mul_inv_cancel₀ hp0.ne', Real.rpow_one,
    ← Real.rpow_mul hb, mul_inv_cancel₀ hp0.ne', Real.rpow_one] at h1
  have h2 := Real.rpow_le_rpow (add_nonneg ha hb) h1 hp0.le
  rwa [← Real.rpow_mul (add_nonneg (Real.rpow_nonneg ha p) (Real.rpow_nonneg hb p)),
    inv_mul_cancel₀ hp0.ne', Real.rpow_one] at h2

/-- Triangle inequality $d_{\mathfrak{s}}(x, z) \le d_{\mathfrak{s}}(x, y) + d_{\mathfrak{s}}(y, z)$
for any valid scaling $\mathfrak{s}$. -/
theorem scaledDist_triangle {d : ℕ} {s : Fin d → ℕ} (hs : IsScaling s) (x y z : Fin d → ℝ) :
    scaledDist s x z ≤ scaledDist s x y + scaledDist s y z := by
  rw [scaledDist_def, scaledDist_def, scaledDist_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsi : (1 : ℝ) ≤ (s i : ℝ) := by exact_mod_cast hs i
  have hp0 : (0 : ℝ) < (s i : ℝ)⁻¹ := inv_pos.mpr (by linarith)
  calc |x i - z i| ^ ((s i : ℝ)⁻¹)
      ≤ (|x i - y i| + |y i - z i|) ^ ((s i : ℝ)⁻¹) :=
        Real.rpow_le_rpow (abs_nonneg _) (abs_sub_le (x i) (y i) (z i)) hp0.le
    _ ≤ |x i - y i| ^ ((s i : ℝ)⁻¹) + |y i - z i| ^ ((s i : ℝ)⁻¹) :=
        add_rpow_le_rpow_add_of_le_one (abs_nonneg _) (abs_nonneg _) hp0
          (inv_le_one_of_one_le₀ hsi)

/-- Continuity of $y \mapsto d_{\mathfrak{s}}(y, x)$. -/
theorem continuous_scaledDist_left {d : ℕ} (s : Fin d → ℕ) (x : Fin d → ℝ) :
    Continuous (fun y ↦ scaledDist s y x) := by
  classical
  have hterm : ∀ i : Fin d, Continuous (fun y : Fin d → ℝ ↦ |y i - x i| ^ ((s i : ℝ)⁻¹)) :=
    fun i ↦ continuous_iff_continuousAt.mpr fun y ↦
      ((continuous_abs.comp ((continuous_apply i).sub continuous_const)).continuousAt).rpow_const
        (Or.inr (inv_nonneg.mpr (Nat.cast_nonneg _)))
  have hsum : ∀ t : Finset (Fin d),
      Continuous (fun y : Fin d → ℝ ↦ ∑ i ∈ t, |y i - x i| ^ ((s i : ℝ)⁻¹)) := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | insert a t ha ih => simp only [Finset.sum_insert ha]; exact (hterm a).add ih
  exact hsum Finset.univ

/-- Uniform upper bound for `scaledDist` on closed balls. -/
theorem scaledDist_le_on_closedBall {d : ℕ} (s : Fin d → ℕ) {R : ℝ}
    {x y : Fin d → ℝ} (hx : x ∈ Metric.closedBall 0 R) (hy : y ∈ Metric.closedBall 0 R) :
    scaledDist s x y ≤ ∑ i : Fin d, max 1 ((2 * R) ^ ((s i : ℝ)⁻¹)) := by
  rw [scaledDist_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hxy : |x i - y i| ≤ 2 * R := by
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    exact (norm_le_pi_norm (x - y) i).trans
      ((norm_sub_le x y).trans (by linarith))
  by_cases hsi : s i = 0
  · simp [hsi]
  · exact (Real.rpow_le_rpow (abs_nonneg _) hxy (by positivity)).trans (le_max_right _ _)

/-- Inverse anisotropic dilation $\Lambda_{\mathfrak{s}, \lambda}^{-1}(z)_i =
\lambda^{-\mathfrak{s}_i} z_i$. -/
@[expose] noncomputable def scalingInvApply {d : ℕ} (s : Fin d → ℕ) (lam : ℝ) (z : Fin d → ℝ) :
    Fin d → ℝ := fun i ↦ lam ^ (-(s i : ℤ)) * z i

/-- Definitional unfolding of `scalingInvApply`. -/
lemma scalingInvApply_def {d : ℕ} (s : Fin d → ℕ) (lam : ℝ) (z : Fin d → ℝ) :
    scalingInvApply s lam z = fun i ↦ lam ^ (-(s i : ℤ)) * z i := rfl

/-- Coordinate evaluation of `scalingInvApply`. -/
@[simp, grind =] theorem scalingInvApply_apply {d : ℕ} (s : Fin d → ℕ) (lam : ℝ)
    (z : Fin d → ℝ) (i : Fin d) :
    scalingInvApply s lam z i = lam ^ (-(s i : ℤ)) * z i := rfl

private noncomputable def scalingInvCLE {d : ℕ} (s : Fin d → ℕ) {lam : ℝ} (hlam : 0 < lam) :
    (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ) where
  toFun := scalingInvApply s lam
  invFun z i := lam ^ (s i : ℤ) * z i
  map_add' _ _ := by ext i; simp [mul_add]
  map_smul' _ _ := by ext i; simp; ring
  left_inv _ := by
    ext i; dsimp [scalingInvApply]
    rw [← mul_assoc, ← zpow_add₀ hlam.ne', add_neg_cancel, zpow_zero, one_mul]
  right_inv _ := by
    ext i; dsimp [scalingInvApply]
    rw [← mul_assoc, ← zpow_add₀ hlam.ne', neg_add_cancel, zpow_zero, one_mul]
  continuous_toFun := continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)
  continuous_invFun := continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)

private lemma det_scalingInvCLE {d : ℕ} (s : Fin d → ℕ) {lam : ℝ} (hlam : 0 < lam) :
    LinearMap.det ((scalingInvCLE s hlam : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) :
      (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) = lam ^ (-(scalingDim s : ℤ)) := by
  have heq : ((scalingInvCLE s hlam : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) :
      (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) =
      Matrix.toLin' (Matrix.diagonal fun i ↦ lam ^ (-(s i : ℤ))) := by
    ext z i; simp [scalingInvCLE, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  rw [heq, LinearMap.det_toLin', Matrix.det_diagonal]
  simp only [zpow_neg, zpow_natCast, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum,
    scalingDim_eq_sum]

private lemma integral_scalingInvApply_sub {d : ℕ} (s : Fin d → ℕ) (x : Fin d → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (g : (Fin d → ℝ) → ℝ) :
    ∫ y, lam ^ (-(scalingDim s : ℤ)) * g (scalingInvApply s lam (y - x)) = ∫ z, g z := by
  let L := scalingInvCLE s hlam
  have hdet : LinearMap.det (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) =
      lam ^ (-(scalingDim s : ℤ)) := det_scalingInvCLE s hlam
  have hdet_ne : LinearMap.det (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) ≠ 0 := by
    rw [hdet]; exact zpow_ne_zero _ hlam.ne'
  have hpos : 0 < lam ^ (-(scalingDim s : ℤ)) := zpow_pos hlam _
  rw [integral_const_mul]
  change lam ^ (-(scalingDim s : ℤ)) * ∫ y, g (L (y - x)) = _
  rw [integral_sub_right_eq_self (fun y ↦ g (L y)) x]
  have hmap := (integral_map_equiv (μ := volume) L.toHomeomorph.toMeasurableEquiv g).symm
  change lam ^ (-(scalingDim s : ℤ)) * ∫ y, g (L.toHomeomorph.toMeasurableEquiv y) = _
  rw [hmap]
  have hmeas : Measure.map L.toHomeomorph.toMeasurableEquiv (volume : Measure (Fin d → ℝ)) =
      ENNReal.ofReal |(LinearMap.det (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)))⁻¹| •
        (volume : Measure (Fin d → ℝ)) :=
    Measure.map_linearMap_addHaar_pi_eq_smul_addHaar hdet_ne volume
  rw [hmeas, integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    hdet, abs_of_pos (inv_pos.mpr hpos), ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

/-- Anisotropically **rescaled test function**
$\varphi_x^\lambda(y) = \lambda^{-|\mathfrak{s}|} \varphi(\Lambda_{\mathfrak{s},\lambda}^{-1}(y-x))$
in $\mathcal{D}(\mathbb{R}^d, \mathbb{R})$ for $\lambda > 0$. -/
@[expose] noncomputable def scaledTestFunction {d : ℕ} (s : Fin d → ℕ) (x : Fin d → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    𝓓((⊤ : Opens (Fin d → ℝ)), ℝ) where
  toFun y := lam ^ (-(scalingDim s : ℤ)) * φ (scalingInvApply s lam (y - x))
  contDiff' := by
    have haff : ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin d → ℝ ↦ scalingInvApply s lam (y - x)) :=
      contDiff_pi.mpr fun i ↦ by
        simpa only [scalingInvApply_apply, Pi.sub_apply] using
          (contDiff_const (c := lam ^ (-(s i : ℤ)))).mul
            ((contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i).sub (contDiff_const (c := x i)))
    exact contDiff_const.mul (φ.contDiff.comp haff)
  hasCompactSupport' := by
    let h : (Fin d → ℝ) ≃ₜ (Fin d → ℝ) :=
      (Homeomorph.subRight x).trans (scalingInvCLE s hlam).toHomeomorph
    have heq : (fun y ↦ lam ^ (-(scalingDim s : ℤ)) * φ (scalingInvApply s lam (y - x))) =
        fun y ↦ lam ^ (-(scalingDim s : ℤ)) * (φ ∘ h) y := rfl
    rw [heq]
    exact (φ.hasCompactSupport.comp_homeomorph h).mul_left
  tsupport_subset' := Set.subset_univ _

/-- Pointwise evaluation of `scaledTestFunction`. -/
@[simp, grind =] theorem scaledTestFunction_apply {d : ℕ} (s : Fin d → ℕ) (x : Fin d → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) (y : Fin d → ℝ) :
    scaledTestFunction s x hlam φ y =
      lam ^ (-(scalingDim s : ℤ)) * φ (scalingInvApply s lam (y - x)) := rfl

/-- Exact **integral invariance** of anisotropic test-function rescaling:
$\int_{\mathbb{R}^d} \varphi_x^\lambda(y)\,dy = \int_{\mathbb{R}^d} \varphi(z)\,dz$. -/
theorem integral_scaledTestFunction {d : ℕ} {s : Fin d → ℕ} (x : Fin d → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    ∫ y, (scaledTestFunction s x hlam φ : (Fin d → ℝ) → ℝ) y =
      ∫ z, (φ : (Fin d → ℝ) → ℝ) z := integral_scalingInvApply_sub s x hlam φ

/-- Exact $L^1$-norm invariance $\int |\varphi_x^\lambda(y)|\,dy = \int |\varphi(z)|\,dz$. -/
theorem integral_abs_scaledTestFunction {d : ℕ} {s : Fin d → ℕ} (x : Fin d → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    ∫ y, |(scaledTestFunction s x hlam φ : (Fin d → ℝ) → ℝ) y| =
      ∫ z, |(φ : (Fin d → ℝ) → ℝ) z| := by
  have hfun : (fun y ↦ |(scaledTestFunction s x hlam φ : (Fin d → ℝ) → ℝ) y|) =
      fun y ↦ lam ^ (-(scalingDim s : ℤ)) * |φ (scalingInvApply s lam (y - x))| := by
    ext y; rw [scaledTestFunction_apply, abs_mul, abs_of_pos (zpow_pos hlam _)]
  rw [hfun]; exact integral_scalingInvApply_sub s x hlam (fun z ↦ |φ z|)

/-- **Unit-ball $C^r$ test function** $\varphi \in \mathcal{B}_r$: supported in
$\overline{B}(0, 1) \subset \mathbb{R}^d$ with derivatives of order $k \le r$ bounded by $1$. -/
@[expose]
def IsUnitBallTestFunction {d : ℕ} (r : ℕ) (φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) : Prop :=
  tsupport (φ : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall 0 1 ∧
  ∀ k ≤ r, ∀ z : Fin d → ℝ, ‖iteratedFDeriv ℝ k (φ : (Fin d → ℝ) → ℝ) z‖ ≤ 1

/-- Characterization of `IsUnitBallTestFunction` by support and $C^r$ derivative bounds. -/
@[grind =] theorem isUnitBallTestFunction_iff {d : ℕ} {r : ℕ}
    {φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)} :
    IsUnitBallTestFunction r φ ↔
      tsupport (φ : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall 0 1 ∧
      ∀ k ≤ r, ∀ z : Fin d → ℝ, ‖iteratedFDeriv ℝ k (φ : (Fin d → ℝ) → ℝ) z‖ ≤ 1 := Iff.rfl

/-- Monotonicity of `IsUnitBallTestFunction` in the regularity order $r$. -/
theorem IsUnitBallTestFunction.mono {d : ℕ} {r₁ r₂ : ℕ} {φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hφ : IsUnitBallTestFunction r₂ φ) (hr : r₁ ≤ r₂) : IsUnitBallTestFunction r₁ φ :=
  ⟨hφ.1, fun k hk ↦ hφ.2 k (hk.trans hr)⟩

/-- The zero test function belongs to $\mathcal{B}_r$ for every $r \in \mathbb{N}$. -/
theorem isUnitBallTestFunction_zero {d : ℕ} (r : ℕ) :
    IsUnitBallTestFunction r (0 : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) := by
  refine ⟨by simp, fun k _ z ↦ ?_⟩
  have hzero : ((0 : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) : (Fin d → ℝ) → ℝ) = 0 := rfl
  rw [hzero, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]; exact zero_le_one

/-- Pointwise bound $|\varphi(z)| \le 1$ for any $\varphi \in \mathcal{B}_r$. -/
theorem abs_apply_le_one_of_isUnitBallTestFunction {d : ℕ} {r : ℕ}
    {φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)} (hφ : IsUnitBallTestFunction r φ) (z : Fin d → ℝ) :
    |φ z| ≤ 1 := by
  simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hφ.2 0 (Nat.zero_le r) z

/-- $L^1$ bound $\int |\varphi(z)|\,dz \le \mathrm{vol}(\overline{B}(0, 1))$ for
$\varphi \in \mathcal{B}_r$. -/
theorem integral_abs_le_volume_closedBall_of_isUnitBallTestFunction {d : ℕ} {r : ℕ}
    {φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)} (hφ : IsUnitBallTestFunction r φ) :
    ∫ z, |(φ : (Fin d → ℝ) → ℝ) z| ≤ (volume (Metric.closedBall (0 : Fin d → ℝ) 1)).toReal := by
  have hsupp : Function.support (fun z ↦ |(φ : (Fin d → ℝ) → ℝ) z|) ⊆
      Metric.closedBall (0 : Fin d → ℝ) 1 := fun z hz ↦
    hφ.1 (subset_tsupport (φ : (Fin d → ℝ) → ℝ) (by simpa [Function.mem_support] using hz))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun z hz ↦ by_contra fun hne ↦ hz (hsupp hne))]
  have hle := MeasureTheory.norm_setIntegral_le_of_norm_le_const (C := (1 : ℝ))
    (hs := (isCompact_closedBall (0 : Fin d → ℝ) 1).measure_lt_top (μ := volume))
    (f := fun z ↦ |(φ : (Fin d → ℝ) → ℝ) z|)
    (fun z _ ↦ by simpa [abs_abs] using abs_apply_le_one_of_isUnitBallTestFunction hφ z)
  have hnn : 0 ≤ ∫ z in Metric.closedBall (0 : Fin d → ℝ) 1, |(φ : (Fin d → ℝ) → ℝ) z| :=
    setIntegral_nonneg measurableSet_closedBall fun _ _ ↦ abs_nonneg _
  rwa [Real.norm_eq_abs, abs_of_nonneg hnn, one_mul, Measure.real] at hle

/-- Coordinate support bound: if $\varphi \in \mathcal{B}_r$ and $\varphi_x^\lambda(y) \ne 0$,
then $|y_i - x_i| \le \lambda^{\mathfrak{s}_i}$. -/
theorem abs_sub_le_of_scaledTestFunction_ne_zero {d : ℕ} {s : Fin d → ℕ} {x y : Fin d → ℝ}
    {lam : ℝ} {hlam : 0 < lam} {r : ℕ} {φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hφ : IsUnitBallTestFunction r φ) (hne : scaledTestFunction s x hlam φ y ≠ 0) (i : Fin d) :
    |y i - x i| ≤ lam ^ s i := by
  rw [scaledTestFunction_apply] at hne
  have hmem : scalingInvApply s lam (y - x) ∈ Metric.closedBall (0 : Fin d → ℝ) 1 :=
    hφ.1 (subset_tsupport (φ : (Fin d → ℝ) → ℝ) (right_ne_zero_of_mul hne))
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  have hi : |lam ^ (-(s i : ℤ)) * (y i - x i)| ≤ 1 := by
    simpa [scalingInvApply_apply, Real.norm_eq_abs] using
      (norm_le_pi_norm (scalingInvApply s lam (y - x)) i).trans hmem
  rw [abs_mul, abs_of_pos (zpow_pos hlam _), zpow_neg, zpow_natCast] at hi
  have hpow_pos : (0 : ℝ) < lam ^ s i := pow_pos hlam _
  calc |y i - x i| = lam ^ s i * ((lam ^ s i)⁻¹ * |y i - x i|) := by
        rw [← mul_assoc, mul_inv_cancel₀ hpow_pos.ne', one_mul]
    _ ≤ lam ^ s i * 1 := mul_le_mul_of_nonneg_left hi hpow_pos.le
    _ = lam ^ s i := mul_one _

/-- Anisotropic distance support bound: if $\varphi \in \mathcal{B}_r$ and
$\varphi_x^\lambda(y) \ne 0$, then $d_{\mathfrak{s}}(y, x) \le d \lambda$. -/
theorem scaledDist_le_of_scaledTestFunction_ne_zero {d : ℕ} {s : Fin d → ℕ} (hs : IsScaling s)
    {x y : Fin d → ℝ} {lam : ℝ} {hlam : 0 < lam} {r : ℕ} {φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hφ : IsUnitBallTestFunction r φ) (hne : scaledTestFunction s x hlam φ y ≠ 0) :
    scaledDist s y x ≤ (d : ℝ) * lam := by
  rw [scaledDist_def]
  calc ∑ i : Fin d, |y i - x i| ^ ((s i : ℝ)⁻¹)
      ≤ ∑ _i : Fin d, lam := Finset.sum_le_sum fun i _ ↦ by
        have hcoord := abs_sub_le_of_scaledTestFunction_ne_zero hφ hne i
        have hp : (0 : ℝ) < (s i : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (hs i))
        calc |y i - x i| ^ ((s i : ℝ)⁻¹)
            ≤ (lam ^ s i) ^ ((s i : ℝ)⁻¹) := Real.rpow_le_rpow (abs_nonneg _) hcoord hp.le
          _ = lam := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le,
                mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (hs i).ne'), Real.rpow_one]
    _ = (d : ℝ) * lam := by simp

/-- Sup-norm support bound: if `IsScaling s`, $0 < \lambda \le 1$, $\varphi \in \mathcal{B}_r$,
and $\varphi_x^\lambda(y) \ne 0$, then $\|y - x\| \le \lambda$. -/
theorem norm_sub_le_of_scaledTestFunction_ne_zero {d : ℕ} {s : Fin d → ℕ} (hs : IsScaling s)
    {x y : Fin d → ℝ} {lam : ℝ} {hlam : 0 < lam} (hlam1 : lam ≤ 1) {r : ℕ}
    {φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)} (hφ : IsUnitBallTestFunction r φ)
    (hne : scaledTestFunction s x hlam φ y ≠ 0) : ‖y - x‖ ≤ lam := by
  refine (pi_norm_le_iff_of_nonneg hlam.le).mpr fun i ↦ ?_
  have hpow : lam ^ s i ≤ lam :=
    (pow_le_pow_of_le_one hlam.le hlam1 (hs i)).trans_eq (pow_one lam)
  simpa [Real.norm_eq_abs] using (abs_sub_le_of_scaledTestFunction_ne_zero hφ hne i).trans hpow

/-- Positive witness: there exists a nonnegative unit-ball test function
$\varphi \in \mathcal{B}_r$ with $\int_{\mathbb{R}^d} \varphi(z)\,dz > 0$. -/
theorem exists_nonneg_isUnitBallTestFunction_integral_pos (d r : ℕ) :
    ∃ φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ),
      IsUnitBallTestFunction r φ ∧ (∀ z, 0 ≤ φ z) ∧
        0 < ∫ z, (φ : (Fin d → ℝ) → ℝ) z := by
  obtain ⟨f, htsupp, hsupp, hdiff, hrange, hf0⟩ :=
    exists_contDiff_tsupport_subset (E := Fin d → ℝ) (n := (⊤ : ℕ∞))
      (Metric.closedBall_mem_nhds (0 : Fin d → ℝ) zero_lt_one)
  have hbdd : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ z : Fin d → ℝ, ‖iteratedFDeriv ℝ k f z‖ ≤ M := fun k ↦ by
    obtain ⟨M, hM⟩ :=
      ((hdiff.continuous_iteratedFDeriv (m := k) (by simp)).norm).bounded_above_of_compact_support
        (hsupp.iteratedFDeriv k).norm
    exact ⟨max M 0, le_max_right _ _, fun z ↦ by
      have hz := hM z
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hz
      exact hz.trans (le_max_left _ _)⟩
  choose M hM0 hM using hbdd
  let C : ℝ := 1 + ∑ k ∈ Finset.range (r + 1), M k
  have hC_pos : 0 < C := by
    have : 0 ≤ ∑ k ∈ Finset.range (r + 1), M k := Finset.sum_nonneg fun k _ ↦ hM0 k
    linarith
  let δ : ℝ := C⁻¹
  have hδ_pos : 0 < δ := inv_pos.mpr hC_pos
  let φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ) :=
    ⟨δ • f, hdiff.const_smul δ, hsupp.smul_left, Set.subset_univ _⟩
  refine ⟨φ, ⟨(tsupport_smul_subset_right (fun _ ↦ δ) f).trans htsupp, fun k hk z ↦ ?_⟩,
    fun z ↦ mul_nonneg hδ_pos.le (hrange (Set.mem_range_self z)).1, ?_⟩
  · have hcoe : (φ : (Fin d → ℝ) → ℝ) = δ • f := rfl
    rw [hcoe, iteratedFDeriv_const_smul_apply (hdiff.contDiffAt.of_le (by simp)),
      norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
    have hMk_le : M k ≤ C := by
      have hle := Finset.single_le_sum (fun j _ ↦ hM0 j)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
      linarith
    calc δ * ‖iteratedFDeriv ℝ k f z‖ ≤ δ * M k := mul_le_mul_of_nonneg_left (hM k z) hδ_pos.le
      _ ≤ δ * C := mul_le_mul_of_nonneg_left hMk_le hδ_pos.le
      _ = 1 := inv_mul_cancel₀ hC_pos.ne'
  · exact φ.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero φ.hasCompactSupport
      (fun z ↦ mul_nonneg hδ_pos.le (hrange (Set.mem_range_self z)).1)
      (by change δ * f 0 ≠ 0; rw [hf0, mul_one]; exact hδ_pos.ne')

/-- Negative witness: there exists a test function failing `IsUnitBallTestFunction r`. -/
theorem exists_not_isUnitBallTestFunction (d r : ℕ) :
    ∃ φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ), ¬ IsUnitBallTestFunction r φ := by
  obtain ⟨f, _, hsupp, hdiff, _, hf0⟩ :=
    exists_contDiff_tsupport_subset (E := Fin d → ℝ) (n := (⊤ : ℕ∞))
      (Metric.closedBall_mem_nhds (0 : Fin d → ℝ) zero_lt_one)
  let φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ) :=
    ⟨fun y ↦ (2 : ℝ) * f y, contDiff_const.mul hdiff, hsupp.mul_left, Set.subset_univ _⟩
  refine ⟨φ, fun hφ ↦ ?_⟩
  have hle := abs_apply_le_one_of_isUnitBallTestFunction hφ 0
  have hval : φ 0 = 2 := by change (2 : ℝ) * f 0 = 2; rw [hf0, mul_one]
  rw [hval] at hle; norm_num at hle

end AnisotropicScaling

/-! ### Distributional models, modelled distributions, and reconstruction bounds -/

section DistributionalModels

variable {d : ℕ} {I : Type*} {T : I → Type*}
  [∀ a, SeminormedAddCommGroup (T a)] [∀ a, NormedSpace ℝ (T a)]

/-- Hairer's **distributional model** $(\Pi, \Gamma)$ on $\mathbb{R}^d$ with anisotropic scaling
$\mathfrak{s}$, homogeneities $\mathrm{deg} : I \to \mathbb{R}$, and test-function order $r$. -/
@[expose] def IsDistributionalModel (s : Fin d → ℕ) (deg : I → ℝ) (r : ℕ)
    (P : (Fin d → ℝ) → ((∀ a, T a) →ₗ[ℝ] 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ)))
    (Γ : (Fin d → ℝ) → (Fin d → ℝ) → ((∀ a, T a) →L[ℝ] (∀ a, T a))) : Prop :=
  (∀ x, Γ x x = ContinuousLinearMap.id ℝ (∀ a, T a)) ∧
  (∀ x y z, (Γ x y).comp (Γ y z) = Γ x z) ∧
  (∀ x y, IsStrictlyLowerTriangular deg (Γ x y)) ∧ (∀ x y τ, P x (Γ x y τ) = P y τ) ∧
  (∀ K : Set (Fin d → ℝ), IsCompact K → ∃ C ≥ (0 : ℝ),
    (∀ x ∈ K, ∀ (lam : ℝ) (hlam : 0 < lam), lam ≤ 1 → ∀ φ, IsUnitBallTestFunction r φ →
      ∀ a (τ : ∀ c, T c), (∀ c, c ≠ a → τ c = 0) →
        |P x τ (scaledTestFunction s x hlam φ)| ≤ C * ‖τ a‖ * lam ^ deg a) ∧
    (∀ x ∈ K, ∀ y ∈ K, ∀ a b, deg b < deg a → ∀ (τ : ∀ c, T c), (∀ c, c ≠ a → τ c = 0) →
      ‖Γ x y τ b‖ ≤ C * ‖τ a‖ * scaledDist s x y ^ (deg a - deg b)))

/-- Characterization of `IsDistributionalModel` by algebraic and analytic model axioms. -/
@[grind =] theorem isDistributionalModel_iff {s : Fin d → ℕ} {deg : I → ℝ} {r : ℕ}
    {P : (Fin d → ℝ) → ((∀ a, T a) →ₗ[ℝ] 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ))}
    {Γ : (Fin d → ℝ) → (Fin d → ℝ) → ((∀ a, T a) →L[ℝ] (∀ a, T a))} :
    IsDistributionalModel s deg r P Γ ↔
      (∀ x, Γ x x = ContinuousLinearMap.id ℝ (∀ a, T a)) ∧
      (∀ x y z, (Γ x y).comp (Γ y z) = Γ x z) ∧
      (∀ x y, IsStrictlyLowerTriangular deg (Γ x y)) ∧ (∀ x y τ, P x (Γ x y τ) = P y τ) ∧
      (∀ K : Set (Fin d → ℝ), IsCompact K → ∃ C ≥ (0 : ℝ),
        (∀ x ∈ K, ∀ (lam : ℝ) (hlam : 0 < lam), lam ≤ 1 → ∀ φ, IsUnitBallTestFunction r φ →
          ∀ a (τ : ∀ c, T c), (∀ c, c ≠ a → τ c = 0) →
            |P x τ (scaledTestFunction s x hlam φ)| ≤ C * ‖τ a‖ * lam ^ deg a) ∧
        (∀ x ∈ K, ∀ y ∈ K, ∀ a b, deg b < deg a → ∀ (τ : ∀ c, T c), (∀ c, c ≠ a → τ c = 0) →
          ‖Γ x y τ b‖ ≤ C * ‖τ a‖ * scaledDist s x y ^ (deg a - deg b))) := Iff.rfl

/-- Increasing test-function regularity order $r_1 \le r_2$ preserves `IsDistributionalModel`. -/
theorem IsDistributionalModel.mono_order {s : Fin d → ℕ} {deg : I → ℝ} {r₁ r₂ : ℕ}
    {P : (Fin d → ℝ) → ((∀ a, T a) →ₗ[ℝ] 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ))}
    {Γ : (Fin d → ℝ) → (Fin d → ℝ) → ((∀ a, T a) →L[ℝ] (∀ a, T a))}
    (hmod : IsDistributionalModel s deg r₁ P Γ) (hr : r₁ ≤ r₂) :
    IsDistributionalModel s deg r₂ P Γ := by
  refine ⟨hmod.1, hmod.2.1, hmod.2.2.1, hmod.2.2.2.1, fun K hK ↦ ?_⟩
  obtain ⟨C, hC, hP, hΓ⟩ := hmod.2.2.2.2 K hK
  exact ⟨C, hC, fun x hx lam hlam hlam1 φ hφ ↦ hP x hx lam hlam hlam1 φ (hφ.mono hr), hΓ⟩

/-- In any distributional model on a finite graded space, $\Gamma_{y, x} = \Gamma_{x, y}^{-1}$. -/
theorem IsDistributionalModel.transport_inv_eq [Fintype I] {s : Fin d → ℕ} {deg : I → ℝ} {r : ℕ}
    {P : (Fin d → ℝ) → ((∀ a, T a) →ₗ[ℝ] 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ))}
    {Γ : (Fin d → ℝ) → (Fin d → ℝ) → ((∀ a, T a) →L[ℝ] (∀ a, T a))}
    (hmod : IsDistributionalModel s deg r P Γ) (x y : Fin d → ℝ) :
    Γ y x = triangularInv (Γ x y) := by
  have hcomp : (Γ x y).comp (Γ y x) = ContinuousLinearMap.id ℝ (∀ a, T a) := by
    rw [hmod.2.1 x y x, hmod.1 x]
  calc Γ y x = ((triangularInv (Γ x y)).comp (Γ x y)).comp (Γ y x) := by
        rw [(hmod.2.2.1 x y).triangularInv_comp]; rfl
    _ = (triangularInv (Γ x y)).comp ((Γ x y).comp (Γ y x)) := by
        rw [ContinuousLinearMap.comp_assoc]
    _ = triangularInv (Γ x y) := by rw [hcomp]; rfl

/-- Negative witness: the zero transport operator fails `IsDistributionalModel` on `Fin 1 → ℝ`. -/
theorem not_isDistributionalModel_zero_transport (d r : ℕ) (s : Fin d → ℕ) :
    ¬ IsDistributionalModel (T := fun _ : Fin 1 ↦ ℝ) s (fun _ ↦ 0) r
      (fun _ ↦ 0) (fun _ _ ↦ 0) := by
  intro hmod
  have hev := congrArg (fun L : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) ↦ L (fun _ ↦ 1) 0) (hmod.1 0)
  simp at hev

/-- Hairer's space $\mathcal{D}^\gamma(\Gamma)$ of **modelled distributions** on $\mathbb{R}^d$. -/
@[expose] def IsDistModelledDistribution (s : Fin d → ℕ) (deg : I → ℝ)
    (Γ : (Fin d → ℝ) → (Fin d → ℝ) → ((∀ a, T a) →L[ℝ] (∀ a, T a)))
    (γ : ℝ) (f : (Fin d → ℝ) → ∀ a, T a) : Prop :=
  ∀ K : Set (Fin d → ℝ), IsCompact K → ∃ C ≥ (0 : ℝ),
    (∀ x ∈ K, ∀ a : I, deg a < γ → ‖f x a‖ ≤ C) ∧
    (∀ x ∈ K, ∀ y ∈ K, ∀ b : I, deg b < γ →
      ‖f x b - Γ x y (f y) b‖ ≤ C * scaledDist s x y ^ (γ - deg b))

/-- Characterization of `IsDistModelledDistribution` by compact-set bounds. -/
@[grind =] theorem isDistModelledDistribution_iff {s : Fin d → ℕ} {deg : I → ℝ}
    {Γ : (Fin d → ℝ) → (Fin d → ℝ) → ((∀ a, T a) →L[ℝ] (∀ a, T a))}
    {γ : ℝ} {f : (Fin d → ℝ) → ∀ a, T a} :
    IsDistModelledDistribution s deg Γ γ f ↔
      ∀ K : Set (Fin d → ℝ), IsCompact K → ∃ C ≥ (0 : ℝ),
        (∀ x ∈ K, ∀ a : I, deg a < γ → ‖f x a‖ ≤ C) ∧
        (∀ x ∈ K, ∀ y ∈ K, ∀ b : I, deg b < γ →
          ‖f x b - Γ x y (f y) b‖ ≤ C * scaledDist s x y ^ (γ - deg b)) := Iff.rfl

section ModelledClosure
variable {s : Fin d → ℕ} {deg : I → ℝ}
  {Γ : (Fin d → ℝ) → (Fin d → ℝ) → ((∀ a, T a) →L[ℝ] (∀ a, T a))}

/-- The zero section belongs to $\mathcal{D}^\gamma(\Gamma)$. -/
theorem isDistModelledDistribution_zero (s : Fin d → ℕ) (deg : I → ℝ)
    (Γ : (Fin d → ℝ) → (Fin d → ℝ) → ((∀ a, T a) →L[ℝ] (∀ a, T a))) (γ : ℝ) :
    IsDistModelledDistribution s deg Γ γ (0 : (Fin d → ℝ) → ∀ a, T a) := fun _ _ ↦
  ⟨0, le_rfl, fun _ _ _ _ ↦ by simp, fun _ _ _ _ _ _ ↦ by simp⟩

/-- Closure of $\mathcal{D}^\gamma(\Gamma)$ under addition. -/
theorem IsDistModelledDistribution.add {γ : ℝ} {f g : (Fin d → ℝ) → ∀ a, T a}
    (hf : IsDistModelledDistribution s deg Γ γ f)
    (hg : IsDistModelledDistribution s deg Γ γ g) :
    IsDistModelledDistribution s deg Γ γ (f + g) := fun K hK ↦ by
  obtain ⟨Cf, hCf, hfb, hfi⟩ := hf K hK
  obtain ⟨Cg, hCg, hgb, hgi⟩ := hg K hK
  refine ⟨Cf + Cg, add_nonneg hCf hCg,
    fun x hx a ha ↦ (norm_add_le _ _).trans (add_le_add (hfb x hx a ha) (hgb x hx a ha)),
    fun x hx y hy b hb ↦ ?_⟩
  have hdecomp : (f + g) x b - Γ x y ((f + g) y) b =
      (f x b - Γ x y (f y) b) + (g x b - Γ x y (g y) b) := by
    simp only [Pi.add_apply, map_add]; abel
  rw [hdecomp, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hfi x hx y hy b hb) (hgi x hx y hy b hb))

/-- Closure of $\mathcal{D}^\gamma(\Gamma)$ under real scalar multiplication. -/
theorem IsDistModelledDistribution.smul {γ : ℝ} (c : ℝ) {f : (Fin d → ℝ) → ∀ a, T a}
    (hf : IsDistModelledDistribution s deg Γ γ f) :
    IsDistModelledDistribution s deg Γ γ (c • f) := fun K hK ↦ by
  obtain ⟨Cf, hCf, hfb, hfi⟩ := hf K hK
  refine ⟨|c| * Cf, mul_nonneg (abs_nonneg c) hCf, fun x hx a ha ↦ ?_, fun x hx y hy b hb ↦ ?_⟩
  · rw [Pi.smul_apply, Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hfb x hx a ha) (abs_nonneg c)
  · have hdecomp : (c • f) x b - Γ x y ((c • f) y) b = c • (f x b - Γ x y (f y) b) := by
      simp only [Pi.smul_apply, map_smul, smul_sub]
    rw [hdecomp, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hfi x hx y hy b hb) (abs_nonneg c)

/-- Closure of $\mathcal{D}^\gamma(\Gamma)$ under subtraction. -/
theorem IsDistModelledDistribution.sub {γ : ℝ} {f g : (Fin d → ℝ) → ∀ a, T a}
    (hf : IsDistModelledDistribution s deg Γ γ f)
    (hg : IsDistModelledDistribution s deg Γ γ g) :
    IsDistModelledDistribution s deg Γ γ (f - g) := by
  rw [sub_eq_add_neg]; simpa using hf.add (hg.smul (-1 : ℝ))

/-- Exponent monotonicity: $\mathcal{D}^{\gamma_2}(\Gamma) \subseteq \mathcal{D}^{\gamma_1}(\Gamma)$
whenever $\gamma_1 \le \gamma_2$. -/
theorem IsDistModelledDistribution.mono_exp {γ₁ γ₂ : ℝ} {f : (Fin d → ℝ) → ∀ a, T a}
    (hf : IsDistModelledDistribution s deg Γ γ₂ f) (hγ : γ₁ ≤ γ₂) :
    IsDistModelledDistribution s deg Γ γ₁ f := fun K hK ↦ by
  obtain ⟨C, hC, hfb, hfi⟩ := hf K hK
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall 0
  let R' : ℝ := max R 0
  have hK' : K ⊆ Metric.closedBall 0 R' :=
    hKR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  let M : ℝ := max 1 (∑ i : Fin d, max 1 ((2 * R') ^ ((s i : ℝ)⁻¹)))
  have hMpow : 1 ≤ M ^ (γ₂ - γ₁) := Real.one_le_rpow (le_max_left _ _) (sub_nonneg.mpr hγ)
  refine ⟨C * M ^ (γ₂ - γ₁), mul_nonneg hC (by positivity), fun x hx a ha ↦ ?_,
    fun x hx y hy b hb ↦ ?_⟩
  · exact (hfb x hx a (lt_of_lt_of_le ha hγ)).trans
      (by simpa [mul_one] using mul_le_mul_of_nonneg_left hMpow hC)
  · have hd0 : 0 ≤ scaledDist s x y := scaledDist_nonneg s x y
    have hdM : scaledDist s x y ≤ M :=
      (scaledDist_le_on_closedBall s (hK' hx) (hK' hy)).trans (le_max_right _ _)
    have hsplit : scaledDist s x y ^ (γ₂ - deg b) =
        scaledDist s x y ^ (γ₂ - γ₁) * scaledDist s x y ^ (γ₁ - deg b) := by
      rcases eq_or_lt_of_le hd0 with h0 | hpos
      · have hne2 : γ₂ - deg b ≠ 0 := by linarith
        have hne1 : γ₁ - deg b ≠ 0 := by linarith
        rw [← h0, Real.zero_rpow hne2, Real.zero_rpow hne1, mul_zero]
      · rw [← Real.rpow_add hpos]; congr 1; ring
    have hpow_le := Real.rpow_le_rpow hd0 hdM (sub_nonneg.mpr hγ)
    calc ‖f x b - Γ x y (f y) b‖
        ≤ C * scaledDist s x y ^ (γ₂ - deg b) := hfi x hx y hy b (lt_of_lt_of_le hb hγ)
      _ = C * (scaledDist s x y ^ (γ₂ - γ₁) * scaledDist s x y ^ (γ₁ - deg b)) := by rw [hsplit]
      _ ≤ C * (M ^ (γ₂ - γ₁) * scaledDist s x y ^ (γ₁ - deg b)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hd0 _)) hC
      _ = C * M ^ (γ₂ - γ₁) * scaledDist s x y ^ (γ₁ - deg b) := by ring

/-- Transported constants $x \mapsto \Gamma_{x, x_0} \tau_0$ belong to $\mathcal{D}^\gamma(\Gamma)$
for every $\gamma \in \mathbb{R}$ on a finite regularity structure. -/
theorem isDistModelledDistribution_transported_const [Finite I] {r : ℕ}
    {P : (Fin d → ℝ) → ((∀ a, T a) →ₗ[ℝ] 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ))}
    (hmod : IsDistributionalModel s deg r P Γ) (x₀ : Fin d → ℝ) (τ₀ : ∀ a, T a) (γ : ℝ) :
    IsDistModelledDistribution s deg Γ γ (fun x ↦ Γ x x₀ τ₀) := by
  classical
  cases nonempty_fintype I
  intro K hK
  let K' : Set (Fin d → ℝ) := K ∪ {x₀}
  obtain ⟨Cmod, hCmod, _, hΓ⟩ := hmod.2.2.2.2 K' (hK.union isCompact_singleton)
  obtain ⟨R, hKR⟩ := (hK.union isCompact_singleton).isBounded.subset_closedBall 0
  let R' : ℝ := max R 0
  have hK'ball : K' ⊆ Metric.closedBall 0 R' :=
    hKR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  let M : ℝ := ∑ i : Fin d, max 1 ((2 * R') ^ ((s i : ℝ)⁻¹))
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ le_trans zero_le_one (le_max_left _ _)
  let term : I → I → ℝ := fun a c ↦ ‖τ₀ c‖ + Cmod * ‖τ₀ c‖ * M ^ (deg c - deg a)
  have hterm0 : ∀ a c, 0 ≤ term a c := fun a c ↦
    add_nonneg (norm_nonneg _)
      (mul_nonneg (mul_nonneg hCmod (norm_nonneg _)) (Real.rpow_nonneg hM0 _))
  let B : ℝ := ∑ a : I, ∑ c : I, term a c
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun c _ ↦ hterm0 a c
  refine ⟨B, hB0, fun x hx a _ ↦ ?_, fun x _ y _ _ _ ↦ ?_⟩
  · have hsum : Γ x x₀ τ₀ a = ∑ c : I, Γ x x₀ (gradedSingle c (τ₀ c)) a := by
      conv_lhs => rw [← sum_gradedSingle_gradedProj τ₀, map_sum]
      rw [Finset.sum_apply]; rfl
    dsimp only; rw [hsum]
    have hstep : ‖∑ c : I, Γ x x₀ (gradedSingle c (τ₀ c)) a‖ ≤ ∑ c : I, term a c := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
      by_cases hca : c = a
      · subst hca; rw [(hmod.2.2.1 x x₀).gradedSingle_same]
        exact le_add_of_nonneg_right
          (mul_nonneg (mul_nonneg hCmod (norm_nonneg _)) (Real.rpow_nonneg hM0 _))
      · by_cases hlt : deg a < deg c
        · have hdM := scaledDist_le_on_closedBall s (hK'ball (Or.inl hx)) (hK'ball (Or.inr rfl))
          have hbound := hΓ x (Or.inl hx) x₀ (Or.inr rfl) c a hlt (gradedSingle c (τ₀ c))
            (fun j hj ↦ gradedSingle_apply_of_ne (τ₀ c) hj)
          rw [gradedSingle_apply_same] at hbound
          have hrpow := Real.rpow_le_rpow (scaledDist_nonneg s x x₀) hdM (sub_nonneg.mpr hlt.le)
          exact (hbound.trans (mul_le_mul_of_nonneg_left hrpow
            (mul_nonneg hCmod (norm_nonneg _)))).trans (le_add_of_nonneg_left (norm_nonneg _))
        · rw [(hmod.2.2.1 x x₀).gradedSingle_of_le_of_ne (not_lt.mp hlt) hca, norm_zero]
          exact hterm0 a c
    exact hstep.trans (Finset.single_le_sum
      (fun j _ ↦ Finset.sum_nonneg fun c _ ↦ hterm0 j c) (mem_univ a))
  · have hchen : Γ x y (Γ y x₀ τ₀) = Γ x x₀ τ₀ := by
      simpa only [ContinuousLinearMap.comp_apply] using
        congrArg (fun L : (∀ a, T a) →L[ℝ] (∀ a, T a) ↦ L τ₀) (hmod.2.1 x y x₀)
    rw [hchen, sub_self, norm_zero]
    exact mul_nonneg hB0 (Real.rpow_nonneg (scaledDist_nonneg s x y) _)

/-- Strict lower-triangularity preserves order-$\gamma$ truncation for transported constants. -/
theorem isTruncatedAtOn_transported_const {r : ℕ}
    {P : (Fin d → ℝ) → ((∀ a, T a) →ₗ[ℝ] 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ))}
    (hmod : IsDistributionalModel s deg r P Γ) (x₀ : Fin d → ℝ) {τ₀ : ∀ a, T a} {γ : ℝ}
    (hτ₀ : ∀ a : I, γ ≤ deg a → τ₀ a = 0) :
    IsTruncatedAtOn deg Set.univ γ (fun x ↦ Γ x x₀ τ₀) := fun x _ _ hb ↦
  (hmod.2.2.1 x x₀).apply_eq_zero fun a hba ↦ hτ₀ a (hb.trans hba)

end ModelledClosure

/-- Hairer's **reconstruction bound**: $\mathcal{R} \in \mathcal{D}'(\mathbb{R}^d)$ approximates
$\Pi_x f(x)$ to order $\gamma$ uniformly on compact sets $K \subset \mathbb{R}^d$. -/
@[expose] def HasReconstructionBound (s : Fin d → ℕ) (r : ℕ)
    (P : (Fin d → ℝ) → ((∀ a, T a) →ₗ[ℝ] 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ)))
    (γ : ℝ) (f : (Fin d → ℝ) → ∀ a, T a) (R : 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ)) : Prop :=
  ∀ K : Set (Fin d → ℝ), IsCompact K → ∃ C ≥ (0 : ℝ),
    ∀ x ∈ K, ∀ (lam : ℝ) (hlam : 0 < lam), lam ≤ 1 →
      ∀ φ, IsUnitBallTestFunction r φ →
        |(R - P x (f x)) (scaledTestFunction s x hlam φ)| ≤ C * lam ^ γ

/-- Characterization of `HasReconstructionBound` by compact-set $\lambda^\gamma$ bounds. -/
@[grind =] theorem hasReconstructionBound_iff {s : Fin d → ℕ} {r : ℕ}
    {P : (Fin d → ℝ) → ((∀ a, T a) →ₗ[ℝ] 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ))}
    {γ : ℝ} {f : (Fin d → ℝ) → ∀ a, T a} {R : 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ)} :
    HasReconstructionBound s r P γ f R ↔
      ∀ K : Set (Fin d → ℝ), IsCompact K → ∃ C ≥ (0 : ℝ),
        ∀ x ∈ K, ∀ (lam : ℝ) (hlam : 0 < lam), lam ≤ 1 →
          ∀ φ, IsUnitBallTestFunction r φ →
            |(R - P x (f x)) (scaledTestFunction s x hlam φ)| ≤ C * lam ^ γ := Iff.rfl

section ReconstructionBoundClosure
variable {s : Fin d → ℕ} {r : ℕ}
  {P : (Fin d → ℝ) → ((∀ a, T a) →ₗ[ℝ] 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ))}

/-- The zero distribution reconstructs the zero section at every exponent $\gamma$. -/
theorem hasReconstructionBound_zero (s : Fin d → ℕ) (r : ℕ)
    (P : (Fin d → ℝ) → ((∀ a, T a) →ₗ[ℝ] 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ))) (γ : ℝ) :
    HasReconstructionBound s r P γ (0 : (Fin d → ℝ) → ∀ a, T a) 0 := fun _ _ ↦
  ⟨0, le_rfl, fun _ _ _ _ _ _ _ ↦ by simp⟩

/-- Closure of `HasReconstructionBound` under addition. -/
theorem HasReconstructionBound.add {γ : ℝ} {f g : (Fin d → ℝ) → ∀ a, T a}
    {R₁ R₂ : 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (h₁ : HasReconstructionBound s r P γ f R₁) (h₂ : HasReconstructionBound s r P γ g R₂) :
    HasReconstructionBound s r P γ (f + g) (R₁ + R₂) := fun K hK ↦ by
  obtain ⟨C₁, hC₁, hb₁⟩ := h₁ K hK
  obtain ⟨C₂, hC₂, hb₂⟩ := h₂ K hK
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun x hx lam hlam hlam1 φ hφ ↦ ?_⟩
  have hdecomp : ((R₁ + R₂) - P x ((f + g) x)) (scaledTestFunction s x hlam φ) =
      (R₁ - P x (f x)) (scaledTestFunction s x hlam φ) +
      (R₂ - P x (g x)) (scaledTestFunction s x hlam φ) := by
    simp only [Pi.add_apply, map_add, sub_apply, add_apply]; ring
  rw [hdecomp, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hb₁ x hx lam hlam hlam1 φ hφ)
    (hb₂ x hx lam hlam hlam1 φ hφ))

/-- Closure of `HasReconstructionBound` under real scalar multiplication. -/
theorem HasReconstructionBound.smul {γ : ℝ} (c : ℝ) {f : (Fin d → ℝ) → ∀ a, T a}
    {R : 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ)} (hR : HasReconstructionBound s r P γ f R) :
    HasReconstructionBound s r P γ (c • f) (c • R) := fun K hK ↦ by
  obtain ⟨C, hC, hb⟩ := hR K hK
  refine ⟨|c| * C, mul_nonneg (abs_nonneg c) hC, fun x hx lam hlam hlam1 φ hφ ↦ ?_⟩
  have hdecomp : (c • R - P x ((c • f) x)) (scaledTestFunction s x hlam φ) =
      c * (R - P x (f x)) (scaledTestFunction s x hlam φ) := by
    simp only [Pi.smul_apply, map_smul, sub_apply, smul_apply, smul_eq_mul]; ring
  rw [hdecomp, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb x hx lam hlam hlam1 φ hφ) (abs_nonneg c)

/-- Closure of `HasReconstructionBound` under subtraction. -/
theorem HasReconstructionBound.sub {γ : ℝ} {f g : (Fin d → ℝ) → ∀ a, T a}
    {R₁ R₂ : 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (h₁ : HasReconstructionBound s r P γ f R₁) (h₂ : HasReconstructionBound s r P γ g R₂) :
    HasReconstructionBound s r P γ (f - g) (R₁ - R₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; simpa using h₁.add (h₂.smul (-1 : ℝ))

/-- Exponent monotonicity of `HasReconstructionBound` for $\gamma_1 \le \gamma_2$. -/
theorem HasReconstructionBound.mono_exp {γ₁ γ₂ : ℝ} {f : (Fin d → ℝ) → ∀ a, T a}
    {R : 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hR : HasReconstructionBound s r P γ₂ f R) (hγ : γ₁ ≤ γ₂) :
    HasReconstructionBound s r P γ₁ f R := fun K hK ↦ by
  obtain ⟨C, hC, hb⟩ := hR K hK
  exact ⟨C, hC, fun x hx lam hlam hlam1 φ hφ ↦ (hb x hx lam hlam hlam1 φ hφ).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hlam hlam1 hγ) hC)⟩

/-- Regularity-order monotonicity of `HasReconstructionBound` for $r_1 \le r_2$. -/
theorem HasReconstructionBound.mono_order {r₁ r₂ : ℕ} {γ : ℝ} {f : (Fin d → ℝ) → ∀ a, T a}
    {R : 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hR : HasReconstructionBound s r₁ P γ f R) (hr : r₁ ≤ r₂) :
    HasReconstructionBound s r₂ P γ f R := fun K hK ↦ by
  obtain ⟨C, hC, hb⟩ := hR K hK
  exact ⟨C, hC, fun x hx lam hlam hlam1 φ hφ ↦ hb x hx lam hlam hlam1 φ (hφ.mono hr)⟩

end ReconstructionBoundClosure

/-- Local **anisotropic Hölder–Besov regularity**
$\mathcal{R} \in \mathcal{C}_{\mathfrak{s}}^\alpha$:
$|\langle \mathcal{R}, \varphi_x^\lambda \rangle| \le C \lambda^\alpha$ uniformly on compacts. -/
@[expose] def HasLocalHolderRegularity (s : Fin d → ℕ) (r : ℕ) (α : ℝ)
    (R : 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ)) : Prop :=
  ∀ K : Set (Fin d → ℝ), IsCompact K → ∃ C ≥ (0 : ℝ),
    ∀ x ∈ K, ∀ (lam : ℝ) (hlam : 0 < lam), lam ≤ 1 →
      ∀ φ, IsUnitBallTestFunction r φ →
        |R (scaledTestFunction s x hlam φ)| ≤ C * lam ^ α

/-- Characterization of `HasLocalHolderRegularity` by compact-set $\lambda^\alpha$ bounds. -/
@[grind =] theorem hasLocalHolderRegularity_iff {s : Fin d → ℕ} {r : ℕ} {α : ℝ}
    {R : 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ)} :
    HasLocalHolderRegularity s r α R ↔
      ∀ K : Set (Fin d → ℝ), IsCompact K → ∃ C ≥ (0 : ℝ),
        ∀ x ∈ K, ∀ (lam : ℝ) (hlam : 0 < lam), lam ≤ 1 →
          ∀ φ, IsUnitBallTestFunction r φ →
            |R (scaledTestFunction s x hlam φ)| ≤ C * lam ^ α := Iff.rfl

/-- The zero distribution belongs to $\mathcal{C}_{\mathfrak{s}}^\alpha$ for every $\alpha$. -/
theorem hasLocalHolderRegularity_zero (s : Fin d → ℕ) (r : ℕ) (α : ℝ) :
    HasLocalHolderRegularity s r α (0 : 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ)) := fun _ _ ↦
  ⟨0, le_rfl, fun _ _ _ _ _ _ _ ↦ by simp⟩

/-- Closure of `HasLocalHolderRegularity` under addition. -/
theorem HasLocalHolderRegularity.add {s : Fin d → ℕ} {r : ℕ} {α : ℝ}
    {R₁ R₂ : 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (h₁ : HasLocalHolderRegularity s r α R₁) (h₂ : HasLocalHolderRegularity s r α R₂) :
    HasLocalHolderRegularity s r α (R₁ + R₂) := fun K hK ↦ by
  obtain ⟨C₁, hC₁, hb₁⟩ := h₁ K hK
  obtain ⟨C₂, hC₂, hb₂⟩ := h₂ K hK
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun x hx lam hlam hlam1 φ hφ ↦ ?_⟩
  rw [add_apply, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hb₁ x hx lam hlam hlam1 φ hφ)
    (hb₂ x hx lam hlam hlam1 φ hφ))

/-- Closure of `HasLocalHolderRegularity` under real scalar multiplication. -/
theorem HasLocalHolderRegularity.smul {s : Fin d → ℕ} {r : ℕ} {α : ℝ} (c : ℝ)
    {R : 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ)} (hR : HasLocalHolderRegularity s r α R) :
    HasLocalHolderRegularity s r α (c • R) := fun K hK ↦ by
  obtain ⟨C, hC, hb⟩ := hR K hK
  refine ⟨|c| * C, mul_nonneg (abs_nonneg c) hC, fun x hx lam hlam hlam1 φ hφ ↦ ?_⟩
  rw [smul_apply, smul_eq_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb x hx lam hlam hlam1 φ hφ) (abs_nonneg c)

/-- Closure of `HasLocalHolderRegularity` under subtraction. -/
theorem HasLocalHolderRegularity.sub {s : Fin d → ℕ} {r : ℕ} {α : ℝ}
    {R₁ R₂ : 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (h₁ : HasLocalHolderRegularity s r α R₁) (h₂ : HasLocalHolderRegularity s r α R₂) :
    HasLocalHolderRegularity s r α (R₁ - R₂) := by
  rw [sub_eq_add_neg]; simpa using h₁.add (h₂.smul (-1 : ℝ))

/-- Exponent monotonicity of `HasLocalHolderRegularity` for $\alpha_1 \le \alpha_2$. -/
theorem HasLocalHolderRegularity.mono_exp {s : Fin d → ℕ} {r : ℕ} {α₁ α₂ : ℝ}
    {R : 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hR : HasLocalHolderRegularity s r α₂ R) (hα : α₁ ≤ α₂) :
    HasLocalHolderRegularity s r α₁ R := fun K hK ↦ by
  obtain ⟨C, hC, hb⟩ := hR K hK
  exact ⟨C, hC, fun x hx lam hlam hlam1 φ hφ ↦ (hb x hx lam hlam hlam1 φ hφ).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hlam hlam1 hα) hC)⟩

/-- Regularity inheritance: any distribution $\mathcal{R}$ satisfying
`HasReconstructionBound` for a truncated modelled distribution $f \in \mathcal{D}^\gamma(\Gamma)$
over a model of minimal homogeneity $\alpha_0$ belongs to
$\mathcal{C}_{\mathfrak{s}}^{\min(\alpha_0, \gamma)}$. -/
theorem HasReconstructionBound.hasLocalHolderRegularity [Finite I]
    {s : Fin d → ℕ} {deg : I → ℝ} {r : ℕ} {α₀ γ : ℝ}
    {P : (Fin d → ℝ) → ((∀ a, T a) →ₗ[ℝ] 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ))}
    {Γ : (Fin d → ℝ) → (Fin d → ℝ) → ((∀ a, T a) →L[ℝ] (∀ a, T a))}
    {f : (Fin d → ℝ) → ∀ a, T a} {R : 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hα₀ : ∀ a : I, α₀ ≤ deg a) (hmod : IsDistributionalModel s deg r P Γ)
    (hf : IsDistModelledDistribution s deg Γ γ f) (htrunc : IsTruncatedAtOn deg Set.univ γ f)
    (hR : HasReconstructionBound s r P γ f R) :
    HasLocalHolderRegularity s r (min α₀ γ) R := by
  classical
  cases nonempty_fintype I
  intro K hK
  obtain ⟨C₁, hC₁, hb₁⟩ := hR K hK
  obtain ⟨C₂, hC₂, hP, _⟩ := hmod.2.2.2.2 K hK
  obtain ⟨C₃, hC₃, hfb, _⟩ := hf K hK
  refine ⟨C₁ + (Fintype.card I : ℝ) * (C₂ * C₃),
    add_nonneg hC₁ (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hC₂ hC₃)),
    fun x hx lam hlam hlam1 φ hφ ↦ ?_⟩
  have hrec : |(R - P x (f x)) (scaledTestFunction s x hlam φ)| ≤ C₁ * lam ^ min α₀ γ :=
    (hb₁ x hx lam hlam hlam1 φ hφ).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hlam hlam1 (min_le_right _ _)) hC₁)
  have hmodel : |P x (f x) (scaledTestFunction s x hlam φ)| ≤
      (Fintype.card I : ℝ) * (C₂ * C₃) * lam ^ min α₀ γ := by
    have hsum : P x (f x) (scaledTestFunction s x hlam φ) =
        ∑ a : I, P x (gradedSingle a (f x a)) (scaledTestFunction s x hlam φ) := by
      conv_lhs => rw [← sum_gradedSingle_gradedProj (f x), map_sum]
      simp [gradedProj_apply]
    rw [hsum]
    calc |∑ a : I, P x (gradedSingle a (f x a)) (scaledTestFunction s x hlam φ)|
        ≤ ∑ a : I, |P x (gradedSingle a (f x a)) (scaledTestFunction s x hlam φ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : I, C₂ * C₃ * lam ^ min α₀ γ := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          have hba := hP x hx lam hlam hlam1 φ hφ a (gradedSingle a (f x a))
            (fun c hc ↦ gradedSingle_apply_of_ne (f x a) hc)
          rw [gradedSingle_apply_same] at hba
          have hfxa : ‖f x a‖ ≤ C₃ := by
            by_cases hlt : deg a < γ
            · exact hfb x hx a hlt
            · rw [htrunc x (Set.mem_univ x) a (not_lt.mp hlt), norm_zero]; exact hC₃
          have hpow : lam ^ deg a ≤ lam ^ min α₀ γ :=
            Real.rpow_le_rpow_of_exponent_ge hlam hlam1 ((min_le_left α₀ γ).trans (hα₀ a))
          calc |P x (gradedSingle a (f x a)) (scaledTestFunction s x hlam φ)|
              ≤ C₂ * ‖f x a‖ * lam ^ deg a := hba
            _ ≤ C₂ * C₃ * lam ^ deg a :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfxa hC₂)
                  (Real.rpow_nonneg hlam.le _)
            _ ≤ C₂ * C₃ * lam ^ min α₀ γ :=
                mul_le_mul_of_nonneg_left hpow (mul_nonneg hC₂ hC₃)
      _ = (Fintype.card I : ℝ) * (C₂ * C₃) * lam ^ min α₀ γ := by simp [mul_assoc]
  have hsplit : R (scaledTestFunction s x hlam φ) =
      (R - P x (f x)) (scaledTestFunction s x hlam φ) +
      P x (f x) (scaledTestFunction s x hlam φ) := by simp only [sub_apply]; ring
  rw [hsplit, add_mul]
  exact (abs_add_le _ _).trans (add_le_add hrec hmodel)

end DistributionalModels

/-! ### Base cases for distributional reconstruction -/

section BaseCases

/-- **Base Case 1 (transported constants)**: for any distributional
model $(\Pi, \Gamma)$ (allowing arbitrary negative homogeneities $\alpha_0 < 0$), any
$x_0 \in \mathbb{R}^d$, and $\tau_0 \in \prod_{a \in I} T_a$, $\mathcal{R} = \Pi_{x_0} \tau_0$
satisfies `HasReconstructionBound` for $f(x) = \Gamma_{x, x_0} \tau_0$ at every
$\gamma \in \mathbb{R}$ with constant $0$. -/
theorem hasReconstructionBound_transported_const {d : ℕ} {I : Type*} {T : I → Type*}
    [∀ a, SeminormedAddCommGroup (T a)] [∀ a, NormedSpace ℝ (T a)]
    {s : Fin d → ℕ} {deg : I → ℝ} {r : ℕ}
    {P : (Fin d → ℝ) → ((∀ a, T a) →ₗ[ℝ] 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ))}
    {Γ : (Fin d → ℝ) → (Fin d → ℝ) → ((∀ a, T a) →L[ℝ] (∀ a, T a))}
    (hmod : IsDistributionalModel s deg r P Γ) (x₀ : Fin d → ℝ) (τ₀ : ∀ a, T a) (γ : ℝ) :
    HasReconstructionBound s r P γ (fun x ↦ Γ x x₀ τ₀) (P x₀ τ₀) := fun _ _ ↦
  ⟨0, le_rfl, fun x _ _ _ _ _ _ ↦ by rw [hmod.2.2.2.1 x x₀ τ₀]; simp⟩

/-- Canonical **zero-order constant-function model** realization $\Pi^0_x(\tau) = \tau_0 \cdot 1$
in $\mathcal{D}'(\mathbb{R}^d, \mathbb{R})$ on `Fin 1 → ℝ`. -/
noncomputable def zeroOrderModelPi (d : ℕ) :
    (Fin d → ℝ) → ((Fin 1 → ℝ) →ₗ[ℝ] 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ)) :=
  fun _ ↦
  { toFun := fun τ ↦ Distribution.ofFun (⊤ : Opens (Fin d → ℝ)) (fun _ ↦ τ 0) volume ⊤
    map_add' := fun τ₁ τ₂ ↦ by
      change Distribution.ofFun (⊤ : Opens (Fin d → ℝ))
          ((fun _ ↦ τ₁ 0) + (fun _ ↦ τ₂ 0)) volume ⊤ = _
      exact Distribution.ofFun_add (locallyIntegrableOn_const (τ₁ 0))
        (locallyIntegrableOn_const (τ₂ 0))
    map_smul' := fun c τ ↦ by
      change Distribution.ofFun (⊤ : Opens (Fin d → ℝ)) (c • fun _ ↦ τ 0) volume ⊤ = _
      exact Distribution.ofFun_smul c }

/-- Definitional unfolding of `zeroOrderModelPi`. -/
lemma zeroOrderModelPi_def (d : ℕ) (x : Fin d → ℝ) (τ : Fin 1 → ℝ) :
    zeroOrderModelPi d x τ =
      Distribution.ofFun (⊤ : Opens (Fin d → ℝ)) (fun _ ↦ τ 0) volume ⊤ := by rfl

/-- Evaluation of `zeroOrderModelPi` on a test function. -/
@[simp, grind =] theorem zeroOrderModelPi_apply (d : ℕ) (x : Fin d → ℝ) (τ : Fin 1 → ℝ)
    (φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    zeroOrderModelPi d x τ φ = ∫ y, (φ : (Fin d → ℝ) → ℝ) y * τ 0 := by
  rw [zeroOrderModelPi_def, Distribution.ofFun_apply (locallyIntegrableOn_const (τ 0))]; rfl

/-- Canonical **zero-order identity transport** $\Gamma^0_{x, y} = \mathrm{id}$ on `Fin 1 → ℝ`. -/
@[expose] def zeroOrderModelGamma (d : ℕ) :
    (Fin d → ℝ) → (Fin d → ℝ) → ((Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ)) :=
  fun _ _ ↦ ContinuousLinearMap.id ℝ (Fin 1 → ℝ)

/-- Definitional unfolding of `zeroOrderModelGamma`. -/
lemma zeroOrderModelGamma_def (d : ℕ) (x y : Fin d → ℝ) :
    zeroOrderModelGamma d x y = ContinuousLinearMap.id ℝ (Fin 1 → ℝ) := by rfl

/-- Evaluation of `zeroOrderModelGamma` as the identity map. -/
@[simp, grind =] theorem zeroOrderModelGamma_apply (d : ℕ) (x y : Fin d → ℝ) (τ : Fin 1 → ℝ) :
    zeroOrderModelGamma d x y τ = τ := by rfl

/-- Positive witness: `(zeroOrderModelPi d, zeroOrderModelGamma d)` is a distributional model
of homogeneity $0$ on the nontrivial graded space `Fin 1 → ℝ`. -/
theorem isDistributionalModel_zeroOrder (d r : ℕ) (s : Fin d → ℕ) :
    IsDistributionalModel s (fun _ : Fin 1 ↦ (0 : ℝ)) r
      (zeroOrderModelPi d) (zeroOrderModelGamma d) := by
  refine ⟨fun _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ isStrictlyLowerTriangular_id _,
    fun _ _ _ ↦ rfl, fun _ _ ↦ ?_⟩
  refine ⟨(volume (Metric.closedBall (0 : Fin d → ℝ) 1)).toReal, ENNReal.toReal_nonneg,
    fun x _ lam hlam _ φ hφ a τ _ ↦ ?_, fun _ _ _ _ _ _ hlt ↦ (lt_irrefl (0 : ℝ) hlt).elim⟩
  have ha0 : a = 0 := Subsingleton.elim a 0
  subst ha0
  rw [zeroOrderModelPi_apply, integral_mul_const, integral_scaledTestFunction, abs_mul,
    Real.rpow_zero, mul_one, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((MeasureTheory.abs_integral_le_integral_abs).trans
    (integral_abs_le_volume_closedBall_of_isUnitBallTestFunction hφ)) (abs_nonneg _)

/-- Continuity derived from local $\gamma$-Hölder modelled-distribution regularity with respect
to a valid scaling $\mathfrak{s}$ and $\gamma > 0$. -/
theorem continuous_of_isDistModelledDistribution_zeroOrder {d : ℕ} {s : Fin d → ℕ}
    (hs : IsScaling s) {γ : ℝ} (hγ : 0 < γ) {g : (Fin d → ℝ) → ℝ}
    (hg : IsDistModelledDistribution s (fun _ : Fin 1 ↦ (0 : ℝ)) (zeroOrderModelGamma d) γ
      (fun x _ ↦ g x)) : Continuous g := by
  rw [continuous_iff_continuousAt]; intro x₀
  obtain ⟨C, hC, _, hinc⟩ := hg (Metric.closedBall x₀ 1) (isCompact_closedBall x₀ 1)
  rw [Metric.continuousAt_iff]; intro ε hε
  have hcont : ContinuousAt (fun y ↦ C * scaledDist s y x₀ ^ γ) x₀ :=
    continuousAt_const.mul ((continuous_scaledDist_left s x₀).continuousAt.rpow_const
      (Or.inr hγ.le))
  have hzero : C * scaledDist s x₀ x₀ ^ γ = 0 := by
    rw [scaledDist_self hs x₀, Real.zero_rpow hγ.ne', mul_zero]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont ε hε
  refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun y hy ↦ ?_⟩
  have hdiff := hinc y (Metric.mem_closedBall.mpr (le_of_lt (lt_of_lt_of_le hy (min_le_right _ _))))
    x₀ (Metric.mem_closedBall_self zero_le_one) 0 hγ
  simp only [zeroOrderModelGamma_apply, sub_zero, Real.norm_eq_abs] at hdiff
  have hclose := hδ (lt_of_lt_of_le hy (min_le_left _ _))
  rw [hzero, dist_zero_right, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hC (Real.rpow_nonneg (scaledDist_nonneg s y x₀) _))] at hclose
  rw [Real.dist_eq]; exact lt_of_le_of_lt hdiff hclose

/-- Negative witness: a discontinuous jump function fails `IsDistModelledDistribution` for
`zeroOrderModelGamma` whenever $d > 0$, `IsScaling s`, and $\gamma > 0$. -/
theorem exists_not_isDistModelledDistribution {d : ℕ} (hd : 0 < d) {s : Fin d → ℕ}
    (hs : IsScaling s) {γ : ℝ} (hγ : 0 < γ) :
    ∃ f : (Fin d → ℝ) → (Fin 1 → ℝ),
      ¬ IsDistModelledDistribution s (fun _ : Fin 1 ↦ (0 : ℝ)) (zeroOrderModelGamma d) γ f := by
  classical
  let f : (Fin d → ℝ) → (Fin 1 → ℝ) := fun x _ ↦ if x = 0 then 1 else 0
  refine ⟨f, fun hf ↦ ?_⟩
  obtain ⟨C, hC, _, hinc⟩ := hf (Metric.closedBall 0 1) (isCompact_closedBall 0 1)
  let i₀ : Fin d := ⟨0, hd⟩
  have hsi_pos : (0 : ℝ) < (s i₀ : ℝ) := Nat.cast_pos.mpr (hs i₀)
  have hexp_pos : 0 < γ / (s i₀ : ℝ) := div_pos hγ hsi_pos
  have hbase_pos : 0 < 1 / (2 * (C + 1)) := by positivity
  let t : ℝ := min 1 ((1 / (2 * (C + 1))) ^ ((s i₀ : ℝ) / γ))
  have ht_pos : 0 < t := lt_min zero_lt_one (Real.rpow_pos_of_pos hbase_pos _)
  let y : Fin d → ℝ := Pi.single i₀ t
  have hy_ne : y ≠ 0 := fun h ↦ ht_pos.ne' (by simpa [y] using congrFun h i₀)
  have hy_mem : y ∈ Metric.closedBall (0 : Fin d → ℝ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
    by_cases hi : i = i₀
    · subst hi
      simp only [y, Pi.single_eq_same, Real.norm_eq_abs, abs_of_pos ht_pos]
      exact min_le_left _ _
    · simp [y, Pi.single_eq_of_ne hi]
  have hsd : scaledDist s 0 y = t ^ ((s i₀ : ℝ)⁻¹) := by
    rw [scaledDist_def, Finset.sum_eq_single i₀]
    · simp [y, abs_of_pos ht_pos]
    · intro j _ hj
      simp [y, Pi.single_eq_of_ne hj,
        Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr (hs j).ne'))]
    · intro h; exact absurd (mem_univ i₀) h
  have hbd := hinc 0 (Metric.mem_closedBall_self zero_le_one) y hy_mem 0 hγ
  simp only [zeroOrderModelGamma_apply, sub_zero, f, hy_ne, ite_true, ite_false,
    Real.norm_eq_abs, abs_one] at hbd
  rw [hsd, ← Real.rpow_mul ht_pos.le, inv_mul_eq_div] at hbd
  have hpow_le : t ^ (γ / (s i₀ : ℝ)) ≤ 1 / (2 * (C + 1)) := by
    calc t ^ (γ / (s i₀ : ℝ))
        ≤ ((1 / (2 * (C + 1))) ^ ((s i₀ : ℝ) / γ)) ^ (γ / (s i₀ : ℝ)) :=
          Real.rpow_le_rpow ht_pos.le (min_le_right _ _) hexp_pos.le
      _ = 1 / (2 * (C + 1)) := by
          rw [← Real.rpow_mul hbase_pos.le, div_mul_div_cancel₀ hγ.ne',
            div_self hsi_pos.ne', Real.rpow_one]
  have hlt1 : C * t ^ (γ / (s i₀ : ℝ)) < 1 :=
    (mul_le_mul_of_nonneg_left hpow_le hC).trans_lt
      (by rw [mul_one_div, div_lt_one (by linarith)]; linarith)
  linarith

private lemma integrable_testFunction_mul_sub_const {d : ℕ} {h : (Fin d → ℝ) → ℝ}
    (hh : LocallyIntegrableOn h (⊤ : Opens (Fin d → ℝ)) volume) (c : ℝ)
    (ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    Integrable (fun y ↦ (ψ : (Fin d → ℝ) → ℝ) y * (h y - c)) volume :=
  ((ψ.integrable_smul hh).sub (ψ.integrable_smul (locallyIntegrableOn_const c))).congr
    (ae_of_all _ fun y ↦ by simp [smul_eq_mul, mul_sub])

private lemma ofFun_sub_zeroOrderModelPi_apply {d : ℕ} {h : (Fin d → ℝ) → ℝ}
    (hh : LocallyIntegrableOn h (⊤ : Opens (Fin d → ℝ)) volume) (x : Fin d → ℝ) (c : ℝ)
    (ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    (Distribution.ofFun (⊤ : Opens (Fin d → ℝ)) h volume ⊤ -
      zeroOrderModelPi d x (fun _ ↦ c)) ψ =
      ∫ y, (ψ : (Fin d → ℝ) → ℝ) y * (h y - c) := by
  rw [sub_apply, Distribution.ofFun_apply hh, zeroOrderModelPi_apply]
  have h1 : (∫ y, (ψ : (Fin d → ℝ) → ℝ) y • h y) - ∫ y, (ψ : (Fin d → ℝ) → ℝ) y * c =
      (∫ y, (ψ : (Fin d → ℝ) → ℝ) y • h y) - ∫ y, (ψ : (Fin d → ℝ) → ℝ) y • c := rfl
  rw [h1, ← integral_sub (ψ.integrable_smul hh) (ψ.integrable_smul (locallyIntegrableOn_const c))]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [smul_eq_mul, mul_sub])

/-- **Base Case 2 (zero-order locally $\gamma$-Hölder functions)**:
for any valid scaling $\mathfrak{s}$, order $r$, $\gamma > 0$, and locally $\gamma$-Hölder
function $g : \mathbb{R}^d \to \mathbb{R}$ (modeled in $\mathcal{D}^\gamma(\Gamma^0)$),
$\mathcal{R}_g = \mathrm{ofFun}(g)$ satisfies `HasReconstructionBound` for
`(zeroOrderModelPi d, zeroOrderModelGamma d)` and is **unique** among continuous-function
distributions $\mathrm{ofFun}(h)$. -/
theorem existsUnique_zeroOrderFunction_reconstruction {d r : ℕ} {s : Fin d → ℕ}
    (hs : IsScaling s) {γ : ℝ} (hγ : 0 < γ) {g : (Fin d → ℝ) → ℝ}
    (hg : IsDistModelledDistribution s (fun _ : Fin 1 ↦ (0 : ℝ)) (zeroOrderModelGamma d) γ
      (fun x _ ↦ g x)) :
    HasReconstructionBound s r (zeroOrderModelPi d) γ (fun x _ ↦ g x)
      (Distribution.ofFun (⊤ : Opens (Fin d → ℝ)) g volume ⊤) ∧
    ∀ h : (Fin d → ℝ) → ℝ, Continuous h →
      HasReconstructionBound s r (zeroOrderModelPi d) γ (fun x _ ↦ g x)
        (Distribution.ofFun (⊤ : Opens (Fin d → ℝ)) h volume ⊤) →
      Distribution.ofFun (⊤ : Opens (Fin d → ℝ)) h volume ⊤ =
        Distribution.ofFun (⊤ : Opens (Fin d → ℝ)) g volume ⊤ := by
  have hg_cont : Continuous g := continuous_of_isDistModelledDistribution_zeroOrder hs hγ hg
  have hg_loc : LocallyIntegrableOn g (⊤ : Opens (Fin d → ℝ)) volume :=
    hg_cont.locallyIntegrable.locallyIntegrableOn _
  refine ⟨fun K hK ↦ ?_, fun h hh_cont hh_rec ↦ ?_⟩
  · obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall 0
    let R₁ : ℝ := max R 0 + 1
    obtain ⟨Cg, hCg, _, hinc⟩ := hg (Metric.closedBall 0 R₁) (isCompact_closedBall 0 R₁)
    let V : ℝ := (volume (Metric.closedBall (0 : Fin d → ℝ) 1)).toReal
    refine ⟨Cg * (d : ℝ) ^ γ * V,
      mul_nonneg (mul_nonneg hCg (Real.rpow_nonneg (Nat.cast_nonneg d) _)) ENNReal.toReal_nonneg,
      fun x hx lam hlam hlam1 φ hφ ↦ ?_⟩
    have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hKR hx
    have hxK₁ : x ∈ Metric.closedBall (0 : Fin d → ℝ) R₁ := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith [le_max_left R 0]
    let ψ := scaledTestFunction s x hlam φ
    rw [ofFun_sub_zeroOrderModelPi_apply hg_loc]
    have hpt : ∀ y : Fin d → ℝ,
        |(ψ : (Fin d → ℝ) → ℝ) y * (g y - g x)| ≤
          |(ψ : (Fin d → ℝ) → ℝ) y| * (Cg * ((d : ℝ) * lam) ^ γ) := fun y ↦ by
      by_cases hψ0 : ψ y = 0
      · simp [hψ0]
      · rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hyx := norm_sub_le_of_scaledTestFunction_ne_zero hs hlam1 hφ hψ0
        have hyK₁ : y ∈ Metric.closedBall (0 : Fin d → ℝ) R₁ := by
          rw [Metric.mem_closedBall, dist_zero_right]
          have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa using norm_add_le (y - x) x
          linarith [le_max_left R 0]
        have hsd := scaledDist_le_of_scaledTestFunction_ne_zero hs hφ hψ0
        have hdiff := hinc y hyK₁ x hxK₁ 0 hγ
        simp only [zeroOrderModelGamma_apply, sub_zero, Real.norm_eq_abs] at hdiff
        exact hdiff.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (scaledDist_nonneg s y x) hsd hγ.le) hCg)
    calc |∫ y, (ψ : (Fin d → ℝ) → ℝ) y * (g y - g x)|
        ≤ ∫ y, |(ψ : (Fin d → ℝ) → ℝ) y * (g y - g x)| := MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ y, |(ψ : (Fin d → ℝ) → ℝ) y| * (Cg * ((d : ℝ) * lam) ^ γ) :=
          integral_mono (integrable_testFunction_mul_sub_const hg_loc (g x) ψ).norm
            ((ψ.integrable (locallyIntegrableOn_const (1 : ℝ))).norm.mul_const _) hpt
      _ = (∫ z, |(φ : (Fin d → ℝ) → ℝ) z|) * (Cg * ((d : ℝ) * lam) ^ γ) := by
          rw [integral_mul_const, integral_abs_scaledTestFunction]
      _ ≤ V * (Cg * ((d : ℝ) * lam) ^ γ) :=
          mul_le_mul_of_nonneg_right
            (integral_abs_le_volume_closedBall_of_isUnitBallTestFunction hφ)
            (mul_nonneg hCg (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg d) hlam.le) _))
      _ = Cg * (d : ℝ) ^ γ * V * lam ^ γ := by
          rw [Real.mul_rpow (Nat.cast_nonneg d) hlam.le]; ring
  · suffices hEq : h = g by rw [hEq]
    have hh_loc : LocallyIntegrableOn h (⊤ : Opens (Fin d → ℝ)) volume :=
      hh_cont.locallyIntegrable.locallyIntegrableOn _
    obtain ⟨φ₀, hφ₀_ub, hφ₀_nn, hI₀_pos⟩ := exists_nonneg_isUnitBallTestFunction_integral_pos d r
    set I₀ : ℝ := ∫ z, (φ₀ : (Fin d → ℝ) → ℝ) z
    ext x; by_contra hne
    have hdiff_pos : 0 < |h x - g x| := abs_pos.mpr (sub_ne_zero.mpr hne)
    let ε : ℝ := |h x - g x| / 3
    have hε : 0 < ε := by positivity
    obtain ⟨C, hC, hrec⟩ := hh_rec {x} isCompact_singleton
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hh_cont.continuousAt ε hε
    have hfrac_pos : 0 < ε * I₀ / (C + 1) := by positivity
    let lam : ℝ := min 1 (min (δ / 2) ((ε * I₀ / (C + 1)) ^ γ⁻¹))
    have hlam_pos : 0 < lam :=
      lt_min zero_lt_one (lt_min (half_pos hδ_pos) (Real.rpow_pos_of_pos hfrac_pos _))
    have hlam1 : lam ≤ 1 := min_le_left _ _
    have hlam_lt_δ : lam < δ :=
      lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hδ_pos)
    have hC_lam : C * lam ^ γ ≤ ε * I₀ := by
      have hlam_pow : lam ^ γ ≤ ε * I₀ / (C + 1) :=
        (Real.rpow_le_rpow hlam_pos.le ((min_le_right _ _).trans (min_le_right _ _)) hγ.le).trans_eq
          (Real.rpow_inv_rpow hfrac_pos.le hγ.ne')
      calc C * lam ^ γ ≤ C * (ε * I₀ / (C + 1)) := mul_le_mul_of_nonneg_left hlam_pow hC
        _ = (C / (C + 1)) * (ε * I₀) := by ring
        _ ≤ 1 * (ε * I₀) := mul_le_mul_of_nonneg_right
            ((div_le_one (by linarith)).mpr (by linarith)) (mul_pos hε hI₀_pos).le
        _ = ε * I₀ := one_mul _
    let ψ := scaledTestFunction s x hlam_pos φ₀
    have hψ_nn : ∀ y, 0 ≤ (ψ : (Fin d → ℝ) → ℝ) y := fun y ↦
      mul_nonneg (zpow_nonneg hlam_pos.le _) (hφ₀_nn _)
    have hterm1 : |∫ y, (ψ : (Fin d → ℝ) → ℝ) y * (h y - g x)| ≤ ε * I₀ := by
      rw [← ofFun_sub_zeroOrderModelPi_apply hh_loc]
      exact (hrec x rfl lam hlam_pos hlam1 φ₀ hφ₀_ub).trans hC_lam
    have hterm2 : |∫ y, (ψ : (Fin d → ℝ) → ℝ) y * (h y - h x)| ≤ ε * I₀ := by
      have hpt : ∀ y, |(ψ : (Fin d → ℝ) → ℝ) y * (h y - h x)| ≤ (ψ : (Fin d → ℝ) → ℝ) y * ε :=
        fun y ↦ by
        by_cases hψ0 : ψ y = 0
        · simp [hψ0]
        · rw [abs_mul, abs_of_nonneg (hψ_nn y)]
          refine mul_le_mul_of_nonneg_left ?_ (hψ_nn y)
          have hdist : dist y x < δ := by
            rw [dist_eq_norm]
            exact lt_of_le_of_lt
              (norm_sub_le_of_scaledTestFunction_ne_zero hs hlam1 hφ₀_ub hψ0) hlam_lt_δ
          simpa [Real.dist_eq] using (hδ hdist).le
      calc |∫ y, (ψ : (Fin d → ℝ) → ℝ) y * (h y - h x)|
          ≤ ∫ y, |(ψ : (Fin d → ℝ) → ℝ) y * (h y - h x)| :=
            MeasureTheory.abs_integral_le_integral_abs
        _ ≤ ∫ y, (ψ : (Fin d → ℝ) → ℝ) y * ε :=
            integral_mono (integrable_testFunction_mul_sub_const hh_loc (h x) ψ).norm
              ((ψ.integrable (locallyIntegrableOn_const (1 : ℝ))).mul_const ε) hpt
        _ = ε * I₀ := by rw [integral_mul_const, integral_scaledTestFunction, mul_comm]
    have hconst : (h x - g x) * I₀ =
        (∫ y, (ψ : (Fin d → ℝ) → ℝ) y * (h y - g x)) -
        (∫ y, (ψ : (Fin d → ℝ) → ℝ) y * (h y - h x)) := by
      rw [← integral_sub (integrable_testFunction_mul_sub_const hh_loc (g x) ψ)
        (integrable_testFunction_mul_sub_const hh_loc (h x) ψ)]
      have hfun : (fun y ↦ (ψ : (Fin d → ℝ) → ℝ) y * (h y - g x) -
          (ψ : (Fin d → ℝ) → ℝ) y * (h y - h x)) =
          fun y ↦ (ψ : (Fin d → ℝ) → ℝ) y * (h x - g x) := by ext y; ring
      rw [hfun, integral_mul_const, integral_scaledTestFunction, mul_comm]
    have habs : |h x - g x| * I₀ ≤ 2 * ε * I₀ := by
      have h1 : |(h x - g x) * I₀| ≤ 2 * ε * I₀ := by
        rw [hconst]
        calc _ ≤ |∫ y, (ψ : (Fin d → ℝ) → ℝ) y * (h y - g x)| +
                |∫ y, (ψ : (Fin d → ℝ) → ℝ) y * (h y - h x)| := abs_sub _ _
          _ ≤ ε * I₀ + ε * I₀ := add_le_add hterm1 hterm2
          _ = 2 * ε * I₀ := by ring
      rwa [abs_mul, abs_of_pos hI₀_pos] at h1
    have hcontra : |h x - g x| ≤ 2 * ε := le_of_mul_le_mul_right habs hI₀_pos
    dsimp only [ε] at hcontra; linarith

end BaseCases

/-! ### Sharpness counterexample at $\gamma \le 0$ -/

section SharpnessCounterexample

/-- The constant-one distribution $1 \in \mathcal{D}'(\mathbb{R}^d, \mathbb{R})$ acting by
$\langle 1, \varphi \rangle = \int_{\mathbb{R}^d} \varphi(z)\,dz$. -/
@[expose] noncomputable def constOneDist (d : ℕ) : 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ) :=
  Distribution.ofFun (⊤ : Opens (Fin d → ℝ)) (fun _ ↦ (1 : ℝ)) volume ⊤

/-- Definitional unfolding of `constOneDist`. -/
lemma constOneDist_def (d : ℕ) :
    constOneDist d =
      Distribution.ofFun (⊤ : Opens (Fin d → ℝ)) (fun _ ↦ (1 : ℝ)) volume ⊤ := by rfl

/-- Evaluation of `constOneDist` on a test function. -/
@[simp, grind =] theorem constOneDist_apply (d : ℕ) (φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    constOneDist d φ = ∫ z, (φ : (Fin d → ℝ) → ℝ) z := by
  rw [constOneDist_def, Distribution.ofFun_apply (locallyIntegrableOn_const (1 : ℝ))]; simp

/-- The constant-one distribution $1 \in \mathcal{D}'(\mathbb{R}^d, \mathbb{R})$ is nonzero. -/
theorem constOneDist_ne_zero (d : ℕ) : constOneDist d ≠ 0 := by
  intro h0
  obtain ⟨φ, _, _, hpos⟩ := exists_nonneg_isUnitBallTestFunction_integral_pos d 0
  have hev := congrArg (fun T : 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ) ↦ T φ) h0
  simp only [constOneDist_apply, zero_apply] at hev
  exact hpos.ne' hev

/-- For every nonpositive exponent $\gamma \le 0$, `constOneDist d` belongs to
$\mathcal{C}_{\mathfrak{s}}^\gamma$. -/
theorem hasLocalHolderRegularity_constOneDist (d r : ℕ) (s : Fin d → ℕ) {γ : ℝ} (hγ : γ ≤ 0) :
    HasLocalHolderRegularity s r γ (constOneDist d) := fun _ _ ↦ by
  refine ⟨(volume (Metric.closedBall (0 : Fin d → ℝ) 1)).toReal, ENNReal.toReal_nonneg,
    fun x _ lam hlam hlam1 φ hφ ↦ ?_⟩
  rw [constOneDist_apply, integral_scaledTestFunction]
  have h1 : (1 : ℝ) ≤ lam ^ γ := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hlam hlam1 hγ
  calc |∫ z, (φ : (Fin d → ℝ) → ℝ) z|
      ≤ ∫ z, |(φ : (Fin d → ℝ) → ℝ) z| := MeasureTheory.abs_integral_le_integral_abs
    _ ≤ (volume (Metric.closedBall (0 : Fin d → ℝ) 1)).toReal :=
        integral_abs_le_volume_closedBall_of_isUnitBallTestFunction hφ
    _ = (volume (Metric.closedBall (0 : Fin d → ℝ) 1)).toReal * 1 := (mul_one _).symm
    _ ≤ (volume (Metric.closedBall (0 : Fin d → ℝ) 1)).toReal * lam ^ γ :=
        mul_le_mul_of_nonneg_left h1 ENNReal.toReal_nonneg

/-- Shifting any reconstruction $\mathcal{R}$ by $c \cdot 1$ preserves `HasReconstructionBound`
whenever $\gamma \le 0$. -/
theorem hasReconstructionBound_add_smul_constOneDist_of_nonpos {d : ℕ} {I : Type*} {T : I → Type*}
    [∀ a, SeminormedAddCommGroup (T a)] [∀ a, NormedSpace ℝ (T a)] {s : Fin d → ℕ} {r : ℕ}
    {P : (Fin d → ℝ) → ((∀ a, T a) →ₗ[ℝ] 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ))}
    {γ : ℝ} {f : (Fin d → ℝ) → ∀ a, T a} {R : 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hγ : γ ≤ 0) (hR : HasReconstructionBound s r P γ f R) (c : ℝ) :
    HasReconstructionBound s r P γ f (R + c • constOneDist d) := fun K hK ↦ by
  obtain ⟨C₁, hC₁, hb₁⟩ := hR K hK
  obtain ⟨C₂, hC₂, hb₂⟩ := (hasLocalHolderRegularity_constOneDist d r s hγ).smul c K hK
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun x hx lam hlam hlam1 φ hφ ↦ ?_⟩
  have hdecomp : (R + c • constOneDist d - P x (f x)) (scaledTestFunction s x hlam φ) =
      (R - P x (f x)) (scaledTestFunction s x hlam φ) +
      (c • constOneDist d) (scaledTestFunction s x hlam φ) := by
    simp only [sub_apply, add_apply]; ring
  rw [hdecomp, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hb₁ x hx lam hlam hlam1 φ hφ)
    (hb₂ x hx lam hlam hlam1 φ hφ))

/-- **Sharpness of $\gamma > 0$**: for every $\gamma \le 0$, every
model $\Pi$, every section $f$, every $\mathcal{R}$ satisfying `HasReconstructionBound`, and every
$c \ne 0$, $\mathcal{R}' = \mathcal{R} + c \cdot 1 \ne \mathcal{R}$ also satisfies
`HasReconstructionBound`. -/
theorem exists_ne_distributionalReconstruction_of_nonpos {d : ℕ} {I : Type*} {T : I → Type*}
    [∀ a, SeminormedAddCommGroup (T a)] [∀ a, NormedSpace ℝ (T a)] {s : Fin d → ℕ} {r : ℕ}
    {P : (Fin d → ℝ) → ((∀ a, T a) →ₗ[ℝ] 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ))}
    {γ : ℝ} {f : (Fin d → ℝ) → ∀ a, T a} {R : 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hγ : γ ≤ 0) (hR : HasReconstructionBound s r P γ f R) {c : ℝ} (hc : c ≠ 0) :
    R + c • constOneDist d ≠ R ∧ HasReconstructionBound s r P γ f (R + c • constOneDist d) := by
  refine ⟨fun heq ↦ ?_, hasReconstructionBound_add_smul_constOneDist_of_nonpos hγ hR c⟩
  have hsmul : c • constOneDist d = 0 := by simpa using congrArg (· - R) heq
  exact constOneDist_ne_zero d ((smul_eq_zero.mp hsmul).resolve_left hc)

end SharpnessCounterexample

/-! ### Hairer's distributional reconstruction theorem and corollaries -/

/-- **Hairer's Distributional Reconstruction Theorem** (Hairer 2014, *Invent. Math.* 198(2),
269–504): for a valid anisotropic scaling $\mathfrak{s}$ on $\mathbb{R}^d$ ($d \ge 1$), a finite
regularity structure with minimal homogeneity $\alpha_0$, test-function order $r > -\alpha_0$,
exponent $\gamma > 0$, distributional model $(\Pi, \Gamma)$, and $\gamma$-truncated
$f \in \mathcal{D}^\gamma(\Gamma)$, there exists a unique distribution
$\mathcal{R} \in \mathcal{D}'(\mathbb{R}^d, \mathbb{R})$ satisfying `HasReconstructionBound`. -/
theorem hairer_distributional_reconstruction {d : ℕ} {I : Type*} {T : I → Type*}
    [Finite I] [∀ a, SeminormedAddCommGroup (T a)] [∀ a, NormedSpace ℝ (T a)]
    {s : Fin d → ℕ} {deg : I → ℝ} {r : ℕ} {α₀ γ : ℝ}
    {P : (Fin d → ℝ) → ((∀ a, T a) →ₗ[ℝ] 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ))}
    {Γ : (Fin d → ℝ) → (Fin d → ℝ) → ((∀ a, T a) →L[ℝ] (∀ a, T a))}
    {f : (Fin d → ℝ) → ∀ a, T a}
    (hd : 0 < d) (hs : IsScaling s)
    (hα₀ : ∀ a : I, α₀ ≤ deg a) (hr : -α₀ < (r : ℝ)) (hγ : 0 < γ)
    (hmod : IsDistributionalModel s deg r P Γ)
    (hf : IsDistModelledDistribution s deg Γ γ f)
    (htrunc : IsTruncatedAtOn deg Set.univ γ f) :
    ∃! R : 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ), HasReconstructionBound s r P γ f R :=
  hairer_distributional_reconstruction_aux hd hs hα₀ hr hγ hmod hf htrunc
    fun _ _ _ _ ↦ TestFunction.ext fun _ ↦ by
      simp only [scaledTestFunction_apply, anisoScale_apply, scalingDim_eq_sum, Nat.cast_sum]
      congr 2

section HairerDistributionalReconstruction

variable {d : ℕ} {I : Type*} {T : I → Type*}
  [Finite I] [∀ a, SeminormedAddCommGroup (T a)] [∀ a, NormedSpace ℝ (T a)]
  {s : Fin d → ℕ} {deg : I → ℝ} {r : ℕ} {α₀ γ : ℝ}
  {P : (Fin d → ℝ) → ((∀ a, T a) →ₗ[ℝ] 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ))}
  {Γ : (Fin d → ℝ) → (Fin d → ℝ) → ((∀ a, T a) →L[ℝ] (∀ a, T a))}

/-- The canonical **distributional reconstruction operator** $\mathcal{R} f \in
\mathcal{D}'(\mathbb{R}^d, \mathbb{R})$ extracted from `hairer_distributional_reconstruction`. -/
noncomputable def distributionalReconstruct {f : (Fin d → ℝ) → ∀ a, T a}
    (hd : 0 < d) (hs : IsScaling s) (hα₀ : ∀ a : I, α₀ ≤ deg a) (hr : -α₀ < (r : ℝ)) (hγ : 0 < γ)
    (hmod : IsDistributionalModel s deg r P Γ) (hf : IsDistModelledDistribution s deg Γ γ f)
    (htrunc : IsTruncatedAtOn deg Set.univ γ f) : 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ) :=
  Classical.choose (hairer_distributional_reconstruction hd hs hα₀ hr hγ hmod hf htrunc)

/-- Definitional unfolding of `distributionalReconstruct`. -/
lemma distributionalReconstruct_def {f : (Fin d → ℝ) → ∀ a, T a}
    (hd : 0 < d) (hs : IsScaling s) (hα₀ : ∀ a : I, α₀ ≤ deg a) (hr : -α₀ < (r : ℝ)) (hγ : 0 < γ)
    (hmod : IsDistributionalModel s deg r P Γ) (hf : IsDistModelledDistribution s deg Γ γ f)
    (htrunc : IsTruncatedAtOn deg Set.univ γ f) :
    distributionalReconstruct hd hs hα₀ hr hγ hmod hf htrunc =
      Classical.choose
        (hairer_distributional_reconstruction hd hs hα₀ hr hγ hmod hf htrunc) := by rfl

/-- `distributionalReconstruct` satisfies `HasReconstructionBound`. -/
theorem hasReconstructionBound_distributionalReconstruct {f : (Fin d → ℝ) → ∀ a, T a}
    (hd : 0 < d) (hs : IsScaling s) (hα₀ : ∀ a : I, α₀ ≤ deg a) (hr : -α₀ < (r : ℝ)) (hγ : 0 < γ)
    (hmod : IsDistributionalModel s deg r P Γ) (hf : IsDistModelledDistribution s deg Γ γ f)
    (htrunc : IsTruncatedAtOn deg Set.univ γ f) :
    HasReconstructionBound s r P γ f
      (distributionalReconstruct hd hs hα₀ hr hγ hmod hf htrunc) :=
  (Classical.choose_spec (hairer_distributional_reconstruction hd hs hα₀ hr hγ hmod hf htrunc)).1

/-- Uniqueness characterization of `distributionalReconstruct`. -/
theorem eq_distributionalReconstruct_of_hasReconstructionBound
    {f : (Fin d → ℝ) → ∀ a, T a} {R : 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hd : 0 < d) (hs : IsScaling s) (hα₀ : ∀ a : I, α₀ ≤ deg a) (hr : -α₀ < (r : ℝ)) (hγ : 0 < γ)
    (hmod : IsDistributionalModel s deg r P Γ) (hf : IsDistModelledDistribution s deg Γ γ f)
    (htrunc : IsTruncatedAtOn deg Set.univ γ f) (hR : HasReconstructionBound s r P γ f R) :
    R = distributionalReconstruct hd hs hα₀ hr hγ hmod hf htrunc :=
  (Classical.choose_spec
    (hairer_distributional_reconstruction hd hs hα₀ hr hγ hmod hf htrunc)).2 R hR

/-- Reconstruction of the zero modelled distribution is $0$. -/
theorem distributionalReconstruct_zero (hd : 0 < d) (hs : IsScaling s)
    (hα₀ : ∀ a : I, α₀ ≤ deg a) (hr : -α₀ < (r : ℝ)) (hγ : 0 < γ)
    (hmod : IsDistributionalModel s deg r P Γ) :
    distributionalReconstruct hd hs hα₀ hr hγ hmod
      (isDistModelledDistribution_zero s deg Γ γ) (fun _ _ _ _ ↦ rfl) = 0 :=
  (eq_distributionalReconstruct_of_hasReconstructionBound hd hs hα₀ hr hγ hmod
    (isDistModelledDistribution_zero s deg Γ γ) (fun _ _ _ _ ↦ rfl)
    (hasReconstructionBound_zero s r P γ)).symm

/-- Additivity of the distributional reconstruction operator:
$\mathcal{R}(f + g) = \mathcal{R} f + \mathcal{R} g$. -/
theorem distributionalReconstruct_add {f g : (Fin d → ℝ) → ∀ a, T a}
    (hd : 0 < d) (hs : IsScaling s) (hα₀ : ∀ a : I, α₀ ≤ deg a) (hr : -α₀ < (r : ℝ)) (hγ : 0 < γ)
    (hmod : IsDistributionalModel s deg r P Γ)
    (hf : IsDistModelledDistribution s deg Γ γ f) (hg : IsDistModelledDistribution s deg Γ γ g)
    (htf : IsTruncatedAtOn deg Set.univ γ f) (htg : IsTruncatedAtOn deg Set.univ γ g) :
    distributionalReconstruct hd hs hα₀ hr hγ hmod (hf.add hg) (htf.add htg) =
      distributionalReconstruct hd hs hα₀ hr hγ hmod hf htf +
      distributionalReconstruct hd hs hα₀ hr hγ hmod hg htg :=
  (eq_distributionalReconstruct_of_hasReconstructionBound hd hs hα₀ hr hγ hmod
    (hf.add hg) (htf.add htg)
    ((hasReconstructionBound_distributionalReconstruct hd hs hα₀ hr hγ hmod hf htf).add
      (hasReconstructionBound_distributionalReconstruct hd hs hα₀ hr hγ hmod hg htg))).symm

/-- Real homogeneity of the distributional reconstruction operator:
$\mathcal{R}(c \cdot f) = c \cdot \mathcal{R} f$. -/
theorem distributionalReconstruct_smul (c : ℝ) {f : (Fin d → ℝ) → ∀ a, T a}
    (hd : 0 < d) (hs : IsScaling s) (hα₀ : ∀ a : I, α₀ ≤ deg a) (hr : -α₀ < (r : ℝ)) (hγ : 0 < γ)
    (hmod : IsDistributionalModel s deg r P Γ) (hf : IsDistModelledDistribution s deg Γ γ f)
    (htf : IsTruncatedAtOn deg Set.univ γ f) :
    distributionalReconstruct hd hs hα₀ hr hγ hmod (hf.smul c) (htf.smul c) =
      c • distributionalReconstruct hd hs hα₀ hr hγ hmod hf htf :=
  (eq_distributionalReconstruct_of_hasReconstructionBound hd hs hα₀ hr hγ hmod
    (hf.smul c) (htf.smul c)
    ((hasReconstructionBound_distributionalReconstruct hd hs hα₀ hr hγ hmod hf htf).smul c)).symm

/-- Subtractivity of the distributional reconstruction operator:
$\mathcal{R}(f - g) = \mathcal{R} f - \mathcal{R} g$. -/
theorem distributionalReconstruct_sub {f g : (Fin d → ℝ) → ∀ a, T a}
    (hd : 0 < d) (hs : IsScaling s) (hα₀ : ∀ a : I, α₀ ≤ deg a) (hr : -α₀ < (r : ℝ)) (hγ : 0 < γ)
    (hmod : IsDistributionalModel s deg r P Γ)
    (hf : IsDistModelledDistribution s deg Γ γ f) (hg : IsDistModelledDistribution s deg Γ γ g)
    (htf : IsTruncatedAtOn deg Set.univ γ f) (htg : IsTruncatedAtOn deg Set.univ γ g) :
    distributionalReconstruct hd hs hα₀ hr hγ hmod (hf.sub hg) (htf.sub htg) =
      distributionalReconstruct hd hs hα₀ hr hγ hmod hf htf -
      distributionalReconstruct hd hs hα₀ hr hγ hmod hg htg :=
  (eq_distributionalReconstruct_of_hasReconstructionBound hd hs hα₀ hr hγ hmod
    (hf.sub hg) (htf.sub htg)
    ((hasReconstructionBound_distributionalReconstruct hd hs hα₀ hr hγ hmod hf htf).sub
      (hasReconstructionBound_distributionalReconstruct hd hs hα₀ hr hγ hmod hg htg))).symm

/-- Exact evaluation on transported constants: for $\tau_0$ truncated below $\gamma$,
$\mathcal{R}(x \mapsto \Gamma_{x, x_0} \tau_0) = \Pi_{x_0} \tau_0$. -/
theorem distributionalReconstruct_transported_const (hd : 0 < d) (hs : IsScaling s)
    (hα₀ : ∀ a : I, α₀ ≤ deg a) (hr : -α₀ < (r : ℝ)) (hγ : 0 < γ)
    (hmod : IsDistributionalModel s deg r P Γ) (x₀ : Fin d → ℝ) {τ₀ : ∀ a, T a}
    (hτ₀ : ∀ a : I, γ ≤ deg a → τ₀ a = 0) :
    distributionalReconstruct hd hs hα₀ hr hγ hmod
      (isDistModelledDistribution_transported_const hmod x₀ τ₀ γ)
      (isTruncatedAtOn_transported_const hmod x₀ hτ₀) = P x₀ τ₀ :=
  (eq_distributionalReconstruct_of_hasReconstructionBound hd hs hα₀ hr hγ hmod
    (isDistModelledDistribution_transported_const hmod x₀ τ₀ γ)
    (isTruncatedAtOn_transported_const hmod x₀ hτ₀)
    (hasReconstructionBound_transported_const hmod x₀ τ₀ γ)).symm

/-- Regularity of the reconstructed distribution:
$\mathcal{R} f \in \mathcal{C}_{\mathfrak{s}}^{\min(\alpha_0, \gamma)}$. -/
theorem hasLocalHolderRegularity_distributionalReconstruct {f : (Fin d → ℝ) → ∀ a, T a}
    (hd : 0 < d) (hs : IsScaling s) (hα₀ : ∀ a : I, α₀ ≤ deg a) (hr : -α₀ < (r : ℝ)) (hγ : 0 < γ)
    (hmod : IsDistributionalModel s deg r P Γ) (hf : IsDistModelledDistribution s deg Γ γ f)
    (htrunc : IsTruncatedAtOn deg Set.univ γ f) :
    HasLocalHolderRegularity s r (min α₀ γ)
      (distributionalReconstruct hd hs hα₀ hr hγ hmod hf htrunc) :=
  (hasReconstructionBound_distributionalReconstruct hd hs hα₀ hr hγ hmod hf
    htrunc).hasLocalHolderRegularity hα₀ hmod hf htrunc

end HairerDistributionalReconstruction

end PaperLib.ProbabilityTheory
