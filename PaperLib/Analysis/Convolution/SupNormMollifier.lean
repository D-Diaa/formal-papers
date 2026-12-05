module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Convolution

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Calculus.ContDiff.Convolution

/-!
# Product Smooth Mollification in the Sup-Norm and Constant-Shift Calculus

This module constructs a compactly supported, permutation-invariant, unit-normalized $C^\infty$
product mollifier on finite-dimensional coordinate spaces $\iota \to \mathbb{R}$ equipped with the
canonical $\ell_\infty$ sup-norm, together with constant-shift equivariance and coordinate partial
derivative calculus.

## Main declarations

* `MeasureTheory.onesVec`, `MeasureTheory.norm_onesVec`, `MeasureTheory.norm_onesVec_le`:
  the all-ones vector $\mathbf{1}_\iota$ and its sup-norm bounds.
* `MeasureTheory.IsPermInvariant`, `MeasureTheory.permCLM`, `MeasureTheory.norm_comp_perm`,
  `MeasureTheory.fderiv_comp_perm`, `MeasureTheory.fderiv_two_comp_perm`,
  `MeasureTheory.fderiv_two_comp_perm_diag`: coordinate permutation invariance, the continuous
  linear permutation operator, and unconditional first- and second-order chain rules.
* `MeasureTheory.IsConstShiftEquivariant`, `MeasureTheory.IsConstShiftEquivariant.sub_const_smul`,
  `MeasureTheory.lipschitzWith_one_of_monotone_of_isConstShiftEquivariant`: additive constant-shift
  equivariance $f(x + c\mathbf{1}_\iota) = f(x) + c$ and $1$-Lipschitz continuity in the sup-norm.
* `MeasureTheory.coordCLM`, `MeasureTheory.coordPartial`, `MeasureTheory.coordPartial2`,
  `MeasureTheory.clm_apply_eq_sum_pi_single`, `MeasureTheory.clm2_apply_eq_sum_pi_single`,
  `MeasureTheory.fderiv_apply_eq_sum_coordPartial`, `Monotone.coordPartial_nonneg`,
  `MeasureTheory.IsConstShiftEquivariant.fderiv_onesVec`,
  `MeasureTheory.IsConstShiftEquivariant.sum_coordPartial`,
  `MeasureTheory.IsConstShiftEquivariant.fderiv_add_smul_onesVec`,
  `MeasureTheory.IsConstShiftEquivariant.fderiv_two_onesVec_left`,
  `MeasureTheory.IsConstShiftEquivariant.fderiv_two_onesVec_right`,
  `MeasureTheory.IsConstShiftEquivariant.sum_coordPartial2_eq_zero`: coordinate partial derivatives
  and directional derivative identities along $\mathbf{1}_\iota$.
* `MeasureTheory.bump1D`, `MeasureTheory.mollifier1D`, `MeasureTheory.prodMollifier`,
  `MeasureTheory.contDiff_prodMollifier`, `MeasureTheory.hasCompactSupport_prodMollifier`,
  `MeasureTheory.integral_prodMollifier`, `MeasureTheory.support_prodMollifier_subset_ball`,
  `MeasureTheory.tsupport_prodMollifier_subset_closedBall`: unit-normalized $C^\infty$ product
  bump kernel supported in the sup-norm ball of radius $\sigma$.
* `MeasureTheory.supNormMollify`, `MeasureTheory.contDiff_supNormMollify`,
  `MeasureTheory.abs_supNormMollify_sub_self_le`, `Monotone.supNormMollify`,
  `MeasureTheory.IsPermInvariant.supNormMollify`,
  `MeasureTheory.IsConstShiftEquivariant.supNormMollify`, `LipschitzWith.supNormMollify`,
  `MeasureTheory.supNormMollify_mono_of_le_on_closedBall`,
  `MeasureTheory.norm_fderiv_supNormMollify_le_of_lipschitzWith`,
  `MeasureTheory.exists_uniform_norm_iteratedFDeriv_supNormMollify_le`,
  `MeasureTheory.exists_uniform_norm_fderiv_two_supNormMollify_le`,
  `MeasureTheory.exists_uniform_norm_fderiv_three_supNormMollify_le`: sup-norm mollification,
  structure preservation, comparison, and uniform higher-order derivative bounds.
-/

public section
noncomputable section

namespace MeasureTheory

open ContinuousLinearMap Filter Metric Set
open scoped ContDiff Convolution NNReal Topology

/-! ### Section 1: Constant shifts, permutation action, and equivariance -/

section ShiftAndPerm

/-- The all-ones vector $\mathbf{1}_\iota : \iota \to \mathbb{R}$. -/
def onesVec (ι : Type*) : ι → ℝ := fun _ ↦ 1

theorem onesVec_def (ι : Type*) : onesVec ι = fun _ ↦ 1 := by rfl

@[simp, grind =] theorem onesVec_apply (ι : Type*) (i : ι) : onesVec ι i = 1 := by rfl

/-- On a nonempty finite index type, the sup-norm of `onesVec ι` equals $1$. -/
@[simp] theorem norm_onesVec {ι : Type*} [Fintype ι] [Nonempty ι] : ‖onesVec ι‖ = 1 := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by simp) ?_
  obtain ⟨i⟩ := ‹Nonempty ι›; simpa using norm_le_pi_norm (onesVec ι) i

/-- For any finite index type, the sup-norm of `onesVec ι` is at most $1$. -/
theorem norm_onesVec_le {ι : Type*} [Fintype ι] : ‖onesVec ι‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by simp

/-- Permutation invariance $f(x \circ \pi) = f(x)$ for all $\pi \in \mathrm{Perm}(\iota)$ and
$x : \iota \to \mathbb{R}$. -/
def IsPermInvariant {ι : Type*} (f : (ι → ℝ) → ℝ) : Prop :=
  ∀ (π : Equiv.Perm ι) (x : ι → ℝ), f (x ∘ π) = f x

theorem isPermInvariant_def {ι : Type*} (f : (ι → ℝ) → ℝ) :
    IsPermInvariant f ↔ ∀ (π : Equiv.Perm ι) (x : ι → ℝ), f (x ∘ π) = f x := Iff.rfl

theorem isPermInvariant_iff {ι : Type*} {f : (ι → ℝ) → ℝ} :
    IsPermInvariant f ↔ ∀ (π : Equiv.Perm ι) (x : ι → ℝ), f (x ∘ π) = f x := Iff.rfl

/-- The coordinate sum $x \mapsto \sum_i x_i$ on $\iota \to \mathbb{R}$ is permutation-invariant. -/
theorem isPermInvariant_sum {ι : Type*} [Fintype ι] :
    IsPermInvariant (fun x : ι → ℝ ↦ ∑ i, x i) := fun π x ↦ Equiv.sum_comp π x

/-- The continuous linear coordinate-permutation operator $x \mapsto x \circ \pi$ on
$\iota \to \mathbb{R}$. -/
def permCLM {ι : Type*} (π : Equiv.Perm ι) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (π i)

theorem permCLM_def {ι : Type*} (π : Equiv.Perm ι) :
    permCLM π = ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (π i) := by rfl

@[simp, grind =] theorem permCLM_apply {ι : Type*} (π : Equiv.Perm ι) (x : ι → ℝ) :
    permCLM π x = x ∘ π := by rfl

/-- Action of `MeasureTheory.permCLM` on a single-coordinate basis vector. -/
@[grind =] theorem permCLM_single {ι : Type*} [DecidableEq ι] (π : Equiv.Perm ι) (i : ι) (r : ℝ) :
    permCLM π (Pi.single i r) = Pi.single (π.symm i) r := by
  ext j; simp only [permCLM_apply, Function.comp_apply, Pi.single_apply]
  by_cases h : π j = i
  · have h' : j = π.symm i := by rw [← h, Equiv.symm_apply_apply]
    simp [h']
  · have h' : j ≠ π.symm i := fun hj ↦ h (by rw [hj, Equiv.apply_symm_apply])
    simp [h, h']

private def permCLE {ι : Type*} (π : Equiv.Perm ι) : (ι → ℝ) ≃L[ℝ] (ι → ℝ) where
  toLinearMap := (permCLM π).toLinearMap
  invFun := permCLM π.symm
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  continuous_toFun := (permCLM π).continuous
  continuous_invFun := (permCLM π.symm).continuous

/-- Coordinate permutation preserves the $\ell_\infty$ sup-norm on $\iota \to \mathbb{R}$. -/
theorem norm_comp_perm {ι : Type*} [Fintype ι] (π : Equiv.Perm ι) (x : ι → ℝ) :
    ‖x ∘ π‖ = ‖x‖ := by
  refine le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i ↦ norm_le_pi_norm x (π i))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg (x ∘ π))).mpr fun i ↦ ?_)
  simpa [Function.comp_apply] using norm_le_pi_norm (x ∘ π) (π.symm i)

/-- Unconditional first-order Fréchet chain rule for precomposition with a coordinate permutation
on $\iota \to \mathbb{R}$ (for finite $\iota$). -/
theorem fderiv_comp_perm {ι : Type*} [Finite ι] (π : Equiv.Perm ι) (f : (ι → ℝ) → ℝ)
    (x : ι → ℝ) :
    fderiv ℝ (fun y ↦ f (y ∘ π)) x = (fderiv ℝ f (x ∘ π)).comp (permCLM π) := by
  have := Fintype.ofFinite ι
  exact (permCLE π).comp_right_fderiv (f := f) (x := x)

/-- Unconditional second-order Fréchet chain rule for precomposition with a coordinate permutation
on $\iota \to \mathbb{R}$ (for finite $\iota$). -/
theorem fderiv_two_comp_perm {ι : Type*} [Finite ι] (π : Equiv.Perm ι) (f : (ι → ℝ) → ℝ)
    (x v w : ι → ℝ) :
    fderiv ℝ (fderiv ℝ (fun y ↦ f (y ∘ π))) x v w =
      fderiv ℝ (fderiv ℝ f) (x ∘ π) (v ∘ π) (w ∘ π) := by
  have := Fintype.ofFinite ι
  let e : ((ι → ℝ) →L[ℝ] ℝ) ≃L[ℝ] ((ι → ℝ) →L[ℝ] ℝ) :=
    ContinuousLinearEquiv.arrowCongr (permCLE π.symm) (ContinuousLinearEquiv.refl ℝ ℝ)
  have hf1 : fderiv ℝ (fun y ↦ f (y ∘ π)) = (e ∘ fderiv ℝ f) ∘ permCLE π := by
    funext y; ext z
    change fderiv ℝ (fun y ↦ f (y ∘ π)) y z = fderiv ℝ f (y ∘ π) (z ∘ π)
    rw [fderiv_comp_perm]; rfl
  rw [hf1, (permCLE π).comp_right_fderiv, e.comp_fderiv]; rfl

/-- Diagonal second-order Fréchet chain rule for precomposition with a coordinate permutation on
$\iota \to \mathbb{R}$ (for finite $\iota$). -/
theorem fderiv_two_comp_perm_diag {ι : Type*} [Finite ι] (π : Equiv.Perm ι) (f : (ι → ℝ) → ℝ)
    (x v : ι → ℝ) :
    fderiv ℝ (fderiv ℝ (fun y ↦ f (y ∘ π))) x v v =
      fderiv ℝ (fderiv ℝ f) (x ∘ π) (v ∘ π) (v ∘ π) :=
  fderiv_two_comp_perm π f x v v

/-- Constant-shift equivariance $f(x + c\mathbf{1}_\iota) = f(x) + c$ for all
$x : \iota \to \mathbb{R}$ and $c \in \mathbb{R}$. -/
def IsConstShiftEquivariant {ι : Type*} (f : (ι → ℝ) → ℝ) : Prop :=
  ∀ (x : ι → ℝ) (c : ℝ), f (x + c • onesVec ι) = f x + c

theorem isConstShiftEquivariant_def {ι : Type*} (f : (ι → ℝ) → ℝ) :
    IsConstShiftEquivariant f ↔ ∀ (x : ι → ℝ) (c : ℝ), f (x + c • onesVec ι) = f x + c := Iff.rfl

theorem isConstShiftEquivariant_iff {ι : Type*} {f : (ι → ℝ) → ℝ} :
    IsConstShiftEquivariant f ↔ ∀ (x : ι → ℝ) (c : ℝ), f (x + c • onesVec ι) = f x + c := Iff.rfl

/-- Subtraction form of constant-shift equivariance: $f(x - c\mathbf{1}_\iota) = f(x) - c$. -/
theorem IsConstShiftEquivariant.sub_const_smul {ι : Type*} {f : (ι → ℝ) → ℝ}
    (hf : IsConstShiftEquivariant f) (x : ι → ℝ) (c : ℝ) :
    f (x - c • onesVec ι) = f x - c := by
  simpa [sub_eq_add_neg, neg_smul] using hf x (-c)

/-- Coordinate evaluation $x \mapsto x_i$ is constant-shift equivariant. -/
theorem isConstShiftEquivariant_eval {ι : Type*} (i : ι) :
    IsConstShiftEquivariant (fun x : ι → ℝ ↦ x i) := fun x c ↦ by simp

/-- No function on an empty index type is constant-shift equivariant. -/
theorem not_isConstShiftEquivariant_of_isEmpty {ι : Type*} [IsEmpty ι] (f : (ι → ℝ) → ℝ) :
    ¬ IsConstShiftEquivariant f := by
  intro hf; have h1 := hf 0 1
  rw [Subsingleton.elim ((0 : ι → ℝ) + (1 : ℝ) • onesVec ι) 0] at h1; linarith

/-- Any coordinatewise monotone, constant-shift equivariant function on $\iota \to \mathbb{R}$
(for finite $\iota$) is $1$-Lipschitz in the canonical $\ell_\infty$ sup-norm. -/
theorem lipschitzWith_one_of_monotone_of_isConstShiftEquivariant {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → ℝ} (hmono : Monotone f) (hshift : IsConstShiftEquivariant f) :
    LipschitzWith 1 f := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, abs_le]
  have hbound : ∀ u v : ι → ℝ, f u - f v ≤ ‖u - v‖ := fun u v ↦ by
    have hle : u ≤ v + ‖u - v‖ • onesVec ι := fun i ↦ by
      have hi : |u i - v i| ≤ ‖u - v‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (u - v) i
      simp only [Pi.add_apply, Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one]
      linarith [(le_abs_self _).trans hi]
    linarith [show f u ≤ f v + ‖u - v‖ by simpa [hshift v ‖u - v‖] using hmono hle]
  refine ⟨?_, hbound x y⟩
  have hrev := hbound y x; rw [norm_sub_rev] at hrev; linarith

end ShiftAndPerm

/-! ### Section 2: Coordinate partial derivatives and constant-shift calculus -/

section CoordPartials

variable {ι : Type*}

/-- The $i$-th coordinate projection as a continuous linear functional
$(\iota \to \mathbb{R}) \to_L \mathbb{R}$. -/
def coordCLM (i : ι) : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i

theorem coordCLM_def (i : ι) : coordCLM i = ContinuousLinearMap.proj (R := ℝ) i := by rfl

@[simp, grind =] theorem coordCLM_apply (i : ι) (x : ι → ℝ) : coordCLM i x = x i := by rfl

/-- The $i$-th coordinate partial derivative $\partial_i f(x) = Df(x)(e_i)$ on
$\iota \to \mathbb{R}$. -/
def coordPartial [DecidableEq ι] (i : ι) (f : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

theorem coordPartial_def [DecidableEq ι] (i : ι) (f : (ι → ℝ) → ℝ) :
    coordPartial i f = fun x ↦ fderiv ℝ f x (Pi.single i 1) := by rfl

@[simp, grind =] theorem coordPartial_apply [DecidableEq ι] (i : ι) (f : (ι → ℝ) → ℝ)
    (x : ι → ℝ) : coordPartial i f x = fderiv ℝ f x (Pi.single i 1) := by rfl

/-- The $(i, j)$-th second coordinate partial derivative
$\partial_i \partial_j f(x) = D^2 f(x)(e_i)(e_j)$ on $\iota \to \mathbb{R}$. -/
def coordPartial2 [DecidableEq ι] (i j : ι) (f : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1)

theorem coordPartial2_def [DecidableEq ι] (i j : ι) (f : (ι → ℝ) → ℝ) :
    coordPartial2 i j f = fun x ↦ fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1) := by
  rfl

@[simp, grind =] theorem coordPartial2_apply [DecidableEq ι] (i j : ι) (f : (ι → ℝ) → ℝ)
    (x : ι → ℝ) : coordPartial2 i j f x = fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1) :=
  by rfl

/-- The sum of the standard basis vectors $e_i$ equals `onesVec ι`. -/
theorem sum_pi_single_one_eq_onesVec [Fintype ι] [DecidableEq ι] :
    (∑ i : ι, (Pi.single i (1 : ℝ) : ι → ℝ)) = onesVec ι := by
  ext j; simp [Finset.sum_apply, Pi.single_apply]

/-- Standard basis expansion $v = \sum_i v_i e_i$ in $\iota \to \mathbb{R}$. -/
theorem sum_smul_pi_single_one [Fintype ι] [DecidableEq ι] (v : ι → ℝ) :
    (∑ i : ι, v i • (Pi.single i (1 : ℝ) : ι → ℝ)) = v := by
  ext j; simp [Finset.sum_apply, Pi.single_apply]

/-- Basis expansion of a continuous linear map $L : (\iota \to \mathbb{R}) \to_L E$. -/
theorem clm_apply_eq_sum_pi_single [Fintype ι] [DecidableEq ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (L : (ι → ℝ) →L[ℝ] E) (v : ι → ℝ) :
    L v = ∑ i : ι, v i • L (Pi.single i 1) := by
  conv_lhs => rw [← sum_smul_pi_single_one v]
  simp [map_sum, map_smul]

/-- Basis expansion of a continuous bilinear map
$B : (\iota \to \mathbb{R}) \to_L (\iota \to \mathbb{R}) \to_L E$. -/
theorem clm2_apply_eq_sum_pi_single [Fintype ι] [DecidableEq ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (B : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] E)
    (v w : ι → ℝ) :
    B v w = ∑ i : ι, ∑ j : ι, (v i * w j) • B (Pi.single i 1) (Pi.single j 1) := by
  rw [clm_apply_eq_sum_pi_single B v, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, clm_apply_eq_sum_pi_single (B (Pi.single i 1)) w, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ smul_smul _ _ _

/-- Two continuous linear maps on $\iota \to \mathbb{R}$ (for finite $\iota$) agreeing on all
standard basis vectors are equal. -/
theorem clm_eq_of_apply_pi_single [Finite ι] [DecidableEq ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {L₁ L₂ : (ι → ℝ) →L[ℝ] E}
    (h : ∀ i : ι, L₁ (Pi.single i 1) = L₂ (Pi.single i 1)) : L₁ = L₂ := by
  have := Fintype.ofFinite ι
  ext v; rw [clm_apply_eq_sum_pi_single, clm_apply_eq_sum_pi_single]; simp [h]

/-- Two continuous bilinear maps on $\iota \to \mathbb{R}$ (for finite $\iota$) agreeing on all
pairs of standard basis vectors are equal. -/
theorem clm2_eq_of_apply_pi_single [Finite ι] [DecidableEq ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {B₁ B₂ : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] E}
    (h : ∀ i j : ι, B₁ (Pi.single i 1) (Pi.single j 1) = B₂ (Pi.single i 1) (Pi.single j 1)) :
    B₁ = B₂ := by
  have := Fintype.ofFinite ι
  ext v w; rw [clm2_apply_eq_sum_pi_single, clm2_apply_eq_sum_pi_single]; simp [h]

/-- Expansion of the Fréchet derivative in coordinate partial derivatives:
$Df(x)(v) = \sum_i v_i \partial_i f(x)$. -/
theorem fderiv_apply_eq_sum_coordPartial [Fintype ι] [DecidableEq ι] (f : (ι → ℝ) → ℝ)
    (x v : ι → ℝ) :
    fderiv ℝ f x v = ∑ i : ι, v i * coordPartial i f x := by
  simpa [coordPartial_apply, smul_eq_mul] using clm_apply_eq_sum_pi_single (fderiv ℝ f x) v

/-- Every coordinate partial derivative of a coordinatewise monotone function on
$\iota \to \mathbb{R}$ (for finite $\iota$) is nonnegative (unconditionally). -/
theorem _root_.Monotone.coordPartial_nonneg [Finite ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    (hmono : Monotone f) (i : ι) (x : ι → ℝ) : 0 ≤ coordPartial i f x := by
  have := Fintype.ofFinite ι
  by_cases hdiff : DifferentiableAt ℝ f x
  · have hray : HasDerivAt (fun t : ℝ ↦ x + t • (Pi.single i (1 : ℝ) : ι → ℝ))
        (Pi.single i 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ) : ι → ℝ)).const_add x
    have hdiff' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • (Pi.single i (1 : ℝ) : ι → ℝ)) := by
      simpa using hdiff.hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ ↦ f (x + t • (Pi.single i (1 : ℝ) : ι → ℝ)))
        (coordPartial i f x) 0 := hdiff'.comp_hasDerivAt (0 : ℝ) hray
    refine ge_of_tendsto hcomp.tendsto_slope_zero_right ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [smul_eq_mul, zero_add, zero_smul, add_zero]
    have hle : x ≤ x + t • (Pi.single i (1 : ℝ) : ι → ℝ) := fun j ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hj : j = i
      · subst hj; simp [ht.le]
      · simp [Pi.single_eq_of_ne hj]
    exact mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr (hmono hle))
  · rw [coordPartial_apply, fderiv_zero_of_not_differentiableAt hdiff, zero_apply]

/-- Directional derivative along the constant-shift ray $s \mapsto f(x + s\mathbf{1}_\iota)$ for
any constant-shift equivariant function. -/
theorem IsConstShiftEquivariant.hasDerivAt_add_smul_onesVec {f : (ι → ℝ) → ℝ}
    (hf : IsConstShiftEquivariant f) (x : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • onesVec ι)) 1 t := by
  rw [show (fun s : ℝ ↦ f (x + s • onesVec ι)) = fun s : ℝ ↦ f x + s from funext (hf x)]
  exact (hasDerivAt_id t).const_add (f x)

/-- For a constant-shift equivariant function on $\iota \to \mathbb{R}$ (for finite $\iota$)
differentiable at $x$, the directional derivative along $\mathbf{1}_\iota$ equals $1$. -/
theorem IsConstShiftEquivariant.fderiv_onesVec [Finite ι] {f : (ι → ℝ) → ℝ}
    (hf : IsConstShiftEquivariant f) {x : ι → ℝ} (hdiff : DifferentiableAt ℝ f x) :
    fderiv ℝ f x (onesVec ι) = 1 := by
  have := Fintype.ofFinite ι
  have hray : HasDerivAt (fun s : ℝ ↦ x + s • onesVec ι) (onesVec ι) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (onesVec ι)).const_add x
  have hdiff' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • onesVec ι) := by
    simpa using hdiff.hasFDerivAt
  exact (hdiff'.comp_hasDerivAt (0 : ℝ) hray).unique (hf.hasDerivAt_add_smul_onesVec x 0)

/-- The coordinate partial derivatives of a differentiable constant-shift equivariant function sum
to $1$. -/
theorem IsConstShiftEquivariant.sum_coordPartial [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    (hf : IsConstShiftEquivariant f) {x : ι → ℝ} (hdiff : DifferentiableAt ℝ f x) :
    (∑ i : ι, coordPartial i f x) = 1 := by
  have h := hf.fderiv_onesVec hdiff
  rw [fderiv_apply_eq_sum_coordPartial] at h; simpa [onesVec_apply] using h

/-- The Fréchet derivative of a constant-shift equivariant function on $\iota \to \mathbb{R}$
(for finite $\iota$) is invariant under constant shifts $x \mapsto x + c\mathbf{1}_\iota$
(unconditionally). -/
theorem IsConstShiftEquivariant.fderiv_add_smul_onesVec [Finite ι] {f : (ι → ℝ) → ℝ}
    (hf : IsConstShiftEquivariant f) (x : ι → ℝ) (c : ℝ) :
    fderiv ℝ f (x + c • onesVec ι) = fderiv ℝ f x := by
  have := Fintype.ofFinite ι
  have heq : (fun y ↦ f (y + c • onesVec ι)) = fun y ↦ f y + c := funext fun y ↦ hf y c
  have h1 : fderiv ℝ (fun y ↦ f (y + c • onesVec ι)) x = fderiv ℝ f (x + c • onesVec ι) :=
    fderiv_comp_add_right (c • onesVec ι)
  rw [← h1, heq, fderiv_add_const]

/-- The second Fréchet derivative of a constant-shift equivariant function on
$\iota \to \mathbb{R}$ (for finite $\iota$) annihilates $\mathbf{1}_\iota$ in its first argument
(unconditionally). -/
theorem IsConstShiftEquivariant.fderiv_two_onesVec_left [Finite ι] {f : (ι → ℝ) → ℝ}
    (hf : IsConstShiftEquivariant f) (x h : ι → ℝ) :
    fderiv ℝ (fderiv ℝ f) x (onesVec ι) h = 0 := by
  have := Fintype.ofFinite ι
  by_cases hdiff : DifferentiableAt ℝ (fderiv ℝ f) x
  · have hray : HasDerivAt (fun s : ℝ ↦ x + s • onesVec ι) (onesVec ι) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (onesVec ι)).const_add x
    have hdiff' : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x)
        (x + (0 : ℝ) • onesVec ι) := by simpa using hdiff.hasFDerivAt
    have hconst : HasDerivAt (fun s : ℝ ↦ fderiv ℝ f (x + s • onesVec ι)) 0 0 := by
      rw [show (fun s : ℝ ↦ fderiv ℝ f (x + s • onesVec ι)) = fun _ ↦ fderiv ℝ f x from
        funext fun s ↦ hf.fderiv_add_smul_onesVec x s]
      exact hasDerivAt_const (0 : ℝ) (fderiv ℝ f x)
    rw [(hdiff'.comp_hasDerivAt (0 : ℝ) hray).unique hconst, zero_apply]
  · rw [fderiv_zero_of_not_differentiableAt hdiff, zero_apply, zero_apply]

/-- For a $C^2$ constant-shift equivariant function on $\iota \to \mathbb{R}$ (for finite $\iota$),
the second Fréchet derivative also annihilates $\mathbf{1}_\iota$ in its second argument. -/
theorem IsConstShiftEquivariant.fderiv_two_onesVec_right [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hf : IsConstShiftEquivariant f) {x : ι → ℝ} (hcont : ContDiffAt ℝ 2 f x) (h : ι → ℝ) :
    fderiv ℝ (fderiv ℝ f) x h (onesVec ι) = 0 := by
  rw [hcont.isSymmSndFDerivAt (by simp)]
  exact hf.fderiv_two_onesVec_left x h

/-- For a constant-shift equivariant function, each column of the second coordinate partial
derivative matrix sums to $0$ (unconditionally). -/
theorem IsConstShiftEquivariant.sum_coordPartial2_eq_zero [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} (hf : IsConstShiftEquivariant f) (x : ι → ℝ) (j : ι) :
    (∑ i : ι, coordPartial2 i j f x) = 0 := by
  have hsum : (∑ i : ι, coordPartial2 i j f x) =
      fderiv ℝ (fderiv ℝ f) x (∑ i : ι, (Pi.single i (1 : ℝ) : ι → ℝ)) (Pi.single j 1) := by
    simp only [coordPartial2_apply, map_sum, sum_apply]
  rw [hsum, sum_pi_single_one_eq_onesVec]
  exact hf.fderiv_two_onesVec_left x (Pi.single j 1)

/-- For a $C^2$ constant-shift equivariant function, each row of the second coordinate partial
derivative matrix sums to $0$. -/
theorem IsConstShiftEquivariant.sum_coordPartial2_right_eq_zero [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} (hf : IsConstShiftEquivariant f) {x : ι → ℝ}
    (hcont : ContDiffAt ℝ 2 f x) (i : ι) :
    (∑ j : ι, coordPartial2 i j f x) = 0 := by
  have hsum : (∑ j : ι, coordPartial2 i j f x) =
      fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (∑ j : ι, (Pi.single j (1 : ℝ) : ι → ℝ)) := by
    simp only [coordPartial2_apply, map_sum]
  rw [hsum, sum_pi_single_one_eq_onesVec]
  exact hf.fderiv_two_onesVec_right hcont (Pi.single i 1)

end CoordPartials

/-! ### Section 3: Product smooth bump kernel and sup-norm mollification -/

section ProductKernel

/-- One-dimensional smooth bump function centered at $0$ with outer radius $\sigma$ when
$\sigma > 0$ (and $1$ otherwise) and inner radius half the outer radius. -/
def bump1D (σ : ℝ) : ContDiffBump (0 : ℝ) where
  rIn := (if 0 < σ then σ else 1) / 2
  rOut := if 0 < σ then σ else 1
  rIn_pos := by split_ifs with h <;> linarith
  rIn_lt_rOut := by split_ifs with h <;> linarith

theorem bump1D_def (σ : ℝ) :
    bump1D σ =
      { rIn := (if 0 < σ then σ else 1) / 2
        rOut := if 0 < σ then σ else 1
        rIn_pos := by split_ifs with h <;> linarith
        rIn_lt_rOut := by split_ifs with h <;> linarith } := by rfl

@[simp, grind =] theorem bump1D_rOut (σ : ℝ) : (bump1D σ).rOut = if 0 < σ then σ else 1 := by rfl

@[simp, grind =] theorem bump1D_rIn (σ : ℝ) :
    (bump1D σ).rIn = (if 0 < σ then σ else 1) / 2 := by rfl

/-- For $\sigma > 0$, the outer radius of `MeasureTheory.bump1D σ` is $\sigma$. -/
theorem bump1D_rOut_of_pos {σ : ℝ} (hσ : 0 < σ) : (bump1D σ).rOut = σ := by simp [hσ]

/-- Unit-normalized one-dimensional smooth mollifier $\eta_{1,\sigma}$ on $\mathbb{R}$. -/
def mollifier1D (σ : ℝ) : ℝ → ℝ := (bump1D σ).normed volume

theorem mollifier1D_def (σ : ℝ) : mollifier1D σ = (bump1D σ).normed volume := by rfl

@[simp, grind =] theorem mollifier1D_apply (σ t : ℝ) :
    mollifier1D σ t = (bump1D σ).normed volume t := by rfl

variable {ι : Type*} [Fintype ι]

/-- Unit-normalized product smooth mollifier $\eta_\sigma(y) = \prod_i \eta_{1,\sigma}(y_i)$ on
$\iota \to \mathbb{R}$. -/
def prodMollifier (σ : ℝ) (y : ι → ℝ) : ℝ := ∏ i : ι, mollifier1D σ (y i)

theorem prodMollifier_def (σ : ℝ) :
    prodMollifier (ι := ι) σ = fun y ↦ ∏ i : ι, mollifier1D σ (y i) := by rfl

@[simp, grind =] theorem prodMollifier_apply (σ : ℝ) (y : ι → ℝ) :
    prodMollifier σ y = ∏ i : ι, mollifier1D σ (y i) := by rfl

/-- Smoothness ($C^n$ for every $n \in \mathbb{N}_\infty$, in particular $C^\infty$) of
`MeasureTheory.prodMollifier σ`. -/
theorem contDiff_prodMollifier {n : ℕ∞} (σ : ℝ) : ContDiff ℝ n (prodMollifier (ι := ι) σ) := by
  rw [prodMollifier_def]
  exact contDiff_prod fun i _ ↦
    ((bump1D σ).contDiff_normed (n := n)).comp (contDiff_apply ℝ (fun _ : ι ↦ ℝ) i)

/-- Pointwise nonnegativity of `MeasureTheory.prodMollifier σ`. -/
theorem prodMollifier_nonneg (σ : ℝ) (y : ι → ℝ) : 0 ≤ prodMollifier σ y :=
  Finset.prod_nonneg fun i _ ↦ (bump1D σ).nonneg_normed (y i)

/-- Even symmetry $\eta_\sigma(-y) = \eta_\sigma(y)$ of `MeasureTheory.prodMollifier σ`. -/
theorem prodMollifier_neg (σ : ℝ) (y : ι → ℝ) : prodMollifier σ (-y) = prodMollifier σ y :=
  Finset.prod_congr rfl fun i _ ↦ (bump1D σ).normed_neg (y i)

/-- Coordinate permutation invariance $\eta_\sigma(y \circ \pi) = \eta_\sigma(y)$ of
`MeasureTheory.prodMollifier σ`. -/
theorem prodMollifier_comp_perm (σ : ℝ) (π : Equiv.Perm ι) (y : ι → ℝ) :
    prodMollifier σ (y ∘ π) = prodMollifier σ y :=
  Equiv.prod_comp π fun i ↦ mollifier1D σ (y i)

/-- `MeasureTheory.prodMollifier σ` is permutation-invariant. -/
theorem isPermInvariant_prodMollifier (σ : ℝ) : IsPermInvariant (prodMollifier (ι := ι) σ) :=
  fun π y ↦ prodMollifier_comp_perm σ π y

private lemma prodMollifier_eq_zero_of_rOut_le_norm (σ : ℝ) {y : ι → ℝ}
    (hy : (bump1D σ).rOut ≤ ‖y‖) : prodMollifier σ y = 0 := by
  have hex : ∃ i : ι, (bump1D σ).rOut ≤ ‖y i‖ := by
    by_contra hall; push Not at hall
    linarith [(pi_norm_lt_iff (bump1D σ).rOut_pos).mpr hall]
  obtain ⟨i, hi⟩ := hex; rw [prodMollifier_apply]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [mollifier1D_apply]; by_contra hne
  have hmem : y i ∈ Function.support ((bump1D σ).normed volume) := hne
  rw [(bump1D σ).support_normed_eq, Metric.mem_ball, dist_zero_right] at hmem; linarith

/-- For $\sigma > 0$, `MeasureTheory.prodMollifier σ` vanishes whenever
$\sigma \le \|y\|_\infty$. -/
theorem prodMollifier_eq_zero_of_le_norm {σ : ℝ} (hσ : 0 < σ) {y : ι → ℝ} (hy : σ ≤ ‖y‖) :
    prodMollifier σ y = 0 :=
  prodMollifier_eq_zero_of_rOut_le_norm σ (by rwa [bump1D_rOut_of_pos hσ])

/-- For $\sigma > 0$, the open support of `MeasureTheory.prodMollifier σ` lies in $B(0, \sigma)$. -/
theorem support_prodMollifier_subset_ball {σ : ℝ} (hσ : 0 < σ) :
    Function.support (prodMollifier (ι := ι) σ) ⊆ Metric.ball 0 σ := fun y hy ↦ by
  rw [Metric.mem_ball, dist_zero_right]
  by_contra hge; push Not at hge; exact hy (prodMollifier_eq_zero_of_le_norm hσ hge)

/-- For $\sigma > 0$, the topological support of `MeasureTheory.prodMollifier σ` lies in
$\overline{B}(0, \sigma)$. -/
theorem tsupport_prodMollifier_subset_closedBall {σ : ℝ} (hσ : 0 < σ) :
    tsupport (prodMollifier (ι := ι) σ) ⊆ Metric.closedBall 0 σ :=
  closure_minimal ((support_prodMollifier_subset_ball hσ).trans Metric.ball_subset_closedBall)
    Metric.isClosed_closedBall

/-- Compact support of `MeasureTheory.prodMollifier σ` for every $\sigma \in \mathbb{R}$. -/
theorem hasCompactSupport_prodMollifier (σ : ℝ) :
    HasCompactSupport (prodMollifier (ι := ι) σ) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ι → ℝ) (bump1D σ).rOut) fun y hy ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt; push Not at hgt; exact hy (prodMollifier_eq_zero_of_rOut_le_norm σ hgt.le)

/-- Lebesgue integrability of `MeasureTheory.prodMollifier σ`. -/
theorem integrable_prodMollifier (σ : ℝ) : Integrable (prodMollifier (ι := ι) σ) volume :=
  ((contDiff_prodMollifier (ι := ι) (n := 0) σ).continuous).integrable_of_hasCompactSupport
    (hasCompactSupport_prodMollifier σ)

/-- Unit mass normalization $\int_{\iota \to \mathbb{R}} \eta_\sigma(y)\,dy = 1$. -/
theorem integral_prodMollifier (σ : ℝ) : ∫ y : ι → ℝ, prodMollifier σ y = 1 := by
  simp only [prodMollifier_apply, mollifier1D_apply]
  rw [integral_fintype_prod_volume_eq_pow, (bump1D σ).integral_normed, one_pow]

end ProductKernel

section SupNormMollify

variable {ι : Type*} [Fintype ι]

/-- Sup-norm mollification $f_\sigma = \eta_\sigma \star f$ on $\iota \to \mathbb{R}$ by
convolution with `MeasureTheory.prodMollifier σ`. -/
def supNormMollify (σ : ℝ) (f : (ι → ℝ) → ℝ) : (ι → ℝ) → ℝ :=
  prodMollifier σ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

theorem supNormMollify_def (σ : ℝ) (f : (ι → ℝ) → ℝ) :
    supNormMollify σ f = prodMollifier σ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f := by rfl

@[simp, grind =] theorem supNormMollify_apply (σ : ℝ) (f : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    supNormMollify σ f x = ∫ y, prodMollifier σ y * f (x - y) := by rfl

/-- Variable-swapped integral formula $f_\sigma(x) = \int \eta_\sigma(x - y)\, f(y)\, dy$. -/
theorem supNormMollify_apply_swap (σ : ℝ) (f : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    supNormMollify σ f x = ∫ y, prodMollifier σ (x - y) * f y := by
  rw [supNormMollify_apply, ← integral_sub_left_eq_self (fun y ↦ prodMollifier σ y * f (x - y))
    volume x]
  simp only [sub_sub_cancel]

private lemma integrable_prodMollifier_mul_sub (σ : ℝ) {f : (ι → ℝ) → ℝ}
    (hf : LocallyIntegrable f volume) (x : ι → ℝ) :
    Integrable (fun y ↦ prodMollifier σ y * f (x - y)) volume := by
  simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
    ((hasCompactSupport_prodMollifier (ι := ι) σ).convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ)
      (contDiff_prodMollifier (ι := ι) (n := 0) σ).continuous hf x).integrable

/-- Mollification preserves constant functions: $(c)_\sigma(x) = c$. -/
theorem supNormMollify_const (σ c : ℝ) (x : ι → ℝ) :
    supNormMollify σ (fun _ : ι → ℝ ↦ c) x = c := by
  rw [supNormMollify_apply, integral_mul_const, integral_prodMollifier, one_mul]

/-- Smoothness ($C^\infty$) of `MeasureTheory.supNormMollify σ f` for locally integrable $f$. -/
theorem contDiff_supNormMollify (σ : ℝ) {f : (ι → ℝ) → ℝ}
    (hf : LocallyIntegrable f volume) : ContDiff ℝ ∞ (supNormMollify σ f) :=
  (hasCompactSupport_prodMollifier (ι := ι) σ).contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (contDiff_prodMollifier (ι := ι) (n := ⊤) σ) hf

/-- Smoothness ($C^\infty$) of `MeasureTheory.supNormMollify σ f` for continuous $f$. -/
theorem contDiff_supNormMollify_of_continuous (σ : ℝ) {f : (ι → ℝ) → ℝ} (hf : Continuous f) :
    ContDiff ℝ ∞ (supNormMollify σ f) :=
  contDiff_supNormMollify σ hf.locallyIntegrable

/-- Smoothness ($C^\infty$) of `MeasureTheory.supNormMollify σ f` for globally Lipschitz $f$. -/
theorem contDiff_supNormMollify_of_lipschitzWith {K : ℝ≥0} (σ : ℝ) {f : (ι → ℝ) → ℝ}
    (hf : LipschitzWith K f) : ContDiff ℝ ∞ (supNormMollify σ f) :=
  contDiff_supNormMollify_of_continuous σ hf.continuous

/-- Uniform sup-norm approximation rate $|f_\sigma(x) - f(x)| \le K \sigma$ for any
$K$-Lipschitz function $f$ and $\sigma > 0$. -/
theorem abs_supNormMollify_sub_self_le {K : ℝ≥0} {σ : ℝ} (hσ : 0 < σ) {f : (ι → ℝ) → ℝ}
    (hf : LipschitzWith K f) (x : ι → ℝ) :
    |supNormMollify σ f x - f x| ≤ K * σ := by
  have hsub : supNormMollify σ f x - f x = ∫ y, prodMollifier σ y * (f (x - y) - f x) := by
    rw [supNormMollify_apply]
    conv_lhs => rw [show f x = ∫ y : ι → ℝ, prodMollifier σ y * f x by
      rw [integral_mul_const, integral_prodMollifier, one_mul]]
    rw [← integral_sub (integrable_prodMollifier_mul_sub σ hf.continuous.locallyIntegrable x)
      ((integrable_prodMollifier σ).mul_const (f x))]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
  rw [hsub, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((integrable_prodMollifier σ).mul_const ((K : ℝ) * σ))
    (Eventually.of_forall fun y ↦ ?_)).trans_eq ?_
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (prodMollifier_nonneg σ y)]
    by_cases hy : ‖y‖ < σ
    · have hlip : |f (x - y) - f x| ≤ (K : ℝ) * ‖y‖ := by
        simpa [Real.dist_eq, dist_eq_norm] using hf.dist_le_mul (x - y) x
      exact mul_le_mul_of_nonneg_left
        (hlip.trans (mul_le_mul_of_nonneg_left hy.le K.coe_nonneg)) (prodMollifier_nonneg σ y)
    · push Not at hy; rw [prodMollifier_eq_zero_of_le_norm hσ hy, zero_mul, zero_mul]
  · rw [integral_mul_const, integral_prodMollifier, one_mul]

/-- Sup-norm mollification preserves coordinatewise monotonicity. -/
theorem _root_.Monotone.supNormMollify (σ : ℝ) {f : (ι → ℝ) → ℝ} (hf : Continuous f)
    (hmono : Monotone f) : Monotone (supNormMollify σ f) := fun x z hxz ↦ by
  rw [supNormMollify_apply, supNormMollify_apply]
  exact integral_mono (integrable_prodMollifier_mul_sub σ hf.locallyIntegrable x)
    (integrable_prodMollifier_mul_sub σ hf.locallyIntegrable z) fun y ↦
    mul_le_mul_of_nonneg_left (hmono fun i ↦ sub_le_sub_right (hxz i) (y i))
      (prodMollifier_nonneg σ y)

/-- Sup-norm mollification preserves coordinate permutation invariance. -/
theorem IsPermInvariant.supNormMollify (σ : ℝ) {f : (ι → ℝ) → ℝ}
    (hperm : IsPermInvariant f) : IsPermInvariant (supNormMollify σ f) := fun π x ↦ by
  rw [supNormMollify_apply, supNormMollify_apply,
    ← (volume_measurePreserving_piCongrLeft (fun _ : ι ↦ ℝ) π.symm).integral_comp']
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); dsimp only
  have hy : MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) π.symm y = y ∘ π := by
    ext i; simpa [MeasurableEquiv.coe_piCongrLeft] using
      Equiv.piCongrLeft_apply_apply (fun _ : ι ↦ ℝ) π.symm y (π i)
  rw [hy, prodMollifier_comp_perm]; exact congrArg (prodMollifier σ y * ·) (hperm π (x - y))

/-- Sup-norm mollification preserves constant-shift equivariance. -/
theorem IsConstShiftEquivariant.supNormMollify (σ : ℝ) {f : (ι → ℝ) → ℝ}
    (hf : Continuous f) (hshift : IsConstShiftEquivariant f) :
    IsConstShiftEquivariant (supNormMollify σ f) := fun x c ↦ by
  rw [supNormMollify_apply, supNormMollify_apply]
  have hpt : (fun y ↦ prodMollifier σ y * f (x + c • onesVec ι - y)) =
      fun y ↦ prodMollifier σ y * f (x - y) + prodMollifier σ y * c := funext fun y ↦ by
    rw [show x + c • onesVec ι - y = (x - y) + c • onesVec ι by abel, hshift (x - y) c, mul_add]
  rw [hpt, integral_add (integrable_prodMollifier_mul_sub σ hf.locallyIntegrable x)
    ((integrable_prodMollifier σ).mul_const c), integral_mul_const, integral_prodMollifier,
    one_mul]

/-- Sup-norm mollification preserves global $K$-Lipschitz continuity. -/
theorem _root_.LipschitzWith.supNormMollify {K : ℝ≥0} (σ : ℝ) {f : (ι → ℝ) → ℝ}
    (hf : LipschitzWith K f) : LipschitzWith K (supNormMollify σ f) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, supNormMollify_apply, supNormMollify_apply,
    ← integral_sub (integrable_prodMollifier_mul_sub σ hf.continuous.locallyIntegrable x₁)
      (integrable_prodMollifier_mul_sub σ hf.continuous.locallyIntegrable x₂),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((integrable_prodMollifier σ).mul_const ((K : ℝ) * ‖x₁ - x₂‖))
    (Eventually.of_forall fun y ↦ ?_)).trans_eq ?_
  · rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (prodMollifier_nonneg σ y)]
    have hlip : |f (x₁ - y) - f (x₂ - y)| ≤ (K : ℝ) * ‖x₁ - x₂‖ := by
      simpa [Real.dist_eq, dist_eq_norm, sub_sub_sub_cancel_right] using
        hf.dist_le_mul (x₁ - y) (x₂ - y)
    exact mul_le_mul_of_nonneg_left hlip (prodMollifier_nonneg σ y)
  · rw [integral_mul_const, integral_prodMollifier, one_mul]

/-- Additivity of `MeasureTheory.supNormMollify` on continuous functions. -/
theorem supNormMollify_add (σ : ℝ) {f g : (ι → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g)
    (x : ι → ℝ) :
    supNormMollify σ (fun y ↦ f y + g y) x = supNormMollify σ f x + supNormMollify σ g x := by
  simp only [supNormMollify_apply, mul_add]
  exact integral_add (integrable_prodMollifier_mul_sub σ hf.locallyIntegrable x)
    (integrable_prodMollifier_mul_sub σ hg.locallyIntegrable x)

/-- Subtractivity of `MeasureTheory.supNormMollify` on continuous functions. -/
theorem supNormMollify_sub (σ : ℝ) {f g : (ι → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g)
    (x : ι → ℝ) :
    supNormMollify σ (fun y ↦ f y - g y) x = supNormMollify σ f x - supNormMollify σ g x := by
  simp only [supNormMollify_apply, mul_sub]
  exact integral_sub (integrable_prodMollifier_mul_sub σ hf.locallyIntegrable x)
    (integrable_prodMollifier_mul_sub σ hg.locallyIntegrable x)

/-- Scalar multiplication homogeneity of `MeasureTheory.supNormMollify`. -/
theorem supNormMollify_const_mul (σ c : ℝ) (f : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    supNormMollify σ (fun y ↦ c * f y) x = c * supNormMollify σ f x := by
  simp only [supNormMollify_apply]
  rw [show (fun y ↦ prodMollifier σ y * (c * f (x - y))) =
    fun y ↦ c * (prodMollifier σ y * f (x - y)) from funext fun y ↦ by ring, integral_const_mul]

/-- Right-division homogeneity of `MeasureTheory.supNormMollify`. -/
theorem supNormMollify_div_const (σ c : ℝ) (f : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    supNormMollify σ (fun y ↦ f y / c) x = supNormMollify σ f x / c := by
  simp only [supNormMollify_apply, ← mul_div_assoc]; exact integral_div c _

/-- Translation equivariance of `MeasureTheory.supNormMollify` under right addition. -/
theorem supNormMollify_comp_add_right (σ : ℝ) (f : (ι → ℝ) → ℝ) (a x : ι → ℝ) :
    supNormMollify σ (fun y ↦ f (y + a)) x = supNormMollify σ f (x + a) := by
  simp only [supNormMollify_apply]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [show x - y + a = x + a - y by abel]

/-- Translation equivariance of `MeasureTheory.supNormMollify` under right subtraction. -/
theorem supNormMollify_comp_sub_right (σ : ℝ) (f : (ι → ℝ) → ℝ) (a x : ι → ℝ) :
    supNormMollify σ (fun y ↦ f (y - a)) x = supNormMollify σ f (x - a) := by
  simp only [supNormMollify_apply]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [show x - y - a = x - a - y by abel]

/-- Pointwise comparison principle for `MeasureTheory.supNormMollify` on continuous functions. -/
theorem supNormMollify_mono {σ : ℝ} {f g : (ι → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ y : ι → ℝ, f y ≤ g y) (x : ι → ℝ) :
    supNormMollify σ f x ≤ supNormMollify σ g x := by
  rw [supNormMollify_apply, supNormMollify_apply]
  exact integral_mono (integrable_prodMollifier_mul_sub σ hf.locallyIntegrable x)
    (integrable_prodMollifier_mul_sub σ hg.locallyIntegrable x)
    fun y ↦ mul_le_mul_of_nonneg_left (h (x - y)) (prodMollifier_nonneg σ y)

/-- Pointwise difference bound for `MeasureTheory.supNormMollify`: if $f_1(y) - f_2(y) \le C$ for
all $y$, then $(f_1)_\sigma(x) - (f_2)_\sigma(x) \le C$. -/
theorem supNormMollify_sub_supNormMollify_le {σ : ℝ} {f₁ f₂ : (ι → ℝ) → ℝ} {C : ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (h : ∀ y : ι → ℝ, f₁ y - f₂ y ≤ C) (x : ι → ℝ) :
    supNormMollify σ f₁ x - supNormMollify σ f₂ x ≤ C := by
  rw [← supNormMollify_sub σ hf₁ hf₂ x, ← supNormMollify_const σ C x]
  exact supNormMollify_mono (hf₁.sub hf₂) continuous_const h x

/-- Local closed-ball comparison principle for `MeasureTheory.supNormMollify`: if $\sigma > 0$ and
$f \le g$ on $\overline{B}(x, \sigma)$, then $f_\sigma(x) \le g_\sigma(x)$. -/
theorem supNormMollify_mono_of_le_on_closedBall {σ : ℝ} (hσ : 0 < σ)
    {f g : (ι → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g) {x : ι → ℝ}
    (h : ∀ z ∈ Metric.closedBall x σ, f z ≤ g z) :
    supNormMollify σ f x ≤ supNormMollify σ g x := by
  rw [supNormMollify_apply, supNormMollify_apply]
  refine integral_mono (integrable_prodMollifier_mul_sub σ hf.locallyIntegrable x)
    (integrable_prodMollifier_mul_sub σ hg.locallyIntegrable x) fun y ↦ ?_
  by_cases hy : ‖y‖ ≤ σ
  · have hmem : x - y ∈ Metric.closedBall x σ := by
      rw [Metric.mem_closedBall, dist_eq_norm]; simpa using hy
    exact mul_le_mul_of_nonneg_left (h (x - y) hmem) (prodMollifier_nonneg σ y)
  · push Not at hy; rw [prodMollifier_eq_zero_of_le_norm hσ hy.le, zero_mul, zero_mul]

/-- Uniform first-derivative bound $\|D(f_\sigma)(x)\| \le K$ for any $K$-Lipschitz function $f$. -/
theorem norm_fderiv_supNormMollify_le_of_lipschitzWith {K : ℝ≥0} (σ : ℝ) {f : (ι → ℝ) → ℝ}
    (hf : LipschitzWith K f) (x : ι → ℝ) :
    ‖fderiv ℝ (supNormMollify σ f) x‖ ≤ K :=
  norm_fderiv_le_of_lipschitz ℝ (hf.supNormMollify σ)

/-- Explicit quantitative bound on the $k$-th iterated Fréchet derivative ($k \ge 1$) of
`MeasureTheory.supNormMollify σ f` for any $K$-Lipschitz function $f$:
$\|D^k (f_\sigma)(x)\| \le K \int \|y\|\, \|D^k \eta_\sigma(y)\|\, dy$. -/
theorem norm_iteratedFDeriv_supNormMollify_le_of_lipschitzWith {K : ℝ≥0} (σ : ℝ)
    {f : (ι → ℝ) → ℝ} (hf : LipschitzWith K f) {k : ℕ} (hk : 1 ≤ k) (x : ι → ℝ) :
    ‖iteratedFDeriv ℝ k (supNormMollify σ f) x‖ ≤
      (K : ℝ) * ∫ y : ι → ℝ, ‖y‖ * ‖iteratedFDeriv ℝ k (prodMollifier (ι := ι) σ) y‖ := by
  let g : (ι → ℝ) → ℝ := fun z ↦ f z - f x
  have hg_loc : LocallyIntegrable g volume := (hf.continuous.sub continuous_const).locallyIntegrable
  have hsplit : supNormMollify σ f =
      fun z ↦ (g ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] prodMollifier σ) z + f x := by
    funext z; rw [convolution_flip, ← supNormMollify_def,
      supNormMollify_sub σ hf.continuous continuous_const, supNormMollify_const, sub_add_cancel]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  have hshift_deriv : iteratedFDeriv ℝ (m + 1) (supNormMollify σ f) x =
      iteratedFDeriv ℝ (m + 1)
        (g ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] prodMollifier σ) x := by
    rw [hsplit]
    have hfderiv_eq : fderiv ℝ
        (fun z ↦ (g ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] prodMollifier σ) z + f x) =
        fderiv ℝ (g ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] prodMollifier σ) :=
      funext fun z ↦ fderiv_add_const (f x)
    simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, hfderiv_eq]
  rw [hshift_deriv, (hasCompactSupport_prodMollifier (ι := ι) σ).iteratedFDeriv_convolution_right
    (ContinuousLinearMap.lsmul ℝ ℝ).flip hg_loc (contDiff_prodMollifier (ι := ι) (n := ⊤) σ)
    (le_top : ((m + 1 : ℕ) : ℕ∞) ≤ ⊤), convolution_def,
    ← integral_sub_left_eq_self _ volume x]
  have hint_ker : Integrable
      (fun y : ι → ℝ ↦ ‖y‖ * ‖iteratedFDeriv ℝ (m + 1) (prodMollifier (ι := ι) σ) y‖) volume := by
    refine (continuous_norm.mul
      ((contDiff_prodMollifier (ι := ι) (n := ⊤) σ).continuous_iteratedFDeriv
        (by exact_mod_cast le_top)).norm).integrable_of_hasCompactSupport
      (((hasCompactSupport_prodMollifier (ι := ι) σ).iteratedFDeriv (m + 1)).norm.mul_left)
  refine (norm_integral_le_of_norm_le (hint_ker.const_mul (K : ℝ))
    (Eventually.of_forall fun y ↦ ?_)).trans_eq (integral_const_mul (K : ℝ) _)
  simp only [sub_sub_cancel, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compContinuousMultilinearMapL_apply]
  refine ContinuousMultilinearMap.opNorm_le_bound
    (mul_nonneg K.coe_nonneg (mul_nonneg (norm_nonneg y) (norm_nonneg _))) fun v ↦ ?_
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
    norm_mul, Real.norm_eq_abs]
  have hlip : |g (x - y)| ≤ (K : ℝ) * ‖y‖ := by
    simpa [g, Real.dist_eq, dist_eq_norm] using hf.dist_le_mul (x - y) x
  have hmul : |iteratedFDeriv ℝ (m + 1) (prodMollifier (ι := ι) σ) y v| ≤
      ‖iteratedFDeriv ℝ (m + 1) (prodMollifier (ι := ι) σ) y‖ * ∏ i, ‖v i‖ := by
    simpa [Real.norm_eq_abs] using
      (iteratedFDeriv ℝ (m + 1) (prodMollifier (ι := ι) σ) y).le_opNorm v
  calc
    |iteratedFDeriv ℝ (m + 1) (prodMollifier (ι := ι) σ) y v| * |g (x - y)|
        ≤ (‖iteratedFDeriv ℝ (m + 1) (prodMollifier (ι := ι) σ) y‖ * ∏ i, ‖v i‖) *
            ((K : ℝ) * ‖y‖) :=
          mul_le_mul hmul hlip (abs_nonneg _)
            (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun i _ ↦ norm_nonneg _))
    _ = (K : ℝ) * (‖y‖ * ‖iteratedFDeriv ℝ (m + 1) (prodMollifier (ι := ι) σ) y‖) *
          ∏ i, ‖v i‖ := by ring

/-- Uniform $k$-th iterated Fréchet derivative bound ($k \ge 1$) across all $K$-Lipschitz
functions on $\iota \to \mathbb{R}$. -/
theorem exists_uniform_norm_iteratedFDeriv_supNormMollify_le (K : ℝ≥0) (σ : ℝ) {k : ℕ}
    (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : (ι → ℝ) → ℝ}, LipschitzWith K f →
      ∀ x : ι → ℝ, ‖iteratedFDeriv ℝ k (supNormMollify σ f) x‖ ≤ C :=
  ⟨(K : ℝ) * ∫ y : ι → ℝ, ‖y‖ * ‖iteratedFDeriv ℝ k (prodMollifier (ι := ι) σ) y‖,
    mul_nonneg K.coe_nonneg (integral_nonneg fun y ↦ mul_nonneg (norm_nonneg y) (norm_nonneg _)),
    fun hf x ↦ norm_iteratedFDeriv_supNormMollify_le_of_lipschitzWith σ hf hk x⟩

/-- Uniform second Fréchet derivative bound across all $K$-Lipschitz functions on
$\iota \to \mathbb{R}$. -/
theorem exists_uniform_norm_fderiv_two_supNormMollify_le (K : ℝ≥0) (σ : ℝ) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ {f : (ι → ℝ) → ℝ}, LipschitzWith K f →
      ∀ x : ι → ℝ, ‖fderiv ℝ (fderiv ℝ (supNormMollify σ f)) x‖ ≤ C₂ := by
  obtain ⟨C₂, hC₂_nn, hC₂⟩ :=
    exists_uniform_norm_iteratedFDeriv_supNormMollify_le (ι := ι) K σ (k := 2) (by norm_num)
  refine ⟨C₂, hC₂_nn, fun {f} hf x ↦ ?_⟩
  rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ), norm_iteratedFDeriv_fderiv,
    norm_iteratedFDeriv_fderiv]
  exact hC₂ hf x

/-- Uniform third Fréchet derivative bound across all $K$-Lipschitz functions on
$\iota \to \mathbb{R}$. -/
theorem exists_uniform_norm_fderiv_three_supNormMollify_le (K : ℝ≥0) (σ : ℝ) :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ {f : (ι → ℝ) → ℝ}, LipschitzWith K f →
      ∀ x : ι → ℝ, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (supNormMollify σ f))) x‖ ≤ C₃ := by
  obtain ⟨C₃, hC₃_nn, hC₃⟩ :=
    exists_uniform_norm_iteratedFDeriv_supNormMollify_le (ι := ι) K σ (k := 3) (by norm_num)
  refine ⟨C₃, hC₃_nn, fun {f} hf x ↦ ?_⟩
  rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ), norm_iteratedFDeriv_fderiv,
    norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
  exact hC₃ hf x

end SupNormMollify

end MeasureTheory
