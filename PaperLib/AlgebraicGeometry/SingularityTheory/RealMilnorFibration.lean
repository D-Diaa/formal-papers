/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.SingularityTheory.MilnorFibration
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Complex.Euclidean.Space
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Function

import PaperLib.Geometry.RealAlgebraic.NashGerm
import PaperLib.ModelTheory.OMinimality.Closure.CurveSelection
import PaperLib.ModelTheory.OMinimality.RealClosedField
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Complex
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Derivative
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image

/-!
# Real Milnor Fibrations, Angular Gradients, and the Strong Milnor Criterion

Differential-topological and semialgebraic theory of spherical Milnor fibrations for smooth and
real-semialgebraic maps $f : \mathbb{C}^{n+1} \to \mathbb{C}$ on `EuclideanSpace ℂ (Fin (n + 1))`,
following J. Milnor, *Singular Points of Complex Hypersurfaces* (1968), and R. N. Araújo dos Santos
and M. Tibăr, *Real map germs and higher open books*, Geometriae Dedicata 147 (2010), 177--185.
-/
public section
open scoped ComplexConjugate ContDiff InnerProductSpace Manifold Topology
namespace MilnorFibration
/-! ### 1. Real singular locus, Wirtinger gradients, and the angular Milnor vector field -/
section CoreDefs
variable {n : ℕ}
/-- Real singular locus $\Sigma_f = \{z \in \mathbb{C}^{n+1} : Df_z \text{ not surjective}\}$. -/
def realSingularSet (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ) :
    Set (EuclideanSpace ℂ (Fin (n + 1))) := {z | ¬ Function.Surjective (fderiv ℝ f z)}
/-- Definitional unfolding of `realSingularSet`. -/
theorem realSingularSet_def (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ) :
    realSingularSet f = {z | ¬ Function.Surjective (fderiv ℝ f z)} := by rfl
/-- Membership characterization of `realSingularSet`. -/
@[simp, grind =] theorem mem_realSingularSet_iff {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ}
    {z : EuclideanSpace ℂ (Fin (n + 1))} :
    z ∈ realSingularSet f ↔ ¬ Function.Surjective (fderiv ℝ f z) := by rfl
/-- Holomorphic Wirtinger gradient $df(z)$ on $\mathbb{C}^{n+1}$. -/
noncomputable def wirtingerGradient (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ)
    (z : EuclideanSpace ℂ (Fin (n + 1))) : EuclideanSpace ℂ (Fin (n + 1)) :=
  WithLp.toLp 2 fun j ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f z (EuclideanSpace.single j 1) -
    Complex.I * fderiv ℝ f z (EuclideanSpace.single j Complex.I))
/-- Definitional unfolding of `wirtingerGradient`. -/
theorem wirtingerGradient_def (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ)
    (z : EuclideanSpace ℂ (Fin (n + 1))) : wirtingerGradient f z = WithLp.toLp 2 fun j ↦
      (2 : ℂ)⁻¹ * (fderiv ℝ f z (EuclideanSpace.single j 1) -
        Complex.I * fderiv ℝ f z (EuclideanSpace.single j Complex.I)) := by rfl
/-- Coordinate evaluation of `wirtingerGradient`. -/
@[simp, grind =] theorem wirtingerGradient_apply (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ)
    (z : EuclideanSpace ℂ (Fin (n + 1))) (j : Fin (n + 1)) : wirtingerGradient f z j =
      (2 : ℂ)⁻¹ * (fderiv ℝ f z (EuclideanSpace.single j 1) -
        Complex.I * fderiv ℝ f z (EuclideanSpace.single j Complex.I)) := by rfl
/-- Anti-holomorphic Wirtinger gradient $\bar{d}f(z)$ on $\mathbb{C}^{n+1}$. -/
noncomputable def antiComplexGradient (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ)
    (z : EuclideanSpace ℂ (Fin (n + 1))) : EuclideanSpace ℂ (Fin (n + 1)) :=
  WithLp.toLp 2 fun j ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f z (EuclideanSpace.single j 1) +
    Complex.I * fderiv ℝ f z (EuclideanSpace.single j Complex.I))
/-- Definitional unfolding of `antiComplexGradient`. -/
theorem antiComplexGradient_def (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ)
    (z : EuclideanSpace ℂ (Fin (n + 1))) : antiComplexGradient f z = WithLp.toLp 2 fun j ↦
      (2 : ℂ)⁻¹ * (fderiv ℝ f z (EuclideanSpace.single j 1) +
        Complex.I * fderiv ℝ f z (EuclideanSpace.single j Complex.I)) := by rfl
/-- Coordinate evaluation of `antiComplexGradient`. -/
@[simp, grind =] theorem antiComplexGradient_apply (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ)
    (z : EuclideanSpace ℂ (Fin (n + 1))) (j : Fin (n + 1)) : antiComplexGradient f z j =
      (2 : ℂ)⁻¹ * (fderiv ℝ f z (EuclideanSpace.single j 1) +
        Complex.I * fderiv ℝ f z (EuclideanSpace.single j Complex.I)) := by rfl
private lemma euclidean_eq_sum_re_im_single (h : EuclideanSpace ℂ (Fin (n + 1))) :
    h = ∑ j : Fin (n + 1), ((h j).re • EuclideanSpace.single j (1 : ℂ) +
      (h j).im • EuclideanSpace.single j Complex.I) := by
  ext k; change h k = EuclideanSpace.proj k _; rw [map_sum (EuclideanSpace.proj k) _ Finset.univ]
  have hterm : ∀ j : Fin (n + 1), EuclideanSpace.proj k
      ((h j).re • EuclideanSpace.single j (1 : ℂ) + (h j).im • EuclideanSpace.single j Complex.I) =
      if k = j then h k else 0 := fun j ↦ by
    change ((h j).re • EuclideanSpace.single j (1 : ℂ) +
      (h j).im • EuclideanSpace.single j Complex.I) k = _
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.single_apply, PiLp.single_apply]
    split_ifs with hkj; · subst hkj; simp [Complex.real_smul, Complex.re_add_im]
    · simp
  simp [hterm]
/-- **Wirtinger directional derivative decomposition**:
$Df_z(h) = \sum_{j=0}^n (\partial_{z_j} f(z)\, h_j + \partial_{\bar{z}_j} f(z)\, \bar{h}_j)$. -/
theorem fderiv_real_apply_eq_sum_wirtinger (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ)
    (z h : EuclideanSpace ℂ (Fin (n + 1))) : fderiv ℝ f z h = ∑ j : Fin (n + 1),
      (wirtingerGradient f z j * h j + antiComplexGradient f z j * conj (h j)) := by
  conv_lhs => rw [euclidean_eq_sum_re_im_single h]
  rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_add, map_smul, map_smul, wirtingerGradient_apply, antiComplexGradient_apply]
  apply Complex.ext <;> simp [Complex.real_smul, Complex.mul_re, Complex.mul_im] <;> ring
private lemma fderiv_real_single_I_of_differentiableAt {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ}
    {z : EuclideanSpace ℂ (Fin (n + 1))} (hf : DifferentiableAt ℂ f z) (j : Fin (n + 1)) :
    fderiv ℝ f z (EuclideanSpace.single j 1) = fderiv ℂ f z (EuclideanSpace.single j 1) ∧
    fderiv ℝ f z (EuclideanSpace.single j Complex.I) =
      Complex.I * fderiv ℂ f z (EuclideanSpace.single j 1) := by
  have hfd : fderiv ℝ f z = (fderiv ℂ f z).restrictScalars ℝ :=
    hf.hasFDerivAt.restrictScalars ℝ |>.fderiv
  have hI : EuclideanSpace.single j Complex.I = Complex.I • EuclideanSpace.single j (1 : ℂ) := by
    ext k; simp [PiLp.single_apply]
  refine ⟨by rw [hfd]; rfl, ?_⟩; rw [hfd, hI]
  change fderiv ℂ f z (Complex.I • EuclideanSpace.single j 1) = _; rw [map_smul, smul_eq_mul]
/-- When $f$ is complex-differentiable at $z$, `wirtingerGradient f z = complexGradient f z`. -/
theorem wirtingerGradient_eq_complexGradient {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ}
    {z : EuclideanSpace ℂ (Fin (n + 1))} (hf : DifferentiableAt ℂ f z) :
    wirtingerGradient f z = complexGradient f z := by
  ext j; obtain ⟨h1, h2⟩ := fderiv_real_single_I_of_differentiableAt hf j
  rw [wirtingerGradient_apply, complexGradient_apply, h1, h2, ← mul_assoc, Complex.I_mul_I]; ring
/-- When $f$ is complex-differentiable at $z$, `antiComplexGradient f z = 0`. -/
theorem antiComplexGradient_eq_zero_of_differentiableAt {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ}
    {z : EuclideanSpace ℂ (Fin (n + 1))} (hf : DifferentiableAt ℂ f z) :
    antiComplexGradient f z = 0 := by
  ext j; obtain ⟨h1, h2⟩ := fderiv_real_single_I_of_differentiableAt hf j
  rw [antiComplexGradient_apply, PiLp.zero_apply, h1, h2, ← mul_assoc, Complex.I_mul_I]; ring
/-- Real Milnor angular gradient vector
$W_f(z) = \mathrm{i}\,(f(z)\,\overline{df(z)} - \overline{f(z)}\,\bar{d}f(z))$. -/
noncomputable def milnorArgVector (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ)
    (z : EuclideanSpace ℂ (Fin (n + 1))) : EuclideanSpace ℂ (Fin (n + 1)) :=
  WithLp.toLp 2 fun j ↦
    Complex.I * (f z * conj (wirtingerGradient f z j) - conj (f z) * antiComplexGradient f z j)
/-- Definitional unfolding of `milnorArgVector`. -/
theorem milnorArgVector_def (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ)
    (z : EuclideanSpace ℂ (Fin (n + 1))) : milnorArgVector f z = WithLp.toLp 2 fun j ↦
      Complex.I * (f z * conj (wirtingerGradient f z j) -
        conj (f z) * antiComplexGradient f z j) := by rfl
/-- Coordinate evaluation of `milnorArgVector`. -/
@[simp, grind =] theorem milnorArgVector_apply (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ)
    (z : EuclideanSpace ℂ (Fin (n + 1))) (j : Fin (n + 1)) : milnorArgVector f z j =
      Complex.I * (f z * conj (wirtingerGradient f z j) -
        conj (f z) * antiComplexGradient f z j) := by rfl
/-- **Riesz identity**: $\langle W_f(z), h \rangle_{\mathbb{R}} =
\mathrm{Im}(\overline{f(z)}\, Df_z(h))$. -/
theorem inner_milnorArgVector_eq (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ)
    (z h : EuclideanSpace ℂ (Fin (n + 1))) :
    ⟪milnorArgVector f z, h⟫_ℝ = (conj (f z) * fderiv ℝ f z h).im := by
  rw [PiLp.inner_apply, fderiv_real_apply_eq_sum_wirtinger, Finset.mul_sum, Complex.im_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.inner, milnorArgVector_apply]
  simp only [map_mul, map_sub, Complex.conj_I, Complex.conj_conj, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]; ring
private lemma hasFDerivAt_complex_div_norm {w : ℂ} (hw : w ≠ 0) :
    HasFDerivAt (fun ζ : ℂ ↦ ζ / (‖ζ‖ : ℂ))
      (((-(‖w‖ ^ 2)⁻¹) • (‖w‖⁻¹ • innerSL ℝ w)).smulRight w +
        ‖w‖⁻¹ • ContinuousLinearMap.id ℝ ℂ) w := by
  have h_inv := (hasDerivAt_inv (norm_ne_zero_iff.mpr hw)).comp_hasFDerivAt w
    (TauCeti.hasFDerivAt_norm_of_ne hw)
  rw [show (fun ζ : ℂ ↦ ζ / (‖ζ‖ : ℂ)) = ((fun ζ : ℂ ↦ ‖ζ‖⁻¹) • id) by
    funext ζ; simp [Complex.real_smul, div_eq_inv_mul]]
  exact (h_inv.smul (hasFDerivAt_id w)).congr_fderiv (by ext ξ; simp [add_comm])
/-- **Angular Fréchet derivative formula**: when $f$ is real-differentiable at $z$ and
$f(z) \neq 0$, $D(f / \|f\|)_z(h) = \mathrm{i}\,(f(z)/\|f(z)\|)\,
\langle W_f(z), h \rangle_{\mathbb{R}} / \|f(z)\|^2$. -/
theorem hasFDerivAt_div_norm_of_differentiableAt {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ}
    {z : EuclideanSpace ℂ (Fin (n + 1))} (hf : DifferentiableAt ℝ f z) (hfz : f z ≠ 0) :
    HasFDerivAt (fun w ↦ f w / (‖f w‖ : ℂ))
      (((Complex.I * (f z / (‖f z‖ : ℂ)) / ((‖f z‖ : ℂ) ^ 2)) •
        (Complex.ofRealCLM.comp (innerSL ℝ (milnorArgVector f z))))) z := by
  refine ((hasFDerivAt_complex_div_norm hfz).comp z hf.hasFDerivAt).congr_fderiv ?_
  ext h; set w : ℂ := f z; set ξ : ℂ := fderiv ℝ f z h
  have hnorm_ne : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hfz)
  have hmul_conj : w * conj w = ((‖w‖ : ℂ) ^ 2) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  change (-(‖w‖ ^ 2)⁻¹ * (‖w‖⁻¹ * ⟪w, ξ⟫_ℝ)) • w + ‖w‖⁻¹ • ξ =
    (Complex.I * (w / (‖w‖ : ℂ)) / ((‖w‖ : ℂ) ^ 2)) * (⟪milnorArgVector f z, h⟫_ℝ : ℂ)
  rw [inner_milnorArgVector_eq, Complex.inner]
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_inv,
    Complex.ofReal_pow]
  have hkey : ξ * ((‖w‖ : ℂ) ^ 2) - w * ((ξ * conj w).re : ℂ) =
      Complex.I * w * ((conj w * ξ).im : ℂ) := by
    rw [← hmul_conj]; apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  field_simp [hnorm_ne]; linear_combination hkey
/-- Angular Milnor critical set $M_{\arg f} = \{z : f(z) \neq 0 \wedge \exists \lambda \in
\mathbb{R},\ \lambda z = W_f(z)\}$. -/
def milnorSetArg (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ) :
    Set (EuclideanSpace ℂ (Fin (n + 1))) := {z | f z ≠ 0 ∧ ∃ lam : ℝ, lam • z = milnorArgVector f z}
/-- Definitional unfolding of `milnorSetArg`. -/
theorem milnorSetArg_def (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ) :
    milnorSetArg f = {z | f z ≠ 0 ∧ ∃ lam : ℝ, lam • z = milnorArgVector f z} := by rfl
/-- Membership characterization of `milnorSetArg`. -/
@[simp, grind =] theorem mem_milnorSetArg_iff {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ}
    {z : EuclideanSpace ℂ (Fin (n + 1))} :
    z ∈ milnorSetArg f ↔ f z ≠ 0 ∧ ∃ lam : ℝ, lam • z = milnorArgVector f z := by rfl
/-- Every point outside $f^{-1}(0)$ with `milnorArgVector f z = 0` belongs to `milnorSetArg f`. -/
theorem mem_milnorSetArg_of_milnorArgVector_eq_zero {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ}
    {z : EuclideanSpace ℂ (Fin (n + 1))} (hfz : f z ≠ 0) (hW : milnorArgVector f z = 0) :
    z ∈ milnorSetArg f := ⟨hfz, 0, by rw [zero_smul, hW]⟩
/-- Every point outside $f^{-1}(0)$ with `milnorArgVector f z = 0` lies in `realSingularSet f`. -/
theorem mem_realSingularSet_of_milnorArgVector_eq_zero {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ}
    {z : EuclideanSpace ℂ (Fin (n + 1))} (hfz : f z ≠ 0) (hW : milnorArgVector f z = 0) :
    z ∈ realSingularSet f := by
  rw [mem_realSingularSet_iff]; intro hsurj; obtain ⟨h, hh⟩ := hsurj (Complex.I * f z)
  have h0 : ⟪milnorArgVector f z, h⟫_ℝ = 0 := by rw [hW, inner_zero_left]
  have h2 : f z * conj (f z) = ((‖f z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [inner_milnorArgVector_eq, hh, show conj (f z) * (Complex.I * f z) =
    Complex.I * ((‖f z‖ ^ 2 : ℝ) : ℂ) by linear_combination Complex.I * h2,
    Complex.I_mul_im, Complex.ofReal_re] at h0
  exact (sq_pos_of_pos (norm_pos_iff.mpr hfz)).ne' h0
/-- Real-weight holomorphic Euler identity with $d \neq 0$ implies `milnorSetArg f = ∅`. -/
theorem milnorSetArg_eq_empty_of_holomorphic_euler {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ}
    {w : Fin (n + 1) → ℝ} {d : ℝ} (hf : Differentiable ℂ f) (hd : d ≠ 0)
    (heuler : ∀ z, ∑ j, (w j : ℂ) * z j * complexGradient f z j = (d : ℂ) * f z) :
    milnorSetArg f = ∅ := by
  ext z; simp only [mem_milnorSetArg_iff, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
  intro hfz lam hlam
  have hsum : (lam : ℂ) * ∑ j, (w j : ℂ) * (‖z j‖ ^ 2 : ℝ) =
      Complex.I * ((d * ‖f z‖ ^ 2 : ℝ) : ℂ) := by
    have lhs_eq : (lam : ℂ) * ∑ j, (w j : ℂ) * (‖z j‖ ^ 2 : ℝ) =
        ∑ j, (w j : ℂ) * conj (z j) * ((lam • z) j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hzz : z j * conj (z j) = (‖z j‖ ^ 2 : ℝ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp only [PiLp.smul_apply, Complex.real_smul]
      linear_combination (lam : ℂ) * (w j : ℂ) * hzz.symm
    have rhs_step : ∑ j, (w j : ℂ) * conj (z j) * (milnorArgVector f z j) =
        Complex.I * f z * conj (∑ j, (w j : ℂ) * z j * complexGradient f z j) := by
      rw [map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [milnorArgVector_apply, wirtingerGradient_eq_complexGradient (hf z),
        antiComplexGradient_eq_zero_of_differentiableAt (hf z)]
      simp only [PiLp.zero_apply, mul_zero, sub_zero, map_mul, Complex.conj_ofReal]; ring
    rw [lhs_eq, hlam, rhs_step, heuler z, map_mul, Complex.conj_ofReal]
    have hff : f z * conj (f z) = ((‖f z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [show Complex.I * ((d * ‖f z‖ ^ 2 : ℝ) : ℂ) =
      Complex.I * (d : ℂ) * ((‖f z‖ ^ 2 : ℝ) : ℂ) by rw [Complex.ofReal_mul]; ring]
    linear_combination Complex.I * (d : ℂ) * hff
  have him := congrArg Complex.im hsum
  rw [show (lam : ℂ) * ∑ j, (w j : ℂ) * (‖z j‖ ^ 2 : ℝ) =
    ((lam * ∑ j, w j * ‖z j‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_im, Complex.I_mul_im, Complex.ofReal_re] at him
  exact mul_ne_zero hd (sq_pos_of_pos (norm_pos_iff.mpr hfz)).ne' him.symm
end CoreDefs
/-! ### 2. Isolated real singularities, smooth spherical Milnor bundles, and Strong Milnor -/
section BundleAndSingularityDefs
variable {n : ℕ}
/-- Punctured weakly isolated real singularity at $0$. -/
def IsPuncturedWeaklyIsolatedRealSingularity (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ) : Prop :=
  ∃ U ∈ 𝓝 (0 : EuclideanSpace ℂ (Fin (n + 1))), U ∩ f ⁻¹' {0} ∩ realSingularSet f ⊆ {0}
/-- Definitional unfolding of `IsPuncturedWeaklyIsolatedRealSingularity`. -/
theorem isPuncturedWeaklyIsolatedRealSingularity_def (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ) :
    IsPuncturedWeaklyIsolatedRealSingularity f ↔
    ∃ U ∈ 𝓝 (0 : EuclideanSpace ℂ (Fin (n + 1))), U ∩ f ⁻¹' {0} ∩ realSingularSet f ⊆ {0} := by rfl
/-- Weakly isolated real singularity at $0$. -/
def HasWeaklyIsolatedRealSingularity (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ) : Prop :=
  0 ∈ realSingularSet f ∧
    ∃ U ∈ 𝓝 (0 : EuclideanSpace ℂ (Fin (n + 1))), U ∩ f ⁻¹' {0} ∩ realSingularSet f = {0}
/-- Definitional unfolding of `HasWeaklyIsolatedRealSingularity`. -/
theorem hasWeaklyIsolatedRealSingularity_def (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ) :
    HasWeaklyIsolatedRealSingularity f ↔ 0 ∈ realSingularSet f ∧
    ∃ U ∈ 𝓝 (0 : EuclideanSpace ℂ (Fin (n + 1))), U ∩ f ⁻¹' {0} ∩ realSingularSet f = {0} := by rfl
/-- A map with a weakly isolated real singularity at $0$ vanishes at $0$. -/
theorem HasWeaklyIsolatedRealSingularity.apply_zero {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ}
    (h : HasWeaklyIsolatedRealSingularity f) : f 0 = 0 := let ⟨_, U, _, hU⟩ := h;
  (show (0 : _) ∈ U ∩ f ⁻¹' {0} ∩ realSingularSet f from hU.symm ▸ rfl).1.2
/-- A weakly isolated real singularity satisfies `IsPuncturedWeaklyIsolatedRealSingularity`. -/
theorem HasWeaklyIsolatedRealSingularity.isPuncturedWeaklyIsolatedRealSingularity
    {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ} (h : HasWeaklyIsolatedRealSingularity f) :
    IsPuncturedWeaklyIsolatedRealSingularity f := let ⟨_, U, hU, heq⟩ := h; ⟨U, hU, heq.subset⟩
/-- Equivalence decomposing `HasWeaklyIsolatedRealSingularity`. -/
theorem hasWeaklyIsolatedRealSingularity_iff {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ} :
    HasWeaklyIsolatedRealSingularity f ↔
      f 0 = 0 ∧ 0 ∈ realSingularSet f ∧ IsPuncturedWeaklyIsolatedRealSingularity f :=
  ⟨fun h ↦ ⟨h.apply_zero, h.1, h.isPuncturedWeaklyIsolatedRealSingularity⟩,
   fun ⟨hf0, h0s, U, hU_nhds, hU_sub⟩ ↦ ⟨h0s, U, hU_nhds, Set.Subset.antisymm hU_sub
     (Set.singleton_subset_iff.mpr ⟨⟨mem_of_mem_nhds hU_nhds, hf0⟩, h0s⟩)⟩⟩
/-- Punctured isolated real singularity at $0$. -/
def IsPuncturedIsolatedRealSingularity (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ) : Prop :=
  ∃ U ∈ 𝓝 (0 : EuclideanSpace ℂ (Fin (n + 1))), U ∩ realSingularSet f ⊆ {0}
/-- Definitional unfolding of `IsPuncturedIsolatedRealSingularity`. -/
theorem isPuncturedIsolatedRealSingularity_def (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ) :
    IsPuncturedIsolatedRealSingularity f ↔
      ∃ U ∈ 𝓝 (0 : EuclideanSpace ℂ (Fin (n + 1))), U ∩ realSingularSet f ⊆ {0} := by rfl
/-- Every punctured isolated real singularity is punctured weakly isolated. -/
theorem IsPuncturedIsolatedRealSingularity.isPuncturedWeaklyIsolatedRealSingularity
    {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ} (h : IsPuncturedIsolatedRealSingularity f) :
    IsPuncturedWeaklyIsolatedRealSingularity f :=
  let ⟨U, hU, hsub⟩ := h; ⟨U, hU, fun _ hz ↦ hsub ⟨hz.1.1, hz.2⟩⟩
/-- Isolated real singularity at $0$. -/
def HasIsolatedRealSingularity (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ) : Prop :=
  0 ∈ realSingularSet f ∧
    ∃ U ∈ 𝓝 (0 : EuclideanSpace ℂ (Fin (n + 1))), U ∩ realSingularSet f = {0}
/-- Definitional unfolding of `HasIsolatedRealSingularity`. -/
theorem hasIsolatedRealSingularity_def (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ) :
    HasIsolatedRealSingularity f ↔ 0 ∈ realSingularSet f ∧
      ∃ U ∈ 𝓝 (0 : EuclideanSpace ℂ (Fin (n + 1))), U ∩ realSingularSet f = {0} := by rfl
/-- Every isolated real singularity at $0$ is punctured isolated. -/
theorem HasIsolatedRealSingularity.isPuncturedIsolatedRealSingularity
    {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ} (h : HasIsolatedRealSingularity f) :
    IsPuncturedIsolatedRealSingularity f := let ⟨_, U, hU, heq⟩ := h; ⟨U, hU, heq.subset⟩
/-- Every isolated real singularity with $f(0) = 0$ is weakly isolated. -/
theorem HasIsolatedRealSingularity.hasWeaklyIsolatedRealSingularity
    {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ} (h : HasIsolatedRealSingularity f) (hf0 : f 0 = 0) :
    HasWeaklyIsolatedRealSingularity f :=
  hasWeaklyIsolatedRealSingularity_iff.mpr
    ⟨hf0, h.1, h.isPuncturedIsolatedRealSingularity.isPuncturedWeaklyIsolatedRealSingularity⟩
/-- Smooth spherical Milnor bundle predicate at radius $\rho$. -/
def IsSmoothSphericalMilnorBundle (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ) (ρ : ℝ) : Prop :=
  ∃ B : FiberBundle (sphericalMilnorFiber f ρ) (SphericalFiberFamily f ρ),
    ∀ u₀ : Circle, ∃ e ∈ B.trivializationAtlas, u₀ ∈ e.baseSet ∧
      (∃ Φ_fwd : EuclideanSpace ℂ (Fin (n + 1)) → EuclideanSpace ℂ (Fin (n + 1)),
        ContDiffOn ℝ ∞ Φ_fwd ((Subtype.val : sphericalComplement f ρ → _) ''
          {z : sphericalComplement f ρ | sphericalMilnorMap f ρ z ∈ e.baseSet}) ∧
        ∀ z : sphericalComplement f ρ, sphericalMilnorMap f ρ z ∈ e.baseSet →
          Φ_fwd z.1 = (e ((sphericalTotalSpaceHomeomorph ρ).symm z)).2.1.1) ∧
      (∃ Ψ_inv : ℂ × EuclideanSpace ℂ (Fin (n + 1)) → EuclideanSpace ℂ (Fin (n + 1)),
        ContDiffOn ℝ ∞ Ψ_inv (((Subtype.val : Circle → ℂ) '' e.baseSet) ×ˢ
          ((fun y : sphericalMilnorFiber f ρ ↦ y.1.1) '' Set.univ)) ∧
        ∀ u ∈ e.baseSet, ∀ y : sphericalMilnorFiber f ρ, Ψ_inv ((u : ℂ), y.1.1) =
          (sphericalTotalSpaceHomeomorph ρ (e.toOpenPartialHomeomorph.symm (u, y))).1)
/-- Definitional unfolding of `IsSmoothSphericalMilnorBundle`. -/
theorem isSmoothSphericalMilnorBundle_def (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ) (ρ : ℝ) :
    IsSmoothSphericalMilnorBundle f ρ ↔
      ∃ B : FiberBundle (sphericalMilnorFiber f ρ) (SphericalFiberFamily f ρ),
        ∀ u₀ : Circle, ∃ e ∈ B.trivializationAtlas, u₀ ∈ e.baseSet ∧
          (∃ Φ_fwd : EuclideanSpace ℂ (Fin (n + 1)) → EuclideanSpace ℂ (Fin (n + 1)),
            ContDiffOn ℝ ∞ Φ_fwd ((Subtype.val : sphericalComplement f ρ → _) ''
              {z : sphericalComplement f ρ | sphericalMilnorMap f ρ z ∈ e.baseSet}) ∧
            ∀ z : sphericalComplement f ρ, sphericalMilnorMap f ρ z ∈ e.baseSet →
              Φ_fwd z.1 = (e ((sphericalTotalSpaceHomeomorph ρ).symm z)).2.1.1) ∧
          (∃ Ψ_inv : ℂ × EuclideanSpace ℂ (Fin (n + 1)) → EuclideanSpace ℂ (Fin (n + 1)),
            ContDiffOn ℝ ∞ Ψ_inv (((Subtype.val : Circle → ℂ) '' e.baseSet) ×ˢ
              ((fun y : sphericalMilnorFiber f ρ ↦ y.1.1) '' Set.univ)) ∧
            ∀ u ∈ e.baseSet, ∀ y : sphericalMilnorFiber f ρ, Ψ_inv ((u : ℂ), y.1.1) =
              (sphericalTotalSpaceHomeomorph ρ (e.toOpenPartialHomeomorph.symm (u, y))).1) := by rfl
/-- **Strong Milnor condition** at $0$. -/
def SatisfiesStrongMilnorCondition (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ) : Prop :=
  ∃ ρ₀ > 0, ∀ ρ ∈ Set.Ioc 0 ρ₀, IsSmoothSphericalMilnorBundle f ρ
/-- Definitional unfolding of `SatisfiesStrongMilnorCondition`. -/
theorem satisfiesStrongMilnorCondition_def (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ) :
    SatisfiesStrongMilnorCondition f ↔
      ∃ ρ₀ > 0, ∀ ρ ∈ Set.Ioc 0 ρ₀, IsSmoothSphericalMilnorBundle f ρ := by rfl
/-- Real-coordinate representation of $f : \mathbb{C}^{n+1} \to \mathbb{C}$. -/
noncomputable def realCoordMap (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ)
    (a : Fin (n + 1) ⊕ Fin (n + 1) → ℝ) : Unit ⊕ Unit → ℝ :=
  TauCeti.complexToRealPi Unit
    (fun _ ↦ f (WithLp.toLp 2 ((TauCeti.complexToRealPi (Fin (n + 1))).symm a)))
/-- Definitional unfolding of `realCoordMap`. -/
theorem realCoordMap_def (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ)
    (a : Fin (n + 1) ⊕ Fin (n + 1) → ℝ) : realCoordMap f a = TauCeti.complexToRealPi Unit
      (fun _ ↦ f (WithLp.toLp 2 ((TauCeti.complexToRealPi (Fin (n + 1))).symm a))) := by rfl
/-- Real-part evaluation of `realCoordMap`. -/
@[simp, grind =] theorem realCoordMap_apply_inl (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ)
    (a : Fin (n + 1) ⊕ Fin (n + 1) → ℝ) (u : Unit) : realCoordMap f a (Sum.inl u) =
      (f (WithLp.toLp 2 ((TauCeti.complexToRealPi (Fin (n + 1))).symm a))).re := by
  rw [realCoordMap_def, TauCeti.complexToRealPi_apply, Sum.elim_inl]
/-- Imaginary-part evaluation of `realCoordMap`. -/
@[simp, grind =] theorem realCoordMap_apply_inr (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ)
    (a : Fin (n + 1) ⊕ Fin (n + 1) → ℝ) (u : Unit) : realCoordMap f a (Sum.inr u) =
      (f (WithLp.toLp 2 ((TauCeti.complexToRealPi (Fin (n + 1))).symm a))).im := by
  rw [realCoordMap_def, TauCeti.complexToRealPi_apply, Sum.elim_inr]
end BundleAndSingularityDefs
/-! ### 3. Algebraic closure of real-semialgebraic maps on $\mathbb{C}^{n+1}$ -/
section SemialgebraicClosure
variable {n : ℕ}
private noncomputable abbrev invRealCoord (a : Fin (n + 1) ⊕ Fin (n + 1) → ℝ) :
    EuclideanSpace ℂ (Fin (n + 1)) :=
  WithLp.toLp 2 ((TauCeti.complexToRealPi (Fin (n + 1))).symm a)
private lemma isSemialgebraicMap_realCoordMap_iff {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ} :
    TauCeti.IsSemialgebraicMap (realCoordMap f) ↔
      TauCeti.IsSemialgebraicMap (fun a (_ : Unit) ↦ (f (invRealCoord a)).re) ∧
      TauCeti.IsSemialgebraicMap (fun a (_ : Unit) ↦ (f (invRealCoord a)).im) := by
  rw [← TauCeti.isSemialgebraicOn_univ, TauCeti.isSemialgebraicOn_pi_iff]
  simp only [TauCeti.isSemialgebraic_univ, true_and, Sum.forall,
    realCoordMap_apply_inl, realCoordMap_apply_inr, TauCeti.isSemialgebraicOn_univ]
  exact ⟨fun h ↦ ⟨h.1 (), h.2 ()⟩, fun h ↦ ⟨fun _ ↦ h.1, fun _ ↦ h.2⟩⟩
/-- Constant complex maps are real-semialgebraic. -/
theorem isSemialgebraicMap_realCoordMap_const (c : ℂ) :
    TauCeti.IsSemialgebraicMap (realCoordMap (fun _ : EuclideanSpace ℂ (Fin (n + 1)) ↦ c)) :=
  isSemialgebraicMap_realCoordMap_iff.mpr
    ⟨TauCeti.isSemialgebraicMap_const _, TauCeti.isSemialgebraicMap_const _⟩
/-- Complex coordinate projections $z \mapsto z_j$ are real-semialgebraic. -/
theorem isSemialgebraicMap_realCoordMap_coord (j : Fin (n + 1)) :
    TauCeti.IsSemialgebraicMap (realCoordMap (fun z : EuclideanSpace ℂ (Fin (n + 1)) ↦ z j)) := by
  rw [isSemialgebraicMap_realCoordMap_iff]; refine ⟨?_, ?_⟩
  · convert TauCeti.isSemialgebraicMap_eval (fun _ : Unit ↦ MvPolynomial.X (Sum.inl j)) using 1
    ext a u; simp [MvPolynomial.eval_X]
  · convert TauCeti.isSemialgebraicMap_eval (fun _ : Unit ↦ MvPolynomial.X (Sum.inr j)) using 1
    ext a u; simp [MvPolynomial.eval_X]
/-- Pointwise complex conjugation preserves real-semialgebraicity. -/
theorem isSemialgebraicMap_realCoordMap_conj {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ}
    (hf : TauCeti.IsSemialgebraicMap (realCoordMap f)) :
    TauCeti.IsSemialgebraicMap (realCoordMap (fun z ↦ conj (f z))) :=
  let ⟨hr, hi⟩ := isSemialgebraicMap_realCoordMap_iff.mp hf
  isSemialgebraicMap_realCoordMap_iff.mpr ⟨hr, hi.neg⟩
/-- Pointwise addition preserves real-semialgebraicity. -/
theorem isSemialgebraicMap_realCoordMap_add {f g : EuclideanSpace ℂ (Fin (n + 1)) → ℂ}
    (hf : TauCeti.IsSemialgebraicMap (realCoordMap f))
    (hg : TauCeti.IsSemialgebraicMap (realCoordMap g)) :
    TauCeti.IsSemialgebraicMap (realCoordMap (fun z ↦ f z + g z)) :=
  let ⟨r1, i1⟩ := isSemialgebraicMap_realCoordMap_iff.mp hf
  let ⟨r2, i2⟩ := isSemialgebraicMap_realCoordMap_iff.mp hg
  isSemialgebraicMap_realCoordMap_iff.mpr ⟨r1.add r2, i1.add i2⟩
/-- Pointwise negation preserves real-semialgebraicity. -/
theorem isSemialgebraicMap_realCoordMap_neg {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ}
    (hf : TauCeti.IsSemialgebraicMap (realCoordMap f)) :
    TauCeti.IsSemialgebraicMap (realCoordMap (fun z ↦ -f z)) :=
  let ⟨hr, hi⟩ := isSemialgebraicMap_realCoordMap_iff.mp hf
  isSemialgebraicMap_realCoordMap_iff.mpr ⟨hr.neg, hi.neg⟩
/-- Pointwise subtraction preserves real-semialgebraicity. -/
theorem isSemialgebraicMap_realCoordMap_sub {f g : EuclideanSpace ℂ (Fin (n + 1)) → ℂ}
    (hf : TauCeti.IsSemialgebraicMap (realCoordMap f))
    (hg : TauCeti.IsSemialgebraicMap (realCoordMap g)) :
    TauCeti.IsSemialgebraicMap (realCoordMap (fun z ↦ f z - g z)) :=
  let ⟨r1, i1⟩ := isSemialgebraicMap_realCoordMap_iff.mp hf
  let ⟨r2, i2⟩ := isSemialgebraicMap_realCoordMap_iff.mp hg
  isSemialgebraicMap_realCoordMap_iff.mpr ⟨r1.sub r2, i1.sub i2⟩
/-- Pointwise multiplication preserves real-semialgebraicity. -/
theorem isSemialgebraicMap_realCoordMap_mul {f g : EuclideanSpace ℂ (Fin (n + 1)) → ℂ}
    (hf : TauCeti.IsSemialgebraicMap (realCoordMap f))
    (hg : TauCeti.IsSemialgebraicMap (realCoordMap g)) :
    TauCeti.IsSemialgebraicMap (realCoordMap (fun z ↦ f z * g z)) := by
  obtain ⟨r1, i1⟩ := isSemialgebraicMap_realCoordMap_iff.mp hf
  obtain ⟨r2, i2⟩ := isSemialgebraicMap_realCoordMap_iff.mp hg
  rw [isSemialgebraicMap_realCoordMap_iff]; refine ⟨?_, ?_⟩
  · convert (r1.mul r2).sub (i1.mul i2) using 1; ext a u; simp [Complex.mul_re]
  · convert (r1.mul i2).add (i1.mul r2) using 1; ext a u; simp [Complex.mul_im]
/-- Natural powers preserve real-semialgebraicity. -/
theorem isSemialgebraicMap_realCoordMap_pow {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ}
    (hf : TauCeti.IsSemialgebraicMap (realCoordMap f)) (k : ℕ) :
    TauCeti.IsSemialgebraicMap (realCoordMap (fun z ↦ f z ^ k)) := by
  induction k with
  | zero => simpa [pow_zero] using isSemialgebraicMap_realCoordMap_const (n := n) 1
  | succ k ih => simpa [pow_succ] using isSemialgebraicMap_realCoordMap_mul ih hf
/-- Every holomorphic polynomial $P \in \mathbb{C}[z_0, \dots, z_n]$ is real-semialgebraic. -/
theorem isSemialgebraicMap_realCoordMap_mvPolynomial (P : MvPolynomial (Fin (n + 1)) ℂ) :
    TauCeti.IsSemialgebraicMap
      (realCoordMap (fun z : EuclideanSpace ℂ (Fin (n + 1)) ↦ MvPolynomial.eval z P)) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using isSemialgebraicMap_realCoordMap_const c
  | add p q hp hq => simpa [map_add] using isSemialgebraicMap_realCoordMap_add hp hq
  | mul_X p j hp =>
    simpa [map_mul] using
      isSemialgebraicMap_realCoordMap_mul hp (isSemialgebraicMap_realCoordMap_coord j)
/-- Every mixed polynomial $Q \in \mathbb{C}[z, \bar{z}]$ is real-semialgebraic. -/
theorem isSemialgebraicMap_realCoordMap_mixed_mvPolynomial
    (Q : MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ) :
    TauCeti.IsSemialgebraicMap
      (realCoordMap (fun z : EuclideanSpace ℂ (Fin (n + 1)) ↦
        MvPolynomial.eval (Sum.elim (fun j ↦ z j) (fun j ↦ conj (z j))) Q)) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simpa using isSemialgebraicMap_realCoordMap_const c
  | add p q hp hq => simpa [map_add] using isSemialgebraicMap_realCoordMap_add hp hq
  | mul_X p k hp =>
    rcases k with j | j
    · simpa [map_mul] using
        isSemialgebraicMap_realCoordMap_mul hp (isSemialgebraicMap_realCoordMap_coord j)
    · simpa [map_mul] using isSemialgebraicMap_realCoordMap_mul hp
        (isSemialgebraicMap_realCoordMap_conj (isSemialgebraicMap_realCoordMap_coord j))
end SemialgebraicClosure
/-! ### 4. Smooth flow bundle construction, weighted-homogeneous bridge, and necessity -/
section SmoothFlowAndNecessity
variable {n : ℕ}
local notation "ℂⁿ" => EuclideanSpace ℂ (Fin (n + 1))
private lemma circle_coe_mem_slitPlane' {u : Circle} (hu : u ≠ -1) :
    (u : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff_arg]; refine ⟨fun harg ↦ hu (Circle.ext ?_), u.coe_ne_zero⟩
  have hexp := Circle.exp_arg u; rw [harg] at hexp
  rw [← hexp, Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_neg, Circle.coe_one]
private lemma mul_f_mem_slitPlane {f : ℂⁿ → ℂ} {ρ : ℝ} {s : Circle} {z : sphericalComplement f ρ}
    (hu : s * sphericalMilnorMap f ρ z ≠ -1) : (s : ℂ) * f z.1 ∈ Complex.slitPlane := by
  have hfz : f z.1 ≠ 0 := (mem_sphericalComplement_iff.mp z.2).2
  have hu_slit := (Complex.mem_slitPlane_iff_arg.mp (circle_coe_mem_slitPlane' hu)).1
  have hscale : (s : ℂ) * f z.1 =
      (‖f z.1‖ : ℂ) * ((s * sphericalMilnorMap f ρ z : Circle) : ℂ) := by
    rw [Circle.coe_mul, coe_sphericalMilnorMap]
    field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hfz)]
  rw [Complex.mem_slitPlane_iff_arg]
  exact ⟨by rw [hscale, Complex.arg_real_mul _ (norm_pos_iff.mpr hfz)]; exact hu_slit,
    mul_ne_zero s.coe_ne_zero hfz⟩
private noncomputable def smoothFlowTrivFromAngle {f : ℂⁿ → ℂ} (hf : Continuous f) {ρ : ℝ}
    {F : ℝ → ℂⁿ → ℂⁿ} (hF_cont : Continuous (fun p : ℝ × ℂⁿ ↦ F p.1 p.2))
    (hF_zero : ∀ z, F 0 z = z) (hF_add : ∀ s t z, F (s + t) z = F s (F t z))
    (hF_mem : ∀ t {z}, z ∈ sphericalComplement f ρ → F t z ∈ sphericalComplement f ρ)
    (hF_rot : ∀ t (z : sphericalComplement f ρ),
      sphericalMilnorMap f ρ ⟨F t z.1, hF_mem t z.2⟩ = Circle.exp t * sphericalMilnorMap f ρ z)
    (U : Set Circle) (hU : IsOpen U) (θ : Circle → ℝ)
    (hθ_cont : ContinuousOn θ U) (hθ_exp : ∀ u : Circle, Circle.exp (θ u) = u) :
    Bundle.Trivialization (sphericalMilnorFiber f ρ)
      (Bundle.TotalSpace.proj (F := sphericalMilnorFiber f ρ) (E := SphericalFiberFamily f ρ)) := by
  let fc (t : ℝ) (z : sphericalComplement f ρ) : sphericalComplement f ρ := ⟨F t z.1, hF_mem t z.2⟩
  have hfc_cont : Continuous (fun p : ℝ × sphericalComplement f ρ ↦ fc p.1 p.2) :=
    (hF_cont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have hval_cont : Continuous
      (fun p : Bundle.TotalSpace (sphericalMilnorFiber f ρ) (SphericalFiberFamily f ρ) ↦ p.snd.1) :=
    (sphericalTotalSpaceHomeomorph (f := f) ρ).continuous.congr
      (sphericalTotalSpaceHomeomorph_apply (f := f) ρ)
  have hproj_cont : Continuous (Bundle.TotalSpace.proj (F := sphericalMilnorFiber f ρ)
      (E := SphericalFiberFamily f ρ)) := by
    rw [show (Bundle.TotalSpace.proj (F := sphericalMilnorFiber f ρ)
        (E := SphericalFiberFamily f ρ)) = fun p ↦ sphericalMilnorMap f ρ p.snd.1 by
      funext p; exact p.snd.2.symm]
    exact (continuous_sphericalMilnorMap hf ρ).comp hval_cont
  exact
    { toFun := fun p ↦ (p.proj, ⟨fc (-θ p.proj) p.snd.1, by
        rw [hF_rot, p.snd.2, Circle.exp_neg, hθ_exp p.proj, inv_mul_cancel]⟩)
      invFun := fun q ↦ ⟨q.1, ⟨fc (θ q.1) q.2.1, by rw [hF_rot, q.2.2, mul_one, hθ_exp q.1]⟩⟩
      source := Bundle.TotalSpace.proj ⁻¹' U, target := U ×ˢ Set.univ
      map_source' := fun _ hp ↦ ⟨hp, Set.mem_univ _⟩, map_target' := fun _ hq ↦ hq.1
      left_inv' := fun ⟨u, ⟨z, _⟩⟩ _ ↦ by
        refine Bundle.TotalSpace.ext rfl (heq_of_eq (Subtype.ext (Subtype.ext ?_)))
        change F (θ u) (F (-θ u) z.1) = z.1; rw [← hF_add, add_neg_cancel, hF_zero]
      right_inv' := fun ⟨u, ⟨z, _⟩⟩ _ ↦ by
        refine Prod.ext rfl (Subtype.ext (Subtype.ext ?_))
        change F (-θ u) (F (θ u) z.1) = z.1; rw [← hF_add, neg_add_cancel, hF_zero]
      open_source := hU.preimage hproj_cont, open_target := hU.prod isOpen_univ
      continuousOn_toFun := by
        have hproj := hproj_cont.continuousOn (s := Bundle.TotalSpace.proj ⁻¹' U)
        refine hproj.prodMk (continuousOn_iff_continuous_domRestrict.mpr ?_)
        have hnegθ := (hθ_cont.comp hproj (Set.mapsTo_preimage _ U)).neg
        exact (continuousOn_iff_continuous_domRestrict.mp
          (hfc_cont.comp_continuousOn (hnegθ.prodMk hval_cont.continuousOn))).subtype_mk _
      continuousOn_invFun := by
        rw [(sphericalTotalSpaceHomeomorph (f := f) ρ).isInducing.continuousOn_iff]
        have h_ind : ContinuousOn (fun q : Circle × sphericalMilnorFiber f ρ ↦ fc (θ q.1) q.2.1)
            (U ×ˢ Set.univ) := hfc_cont.comp_continuousOn
          ((hθ_cont.comp (continuous_fst.continuousOn (s := U ×ˢ Set.univ)) fun _ hq ↦ hq.1).prodMk
            (continuous_subtype_val.comp continuous_snd).continuousOn)
        exact h_ind.congr fun q _ ↦ sphericalTotalSpaceHomeomorph_apply (f := f) ρ _
      baseSet := U, open_baseSet := hU, source_eq := rfl, target_eq := rfl
      proj_toFun := fun _ _ ↦ rfl }
private theorem isSmoothSphericalMilnorBundle_of_smooth_flow {f : ℂⁿ → ℂ} (hf : ContDiff ℝ ∞ f)
    {ρ : ℝ} {F : ℝ → ℂⁿ → ℂⁿ} (hF_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℂⁿ ↦ F p.1 p.2))
    (hF_zero : ∀ z, F 0 z = z) (hF_add : ∀ s t z, F (s + t) z = F s (F t z))
    (hF_mem : ∀ t {z}, z ∈ sphericalComplement f ρ → F t z ∈ sphericalComplement f ρ)
    (hF_rot : ∀ t (z : sphericalComplement f ρ),
      sphericalMilnorMap f ρ ⟨F t z.1, hF_mem t z.2⟩ = Circle.exp t * sphericalMilnorMap f ρ z) :
    IsSmoothSphericalMilnorBundle f ρ := by
  have hcoe_c : Continuous (fun u : Circle ↦ (u : ℂ)) := continuous_subtype_val
  have hθ_cont : ∀ (s : Circle) (c : ℝ), ContinuousOn
      (fun u : Circle ↦ Complex.arg ((s : ℂ) * (u : ℂ)) + c) ({s⁻¹ * -1} : Set Circle)ᶜ :=
    fun s c ↦ (Complex.continuousOn_arg.comp (continuous_const.mul hcoe_c).continuousOn
      fun (u : Circle) hu ↦ by
        change (s : ℂ) * (u : ℂ) ∈ Complex.slitPlane; rw [← Circle.coe_mul s u]
        exact circle_coe_mem_slitPlane' fun h ↦
          hu (by rw [← h, ← mul_assoc, inv_mul_cancel, one_mul]; rfl)).add continuousOn_const
  let chart (s : Circle) (c : ℝ)
      (hc : ∀ u : Circle, Circle.exp (Complex.arg ((s : ℂ) * u) + c) = u) :=
    smoothFlowTrivFromAngle hf.continuous hF_smooth.continuous hF_zero hF_add hF_mem hF_rot
      ({s⁻¹ * -1} : Set Circle)ᶜ isOpen_compl_singleton
      (fun u ↦ Complex.arg ((s : ℂ) * u) + c) (hθ_cont s c) hc
  have hc1 : ∀ u : Circle, Circle.exp (Complex.arg (((1 : Circle) : ℂ) * u) + 0) = u := fun u ↦ by
    simp [Circle.exp_arg]
  have hc2 : ∀ u : Circle, Circle.exp (Complex.arg (((-1 : Circle) : ℂ) * u) + Real.pi) = u :=
    fun u ↦ Circle.ext <| by
      rw [← Circle.coe_mul (-1) u, Circle.exp_add, Circle.coe_mul, Circle.exp_arg,
        Circle.coe_mul, Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_neg, Circle.coe_one]
      ring
  let e₁ := chart 1 0 hc1; let e₂ := chart (-1) Real.pi hc2
  have hchart_smooth : ∀ (s : Circle) (c : ℝ)
      (hc : ∀ u : Circle, Circle.exp (Complex.arg ((s : ℂ) * u) + c) = u),
      (∃ Φ_fwd : ℂⁿ → ℂⁿ, ContDiffOn ℝ ∞ Φ_fwd
          ((Subtype.val : sphericalComplement f ρ → ℂⁿ) ''
            {z : sphericalComplement f ρ | sphericalMilnorMap f ρ z ∈ (chart s c hc).baseSet}) ∧
        ∀ z : sphericalComplement f ρ, sphericalMilnorMap f ρ z ∈ (chart s c hc).baseSet →
          Φ_fwd z.1 = (chart s c hc ((sphericalTotalSpaceHomeomorph ρ).symm z)).2.1.1) ∧
      (∃ Ψ_inv : ℂ × ℂⁿ → ℂⁿ, ContDiffOn ℝ ∞ Ψ_inv
          (((Subtype.val : Circle → ℂ) '' (chart s c hc).baseSet) ×ˢ
            ((fun y : sphericalMilnorFiber f ρ ↦ y.1.1) '' Set.univ)) ∧
        ∀ u ∈ (chart s c hc).baseSet, ∀ y : sphericalMilnorFiber f ρ,
          Ψ_inv ((u : ℂ), y.1.1) = (sphericalTotalSpaceHomeomorph ρ
            ((chart s c hc).toOpenPartialHomeomorph.symm (u, y))).1) := fun s c hc ↦ by
    refine ⟨⟨fun z ↦ F (-(Complex.arg ((s : ℂ) * f z) + c)) z, ?_, fun z _ ↦ ?_⟩,
      ⟨fun p ↦ F (Complex.arg ((s : ℂ) * p.1) + c) p.2, fun p hp ↦ ?_, fun _ _ _ ↦ ?_⟩⟩
    · rintro _ ⟨z, hz, rfl⟩
      have hz' : sphericalMilnorMap f ρ z ≠ s⁻¹ * -1 := hz
      have hslit := mul_f_mem_slitPlane (f := f) (ρ := ρ) (s := s) (z := z) fun h ↦
        hz' (by rw [← h, ← mul_assoc, inv_mul_cancel, one_mul])
      have harg := (((Complex.contDiffAt_arg hslit).comp z.1
        (contDiff_const.mul hf).contDiffAt).add (contDiffAt_const (c := c))).neg
      exact (hF_smooth.contDiffAt.comp z.1 (harg.prodMk contDiffAt_id)).contDiffWithinAt
    · have hfz : f z.1 ≠ 0 := (mem_sphericalComplement_iff.mp z.2).2
      have hscale : (s : ℂ) * f z.1 = (‖f z.1‖ : ℂ) * ((s : ℂ) * sphericalMilnorMap f ρ z) := by
        rw [coe_sphericalMilnorMap]
        field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hfz)]
      rw [sphericalTotalSpaceHomeomorph_symm_apply]
      change F (-(Complex.arg ((s : ℂ) * f z.1) + c)) z.1 =
        F (-(Complex.arg ((s : ℂ) * (sphericalMilnorMap f ρ z : ℂ)) + c)) z.1
      rw [hscale, Complex.arg_real_mul _ (norm_pos_iff.mpr hfz)]
    · obtain ⟨u : Circle, hu, hpu⟩ := hp.1
      have hu' : u ≠ s⁻¹ * -1 := hu
      have hslit : (s : ℂ) * p.1 ∈ Complex.slitPlane := by
        rw [← hpu, ← Circle.coe_mul s u]; exact circle_coe_mem_slitPlane' fun h ↦
          hu' (by rw [← h, ← mul_assoc, inv_mul_cancel, one_mul])
      have harg : ContDiffAt ℝ ∞ (fun q : ℂ × ℂⁿ ↦ Complex.arg ((s : ℂ) * q.1) + c) p :=
        ((Complex.contDiffAt_arg hslit).comp p
          (contDiff_const.mul contDiff_fst).contDiffAt).add contDiffAt_const
      exact (hF_smooth.contDiffAt.comp p (harg.prodMk contDiff_snd.contDiffAt)).contDiffWithinAt
    · rw [sphericalTotalSpaceHomeomorph_apply]; rfl
  have hneg1_mem : (-1 : Circle) ∈ e₂.baseSet := fun h ↦ by
    have hc : ((-1 : Circle) : ℂ) = (((-1 : Circle)⁻¹ * -1 : Circle) : ℂ) := congrArg Subtype.val h
    norm_num at hc
  have he1_mem : ∀ {u : Circle}, u ≠ -1 → u ∈ e₁.baseSet := fun {u} hu ↦ by
    change u ∈ ({(1 : Circle)⁻¹ * -1} : Set Circle)ᶜ; simpa using hu
  let B : FiberBundle (sphericalMilnorFiber f ρ) (SphericalFiberFamily f ρ) :=
    { totalSpaceMk_isInducing' := fun _ ↦ ⟨by
        rw [instTopologicalSpaceSphericalTotalSpace, induced_compose]; rfl⟩
      trivializationAtlas' := {e₁, e₂}
      trivializationAt' := fun u ↦
        let := Classical.propDecidable (u = -1); if u = -1 then e₂ else e₁
      mem_baseSet_trivializationAt' := fun u ↦ by
        classical change u ∈ (if u = -1 then e₂ else e₁).baseSet
        split_ifs with hu; exacts [hu ▸ hneg1_mem, he1_mem hu]
      trivialization_mem_atlas' := fun u ↦ by
        classical change (if u = -1 then e₂ else e₁) ∈ _
        split_ifs; exacts [Or.inr rfl, Or.inl rfl] }
  refine ⟨B, fun u₀ ↦ ?_⟩; by_cases hu₀ : u₀ = -1
  · exact ⟨e₂, Or.inr rfl, hu₀ ▸ hneg1_mem, (hchart_smooth (-1) Real.pi hc2).1,
      (hchart_smooth (-1) Real.pi hc2).2⟩
  · exact ⟨e₁, Or.inl rfl, he1_mem hu₀, (hchart_smooth 1 0 hc1).1, (hchart_smooth 1 0 hc1).2⟩
/-- **Weighted-homogeneous smooth spherical Milnor bundle**: if $f$ is $C^\infty$ and equivariant
under `weightedCircleFlow`, then `IsSmoothSphericalMilnorBundle f ρ` holds at every $\rho$. -/
theorem isSmoothSphericalMilnorBundle_of_weighted_circle_flow
    {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ} {w : Fin (n + 1) → ℝ} {d : ℝ}
    (hf : ContDiff ℝ ∞ f)
    (hflow : ∀ ψ z, f (weightedCircleFlow w d ψ z) = Complex.exp ((ψ : ℂ) * Complex.I) * f z)
    (ρ : ℝ) : IsSmoothSphericalMilnorBundle f ρ := by
  have hF_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℂⁿ ↦ weightedCircleFlow w d p.1 p.2) := by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) ↦ ℂ)).symm.contDiff.comp
      (contDiff_pi.mpr fun j ↦ ?_)
    have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℂⁿ ↦ Complex.exp (((p.1 * w j / d : ℝ) : ℂ) * Complex.I)) :=
      Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
        ((contDiff_fst.mul contDiff_const).div_const d)).mul contDiff_const)
    have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℂⁿ ↦ p.2 j) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℂ) j).contDiff.comp
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) ↦ ℂ)).contDiff.comp contDiff_snd)
    rw [show (fun p : ℝ × ℂⁿ ↦ weightedCircleFlow w d p.1 p.2 j) =
      fun p ↦ Complex.exp (((p.1 * w j / d : ℝ) : ℂ) * Complex.I) * p.2 j from
      funext fun p ↦ weightedCircleFlow_apply w d p.1 p.2 j]; exact h1.mul h2
  refine isSmoothSphericalMilnorBundle_of_smooth_flow hf hF_smooth
    (weightedCircleFlow_zero w d) (weightedCircleFlow_add w d) (fun t {z} hz ↦ ?_) (fun t z ↦ ?_)
  · rw [mem_sphericalComplement_iff] at hz ⊢
    exact ⟨by rw [norm_weightedCircleFlow, hz.1],
      by rw [hflow]; exact mul_ne_zero (Complex.exp_ne_zero _) hz.2⟩
  · apply Circle.ext; simp only [coe_sphericalMilnorMap, hflow, norm_mul,
      Complex.norm_exp_ofReal_mul_I, one_mul, Circle.coe_mul, Circle.coe_exp, mul_div_assoc]
/-- **Forward necessity**: if $f$ is real-differentiable and `IsSmoothSphericalMilnorBundle f ρ`
holds, then $S_\rho \cap M_{\arg f} = \emptyset$. -/
theorem disjoint_milnorSetArg_of_isSmoothSphericalMilnorBundle
    {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ} {ρ : ℝ}
    (hf : Differentiable ℝ f) (hsm : IsSmoothSphericalMilnorBundle f ρ) :
    Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) ρ ∩ milnorSetArg f = ∅ := by
  ext z₀; simp only [Set.mem_inter_iff, mem_sphere_zero_iff_norm, mem_milnorSetArg_iff,
    Set.mem_empty_iff_false, iff_false, not_and, not_exists]
  intro hz₀_norm hfz₀ lam hlam
  have hz₀_mem : z₀ ∈ sphericalComplement f ρ := mem_sphericalComplement_iff.mpr ⟨hz₀_norm, hfz₀⟩
  let p₀ := (sphericalTotalSpaceHomeomorph ρ).symm ⟨z₀, hz₀_mem⟩; let u₀ : Circle := p₀.proj
  obtain ⟨_, hB⟩ := hsm; obtain ⟨e, _, hu₀, _, Ψ_inv, hΨ_smooth, hΨ_eq⟩ := hB u₀
  have hp₀_src : p₀ ∈ e.source := by rw [e.mem_source]; exact hu₀
  let y₀ : sphericalMilnorFiber f ρ := (e p₀).2
  have hep₀ : e p₀ = (u₀, y₀) := Prod.ext (e.proj_toFun p₀ hp₀_src) rfl
  let θ₀ : ℝ := Complex.arg (u₀ : ℂ); let u : ℝ → Circle := fun t ↦ Circle.exp (θ₀ + t)
  have hu0 : u 0 = u₀ := by simp [u, θ₀, Circle.exp_arg]
  have hu_cont : Continuous u := Circle.exp.continuous.comp (continuous_const.add continuous_id)
  obtain ⟨δ, hδ, hIoo⟩ := Metric.mem_nhds_iff.mp
    (hu_cont.continuousAt.preimage_mem_nhds (hu0 ▸ e.open_baseSet.mem_nhds hu₀))
  let S : Set (ℂ × ℂⁿ) := ((Subtype.val : Circle → ℂ) '' e.baseSet) ×ˢ
    ((fun y : sphericalMilnorFiber f ρ ↦ y.1.1) '' Set.univ)
  let c : ℝ → ℂ × ℂⁿ := fun t ↦ ((u t : ℂ), y₀.1.1)
  have hc_smooth : ContDiff ℝ ∞ c := by
    have h1 : ContDiff ℝ ∞ (fun t : ℝ ↦ (u t : ℂ)) := by
      rw [show (fun t : ℝ ↦ (u t : ℂ)) =
        fun t : ℝ ↦ Complex.exp (((θ₀ + t : ℝ) : ℂ) * Complex.I) from
        funext fun t ↦ Circle.coe_exp (θ₀ + t)]
      exact Complex.contDiff_exp.comp
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.add contDiff_id)).mul contDiff_const)
    exact h1.prodMk contDiff_const
  have hc_maps : Set.MapsTo c (Metric.ball (0 : ℝ) δ) S := fun t ht ↦
    ⟨⟨u t, hIoo ht, rfl⟩, ⟨y₀, Set.mem_univ _, rfl⟩⟩
  let γ : ℝ → ℂⁿ := Ψ_inv ∘ c
  have hγ_diff : DifferentiableAt ℝ γ 0 :=
    (((hΨ_smooth (c 0) (hc_maps (Metric.mem_ball_self hδ))).differentiableWithinAt (by simp)).comp 0
      ((hc_smooth.differentiable (by simp)) 0).differentiableWithinAt hc_maps).differentiableAt
      (Metric.ball_mem_nhds 0 hδ)
  have hγ_on : ∀ t ∈ Metric.ball (0 : ℝ) δ, γ t ∈ sphericalComplement f ρ ∧
      f (γ t) / (‖f (γ t)‖ : ℂ) = Complex.exp (((θ₀ + t : ℝ) : ℂ) * Complex.I) := by
    intro t ht; have hut : u t ∈ e.baseSet := hIoo ht
    let qt := e.toOpenPartialHomeomorph.symm (u t, y₀)
    have hqt_tgt : (u t, y₀) ∈ e.target := by rw [e.target_eq]; exact ⟨hut, Set.mem_univ _⟩
    have hqt_proj : qt.proj = u t := ((e.proj_toFun qt (e.map_target hqt_tgt)).symm.trans
      (congrArg Prod.fst (e.toOpenPartialHomeomorph.right_inv hqt_tgt)))
    have hval' : γ t = qt.snd.1.1 := by
      rw [show γ t = _ from hΨ_eq (u t) hut y₀, sphericalTotalSpaceHomeomorph_apply]
    refine ⟨hval' ▸ qt.snd.1.2, ?_⟩
    have hcoe := congrArg (Subtype.val : Circle → ℂ) (qt.snd.2.trans hqt_proj)
    rw [coe_sphericalMilnorMap] at hcoe; rw [hval', hcoe, Circle.coe_exp (θ₀ + t)]
  have hγ0 : γ 0 = z₀ := by
    change Ψ_inv ((u 0 : ℂ), y₀.1.1) = z₀
    rw [hu0, hΨ_eq u₀ hu₀ y₀, show e.toOpenPartialHomeomorph.symm (u₀, y₀) = p₀ by
      rw [← hep₀]; exact e.left_inv hp₀_src]; simp [p₀]
  set v₀ := deriv γ 0; have hγ_deriv : HasDerivAt γ v₀ 0 := hγ_diff.hasDerivAt
  have hnorm_d0 : HasDerivAt (fun t ↦ ‖γ t‖ ^ 2) (2 * ⟪z₀, v₀⟫_ℝ) 0 := hγ0 ▸ hγ_deriv.norm_sq
  have hnorm_dz : HasDerivAt (fun t ↦ ‖γ t‖ ^ 2) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (ρ ^ 2)).congr_of_eventuallyEq <| by
      filter_upwards [Metric.ball_mem_nhds 0 hδ] with t ht
      rw [(mem_sphericalComplement_iff.mp (hγ_on t ht).1).1]
  have hzv₀ : ⟪z₀, v₀⟫_ℝ = 0 := by linarith [hnorm_d0.unique hnorm_dz]
  have harg_deriv1 : HasDerivAt (fun t ↦ f (γ t) / (‖f (γ t)‖ : ℂ))
      (Complex.I * (f z₀ / (‖f z₀‖ : ℂ)) *
        ((⟪milnorArgVector f z₀, v₀⟫_ℝ : ℂ) / ((‖f z₀‖ : ℂ) ^ 2))) 0 := by
    have hf_at := hasFDerivAt_div_norm_of_differentiableAt (hf z₀) hfz₀
    refine ((hγ0.symm ▸ hf_at).comp_hasDerivAt 0 hγ_deriv).congr_deriv ?_
    rw [hγ0]; change (Complex.I * (f z₀ / (‖f z₀‖ : ℂ)) / ((‖f z₀‖ : ℂ) ^ 2)) *
      (⟪milnorArgVector f z₀, v₀⟫_ℝ : ℂ) = _; ring
  have hexp_deriv : HasDerivAt (fun t : ℝ ↦ Complex.exp (((θ₀ + t : ℝ) : ℂ) * Complex.I))
      (Complex.I * (f z₀ / (‖f z₀‖ : ℂ))) 0 := by
    have hexp := (show HasDerivAt (fun t : ℝ ↦ (((θ₀ + t : ℝ) : ℂ) * Complex.I)) Complex.I 0 by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add θ₀).ofReal_comp).mul_const Complex.I).cexp
    have hc0 : (Circle.exp θ₀ : ℂ) = (u₀ : ℂ) := congrArg Subtype.val (Circle.exp_arg u₀)
    rw [Circle.coe_exp, show u₀ = sphericalMilnorMap f ρ ⟨z₀, hz₀_mem⟩ from
      proj_comp_sphericalTotalSpaceHomeomorph_symm ρ ⟨z₀, hz₀_mem⟩, coe_sphericalMilnorMap] at hc0
    rw [show Complex.exp (((θ₀ + (0 : ℝ) : ℝ) : ℂ) * Complex.I) = f z₀ / (‖f z₀‖ : ℂ) by
      simpa using hc0, mul_comm] at hexp; exact hexp
  have harg_deriv2 := hexp_deriv.congr_of_eventuallyEq <| by
    filter_upwards [Metric.ball_mem_nhds 0 hδ] with t ht using (hγ_on t ht).2
  have hunit_ne : Complex.I * (f z₀ / (‖f z₀‖ : ℂ)) ≠ 0 := mul_ne_zero Complex.I_ne_zero
    (div_ne_zero hfz₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hfz₀)))
  have hquot_one : ((⟪milnorArgVector f z₀, v₀⟫_ℝ : ℂ) / ((‖f z₀‖ : ℂ) ^ 2)) = 1 :=
    mul_left_cancel₀ hunit_ne ((harg_deriv1.unique harg_deriv2).trans (mul_one _).symm)
  have hnorm_sq_ne : ((‖f z₀‖ : ℂ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hfz₀))
  have hinner_eq : ⟪milnorArgVector f z₀, v₀⟫_ℝ = ‖f z₀‖ ^ 2 :=
    Complex.ofReal_injective (by simpa using (div_eq_iff hnorm_sq_ne).mp hquot_one)
  rw [← hlam, real_inner_smul_left, hzv₀, mul_zero] at hinner_eq
  exact (sq_pos_of_pos (norm_pos_iff.mpr hfz₀)).ne' hinner_eq.symm
/-- If $f$ is real-differentiable with $f(0) = 0$ and satisfies `SatisfiesStrongMilnorCondition f`,
then $M_{\arg f}$ is disjoint from a neighborhood of the origin. -/
theorem SatisfiesStrongMilnorCondition.exists_nhds_disjoint_milnorSetArg
    {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ} (hf : Differentiable ℝ f) (hf0 : f 0 = 0)
    (hstrong : SatisfiesStrongMilnorCondition f) :
    ∃ U ∈ 𝓝 (0 : EuclideanSpace ℂ (Fin (n + 1))), U ∩ milnorSetArg f = ∅ := by
  obtain ⟨ρ₀, hρ₀, hbundle⟩ := hstrong
  refine ⟨Metric.ball 0 ρ₀, Metric.ball_mem_nhds 0 hρ₀, ?_⟩; ext z
  simp only [Set.mem_inter_iff, Metric.mem_ball, dist_zero_right, Set.mem_empty_iff_false,
    iff_false, not_and]; intro hz_lt hmem
  have hρ_pos : 0 < ‖z‖ := norm_pos_iff.mpr fun h0 ↦ hmem.1 (h0 ▸ hf0)
  have hdisj := disjoint_milnorSetArg_of_isSmoothSphericalMilnorBundle hf
    (hbundle ‖z‖ ⟨hρ_pos, hz_lt.le⟩)
  have hz_in : z ∈ Metric.sphere 0 ‖z‖ ∩ milnorSetArg f := ⟨mem_sphere_zero_iff_norm.mpr rfl, hmem⟩
  rw [hdisj] at hz_in; exact hz_in
end SmoothFlowAndNecessity
/-! ### 5. Tangential Gram determinant and the Smooth Ehresmann--Milnor Theorem -/
section EhresmannMilnor
variable {n : ℕ}
local notation "ℂⁿ" => EuclideanSpace ℂ (Fin (n + 1))
private noncomputable def gradComp (π : ℂ →L[ℝ] ℝ) (f : ℂⁿ → ℂ) (z : ℂⁿ) : ℂⁿ :=
  WithLp.toLp 2 fun j ↦ (π (fderiv ℝ f z (EuclideanSpace.single j 1)) : ℂ) +
    (π (fderiv ℝ f z (EuclideanSpace.single j Complex.I)) : ℂ) * Complex.I
private lemma inner_gradComp (π : ℂ →L[ℝ] ℝ) (f : ℂⁿ → ℂ) (z h : ℂⁿ) :
    ⟪gradComp π f z, h⟫_ℝ = π (fderiv ℝ f z h) := by
  conv_rhs => rw [euclidean_eq_sum_re_im_single h]
  rw [PiLp.inner_apply, map_sum, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(fderiv ℝ f z).map_add, (fderiv ℝ f z).map_smul, (fderiv ℝ f z).map_smul,
    π.map_add, π.map_smul, π.map_smul, Complex.inner, gradComp]
  change (h j * conj ((π (fderiv ℝ f z (EuclideanSpace.single j 1)) : ℂ) +
    (π (fderiv ℝ f z (EuclideanSpace.single j Complex.I)) : ℂ) * Complex.I)).re = _
  simp [Complex.mul_re]
private lemma contDiff_gradComp (π : ℂ →L[ℝ] ℝ) {f : ℂⁿ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (gradComp π f) := by
  have hfd : ∀ v, ContDiff ℝ ∞ (fun z ↦ fderiv ℝ f z v) := fun v ↦
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) ↦ ℂ)).symm.contDiff.comp
    (contDiff_pi.mpr fun j ↦
      (Complex.ofRealCLM.contDiff.comp (π.contDiff.comp (hfd _))).add
        ((Complex.ofRealCLM.contDiff.comp (π.contDiff.comp (hfd _))).mul contDiff_const))
private noncomputable def tangGradComp (π : ℂ →L[ℝ] ℝ) (f : ℂⁿ → ℂ) (z : ℂⁿ) : ℂⁿ :=
  ‖z‖ ^ 2 • gradComp π f z - ⟪z, gradComp π f z⟫_ℝ • z
private noncomputable def tangGramDet (f : ℂⁿ → ℂ) (z : ℂⁿ) : ℝ :=
  ‖tangGradComp Complex.reCLM f z‖ ^ 2 * ‖tangGradComp Complex.imCLM f z‖ ^ 2 -
    ⟪tangGradComp Complex.reCLM f z, tangGradComp Complex.imCLM f z⟫_ℝ ^ 2
private noncomputable def tangArgVec (f : ℂⁿ → ℂ) (z : ℂⁿ) : ℂⁿ :=
  (f z).re • tangGradComp Complex.imCLM f z - (f z).im • tangGradComp Complex.reCLM f z
private lemma inner_self_tangGradComp (π : ℂ →L[ℝ] ℝ) (f : ℂⁿ → ℂ) (z : ℂⁿ) :
    ⟪z, tangGradComp π f z⟫_ℝ = 0 := by
  simp only [tangGradComp, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
private lemma inner_tangGradComp_of_ortho (π : ℂ →L[ℝ] ℝ) (f : ℂⁿ → ℂ) {z w : ℂⁿ}
    (hw : ⟪z, w⟫_ℝ = 0) : ⟪tangGradComp π f z, w⟫_ℝ = ‖z‖ ^ 2 * π (fderiv ℝ f z w) := by
  simp [tangGradComp, inner_sub_left, real_inner_smul_left, inner_gradComp, hw]
private lemma milnorArgVector_eq_re_im_grad (f : ℂⁿ → ℂ) (z : ℂⁿ) :
    milnorArgVector f z =
      (f z).re • gradComp Complex.imCLM f z - (f z).im • gradComp Complex.reCLM f z := by
  refine ext_inner_right ℝ fun h ↦ ?_
  rw [inner_milnorArgVector_eq, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    inner_gradComp, inner_gradComp]
  change _ = (f z).re * (fderiv ℝ f z h).im - (f z).im * (fderiv ℝ f z h).re
  rw [Complex.mul_im, Complex.conj_re, Complex.conj_im, neg_mul, sub_eq_add_neg]
private lemma mem_orthogonal_span_singleton_iff {z w : ℂⁿ} : w ∈ (ℝ ∙ z)ᗮ ↔ ⟪z, w⟫_ℝ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right
private lemma tangGramDet_nonneg (f : ℂⁿ → ℂ) (z : ℂⁿ) : 0 ≤ tangGramDet f z := by
  rw [tangGramDet, sub_nonneg]
  have hcs := abs_real_inner_le_norm (tangGradComp Complex.reCLM f z)
    (tangGradComp Complex.imCLM f z)
  have hnn := mul_nonneg (norm_nonneg (tangGradComp Complex.reCLM f z))
    (norm_nonneg (tangGradComp Complex.imCLM f z))
  simpa [mul_pow] using sq_le_sq.mpr (hcs.trans_eq (abs_of_nonneg hnn).symm)
private noncomputable def cramerTangVec (f : ℂⁿ → ℂ) (z : ℂⁿ) (ζ : ℂ) : ℂⁿ :=
  (tangGramDet f z)⁻¹ • ‖z‖ ^ 2 •
    ((‖tangGradComp Complex.imCLM f z‖ ^ 2 * ζ.re -
        ⟪tangGradComp Complex.reCLM f z, tangGradComp Complex.imCLM f z⟫_ℝ * ζ.im) •
      tangGradComp Complex.reCLM f z +
     (-⟪tangGradComp Complex.reCLM f z, tangGradComp Complex.imCLM f z⟫_ℝ * ζ.re +
        ‖tangGradComp Complex.reCLM f z‖ ^ 2 * ζ.im) • tangGradComp Complex.imCLM f z)
private lemma cramerTangVec_spec {f : ℂⁿ → ℂ} {z : ℂⁿ} (ζ : ℂ) :
    ⟪z, cramerTangVec f z ζ⟫_ℝ = 0 ∧
      (0 < tangGramDet f z → fderiv ℝ f z (cramerTangVec f z ζ) = ζ) := by
  refine ⟨by simp only [cramerTangVec, real_inner_smul_right, inner_add_right,
    inner_self_tangGradComp, mul_zero, add_zero], fun hz ↦ ?_⟩
  let g₁ := tangGradComp Complex.reCLM f z; let g₂ := tangGradComp Complex.imCLM f z
  let Δ := tangGramDet f z; have hΔ : Δ ≠ 0 := hz.ne'
  have hdef : Δ = ‖g₁‖ ^ 2 * ‖g₂‖ ^ 2 - ⟪g₁, g₂⟫_ℝ ^ 2 := rfl
  have hg1g1 : ‖z‖ ^ 2 * (fderiv ℝ f z g₁).re = ‖g₁‖ ^ 2 :=
    (inner_tangGradComp_of_ortho Complex.reCLM f (inner_self_tangGradComp ..)).symm.trans
      (real_inner_self_eq_norm_sq g₁)
  have hg1g2 : ‖z‖ ^ 2 * (fderiv ℝ f z g₂).re = ⟪g₁, g₂⟫_ℝ :=
    (inner_tangGradComp_of_ortho Complex.reCLM f (inner_self_tangGradComp ..)).symm
  have hg2g1 : ‖z‖ ^ 2 * (fderiv ℝ f z g₁).im = ⟪g₁, g₂⟫_ℝ :=
    (inner_tangGradComp_of_ortho Complex.imCLM f (inner_self_tangGradComp ..)).symm.trans
      (real_inner_comm g₁ g₂)
  have hg2g2 : ‖z‖ ^ 2 * (fderiv ℝ f z g₂).im = ‖g₂‖ ^ 2 :=
    (inner_tangGradComp_of_ortho Complex.imCLM f (inner_self_tangGradComp ..)).symm.trans
      (real_inner_self_eq_norm_sq g₂)
  apply Complex.ext
  · rw [show (fderiv ℝ f z (cramerTangVec f z ζ)).re = Δ⁻¹ *
      ((‖g₂‖ ^ 2 * ζ.re - ⟪g₁, g₂⟫_ℝ * ζ.im) * (‖z‖ ^ 2 * (fderiv ℝ f z g₁).re) +
        (-⟪g₁, g₂⟫_ℝ * ζ.re + ‖g₁‖ ^ 2 * ζ.im) * (‖z‖ ^ 2 * (fderiv ℝ f z g₂).re)) by
      simp only [cramerTangVec, g₁, g₂, Δ, map_smul, map_add, Complex.real_smul, Complex.add_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring,
      hg1g1, hg1g2]; field_simp [hΔ]; rw [hdef]; ring
  · rw [show (fderiv ℝ f z (cramerTangVec f z ζ)).im = Δ⁻¹ *
      ((‖g₂‖ ^ 2 * ζ.re - ⟪g₁, g₂⟫_ℝ * ζ.im) * (‖z‖ ^ 2 * (fderiv ℝ f z g₁).im) +
        (-⟪g₁, g₂⟫_ℝ * ζ.re + ‖g₁‖ ^ 2 * ζ.im) * (‖z‖ ^ 2 * (fderiv ℝ f z g₂).im)) by
      simp only [cramerTangVec, g₁, g₂, Δ, map_smul, map_add, Complex.real_smul, Complex.add_im,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; ring,
      hg2g1, hg2g2]; field_simp [hΔ]; rw [hdef]; ring
private lemma surjective_tang_fderiv_iff_tangGramDet_pos {f : ℂⁿ → ℂ} {z : ℂⁿ} (hz : z ≠ 0) :
    Function.Surjective ((fderiv ℝ f z).comp (ℝ ∙ z)ᗮ.subtypeL) ↔ 0 < tangGramDet f z := by
  have hz_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  let g₁ := tangGradComp Complex.reCLM f z; let g₂ := tangGradComp Complex.imCLM f z
  refine ⟨fun hsurj ↦ ?_, fun hdet ζ ↦ ⟨⟨cramerTangVec f z ζ,
    mem_orthogonal_span_singleton_iff.mpr (cramerTangVec_spec ζ).1⟩, (cramerTangVec_spec ζ).2 hdet⟩⟩
  by_contra hle; push Not at hle
  have hdet0 : tangGramDet f z = 0 := le_antisymm hle (tangGramDet_nonneg f z)
  have hg1_ne : g₁ ≠ 0 := fun hg1 ↦ by
    obtain ⟨⟨w, hw⟩, hw1⟩ := hsurj 1
    have h0 := inner_tangGradComp_of_ortho Complex.reCLM f (mem_orthogonal_span_singleton_iff.mp hw)
    have hc : fderiv ℝ f z w = 1 := hw1; change ⟪g₁, w⟫_ℝ = ‖z‖ ^ 2 * (fderiv ℝ f z w).re at h0
    rw [hg1, inner_zero_left, hc, Complex.one_re, mul_one] at h0; exact hz_pos.ne h0
  let v_perp := ‖g₁‖ ^ 2 • g₂ - ⟪g₁, g₂⟫_ℝ • g₁
  have hv_norm : ‖v_perp‖ ^ 2 = ‖g₁‖ ^ 2 * tangGramDet f z := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [v_perp, tangGramDet, g₁, g₂, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm g₂ g₁]; ring
  rw [hdet0, mul_zero] at hv_norm
  have hv0 : v_perp = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hv_norm)
  obtain ⟨⟨w, hw⟩, hwi⟩ := hsurj Complex.I; have hc : fderiv ℝ f z w = Complex.I := hwi
  have hw_orth := mem_orthogonal_span_singleton_iff.mp hw
  have h1 : ⟪g₁, w⟫_ℝ = 0 := by
    simpa [g₁, hc] using inner_tangGradComp_of_ortho Complex.reCLM f hw_orth
  have h2 : ⟪g₂, w⟫_ℝ = ‖z‖ ^ 2 := by
    simpa [g₂, hc] using inner_tangGradComp_of_ortho Complex.imCLM f hw_orth
  have h0 : ⟪v_perp, w⟫_ℝ = 0 := by rw [hv0, inner_zero_left]
  simp only [v_perp, inner_sub_left, real_inner_smul_left, h1, h2, mul_zero, sub_zero] at h0
  exact (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hg1_ne)) hz_pos).ne' h0
private lemma tangArgVec_eq (f : ℂⁿ → ℂ) (z : ℂⁿ) :
    tangArgVec f z = ‖z‖ ^ 2 • milnorArgVector f z - ⟪z, milnorArgVector f z⟫_ℝ • z := by
  rw [tangArgVec, tangGradComp, tangGradComp, milnorArgVector_eq_re_im_grad]
  simp only [smul_sub, sub_smul, inner_sub_right, real_inner_smul_right, smul_smul]; module
private lemma inner_self_tangArgVec (f : ℂⁿ → ℂ) (z : ℂⁿ) : ⟪z, tangArgVec f z⟫_ℝ = 0 := by
  rw [tangArgVec_eq]
  simp only [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
private lemma inner_milnorArgVector_tangArgVec (f : ℂⁿ → ℂ) (z : ℂⁿ) :
    ‖z‖ ^ 2 * ⟪milnorArgVector f z, tangArgVec f z⟫_ℝ = ‖tangArgVec f z‖ ^ 2 := by
  have h : ⟪tangArgVec f z, tangArgVec f z⟫_ℝ =
      ⟪‖z‖ ^ 2 • milnorArgVector f z - ⟪z, milnorArgVector f z⟫_ℝ • z, tangArgVec f z⟫_ℝ :=
    congrArg (⟪·, tangArgVec f z⟫_ℝ) (tangArgVec_eq f z)
  rw [real_inner_self_eq_norm_sq, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    inner_self_tangArgVec, mul_zero, sub_zero] at h; exact h.symm
/-- **Smooth Ehresmann--Milnor Spherical Fibration Theorem**: link transversality and
$S_\rho \cap M_{\arg f} = \emptyset$ yield `IsSmoothSphericalMilnorBundle f ρ` for smooth $f$. -/
theorem isSmoothSphericalMilnorBundle_of_transverse_of_disjoint_milnorSetArg
    {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ} {ρ : ℝ} (hf : ContDiff ℝ ∞ f) (hρ : 0 < ρ)
    (htrans : ∀ z ∈ singularityLink f ρ,
      Function.Surjective ((fderiv ℝ f z).comp (ℝ ∙ z)ᗮ.subtypeL))
    (hdisj : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) ρ ∩ milnorSetArg f = ∅) :
    IsSmoothSphericalMilnorBundle f ρ := by
  have hnsq : ContDiff ℝ ∞ (fun z : ℂⁿ ↦ ‖z‖ ^ 2) := contDiff_norm_sq ℝ
  have hre_s : ContDiff ℝ ∞ (fun z ↦ (f z).re) := Complex.reCLM.contDiff.comp hf
  have him_s : ContDiff ℝ ∞ (fun z ↦ (f z).im) := Complex.imCLM.contDiff.comp hf
  have htg_s : ∀ π : ℂ →L[ℝ] ℝ, ContDiff ℝ ∞ (tangGradComp π f) := fun π ↦
    (hnsq.smul (contDiff_gradComp π hf)).sub
      ((contDiff_id.inner ℝ (contDiff_gradComp π hf)).smul contDiff_id)
  have hg1_s := htg_s Complex.reCLM; have hg2_s := htg_s Complex.imCLM
  have hΔ_s : ContDiff ℝ ∞ (tangGramDet f) :=
    ((hg1_s.norm_sq ℝ).mul (hg2_s.norm_sq ℝ)).sub ((hg1_s.inner ℝ hg2_s).pow 2)
  have hw_s : ContDiff ℝ ∞ (tangArgVec f) := (hre_s.smul hg2_s).sub (him_s.smul hg1_s)
  let U₁ := {z | 0 < tangGramDet f z}; let U₂ := {z | 0 < ‖tangArgVec f z‖ ^ 2}
  have hU₁_open : IsOpen U₁ := isOpen_lt continuous_const hΔ_s.continuous
  have hU₂_open : IsOpen U₂ := isOpen_lt continuous_const (hw_s.norm_sq ℝ).continuous
  let V₁ : ℂⁿ → ℂⁿ := fun z ↦ cramerTangVec f z (Complex.I * f z)
  have hV₁_s : ContDiffOn ℝ ∞ V₁ U₁ := by
    have hIre : ContDiff ℝ ∞ (fun z ↦ (Complex.I * f z).re) :=
      Complex.reCLM.contDiff.comp (contDiff_const.mul hf)
    have hIim : ContDiff ℝ ∞ (fun z ↦ (Complex.I * f z).im) :=
      Complex.imCLM.contDiff.comp (contDiff_const.mul hf)
    have hnum_s := hnsq.smul (((((hg2_s.norm_sq ℝ).mul hIre).sub
      ((hg1_s.inner ℝ hg2_s).mul hIim)).smul hg1_s).add
      (((((hg1_s.inner ℝ hg2_s).neg.mul hIre).add ((hg1_s.norm_sq ℝ).mul hIim))).smul hg2_s))
    exact (hΔ_s.contDiffOn.inv fun _ (hz : 0 < tangGramDet f _) ↦ hz.ne').smul hnum_s.contDiffOn
  let V₂ : ℂⁿ → ℂⁿ := fun z ↦ ((‖z‖ ^ 2 * ‖f z‖ ^ 2) * (‖tangArgVec f z‖ ^ 2)⁻¹) • tangArgVec f z
  have hV₂_s : ContDiffOn ℝ ∞ V₂ U₂ :=
    (((hnsq.mul (hf.norm_sq ℝ)).contDiffOn).mul
      (((hw_s.norm_sq ℝ).contDiffOn).inv fun _ (hz : 0 < ‖tangArgVec f _‖ ^ 2) ↦ hz.ne')).smul
      hw_s.contDiffOn
  have hV₁_orth : ∀ z, ⟪z, V₁ z⟫_ℝ = 0 := fun z ↦ (cramerTangVec_spec (Complex.I * f z)).1
  have hV₂_orth : ∀ z, ⟪z, V₂ z⟫_ℝ = 0 := fun z ↦ by
    simp only [V₂, real_inner_smul_right, inner_self_tangArgVec, mul_zero]
  have hV₁_zero : ∀ z, f z = 0 → V₁ z = 0 := fun z hfz ↦ by simp [V₁, cramerTangVec, hfz]
  have hV₂_zero : ∀ z, f z = 0 → V₂ z = 0 := fun z hfz ↦ by simp [V₂, hfz]
  have hV₁_arg : ∀ z ∈ U₁, ⟪milnorArgVector f z, V₁ z⟫_ℝ = ‖f z‖ ^ 2 := by
    intro z (hz : 0 < tangGramDet f z)
    have h2 : f z * conj (f z) = ((‖f z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [inner_milnorArgVector_eq, (cramerTangVec_spec (Complex.I * f z)).2 hz,
      show conj (f z) * (Complex.I * f z) = Complex.I * ((‖f z‖ ^ 2 : ℝ) : ℂ) by
        linear_combination Complex.I * h2, Complex.I_mul_im, Complex.ofReal_re]
  have hV₂_arg : ∀ z ∈ U₂, ⟪milnorArgVector f z, V₂ z⟫_ℝ = ‖f z‖ ^ 2 := by
    intro z (hz : 0 < ‖tangArgVec f z‖ ^ 2); dsimp only [V₂]; rw [real_inner_smul_right]
    rw [show (‖z‖ ^ 2 * ‖f z‖ ^ 2 * (‖tangArgVec f z‖ ^ 2)⁻¹) *
        ⟪milnorArgVector f z, tangArgVec f z⟫_ℝ =
      ‖f z‖ ^ 2 * (‖tangArgVec f z‖ ^ 2)⁻¹ * (‖z‖ ^ 2 * ⟪milnorArgVector f z, tangArgVec f z⟫_ℝ)
      by ring, inner_milnorArgVector_tangArgVec, inv_mul_cancel_right₀ hz.ne']
  have hK₁_cpt : IsCompact (singularityLink f ρ) := by
    rw [singularityLink_def, Set.inter_comm]
    exact (isCompact_sphere 0 ρ).inter_right (isClosed_singleton.preimage hf.continuous)
  have hK₁_U₁ : singularityLink f ρ ⊆ U₁ := fun z hz ↦
    (surjective_tang_fderiv_iff_tangGramDet_pos (fun h0 ↦
      hρ.ne (by simpa [h0] using (mem_singularityLink_iff.mp hz).2))).mp (htrans z hz)
  obtain ⟨χ₁, hχ₁_s, hχ₁_range, hK₁_int, _, hχ₁_tsupp⟩ :=
    hK₁_cpt.exists_contDiff_cutoff hU₁_open hK₁_U₁
  let W₀ := interior (χ₁ ⁻¹' {1}); let K₂ := Metric.sphere (0 : ℂⁿ) ρ \ W₀
  have hK₂_U₂ : K₂ ⊆ U₂ := fun z ⟨hz_sph, hz_notW₀⟩ ↦ by
    have hfz_ne : f z ≠ 0 := fun hfz0 ↦
      hz_notW₀ (hK₁_int (mem_singularityLink_iff.mpr ⟨hfz0, mem_sphere_zero_iff_norm.mp hz_sph⟩))
    have hz_pos : 0 < ‖z‖ ^ 2 := by rw [mem_sphere_zero_iff_norm.mp hz_sph]; positivity
    change 0 < ‖tangArgVec f z‖ ^ 2; by_contra hle; push Not at hle
    have hw0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
    rw [tangArgVec_eq, sub_eq_zero] at hw0
    have hlam : (⟪z, milnorArgVector f z⟫_ℝ / ‖z‖ ^ 2) • z = milnorArgVector f z := by
      rw [div_eq_inv_mul, mul_smul, ← hw0, inv_smul_smul₀ hz_pos.ne']
    have hmem : z ∈ Metric.sphere 0 ρ ∩ milnorSetArg f := ⟨hz_sph, hfz_ne, _, hlam⟩
    rw [hdisj] at hmem; exact hmem
  obtain ⟨χ₂, hχ₂_s, hχ₂_range, hK₂_int, _, hχ₂_tsupp⟩ :=
    ((isCompact_sphere 0 ρ).diff isOpen_interior).exists_contDiff_cutoff hU₂_open hK₂_U₂
  let U₃ := {z | 0 < χ₁ z + χ₂ z}
  have hU₃_open : IsOpen U₃ := isOpen_lt continuous_const (hχ₁_s.continuous.add hχ₂_s.continuous)
  have hS_U₃ : Metric.sphere 0 ρ ⊆ U₃ := fun z hz ↦ by
    change 0 < χ₁ z + χ₂ z; by_cases hzW : z ∈ W₀
    · linarith [show χ₁ z = 1 from interior_subset hzW, (hχ₂_range (Set.mem_range_self z)).1]
    · linarith [show χ₂ z = 1 from interior_subset (hK₂_int ⟨hz, hzW⟩),
        (hχ₁_range (Set.mem_range_self z)).1]
  obtain ⟨η, hη_s, _, hS_int, hη_cpt, hη_tsupp⟩ :=
    (isCompact_sphere 0 ρ).exists_contDiff_cutoff hU₃_open hS_U₃
  let W_sum := fun z ↦ χ₁ z • V₁ z + χ₂ z • V₂ z
  have hW_sum_s : ContDiff ℝ ∞ W_sum :=
    (hV₁_s.contDiff_smul_of_tsupport_subset hU₁_open hχ₁_s.contDiffOn hχ₁_tsupp).add
      (hV₂_s.contDiff_smul_of_tsupport_subset hU₂_open hχ₂_s.contDiffOn hχ₂_tsupp)
  let V := fun z ↦ η z • ((χ₁ z + χ₂ z)⁻¹ • W_sum z)
  have hV_s : ContDiff ℝ ∞ V :=
    ((((hχ₁_s.add hχ₂_s).contDiffOn).inv fun _ (hz : 0 < χ₁ _ + χ₂ _) ↦ hz.ne').smul
      hW_sum_s.contDiffOn).contDiff_smul_of_tsupport_subset hU₃_open hη_s.contDiffOn hη_tsupp
  have hV_orth : ∀ z, ⟪z, V z⟫_ℝ = 0 := fun z ↦ by
    simp [V, W_sum, real_inner_smul_right, inner_add_right, hV₁_orth, hV₂_orth]
  have hV_zero_f : ∀ z, f z = 0 → V z = 0 := fun z hfz ↦ by
    simp [V, W_sum, hV₁_zero z hfz, hV₂_zero z hfz]
  have hV_arg_sphere : ∀ z ∈ Metric.sphere 0 ρ, ⟪milnorArgVector f z, V z⟫_ℝ = ‖f z‖ ^ 2 := by
    intro z hz
    have hη1 : η z = 1 := interior_subset (hS_int hz)
    have hsum_pos : 0 < χ₁ z + χ₂ z := hS_U₃ hz
    have ht1 : χ₁ z * ⟪milnorArgVector f z, V₁ z⟫_ℝ = χ₁ z * ‖f z‖ ^ 2 := by
      by_cases h0 : χ₁ z = 0; · simp [h0]
      · rw [hV₁_arg z (hχ₁_tsupp (subset_tsupport χ₁ h0))]
    have ht2 : χ₂ z * ⟪milnorArgVector f z, V₂ z⟫_ℝ = χ₂ z * ‖f z‖ ^ 2 := by
      by_cases h0 : χ₂ z = 0; · simp [h0]
      · rw [hV₂_arg z (hχ₂_tsupp (subset_tsupport χ₂ h0))]
    simp only [V, W_sum, hη1, one_smul, real_inner_smul_right, inner_add_right, ht1, ht2]
    field_simp [hsum_pos.ne']
  have hv_mdiff_top : ContMDiff 𝓘(ℝ, ℂⁿ) (𝓘(ℝ, ℂⁿ)).tangent ∞
      (fun x ↦ (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, ℂⁿ) ℂⁿ)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr hV_s
  have hv_mdiff_one : ContMDiff 𝓘(ℝ, ℂⁿ) (𝓘(ℝ, ℂⁿ)).tangent 1
      (fun x ↦ (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, ℂⁿ) ℂⁿ)) := hv_mdiff_top.of_le (by simp)
  have hcomplete : TauCeti.IsCompleteVectorField (I := 𝓘(ℝ, ℂⁿ)) V :=
    TauCeti.isCompleteVectorField_of_isCompact_of_eq_zero_off hv_mdiff_one hη_cpt fun z hz ↦ by
      simp [V, image_eq_zero_of_notMem_tsupport hz]; rfl
  let Φ := TauCeti.flowOf (I := 𝓘(ℝ, ℂⁿ)) V
  have hΦ_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℂⁿ ↦ Φ p.1 p.2) := by
    rw [contDiff_iff_contDiffAt]; intro p; exact contMDiffAt_iff_contDiffAt.mp <|
      TauCeti.contMDiffAt_flowOf_comp (I := 𝓘(ℝ, ℂⁿ)) (J := 𝓘(ℝ, ℝ × ℂⁿ)) (n := (⊤ : ℕ∞)) (by simp)
        hv_mdiff_top (contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst)
        (contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd) (hcomplete.mem_flowDomain p.1 p.2)
  have hΦ_zero : ∀ z, Φ 0 z = z := TauCeti.flowOf_zero V
  have hΦ_add : ∀ s t z, Φ (s + t) z = Φ s (Φ t z) := fun s t z ↦ by
    have h := (TauCeti.flowOf_add hv_mdiff_one (hcomplete.mem_flowDomain t z)
      (hcomplete.mem_flowDomain s (Φ t z))).2
    rw [add_comm t s] at h; exact h.symm
  have hΦ_deriv : ∀ z t, HasDerivAt (fun s ↦ Φ s z) (V (Φ t z)) t := fun z t ↦ by
    have hdom : {s | (s, z) ∈ TauCeti.flowDomain (I := 𝓘(ℝ, ℂⁿ)) V} ∈ 𝓝 t :=
      Filter.univ_mem' fun s ↦ hcomplete.mem_flowDomain s z
    simpa [mfld_simps] using ((TauCeti.isMIntegralCurveOn_flowOf hv_mdiff_one z).isMIntegralCurveAt
      hdom).eventually_hasDerivAt.self_of_nhds
  have hΦ_norm : ∀ t z, ‖Φ t z‖ = ‖z‖ := fun t z ↦ by
    have hd : ∀ s, HasDerivAt (fun τ ↦ ‖Φ τ z‖ ^ 2) 0 s := fun s ↦ by
      have h1 := (hΦ_deriv z s).norm_sq; rw [hV_orth (Φ s z), mul_zero] at h1; exact h1
    have hsq := is_const_of_deriv_eq_zero (fun τ ↦ (hd τ).differentiableAt)
      (fun τ ↦ (hd τ).deriv) t 0
    rw [hΦ_zero] at hsq; exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hΦ_fix : ∀ t z, f z = 0 → Φ t z = z := fun t z hfz ↦
    TauCeti.flowOf_eq_of_isMIntegralCurve hv_mdiff_one
      (fun s ↦ (hV_zero_f z hfz ▸ hasDerivAt_const s z).hasFDerivAt.hasMFDerivAt) t
  have hΦ_mem : ∀ t {z}, z ∈ sphericalComplement f ρ → Φ t z ∈ sphericalComplement f ρ := by
    intro t z hz; rw [mem_sphericalComplement_iff] at hz ⊢
    refine ⟨by rw [hΦ_norm, hz.1], fun hfz0 ↦ ?_⟩
    have hback := hΦ_fix (-t) (Φ t z) hfz0
    rw [← hΦ_add, neg_add_cancel, hΦ_zero] at hback; exact hz.2 (hback ▸ hfz0)
  have hΦ_rot : ∀ t (z : sphericalComplement f ρ),
      sphericalMilnorMap f ρ ⟨Φ t z.1, hΦ_mem t z.2⟩ =
        Circle.exp t * sphericalMilnorMap f ρ z := by
    intro t z
    let q : ℝ → ℂ := fun s ↦
      Complex.exp (-(s : ℂ) * Complex.I) * (f (Φ s z.1) / (‖f (Φ s z.1)‖ : ℂ))
    have hq_deriv : ∀ s, HasDerivAt q 0 s := fun s ↦ by
      have hws := mem_sphericalComplement_iff.mp (hΦ_mem s z.2)
      have hf_at := hasFDerivAt_div_norm_of_differentiableAt
        (hf.differentiable (by simp) (Φ s z.1)) hws.2
      have hdiv_d : HasDerivAt (fun τ ↦ f (Φ τ z.1) / (‖f (Φ τ z.1)‖ : ℂ))
          (Complex.I * (f (Φ s z.1) / (‖f (Φ s z.1)‖ : ℂ))) s := by
        refine (hf_at.comp_hasDerivAt s (hΦ_deriv z.1 s)).congr_deriv ?_
        change (Complex.I * (f (Φ s z.1) / (‖f (Φ s z.1)‖ : ℂ)) / ((‖f (Φ s z.1)‖ : ℂ) ^ 2)) *
          (⟪milnorArgVector f (Φ s z.1), V (Φ s z.1)⟫_ℝ : ℂ) = _
        rw [hV_arg_sphere (Φ s z.1) (mem_sphere_zero_iff_norm.mpr hws.1)]
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hws.2)]
      have hexp_d : HasDerivAt (fun τ : ℝ ↦ Complex.exp (-(τ : ℂ) * Complex.I))
          (-Complex.I * Complex.exp (-(s : ℂ) * Complex.I)) s := by
        simpa [mul_comm] using (show HasDerivAt (fun τ : ℝ ↦ -(τ : ℂ) * Complex.I) (-Complex.I) s
          by simpa using (((hasDerivAt_id s).ofReal_comp).neg).mul_const Complex.I).cexp
      exact (hexp_d.mul hdiv_d).congr_deriv (by ring)
    have hq_eq : q t = f z.1 / (‖f z.1‖ : ℂ) :=
      (is_const_of_deriv_eq_zero (fun s ↦ (hq_deriv s).differentiableAt)
        (fun s ↦ (hq_deriv s).deriv) t 0).trans (by simp [q, hΦ_zero])
    apply Circle.ext
    rw [coe_sphericalMilnorMap, Circle.coe_mul, Circle.coe_exp, coe_sphericalMilnorMap, ← hq_eq]
    dsimp only [q]; rw [← mul_assoc, ← Complex.exp_add]
    rw [show (t : ℂ) * Complex.I + -(t : ℂ) * Complex.I = 0 by ring, Complex.exp_zero, one_mul]
  exact isSmoothSphericalMilnorBundle_of_smooth_flow hf hΦ_smooth hΦ_zero hΦ_add hΦ_mem hΦ_rot
end EhresmannMilnor
/-! ### 6. Semialgebraic sphere-transversality lemma and the Strong Milnor Criterion -/
section SemialgebraicTransversalityAndCriterion
variable {n : ℕ}
local notation "ℂⁿ" => EuclideanSpace ℂ (Fin (n + 1))
private lemma ker_subset_orthogonal_of_surjective_of_not_surjective_comp {z v : ℂⁿ}
    {L : ℂⁿ →L[ℝ] ℂ} (hsurj : Function.Surjective L)
    (hnotsurj : ¬ Function.Surjective (L.comp (ℝ ∙ z)ᗮ.subtypeL))
    (hv : L v = 0) : ⟪z, v⟫_ℝ = 0 := by
  by_contra hzv; refine hnotsurj fun w ↦ ?_
  obtain ⟨x, rfl⟩ := hsurj w; let y := x - (⟪z, x⟫_ℝ / ⟪z, v⟫_ℝ) • v
  have hy_orth : ⟪z, y⟫_ℝ = 0 := by
    simp only [y, inner_sub_right, real_inner_smul_right]; field_simp [hzv]; ring
  exact ⟨⟨y, mem_orthogonal_span_singleton_iff.mpr hy_orth⟩, by change L y = L x; simp [y, hv]⟩
/-- **Milnor's Semialgebraic Sphere-Transversality Lemma**: for $C^1$ real-semialgebraic $f$ with
`IsPuncturedWeaklyIsolatedRealSingularity f`, small spheres meet $f^{-1}(0)$ transversely. -/
theorem eventually_transverse_singularityLink_of_semialgebraic
    {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ} (hf_diff : ContDiff ℝ 1 f)
    (hf_sa : TauCeti.IsSemialgebraicMap (realCoordMap f))
    (hiso : IsPuncturedWeaklyIsolatedRealSingularity f) :
    ∃ ρ₁ > 0, ∀ ρ ∈ Set.Ioc 0 ρ₁, ∀ z ∈ singularityLink f ρ,
      Function.Surjective ((fderiv ℝ f z).comp (ℝ ∙ z)ᗮ.subtypeL) := by
  let ι := Fin (n + 1) ⊕ Fin (n + 1)
  let Φ_coord : ℂⁿ ≃L[ℝ] (ι → ℝ) := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (n + 1) ↦ ℂ).trans
    (TauCeti.complexToRealPi (Fin (n + 1)))
  have hΦ_symm : ∀ a : ι → ℝ,
      Φ_coord.symm a = WithLp.toLp 2 ((TauCeti.complexToRealPi (Fin (n + 1))).symm a) := fun _ ↦ rfl
  have hΦ_inner : ∀ a b : ι → ℝ, ⟪Φ_coord.symm a, Φ_coord.symm b⟫_ℝ = ∑ k : ι, a k * b k := by
    intro a b; rw [PiLp.inner_apply, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.inner, hΦ_symm, hΦ_symm]
    change (((TauCeti.complexToRealPi (Fin (n + 1))).symm b j) *
      conj ((TauCeti.complexToRealPi (Fin (n + 1))).symm a j)).re = _
    simp only [TauCeti.complexToRealPi_symm_apply, map_add, map_mul, Complex.conj_ofReal,
      Complex.conj_I, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re,
      Complex.neg_im]; ring
  have hΦ_single : ∀ k : ι, Φ_coord.symm (Pi.single k 1) =
      Sum.elim (fun j ↦ EuclideanSpace.single j (1 : ℂ))
        (fun j ↦ EuclideanSpace.single j Complex.I) k := fun k ↦ by
    ext m; rw [hΦ_symm]
    rcases k with j | j <;> rcases eq_or_ne m j with rfl | hmj
    · simp [TauCeti.complexToRealPi_symm_apply]
    · simp [TauCeti.complexToRealPi_symm_apply, Pi.single_eq_of_ne (Sum.inl_injective.ne hmj), hmj]
    · simp [TauCeti.complexToRealPi_symm_apply]
    · simp [TauCeti.complexToRealPi_symm_apply, Pi.single_eq_of_ne (Sum.inr_injective.ne hmj), hmj]
  have hf_d : Differentiable ℝ f := hf_diff.differentiable one_ne_zero
  have hsum_sa : ∀ {s : Finset ι} (g : ι → (ι → ℝ) → (Unit → ℝ)),
      (∀ k ∈ s, TauCeti.IsSemialgebraicMap (g k)) →
      TauCeti.IsSemialgebraicMap (fun a u ↦ ∑ k ∈ s, g k a u) := by
    intro s g hg; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hks ih =>
      convert (hg k (Finset.mem_insert_self k s)).add
        (ih fun m hm ↦ hg m (Finset.mem_insert_of_mem hm)) using 1
      ext a u; simp [Finset.sum_insert hks]
  have hinner_sa : ∀ {F₁ F₂ : ℂⁿ → ℂⁿ},
      (∀ k : ι, TauCeti.IsSemialgebraicMap (fun (a : ι → ℝ) (_ : Unit) ↦
        Φ_coord (F₁ (Φ_coord.symm a)) k)) →
      (∀ k : ι, TauCeti.IsSemialgebraicMap (fun (a : ι → ℝ) (_ : Unit) ↦
        Φ_coord (F₂ (Φ_coord.symm a)) k)) →
      TauCeti.IsSemialgebraicMap (fun (a : ι → ℝ) (_ : Unit) ↦
        ⟪F₁ (Φ_coord.symm a), F₂ (Φ_coord.symm a)⟫_ℝ) := fun {F₁ F₂} h1 h2 ↦ by
    convert hsum_sa (s := Finset.univ)
      (fun k a _ ↦ Φ_coord (F₁ (Φ_coord.symm a)) k * Φ_coord (F₂ (Φ_coord.symm a)) k)
      (fun k _ ↦ (h1 k).mul (h2 k)) using 1
    ext a _; simpa using hΦ_inner (Φ_coord (F₁ (Φ_coord.symm a))) (Φ_coord (F₂ (Φ_coord.symm a)))
  have hid_sa : ∀ k : ι, TauCeti.IsSemialgebraicMap
      (fun (a : ι → ℝ) (_ : Unit) ↦ Φ_coord (Φ_coord.symm a) k) := fun k ↦ by
    convert TauCeti.isSemialgebraicMap_eval (fun _ : Unit ↦ MvPolynomial.X k) using 1; ext; simp
  have hnsq_sa : TauCeti.IsSemialgebraicMap
      (fun (a : ι → ℝ) (_ : Unit) ↦ ‖Φ_coord.symm a‖ ^ 2) := by
    convert hinner_sa (F₁ := id) (F₂ := id) hid_sa hid_sa using 1
    ext a _; exact (real_inner_self_eq_norm_sq _).symm
  have htg_sa : ∀ (π : ℂ →L[ℝ] ℝ),
      TauCeti.IsSemialgebraicMap (fun (a : ι → ℝ) (_ : Unit) ↦ π (f (Φ_coord.symm a))) →
      ∀ k : ι, TauCeti.IsSemialgebraicMap
        (fun (a : ι → ℝ) (_ : Unit) ↦ Φ_coord (tangGradComp π f (Φ_coord.symm a)) k) := by
    intro π hπ_sa
    have hπ_diff := π.differentiable.comp (hf_d.comp Φ_coord.symm.differentiable)
    have hgr_sa : ∀ k : ι, TauCeti.IsSemialgebraicMap
        (fun (a : ι → ℝ) (_ : Unit) ↦ Φ_coord (gradComp π f (Φ_coord.symm a)) k) := fun k ↦ by
      convert TauCeti.isSemialgebraicOn_univ.mp (TauCeti.IsSemialgebraicOn.fderiv_apply
        (TauCeti.isSemialgebraicOn_univ.mpr hπ_sa) isOpen_univ hπ_diff.differentiableOn
        (Pi.single k 1)) using 1; ext a _
      have hfd : fderiv ℝ (fun b : ι → ℝ ↦ π (f (Φ_coord.symm b))) a =
          π.comp ((fderiv ℝ f (Φ_coord.symm a)).comp Φ_coord.symm.toContinuousLinearMap) :=
        ((π.hasFDerivAt.comp (Φ_coord.symm a) (hf_d (Φ_coord.symm a)).hasFDerivAt).comp a
          Φ_coord.symm.hasFDerivAt).fderiv
      rw [hfd]; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hΦ_single]
      rw [show Φ_coord (gradComp π f (Φ_coord.symm a)) =
        TauCeti.complexToRealPi (Fin (n + 1)) (gradComp π f (Φ_coord.symm a)).ofLp from rfl,
        TauCeti.complexToRealPi_apply]; rcases k with j | j <;> simp [gradComp]
    exact fun k ↦ by
      convert (hnsq_sa.mul (hgr_sa k)).sub
        ((hinner_sa (F₁ := id) (F₂ := gradComp π f) hid_sa hgr_sa).mul (hid_sa k)) using 1
      ext a _; simp [tangGradComp]
  obtain ⟨hu_sa, hv_sa⟩ := isSemialgebraicMap_realCoordMap_iff.mp hf_sa
  have hg1_sa := htg_sa Complex.reCLM hu_sa; have hg2_sa := htg_sa Complex.imCLM hv_sa
  have hΔ_sa : TauCeti.IsSemialgebraicMap
      (fun (a : ι → ℝ) (_ : Unit) ↦ tangGramDet f (Φ_coord.symm a)) := by
    have hnsq_of : ∀ {G : ℂⁿ → ℂⁿ}, (∀ k : ι, TauCeti.IsSemialgebraicMap
        (fun (a : ι → ℝ) (_ : Unit) ↦ Φ_coord (G (Φ_coord.symm a)) k)) →
        TauCeti.IsSemialgebraicMap (fun (a : ι → ℝ) (_ : Unit) ↦ ‖G (Φ_coord.symm a)‖ ^ 2) :=
      fun hG ↦ by
        convert hinner_sa hG hG using 1; ext a _; exact (real_inner_self_eq_norm_sq _).symm
    have hg1g2 := hinner_sa hg1_sa hg2_sa
    convert ((hnsq_of hg1_sa).mul (hnsq_of hg2_sa)).sub (hg1g2.mul hg1g2) using 1
    ext a _; simp [tangGramDet, sq]
  let B_R : Set (ι → ℝ) := ({0} : Set (ι → ℝ))ᶜ ∩
    ((fun (a : ι → ℝ) (_ : Unit) ↦ (f (Φ_coord.symm a)).re) ⁻¹' {0}) ∩
    ((fun (a : ι → ℝ) (_ : Unit) ↦ (f (Φ_coord.symm a)).im) ⁻¹' {0}) ∩
    ((fun (a : ι → ℝ) (_ : Unit) ↦ tangGramDet f (Φ_coord.symm a)) ⁻¹' {0})
  have hB_sa : TauCeti.IsSemialgebraic B_R := by
    have h0u := TauCeti.isSemialgebraic_singleton (0 : Unit → ℝ)
    exact (((TauCeti.isSemialgebraic_singleton (0 : ι → ℝ)).compl.inter
      (hu_sa.isSemialgebraic_preimage h0u)).inter
      (hv_sa.isSemialgebraic_preimage h0u)).inter (hΔ_sa.isSemialgebraic_preimage h0u)
  have hunit_zero : ∀ {x : ℝ}, (fun _ : Unit ↦ x) = 0 ↔ x = 0 :=
    ⟨fun h ↦ congrFun h (), fun h ↦ funext fun _ ↦ h⟩
  have hmem_B_R : ∀ a : ι → ℝ, a ∈ B_R ↔ Φ_coord.symm a ≠ 0 ∧ f (Φ_coord.symm a) = 0 ∧
      ¬ Function.Surjective
        ((fderiv ℝ f (Φ_coord.symm a)).comp (ℝ ∙ Φ_coord.symm a)ᗮ.subtypeL) := fun a ↦ by
    have ha_ne : a ≠ 0 ↔ Φ_coord.symm a ≠ 0 :=
      ⟨fun h h0 ↦ h (by simpa using congrArg Φ_coord h0), fun h h0 ↦ h (by rw [h0, map_zero])⟩
    have hf_z : ((f (Φ_coord.symm a)).re = 0 ∧ (f (Φ_coord.symm a)).im = 0) ↔
        f (Φ_coord.symm a) = 0 := ⟨fun ⟨hr, hi⟩ ↦ Complex.ext hr hi, fun h ↦ by simp [h]⟩
    simp only [B_R, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_preimage,
      hunit_zero, ha_ne]
    refine ⟨fun ⟨⟨⟨hne, hu0⟩, hv0⟩, hΔ0⟩ ↦ ⟨hne, hf_z.mp ⟨hu0, hv0⟩, ?_⟩,
      fun ⟨hne, hfz0, hnotsurj⟩ ↦ ?_⟩
    · rw [surjective_tang_fderiv_iff_tangGramDet_pos hne, hΔ0]; exact lt_irrefl 0
    · obtain ⟨hu0, hv0⟩ := hf_z.mpr hfz0
      rw [surjective_tang_fderiv_iff_tangGramDet_pos hne, not_lt] at hnotsurj
      exact ⟨⟨⟨hne, hu0⟩, hv0⟩, le_antisymm hnotsurj (tangGramDet_nonneg f _)⟩
  by_contra! hbad
  have h0_cl_E : (0 : ℂⁿ) ∈ closure (Φ_coord.symm '' B_R) := by
    rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨ρ, ⟨hρ_pos, hρ_le⟩, z, hz_link, hnotsurj⟩ := hbad (ε / 2) (half_pos hε)
    obtain ⟨hfz0, hz_norm⟩ := mem_singularityLink_iff.mp hz_link
    have hz_ne : z ≠ 0 := fun h0 ↦ hρ_pos.ne (by simpa [h0] using hz_norm)
    have ha_mem : Φ_coord z ∈ B_R := (hmem_B_R _).mpr <| by
      rw [Φ_coord.symm_apply_apply]; exact ⟨hz_ne, hfz0, hnotsurj⟩
    exact ⟨z, ⟨Φ_coord z, ha_mem, Φ_coord.symm_apply_apply z⟩,
      by rw [dist_zero_left, hz_norm]; linarith⟩
  have h0_cl : (0 : ι → ℝ) ∈ closure B_R \ B_R := by
    have hsub := image_closure_subset_closure_image Φ_coord.continuous (s := Φ_coord.symm '' B_R)
    refine ⟨closure_mono (by rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩; simpa using ha)
      (hsub ⟨0, h0_cl_E, map_zero Φ_coord⟩), fun h0 ↦ (hmem_B_R 0).mp h0 |>.1 (map_zero _)⟩
  let _ := FirstOrder.Ring.compatibleRingOfRing ℝ
  let _ := FirstOrder.Language.orderStructure ℝ
  let L_ord := FirstOrder.Language.ring.sum FirstOrder.Language.order
  have _ : L_ord.IsOMinimal ℝ := FirstOrder.Language.isOMinimal_real_orderedRing
  obtain ⟨δ₁, γ_R, hδ₁, hγ_def, _, hγ_B, hγ_lim⟩ :=
    FirstOrder.Language.exists_continuousOn_definable_curve_selection_orderedField
      (TauCeti.isSemialgebraic_iff_definable_real.mp hB_sa) h0_cl
  have hcoord_nash : ∀ k : ι, ∃ δ > 0, TauCeti.IsUnaryNashOn (fun t ↦ γ_R t k) (Set.Ioo 0 δ) :=
    fun k ↦ (show TauCeti.IsUnarySemialgebraicOn (fun t ↦ γ_R t k) Set.univ by
      rw [TauCeti.isUnarySemialgebraicOn_iff, TauCeti.isSemialgebraicOn_def]
      refine ⟨TauCeti.isSemialgebraic_univ, TauCeti.isSemialgebraic_iff_definable_real.mpr ?_⟩
      convert (Set.DefinableFun.comp (fun j : Fin 1 ↦ Set.DefinableFun.proj (i := Sum.inl j) L_ord)
        (hγ_def k)).ofPred_eq (Set.DefinableFun.proj (i := Sum.inr ()) L_ord) using 1
      ext w; rw [TauCeti.mem_preimage_sumArrowEquivProdArrow_scalar_graphOn]; simp
      ).exists_nash_eventually (Filter.Eventually.of_forall fun _ ↦ trivial)
  choose δ_k hδ_k_pos hδ_k_nash using hcoord_nash
  have hι_ne : (Finset.univ : Finset ι).Nonempty := ⟨Sum.inl 0, Finset.mem_univ _⟩
  let δ₂ : ℝ := min δ₁ (Finset.univ.inf' hι_ne δ_k)
  have hδ₂_pos : 0 < δ₂ := lt_min hδ₁ ((Finset.lt_inf'_iff hι_ne).mpr fun k _ ↦ hδ_k_pos k)
  let γ := fun t ↦ Φ_coord.symm (γ_R t)
  have hγ_diff_on : ∀ t ∈ Set.Ioo 0 δ₂, DifferentiableAt ℝ γ t := fun t ht ↦
    Φ_coord.symm.differentiableAt.comp t <| differentiableAt_pi.mpr fun k ↦
      ((hδ_k_nash k).1 t ⟨ht.1, ht.2.trans_le
        ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ k)))⟩).differentiableAt
  have hγ_tendsto : Filter.Tendsto γ (𝓝[>] 0) (𝓝 0) :=
    map_zero Φ_coord.symm ▸ (Φ_coord.symm.continuous.tendsto 0).comp hγ_lim
  obtain ⟨U, hU_nhds, hU_iso⟩ := hiso
  obtain ⟨δ_U, hδ_U_pos, hIoo_U⟩ :=
    mem_nhdsGT_iff_exists_Ioo_subset.mp (hγ_tendsto.eventually hU_nhds)
  let δ₃ : ℝ := min δ₂ δ_U; have hδ₃_pos : 0 < δ₃ := lt_min hδ₂_pos hδ_U_pos
  have hγ_props : ∀ t ∈ Set.Ioo 0 δ₃, γ t ≠ 0 ∧ f (γ t) = 0 ∧
      ¬ Function.Surjective ((fderiv ℝ f (γ t)).comp (ℝ ∙ γ t)ᗮ.subtypeL) ∧
      Function.Surjective (fderiv ℝ f (γ t)) := fun t ht ↦ by
    obtain ⟨hne, hfz0, hnotsurj⟩ := (hmem_B_R (γ_R t)).mp
      (hγ_B t ⟨ht.1, ht.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩)
    have htU : γ t ∈ U := hIoo_U ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
    exact ⟨hne, hfz0, hnotsurj, by
      by_contra hns; exact hne (Set.mem_singleton_iff.mp (hU_iso ⟨⟨htU, hfz0⟩, hns⟩))⟩
  let β : ℝ → ℝ := fun t ↦ if 0 < t then ‖γ t‖ ^ 2 else 0
  have hβ_deriv : ∀ t ∈ Set.Ioo 0 δ₃, HasDerivAt β 0 t := fun t ht ↦ by
    have ht2 : t ∈ Set.Ioo 0 δ₂ := ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
    obtain ⟨_, _, hnotsurj, hsurj⟩ := hγ_props t ht
    have hd_fγ1 := (hf_d (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_diff_on t ht2).hasDerivAt
    have hd_fγ2 : HasDerivAt (f ∘ γ) 0 t := (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq <| by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using (hγ_props s hs).2.1
    have horth := ker_subset_orthogonal_of_surjective_of_not_surjective_comp hsurj hnotsurj
      (hd_fγ1.unique hd_fγ2)
    have h1 := (hγ_diff_on t ht2).hasDerivAt.norm_sq; rw [horth, mul_zero] at h1
    exact h1.congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs; simp [β, hs.1])
  let t₀ : ℝ := δ₃ / 2; have ht₀_pos : 0 < t₀ := half_pos hδ₃_pos
  have hβ_cont : ContinuousOn β (Set.Icc 0 t₀) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [Metric.continuousWithinAt_iff]; intro ε hε
      obtain ⟨δ_ε, hδ_ε, hball_ε⟩ := Metric.tendsto_nhdsWithin_nhds.mp
        (show Filter.Tendsto (fun s ↦ ‖γ s‖ ^ 2) (𝓝[>] 0) (𝓝 0) by
          simpa using hγ_tendsto.norm.pow 2) ε hε
      refine ⟨δ_ε, hδ_ε, fun s hs hdist ↦ ?_⟩
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · simpa [β] using hε
      · simpa [β, hs_pos] using hball_ε hs_pos hdist
    · exact (hβ_deriv t ⟨ht_pos, ht.2.trans_lt (half_lt_self hδ₃_pos)⟩
        ).continuousAt.continuousWithinAt
  obtain ⟨_, _, hξ_slope⟩ := exists_hasDerivAt_eq_slope β (fun _ ↦ 0) ht₀_pos hβ_cont
    fun x hx ↦ hβ_deriv x ⟨hx.1, hx.2.trans (half_lt_self hδ₃_pos)⟩
  have h0 : ‖γ t₀‖ ^ 2 / t₀ = 0 := by simpa [β, ht₀_pos] using hξ_slope.symm
  exact (hγ_props t₀ ⟨ht₀_pos, half_lt_self hδ₃_pos⟩).1
    (norm_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp h0).resolve_right ht₀_pos.ne')))
/-- **Araújo dos Santos--Tibăr Strong Milnor Criterion** for smooth real-semialgebraic maps with a
punctured weakly isolated real singularity at $0$. -/
theorem satisfiesStrongMilnorCondition_iff_disjoint_milnorSetArg
    {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ} (hf_smooth : ContDiff ℝ ∞ f)
    (hf_sa : TauCeti.IsSemialgebraicMap (realCoordMap f)) (hf0 : f 0 = 0)
    (hiso : IsPuncturedWeaklyIsolatedRealSingularity f) :
    SatisfiesStrongMilnorCondition f ↔
      ∃ U ∈ 𝓝 (0 : EuclideanSpace ℂ (Fin (n + 1))), U ∩ milnorSetArg f = ∅ := by
  refine ⟨fun h ↦ h.exists_nhds_disjoint_milnorSetArg
    (hf_smooth.differentiable (by simp)) hf0, ?_⟩
  rintro ⟨U, hU_nhds, hU_disj⟩
  obtain ⟨ρ₂, hρ₂_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
  obtain ⟨ρ₁, hρ₁_pos, htrans⟩ := eventually_transverse_singularityLink_of_semialgebraic
    (hf_smooth.of_le (by simp)) hf_sa hiso
  refine ⟨min ρ₁ (ρ₂ / 2), lt_min hρ₁_pos (half_pos hρ₂_pos), fun ρ hρ ↦
    isSmoothSphericalMilnorBundle_of_transverse_of_disjoint_milnorSetArg hf_smooth hρ.1
      (htrans ρ ⟨hρ.1, hρ.2.trans (min_le_left _ _)⟩) ?_⟩
  ext z; simp only [Set.mem_inter_iff, mem_sphere_zero_iff_norm, Set.mem_empty_iff_false,
    iff_false, not_and]; intro hz_norm hz_mem
  have hz_ball : z ∈ Metric.ball 0 ρ₂ := by
    rw [Metric.mem_ball, dist_zero_right, hz_norm]
    exact (hρ.2.trans (min_le_right _ _)).trans_lt (half_lt_self hρ₂_pos)
  exact Set.eq_empty_iff_forall_notMem.mp hU_disj z ⟨hball_sub hz_ball, hz_mem⟩
/-- **Strong Milnor Criterion** specialized to `HasWeaklyIsolatedRealSingularity`. -/
theorem HasWeaklyIsolatedRealSingularity.satisfiesStrongMilnorCondition_iff
    {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ} (hiso : HasWeaklyIsolatedRealSingularity f)
    (hf_smooth : ContDiff ℝ ∞ f) (hf_sa : TauCeti.IsSemialgebraicMap (realCoordMap f)) :
    SatisfiesStrongMilnorCondition f ↔
      ∃ U ∈ 𝓝 (0 : EuclideanSpace ℂ (Fin (n + 1))), U ∩ milnorSetArg f = ∅ :=
  MilnorFibration.satisfiesStrongMilnorCondition_iff_disjoint_milnorSetArg hf_smooth hf_sa
    hiso.apply_zero hiso.isPuncturedWeaklyIsolatedRealSingularity
end SemialgebraicTransversalityAndCriterion
/-! ### 7. Positive and sharpness witnesses on $\mathbb{C}^2$ -/
section Witnesses
local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)
/-- **Positive and sharpness witnesses on $\mathbb{C}^2$** for `SatisfiesStrongMilnorCondition` and
`HasWeaklyIsolatedRealSingularity`. -/
theorem exists_strongMilnorCondition_witnesses :
    ∃ f g : EuclideanSpace ℂ (Fin 2) → ℂ,
      (∀ z, f z = z 0 ^ 2 + z 1 ^ 2) ∧ ContDiff ℝ ∞ f ∧
      TauCeti.IsSemialgebraicMap (realCoordMap f) ∧ HasIsolatedRealSingularity f ∧
      milnorSetArg f = ∅ ∧ SatisfiesStrongMilnorCondition f ∧
      (∀ z, g z = ((z 0).re : ℂ) + Complex.I * (((z 0).im ^ 2 + ‖z 1‖ ^ 2 : ℝ) : ℂ)) ∧
      ContDiff ℝ ∞ g ∧ TauCeti.IsSemialgebraicMap (realCoordMap g) ∧ g ⁻¹' {0} = {0} ∧
      HasWeaklyIsolatedRealSingularity g ∧ ¬ HasIsolatedRealSingularity g ∧
      (∀ t : ℝ, t ≠ 0 → EuclideanSpace.single (0 : Fin 2) (t : ℂ) ∈ milnorSetArg g) ∧
      ¬ SatisfiesStrongMilnorCondition g := by
  let L₀ : ℂ² →L[ℂ] ℂ := EuclideanSpace.proj 0; let L₁ : ℂ² →L[ℂ] ℂ := EuclideanSpace.proj 1
  let f : ℂ² → ℂ := fun z ↦ z 0 ^ 2 + z 1 ^ 2
  have hf_smoothC : ContDiff ℂ ∞ f := (L₀.contDiff.pow 2).add (L₁.contDiff.pow 2)
  have hf_diffC := hf_smoothC.differentiable (by simp)
  have hf_smooth := hf_smoothC.restrict_scalars ℝ
  have hf_sa : TauCeti.IsSemialgebraicMap (realCoordMap f) := isSemialgebraicMap_realCoordMap_add
    (isSemialgebraicMap_realCoordMap_pow (isSemialgebraicMap_realCoordMap_coord (n := 1) 0) 2)
    (isSemialgebraicMap_realCoordMap_pow (isSemialgebraicMap_realCoordMap_coord (n := 1) 1) 2)
  have hf_fderivC : ∀ z v, fderiv ℂ f z v = 2 * z 0 * v 0 + 2 * z 1 * v 1 := fun z v ↦ by
    have hfg : HasFDerivAt f ((z 0 • L₀ + z 0 • L₀) + (z 1 • L₁ + z 1 • L₁)) z :=
      (((L₀.hasFDerivAt (x := z)).mul (L₀.hasFDerivAt (x := z))).add
        ((L₁.hasFDerivAt (x := z)).mul (L₁.hasFDerivAt (x := z)))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ by
          change w 0 ^ 2 + w 1 ^ 2 = w 0 * w 0 + w 1 * w 1; ring)
    rw [hfg.fderiv]; change (z 0 * v 0 + z 0 * v 0) + (z 1 * v 1 + z 1 * v 1) = _; ring
  have hf_fderivR : ∀ z v, fderiv ℝ f z v = 2 * z 0 * v 0 + 2 * z 1 * v 1 := fun z v ↦ by
    rw [((hf_diffC z).hasFDerivAt.restrictScalars ℝ).fderiv]; exact hf_fderivC z v
  have hf_sing : realSingularSet f = {0} := by
    ext z; rw [mem_realSingularSet_iff, Set.mem_singleton_iff]; refine ⟨fun hns ↦ ?_, ?_⟩
    · by_contra hz; apply hns; intro ζ
      rcases (show z 0 ≠ 0 ∨ z 1 ≠ 0 by
        by_contra! hb; exact hz (by ext j; fin_cases j; exacts [hb.1, hb.2])) with hz0 | hz1
      · refine ⟨EuclideanSpace.single 0 (ζ / (2 * z 0)), ?_⟩; rw [hf_fderivR]
        simp only [Fin.isValue, Nat.reduceAdd, PiLp.single_eq_same, ne_eq, one_ne_zero,
          not_false_eq_true, PiLp.single_eq_of_ne, mul_zero, add_zero]
        exact mul_div_cancel₀ ζ (mul_ne_zero two_ne_zero hz0)
      · refine ⟨EuclideanSpace.single 1 (ζ / (2 * z 1)), ?_⟩; rw [hf_fderivR]
        simp only [Fin.isValue, Nat.reduceAdd, ne_eq, zero_ne_one, not_false_eq_true,
          PiLp.single_eq_of_ne, mul_zero, PiLp.single_eq_same, zero_add]
        exact mul_div_cancel₀ ζ (mul_ne_zero two_ne_zero hz1)
    · rintro rfl hsurj; obtain ⟨v, hv⟩ := hsurj 1; rw [hf_fderivR] at hv; simp at hv
  have hf_iso : HasIsolatedRealSingularity f :=
    ⟨by rw [hf_sing]; exact rfl, Set.univ, Filter.univ_mem, by rw [Set.univ_inter, hf_sing]⟩
  have hf_mset : milnorSetArg f = ∅ := milnorSetArg_eq_empty_of_holomorphic_euler (w := fun _ ↦ 1)
    (d := 2) hf_diffC two_ne_zero fun z ↦ by
      rw [Fin.sum_univ_two, complexGradient_apply, complexGradient_apply, hf_fderivC, hf_fderivC]
      simp only [PiLp.single_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
        Complex.ofReal_one, Complex.ofReal_ofNat]
      change 1 * z 0 * (2 * z 0 * 1 + 2 * z 1 * 0) + 1 * z 1 * (2 * z 0 * 0 + 2 * z 1 * 1) =
        2 * (z 0 ^ 2 + z 1 ^ 2); ring
  have hf_strong : SatisfiesStrongMilnorCondition f :=
    (hf_iso.hasWeaklyIsolatedRealSingularity (by simp [f])).satisfiesStrongMilnorCondition_iff
      hf_smooth hf_sa |>.mpr ⟨Set.univ, Filter.univ_mem, by simp [hf_mset]⟩
  let p₀ := L₀.restrictScalars ℝ; let p₁ := L₁.restrictScalars ℝ
  let g : ℂ² → ℂ := fun z ↦ ((z 0).re : ℂ) + Complex.I * (((z 0).im ^ 2 + ‖z 1‖ ^ 2 : ℝ) : ℂ)
  have hg_smooth : ContDiff ℝ ∞ g :=
    (Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp p₀.contDiff)).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        (((Complex.imCLM.contDiff.comp p₀.contDiff).pow 2).add (p₁.contDiff.norm_sq ℝ))))
  have hg_sa : TauCeti.IsSemialgebraicMap (realCoordMap g) := by
    rw [show g = fun z : ℂ² ↦ (2 : ℂ)⁻¹ * (z 0 + conj (z 0)) +
        Complex.I * ((-4 : ℂ)⁻¹ * (z 0 - conj (z 0)) ^ 2 + z 1 * conj (z 1)) by
      funext z; apply Complex.ext
      · simp [g, sq, Complex.mul_re, Complex.mul_im]; ring
      · conv_lhs => dsimp only [g]; rw [Complex.add_im, Complex.ofReal_im, Complex.I_mul_im,
          Complex.ofReal_re, zero_add, Complex.sq_norm, Complex.normSq_apply]
        simp [sq, Complex.mul_re, Complex.mul_im]; ring]
    have hc0 := isSemialgebraicMap_realCoordMap_coord (n := 1) 0
    have hc1 := isSemialgebraicMap_realCoordMap_coord (n := 1) 1
    have hsub0 := isSemialgebraicMap_realCoordMap_sub hc0 (isSemialgebraicMap_realCoordMap_conj hc0)
    exact isSemialgebraicMap_realCoordMap_add
      (isSemialgebraicMap_realCoordMap_mul (isSemialgebraicMap_realCoordMap_const _)
        (isSemialgebraicMap_realCoordMap_add hc0 (isSemialgebraicMap_realCoordMap_conj hc0)))
      (isSemialgebraicMap_realCoordMap_mul (isSemialgebraicMap_realCoordMap_const _)
        (isSemialgebraicMap_realCoordMap_add
          (isSemialgebraicMap_realCoordMap_mul (isSemialgebraicMap_realCoordMap_const _)
            (isSemialgebraicMap_realCoordMap_pow hsub0 2))
          (isSemialgebraicMap_realCoordMap_mul hc1 (isSemialgebraicMap_realCoordMap_conj hc1))))
  have hg_zero_set : g ⁻¹' {0} = {0} := by
    ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun hgz ↦ ?_, fun h ↦ by simp [h, g]⟩
    have hr : (z 0).re = 0 := by
      have h := congrArg Complex.re hgz; dsimp only [g] at h
      rwa [Complex.add_re, Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero,
        add_zero, Complex.zero_re] at h
    have hi : (z 0).im ^ 2 + ‖z 1‖ ^ 2 = 0 := by
      have h := congrArg Complex.im hgz; dsimp only [g] at h
      rwa [Complex.add_im, Complex.ofReal_im, Complex.I_mul_im, Complex.ofReal_re, zero_add,
        Complex.zero_im] at h
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hi
    ext j; fin_cases j
    exacts [Complex.ext hr (sq_eq_zero_iff.mp h1), norm_eq_zero.mp (sq_eq_zero_iff.mp h2)]
  have hg_fderiv_line : ∀ (t : ℝ) (h : ℂ²),
      fderiv ℝ g (EuclideanSpace.single (0 : Fin 2) (t : ℂ)) h = ((h 0).re : ℂ) := fun t h ↦ by
    let zt : ℂ² := EuclideanSpace.single (0 : Fin 2) (t : ℂ)
    let L_re0 := Complex.reCLM.comp p₀; let L_im0 := Complex.imCLM.comp p₀
    let L_re1 := Complex.reCLM.comp p₁; let L_im1 := Complex.imCLM.comp p₁
    have hzt0_im : (zt 0).im = 0 := by simp [zt]
    have hzt1 : zt 1 = 0 := by simp [zt]
    have hd_im0 : HasFDerivAt (fun w ↦ (w 0).im * (w 0).im) 0 zt :=
      ((L_im0.hasFDerivAt (x := zt)).mul (L_im0.hasFDerivAt (x := zt))).congr_fderiv
        (by change (zt 0).im • L_im0 + (zt 0).im • L_im0 = 0; rw [hzt0_im, zero_smul, add_zero])
    have hd_re1 : HasFDerivAt (fun w ↦ (w 1).re * (w 1).re) 0 zt :=
      ((L_re1.hasFDerivAt (x := zt)).mul (L_re1.hasFDerivAt (x := zt))).congr_fderiv (by
        change (zt 1).re • L_re1 + (zt 1).re • L_re1 = 0
        rw [hzt1, Complex.zero_re, zero_smul, add_zero])
    have hd_im1 : HasFDerivAt (fun w ↦ (w 1).im * (w 1).im) 0 zt :=
      ((L_im1.hasFDerivAt (x := zt)).mul (L_im1.hasFDerivAt (x := zt))).congr_fderiv (by
        change (zt 1).im • L_im1 + (zt 1).im • L_im1 = 0
        rw [hzt1, Complex.zero_im, zero_smul, add_zero])
    have hd_quad : HasFDerivAt (fun w ↦ (w 0).im ^ 2 + ‖w 1‖ ^ 2) 0 zt :=
      ((hd_im0.add (hd_re1.add hd_im1)).congr_fderiv (by simp)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ by
          dsimp; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq])
    have hd_im_part : HasFDerivAt
        (fun w ↦ Complex.I * (((w 0).im ^ 2 + ‖w 1‖ ^ 2 : ℝ) : ℂ)) 0 zt :=
      ((Complex.ofRealCLM.hasFDerivAt.comp zt hd_quad).const_mul Complex.I).congr_fderiv (by simp)
    have hd_g : HasFDerivAt g (Complex.ofRealCLM.comp L_re0) zt :=
      ((Complex.ofRealCLM.hasFDerivAt.comp zt
        (L_re0.hasFDerivAt (x := zt))).add hd_im_part).congr_fderiv (add_zero _)
    change fderiv ℝ g zt h = ((h 0).re : ℂ); rw [hd_g.fderiv]; rfl
  have hg_0_sing : (0 : ℂ²) ∈ realSingularSet g := by
    rw [mem_realSingularSet_iff]; rintro hsurj; obtain ⟨h, hh⟩ := hsurj Complex.I
    rw [show (0 : ℂ²) = EuclideanSpace.single 0 ((0 : ℝ) : ℂ) by ext j; simp [PiLp.single_apply],
      hg_fderiv_line 0 h] at hh; simpa using congrArg Complex.im hh
  have hg_weak : HasWeaklyIsolatedRealSingularity g := ⟨hg_0_sing, Set.univ, Filter.univ_mem, by
    rw [Set.univ_inter, hg_zero_set]; ext z; simp only [Set.mem_inter_iff, Set.mem_singleton_iff,
      and_iff_left_iff_imp]; rintro rfl; exact hg_0_sing⟩
  have hg_line_W0 : ∀ t : ℝ, milnorArgVector g (EuclideanSpace.single 0 (t : ℂ)) = 0 := fun t ↦ by
    refine ext_inner_right ℝ fun h ↦ ?_
    rw [inner_milnorArgVector_eq, inner_zero_left, show g (EuclideanSpace.single 0 (t : ℂ)) = t by
      simp [g], hg_fderiv_line t h, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_im]
  have hg_line_mset : ∀ t : ℝ, t ≠ 0 → EuclideanSpace.single 0 (t : ℂ) ∈ milnorSetArg g :=
    fun t ht ↦ mem_milnorSetArg_of_milnorArgVector_eq_zero (by simp [g, ht]) (hg_line_W0 t)
  have hball_pt : ∀ {U : Set ℂ²}, U ∈ 𝓝 0 →
      ∃ t > (0 : ℝ), EuclideanSpace.single (0 : Fin 2) (t : ℂ) ∈ U := fun hU ↦ by
    obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hU; refine ⟨r / 2, half_pos hr, hb ?_⟩
    rw [Metric.mem_ball, dist_zero_right, PiLp.norm_single, Complex.norm_real,
      Real.norm_of_nonneg (half_pos hr).le]; exact half_lt_self hr
  have hg_not_iso : ¬ HasIsolatedRealSingularity g := by
    rintro ⟨_, U, hU_nhds, hU_eq⟩; obtain ⟨t, ht_pos, hzt_U⟩ := hball_pt hU_nhds
    have hzt_sing := mem_realSingularSet_of_milnorArgVector_eq_zero (by simp [g, ht_pos.ne'])
      (hg_line_W0 t)
    have hzt_zero := Set.mem_singleton_iff.mp (hU_eq.subset ⟨hzt_U, hzt_sing⟩)
    have ht0 : (t : ℂ) = 0 := by simpa using congrArg (fun w : ℂ² ↦ w 0) hzt_zero
    exact ht_pos.ne' (Complex.ofReal_eq_zero.mp ht0)
  have hg_not_strong : ¬ SatisfiesStrongMilnorCondition g := fun hstrong ↦ by
    obtain ⟨U, hU_nhds, hU_disj⟩ :=
      hstrong.exists_nhds_disjoint_milnorSetArg (hg_smooth.differentiable (by simp)) (by simp [g])
    obtain ⟨t, ht_pos, hzt_U⟩ := hball_pt hU_nhds
    exact Set.eq_empty_iff_forall_notMem.mp hU_disj _ ⟨hzt_U, hg_line_mset t ht_pos.ne'⟩
  exact ⟨f, g, fun _ ↦ rfl, hf_smooth, hf_sa, hf_iso, hf_mset, hf_strong,
    fun _ ↦ rfl, hg_smooth, hg_sa, hg_zero_set, hg_weak, hg_not_iso, hg_line_mset, hg_not_strong⟩
end Witnesses
end MilnorFibration
