module

public import PaperLib.Geometry.Convex.MixedVolume.SmoothSupport
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule

/-!
# Zero-Homogeneous Spherical Extension and Ambient Spherical Gradient Calculus

This module develops the zero-homogeneous radial extension of functions defined on the round unit
sphere `Metric.sphere (0 : E) 1`, the ambient Euclidean representation of the round Riemannian
gradient on `Metric.sphere (0 : E) 1`, the smoothness equivalence between `ContMDiff` on the sphere
and `ContDiffOn` on the punctured space `{0}ᶜ`, the Euler homogeneity decomposition of Euclidean
gradients of positively `1`-homogeneous functions, the spherical height integration-by-parts
identity against the radial pushforward surface measure `volume.toSphere`, and `C^∞` density in
`C^1(S^n)` with simultaneous uniform control of values and ambient spherical gradients.

## Main declarations

- `Metric.sphereZeroHomogExt`, `Metric.sphereZeroHomogExt_def`, `Metric.sphereZeroHomogExt_zero`,
  `Metric.sphereZeroHomogExt_of_ne_zero`, `Metric.sphereZeroHomogExt_coe_sphere`,
  `Metric.sphereZeroHomogExt_smul_of_pos`, `Metric.sphereZeroHomogExt_const_of_ne_zero`,
  `Metric.sphereZeroHomogExt_add`, `Metric.sphereZeroHomogExt_sub`,
  `Metric.sphereZeroHomogExt_smul`, `Metric.sphereZeroHomogExt_mul_of_ne_zero`.
- `Metric.sphereGrad`, `Metric.sphereGrad_def`, `Metric.sphereGradOrth`,
  `Metric.sphereGradOrth_def`, `Metric.coe_sphereGradOrth`, `Metric.norm_sphereGrad`,
  `Metric.inner_sphereGrad_self_right`, `Metric.inner_sphereGrad_self_left`,
  `Metric.sphereGrad_mem_orthogonal`.
- `Metric.contMDiff_sphere_iff_contDiffOn_sphereZeroHomogExt`,
  `Metric.mdifferentiableAt_sphere_iff_differentiableAt_sphereZeroHomogExt`,
  `Metric.mfderiv_sphere_apply_eq_inner_sphereGrad`, `Metric.eq_sphereGrad_iff`,
  `Metric.sphereGrad_eq_gradient_sphereZeroHomogExt`,
  `Metric.gradient_sphereZeroHomogExt_smul_of_pos`, `Metric.continuous_sphereGrad`.
- `Metric.sphereGrad_const`, `Metric.sphereGrad_inner_coe`, `Metric.sphereGrad_inner_coe_right`,
  `Metric.sphereGrad_add`, `Metric.sphereGrad_sub`, `Metric.sphereGrad_neg`,
  `Metric.sphereGrad_const_mul`, `Metric.sphereGrad_mul`, `Metric.sphereGrad_comp`,
  `Metric.sphereGrad_log`, `Metric.sphereGrad_rpow`.
- `Metric.contMDiff_restrict_sphere_of_contDiffOn`,
  `Metric.mdifferentiableAt_restrict_sphere_of_differentiableAt`,
  `Metric.gradient_eq_sphereGrad_add_smul`,
  `Metric.norm_gradient_sq_eq_norm_sphereGrad_sq_add_sq`.
- `Metric.integral_sphere_mul_inner_eq_integral_inner_sphereGrad`,
  `Metric.integral_sphere_smul_coe_eq_integral_sphereGrad`,
  `Metric.exists_contMDiff_infty_approx_contMDiff_one`.
- `Metric.sphereZeroHomogExt_inner_single_fin_two`, `Metric.sphereGrad_inner_single_fin_two`,
  `Metric.three_mul_integral_sphere_inner_sq_fin_three`.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace Topology
open scoped ContDiff Convolution Gradient Manifold Pointwise RealInnerProductSpace

namespace Metric

private lemma dite_pos_branch {α : Sort*} {P : Prop} {dec : Decidable P} (h : P)
    (t : P → α) (e : ¬P → α) : @dite α P dec t e = t h := by
  cases dec with | isTrue _ => rfl | isFalse hnp => exact absurd h hnp

private lemma dite_neg_branch {α : Sort*} {P : Prop} {dec : Decidable P} (h : ¬P)
    (t : P → α) (e : ¬P → α) : @dite α P dec t e = e h := by
  cases dec with | isTrue hp => exact absurd hp h | isFalse _ => rfl

/-! ### Section 1: Zero-homogeneous spherical extension -/

section ZeroHomogExt

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The zero-homogeneous extension of `f : Metric.sphere (0 : E) 1 → F` to `E`, mapping `0` to `0`
and `z ≠ 0` to `f ⟨‖z‖⁻¹ • z, ...⟩`. -/
def sphereZeroHomogExt [Zero F] (f : Metric.sphere (0 : E) 1 → F) (z : E) : F :=
  @dite _ (z = 0) (Classical.propDecidable (z = 0)) (fun _ ↦ 0)
    (fun hz ↦ f ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hz)⟩)

/-- Definitional unfolding of `Metric.sphereZeroHomogExt`. -/
theorem sphereZeroHomogExt_def [Zero F] (f : Metric.sphere (0 : E) 1 → F) (z : E) :
    sphereZeroHomogExt f z =
      @dite _ (z = 0) (Classical.propDecidable (z = 0)) (fun _ ↦ 0)
        (fun hz ↦ f ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hz)⟩) := (rfl)

@[simp, grind =]
theorem sphereZeroHomogExt_zero [Zero F] (f : Metric.sphere (0 : E) 1 → F) :
    sphereZeroHomogExt f 0 = 0 :=
  (sphereZeroHomogExt_def f 0).trans (dite_pos_branch rfl _ _)

/-- Evaluation of `sphereZeroHomogExt f` at a nonzero vector `z ≠ 0`. -/
theorem sphereZeroHomogExt_of_ne_zero [Zero F] {f : Metric.sphere (0 : E) 1 → F} {z : E}
    (hz : z ≠ 0) :
    sphereZeroHomogExt f z =
      f ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hz)⟩ :=
  (sphereZeroHomogExt_def f z).trans (dite_neg_branch hz _ _)

@[simp, grind =]
theorem sphereZeroHomogExt_coe_sphere [Zero F] (f : Metric.sphere (0 : E) 1 → F)
    (x : Metric.sphere (0 : E) 1) :
    sphereZeroHomogExt f (x : E) = f x := by
  rw [sphereZeroHomogExt_of_ne_zero (ne_zero_of_mem_unit_sphere x)]
  congr 1; ext; dsimp only; rw [norm_eq_of_mem_sphere x, inv_one, one_smul]

/-- Positive zero-homogeneity of `sphereZeroHomogExt f`: scaling `z` by `c > 0` leaves
`sphereZeroHomogExt f` unchanged. -/
theorem sphereZeroHomogExt_smul_of_pos [Zero F] {f : Metric.sphere (0 : E) 1 → F} {c : ℝ}
    (hc : 0 < c) (z : E) :
    sphereZeroHomogExt f (c • z) = sphereZeroHomogExt f z := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [smul_zero]
  rw [sphereZeroHomogExt_of_ne_zero (smul_ne_zero hc.ne' hz), sphereZeroHomogExt_of_ne_zero hz]
  congr 1; ext; dsimp only; rw [norm_smul, Real.norm_of_nonneg hc.le, mul_inv, smul_smul]
  congr 1; field_simp [hc.ne']

/-- On `{z ≠ 0}`, the zero-homogeneous extension of a constant map equals that constant. -/
theorem sphereZeroHomogExt_const_of_ne_zero [Zero F] {b : F} {z : E} (hz : z ≠ 0) :
    sphereZeroHomogExt (fun _ : Metric.sphere (0 : E) 1 ↦ b) z = b :=
  sphereZeroHomogExt_of_ne_zero hz

/-- Additivity of `sphereZeroHomogExt`. -/
theorem sphereZeroHomogExt_add [AddZeroClass F] (f g : Metric.sphere (0 : E) 1 → F) (z : E) :
    sphereZeroHomogExt (fun x ↦ f x + g x) z =
      sphereZeroHomogExt f z + sphereZeroHomogExt g z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp only [sphereZeroHomogExt_zero, add_zero]
  · simp only [sphereZeroHomogExt_of_ne_zero hz]

/-- Subtractivity of `sphereZeroHomogExt`. -/
theorem sphereZeroHomogExt_sub [SubNegZeroMonoid F] (f g : Metric.sphere (0 : E) 1 → F) (z : E) :
    sphereZeroHomogExt (fun x ↦ f x - g x) z =
      sphereZeroHomogExt f z - sphereZeroHomogExt g z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp only [sphereZeroHomogExt_zero, sub_zero]
  · simp only [sphereZeroHomogExt_of_ne_zero hz]

/-- Scalar multiplication compatibility of `sphereZeroHomogExt`. -/
theorem sphereZeroHomogExt_smul {R : Type*} [Zero F] [SMulZeroClass R F] (c : R)
    (f : Metric.sphere (0 : E) 1 → F) (z : E) :
    sphereZeroHomogExt (fun x ↦ c • f x) z = c • sphereZeroHomogExt f z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp only [sphereZeroHomogExt_zero, smul_zero]
  · simp only [sphereZeroHomogExt_of_ne_zero hz]

/-- Multiplicativity of `sphereZeroHomogExt` at nonzero vectors `z ≠ 0`. -/
theorem sphereZeroHomogExt_mul_of_ne_zero [Zero F] [Mul F] {f g : Metric.sphere (0 : E) 1 → F}
    {z : E} (hz : z ≠ 0) :
    sphereZeroHomogExt (fun x ↦ f x * g x) z =
      sphereZeroHomogExt f z * sphereZeroHomogExt g z :=
  by simp only [sphereZeroHomogExt_of_ne_zero hz]

end ZeroHomogExt

/-! ### Section 2: Ambient spherical gradient -/

section AmbientSphereGrad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma hasFDerivAt_norm_hilbert_aux {z : E} (hz : z ≠ 0) :
    HasFDerivAt (fun y : E ↦ ‖y‖) (‖z‖⁻¹ • innerSL ℝ z) z := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hcomp := (Real.hasDerivAt_sqrt (pow_pos hpos 2).ne').comp_hasFDerivAt z
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  change HasFDerivAt (fun y ↦ Real.sqrt (‖y‖ ^ 2)) _ z at hcomp
  rw [show (fun y : E ↦ Real.sqrt (‖y‖ ^ 2)) = fun y ↦ ‖y‖ from
    funext fun y ↦ Real.sqrt_sq (norm_nonneg y), Real.sqrt_sq hpos.le] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp [hpos.ne']

private def sphereGradOrthAux (d : ℕ) [Fact (Module.finrank ℝ E = d + 1)]
    (f : Metric.sphere (0 : E) 1 → ℝ) (x : Metric.sphere (0 : E) 1) : (ℝ ∙ (x : E))ᗮ :=
  sphereTangentEquiv x (Manifold.mgradient (𝓡 d) f x)

private def sphereGradOrthFin (h : 0 < Module.finrank ℝ E)
    (f : Metric.sphere (0 : E) 1 → ℝ) (x : Metric.sphere (0 : E) 1) : (ℝ ∙ (x : E))ᗮ :=
  let _ : Fact (Module.finrank ℝ E = (Module.finrank ℝ E - 1) + 1) :=
    ⟨(Nat.sub_add_cancel h).symm⟩
  sphereGradOrthAux (Module.finrank ℝ E - 1) f x

private def sphereGradOrthInf (hc : CompleteSpace E)
    (f : Metric.sphere (0 : E) 1 → ℝ) (x : Metric.sphere (0 : E) 1) : (ℝ ∙ (x : E))ᗮ :=
  let _ : CompleteSpace E := hc
  (ℝ ∙ (x : E))ᗮ.orthogonalProjectionOnto (gradient (sphereZeroHomogExt f) (x : E))

/-- The spherical gradient of `f` at `x` in `(ℝ ∙ (x : E))ᗮ`, matching `sphereTangentEquiv x
(Manifold.mgradient (𝓡 n) f x)` when `Module.finrank ℝ E = n + 1`. -/
def sphereGradOrth (f : Metric.sphere (0 : E) 1 → ℝ) (x : Metric.sphere (0 : E) 1) :
    (ℝ ∙ (x : E))ᗮ :=
  @dite _ (0 < Module.finrank ℝ E) (Classical.propDecidable _) (fun h ↦ sphereGradOrthFin h f x)
    (fun _ ↦ @dite _ (CompleteSpace E) (Classical.propDecidable _)
      (fun hc ↦ sphereGradOrthInf hc f x) (fun _ ↦ 0))

/-- The ambient spherical gradient of `f : Metric.sphere (0 : E) 1 → ℝ` at `x`, matching
`(sphereTangentEquiv x (Manifold.mgradient (𝓡 n) f x) : E)` when `Module.finrank ℝ E = n + 1`. -/
def sphereGrad (f : Metric.sphere (0 : E) 1 → ℝ) (x : Metric.sphere (0 : E) 1) : E :=
  (sphereGradOrth f x : E)

/-- Unfolding of `Metric.sphereGradOrth` via `sphereTangentEquiv` and `Manifold.mgradient`. -/
theorem sphereGradOrth_def {n : ℕ} [inst : Fact (Module.finrank ℝ E = n + 1)]
    (f : Metric.sphere (0 : E) 1 → ℝ) (x : Metric.sphere (0 : E) 1) :
    sphereGradOrth f x = sphereTangentEquiv x (Manifold.mgradient (𝓡 n) f x) := by
  have hpos : 0 < Module.finrank ℝ E := by rw [inst.out]; exact Nat.succ_pos n
  refine (dite_pos_branch hpos _ _).trans ?_; dsimp only [sphereGradOrthFin]
  set d := Module.finrank ℝ E - 1
  have hd : d = n := by dsimp only [d]; rw [inst.out, Nat.add_sub_cancel]
  let inst_d : Fact (Module.finrank ℝ E = d + 1) := ⟨(Nat.sub_add_cancel hpos).symm⟩
  change @sphereGradOrthAux E _ _ d inst_d f x = _
  subst hd; rw [Subsingleton.elim inst_d inst, sphereGradOrthAux]

/-- Unfolding of `Metric.sphereGrad` via `sphereTangentEquiv` and `Manifold.mgradient`. -/
theorem sphereGrad_def {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    (f : Metric.sphere (0 : E) 1 → ℝ) (x : Metric.sphere (0 : E) 1) :
    sphereGrad f x = (sphereTangentEquiv x (Manifold.mgradient (𝓡 n) f x) : E) :=
  congrArg Subtype.val (sphereGradOrth_def f x)

private lemma sphereGrad_eq_orthInf_of_not_pos [hc : CompleteSpace E]
    (hpos : ¬0 < Module.finrank ℝ E) (f : Metric.sphere (0 : E) 1 → ℝ)
    (x : Metric.sphere (0 : E) 1) :
    sphereGrad f x = (ℝ ∙ (x : E))ᗮ.starProjection (gradient (sphereZeroHomogExt f) (x : E)) := by
  change (sphereGradOrth f x : E) = _
  rw [sphereGradOrth, dite_neg_branch hpos, dite_pos_branch hc]; rfl

private lemma sphereGrad_eq_zero_of_not_pos_not_complete (hpos : ¬0 < Module.finrank ℝ E)
    (hc : ¬CompleteSpace E) (f : Metric.sphere (0 : E) 1 → ℝ) (x : Metric.sphere (0 : E) 1) :
    sphereGrad f x = 0 := by
  change (sphereGradOrth f x : E) = 0
  rw [sphereGradOrth, dite_neg_branch hpos, dite_neg_branch hc, Submodule.coe_zero]

@[simp, grind =]
theorem coe_sphereGradOrth (f : Metric.sphere (0 : E) 1 → ℝ) (x : Metric.sphere (0 : E) 1) :
    (sphereGradOrth f x : E) = sphereGrad f x := (rfl)

/-- The ambient spherical gradient at `x` lies in `(ℝ ∙ (x : E))ᗮ`. -/
theorem sphereGrad_mem_orthogonal (f : Metric.sphere (0 : E) 1 → ℝ)
    (x : Metric.sphere (0 : E) 1) : sphereGrad f x ∈ (ℝ ∙ (x : E))ᗮ := (sphereGradOrth f x).2

attribute [irreducible] sphereGradOrth sphereGrad

/-- Isometric equality between `sphereGrad f x` and the round Riemannian gradient. -/
theorem norm_sphereGrad {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    (f : Metric.sphere (0 : E) 1 → ℝ) (x : Metric.sphere (0 : E) 1) :
    ‖sphereGrad f x‖ = ‖Manifold.mgradient (𝓡 n) f x‖ := by
  rw [sphereGrad_def (n := n), Submodule.norm_coe, LinearIsometryEquiv.norm_map]

/-- Orthogonality of `sphereGrad f x` to the unit normal `(x : E)` on the right. -/
@[simp, grind =]
theorem inner_sphereGrad_self_right (f : Metric.sphere (0 : E) 1 → ℝ)
    (x : Metric.sphere (0 : E) 1) : ⟪sphereGrad f x, (x : E)⟫ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_left.mp (sphereGrad_mem_orthogonal f x)

/-- Orthogonality of `sphereGrad f x` to the unit normal `(x : E)` on the left. -/
@[simp, grind =]
theorem inner_sphereGrad_self_left (f : Metric.sphere (0 : E) 1 → ℝ)
    (x : Metric.sphere (0 : E) 1) : ⟪(x : E), sphereGrad f x⟫ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp (sphereGrad_mem_orthogonal f x)

end AmbientSphereGrad

/-! ### Section 3: Smoothness equivalence, Euclidean gradient comparison, and calculus rules -/
section SmoothnessAndCalculus
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
section ManifoldDim
variable {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
section VectorValued
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Restricting a `C^k` map on `{0}ᶜ` to the unit sphere yields a `C^k` map on the sphere. -/
theorem contMDiff_restrict_sphere_of_contDiffOn {k : WithTop ℕ∞} {H : E → F}
    (hH : ContDiffOn ℝ k H ({0}ᶜ : Set E)) :
    ContMDiff (𝓡 n) 𝓘(ℝ, F) k (fun y : Metric.sphere (0 : E) 1 ↦ H y.1) := fun x ↦
  ((hH.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds
    (ne_zero_of_mem_unit_sphere x))).contMDiffAt).comp x (contMDiff_coe_sphere x)

/-- Restricting a map differentiable at `(x : E)` to `S^n` yields manifold-differentiability. -/
theorem mdifferentiableAt_restrict_sphere_of_differentiableAt {H : E → F}
    {x : Metric.sphere (0 : E) 1} (hH : DifferentiableAt ℝ H (x : E)) :
    MDifferentiableAt (𝓡 n) 𝓘(ℝ, F) (fun y : Metric.sphere (0 : E) 1 ↦ H y.1) x :=
  hH.mdifferentiableAt.comp x ((contMDiff_coe_sphere (m := 1) x).mdifferentiableAt one_ne_zero)

/-- `f : Metric.sphere (0 : E) 1 → F` is `C^k` iff `sphereZeroHomogExt f` is `C^k` on `{0}ᶜ`. -/
theorem contMDiff_sphere_iff_contDiffOn_sphereZeroHomogExt {k : WithTop ℕ∞}
    {f : Metric.sphere (0 : E) 1 → F} :
    ContMDiff (𝓡 n) 𝓘(ℝ, F) k f ↔ ContDiffOn ℝ k (sphereZeroHomogExt f) ({0}ᶜ : Set E) := by
  constructor
  · intro hf z hz
    let U : Opens E := ⟨{0}ᶜ, isOpen_compl_singleton⟩; let zU : U := ⟨z, hz⟩
    have hcomp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) k (sphereZeroHomogExt f ∘ (Subtype.val : U → E)) :=
      (hf.comp (contMDiff_normalize_sphere (E := E) (n := n) (m := k))).congr fun w ↦ by
        simp only [Function.comp_apply, sphereZeroHomogExt_of_ne_zero w.2, NormedSpace.normalize]
    exact (contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_subtype_iff (x := zU)).mp (hcomp zU))).contDiffWithinAt
  · exact fun hf ↦ (contMDiff_restrict_sphere_of_contDiffOn (n := n) hf).congr fun x ↦
      (sphereZeroHomogExt_coe_sphere f x).symm

/-- `f` is manifold-differentiable at `x ∈ S^n` iff `sphereZeroHomogExt f` is differentiable at
`(x : E)`. -/
theorem mdifferentiableAt_sphere_iff_differentiableAt_sphereZeroHomogExt
    {f : Metric.sphere (0 : E) 1 → F} {x : Metric.sphere (0 : E) 1} :
    MDifferentiableAt (𝓡 n) 𝓘(ℝ, F) f x ↔ DifferentiableAt ℝ (sphereZeroHomogExt f) (x : E) := by
  constructor
  · intro hf
    let U : Opens E := ⟨{0}ᶜ, isOpen_compl_singleton⟩
    let xU : U := ⟨(x : E), ne_zero_of_mem_unit_sphere x⟩
    let proj : U → Metric.sphere (0 : E) 1 := fun w ↦ ⟨NormedSpace.normalize (w : E),
      mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize_eq_one_iff.mpr w.2)⟩
    have hproj_x : proj xU = x := by
      ext; dsimp only [proj, xU, NormedSpace.normalize]
      rw [norm_eq_of_mem_sphere x, inv_one, one_smul]
    have hproj : MDifferentiableAt 𝓘(ℝ, E) (𝓡 n) proj xU :=
      ((contMDiff_normalize_sphere (E := E) (n := n) (m := 1)) xU).mdifferentiableAt one_ne_zero
    have hcomp : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) (f ∘ proj) xU := (hproj_x ▸ hf).comp xU hproj
    have heq : sphereZeroHomogExt f ∘ (Subtype.val : U → E) = f ∘ proj := by
      ext w; simp only [Function.comp_apply, sphereZeroHomogExt_of_ne_zero w.2, proj,
        NormedSpace.normalize]
    rw [← heq, Manifold.mdifferentiableAt_comp_subtype_val_iff] at hcomp
    exact mdifferentiableAt_iff_differentiableAt.mp hcomp
  · exact fun hf ↦ (mdifferentiableAt_restrict_sphere_of_differentiableAt (n := n) (x := x) hf)
      |>.congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ (sphereZeroHomogExt_coe_sphere f y).symm)

end VectorValued

/-- Pairing `mfderiv (𝓡 n) 𝓘(ℝ) f x` with `v` equals `⟪sphereGrad f x, sphereTangentEquiv x v⟫`. -/
theorem mfderiv_sphere_apply_eq_inner_sphereGrad {f : Metric.sphere (0 : E) 1 → ℝ}
    {x : Metric.sphere (0 : E) 1} (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ) f x)
    (v : TangentSpace (𝓡 n) x) :
    mfderiv (𝓡 n) 𝓘(ℝ) f x v = ⟪sphereGrad f x, (sphereTangentEquiv x v : E)⟫ := by
  have hc := Manifold.mgradient_comp_hasDerivAt
    (((hasDerivAt_id (f x)).const_mul (2 : ℝ)).congr_deriv (mul_one 2)) hf
  have hmv : mvfderiv (𝓡 n) f x v = ⟪sphereGrad f x, (sphereTangentEquiv x v : E)⟫ := by
    have hsm : Manifold.mgradient (𝓡 n) f x =
        (2 : ℝ)⁻¹ • Manifold.mgradient (𝓡 n) ((fun t : ℝ ↦ 2 * id t) ∘ f) x := by
      rw [hc, inv_smul_smul₀ two_ne_zero]
    rw [← Manifold.inner_mgradient, hsm, hc, inv_smul_smul₀ two_ne_zero,
      ← (sphereTangentEquiv x).inner_map_map, Submodule.coe_inner, ← sphereGrad_def (n := n)]
  change (mfderiv (𝓡 n) 𝓘(ℝ) f x v : ℝ) = _; rw [← mvfderiv_apply_eq_mfderiv_apply, hmv]

/-- Characterization of `sphereGrad f x` as the unique vector in `(ℝ ∙ (x : E))ᗮ` representing
`mfderiv (𝓡 n) 𝓘(ℝ) f x` via the ambient inner product. -/
theorem eq_sphereGrad_iff {f : Metric.sphere (0 : E) 1 → ℝ} {x : Metric.sphere (0 : E) 1}
    {u : E} (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ) f x) :
    u = sphereGrad f x ↔ u ∈ (ℝ ∙ (x : E))ᗮ ∧ ∀ v : (ℝ ∙ (x : E))ᗮ,
      mfderiv (𝓡 n) 𝓘(ℝ) f x ((sphereTangentEquiv x).symm v) = ⟪u, (v : E)⟫ := by
  constructor
  · rintro rfl; refine ⟨sphereGrad_mem_orthogonal f x, fun v ↦ ?_⟩
    rw [mfderiv_sphere_apply_eq_inner_sphereGrad hf, LinearIsometryEquiv.apply_symm_apply]
  · rintro ⟨hu, hv⟩; let u' : (ℝ ∙ (x : E))ᗮ := ⟨u, hu⟩
    have hm : (sphereTangentEquiv x).symm u' = Manifold.mgradient (𝓡 n) f x :=
      Manifold.eq_mgradient_iff.mpr fun w ↦ by
        rw [← (sphereTangentEquiv x).inner_map_map, LinearIsometryEquiv.apply_symm_apply,
          Submodule.coe_inner, ← hv (sphereTangentEquiv x w),
          LinearIsometryEquiv.symm_apply_apply, mvfderiv_apply_eq_mfderiv_apply]
    simpa only [u', LinearIsometryEquiv.apply_symm_apply, sphereGrad_def (n := n)] using
      congrArg (fun t ↦ (sphereTangentEquiv x t : E)) hm

private lemma sphereGrad_restrict_eq_sub_inner_smul_of_fact [CompleteSpace E] (d : ℕ)
    [Fact (Module.finrank ℝ E = d + 1)] {G : E → ℝ} {x : Metric.sphere (0 : E) 1}
    (hG : DifferentiableAt ℝ G (x : E)) :
    sphereGrad (fun y : Metric.sphere (0 : E) 1 ↦ G y.1) x =
      gradient G (x : E) - ⟪gradient G (x : E), (x : E)⟫ • (x : E) := by
  have hmd : MDifferentiableAt (𝓡 d) 𝓘(ℝ) (fun y : Metric.sphere (0 : E) 1 ↦ G y.1) x :=
    mdifferentiableAt_restrict_sphere_of_differentiableAt hG
  symm; refine (eq_sphereGrad_iff hmd).mpr ⟨?_, fun v ↦ ?_⟩
  · rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow, mul_one, sub_self]
  · have hcoe : MDifferentiableAt (𝓡 d) 𝓘(ℝ, E) ((↑) : Metric.sphere (0 : E) 1 → E) x :=
      (contMDiff_coe_sphere (m := 1) x).mdifferentiableAt one_ne_zero
    have hcomp := mvfderiv_comp_apply_of_differentiableAt hG hcoe ((sphereTangentEquiv x).symm v)
    have hdual : fderiv ℝ G (x : E) (v : E) = ⟪gradient G (x : E), (v : E)⟫ := by
      rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]
    change (mfderiv (𝓡 d) 𝓘(ℝ) (fun y : Metric.sphere (0 : E) 1 ↦ G y.1) x
      ((sphereTangentEquiv x).symm v) : ℝ) = _; rw [← mvfderiv_apply_eq_mfderiv_apply]
    change mvfderiv (𝓡 d) (G ∘ ((↑) : Metric.sphere (0 : E) 1 → E)) x
      ((sphereTangentEquiv x).symm v) = _
    rw [hcomp, mvfderiv_apply_eq_mfderiv_apply, ← coe_sphereTangentEquiv_apply,
      LinearIsometryEquiv.apply_symm_apply, hdual, inner_sub_left, real_inner_smul_left,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.2, mul_zero, sub_zero]

/-- At a differentiability point `x ∈ S^n`, `sphereGrad f x` equals
`gradient (sphereZeroHomogExt f) (x : E)`. -/
theorem sphereGrad_eq_gradient_sphereZeroHomogExt [CompleteSpace E]
    {f : Metric.sphere (0 : E) 1 → ℝ} {x : Metric.sphere (0 : E) 1}
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ) f x) :
    sphereGrad f x = gradient (sphereZeroHomogExt f) (x : E) := by
  have hg := mdifferentiableAt_sphere_iff_differentiableAt_sphereZeroHomogExt.mp hf
  have hrad : ⟪gradient (sphereZeroHomogExt f) (x : E), (x : E)⟫ = 0 := by
    have hL : HasDerivAt (fun t : ℝ ↦ sphereZeroHomogExt f (t • (x : E)))
        (fderiv ℝ (sphereZeroHomogExt f) (x : E) (x : E)) 1 := by
      have hd : HasFDerivAt (sphereZeroHomogExt f) (fderiv ℝ (sphereZeroHomogExt f) (x : E))
          ((1 : ℝ) • (x : E)) := by rw [one_smul]; exact hg.hasFDerivAt
      exact hd.comp_hasDerivAt (1 : ℝ) (((hasDerivAt_id (1 : ℝ)).smul_const (x : E)).congr_deriv
        (one_smul ℝ (x : E)))
    have hev : (fun _ : ℝ ↦ f x) =ᶠ[𝓝 (1 : ℝ)] fun t ↦ sphereZeroHomogExt f (t • (x : E)) := by
      filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
      rw [sphereZeroHomogExt_smul_of_pos ht, sphereZeroHomogExt_coe_sphere]
    rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient,
      (hL.congr_of_eventuallyEq hev).unique (hasDerivAt_const (1 : ℝ) (f x))]
  conv_lhs => rw [show f = fun y : Metric.sphere (0 : E) 1 ↦ sphereZeroHomogExt f y.1 from
    funext fun y ↦ (sphereZeroHomogExt_coe_sphere f y).symm]
  rw [sphereGrad_restrict_eq_sub_inner_smul_of_fact n hg, hrad, zero_smul, sub_zero]

/-- Positive `(-1)`-homogeneity of `gradient (sphereZeroHomogExt f)` along `r • (x : E)`. -/
theorem gradient_sphereZeroHomogExt_smul_of_pos [CompleteSpace E]
    {f : Metric.sphere (0 : E) 1 → ℝ} {x : Metric.sphere (0 : E) 1} {r : ℝ} (hr : 0 < r)
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ) f x) :
    gradient (sphereZeroHomogExt f) (r • (x : E)) = r⁻¹ • sphereGrad f x := by
  have hg := mdifferentiableAt_sphere_iff_differentiableAt_sphereZeroHomogExt.mp hf
  have hg' : HasFDerivAt (sphereZeroHomogExt f)
      (fderiv ℝ (sphereZeroHomogExt f) (x : E)) (r⁻¹ • (r • (x : E))) := by
    rw [inv_smul_smul₀ hr.ne']; exact hg.hasFDerivAt
  have hcomp := hg'.comp (r • (x : E)) ((hasFDerivAt_id _).const_smul r⁻¹)
  rw [show (sphereZeroHomogExt f ∘ HSMul.hSMul r⁻¹) = sphereZeroHomogExt f from
    funext fun z ↦ sphereZeroHomogExt_smul_of_pos (inv_pos.mpr hr) z] at hcomp
  have hfderiv : fderiv ℝ (sphereZeroHomogExt f) (r • (x : E)) =
      r⁻¹ • fderiv ℝ (sphereZeroHomogExt f) (x : E) := by
    rw [hcomp.fderiv]; ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul]
  rw [sphereGrad_eq_gradient_sphereZeroHomogExt hf]
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [map_smul, toDual_gradient, toDual_gradient, hfderiv]

/-- The ambient spherical gradient of a `C^1` function on `S^n` is continuous. -/
theorem continuous_sphereGrad {f : Metric.sphere (0 : E) 1 → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f) : Continuous (sphereGrad f) := by
  have hfin : FiniteDimensional ℝ E := Module.finite_of_finrank_pos
    (by rw [Fact.out (p := Module.finrank ℝ E = n + 1)]; exact Nat.succ_pos n)
  have hcpl : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hg := contMDiff_sphere_iff_contDiffOn_sphereZeroHomogExt.mp hf
  have hgrad_cont : ContinuousOn (gradient (sphereZeroHomogExt f)) ({0}ᶜ : Set E) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      (hg.continuousOn_fderiv_of_isOpen isClosed_singleton.isOpen_compl le_rfl)
  exact (hgrad_cont.comp_continuous continuous_subtype_val fun x ↦ ne_zero_of_mem_unit_sphere x)
    |>.congr fun x ↦ (sphereGrad_eq_gradient_sphereZeroHomogExt
      ((hf x).mdifferentiableAt one_ne_zero)).symm

/-- Additivity of `sphereGrad` at a point of manifold-differentiability. -/
theorem sphereGrad_add {f g : Metric.sphere (0 : E) 1 → ℝ} {x : Metric.sphere (0 : E) 1}
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ) f x) (hg : MDifferentiableAt (𝓡 n) 𝓘(ℝ) g x) :
    sphereGrad (fun y ↦ f y + g y) x = sphereGrad f x + sphereGrad g x := by
  have hm : Manifold.mgradient (𝓡 n) (f + g) x =
      Manifold.mgradient (𝓡 n) f x + Manifold.mgradient (𝓡 n) g x :=
    (Manifold.eq_mgradient_iff.mpr fun v ↦ by
      rw [inner_add_left, Manifold.inner_mgradient, Manifold.inner_mgradient,
        mvfderiv_add hf hg, add_apply]).symm
  change sphereGrad (f + g) x = _; rw [sphereGrad_def (n := n), hm, map_add, Submodule.coe_add,
    ← sphereGrad_def (n := n), ← sphereGrad_def (n := n)]

/-- Leibniz product rule for `sphereGrad` at a point of manifold-differentiability. -/
theorem sphereGrad_mul {f g : Metric.sphere (0 : E) 1 → ℝ} {x : Metric.sphere (0 : E) 1}
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ) f x) (hg : MDifferentiableAt (𝓡 n) 𝓘(ℝ) g x) :
    sphereGrad (fun y ↦ f y * g y) x = f x • sphereGrad g x + g x • sphereGrad f x := by
  have hm : Manifold.mgradient (𝓡 n) (f * g) x =
      f x • Manifold.mgradient (𝓡 n) g x + g x • Manifold.mgradient (𝓡 n) f x :=
    (Manifold.eq_mgradient_iff.mpr fun v ↦ by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, Manifold.inner_mgradient,
        Manifold.inner_mgradient, mvfderiv_mul hf hg, add_apply, smul_apply, smul_apply,
        smul_eq_mul, smul_eq_mul]).symm
  change sphereGrad (f * g) x = _; rw [sphereGrad_def (n := n), hm, map_add, map_smul, map_smul,
    Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
    ← sphereGrad_def (n := n), ← sphereGrad_def (n := n)]

/-- Scalar postcomposition chain rule for `sphereGrad`. -/
theorem sphereGrad_comp {f : Metric.sphere (0 : E) 1 → ℝ} {x : Metric.sphere (0 : E) 1}
    {ψ : ℝ → ℝ} {d : ℝ} (hψ : HasDerivAt ψ d (f x)) (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ) f x) :
    sphereGrad (fun y ↦ ψ (f y)) x = d • sphereGrad f x := by
  change sphereGrad (ψ ∘ f) x = d • sphereGrad f x
  rw [sphereGrad_def (n := n), Manifold.mgradient_comp_hasDerivAt hψ hf, map_smul,
    Submodule.coe_smul_of_tower, ← sphereGrad_def (n := n)]

/-- Logarithmic chain rule for `sphereGrad` at a point where `f x ≠ 0`. -/
theorem sphereGrad_log {f : Metric.sphere (0 : E) 1 → ℝ} {x : Metric.sphere (0 : E) 1}
    (hfx : f x ≠ 0) (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ) f x) :
    sphereGrad (fun y ↦ Real.log (f y)) x = (f x)⁻¹ • sphereGrad f x :=
  sphereGrad_comp (Real.hasDerivAt_log hfx) hf

/-- Real-power chain rule for `sphereGrad` at a point where `0 < f x`. -/
theorem sphereGrad_rpow {f : Metric.sphere (0 : E) 1 → ℝ} {x : Metric.sphere (0 : E) 1}
    {p : ℝ} (hfx : 0 < f x) (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ) f x) :
    sphereGrad (fun y ↦ (f y) ^ p) x = (p * (f x) ^ (p - 1)) • sphereGrad f x :=
  sphereGrad_comp (Real.hasDerivAt_rpow_const (Or.inl hfx.ne')) hf

end ManifoldDim

/-! ### Dimension-index-free algebraic rules and homogeneity decomposition -/
@[simp] theorem sphereGrad_const (c : ℝ) (x : Metric.sphere (0 : E) 1) :
    sphereGrad (fun _ ↦ c) x = 0 := by
  by_cases hpos : 0 < Module.finrank ℝ E
  · let _ : Fact (Module.finrank ℝ E = (Module.finrank ℝ E - 1) + 1) :=
      ⟨(Nat.sub_add_cancel hpos).symm⟩
    simp only [sphereGrad_def (n := Module.finrank ℝ E - 1), Manifold.mgradient_const,
      Pi.zero_apply, map_zero, Submodule.coe_zero]
  · by_cases hc : CompleteSpace E
    · let _ : CompleteSpace E := hc; rw [sphereGrad_eq_orthInf_of_not_pos hpos]
      have hev : sphereZeroHomogExt (fun _ : Metric.sphere (0 : E) 1 ↦ c) =ᶠ[𝓝 (x : E)]
          fun _ ↦ c := by
        filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds
          (ne_zero_of_mem_unit_sphere x)] with z hz using sphereZeroHomogExt_const_of_ne_zero hz
      have hfd : fderiv ℝ (sphereZeroHomogExt (fun _ : Metric.sphere (0 : E) 1 ↦ c)) (x : E) =
          0 := by rw [hev.fderiv_eq]; exact fderiv_const_apply c
      simp only [gradient, hfd, map_zero]
    · exact sphereGrad_eq_zero_of_not_pos_not_complete hpos hc _ x

/-- Constant scalar multiplication rule for `sphereGrad`. -/
@[simp] theorem sphereGrad_const_mul (c : ℝ) (f : Metric.sphere (0 : E) 1 → ℝ)
    (x : Metric.sphere (0 : E) 1) : sphereGrad (fun y ↦ c * f y) x = c • sphereGrad f x := by
  by_cases hpos : 0 < Module.finrank ℝ E
  · let _ : Fact (Module.finrank ℝ E = (Module.finrank ℝ E - 1) + 1) :=
      ⟨(Nat.sub_add_cancel hpos).symm⟩
    change sphereGrad (c • f) x = c • sphereGrad f x
    rw [sphereGrad_def (n := Module.finrank ℝ E - 1), Manifold.mgradient_smul, Pi.smul_apply,
      map_smul, Submodule.coe_smul_of_tower, ← sphereGrad_def (n := Module.finrank ℝ E - 1)]
  · by_cases hc : CompleteSpace E
    · let _ : CompleteSpace E := hc
      rw [sphereGrad_eq_orthInf_of_not_pos hpos, sphereGrad_eq_orthInf_of_not_pos hpos,
        show sphereZeroHomogExt (fun y ↦ c * f y) = c • sphereZeroHomogExt f from
          funext fun z ↦ sphereZeroHomogExt_smul c f z,
        gradient, fderiv_const_smul_field, Pi.smul_apply, map_smul, map_smul]; rfl
    · rw [sphereGrad_eq_zero_of_not_pos_not_complete hpos hc,
        sphereGrad_eq_zero_of_not_pos_not_complete hpos hc, smul_zero]

/-- Negation compatibility of `sphereGrad`. -/
@[simp] theorem sphereGrad_neg (f : Metric.sphere (0 : E) 1 → ℝ) (x : Metric.sphere (0 : E) 1) :
    sphereGrad (fun y ↦ -f y) x = -sphereGrad f x := by
  simpa only [neg_one_mul, neg_one_smul] using sphereGrad_const_mul (-1) f x

/-- Subtractivity of `sphereGrad` at a point of manifold-differentiability. -/
theorem sphereGrad_sub {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    {f g : Metric.sphere (0 : E) 1 → ℝ} {x : Metric.sphere (0 : E) 1}
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ) f x) (hg : MDifferentiableAt (𝓡 n) 𝓘(ℝ) g x) :
    sphereGrad (fun y ↦ f y - g y) x = sphereGrad f x - sphereGrad g x := by
  have hneg : MDifferentiableAt (𝓡 n) 𝓘(ℝ) (fun y ↦ -g y) x := hg.neg
  rw [show (fun y ↦ f y - g y) = fun y ↦ f y + (-g y) from funext fun _ ↦ sub_eq_add_neg _ _,
    sphereGrad_add hf hneg, sphereGrad_neg, sub_eq_add_neg]

section CompleteSpace
variable [CompleteSpace E]

private lemma sphereGrad_restrict_eq_sub_inner_smul {G : E → ℝ} {x : Metric.sphere (0 : E) 1}
    (hG : DifferentiableAt ℝ G (x : E)) :
    sphereGrad (fun y : Metric.sphere (0 : E) 1 ↦ G y.1) x =
      gradient G (x : E) - ⟪gradient G (x : E), (x : E)⟫ • (x : E) := by
  by_cases hpos : 0 < Module.finrank ℝ E
  · let _ : Fact (Module.finrank ℝ E = (Module.finrank ℝ E - 1) + 1) :=
      ⟨(Nat.sub_add_cancel hpos).symm⟩
    exact sphereGrad_restrict_eq_sub_inner_smul_of_fact (Module.finrank ℝ E - 1) hG
  · rw [sphereGrad_eq_orthInf_of_not_pos hpos]
    have hx0 : (x : E) ≠ 0 := ne_zero_of_mem_unit_sphere x
    have hnx : ‖(x : E)‖ = 1 := norm_eq_of_mem_sphere x
    have hnorm_inv : HasFDerivAt (fun z : E ↦ ‖z‖⁻¹ • z)
        (ContinuousLinearMap.id ℝ E - (innerSL ℝ (x : E)).smulRight (x : E)) (x : E) := by
      have h1 : HasFDerivAt (fun z : E ↦ ‖z‖⁻¹) (-innerSL ℝ (x : E)) (x : E) :=
        ((hasDerivAt_inv (by rw [hnx]; exact one_ne_zero)).comp_hasFDerivAt (x : E)
          (hasFDerivAt_norm_hilbert_aux hx0)).congr_fderiv (by
            ext v; simp only [hnx, inv_one, one_pow, innerSL_apply_apply, one_smul, neg_smul,
              neg_apply])
      refine (h1.smul (hasFDerivAt_id (x : E))).congr_fderiv ?_
      ext v; simp only [hnx, inv_one, one_smul, add_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, neg_apply, sub_apply, neg_smul]
      abel
    have hev : sphereZeroHomogExt (fun y : Metric.sphere (0 : E) 1 ↦ G y.1) =ᶠ[𝓝 (x : E)]
        fun z : E ↦ G (‖z‖⁻¹ • z) := by
      filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx0] with z hz
      exact sphereZeroHomogExt_of_ne_zero hz
    have hG' : HasFDerivAt G (fderiv ℝ G (x : E)) (‖(x : E)‖⁻¹ • (x : E)) := by
      rw [hnx, inv_one, one_smul]; exact hG.hasFDerivAt
    have hcomp := HasFDerivAt.comp (g := G) (f := fun z : E ↦ ‖z‖⁻¹ • z) (x : E) hG' hnorm_inv
    have hgrad_ext : gradient (sphereZeroHomogExt (fun y : Metric.sphere (0 : E) 1 ↦ G y.1))
        (x : E) = gradient G (x : E) - ⟪gradient G (x : E), (x : E)⟫ • (x : E) := by
      apply (InnerProductSpace.toDual ℝ E).injective
      rw [toDual_gradient, hev.fderiv_eq]
      change fderiv ℝ (G ∘ fun z : E ↦ ‖z‖⁻¹ • z) (x : E) = _
      rw [hcomp.fderiv]; ext v
      have hdual (u : E) : fderiv ℝ G (x : E) u = ⟪gradient G (x : E), u⟫ := by
        rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]
      simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, map_sub, map_smul, smul_apply,
        InnerProductSpace.toDual_apply_apply, smul_eq_mul, hdual, real_inner_comm v (x : E),
        inner_sub_right, real_inner_smul_right]
      ring
    have hmem : gradient G (x : E) - ⟪gradient G (x : E), (x : E)⟫ • (x : E) ∈ (ℝ ∙ (x : E))ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hnx, one_pow, mul_one, sub_self]
    rw [hgrad_ext, (ℝ ∙ (x : E))ᗮ.starProjection_eq_self_iff.mpr hmem]

/-- Ambient spherical gradient of the height function `q ↦ ⟪a, (q : E)⟫`. -/
theorem sphereGrad_inner_coe (a : E) (x : Metric.sphere (0 : E) 1) :
    sphereGrad (fun q ↦ ⟪a, (q : E)⟫) x = a - ⟪a, (x : E)⟫ • (x : E) := by
  have hdiff : DifferentiableAt ℝ (fun z : E ↦ ⟪a, z⟫) (x : E) :=
    (InnerProductSpace.toDual ℝ E a).differentiableAt
  have hgrad : gradient (fun z : E ↦ ⟪a, z⟫) (x : E) = a :=
    (hasGradientAt_iff_hasFDerivAt.mpr (InnerProductSpace.toDual ℝ E a).hasFDerivAt).gradient
  rw [sphereGrad_restrict_eq_sub_inner_smul hdiff, hgrad]

/-- Ambient spherical gradient of the height function `q ↦ ⟪(q : E), a⟫`. -/
theorem sphereGrad_inner_coe_right (a : E) (x : Metric.sphere (0 : E) 1) :
    sphereGrad (fun q ↦ ⟪(q : E), a⟫) x = a - ⟪(x : E), a⟫ • (x : E) := by
  rw [show (fun q : Metric.sphere (0 : E) 1 ↦ ⟪(q : E), a⟫) =
    fun q : Metric.sphere (0 : E) 1 ↦ ⟪a, (q : E)⟫ from funext fun q ↦ real_inner_comm a (q : E),
    sphereGrad_inner_coe, real_inner_comm]

/-- Positive `1`-homogeneity decomposition: for `H : E → ℝ` positively `1`-homogeneous on `E` and
differentiable at `(x : E)` (`x ∈ S^n`), `gradient H (x : E)` decomposes orthogonally into
`sphereGrad (fun y ↦ H y.1) x` and `H (x : E) • (x : E)`. -/
theorem gradient_eq_sphereGrad_add_smul {H : E → ℝ}
    (hH_hom : ∀ z (c : ℝ), 0 ≤ c → H (c • z) = c * H z) {x : Metric.sphere (0 : E) 1}
    (hH : DifferentiableAt ℝ H (x : E)) :
    gradient H (x : E) = sphereGrad (fun y ↦ H y.1) x + H (x : E) • (x : E) := by
  have heuler : ⟪gradient H (x : E), (x : E)⟫ = H (x : E) := by
    have hL : HasDerivAt (fun t : ℝ ↦ H (t • (x : E))) (fderiv ℝ H (x : E) (x : E)) 1 := by
      have hd : HasFDerivAt H (fderiv ℝ H (x : E)) ((1 : ℝ) • (x : E)) := by
        rw [one_smul]; exact hH.hasFDerivAt
      exact hd.comp_hasDerivAt (1 : ℝ) (((hasDerivAt_id (1 : ℝ)).smul_const (x : E)).congr_deriv
        (one_smul ℝ (x : E)))
    have hev : (fun t : ℝ ↦ t * H (x : E)) =ᶠ[𝓝 (1 : ℝ)] fun t : ℝ ↦ H (t • (x : E)) := by
      filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht using (hH_hom (x : E) t ht.le).symm
    rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient,
      (hL.congr_of_eventuallyEq hev).unique
        (((hasDerivAt_id (1 : ℝ)).mul_const (H (x : E))).congr_deriv (one_mul _))]
  rw [sphereGrad_restrict_eq_sub_inner_smul hH, heuler, sub_add_cancel]

/-- Pythagorean norm identity for the gradient of a positively `1`-homogeneous function at
`x ∈ S^n`. -/
theorem norm_gradient_sq_eq_norm_sphereGrad_sq_add_sq {H : E → ℝ}
    (hH_hom : ∀ z (c : ℝ), 0 ≤ c → H (c • z) = c * H z) {x : Metric.sphere (0 : E) 1}
    (hH : DifferentiableAt ℝ H (x : E)) :
    ‖gradient H (x : E)‖ ^ 2 = ‖sphereGrad (fun y ↦ H y.1) x‖ ^ 2 + (H (x : E)) ^ 2 := by
  rw [gradient_eq_sphereGrad_add_smul hH_hom hH, norm_add_sq_real, real_inner_smul_right,
    inner_sphereGrad_self_right, mul_zero, mul_zero, add_zero, norm_smul,
    norm_eq_of_mem_sphere x, mul_one, Real.norm_eq_abs, sq_abs]

end CompleteSpace
end SmoothnessAndCalculus

/-! ### Section 4: Spherical height integration by parts and `C^∞` approximation -/
section EuclideanSphere

private def radialAnnulusProfile (r : ℝ) : ℝ :=
  Real.smoothTransition (4 * r - 1) * Real.smoothTransition (4 - 2 * r)

private lemma contDiff_radialAnnulusProfile : ContDiff ℝ ∞ radialAnnulusProfile :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))

private lemma radialAnnulusProfile_nonneg (r : ℝ) : 0 ≤ radialAnnulusProfile r :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma radialAnnulusProfile_eq_zero_of_le {r : ℝ} (hr : r ≤ 1 / 4) :
    radialAnnulusProfile r = 0 := by
  rw [radialAnnulusProfile,
    Real.smoothTransition.zero_of_nonpos (show 4 * r - 1 ≤ 0 by linarith), zero_mul]

private lemma radialAnnulusProfile_eq_zero_of_ge {r : ℝ} (hr : 2 ≤ r) :
    radialAnnulusProfile r = 0 := by
  rw [radialAnnulusProfile,
    Real.smoothTransition.zero_of_nonpos (show 4 - 2 * r ≤ 0 by linarith), mul_zero]

private lemma radialAnnulusProfile_eq_one {r : ℝ} (hr1 : 1 / 2 ≤ r) (hr2 : r ≤ 3 / 2) :
    radialAnnulusProfile r = 1 := by
  rw [radialAnnulusProfile, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]

private def radialAnnulusCutoff {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  radialAnnulusProfile ‖z‖

private lemma contDiff_radialAnnulusCutoff {n : ℕ} :
    ContDiff ℝ ∞ (radialAnnulusCutoff (n := n)) := by
  rw [contDiff_iff_contDiffAt]; intro z; by_cases hz : ‖z‖ < 1 / 4
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with y hy
    exact radialAnnulusProfile_eq_zero_of_le hy.le
  · exact contDiff_radialAnnulusProfile.contDiffAt.comp z
      (contDiffAt_norm ℝ fun h0 ↦ hz (by rw [h0, norm_zero]; norm_num))

private lemma hasCompactSupport_radialAnnulusCutoff {n : ℕ} :
    HasCompactSupport (radialAnnulusCutoff (n := n)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2) fun z hz ↦ ?_
  by_contra hnot; rw [mem_closedBall_zero_iff, not_le] at hnot
  exact Function.mem_support.mp hz (radialAnnulusProfile_eq_zero_of_ge hnot.le)

private lemma tsupport_radialAnnulusCutoff_subset {n : ℕ} :
    tsupport (radialAnnulusCutoff (n := n)) ⊆ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  have hsub : Function.support (radialAnnulusCutoff (n := n)) ⊆
      (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 4))ᶜ := fun z hz hball ↦
    Function.mem_support.mp hz (radialAnnulusProfile_eq_zero_of_le (mem_ball_zero_iff.mp hball).le)
  refine (closure_minimal hsub isOpen_ball.isClosed_compl).trans fun z hz h0 ↦ ?_
  rw [mem_singleton_iff.mp h0] at hz; exact hz (mem_ball_self (by norm_num))

/-- Spherical height integration by parts on `EuclideanSpace ℝ (Fin (n + 1))`: for every `C^1`
function `φ` on `S^n` and every ambient vector `w`,
`n * ∫_{S^n} φ(x) ⟪x, w⟫ dμ(x) = ∫_{S^n} ⟪sphereGrad φ x, w⟫ dμ(x)`. -/
theorem integral_sphere_mul_inner_eq_integral_inner_sphereGrad {n : ℕ}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hφ : ContMDiff (𝓡 n) 𝓘(ℝ) 1 φ) (w : EuclideanSpace ℝ (Fin (n + 1))) :
    (n : ℝ) * ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        φ x * ⟪(x : EuclideanSpace ℝ (Fin (n + 1))), w⟫
          ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere =
      ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ⟪sphereGrad φ x, w⟫
        ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let _ : Fact (Module.finrank ℝ E = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  let μS := (MeasureTheory.volume : Measure E).toSphere
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [Nat.cast_zero, zero_mul]; symm
    refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_); dsimp only [Pi.zero_apply]
    have htop : (ℝ ∙ (x : E)) = ⊤ := Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_singleton (ne_zero_of_mem_unit_sphere x), finrank_euclideanSpace_fin])
    have hmem := sphereGrad_mem_orthogonal φ x
    rw [htop, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hmem
    rw [hmem, inner_zero_left]
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  let g : E → ℝ := sphereZeroHomogExt φ
  have hg := contMDiff_sphere_iff_contDiffOn_sphereZeroHomogExt.mp hφ
  let Φ : E → ℝ := fun z ↦ radialAnnulusCutoff z * g z
  have hΦ : ContDiff ℝ 1 Φ := by
    simpa only [Φ, smul_eq_mul] using hg.contDiff_smul_of_tsupport_subset
      isClosed_singleton.isOpen_compl (contDiff_radialAnnulusCutoff.of_le (by simp)).contDiffOn
      tsupport_radialAnnulusCutoff_subset
  have hΦ_supp : HasCompactSupport Φ := hasCompactSupport_radialAnnulusCutoff.mul_right
  have hzero : ∫ z : E, fderiv ℝ Φ z w = 0 :=
    integral_fderiv_apply_eq_zero_of_hasCompactSupport hΦ hΦ_supp w
  have hint_Φ : Integrable (fun z : E ↦ fderiv ℝ Φ z w) volume :=
    integrable_fderiv_apply_of_hasCompactSupport hΦ hΦ_supp w
  rw [integral_eq_integral_Ioi_integral_toSphere _ hint_Φ, finrank_euclideanSpace_fin,
    Nat.add_sub_cancel] at hzero
  set A : ℝ := ∫ x : Metric.sphere (0 : E) 1, ⟪sphereGrad φ x, w⟫ ∂μS
  set B : ℝ := ∫ x : Metric.sphere (0 : E) 1, φ x * ⟪(x : E), w⟫ ∂μS
  have hint_A : Integrable (fun x : Metric.sphere (0 : E) 1 ↦ ⟪sphereGrad φ x, w⟫) μS :=
    ((continuous_sphereGrad hφ).inner continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_B : Integrable (fun x : Metric.sphere (0 : E) 1 ↦ φ x * ⟪(x : E), w⟫) μS :=
    (hφ.continuous.mul (continuous_subtype_val.inner continuous_const))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hray (r : ℝ) (hr : 0 < r) (x : Metric.sphere (0 : E) 1) :
      fderiv ℝ Φ (r • (x : E)) w = radialAnnulusProfile r * r⁻¹ * ⟪sphereGrad φ x, w⟫ +
        deriv radialAnnulusProfile r * (φ x * ⟪(x : E), w⟫) := by
    have hrx : r • (x : E) ≠ 0 := smul_ne_zero hr.ne' (ne_zero_of_mem_unit_sphere x)
    have hnrx : ‖r • (x : E)‖ = r := by
      rw [norm_smul, norm_eq_of_mem_sphere x, mul_one, Real.norm_of_nonneg hr.le]
    have hd_cut : HasFDerivAt (radialAnnulusCutoff (n := n))
        ((deriv radialAnnulusProfile r) • (r⁻¹ • innerSL ℝ (r • (x : E)))) (r • (x : E)) := by
      have hd1 : HasDerivAt radialAnnulusProfile (deriv radialAnnulusProfile r) ‖r • (x : E)‖ := by
        rw [hnrx]; exact (contDiff_radialAnnulusProfile.differentiable (by simp) r).hasDerivAt
      exact hd1.comp_hasFDerivAt (r • (x : E))
        ((hasFDerivAt_norm_hilbert_aux hrx).congr_fderiv (by rw [hnrx]))
    have hd_g : DifferentiableAt ℝ g (r • (x : E)) :=
      (hg.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hrx)).differentiableAt one_ne_zero
    have hval := congrArg (fun L : E →L[ℝ] ℝ ↦ L w) (hd_cut.mul hd_g.hasFDerivAt).fderiv
    simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul] at hval
    have hgrad_g : fderiv ℝ g (r • (x : E)) w = r⁻¹ * ⟪sphereGrad φ x, w⟫ := by
      rw [show fderiv ℝ g (r • (x : E)) w = ⟪gradient g (r • (x : E)), w⟫ by
        rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient],
        gradient_sphereZeroHomogExt_smul_of_pos hr ((hφ x).mdifferentiableAt one_ne_zero),
        real_inner_smul_left]
    have hg_rx : g (r • (x : E)) = φ x := by
      dsimp only [g]; rw [sphereZeroHomogExt_smul_of_pos hr, sphereZeroHomogExt_coe_sphere]
    change fderiv ℝ (radialAnnulusCutoff * g) (r • (x : E)) w = _
    rw [hval, show radialAnnulusCutoff (r • (x : E)) = radialAnnulusProfile r by
      rw [radialAnnulusCutoff, hnrx], hgrad_g, hg_rx, real_inner_smul_left]; field_simp [hr.ne']
  let h_rad : ℝ → ℝ := fun r ↦
    r ^ (n - 1) * radialAnnulusProfile r * A + r ^ n * deriv radialAnnulusProfile r * B
  have hinner (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      r ^ n • (∫ x : Metric.sphere (0 : E) 1, fderiv ℝ Φ (r • (x : E)) w ∂μS) = h_rad r := by
    have hrpos : 0 < r := hr
    rw [show (fun x : Metric.sphere (0 : E) 1 ↦ fderiv ℝ Φ (r • (x : E)) w) =
      fun x ↦ (radialAnnulusProfile r * r⁻¹) * ⟪sphereGrad φ x, w⟫ +
        (deriv radialAnnulusProfile r) * (φ x * ⟪(x : E), w⟫) from funext (hray r hrpos),
      integral_add (hint_A.const_mul _) (hint_B.const_mul _), integral_const_mul,
      integral_const_mul, smul_eq_mul]
    have hrpow : r ^ n * r⁻¹ = r ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ]
      exact mul_inv_cancel_right₀ hrpos.ne' _
    dsimp only [h_rad, A, B]; linear_combination (radialAnnulusProfile r * A) * hrpow
  rw [setIntegral_congr_fun measurableSet_Ioi hinner] at hzero
  have hIoi_eq : (∫ r in Ioi (0 : ℝ), h_rad r) = ∫ r in (0 : ℝ)..3, h_rad r := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi]
    congr 1; ext r
    by_cases hr0 : 0 < r
    · by_cases hr3 : r ≤ 3
      · rw [indicator_of_mem (mem_Ioi.mpr hr0), indicator_of_mem (mem_Ioc.mpr ⟨hr0, hr3⟩)]
      · rw [indicator_of_mem (mem_Ioi.mpr hr0),
          indicator_of_notMem (show r ∉ Ioc (0 : ℝ) 3 from fun h ↦ hr3 h.2)]
        have hev : radialAnnulusProfile =ᶠ[𝓝 r] fun _ ↦ 0 := by
          filter_upwards [Ioi_mem_nhds (show (2 : ℝ) < r by linarith)] with s hs
          exact radialAnnulusProfile_eq_zero_of_ge hs.le
        simp only [h_rad, radialAnnulusProfile_eq_zero_of_ge (show (2 : ℝ) ≤ r by linarith),
          hev.deriv_eq, deriv_const, mul_zero, zero_mul, add_zero]
    · rw [indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr0),
        indicator_of_notMem (show r ∉ Ioc (0 : ℝ) 3 from fun h ↦ hr0 h.1)]
  rw [hIoi_eq] at hzero
  have hcont1 : Continuous fun r : ℝ ↦ r ^ (n - 1) * radialAnnulusProfile r :=
    (continuous_pow (n - 1)).mul contDiff_radialAnnulusProfile.continuous
  have hcont2 : Continuous fun r : ℝ ↦ r ^ n * deriv radialAnnulusProfile r :=
    (continuous_pow n).mul (contDiff_radialAnnulusProfile.continuous_deriv (by simp))
  have hint1 : IntervalIntegrable (fun r ↦ r ^ (n - 1) * radialAnnulusProfile r * A) volume 0 3 :=
    (hcont1.mul continuous_const).intervalIntegrable 0 3
  have hint2 : IntervalIntegrable (fun r ↦ r ^ n * deriv radialAnnulusProfile r * B) volume 0 3 :=
    (hcont2.mul continuous_const).intervalIntegrable 0 3
  dsimp only [h_rad] at hzero
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const] at hzero
  have hibp : (∫ r in (0 : ℝ)..3, r ^ n * deriv radialAnnulusProfile r) =
      -(n : ℝ) * ∫ r in (0 : ℝ)..3, r ^ (n - 1) * radialAnnulusProfile r := by
    have hint_n1 : IntervalIntegrable
        (fun r ↦ (n : ℝ) * (r ^ (n - 1) * radialAnnulusProfile r)) volume 0 3 :=
      (continuous_const.mul hcont1).intervalIntegrable 0 3
    have hint_n2 : IntervalIntegrable (fun r ↦ r ^ n * deriv radialAnnulusProfile r) volume 0 3 :=
      hcont2.intervalIntegrable 0 3
    have hftc : (∫ r in (0 : ℝ)..3, ((n : ℝ) * (r ^ (n - 1) * radialAnnulusProfile r) +
        r ^ n * deriv radialAnnulusProfile r)) =
        (3 : ℝ) ^ n * radialAnnulusProfile 3 - (0 : ℝ) ^ n * radialAnnulusProfile 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun r : ℝ ↦ r ^ n * radialAnnulusProfile r) (fun r _ ↦ ?_) (hint_n1.add hint_n2)
      exact ((hasDerivAt_pow n r).mul
        (contDiff_radialAnnulusProfile.differentiable (by simp) r).hasDerivAt).congr_deriv (by ring)
    rw [radialAnnulusProfile_eq_zero_of_ge (by norm_num),
      radialAnnulusProfile_eq_zero_of_le (by norm_num), mul_zero, mul_zero, sub_self,
      intervalIntegral.integral_add hint_n1 hint_n2, intervalIntegral.integral_const_mul] at hftc
    linarith
  set I : ℝ := ∫ r in (0 : ℝ)..3, r ^ (n - 1) * radialAnnulusProfile r
  have hI_pos : 0 < I := by
    refine intervalIntegral.integral_pos (by norm_num) hcont1.continuousOn
      (fun r hr ↦ mul_nonneg (pow_nonneg hr.1.le _) (radialAnnulusProfile_nonneg r))
      ⟨1, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [one_pow, one_mul, radialAnnulusProfile_eq_one (by norm_num) (by norm_num)]
    exact zero_lt_one
  rw [hibp] at hzero
  rcases mul_eq_zero.mp (show I * (A - (n : ℝ) * B) = 0 by linarith) with hI0 | hAB
  · exact absurd hI0 hI_pos.ne'
  · linarith

/-- Vector-valued spherical height integration by parts on `EuclideanSpace ℝ (Fin (n + 1))`: for
every `C^1` function `φ` on `S^n`, `n • ∫_{S^n} φ(x) • x dμ(x) = ∫_{S^n} sphereGrad φ x dμ(x)`. -/
theorem integral_sphere_smul_coe_eq_integral_sphereGrad {n : ℕ}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hφ : ContMDiff (𝓡 n) 𝓘(ℝ) 1 φ) :
    (n : ℝ) • ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        φ x • (x : EuclideanSpace ℝ (Fin (n + 1)))
          ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere =
      ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, sphereGrad φ x
        ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let _ : Fact (Module.finrank ℝ E = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  let μS := (MeasureTheory.volume : Measure E).toSphere
  have hint_lhs : Integrable (fun x : Metric.sphere (0 : E) 1 ↦ φ x • (x : E)) μS :=
    (hφ.continuous.smul continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_rhs : Integrable (fun x : Metric.sphere (0 : E) 1 ↦ sphereGrad φ x) μS :=
    (continuous_sphereGrad hφ).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply ext_inner_right ℝ; intro w
  have hlhs : ⟪(n : ℝ) • ∫ x : Metric.sphere (0 : E) 1, φ x • (x : E) ∂μS, w⟫ =
      (n : ℝ) * ∫ x : Metric.sphere (0 : E) 1, φ x * ⟪(x : E), w⟫ ∂μS := by
    rw [real_inner_smul_left, real_inner_comm w, ← innerSL_apply_apply ℝ w,
      ← (innerSL ℝ w).integral_comp_comm hint_lhs]
    congr 1; exact integral_congr_ae (ae_of_all _ fun x ↦ by
      simp only [innerSL_apply_apply, real_inner_comm _ w, real_inner_smul_left])
  have hrhs : ⟪∫ x : Metric.sphere (0 : E) 1, sphereGrad φ x ∂μS, w⟫ =
      ∫ x : Metric.sphere (0 : E) 1, ⟪sphereGrad φ x, w⟫ ∂μS := by
    rw [real_inner_comm w, ← innerSL_apply_apply ℝ w,
      ← (innerSL ℝ w).integral_comp_comm hint_rhs]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      simp only [innerSL_apply_apply, real_inner_comm _ w])
  rw [hlhs, hrhs]; exact integral_sphere_mul_inner_eq_integral_inner_sphereGrad hφ w

/-- Smooth `C^∞` approximation in `C^1(S^n)`: every `C^1` function on
`Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1` can be approximated arbitrarily closely in
both uniform norm and ambient spherical gradient norm by a `C^∞` function on `S^n`. -/
theorem exists_contMDiff_infty_approx_contMDiff_one {n : ℕ}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ g ∧
      ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        |g x - f x| < ε ∧ ‖sphereGrad g x - sphereGrad f x‖ < ε := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let _ : Fact (Module.finrank ℝ E = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hf_ext := contMDiff_sphere_iff_contDiffOn_sphereZeroHomogExt.mp hf
  let F : E → ℝ := fun z ↦ radialAnnulusCutoff z * sphereZeroHomogExt f z
  have hF : ContDiff ℝ 1 F := by
    simpa only [F, smul_eq_mul] using hf_ext.contDiff_smul_of_tsupport_subset
      isClosed_singleton.isOpen_compl (contDiff_radialAnnulusCutoff.of_le (by simp)).contDiffOn
      tsupport_radialAnnulusCutoff_subset
  have hF_supp : HasCompactSupport F := hasCompactSupport_radialAnnulusCutoff.mul_right
  obtain ⟨δ₁, hδ₁, hF_close⟩ := Metric.uniformContinuous_iff.mp
    (hF_supp.uniformContinuous_of_continuous hF.continuous) (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hdF_close⟩ := Metric.uniformContinuous_iff.mp
    ((hF_supp.fderiv ℝ).uniformContinuous_of_continuous (hF.continuous_fderiv one_ne_zero))
    (ε / 2) (half_pos hε)
  let δ : ℝ := min δ₁ δ₂; have hδ : 0 < δ := lt_min hδ₁ hδ₂
  let B : ContDiffBump (0 : E) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let G : E → ℝ := B.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F
  have hG_smooth : ContDiff ℝ ∞ G := B.hasCompactSupport_normed.contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) B.contDiff_normed hF.continuous.locallyIntegrable
  refine ⟨fun x ↦ G (x : E),
    contMDiff_restrict_sphere_of_contDiffOn (ContDiff.contDiffOn hG_smooth), fun x ↦ ?_⟩
  have hF_sph : ∀ y : Metric.sphere (0 : E) 1, F (y : E) = f y := fun y ↦ by
    dsimp only [F, radialAnnulusCutoff]
    rw [norm_eq_of_mem_sphere y, radialAnnulusProfile_eq_one (by norm_num) (by norm_num),
      one_mul, sphereZeroHomogExt_coe_sphere]
  refine ⟨?_, ?_⟩
  · have hdist : dist (G (x : E)) (F (x : E)) ≤ ε / 2 :=
      B.dist_normed_convolution_le (μ := volume) hF.continuous.aestronglyMeasurable fun z hz ↦
        (hF_close (lt_of_lt_of_le hz (min_le_left δ₁ δ₂))).le
    rw [← hF_sph x, ← Real.dist_eq]; exact lt_of_le_of_lt hdist (half_lt_self hε)
  · have hfderiv_G : fderiv ℝ G (x : E) =
        (B.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fderiv ℝ F) (x : E) := by
      have hρ_loc : LocallyIntegrable (B.normed volume) volume :=
        (B.contDiff_normed (n := ⊤)).continuous.locallyIntegrable
      have hconv := hF_supp.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
        hρ_loc (hF.of_le le_rfl) (x : E)
      rw [hconv.fderiv, show (ContinuousLinearMap.lsmul ℝ ℝ).precompR E =
        ContinuousLinearMap.lsmul ℝ ℝ (E := E →L[ℝ] ℝ) by ext; rfl]
    have hdist_d : dist (fderiv ℝ G (x : E)) (fderiv ℝ F (x : E)) ≤ ε / 2 := by
      rw [hfderiv_G]
      exact B.dist_normed_convolution_le (μ := volume)
        (hF.continuous_fderiv one_ne_zero).aestronglyMeasurable fun z hz ↦
        (hdF_close (lt_of_lt_of_le hz (min_le_right δ₁ δ₂))).le
    conv_lhs => rw [show f = fun y : Metric.sphere (0 : E) 1 ↦ F (y : E) from
      funext fun y ↦ (hF_sph y).symm]
    rw [sphereGrad_restrict_eq_sub_inner_smul (hG_smooth.differentiable (by simp) (x : E)),
      sphereGrad_restrict_eq_sub_inner_smul (hF.differentiable one_ne_zero (x : E))]
    set v : E := gradient G (x : E) - gradient F (x : E)
    rw [show (gradient G (x : E) - ⟪gradient G (x : E), (x : E)⟫ • (x : E)) -
        (gradient F (x : E) - ⟪gradient F (x : E), (x : E)⟫ • (x : E)) =
        v - ⟪v, (x : E)⟫ • (x : E) by dsimp only [v]; rw [inner_sub_left, sub_smul]; abel]
    have hsq : ‖v - ⟪v, (x : E)⟫ • (x : E)‖ * ‖v - ⟪v, (x : E)⟫ • (x : E)‖ ≤ ‖v‖ * ‖v‖ := by
      rw [← sq, ← sq, norm_sub_sq_real, real_inner_smul_right, norm_smul,
        norm_eq_of_mem_sphere x, mul_one, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg ⟪v, (x : E)⟫]
    calc ‖v - ⟪v, (x : E)⟫ • (x : E)‖ ≤ ‖v‖ := nonneg_le_nonneg_of_sq_le_sq (norm_nonneg v) hsq
      _ = ‖fderiv ℝ G (x : E) - fderiv ℝ F (x : E)‖ := by
          simp only [v, gradient, ← map_sub, LinearIsometryEquiv.norm_map]
      _ = dist (fderiv ℝ G (x : E)) (fderiv ℝ F (x : E)) := (dist_eq_norm _ _).symm
      _ ≤ ε / 2 := hdist_d
      _ < ε := half_lt_self hε

end EuclideanSphere

/-! ### Section 5: Concrete non-vacuity evaluations on `S^1` and `S^2` -/

section ConcreteWitnesses

/-- Concrete evaluation on `S^1`: the zero-homogeneous extension of the first-coordinate height
function `q ↦ ⟪e₀, q⟫` takes the value `1` along the positive ray `3 • e₀`. -/
theorem sphereZeroHomogExt_inner_single_fin_two :
    sphereZeroHomogExt
      (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        ⟪EuclideanSpace.single 0 (1 : ℝ), (q : EuclideanSpace ℝ (Fin 2))⟫)
      ((3 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) = 1 := by
  have he₀_norm : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 :=
    EuclideanSpace.orthonormal_single.1 0
  rw [sphereZeroHomogExt_smul_of_pos (by norm_num : (0 : ℝ) < 3),
    sphereZeroHomogExt_coe_sphere _ ⟨EuclideanSpace.single 0 1,
      mem_sphere_zero_iff_norm.mpr he₀_norm⟩,
    real_inner_self_eq_norm_sq, he₀_norm, one_pow]

/-- Concrete evaluation on `S^1`: at `e₀ = (1, 0) ∈ S^1`, the ambient spherical gradient of the
orthogonal height function `q ↦ ⟪e₁, q⟫` is the unit tangent vector `e₁ = (0, 1)`. -/
theorem sphereGrad_inner_single_fin_two :
    sphereGrad
      (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        ⟪EuclideanSpace.single 1 (1 : ℝ), (q : EuclideanSpace ℝ (Fin 2))⟫)
      ⟨EuclideanSpace.single 0 (1 : ℝ),
        mem_sphere_zero_iff_norm.mpr (EuclideanSpace.orthonormal_single.1 0)⟩ =
      EuclideanSpace.single 1 (1 : ℝ) := by
  rw [sphereGrad_inner_coe]
  have horth : ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ),
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫ = 0 := by
    rw [EuclideanSpace.inner_single_left, PiLp.single_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by decide), mul_zero]
  rw [horth, zero_smul, sub_zero]

/-- Concrete evaluation on `S^2`: applying spherical height integration by parts to the coordinate
height `φ(x) = ⟪e₀, x⟫` along `w = e₀` yields the exact second-moment identity
`3 * ∫_{S^2} ⟪x, e₀⟫^2 dμ(x) = μ(S^2)`. -/
theorem three_mul_integral_sphere_inner_sq_fin_three :
    3 * ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ⟪(x : EuclideanSpace ℝ (Fin 3)), EuclideanSpace.single 0 (1 : ℝ)⟫ ^ 2
          ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real Set.univ := by
  let E := EuclideanSpace ℝ (Fin 3)
  let _ : Fact (Module.finrank ℝ E = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let μS := (MeasureTheory.volume : Measure E).toSphere
  let e₀ : E := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := EuclideanSpace.orthonormal_single.1 0
  let φ : Metric.sphere (0 : E) 1 → ℝ := fun x ↦ ⟪e₀, (x : E)⟫
  have hφ : ContMDiff (𝓡 2) 𝓘(ℝ) 1 φ :=
    contMDiff_restrict_sphere_of_contDiffOn (innerSL ℝ e₀).contDiff.contDiffOn
  have hibp := integral_sphere_mul_inner_eq_integral_inner_sphereGrad hφ e₀
  have hlhs : (∫ x : Metric.sphere (0 : E) 1, φ x * ⟪(x : E), e₀⟫ ∂μS) =
      ∫ x : Metric.sphere (0 : E) 1, ⟪(x : E), e₀⟫ ^ 2 ∂μS :=
    integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only [φ]; rw [real_inner_comm e₀, sq])
  have hrhs_pt (x : Metric.sphere (0 : E) 1) : ⟪sphereGrad φ x, e₀⟫ = 1 - ⟪(x : E), e₀⟫ ^ 2 := by
    dsimp only [φ]; rw [sphereGrad_inner_coe, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he₀_norm, one_pow, real_inner_comm e₀, sq]
  have hint_sq : Integrable (fun x : Metric.sphere (0 : E) 1 ↦ ⟪(x : E), e₀⟫ ^ 2) μS :=
    ((continuous_subtype_val.inner continuous_const).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_const : Integrable (fun _ : Metric.sphere (0 : E) 1 ↦ (1 : ℝ)) μS :=
    continuous_const.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrhs : (∫ x : Metric.sphere (0 : E) 1, ⟪sphereGrad φ x, e₀⟫ ∂μS) =
      μS.real Set.univ - ∫ x : Metric.sphere (0 : E) 1, ⟪(x : E), e₀⟫ ^ 2 ∂μS := by
    rw [integral_congr_ae (ae_of_all _ hrhs_pt), integral_sub hint_const hint_sq, integral_const,
      smul_eq_mul, mul_one]
  rw [hlhs, hrhs, Nat.cast_ofNat] at hibp; linarith

end ConcreteWitnesses

end Metric
