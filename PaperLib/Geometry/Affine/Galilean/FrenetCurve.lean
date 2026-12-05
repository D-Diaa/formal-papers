module

public import PaperLib.Geometry.Affine.Galilean.Metric

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Admissible Curves, Orthonormal Trihedra, and Galilean Frenet Equations

This module develops the differential geometry of admissible curves, Galilean arc-length
parameterizations, orthonormal moving trihedra, and the Galilean Frenet–Serret equations in
three-dimensional Galilean space $\mathbb{G}_3$. All results are proved under standard Lean axioms.

- Admissible curves with nowhere-isotropic velocity (`PaperLib.GalileanSpace.IsAdmissibleCurve`),
  Galilean speed (`PaperLib.GalileanSpace.galileanSpeed`), coordinate arc-length curves
  $\Gamma_{y, z}(s) = (s, y(s), z(s))$ (`PaperLib.GalileanSpace.arcCurve`,
  `PaperLib.GalileanSpace.IsArcLengthCurve`), and first, second, and third jet formulas into the
  Euclidean isotropic subspace `PaperLib.GalileanSpace.isotropicSubmodule`.
- Galilean curvature (`PaperLib.GalileanSpace.galileanCurvature`), Galilean torsion
  (`PaperLib.GalileanSpace.galileanTorsion`), and the moving Frenet frame
  (`PaperLib.GalileanSpace.frenetTangent`, `PaperLib.GalileanSpace.frenetNormal`,
  `PaperLib.GalileanSpace.frenetBinormal`) with explicit coordinate formulas along $C^2$ and
  $C^3$ arc-length curves.
- Positively oriented Galilean orthonormal trihedra
  (`PaperLib.GalileanSpace.IsGalileanOrthonormalTrihedron`), unimodularity and cyclic Galilean
  cross-product identities, the $3 \times 3$ Galilean Frenet matrix
  (`PaperLib.GalileanSpace.galileanFrenetMatrix`), and the calculus-level Galilean Frenet
  differential equations along arbitrary $C^2$ and $C^3$ arc-length curves at points of
  nonvanishing curvature.

## Main definitions

- `PaperLib.GalileanSpace.IsAdmissibleCurve`, `PaperLib.GalileanSpace.galileanSpeed`,
  `PaperLib.GalileanSpace.arcCurve`, `PaperLib.GalileanSpace.IsArcLengthCurve`: admissible curves,
  Galilean speed, and Galilean arc-length parameterization in $\mathbb{G}_3$.
- `PaperLib.GalileanSpace.galileanCurvature`, `PaperLib.GalileanSpace.galileanTorsion`,
  `PaperLib.GalileanSpace.frenetTangent`, `PaperLib.GalileanSpace.frenetNormal`,
  `PaperLib.GalileanSpace.frenetBinormal`: Galilean curvature, torsion, and Frenet frame vectors.
- `PaperLib.GalileanSpace.IsGalileanOrthonormalTrihedron`,
  `PaperLib.GalileanSpace.galileanFrenetMatrix`: positively oriented Galilean orthonormal
  trihedra and the $3 \times 3$ Galilean Frenet matrix.

## Main results

- `PaperLib.GalileanSpace.IsAdmissibleCurve.galileanSpeed_pos`,
  `PaperLib.GalileanSpace.isArcLengthCurve_iff_eq_arcCurve`,
  `PaperLib.GalileanSpace.deriv_arcCurve`, `PaperLib.GalileanSpace.deriv_deriv_arcCurve`,
  `PaperLib.GalileanSpace.deriv_deriv_deriv_arcCurve`: positivity of Galilean speed and first,
  second, and third jet formulas for coordinate arc-length curves.
- `PaperLib.GalileanSpace.galileanCurvature_arcCurve`,
  `PaperLib.GalileanSpace.galileanTorsion_arcCurve`,
  `PaperLib.GalileanSpace.IsGalileanOrthonormalTrihedron.det_eq_one`,
  `PaperLib.GalileanSpace.isGalileanOrthonormalTrihedron_frenet_arcCurve`: coordinate curvature
  and torsion formulas, trihedron unimodularity and cyclic cross-product relations, and Frenet
  trihedron orthonormality.
- `PaperLib.GalileanSpace.hasDerivAt_frenetTangent_arcCurve`,
  `PaperLib.GalileanSpace.hasDerivAt_frenetNormal_arcCurve`,
  `PaperLib.GalileanSpace.hasDerivAt_frenetBinormal_arcCurve`: calculus-level Galilean Frenet
  differential equations along $C^2$ and $C^3$ arc-length curves.

## References

- Isaak M. Yaglom, *A Simple Non-Euclidean Geometry and Its Physical Basis*, Springer, 1979,
  doi:10.1007/978-1-4612-6135-3.
- Hans Sachs, *Isotrope Geometrie des Raumes*, Vieweg+Teubner, 1990,
  doi:10.1007/978-3-322-83785-1.
- Blaženka Divjak and Željka Milin Šipuš, *Special curves on ruled surfaces in Galilean and
  pseudo-Galilean spaces*, Acta Mathematica Hungarica, 2002, doi:10.1023/a:1022821824927.
- Željka Milin Šipuš, *Ruled Weingarten surfaces in the Galilean space*, Periodica Mathematica
  Hungarica, 2008, doi:10.1007/s10998-008-6213-6.
- Željka Milin Šipuš and Blaženka Divjak, *Translation surfaces in the Galilean space*, Glasnik
  Matematički, 2011, doi:10.3336/gm.46.2.14.
- Thomas Banchoff and Stephen Lovett, *Differential Geometry of Curves and Surfaces*, Chapman and
  Hall/CRC, 2016, doi:10.1201/b18913.
-/

public section

namespace PaperLib.GalileanSpace

section AdmissibleAndArcLengthCurves

private lemma contDiff_deriv_of_succ_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : WithTop ℕ∞} {f : ℝ → E} (hf : ContDiff ℝ (m + 1) f) : ContDiff ℝ m (deriv f) :=
  (hf.fderiv_right le_rfl).clm_apply contDiff_const

private lemma contDiff_two_of_three {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 3 f) : ContDiff ℝ 2 f :=
  hf.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)

private lemma differentiable_of_contDiff_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 2 f) : Differentiable ℝ f :=
  (hf.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiable one_ne_zero

private lemma hasDerivAt_deriv_of_contDiff_two_real {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : ContDiff ℝ 2 f) (s : ℝ) :
    HasDerivAt (deriv f) (deriv (deriv f) s) s :=
  ((contDiff_deriv_of_succ_real (m := 1) hf).differentiable one_ne_zero s).hasDerivAt

private lemma hasDerivAt_deriv_deriv_of_contDiff_three_real {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : ContDiff ℝ 3 f) (s : ℝ) :
    HasDerivAt (deriv (deriv f)) (deriv (deriv (deriv f)) s) s :=
  hasDerivAt_deriv_of_contDiff_two_real (contDiff_deriv_of_succ_real (m := 2) hf) s

/-- A curve $\gamma : \mathbb{R} \to \mathbb{G}_3$ is *admissible* if it is differentiable on
$\mathbb{R}$ and $\dot{\gamma}_0(t) \neq 0$ for all $t \in \mathbb{R}$. -/
@[expose] def IsAdmissibleCurve (γ : ℝ → Fin 3 → ℝ) : Prop :=
  Differentiable ℝ γ ∧ ∀ t : ℝ, deriv γ t 0 ≠ 0

lemma isAdmissibleCurve_def (γ : ℝ → Fin 3 → ℝ) :
    IsAdmissibleCurve γ = (Differentiable ℝ γ ∧ ∀ t : ℝ, deriv γ t 0 ≠ 0) := rfl

@[grind =] lemma isAdmissibleCurve_iff (γ : ℝ → Fin 3 → ℝ) :
    IsAdmissibleCurve γ ↔ Differentiable ℝ γ ∧ ∀ t : ℝ, deriv γ t 0 ≠ 0 := Iff.rfl

/-- At every parameter $t \in \mathbb{R}$, the velocity vector of an admissible curve is
non-isotropic. -/
lemma IsAdmissibleCurve.isNonIsotropicVec_deriv {γ : ℝ → Fin 3 → ℝ} (hγ : IsAdmissibleCurve γ)
    (t : ℝ) : IsNonIsotropicVec (deriv γ t) :=
  (isNonIsotropicVec_iff _).mpr (hγ.2 t)

/-- Every admissible curve is differentiable everywhere on $\mathbb{R}$. -/
lemma IsAdmissibleCurve.differentiable {γ : ℝ → Fin 3 → ℝ} (hγ : IsAdmissibleCurve γ) :
    Differentiable ℝ γ := hγ.1

/-- The *Galilean speed* $v_\gamma(t) := |\dot{\gamma}_0(t)|$ of $\gamma : \mathbb{R} \to
\mathbb{G}_3$ at $t \in \mathbb{R}$. -/
@[expose] noncomputable def galileanSpeed (γ : ℝ → Fin 3 → ℝ) (t : ℝ) : ℝ := |deriv γ t 0|

lemma galileanSpeed_def (γ : ℝ → Fin 3 → ℝ) : galileanSpeed γ = fun t ↦ |deriv γ t 0| := rfl

@[simp, grind =]
lemma galileanSpeed_apply (γ : ℝ → Fin 3 → ℝ) (t : ℝ) : galileanSpeed γ t = |deriv γ t 0| := rfl

/-- Nonnegativity of `PaperLib.GalileanSpace.galileanSpeed`. -/
lemma galileanSpeed_nonneg (γ : ℝ → Fin 3 → ℝ) (t : ℝ) : 0 ≤ galileanSpeed γ t := abs_nonneg _

/-- Whenever $\dot{\gamma}_0(t) \neq 0$, the Galilean speed $|\dot{\gamma}_0(t)|$ coincides with
the Galilean norm $\|\dot{\gamma}(t)\|_{\mathbb{G}}$. -/
theorem galileanSpeed_eq_galileanNorm_deriv {γ : ℝ → Fin 3 → ℝ} {t : ℝ} (ht : deriv γ t 0 ≠ 0) :
    galileanSpeed γ t = galileanNorm (deriv γ t) :=
  (galileanNorm_of_nonIsotropic ht).symm

/-- Along an admissible curve, the Galilean speed equals $\|\dot{\gamma}(t)\|_{\mathbb{G}}$ at
every $t \in \mathbb{R}$. -/
lemma IsAdmissibleCurve.galileanSpeed_eq_galileanNorm_deriv {γ : ℝ → Fin 3 → ℝ}
    (hγ : IsAdmissibleCurve γ) (t : ℝ) : galileanSpeed γ t = galileanNorm (deriv γ t) :=
  PaperLib.GalileanSpace.galileanSpeed_eq_galileanNorm_deriv (hγ.2 t)

/-- Every admissible curve in $\mathbb{G}_3$ has strictly positive Galilean speed everywhere. -/
theorem IsAdmissibleCurve.galileanSpeed_pos {γ : ℝ → Fin 3 → ℝ} (hγ : IsAdmissibleCurve γ)
    (t : ℝ) : 0 < galileanSpeed γ t :=
  abs_pos.mpr (hγ.2 t)

/-- Coordinate Galilean arc-length curve $\Gamma_{y, z}(s) := (s, y(s), z(s))$ in
$\mathbb{G}_3$. -/
@[expose] def arcCurve (y z : ℝ → ℝ) (s : ℝ) : Fin 3 → ℝ := vec3 s (y s) (z s)

lemma arcCurve_def (y z : ℝ → ℝ) (s : ℝ) : arcCurve y z s = vec3 s (y s) (z s) := rfl

@[simp, grind =] lemma arcCurve_zero (y z : ℝ → ℝ) (s : ℝ) : arcCurve y z s 0 = s := rfl

@[simp, grind =] lemma arcCurve_one (y z : ℝ → ℝ) (s : ℝ) : arcCurve y z s 1 = y s := rfl

@[simp, grind =] lemma arcCurve_two (y z : ℝ → ℝ) (s : ℝ) : arcCurve y z s 2 = z s := rfl

/-- A curve $\gamma : \mathbb{R} \to \mathbb{G}_3$ is *parameterized by Galilean arc length* if
$\gamma_0(s) = s$ for all $s \in \mathbb{R}$. -/
@[expose] def IsArcLengthCurve (γ : ℝ → Fin 3 → ℝ) : Prop := ∀ s : ℝ, γ s 0 = s

lemma isArcLengthCurve_def (γ : ℝ → Fin 3 → ℝ) : IsArcLengthCurve γ = (∀ s : ℝ, γ s 0 = s) := rfl

@[grind =] lemma isArcLengthCurve_iff (γ : ℝ → Fin 3 → ℝ) :
    IsArcLengthCurve γ ↔ ∀ s : ℝ, γ s 0 = s := Iff.rfl

/-- Every coordinate curve `PaperLib.GalileanSpace.arcCurve` is parameterized by Galilean arc
length. -/
lemma isArcLengthCurve_arcCurve (y z : ℝ → ℝ) : IsArcLengthCurve (arcCurve y z) :=
  fun s ↦ arcCurve_zero y z s

/-- A curve $\gamma : \mathbb{R} \to \mathbb{G}_3$ is parameterized by Galilean arc length if and
only if $\gamma = \Gamma_{\gamma_1, \gamma_2}$. -/
theorem isArcLengthCurve_iff_eq_arcCurve (γ : ℝ → Fin 3 → ℝ) :
    IsArcLengthCurve γ ↔ γ = arcCurve (fun s ↦ γ s 1) (fun s ↦ γ s 2) := by
  refine ⟨fun h ↦ ?_, fun h s ↦ ?_⟩
  · ext s i
    fin_cases i
    · exact h s
    · rfl
    · rfl
  · rw [h, arcCurve_zero]

/-- Pointwise differentiability characterization for `PaperLib.GalileanSpace.arcCurve`. -/
lemma differentiableAt_arcCurve_iff {y z : ℝ → ℝ} {s : ℝ} :
    DifferentiableAt ℝ (arcCurve y z) s ↔ DifferentiableAt ℝ y s ∧ DifferentiableAt ℝ z s := by
  rw [show arcCurve y z = fun t ↦ vec3 t (y t) (z t) from funext (arcCurve_def y z),
    differentiableAt_vec3_iff]
  exact ⟨fun ⟨_, hy, hz⟩ ↦ ⟨hy, hz⟩, fun ⟨hy, hz⟩ ↦ ⟨differentiableAt_id, hy, hz⟩⟩

/-- Global differentiability characterization for `PaperLib.GalileanSpace.arcCurve`. -/
lemma differentiable_arcCurve_iff {y z : ℝ → ℝ} :
    Differentiable ℝ (arcCurve y z) ↔ Differentiable ℝ y ∧ Differentiable ℝ z := by
  rw [show arcCurve y z = fun t ↦ vec3 t (y t) (z t) from funext (arcCurve_def y z),
    differentiable_vec3_iff]
  exact ⟨fun ⟨_, hy, hz⟩ ↦ ⟨hy, hz⟩, fun ⟨hy, hz⟩ ↦ ⟨differentiable_id, hy, hz⟩⟩

/-- Coordinatewise $C^n$ smoothness characterization of `PaperLib.GalileanSpace.arcCurve`. -/
theorem contDiff_arcCurve_iff {y z : ℝ → ℝ} {n : WithTop ℕ∞} :
    ContDiff ℝ n (arcCurve y z) ↔ ContDiff ℝ n y ∧ ContDiff ℝ n z := by
  rw [show arcCurve y z = fun t ↦ vec3 t (y t) (z t) from funext (arcCurve_def y z),
    contDiff_vec3_iff]
  exact ⟨fun ⟨_, hy, hz⟩ ↦ ⟨hy, hz⟩, fun ⟨hy, hz⟩ ↦ ⟨contDiff_id, hy, hz⟩⟩

/-- First `HasDerivAt` formula for `PaperLib.GalileanSpace.arcCurve`:
$\frac{d}{ds}(s, y(s), z(s)) = (1, \dot{y}(s), \dot{z}(s))$. -/
theorem hasDerivAt_arcCurve {y z : ℝ → ℝ} {y' z' s : ℝ}
    (hy : HasDerivAt y y' s) (hz : HasDerivAt z z' s) :
    HasDerivAt (arcCurve y z) (vec3 1 y' z') s :=
  hasDerivAt_vec3 (hasDerivAt_id s) hy hz

/-- First `deriv` formula for `PaperLib.GalileanSpace.arcCurve` when $y$ and $z$ are
differentiable at $s$. -/
theorem deriv_arcCurve {y z : ℝ → ℝ} {s : ℝ}
    (hy : DifferentiableAt ℝ y s) (hz : DifferentiableAt ℝ z s) :
    deriv (arcCurve y z) s = vec3 1 (deriv y s) (deriv z s) :=
  (hasDerivAt_arcCurve hy.hasDerivAt hz.hasDerivAt).deriv

/-- Every differentiable coordinate curve `PaperLib.GalileanSpace.arcCurve` is admissible. -/
theorem isAdmissibleCurve_arcCurve {y z : ℝ → ℝ}
    (hy : Differentiable ℝ y) (hz : Differentiable ℝ z) :
    IsAdmissibleCurve (arcCurve y z) := by
  refine ⟨differentiable_arcCurve_iff.mpr ⟨hy, hz⟩, fun s ↦ ?_⟩
  rw [deriv_arcCurve (hy s) (hz s), vec3_zero]
  exact one_ne_zero

/-- At any point where $y$ and $z$ are differentiable, $\dot{\Gamma}_{y, z}(s)$ is
non-isotropic. -/
theorem isNonIsotropicVec_deriv_arcCurve {y z : ℝ → ℝ} {s : ℝ}
    (hy : DifferentiableAt ℝ y s) (hz : DifferentiableAt ℝ z s) :
    IsNonIsotropicVec (deriv (arcCurve y z) s) := by
  rw [isNonIsotropicVec_iff, deriv_arcCurve hy hz, vec3_zero]
  exact one_ne_zero

/-- At any point where $y$ and $z$ are differentiable, $\dot{\Gamma}_{y, z}(s)$ is a unit Galilean
vector. -/
theorem isUnitGalileanVec_deriv_arcCurve {y z : ℝ → ℝ} {s : ℝ}
    (hy : DifferentiableAt ℝ y s) (hz : DifferentiableAt ℝ z s) :
    IsUnitGalileanVec (deriv (arcCurve y z) s) := by
  rw [deriv_arcCurve hy hz, isUnitGalileanVec_of_nonIsotropic_iff (by simp)]
  exact Or.inl rfl

/-- At any point where $y$ and $z$ are differentiable, `PaperLib.GalileanSpace.arcCurve` has unit
Galilean speed. -/
theorem galileanSpeed_arcCurve {y z : ℝ → ℝ} {s : ℝ}
    (hy : DifferentiableAt ℝ y s) (hz : DifferentiableAt ℝ z s) :
    galileanSpeed (arcCurve y z) s = 1 := by
  rw [galileanSpeed_apply, deriv_arcCurve hy hz, vec3_zero, abs_one]

/-- Second `HasDerivAt` formula for `PaperLib.GalileanSpace.arcCurve`:
$\ddot{\gamma}(s) = (0, \ddot{y}(s), \ddot{z}(s))$. -/
theorem hasDerivAt_deriv_arcCurve {y z : ℝ → ℝ} {y'' z'' s : ℝ}
    (hy : Differentiable ℝ y) (hz : Differentiable ℝ z)
    (hy' : HasDerivAt (deriv y) y'' s) (hz' : HasDerivAt (deriv z) z'' s) :
    HasDerivAt (deriv (arcCurve y z)) (vec3 0 y'' z'') s := by
  have hfun : deriv (arcCurve y z) = fun t ↦ vec3 1 (deriv y t) (deriv z t) :=
    funext fun t ↦ deriv_arcCurve (hy t) (hz t)
  rw [hfun]
  exact hasDerivAt_vec3 (hasDerivAt_const s 1) hy' hz'

/-- Second `deriv` formula for a $C^2$ Galilean arc-length curve
`PaperLib.GalileanSpace.arcCurve`. -/
theorem deriv_deriv_arcCurve {y z : ℝ → ℝ} (hy : ContDiff ℝ 2 y) (hz : ContDiff ℝ 2 z) (s : ℝ) :
    deriv (deriv (arcCurve y z)) s = vec3 0 (deriv (deriv y) s) (deriv (deriv z) s) :=
  (hasDerivAt_deriv_arcCurve (differentiable_of_contDiff_two hy)
    (differentiable_of_contDiff_two hz) (hasDerivAt_deriv_of_contDiff_two_real hy s)
    (hasDerivAt_deriv_of_contDiff_two_real hz s)).deriv

/-- The acceleration vector $\ddot{\gamma}(s)$ of a $C^2$ Galilean arc-length curve is always
isotropic. -/
theorem isIsotropicVec_deriv_deriv_arcCurve {y z : ℝ → ℝ} (hy : ContDiff ℝ 2 y)
    (hz : ContDiff ℝ 2 z) (s : ℝ) :
    IsIsotropicVec (deriv (deriv (arcCurve y z)) s) := by
  rw [isIsotropicVec_iff, deriv_deriv_arcCurve hy hz s, vec3_zero]

/-- Third `HasDerivAt` formula for a $C^3$ Galilean arc-length curve
`PaperLib.GalileanSpace.arcCurve`: $\dddot{\gamma}(s) = (0, \dddot{y}(s), \dddot{z}(s))$. -/
theorem hasDerivAt_deriv_deriv_arcCurve {y z : ℝ → ℝ} (hy : ContDiff ℝ 3 y)
    (hz : ContDiff ℝ 3 z) (s : ℝ) :
    HasDerivAt (deriv (deriv (arcCurve y z)))
      (vec3 0 (deriv (deriv (deriv y)) s) (deriv (deriv (deriv z)) s)) s := by
  have hfun : deriv (deriv (arcCurve y z)) =
      fun t ↦ vec3 0 (deriv (deriv y) t) (deriv (deriv z) t) :=
    funext (deriv_deriv_arcCurve (contDiff_two_of_three hy) (contDiff_two_of_three hz))
  rw [hfun]
  exact hasDerivAt_vec3 (hasDerivAt_const s 0)
    (hasDerivAt_deriv_deriv_of_contDiff_three_real hy s)
    (hasDerivAt_deriv_deriv_of_contDiff_three_real hz s)

/-- Third `deriv` formula for a $C^3$ Galilean arc-length curve
`PaperLib.GalileanSpace.arcCurve`. -/
theorem deriv_deriv_deriv_arcCurve {y z : ℝ → ℝ} (hy : ContDiff ℝ 3 y) (hz : ContDiff ℝ 3 z)
    (s : ℝ) :
    deriv (deriv (deriv (arcCurve y z))) s =
      vec3 0 (deriv (deriv (deriv y)) s) (deriv (deriv (deriv z)) s) :=
  (hasDerivAt_deriv_deriv_arcCurve hy hz s).deriv

/-- The third derivative vector $\dddot{\gamma}(s)$ of a $C^3$ Galilean arc-length curve is always
isotropic. -/
theorem isIsotropicVec_deriv_deriv_deriv_arcCurve {y z : ℝ → ℝ} (hy : ContDiff ℝ 3 y)
    (hz : ContDiff ℝ 3 z) (s : ℝ) :
    IsIsotropicVec (deriv (deriv (deriv (arcCurve y z))) s) := by
  rw [isIsotropicVec_iff, deriv_deriv_deriv_arcCurve hy hz s, vec3_zero]

end AdmissibleAndArcLengthCurves

section GalileanCurvatureAndTorsion

/-- The *Galilean curvature* $\kappa_\gamma(s) := \|\ddot{\gamma}(s)\|_{\mathbb{G}}$ of
$\gamma : \mathbb{R} \to \mathbb{G}_3$ at $s \in \mathbb{R}$. -/
@[expose] noncomputable def galileanCurvature (γ : ℝ → Fin 3 → ℝ) (s : ℝ) : ℝ :=
  galileanNorm (deriv (deriv γ) s)

lemma galileanCurvature_def (γ : ℝ → Fin 3 → ℝ) (s : ℝ) :
    galileanCurvature γ s = galileanNorm (deriv (deriv γ) s) := rfl

@[simp, grind =] lemma galileanCurvature_zero (s : ℝ) : galileanCurvature 0 s = 0 := by
  simp [galileanCurvature_def, galileanNorm_zero]

/-- Nonnegativity of `PaperLib.GalileanSpace.galileanCurvature`. -/
lemma galileanCurvature_nonneg (γ : ℝ → Fin 3 → ℝ) (s : ℝ) : 0 ≤ galileanCurvature γ s :=
  galileanNorm_nonneg _

/-- Nonzero Galilean curvature is strictly positive. -/
lemma galileanCurvature_pos_of_ne_zero {γ : ℝ → Fin 3 → ℝ} {s : ℝ}
    (h : galileanCurvature γ s ≠ 0) : 0 < galileanCurvature γ s :=
  lt_of_le_of_ne (galileanCurvature_nonneg γ s) h.symm

/-- Explicit Galilean curvature formula for a $C^2$ arc-length curve
`PaperLib.GalileanSpace.arcCurve`:
$\kappa_\gamma(s) = \sqrt{\ddot{y}(s)^2 + \ddot{z}(s)^2}$. -/
theorem galileanCurvature_arcCurve {y z : ℝ → ℝ} (hy : ContDiff ℝ 2 y) (hz : ContDiff ℝ 2 z)
    (s : ℝ) :
    galileanCurvature (arcCurve y z) s =
      Real.sqrt (deriv (deriv y) s ^ 2 + deriv (deriv z) s ^ 2) := by
  rw [galileanCurvature_def, deriv_deriv_arcCurve hy hz s, galileanNorm_vec3_isotropic]

/-- Squared Galilean curvature of a $C^2$ arc-length curve `PaperLib.GalileanSpace.arcCurve`. -/
lemma galileanCurvature_arcCurve_sq {y z : ℝ → ℝ} (hy : ContDiff ℝ 2 y) (hz : ContDiff ℝ 2 z)
    (s : ℝ) :
    galileanCurvature (arcCurve y z) s ^ 2 = deriv (deriv y) s ^ 2 + deriv (deriv z) s ^ 2 := by
  rw [galileanCurvature_arcCurve hy hz s, Real.sq_sqrt (by positivity)]

/-- Nonvanishing criterion for the Galilean curvature of a $C^2$ arc-length curve. -/
lemma galileanCurvature_arcCurve_ne_zero_iff {y z : ℝ → ℝ} (hy : ContDiff ℝ 2 y)
    (hz : ContDiff ℝ 2 z) (s : ℝ) :
    galileanCurvature (arcCurve y z) s ≠ 0 ↔
      deriv (deriv y) s ^ 2 + deriv (deriv z) s ^ 2 ≠ 0 := by
  rw [galileanCurvature_arcCurve hy hz s]
  exact ⟨fun h h0 ↦ h (by rw [h0, Real.sqrt_zero]),
    fun h h0 ↦ h ((Real.sqrt_eq_zero (by positivity)).mp h0)⟩

/-- The *Galilean torsion* $\tau_\gamma(s) := \det(\dot{\gamma}(s), \ddot{\gamma}(s),
\dddot{\gamma}(s)) / \kappa_\gamma(s)^2$ of $\gamma : \mathbb{R} \to \mathbb{G}_3$ at $s$. -/
@[expose] noncomputable def galileanTorsion (γ : ℝ → Fin 3 → ℝ) (s : ℝ) : ℝ :=
  Matrix.det (Matrix.of ![deriv γ s, deriv (deriv γ) s, deriv (deriv (deriv γ)) s]) /
    galileanCurvature γ s ^ 2

lemma galileanTorsion_def (γ : ℝ → Fin 3 → ℝ) (s : ℝ) :
    galileanTorsion γ s =
      Matrix.det (Matrix.of ![deriv γ s, deriv (deriv γ) s, deriv (deriv (deriv γ)) s]) /
        galileanCurvature γ s ^ 2 := rfl

@[simp, grind =] lemma galileanTorsion_zero (s : ℝ) : galileanTorsion 0 s = 0 := by
  simp [galileanTorsion_def]

/-- Clearing the squared-curvature denominator of `PaperLib.GalileanSpace.galileanTorsion`
recovers the $3 \times 3$ jet determinant
$\det(\dot{\gamma}(s), \ddot{\gamma}(s), \dddot{\gamma}(s))$ unconditionally. -/
theorem galileanCurvature_sq_mul_galileanTorsion (γ : ℝ → Fin 3 → ℝ) (s : ℝ) :
    galileanCurvature γ s ^ 2 * galileanTorsion γ s =
      Matrix.det (Matrix.of ![deriv γ s, deriv (deriv γ) s, deriv (deriv (deriv γ)) s]) := by
  by_cases hκ : galileanCurvature γ s = 0
  · have hdd : deriv (deriv γ) s = 0 :=
      (galileanNorm_eq_zero_iff _).mp (by rwa [← galileanCurvature_def])
    rw [hκ, hdd, Matrix.det_fin_three]
    simp
  · rw [galileanTorsion_def, mul_div_cancel₀ _ (pow_ne_zero 2 hκ)]

/-- Explicit jet determinant formula $\det(\dot{\gamma}(s), \ddot{\gamma}(s), \dddot{\gamma}(s))
= \ddot{y}(s) \dddot{z}(s) - \dddot{y}(s) \ddot{z}(s)$ for a $C^3$ Galilean arc-length curve. -/
theorem det_jet_arcCurve {y z : ℝ → ℝ} (hy : ContDiff ℝ 3 y) (hz : ContDiff ℝ 3 z) (s : ℝ) :
    Matrix.det
        (Matrix.of
          ![deriv (arcCurve y z) s,
            deriv (deriv (arcCurve y z)) s,
            deriv (deriv (deriv (arcCurve y z))) s]) =
      deriv (deriv y) s * deriv (deriv (deriv z)) s -
        deriv (deriv (deriv y)) s * deriv (deriv z) s := by
  have hy2 : ContDiff ℝ 2 y := contDiff_two_of_three hy
  have hz2 : ContDiff ℝ 2 z := contDiff_two_of_three hz
  rw [deriv_arcCurve (differentiable_of_contDiff_two hy2 s)
      (differentiable_of_contDiff_two hz2 s),
    deriv_deriv_arcCurve hy2 hz2 s, deriv_deriv_deriv_arcCurve hy hz s, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, vec3_zero, vec3_one, vec3_two]
  ring

/-- Explicit Galilean torsion formula for a $C^3$ arc-length curve
`PaperLib.GalileanSpace.arcCurve`:
$\tau_\gamma(s) = (\ddot{y}(s) \dddot{z}(s) - \dddot{y}(s) \ddot{z}(s)) / (\ddot{y}(s)^2 +
\ddot{z}(s)^2)$. -/
theorem galileanTorsion_arcCurve {y z : ℝ → ℝ} (hy : ContDiff ℝ 3 y) (hz : ContDiff ℝ 3 z)
    (s : ℝ) :
    galileanTorsion (arcCurve y z) s =
      (deriv (deriv y) s * deriv (deriv (deriv z)) s -
        deriv (deriv (deriv y)) s * deriv (deriv z) s) /
        (deriv (deriv y) s ^ 2 + deriv (deriv z) s ^ 2) := by
  rw [galileanTorsion_def, det_jet_arcCurve hy hz s,
    galileanCurvature_arcCurve_sq (contDiff_two_of_three hy) (contDiff_two_of_three hz) s]

/-- Galilean *Frenet tangent vector* $T_\gamma(s) := \dot{\gamma}(s)$ of
$\gamma : \mathbb{R} \to \mathbb{G}_3$ at $s \in \mathbb{R}$. -/
@[expose] noncomputable def frenetTangent (γ : ℝ → Fin 3 → ℝ) (s : ℝ) : Fin 3 → ℝ := deriv γ s

lemma frenetTangent_def (γ : ℝ → Fin 3 → ℝ) (s : ℝ) : frenetTangent γ s = deriv γ s := rfl

@[simp, grind =] lemma frenetTangent_apply (γ : ℝ → Fin 3 → ℝ) (s : ℝ) (i : Fin 3) :
    frenetTangent γ s i = deriv γ s i := rfl

/-- Galilean *principal normal vector* $N_\gamma(s) := \kappa_\gamma(s)^{-1} \ddot{\gamma}(s)$ of
$\gamma : \mathbb{R} \to \mathbb{G}_3$ at $s \in \mathbb{R}$. -/
@[expose] noncomputable def frenetNormal (γ : ℝ → Fin 3 → ℝ) (s : ℝ) : Fin 3 → ℝ :=
  (galileanCurvature γ s)⁻¹ • deriv (deriv γ) s

lemma frenetNormal_def (γ : ℝ → Fin 3 → ℝ) (s : ℝ) :
    frenetNormal γ s = (galileanCurvature γ s)⁻¹ • deriv (deriv γ) s := rfl

@[simp, grind =] lemma frenetNormal_apply (γ : ℝ → Fin 3 → ℝ) (s : ℝ) (i : Fin 3) :
    frenetNormal γ s i = (galileanCurvature γ s)⁻¹ * deriv (deriv γ) s i := rfl

/-- Galilean *binormal vector* $B_\gamma(s) := T_\gamma(s) \times_{\mathbb{G}} N_\gamma(s)$ of
$\gamma : \mathbb{R} \to \mathbb{G}_3$ at $s \in \mathbb{R}$. -/
@[expose] noncomputable def frenetBinormal (γ : ℝ → Fin 3 → ℝ) (s : ℝ) : Fin 3 → ℝ :=
  galileanCross (frenetTangent γ s) (frenetNormal γ s)

lemma frenetBinormal_def (γ : ℝ → Fin 3 → ℝ) (s : ℝ) :
    frenetBinormal γ s = galileanCross (frenetTangent γ s) (frenetNormal γ s) := rfl

@[simp, grind =] lemma frenetBinormal_apply (γ : ℝ → Fin 3 → ℝ) (s : ℝ) (i : Fin 3) :
    frenetBinormal γ s i = galileanCross (frenetTangent γ s) (frenetNormal γ s) i := rfl

/-- Coordinate formula $T_\gamma(s) = (1, \dot{y}(s), \dot{z}(s))$ for
`PaperLib.GalileanSpace.arcCurve`. -/
theorem frenetTangent_arcCurve {y z : ℝ → ℝ} {s : ℝ}
    (hy : DifferentiableAt ℝ y s) (hz : DifferentiableAt ℝ z s) :
    frenetTangent (arcCurve y z) s = vec3 1 (deriv y s) (deriv z s) :=
  deriv_arcCurve hy hz

/-- Coordinate formula $N_\gamma(s) = \kappa_\gamma(s)^{-1} (0, \ddot{y}(s), \ddot{z}(s))$ for a
$C^2$ arc-length curve `PaperLib.GalileanSpace.arcCurve`. -/
theorem frenetNormal_arcCurve {y z : ℝ → ℝ} (hy : ContDiff ℝ 2 y) (hz : ContDiff ℝ 2 z) (s : ℝ) :
    frenetNormal (arcCurve y z) s =
      (galileanCurvature (arcCurve y z) s)⁻¹ • vec3 0 (deriv (deriv y) s) (deriv (deriv z) s) := by
  rw [frenetNormal_def, deriv_deriv_arcCurve hy hz s]

/-- Coordinate formula $B_\gamma(s) = \kappa_\gamma(s)^{-1} (0, -\ddot{z}(s), \ddot{y}(s))$ for a
$C^2$ arc-length curve `PaperLib.GalileanSpace.arcCurve`. -/
theorem frenetBinormal_arcCurve {y z : ℝ → ℝ} (hy : ContDiff ℝ 2 y) (hz : ContDiff ℝ 2 z)
    (s : ℝ) :
    frenetBinormal (arcCurve y z) s =
      (galileanCurvature (arcCurve y z) s)⁻¹ •
        vec3 0 (-deriv (deriv z) s) (deriv (deriv y) s) := by
  rw [frenetBinormal_def,
    frenetTangent_arcCurve (differentiable_of_contDiff_two hy s)
      (differentiable_of_contDiff_two hz s),
    frenetNormal_arcCurve hy hz s, galileanCross_smul_right,
    galileanCross_vec3_zero_right_of_nonIsotropic (by simp)]
  simp

end GalileanCurvatureAndTorsion

section GalileanOrthonormalTrihedron

/-- An ordered triple $(T, N, B)$ in $\mathbb{G}_3$ is a positively oriented *Galilean orthonormal
trihedron* if $T_0 = 1$, $N_0 = 0$, $\|N\|_{\mathbb{G}} = 1$, and $B = T \times_{\mathbb{G}} N$. -/
@[expose] def IsGalileanOrthonormalTrihedron (T N B : Fin 3 → ℝ) : Prop :=
  T 0 = 1 ∧ N 0 = 0 ∧ galileanNorm N = 1 ∧ B = galileanCross T N

lemma isGalileanOrthonormalTrihedron_def (T N B : Fin 3 → ℝ) :
    IsGalileanOrthonormalTrihedron T N B =
      (T 0 = 1 ∧ N 0 = 0 ∧ galileanNorm N = 1 ∧ B = galileanCross T N) := rfl

@[grind =] lemma isGalileanOrthonormalTrihedron_iff (T N B : Fin 3 → ℝ) :
    IsGalileanOrthonormalTrihedron T N B ↔
      T 0 = 1 ∧ N 0 = 0 ∧ galileanNorm N = 1 ∧ B = galileanCross T N := Iff.rfl

/-- In a Galilean orthonormal trihedron $(T, N, B)$, $T$ is non-isotropic. -/
lemma IsGalileanOrthonormalTrihedron.isNonIsotropicVec_T {T N B : Fin 3 → ℝ}
    (h : IsGalileanOrthonormalTrihedron T N B) : IsNonIsotropicVec T := by
  rw [isNonIsotropicVec_iff, h.1]
  exact one_ne_zero

/-- In a Galilean orthonormal trihedron $(T, N, B)$, $T$ is a unit Galilean vector. -/
lemma IsGalileanOrthonormalTrihedron.isUnitGalileanVec_T {T N B : Fin 3 → ℝ}
    (h : IsGalileanOrthonormalTrihedron T N B) : IsUnitGalileanVec T :=
  (isUnitGalileanVec_of_nonIsotropic_iff ((isNonIsotropicVec_iff T).mp h.isNonIsotropicVec_T)).mpr
    (Or.inl h.1)

/-- In a Galilean orthonormal trihedron $(T, N, B)$, $N$ is isotropic. -/
lemma IsGalileanOrthonormalTrihedron.isIsotropicVec_N {T N B : Fin 3 → ℝ}
    (h : IsGalileanOrthonormalTrihedron T N B) : IsIsotropicVec N :=
  (isIsotropicVec_iff N).mpr h.2.1

/-- In a Galilean orthonormal trihedron $(T, N, B)$, $N$ is a unit Galilean vector. -/
lemma IsGalileanOrthonormalTrihedron.isUnitGalileanVec_N {T N B : Fin 3 → ℝ}
    (h : IsGalileanOrthonormalTrihedron T N B) : IsUnitGalileanVec N :=
  (isUnitGalileanVec_iff N).mpr h.2.2.1

/-- In a Galilean orthonormal trihedron $(T, N, B)$, the principal normal $N$ is nonzero. -/
lemma IsGalileanOrthonormalTrihedron.ne_zero_N {T N B : Fin 3 → ℝ}
    (h : IsGalileanOrthonormalTrihedron T N B) : N ≠ 0 :=
  h.isUnitGalileanVec_N.ne_zero

/-- In a Galilean orthonormal trihedron $(T, N, B)$, $N_1^2 + N_2^2 = 1$. -/
lemma IsGalileanOrthonormalTrihedron.sq_N_add_sq_N {T N B : Fin 3 → ℝ}
    (h : IsGalileanOrthonormalTrihedron T N B) : N 1 ^ 2 + N 2 ^ 2 = 1 :=
  (isUnitGalileanVec_of_isotropic_iff h.2.1).mp h.isUnitGalileanVec_N

/-- Explicit coordinate formula $B = (0, -N_2, N_1)$ in any Galilean orthonormal trihedron
$(T, N, B)$. -/
theorem IsGalileanOrthonormalTrihedron.eq_vec3_B {T N B : Fin 3 → ℝ}
    (h : IsGalileanOrthonormalTrihedron T N B) : B = vec3 0 (-N 2) (N 1) := by
  have hT : T 0 ≠ 0 := (isNonIsotropicVec_iff T).mp h.isNonIsotropicVec_T
  rw [h.2.2.2, eq_vec3 N, h.2.1, galileanCross_vec3_zero_right_of_nonIsotropic hT, h.1]
  simp

/-- In a Galilean orthonormal trihedron $(T, N, B)$, $B$ is isotropic. -/
lemma IsGalileanOrthonormalTrihedron.isIsotropicVec_B {T N B : Fin 3 → ℝ}
    (h : IsGalileanOrthonormalTrihedron T N B) : IsIsotropicVec B := by
  rw [isIsotropicVec_iff, h.eq_vec3_B, vec3_zero]

/-- In a Galilean orthonormal trihedron $(T, N, B)$, $B$ is a unit Galilean vector. -/
lemma IsGalileanOrthonormalTrihedron.isUnitGalileanVec_B {T N B : Fin 3 → ℝ}
    (h : IsGalileanOrthonormalTrihedron T N B) : IsUnitGalileanVec B := by
  have hB0 : B 0 = 0 := (isIsotropicVec_iff B).mp h.isIsotropicVec_B
  rw [isUnitGalileanVec_of_isotropic_iff hB0, h.eq_vec3_B]
  simp only [vec3_one, vec3_two]
  linarith [h.sq_N_add_sq_N]

/-- Galilean orthogonality $\langle T, N \rangle_{\mathbb{G}} = 0$ in a Galilean orthonormal
trihedron. -/
lemma IsGalileanOrthonormalTrihedron.galileanInner_T_N {T N B : Fin 3 → ℝ}
    (h : IsGalileanOrthonormalTrihedron T N B) : galileanInner T N = 0 := by
  have hT : T 0 ≠ 0 := (isNonIsotropicVec_iff T).mp h.isNonIsotropicVec_T
  rw [galileanInner_of_nonIsotropic_left hT, h.2.1, mul_zero]

/-- Galilean orthogonality $\langle T, B \rangle_{\mathbb{G}} = 0$ in a Galilean orthonormal
trihedron. -/
lemma IsGalileanOrthonormalTrihedron.galileanInner_T_B {T N B : Fin 3 → ℝ}
    (h : IsGalileanOrthonormalTrihedron T N B) : galileanInner T B = 0 := by
  rw [h.2.2.2, galileanInner_left_galileanCross]

/-- Galilean orthogonality $\langle N, B \rangle_{\mathbb{G}} = 0$ in a Galilean orthonormal
trihedron. -/
lemma IsGalileanOrthonormalTrihedron.galileanInner_N_B {T N B : Fin 3 → ℝ}
    (h : IsGalileanOrthonormalTrihedron T N B) : galileanInner N B = 0 := by
  rw [h.2.2.2, galileanInner_right_galileanCross]

/-- Every Galilean orthonormal trihedron $(T, N, B)$ is unimodular: $\det(T, N, B) = 1$. -/
theorem IsGalileanOrthonormalTrihedron.det_eq_one {T N B : Fin 3 → ℝ}
    (h : IsGalileanOrthonormalTrihedron T N B) : Matrix.det (Matrix.of ![T, N, B]) = 1 := by
  rw [h.eq_vec3_B, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, h.1, h.2.1, vec3_zero, vec3_one, vec3_two]
  nlinarith [h.sq_N_add_sq_N]

/-- Cyclic Galilean cross-product identity $T \times_{\mathbb{G}} N = B$. -/
lemma IsGalileanOrthonormalTrihedron.galileanCross_T_N {T N B : Fin 3 → ℝ}
    (h : IsGalileanOrthonormalTrihedron T N B) : galileanCross T N = B :=
  h.2.2.2.symm

/-- Cyclic Galilean cross-product identity $B \times_{\mathbb{G}} T = N$. -/
theorem IsGalileanOrthonormalTrihedron.galileanCross_B_T {T N B : Fin 3 → ℝ}
    (h : IsGalileanOrthonormalTrihedron T N B) : galileanCross B T = N := by
  have hT : T 0 ≠ 0 := (isNonIsotropicVec_iff T).mp h.isNonIsotropicVec_T
  rw [h.eq_vec3_B, galileanCross_of_nonIsotropic_right _ hT, h.1, eq_vec3 N, h.2.1]
  ext i
  fin_cases i <;> simp

/-- Cyclic Galilean cross-product identity $N \times_{\mathbb{G}} B = e_1$. -/
theorem IsGalileanOrthonormalTrihedron.galileanCross_N_B {T N B : Fin 3 → ℝ}
    (h : IsGalileanOrthonormalTrihedron T N B) : galileanCross N B = e₁ := by
  rw [h.eq_vec3_B, eq_vec3 N, h.2.1, galileanCross_vec3_isotropic, e₁_def]
  simp only [vec3_one, vec3_two, vec3_inj, and_self, and_true]
  linarith [h.sq_N_add_sq_N]

/-- Whenever $\kappa_\gamma(s) \neq 0$, the Frenet vectors $(T_\gamma(s), N_\gamma(s), B_\gamma(s))$
of a $C^2$ Galilean arc-length curve `PaperLib.GalileanSpace.arcCurve` form a positively oriented
Galilean orthonormal trihedron. -/
theorem isGalileanOrthonormalTrihedron_frenet_arcCurve {y z : ℝ → ℝ}
    (hy : ContDiff ℝ 2 y) (hz : ContDiff ℝ 2 z) {s : ℝ}
    (hκ : galileanCurvature (arcCurve y z) s ≠ 0) :
    IsGalileanOrthonormalTrihedron
      (frenetTangent (arcCurve y z) s)
      (frenetNormal (arcCurve y z) s)
      (frenetBinormal (arcCurve y z) s) := by
  have hd_ne : deriv (deriv (arcCurve y z)) s ≠ 0 := by
    intro h0
    apply hκ
    rw [galileanCurvature_def, h0, galileanNorm_zero]
  refine ⟨?_, ?_, ?_, rfl⟩
  · rw [frenetTangent_arcCurve (differentiable_of_contDiff_two hy s)
        (differentiable_of_contDiff_two hz s), vec3_zero]
  · rw [frenetNormal_arcCurve hy hz s, vec3_smul, vec3_zero, mul_zero]
  · exact (isUnitGalileanVec_iff _).mp (isUnitGalileanVec_inv_galileanNorm_smul hd_ne)

end GalileanOrthonormalTrihedron

section GalileanFrenetEquations

/-- The $3 \times 3$ *Galilean Frenet matrix*
$M^{\mathbb{G}}_{\kappa, \tau} =
\begin{pmatrix} 0 & \kappa & 0 \\ 0 & 0 & \tau \\ 0 & -\tau & 0 \end{pmatrix}$ governing the
derivatives of $(T, N, B)$ along a Galilean arc-length curve. -/
@[expose] def galileanFrenetMatrix (κ τ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun
    | 0, 1 => κ
    | 1, 2 => τ
    | 2, 1 => -τ
    | _, _ => 0

lemma galileanFrenetMatrix_def (κ τ : ℝ) :
    galileanFrenetMatrix κ τ =
      Matrix.of fun | 0, 1 => κ | 1, 2 => τ | 2, 1 => -τ | _, _ => 0 := rfl

@[simp, grind =] lemma galileanFrenetMatrix_zero_zero (κ τ : ℝ) :
    galileanFrenetMatrix κ τ 0 0 = 0 := rfl

@[simp, grind =] lemma galileanFrenetMatrix_zero_one (κ τ : ℝ) :
    galileanFrenetMatrix κ τ 0 1 = κ := rfl

@[simp, grind =] lemma galileanFrenetMatrix_zero_two (κ τ : ℝ) :
    galileanFrenetMatrix κ τ 0 2 = 0 := rfl

@[simp, grind =] lemma galileanFrenetMatrix_one_zero (κ τ : ℝ) :
    galileanFrenetMatrix κ τ 1 0 = 0 := rfl

@[simp, grind =] lemma galileanFrenetMatrix_one_one (κ τ : ℝ) :
    galileanFrenetMatrix κ τ 1 1 = 0 := rfl

@[simp, grind =] lemma galileanFrenetMatrix_one_two (κ τ : ℝ) :
    galileanFrenetMatrix κ τ 1 2 = τ := rfl

@[simp, grind =] lemma galileanFrenetMatrix_two_zero (κ τ : ℝ) :
    galileanFrenetMatrix κ τ 2 0 = 0 := rfl

@[simp, grind =] lemma galileanFrenetMatrix_two_one (κ τ : ℝ) :
    galileanFrenetMatrix κ τ 2 1 = -τ := rfl

@[simp, grind =] lemma galileanFrenetMatrix_two_two (κ τ : ℝ) :
    galileanFrenetMatrix κ τ 2 2 = 0 := rfl

/-- First row action of `PaperLib.GalileanSpace.galileanFrenetMatrix` on $(T, N, B)$, yielding
$\kappa N$. -/
lemma galileanFrenetMatrix_action_zero (κ τ : ℝ) (T N B : Fin 3 → ℝ) :
    (∑ j : Fin 3, galileanFrenetMatrix κ τ 0 j • ![T, N, B] j) = κ • N := by
  simp [Fin.sum_univ_three]

/-- Second row action of `PaperLib.GalileanSpace.galileanFrenetMatrix` on $(T, N, B)$, yielding
$\tau B$. -/
lemma galileanFrenetMatrix_action_one (κ τ : ℝ) (T N B : Fin 3 → ℝ) :
    (∑ j : Fin 3, galileanFrenetMatrix κ τ 1 j • ![T, N, B] j) = τ • B := by
  simp [Fin.sum_univ_three]

/-- Third row action of `PaperLib.GalileanSpace.galileanFrenetMatrix` on $(T, N, B)$, yielding
$-\tau N$. -/
lemma galileanFrenetMatrix_action_two (κ τ : ℝ) (T N B : Fin 3 → ℝ) :
    (∑ j : Fin 3, galileanFrenetMatrix κ τ 2 j • ![T, N, B] j) = -τ • N := by
  simp [Fin.sum_univ_three, neg_smul]

/-- Planar normalization derivative rule: for scalar functions $a, b : \mathbb{R} \to \mathbb{R}$
differentiable at $s$ with $a(s)^2 + b(s)^2 \neq 0$, differentiating
$(a^2 + b^2)^{-1/2} (0, a, b)$ at $s$ produces $(a(s)^2 + b(s)^2)^{-1/2} (0, -b(s), a(s))$ scaled
by $(a(s) b'(s) - a'(s) b(s)) / (a(s)^2 + b(s)^2)$. -/
theorem hasDerivAt_inv_sqrt_sq_add_smul_vec3 {a b : ℝ → ℝ} {a' b' s : ℝ}
    (ha : HasDerivAt a a' s) (hb : HasDerivAt b b' s) (hab : a s ^ 2 + b s ^ 2 ≠ 0) :
    HasDerivAt (fun t ↦ (Real.sqrt (a t ^ 2 + b t ^ 2))⁻¹ • vec3 0 (a t) (b t))
      (((a s * b' - a' * b s) / (a s ^ 2 + b s ^ 2)) •
        (Real.sqrt (a s ^ 2 + b s ^ 2))⁻¹ • vec3 0 (-b s) (a s)) s := by
  have hpos : 0 < a s ^ 2 + b s ^ 2 := lt_of_le_of_ne (by positivity) hab.symm
  have hr_ne : Real.sqrt (a s ^ 2 + b s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hr_sq : Real.sqrt (a s ^ 2 + b s ^ 2) ^ 2 = a s ^ 2 + b s ^ 2 := Real.sq_sqrt hpos.le
  have hsum : HasDerivAt (fun t ↦ a t ^ 2 + b t ^ 2)
      (2 * a s ^ (2 - 1) * a' + 2 * b s ^ (2 - 1) * b') s :=
    (HasDerivAt.pow ha 2).add (HasDerivAt.pow hb 2)
  have hsqrt : HasDerivAt (fun t ↦ Real.sqrt (a t ^ 2 + b t ^ 2))
      ((2 * a s ^ (2 - 1) * a' + 2 * b s ^ (2 - 1) * b') /
        (2 * Real.sqrt (a s ^ 2 + b s ^ 2))) s := HasDerivAt.sqrt hsum hab
  have hvec : HasDerivAt (fun t ↦ vec3 0 (a t) (b t)) (vec3 0 a' b') s :=
    hasDerivAt_vec3 (hasDerivAt_const s 0) ha hb
  refine ((HasDerivAt.inv hsqrt hr_ne).smul hvec).congr_deriv ?_
  simp only [Pi.inv_apply, vec3_smul, vec3_add, vec3_inj, mul_zero, add_zero, true_and]
  constructor
  · field_simp [hab, hr_ne]
    rw [hr_sq]
    ring
  · field_simp [hab, hr_ne]
    rw [hr_sq]
    ring

/-- First Galilean Frenet differential equation (`HasDerivAt` form) for a $C^2$ arc-length curve
`PaperLib.GalileanSpace.arcCurve` when $\kappa_\gamma(s) \neq 0$:
$\dot{T}_\gamma(s) = \kappa_\gamma(s) N_\gamma(s)$. -/
theorem hasDerivAt_frenetTangent_arcCurve {y z : ℝ → ℝ} (hy : ContDiff ℝ 2 y)
    (hz : ContDiff ℝ 2 z) {s : ℝ} (hκ : galileanCurvature (arcCurve y z) s ≠ 0) :
    HasDerivAt (frenetTangent (arcCurve y z))
      (galileanCurvature (arcCurve y z) s • frenetNormal (arcCurve y z) s) s := by
  have hd : HasDerivAt (frenetTangent (arcCurve y z)) (deriv (deriv (arcCurve y z)) s) s :=
    hasDerivAt_deriv_of_contDiff_two_real (contDiff_arcCurve_iff.mpr ⟨hy, hz⟩) s
  refine hd.congr_deriv ?_
  rw [frenetNormal_def, smul_smul, mul_inv_cancel₀ hκ, one_smul]

/-- First Galilean Frenet differential equation (`deriv` form):
$\dot{T}_\gamma(s) = \kappa_\gamma(s) N_\gamma(s)$. -/
theorem deriv_frenetTangent_arcCurve {y z : ℝ → ℝ} (hy : ContDiff ℝ 2 y) (hz : ContDiff ℝ 2 z)
    {s : ℝ} (hκ : galileanCurvature (arcCurve y z) s ≠ 0) :
    deriv (frenetTangent (arcCurve y z)) s =
      galileanCurvature (arcCurve y z) s • frenetNormal (arcCurve y z) s :=
  (hasDerivAt_frenetTangent_arcCurve hy hz hκ).deriv

/-- Second Galilean Frenet differential equation (`HasDerivAt` form) for a general $C^3$
arc-length curve `PaperLib.GalileanSpace.arcCurve` when $\kappa_\gamma(s) \neq 0$:
$\dot{N}_\gamma(s) = \tau_\gamma(s) B_\gamma(s)$. -/
theorem hasDerivAt_frenetNormal_arcCurve {y z : ℝ → ℝ} (hy : ContDiff ℝ 3 y)
    (hz : ContDiff ℝ 3 z) {s : ℝ} (hκ : galileanCurvature (arcCurve y z) s ≠ 0) :
    HasDerivAt (frenetNormal (arcCurve y z))
      (galileanTorsion (arcCurve y z) s • frenetBinormal (arcCurve y z) s) s := by
  have hy2 : ContDiff ℝ 2 y := contDiff_two_of_three hy
  have hz2 : ContDiff ℝ 2 z := contDiff_two_of_three hz
  have hab : deriv (deriv y) s ^ 2 + deriv (deriv z) s ^ 2 ≠ 0 :=
    (galileanCurvature_arcCurve_ne_zero_iff hy2 hz2 s).mp hκ
  have hfun : frenetNormal (arcCurve y z) = fun t ↦
      (Real.sqrt (deriv (deriv y) t ^ 2 + deriv (deriv z) t ^ 2))⁻¹ •
        vec3 0 (deriv (deriv y) t) (deriv (deriv z) t) := by
    ext t i
    rw [frenetNormal_arcCurve hy2 hz2 t, galileanCurvature_arcCurve hy2 hz2 t]
  rw [hfun]
  refine (hasDerivAt_inv_sqrt_sq_add_smul_vec3
    (hasDerivAt_deriv_deriv_of_contDiff_three_real hy s)
    (hasDerivAt_deriv_deriv_of_contDiff_three_real hz s) hab).congr_deriv ?_
  rw [galileanTorsion_arcCurve hy hz s, frenetBinormal_arcCurve hy2 hz2 s,
    galileanCurvature_arcCurve hy2 hz2 s]

/-- Second Galilean Frenet differential equation (`deriv` form):
$\dot{N}_\gamma(s) = \tau_\gamma(s) B_\gamma(s)$. -/
theorem deriv_frenetNormal_arcCurve {y z : ℝ → ℝ} (hy : ContDiff ℝ 3 y) (hz : ContDiff ℝ 3 z)
    {s : ℝ} (hκ : galileanCurvature (arcCurve y z) s ≠ 0) :
    deriv (frenetNormal (arcCurve y z)) s =
      galileanTorsion (arcCurve y z) s • frenetBinormal (arcCurve y z) s :=
  (hasDerivAt_frenetNormal_arcCurve hy hz hκ).deriv

/-- Third Galilean Frenet differential equation (`HasDerivAt` form) for a general $C^3$
arc-length curve `PaperLib.GalileanSpace.arcCurve` when $\kappa_\gamma(s) \neq 0$:
$\dot{B}_\gamma(s) = -\tau_\gamma(s) N_\gamma(s)$. -/
theorem hasDerivAt_frenetBinormal_arcCurve {y z : ℝ → ℝ} (hy : ContDiff ℝ 3 y)
    (hz : ContDiff ℝ 3 z) {s : ℝ} (hκ : galileanCurvature (arcCurve y z) s ≠ 0) :
    HasDerivAt (frenetBinormal (arcCurve y z))
      (-galileanTorsion (arcCurve y z) s • frenetNormal (arcCurve y z) s) s := by
  have hy2 : ContDiff ℝ 2 y := contDiff_two_of_three hy
  have hz2 : ContDiff ℝ 2 z := contDiff_two_of_three hz
  have hab : (-deriv (deriv z) s) ^ 2 + deriv (deriv y) s ^ 2 ≠ 0 := by
    have h0 := (galileanCurvature_arcCurve_ne_zero_iff hy2 hz2 s).mp hκ
    exact fun hc ↦ h0 (by linarith)
  have hfun : frenetBinormal (arcCurve y z) = fun t ↦
      (Real.sqrt ((-deriv (deriv z) t) ^ 2 + deriv (deriv y) t ^ 2))⁻¹ •
        vec3 0 (-deriv (deriv z) t) (deriv (deriv y) t) := by
    ext t i
    have hsq : (-deriv (deriv z) t) ^ 2 + deriv (deriv y) t ^ 2 =
        deriv (deriv y) t ^ 2 + deriv (deriv z) t ^ 2 := by ring
    rw [frenetBinormal_arcCurve hy2 hz2 t, galileanCurvature_arcCurve hy2 hz2 t, hsq]
  rw [hfun]
  have hnegz : HasDerivAt (fun t ↦ -deriv (deriv z) t) (-deriv (deriv (deriv z)) s) s :=
    HasDerivAt.neg (hasDerivAt_deriv_deriv_of_contDiff_three_real hz s)
  refine (hasDerivAt_inv_sqrt_sq_add_smul_vec3 hnegz
    (hasDerivAt_deriv_deriv_of_contDiff_three_real hy s) hab).congr_deriv ?_
  have hsq : (-deriv (deriv z) s) ^ 2 + deriv (deriv y) s ^ 2 =
      deriv (deriv y) s ^ 2 + deriv (deriv z) s ^ 2 := by ring
  rw [hsq, galileanTorsion_arcCurve hy hz s, frenetNormal_arcCurve hy2 hz2 s,
    galileanCurvature_arcCurve hy2 hz2 s]
  simp only [neg_smul, vec3_smul, vec3_neg, vec3_inj, mul_zero, neg_zero, true_and]
  constructor <;> ring

/-- Third Galilean Frenet differential equation (`deriv` form):
$\dot{B}_\gamma(s) = -\tau_\gamma(s) N_\gamma(s)$. -/
theorem deriv_frenetBinormal_arcCurve {y z : ℝ → ℝ} (hy : ContDiff ℝ 3 y) (hz : ContDiff ℝ 3 z)
    {s : ℝ} (hκ : galileanCurvature (arcCurve y z) s ≠ 0) :
    deriv (frenetBinormal (arcCurve y z)) s =
      -galileanTorsion (arcCurve y z) s • frenetNormal (arcCurve y z) s :=
  (hasDerivAt_frenetBinormal_arcCurve hy hz hκ).deriv

end GalileanFrenetEquations

section CurveAndTrihedronWitnesses

/-- The standard basis $(e_1, e_2, e_3)$ is a positively oriented Galilean orthonormal
trihedron. -/
lemma isGalileanOrthonormalTrihedron_e₁_e₂_e₃ : IsGalileanOrthonormalTrihedron e₁ e₂ e₃ :=
  ⟨e₁_zero, e₂_zero, (isUnitGalileanVec_iff e₂).mp isUnitGalileanVec_e₂, galileanCross_e₁_e₂.symm⟩

/-- The transposed standard basis $(e_1, e_3, e_2)$ fails $B = T \times_{\mathbb{G}} N$ and is not
a Galilean orthonormal trihedron. -/
lemma not_isGalileanOrthonormalTrihedron_e₁_e₃_e₂ : ¬ IsGalileanOrthonormalTrihedron e₁ e₃ e₂ := by
  rintro ⟨_, _, _, hB⟩
  rw [galileanCross_e₁_e₃] at hB
  have h1 := congrFun hB 1
  simp only [e₂_one, Pi.neg_apply] at h1
  norm_num at h1

/-- Positive witness for `PaperLib.GalileanSpace.IsAdmissibleCurve`. -/
lemma exists_isAdmissibleCurve : ∃ γ : ℝ → Fin 3 → ℝ, IsAdmissibleCurve γ :=
  ⟨arcCurve 0 0, isAdmissibleCurve_arcCurve (differentiable_const 0) (differentiable_const 0)⟩

/-- Negative witness for `PaperLib.GalileanSpace.IsAdmissibleCurve`. -/
lemma exists_not_isAdmissibleCurve : ∃ γ : ℝ → Fin 3 → ℝ, ¬ IsAdmissibleCurve γ := by
  refine ⟨0, fun h ↦ h.2 0 ?_⟩
  simp

/-- The rescaled temporal axis $\sigma(t) := (2 t, 0, 0)$ is an admissible curve that is not
parameterized by Galilean arc length. -/
lemma exists_isAdmissibleCurve_not_isArcLengthCurve :
    ∃ γ : ℝ → Fin 3 → ℝ, IsAdmissibleCurve γ ∧ ¬ IsArcLengthCurve γ := by
  refine ⟨fun t ↦ vec3 (2 * t) 0 0, ⟨?_, fun t ↦ ?_⟩, fun h ↦ ?_⟩
  · exact differentiable_vec3_iff.mpr
      ⟨differentiable_id.const_mul 2, differentiable_const 0, differentiable_const 0⟩
  · have hd : HasDerivAt (fun s : ℝ ↦ vec3 (2 * s) 0 0) (vec3 2 0 0) t :=
      hasDerivAt_vec3 (((hasDerivAt_id t).const_mul (2 : ℝ)).congr_deriv (mul_one 2))
        (hasDerivAt_const t 0) (hasDerivAt_const t 0)
    rw [hd.deriv, vec3_zero]
    norm_num
  · have h1 := h 1
    simp only [vec3_zero] at h1
    norm_num at h1

/-- Positive witness for `PaperLib.GalileanSpace.IsArcLengthCurve`. -/
lemma exists_isArcLengthCurve : ∃ γ : ℝ → Fin 3 → ℝ, IsArcLengthCurve γ :=
  ⟨arcCurve 0 0, isArcLengthCurve_arcCurve 0 0⟩

/-- Negative witness for `PaperLib.GalileanSpace.IsArcLengthCurve`. -/
lemma exists_not_isArcLengthCurve : ∃ γ : ℝ → Fin 3 → ℝ, ¬ IsArcLengthCurve γ :=
  ⟨0, fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (h 1).symm⟩

private lemma contDiff_sq_div_two {n : WithTop ℕ∞} : ContDiff ℝ n (fun s : ℝ ↦ s ^ 2 / 2) :=
  (contDiff_id.pow 2).div_const 2

private lemma deriv_sq_div_two : deriv (fun s : ℝ ↦ s ^ 2 / 2) = id := by
  ext s
  rw [id_eq]
  exact (((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring)).deriv

private lemma deriv_deriv_sq_div_two (s : ℝ) : deriv (deriv (fun t : ℝ ↦ t ^ 2 / 2)) s = 1 := by
  rw [deriv_sq_div_two, deriv_id]

private lemma deriv_deriv_deriv_sq_div_two (s : ℝ) :
    deriv (deriv (deriv (fun t : ℝ ↦ t ^ 2 / 2))) s = 0 := by
  have hfun : deriv (deriv (fun t : ℝ ↦ t ^ 2 / 2)) = fun _ ↦ (1 : ℝ) :=
    funext deriv_deriv_sq_div_two
  rw [hfun, deriv_const]

/-- The planar parabola $\Gamma_{s^2 / 2, 0}(s) = (s, s^2 / 2, 0)$ has constant unit Galilean
curvature $\kappa(s) = 1$. -/
lemma galileanCurvature_arcCurve_sq_div_two (s : ℝ) :
    galileanCurvature (arcCurve (fun t ↦ t ^ 2 / 2) (fun _ ↦ 0)) s = 1 := by
  rw [galileanCurvature_arcCurve contDiff_sq_div_two contDiff_const s, deriv_deriv_sq_div_two]
  simp

/-- The planar parabola $\Gamma_{s^2 / 2, 0}(s) = (s, s^2 / 2, 0)$ has identically vanishing
Galilean torsion $\tau(s) = 0$. -/
lemma galileanTorsion_arcCurve_sq_div_two (s : ℝ) :
    galileanTorsion (arcCurve (fun t ↦ t ^ 2 / 2) (fun _ ↦ 0)) s = 0 := by
  rw [galileanTorsion_arcCurve contDiff_sq_div_two contDiff_const s, deriv_deriv_sq_div_two,
    deriv_deriv_deriv_sq_div_two]
  simp

/-- Stationary spatial Frenet frame and tangent derivative of the planar parabola
$\Gamma_{s^2 / 2, 0}(s) = (s, s^2 / 2, 0)$: $(T(s), N(s), B(s)) = ((1, s, 0), e_2, e_3)$ and
$\dot{T}(s) = e_2$. -/
lemma frenetTrihedron_arcCurve_sq_div_two (s : ℝ) :
    frenetTangent (arcCurve (fun t ↦ t ^ 2 / 2) (fun _ ↦ 0)) s = vec3 1 s 0 ∧
      frenetNormal (arcCurve (fun t ↦ t ^ 2 / 2) (fun _ ↦ 0)) s = e₂ ∧
      frenetBinormal (arcCurve (fun t ↦ t ^ 2 / 2) (fun _ ↦ 0)) s = e₃ ∧
      deriv (frenetTangent (arcCurve (fun t ↦ t ^ 2 / 2) (fun _ ↦ 0))) s = e₂ := by
  have hy2 : ContDiff ℝ 2 (fun t : ℝ ↦ t ^ 2 / 2) := contDiff_sq_div_two
  have hz2 : ContDiff ℝ 2 (fun _ : ℝ ↦ (0 : ℝ)) := contDiff_const
  have hκ1 : galileanCurvature (arcCurve (fun t ↦ t ^ 2 / 2) (fun _ ↦ 0)) s = 1 :=
    galileanCurvature_arcCurve_sq_div_two s
  have hN : frenetNormal (arcCurve (fun t ↦ t ^ 2 / 2) (fun _ ↦ 0)) s = e₂ := by
    rw [frenetNormal_arcCurve hy2 hz2 s, hκ1, deriv_deriv_sq_div_two, e₂_def]
    simp
  refine ⟨?_, hN, ?_, ?_⟩
  · rw [frenetTangent_arcCurve (differentiable_of_contDiff_two hy2 s) (differentiableAt_const 0),
      deriv_sq_div_two]
    simp
  · rw [frenetBinormal_arcCurve hy2 hz2 s, hκ1, deriv_deriv_sq_div_two, e₃_def]
    simp
  · have hκ_ne : galileanCurvature (arcCurve (fun t ↦ t ^ 2 / 2) (fun _ ↦ 0)) s ≠ 0 := by
      rw [hκ1]
      exact one_ne_zero
    rw [deriv_frenetTangent_arcCurve hy2 hz2 hκ_ne, hκ1, hN, one_smul]

/-- Positive witness for `PaperLib.GalileanSpace.IsGalileanOrthonormalTrihedron`. -/
lemma exists_isGalileanOrthonormalTrihedron :
    ∃ T N B : Fin 3 → ℝ, IsGalileanOrthonormalTrihedron T N B :=
  ⟨e₁, e₂, e₃, isGalileanOrthonormalTrihedron_e₁_e₂_e₃⟩

/-- Negative witness for `PaperLib.GalileanSpace.IsGalileanOrthonormalTrihedron`. -/
lemma exists_not_isGalileanOrthonormalTrihedron :
    ∃ T N B : Fin 3 → ℝ, ¬ IsGalileanOrthonormalTrihedron T N B :=
  ⟨e₁, e₃, e₂, not_isGalileanOrthonormalTrihedron_e₁_e₃_e₂⟩

end CurveAndTrihedronWitnesses

end PaperLib.GalileanSpace
