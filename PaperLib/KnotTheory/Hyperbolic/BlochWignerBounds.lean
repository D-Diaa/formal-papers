/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import PaperLib.KnotTheory.Hyperbolic.BlochWignerCocycle

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Ideal Octahedra in `OnePoint ℂ` and Projective Octahedral Twist Volume Bounds

This module builds on `BlochWignerCocycle` and the canonical `HyperbolicSurface.idealTetraVolume`
and `TauCeti.Polylog.blochWigner` carriers to define ideal hyperbolic octahedra in `OnePoint ℂ`
via six ideal vertices, establish the sharp upper volume bound $v_8 = 4 G$ and equality
characterization, construct a one-parameter vertical-axis family realizing both $v_8$ and an
intermediate-value witness of exact volume $2 v_3$, and prove sharp projective octahedral twist
volume bounds $\mathrm{Vol}(D) \le v_8 (t - 1) = 4 G (t - 1) < 4 v_3 (t - 1)$.

All proofs use standard Lean axioms only.

## Main definitions

* `PaperLib.KnotTheory.Hyperbolic.IdealOctahedronPoints`,
  `PaperLib.KnotTheory.Hyperbolic.octahedralPointsVolume`: ideal octahedra in `OnePoint ℂ`
  defined via six ideal vertices and their hyperbolic volume.
* `PaperLib.KnotTheory.Hyperbolic.verticalAxisOctahedronPoints`,
  `PaperLib.KnotTheory.Hyperbolic.regularIdealOctahedronPoints`,
  `PaperLib.KnotTheory.Hyperbolic.figureEightVolumeOctahedronPoints`: one-parameter vertical-axis
  family realizing the regular ideal octahedron at $r = 1$ and an IVT-selected octahedron of exact
  volume $2 v_3$.
* `PaperLib.KnotTheory.Hyperbolic.OctahedralTwistDecomposition`,
  `PaperLib.KnotTheory.Hyperbolic.octahedralTwistVolume`,
  `PaperLib.KnotTheory.Hyperbolic.regularOctahedralTwistDecomposition`,
  `PaperLib.KnotTheory.Hyperbolic.submaximalOctahedralTwistDecomposition`: projective octahedral
  twist decompositions in `OnePoint ℂ`, their hyperbolic volume, regular sharpness families, and a
  submaximal $t = 2$ witness.

## Main results

* `PaperLib.KnotTheory.Hyperbolic.octahedralPointsVolume_le_regular`,
  `PaperLib.KnotTheory.Hyperbolic.octahedralPointsVolume_eq_regular_iff`: sharp upper volume
  bound $v_8 = 4 G$ for ideal octahedra in `OnePoint ℂ` and its equality characterization.
* `PaperLib.KnotTheory.Hyperbolic.octahedralPointsVolume_regular`,
  `PaperLib.KnotTheory.Hyperbolic.octahedralPointsVolume_figureEight`: exact volumes $v_8$ and
  $2 v_3$ along the vertical-axis family.
* `PaperLib.KnotTheory.Hyperbolic.octahedralTwist_blochWigner_upperBound`,
  `PaperLib.KnotTheory.Hyperbolic.octahedralTwistVolume_regular`,
  `PaperLib.KnotTheory.Hyperbolic.octahedralTwistVolume_submaximal`: sharp projective octahedral
  twist upper volume bound $\mathrm{Vol}(D) \le v_8 (t - 1) = 4 G (t - 1) < 4 v_3 (t - 1)$, with
  sharpness for all $t \ge 2$ and a strict submaximal witness at $t = 2$.

## References

* Marc Lackenby, *The volume of hyperbolic alternating link complements* (with an appendix by
  Ian Agol and Dylan Thurston), Proc. London Math. Soc. (2004),
  `doi:10.1112/s0024611503014291`.
* Igor Rivin, *Euclidean Structures on Simplicial Surfaces and Hyperbolic Volume*,
  Ann. of Math. (1994), `doi:10.2307/2118572`.
* William P. Thurston, *The Geometry and Topology of Three-Manifolds*, Princeton University
  lecture notes (1980), Chapter 4.
* John Milnor, *Hyperbolic geometry: The first 150 years*, Bull. Amer. Math. Soc. (N.S.) 6 (1982),
  no. 1, 9–24, `doi:10.1090/s0273-0979-1982-14958-8`.
-/

public section

namespace PaperLib.KnotTheory.Hyperbolic

open scoped Real MatrixGroups
open OnePoint

/-! ## Section 1: Ideal Octahedra in `OnePoint ℂ` -/

/-- Complex cross-ratio of the $k$-th ideal tetrahedron around the central axis `(axisA, axisB)`
and consecutive equatorial vertices `(ring k, ring (k + 1))`, evaluated via
`Option.elim · 0 id`. -/
noncomputable def octahedralCrossRatio (axisA axisB : OnePoint ℂ) (ring : Fin 4 → OnePoint ℂ)
    (k : Fin 4) : ℂ :=
  Option.elim (OnePoint.crossRatio axisA (ring k) axisB (ring (k + 1))) 0 id

/-- Definitional formula for `octahedralCrossRatio`. -/
theorem octahedralCrossRatio_def (axisA axisB : OnePoint ℂ) (ring : Fin 4 → OnePoint ℂ)
    (k : Fin 4) :
    octahedralCrossRatio axisA axisB ring k =
      Option.elim (OnePoint.crossRatio axisA (ring k) axisB (ring (k + 1))) 0 id := by
  rfl

/-- Six ideal vertices in `OnePoint ℂ` forming a positively oriented ideal hyperbolic octahedron
decomposed into four ideal tetrahedra around the central axis `(axisA, axisB)` whose interior
dihedral angles around the axis sum to $2\pi$. -/
structure IdealOctahedronPoints where
  /-- First pole of the central axis in $\widehat{\mathbb{C}}$. -/
  axisA : OnePoint ℂ
  /-- Second pole of the central axis in $\widehat{\mathbb{C}}$. -/
  axisB : OnePoint ℂ
  /-- Four equatorial ideal vertices ordered cyclically around the central axis. -/
  ring : Fin 4 → OnePoint ℂ
  /-- Positive orientation ($\mathrm{Im}\, z_k > 0$) of each constituent cross-ratio. -/
  shape_im_pos : ∀ k : Fin 4, 0 < (octahedralCrossRatio axisA axisB ring k).im
  /-- Total dihedral angle $2\pi$ around the central axis `(axisA, axisB)`. -/
  axis_angle_sum :
    ∑ k : Fin 4, Complex.arg (octahedralCrossRatio axisA axisB ring k) = 2 * Real.pi

/-- The complex shape parameter $z_k$ of the $k$-th constituent ideal tetrahedron of `O`. -/
noncomputable def IdealOctahedronPoints.shape (O : IdealOctahedronPoints) (k : Fin 4) : ℂ :=
  octahedralCrossRatio O.axisA O.axisB O.ring k

/-- Definitional formula for `IdealOctahedronPoints.shape`. -/
theorem IdealOctahedronPoints.shape_def (O : IdealOctahedronPoints) (k : Fin 4) :
    O.shape k = octahedralCrossRatio O.axisA O.axisB O.ring k := by
  rfl

/-- The cross-ratio around the central axis equals the finite complex coercion of `O.shape k`. -/
theorem IdealOctahedronPoints.crossRatio_eq_shape (O : IdealOctahedronPoints) (k : Fin 4) :
    OnePoint.crossRatio O.axisA (O.ring k) O.axisB (O.ring (k + 1)) =
      (O.shape k : OnePoint ℂ) := by
  have him := O.shape_im_pos k
  rw [IdealOctahedronPoints.shape_def, octahedralCrossRatio_def]
  cases hcr : OnePoint.crossRatio O.axisA (O.ring k) O.axisB (O.ring (k + 1)) with
  | infty =>
    rw [octahedralCrossRatio_def, hcr] at him
    exact absurd him (by change ¬(0 : ℝ) < (0 : ℂ).im; simp)
  | coe z => rfl

/-- Total hyperbolic volume of an ideal octahedron in `OnePoint ℂ`, given by the sum of the
four canonical projective ideal tetrahedron volumes `HyperbolicSurface.idealTetraVolume` around
the central axis `(O.axisA, O.axisB)`. -/
noncomputable def octahedralPointsVolume (O : IdealOctahedronPoints) : ℝ :=
  ∑ k : Fin 4, HyperbolicSurface.idealTetraVolume O.axisA O.axisB (O.ring k) (O.ring (k + 1))

/-- Definitional formula for `octahedralPointsVolume`. -/
theorem octahedralPointsVolume_def (O : IdealOctahedronPoints) :
    octahedralPointsVolume O =
      ∑ k : Fin 4,
        HyperbolicSurface.idealTetraVolume O.axisA O.axisB (O.ring k) (O.ring (k + 1)) := by
  rfl

/-- Each constituent ideal tetrahedron volume equals `TauCeti.Polylog.blochWigner (O.shape k)`. -/
theorem IdealOctahedronPoints.tetraVolume_eq_blochWigner (O : IdealOctahedronPoints) (k : Fin 4) :
    HyperbolicSurface.idealTetraVolume O.axisA O.axisB (O.ring k) (O.ring (k + 1)) =
      TauCeti.Polylog.blochWigner (O.shape k) := by
  have hperm :
      HyperbolicSurface.idealTetraVolume O.axisA O.axisB (O.ring k) (O.ring (k + 1)) =
        HyperbolicSurface.idealTetraVolume (O.ring (k + 1)) O.axisA (O.ring k) O.axisB := by
    rw [HyperbolicSurface.idealTetraVolume_swap₂₃ O.axisA (O.ring k) O.axisB (O.ring (k + 1)),
      HyperbolicSurface.idealTetraVolume_swap₃₄ O.axisA (O.ring k) (O.ring (k + 1)) O.axisB,
      HyperbolicSurface.idealTetraVolume_swap₂₃ O.axisA (O.ring (k + 1)) (O.ring k) O.axisB,
      HyperbolicSurface.idealTetraVolume_swap₁₂ (O.ring (k + 1)) O.axisA (O.ring k) O.axisB]
    ring
  rw [hperm, HyperbolicSurface.idealTetraVolume_def, O.crossRatio_eq_shape k,
    HyperbolicSurface.blochWignerOnePoint_coe]

/-- Volume of `O : IdealOctahedronPoints` as the sum of canonical Bloch–Wigner volumes of its
four complex shape parameters. -/
theorem octahedralPointsVolume_eq_sum_blochWigner (O : IdealOctahedronPoints) :
    octahedralPointsVolume O = ∑ k : Fin 4, TauCeti.Polylog.blochWigner (O.shape k) := by
  rw [octahedralPointsVolume_def]
  exact Finset.sum_congr rfl fun k _ ↦ O.tetraVolume_eq_blochWigner k

private lemma arg_pos_of_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < Complex.arg z :=
  lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hz.le) fun h ↦
    ne_of_gt hz (Complex.arg_eq_zero_iff.mp h.symm).2

private lemma im_one_sub_inv_pos {z : ℂ} (hz : 0 < z.im) : 0 < (1 - z⁻¹).im := by
  rw [Complex.sub_im, Complex.one_im, Complex.inv_im, zero_sub, neg_div, neg_neg]
  exact div_pos hz (Complex.normSq_pos.mpr fun h ↦ by simp [h] at hz)

private lemma im_inv_one_sub_pos {z : ℂ} (hz : 0 < z.im) : 0 < ((1 - z)⁻¹).im := by
  have h1z : 1 - z ≠ 0 := fun h ↦ by
    have := congrArg Complex.im (eq_of_sub_eq_zero h); simp at this; linarith
  rw [Complex.inv_im, Complex.sub_im, Complex.one_im, zero_sub, neg_neg]
  exact div_pos hz (Complex.normSq_pos.mpr h1z)

/-- Extract the dihedral-angle assignment `IdealOctahedronAngles` associated to an ideal
octahedron in `OnePoint ℂ`. -/
noncomputable def IdealOctahedronPoints.toAngles (O : IdealOctahedronPoints) :
    IdealOctahedronAngles where
  θ := fun k ↦ Complex.arg (O.shape k)
  α := fun k ↦ Complex.arg (1 - (O.shape k)⁻¹)
  β := fun k ↦ Complex.arg (1 - O.shape k)⁻¹
  θ_pos := fun k ↦ arg_pos_of_im_pos (O.shape_im_pos k)
  α_pos := fun k ↦ arg_pos_of_im_pos (im_one_sub_inv_pos (O.shape_im_pos k))
  β_pos := fun k ↦ arg_pos_of_im_pos (im_inv_one_sub_pos (O.shape_im_pos k))
  angle_sum := fun k ↦
    TauCeti.Polylog.arg_add_arg_one_sub_inv_add_arg_inv_one_sub (O.shape_im_pos k)
  axis_sum := O.axis_angle_sum

/-- The projective ideal octahedral volume equals the angle-sum octahedral volume of
`O.toAngles`. -/
theorem octahedralPointsVolume_eq_octahedronVolume (O : IdealOctahedronPoints) :
    octahedralPointsVolume O = octahedronVolume O.toAngles := by
  rw [octahedralPointsVolume_eq_sum_blochWigner, octahedronVolume_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [blochWigner_eq_idealTetraAngleVolume]; rfl

/-- Strict positivity of the hyperbolic volume of every ideal octahedron in `OnePoint ℂ`. -/
theorem octahedralPointsVolume_pos (O : IdealOctahedronPoints) :
    0 < octahedralPointsVolume O := by
  rw [octahedralPointsVolume_eq_octahedronVolume]; exact octahedronVolume_pos O.toAngles

/-- Sharp upper volume bound for ideal octahedra in `OnePoint ℂ`:
$\mathrm{Vol}(O) \le v_8 = 8\Lambda(\pi/4) = 4 G$. -/
theorem octahedralPointsVolume_le_regular (O : IdealOctahedronPoints) :
    octahedralPointsVolume O ≤ regularIdealOctahedronVolume := by
  rw [octahedralPointsVolume_eq_octahedronVolume]; exact (octahedronVolume_le_regular O.toAngles).1

/-- Catalan-constant upper bound for ideal octahedra in `OnePoint ℂ`:
$\mathrm{Vol}(O) \le 4 \sum_{n=0}^{\infty} (-1)^n / (2n + 1)^2$. -/
theorem octahedralPointsVolume_le_four_catalan (O : IdealOctahedronPoints) :
    octahedralPointsVolume O ≤ 4 * ∑' n : ℕ, (-1 : ℝ) ^ n / ((2 * n + 1 : ℝ) ^ 2) := by
  rw [← regularIdealOctahedronVolume_eq_four_catalan]; exact octahedralPointsVolume_le_regular O

/-- Characterization of maximal-volume ideal octahedra in `OnePoint ℂ`:
$\mathrm{Vol}(O) = v_8$ if and only if every constituent shape parameter equals $i$. -/
theorem octahedralPointsVolume_eq_regular_iff (O : IdealOctahedronPoints) :
    octahedralPointsVolume O = regularIdealOctahedronVolume ↔
      ∀ k : Fin 4, O.shape k = Complex.I := by
  rw [octahedralPointsVolume_eq_octahedronVolume, (octahedronVolume_le_regular O.toAngles).2]
  constructor
  · intro hall k
    obtain ⟨hθ, hα, _⟩ := hall k
    dsimp only [IdealOctahedronPoints.toAngles] at hθ hα
    set z : ℂ := O.shape k
    set r : ℝ := z.im
    have hzim : 0 < r := O.shape_im_pos k
    have hz0 : z ≠ 0 := fun h ↦ by simp [r, h] at hzim
    have hzre : z.re = 0 := by
      have hcos := Complex.cos_arg hz0
      rw [hθ, Real.cos_pi_div_two] at hcos
      exact (div_eq_zero_iff.mp hcos.symm).resolve_right (norm_ne_zero_iff.mpr hz0)
    have hz_eq : z = (r : ℂ) * Complex.I := Complex.ext (by simp [hzre]) (by simp [r])
    have h1zinv : 1 - z⁻¹ = (1 : ℂ) + ((r⁻¹ : ℝ) : ℂ) * Complex.I := by
      rw [hz_eq, Complex.ofReal_inv]
      have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hzim.ne'
      field_simp [hr0]
      ring_nf; rw [Complex.I_sq]; ring
    have hne_w : (1 - z⁻¹) ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; rw [h1zinv] at this; simp at this
    have hcos_w := Complex.cos_arg hne_w; have hsin_w := Complex.sin_arg (1 - z⁻¹)
    rw [hα, Real.cos_pi_div_four] at hcos_w; rw [hα, Real.sin_pi_div_four] at hsin_w
    have hre_eq_im : (1 - z⁻¹).re = (1 - z⁻¹).im :=
      (div_left_inj₀ (norm_ne_zero_iff.mpr hne_w)).mp (hcos_w.symm.trans hsin_w)
    rw [h1zinv] at hre_eq_im
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.one_im, Complex.mul_im, zero_add] at hre_eq_im
    have hr1 : r = 1 := by
      have := congrArg Inv.inv hre_eq_im; simpa using this.symm
    rw [hz_eq, hr1, Complex.ofReal_one, one_mul]
  · intro hall k
    dsimp only [IdealOctahedronPoints.toAngles]
    rw [hall k, Complex.arg_I]
    have h1pI : Complex.arg ((1 : ℂ) + Complex.I) = Real.pi / 4 := by
      have hsq : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
        rw [← mul_div_assoc, Real.mul_self_sqrt (by norm_num)]; norm_num
      have h1 : (1 : ℂ) + Complex.I =
          ((Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
        apply Complex.ext
        · rw [Complex.add_re, Complex.one_re, Complex.I_re, add_zero, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_four, hsq]
        · rw [Complex.add_im, Complex.one_im, Complex.I_im, zero_add, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
            Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_four, hsq]
      rw [h1, Complex.arg_real_mul _ (Real.sqrt_pos.mpr (by norm_num)), Complex.arg_exp_mul_I]
      exact (toIocMod_eq_self Real.two_pi_pos).mpr
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have h2 : Complex.arg (1 - Complex.I⁻¹) = Real.pi / 4 := by
      rw [Complex.inv_I, sub_neg_eq_add, h1pI]
    have hsum := TauCeti.Polylog.arg_add_arg_one_sub_inv_add_arg_inv_one_sub
      (show 0 < Complex.I.im by simp)
    rw [Complex.arg_I, h2] at hsum
    exact ⟨rfl, h2, by linarith⟩

/-- Dihedral angle `θ` of `O.toAngles`. -/
@[simp] theorem IdealOctahedronPoints.toAngles_θ (O : IdealOctahedronPoints) (k : Fin 4) :
    O.toAngles.θ k = Complex.arg (O.shape k) := by rfl

/-- Dihedral angle `α` of `O.toAngles`. -/
@[simp] theorem IdealOctahedronPoints.toAngles_α (O : IdealOctahedronPoints) (k : Fin 4) :
    O.toAngles.α k = Complex.arg (1 - (O.shape k)⁻¹) := by rfl

/-- Dihedral angle `β` of `O.toAngles`. -/
@[simp] theorem IdealOctahedronPoints.toAngles_β (O : IdealOctahedronPoints) (k : Fin 4) :
    O.toAngles.β k = Complex.arg (1 - O.shape k)⁻¹ := by rfl

/-- Projective invariance of ideal octahedra in `OnePoint ℂ` under
$g \in \mathrm{PGL}(2, \mathbb{C})$. -/
noncomputable def IdealOctahedronPoints.smul (g : PGL(2, ℂ)) (O : IdealOctahedronPoints) :
    IdealOctahedronPoints where
  axisA := g • O.axisA
  axisB := g • O.axisB
  ring := fun k ↦ g • O.ring k
  shape_im_pos := fun k ↦ by
    simpa [octahedralCrossRatio_def, OnePoint.crossRatio_smul] using O.shape_im_pos k
  axis_angle_sum := by
    simpa [octahedralCrossRatio_def, OnePoint.crossRatio_smul] using O.axis_angle_sum

/-- First pole of `O.smul g`. -/
@[simp] theorem IdealOctahedronPoints.smul_axisA (g : PGL(2, ℂ)) (O : IdealOctahedronPoints) :
    (O.smul g).axisA = g • O.axisA := by rfl

/-- Second pole of `O.smul g`. -/
@[simp] theorem IdealOctahedronPoints.smul_axisB (g : PGL(2, ℂ)) (O : IdealOctahedronPoints) :
    (O.smul g).axisB = g • O.axisB := by rfl

/-- Equatorial vertex `k` of `O.smul g`. -/
@[simp] theorem IdealOctahedronPoints.smul_ring (g : PGL(2, ℂ)) (O : IdealOctahedronPoints)
    (k : Fin 4) : (O.smul g).ring k = g • O.ring k := by rfl

/-- Projective invariance of `octahedralPointsVolume` under $\mathrm{PGL}(2, \mathbb{C})$. -/
@[simp] theorem octahedralPointsVolume_smul (g : PGL(2, ℂ)) (O : IdealOctahedronPoints) :
    octahedralPointsVolume (O.smul g) = octahedralPointsVolume O := by
  rw [octahedralPointsVolume_def, octahedralPointsVolume_def]
  exact Finset.sum_congr rfl fun k _ ↦
    HyperbolicSurface.idealTetraVolume_smul g O.axisA O.axisB (O.ring k) (O.ring (k + 1))

private def verticalAxisRing (r : ℝ) : Fin 4 → OnePoint ℂ :=
  ![((1 : ℂ) : OnePoint ℂ), (((r : ℂ) * Complex.I) : OnePoint ℂ),
    ((-1 : ℂ) : OnePoint ℂ), ((-(r : ℂ) * Complex.I) : OnePoint ℂ)]

private lemma verticalAxis_crossRatios {r : ℝ} (hr : 0 < r) :
    octahedralCrossRatio ((0 : ℂ) : OnePoint ℂ) ∞ (verticalAxisRing r) 0 = (r : ℂ) * Complex.I ∧
    octahedralCrossRatio ((0 : ℂ) : OnePoint ℂ) ∞ (verticalAxisRing r) 1 =
      ((r⁻¹ : ℝ) : ℂ) * Complex.I ∧
    octahedralCrossRatio ((0 : ℂ) : OnePoint ℂ) ∞ (verticalAxisRing r) 2 = (r : ℂ) * Complex.I ∧
    octahedralCrossRatio ((0 : ℂ) : OnePoint ℂ) ∞ (verticalAxisRing r) 3 =
      ((r⁻¹ : ℝ) : ℂ) * Complex.I := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hri0 : (r : ℂ) * Complex.I ≠ 0 := mul_ne_zero hr0 Complex.I_ne_zero
  have hnri0 : -(r : ℂ) * Complex.I ≠ 0 := by simp [hr0]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [octahedralCrossRatio_def]
    have hcr : OnePoint.crossRatio ((0 : ℂ) : OnePoint ℂ) (verticalAxisRing r 0) ∞
        (verticalAxisRing r (0 + 1)) = (((r : ℂ) * Complex.I) : OnePoint ℂ) := by
      change OnePoint.crossRatio ((0 : ℂ) : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ) ∞
          (((r : ℂ) * Complex.I) : OnePoint ℂ) = _
      rw [OnePoint.crossRatio_coe_coe_infty_coe (by norm_num : (0 : ℂ) ≠ 1)]
      congr 1; ring
    rw [hcr]; rfl
  · rw [octahedralCrossRatio_def]
    have hcr : OnePoint.crossRatio ((0 : ℂ) : OnePoint ℂ) (verticalAxisRing r 1) ∞
        (verticalAxisRing r (1 + 1)) = ((((r⁻¹ : ℝ) : ℂ) * Complex.I) : OnePoint ℂ) := by
      change OnePoint.crossRatio ((0 : ℂ) : OnePoint ℂ) (((r : ℂ) * Complex.I) : OnePoint ℂ) ∞
          ((-1 : ℂ) : OnePoint ℂ) = _
      rw [OnePoint.crossRatio_coe_coe_infty_coe hri0.symm]
      congr 1
      rw [Complex.ofReal_inv]; field_simp [hr0]; ring_nf; rw [Complex.I_sq]; ring
    rw [hcr]; rfl
  · rw [octahedralCrossRatio_def]
    have hcr : OnePoint.crossRatio ((0 : ℂ) : OnePoint ℂ) (verticalAxisRing r 2) ∞
        (verticalAxisRing r (2 + 1)) = (((r : ℂ) * Complex.I) : OnePoint ℂ) := by
      change OnePoint.crossRatio ((0 : ℂ) : OnePoint ℂ) ((-1 : ℂ) : OnePoint ℂ) ∞
          ((-(r : ℂ) * Complex.I) : OnePoint ℂ) = _
      rw [OnePoint.crossRatio_coe_coe_infty_coe (by norm_num : (0 : ℂ) ≠ -1)]
      congr 1; ring
    rw [hcr]; rfl
  · rw [octahedralCrossRatio_def]
    have hcr : OnePoint.crossRatio ((0 : ℂ) : OnePoint ℂ) (verticalAxisRing r 3) ∞
        (verticalAxisRing r (3 + 1)) = ((((r⁻¹ : ℝ) : ℂ) * Complex.I) : OnePoint ℂ) := by
      change OnePoint.crossRatio ((0 : ℂ) : OnePoint ℂ) ((-(r : ℂ) * Complex.I) : OnePoint ℂ) ∞
          ((1 : ℂ) : OnePoint ℂ) = _
      rw [OnePoint.crossRatio_coe_coe_infty_coe hnri0.symm]
      congr 1
      rw [Complex.ofReal_inv]; field_simp [hr0]; ring_nf; rw [Complex.I_sq]; ring
    rw [hcr]; rfl

/-- One-parameter vertical-axis family of ideal octahedra in `OnePoint ℂ` with central axis
`(0, ∞)` and equatorial ring `(1, r i, -1, -r i)` for $r > 0$. -/
noncomputable def verticalAxisOctahedronPoints (r : ℝ) (hr : 0 < r) :
    IdealOctahedronPoints where
  axisA := ((0 : ℂ) : OnePoint ℂ)
  axisB := ∞
  ring := verticalAxisRing r
  shape_im_pos := fun k ↦ by
    obtain ⟨h0, h1, h2, h3⟩ := verticalAxis_crossRatios hr
    fin_cases k
    · change 0 < (octahedralCrossRatio ((0 : ℂ) : OnePoint ℂ) ∞ (verticalAxisRing r) 0).im
      rw [h0]; simp [hr]
    · change 0 < (octahedralCrossRatio ((0 : ℂ) : OnePoint ℂ) ∞ (verticalAxisRing r) 1).im
      rw [h1]; simp [inv_pos.mpr hr]
    · change 0 < (octahedralCrossRatio ((0 : ℂ) : OnePoint ℂ) ∞ (verticalAxisRing r) 2).im
      rw [h2]; simp [hr]
    · change 0 < (octahedralCrossRatio ((0 : ℂ) : OnePoint ℂ) ∞ (verticalAxisRing r) 3).im
      rw [h3]; simp [inv_pos.mpr hr]
  axis_angle_sum := by
    obtain ⟨h0, h1, h2, h3⟩ := verticalAxis_crossRatios hr
    rw [Fin.sum_univ_four, h0, h1, h2, h3, Complex.arg_real_mul _ hr,
      Complex.arg_real_mul _ (inv_pos.mpr hr), Complex.arg_I]; ring

private lemma blochWigner_inv_mul_I (r : ℝ) :
    TauCeti.Polylog.blochWigner (((r⁻¹ : ℝ) : ℂ) * Complex.I) =
      TauCeti.Polylog.blochWigner ((r : ℂ) * Complex.I) := by
  by_cases hr : r = 0
  · simp [hr]
  · have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    have heq : ((r⁻¹ : ℝ) : ℂ) * Complex.I = starRingEnd ℂ (((r : ℂ) * Complex.I)⁻¹) := by
      rw [Complex.ofReal_inv, map_inv₀, map_mul, Complex.conj_ofReal, Complex.conj_I]
      field_simp [hr0]; rw [Complex.I_sq]
    rw [heq, TauCeti.Polylog.blochWigner_conj, TauCeti.Polylog.blochWigner_inv, neg_neg]

/-- Volume of the vertical-axis ideal octahedron at parameter $r > 0$:
$\mathrm{Vol}(O_r) = 4 D(r i)$. -/
theorem octahedralPointsVolume_verticalAxis (r : ℝ) (hr : 0 < r) :
    octahedralPointsVolume (verticalAxisOctahedronPoints r hr) =
      4 * TauCeti.Polylog.blochWigner ((r : ℂ) * Complex.I) := by
  obtain ⟨h0, h1, h2, h3⟩ := verticalAxis_crossRatios hr
  rw [octahedralPointsVolume_eq_sum_blochWigner, Fin.sum_univ_four]
  change
    TauCeti.Polylog.blochWigner
        (octahedralCrossRatio ((0 : ℂ) : OnePoint ℂ) ∞ (verticalAxisRing r) 0) +
      TauCeti.Polylog.blochWigner
        (octahedralCrossRatio ((0 : ℂ) : OnePoint ℂ) ∞ (verticalAxisRing r) 1) +
      TauCeti.Polylog.blochWigner
        (octahedralCrossRatio ((0 : ℂ) : OnePoint ℂ) ∞ (verticalAxisRing r) 2) +
      TauCeti.Polylog.blochWigner
        (octahedralCrossRatio ((0 : ℂ) : OnePoint ℂ) ∞ (verticalAxisRing r) 3) = _
  rw [h0, h1, h2, h3, blochWigner_inv_mul_I]; ring

/-- Canonical regular ideal octahedron in `OnePoint ℂ` with vertices
$\{0, \infty, 1, i, -1, -i\}$. -/
noncomputable def regularIdealOctahedronPoints : IdealOctahedronPoints :=
  verticalAxisOctahedronPoints 1 one_pos

/-- The canonical regular ideal octahedron in `OnePoint ℂ` achieves exact volume $v_8 = 4 G$. -/
theorem octahedralPointsVolume_regular :
    octahedralPointsVolume regularIdealOctahedronPoints = regularIdealOctahedronVolume := by
  dsimp only [regularIdealOctahedronPoints]
  rw [octahedralPointsVolume_verticalAxis 1 one_pos, Complex.ofReal_one, one_mul,
    ← regularIdealOctahedronVolume_eq_four_blochWigner_I]

/-- Strict inequality $2 v_3 < v_8$ comparing twice the regular ideal tetrahedron volume with
the regular ideal octahedron volume. -/
theorem two_mul_regularIdealTetrahedronVolume_lt_regularIdealOctahedronVolume :
    2 * regularIdealTetrahedronVolume < regularIdealOctahedronVolume := by
  have hconc := HyperbolicSurface.strictConcaveOn_lobachevsky.2
    (show Real.pi / 6 ∈ Set.Icc 0 (Real.pi / 2) by constructor <;> linarith [Real.pi_pos])
    (show Real.pi / 2 ∈ Set.Icc 0 (Real.pi / 2) by constructor <;> linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])
    (show (0 : ℝ) < 3 / 4 by norm_num) (show (0 : ℝ) < 1 / 4 by norm_num) (by norm_num)
  simp only [smul_eq_mul, HyperbolicSurface.lobachevsky_pi_div_two, mul_zero, add_zero] at hconc
  rw [show (3 / 4 : ℝ) * (Real.pi / 6) + (1 / 4 : ℝ) * (Real.pi / 2) = Real.pi / 4 by ring]
    at hconc
  rw [regularIdealTetrahedronVolume_eq_two_mul, regularIdealOctahedronVolume_def]
  linarith [HyperbolicSurface.lobachevsky_pi_div_six_pos]

private lemma exists_two_v3_octahedron_param :
    ∃ r : ℝ, 1 < r ∧
      4 * TauCeti.Polylog.blochWigner ((r : ℂ) * Complex.I) =
        2 * regularIdealTetrahedronVolume := by
  let f : ℝ → ℝ := fun r ↦ 4 * TauCeti.Polylog.blochWigner ((r : ℂ) * Complex.I)
  have hf_cont : Continuous f :=
    continuous_const.mul (TauCeti.Polylog.continuous_blochWigner.comp
      (Complex.continuous_ofReal.mul continuous_const))
  have hf1 : 2 * regularIdealTetrahedronVolume < f 1 := by
    dsimp only [f]
    rw [Complex.ofReal_one, one_mul, ← regularIdealOctahedronVolume_eq_four_blochWigner_I]
    exact two_mul_regularIdealTetrahedronVolume_lt_regularIdealOctahedronVolume
  have hf_lim : Filter.Tendsto f Filter.atTop (nhds 0) := by
    rw [show f = fun r ↦ 4 * TauCeti.Polylog.blochWigner (((r⁻¹ : ℝ) : ℂ) * Complex.I) from
      funext fun r ↦ by dsimp only [f]; rw [blochWigner_inv_mul_I]]
    have hinv : Filter.Tendsto (fun r : ℝ ↦ ((r⁻¹ : ℝ) : ℂ) * Complex.I) Filter.atTop (nhds 0) := by
      simpa using
        (Complex.continuous_ofReal.tendsto 0 |>.comp tendsto_inv_atTop_zero).mul_const Complex.I
    have hc : Filter.Tendsto
        (fun r : ℝ ↦ TauCeti.Polylog.blochWigner (((r⁻¹ : ℝ) : ℂ) * Complex.I))
        Filter.atTop (nhds (TauCeti.Polylog.blochWigner 0)) :=
      (TauCeti.Polylog.continuous_blochWigner.tendsto 0).comp hinv
    rw [TauCeti.Polylog.blochWigner_zero] at hc
    simpa using hc.const_mul (4 : ℝ)
  have hev : ∀ᶠ r : ℝ in Filter.atTop, f r < 2 * regularIdealTetrahedronVolume :=
    hf_lim.eventually (Iio_mem_nhds (by linarith [regularIdealTetrahedronVolume_pos]))
  obtain ⟨R, hRf, hR1⟩ := (hev.and (Filter.eventually_ge_atTop (1 : ℝ))).exists
  obtain ⟨r, hr_mem, hfr⟩ := intermediate_value_Icc' hR1 hf_cont.continuousOn ⟨hRf.le, hf1.le⟩
  have hr_gt_one : 1 < r := lt_of_le_of_ne hr_mem.1 (by
    intro heq; rw [← heq] at hfr; linarith [hf1])
  exact ⟨r, hr_gt_one, hfr⟩

/-- Intermediate-value existence of a strictly non-regular parameter $r_0 > 1$ whose vertical-axis
ideal octahedron $O_{r_0}$ attains exact hyperbolic volume $2 v_3$. -/
theorem exists_verticalAxisOctahedronPoints_gt_one_volume_two_v3 :
    ∃ (r : ℝ) (hr : 1 < r),
      octahedralPointsVolume (verticalAxisOctahedronPoints r (zero_lt_one.trans hr)) =
        2 * regularIdealTetrahedronVolume := by
  obtain ⟨r, hr, hvol⟩ := exists_two_v3_octahedron_param
  exact ⟨r, hr, by rw [octahedralPointsVolume_verticalAxis]; exact hvol⟩

/-- An ideal octahedron in `OnePoint ℂ` chosen from the vertical-axis family via the intermediate
value theorem (with parameter $r_0 > 1$) to witness the exact hyperbolic volume $2 v_3$
(numerically equal to the volume of `figureEightGluing`). -/
noncomputable def figureEightVolumeOctahedronPoints : IdealOctahedronPoints :=
  verticalAxisOctahedronPoints
    (Classical.choose exists_two_v3_octahedron_param)
    (zero_lt_one.trans (Classical.choose_spec exists_two_v3_octahedron_param).1)

/-- Exact volume $2 v_3$ of the IVT-selected ideal octahedron
`figureEightVolumeOctahedronPoints`. -/
theorem octahedralPointsVolume_figureEight :
    octahedralPointsVolume figureEightVolumeOctahedronPoints =
      2 * regularIdealTetrahedronVolume := by
  dsimp only [figureEightVolumeOctahedronPoints]
  rw [octahedralPointsVolume_verticalAxis]
  exact (Classical.choose_spec exists_two_v3_octahedron_param).2

/-! ## Section 2: Projective Octahedral Twist Decompositions and Upper Volume Bounds -/

/-- A projective octahedral twist decomposition with parameter $t \ge 2$ consisting of a list of
at most $t - 1$ positively oriented ideal octahedra in `OnePoint ℂ`. Every field is coupled to the
upper volume bound $v_8 (t - 1) < 4 v_3 (t - 1)$. -/
structure OctahedralTwistDecomposition where
  /-- Twist-number parameter $t \ge 2$ bounding the number of ideal octahedra by $t - 1$. -/
  twistNumber : ℕ
  /-- Non-degeneracy lower bound $2 \le t$. -/
  two_le_twistNumber : 2 ≤ twistNumber
  /-- Constituent ideal octahedra in `OnePoint ℂ`. -/
  octahedra : List IdealOctahedronPoints
  /-- Combinatorial count bound: at most $t - 1$ ideal octahedra. -/
  octahedra_length_le : octahedra.length ≤ twistNumber - 1

/-- Associated angle-based `TwistOctahedralDecomposition` extracted from an
`OctahedralTwistDecomposition`. -/
noncomputable def OctahedralTwistDecomposition.toOctahedralDecomposition
    (D : OctahedralTwistDecomposition) : TwistOctahedralDecomposition where
  twistNumber := D.twistNumber
  two_le_twistNumber := D.two_le_twistNumber
  octahedra := D.octahedra.map IdealOctahedronPoints.toAngles
  length_le := by simpa using D.octahedra_length_le

/-- Twist parameter of `D.toOctahedralDecomposition`. -/
@[simp] theorem OctahedralTwistDecomposition.toOctahedralDecomposition_twistNumber
    (D : OctahedralTwistDecomposition) :
    D.toOctahedralDecomposition.twistNumber = D.twistNumber := by rfl

/-- Octahedra list of `D.toOctahedralDecomposition`. -/
@[simp] theorem OctahedralTwistDecomposition.toOctahedralDecomposition_octahedra
    (D : OctahedralTwistDecomposition) :
    D.toOctahedralDecomposition.octahedra =
      D.octahedra.map IdealOctahedronPoints.toAngles := by rfl

/-- Total hyperbolic volume of a projective octahedral twist decomposition computed via
`octahedralPointsVolume`. -/
noncomputable def octahedralTwistVolume (D : OctahedralTwistDecomposition) : ℝ :=
  (D.octahedra.map octahedralPointsVolume).sum

/-- Definitional formula for `octahedralTwistVolume`. -/
theorem octahedralTwistVolume_def (D : OctahedralTwistDecomposition) :
    octahedralTwistVolume D = (D.octahedra.map octahedralPointsVolume).sum := by rfl

/-- Compatibility between `octahedralTwistVolume` and `decompositionVolume` on
`D.toOctahedralDecomposition`. -/
theorem octahedralTwistVolume_eq_decompositionVolume (D : OctahedralTwistDecomposition) :
    octahedralTwistVolume D = decompositionVolume D.toOctahedralDecomposition := by
  rw [octahedralTwistVolume_def, decompositionVolume_def]
  dsimp only [OctahedralTwistDecomposition.toOctahedralDecomposition]
  rw [List.map_map]; congr 1
  exact List.map_congr_left fun O _ ↦ octahedralPointsVolume_eq_octahedronVolume O

/-- Nonnegativity of `octahedralTwistVolume`. -/
theorem octahedralTwistVolume_nonneg (D : OctahedralTwistDecomposition) :
    0 ≤ octahedralTwistVolume D := by
  rw [octahedralTwistVolume_eq_decompositionVolume]
  exact decompositionVolume_nonneg D.toOctahedralDecomposition

/-- Agol–Lackenby Bloch–Wigner upper volume bound for projective octahedral twist decompositions:
$$\mathrm{Vol}(D) \le v_8 (t(D) - 1) = 4 G (t(D) - 1) < 4 v_3 (t(D) - 1).$$
-/
theorem octahedralTwist_blochWigner_upperBound (D : OctahedralTwistDecomposition) :
    octahedralTwistVolume D ≤ regularIdealOctahedronVolume * ((D.twistNumber : ℝ) - 1) ∧
      octahedralTwistVolume D ≤
        (4 * ∑' n : ℕ, (-1 : ℝ) ^ n / ((2 * n + 1 : ℝ) ^ 2)) * ((D.twistNumber : ℝ) - 1) ∧
      octahedralTwistVolume D < 4 * regularIdealTetrahedronVolume * ((D.twistNumber : ℝ) - 1) := by
  have h1 : octahedralTwistVolume D ≤ regularIdealOctahedronVolume * ((D.twistNumber : ℝ) - 1) := by
    rw [octahedralTwistVolume_eq_decompositionVolume]
    exact lacknerTwistNumber_upperVolumeBound D.toOctahedralDecomposition
  have h2 : octahedralTwistVolume D ≤
      (4 * ∑' n : ℕ, (-1 : ℝ) ^ n / ((2 * n + 1 : ℝ) ^ 2)) * ((D.twistNumber : ℝ) - 1) := by
    rwa [← regularIdealOctahedronVolume_eq_four_catalan]
  have h3 : octahedralTwistVolume D <
      4 * regularIdealTetrahedronVolume * ((D.twistNumber : ℝ) - 1) := by
    rw [octahedralTwistVolume_eq_decompositionVolume]
    exact lacknerTwistNumber_upperVolumeBound_lt_tetrahedral D.toOctahedralDecomposition
  exact ⟨h1, h2, h3⟩

/-- Regular projective octahedral twist decomposition consisting of $t - 1$ copies of the
canonical regular ideal octahedron in `OnePoint ℂ`, witnessing sharpness for every $t \ge 2$. -/
noncomputable def regularOctahedralTwistDecomposition (t : ℕ) (ht : 2 ≤ t) :
    OctahedralTwistDecomposition where
  twistNumber := t
  two_le_twistNumber := ht
  octahedra := List.replicate (t - 1) regularIdealOctahedronPoints
  octahedra_length_le := by simp

/-- Twist parameter of `regularOctahedralTwistDecomposition t ht`. -/
@[simp] theorem regularOctahedralTwistDecomposition_twistNumber (t : ℕ) (ht : 2 ≤ t) :
    (regularOctahedralTwistDecomposition t ht).twistNumber = t := by rfl

/-- Sharpness of `octahedralTwist_blochWigner_upperBound` for every $t \ge 2$:
`regularOctahedralTwistDecomposition t ht` attains exact volume $v_8 (t - 1) = 4 G (t - 1)$. -/
theorem octahedralTwistVolume_regular (t : ℕ) (ht : 2 ≤ t) :
    octahedralTwistVolume (regularOctahedralTwistDecomposition t ht) =
      regularIdealOctahedronVolume * ((t : ℝ) - 1) ∧
    octahedralTwistVolume (regularOctahedralTwistDecomposition t ht) =
      (4 * ∑' n : ℕ, (-1 : ℝ) ^ n / ((2 * n + 1 : ℝ) ^ 2)) * ((t : ℝ) - 1) := by
  have hvol : octahedralTwistVolume (regularOctahedralTwistDecomposition t ht) =
      regularIdealOctahedronVolume * ((t : ℝ) - 1) := by
    rw [octahedralTwistVolume_def]
    dsimp [regularOctahedralTwistDecomposition]
    rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul, octahedralPointsVolume_regular,
      show ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 by rw [Nat.cast_sub (by omega), Nat.cast_one],
      mul_comm]
  exact ⟨hvol, by rw [hvol, regularIdealOctahedronVolume_eq_four_catalan]⟩

/-- A $t = 2$ projective octahedral twist decomposition built from the IVT-selected vertical-axis
ideal octahedron `figureEightVolumeOctahedronPoints` of exact volume $2 v_3 < v_8$, witnessing
strict inequality in `octahedralTwist_blochWigner_upperBound`. -/
noncomputable def submaximalOctahedralTwistDecomposition : OctahedralTwistDecomposition where
  twistNumber := 2
  two_le_twistNumber := le_refl 2
  octahedra := [figureEightVolumeOctahedronPoints]
  octahedra_length_le := by simp

/-- Twist parameter of `submaximalOctahedralTwistDecomposition`. -/
@[simp] theorem submaximalOctahedralTwistDecomposition_twistNumber :
    submaximalOctahedralTwistDecomposition.twistNumber = 2 := by rfl

/-- Exact volume $2 v_3$ (matching `gluingVolume figureEightGluing`) and strict inequality
$< v_8 (t - 1)$ for `submaximalOctahedralTwistDecomposition`. -/
theorem octahedralTwistVolume_submaximal :
    octahedralTwistVolume submaximalOctahedralTwistDecomposition =
      2 * regularIdealTetrahedronVolume ∧
    octahedralTwistVolume submaximalOctahedralTwistDecomposition =
      gluingVolume figureEightGluing ∧
    octahedralTwistVolume submaximalOctahedralTwistDecomposition <
      regularIdealOctahedronVolume *
        ((submaximalOctahedralTwistDecomposition.twistNumber : ℝ) - 1) := by
  have hvol : octahedralTwistVolume submaximalOctahedralTwistDecomposition =
      2 * regularIdealTetrahedronVolume := by
    rw [octahedralTwistVolume_def]; dsimp [submaximalOctahedralTwistDecomposition]
    simp [octahedralPointsVolume_figureEight]
  refine ⟨hvol, hvol.trans gluingVolume_figureEight.1.symm, ?_⟩
  rw [hvol]; dsimp [submaximalOctahedralTwistDecomposition]; norm_num
  exact two_mul_regularIdealTetrahedronVolume_lt_regularIdealOctahedronVolume

end PaperLib.KnotTheory.Hyperbolic
