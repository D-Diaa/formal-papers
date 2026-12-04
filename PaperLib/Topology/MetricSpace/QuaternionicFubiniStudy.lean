/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Sphere.ProjectiveLine
public import PaperLib.Topology.QuaternionicProjectiveSpace.ProjectorMetric.Projector

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Quaternionic Fubini–Study and Chordal Metrics on $\mathbb{HP}^n$

Building on the quaternionic Hermitian inner product and rank-one projector embedding in
`PaperLib.Topology.QuaternionicProjectiveSpace.ProjectorMetric.Projector`, this module defines
the $\mathrm{Sp}(n+1)$-invariant Fubini–Study cosine, chordal metric, and geodesic Fubini–Study
metric on quaternionic projective space $\mathbb{HP}^n$, proves their triangle inequalities and
bi-Lipschitz equivalence, equips $\mathbb{HP}^n$ with compatible `MetricSpace` structures,
exhibits orthogonal diameter attainment, and establishes the exact chordal and geodesic
angle-doubling comparison with the round sphere $S^4$ at $n = 1$, all under standard Lean axioms.

## Main definitions

- `PaperLib.QuaternionicProjectiveSpace.fubiniStudyCos`: the Fubini–Study cosine invariant
  $\lvert \langle u, v \rangle_{\mathbb{H}} \rvert$ on $\mathbb{HP}^n$.
- `PaperLib.QuaternionicProjectiveSpace.chordalDist`: the chordal metric
  $\sqrt{1 - c_{\mathrm{FS}}(x, y)^2}$ on $\mathbb{HP}^n$.
- `PaperLib.QuaternionicProjectiveSpace.fubiniStudyDist`: the geodesic Fubini–Study distance
  $\arccos(c_{\mathrm{FS}}(x, y))$ on $\mathbb{HP}^n$.
- `PaperLib.QuaternionicProjectiveSpace.fubiniStudyMetricSpace` and
  `PaperLib.QuaternionicProjectiveSpace.chordalMetricSpace`: `MetricSpace` structures on
  `TauCeti.QuaternionicProjectiveSpace n` definitionally compatible with the quotient topology.
- `PaperLib.QuaternionicProjectiveSpace.secondBasisPoint`: the second standard basis line $[e_1]$
  in $\mathbb{HP}^{n+1}$.

## Main results

- `PaperLib.QuaternionicProjectiveSpace.sum_norm_sq_hermitianProjector_sub` and
  `PaperLib.QuaternionicProjectiveSpace.chordalDist_triangle`: Hilbert–Schmidt identity for rank-one
  Hermitian projectors and the triangle inequality for `chordalDist`.
- `PaperLib.QuaternionicProjectiveSpace.fubiniStudyDist_triangle`: triangle inequality for the
  geodesic Fubini–Study distance `fubiniStudyDist`.
- `PaperLib.QuaternionicProjectiveSpace.two_div_pi_mul_fubiniStudyDist_le_chordalDist` and
  `PaperLib.QuaternionicProjectiveSpace.chordalDist_le_fubiniStudyDist`: Jordan bi-Lipschitz
  equivalence $(2 / \pi)\, d_{\mathrm{FS}} \le d_{\mathrm{ch}} \le d_{\mathrm{FS}}$.
- `PaperLib.QuaternionicProjectiveSpace.fubiniStudyCos_basePoint_secondBasisPoint`,
  `PaperLib.QuaternionicProjectiveSpace.chordalDist_basePoint_secondBasisPoint`, and
  `PaperLib.QuaternionicProjectiveSpace.fubiniStudyDist_basePoint_secondBasisPoint`: diameter
  attainment at orthogonal projective lines $[e_0]$ and $[e_1]$.
- `PaperLib.QuaternionicProjectiveSpace.inner_hopfHomeomorphSphere4`,
  `PaperLib.QuaternionicProjectiveSpace.inner_hopfHomeomorphSphere4_eq_cos_two_mul`, and
  `PaperLib.QuaternionicProjectiveSpace.dist_hopfHomeomorphSphere4`: exact inner-product, geodesic
  angle-doubling, and chordal distance comparison with the round sphere $S^4$ for $n = 1$.

## References

- Arthur L. Besse, *Einstein Manifolds*, Ergebnisse der Mathematik und ihrer Grenzgebiete (3),
  vol. 10, Springer-Verlag, Berlin, 1987, `doi:10.1007/978-3-540-74311-8`.
- Martin R. Bridson and André Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren
  der mathematischen Wissenschaften, vol. 319, Springer-Verlag, Berlin, 1999,
  `doi:10.1007/978-3-662-12494-9`.
-/

public section

open Metric Matrix MulOpposite Set Topology Quaternion
open TauCeti TauCeti.QuaternionicProjectiveSpace
open scoped RightActions Quaternion RealInnerProductSpace

noncomputable section

namespace PaperLib.QuaternionicProjectiveSpace

section FubiniStudy

variable {n : ℕ}

/-- Right-multiplying a unit vector on `S⁴ⁿ⁺³` by a unit quaternion preserves the norm of its
quaternionic Hermitian inner product with any vector. -/
theorem norm_quatInner_op_smul_left (q : sphere (0 : ℍ) 1)
    (u v : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) :
    ‖quatInner (u <• q).1 v.1‖ = ‖quatInner u.1 v.1‖ := by
  have hcoe : (u <• q).1 = u.1 <• (q : ℍ) := rfl
  rw [hcoe, quatInner_op_smul_left, norm_mul, Quaternion.norm_star,
    mem_sphere_zero_iff_norm.1 q.2, one_mul]

/-- Right-multiplying the second unit vector on `S⁴ⁿ⁺³` by a unit quaternion preserves the norm of
`quatInner`. -/
theorem norm_quatInner_op_smul_right (q : sphere (0 : ℍ) 1)
    (u v : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) :
    ‖quatInner u.1 (v <• q).1‖ = ‖quatInner u.1 v.1‖ := by
  have hcoe : (v <• q).1 = v.1 <• (q : ℍ) := rfl
  rw [hcoe, quatInner_op_smul_right, norm_mul, mem_sphere_zero_iff_norm.1 q.2, mul_one]

/-- The **quaternionic Fubini–Study cosine** `cos_FS(x, y) = ‖quatInner u v‖` between two points
`x, y : QuaternionicProjectiveSpace n`, well-defined independently of the unit representatives
`u, v`. -/
def fubiniStudyCos (x y : QuaternionicProjectiveSpace n) : ℝ :=
  QuaternionicProjectiveSpace.lift n
    (fun u ↦ QuaternionicProjectiveSpace.lift n (fun v ↦ ‖quatInner u.1 v.1‖)
      (fun q v ↦ norm_quatInner_op_smul_right q u v) y)
    (fun q u ↦ by
      induction y using QuaternionicProjectiveSpace.inductionOn with
      | h v =>
        rw [QuaternionicProjectiveSpace.lift_mk, QuaternionicProjectiveSpace.lift_mk]
        exact norm_quatInner_op_smul_left q u v)
    x

/-- Unfolding formula for `fubiniStudyCos` via nested `QuaternionicProjectiveSpace.lift`. -/
theorem fubiniStudyCos_def (x y : QuaternionicProjectiveSpace n) :
    fubiniStudyCos x y =
      QuaternionicProjectiveSpace.lift n
        (fun u ↦ QuaternionicProjectiveSpace.lift n (fun v ↦ ‖quatInner u.1 v.1‖)
          (fun q v ↦ norm_quatInner_op_smul_right q u v) y)
        (fun q u ↦ by
          induction y using QuaternionicProjectiveSpace.inductionOn with
          | h v =>
            rw [QuaternionicProjectiveSpace.lift_mk, QuaternionicProjectiveSpace.lift_mk]
            exact norm_quatInner_op_smul_left q u v)
        x := by
  rfl

/-- On unit representatives, `fubiniStudyCos (mk n u) (mk n v) = ‖quatInner u.1 v.1‖`. -/
@[simp, grind =]
theorem fubiniStudyCos_mk (u v : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) :
    fubiniStudyCos (mk n u) (mk n v) = ‖quatInner u.1 v.1‖ :=
  (QuaternionicProjectiveSpace.lift_mk n _ _ u).trans
    (QuaternionicProjectiveSpace.lift_mk n _ _ v)

/-- The **chordal distance** `√(1 - cos_FS(x, y)²)` on `QuaternionicProjectiveSpace n`. -/
def chordalDist (x y : QuaternionicProjectiveSpace n) : ℝ :=
  Real.sqrt (1 - fubiniStudyCos x y ^ 2)

/-- Unfolding formula for `chordalDist`. -/
theorem chordalDist_def (x y : QuaternionicProjectiveSpace n) :
    chordalDist x y = Real.sqrt (1 - fubiniStudyCos x y ^ 2) := by rfl

/-- On unit representatives, `chordalDist (mk n u) (mk n v) = √(1 - ‖quatInner u.1 v.1‖²)`. -/
@[simp, grind =]
theorem chordalDist_mk (u v : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) :
    chordalDist (mk n u) (mk n v) = Real.sqrt (1 - ‖quatInner u.1 v.1‖ ^ 2) := by
  rw [chordalDist_def, fubiniStudyCos_mk]

/-- The **geodesic Fubini–Study distance** `arccos(cos_FS(x, y))` on
`QuaternionicProjectiveSpace n`, taking values in `[0, π / 2]`. -/
def fubiniStudyDist (x y : QuaternionicProjectiveSpace n) : ℝ :=
  Real.arccos (fubiniStudyCos x y)

/-- Unfolding formula for `fubiniStudyDist`. -/
theorem fubiniStudyDist_def (x y : QuaternionicProjectiveSpace n) :
    fubiniStudyDist x y = Real.arccos (fubiniStudyCos x y) := by rfl

/-- On unit representatives, `fubiniStudyDist (mk n u) (mk n v) = arccos ‖quatInner u.1 v.1‖`. -/
@[simp, grind =]
theorem fubiniStudyDist_mk (u v : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) :
    fubiniStudyDist (mk n u) (mk n v) = Real.arccos ‖quatInner u.1 v.1‖ := by
  rw [fubiniStudyDist_def, fubiniStudyCos_mk]

/-- The Fubini–Study cosine of a point with itself equals `1`. -/
@[simp, grind =]
theorem fubiniStudyCos_self (x : QuaternionicProjectiveSpace n) :
    fubiniStudyCos x x = 1 := by
  induction x using QuaternionicProjectiveSpace.inductionOn with
  | h u => rw [fubiniStudyCos_mk, norm_quatInner_self, mem_sphere_zero_iff_norm.1 u.2, one_pow]

/-- The chordal distance from a point to itself vanishes. -/
@[simp, grind =]
theorem chordalDist_self (x : QuaternionicProjectiveSpace n) :
    chordalDist x x = 0 := by
  rw [chordalDist_def, fubiniStudyCos_self, one_pow, sub_self, Real.sqrt_zero]

/-- The geodesic Fubini–Study distance from a point to itself vanishes. -/
@[simp, grind =]
theorem fubiniStudyDist_self (x : QuaternionicProjectiveSpace n) :
    fubiniStudyDist x x = 0 := by rw [fubiniStudyDist_def, fubiniStudyCos_self, Real.arccos_one]

/-- Nonnegativity of `fubiniStudyCos`. -/
theorem fubiniStudyCos_nonneg (x y : QuaternionicProjectiveSpace n) :
    0 ≤ fubiniStudyCos x y := by
  induction x using QuaternionicProjectiveSpace.inductionOn with | h u =>
  induction y using QuaternionicProjectiveSpace.inductionOn with | h v =>
  rw [fubiniStudyCos_mk]
  exact norm_nonneg _

/-- Upper bound `fubiniStudyCos x y ≤ 1`. -/
theorem fubiniStudyCos_le_one (x y : QuaternionicProjectiveSpace n) :
    fubiniStudyCos x y ≤ 1 := by
  induction x using QuaternionicProjectiveSpace.inductionOn with | h u =>
  induction y using QuaternionicProjectiveSpace.inductionOn with | h v =>
  rw [fubiniStudyCos_mk]
  exact norm_quatInner_le_one_of_norm_eq_one
    (mem_sphere_zero_iff_norm.1 u.2) (mem_sphere_zero_iff_norm.1 v.2)

/-- Nonnegativity of `chordalDist`. -/
theorem chordalDist_nonneg (x y : QuaternionicProjectiveSpace n) :
    0 ≤ chordalDist x y :=
  Real.sqrt_nonneg _

/-- Upper bound `chordalDist x y ≤ 1`. -/
theorem chordalDist_le_one (x y : QuaternionicProjectiveSpace n) :
    chordalDist x y ≤ 1 :=
  Real.sqrt_le_one.2 (by nlinarith [sq_nonneg (fubiniStudyCos x y)])

/-- Nonnegativity of `fubiniStudyDist`. -/
theorem fubiniStudyDist_nonneg (x y : QuaternionicProjectiveSpace n) :
    0 ≤ fubiniStudyDist x y :=
  Real.arccos_nonneg _

/-- Diameter bound `fubiniStudyDist x y ≤ π / 2`. -/
theorem fubiniStudyDist_le_pi_div_two (x y : QuaternionicProjectiveSpace n) :
    fubiniStudyDist x y ≤ Real.pi / 2 := by
  rw [fubiniStudyDist_def, ← Real.arccos_zero]
  exact Real.arccos_le_arccos (fubiniStudyCos_nonneg x y)

/-- Symmetry of `fubiniStudyCos`. -/
theorem fubiniStudyCos_comm (x y : QuaternionicProjectiveSpace n) :
    fubiniStudyCos x y = fubiniStudyCos y x := by
  induction x using QuaternionicProjectiveSpace.inductionOn with | h u =>
  induction y using QuaternionicProjectiveSpace.inductionOn with | h v =>
  rw [fubiniStudyCos_mk, fubiniStudyCos_mk, ← star_quatInner, Quaternion.norm_star]

/-- Symmetry of `chordalDist`. -/
theorem chordalDist_comm (x y : QuaternionicProjectiveSpace n) :
    chordalDist x y = chordalDist y x := by
  rw [chordalDist_def, chordalDist_def, fubiniStudyCos_comm]

/-- Symmetry of `fubiniStudyDist`. -/
theorem fubiniStudyDist_comm (x y : QuaternionicProjectiveSpace n) :
    fubiniStudyDist x y = fubiniStudyDist y x := by
  rw [fubiniStudyDist_def, fubiniStudyDist_def, fubiniStudyCos_comm]

/-- The chordal distance is the sine of the geodesic Fubini–Study distance. -/
theorem chordalDist_eq_sin_fubiniStudyDist (x y : QuaternionicProjectiveSpace n) :
    chordalDist x y = Real.sin (fubiniStudyDist x y) := by
  rw [chordalDist_def, fubiniStudyDist_def, Real.sin_arccos]

/-- The Fubini–Study cosine is the cosine of the geodesic Fubini–Study distance. -/
@[simp, grind =]
theorem cos_fubiniStudyDist (x y : QuaternionicProjectiveSpace n) :
    Real.cos (fubiniStudyDist x y) = fubiniStudyCos x y :=
  Real.cos_arccos (by linarith [fubiniStudyCos_nonneg x y]) (fubiniStudyCos_le_one x y)

/-- `Sp(n + 1)`-invariance of the Fubini–Study cosine. -/
@[simp, grind =]
theorem fubiniStudyCos_smul (A : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ))
    (x y : QuaternionicProjectiveSpace n) :
    fubiniStudyCos (A • x) (A • y) = fubiniStudyCos x y := by
  induction x using QuaternionicProjectiveSpace.inductionOn with | h u =>
  induction y using QuaternionicProjectiveSpace.inductionOn with | h v =>
  simp only [smul_mk, fubiniStudyCos_mk, coe_quaternionUnitary_smul_sphere,
    quatInner_quaternionUnitaryIsometry]

/-- `Sp(n + 1)`-invariance of the chordal distance. -/
@[simp, grind =]
theorem chordalDist_smul (A : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ))
    (x y : QuaternionicProjectiveSpace n) :
    chordalDist (A • x) (A • y) = chordalDist x y := by
  rw [chordalDist_def, chordalDist_def, fubiniStudyCos_smul]

/-- `Sp(n + 1)`-invariance of the geodesic Fubini–Study distance. -/
@[simp, grind =]
theorem fubiniStudyDist_smul (A : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ))
    (x y : QuaternionicProjectiveSpace n) :
    fubiniStudyDist (A • x) (A • y) = fubiniStudyDist x y := by
  rw [fubiniStudyDist_def, fubiniStudyDist_def, fubiniStudyCos_smul]

/-- Two points of `QuaternionicProjectiveSpace n` have Fubini–Study cosine `1` if and only if
they coincide. -/
@[simp, grind =]
theorem fubiniStudyCos_eq_one_iff (x y : QuaternionicProjectiveSpace n) :
    fubiniStudyCos x y = 1 ↔ x = y := by
  induction x using QuaternionicProjectiveSpace.inductionOn with | h u =>
  induction y using QuaternionicProjectiveSpace.inductionOn with | h v =>
  rw [fubiniStudyCos_mk]
  exact norm_quatInner_eq_one_iff u v

/-- Separation of points by the chordal distance. -/
@[simp, grind =]
theorem chordalDist_eq_zero_iff (x y : QuaternionicProjectiveSpace n) :
    chordalDist x y = 0 ↔ x = y := by
  have hle : fubiniStudyCos x y ≤ 1 := fubiniStudyCos_le_one x y
  have hnn : 0 ≤ fubiniStudyCos x y := fubiniStudyCos_nonneg x y
  rw [chordalDist_def, Real.sqrt_eq_zero (by nlinarith), sub_eq_zero, ← fubiniStudyCos_eq_one_iff]
  exact ⟨fun hsq ↦ by nlinarith, fun h1 ↦ by rw [h1, one_pow]⟩

/-- Separation of points by the geodesic Fubini–Study distance. -/
@[simp, grind =]
theorem fubiniStudyDist_eq_zero_iff (x y : QuaternionicProjectiveSpace n) :
    fubiniStudyDist x y = 0 ↔ x = y := by
  rw [fubiniStudyDist_def, Real.arccos_eq_zero]
  exact ⟨fun hge ↦ (fubiniStudyCos_eq_one_iff x y).1 (le_antisymm (fubiniStudyCos_le_one x y) hge),
    fun h ↦ h ▸ (fubiniStudyCos_self x).ge⟩

/-- **Hilbert–Schmidt formula for the chordal distance**: the squared Frobenius norm of the
difference of two Hermitian projectors equals `2 * chordalDist x y ^ 2`. -/
theorem sum_norm_sq_hermitianProjector_sub (x y : QuaternionicProjectiveSpace n) :
    ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      ‖hermitianProjector x i j - hermitianProjector y i j‖ ^ 2 =
      2 * chordalDist x y ^ 2 := by
  induction x using QuaternionicProjectiveSpace.inductionOn with | h u =>
  induction y using QuaternionicProjectiveSpace.inductionOn with | h v =>
  have hu : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
  have hv : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
  have hsub : 0 ≤ 1 - ‖quatInner u.1 v.1‖ ^ 2 := by
    nlinarith [norm_nonneg (quatInner u.1 v.1), norm_quatInner_le_one_of_norm_eq_one hu hv]
  simp only [hermitianProjector_mk, Matrix.of_apply, chordalDist_mk, Real.sq_sqrt hsub]
  exact sum_norm_sq_mul_star_sub_of_norm_eq_one hu hv

private def frobeniusPiLp (p : QuaternionicProjectiveSpace n) :
    PiLp 2 fun _ : Fin (n + 1) × Fin (n + 1) ↦ ℍ :=
  WithLp.toLp 2 fun ij ↦ hermitianProjector p ij.1 ij.2

private lemma norm_frobeniusPiLp_sub (x y : QuaternionicProjectiveSpace n) :
    ‖frobeniusPiLp x - frobeniusPiLp y‖ = Real.sqrt 2 * chordalDist x y := by
  have hsq : ‖frobeniusPiLp x - frobeniusPiLp y‖ ^ 2 = (Real.sqrt 2 * chordalDist x y) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, mul_pow, Real.sq_sqrt (by norm_num)]
    simpa [frobeniusPiLp] using sum_norm_sq_hermitianProjector_sub x y
  exact (sq_eq_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (chordalDist_nonneg x y))).1 hsq

/-- **Triangle inequality for the chordal metric** on `QuaternionicProjectiveSpace n`, proved via
the scaled Frobenius norm embedding `p ↦ hermitianProjector p`. -/
theorem chordalDist_triangle (x y z : QuaternionicProjectiveSpace n) :
    chordalDist x z ≤ chordalDist x y + chordalDist y z := by
  have htri := norm_sub_le_norm_sub_add_norm_sub (frobeniusPiLp x) (frobeniusPiLp y)
    (frobeniusPiLp z)
  rw [norm_frobeniusPiLp_sub, norm_frobeniusPiLp_sub, norm_frobeniusPiLp_sub, ← mul_add] at htri
  exact le_of_mul_le_mul_left htri (Real.sqrt_pos.2 zero_lt_two)

private lemma quatInner_orthProj_spec {u v : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    quatInner v (u - v <• quatInner v u) = 0 ∧
      ‖u - v <• quatInner v u‖ ^ 2 = 1 - ‖quatInner v u‖ ^ 2 := by
  let p := u - v <• quatInner v u
  have hp_sub : p = u + v <• (-quatInner v u) := PiLp.ext fun i ↦ by simp [p, sub_eq_add_neg]
  have hpv : quatInner v p = 0 := by
    rw [hp_sub, quatInner_add_right, quatInner_op_smul_right, quatInner_self, hv, one_pow,
      Quaternion.coe_one, one_mul, add_neg_cancel]
  refine ⟨hpv, Quaternion.coe_inj.1 ?_⟩
  rw [← quatInner_self p, hp_sub, quatInner_add_left, quatInner_op_smul_left, ← hp_sub, hpv,
    mul_zero, add_zero, hp_sub, quatInner_add_right, quatInner_self, hu, one_pow,
    quatInner_op_smul_right, mul_neg, ← star_quatInner v u, Quaternion.star_mul_self,
    Quaternion.normSq_eq_norm_mul_self, ← sq]
  simp [sub_eq_add_neg]

/-- **Triangle inequality for the geodesic Fubini–Study distance** on
`QuaternionicProjectiveSpace n`. -/
theorem fubiniStudyDist_triangle (x y z : QuaternionicProjectiveSpace n) :
    fubiniStudyDist x z ≤ fubiniStudyDist x y + fubiniStudyDist y z := by
  induction x using QuaternionicProjectiveSpace.inductionOn with | h u =>
  induction y using QuaternionicProjectiveSpace.inductionOn with | h v =>
  induction z using QuaternionicProjectiveSpace.inductionOn with | h w =>
  have hu : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
  have hv : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
  have hw : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.1 w.2
  set α := fubiniStudyDist (mk n u) (mk n v)
  set β := fubiniStudyDist (mk n v) (mk n w)
  let p := u.1 - v.1 <• quatInner v.1 u.1
  let r := w.1 - v.1 <• quatInner v.1 w.1
  obtain ⟨hpv, hp_sq⟩ := quatInner_orthProj_spec hu hv
  obtain ⟨hrv, hr_sq⟩ := quatInner_orthProj_spec hw hv
  have hp_norm : ‖p‖ = Real.sin α := by
    rw [← chordalDist_eq_sin_fubiniStudyDist, chordalDist_comm, chordalDist_mk, ← hp_sq,
      Real.sqrt_sq (norm_nonneg p)]
  have hr_norm : ‖r‖ = Real.sin β := by
    rw [← chordalDist_eq_sin_fubiniStudyDist, chordalDist_mk, ← hr_sq, Real.sqrt_sq (norm_nonneg r)]
  have hdecomp : quatInner u.1 w.1 = quatInner u.1 v.1 * quatInner v.1 w.1 + quatInner p r := by
    have hu_eq : u.1 = p + v.1 <• quatInner v.1 u.1 := PiLp.ext fun i ↦ by simp [p]
    have hw_eq : w.1 = r + v.1 <• quatInner v.1 w.1 := PiLp.ext fun i ↦ by simp [r]
    have hpv' : quatInner p v.1 = 0 := by rw [← star_quatInner v.1 p, hpv, star_zero]
    conv_lhs => rw [hu_eq, hw_eq]
    rw [quatInner_add_left, quatInner_add_right, quatInner_add_right,
      quatInner_op_smul_right, hpv', zero_mul, add_zero, quatInner_op_smul_left, hrv, mul_zero,
      zero_add, quatInner_op_smul_left, quatInner_op_smul_right, quatInner_self, hv, one_pow,
      Quaternion.coe_one, one_mul, star_quatInner, add_comm]
  have hcos_bound : Real.cos (α + β) ≤ fubiniStudyCos (mk n u) (mk n w) := by
    rw [Real.cos_add, cos_fubiniStudyDist, cos_fubiniStudyDist, fubiniStudyCos_mk,
      fubiniStudyCos_mk, fubiniStudyCos_mk, hdecomp]
    have htri := norm_sub_norm_le (quatInner u.1 v.1 * quatInner v.1 w.1) (-quatInner p r)
    have hcs : ‖quatInner p r‖ ≤ Real.sin α * Real.sin β :=
      hp_norm ▸ hr_norm ▸ norm_quatInner_le p r
    simp only [sub_neg_eq_add, norm_neg, norm_mul] at htri
    linarith
  calc
    fubiniStudyDist (mk n u) (mk n w)
        ≤ Real.arccos (Real.cos (α + β)) := Real.arccos_le_arccos hcos_bound
    _ = α + β := Real.arccos_cos
        (add_nonneg (fubiniStudyDist_nonneg _ _) (fubiniStudyDist_nonneg _ _))
        (by linarith [fubiniStudyDist_le_pi_div_two (mk n u) (mk n v),
          fubiniStudyDist_le_pi_div_two (mk n v) (mk n w)])

/-- **Jordan lower bi-Lipschitz bound**: `(2 / π) * fubiniStudyDist x y ≤ chordalDist x y`. -/
theorem two_div_pi_mul_fubiniStudyDist_le_chordalDist (x y : QuaternionicProjectiveSpace n) :
    (2 / Real.pi) * fubiniStudyDist x y ≤ chordalDist x y := by
  rw [chordalDist_eq_sin_fubiniStudyDist]
  exact Real.mul_le_sin (fubiniStudyDist_nonneg x y) (fubiniStudyDist_le_pi_div_two x y)

/-- **Upper bi-Lipschitz bound**: `chordalDist x y ≤ fubiniStudyDist x y`. -/
theorem chordalDist_le_fubiniStudyDist (x y : QuaternionicProjectiveSpace n) :
    chordalDist x y ≤ fubiniStudyDist x y := by
  rw [chordalDist_eq_sin_fubiniStudyDist]
  exact Real.sin_le (fubiniStudyDist_nonneg x y)

/-- The Fubini–Study cosine is jointly continuous on `HPⁿ × HPⁿ`. -/
@[fun_prop]
theorem continuous_fubiniStudyCos :
    Continuous fun p : QuaternionicProjectiveSpace n × QuaternionicProjectiveSpace n ↦
      fubiniStudyCos p.1 p.2 := by
  rw [((isOpenQuotientMap_mk n).prodMap (isOpenQuotientMap_mk n)).isQuotientMap.continuous_iff]
  have hcomp : (fun p : QuaternionicProjectiveSpace n × QuaternionicProjectiveSpace n ↦
      fubiniStudyCos p.1 p.2) ∘ Prod.map (mk n) (mk n) =
      fun uv : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1 ×
        sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1 ↦ ‖quatInner uv.1.1 uv.2.1‖ :=
    funext fun uv ↦ fubiniStudyCos_mk uv.1 uv.2
  rw [hcomp]
  exact continuous_norm.comp (continuous_quatInner.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)))

/-- The chordal distance is jointly continuous on `HPⁿ × HPⁿ`. -/
@[fun_prop]
theorem continuous_chordalDist :
    Continuous fun p : QuaternionicProjectiveSpace n × QuaternionicProjectiveSpace n ↦
      chordalDist p.1 p.2 :=
  Real.continuous_sqrt.comp (continuous_const.sub (continuous_fubiniStudyCos.pow 2))

/-- The geodesic Fubini–Study distance is jointly continuous on `HPⁿ × HPⁿ`. -/
@[fun_prop]
theorem continuous_fubiniStudyDist :
    Continuous fun p : QuaternionicProjectiveSpace n × QuaternionicProjectiveSpace n ↦
      fubiniStudyDist p.1 p.2 :=
  Real.continuous_arccos.comp continuous_fubiniStudyCos

/-- Open sets of `QuaternionicProjectiveSpace n` coincide with open sets of `fubiniStudyDist`. -/
theorem isOpen_iff_fubiniStudyDist (s : Set (QuaternionicProjectiveSpace n)) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, fubiniStudyDist x y < ε → y ∈ s := by
  have hcont : ∀ x : QuaternionicProjectiveSpace n, Continuous (fubiniStudyDist x) := fun x ↦
    continuous_fubiniStudyDist.comp (f := fun y ↦ (x, y)) (continuous_const.prodMk continuous_id)
  constructor
  · intro hs x hx
    by_cases hcompl : sᶜ.Nonempty
    · obtain ⟨y₀, hy₀, hmin⟩ := hs.isClosed_compl.isCompact.exists_isMinOn hcompl
        (hcont x).continuousOn
      have hpos : 0 < fubiniStudyDist x y₀ :=
        lt_of_le_of_ne (fubiniStudyDist_nonneg x y₀) fun h0 ↦
          ((fubiniStudyDist_eq_zero_iff x y₀).1 h0.symm ▸ hy₀) hx
      exact ⟨fubiniStudyDist x y₀, hpos, fun y hy ↦ by
        by_contra hys; exact not_le_of_gt hy (hmin hys)⟩
    · rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hcompl
      exact ⟨1, zero_lt_one, fun y _ ↦ hcompl ▸ Set.mem_univ y⟩
  · intro H
    have heq : s = ⋃ x ∈ s, ⋃ (ε : ℝ) (_ : 0 < ε) (_ : ∀ y, fubiniStudyDist x y < ε → y ∈ s),
        {y | fubiniStudyDist x y < ε} := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      exact ⟨fun hys ↦ let ⟨ε, hε, hb⟩ := H y hys
        ⟨y, hys, ε, hε, hb, by rwa [fubiniStudyDist_self]⟩,
        fun ⟨_, _, _, _, hb, hyx⟩ ↦ hb y hyx⟩
    rw [heq]
    exact isOpen_biUnion fun x _ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦
      isOpen_iUnion fun _ ↦ isOpen_lt (hcont x) continuous_const

variable (n) in
/-- **Fubini–Study `MetricSpace` structure on `QuaternionicProjectiveSpace n`**, constructed via
`MetricSpace.ofDistTopology` so that its underlying topological space is definitionally
`QuaternionicProjectiveSpace.instTopologicalSpace n`. -/
@[expose, instance_reducible]
def fubiniStudyMetricSpace : MetricSpace (QuaternionicProjectiveSpace n) :=
  MetricSpace.ofDistTopology fubiniStudyDist
    fubiniStudyDist_self
    fubiniStudyDist_comm
    fubiniStudyDist_triangle
    isOpen_iff_fubiniStudyDist
    fun x y h0 ↦ (fubiniStudyDist_eq_zero_iff x y).1 h0

/-- The topological space underlying `fubiniStudyMetricSpace n` is definitionally
`instTopologicalSpace n`. -/
theorem fubiniStudyMetricSpace_toTopologicalSpace (n : ℕ) :
    (fubiniStudyMetricSpace n).toUniformSpace.toTopologicalSpace = instTopologicalSpace n :=
  rfl

/-- Open sets of `QuaternionicProjectiveSpace n` coincide with open sets of `chordalDist`. -/
theorem isOpen_iff_chordalDist (s : Set (QuaternionicProjectiveSpace n)) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, chordalDist x y < ε → y ∈ s := by
  rw [isOpen_iff_fubiniStudyDist]
  constructor
  · intro H x hx
    obtain ⟨ε, hε, hb⟩ := H x hx
    have hpos : 0 < (2 / Real.pi) * ε := mul_pos (div_pos zero_lt_two Real.pi_pos) hε
    refine ⟨(2 / Real.pi) * ε, hpos, fun y hy ↦ hb y ?_⟩
    have hle := (two_div_pi_mul_fubiniStudyDist_le_chordalDist x y).trans_lt hy
    exact lt_of_mul_lt_mul_left hle (div_nonneg zero_le_two Real.pi_pos.le)
  · intro H x hx
    obtain ⟨ε, hε, hb⟩ := H x hx
    exact ⟨ε, hε, fun y hy ↦ hb y ((chordalDist_le_fubiniStudyDist x y).trans_lt hy)⟩

variable (n) in
/-- **Chordal `MetricSpace` structure on `QuaternionicProjectiveSpace n`**, constructed via
`MetricSpace.ofDistTopology` so that its underlying topological space is definitionally
`QuaternionicProjectiveSpace.instTopologicalSpace n`. -/
@[expose, instance_reducible]
def chordalMetricSpace : MetricSpace (QuaternionicProjectiveSpace n) :=
  MetricSpace.ofDistTopology chordalDist
    chordalDist_self
    chordalDist_comm
    chordalDist_triangle
    isOpen_iff_chordalDist
    fun x y h0 ↦ (chordalDist_eq_zero_iff x y).1 h0

/-- The topological space underlying `chordalMetricSpace n` is definitionally
`instTopologicalSpace n`. -/
theorem chordalMetricSpace_toTopologicalSpace (n : ℕ) :
    (chordalMetricSpace n).toUniformSpace.toTopologicalSpace = instTopologicalSpace n :=
  rfl

/-- The second standard basis line `[e₁]` in `HPⁿ⁺¹`, orthogonal to `basePoint (n + 1) = [e₀]`. -/
def secondBasisPoint (n : ℕ) : QuaternionicProjectiveSpace (n + 1) :=
  mk (n + 1) ⟨WithLp.toLp 2 (Pi.single 1 1), by simp⟩

/-- Orthogonal projective lines `[e₀]` and `[e₁]` in `HPⁿ⁺¹` have Fubini–Study cosine `0`. -/
@[simp, grind =]
theorem fubiniStudyCos_basePoint_secondBasisPoint (n : ℕ) :
    fubiniStudyCos (basePoint (n + 1)) (secondBasisPoint n) = 0 := by
  rw [basePoint_def, secondBasisPoint, fubiniStudyCos_mk, quatInner_def]
  have hzero : ∀ i : Fin (n + 2),
      star ((Pi.single (0 : Fin (n + 2)) (1 : ℍ) : Fin (n + 2) → ℍ) i) *
        (Pi.single (1 : Fin (n + 2)) (1 : ℍ) : Fin (n + 2) → ℍ) i = 0 := fun i ↦ by
    by_cases hi0 : i = 0
    · subst hi0; simp
    · simp [hi0]
  simp [hzero]

/-- Orthogonal projective lines `[e₀]` and `[e₁]` in `HPⁿ⁺¹` achieve the maximum chordal distance
`1`. -/
@[simp, grind =]
theorem chordalDist_basePoint_secondBasisPoint (n : ℕ) :
    chordalDist (basePoint (n + 1)) (secondBasisPoint n) = 1 := by
  simp [chordalDist_def]

/-- Orthogonal projective lines `[e₀]` and `[e₁]` in `HPⁿ⁺¹` achieve the diameter `π / 2` for
`fubiniStudyDist`. -/
@[simp, grind =]
theorem fubiniStudyDist_basePoint_secondBasisPoint (n : ℕ) :
    fubiniStudyDist (basePoint (n + 1)) (secondBasisPoint n) = Real.pi / 2 := by
  rw [fubiniStudyDist_def, fubiniStudyCos_basePoint_secondBasisPoint, Real.arccos_zero]

/-! ### Round $S^4$ comparison for $n = 1$ -/

private lemma inner_quaternionicHopfMap (u v : sphere (0 : PiLp 2 fun _ : Fin 2 ↦ ℍ) 1) :
    ⟪(quaternionicHopfMap u : EuclideanSpace ℝ (Fin 5)),
      (quaternionicHopfMap v : EuclideanSpace ℝ (Fin 5))⟫ =
      2 * ‖quatInner u.1 v.1‖ ^ 2 - 1 := by
  have hu : ‖u.1 0‖ ^ 2 + ‖u.1 1‖ ^ 2 = 1 := by
    simpa [Fin.sum_univ_two, mem_sphere_zero_iff_norm.1 u.2] using
      (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℍ) u.1).symm
  have hv : ‖v.1 0‖ ^ 2 + ‖v.1 1‖ ^ 2 = 1 := by
    simpa [Fin.sum_univ_two, mem_sphere_zero_iff_norm.1 v.2] using
      (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℍ) v.1).symm
  have hinner_quat : ∀ p q : ℍ,
      p.re * q.re + p.imI * q.imI + p.imJ * q.imJ + p.imK * q.imK = ⟪p, q⟫ := fun p q ↦ by
    simpa [PiLp.inner_apply, Fin.sum_univ_four, RCLike.inner_apply, mul_comm, add_assoc] using
      linearIsometryEquivTuple.inner_map_map p q
  rw [PiLp.inner_apply, Fin.sum_univ_five, quaternionicHopfMap_apply_zero,
    quaternionicHopfMap_apply_zero, quaternionicHopfMap_apply_one, quaternionicHopfMap_apply_one,
    quaternionicHopfMap_apply_two, quaternionicHopfMap_apply_two, quaternionicHopfMap_apply_three,
    quaternionicHopfMap_apply_three, quaternionicHopfMap_apply_four, quaternionicHopfMap_apply_four]
  simp only [RCLike.inner_apply, conj_trivial]
  have hpq := hinner_quat (u.1 1 * star (u.1 0)) (v.1 1 * star (v.1 0))
  have hqinner : ‖quatInner u.1 v.1‖ ^ 2 =
      ‖u.1 0‖ ^ 2 * ‖v.1 0‖ ^ 2 + ‖u.1 1‖ ^ 2 * ‖v.1 1‖ ^ 2 +
        2 * ⟪u.1 1 * star (u.1 0), v.1 1 * star (v.1 0)⟫ := by
    have hhs := sum_norm_sq_mul_star_sub_of_norm_eq_one
      (mem_sphere_zero_iff_norm.1 u.2) (mem_sphere_zero_iff_norm.1 v.2)
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hhs
    have hdiag : ∀ i : Fin 2, ‖u.1 i * star (u.1 i) - v.1 i * star (v.1 i)‖ ^ 2 =
        (‖u.1 i‖ ^ 2 - ‖v.1 i‖ ^ 2) ^ 2 := fun i ↦ by
      rw [Quaternion.self_mul_star, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self,
        Quaternion.normSq_eq_norm_mul_self, ← sq, ← sq, ← Quaternion.coe_sub, Quaternion.norm_coe,
        Real.norm_eq_abs, sq_abs]
    have hoff01 : ‖u.1 0 * star (u.1 1) - v.1 0 * star (v.1 1)‖ ^ 2 =
        ‖u.1 1 * star (u.1 0) - v.1 1 * star (v.1 0)‖ ^ 2 := by
      rw [← Quaternion.norm_star (u.1 0 * star (u.1 1) - v.1 0 * star (v.1 1))]
      simp [star_sub, star_mul]
    have hoff10 : ‖u.1 1 * star (u.1 0) - v.1 1 * star (v.1 0)‖ ^ 2 =
        ‖u.1 1‖ ^ 2 * ‖u.1 0‖ ^ 2 - 2 * ⟪u.1 1 * star (u.1 0), v.1 1 * star (v.1 0)⟫ +
          ‖v.1 1‖ ^ 2 * ‖v.1 0‖ ^ 2 := by
      rw [norm_sub_sq_real]; simp [norm_mul, mul_pow]
    rw [hdiag 0, hdiag 1, hoff01, hoff10] at hhs
    nlinarith [hu, hv]
  nlinarith [hu, hv, hpq, hqinner]

/-- **Euclidean inner product on round $S^4$ via `fubiniStudyCos`**: under `hopfHomeomorphSphere4`,
the ambient $\mathbb{R}^5$ inner product of two points equals `2 * fubiniStudyCos x y ^ 2 - 1`. -/
theorem inner_hopfHomeomorphSphere4 (x y : QuaternionicProjectiveSpace 1) :
    ⟪(hopfHomeomorphSphere4 x : EuclideanSpace ℝ (Fin 5)),
      (hopfHomeomorphSphere4 y : EuclideanSpace ℝ (Fin 5))⟫ =
      2 * fubiniStudyCos x y ^ 2 - 1 := by
  induction x using QuaternionicProjectiveSpace.inductionOn with | h u =>
  induction y using QuaternionicProjectiveSpace.inductionOn with | h v =>
  rw [hopfHomeomorphSphere4_mk, hopfHomeomorphSphere4_mk, fubiniStudyCos_mk]
  exact inner_quaternionicHopfMap u v

/-- **Geodesic angle doubling on round $S^4$**: under `hopfHomeomorphSphere4`, the ambient
$\mathbb{R}^5$ inner product equals `cos (2 * fubiniStudyDist x y)`, so the round $S^4$ spherical
distance is twice `fubiniStudyDist`. -/
theorem inner_hopfHomeomorphSphere4_eq_cos_two_mul (x y : QuaternionicProjectiveSpace 1) :
    ⟪(hopfHomeomorphSphere4 x : EuclideanSpace ℝ (Fin 5)),
      (hopfHomeomorphSphere4 y : EuclideanSpace ℝ (Fin 5))⟫ =
      Real.cos (2 * fubiniStudyDist x y) := by
  rw [inner_hopfHomeomorphSphere4, Real.cos_two_mul, cos_fubiniStudyDist]

/-- **Chordal distance identity on round $S^4$**: the ambient Euclidean distance in $\mathbb{R}^5$
between `hopfHomeomorphSphere4 x` and `hopfHomeomorphSphere4 y` equals `2 * chordalDist x y`. -/
theorem dist_hopfHomeomorphSphere4 (x y : QuaternionicProjectiveSpace 1) :
    dist (hopfHomeomorphSphere4 x) (hopfHomeomorphSphere4 y) = 2 * chordalDist x y := by
  have hx : ‖(hopfHomeomorphSphere4 x : EuclideanSpace ℝ (Fin 5))‖ = 1 :=
    mem_sphere_zero_iff_norm.1 (hopfHomeomorphSphere4 x).2
  have hy : ‖(hopfHomeomorphSphere4 y : EuclideanSpace ℝ (Fin 5))‖ = 1 :=
    mem_sphere_zero_iff_norm.1 (hopfHomeomorphSphere4 y).2
  have hsq : dist (hopfHomeomorphSphere4 x) (hopfHomeomorphSphere4 y) ^ 2 =
      (2 * chordalDist x y) ^ 2 := by
    have hsub : 0 ≤ 1 - fubiniStudyCos x y ^ 2 := by
      nlinarith [fubiniStudyCos_nonneg x y, fubiniStudyCos_le_one x y]
    rw [Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real, hx, hy, inner_hopfHomeomorphSphere4,
      mul_pow, chordalDist_def, Real.sq_sqrt hsub]
    ring
  exact (sq_eq_sq₀ dist_nonneg (mul_nonneg zero_le_two (chordalDist_nonneg x y))).1 hsq

end FubiniStudy

end PaperLib.QuaternionicProjectiveSpace

end
