module

public import PaperLib.Analysis.UnitBallSpace.RadialDerivative

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Biholomorphic Automorphisms and Green's Function of the Open Unit Ball

Constructs the standard involutive biholomorphic automorphisms $\varphi_a$ (`Complex.unitBallAut`)
of the open complex Euclidean unit ball $\mathbb{B}_n \subset \mathbb{C}^n$ (`Complex.unitBall n`),
establishes their fundamental algebraic, metric, and regularity identities, defines the
pluricomplex/Möbius Green's function $G(z, a) = -\log \|\varphi_a(z)\|$ (`Complex.unitBallGreen`),
and proves pseudo-hyperbolic distortion bounds and ball inclusions.

## Main declarations

* `Complex.unitBallAut`, `Complex.unitBallAut_def`, `Complex.unitBallAut_zero_left`,
  `Complex.unitBallAut_zero_right`, `Complex.unitBallAut_self`: involutive automorphism
  $\varphi_a$ of $\mathbb{B}_n$ exchanging $0$ and $a$.
* `Complex.inner_unitBall_ne_one`, `Complex.one_sub_norm_unitBallAut_sq`,
  `Complex.unitBallAut_mem_unitBall`, `Complex.norm_unitBallAut_symm`,
  `Complex.unitBallAut_involutive`, `Complex.differentiableOn_unitBallAut`: non-vanishing of
  $1 - \langle a, z \rangle$, the fundamental identity
  $1 - \|\varphi_a(z)\|^2 = (1 - \|a\|^2)(1 - \|z\|^2) / \|1 - \langle a, z \rangle\|^2$,
  invariance of $\mathbb{B}_n$, symmetry $\|\varphi_a(z)\| = \|\varphi_z(a)\|$, involutivity
  $\varphi_a(\varphi_a(z)) = z$, and holomorphicity on $\mathbb{B}_n$.
* `Complex.unitBallGreen`, `Complex.unitBallGreen_def`, `Complex.unitBallGreen_nonneg`,
  `Complex.unitBallGreen_symm`, `Complex.unitBallGreen_ge_of_norm_unitBallAut_le`:
  Möbius/invariant Green's function $G(z, a) = -\log \|\varphi_a(z)\|$, nonnegativity, symmetry,
  and logarithmic lower bound on pseudo-hyperbolic sublevel sets.
* `Complex.one_sub_norm_sq_ge_of_norm_unitBallAut_le`,
  `Complex.one_sub_norm_sq_le_of_norm_unitBallAut_le`, `Complex.ball_subset_pseudoHyperbolic_half`:
  two-sided boundary-distance distortion bounds on pseudo-hyperbolic balls
  $\|\varphi_a(z)\| \le r < 1$ and inclusion of the Euclidean ball of radius $(1 - \|a\|^2)/4$
  centered at $a$ into $\{\|\varphi_a(z)\| \le 1/2\}$.
* `Complex.unitBallAut_fin2_witness`: concrete non-vacuity witness on
  `EuclideanSpace ℂ (Fin 2)`.
-/

public section

open Metric Set

namespace Complex

/-! ### Orthogonal Decomposition and Unit Ball Automorphisms -/

section UnitBallAut

variable {n : ℕ}

private noncomputable def projAlong
    (a z : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  (inner ℂ a z / (‖a‖ ^ 2 : ℂ)) • a

private noncomputable def orthAlong
    (a z : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  z - projAlong a z

private lemma ofReal_smul_eq (r : ℝ) (v : EuclideanSpace ℂ (Fin n)) :
    (r : ℂ) • v = r • v :=
  IsScalarTower.algebraMap_smul ℂ r v

private lemma inner_real_eq_re (u v : EuclideanSpace ℂ (Fin n)) :
    inner ℝ u v = (inner ℂ u v).re := by
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

private lemma projAlong_add_orthAlong (a z : EuclideanSpace ℂ (Fin n)) :
    projAlong a z + orthAlong a z = z :=
  add_sub_cancel _ _

private lemma inner_projAlong {a : EuclideanSpace ℂ (Fin n)} (ha : a ≠ 0)
    (z : EuclideanSpace ℂ (Fin n)) :
    inner ℂ a (projAlong a z) = inner ℂ a z := by
  have hnorm_ne : (‖a‖ ^ 2 : ℂ) ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha))
  simp [projAlong, inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm_ne]

private lemma inner_orthAlong {a : EuclideanSpace ℂ (Fin n)} (ha : a ≠ 0)
    (z : EuclideanSpace ℂ (Fin n)) :
    inner ℂ a (orthAlong a z) = 0 := by
  rw [orthAlong, inner_sub_right, inner_projAlong ha, sub_self]

private lemma inner_smul_orthAlong {a : EuclideanSpace ℂ (Fin n)} (ha : a ≠ 0)
    (c : ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    inner ℂ (c • a) (orthAlong a z) = 0 := by
  rw [inner_smul_left, inner_orthAlong ha, mul_zero]

private lemma norm_sq_smul_add_orthAlong {a : EuclideanSpace ℂ (Fin n)} (ha : a ≠ 0)
    (c : ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    ‖c • a + orthAlong a z‖ ^ 2 = ‖c‖ ^ 2 * ‖a‖ ^ 2 + ‖orthAlong a z‖ ^ 2 := by
  have horth : inner ℝ (c • a) (orthAlong a z) = 0 := by
    rw [inner_real_eq_re, inner_smul_orthAlong ha, Complex.zero_re]
  rw [norm_add_sq_real, horth, norm_smul]
  ring

private lemma norm_sq_eq_projAlong_add_orthAlong {a : EuclideanSpace ℂ (Fin n)} (ha : a ≠ 0)
    (z : EuclideanSpace ℂ (Fin n)) :
    ‖z‖ ^ 2 = ‖inner ℂ a z‖ ^ 2 / ‖a‖ ^ 2 + ‖orthAlong a z‖ ^ 2 := by
  have h := norm_sq_smul_add_orthAlong ha (inner ℂ a z / (‖a‖ ^ 2 : ℂ)) z
  rw [← projAlong, projAlong_add_orthAlong] at h
  have hnorm_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
  have hdiv : ‖inner ℂ a z / (‖a‖ ^ 2 : ℂ)‖ ^ 2 * ‖a‖ ^ 2 = ‖inner ℂ a z‖ ^ 2 / ‖a‖ ^ 2 := by
    rw [norm_div, Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg a),
      div_pow, div_mul_eq_mul_div, sq (‖a‖ ^ 2), mul_div_mul_right _ _ hnorm_pos.ne']
  linarith

private lemma projAlong_self {a : EuclideanSpace ℂ (Fin n)} (ha : a ≠ 0) :
    projAlong a a = a := by
  have hnorm_ne : (‖a‖ ^ 2 : ℂ) ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha))
  simp [projAlong, inner_self_eq_norm_sq_to_K, hnorm_ne]

private lemma orthAlong_self {a : EuclideanSpace ℂ (Fin n)} (ha : a ≠ 0) :
    orthAlong a a = 0 := by
  rw [orthAlong, projAlong_self ha, sub_self]

private lemma projAlong_sub (a u v : EuclideanSpace ℂ (Fin n)) :
    projAlong a (u - v) = projAlong a u - projAlong a v := by
  simp only [projAlong, inner_sub_right, sub_div, sub_smul]

private lemma orthAlong_sub (a u v : EuclideanSpace ℂ (Fin n)) :
    orthAlong a (u - v) = orthAlong a u - orthAlong a v := by
  simp only [orthAlong, projAlong_sub]
  abel

private lemma orthAlong_smul (a : EuclideanSpace ℂ (Fin n)) (c : ℂ)
    (v : EuclideanSpace ℂ (Fin n)) :
    orthAlong a (c • v) = c • orthAlong a v := by
  simp only [orthAlong, projAlong, inner_smul_right, mul_div_assoc, smul_smul, smul_sub]

/-- The standard involutive biholomorphic automorphism $\varphi_a$ of the open Euclidean unit ball
`unitBall n` exchanging `0` and `a`. For `a = 0`, $\varphi_0(z) = -z$; for `a ≠ 0`,
$$\varphi_a(z) = \frac{a - P_a z - \sqrt{1 - \|a\|^2}\,Q_a z}{1 - \langle a, z \rangle},$$
where $P_a z = \frac{\langle a, z \rangle}{\|a\|^2} a$ is the orthogonal projection along $a$ and
$Q_a z = z - P_a z$. -/
noncomputable def unitBallAut
    (a z : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  if a = 0 then -z
  else
    let p : EuclideanSpace ℂ (Fin n) := (inner ℂ a z / (‖a‖ ^ 2 : ℂ)) • a
    (1 - inner ℂ a z)⁻¹ • (a - p - Real.sqrt (1 - ‖a‖ ^ 2) • (z - p))

/-- Definitional unfolding of `Complex.unitBallAut`. -/
theorem unitBallAut_def (a z : EuclideanSpace ℂ (Fin n)) :
    unitBallAut a z =
      if a = 0 then -z
      else
        let p : EuclideanSpace ℂ (Fin n) := (inner ℂ a z / (‖a‖ ^ 2 : ℂ)) • a
        (1 - inner ℂ a z)⁻¹ • (a - p - Real.sqrt (1 - ‖a‖ ^ 2) • (z - p)) := by
  rw [unitBallAut]

private lemma unitBallAut_of_ne_zero {a : EuclideanSpace ℂ (Fin n)} (ha : a ≠ 0)
    (z : EuclideanSpace ℂ (Fin n)) :
    unitBallAut a z =
      (1 - inner ℂ a z)⁻¹ •
        (a - projAlong a z - Real.sqrt (1 - ‖a‖ ^ 2) • orthAlong a z) := by
  rw [unitBallAut_def, ite_eq_right_iff.mpr (fun h ↦ absurd h ha)]; rfl

/-- Evaluation of `unitBallAut` at `a = 0`: `unitBallAut 0 z = -z`. -/
@[simp, grind =]
theorem unitBallAut_zero_left (z : EuclideanSpace ℂ (Fin n)) :
    unitBallAut 0 z = -z := by
  rw [unitBallAut_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

/-- Evaluation of `unitBallAut` at `z = 0`: `unitBallAut a 0 = a`. -/
@[simp, grind =]
theorem unitBallAut_zero_right (a : EuclideanSpace ℂ (Fin n)) :
    unitBallAut a 0 = a := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [unitBallAut_of_ne_zero ha]
    simp [projAlong, orthAlong]

/-- Evaluation of `unitBallAut` on the diagonal: `unitBallAut a a = 0`. -/
@[simp, grind =]
theorem unitBallAut_self (a : EuclideanSpace ℂ (Fin n)) :
    unitBallAut a a = 0 := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [unitBallAut_of_ne_zero ha, projAlong_self ha, orthAlong_self ha]
    simp

end UnitBallAut

/-! ### Fundamental Algebraic, Metric, and Holomorphicity Properties -/

section CoreProperties

variable {n : ℕ}

/-- For `a, z ∈ unitBall n`, the inner product satisfies `‖inner ℂ a z‖ < 1`, so
`1 - inner ℂ a z ≠ 0`. -/
theorem inner_unitBall_ne_one {a z : EuclideanSpace ℂ (Fin n)}
    (ha : a ∈ unitBall n) (hz : z ∈ unitBall n) :
    1 - inner ℂ a z ≠ 0 := by
  have hlt : ‖inner ℂ a z‖ < 1 := by
    have hcs : ‖inner ℂ a z‖ ≤ ‖a‖ * ‖z‖ := norm_inner_le_norm a z
    have ha1 : ‖a‖ < 1 := mem_unitBall_iff.mp ha
    have hz1 : ‖z‖ < 1 := mem_unitBall_iff.mp hz
    nlinarith [norm_nonneg a, norm_nonneg z]
  intro hzero
  have h1 : inner ℂ a z = 1 := (sub_eq_zero.mp hzero).symm
  rw [h1, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma norm_sq_one_sub_div_mul {a : EuclideanSpace ℂ (Fin n)} (ha : a ≠ 0)
    (w : ℂ) :
    ‖1 - w / (‖a‖ ^ 2 : ℂ)‖ ^ 2 * ‖a‖ ^ 2 =
      ‖a‖ ^ 2 - 2 * w.re + ‖w‖ ^ 2 / ‖a‖ ^ 2 := by
  have ha_ne : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have hnorm_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
  have hrewrite : 1 - w / (‖a‖ ^ 2 : ℂ) = ((‖a‖ ^ 2 : ℂ) - w) / (‖a‖ ^ 2 : ℂ) := by
    have hne : (‖a‖ ^ 2 : ℂ) ≠ 0 :=
      pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ha_ne)
    rw [sub_div, div_self hne]
  rw [hrewrite, norm_div, Complex.norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg a), div_pow, div_mul_eq_mul_div,
    sq (‖a‖ ^ 2), mul_div_mul_right _ _ hnorm_pos.ne',
    ← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
  simp [Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow]
  field_simp [ha_ne]
  ring

private lemma norm_sq_one_sub_complex (w : ℂ) :
    ‖1 - w‖ ^ 2 = 1 - 2 * w.re + ‖w‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
  simp [Complex.normSq_eq_norm_sq]
  ring

/-- **Fundamental Möbius identity on the unit ball.** For `a, z ∈ unitBall n`,
$$1 - \|\varphi_a(z)\|^2 = \frac{(1 - \|a\|^2)(1 - \|z\|^2)}{\|1 - \langle a, z \rangle\|^2}.$$ -/
theorem one_sub_norm_unitBallAut_sq {a z : EuclideanSpace ℂ (Fin n)}
    (ha : a ∈ unitBall n) (hz : z ∈ unitBall n) :
    1 - ‖unitBallAut a z‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - inner ℂ a z‖ ^ 2 := by
  by_cases ha0 : a = 0
  · subst ha0; simp
  · rw [unitBallAut_of_ne_zero ha0, norm_smul, norm_inv, mul_pow, inv_pow, inv_mul_eq_div]
    have hden_pos : 0 < ‖1 - inner ℂ a z‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (inner_unitBall_ne_one ha hz))
    rw [one_sub_div hden_pos.ne']
    congr 1
    set s : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)
    have ha1 : ‖a‖ ^ 2 < 1 := by nlinarith [norm_nonneg a, mem_unitBall_iff.mp ha]
    have hs2 : s ^ 2 = 1 - ‖a‖ ^ 2 := Real.sq_sqrt (by linarith)
    have horth_smul : orthAlong a (-(s : ℂ) • z) = (-s) • orthAlong a z := by
      rw [orthAlong_smul, ← ofReal_smul_eq, Complex.ofReal_neg]
    have hvec : a - projAlong a z - s • orthAlong a z =
        (1 - inner ℂ a z / (‖a‖ ^ 2 : ℂ)) • a + orthAlong a (-(s : ℂ) • z) := by
      rw [horth_smul, projAlong]
      module
    have hpyth := norm_sq_smul_add_orthAlong ha0 (1 - inner ℂ a z / (‖a‖ ^ 2 : ℂ)) (-(s : ℂ) • z)
    rw [← hvec] at hpyth
    have horth_norm : ‖orthAlong a (-(s : ℂ) • z)‖ ^ 2 = s ^ 2 * ‖orthAlong a z‖ ^ 2 := by
      rw [horth_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
    have hz_decomp := norm_sq_eq_projAlong_add_orthAlong ha0 z
    have h1 := norm_sq_one_sub_div_mul ha0 (inner ℂ a z)
    have h2 := norm_sq_one_sub_complex (inner ℂ a z)
    rw [hpyth, horth_norm, h1, h2, hs2]
    have hQ : ‖orthAlong a z‖ ^ 2 = ‖z‖ ^ 2 - ‖inner ℂ a z‖ ^ 2 / ‖a‖ ^ 2 := by linarith
    have ha_ne : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha0
    rw [hQ]
    field_simp [ha_ne]
    ring

/-- The automorphism `unitBallAut a` maps `unitBall n` into `unitBall n` whenever
`a ∈ unitBall n`. -/
theorem unitBallAut_mem_unitBall {a z : EuclideanSpace ℂ (Fin n)}
    (ha : a ∈ unitBall n) (hz : z ∈ unitBall n) :
    unitBallAut a z ∈ unitBall n := by
  rw [mem_unitBall_iff]
  have h1 : 0 < 1 - ‖unitBallAut a z‖ ^ 2 := by
    rw [one_sub_norm_unitBallAut_sq ha hz]
    have ha1 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a, mem_unitBall_iff.mp ha]
    have hz1 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, mem_unitBall_iff.mp hz]
    have hd : 0 < ‖1 - inner ℂ a z‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (inner_unitBall_ne_one ha hz))
    positivity
  nlinarith [norm_nonneg (unitBallAut a z)]

/-- **Symmetry of the pseudo-hyperbolic modulus:** `‖unitBallAut a z‖ = ‖unitBallAut z a‖` for all
`a, z ∈ unitBall n`. -/
theorem norm_unitBallAut_symm {a z : EuclideanSpace ℂ (Fin n)}
    (ha : a ∈ unitBall n) (hz : z ∈ unitBall n) :
    ‖unitBallAut a z‖ = ‖unitBallAut z a‖ := by
  have hden : ‖1 - inner ℂ z a‖ = ‖1 - inner ℂ a z‖ := by
    simpa [inner_conj_symm] using norm_star (1 - inner ℂ a z)
  have hsq : 1 - ‖unitBallAut a z‖ ^ 2 = 1 - ‖unitBallAut z a‖ ^ 2 := by
    rw [one_sub_norm_unitBallAut_sq ha hz, one_sub_norm_unitBallAut_sq hz ha, hden, mul_comm]
  nlinarith [norm_nonneg (unitBallAut a z), norm_nonneg (unitBallAut z a)]

/-- **Involutivity of `unitBallAut`:** `unitBallAut a (unitBallAut a z) = z` for all
`a, z ∈ unitBall n`. -/
theorem unitBallAut_involutive {a z : EuclideanSpace ℂ (Fin n)}
    (ha : a ∈ unitBall n) (hz : z ∈ unitBall n) :
    unitBallAut a (unitBallAut a z) = z := by
  by_cases ha0 : a = 0
  · subst ha0; simp
  · set s : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)
    have ha1 : ‖a‖ ^ 2 < 1 := by nlinarith [norm_nonneg a, mem_unitBall_iff.mp ha]
    have hs2 : ((s : ℂ) ^ 2) = 1 - (‖a‖ ^ 2 : ℂ) := by
      exact_mod_cast Real.sq_sqrt (by linarith)
    set d : ℂ := 1 - inner ℂ a z
    have hd : d ≠ 0 := inner_unitBall_ne_one ha hz
    set N : ℂ := (‖a‖ ^ 2 : ℂ)
    have hnorm_ne : N ≠ 0 := by
      dsimp only [N]
      exact_mod_cast (sq_pos_of_pos (norm_pos_iff.mpr ha0)).ne'
    set w : EuclideanSpace ℂ (Fin n) := unitBallAut a z
    have hw_eq : w = d⁻¹ • (a - projAlong a z - (s : ℂ) • orthAlong a z) := by
      change unitBallAut a z = _
      rw [unitBallAut_of_ne_zero ha0 z, ← ofReal_smul_eq]
    have hinner_aw : inner ℂ a w = (N - inner ℂ a z) / d := by
      rw [hw_eq, inner_smul_right, inner_sub_right, inner_sub_right,
        inner_self_eq_norm_sq_to_K, inner_projAlong ha0, inner_smul_right,
        inner_orthAlong ha0, mul_zero, sub_zero, inv_mul_eq_div]
      rfl
    have h1_aw : 1 - inner ℂ a w = (1 - N) / d := by
      rw [hinner_aw, one_sub_div hd]; ring
    have h1_aw_ne : 1 - inner ℂ a w ≠ 0 :=
      inner_unitBall_ne_one ha (unitBallAut_mem_unitBall ha hz)
    have hproj_w : projAlong a w = ((N - inner ℂ a z) / (d * N)) • a := by
      rw [projAlong, hinner_aw, div_div]
    have hw_decomp : w =
        ((N - inner ℂ a z) / (d * N)) • a - (d⁻¹ * (s : ℂ)) • orthAlong a z := by
      rw [hw_eq, projAlong]
      have hcoeff : d⁻¹ - d⁻¹ * (inner ℂ a z / N) = (N - inner ℂ a z) / (d * N) := by
        field_simp [hd, hnorm_ne]
      change d⁻¹ • (a - (inner ℂ a z / N) • a - (s : ℂ) • orthAlong a z) = _
      rw [← hcoeff]
      module
    have horth_w : orthAlong a w = -(d⁻¹ * (s : ℂ)) • orthAlong a z := by
      rw [orthAlong, hproj_w, hw_decomp]
      module
    have hnum : a - projAlong a w - (s : ℂ) • orthAlong a w =
        ((1 - N) / d) • (projAlong a z + orthAlong a z) := by
      rw [hproj_w, horth_w]
      change a - ((N - inner ℂ a z) / (d * N)) • a - (s : ℂ) • -(d⁻¹ * (s : ℂ)) • orthAlong a z =
        ((1 - N) / d) • ((inner ℂ a z / N) • a + orthAlong a z)
      have hc1 : 1 - (N - inner ℂ a z) / (d * N) = (1 - N) / d * (inner ℂ a z / N) := by
        have hd_def : d = 1 - inner ℂ a z := rfl
        field_simp [hd, hnorm_ne]
        rw [hd_def]; ring
      have hc2 : -((s : ℂ) * -(d⁻¹ * (s : ℂ))) = (1 - N) / d := by
        calc -((s : ℂ) * -(d⁻¹ * (s : ℂ))) = (s : ℂ) ^ 2 / d := by ring
          _ = (1 - N) / d := by rw [hs2]
      have h_a : a - ((N - inner ℂ a z) / (d * N)) • a =
          (1 - (N - inner ℂ a z) / (d * N)) • a := by
        module
      rw [h_a, smul_smul, smul_add, smul_smul, hc1, ← hc2]
      module
    have h1_aw' : (1 - N) / d ≠ 0 := by rw [← h1_aw]; exact h1_aw_ne
    rw [unitBallAut_of_ne_zero ha0 w, ← ofReal_smul_eq, hnum, projAlong_add_orthAlong,
      h1_aw, inv_smul_smul₀ h1_aw']

/-- For every `a ∈ unitBall n`, `unitBallAut a` is complex differentiable on `unitBall n`. -/
theorem differentiableOn_unitBallAut {a : EuclideanSpace ℂ (Fin n)} (ha : a ∈ unitBall n) :
    DifferentiableOn ℂ (unitBallAut a) (unitBall n) := by
  by_cases ha0 : a = 0
  · subst ha0
    have hfun : unitBallAut (0 : EuclideanSpace ℂ (Fin n)) = fun z ↦ -z :=
      funext unitBallAut_zero_left
    rw [hfun]
    exact differentiable_id.neg.differentiableOn
  · have hfun : unitBallAut a = fun z ↦
        (1 - inner ℂ a z)⁻¹ •
          (a - (inner ℂ a z / (‖a‖ ^ 2 : ℂ)) • a -
            ((Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) • (z - (inner ℂ a z / (‖a‖ ^ 2 : ℂ)) • a))) := by
      funext z
      rw [unitBallAut_def, ite_eq_right_iff.mpr (fun h ↦ absurd h ha0)]
      dsimp only
      rw [← ofReal_smul_eq]
    rw [hfun]
    have hinner : Differentiable ℂ (fun z : EuclideanSpace ℂ (Fin n) ↦ inner ℂ a z) := by
      have hlin : (fun z : EuclideanSpace ℂ (Fin n) ↦ inner ℂ a z) = innerSL ℂ a :=
        funext fun z ↦ (innerSL_apply_apply ℂ a z).symm
      rw [hlin]
      exact (innerSL ℂ a).differentiable
    have hden : DifferentiableOn ℂ (fun z : EuclideanSpace ℂ (Fin n) ↦ (1 - inner ℂ a z)⁻¹)
        (unitBall n) :=
      ((differentiable_const (1 : ℂ)).sub hinner).differentiableOn.inv
        fun z hz ↦ inner_unitBall_ne_one ha hz
    have hdiv : Differentiable ℂ
        (fun z : EuclideanSpace ℂ (Fin n) ↦ inner ℂ a z / (‖a‖ ^ 2 : ℂ)) := by
      simpa only [div_eq_mul_inv] using hinner.mul_const ((‖a‖ ^ 2 : ℂ)⁻¹)
    have hproj : Differentiable ℂ
        (fun z : EuclideanSpace ℂ (Fin n) ↦ (inner ℂ a z / (‖a‖ ^ 2 : ℂ)) • a) :=
      hdiv.smul_const a
    have horth : Differentiable ℂ
        (fun z : EuclideanSpace ℂ (Fin n) ↦ z - (inner ℂ a z / (‖a‖ ^ 2 : ℂ)) • a) :=
      differentiable_id.sub hproj
    have hnum : DifferentiableOn ℂ
        (fun z : EuclideanSpace ℂ (Fin n) ↦
          a - (inner ℂ a z / (‖a‖ ^ 2 : ℂ)) • a -
            ((Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) • (z - (inner ℂ a z / (‖a‖ ^ 2 : ℂ)) • a)))
        (unitBall n) :=
      (((differentiable_const a).sub hproj).sub
        (horth.const_smul (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ))).differentiableOn
    exact hden.smul hnum

end CoreProperties

/-! ### Green's Function and Pseudo-Hyperbolic Distortion -/

section GreenAndDistortion

variable {n : ℕ}

/-- The Möbius (invariant) Green's function $G(z, a) = -\log \|\varphi_a(z)\|$ on the open unit
ball `unitBall n`. -/
noncomputable def unitBallGreen (z a : EuclideanSpace ℂ (Fin n)) : ℝ :=
  -Real.log ‖unitBallAut a z‖

/-- Definitional unfolding of `Complex.unitBallGreen`. -/
theorem unitBallGreen_def (z a : EuclideanSpace ℂ (Fin n)) :
    unitBallGreen z a = -Real.log ‖unitBallAut a z‖ := by
  rw [unitBallGreen]

/-- Nonnegativity of `unitBallGreen z a` for `a, z ∈ unitBall n`. -/
theorem unitBallGreen_nonneg {a z : EuclideanSpace ℂ (Fin n)}
    (ha : a ∈ unitBall n) (hz : z ∈ unitBall n) :
    0 ≤ unitBallGreen z a := by
  rw [unitBallGreen_def, Left.nonneg_neg_iff]
  exact Real.log_nonpos (norm_nonneg _) (mem_unitBall_iff.mp (unitBallAut_mem_unitBall ha hz)).le

/-- Symmetry of `unitBallGreen`: `unitBallGreen z a = unitBallGreen a z` for
`a, z ∈ unitBall n`. -/
theorem unitBallGreen_symm {a z : EuclideanSpace ℂ (Fin n)}
    (ha : a ∈ unitBall n) (hz : z ∈ unitBall n) :
    unitBallGreen z a = unitBallGreen a z := by
  rw [unitBallGreen_def, unitBallGreen_def, norm_unitBallAut_symm ha hz]

/-- Logarithmic lower bound for `unitBallGreen`: if `0 < ‖unitBallAut a z‖` and
`‖unitBallAut a z‖ ≤ r`, then `-Real.log r ≤ unitBallGreen z a`. -/
theorem unitBallGreen_ge_of_norm_unitBallAut_le {a z : EuclideanSpace ℂ (Fin n)} {r : ℝ}
    (hpos : 0 < ‖unitBallAut a z‖) (hle : ‖unitBallAut a z‖ ≤ r) :
    -Real.log r ≤ unitBallGreen z a := by
  rw [unitBallGreen_def]
  exact neg_le_neg (Real.log_le_log hpos hle)

/-- **Lower pseudo-hyperbolic distortion bound:** for `a, z ∈ unitBall n` with
`‖unitBallAut a z‖ ≤ r < 1`,
$$\frac{1 - r}{1 + r}(1 - \|a\|^2) \le 1 - \|z\|^2.$$ -/
theorem one_sub_norm_sq_ge_of_norm_unitBallAut_le {a z : EuclideanSpace ℂ (Fin n)} {r : ℝ}
    (ha : a ∈ unitBall n) (hz : z ∈ unitBall n) (hr : r < 1) (hle : ‖unitBallAut a z‖ ≤ r) :
    (1 - r) / (1 + r) * (1 - ‖a‖ ^ 2) ≤ 1 - ‖z‖ ^ 2 := by
  set w : EuclideanSpace ℂ (Fin n) := unitBallAut a z
  set t : ℝ := ‖w‖
  have ht0 : 0 ≤ t := norm_nonneg w
  have htr : t ≤ r := hle
  have ht1 : t ≤ 1 := htr.trans hr.le
  have hr0 : 0 ≤ r := ht0.trans htr
  have hw : w ∈ unitBall n := unitBallAut_mem_unitBall ha hz
  have hinv : unitBallAut a w = z := unitBallAut_involutive ha hz
  have hformula : 1 - ‖z‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - t ^ 2) / ‖1 - inner ℂ a w‖ ^ 2 := by
    have h := one_sub_norm_unitBallAut_sq ha hw
    rw [hinv] at h
    exact h
  have ha1 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a, mem_unitBall_iff.mp ha]
  have hinner_le : ‖inner ℂ a w‖ ≤ t := by
    have hcs : ‖inner ℂ a w‖ ≤ ‖a‖ * t := norm_inner_le_norm a w
    have ha_lt : ‖a‖ < 1 := mem_unitBall_iff.mp ha
    nlinarith [norm_nonneg a]
  have hden_le : ‖1 - inner ℂ a w‖ ≤ 1 + t := by
    calc ‖1 - inner ℂ a w‖ ≤ ‖(1 : ℂ)‖ + ‖inner ℂ a w‖ := norm_sub_le _ _
      _ = 1 + ‖inner ℂ a w‖ := by simp
      _ ≤ 1 + t := by linarith
  have hden_pos : 0 < ‖1 - inner ℂ a w‖ := norm_pos_iff.mpr (inner_unitBall_ne_one ha hw)
  have hden_sq : ‖1 - inner ℂ a w‖ ^ 2 ≤ (1 + t) ^ 2 :=
    pow_le_pow_left₀ hden_pos.le hden_le 2
  have hnum_nonneg : 0 ≤ (1 - ‖a‖ ^ 2) * (1 - t ^ 2) :=
    mul_nonneg ha1.le (by nlinarith)
  have hstep1 : (1 - ‖a‖ ^ 2) * (1 - t ^ 2) / (1 + t) ^ 2 ≤ 1 - ‖z‖ ^ 2 := by
    rw [hformula]
    exact div_le_div_of_nonneg_left hnum_nonneg (sq_pos_of_pos (by linarith)) hden_sq
  have hstep2 : (1 - t ^ 2) / (1 + t) ^ 2 = (1 - t) / (1 + t) := by
    have hp : 1 + t ≠ 0 := by linarith
    calc (1 - t ^ 2) / (1 + t) ^ 2 = ((1 - t) * (1 + t)) / ((1 + t) * (1 + t)) := by ring
      _ = (1 - t) / (1 + t) := mul_div_mul_right _ _ hp
  have hmono : (1 - r) / (1 + r) ≤ (1 - t) / (1 + t) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  calc (1 - r) / (1 + r) * (1 - ‖a‖ ^ 2)
      ≤ (1 - t) / (1 + t) * (1 - ‖a‖ ^ 2) := mul_le_mul_of_nonneg_right hmono ha1.le
    _ = (1 - ‖a‖ ^ 2) * ((1 - t ^ 2) / (1 + t) ^ 2) := by rw [← hstep2, mul_comm]
    _ = (1 - ‖a‖ ^ 2) * (1 - t ^ 2) / (1 + t) ^ 2 := by rw [mul_div_assoc]
    _ ≤ 1 - ‖z‖ ^ 2 := hstep1

/-- **Upper pseudo-hyperbolic distortion bound:** for `a, z ∈ unitBall n` with
`‖unitBallAut a z‖ ≤ r < 1`,
$$1 - \|z\|^2 \le \frac{1 + r}{1 - r}(1 - \|a\|^2).$$ -/
theorem one_sub_norm_sq_le_of_norm_unitBallAut_le {a z : EuclideanSpace ℂ (Fin n)} {r : ℝ}
    (ha : a ∈ unitBall n) (hz : z ∈ unitBall n) (hr : r < 1) (hle : ‖unitBallAut a z‖ ≤ r) :
    1 - ‖z‖ ^ 2 ≤ (1 + r) / (1 - r) * (1 - ‖a‖ ^ 2) := by
  set w : EuclideanSpace ℂ (Fin n) := unitBallAut a z
  set t : ℝ := ‖w‖
  have ht0 : 0 ≤ t := norm_nonneg w
  have htr : t ≤ r := hle
  have ht1 : t < 1 := htr.trans_lt hr
  have hr0 : 0 ≤ r := ht0.trans htr
  have hw : w ∈ unitBall n := unitBallAut_mem_unitBall ha hz
  have hinv : unitBallAut a w = z := unitBallAut_involutive ha hz
  have hformula : 1 - ‖z‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - t ^ 2) / ‖1 - inner ℂ a w‖ ^ 2 := by
    have h := one_sub_norm_unitBallAut_sq ha hw
    rw [hinv] at h
    exact h
  have ha1 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a, mem_unitBall_iff.mp ha]
  have hinner_le : ‖inner ℂ a w‖ ≤ t := by
    have hcs : ‖inner ℂ a w‖ ≤ ‖a‖ * t := norm_inner_le_norm a w
    have ha_lt : ‖a‖ < 1 := mem_unitBall_iff.mp ha
    nlinarith [norm_nonneg a]
  have hden_ge : 1 - t ≤ ‖1 - inner ℂ a w‖ := by
    have hrev : ‖(1 : ℂ)‖ - ‖inner ℂ a w‖ ≤ ‖(1 : ℂ) - inner ℂ a w‖ := norm_sub_norm_le _ _
    simp only [norm_one] at hrev
    linarith
  have hden_sq : (1 - t) ^ 2 ≤ ‖1 - inner ℂ a w‖ ^ 2 :=
    pow_le_pow_left₀ (by linarith) hden_ge 2
  have hnum_nonneg : 0 ≤ (1 - ‖a‖ ^ 2) * (1 - t ^ 2) :=
    mul_nonneg ha1.le (by nlinarith)
  have hstep1 : 1 - ‖z‖ ^ 2 ≤ (1 - ‖a‖ ^ 2) * (1 - t ^ 2) / (1 - t) ^ 2 := by
    rw [hformula]
    exact div_le_div_of_nonneg_left hnum_nonneg (sq_pos_of_pos (by linarith)) hden_sq
  have hstep2 : (1 - t ^ 2) / (1 - t) ^ 2 = (1 + t) / (1 - t) := by
    have hm : 1 - t ≠ 0 := by linarith
    calc (1 - t ^ 2) / (1 - t) ^ 2 = ((1 + t) * (1 - t)) / ((1 - t) * (1 - t)) := by ring
      _ = (1 + t) / (1 - t) := mul_div_mul_right _ _ hm
  have hmono : (1 + t) / (1 - t) ≤ (1 + r) / (1 - r) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  calc 1 - ‖z‖ ^ 2
      ≤ (1 - ‖a‖ ^ 2) * (1 - t ^ 2) / (1 - t) ^ 2 := hstep1
    _ = (1 - ‖a‖ ^ 2) * ((1 - t ^ 2) / (1 - t) ^ 2) := by rw [mul_div_assoc]
    _ = (1 + t) / (1 - t) * (1 - ‖a‖ ^ 2) := by rw [hstep2, mul_comm]
    _ ≤ (1 + r) / (1 - r) * (1 - ‖a‖ ^ 2) := mul_le_mul_of_nonneg_right hmono ha1.le

/-- **Euclidean-to-pseudo-hyperbolic ball inclusion:** for every `a ∈ unitBall n`, the Euclidean
ball `Metric.ball a ((1 - ‖a‖ ^ 2) / 4)` is contained in
`{z ∈ unitBall n | ‖unitBallAut a z‖ ≤ 1 / 2}`. -/
theorem ball_subset_pseudoHyperbolic_half {a : EuclideanSpace ℂ (Fin n)} (ha : a ∈ unitBall n) :
    Metric.ball a ((1 - ‖a‖ ^ 2) / 4) ⊆ {z ∈ unitBall n | ‖unitBallAut a z‖ ≤ 1 / 2} := by
  intro z hz_ball
  rw [Metric.mem_ball, dist_eq_norm] at hz_ball
  have ha_lt : ‖a‖ < 1 := mem_unitBall_iff.mp ha
  have ha0 : 0 ≤ ‖a‖ := norm_nonneg a
  set δ : ℝ := 1 - ‖a‖ ^ 2
  have hδ_pos : 0 < δ := by nlinarith
  have hz_mem : z ∈ unitBall n := by
    rw [mem_unitBall_iff]
    calc ‖z‖ = ‖a + (z - a)‖ := by rw [add_sub_cancel]
      _ ≤ ‖a‖ + ‖z - a‖ := norm_add_le _ _
      _ < ‖a‖ + δ / 4 := by linarith
      _ < 1 := by dsimp [δ]; nlinarith
  refine ⟨hz_mem, ?_⟩
  by_cases ha_eq : a = 0
  · subst ha_eq
    dsimp only [δ] at hz_ball
    simp at hz_ball
    rw [unitBallAut_zero_left, norm_neg]
    linarith
  · rw [unitBallAut_of_ne_zero ha_eq, norm_smul, norm_inv]
    set w : EuclideanSpace ℂ (Fin n) := a - projAlong a z - Real.sqrt δ • orthAlong a z
    have hw_norm : ‖w‖ ≤ ‖z - a‖ := by
      have hw_rew : w = projAlong a (a - z) + Real.sqrt δ • orthAlong a (a - z) := by
        dsimp only [w]
        rw [projAlong_sub, projAlong_self ha_eq, orthAlong_sub, orthAlong_self ha_eq]
        module
      have hw_sq : ‖w‖ ^ 2 ≤ ‖z - a‖ ^ 2 := by
        rw [hw_rew]
        have horth_smul : orthAlong a (-(Real.sqrt δ : ℂ) • (a - z)) =
            (-Real.sqrt δ) • orthAlong a (a - z) := by
          rw [orthAlong_smul, ← ofReal_smul_eq, Complex.ofReal_neg]
        have hpyth := norm_sq_smul_add_orthAlong ha_eq
          (inner ℂ a (a - z) / (‖a‖ ^ 2 : ℂ)) (-(Real.sqrt δ : ℂ) • (a - z))
        rw [horth_smul, ← projAlong] at hpyth
        have hsub_add : projAlong a (a - z) + (-Real.sqrt δ) • orthAlong a (a - z) =
            projAlong a (a - z) - Real.sqrt δ • orthAlong a (a - z) := by
          module
        have hnorm_symm : ‖projAlong a (a - z) + Real.sqrt δ • orthAlong a (a - z)‖ ^ 2 =
            ‖projAlong a (a - z) - Real.sqrt δ • orthAlong a (a - z)‖ ^ 2 := by
          have horth : inner ℝ (projAlong a (a - z)) (Real.sqrt δ • orthAlong a (a - z)) = 0 := by
            rw [← ofReal_smul_eq, inner_real_eq_re, projAlong, inner_smul_left,
              inner_smul_right, inner_orthAlong ha_eq, mul_zero, mul_zero, Complex.zero_re]
          rw [norm_add_sq_real, norm_sub_sq_real, horth]
          ring
        rw [hnorm_symm, ← hsub_add, hpyth, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq,
          Real.sq_sqrt hδ_pos.le]
        have hdecomp := norm_sq_eq_projAlong_add_orthAlong ha_eq (a - z)
        have hnorm_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha_eq)
        have hproj_norm : ‖inner ℂ a (a - z) / (‖a‖ ^ 2 : ℂ)‖ ^ 2 * ‖a‖ ^ 2 =
            ‖inner ℂ a (a - z)‖ ^ 2 / ‖a‖ ^ 2 := by
          rw [norm_div, Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg ha0,
            div_pow, div_mul_eq_mul_div, sq (‖a‖ ^ 2), mul_div_mul_right _ _ hnorm_pos.ne']
        rw [hproj_norm]
        have hδ_le : δ ≤ 1 := by dsimp [δ]; nlinarith
        have horth_nonneg : 0 ≤ ‖orthAlong a (a - z)‖ ^ 2 := sq_nonneg _
        rw [norm_sub_rev] at hdecomp
        nlinarith
      nlinarith [norm_nonneg w, norm_nonneg (z - a)]
    have hden_ge : 3 / 4 * δ ≤ ‖1 - inner ℂ a z‖ := by
      have hid : 1 - inner ℂ a z = (δ : ℂ) + inner ℂ a (a - z) := by
        rw [inner_sub_right, inner_self_eq_norm_sq_to_K]
        dsimp [δ]
        push_cast
        ring
      have hrev : ‖(δ : ℂ)‖ - ‖-inner ℂ a (a - z)‖ ≤ ‖(δ : ℂ) - (-inner ℂ a (a - z))‖ :=
        norm_sub_norm_le _ _
      rw [sub_neg_eq_add, ← hid, norm_neg, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le] at hrev
      have hcs : ‖inner ℂ a (a - z)‖ ≤ ‖z - a‖ := by
        calc ‖inner ℂ a (a - z)‖ ≤ ‖a‖ * ‖a - z‖ := norm_inner_le_norm a (a - z)
          _ ≤ 1 * ‖z - a‖ := by rw [norm_sub_rev]; gcongr
          _ = ‖z - a‖ := one_mul _
      linarith
    have hden_pos : 0 < ‖1 - inner ℂ a z‖ := by linarith
    rw [inv_mul_eq_div, div_le_div_iff₀ hden_pos (by norm_num)]
    linarith

end GreenAndDistortion

/-! ### Non-Vacuity Witness on `EuclideanSpace ℂ (Fin 2)` -/

section Witnesses

/-- Concrete witness on `EuclideanSpace ℂ (Fin 2)`: for $a = (1/2, 0)$ and $z = (0, 1/2)$ in
$\mathbb{B}_2$, we have $\varphi_a(z) \in \mathbb{B}_2$, $\varphi_a(\varphi_a(z)) = z$,
$\|\varphi_a(z)\|^2 = 7/16$, and $G(z, a) > 0$. -/
theorem unitBallAut_fin2_witness :
    let a : EuclideanSpace ℂ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℂ).symm ![1 / 2, 0]
    let z : EuclideanSpace ℂ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℂ).symm ![0, 1 / 2]
    a ∈ unitBall 2 ∧ z ∈ unitBall 2 ∧
      unitBallAut a z ∈ unitBall 2 ∧
      unitBallAut a (unitBallAut a z) = z ∧
      ‖unitBallAut a z‖ ^ 2 = 7 / 16 ∧
      0 < unitBallGreen z a := by
  let a : EuclideanSpace ℂ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℂ).symm ![1 / 2, 0]
  let z : EuclideanSpace ℂ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℂ).symm ![0, 1 / 2]
  have ha_norm : ‖a‖ ^ 2 = 1 / 4 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [a, Fin.sum_univ_two]; norm_num
  have hz_norm : ‖z‖ ^ 2 = 1 / 4 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [z, Fin.sum_univ_two]; norm_num
  have ha_mem : a ∈ unitBall 2 := by
    rw [mem_unitBall_iff]; nlinarith [norm_nonneg a]
  have hz_mem : z ∈ unitBall 2 := by
    rw [mem_unitBall_iff]; nlinarith [norm_nonneg z]
  have hinner : inner ℂ a z = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [a, z, dotProduct, Fin.sum_univ_two]
  have hsq : ‖unitBallAut a z‖ ^ 2 = 7 / 16 := by
    have h := one_sub_norm_unitBallAut_sq ha_mem hz_mem
    rw [hinner, ha_norm, hz_norm] at h
    norm_num at h
    linarith
  have hpos_norm : 0 < ‖unitBallAut a z‖ := by
    by_contra h0
    have hle0 : ‖unitBallAut a z‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
    rw [hle0] at hsq; norm_num at hsq
  have hlt1_norm : ‖unitBallAut a z‖ < 1 := by nlinarith [norm_nonneg (unitBallAut a z)]
  have hgreen : 0 < unitBallGreen z a := by
    rw [unitBallGreen_def]
    exact neg_pos.mpr (Real.log_neg hpos_norm hlt1_norm)
  exact ⟨ha_mem, hz_mem, unitBallAut_mem_unitBall ha_mem hz_mem,
    unitBallAut_involutive ha_mem hz_mem, hsq, hgreen⟩

end Witnesses

end Complex
