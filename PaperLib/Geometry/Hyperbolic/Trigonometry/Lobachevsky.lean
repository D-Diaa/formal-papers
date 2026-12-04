module

public import PaperLib.Geometry.Hyperbolic.Trigonometry.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Lobachevsky's Angle of Parallelism and Asymptotic Right Triangles

This module defines Lobachevsky's angle of parallelism `TauCeti.lobachevskyAngle` together with
its trigonometric, monotonicity, and asymptotic identities, and realizes it geometrically as the
limit of the interior vertex angle along a perpendicular unit-speed geodesic ray on
`TauCeti.hyperboloid E`.

## Main declarations

- `TauCeti.lobachevskyAngle`, `TauCeti.lobachevskyAngle_def`, `TauCeti.lobachevskyAngle_zero`,
  `TauCeti.lobachevskyAngle_pos`, `TauCeti.lobachevskyAngle_lt_pi`, `TauCeti.lobachevskyAngle_neg`,
  `TauCeti.sin_lobachevskyAngle`, `TauCeti.cos_lobachevskyAngle`,
  `TauCeti.lobachevskyAngle_eq_arccos_tanh`, `TauCeti.strictAnti_lobachevskyAngle`,
  `TauCeti.tendsto_lobachevskyAngle_atTop`, `TauCeti.lobachevskyAngle_lt_pi_div_two`,
  `TauCeti.tan_lobachevskyAngle`: Lobachevsky's angle of parallelism and its analytic identities.
- `TauCeti.Hyperboloid.perpGeodesicPoint`,
  `TauCeti.Hyperboloid.cos_hyperboloidAngle_perpGeodesicPoint`,
  `TauCeti.Hyperboloid.hyperboloidAngle_perpGeodesicPoint_lt_lobachevskyAngle`,
  `TauCeti.Hyperboloid.tendsto_hyperboloidAngle_perpGeodesicPoint`,
  `TauCeti.Hyperboloid.exists_unit_orth_tangent`: perpendicular unit-speed geodesic rays,
  asymptotic right-triangle realization of Lobachevsky's angle, and non-vacuity witness.
-/

public section

open Filter
open scoped InnerProductSpace Topology

/-! ### Lobachevsky's angle of parallelism and asymptotic right triangles -/

namespace TauCeti

/-- **Lobachevsky's angle of parallelism** `Π(d) = 2 * arctan (exp (-d))`. -/
noncomputable def lobachevskyAngle (d : ℝ) : ℝ :=
  2 * Real.arctan (Real.exp (-d))

/-- Definitional formula for `lobachevskyAngle`. -/
lemma lobachevskyAngle_def (d : ℝ) :
    lobachevskyAngle d = 2 * Real.arctan (Real.exp (-d)) := by
  rfl

/-- Evaluation of Lobachevsky's angle at `0`: `Π(0) = π / 2`. -/
@[simp, grind =]
theorem lobachevskyAngle_zero : lobachevskyAngle 0 = Real.pi / 2 := by
  rw [lobachevskyAngle_def, neg_zero, Real.exp_zero, Real.arctan_one]
  ring

/-- Strict positivity of Lobachevsky's angle: `0 < Π(d)` for every `d : ℝ`. -/
theorem lobachevskyAngle_pos (d : ℝ) : 0 < lobachevskyAngle d := by
  rw [lobachevskyAngle_def]
  linarith [Real.arctan_pos.mpr (Real.exp_pos (-d))]

/-- Upper bound `Π(d) < π` for every `d : ℝ`. -/
theorem lobachevskyAngle_lt_pi (d : ℝ) : lobachevskyAngle d < Real.pi := by
  rw [lobachevskyAngle_def]
  linarith [Real.arctan_lt_pi_div_two (Real.exp (-d))]

/-- Reflection symmetry of Lobachevsky's angle: `Π(-d) = π - Π(d)`. -/
theorem lobachevskyAngle_neg (d : ℝ) : lobachevskyAngle (-d) = Real.pi - lobachevskyAngle d := by
  rw [lobachevskyAngle_def, lobachevskyAngle_def, neg_neg]
  have hinv : Real.exp d = (Real.exp (-d))⁻¹ := by rw [Real.exp_neg, inv_inv]
  rw [hinv, Real.arctan_inv_of_pos (Real.exp_pos (-d))]
  ring

/-- Sine of Lobachevsky's angle: `sin Π(d) = (cosh d)⁻¹`. -/
@[simp, grind =]
theorem sin_lobachevskyAngle (d : ℝ) : Real.sin (lobachevskyAngle d) = (Real.cosh d)⁻¹ := by
  rw [lobachevskyAngle_def, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have h1 : 0 < 1 + Real.exp (-d) ^ 2 := by positivity
  have hsq :
      2 * (Real.exp (-d) / Real.sqrt (1 + Real.exp (-d) ^ 2)) *
          (1 / Real.sqrt (1 + Real.exp (-d) ^ 2)) =
        2 * Real.exp (-d) / (1 + Real.exp (-d) ^ 2) := by
    rw [mul_assoc, div_mul_div_comm, Real.mul_self_sqrt h1.le]; ring
  rw [hsq, Real.cosh_eq, inv_div]
  have he : Real.exp d * Real.exp (-d) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsum : 0 < Real.exp d + Real.exp (-d) := add_pos (Real.exp_pos d) (Real.exp_pos (-d))
  rw [div_eq_div_iff h1.ne' hsum.ne']
  linear_combination 2 * he

/-- Cosine of Lobachevsky's angle: `cos Π(d) = tanh d`. -/
@[simp, grind =]
theorem cos_lobachevskyAngle (d : ℝ) : Real.cos (lobachevskyAngle d) = Real.tanh d := by
  rw [lobachevskyAngle_def, Real.cos_two_mul, Real.cos_arctan, one_div, inv_pow,
    Real.sq_sqrt (by positivity), Real.tanh_eq]
  have h1 : 0 < 1 + Real.exp (-d) ^ 2 := by positivity
  have hsum : 0 < Real.exp d + Real.exp (-d) := add_pos (Real.exp_pos d) (Real.exp_pos (-d))
  have he : Real.exp d * Real.exp (-d) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hleft : 2 * (1 + Real.exp (-d) ^ 2)⁻¹ - 1 =
      (1 - Real.exp (-d) ^ 2) / (1 + Real.exp (-d) ^ 2) := by field_simp [h1.ne']; ring
  rw [hleft, div_eq_div_iff h1.ne' hsum.ne']
  linear_combination -2 * Real.exp (-d) * he

/-- Arccosine representation of Lobachevsky's angle: `Π(d) = arccos (tanh d)`. -/
theorem lobachevskyAngle_eq_arccos_tanh (d : ℝ) :
    lobachevskyAngle d = Real.arccos (Real.tanh d) := by
  rw [← cos_lobachevskyAngle,
    Real.arccos_cos (lobachevskyAngle_pos d).le (lobachevskyAngle_lt_pi d).le]

/-- Lobachevsky's angle is strictly decreasing on `ℝ`. -/
theorem strictAnti_lobachevskyAngle : StrictAnti lobachevskyAngle := fun a b hab ↦ by
  rw [lobachevskyAngle_def, lobachevskyAngle_def]
  linarith [Real.arctan_strictMono (Real.exp_lt_exp.mpr (neg_lt_neg hab))]

/-- Asymptotic vanishing of Lobachevsky's angle: `lim_{d → +∞} Π(d) = 0`. -/
theorem tendsto_lobachevskyAngle_atTop : Tendsto lobachevskyAngle atTop (𝓝 0) := by
  have hcont : Continuous fun u : ℝ ↦ 2 * Real.arctan u := by fun_prop
  have hlim := (hcont.tendsto 0).comp Real.tendsto_exp_neg_atTop_nhds_zero
  rw [Real.arctan_zero, mul_zero] at hlim
  exact hlim.congr fun d ↦ (lobachevskyAngle_def d).symm

/-- For `0 < d`, Lobachevsky's angle is acute: `Π(d) < π / 2`. -/
theorem lobachevskyAngle_lt_pi_div_two {d : ℝ} (hd : 0 < d) :
    lobachevskyAngle d < Real.pi / 2 := by
  simpa only [lobachevskyAngle_zero] using strictAnti_lobachevskyAngle hd

/-- Tangent of Lobachevsky's angle for `0 < d` (and more generally `d ≠ 0`):
`tan Π(d) = (sinh d)⁻¹`. -/
theorem tan_lobachevskyAngle {d : ℝ} (hd : 0 < d) :
    Real.tan (lobachevskyAngle d) = (Real.sinh d)⁻¹ := by
  rw [Real.tan_eq_sin_div_cos, sin_lobachevskyAngle, cos_lobachevskyAngle,
    Real.tanh_eq_sinh_div_cosh]
  have hch := (Real.cosh_pos d).ne'
  have hsh := (Real.sinh_pos_iff.mpr hd).ne'
  field_simp [hch, hsh]

namespace Hyperboloid

section AsymptoticTriangle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma sinh_hyperboloidDist_pos {p q : hyperboloid E} (hq : q ≠ p) :
    0 < Real.sinh (hyperboloidDist p q) :=
  Real.sinh_pos_iff.mpr ((hyperboloidDist_pos_iff p q).mpr hq.symm)

private lemma sinh_hyperboloidDist_ne_zero {p q : hyperboloid E} (hq : q ≠ p) :
    Real.sinh (hyperboloidDist p q) ≠ 0 :=
  (sinh_hyperboloidDist_pos hq).ne'

private theorem perpGeodesicPoint_mem (p : hyperboloid E) (v : tangent p)
    (hv : lorentzForm (v : ℝ × E) v = 1) (t : ℝ) :
    Real.cosh t • (p : ℝ × E) + Real.sinh t • (v : ℝ × E) ∈ hyperboloid E := by
  have hpv := lorentzForm_eq_zero_of_mem_tangent p v.property
  have hnorm : minkowskiNormSq (Real.cosh t • (p : ℝ × E) + Real.sinh t • (v : ℝ × E)) = 1 := by
    have hself := lorentzForm_self (Real.cosh t • (p : ℝ × E) + Real.sinh t • (v : ℝ × E))
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul] at hself
    rw [lorentzForm_self_eq_neg_one p, hv, hpv, lorentzForm_comm (v : ℝ × E) p, hpv] at hself
    linarith [Real.cosh_sq_sub_sinh_sq t]
  refine mem_hyperboloid.mpr ⟨?_, hnorm⟩
  have hprod_sq : (Real.sinh t * (v : ℝ × E).1) ^ 2 < (Real.cosh t * (p : ℝ × E).1) ^ 2 := by
    have hcs := real_inner_mul_inner_self_le (p : ℝ × E).2 (v : ℝ × E).2
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      (mem_tangent p _).mp v.property] at hcs
    have hv' := hv; rw [lorentzForm_apply, real_inner_self_eq_norm_sq] at hv'
    have hv1_le : (v : ℝ × E).1 ^ 2 ≤ (p : ℝ × E).1 ^ 2 - 1 := by nlinarith [time_sq p]
    have hsh_lt : Real.sinh t ^ 2 < Real.cosh t ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq t]
    nlinarith [sq_nonneg (Real.sinh t), Real.cosh_pos t]
  have habs_lt := (sq_lt_sq.mp hprod_sq).trans_eq
    (abs_of_pos (mul_pos (Real.cosh_pos t) (time_pos p)))
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  linarith [neg_abs_le (Real.sinh t * (v : ℝ × E).1)]

/-- The point `cosh t • p + sinh t • v` along the unit-speed geodesic through `p : hyperboloid E`
directed by a unit tangent vector `v : tangent p`. -/
noncomputable def perpGeodesicPoint (p : hyperboloid E) (v : tangent p)
    (hv : lorentzForm (v : ℝ × E) v = 1) (t : ℝ) : hyperboloid E :=
  ⟨Real.cosh t • (p : ℝ × E) + Real.sinh t • (v : ℝ × E), perpGeodesicPoint_mem p v hv t⟩

/-- Ambient coercion of `perpGeodesicPoint` into `ℝ × E`. -/
@[simp, grind =]
theorem coe_perpGeodesicPoint (p : hyperboloid E) (v : tangent p)
    (hv : lorentzForm (v : ℝ × E) v = 1) (t : ℝ) :
    (perpGeodesicPoint p v hv t : ℝ × E) =
      Real.cosh t • (p : ℝ × E) + Real.sinh t • (v : ℝ × E) := by
  rfl

/-- At parameter `t = 0`, `perpGeodesicPoint p v hv 0` equals the basepoint `p`. -/
@[simp, grind =]
theorem perpGeodesicPoint_zero (p : hyperboloid E) (v : tangent p)
    (hv : lorentzForm (v : ℝ × E) v = 1) :
    perpGeodesicPoint p v hv 0 = p := by
  ext : 1; simp

/-- Intrinsic distance from `p` to `perpGeodesicPoint p v hv t` equals `|t|`. -/
@[simp, grind =]
theorem hyperboloidDist_perpGeodesicPoint (p : hyperboloid E) (v : tangent p)
    (hv : lorentzForm (v : ℝ × E) v = 1) (t : ℝ) :
    hyperboloidDist p (perpGeodesicPoint p v hv t) = |t| := by
  apply Real.cosh_injOn (hyperboloidDist_nonneg _ _) (abs_nonneg t)
  rw [cosh_hyperboloidDist, coe_perpGeodesicPoint, Real.cosh_abs]
  have hpv := lorentzForm_eq_zero_of_mem_tangent p v.property
  simp only [map_add, map_smul, smul_eq_mul, lorentzForm_self_eq_neg_one, hpv]; ring

/-- For `t ≠ 0`, `perpGeodesicPoint p v hv t ≠ p`. -/
theorem perpGeodesicPoint_ne_self {p : hyperboloid E} {v : tangent p}
    (hv : lorentzForm (v : ℝ × E) v = 1) {t : ℝ} (ht : t ≠ 0) :
    perpGeodesicPoint p v hv t ≠ p := fun heq ↦ ht <| by
  have hd := hyperboloidDist_perpGeodesicPoint p v hv t
  rwa [heq, hyperboloidDist_self, eq_comm, abs_eq_zero] at hd

/-- Tangent projection of `perpGeodesicPoint p v hv t` at `p` equals `sinh t • v`. -/
@[grind =]
theorem tangentProjection_perpGeodesicPoint (p : hyperboloid E) (v : tangent p)
    (hv : lorentzForm (v : ℝ × E) v = 1) (t : ℝ) :
    tangentProjection p (perpGeodesicPoint p v hv t) = Real.sinh t • v := by
  rw [coe_perpGeodesicPoint, map_add, map_smul, map_smul, tangentProjection_self,
    tangentProjection_coe, smul_zero, zero_add]

/-- When `v` is Lorentz-orthogonal to `tangentProjection p q`, the ray point
`perpGeodesicPoint p v hv t` forms a right angle `π / 2` with `q` at `p`. -/
theorem hyperboloidAngle_perpGeodesicPoint_eq_pi_div_two {p q : hyperboloid E} {v : tangent p}
    (hv : lorentzForm (v : ℝ × E) v = 1)
    (horth : lorentzForm (tangentProjection p q : ℝ × E) v = 0) (t : ℝ) :
    hyperboloidAngle p q (perpGeodesicPoint p v hv t) = Real.pi / 2 := by
  rw [hyperboloidAngle_def, Real.arccos_eq_pi_div_two, hyperboloidCosAngle_def,
    tangentProjection_perpGeodesicPoint, Submodule.coe_smul_of_tower, map_smul, smul_eq_mul,
    horth, mul_zero, zero_div]

/-- Pythagorean distance identity along a perpendicular unit-speed geodesic ray:
`cosh d(q, perpGeodesicPoint p v hv t) = cosh d(p, q) * cosh t`. -/
theorem cosh_hyperboloidDist_perpGeodesicPoint {p q : hyperboloid E} {v : tangent p}
    (hv : lorentzForm (v : ℝ × E) v = 1)
    (horth : lorentzForm (tangentProjection p q : ℝ × E) v = 0) (t : ℝ) :
    Real.cosh (hyperboloidDist q (perpGeodesicPoint p v hv t)) =
      Real.cosh (hyperboloidDist p q) * Real.cosh t := by
  rw [cosh_hyperboloidDist_eq_first_law_of_cosines p q (perpGeodesicPoint p v hv t),
    hyperboloidAngle_perpGeodesicPoint_eq_pi_div_two hv horth t, Real.cos_pi_div_two, mul_zero,
    sub_zero, hyperboloidDist_perpGeodesicPoint, Real.cosh_abs]

/-- Along a perpendicular geodesic ray, `|t| ≤ d(q, perpGeodesicPoint p v hv t)`. -/
theorem abs_le_hyperboloidDist_perpGeodesicPoint {p q : hyperboloid E} {v : tangent p}
    (hv : lorentzForm (v : ℝ × E) v = 1)
    (horth : lorentzForm (tangentProjection p q : ℝ × E) v = 0) (t : ℝ) :
    |t| ≤ hyperboloidDist q (perpGeodesicPoint p v hv t) := by
  have hcosh : Real.cosh t ≤ Real.cosh (hyperboloidDist q (perpGeodesicPoint p v hv t)) := by
    rw [cosh_hyperboloidDist_perpGeodesicPoint hv horth t]
    nlinarith [Real.one_le_cosh (hyperboloidDist p q), Real.cosh_pos t]
  rwa [Real.cosh_le_cosh, abs_of_nonneg (hyperboloidDist_nonneg _ _)] at hcosh

/-- Cosine of the interior angle at `q` in the right triangle `(p, q, perpGeodesicPoint p v hv t)`
for `q ≠ p` and `0 < t`:
`cos ∠_q(p, r(t)) = tanh d(p, q) / tanh d(q, r(t))`. -/
theorem cos_hyperboloidAngle_perpGeodesicPoint {p q : hyperboloid E} (hq : q ≠ p)
    {v : tangent p} (hv : lorentzForm (v : ℝ × E) v = 1)
    (horth : lorentzForm (tangentProjection p q : ℝ × E) v = 0) {t : ℝ} (ht : 0 < t) :
    Real.cos (hyperboloidAngle q p (perpGeodesicPoint p v hv t)) =
      Real.tanh (hyperboloidDist p q) /
        Real.tanh (hyperboloidDist q (perpGeodesicPoint p v hv t)) := by
  have ha_pos : 0 < hyperboloidDist q (perpGeodesicPoint p v hv t) :=
    ht.trans_le (by simpa only [abs_of_pos ht] using
      abs_le_hyperboloidDist_perpGeodesicPoint hv horth t)
  have hsc := sinh_hyperboloidDist_ne_zero hq
  have hsa := (Real.sinh_pos_iff.mpr ha_pos).ne'
  have hcc := (Real.cosh_pos (hyperboloidDist p q)).ne'
  have hca := (Real.cosh_pos (hyperboloidDist q (perpGeodesicPoint p v hv t))).ne'
  have hpyth := cosh_hyperboloidDist_perpGeodesicPoint hv horth t
  have hsh_sq := Real.sinh_sq (hyperboloidDist p q)
  rw [cos_hyperboloidAngle, hyperboloidCosAngle_eq_cosh, hyperboloidDist_comm q p,
    hyperboloidDist_perpGeodesicPoint, Real.cosh_abs, Real.tanh_eq_sinh_div_cosh,
    Real.tanh_eq_sinh_div_cosh]
  field_simp [hsc, hsa, hcc, hca]
  linear_combination
    -Real.cosh (hyperboloidDist q (perpGeodesicPoint p v hv t)) * hsh_sq + hpyth

/-- For `q ≠ p` and `0 < t`, the acute angle at `q` strictly precedes Lobachevsky's angle of
parallelism: `∠_q(p, r(t)) < lobachevskyAngle d(p, q)`. -/
theorem hyperboloidAngle_perpGeodesicPoint_lt_lobachevskyAngle {p q : hyperboloid E} (hq : q ≠ p)
    {v : tangent p} (hv : lorentzForm (v : ℝ × E) v = 1)
    (horth : lorentzForm (tangentProjection p q : ℝ × E) v = 0) {t : ℝ} (ht : 0 < t) :
    hyperboloidAngle q p (perpGeodesicPoint p v hv t) <
      lobachevskyAngle (hyperboloidDist p q) := by
  have ha_pos : 0 < hyperboloidDist q (perpGeodesicPoint p v hv t) :=
    ht.trans_le (by simpa only [abs_of_pos ht] using
      abs_le_hyperboloidDist_perpGeodesicPoint hv horth t)
  have htanh_c_pos : 0 < Real.tanh (hyperboloidDist p q) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (sinh_hyperboloidDist_pos hq) (Real.cosh_pos _)
  have htanh_a_pos : 0 < Real.tanh (hyperboloidDist q (perpGeodesicPoint p v hv t)) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr ha_pos) (Real.cosh_pos _)
  have hcos_gt :
      Real.tanh (hyperboloidDist p q) <
        Real.cos (hyperboloidAngle q p (perpGeodesicPoint p v hv t)) := by
    rw [cos_hyperboloidAngle_perpGeodesicPoint hq hv horth ht, lt_div_iff₀ htanh_a_pos]
    nlinarith [Real.tanh_lt_one (hyperboloidDist q (perpGeodesicPoint p v hv t))]
  rw [cos_hyperboloidAngle] at hcos_gt
  rw [hyperboloidAngle_def, lobachevskyAngle_eq_arccos_tanh]
  exact Real.arccos_lt_arccos (Real.neg_one_lt_tanh _).le hcos_gt
    (hyperboloidCosAngle_le_one q p (perpGeodesicPoint p v hv t))

/-- **Asymptotic right-triangle realization of Lobachevsky's angle**: as `t → +∞` along the
perpendicular unit-speed geodesic ray `perpGeodesicPoint p v hv t`, the vertex angle at `q`
converges to `lobachevskyAngle (hyperboloidDist p q)`. -/
theorem tendsto_hyperboloidAngle_perpGeodesicPoint {p q : hyperboloid E} (hq : q ≠ p)
    {v : tangent p} (hv : lorentzForm (v : ℝ × E) v = 1)
    (horth : lorentzForm (tangentProjection p q : ℝ × E) v = 0) :
    Tendsto (fun t ↦ hyperboloidAngle q p (perpGeodesicPoint p v hv t))
      atTop (𝓝 (lobachevskyAngle (hyperboloidDist p q))) := by
  have ha_top : Tendsto (fun t ↦ hyperboloidDist q (perpGeodesicPoint p v hv t)) atTop atTop :=
    tendsto_atTop_mono (fun t ↦ (le_abs_self t).trans
      (abs_le_hyperboloidDist_perpGeodesicPoint hv horth t)) tendsto_id
  have htanh_a := Real.tendsto_tanh_atTop.comp ha_top
  have hdiv :
      Tendsto (fun t ↦ Real.tanh (hyperboloidDist p q) /
          Real.tanh (hyperboloidDist q (perpGeodesicPoint p v hv t)))
        atTop (𝓝 (Real.tanh (hyperboloidDist p q))) := by
    have hcont : ContinuousAt (fun u : ℝ ↦ Real.tanh (hyperboloidDist p q) / u) 1 :=
      continuousAt_const.div continuousAt_id one_ne_zero
    have hd := hcont.tendsto.comp htanh_a
    rw [div_one] at hd
    exact hd.congr fun _ ↦ rfl
  have hcos :
      Tendsto (fun t ↦ hyperboloidCosAngle q p (perpGeodesicPoint p v hv t))
        atTop (𝓝 (Real.tanh (hyperboloidDist p q))) := by
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [← cos_hyperboloidAngle, cos_hyperboloidAngle_perpGeodesicPoint hq hv horth ht]
  have harccos := (Real.continuous_arccos.tendsto _).comp hcos
  rw [lobachevskyAngle_eq_arccos_tanh]
  exact harccos.congr fun t ↦ (hyperboloidAngle_def q p (perpGeodesicPoint p v hv t)).symm

private lemma norm_sq_toLp_two (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp [pow_two]

/-- Non-vacuity witness on `hyperboloid (EuclideanSpace ℝ (Fin 2))` satisfying all hypotheses of
the perpendicular-ray theorems. -/
theorem exists_unit_orth_tangent :
    ∃ (p q : hyperboloid (EuclideanSpace ℝ (Fin 2))) (v : tangent p),
      q ≠ p ∧ lorentzForm (v : ℝ × EuclideanSpace ℝ (Fin 2)) v = 1 ∧
        lorentzForm (tangentProjection p q : ℝ × EuclideanSpace ℝ (Fin 2)) v = 0 := by
  let p : hyperboloid (EuclideanSpace ℝ (Fin 2)) := parametrization 0
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let q : hyperboloid (EuclideanSpace ℝ (Fin 2)) := parametrization e₀
  have hnorm_e₀ : ‖e₀‖ ^ 2 = 1 := by simpa [e₀] using norm_sq_toLp_two 1 0
  have hnorm_e₁ : ‖e₁‖ ^ 2 = 1 := by simpa [e₁] using norm_sq_toLp_two 0 1
  have hinner_01 : ⟪e₀, e₁⟫_ℝ = 0 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e₀, e₁]
  have hqp : q ≠ p := fun h ↦ by
    have h2 : e₀ = 0 := by simpa [p, q] using congrArg parametrization.symm h
    rw [h2] at hnorm_e₀; norm_num at hnorm_e₀
  let v : tangent p := ⟨(0, e₁), by simp [p]⟩
  refine ⟨p, q, v, hqp, ?_, ?_⟩
  · simp [v, lorentzForm_apply, hnorm_e₁]
  · rw [lorentzForm_tangentProjection]
    simp [q, v, lorentzForm_apply, hinner_01]

end AsymptoticTriangle

end Hyperboloid

end TauCeti
