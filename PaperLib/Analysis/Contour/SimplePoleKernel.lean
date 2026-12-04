module

public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import TauCeti.Analysis.Contour.Residue.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic
import TauCeti.Analysis.Contour.Residue.Quotient
import TauCeti.MeasureTheory.Integral.Torus.Basic

/-!
# Simple-Pole Cyclotomic Kernels, Isolating Radii, and Polycircle Integrals

Algebraic cofactor factorizations, finite isolating radii for roots of unity, 1D circle integral
formulas, and multivariate torus integral (`TauCeti.torusIntegral`) evaluation laws for
simple-pole cyclotomic kernels `(1 - z ^ m)⁻¹` and `∏ k, (1 - z k ^ t k)⁻¹`.

Writing $1 - w^m = (u - w)\,Q_{m,u}(w)$ at $u^m = 1$ with $Q_{m,u}(X) = \sum_{j=0}^{m-1}
u^{m-1-j} X^j$ removes the singularity at $w = u$ via $Q_{m,u}(u) = m / u$. Defining
`simplePoleRadius m z` (and coordinatewise `polySimplePoleRadius t z`) guarantees an isolating
radius on `closedBall z ε`. On any complex Banach space `E`,
`DiffContOnCl.circleIntegral_sub_inv_smul` and induction via `torusIntegral_succ` evaluate
polydisc integrals, while `torusIntegral_finsetSum` and `torusIntegral_prod` reduce
`MvPolynomial` polycircle integrals to closed form.

## Main declarations

- `TauCeti.Contour.geomQuotientPoly`, `TauCeti.Contour.simplePoleRadius`,
  `TauCeti.Contour.polySimplePoleRadius`: algebraic cofactors and isolating radii.
- `TauCeti.Contour.residue_div_one_sub_pow_eq_ite`,
  `TauCeti.Contour.circleIntegral_one_sub_pow_inv_smul_eq_ite`,
  `TauCeti.Contour.circleIntegral_div_one_sub_pow_eq_ite`: 1D residue and circle integral formulas.
- `TauCeti.Contour.torusIntegral_prod_one_sub_pow_inv_smul_eq_ite`,
  `TauCeti.Contour.torusIntegral_eval_mvPolynomial_div_one_sub_pow_eq_prod`,
  `TauCeti.Contour.torusIntegral_eval_mvPolynomial_div_one_sub_pow_eq_ite`: polydisc and
  `MvPolynomial` polycircle torus integral formulas, with sharpness and non-vacuity witnesses.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real

namespace TauCeti.Contour

private lemma ne_zero_of_pow_eq_one {R : Type*} [MonoidWithZero R] [Nontrivial R]
    {m : ℕ} (hm : 0 < m) {u : R} (hu : u ^ m = 1) : u ≠ 0 := by
  rintro rfl; rw [zero_pow hm.ne'] at hu; exact zero_ne_one hu

/-! ### Geometric Quotient Polynomials -/

section GeomQuotientPoly

/-- Explicit polynomial cofactor $\sum_{j=0}^{m-1} u^{m-1-j} X^j$ satisfying
$(u - X)\,\mathrm{geomQuotientPoly}\, m\, u = u^m - X^m$ and evaluating at $X = u$ to
$m u^{m-1}$. -/
def geomQuotientPoly {R : Type*} [Semiring R] (m : ℕ) (u : R) : Polynomial R :=
  ∑ j ∈ Finset.range m, Polynomial.C (u ^ (m - 1 - j)) * Polynomial.X ^ j

/-- Definitional formula for `geomQuotientPoly`. -/
theorem geomQuotientPoly_def {R : Type*} [Semiring R] (m : ℕ) (u : R) :
    geomQuotientPoly m u =
      ∑ j ∈ Finset.range m, Polynomial.C (u ^ (m - 1 - j)) * Polynomial.X ^ j := rfl

@[simp, grind =]
theorem geomQuotientPoly_zero {R : Type*} [Semiring R] (u : R) : geomQuotientPoly 0 u = 0 := by
  simp [geomQuotientPoly]

@[simp, grind =]
theorem geomQuotientPoly_one {R : Type*} [Semiring R] (u : R) : geomQuotientPoly 1 u = 1 := by
  simp [geomQuotientPoly]

/-- Evaluation of `geomQuotientPoly m u` at `z`. -/
@[grind =]
theorem eval_geomQuotientPoly {R : Type*} [CommSemiring R] (m : ℕ) (u z : R) :
    (geomQuotientPoly m u).eval z = ∑ j ∈ Finset.range m, u ^ (m - 1 - j) * z ^ j := by
  simp [geomQuotientPoly, Polynomial.eval_finsetSum]

@[simp, grind =]
theorem eval_geomQuotientPoly_self {R : Type*} [CommSemiring R] (m : ℕ) (u : R) :
    (geomQuotientPoly m u).eval u = (m : R) * u ^ (m - 1) := by
  rw [eval_geomQuotientPoly]; simpa only [mul_comm] using geom_sum₂_self u m

/-- Polynomial factorization `(C u - X) * geomQuotientPoly m u = C (u ^ m) - X ^ m`. -/
theorem C_sub_X_mul_geomQuotientPoly {R : Type*} [CommRing R] (m : ℕ) (u : R) :
    (Polynomial.C u - Polynomial.X) * geomQuotientPoly m u =
      Polynomial.C (u ^ m) - Polynomial.X ^ m := by
  have hsum : geomQuotientPoly m u =
      ∑ j ∈ Finset.range m, Polynomial.X ^ j * (Polynomial.C u) ^ (m - 1 - j) := by
    rw [geomQuotientPoly_def]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← map_pow, mul_comm]
  have hmul := geom_sum₂_mul Polynomial.X (Polynomial.C u) m
  rw [← hsum] at hmul
  rw [show (Polynomial.C u - Polynomial.X) * geomQuotientPoly m u =
      -(geomQuotientPoly m u * (Polynomial.X - Polynomial.C u)) by ring, hmul, ← map_pow]
  ring

/-- Scalar factorization `(u - z) * (geomQuotientPoly m u).eval z = u ^ m - z ^ m`. -/
theorem sub_mul_eval_geomQuotientPoly {R : Type*} [CommRing R] (m : ℕ) (u z : R) :
    (u - z) * (geomQuotientPoly m u).eval z = u ^ m - z ^ m := by
  simpa only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow] using congrArg (Polynomial.eval z) (C_sub_X_mul_geomQuotientPoly m u)

/-- Scalar factorization `(u - z) * (geomQuotientPoly m u).eval z = 1 - z ^ m` when `u ^ m = 1`. -/
theorem sub_mul_eval_geomQuotientPoly_of_pow_eq_one {R : Type*} [CommRing R] {m : ℕ} {u : R}
    (hu : u ^ m = 1) (z : R) : (u - z) * (geomQuotientPoly m u).eval z = 1 - z ^ m := by
  rw [sub_mul_eval_geomQuotientPoly, hu]

/-- At an `m`-th root of unity `u` (`0 < m`), `(geomQuotientPoly m u).eval u = (m : K) / u`. -/
theorem eval_geomQuotientPoly_self_eq_div_of_pow_eq_one {K : Type*} [Field K] {m : ℕ}
    (hm : 0 < m) {u : K} (hu : u ^ m = 1) : (geomQuotientPoly m u).eval u = (m : K) / u := by
  have hpred : u ^ (m - 1) = u⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← pow_succ, Nat.sub_add_cancel hm, hu])
  rw [eval_geomQuotientPoly_self, hpred, div_eq_mul_inv]

/-- Nonvanishing of `(geomQuotientPoly m u).eval z` when `z ^ m = 1 → z = u` (`0 < m`,
`u ^ m = 1`). -/
theorem eval_geomQuotientPoly_ne_zero_of_eq_or_pow_ne_one {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] {m : ℕ} (hm : 0 < m) {u z : R} (hu : u ^ m = 1) (hz : z ^ m = 1 → z = u) :
    (geomQuotientPoly m u).eval z ≠ 0 := by
  by_cases hzu : z = u
  · rw [hzu, eval_geomQuotientPoly_self]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (pow_ne_zero _ (ne_zero_of_pow_eq_one hm hu))
  · intro h0
    have hfac := sub_mul_eval_geomQuotientPoly_of_pow_eq_one hu z
    rw [h0, mul_zero] at hfac
    exact hzu (hz (sub_eq_zero.mp hfac.symm).symm)

end GeomQuotientPoly

/-! ### Simple-Pole Isolating Radii -/

section IsolatingRadius

/-- Positive radius around `z : ℂ` bounded by `1` and distances from `z` to all `m`-th roots of
unity distinct from `z`. -/
def simplePoleRadius (m : ℕ) (z : ℂ) : ℝ :=
  if h : ((Polynomial.nthRootsFinset m (1 : ℂ)).erase z).Nonempty then
    min 1 (((Polynomial.nthRootsFinset m (1 : ℂ)).erase z).inf' h fun w ↦ ‖w - z‖)
  else 1

/-- Definitional formula for `simplePoleRadius`. -/
theorem simplePoleRadius_def (m : ℕ) (z : ℂ) :
    simplePoleRadius m z =
      if h : ((Polynomial.nthRootsFinset m (1 : ℂ)).erase z).Nonempty then
        min 1 (((Polynomial.nthRootsFinset m (1 : ℂ)).erase z).inf' h fun w ↦ ‖w - z‖)
      else 1 := rfl

@[simp, grind =]
theorem simplePoleRadius_zero (z : ℂ) : simplePoleRadius 0 z = 1 := by
  rw [simplePoleRadius_def]; simp [Polynomial.nthRootsFinset]

@[simp, grind =]
theorem simplePoleRadius_one_one : simplePoleRadius 1 (1 : ℂ) = 1 := by
  rw [simplePoleRadius_def]
  have hs : ((Polynomial.nthRootsFinset 1 (1 : ℂ)).erase (1 : ℂ)) = ∅ := by
    ext w; simp [Polynomial.mem_nthRootsFinset]
  simp [hs]

/-- Unconditional positivity of `simplePoleRadius m z`. -/
theorem simplePoleRadius_pos (m : ℕ) (z : ℂ) : 0 < simplePoleRadius m z := by
  rw [simplePoleRadius_def]
  split_ifs with h
  · exact lt_min zero_lt_one ((Finset.lt_inf'_iff h).2 fun w hw ↦
      norm_pos_iff.2 (sub_ne_zero.2 (Finset.ne_of_mem_erase hw)))
  · exact zero_lt_one

/-- `simplePoleRadius m z` is always at most `1`. -/
theorem simplePoleRadius_le_one (m : ℕ) (z : ℂ) : simplePoleRadius m z ≤ 1 := by
  rw [simplePoleRadius_def]; split_ifs with h <;> [exact min_le_left _ _; exact le_rfl]

/-- `simplePoleRadius m z` is bounded above by the distance to any `m`-th root of unity `w ≠ z`. -/
theorem simplePoleRadius_le_dist_of_pow_eq_one {m : ℕ} (hm : 0 < m) {z w : ℂ}
    (hw : w ^ m = 1) (hwz : w ≠ z) : simplePoleRadius m z ≤ dist w z := by
  have hmem : w ∈ (Polynomial.nthRootsFinset m (1 : ℂ)).erase z :=
    Finset.mem_erase.mpr ⟨hwz, (Polynomial.mem_nthRootsFinset hm 1).mpr hw⟩
  rw [simplePoleRadius_def, dite_eq_left ⟨w, hmem⟩]
  exact (min_le_right _ _).trans ((Finset.inf'_le _ hmem).trans_eq (dist_eq_norm w z).symm)

/-- Any `m`-th root of unity strictly within `simplePoleRadius m z` of `z` must equal `z`. -/
theorem eq_of_dist_lt_simplePoleRadius {m : ℕ} (hm : 0 < m) {z w : ℂ}
    (hdist : dist w z < simplePoleRadius m z) (hw : w ^ m = 1) : w = z := by
  by_contra hne; exact (simplePoleRadius_le_dist_of_pow_eq_one hm hw hne).not_gt hdist

/-- If `w ∈ closedBall z ε` with `ε < simplePoleRadius m z` and `w ^ m = 1`, then `w = z`. -/
theorem eq_of_mem_closedBall_lt_simplePoleRadius {m : ℕ} (hm : 0 < m) {z w : ℂ} {ε : ℝ}
    (hw : w ∈ Metric.closedBall z ε) (hε : ε < simplePoleRadius m z) (hwm : w ^ m = 1) : w = z :=
  eq_of_dist_lt_simplePoleRadius hm ((Metric.mem_closedBall.mp hw).trans_lt hε) hwm

/-- If `z ^ m ≠ 1` and `ε < simplePoleRadius m z`, then `w ^ m ≠ 1` on `closedBall z ε`. -/
theorem pow_ne_one_of_mem_closedBall_lt_simplePoleRadius {m : ℕ} (hm : 0 < m) {z w : ℂ} {ε : ℝ}
    (hz : z ^ m ≠ 1) (hw : w ∈ Metric.closedBall z ε) (hε : ε < simplePoleRadius m z) :
    w ^ m ≠ 1 :=
  fun hwm ↦ hz (eq_of_mem_closedBall_lt_simplePoleRadius hm hw hε hwm ▸ hwm)

/-- On any boundary sphere `sphere z ε` with `0 < ε < simplePoleRadius m z`, `w ^ m ≠ 1`. -/
theorem pow_ne_one_of_mem_sphere_lt_simplePoleRadius {m : ℕ} (hm : 0 < m) {z w : ℂ} {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε < simplePoleRadius m z) (hw : w ∈ Metric.sphere z ε) : w ^ m ≠ 1 := by
  intro hwm
  have heq :=
    eq_of_mem_closedBall_lt_simplePoleRadius hm (Metric.sphere_subset_closedBall hw) hε hwm
  have hdist : dist w z = ε := Metric.mem_sphere.mp hw
  rw [heq, dist_self] at hdist; exact hε0.ne hdist

/-- Common positive isolating radius for a polycircle centered at `z : Fin d → ℂ` with
coordinate exponents `t : Fin d → ℕ`. -/
def polySimplePoleRadius {d : ℕ} (t : Fin d → ℕ) (z : Fin d → ℂ) : ℝ :=
  if h : (Finset.univ : Finset (Fin d)).Nonempty then
    Finset.univ.inf' h fun k ↦ simplePoleRadius (t k) (z k)
  else 1

/-- Definitional formula for `polySimplePoleRadius`. -/
theorem polySimplePoleRadius_def {d : ℕ} (t : Fin d → ℕ) (z : Fin d → ℂ) :
    polySimplePoleRadius t z =
      if h : (Finset.univ : Finset (Fin d)).Nonempty then
        Finset.univ.inf' h fun k ↦ simplePoleRadius (t k) (z k)
      else 1 := rfl

@[simp, grind =]
theorem polySimplePoleRadius_zero (t : Fin 0 → ℕ) (z : Fin 0 → ℂ) :
    polySimplePoleRadius t z = 1 := by
  rw [polySimplePoleRadius_def]; simp

/-- Unconditional positivity of `polySimplePoleRadius t z`. -/
theorem polySimplePoleRadius_pos {d : ℕ} (t : Fin d → ℕ) (z : Fin d → ℂ) :
    0 < polySimplePoleRadius t z := by
  rw [polySimplePoleRadius_def]; split_ifs with h
  · exact (Finset.lt_inf'_iff h).2 fun k _ ↦ simplePoleRadius_pos (t k) (z k)
  · exact zero_lt_one

/-- `polySimplePoleRadius t z` is always at most `1`. -/
theorem polySimplePoleRadius_le_one {d : ℕ} (t : Fin d → ℕ) (z : Fin d → ℂ) :
    polySimplePoleRadius t z ≤ 1 := by
  rw [polySimplePoleRadius_def]; split_ifs with h
  · obtain ⟨k, _⟩ := h
    exact (Finset.inf'_le _ (Finset.mem_univ k)).trans (simplePoleRadius_le_one (t k) (z k))
  · exact le_rfl

/-- `polySimplePoleRadius t z` is bounded above by `simplePoleRadius (t k) (z k)`. -/
theorem polySimplePoleRadius_le {d : ℕ} (t : Fin d → ℕ) (z : Fin d → ℂ) (k : Fin d) :
    polySimplePoleRadius t z ≤ simplePoleRadius (t k) (z k) := by
  rw [polySimplePoleRadius_def, dite_eq_left ⟨k, Finset.mem_univ k⟩]
  exact Finset.inf'_le _ (Finset.mem_univ k)

/-- Coordinate isolation within `polySimplePoleRadius t z`. -/
theorem eq_of_mem_closedBall_lt_polySimplePoleRadius {d : ℕ} {t : Fin d → ℕ} {z : Fin d → ℂ}
    {k : Fin d} (ht : 0 < t k) {w : ℂ} {ε : ℝ} (hw : w ∈ Metric.closedBall (z k) ε)
    (hε : ε < polySimplePoleRadius t z) (hwm : w ^ t k = 1) : w = z k :=
  eq_of_mem_closedBall_lt_simplePoleRadius ht hw (hε.trans_le (polySimplePoleRadius_le t z k)) hwm

/-- Vector isolation in `Fin d → ℂ` within `polySimplePoleRadius t z`. -/
theorem eq_of_mem_closedBall_pi_lt_polySimplePoleRadius {d : ℕ} {t : Fin d → ℕ} {z w : Fin d → ℂ}
    {ε : ℝ} (ht : ∀ k, 0 < t k) (hw : w ∈ Metric.closedBall z ε)
    (hε : ε < polySimplePoleRadius t z) (hwm : ∀ k, w k ^ t k = 1) : w = z := by
  ext k
  exact eq_of_mem_closedBall_lt_polySimplePoleRadius (ht k)
    (Metric.mem_closedBall.mpr ((dist_le_pi_dist w z k).trans (Metric.mem_closedBall.mp hw)))
    hε (hwm k)

/-- On any coordinate boundary circle `sphere (z k) ε` with `0 < ε < polySimplePoleRadius t z`,
`w ^ t k ≠ 1` (`0 < t k`). -/
theorem pow_ne_one_of_mem_sphere_lt_polySimplePoleRadius {d : ℕ} {t : Fin d → ℕ}
    {z : Fin d → ℂ} {k : Fin d} (ht : 0 < t k) {w : ℂ} {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε < polySimplePoleRadius t z) (hw : w ∈ Metric.sphere (z k) ε) : w ^ t k ≠ 1 :=
  pow_ne_one_of_mem_sphere_lt_simplePoleRadius ht hε0
    (hε.trans_le (polySimplePoleRadius_le t z k)) hw

end IsolatingRadius

/-! ### 1D Simple-Pole Cyclotomic Residues and Circle Integrals -/

section OneDimCircle

/-- Residue of `g w / (1 - w ^ m)` vanishes at `z₀` when `g` is analytic at `z₀` and
`z₀ ^ m ≠ 1`. -/
theorem residue_div_one_sub_pow_of_pow_ne_one {g : ℂ → ℂ} {z₀ : ℂ} {m : ℕ}
    (hg : AnalyticAt ℂ g z₀) (hz₀ : z₀ ^ m ≠ 1) :
    residue (fun w ↦ g w / (1 - w ^ m)) z₀ = 0 :=
  residue_eq_zero_of_analyticAt
    (hg.div (analyticAt_const.sub (analyticAt_id.pow m)) (sub_ne_zero.2 hz₀.symm))

/-- Simple-pole residue of `g w / (1 - w ^ m)` at an `m`-th root of unity `z₀` (`0 < m`). -/
theorem residue_div_one_sub_pow_of_pow_eq_one {g : ℂ → ℂ} {z₀ : ℂ} {m : ℕ} (hm : 0 < m)
    (hz₀ : z₀ ^ m = 1) (hg : AnalyticAt ℂ g z₀) :
    residue (fun w ↦ g w / (1 - w ^ m)) z₀ = -(z₀ / (m : ℂ)) * g z₀ := by
  have hz₀_ne := ne_zero_of_pow_eq_one hm hz₀
  have hpred : z₀ ^ (m - 1) = z₀⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← pow_succ, Nat.sub_add_cancel hm, hz₀])
  have hda : HasDerivAt (fun w : ℂ ↦ 1 - w ^ m) (-((m : ℂ) * z₀⁻¹)) z₀ := by
    simpa [hpred] using (hasDerivAt_pow m z₀).const_sub (1 : ℂ)
  have hd_ne : deriv (fun w : ℂ ↦ 1 - w ^ m) z₀ ≠ 0 := by
    rw [hda.deriv]
    exact neg_ne_zero.2 (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (inv_ne_zero hz₀_ne))
  have hh_an : AnalyticAt ℂ (fun w : ℂ ↦ 1 - w ^ m) z₀ :=
    analyticAt_const.sub (analyticAt_id.pow m)
  rw [residue_div_of_zero_deriv_ne_zero hg hh_an (sub_eq_zero.2 hz₀.symm) hd_ne, hda.deriv]
  field_simp [hm.ne', hz₀_ne]

/-- Unified residue formula for `g w / (1 - w ^ m)` at `z₀` (`0 < m`, `g` analytic at `z₀`). -/
theorem residue_div_one_sub_pow_eq_ite {g : ℂ → ℂ} {z₀ : ℂ} {m : ℕ} (hm : 0 < m)
    (hg : AnalyticAt ℂ g z₀) :
    residue (fun w ↦ g w / (1 - w ^ m)) z₀ =
      if z₀ ^ m = 1 then -(z₀ / (m : ℂ)) * g z₀ else 0 := by
  by_cases hz₀ : z₀ ^ m = 1
  · simp [hz₀, residue_div_one_sub_pow_of_pow_eq_one hm hz₀ hg]
  · simp [hz₀, residue_div_one_sub_pow_of_pow_ne_one hg hz₀]

/-- Vanishing of `∮ w in C(z₀, ε), (1 - w ^ m)⁻¹ • g w` when `closedBall z₀ ε` avoids all
`m`-th roots of unity. -/
theorem circleIntegral_one_sub_pow_inv_smul_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {g : ℂ → E} {z₀ : ℂ} {m : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hg : DiffContOnCl ℂ g (Metric.ball z₀ ε)) (hno : ∀ w ∈ Metric.closedBall z₀ ε, w ^ m ≠ 1) :
    (∮ w in C(z₀, ε), (1 - w ^ m)⁻¹ • g w) = 0 := by
  rcases hε.eq_or_lt with rfl | hεpos
  · exact circleIntegral.integral_radius_zero _ _
  · have hden : DiffContOnCl ℂ (fun w : ℂ ↦ 1 - w ^ m) (Metric.ball z₀ ε) :=
      ((differentiable_pow m).const_sub 1).diffContOnCl
    exact ((hden.inv fun w hw ↦ sub_ne_zero.2
      (hno w (closure_ball_subset_closedBall hw)).symm).smul hg).circleIntegral_eq_zero hεpos.le

/-- Banach-valued simple-pole circle integral formula when `z₀ ^ m = 1` (`0 < m`) and `z₀` is the
unique `m`-th root of unity in `closedBall z₀ ε`. -/
theorem circleIntegral_one_sub_pow_inv_smul_of_pow_eq_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {g : ℂ → E} {z₀ : ℂ} {m : ℕ} {ε : ℝ}
    (hm : 0 < m) (hz₀ : z₀ ^ m = 1) (hε : 0 < ε) (hg : DiffContOnCl ℂ g (Metric.ball z₀ ε))
    (hiso : ∀ w ∈ Metric.closedBall z₀ ε, w ^ m = 1 → w = z₀) :
    (∮ w in C(z₀, ε), (1 - w ^ m)⁻¹ • g w) =
      ((-2 * (Real.pi : ℂ) * Complex.I / (m : ℂ)) * z₀) • g z₀ := by
  let Q : ℂ → ℂ := fun w ↦ (geomQuotientPoly m z₀).eval w
  let F : ℂ → E := fun w ↦ (-(Q w)⁻¹) • g w
  have hQ_ne : ∀ w ∈ Metric.closedBall z₀ ε, Q w ≠ 0 := fun w hw ↦
    eval_geomQuotientPoly_ne_zero_of_eq_or_pow_ne_one hm hz₀ (hiso w hw)
  have hF : DiffContOnCl ℂ F (Metric.ball z₀ ε) :=
    (((geomQuotientPoly m z₀).differentiable.diffContOnCl.inv fun w hw ↦
      hQ_ne w (closure_ball_subset_closedBall hw)).neg).smul hg
  have hcongr : Set.EqOn (fun w ↦ (1 - w ^ m)⁻¹ • g w) (fun w ↦ (w - z₀)⁻¹ • F w)
      (Metric.sphere z₀ ε) := by
    intro w hw
    have hQw := hQ_ne w (Metric.sphere_subset_closedBall hw)
    have hwz := sub_ne_zero.2 (ne_of_mem_sphere hw hε.ne')
    have hfac : 1 - w ^ m = -(w - z₀) * Q w := by
      rw [← sub_mul_eval_geomQuotientPoly_of_pow_eq_one hz₀ w]
      change (z₀ - w) * Q w = -(w - z₀) * Q w; ring
    dsimp only [F]; rw [smul_smul, hfac]; congr 1; field_simp [hwz, hQw]
  rw [circleIntegral.integral_congr hε.le hcongr,
    hF.circleIntegral_sub_inv_smul (Metric.mem_ball_self hε)]
  dsimp only [F, Q]
  rw [smul_smul, eval_geomQuotientPoly_self_eq_div_of_pow_eq_one hm hz₀]
  congr 1; field_simp [hm.ne', ne_zero_of_pow_eq_one hm hz₀]

/-- Unified Banach-valued 1D simple-pole circle integral formula for
`0 < ε < simplePoleRadius m z₀` and `0 < m`. -/
theorem circleIntegral_one_sub_pow_inv_smul_eq_ite {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {g : ℂ → E} {z₀ : ℂ} {m : ℕ} {ε : ℝ}
    (hm : 0 < m) (hε0 : 0 < ε) (hε : ε < simplePoleRadius m z₀)
    (hg : DiffContOnCl ℂ g (Metric.ball z₀ ε)) :
    (∮ w in C(z₀, ε), (1 - w ^ m)⁻¹ • g w) =
      if z₀ ^ m = 1 then ((-2 * (Real.pi : ℂ) * Complex.I / (m : ℂ)) * z₀) • g z₀ else 0 := by
  by_cases hz₀ : z₀ ^ m = 1
  · rw [ite_eq_left hz₀]
    exact circleIntegral_one_sub_pow_inv_smul_of_pow_eq_one hm hz₀ hε0 hg
      fun w hw hwm ↦ eq_of_mem_closedBall_lt_simplePoleRadius hm hw hε hwm
  · rw [ite_eq_right hz₀]
    exact circleIntegral_one_sub_pow_inv_smul_eq_zero hε0.le hg
      fun w hw ↦ pow_ne_one_of_mem_closedBall_lt_simplePoleRadius hm hz₀ hw hε

/-- Vanishing of `∮ w in C(z₀, ε), g w / (1 - w ^ m)` when `closedBall z₀ ε` avoids all
`m`-th roots of unity. -/
theorem circleIntegral_div_one_sub_pow_eq_zero {g : ℂ → ℂ} {z₀ : ℂ} {m : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε) (hg : DiffContOnCl ℂ g (Metric.ball z₀ ε))
    (hno : ∀ w ∈ Metric.closedBall z₀ ε, w ^ m ≠ 1) :
    (∮ w in C(z₀, ε), g w / (1 - w ^ m)) = 0 := by
  simpa only [div_eq_inv_mul, smul_eq_mul] using
    circleIntegral_one_sub_pow_inv_smul_eq_zero hε hg hno

/-- Scalar simple-pole circle integral formula when `z₀ ^ m = 1` (`0 < m`) and `z₀` is the unique
`m`-th root of unity in `closedBall z₀ ε`. -/
theorem circleIntegral_div_one_sub_pow_of_pow_eq_one {g : ℂ → ℂ} {z₀ : ℂ} {m : ℕ} {ε : ℝ}
    (hm : 0 < m) (hz₀ : z₀ ^ m = 1) (hε : 0 < ε) (hg : DiffContOnCl ℂ g (Metric.ball z₀ ε))
    (hiso : ∀ w ∈ Metric.closedBall z₀ ε, w ^ m = 1 → w = z₀) :
    (∮ w in C(z₀, ε), g w / (1 - w ^ m)) =
      (-2 * (Real.pi : ℂ) * Complex.I / (m : ℂ)) * z₀ * g z₀ := by
  simpa only [div_eq_inv_mul, smul_eq_mul] using
    circleIntegral_one_sub_pow_inv_smul_of_pow_eq_one hm hz₀ hε hg hiso

/-- Unified scalar 1D simple-pole circle integral formula for `0 < ε < simplePoleRadius m z₀` and
`0 < m`. -/
theorem circleIntegral_div_one_sub_pow_eq_ite {g : ℂ → ℂ} {z₀ : ℂ} {m : ℕ} {ε : ℝ} (hm : 0 < m)
    (hε0 : 0 < ε) (hε : ε < simplePoleRadius m z₀) (hg : DiffContOnCl ℂ g (Metric.ball z₀ ε)) :
    (∮ w in C(z₀, ε), g w / (1 - w ^ m)) =
      if z₀ ^ m = 1 then (-2 * (Real.pi : ℂ) * Complex.I / (m : ℂ)) * z₀ * g z₀ else 0 := by
  simpa only [div_eq_inv_mul, smul_eq_mul] using
    circleIntegral_one_sub_pow_inv_smul_eq_ite hm hε0 hε hg

/-- `DifferentiableOn` specialization of `circleIntegral_div_one_sub_pow_eq_ite`. -/
theorem circleIntegral_div_one_sub_pow_eq_ite_of_differentiableOn {g : ℂ → ℂ} {z₀ : ℂ} {m : ℕ}
    {ε : ℝ} (hm : 0 < m) (hε0 : 0 < ε) (hε : ε < simplePoleRadius m z₀)
    (hg : DifferentiableOn ℂ g (Metric.closedBall z₀ ε)) :
    (∮ w in C(z₀, ε), g w / (1 - w ^ m)) =
      if z₀ ^ m = 1 then (-2 * (Real.pi : ℂ) * Complex.I / (m : ℂ)) * z₀ * g z₀ else 0 :=
  circleIntegral_div_one_sub_pow_eq_ite hm hε0 hε
    (hg.mono Metric.closure_ball_subset_closedBall).diffContOnCl

/-- Pure cyclotomic kernel circle integral `∮ w in C(z₀, ε), (1 - w ^ m)⁻¹`. -/
theorem circleIntegral_inv_one_sub_pow_eq_ite {z₀ : ℂ} {m : ℕ} {ε : ℝ} (hm : 0 < m)
    (hε0 : 0 < ε) (hε : ε < simplePoleRadius m z₀) :
    (∮ w in C(z₀, ε), (1 - w ^ m)⁻¹) =
      if z₀ ^ m = 1 then (-2 * (Real.pi : ℂ) * Complex.I / (m : ℂ)) * z₀ else 0 := by
  simpa only [one_div, mul_one] using
    circleIntegral_div_one_sub_pow_eq_ite hm hε0 hε (diffContOnCl_const (c := (1 : ℂ)))

/-- Factoring `g z₀` out of `∮ w in C(z₀, ε), g w / (1 - w ^ m)` within the isolating radius. -/
theorem circleIntegral_div_one_sub_pow_eq_mul_inv {g : ℂ → ℂ} {z₀ : ℂ} {m : ℕ} {ε : ℝ}
    (hm : 0 < m) (hε0 : 0 < ε) (hε : ε < simplePoleRadius m z₀)
    (hg : DiffContOnCl ℂ g (Metric.ball z₀ ε)) :
    (∮ w in C(z₀, ε), g w / (1 - w ^ m)) = g z₀ * ∮ w in C(z₀, ε), (1 - w ^ m)⁻¹ := by
  rw [circleIntegral_div_one_sub_pow_eq_ite hm hε0 hε hg,
    circleIntegral_inv_one_sub_pow_eq_ite hm hε0 hε]
  split_ifs <;> ring

/-- Univariate polynomial specialization of `circleIntegral_div_one_sub_pow_eq_ite`. -/
theorem circleIntegral_polynomial_eval_div_one_sub_pow_eq_ite (P : Polynomial ℂ) {z₀ : ℂ}
    {m : ℕ} {ε : ℝ} (hm : 0 < m) (hε0 : 0 < ε) (hε : ε < simplePoleRadius m z₀) :
    (∮ w in C(z₀, ε), P.eval w / (1 - w ^ m)) =
      if z₀ ^ m = 1 then (-2 * (Real.pi : ℂ) * Complex.I / (m : ℂ)) * z₀ * P.eval z₀ else 0 :=
  circleIntegral_div_one_sub_pow_eq_ite hm hε0 hε P.differentiable.diffContOnCl

end OneDimCircle

/-! ### Multivariate Torus Integrals (`TauCeti.torusIntegral`) -/

section MultivariateTorus

private lemma one_sub_pow_ne_zero_on_torus {d : ℕ} {t : Fin d → ℕ} {z : Fin d → ℂ}
    {R : Fin d → ℝ} (ht : ∀ k, 0 < t k) (hR0 : ∀ k, 0 < R k)
    (hR : ∀ k, R k < simplePoleRadius (t k) (z k)) (θ : Fin d → ℝ) (k : Fin d) :
    1 - torusMap z R θ k ^ t k ≠ 0 :=
  sub_ne_zero.2 (pow_ne_one_of_mem_sphere_lt_simplePoleRadius (ht k) (hR0 k) (hR k)
    (circleMap_mem_sphere (z k) (hR0 k).le (θ k))).symm

private lemma continuous_eval_mvPolynomial {d : ℕ} (P : MvPolynomial (Fin d) ℂ) :
    Continuous (fun u : Fin d → ℂ ↦ MvPolynomial.eval u P) := by
  simp_rw [MvPolynomial.eval_eq']
  exact continuous_finsetSum _ fun α _ ↦
    continuous_const.mul (continuous_finsetProd Finset.univ fun k _ ↦ (continuous_apply k).pow _)

/-- Integrability over `T(z, R)` of `(∏ k, (1 - u k ^ t k))⁻¹ • f u` for `f` continuous on the
closed polydisc `∏ k, closedBall (z k) (R k)` with `0 < R k < simplePoleRadius (t k) (z k)`. -/
theorem torusIntegrable_prod_one_sub_pow_inv_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {d : ℕ} {f : (Fin d → ℂ) → E} {t : Fin d → ℕ} {z : Fin d → ℂ}
    {R : Fin d → ℝ} (hc : ContinuousOn f (Set.univ.pi fun k ↦ Metric.closedBall (z k) (R k)))
    (ht : ∀ k, 0 < t k) (hR0 : ∀ k, 0 < R k) (hR : ∀ k, R k < simplePoleRadius (t k) (z k)) :
    TorusIntegrable (fun u ↦ (∏ k : Fin d, (1 - u k ^ t k))⁻¹ • f u) z R := by
  have hmap : Continuous (torusMap z R) :=
    continuous_pi fun k ↦ (continuous_circleMap (z k) (R k)).comp (continuous_apply k)
  refine Continuous.integrableOn_Icc (Continuous.smul (Continuous.inv₀ ?_ ?_) ?_)
  · exact continuous_finsetProd Finset.univ fun k _ ↦
      continuous_const.sub (((continuous_apply k).comp hmap).pow (t k))
  · exact fun θ ↦ Finset.prod_ne_zero_iff.2 fun k _ ↦ one_sub_pow_ne_zero_on_torus ht hR0 hR θ k
  · exact hc.comp_continuous hmap fun θ k _ ↦
      Metric.sphere_subset_closedBall (circleMap_mem_sphere (z k) (hR0 k).le (θ k))

/-- General Banach-valued polydisc simple-pole torus integral formula for functions continuous on
`∏ k, closedBall (z k) (R k)` and separately complex differentiable on `∏ k, ball (z k) (R k)`. -/
theorem torusIntegral_prod_one_sub_pow_inv_smul_eq_ite {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {d : ℕ} {f : (Fin d → ℂ) → E} {t : Fin d → ℕ}
    {z : Fin d → ℂ} {R : Fin d → ℝ}
    (hc : ContinuousOn f (Set.univ.pi fun k ↦ Metric.closedBall (z k) (R k)))
    (hd : ∀ u ∈ Set.univ.pi (fun k ↦ Metric.closedBall (z k) (R k)), ∀ k,
      u k ∈ Metric.ball (z k) (R k) →
        DifferentiableAt ℂ (fun x ↦ f (Function.update u k x)) (u k))
    (ht : ∀ k, 0 < t k) (hR0 : ∀ k, 0 < R k) (hR : ∀ k, R k < simplePoleRadius (t k) (z k)) :
    (∯ u in T(z, R), (∏ k : Fin d, (1 - u k ^ t k))⁻¹ • f u) =
      if ∀ k, z k ^ t k = 1 then
        (((-2 * (Real.pi : ℂ) * Complex.I) ^ d / ∏ k : Fin d, (t k : ℂ)) *
          ∏ k : Fin d, z k) • f z
      else 0 := by
  induction d with
  | zero => simp [torusIntegral_dim0]
  | succ d ih =>
    have hcons : ∀ x ∈ Metric.closedBall (z 0) (R 0),
        ∀ y ∈ Set.univ.pi (fun j : Fin d ↦ Metric.closedBall (z j.succ) (R j.succ)),
        (Fin.cons x y : Fin (d + 1) → ℂ) ∈
          Set.univ.pi fun k ↦ Metric.closedBall (z k) (R k) := fun x hx y hy k _ ↦
      Fin.cases (by simpa using hx) (fun j ↦ by simpa using hy j trivial) k
    have hinner : ∀ x ∈ Metric.sphere (z 0) (R 0),
        (∯ y in T(z ∘ Fin.succ, R ∘ Fin.succ),
          (∏ k : Fin (d + 1), (1 - (Fin.cons x y : Fin (d + 1) → ℂ) k ^ t k))⁻¹ •
            f (Fin.cons x y)) =
          (1 - x ^ t 0)⁻¹ •
            if ∀ j : Fin d, z j.succ ^ t j.succ = 1 then
              (((-2 * (Real.pi : ℂ) * Complex.I) ^ d / ∏ j : Fin d, (t j.succ : ℂ)) *
                ∏ j : Fin d, z j.succ) • f (Fin.cons x (Fin.tail z))
            else 0 := by
      intro x hx
      have hprod : ∀ y : Fin d → ℂ,
          (∏ k : Fin (d + 1), (1 - (Fin.cons x y : Fin (d + 1) → ℂ) k ^ t k))⁻¹ =
            (1 - x ^ t 0)⁻¹ * (∏ j : Fin d, (1 - y j ^ t j.succ))⁻¹ := fun y ↦ by
        rw [Fin.prod_univ_succ, Fin.cons_zero, mul_inv]; simp only [Fin.cons_succ]
      simp_rw [hprod, mul_smul ((1 - x ^ t 0)⁻¹), torusIntegral_smul]; congr 1
      refine ih (hc.comp (by fun_prop) fun y hy ↦
        hcons x (Metric.sphere_subset_closedBall hx) y hy) (fun y hy j hyj ↦ ?_)
        (fun j ↦ ht j.succ) (fun j ↦ hR0 j.succ) (fun j ↦ hR j.succ)
      simpa only [Fin.cons_update, Fin.cons_succ] using
        hd _ (hcons x (Metric.sphere_subset_closedBall hx) y hy) j.succ hyj
    rw [torusIntegral_succ (torusIntegrable_prod_one_sub_pow_inv_smul hc ht hR0 hR),
      circleIntegral.integral_congr (hR0 0).le hinner]
    by_cases htail : ∀ j : Fin d, z j.succ ^ t j.succ = 1
    · have hite : ∀ x : ℂ, (if ∀ j : Fin d, z j.succ ^ t j.succ = 1 then
          (((-2 * (Real.pi : ℂ) * Complex.I) ^ d / ∏ j : Fin d, (t j.succ : ℂ)) *
            ∏ j : Fin d, z j.succ) • f (Fin.cons x (Fin.tail z)) else 0) =
          (((-2 * (Real.pi : ℂ) * Complex.I) ^ d / ∏ j : Fin d, (t j.succ : ℂ)) *
            ∏ j : Fin d, z j.succ) • f (Fin.cons x (Fin.tail z)) := fun _ ↦ ite_eq_left htail
      simp_rw [hite, smul_comm ((1 - (_ : ℂ) ^ t 0)⁻¹)]; rw [circleIntegral.integral_smul]
      have hmem : ∀ x ∈ Metric.closedBall (z 0) (R 0),
          (Fin.cons x (Fin.tail z) : Fin (d + 1) → ℂ) ∈
            Set.univ.pi fun k ↦ Metric.closedBall (z k) (R k) :=
        fun x hx ↦ hcons x hx _ fun j _ ↦ Metric.mem_closedBall_self (hR0 j.succ).le
      have hslice_dc : DiffContOnCl ℂ (fun x ↦ f (Fin.cons x (Fin.tail z)))
          (Metric.ball (z 0) (R 0)) := by
        refine DiffContOnCl.mk_ball (fun x hx ↦ ?_) (hc.comp (by fun_prop) hmem)
        exact DifferentiableAt.differentiableWithinAt (by
          simpa only [Fin.update_cons_zero, Fin.cons_zero] using
            hd _ (hmem x (Metric.ball_subset_closedBall hx)) 0 hx)
      rw [circleIntegral_one_sub_pow_inv_smul_eq_ite (ht 0) (hR0 0) (hR 0) hslice_dc]
      by_cases hz0 : z 0 ^ t 0 = 1
      · have hall : ∀ k : Fin (d + 1), z k ^ t k = 1 := Fin.forall_fin_succ.2 ⟨hz0, htail⟩
        simp only [ite_eq_left hz0, ite_eq_left hall, smul_smul, Fin.cons_self_tail]
        congr 1; rw [pow_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
        field_simp [Nat.cast_ne_zero.mpr (ht 0).ne',
          Finset.prod_ne_zero_iff.2 fun j _ ↦ Nat.cast_ne_zero.mpr (ht j.succ).ne']
      · have hnot : ¬ ∀ k : Fin (d + 1), z k ^ t k = 1 := fun h ↦ hz0 (h 0)
        simp [hz0, hnot]
    · have hnot : ¬ ∀ k : Fin (d + 1), z k ^ t k = 1 := fun h ↦ htail fun j ↦ h j.succ
      simp [htail, hnot, circleIntegral]

/-- `DifferentiableOn` specialization of `torusIntegral_prod_one_sub_pow_inv_smul_eq_ite`. -/
theorem torusIntegral_prod_one_sub_pow_inv_smul_eq_ite_of_differentiableOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {d : ℕ} {f : (Fin d → ℂ) → E}
    {t : Fin d → ℕ} {z : Fin d → ℂ} {R : Fin d → ℝ}
    (hd : DifferentiableOn ℂ f (Set.univ.pi fun k ↦ Metric.closedBall (z k) (R k)))
    (ht : ∀ k, 0 < t k) (hR0 : ∀ k, 0 < R k) (hR : ∀ k, R k < simplePoleRadius (t k) (z k)) :
    (∯ u in T(z, R), (∏ k : Fin d, (1 - u k ^ t k))⁻¹ • f u) =
      if ∀ k, z k ^ t k = 1 then
        (((-2 * (Real.pi : ℂ) * Complex.I) ^ d / ∏ k : Fin d, (t k : ℂ)) *
          ∏ k : Fin d, z k) • f z
      else 0 := by
  refine torusIntegral_prod_one_sub_pow_inv_smul_eq_ite hd.continuousOn (fun u hu k huk ↦ ?_)
    ht hR0 hR
  exact ((hd u hu).comp_update k (t := Metric.closedBall (z k) (R k)) fun x hx ↦
    (Set.update_mem_pi_iff_of_mem hu).2 fun _ ↦ hx).differentiableAt
    (Metric.closedBall_mem_nhds_of_mem huk)

/-- Torus integrability of `∏ k, u k ^ α k / (1 - u k ^ t k)` over `T(z, R)`. -/
theorem torusIntegrable_prod_pow_div_one_sub_pow {d : ℕ} (α t : Fin d → ℕ) {z : Fin d → ℂ}
    {R : Fin d → ℝ} (ht : ∀ k, 0 < t k) (hR0 : ∀ k, 0 < R k)
    (hR : ∀ k, R k < simplePoleRadius (t k) (z k)) :
    TorusIntegrable (fun u ↦ ∏ k : Fin d, u k ^ α k / (1 - u k ^ t k)) z R := by
  rw [show (fun u : Fin d → ℂ ↦ ∏ k : Fin d, u k ^ α k / (1 - u k ^ t k)) =
      fun u ↦ (∏ k : Fin d, (1 - u k ^ t k))⁻¹ • ∏ k : Fin d, u k ^ α k by
    ext u; rw [smul_eq_mul, Finset.prod_div_distrib, div_eq_inv_mul]]
  exact torusIntegrable_prod_one_sub_pow_inv_smul (Continuous.continuousOn
    (continuous_finsetProd Finset.univ fun k _ ↦ (continuous_apply k).pow (α k))) ht hR0 hR

/-- Torus integrability of `MvPolynomial.eval u P / ∏ k, (1 - u k ^ t k)` over `T(z, fun _ ↦ ε)`. -/
theorem torusIntegrable_eval_mvPolynomial_div_one_sub_pow {d : ℕ}
    (P : MvPolynomial (Fin d) ℂ) {t : Fin d → ℕ} {z : Fin d → ℂ} {ε : ℝ}
    (ht : ∀ k, 0 < t k) (hε0 : 0 < ε) (hε : ε < polySimplePoleRadius t z) :
    TorusIntegrable (fun u ↦ MvPolynomial.eval u P / ∏ k : Fin d, (1 - u k ^ t k))
      z (fun _ ↦ ε) := by
  rw [show (fun u : Fin d → ℂ ↦ MvPolynomial.eval u P / ∏ k : Fin d, (1 - u k ^ t k)) =
      fun u ↦ (∏ k : Fin d, (1 - u k ^ t k))⁻¹ • MvPolynomial.eval u P by
    ext u; rw [smul_eq_mul, div_eq_inv_mul]]
  exact torusIntegrable_prod_one_sub_pow_inv_smul (continuous_eval_mvPolynomial P).continuousOn
    ht (fun _ ↦ hε0) fun k ↦ hε.trans_le (polySimplePoleRadius_le t z k)

/-- Factorization of `∯ u in T(z, fun _ ↦ ε), MvPolynomial.eval u P / ∏ k, (1 - u k ^ t k)`
via `TauCeti.torusIntegral_finsetSum` and `TauCeti.torusIntegral_prod`. -/
theorem torusIntegral_eval_mvPolynomial_div_one_sub_pow_eq_prod {d : ℕ}
    (P : MvPolynomial (Fin d) ℂ) {t : Fin d → ℕ} {z : Fin d → ℂ} {ε : ℝ}
    (ht : ∀ k, 0 < t k) (hε0 : 0 < ε) (hε : ε < polySimplePoleRadius t z) :
    (∯ u in T(z, fun _ ↦ ε), MvPolynomial.eval u P / ∏ k : Fin d, (1 - u k ^ t k)) =
      ∑ α ∈ P.support, P.coeff α * ∏ k : Fin d, ∮ u in C(z k, ε), u ^ α k / (1 - u ^ t k) := by
  have hfun : (fun u : Fin d → ℂ ↦ MvPolynomial.eval u P / ∏ k : Fin d, (1 - u k ^ t k)) =
      fun u ↦ ∑ α ∈ P.support, P.coeff α * ∏ k : Fin d, u k ^ (α k) / (1 - u k ^ t k) := by
    ext u; rw [MvPolynomial.eval_eq', Finset.sum_div]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [mul_div_assoc, Finset.prod_div_distrib]
  have hint : ∀ α ∈ P.support, TorusIntegrable
      (fun u : Fin d → ℂ ↦ P.coeff α * ∏ k : Fin d, u k ^ (α k) / (1 - u k ^ t k))
      z (fun _ ↦ ε) := fun α _ ↦
    Integrable.const_mul (torusIntegrable_prod_pow_div_one_sub_pow (fun k ↦ α k) t ht
      (fun _ ↦ hε0) (fun k ↦ hε.trans_le (polySimplePoleRadius_le t z k))) (P.coeff α)
  rw [hfun, TauCeti.torusIntegral_finsetSum P.support hint]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [torusIntegral_const_mul]
  congr 1; exact TauCeti.torusIntegral_prod (fun k u ↦ u ^ α k / (1 - u ^ t k)) z (fun _ ↦ ε)

/-- Factoring `MvPolynomial.eval z P` out of the polycircle simple-pole torus integral. -/
theorem torusIntegral_eval_mvPolynomial_div_one_sub_pow_eq_eval_mul_prod {d : ℕ}
    (P : MvPolynomial (Fin d) ℂ) {t : Fin d → ℕ} {z : Fin d → ℂ} {ε : ℝ}
    (ht : ∀ k, 0 < t k) (hε0 : 0 < ε) (hε : ε < polySimplePoleRadius t z) :
    (∯ u in T(z, fun _ ↦ ε), MvPolynomial.eval u P / ∏ k : Fin d, (1 - u k ^ t k)) =
      MvPolynomial.eval z P * ∏ k : Fin d, ∮ u in C(z k, ε), (1 - u ^ t k)⁻¹ := by
  rw [torusIntegral_eval_mvPolynomial_div_one_sub_pow_eq_prod P ht hε0 hε]
  have h1d : ∀ (b : ℕ) (k : Fin d), (∮ u in C(z k, ε), u ^ b / (1 - u ^ t k)) =
      z k ^ b * ∮ u in C(z k, ε), (1 - u ^ t k)⁻¹ := fun b k ↦
    circleIntegral_div_one_sub_pow_eq_mul_inv (ht k) hε0
      (hε.trans_le (polySimplePoleRadius_le t z k)) (differentiable_pow b).diffContOnCl
  simp_rw [h1d, Finset.prod_mul_distrib, ← mul_assoc]
  rw [← Finset.sum_mul, ← MvPolynomial.eval_eq']

/-- Vanishing of the `MvPolynomial` polycircle simple-pole torus integral when some coordinate
`z k` fails `(z k) ^ (t k) = 1`. -/
theorem torusIntegral_eval_mvPolynomial_div_one_sub_pow_eq_zero_of_not_forall_pow_eq_one {d : ℕ}
    (P : MvPolynomial (Fin d) ℂ) {t : Fin d → ℕ} {z : Fin d → ℂ} {ε : ℝ}
    (ht : ∀ k, 0 < t k) (hε0 : 0 < ε) (hε : ε < polySimplePoleRadius t z)
    (hz : ¬ ∀ k, z k ^ t k = 1) :
    (∯ u in T(z, fun _ ↦ ε), MvPolynomial.eval u P / ∏ k : Fin d, (1 - u k ^ t k)) = 0 := by
  rw [torusIntegral_eval_mvPolynomial_div_one_sub_pow_eq_eval_mul_prod P ht hε0 hε]
  push Not at hz; obtain ⟨k, hk⟩ := hz
  rw [Finset.prod_eq_zero (Finset.mem_univ k) (by
    rw [circleIntegral_inv_one_sub_pow_eq_ite (ht k) hε0
      (hε.trans_le (polySimplePoleRadius_le t z k)), ite_eq_right hk]), mul_zero]

/-- Closed-form evaluation of the `MvPolynomial` polycircle simple-pole torus integral when
`∀ k, (z k) ^ (t k) = 1`. -/
theorem torusIntegral_eval_mvPolynomial_div_one_sub_pow_of_forall_pow_eq_one {d : ℕ}
    (P : MvPolynomial (Fin d) ℂ) {t : Fin d → ℕ} {z : Fin d → ℂ} {ε : ℝ}
    (ht : ∀ k, 0 < t k) (hε0 : 0 < ε) (hε : ε < polySimplePoleRadius t z)
    (hz : ∀ k, z k ^ t k = 1) :
    (∯ u in T(z, fun _ ↦ ε), MvPolynomial.eval u P / ∏ k : Fin d, (1 - u k ^ t k)) =
      ((-2 * (Real.pi : ℂ) * Complex.I) ^ d / ∏ k : Fin d, (t k : ℂ)) *
        (∏ k : Fin d, z k) * MvPolynomial.eval z P := by
  rw [torusIntegral_eval_mvPolynomial_div_one_sub_pow_eq_eval_mul_prod P ht hε0 hε]
  have h1d : ∀ k : Fin d, (∮ u in C(z k, ε), (1 - u ^ t k)⁻¹) =
      ((-2 * (Real.pi : ℂ) * Complex.I) / (t k : ℂ)) * z k := fun k ↦ by
    rw [circleIntegral_inv_one_sub_pow_eq_ite (ht k) hε0
      (hε.trans_le (polySimplePoleRadius_le t z k)), ite_eq_left (hz k)]
  simp_rw [h1d, Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_fin]; ring

/-- Unified evaluation formula for `∯ u in T(z, fun _ ↦ ε), MvPolynomial.eval u P /
∏ k, (1 - u k ^ t k)` when `0 < ε < polySimplePoleRadius t z`. -/
theorem torusIntegral_eval_mvPolynomial_div_one_sub_pow_eq_ite {d : ℕ}
    (P : MvPolynomial (Fin d) ℂ) {t : Fin d → ℕ} {z : Fin d → ℂ} {ε : ℝ}
    (ht : ∀ k, 0 < t k) (hε0 : 0 < ε) (hε : ε < polySimplePoleRadius t z) :
    (∯ u in T(z, fun _ ↦ ε), MvPolynomial.eval u P / ∏ k : Fin d, (1 - u k ^ t k)) =
      if ∀ k, z k ^ t k = 1 then
        ((-2 * (Real.pi : ℂ) * Complex.I) ^ d / ∏ k : Fin d, (t k : ℂ)) *
          (∏ k : Fin d, z k) * MvPolynomial.eval z P
      else 0 := by
  by_cases hz : ∀ k, z k ^ t k = 1
  · rw [ite_eq_left hz]
    exact torusIntegral_eval_mvPolynomial_div_one_sub_pow_of_forall_pow_eq_one P ht hε0 hε hz
  · rw [ite_eq_right hz]
    exact torusIntegral_eval_mvPolynomial_div_one_sub_pow_eq_zero_of_not_forall_pow_eq_one
      P ht hε0 hε hz

end MultivariateTorus

/-! ### Non-Vacuity and Radius-Sharpness Witnesses -/

section Witnesses

/-- Non-triviality of `simplePoleRadius`: near `1` (`z = 1 / 2`), `simplePoleRadius 1 z < 1`. -/
theorem simplePoleRadius_half_lt_one : simplePoleRadius 1 (1 / 2 : ℂ) < 1 := by
  have hle : simplePoleRadius 1 (1 / 2 : ℂ) ≤ dist (1 : ℂ) (1 / 2 : ℂ) :=
    simplePoleRadius_le_dist_of_pow_eq_one one_pos (pow_one 1) (by norm_num)
  have hd : dist (1 : ℂ) (1 / 2 : ℂ) = 1 / 2 := by
    rw [dist_eq_norm, show (1 : ℂ) - 1 / 2 = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real]
    norm_num
  linarith

/-- Below `simplePoleRadius 1 0 = 1`, the circle integral of `(1 - u)⁻¹` around `0` vanishes. -/
theorem circleIntegral_inv_one_sub_id_zero_half_eq_zero :
    (∮ u in C(0, (1 / 2 : ℝ)), (1 - u)⁻¹) = 0 := by
  have hlt : (1 / 2 : ℝ) < simplePoleRadius 1 0 := by
    rw [simplePoleRadius_def]; split_ifs with h
    · refine lt_min (by norm_num) ((Finset.lt_inf'_iff h).2 fun w hw ↦ ?_)
      have hw1 : w = 1 := by
        simpa [Polynomial.mem_nthRootsFinset] using (Finset.mem_erase.mp hw).2
      simp [hw1]; norm_num
    · norm_num
  simpa using circleIntegral_inv_one_sub_pow_eq_ite (z₀ := (0 : ℂ)) (m := 1) (ε := 1 / 2)
    one_pos (by norm_num) hlt

/-- Radius-sharpness witness: for `ε = 2 > simplePoleRadius 1 0`, `∮ u in C(0, 2), (1 - u)⁻¹`
is nonzero because the pole at `1` lies inside the circle. -/
theorem circleIntegral_inv_one_sub_id_zero_two_ne_zero :
    (∮ u in C(0, (2 : ℝ)), (1 - u)⁻¹) ≠ 0 := by
  have heq : (∮ u in C(0, (2 : ℝ)), (1 - u)⁻¹) = -∮ u in C(0, (2 : ℝ)), (u - 1)⁻¹ := by
    have hrew : (fun u : ℂ ↦ (1 - u)⁻¹) = fun u ↦ (-1 : ℂ) * (u - 1)⁻¹ := by
      ext u; rw [← neg_sub u 1, inv_neg]; ring
    rw [hrew, circleIntegral.integral_const_mul]; ring
  rw [heq, circleIntegral.integral_sub_inv_of_mem_ball (by
    rw [Metric.mem_ball, dist_zero_right, norm_one]; norm_num)]
  simp [Real.pi_ne_zero, Complex.I_ne_zero]

/-- Two-variable non-vacuity witness at roots of unity: for `t = ![2, 3]`,
`P = X 0 + C 2 * X 1`, and `z = ![1, 1]`, the polycircle integral evaluates to `-2π²`. -/
theorem torusIntegral_witness_two_vars_at_ones {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε < polySimplePoleRadius ![2, 3] ![1, 1]) :
    (∯ u in T((![1, 1] : Fin 2 → ℂ), fun _ ↦ ε),
      MvPolynomial.eval u (MvPolynomial.X 0 + MvPolynomial.C 2 * MvPolynomial.X 1) /
        ∏ k : Fin 2, (1 - u k ^ (![2, 3] k))) = -2 * (Real.pi : ℂ) ^ 2 := by
  rw [torusIntegral_eval_mvPolynomial_div_one_sub_pow_of_forall_pow_eq_one _
    (fun k ↦ by fin_cases k <;> decide) hε0 hε
    (fun k ↦ by fin_cases k <;> simp)]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat,
    map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
  ring_nf; rw [Complex.I_sq]; ring

/-- Nonvanishing of `torusIntegral_witness_two_vars_at_ones`. -/
theorem torusIntegral_witness_two_vars_at_ones_ne_zero {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε < polySimplePoleRadius ![2, 3] ![1, 1]) :
    (∯ u in T((![1, 1] : Fin 2 → ℂ), fun _ ↦ ε),
      MvPolynomial.eval u (MvPolynomial.X 0 + MvPolynomial.C 2 * MvPolynomial.X 1) /
        ∏ k : Fin 2, (1 - u k ^ (![2, 3] k))) ≠ 0 := by
  rw [torusIntegral_witness_two_vars_at_ones hε0 hε]; simp [Real.pi_ne_zero]

/-- Mixed-coordinate vanishing witness at `z = ![1, 0]`. -/
theorem torusIntegral_witness_two_vars_at_one_zero {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε < polySimplePoleRadius ![2, 3] ![1, 0]) :
    (∯ u in T((![1, 0] : Fin 2 → ℂ), fun _ ↦ ε),
      MvPolynomial.eval u (MvPolynomial.X 0 + MvPolynomial.C 2 * MvPolynomial.X 1) /
        ∏ k : Fin 2, (1 - u k ^ (![2, 3] k))) = 0 :=
  torusIntegral_eval_mvPolynomial_div_one_sub_pow_eq_zero_of_not_forall_pow_eq_one
    _ (fun k ↦ by fin_cases k <;> decide) hε0 hε fun hz ↦ by simpa using hz 1

/-- Origin vanishing witness at `z = 0`. -/
theorem torusIntegral_witness_two_vars_at_zero {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε < polySimplePoleRadius ![2, 3] 0) :
    (∯ u in T((0 : Fin 2 → ℂ), fun _ ↦ ε),
      MvPolynomial.eval u (MvPolynomial.X 0 + MvPolynomial.C 2 * MvPolynomial.X 1) /
        ∏ k : Fin 2, (1 - u k ^ (![2, 3] k))) = 0 :=
  torusIntegral_eval_mvPolynomial_div_one_sub_pow_eq_zero_of_not_forall_pow_eq_one
    _ (fun k ↦ by fin_cases k <;> decide) hε0 hε fun hz ↦ by simpa using hz 0

end Witnesses

end TauCeti.Contour

end
