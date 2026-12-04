module

public import Mathlib.RingTheory.Polynomial.Wronskian
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Reverse

/-!
# Rational Self-Maps on the Projective Line: Degree, Chart Derivatives, and Multipliers

This module develops non-constant rational self-maps `φ = P / Q : ℙ¹(K) → ℙ¹(K)` over a field `K`
using `OnePoint K` and `OnePoint.instMulActionPGL` from `Mathlib`/`TauCeti`,
`Polynomial.wronskian`, and `Polynomial.reflect`, proved under standard Lean axioms:

- `PaperLib.Dynamics.RationalSelfMap` and `evalOnePoint` / `evalProjective`, intertwined by
  `OnePoint.equivProjectivization`.
- `PaperLib.Dynamics.rationalDegree_comp_eq_mul` and
  `PaperLib.Dynamics.RationalSelfMap.comp_evalOnePoint` via `PaperLib.Dynamics.homSubst`.
- `PaperLib.Dynamics.RationalSelfMap.chartDeriv` and
  `PaperLib.Dynamics.RationalSelfMap.chartDeriv_comp`: two-chart Wronskian derivative satisfying
  the global chain rule everywhere on `OnePoint K`.
- `PaperLib.Dynamics.periodicMultiplier_conjugacyInvariant` and
  `PaperLib.Dynamics.RationalSelfMap.periodicMultiplier_pglInvariant`: `GL₂(K)` and `PGL₂(K)`
  invariance of periodic cycle multipliers on `OnePoint K`.

## Main declarations

- `PaperLib.Dynamics.RationalSelfMap`, `PaperLib.Dynamics.homEval`, `PaperLib.Dynamics.homSubst`,
  `PaperLib.Dynamics.rationalDegree_comp_eq_mul`,
  `PaperLib.Dynamics.RationalSelfMap.comp_evalOnePoint`, `PaperLib.Dynamics.RationalSelfMap.id`,
  `PaperLib.Dynamics.RationalSelfMap.inv`, `PaperLib.Dynamics.RationalSelfMap.ofGL`,
  `PaperLib.Dynamics.RationalSelfMap.iterate`
- `PaperLib.Dynamics.wronskian_reflect_eq`, `PaperLib.Dynamics.wronskian_homSubst_eq`,
  `PaperLib.Dynamics.RationalSelfMap.wronskianPoly`,
  `PaperLib.Dynamics.RationalSelfMap.wronskianPoly_coeff_top`,
  `PaperLib.Dynamics.RationalSelfMap.chartDeriv`,
  `PaperLib.Dynamics.RationalSelfMap.chartDeriv_comp`
- `PaperLib.Dynamics.RationalSelfMap.cycleMultiplier`,
  `PaperLib.Dynamics.RationalSelfMap.cycleMultiplier_eq_chartDeriv_iterate`,
  `PaperLib.Dynamics.RationalSelfMap.cycleMultiplier_evalOnePoint`,
  `PaperLib.Dynamics.periodicMultiplier_conjugacyInvariant`,
  `PaperLib.Dynamics.RationalSelfMap.periodicMultiplier_pglInvariant`

## References

* A. F. Beardon, *Iteration of Rational Functions: Complex Analytic Dynamical Systems*,
  Graduate Texts in Mathematics 132, Springer-Verlag, New York, 1991,
  `doi:10.1007/978-1-4612-4422-6`, ISBN 978-0-387-97589-4.
* J. Milnor, *Dynamics in One Complex Variable*, 3rd ed., Annals of Mathematics Studies 160,
  Princeton University Press, 2006, ISBN 978-0-691-12488-9.
* J. H. Silverman, *The Arithmetic of Dynamical Systems*, Springer, New York, 2007,
  `doi:10.1007/978-0-387-69904-2`.
* L. Carleson and T. W. Gamelin, *Complex Dynamics*, Universitext, Springer-Verlag, New York,
  1993, `doi:10.1007/978-1-4612-4364-9`, ISBN 978-0-387-97942-7.
-/

public section

namespace PaperLib.Dynamics

open Polynomial Finset OnePoint
open scoped MatrixGroups LinearAlgebra.Projectivization

noncomputable section

/-! ### Section 1: Rational Self-Maps and Projective Evaluation on `OnePoint K` -/

/-- A non-constant rational self-map `P / Q` on `ℙ¹(K)` represented by coprime polynomials
with positive maximum degree. -/
@[ext]
structure RationalSelfMap (K : Type*) [Field K] where
  /-- The numerator polynomial. -/
  num : Polynomial K
  /-- The denominator polynomial. -/
  den : Polynomial K
  /-- Coprimality of numerator and denominator in `K[X]`. -/
  coprime : IsCoprime num den
  /-- Non-constancy condition `max deg(num) deg(den) > 0`. -/
  degree_pos : 0 < max num.natDegree den.natDegree

section Section1

variable {K : Type*} [Field K]

/-- The algebraic degree `max deg(P) deg(Q)` of a rational self-map `φ = P / Q`. -/
def RationalSelfMap.deg (φ : RationalSelfMap K) : ℕ := max φ.num.natDegree φ.den.natDegree

/-- Definitional equation for `RationalSelfMap.deg`. -/
theorem RationalSelfMap.deg_def (φ : RationalSelfMap K) :
    φ.deg = max φ.num.natDegree φ.den.natDegree := by unfold RationalSelfMap.deg; rfl

/-- Every rational self-map has positive degree. -/
theorem RationalSelfMap.deg_pos (φ : RationalSelfMap K) : 0 < φ.deg := φ.degree_pos

/-- The numerator degree is bounded by `φ.deg`. -/
theorem RationalSelfMap.num_natDegree_le (φ : RationalSelfMap K) :
    φ.num.natDegree ≤ φ.deg := le_max_left _ _

/-- The denominator degree is bounded by `φ.deg`. -/
theorem RationalSelfMap.den_natDegree_le (φ : RationalSelfMap K) :
    φ.den.natDegree ≤ φ.deg := le_max_right _ _

/-- Coprimality prevents `φ.num` and `φ.den` from vanishing simultaneously at any `z : K`. -/
theorem RationalSelfMap.not_eval_eq_zero (φ : RationalSelfMap K) (z : K) :
    ¬ (φ.num.eval z = 0 ∧ φ.den.eval z = 0) := by
  rintro ⟨h1, h2⟩; rcases φ.coprime with ⟨a, b, hab⟩
  have hev := congrArg (Polynomial.eval z) hab
  simp only [eval_add, eval_mul, eval_one, h1, h2, mul_zero, add_zero] at hev
  exact one_ne_zero hev.symm

/-- The degree-`φ.deg` coefficients of `φ.num` and `φ.den` cannot both vanish. -/
theorem RationalSelfMap.not_coeff_deg_eq_zero (φ : RationalSelfMap K) :
    ¬ (φ.num.coeff φ.deg = 0 ∧ φ.den.coeff φ.deg = 0) := by
  rintro ⟨h1, h2⟩; have hpos := φ.deg_pos; rw [RationalSelfMap.deg_def] at hpos
  rcases le_total φ.num.natDegree φ.den.natDegree with hle | hle
  · have hne : φ.den ≠ 0 := fun h0 ↦ by simp [h0] at hpos hle; omega
    rw [RationalSelfMap.deg_def, max_eq_right hle] at h2; exact leadingCoeff_ne_zero.mpr hne h2
  · have hne : φ.num ≠ 0 := fun h0 ↦ by simp [h0] at hpos hle; omega
    rw [RationalSelfMap.deg_def, max_eq_left hle] at h1; exact leadingCoeff_ne_zero.mpr hne h1

/-- Finite evaluation `P(z) / Q(z)` of a rational self-map on `K` (totalized to `0` at poles). -/
def RationalSelfMap.evalFinite (φ : RationalSelfMap K) (z : K) : K :=
  φ.num.eval z / φ.den.eval z

/-- Definitional formula for `RationalSelfMap.evalFinite`. -/
@[simp] theorem RationalSelfMap.evalFinite_apply (φ : RationalSelfMap K) (z : K) :
    φ.evalFinite z = φ.num.eval z / φ.den.eval z := by unfold RationalSelfMap.evalFinite; rfl

/-- Canonical evaluation of `φ : RationalSelfMap K` on `OnePoint K ≃ ℙ¹(K)`. -/
def RationalSelfMap.evalOnePoint (φ : RationalSelfMap K) (z : OnePoint K) : OnePoint K :=
  let _ := Classical.propDecidable
  OnePoint.rec (C := fun _ ↦ OnePoint K)
    (if φ.den.coeff φ.deg = 0 then ∞
     else ((φ.num.coeff φ.deg / φ.den.coeff φ.deg : K) : OnePoint K))
    (fun x ↦ if φ.den.eval x = 0 then ∞
             else ((φ.num.eval x / φ.den.eval x : K) : OnePoint K)) z

/-- Value of `RationalSelfMap.evalOnePoint` at a finite point `(z : K)`. -/
@[simp] theorem RationalSelfMap.evalOnePoint_coe (φ : RationalSelfMap K) (z : K) :
    φ.evalOnePoint (z : OnePoint K) =
      let _ := Classical.propDecidable
      if φ.den.eval z = 0 then ∞ else ((φ.num.eval z / φ.den.eval z : K) : OnePoint K) := by
  unfold RationalSelfMap.evalOnePoint; rfl

/-- Value of `RationalSelfMap.evalOnePoint` at `∞`. -/
@[simp] theorem RationalSelfMap.evalOnePoint_infty (φ : RationalSelfMap K) :
    φ.evalOnePoint ∞ =
      let _ := Classical.propDecidable
      if φ.den.coeff φ.deg = 0 then ∞
      else ((φ.num.coeff φ.deg / φ.den.coeff φ.deg : K) : OnePoint K) := by
  unfold RationalSelfMap.evalOnePoint; rfl

/-- Value of `RationalSelfMap.evalOnePoint` at a non-pole finite point. -/
theorem RationalSelfMap.evalOnePoint_coe_of_ne (φ : RationalSelfMap K) {z : K}
    (hz : φ.den.eval z ≠ 0) :
    φ.evalOnePoint (z : OnePoint K) = ((φ.num.eval z / φ.den.eval z : K) : OnePoint K) := by
  rw [RationalSelfMap.evalOnePoint_coe]; split_ifs <;> [contradiction; rfl]

/-- Value of `RationalSelfMap.evalOnePoint` at a finite pole equals `∞`. -/
theorem RationalSelfMap.evalOnePoint_coe_of_eq (φ : RationalSelfMap K) {z : K}
    (hz : φ.den.eval z = 0) : φ.evalOnePoint (z : OnePoint K) = ∞ := by
  rw [RationalSelfMap.evalOnePoint_coe]; split_ifs; rfl

/-- Value of `RationalSelfMap.evalOnePoint` at `∞` when `φ.den.coeff φ.deg ≠ 0`. -/
theorem RationalSelfMap.evalOnePoint_infty_of_ne (φ : RationalSelfMap K)
    (hz : φ.den.coeff φ.deg ≠ 0) :
    φ.evalOnePoint ∞ = ((φ.num.coeff φ.deg / φ.den.coeff φ.deg : K) : OnePoint K) := by
  rw [RationalSelfMap.evalOnePoint_infty]; split_ifs <;> [contradiction; rfl]

/-- Value of `RationalSelfMap.evalOnePoint` at `∞` when `φ.den.coeff φ.deg = 0`. -/
theorem RationalSelfMap.evalOnePoint_infty_of_eq (φ : RationalSelfMap K)
    (hz : φ.den.coeff φ.deg = 0) : φ.evalOnePoint ∞ = ∞ := by
  rw [RationalSelfMap.evalOnePoint_infty]; split_ifs; rfl

/-- Degree-`d` homogeneous evaluation `∑ i ≤ d, f_i u^i v^{d - i}` of a polynomial `f`. -/
def homEval {R : Type*} [Semiring R] (d : ℕ) (f : Polynomial R) (u v : R) : R :=
  ∑ i ∈ Finset.range (d + 1), f.coeff i * u ^ i * v ^ (d - i)

/-- Definitional formula for `PaperLib.Dynamics.homEval`. -/
@[simp] theorem homEval_apply {R : Type*} [Semiring R] (d : ℕ) (f : Polynomial R) (u v : R) :
    homEval d f u v = ∑ i ∈ Finset.range (d + 1), f.coeff i * u ^ i * v ^ (d - i) := by
  unfold homEval; rfl

/-- Homogeneity of `homEval`: scaling `(u, v)` by `t` scales `homEval d f u v` by `t ^ d`. -/
theorem homEval_smul {R : Type*} [CommRing R] (d : ℕ) (f : Polynomial R) (t u v : R) :
    homEval d f (t * u) (t * v) = t ^ d * homEval d f u v := by
  simp only [homEval_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hpow : t ^ i * t ^ (d - i) = t ^ d := by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  rw [mul_pow, mul_pow, ← hpow]; ring

private theorem homEval_one_zero {R : Type*} [CommRing R] (d : ℕ) (f : Polynomial R) :
    homEval d f 1 0 = f.coeff d := by
  rw [homEval_apply, Finset.sum_eq_single d] <;> simp +contextual
    [fun i (hi : i < d + 1) (hne : i ≠ d) ↦ Nat.sub_ne_zero_of_lt (lt_of_le_of_ne (by omega) hne)]

private theorem homEval_u_zero {R : Type*} [CommRing R] (d : ℕ) (f : Polynomial R) (u : R) :
    homEval d f u 0 = u ^ d * f.coeff d := by
  have h := homEval_smul d f u 1 0; rwa [mul_one, mul_zero, homEval_one_zero] at h

private theorem homEval_eq_mul_eval {F : Type*} [Field F] {d : ℕ} {f : Polynomial F}
    (hd : f.natDegree ≤ d) (u : F) {v : F} (hv : v ≠ 0) :
    homEval d f u v = v ^ d * f.eval (u / v) := by
  rw [homEval_apply, eval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hpow : v ^ d = v ^ i * v ^ (d - i) := by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  rw [div_pow, hpow]; field_simp

/-- Non-simultaneous vanishing of homogeneous evaluations of numerator and denominator. -/
theorem homEval_pair_ne_zero {F : Type*} [Field F] (φ : RationalSelfMap F) (u v : F)
    (huv : ¬ (u = 0 ∧ v = 0)) :
    ¬ (homEval φ.deg φ.num u v = 0 ∧ homEval φ.deg φ.den u v = 0) := by
  rintro ⟨h1, h2⟩; have hpos := Nat.ne_of_gt φ.deg_pos
  by_cases hv : v = 0
  · subst hv; have hu : u ≠ 0 := fun h ↦ huv ⟨h, rfl⟩
    simp only [homEval_u_zero, mul_eq_zero, pow_eq_zero_iff hpos, hu, false_or] at h1 h2
    exact φ.not_coeff_deg_eq_zero ⟨h1, h2⟩
  · simp only [homEval_eq_mul_eval φ.num_natDegree_le u hv,
      homEval_eq_mul_eval φ.den_natDegree_le u hv, mul_eq_zero, pow_eq_zero_iff hpos,
      hv, false_or] at h1 h2
    exact φ.not_eval_eq_zero (u / v) ⟨h1, h2⟩

/-- Projective evaluation of `φ : RationalSelfMap K` on `ℙ K (Fin 2 → K)`. -/
def RationalSelfMap.evalProjective (φ : RationalSelfMap K) : ℙ K (Fin 2 → K) → ℙ K (Fin 2 → K) :=
  Projectivization.lift
    (fun v : {w : Fin 2 → K // w ≠ 0} ↦ Projectivization.mk K
      ![homEval φ.deg φ.num (v.1 0) (v.1 1), homEval φ.deg φ.den (v.1 0) (v.1 1)]
      (fun h ↦ homEval_pair_ne_zero φ (v.1 0) (v.1 1)
        (fun ⟨h0, h1⟩ ↦ v.2 (funext fun i ↦ by fin_cases i <;> assumption))
        ⟨congrFun h 0, congrFun h 1⟩))
    (by
      rintro ⟨-, _⟩ ⟨w, hw⟩ t rfl
      rw [Projectivization.mk_eq_mk_iff']; refine ⟨t ^ φ.deg, funext fun i ↦ ?_⟩
      fin_cases i <;> exact (homEval_smul φ.deg _ t (w 0) (w 1)).symm)

/-- Action of `RationalSelfMap.evalProjective` on homogeneous representatives. -/
@[simp] theorem RationalSelfMap.evalProjective_mk (φ : RationalSelfMap K)
    (v : Fin 2 → K) (hv : v ≠ 0) :
    φ.evalProjective (Projectivization.mk K v hv) =
      Projectivization.mk K
        ![homEval φ.deg φ.num (v 0) (v 1), homEval φ.deg φ.den (v 0) (v 1)]
        (fun h ↦ homEval_pair_ne_zero φ (v 0) (v 1)
          (fun ⟨h0, h1⟩ ↦ hv (funext fun i ↦ by fin_cases i <;> assumption))
          ⟨congrFun h 0, congrFun h 1⟩) := by unfold RationalSelfMap.evalProjective; rfl

private theorem proj_mk_eq_infty {F : Type*} [Field F] {a b : F} (hb : b = 0)
    (h1 : ![a, b] ≠ 0) (h2 : ![1, 0] ≠ 0) :
    Projectivization.mk F ![a, b] h1 = Projectivization.mk F ![1, 0] h2 := by
  rw [Projectivization.mk_eq_mk_iff']; refine ⟨a, funext fun i ↦ ?_⟩
  fin_cases i <;> [exact mul_one a; exact (mul_zero a).trans hb.symm]

private theorem proj_mk_eq_coe {F : Type*} [Field F] {a b c : F} (hb : b ≠ 0) (hc : a / b = c)
    (h1 : ![a, b] ≠ 0) (h2 : ![c, 1] ≠ 0) :
    Projectivization.mk F ![a, b] h1 = Projectivization.mk F ![c, 1] h2 := by
  rw [Projectivization.mk_eq_mk_iff']; refine ⟨b, funext fun i ↦ ?_⟩
  fin_cases i <;> [exact (by dsimp; rw [← hc, mul_div_cancel₀ a hb]); exact mul_one b]

/-- `evalOnePoint` matches `evalProjective` under `OnePoint.equivProjectivization`. -/
theorem RationalSelfMap.equivProjectivization_evalOnePoint [DecidableEq K]
    (φ : RationalSelfMap K) (z : OnePoint K) :
    OnePoint.equivProjectivization K (φ.evalOnePoint z) =
      φ.evalProjective (OnePoint.equivProjectivization K z) := by
  classical
  unfold RationalSelfMap.evalProjective
  cases z with
  | infty =>
    simp only [OnePoint.equivProjectivization_apply_infinity, Projectivization.lift_mk]
    have hnum_inf : homEval φ.deg φ.num 1 0 = φ.num.coeff φ.deg := homEval_one_zero _ _
    have hden_inf : homEval φ.deg φ.den 1 0 = φ.den.coeff φ.deg := homEval_one_zero _ _
    by_cases hden : φ.den.coeff φ.deg = 0
    · rw [φ.evalOnePoint_infty_of_eq hden, OnePoint.equivProjectivization_apply_infinity]
      exact (proj_mk_eq_infty (by dsimp; rw [hden_inf]; exact hden) _ _).symm
    · rw [φ.evalOnePoint_infty_of_ne hden, OnePoint.equivProjectivization_apply_coe]
      exact (proj_mk_eq_coe (by dsimp; rw [hden_inf]; exact hden)
        (by dsimp; rw [hnum_inf, hden_inf]) _ _).symm
  | coe x =>
    simp only [OnePoint.equivProjectivization_apply_coe, Projectivization.lift_mk]
    have hnum_ev : homEval φ.deg φ.num x 1 = φ.num.eval x := by
      simpa using homEval_eq_mul_eval φ.num_natDegree_le x one_ne_zero
    have hden_ev : homEval φ.deg φ.den x 1 = φ.den.eval x := by
      simpa using homEval_eq_mul_eval φ.den_natDegree_le x one_ne_zero
    by_cases hden : φ.den.eval x = 0
    · rw [φ.evalOnePoint_coe_of_eq hden, OnePoint.equivProjectivization_apply_infinity]
      exact (proj_mk_eq_infty (by dsimp; rw [hden_ev]; exact hden) _ _).symm
    · rw [φ.evalOnePoint_coe_of_ne hden, OnePoint.equivProjectivization_apply_coe]
      exact (proj_mk_eq_coe (by dsimp; rw [hden_ev]; exact hden)
        (by dsimp; rw [hnum_ev, hden_ev]) _ _).symm

/-- Rescaling `(num, den)` by a nonzero scalar `c ∈ K` preserves `RationalSelfMap`. -/
def RationalSelfMap.scale (φ : RationalSelfMap K) (c : K) (hc : c ≠ 0) : RationalSelfMap K where
  num := C c * φ.num
  den := C c * φ.den
  coprime := by
    rcases φ.coprime with ⟨a, b, hab⟩
    exact ⟨C c⁻¹ * a, C c⁻¹ * b, by
      calc C c⁻¹ * a * (C c * φ.num) + C c⁻¹ * b * (C c * φ.den)
          = (C c⁻¹ * C c) * (a * φ.num + b * φ.den) := by ring
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hc, map_one, hab, mul_one]⟩
  degree_pos := by rw [natDegree_C_mul hc, natDegree_C_mul hc]; exact φ.degree_pos

/-- Numerator of `RationalSelfMap.scale`. -/
@[simp] theorem RationalSelfMap.scale_num (φ : RationalSelfMap K) (c : K) (hc : c ≠ 0) :
    (φ.scale c hc).num = C c * φ.num := by unfold RationalSelfMap.scale; rfl

/-- Denominator of `RationalSelfMap.scale`. -/
@[simp] theorem RationalSelfMap.scale_den (φ : RationalSelfMap K) (c : K) (hc : c ≠ 0) :
    (φ.scale c hc).den = C c * φ.den := by unfold RationalSelfMap.scale; rfl

/-- Degree of `RationalSelfMap.scale`. -/
@[simp] theorem RationalSelfMap.scale_deg (φ : RationalSelfMap K) (c : K) (hc : c ≠ 0) :
    (φ.scale c hc).deg = φ.deg := by
  rw [RationalSelfMap.deg_def, scale_num, scale_den, natDegree_C_mul hc, natDegree_C_mul hc]
  exact φ.deg_def.symm

/-- Nonzero scalar rescaling preserves `evalOnePoint`. -/
@[simp] theorem RationalSelfMap.scale_evalOnePoint (φ : RationalSelfMap K) (c : K) (hc : c ≠ 0)
    (z : OnePoint K) : (φ.scale c hc).evalOnePoint z = φ.evalOnePoint z := by
  cases z with
  | infty =>
    by_cases h : φ.den.coeff φ.deg = 0
    · rw [(φ.scale c hc).evalOnePoint_infty_of_eq (by simp [h]), φ.evalOnePoint_infty_of_eq h]
    · rw [(φ.scale c hc).evalOnePoint_infty_of_ne (by simp [h, hc]), φ.evalOnePoint_infty_of_ne h]
      simp [mul_div_mul_left _ _ hc]
  | coe x =>
    by_cases h : φ.den.eval x = 0
    · rw [(φ.scale c hc).evalOnePoint_coe_of_eq (by simp [h]), φ.evalOnePoint_coe_of_eq h]
    · rw [(φ.scale c hc).evalOnePoint_coe_of_ne (by simp [h, hc]), φ.evalOnePoint_coe_of_ne h]
      simp [mul_div_mul_left _ _ hc]

end Section1

section Section1b

/-- The identity rational self-map `z ↦ z = X / 1`. -/
def RationalSelfMap.id (K : Type*) [Field K] : RationalSelfMap K where
  num := X
  den := 1
  coprime := isCoprime_one_right
  degree_pos := by simp

/-- Numerator of `RationalSelfMap.id`. -/
@[simp] theorem RationalSelfMap.id_num (K : Type*) [Field K] :
    (RationalSelfMap.id K).num = X := by unfold RationalSelfMap.id; rfl

/-- Denominator of `RationalSelfMap.id`. -/
@[simp] theorem RationalSelfMap.id_den (K : Type*) [Field K] :
    (RationalSelfMap.id K).den = 1 := by unfold RationalSelfMap.id; rfl

/-- Degree of `RationalSelfMap.id`. -/
@[simp] theorem RationalSelfMap.id_deg (K : Type*) [Field K] :
    (RationalSelfMap.id K).deg = 1 := by simp [RationalSelfMap.deg_def]

/-- `RationalSelfMap.id` acts as the identity on `OnePoint K`. -/
@[simp] theorem RationalSelfMap.id_evalOnePoint {K : Type*} [Field K] (z : OnePoint K) :
    (RationalSelfMap.id K).evalOnePoint z = z := by
  cases z with
  | infty => exact (RationalSelfMap.id K).evalOnePoint_infty_of_eq (by simp [coeff_one])
  | coe x => rw [(RationalSelfMap.id K).evalOnePoint_coe_of_ne (by simp)]; simp

/-- The inversion rational self-map `z ↦ 1 / z`. -/
def RationalSelfMap.inv (K : Type*) [Field K] : RationalSelfMap K where
  num := 1
  den := X
  coprime := isCoprime_one_left
  degree_pos := by simp

/-- Numerator of `RationalSelfMap.inv`. -/
@[simp] theorem RationalSelfMap.inv_num (K : Type*) [Field K] :
    (RationalSelfMap.inv K).num = 1 := by unfold RationalSelfMap.inv; rfl

/-- Denominator of `RationalSelfMap.inv`. -/
@[simp] theorem RationalSelfMap.inv_den (K : Type*) [Field K] :
    (RationalSelfMap.inv K).den = X := by unfold RationalSelfMap.inv; rfl

/-- Degree of `RationalSelfMap.inv`. -/
@[simp] theorem RationalSelfMap.inv_deg (K : Type*) [Field K] :
    (RationalSelfMap.inv K).deg = 1 := by simp [RationalSelfMap.deg_def]

/-- `RationalSelfMap.inv` sends `0` to `∞`. -/
theorem RationalSelfMap.inv_evalOnePoint_zero {K : Type*} [Field K] :
    (RationalSelfMap.inv K).evalOnePoint ((0 : K) : OnePoint K) = ∞ :=
  (RationalSelfMap.inv K).evalOnePoint_coe_of_eq (by simp)

/-- `RationalSelfMap.inv` sends `∞` to `0`. -/
theorem RationalSelfMap.inv_evalOnePoint_infty {K : Type*} [Field K] :
    (RationalSelfMap.inv K).evalOnePoint ∞ = ((0 : K) : OnePoint K) := by
  rw [(RationalSelfMap.inv K).evalOnePoint_infty_of_ne (by simp)]; simp [coeff_one]

/-- `RationalSelfMap.inv` sends `z ≠ 0` to `z⁻¹`. -/
theorem RationalSelfMap.inv_evalOnePoint_coe {K : Type*} [Field K] {z : K} (hz : z ≠ 0) :
    (RationalSelfMap.inv K).evalOnePoint (z : OnePoint K) = ((z⁻¹ : K) : OnePoint K) := by
  rw [(RationalSelfMap.inv K).evalOnePoint_coe_of_ne (by simp [hz])]; simp

end Section1b

section Section1c

variable {K : Type*} [Field K]

/-- The Möbius rational self-map `(a X + b) / (c X + d)` associated to `A : GL (Fin 2) K`. -/
def RationalSelfMap.ofGL (A : GL (Fin 2) K) : RationalSelfMap K where
  num := C (A 0 0) * X + C (A 0 1)
  den := C (A 1 0) * X + C (A 1 1)
  coprime := by
    set Δ := A 0 0 * A 1 1 - A 0 1 * A 1 0
    have hΔ : Δ ≠ 0 := by
      simpa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two] using A.det.ne_zero
    refine ⟨C (-A 1 0 / Δ), C (A 0 0 / Δ), ?_⟩
    calc C (-A 1 0 / Δ) * (C (A 0 0) * X + C (A 0 1)) +
          C (A 0 0 / Δ) * (C (A 1 0) * X + C (A 1 1))
        = C ((-A 1 0 / Δ) * A 0 0 + (A 0 0 / Δ) * A 1 0) * X +
            C ((-A 1 0 / Δ) * A 0 1 + (A 0 0 / Δ) * A 1 1) := by
          simp only [map_add, map_mul]; ring
      _ = 1 := by
          rw [show (-A 1 0 / Δ) * A 0 0 + (A 0 0 / Δ) * A 1 0 = 0 by ring,
            show (-A 1 0 / Δ) * A 0 1 + (A 0 0 / Δ) * A 1 1 = Δ / Δ by ring, div_self hΔ]; simp
  degree_pos := by
    have hΔ : A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 0 := by
      simpa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two] using A.det.ne_zero
    by_cases h0 : A 0 0 = 0
    · have h10 : A 1 0 ≠ 0 := fun h ↦ hΔ (by simp [h0, h])
      rw [natDegree_linear h10]; omega
    · rw [natDegree_linear h0]; omega

/-- Numerator of `RationalSelfMap.ofGL`. -/
@[simp] theorem RationalSelfMap.ofGL_num (A : GL (Fin 2) K) :
    (RationalSelfMap.ofGL A).num = C (A 0 0) * X + C (A 0 1) := by unfold RationalSelfMap.ofGL; rfl

/-- Denominator of `RationalSelfMap.ofGL`. -/
@[simp] theorem RationalSelfMap.ofGL_den (A : GL (Fin 2) K) :
    (RationalSelfMap.ofGL A).den = C (A 1 0) * X + C (A 1 1) := by unfold RationalSelfMap.ofGL; rfl

/-- Every `RationalSelfMap.ofGL A` has degree `1`. -/
@[simp] theorem RationalSelfMap.ofGL_deg (A : GL (Fin 2) K) :
    (RationalSelfMap.ofGL A).deg = 1 := by
  rw [RationalSelfMap.deg_def, ofGL_num, ofGL_den]
  have hpos := (RationalSelfMap.ofGL A).degree_pos; rw [ofGL_num, ofGL_den] at hpos
  have := natDegree_linear_le (a := A 0 0) (b := A 0 1)
  have := natDegree_linear_le (a := A 1 0) (b := A 1 1); omega

/-- Evaluating `RationalSelfMap.ofGL A` on `OnePoint K` coincides with `A • z`. -/
@[simp] theorem RationalSelfMap.ofGL_evalOnePoint [DecidableEq K] (A : GL (Fin 2) K)
    (z : OnePoint K) : (RationalSelfMap.ofGL A).evalOnePoint z = A • z := by
  classical
  cases z with
  | infty =>
    rw [RationalSelfMap.evalOnePoint_infty, ofGL_deg, ofGL_num, ofGL_den,
      OnePoint.smul_infty_eq_ite]; simp [coeff_C]
  | coe x =>
    rw [RationalSelfMap.evalOnePoint_coe, ofGL_num, ofGL_den, OnePoint.smul_some_eq_ite]; simp

/-- `RationalSelfMap.ofGL 1` equals `RationalSelfMap.id K`. -/
@[simp] theorem RationalSelfMap.ofGL_one :
    RationalSelfMap.ofGL (1 : GL (Fin 2) K) = RationalSelfMap.id K := by
  apply RationalSelfMap.ext <;> simp

end Section1c

/-! ### Section 2: Composition, Exact Degree Multiplicativity, and Iteration -/

section Section2

variable {K : Type*} [Field K]

/-- Homogenized substitution `∑ i ≤ d, f_i P^i Q^{d - i}` of `(P, Q)` into `f`. -/
def homSubst {R : Type*} [CommRing R] (d : ℕ) (f P Q : Polynomial R) : Polynomial R :=
  ∑ i ∈ Finset.range (d + 1), C (f.coeff i) * P ^ i * Q ^ (d - i)

/-- Definitional formula for `PaperLib.Dynamics.homSubst`. -/
theorem homSubst_def {R : Type*} [CommRing R] (d : ℕ) (f P Q : Polynomial R) :
    homSubst d f P Q = ∑ i ∈ Finset.range (d + 1), C (f.coeff i) * P ^ i * Q ^ (d - i) := by
  unfold homSubst; rfl

private theorem eval_finset_sum {R ι : Type*} [CommRing R] (s : Finset ι) (F : ι → Polynomial R)
    (x : R) : (∑ i ∈ s, F i).eval x = ∑ i ∈ s, (F i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, eval_add, ih, Finset.sum_insert ha]

private theorem eval_homSubst {R : Type*} [CommRing R] (d : ℕ) (f P Q : Polynomial R) (x : R) :
    (homSubst d f P Q).eval x = homEval d f (P.eval x) (Q.eval x) := by
  rw [homSubst_def, homEval_apply, eval_finset_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

private theorem homSubst_C_mul {R : Type*} [CommRing R] (d : ℕ) (c : R)
    (f P Q : Polynomial R) : homSubst d (C c * f) P Q = C c * homSubst d f P Q := by
  simp only [homSubst_def, coeff_C_mul, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private theorem natDegree_homSubst_le {R : Type*} [CommRing R] (d : ℕ) (f : Polynomial R)
    {P Q : Polynomial R} {d₂ : ℕ} (hP : P.natDegree ≤ d₂) (hQ : Q.natDegree ≤ d₂) :
    (homSubst d f P Q).natDegree ≤ d * d₂ := by
  rw [homSubst_def]; refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
  have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc (C (f.coeff i) * P ^ i * Q ^ (d - i)).natDegree
      ≤ (C (f.coeff i)).natDegree + (P ^ i).natDegree + (Q ^ (d - i)).natDegree :=
        natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)
    _ ≤ i * P.natDegree + (d - i) * Q.natDegree := by
        rw [natDegree_C, zero_add]; exact Nat.add_le_add natDegree_pow_le natDegree_pow_le
    _ ≤ i * d₂ + (d - i) * d₂ :=
        Nat.add_le_add (Nat.mul_le_mul_left i hP) (Nat.mul_le_mul_left (d - i) hQ)
    _ = d * d₂ := by rw [← Nat.add_mul, Nat.add_sub_cancel' hid]

private theorem coeff_mul_add_eq_of_natDegree_le {R : Type*} [Semiring R] {A B : Polynomial R}
    {m n : ℕ} (hm : A.natDegree ≤ m) (hn : B.natDegree ≤ n) :
    (A * B).coeff (m + n) = A.coeff m * B.coeff n := by
  rw [coeff_mul, Finset.sum_eq_single (m, n)]
  · intro pq hpq hne; rw [Finset.mem_antidiagonal] at hpq
    rcases lt_trichotomy pq.1 m with hlt | heq | hgt
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : B.natDegree < pq.2), mul_zero]
    · exact absurd (Prod.ext heq (by omega)) hne
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hm hgt), zero_mul]
  · exact fun hmem ↦ absurd ((Finset.mem_antidiagonal (n := m + n) (a := (m, n))).mpr rfl) hmem

private theorem coeff_pow_mul_eq_of_natDegree_le {R : Type*} [CommSemiring R] {P : Polynomial R}
    (k : ℕ) {d : ℕ} (hd : P.natDegree ≤ d) : (P ^ k).coeff (k * d) = P.coeff d ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul, coeff_mul_add_eq_of_natDegree_le
      (le_trans natDegree_pow_le (Nat.mul_le_mul_left k hd)) hd, ih, pow_succ]

private theorem coeff_homSubst_mul {R : Type*} [CommRing R] (d₁ : ℕ) (f : Polynomial R)
    {P Q : Polynomial R} {d₂ : ℕ} (hP : P.natDegree ≤ d₂) (hQ : Q.natDegree ≤ d₂) :
    (homSubst d₁ f P Q).coeff (d₁ * d₂) = homEval d₁ f (P.coeff d₂) (Q.coeff d₂) := by
  simp only [homSubst_def, homEval_apply, finsetSum_coeff]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hid : i ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [show d₁ * d₂ = i * d₂ + (d₁ - i) * d₂ by rw [← Nat.add_mul, Nat.add_sub_cancel' hid],
    mul_assoc, coeff_C_mul, coeff_mul_add_eq_of_natDegree_le
      (le_trans natDegree_pow_le (Nat.mul_le_mul_left i hP))
      (le_trans natDegree_pow_le (Nat.mul_le_mul_left (d₁ - i) hQ)),
    coeff_pow_mul_eq_of_natDegree_le i hP, coeff_pow_mul_eq_of_natDegree_le (d₁ - i) hQ, mul_assoc]

private theorem homEval_map_pair_ne_zero {F L : Type*} [Field F] [Field L] (ι : F →+* L)
    (φ : RationalSelfMap F) (u v : L) (huv : ¬ (u = 0 ∧ v = 0)) :
    ¬ (homEval φ.deg (φ.num.map ι) u v = 0 ∧ homEval φ.deg (φ.den.map ι) u v = 0) := by
  rintro ⟨h1, h2⟩
  by_cases hv : v = 0
  · subst hv; have hu : u ≠ 0 := fun hu0 ↦ huv ⟨hu0, rfl⟩
    rw [homEval_u_zero, mul_eq_zero, pow_eq_zero_iff (Nat.ne_of_gt φ.deg_pos)] at h1 h2
    exact φ.not_coeff_deg_eq_zero ⟨ι.injective (by simpa [coeff_map] using h1.resolve_left hu),
      ι.injective (by simpa [coeff_map] using h2.resolve_left hu)⟩
  · rw [homEval_eq_mul_eval (le_trans natDegree_map_le φ.num_natDegree_le) u hv, mul_eq_zero,
      pow_eq_zero_iff (Nat.ne_of_gt φ.deg_pos)] at h1
    rw [homEval_eq_mul_eval (le_trans natDegree_map_le φ.den_natDegree_le) u hv, mul_eq_zero,
      pow_eq_zero_iff (Nat.ne_of_gt φ.deg_pos)] at h2
    rcases φ.coprime with ⟨a, b, hab⟩
    have hev := congrArg (Polynomial.eval (u / v)) (congrArg (Polynomial.map ι) hab)
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, eval_add, eval_mul,
      eval_one, h1.resolve_left hv, h2.resolve_left hv, mul_zero, add_zero] at hev
    exact one_ne_zero hev.symm

private theorem isCoprime_homSubst (φ ψ : RationalSelfMap K) :
    IsCoprime (homSubst φ.deg φ.num ψ.num ψ.den) (homSubst φ.deg φ.den ψ.num ψ.den) := by
  by_contra hnot
  set P := homSubst φ.deg φ.num ψ.num ψ.den; set Q := homSubst φ.deg φ.den ψ.num ψ.den
  obtain ⟨M, hM, hspan⟩ := Ideal.exists_le_maximal _ fun (h : Ideal.span ({P, Q} : Set K[X]) = ⊤) ↦
    hnot (Ideal.mem_span_pair.mp ((Ideal.eq_top_iff_one _).mp h))
  let : Ideal.IsMaximal M := hM; let : Field (Polynomial K ⧸ M) := Ideal.Quotient.field M
  let π : Polynomial K →+* (Polynomial K ⧸ M) := Ideal.Quotient.mk M
  have hP : π P = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hspan (Ideal.subset_span (by simp)))
  have hQ : π Q = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hspan (Ideal.subset_span (by simp)))
  have hab : ¬ (π ψ.num = 0 ∧ π ψ.den = 0) := by
    rintro ⟨h1, h2⟩; rcases ψ.coprime with ⟨a, b, hab⟩
    have hpi := congrArg π hab; simp [h1, h2] at hpi
  exact homEval_map_pair_ne_zero (π.comp C) φ (π ψ.num) (π ψ.den) hab
    ⟨by simpa [P, homSubst_def, homEval_apply, coeff_map, RingHom.comp_apply] using hP,
     by simpa [Q, homSubst_def, homEval_apply, coeff_map, RingHom.comp_apply] using hQ⟩

private theorem max_natDegree_homSubst (φ ψ : RationalSelfMap K) :
    max (homSubst φ.deg φ.num ψ.num ψ.den).natDegree
        (homSubst φ.deg φ.den ψ.num ψ.den).natDegree = φ.deg * ψ.deg := by
  refine le_antisymm (max_le
    (natDegree_homSubst_le φ.deg φ.num ψ.num_natDegree_le ψ.den_natDegree_le)
    (natDegree_homSubst_le φ.deg φ.den ψ.num_natDegree_le ψ.den_natDegree_le)) ?_
  by_cases hnum : (homSubst φ.deg φ.num ψ.num ψ.den).coeff (φ.deg * ψ.deg) = 0
  · refine le_max_of_le_right (le_natDegree_of_ne_zero fun h2 ↦ ?_)
    rw [coeff_homSubst_mul φ.deg φ.num ψ.num_natDegree_le ψ.den_natDegree_le] at hnum
    rw [coeff_homSubst_mul φ.deg φ.den ψ.num_natDegree_le ψ.den_natDegree_le] at h2
    exact homEval_pair_ne_zero φ (ψ.num.coeff ψ.deg) (ψ.den.coeff ψ.deg)
      ψ.not_coeff_deg_eq_zero ⟨hnum, h2⟩
  · exact le_max_of_le_left (le_natDegree_of_ne_zero hnum)

/-- Composition `φ ∘ ψ` of two rational self-maps via homogenized substitution. -/
def RationalSelfMap.comp (φ ψ : RationalSelfMap K) : RationalSelfMap K where
  num := homSubst φ.deg φ.num ψ.num ψ.den
  den := homSubst φ.deg φ.den ψ.num ψ.den
  coprime := isCoprime_homSubst φ ψ
  degree_pos := by rw [max_natDegree_homSubst]; exact Nat.mul_pos φ.deg_pos ψ.deg_pos

/-- Numerator of `RationalSelfMap.comp`. -/
@[simp] theorem RationalSelfMap.comp_num (φ ψ : RationalSelfMap K) :
    (φ.comp ψ).num = homSubst φ.deg φ.num ψ.num ψ.den := by unfold RationalSelfMap.comp; rfl

/-- Denominator of `RationalSelfMap.comp`. -/
@[simp] theorem RationalSelfMap.comp_den (φ ψ : RationalSelfMap K) :
    (φ.comp ψ).den = homSubst φ.deg φ.den ψ.num ψ.den := by unfold RationalSelfMap.comp; rfl

/-- Exact degree multiplicativity `(φ.comp ψ).deg = φ.deg * ψ.deg` over any field `K`. -/
@[simp] theorem rationalDegree_comp_eq_mul (φ ψ : RationalSelfMap K) :
    (φ.comp ψ).deg = φ.deg * ψ.deg := by
  rw [RationalSelfMap.deg_def, RationalSelfMap.comp_num, RationalSelfMap.comp_den]
  exact max_natDegree_homSubst φ ψ

private theorem homEval_mul_add {F : Type*} [Field F] {m n : ℕ} {A B : Polynomial F}
    (hm : A.natDegree ≤ m) (hn : B.natDegree ≤ n) (u v : F) :
    homEval (m + n) (A * B) u v = homEval m A u v * homEval n B u v := by
  by_cases hv : v = 0
  · subst hv; rw [homEval_u_zero, homEval_u_zero, homEval_u_zero,
      coeff_mul_add_eq_of_natDegree_le hm hn, pow_add]; ring
  · rw [homEval_eq_mul_eval (le_trans natDegree_mul_le (Nat.add_le_add hm hn)) u hv,
      homEval_eq_mul_eval hm u hv, homEval_eq_mul_eval hn u hv, eval_mul, pow_add]; ring

private theorem homEval_pow_mul {F : Type*} [Field F] {P : Polynomial F} (k : ℕ) {d : ℕ}
    (hd : P.natDegree ≤ d) (u v : F) : homEval (k * d) (P ^ k) u v = homEval d P u v ^ k := by
  induction k with
  | zero => simp [homEval_apply]
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul,
      homEval_mul_add (le_trans natDegree_pow_le (Nat.mul_le_mul_left k hd)) hd, ih, pow_succ]

private theorem homEval_homSubst {F : Type*} [Field F] (d₁ : ℕ) (f : Polynomial F)
    {P Q : Polynomial F} {d₂ : ℕ} (hP : P.natDegree ≤ d₂) (hQ : Q.natDegree ≤ d₂) (u v : F) :
    homEval (d₁ * d₂) (homSubst d₁ f P Q) u v =
      homEval d₁ f (homEval d₂ P u v) (homEval d₂ Q u v) := by
  conv_lhs => simp only [homEval_apply, homSubst_def, finsetSum_coeff]
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm, homEval_apply]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hid : i ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hC : homEval (d₁ * d₂) (C (f.coeff i) * (P ^ i * Q ^ (d₁ - i))) u v =
      f.coeff i * homEval (d₁ * d₂) (P ^ i * Q ^ (d₁ - i)) u v := by
    simp only [homEval_apply, coeff_C_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hsum : ∑ k ∈ Finset.range (d₁ * d₂ + 1),
      (C (f.coeff i) * P ^ i * Q ^ (d₁ - i)).coeff k * u ^ k * v ^ (d₁ * d₂ - k) =
      homEval (d₁ * d₂) (C (f.coeff i) * (P ^ i * Q ^ (d₁ - i))) u v := by
    simp [homEval_apply, mul_assoc]
  have hmul : d₁ * d₂ = i * d₂ + (d₁ - i) * d₂ := by rw [← Nat.add_mul, Nat.add_sub_cancel' hid]
  rw [hsum, hC, hmul, homEval_mul_add (le_trans natDegree_pow_le (Nat.mul_le_mul_left i hP))
      (le_trans natDegree_pow_le (Nat.mul_le_mul_left (d₁ - i) hQ)),
    homEval_pow_mul i hP, homEval_pow_mul (d₁ - i) hQ, mul_assoc]

/-- Composition of rational self-maps commutes with `evalProjective`. -/
theorem RationalSelfMap.evalProjective_comp (φ ψ : RationalSelfMap K) (p : ℙ K (Fin 2 → K)) :
    (φ.comp ψ).evalProjective p = φ.evalProjective (ψ.evalProjective p) := by
  induction p using Projectivization.ind with | h v hv =>
  simp only [evalProjective, Projectivization.lift_mk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [Projectivization.mk_eq_mk_iff']; refine ⟨1, funext fun i ↦ ?_⟩
  fin_cases i
  · rw [one_smul]; dsimp; rw [rationalDegree_comp_eq_mul, comp_num]
    exact (homEval_homSubst φ.deg φ.num ψ.num_natDegree_le ψ.den_natDegree_le (v 0) (v 1)).symm
  · rw [one_smul]; dsimp; rw [rationalDegree_comp_eq_mul, comp_den]
    exact (homEval_homSubst φ.deg φ.den ψ.num_natDegree_le ψ.den_natDegree_le (v 0) (v 1)).symm

/-- Composition of rational self-maps commutes with `evalOnePoint` at every point of `ℙ¹(K)`. -/
@[simp] theorem RationalSelfMap.comp_evalOnePoint (φ ψ : RationalSelfMap K) (z : OnePoint K) :
    (φ.comp ψ).evalOnePoint z = φ.evalOnePoint (ψ.evalOnePoint z) := by
  classical
  apply (OnePoint.equivProjectivization K).injective
  rw [equivProjectivization_evalOnePoint, evalProjective_comp,
    ← equivProjectivization_evalOnePoint, ← equivProjectivization_evalOnePoint]

/-- `RationalSelfMap.ofGL` is a homomorphism from `GL (Fin 2) K` into composition. -/
theorem RationalSelfMap.ofGL_mul (A B : GL (Fin 2) K) :
    (RationalSelfMap.ofGL A).comp (RationalSelfMap.ofGL B) = RationalSelfMap.ofGL (A * B) := by
  apply RationalSelfMap.ext <;>
  · simp only [comp_num, comp_den, ofGL_deg, ofGL_num, ofGL_den, homSubst_def]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, mul_one, coeff_add,
      coeff_C_mul_X, coeff_C, zero_ne_one, one_ne_zero, ↓reduceIte, map_zero,
      Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      map_add, map_mul]
    ring

/-- The `n`-fold compositional iterate `φ^[n]` as a `RationalSelfMap K`. -/
def RationalSelfMap.iterate (φ : RationalSelfMap K) : ℕ → RationalSelfMap K
  | 0 => RationalSelfMap.id K
  | n + 1 => φ.comp (φ.iterate n)

/-- The `0`-th iterate of `φ` is `RationalSelfMap.id K`. -/
@[simp] theorem RationalSelfMap.iterate_zero (φ : RationalSelfMap K) :
    φ.iterate 0 = RationalSelfMap.id K := by unfold RationalSelfMap.iterate; rfl

/-- The `(n + 1)`-st iterate of `φ` equals `φ.comp (φ.iterate n)`. -/
@[simp] theorem RationalSelfMap.iterate_succ (φ : RationalSelfMap K) (n : ℕ) :
    φ.iterate (n + 1) = φ.comp (φ.iterate n) := by rw [RationalSelfMap.iterate.eq_2]

/-- The degree of the `n`-th iterate is `φ.deg ^ n`. -/
@[simp] theorem RationalSelfMap.iterate_deg (φ : RationalSelfMap K) (n : ℕ) :
    (φ.iterate n).deg = φ.deg ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [RationalSelfMap.iterate_succ, rationalDegree_comp_eq_mul, ih, pow_succ']

/-- `evalOnePoint` of `φ.iterate n` equals the `n`-th iterate of `φ.evalOnePoint`. -/
@[simp] theorem RationalSelfMap.iterate_evalOnePoint (φ : RationalSelfMap K) (n : ℕ)
    (z : OnePoint K) : (φ.iterate n).evalOnePoint z = φ.evalOnePoint^[n] z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [RationalSelfMap.iterate_succ, RationalSelfMap.comp_evalOnePoint, ih,
      Function.iterate_succ_apply']

end Section2

/-! ### Section 3: Wronskian Identities, Two-Chart Derivative, and Chain Rule -/

section Section3

section WronskianAlgebra

variable {R : Type*} [CommRing R]

private theorem wronskian_sum_left' {ι : Type*} (s : Finset ι) (f : ι → Polynomial R)
    (b : Polynomial R) :
    Polynomial.wronskian (∑ i ∈ s, f i) b = ∑ i ∈ s, Polynomial.wronskian (f i) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Polynomial.wronskian_add_left, ih, Finset.sum_insert ha]

private theorem wronskian_sum_right' {ι : Type*} (a : Polynomial R) (s : Finset ι)
    (g : ι → Polynomial R) :
    Polynomial.wronskian a (∑ j ∈ s, g j) = ∑ j ∈ s, Polynomial.wronskian a (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Polynomial.wronskian_add_right, ih, Finset.sum_insert hb]

private theorem wronskian_sum_sum {ι₁ ι₂ : Type*} (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (c₁ : ι₁ → R) (c₂ : ι₂ → R) (f : ι₁ → Polynomial R) (g : ι₂ → Polynomial R) :
    Polynomial.wronskian (∑ i ∈ s₁, C (c₁ i) * f i) (∑ j ∈ s₂, C (c₂ j) * g j) =
      ∑ i ∈ s₁, ∑ j ∈ s₂, C (c₁ i * c₂ j) * Polynomial.wronskian (f i) (g j) := by
  rw [wronskian_sum_left']; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [wronskian_sum_right']; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.wronskian, derivative_C_mul, map_mul]; ring

private theorem wronskian_X_pow (i j : ℕ) :
    Polynomial.wronskian (X ^ i : Polynomial R) (X ^ j) =
      C ((j : R) - (i : R)) * X ^ (i + j - 1) := by
  rw [Polynomial.wronskian, derivative_X_pow, derivative_X_pow]
  rcases i with _ | i' <;> rcases j with _ | j'
  · simp
  · simp [sub_eq_add_neg]
  · simp [sub_eq_add_neg]; ring
  · calc X ^ (i' + 1) * (C ((j' + 1 : ℕ) : R) * X ^ j') -
          C ((i' + 1 : ℕ) : R) * X ^ i' * X ^ (j' + 1)
        = C ((j' + 1 : ℕ) : R) * X ^ ((i' + 1) + j') -
            C ((i' + 1 : ℕ) : R) * X ^ (i' + (j' + 1)) := by rw [pow_add, pow_add]; ring
      _ = C (((j' + 1 : ℕ) : R) - ((i' + 1 : ℕ) : R)) * X ^ ((i' + 1) + (j' + 1) - 1) := by
          rw [show (i' + 1) + j' = (i' + 1) + (j' + 1) - 1 by omega,
            show i' + (j' + 1) = (i' + 1) + (j' + 1) - 1 by omega, map_sub]; ring

private theorem reflect_X_pow {d m : ℕ} (hm : m ≤ d) :
    (X ^ m : Polynomial R).reflect d = X ^ (d - m) := by
  rw [reflect_monomial, revAt_le hm]

private theorem reflect_sum {ι : Type*} (s : Finset ι) (d : ℕ) (f : ι → Polynomial R) :
    (∑ i ∈ s, f i).reflect d = ∑ i ∈ s, (f i).reflect d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.reflect]
  | insert a s ha ih => rw [Finset.sum_insert ha, reflect_add, ih, Finset.sum_insert ha]

private theorem poly_eq_sum_C_mul_X_pow (P : Polynomial R) {d : ℕ} (hd : P.natDegree ≤ d) :
    P = ∑ i ∈ Finset.range (d + 1), C (P.coeff i) * X ^ i := by
  simp only [C_mul_X_pow_eq_monomial]; exact as_sum_range' P (d + 1) (Nat.lt_succ_of_le hd)

private theorem reflect_eq_sum_X_pow (d : ℕ) {P : Polynomial R} (hd : P.natDegree ≤ d) :
    P.reflect d = ∑ i ∈ Finset.range (d + 1), C (P.coeff i) * X ^ (d - i) := by
  conv_lhs => rw [poly_eq_sum_C_mul_X_pow P hd]
  rw [reflect_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [reflect_C_mul, reflect_X_pow (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

/-- Reflection symmetry for `Polynomial.wronskian`:
`wronskian (reflect d p) (reflect d q) = reflect (2 * d - 2) (wronskian q p)`
for `p, q` of degree at most `d`. -/
theorem wronskian_reflect_eq {d : ℕ} {p q : Polynomial R}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    Polynomial.wronskian (p.reflect d) (q.reflect d) =
      (Polynomial.wronskian q p).reflect (2 * d - 2) := by
  rw [reflect_eq_sum_X_pow d hp, reflect_eq_sum_X_pow d hq, wronskian_sum_sum]
  conv_rhs =>
    rw [poly_eq_sum_C_mul_X_pow q hq, poly_eq_sum_C_mul_X_pow p hp, wronskian_sum_sum, reflect_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [reflect_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hj' : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [wronskian_X_pow, wronskian_X_pow, reflect_C_mul, reflect_C_mul]
  by_cases hij : i = j
  · subst hij; simp
  · rw [reflect_X_pow (by omega), show (d - j) + (d - i) - 1 = 2 * d - 2 - (i + j - 1) by omega,
      show (((d - i : ℕ) : R) - ((d - j : ℕ) : R)) = ((j : R) - (i : R)) by
        rw [Nat.cast_sub hi', Nat.cast_sub hj']; ring, mul_comm (q.coeff i)]

private theorem derivative_pow_mul_pow (P : Polynomial R) (a b : ℕ) :
    (P ^ a).derivative * P ^ b = C (a : R) * P ^ (a + b - 1) * P.derivative := by
  cases a with
  | zero => simp
  | succ a =>
    rw [derivative_pow, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel,
      show a + 1 + b - 1 = a + b by omega, pow_add]; ring

private theorem wronskian_pow_mul_pow_lt {i j d : ℕ} (hij : i < j) (hj : j ≤ d)
    (P Q : Polynomial R) :
    Polynomial.wronskian (P ^ i * Q ^ (d - i)) (P ^ j * Q ^ (d - j)) =
      C ((j : R) - (i : R)) * P ^ (i + j - 1) * Q ^ (2 * d - 2 - (i + j - 1)) *
        Polynomial.wronskian Q P := by
  have hi : i ≤ d := hij.le.trans hj
  have hpowP1 : P ^ i * (P ^ j).derivative = C (j : R) * P ^ (i + j - 1) * P.derivative := by
    rw [mul_comm (P ^ i), derivative_pow_mul_pow, add_comm j i]
  have hpowP2 : (P ^ i).derivative * P ^ j = C (i : R) * P ^ (i + j - 1) * P.derivative := by
    rw [derivative_pow_mul_pow]
  have hpowQ1 : Q ^ (d - i) * (Q ^ (d - j)).derivative =
      C ((d - j : ℕ) : R) * Q ^ (2 * d - 2 - (i + j - 1)) * Q.derivative := by
    rw [mul_comm (Q ^ (d - i)), derivative_pow_mul_pow,
      show d - j + (d - i) - 1 = 2 * d - 2 - (i + j - 1) by omega]
  have hpowQ2 : (Q ^ (d - i)).derivative * Q ^ (d - j) =
      C ((d - i : ℕ) : R) * Q ^ (2 * d - 2 - (i + j - 1)) * Q.derivative := by
    rw [derivative_pow_mul_pow, show d - i + (d - j) - 1 = 2 * d - 2 - (i + j - 1) by omega]
  have hQdiff : Q ^ (d - i) * Q ^ (d - j) = Q ^ (2 * d - 2 - (i + j - 1)) * Q := by
    rw [← pow_add, ← pow_succ]; congr 1; omega
  have hPdiff : P ^ i * P ^ j = P ^ (i + j - 1) * P := by
    rw [← pow_add, ← pow_succ]; congr 1; omega
  rw [Polynomial.wronskian, derivative_mul, derivative_mul]
  calc P ^ i * Q ^ (d - i) * ((P ^ j).derivative * Q ^ (d - j) + P ^ j * (Q ^ (d - j)).derivative) -
        ((P ^ i).derivative * Q ^ (d - i) +
          P ^ i * (Q ^ (d - i)).derivative) * (P ^ j * Q ^ (d - j))
      = (P ^ i * (P ^ j).derivative) * (Q ^ (d - i) * Q ^ (d - j)) +
          (P ^ i * P ^ j) * (Q ^ (d - i) * (Q ^ (d - j)).derivative) -
          (((P ^ i).derivative * P ^ j) * (Q ^ (d - i) * Q ^ (d - j)) +
            (P ^ i * P ^ j) * ((Q ^ (d - i)).derivative * Q ^ (d - j))) := by ring
    _ = C ((j : R) - (i : R)) * P ^ (i + j - 1) * Q ^ (2 * d - 2 - (i + j - 1)) *
          Polynomial.wronskian Q P := by
        rw [hpowP1, hpowP2, hpowQ1, hpowQ2, hQdiff, hPdiff, Polynomial.wronskian]
        simp only [Nat.cast_sub hj, Nat.cast_sub hi, map_sub]; ring

private theorem wronskian_pow_mul_pow (i j d : ℕ) (hi : i ≤ d) (hj : j ≤ d)
    (P Q : Polynomial R) :
    Polynomial.wronskian (P ^ i * Q ^ (d - i)) (P ^ j * Q ^ (d - j)) =
      C ((j : R) - (i : R)) * P ^ (i + j - 1) * Q ^ (2 * d - 2 - (i + j - 1)) *
        Polynomial.wronskian Q P := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact wronskian_pow_mul_pow_lt hij hj P Q
  · simp [Polynomial.wronskian_self_eq_zero]
  · rw [← Polynomial.wronskian_neg_eq, wronskian_pow_mul_pow_lt hji hi P Q, add_comm j i,
      show -(C ((i : R) - (j : R)) * P ^ (i + j - 1) * Q ^ (2 * d - 2 - (i + j - 1)) *
        Polynomial.wronskian Q P) =
        (-C ((i : R) - (j : R))) * P ^ (i + j - 1) * Q ^ (2 * d - 2 - (i + j - 1)) *
        Polynomial.wronskian Q P by ring, ← map_neg, neg_sub]

private theorem homSubst_C_mul_X_pow {d k : ℕ} (hk : k ≤ d) (c : R) (P Q : Polynomial R) :
    homSubst d (C c * X ^ k) P Q = C c * P ^ k * Q ^ (d - k) := by
  rw [homSubst_def]
  have hterm : ∀ i ∈ Finset.range (d + 1),
      C ((C c * X ^ k).coeff i) * P ^ i * Q ^ (d - i) =
        if i = k then C c * P ^ k * Q ^ (d - k) else 0 := fun i _ ↦ by
    rw [coeff_C_mul_X_pow]; split_ifs with hi
    · subst hi; rfl
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp [Finset.mem_range, Nat.lt_succ_of_le hk]

private theorem homSubst_sum {ι : Type*} (d : ℕ) (s : Finset ι) (F : ι → Polynomial R)
    (P Q : Polynomial R) :
    homSubst d (∑ i ∈ s, F i) P Q = ∑ i ∈ s, homSubst d (F i) P Q := by
  simp only [homSubst_def, finsetSum_coeff, map_sum, Finset.sum_mul]; exact Finset.sum_comm

/-- Wronskian composition chain rule for homogenized univariate substitutions:
`wronskian (homSubst d q A B) (homSubst d p A B) =
  homSubst (2 * d - 2) (wronskian q p) A B * wronskian B A`. -/
theorem wronskian_homSubst_eq {d : ℕ} {p q : Polynomial R}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) (A B : Polynomial R) :
    Polynomial.wronskian (homSubst d q A B) (homSubst d p A B) =
      homSubst (2 * d - 2) (Polynomial.wronskian q p) A B * Polynomial.wronskian B A := by
  conv_lhs => simp only [homSubst_def, mul_assoc]; rw [wronskian_sum_sum]
  conv_rhs =>
    rw [poly_eq_sum_C_mul_X_pow q hq, poly_eq_sum_C_mul_X_pow p hp, wronskian_sum_sum,
      homSubst_sum]
  simp_rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [homSubst_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hj' : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [homSubst_C_mul, mul_assoc, wronskian_pow_mul_pow i j d hi' hj' A B, wronskian_X_pow]
  by_cases hij : i = j
  · subst hij; simp [homSubst_def]
  · rw [homSubst_C_mul_X_pow (by omega)]

end WronskianAlgebra

variable {K : Type*} [Field K]

/-- The Wronskian polynomial `Q P' - Q' P = P' Q - P Q'` (`Polynomial.wronskian φ.den φ.num`) of a
rational self-map `φ = P / Q`. -/
def RationalSelfMap.wronskianPoly (φ : RationalSelfMap K) : Polynomial K :=
  Polynomial.wronskian φ.den φ.num

/-- Definitional formula for `RationalSelfMap.wronskianPoly`. -/
theorem RationalSelfMap.wronskianPoly_def (φ : RationalSelfMap K) :
    φ.wronskianPoly = Polynomial.wronskian φ.den φ.num := by
  unfold RationalSelfMap.wronskianPoly; rfl

/-- Top degree `2 * φ.deg - 2` bound for `φ.wronskianPoly`. -/
theorem RationalSelfMap.wronskianPoly_natDegree_le (φ : RationalSelfMap K) :
    φ.wronskianPoly.natDegree ≤ 2 * φ.deg - 2 := by
  rw [RationalSelfMap.wronskianPoly_def]
  conv_lhs => rw [poly_eq_sum_C_mul_X_pow φ.den φ.den_natDegree_le,
    poly_eq_sum_C_mul_X_pow φ.num φ.num_natDegree_le, wronskian_sum_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦
    natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  have hi' : i ≤ φ.deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hj' : j ≤ φ.deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [wronskian_X_pow, ← mul_assoc, ← map_mul]
  by_cases hij : i = j
  · subst hij; simp
  · exact le_trans (le_trans (natDegree_C_mul_le _ _) (natDegree_X_pow_le _)) (by omega)

private lemma coeff_reflect_one {R : Type*} [CommRing R] {d : ℕ} (hd : 1 ≤ d)
    (f : Polynomial R) : (f.reflect d).coeff 1 = f.coeff (d - 1) := by
  rw [coeff_reflect, revAt_le hd]

/-- Explicit `(2 * φ.deg - 2)`-coefficient of `φ.wronskianPoly`. -/
theorem RationalSelfMap.wronskianPoly_coeff_top (φ : RationalSelfMap K) :
    φ.wronskianPoly.coeff (2 * φ.deg - 2) =
      φ.num.coeff φ.deg * φ.den.coeff (φ.deg - 1) -
        φ.num.coeff (φ.deg - 1) * φ.den.coeff φ.deg := by
  rw [RationalSelfMap.wronskianPoly_def]
  have href := congrArg (fun p ↦ p.coeff 0)
    (wronskian_reflect_eq φ.num_natDegree_le φ.den_natDegree_le)
  rw [coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero] at href
  rw [← href, Polynomial.wronskian]
  simp only [coeff_sub, mul_coeff_zero, coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero,
    coeff_derivative, zero_add, Nat.cast_zero, mul_one,
    coeff_reflect_one φ.deg_pos φ.num, coeff_reflect_one φ.deg_pos φ.den]

/-- Canonical 2-chart derivative of `φ : RationalSelfMap K` at `z : OnePoint K`, computed in the
affine chart at finite points and in the inversion chart `w = 1 / z` at poles and `∞`. -/
def RationalSelfMap.chartDeriv (φ : RationalSelfMap K) (z : OnePoint K) : K :=
  let _ := Classical.propDecidable
  OnePoint.rec (C := fun _ ↦ K)
    (if φ.den.coeff φ.deg = 0 then φ.den.coeff (φ.deg - 1) / φ.num.coeff φ.deg
     else (φ.num.coeff (φ.deg - 1) * φ.den.coeff φ.deg -
       φ.num.coeff φ.deg * φ.den.coeff (φ.deg - 1)) / φ.den.coeff φ.deg ^ 2)
    (fun x ↦ if φ.den.eval x = 0 then -φ.wronskianPoly.eval x / φ.num.eval x ^ 2
             else φ.wronskianPoly.eval x / φ.den.eval x ^ 2) z

/-- Formula for `RationalSelfMap.chartDeriv` at a finite point `(x : K)`. -/
@[simp] theorem RationalSelfMap.chartDeriv_coe (φ : RationalSelfMap K) (x : K) :
    φ.chartDeriv (x : OnePoint K) =
      let _ := Classical.propDecidable
      if φ.den.eval x = 0 then -φ.wronskianPoly.eval x / φ.num.eval x ^ 2
      else φ.wronskianPoly.eval x / φ.den.eval x ^ 2 := by unfold RationalSelfMap.chartDeriv; rfl

/-- Formula for `RationalSelfMap.chartDeriv` at `∞`. -/
@[simp] theorem RationalSelfMap.chartDeriv_infty (φ : RationalSelfMap K) :
    φ.chartDeriv ∞ =
      let _ := Classical.propDecidable
      if φ.den.coeff φ.deg = 0 then φ.den.coeff (φ.deg - 1) / φ.num.coeff φ.deg
      else (φ.num.coeff (φ.deg - 1) * φ.den.coeff φ.deg -
        φ.num.coeff φ.deg * φ.den.coeff (φ.deg - 1)) / φ.den.coeff φ.deg ^ 2 := by
  unfold RationalSelfMap.chartDeriv; rfl

/-- `RationalSelfMap.chartDeriv` at a non-pole finite point. -/
theorem RationalSelfMap.chartDeriv_coe_of_ne (φ : RationalSelfMap K) {x : K}
    (hx : φ.den.eval x ≠ 0) :
    φ.chartDeriv (x : OnePoint K) = φ.wronskianPoly.eval x / φ.den.eval x ^ 2 := by
  rw [RationalSelfMap.chartDeriv_coe]; split_ifs <;> [contradiction; rfl]

/-- `RationalSelfMap.chartDeriv` at a finite pole. -/
theorem RationalSelfMap.chartDeriv_coe_of_eq (φ : RationalSelfMap K) {x : K}
    (hx : φ.den.eval x = 0) :
    φ.chartDeriv (x : OnePoint K) = -φ.wronskianPoly.eval x / φ.num.eval x ^ 2 := by
  rw [RationalSelfMap.chartDeriv_coe]; split_ifs; rfl

/-- `RationalSelfMap.chartDeriv` at `∞` when `φ.den.coeff φ.deg ≠ 0`. -/
theorem RationalSelfMap.chartDeriv_infty_of_ne (φ : RationalSelfMap K)
    (h : φ.den.coeff φ.deg ≠ 0) :
    φ.chartDeriv ∞ =
      (φ.num.coeff (φ.deg - 1) * φ.den.coeff φ.deg -
        φ.num.coeff φ.deg * φ.den.coeff (φ.deg - 1)) / φ.den.coeff φ.deg ^ 2 := by
  rw [RationalSelfMap.chartDeriv_infty]; split_ifs <;> [contradiction; rfl]

/-- `RationalSelfMap.chartDeriv` at `∞` when `φ.den.coeff φ.deg = 0`. -/
theorem RationalSelfMap.chartDeriv_infty_of_eq (φ : RationalSelfMap K)
    (h : φ.den.coeff φ.deg = 0) :
    φ.chartDeriv ∞ = φ.den.coeff (φ.deg - 1) / φ.num.coeff φ.deg := by
  rw [RationalSelfMap.chartDeriv_infty]; split_ifs; rfl

private theorem chartDeriv_infty_eq_wron_of_ne (φ : RationalSelfMap K)
    (h : φ.den.coeff φ.deg ≠ 0) :
    φ.chartDeriv ∞ = -φ.wronskianPoly.coeff (2 * φ.deg - 2) / φ.den.coeff φ.deg ^ 2 := by
  rw [φ.chartDeriv_infty_of_ne h, φ.wronskianPoly_coeff_top]; ring

private theorem chartDeriv_infty_eq_wron_of_eq (φ : RationalSelfMap K)
    (h : φ.den.coeff φ.deg = 0) :
    φ.chartDeriv ∞ = φ.wronskianPoly.coeff (2 * φ.deg - 2) / φ.num.coeff φ.deg ^ 2 := by
  have hnum : φ.num.coeff φ.deg ≠ 0 := fun h0 ↦ φ.not_coeff_deg_eq_zero ⟨h0, h⟩
  rw [φ.chartDeriv_infty_of_eq h, φ.wronskianPoly_coeff_top, h]; field_simp [hnum]; ring

private theorem chartDeriv_infty_eq_ite [DecidableEq K] (φ : RationalSelfMap K) :
    φ.chartDeriv ∞ =
      if φ.den.coeff φ.deg = 0 then
        -(-1) * φ.wronskianPoly.coeff (2 * φ.deg - 2) / φ.num.coeff φ.deg ^ 2
      else (-1) * φ.wronskianPoly.coeff (2 * φ.deg - 2) / φ.den.coeff φ.deg ^ 2 := by
  by_cases h : φ.den.coeff φ.deg = 0
  · rw [ite_eq_left_iff.mpr (fun h0 ↦ absurd h h0), chartDeriv_infty_eq_wron_of_eq φ h]; ring
  · rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 h), chartDeriv_infty_eq_wron_of_ne φ h]; ring

/-- Wronskian polynomial chain rule:
`(φ.comp ψ).wronskianPoly =
  homSubst (2 * φ.deg - 2) φ.wronskianPoly ψ.num ψ.den * ψ.wronskianPoly`. -/
theorem RationalSelfMap.wronskianPoly_comp (φ ψ : RationalSelfMap K) :
    (φ.comp ψ).wronskianPoly =
      homSubst (2 * φ.deg - 2) φ.wronskianPoly ψ.num ψ.den * ψ.wronskianPoly := by
  rw [RationalSelfMap.wronskianPoly_def, RationalSelfMap.wronskianPoly_def,
    RationalSelfMap.wronskianPoly_def, RationalSelfMap.comp_num, RationalSelfMap.comp_den]
  exact wronskian_homSubst_eq φ.num_natDegree_le φ.den_natDegree_le ψ.num ψ.den

private theorem chartDeriv_hom_aux [DecidableEq K] (φ : RationalSelfMap K) (u v Wψ s : K)
    (huv : ¬ (u = 0 ∧ v = 0)) :
    (if homEval φ.deg φ.den u v = 0 then
      -s * (homEval (2 * φ.deg - 2) φ.wronskianPoly u v * Wψ) / homEval φ.deg φ.num u v ^ 2
    else
      s * (homEval (2 * φ.deg - 2) φ.wronskianPoly u v * Wψ) / homEval φ.deg φ.den u v ^ 2) =
    φ.chartDeriv (if v = 0 then ∞ else ((u / v : K) : OnePoint K)) *
      (if v = 0 then -s * Wψ / u ^ 2 else s * Wψ / v ^ 2) := by
  have hd : 1 ≤ φ.deg := φ.deg_pos
  by_cases hv : v = 0
  · subst hv; have hu : u ≠ 0 := fun hu0 ↦ huv ⟨hu0, rfl⟩
    have hpow : u ^ (2 * φ.deg - 2) * u ^ 2 = (u ^ φ.deg) ^ 2 := by
      rw [← pow_add, ← pow_mul]; congr 1; omega
    simp only [↓reduceIte, homEval_u_zero]
    by_cases hφ : φ.den.coeff φ.deg = 0
    · have hφ1 : φ.num.coeff φ.deg ≠ 0 := fun h ↦ φ.not_coeff_deg_eq_zero ⟨h, hφ⟩
      rw [ite_eq_left_iff.mpr (fun h0 ↦ absurd (by simp [hφ]) h0),
        chartDeriv_infty_eq_wron_of_eq φ hφ]; field_simp [hu, hφ1]
      linear_combination -(s * φ.wronskianPoly.coeff (2 * φ.deg - 2) * Wψ) * hpow
    · rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (by simp [hu, hφ, Nat.ne_of_gt hd])),
        chartDeriv_infty_eq_wron_of_ne φ hφ]; field_simp [hu, hφ]
      linear_combination (s * φ.wronskianPoly.coeff (2 * φ.deg - 2) * Wψ) * hpow
  · have hpow : v ^ (2 * φ.deg - 2) * v ^ 2 = (v ^ φ.deg) ^ 2 := by
      rw [← pow_add, ← pow_mul]; congr 1; omega
    simp only [hv, ↓reduceIte, homEval_eq_mul_eval φ.den_natDegree_le u hv,
      homEval_eq_mul_eval φ.num_natDegree_le u hv,
      homEval_eq_mul_eval φ.wronskianPoly_natDegree_le u hv]
    by_cases hφ : φ.den.eval (u / v) = 0
    · have hφ1 : φ.num.eval (u / v) ≠ 0 := fun h ↦ φ.not_eval_eq_zero (u / v) ⟨h, hφ⟩
      rw [ite_eq_left_iff.mpr (fun h0 ↦ absurd (by simp [hφ]) h0), φ.chartDeriv_coe_of_eq hφ]
      field_simp [hv, hφ1]; linear_combination -(s * φ.wronskianPoly.eval (u / v) * Wψ) * hpow
    · rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (by simp [hv, hφ, Nat.ne_of_gt hd])),
        φ.chartDeriv_coe_of_ne hφ]
      field_simp [hv, hφ]; linear_combination (s * φ.wronskianPoly.eval (u / v) * Wψ) * hpow

/-- Global 2-chart chain rule for `chartDeriv` at every point `z : OnePoint K`. -/
theorem RationalSelfMap.chartDeriv_comp (φ ψ : RationalSelfMap K) (z : OnePoint K) :
    (φ.comp ψ).chartDeriv z = φ.chartDeriv (ψ.evalOnePoint z) * ψ.chartDeriv z := by
  classical
  cases z with
  | coe x =>
    rw [RationalSelfMap.chartDeriv_coe, RationalSelfMap.chartDeriv_coe,
      RationalSelfMap.evalOnePoint_coe]
    simp only [RationalSelfMap.comp_num, RationalSelfMap.comp_den,
      RationalSelfMap.wronskianPoly_comp, eval_mul, eval_homSubst]
    simpa only [one_mul, neg_mul] using chartDeriv_hom_aux φ
      (ψ.num.eval x) (ψ.den.eval x) (ψ.wronskianPoly.eval x) 1 (ψ.not_eval_eq_zero x)
  | infty =>
    have hcomp_deg : (φ.comp ψ).deg = φ.deg * ψ.deg := rationalDegree_comp_eq_mul φ ψ
    have hcomp_num : (φ.comp ψ).num.coeff (φ.comp ψ).deg =
        homEval φ.deg φ.num (ψ.num.coeff ψ.deg) (ψ.den.coeff ψ.deg) := by
      rw [hcomp_deg, RationalSelfMap.comp_num]
      exact coeff_homSubst_mul φ.deg φ.num ψ.num_natDegree_le ψ.den_natDegree_le
    have hcomp_den : (φ.comp ψ).den.coeff (φ.comp ψ).deg =
        homEval φ.deg φ.den (ψ.num.coeff ψ.deg) (ψ.den.coeff ψ.deg) := by
      rw [hcomp_deg, RationalSelfMap.comp_den]
      exact coeff_homSubst_mul φ.deg φ.den ψ.num_natDegree_le ψ.den_natDegree_le
    have hcomp_wron : (φ.comp ψ).wronskianPoly.coeff (2 * (φ.comp ψ).deg - 2) =
        homEval (2 * φ.deg - 2) φ.wronskianPoly (ψ.num.coeff ψ.deg) (ψ.den.coeff ψ.deg) *
          ψ.wronskianPoly.coeff (2 * ψ.deg - 2) := by
      let a := φ.deg - 1; let b := ψ.deg - 1
      have ha : φ.deg = a + 1 := (Nat.sub_add_cancel φ.deg_pos).symm
      have hb : ψ.deg = b + 1 := (Nat.sub_add_cancel ψ.deg_pos).symm
      have hexp : 2 * (φ.comp ψ).deg - 2 = (2 * φ.deg - 2) * ψ.deg + (2 * ψ.deg - 2) := by
        rw [hcomp_deg, ha, hb, show (a + 1) * (b + 1) = a * b + a + b + 1 by ring,
          show 2 * (a + 1) - 2 = 2 * a by omega, show 2 * a * (b + 1) = 2 * (a * b) + 2 * a by ring]
        omega
      rw [hexp, RationalSelfMap.wronskianPoly_comp,
        coeff_mul_add_eq_of_natDegree_le (natDegree_homSubst_le (2 * φ.deg - 2) φ.wronskianPoly
          ψ.num_natDegree_le ψ.den_natDegree_le) ψ.wronskianPoly_natDegree_le,
        coeff_homSubst_mul (2 * φ.deg - 2) φ.wronskianPoly ψ.num_natDegree_le ψ.den_natDegree_le]
    rw [chartDeriv_infty_eq_ite (φ.comp ψ), chartDeriv_infty_eq_ite ψ,
      RationalSelfMap.evalOnePoint_infty, hcomp_num, hcomp_den, hcomp_wron]
    exact chartDeriv_hom_aux φ (ψ.num.coeff ψ.deg) (ψ.den.coeff ψ.deg)
      (ψ.wronskianPoly.coeff (2 * ψ.deg - 2)) (-1) ψ.not_coeff_deg_eq_zero

/-- The chart derivative of `RationalSelfMap.id K` equals `1` everywhere on `OnePoint K`. -/
@[simp] theorem RationalSelfMap.id_chartDeriv (z : OnePoint K) :
    (RationalSelfMap.id K).chartDeriv z = 1 := by
  cases z with
  | infty => rw [(RationalSelfMap.id K).chartDeriv_infty_of_eq (by simp [coeff_one])]; simp
  | coe x =>
    rw [(RationalSelfMap.id K).chartDeriv_coe_of_ne (by simp)]
    simp [RationalSelfMap.wronskianPoly_def, Polynomial.wronskian]

/-- The `n`-step cycle multiplier `∏ k < n, chartDeriv φ (φ^[k] z)` along the orbit of `z`. -/
def RationalSelfMap.cycleMultiplier (φ : RationalSelfMap K) (z : OnePoint K) (n : ℕ) : K :=
  ∏ k ∈ Finset.range n, φ.chartDeriv (φ.evalOnePoint^[k] z)

/-- Definitional formula for `RationalSelfMap.cycleMultiplier`. -/
theorem RationalSelfMap.cycleMultiplier_def (φ : RationalSelfMap K) (z : OnePoint K) (n : ℕ) :
    φ.cycleMultiplier z n = ∏ k ∈ Finset.range n, φ.chartDeriv (φ.evalOnePoint^[k] z) := by
  unfold RationalSelfMap.cycleMultiplier; rfl

/-- The `0`-step cycle multiplier equals `1`. -/
@[simp] theorem RationalSelfMap.cycleMultiplier_zero (φ : RationalSelfMap K) (z : OnePoint K) :
    φ.cycleMultiplier z 0 = 1 := by simp [RationalSelfMap.cycleMultiplier_def]

/-- Recurrence step for `RationalSelfMap.cycleMultiplier`. -/
theorem RationalSelfMap.cycleMultiplier_succ (φ : RationalSelfMap K) (z : OnePoint K) (n : ℕ) :
    φ.cycleMultiplier z (n + 1) =
      φ.chartDeriv (φ.evalOnePoint^[n] z) * φ.cycleMultiplier z n := by
  rw [RationalSelfMap.cycleMultiplier_def, RationalSelfMap.cycleMultiplier_def,
    Finset.prod_range_succ, mul_comm]

/-- The `1`-step cycle multiplier equals `φ.chartDeriv z`. -/
@[simp] theorem RationalSelfMap.cycleMultiplier_one (φ : RationalSelfMap K) (z : OnePoint K) :
    φ.cycleMultiplier z 1 = φ.chartDeriv z := by simp [RationalSelfMap.cycleMultiplier_def]

/-- The cycle multiplier equals the chart derivative of the `n`-th iterate. -/
theorem RationalSelfMap.cycleMultiplier_eq_chartDeriv_iterate (φ : RationalSelfMap K)
    (z : OnePoint K) (n : ℕ) : φ.cycleMultiplier z n = (φ.iterate n).chartDeriv z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [cycleMultiplier_succ, ih, RationalSelfMap.iterate_succ, RationalSelfMap.chartDeriv_comp,
      RationalSelfMap.iterate_evalOnePoint]

/-- Cyclic invariance of the cycle multiplier along a periodic orbit. -/
theorem RationalSelfMap.cycleMultiplier_evalOnePoint (φ : RationalSelfMap K) {z : OnePoint K}
    {n : ℕ} (hz : φ.evalOnePoint^[n] z = z) :
    φ.cycleMultiplier (φ.evalOnePoint z) n = φ.cycleMultiplier z n := by
  rw [RationalSelfMap.cycleMultiplier_def, RationalSelfMap.cycleMultiplier_def]
  have h1 : (∏ k ∈ Finset.range n, φ.chartDeriv (φ.evalOnePoint^[k] (φ.evalOnePoint z))) =
      ∏ k ∈ Finset.range n, φ.chartDeriv (φ.evalOnePoint^[k + 1] z) :=
    Finset.prod_congr rfl fun k _ ↦ by rw [Function.iterate_succ_apply]
  rw [h1]
  rcases eq_or_ne (φ.chartDeriv z) 0 with h0 | hne
  · cases n with
    | zero => simp
    | succ m =>
      rw [Finset.prod_range_succ, hz, h0, mul_zero, Finset.prod_range_succ',
        Function.iterate_zero_apply, h0, mul_zero]
  · refine mul_left_cancel₀ hne ?_
    calc φ.chartDeriv z * (∏ k ∈ Finset.range n, φ.chartDeriv (φ.evalOnePoint^[k + 1] z))
        = (∏ k ∈ Finset.range n, φ.chartDeriv (φ.evalOnePoint^[k + 1] z)) * φ.chartDeriv z :=
          mul_comm _ _
      _ = ∏ k ∈ Finset.range (n + 1), φ.chartDeriv (φ.evalOnePoint^[k] z) :=
          (Finset.prod_range_succ' (fun k ↦ φ.chartDeriv (φ.evalOnePoint^[k] z)) n).symm
      _ = (∏ k ∈ Finset.range n, φ.chartDeriv (φ.evalOnePoint^[k] z)) *
            φ.chartDeriv (φ.evalOnePoint^[n] z) := Finset.prod_range_succ _ n
      _ = φ.chartDeriv z * (∏ k ∈ Finset.range n, φ.chartDeriv (φ.evalOnePoint^[k] z)) := by
          rw [hz, mul_comm]

end Section3

/-! ### Section 4: `GL₂(K)` and `PGL₂(K)` Conjugacy Invariance of Cycle Multipliers -/

section Section4

variable {K : Type*} [Field K]

/-- Möbius conjugation `A ∘ φ ∘ A⁻¹` of `φ : RationalSelfMap K` by `A : GL (Fin 2) K`. -/
def RationalSelfMap.conjugateGL (A : GL (Fin 2) K) (φ : RationalSelfMap K) : RationalSelfMap K :=
  (RationalSelfMap.ofGL A).comp (φ.comp (RationalSelfMap.ofGL A⁻¹))

/-- Definitional formula for `RationalSelfMap.conjugateGL`. -/
theorem RationalSelfMap.conjugateGL_def (A : GL (Fin 2) K) (φ : RationalSelfMap K) :
    φ.conjugateGL A = (RationalSelfMap.ofGL A).comp (φ.comp (RationalSelfMap.ofGL A⁻¹)) := by
  unfold RationalSelfMap.conjugateGL; rfl

/-- Möbius conjugation intertwines `evalOnePoint` with the `GL(2, K)` action on `OnePoint K`. -/
theorem RationalSelfMap.conjugateGL_evalOnePoint [DecidableEq K] (A : GL (Fin 2) K)
    (φ : RationalSelfMap K) (z : OnePoint K) :
    (φ.conjugateGL A).evalOnePoint (A • z) = A • φ.evalOnePoint z := by
  rw [RationalSelfMap.conjugateGL_def]; simp [inv_smul_smul]

private theorem ofGL_chartDeriv_inv_mul [DecidableEq K] (A : GL (Fin 2) K) (w : OnePoint K) :
    (RationalSelfMap.ofGL A).chartDeriv (A⁻¹ • w) * (RationalSelfMap.ofGL A⁻¹).chartDeriv w =
      1 := by
  have h1 :=
    (RationalSelfMap.chartDeriv_comp (RationalSelfMap.ofGL A) (RationalSelfMap.ofGL A⁻¹) w).symm
  rw [RationalSelfMap.ofGL_evalOnePoint] at h1
  rw [h1, RationalSelfMap.ofGL_mul, mul_inv_cancel, RationalSelfMap.ofGL_one,
    RationalSelfMap.id_chartDeriv]

private theorem conjugateGL_iterate_evalOnePoint [DecidableEq K] (A : GL (Fin 2) K)
    (φ : RationalSelfMap K) (z : OnePoint K) (k : ℕ) :
    (φ.conjugateGL A).evalOnePoint^[k] (A • z) = A • (φ.evalOnePoint^[k] z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      RationalSelfMap.conjugateGL_evalOnePoint]

private theorem conjugateGL_chartDeriv [DecidableEq K] (A : GL (Fin 2) K)
    (φ : RationalSelfMap K) (z : OnePoint K) :
    (φ.conjugateGL A).chartDeriv (A • z) =
      (RationalSelfMap.ofGL A).chartDeriv (φ.evalOnePoint z) *
        φ.chartDeriv z * (RationalSelfMap.ofGL A⁻¹).chartDeriv (A • z) := by
  rw [RationalSelfMap.conjugateGL_def, RationalSelfMap.chartDeriv_comp,
    RationalSelfMap.chartDeriv_comp]
  simp only [RationalSelfMap.comp_evalOnePoint, RationalSelfMap.ofGL_evalOnePoint, inv_smul_smul]
  ring

/-- `GL₂(K)` Möbius-conjugacy invariance of periodic cycle multipliers on `ℙ¹(K)`. -/
theorem periodicMultiplier_conjugacyInvariant [DecidableEq K] (A : GL (Fin 2) K)
    (φ : RationalSelfMap K) (z : OnePoint K) (n : ℕ) (hz : φ.evalOnePoint^[n] z = z) :
    (φ.conjugateGL A).cycleMultiplier (A • z) n = φ.cycleMultiplier z n := by
  rw [RationalSelfMap.cycleMultiplier_def, RationalSelfMap.cycleMultiplier_def]
  let g : ℕ → K := fun k ↦ (RationalSelfMap.ofGL A⁻¹).chartDeriv (A • (φ.evalOnePoint^[k] z))
  have hg_ne : ∀ k, g k ≠ 0 :=
    fun k ↦ right_ne_zero_of_mul_eq_one (ofGL_chartDeriv_inv_mul A (A • (φ.evalOnePoint^[k] z)))
  have hterm : ∀ k ∈ Finset.range n,
      (φ.conjugateGL A).chartDeriv ((φ.conjugateGL A).evalOnePoint^[k] (A • z)) =
        (g (k + 1))⁻¹ * φ.chartDeriv (φ.evalOnePoint^[k] z) * g k := fun k _ ↦ by
    rw [conjugateGL_iterate_evalOnePoint, conjugateGL_chartDeriv,
      ← Function.iterate_succ_apply' φ.evalOnePoint k z]
    have hinv := ofGL_chartDeriv_inv_mul A (A • (φ.evalOnePoint^[k + 1] z))
    rw [inv_smul_smul] at hinv; rw [eq_inv_of_mul_eq_one_left hinv]
  have hsplit : (∏ k ∈ Finset.range n,
      (g (k + 1))⁻¹ * φ.chartDeriv (φ.evalOnePoint^[k] z) * g k) =
      (∏ k ∈ Finset.range n, (g (k + 1))⁻¹ * g k) *
        (∏ k ∈ Finset.range n, φ.chartDeriv (φ.evalOnePoint^[k] z)) := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun k _ ↦ by ring
  have hteles : (∏ k ∈ Finset.range n, (g (k + 1))⁻¹ * g k) = 1 := by
    have hprod : ∀ m, (∏ k ∈ Finset.range m, (g (k + 1))⁻¹ * g k) = (g m)⁻¹ * g 0 := fun m ↦ by
      induction m with
      | zero => simp [hg_ne 0]
      | succ m ih => rw [Finset.prod_range_succ, ih]; field_simp [hg_ne m]
    rw [hprod n, show g n = g 0 by dsimp [g]; rw [hz], inv_mul_cancel₀ (hg_ne 0)]
  rw [Finset.prod_congr rfl hterm, hsplit, hteles, one_mul]

private theorem wronskianPoly_scale (φ : RationalSelfMap K) (c : K) (hc : c ≠ 0) :
    (φ.scale c hc).wronskianPoly = C (c ^ 2) * φ.wronskianPoly := by
  simp only [RationalSelfMap.wronskianPoly_def, RationalSelfMap.scale_num,
    RationalSelfMap.scale_den, Polynomial.wronskian, derivative_C_mul, map_pow]; ring

/-- Nonzero scalar rescaling preserves `chartDeriv` everywhere on `OnePoint K`. -/
@[simp] theorem RationalSelfMap.scale_chartDeriv (φ : RationalSelfMap K) (c : K) (hc : c ≠ 0)
    (z : OnePoint K) : (φ.scale c hc).chartDeriv z = φ.chartDeriv z := by
  classical
  cases z with
  | infty =>
    by_cases h : φ.den.coeff φ.deg = 0
    · rw [RationalSelfMap.chartDeriv_infty_of_eq (φ.scale c hc) (by simp [h]),
        φ.chartDeriv_infty_of_eq h]
      simp only [scale_deg, scale_num, scale_den, coeff_C_mul, mul_div_mul_left _ _ hc]
    · rw [RationalSelfMap.chartDeriv_infty_of_ne (φ.scale c hc) (by simp [h, hc]),
        φ.chartDeriv_infty_of_ne h]
      simp only [scale_deg, scale_num, scale_den, coeff_C_mul]; field_simp [hc, h]
  | coe x =>
    by_cases h : φ.den.eval x = 0
    · rw [RationalSelfMap.chartDeriv_coe_of_eq (φ.scale c hc) (by simp [h]),
        φ.chartDeriv_coe_of_eq h, wronskianPoly_scale]
      simp only [scale_num, eval_mul, eval_C]
      field_simp [hc, (fun h0 ↦ φ.not_eval_eq_zero x ⟨h0, h⟩)]
    · rw [RationalSelfMap.chartDeriv_coe_of_ne (φ.scale c hc) (by simp [h, hc]),
        φ.chartDeriv_coe_of_ne h, wronskianPoly_scale]
      simp only [scale_den, eval_mul, eval_C]; field_simp [hc, h]

private theorem scalar_mul_eq_smul (u : Kˣ) (A : GL (Fin 2) K) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) u * A = u • A := by ext i j; simp [Units.smul_def]

private theorem mul_scalar_eq_smul (A : GL (Fin 2) K) (u : Kˣ) :
    A * Matrix.GeneralLinearGroup.scalar (Fin 2) u = u • A := by
  ext i j; simp [Units.smul_def, mul_comm]

private theorem smul_gl_inv (u : Kˣ) (A : GL (Fin 2) K) : (u • A)⁻¹ = u⁻¹ • A⁻¹ := by
  rw [← scalar_mul_eq_smul, mul_inv_rev, ← map_inv, mul_scalar_eq_smul]

private theorem ofGL_scalar_smul (u : Kˣ) (A : GL (Fin 2) K) :
    RationalSelfMap.ofGL (u • A) = (RationalSelfMap.ofGL A).scale u.1 u.ne_zero := by
  have hcoe : ((u • A : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
      u.1 • (A : Matrix (Fin 2) (Fin 2) K) := rfl
  apply RationalSelfMap.ext
  · rw [RationalSelfMap.ofGL_num, RationalSelfMap.scale_num, RationalSelfMap.ofGL_num, hcoe]
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul]; ring
  · rw [RationalSelfMap.ofGL_den, RationalSelfMap.scale_den, RationalSelfMap.ofGL_den, hcoe]
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul]; ring

private theorem scale_comp_left (φ ψ : RationalSelfMap K) (c : K) (hc : c ≠ 0) :
    (φ.scale c hc).comp ψ = (φ.comp ψ).scale c hc := by
  apply RationalSelfMap.ext <;>
    simp [RationalSelfMap.comp_num, RationalSelfMap.comp_den, RationalSelfMap.scale_num,
      RationalSelfMap.scale_den, RationalSelfMap.scale_deg, homSubst_C_mul]

private theorem homSubst_scale_right {R : Type*} [CommRing R] (d : ℕ) (f P Q : Polynomial R)
    (c : R) : homSubst d f (C c * P) (C c * Q) = C (c ^ d) * homSubst d f P Q := by
  simp only [homSubst_def, Finset.mul_sum, map_pow]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hpow : C c ^ i * C c ^ (d - i) = C c ^ d := by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  calc C (f.coeff i) * (C c * P) ^ i * (C c * Q) ^ (d - i)
      = (C c ^ i * C c ^ (d - i)) * (C (f.coeff i) * P ^ i * Q ^ (d - i)) := by
        rw [mul_pow, mul_pow]; ring
    _ = C c ^ d * (C (f.coeff i) * P ^ i * Q ^ (d - i)) := by rw [hpow]

private theorem comp_scale_right (φ ψ : RationalSelfMap K) (c : K) (hc : c ≠ 0) :
    φ.comp (ψ.scale c hc) = (φ.comp ψ).scale (c ^ φ.deg) (pow_ne_zero _ hc) := by
  apply RationalSelfMap.ext <;>
    simp [RationalSelfMap.comp_num, RationalSelfMap.comp_den, RationalSelfMap.scale_num,
      RationalSelfMap.scale_den, homSubst_scale_right]

/-- Scalar invariance of Möbius conjugation for `evalOnePoint`. -/
theorem RationalSelfMap.conjugateGL_scalar_evalOnePoint (u : Kˣ) (A : GL (Fin 2) K)
    (φ : RationalSelfMap K) (z : OnePoint K) :
    (φ.conjugateGL (u • A)).evalOnePoint z = (φ.conjugateGL A).evalOnePoint z := by
  rw [RationalSelfMap.conjugateGL_def, RationalSelfMap.conjugateGL_def, smul_gl_inv,
    ofGL_scalar_smul u A, ofGL_scalar_smul u⁻¹ A⁻¹]; simp

/-- Scalar invariance of Möbius conjugation for `chartDeriv`. -/
theorem RationalSelfMap.conjugateGL_scalar_chartDeriv (u : Kˣ) (A : GL (Fin 2) K)
    (φ : RationalSelfMap K) (z : OnePoint K) :
    (φ.conjugateGL (u • A)).chartDeriv z = (φ.conjugateGL A).chartDeriv z := by
  rw [RationalSelfMap.conjugateGL_def, RationalSelfMap.conjugateGL_def, smul_gl_inv,
    ofGL_scalar_smul u A, ofGL_scalar_smul u⁻¹ A⁻¹, comp_scale_right, comp_scale_right,
    scale_comp_left, RationalSelfMap.scale_chartDeriv, RationalSelfMap.scale_chartDeriv]

/-- Scalar invariance of Möbius conjugation for `cycleMultiplier`. -/
theorem RationalSelfMap.conjugateGL_scalar_cycleMultiplier (u : Kˣ) (A : GL (Fin 2) K)
    (φ : RationalSelfMap K) (z : OnePoint K) (n : ℕ) :
    (φ.conjugateGL (u • A)).cycleMultiplier z n = (φ.conjugateGL A).cycleMultiplier z n := by
  have hit : ∀ k : ℕ, (φ.conjugateGL (u • A)).evalOnePoint^[k] z =
      (φ.conjugateGL A).evalOnePoint^[k] z := fun k ↦ by
    induction k with
    | zero => rfl
    | succ m ih => simp [Function.iterate_succ_apply', ih, conjugateGL_scalar_evalOnePoint]
  rw [RationalSelfMap.cycleMultiplier_def, RationalSelfMap.cycleMultiplier_def]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [hit k, conjugateGL_scalar_chartDeriv]

/-- `PGL(2, K)`-descended cycle multiplier of a Möbius conjugate of `φ`. -/
def RationalSelfMap.conjugateCycleMultiplier (g : PGL(2, K))
    (φ : RationalSelfMap K) (z : OnePoint K) (n : ℕ) : K :=
  Quotient.liftOn' g (fun A ↦ (φ.conjugateGL A).cycleMultiplier z n) fun A B hab ↦ by
    rw [QuotientGroup.leftRel_apply, Matrix.GeneralLinearGroup.center_eq_range_scalar] at hab
    rcases hab with ⟨u, hu⟩
    have hB : B = u • A := by
      calc B = A * (A⁻¹ * B) := by group
        _ = A * Matrix.GeneralLinearGroup.scalar (Fin 2) u := by rw [← hu]
        _ = u • A := mul_scalar_eq_smul A u
    rw [hB, RationalSelfMap.conjugateGL_scalar_cycleMultiplier]

/-- Formula for `RationalSelfMap.conjugateCycleMultiplier` on a `GL(2, K)` representative. -/
@[simp] theorem RationalSelfMap.conjugateCycleMultiplier_mk (A : GL (Fin 2) K)
    (φ : RationalSelfMap K) (z : OnePoint K) (n : ℕ) :
    φ.conjugateCycleMultiplier (Matrix.ProjGenLinGroup.mk A) z n =
      (φ.conjugateGL A).cycleMultiplier z n := by
  unfold RationalSelfMap.conjugateCycleMultiplier; rfl

/-- `PGL₂(K)` Möbius-conjugacy invariance of periodic cycle multipliers on `ℙ¹(K)`, using
`OnePoint.instMulActionPGL`. -/
theorem RationalSelfMap.periodicMultiplier_pglInvariant [DecidableEq K]
    (g : PGL(2, K)) (φ : RationalSelfMap K) (z : OnePoint K) (n : ℕ)
    (hz : φ.evalOnePoint^[n] z = z) :
    φ.conjugateCycleMultiplier g (g • z) n = φ.cycleMultiplier z n := by
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk A =>
  rw [OnePoint.pglMk_smul, RationalSelfMap.conjugateCycleMultiplier_mk]
  exact periodicMultiplier_conjugacyInvariant A φ z n hz

end Section4

end

end PaperLib.Dynamics

end
