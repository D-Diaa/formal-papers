/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Conic.RealZeroPolynomial
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder

import PaperLib.Analysis.Interlacing.Wagner
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Analytic.Polynomial
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Nuij–Renegar Smoothing and Netzer–Sanyal Strict Quasi-Concavity

Develops Renegar's directional derivative, the affine Nuij–Renegar smoothing operator on real-zero
polynomials, multiplicity reduction and iterated smoothing, and the Netzer–Sanyal strict
quasi-concavity theorem on bounded smooth rigidly convex sets under standard Lean axioms,

- `\label{rs:def:renegar_smoothing}`, `\label{rs:prop:euler_and_homogenize}`:
  `MvPolynomial.renegarDerivDeg`, `MvPolynomial.renegarDeriv`, `MvPolynomial.renegarSmoothDeg`,
  `MvPolynomial.renegarSmooth`, `MvPolynomial.homogenizePoly`,
  `MvPolynomial.renegarDeriv_eq_sub_sum_X_mul_pderiv`,
  `MvPolynomial.homogenizePoly_renegarSmooth`.
- `\label{rs:thm:renegar_smoothing_properties}`: `MvPolynomial.isRealZero_renegarSmooth`,
  `MvPolynomial.rigidlyConvexSet_subset_renegarSmooth`,
  `MvPolynomial.isBounded_rigidlyConvexSet_renegarSmooth`,
  `MvPolynomial.rootMultiplicity_rayPoly_renegarSmooth_of_isRoot`,
  `MvPolynomial.isSmoothRealZero_renegarSmooth`,
  `MvPolynomial.isSmoothRealZero_iterate_renegarSmooth`.
- `\label{rs:thm:netzer_sanyal}`: `MvPolynomial.hessianMatrix_eval_ofLp_apply`,
  `MvPolynomial.strictlyQuasiConcave_of_isSmoothRealZero`.
- `\label{rs:prop:witnesses}`: `MvPolynomial.unitBallPoly`, `MvPolynomial.unitSquarePoly`,
  `MvPolynomial.unitStripPoly`, `MvPolynomial.unitStripPoly_boundedness_sharpness`.
-/

public section

open scoped Matrix

namespace MvPolynomial

/-! ### Renegar derivative, Nuij–Renegar smoothing, and radial homogenization bridge -/
/-- Degree-`d` Renegar derivative `(∂_{X_0} homogenize d p)(1, X)` of `p : MvPolynomial ι ℝ`. -/
noncomputable def renegarDerivDeg {ι : Type*} (d : ℕ) (p : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
    MvPolynomial.aeval (fun o : Option ι ↦ Option.elim o 1 X) (pderiv (none : Option ι)
    (homogenize d p))

/-- Unfolded formula for `renegarDerivDeg`. -/
theorem renegarDerivDeg_def {ι : Type*} (d : ℕ) (p : MvPolynomial ι ℝ) : renegarDerivDeg d p =
    MvPolynomial.aeval (fun o : Option ι ↦ Option.elim o 1 X)
      (pderiv (none : Option ι) (homogenize d p)) := by rfl

/-- Renegar derivative `renegarDerivDeg p.totalDegree p` of `p : MvPolynomial ι ℝ`. -/
noncomputable def renegarDeriv {ι : Type*} (p : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
    renegarDerivDeg p.totalDegree p

/-- Unfolded formula for `renegarDeriv`. -/
theorem renegarDeriv_def {ι : Type*} (p : MvPolynomial ι ℝ) :
    renegarDeriv p = renegarDerivDeg p.totalDegree p := by rfl

/-- When `p.totalDegree = d`, `renegarDeriv p` coincides with `renegarDerivDeg d p`. -/
theorem renegarDeriv_eq_renegarDerivDeg {ι : Type*} {p : MvPolynomial ι ℝ} {d : ℕ} (hd :
    p.totalDegree = d) : renegarDeriv p = renegarDerivDeg d p := by rw [renegarDeriv_def, hd]

private lemma pderiv_none_rename_some {ι : Type*} (q : MvPolynomial ι ℝ) : pderiv (none : Option
    ι) (rename some q) = 0 := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add q₁ q₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X q₁ i h₁ =>
    rw [map_mul, rename_X, pderiv_mul, h₁, pderiv_X_of_ne (Option.some_ne_none i)]; simp

private lemma renegarDerivDeg_eq_sum_monomial {ι : Type*} (d : ℕ) (p : MvPolynomial ι ℝ) :
    renegarDerivDeg d p = ∑ m ∈ p.support, monomial m (((d - ∑ i ∈ m.support, m i : ℕ) : ℝ) *
    p.coeff m) := by
  rw [renegarDerivDeg_def, homogenize_def, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [pderiv_mul, pderiv_pow, pderiv_X_self, mul_one, pderiv_none_rename_some, mul_zero, add_zero,
    map_mul, map_mul, map_natCast, map_pow, aeval_X, Option.elim_none, one_pow, mul_one,
    aeval_rename, Function.comp_def]
  simp only [Option.elim_some, aeval_X_left_apply, ← C_eq_natCast, C_mul_monomial]

private lemma coeff_sum_monomial_support {ι : Type*} (p : MvPolynomial ι ℝ) (c : (ι →₀ ℕ) → ℝ)
    (m : ι →₀ ℕ) :
    (∑ m' ∈ p.support, monomial m' (c m' * p.coeff m')).coeff m = c m * p.coeff m := by
  classical
  rw [coeff_sum]; by_cases hm : m ∈ p.support
  · rw [Finset.sum_eq_single m (fun m' _ hm' ↦ by simp [coeff_monomial, hm'])
      (fun h ↦ (h hm).elim)]; simp [coeff_monomial]
  · rw [Finset.sum_eq_zero fun m' hm' ↦ by
      simp [coeff_monomial, show m' ≠ m from fun heq ↦ hm (heq ▸ hm')],
      notMem_support_iff.mp hm, mul_zero]

/-- Coefficient of `m` in `renegarDerivDeg d p` equals `(d - |m|) * p.coeff m`. -/
theorem coeff_renegarDerivDeg {ι : Type*} (d : ℕ) (p : MvPolynomial ι ℝ) (m : ι →₀ ℕ) :
    (renegarDerivDeg d p).coeff m = ((d - ∑ i ∈ m.support, m i : ℕ) : ℝ) * p.coeff m := by
  rw [renegarDerivDeg_eq_sum_monomial, coeff_sum_monomial_support]

private lemma X_mul_pderiv_monomial_aux {ι : Type*} (i : ι) (m : ι →₀ ℕ) (c : ℝ) : (X i :
    MvPolynomial ι ℝ) * pderiv i (monomial m c) = monomial m ((m i : ℝ) * c) := by
  classical
  rw [pderiv_monomial, X, monomial_mul_monomial]; rcases eq_or_ne (m i) 0 with h0 | hpos
  · simp [h0]
  · rw [add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hpos)), one_mul,
      mul_comm]

/-- Euler's differential identity for `renegarDerivDeg` when `p.totalDegree ≤ d`. -/
theorem renegarDerivDeg_eq_sub_sum_X_mul_pderiv {ι : Type*} [Fintype ι] {d : ℕ} {p : MvPolynomial
    ι ℝ} (hd : p.totalDegree ≤ d) : renegarDerivDeg d p = (d : MvPolynomial ι ℝ) * p - ∑ i : ι, X
    i * pderiv i p := by
  classical
  ext m
  have heuler : (∑ i : ι, X i * pderiv i p).coeff m = (∑ i ∈ m.support, m i : ℝ) * p.coeff m := by
    conv_lhs => rw [p.as_sum]
    simp_rw [map_sum, Finset.mul_sum, Finset.sum_comm (s := Finset.univ) (t := p.support),
      X_mul_pderiv_monomial_aux]
    have hinner : ∀ m' ∈ p.support, (∑ i : ι, monomial m' ((m' i : ℝ) * p.coeff m')) = monomial m'
      ((∑ i ∈ m'.support, m' i : ℝ) * p.coeff m') := fun m' _ ↦ by
      rw [← map_sum, ← Finset.sum_mul]; congr 2
      exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
        rw [Finsupp.notMem_support_iff.mp hi, Nat.cast_zero]).symm
    rw [Finset.sum_congr rfl hinner, coeff_sum_monomial_support]
  rw [coeff_renegarDerivDeg, coeff_sub, ← C_eq_natCast, coeff_C_mul, heuler]
  by_cases hm : m ∈ p.support
  · have hle : (∑ i ∈ m.support, m i) ≤ d := (Finset.le_sup (f := fun s : ι →₀ ℕ ↦ s.sum fun _ e ↦
      e) hm).trans hd
    rw [Nat.cast_sub hle, Nat.cast_sum]; ring
  · rw [notMem_support_iff.mp hm]; ring

/-- Euler identity: `renegarDeriv p = p.totalDegree * p - ∑ i, X i * pderiv i p`. -/
theorem renegarDeriv_eq_sub_sum_X_mul_pderiv {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℝ) :
    renegarDeriv p = (p.totalDegree : MvPolynomial ι ℝ) * p - ∑ i : ι, X i * pderiv i p :=
    renegarDerivDeg_eq_sub_sum_X_mul_pderiv le_rfl

/-- Degree-`d` Nuij–Renegar smoothing `p + C ε * renegarDerivDeg d p`. -/
noncomputable def renegarSmoothDeg {ι : Type*} (d : ℕ) (ε : ℝ) (p : MvPolynomial ι ℝ) :
    MvPolynomial ι ℝ := p + C ε * renegarDerivDeg d p

/-- Unfolded formula for `renegarSmoothDeg`. -/
theorem renegarSmoothDeg_def {ι : Type*} (d : ℕ) (ε : ℝ) (p : MvPolynomial ι ℝ) :
    renegarSmoothDeg d ε p = p + C ε * renegarDerivDeg d p := by rfl

/-- Nuij–Renegar smoothing `renegarSmoothDeg p.totalDegree ε p` of `p : MvPolynomial ι ℝ`. -/
noncomputable def renegarSmooth {ι : Type*} (ε : ℝ) (p : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
    renegarSmoothDeg p.totalDegree ε p

/-- Unfolded formula for `renegarSmooth`. -/
theorem renegarSmooth_def {ι : Type*} (ε : ℝ) (p : MvPolynomial ι ℝ) :
    renegarSmooth ε p = renegarSmoothDeg p.totalDegree ε p := by rfl

/-- At `ε = 0`, `renegarSmoothDeg d 0 p = p`. -/
@[simp, grind =] theorem renegarSmoothDeg_zero {ι : Type*} (d : ℕ) (p : MvPolynomial ι ℝ) :
    renegarSmoothDeg d 0 p = p := by simp [renegarSmoothDeg]

/-- At `ε = 0`, `renegarSmooth 0 p = p`. -/
@[simp, grind =] theorem renegarSmooth_zero {ι : Type*} (p : MvPolynomial ι ℝ) :
    renegarSmooth 0 p = p := by simp [renegarSmooth]

/-- When `p.totalDegree = d`, `renegarSmooth ε p = renegarSmoothDeg d ε p`. -/
theorem renegarSmooth_eq_renegarSmoothDeg {ι : Type*} {p : MvPolynomial ι ℝ} {d : ℕ}
    (hd : p.totalDegree = d) (ε : ℝ) : renegarSmooth ε p = renegarSmoothDeg d ε p := by
  rw [renegarSmooth_def, hd]

/-- Coefficient of `m` in `renegarSmoothDeg d ε p` equals `(1 + ε * (d - |m|)) * p.coeff m`. -/
theorem coeff_renegarSmoothDeg {ι : Type*} (d : ℕ) (ε : ℝ) (p : MvPolynomial ι ℝ) (m : ι →₀ ℕ) :
    (renegarSmoothDeg d ε p).coeff m =
      (1 + ε * ((d - ∑ i ∈ m.support, m i : ℕ) : ℝ)) * p.coeff m := by
  rw [renegarSmoothDeg_def, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul,
    coeff_renegarDerivDeg]; ring

private lemma support_renegarSmoothDeg_subset {ι : Type*} (d : ℕ) (ε : ℝ) (p : MvPolynomial ι ℝ) :
    (renegarSmoothDeg d ε p).support ⊆ p.support := fun m hm ↦ by
  rw [mem_support_iff, coeff_renegarSmoothDeg] at hm
  exact mem_support_iff.mpr (right_ne_zero_of_mul hm)

private lemma support_renegarSmoothDeg_eq {ι : Type*} (d : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (p :
    MvPolynomial ι ℝ) : (renegarSmoothDeg d ε p).support = p.support := by
  ext m; simp only [mem_support_iff, coeff_renegarSmoothDeg, mul_ne_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by positivity, h⟩⟩

/-- Degree-`d` homogenized univariate slice polynomial `u ↦ (homogenize d p)(u, x)`. -/
noncomputable def homogenizePoly {ι : Type*} (d : ℕ) (p : MvPolynomial ι ℝ) (x : ι → ℝ) :
    Polynomial ℝ := MvPolynomial.aeval (fun o : Option ι ↦ Option.elim o Polynomial.X (fun i ↦
    Polynomial.C (x i))) (homogenize d p)

/-- Unfolded formula for `homogenizePoly`. -/
theorem homogenizePoly_def {ι : Type*} (d : ℕ) (p : MvPolynomial ι ℝ) (x : ι → ℝ) :
    homogenizePoly d p x = MvPolynomial.aeval
      (fun o : Option ι ↦ Option.elim o Polynomial.X (fun i ↦ Polynomial.C (x i)))
      (homogenize d p) := by rfl

/-- Evaluating `homogenizePoly d p x` at `u` gives `eval (Option.elim · u x) (homogenize d p)`. -/
@[simp, grind =] theorem eval_homogenizePoly {ι : Type*} (d : ℕ) (p : MvPolynomial ι ℝ) (x : ι →
    ℝ) (u : ℝ) : Polynomial.eval u (homogenizePoly d p x) = eval (fun o ↦ Option.elim o u x)
    (homogenize d p) := by
  have hgen : ∀ q : MvPolynomial (Option ι) ℝ, Polynomial.eval u (MvPolynomial.aeval (fun o :
    Option ι ↦ Option.elim o Polynomial.X (fun i ↦ Polynomial.C (x i))) q) = eval (fun o ↦
    Option.elim o u x) q := fun q ↦ by
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add q₁ q₂ h₁ h₂ => simp only [map_add, Polynomial.eval_add, h₁, h₂]
    | mul_X q₁ o h₁ =>
      simp only [map_mul, aeval_X, Polynomial.eval_mul, eval_X, h₁]; cases o <;> simp
  exact hgen (homogenize d p)

private lemma homogenizePoly_eq_linePoly {ι : Type*} (d : ℕ) (p : MvPolynomial ι ℝ) (x : ι → ℝ) :
    homogenizePoly d p x = linePoly (homogenize d p) (fun o ↦ Option.elim o 1 0) (fun o ↦
    Option.elim o 0 (-x)) := Polynomial.funext fun u ↦ by
    rw [eval_homogenizePoly, eval_linePoly]
    exact congrArg (fun z ↦ eval z _) (by ext o; cases o <;> simp)

/-- Homogenization radial bridge: `homogenizePoly d (renegarSmoothDeg d ε p) x` equals
`Polynomial.radialSmooth ε (homogenizePoly d p x)`. -/
theorem homogenizePoly_renegarSmoothDeg {ι : Type*} (d : ℕ) (ε : ℝ) (p : MvPolynomial ι ℝ) (x : ι
    → ℝ) : homogenizePoly d (renegarSmoothDeg d ε p) x = Polynomial.radialSmooth ε (homogenizePoly
    d p x) := by
  have hsum_rad : ∀ (s : Finset (ι →₀ ℕ)) (F : (ι →₀ ℕ) → Polynomial ℝ), Polynomial.radialSmooth ε
    (∑ a ∈ s, F a) = ∑ a ∈ s, Polynomial.radialSmooth ε (F a) := by
    intro s F; ext k; rw [Polynomial.coeff_radialSmooth, ← Polynomial.lcoeff_apply, map_sum,
      ← Polynomial.lcoeff_apply, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [Polynomial.lcoeff_apply, Polynomial.lcoeff_apply, Polynomial.coeff_radialSmooth]
  have hsup : homogenize d (renegarSmoothDeg d ε p) = ∑ m ∈ p.support, X none ^ (d - ∑ i ∈
    m.support, m i) * rename some (monomial m ((renegarSmoothDeg d ε p).coeff m)) := by
    rw [homogenize_def]; exact Finset.sum_subset (support_renegarSmoothDeg_subset d ε p)
      fun m _ hm ↦ by rw [notMem_support_iff.mp hm, monomial_zero, map_zero, mul_zero]
  rw [homogenizePoly_def, hsup, homogenizePoly_def, homogenize_def, map_sum, map_sum, hsum_rad]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  set k : ℕ := d - ∑ i ∈ m.support, m i; ext j
  rw [Polynomial.coeff_radialSmooth, map_mul, map_mul, map_pow, aeval_X, Option.elim_none,
    aeval_rename, aeval_rename, Function.comp_def]
  simp only [Option.elim_some, aeval_monomial, Polynomial.algebraMap_eq, coeff_renegarSmoothDeg,
    Finsupp.prod]
  have hconst : (∏ a ∈ m.support, (Polynomial.C (x a)) ^ m a) =
      Polynomial.C (∏ a ∈ m.support, x a ^ m a) := by simp_rw [← Polynomial.C_pow, ← map_prod]
  rw [hconst, ← Polynomial.C_mul, ← Polynomial.C_mul, mul_comm (Polynomial.X ^ k), mul_comm
    (Polynomial.X ^ k), Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with hjk <;> [subst hjk; skip] <;> ring

/-! ### Preservation properties and ray-root multiplicity reduction -/
/-- For `0 ≤ ε`, `(renegarSmoothDeg d ε p).totalDegree = p.totalDegree`. -/
theorem totalDegree_renegarSmoothDeg {ι : Type*} (d : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (p : MvPolynomial ι
    ℝ) : (renegarSmoothDeg d ε p).totalDegree = p.totalDegree := by
  simp only [totalDegree, support_renegarSmoothDeg_eq d hε p]

/-- For `0 ≤ ε`, `(renegarSmooth ε p).totalDegree = p.totalDegree`. -/
theorem totalDegree_renegarSmooth {ι : Type*} {ε : ℝ} (hε : 0 ≤ ε) (p : MvPolynomial ι ℝ) :
    (renegarSmooth ε p).totalDegree = p.totalDegree :=
  totalDegree_renegarSmoothDeg p.totalDegree hε p

/-- Homogenization radial bridge specialized to `d = p.totalDegree`. -/
theorem homogenizePoly_renegarSmooth {ι : Type*} (ε : ℝ) (p : MvPolynomial ι ℝ) (x : ι → ℝ) :
    homogenizePoly p.totalDegree (renegarSmooth ε p) x = Polynomial.radialSmooth ε (homogenizePoly
    p.totalDegree p x) := homogenizePoly_renegarSmoothDeg p.totalDegree ε p x

/-- Value of `renegarSmoothDeg d ε p` at `0` equals `(1 + ε * d) * eval 0 p`. -/
theorem eval_zero_renegarSmoothDeg {ι : Type*} (d : ℕ) (ε : ℝ) (p : MvPolynomial ι ℝ) :
    eval 0 (renegarSmoothDeg d ε p) = (1 + ε * (d : ℝ)) * eval 0 p := by
  simp only [eval_zero, constantCoeff_eq, coeff_renegarSmoothDeg, Finsupp.support_zero,
    Finset.sum_empty, tsub_zero]

/-- Value of `renegarSmooth ε p` at `0` equals `(1 + ε * p.totalDegree) * eval 0 p`. -/
theorem eval_zero_renegarSmooth {ι : Type*} (ε : ℝ) (p : MvPolynomial ι ℝ) :
    eval 0 (renegarSmooth ε p) = (1 + ε * (p.totalDegree : ℝ)) * eval 0 p :=
  eval_zero_renegarSmoothDeg p.totalDegree ε p

private lemma splits_comp_X_add_C {f : Polynomial ℝ} (hf : f.Splits) (a : ℝ) :
    (f.comp (Polynomial.X + Polynomial.C a)).Splits := by
  rcases eq_or_ne f 0 with rfl | _; · simp [Polynomial.Splits.zero]
  rw [hf.eq_prod_roots, Polynomial.mul_comp, Polynomial.C_comp]
  refine (Polynomial.Splits.C _).mul ?_
  induction f.roots using Multiset.induction_on with
  | empty => simp
  | cons r t ih =>
    have hlin : (Polynomial.X - Polynomial.C r).comp (Polynomial.X + Polynomial.C a) =
        Polynomial.X - Polynomial.C (r - a) := by simp; ring
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.mul_comp, hlin]
    exact (Polynomial.Splits.X_sub_C _).mul ih

/-- If `p.IsRealZero`, `p.totalDegree ≤ d`, and `0 < ε`, `renegarSmoothDeg d ε p` is real-zero. -/
theorem isRealZero_renegarSmoothDeg {ι : Type*} {p : MvPolynomial ι ℝ} {d : ℕ} (hp : p.IsRealZero)
    (hd : p.totalDegree ≤ d) {ε : ℝ} (hε : 0 < ε) : (renegarSmoothDeg d ε p).IsRealZero := by
  have hq0 : 0 < eval 0 (renegarSmoothDeg d ε p) := by
    rw [eval_zero_renegarSmoothDeg]; exact mul_pos (by positivity) hp.eval_zero_pos
  have hqd : (renegarSmoothDeg d ε p).totalDegree ≤ d := (totalDegree_renegarSmoothDeg d hε.le
    p).trans_le hd
  rw [isRealZero_iff_isHyperbolic_homogenize hq0 hqd]
  have hHp := (isRealZero_iff_isHyperbolic_homogenize hp.eval_zero_pos hd).mp hp
  rw [isHyperbolic_iff] at hHp ⊢; refine ⟨isHomogeneous_homogenize hqd,
    by rw [eval_homogenize_one_zero]; exact hq0.ne', fun y ↦ ?_⟩
  let x : ι → ℝ := fun i ↦ -(y (some i))
  have hhp : (homogenizePoly d p x).Splits := by rw [homogenizePoly_eq_linePoly]; exact hHp.2.2 _
  have hhq : (homogenizePoly d (renegarSmoothDeg d ε p) x).Splits := by
    rw [homogenizePoly_renegarSmoothDeg]; exact Polynomial.splits_radialSmooth hhp hε
  have hshift : linePoly (homogenize d (renegarSmoothDeg d ε p)) (fun o ↦ Option.elim o 1 0) y =
    (homogenizePoly d (renegarSmoothDeg d ε p) x).comp (Polynomial.X - Polynomial.C (y none)) :=
    Polynomial.funext fun u ↦ by
      rw [eval_linePoly, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, eval_homogenizePoly]
      exact congrArg (fun z ↦ eval z _) (by ext o; cases o <;> simp [x])
  rw [hshift, sub_eq_add_neg, ← Polynomial.C_neg]; exact splits_comp_X_add_C hhq _

/-- For `p.IsRealZero` and `0 < ε`, `renegarSmooth ε p` is a real-zero polynomial. -/
theorem isRealZero_renegarSmooth {ι : Type*} {p : MvPolynomial ι ℝ} (hp : p.IsRealZero) {ε : ℝ}
    (hε : 0 < ε) : (renegarSmooth ε p).IsRealZero := isRealZero_renegarSmoothDeg hp le_rfl hε

/-- For `p.IsRealZero` and `0 < ε`, `rigidlyConvexSet (renegarSmooth ε p)` is convex. -/
theorem convex_rigidlyConvexSet_renegarSmooth {ι : Type*} {p : MvPolynomial ι ℝ} (hp :
    p.IsRealZero) {ε : ℝ} (hε : 0 < ε) : Convex ℝ (rigidlyConvexSet (renegarSmooth ε p)) :=
    convex_rigidlyConvexSet (isRealZero_renegarSmooth hp hε)

/-- Outer containment (`renegarSmoothDeg`): `rigidlyConvexSet p ⊆ rigidlyConvexSet ...`. -/
theorem rigidlyConvexSet_subset_renegarSmoothDeg {ι : Type*} {p : MvPolynomial ι ℝ} {d : ℕ} (hp :
    p.IsRealZero) (hd : p.totalDegree ≤ d) {ε : ℝ} (hε : 0 < ε) : rigidlyConvexSet p ⊆
    rigidlyConvexSet (renegarSmoothDeg d ε p) := by
  intro x hx; rw [mem_rigidlyConvexSet_iff] at hx ⊢; intro s hs
  have hq := isRealZero_renegarSmoothDeg hp hd hε; rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · rw [eval_rayPoly, zero_smul]; exact hq.eval_zero_pos.ne'
  · have hHp := (isRealZero_iff_isHyperbolic_homogenize hp.eval_zero_pos hd).mp hp
    have hsp : (homogenizePoly d p x).Splits := by
      rw [homogenizePoly_eq_linePoly]; exact (isHyperbolic_iff.mp hHp).2.2 _
    have hno_gt1 : ∀ u > 1, ¬ (homogenizePoly d p x).IsRoot u := fun u hu hroot ↦ by
      have hu_pos : 0 < u := lt_trans zero_lt_one hu
      rw [Polynomial.IsRoot, eval_homogenizePoly, eval_homogenize_of_ne_zero hd hu_pos.ne', ←
        eval_rayPoly] at hroot
      exact hx u⁻¹ ⟨inv_nonneg.mpr hu_pos.le, inv_lt_one_of_one_lt₀ hu⟩ ((mul_eq_zero.mp
        hroot).resolve_left (pow_ne_zero d hu_pos.ne'))
    have hrad := Polynomial.not_isRoot_radialSmooth_of_gt_one hsp hε hno_gt1
    rw [← homogenizePoly_renegarSmoothDeg] at hrad
    have hqd := (totalDegree_renegarSmoothDeg d hε.le p).trans_le hd
    intro hzero; refine hrad s⁻¹ ((one_lt_inv₀ hs_pos).mpr hs.2) ?_
    rw [Polynomial.IsRoot, eval_homogenizePoly, eval_homogenize_of_ne_zero hqd (inv_ne_zero
      hs_pos.ne'), inv_inv, ← eval_rayPoly, hzero, mul_zero]

/-- Outer containment (`renegarSmooth`): for `p.IsRealZero` and `0 < ε`, `rigidlyConvexSet p ⊆
rigidlyConvexSet (renegarSmooth ε p)`. -/
theorem rigidlyConvexSet_subset_renegarSmooth {ι : Type*} {p : MvPolynomial ι ℝ} (hp :
    p.IsRealZero) {ε : ℝ} (hε : 0 < ε) : rigidlyConvexSet p ⊆ rigidlyConvexSet (renegarSmooth ε p)
    := rigidlyConvexSet_subset_renegarSmoothDeg hp le_rfl hε

/-- Boundedness preservation for `rigidlyConvexSet (renegarSmooth ε p)` when `ι` is finite. -/
theorem isBounded_rigidlyConvexSet_renegarSmooth {ι : Type*} [Finite ι] {p : MvPolynomial ι ℝ} (hp
    : p.IsRealZero) {ε : ℝ} (hε : 0 < ε) (hb : Bornology.IsBounded (rigidlyConvexSet p)) :
    Bornology.IsBounded (rigidlyConvexSet (renegarSmooth ε p)) := by
  rw [isBounded_rigidlyConvexSet_iff_homogenize (isRealZero_renegarSmooth hp hε),
    totalDegree_renegarSmooth hε.le p]
  rw [isBounded_rigidlyConvexSet_iff_homogenize hp] at hb; intro x hx
  rcases hb x hx with ⟨u, hu_pos, hu0⟩
  rcases Polynomial.exists_pos_isRoot_radialSmooth hε
      ⟨u, hu_pos, by rw [Polynomial.IsRoot, eval_homogenizePoly]; exact hu0⟩ with ⟨v, hv_pos, hv0⟩
  rw [← homogenizePoly_renegarSmooth, Polynomial.IsRoot, eval_homogenizePoly] at hv0
  exact ⟨v, hv_pos, hv0⟩

private noncomputable def revPoly (n : ℕ) (f : Polynomial ℝ) : Polynomial ℝ := ∑ k ∈ Finset.range
    (n + 1), Polynomial.C (f.coeff k) * Polynomial.X ^ (n - k)

private lemma eval_revPoly_of_ne_zero {n : ℕ} {f : Polynomial ℝ} (hf : f.natDegree ≤ n) {u : ℝ}
    (hu : u ≠ 0) : Polynomial.eval u (revPoly n f) = u ^ n * Polynomial.eval u⁻¹ f := by
  rw [revPoly, ← Polynomial.coe_evalRingHom, map_sum, Polynomial.eval_eq_sum_range'
    (lt_of_le_of_lt hf (Nat.lt_succ_self n)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  rw [show u ^ n = u ^ (n - k) * u ^ k by rw [← pow_add, Nat.sub_add_cancel hk_le], inv_pow]
  field_simp [hu]

private lemma eq_of_eval_eq_on_ne_zero {f g : Polynomial ℝ} (h : ∀ u : ℝ, u ≠ 0 → Polynomial.eval
    u f = Polynomial.eval u g) : f = g := Polynomial.eq_of_infinite_eval_eq f g ((Set.Ioi_infinite
    (0 : ℝ)).mono fun u hu ↦ h u (Set.mem_Ioi.mp hu).ne')

private lemma natDegree_aeval_linear_le {ι : Type*} (p : MvPolynomial ι ℝ) (L : ι → Polynomial ℝ)
    (hL : ∀ i, (L i).natDegree ≤ 1) : (MvPolynomial.aeval L p).natDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m hm ↦ ?_)
  dsimp only [Function.comp_apply]; rw [aeval_monomial, Polynomial.algebraMap_eq]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_; rw [Finsupp.prod]
  refine (Polynomial.natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun i _ ↦
    (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hL i))).trans_eq (mul_one _)).trans
    (Finset.le_sup (f := fun s : ι →₀ ℕ ↦ s.sum fun _ e ↦ e) hm))

private lemma natDegree_rayPoly_le {ι : Type*} (p : MvPolynomial ι ℝ) (x : ι → ℝ) : (rayPoly p
    x).natDegree ≤ p.totalDegree := by
  rw [rayPoly_def]; exact natDegree_aeval_linear_le p _ fun _ ↦
    (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le

private lemma homogenizePoly_eq_revPoly_rayPoly {ι : Type*} {d : ℕ} {p : MvPolynomial ι ℝ} (hd :
    p.totalDegree ≤ d) (x : ι → ℝ) : homogenizePoly d p x = revPoly d (rayPoly p x) :=
    eq_of_eval_eq_on_ne_zero fun u hu ↦ by
    rw [eval_homogenizePoly, eval_homogenize_of_ne_zero hd hu, ← eval_rayPoly,
      eval_revPoly_of_ne_zero ((natDegree_rayPoly_le p x).trans hd) hu]

private lemma revPoly_mul {n₁ n₂ : ℕ} {f₁ f₂ : Polynomial ℝ} (h₁ : f₁.natDegree ≤ n₁) (h₂ :
    f₂.natDegree ≤ n₂) : revPoly (n₁ + n₂) (f₁ * f₂) = revPoly n₁ f₁ * revPoly n₂ f₂ :=
    eq_of_eval_eq_on_ne_zero fun u hu ↦ by
    rw [eval_revPoly_of_ne_zero (Polynomial.natDegree_mul_le.trans (add_le_add h₁ h₂)) hu,
      Polynomial.eval_mul, Polynomial.eval_mul, eval_revPoly_of_ne_zero h₁ hu,
      eval_revPoly_of_ne_zero h₂ hu, pow_add]; ring

private lemma revPoly_pow_X_sub_C {lam : ℝ} (hlam : lam ≠ 0) (k : ℕ) :
    revPoly k ((Polynomial.X - Polynomial.C lam) ^ k) =
      Polynomial.C ((-lam) ^ k) * (Polynomial.X - Polynomial.C lam⁻¹) ^ k := by
  induction k with
  | zero => simp [revPoly]
  | succ m ih =>
    have hdeg1 : (Polynomial.X - Polynomial.C lam).natDegree ≤ 1 := by
      rw [Polynomial.natDegree_X_sub_C]
    have hdegm : ((Polynomial.X - Polynomial.C lam) ^ m).natDegree ≤ m :=
      (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left m hdeg1)).trans_eq (mul_one m)
    have h1 : revPoly 1 (Polynomial.X - Polynomial.C lam) = Polynomial.C (-lam) * (Polynomial.X -
      Polynomial.C lam⁻¹) := eq_of_eval_eq_on_ne_zero fun u hu ↦ by
        rw [eval_revPoly_of_ne_zero hdeg1 hu]; simp; field_simp [hu, hlam]; ring
    rw [pow_succ, revPoly_mul hdegm hdeg1, ih, h1, pow_succ, Polynomial.C_mul]; ring

private lemma rootMultiplicity_eq_of_pow_mul {p w : Polynomial ℝ} {r : ℝ} {m : ℕ}
    (hp : p = (Polynomial.X - Polynomial.C r) ^ m * w) (hw : Polynomial.eval r w ≠ 0) :
    p.rootMultiplicity r = m := by
  have hp0 : p ≠ 0 := hp ▸ mul_ne_zero (pow_ne_zero m (Polynomial.X_sub_C_ne_zero r))
    fun h0 ↦ hw (by simp [h0])
  refine le_antisymm ((Polynomial.rootMultiplicity_le_iff hp0 r m).mpr fun hdvd ↦ hw ?_)
    ((Polynomial.le_rootMultiplicity_iff hp0).mpr ⟨w, hp⟩)
  rw [hp, pow_succ] at hdvd
  exact Polynomial.dvd_iff_isRoot.mp ((mul_dvd_mul_iff_left (pow_ne_zero m
    (Polynomial.X_sub_C_ne_zero r))).mp hdvd)

private lemma rootMultiplicity_homogenizePoly_inv {ι : Type*} {d : ℕ} {p : MvPolynomial ι ℝ} (hp0
    : eval 0 p ≠ 0) (hd : p.totalDegree ≤ d) (x : ι → ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    (homogenizePoly d p x).rootMultiplicity lam⁻¹ = (rayPoly p x).rootMultiplicity lam := by
  set f := rayPoly p x; have hf0 : f ≠ 0 := fun h0 ↦
    hp0 (by simpa [f, eval_rayPoly] using congrArg (Polynomial.eval 0) h0)
  have hfd : f.natDegree ≤ d := (natDegree_rayPoly_le p x).trans hd
  let k := f.rootMultiplicity lam
  rcases Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf0 lam with ⟨w, hfw, hnd⟩
  have hw0 : w ≠ 0 := fun h0 ↦ hf0 (by rw [hfw, h0, mul_zero])
  have hdeg_pow : ((Polynomial.X - Polynomial.C lam) ^ k).natDegree = k := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hkd : k + w.natDegree ≤ d := by
    have heq : f.natDegree = k + w.natDegree := by
      conv_lhs => rw [hfw]
      rw [Polynomial.natDegree_mul (pow_ne_zero k (Polynomial.X_sub_C_ne_zero lam)) hw0, hdeg_pow]
    omega
  rw [homogenizePoly_eq_revPoly_rayPoly hd]; change (revPoly d f).rootMultiplicity lam⁻¹ = k
  conv_lhs => rw [show d = k + (d - k) by omega, hfw]
  rw [revPoly_mul (le_of_eq hdeg_pow) (by omega : w.natDegree ≤ d - k),
    revPoly_pow_X_sub_C hlam k]
  refine rootMultiplicity_eq_of_pow_mul
    (w := Polynomial.C ((-lam) ^ k) * revPoly (d - k) w) (by ring) ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C,
    eval_revPoly_of_ne_zero (by omega) (inv_ne_zero hlam), inv_inv]
  exact mul_ne_zero (pow_ne_zero k (neg_ne_zero.mpr hlam)) (mul_ne_zero (pow_ne_zero _
    (inv_ne_zero hlam)) fun hw_ev ↦ hnd (Polynomial.dvd_iff_isRoot.mpr hw_ev))

/-- For `0 ≤ ε`, `rayPoly (renegarSmooth ε p) x` has the same `natDegree` as `rayPoly p x`. -/
theorem natDegree_rayPoly_renegarSmooth {ι : Type*} {ε : ℝ} (hε : 0 ≤ ε) (p : MvPolynomial ι ℝ) (x
    : ι → ℝ) : (rayPoly (renegarSmooth ε p) x).natDegree = (rayPoly p x).natDegree := by
  have hcoeff : ∀ k : ℕ, (rayPoly (renegarSmooth ε p) x).coeff k = (1 + ε * ((p.totalDegree - k :
    ℕ) : ℝ)) * (rayPoly p x).coeff k := fun k ↦ by
    by_cases hk : k ≤ p.totalDegree
    · have hrev1 := congrArg (fun q : Polynomial ℝ ↦ q.coeff (p.totalDegree - k))
        (homogenizePoly_renegarSmooth ε p x)
      rw [Polynomial.coeff_radialSmooth, homogenizePoly_eq_revPoly_rayPoly le_rfl,
        homogenizePoly_eq_revPoly_rayPoly (totalDegree_renegarSmooth hε p).le] at hrev1
      have hrc : ∀ f : Polynomial ℝ, (revPoly p.totalDegree f).coeff (p.totalDegree - k) = f.coeff
        k := fun f ↦ by
        rw [revPoly, ← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single k (fun j hj hjk ↦
          ?_) (fun hk_out ↦ (hk_out (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim)]
        · simp [Polynomial.lcoeff_apply]
        · have hj_le : j ≤ p.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            ite_eq_right_iff.mpr fun h ↦ by omega, mul_zero]
      rwa [hrc, hrc] at hrev1
    · have hk_gt : p.totalDegree < k := Nat.lt_of_not_ge hk
      have hlt' := (natDegree_rayPoly_le _ x).trans_lt ((totalDegree_renegarSmooth hε p).trans_lt
        hk_gt)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt',
        Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_rayPoly_le p x).trans_lt hk_gt),
        mul_zero]
  have hsup : (rayPoly (renegarSmooth ε p) x).support = (rayPoly p x).support := by
    ext k; simp only [Polynomial.mem_support_iff, hcoeff, mul_ne_zero_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨by positivity, h⟩⟩
  rcases eq_or_ne (rayPoly p x) 0 with h0 | hne
  · rw [h0, (by rwa [← Polynomial.support_eq_empty, hsup, Polynomial.support_eq_empty] :
      rayPoly (renegarSmooth ε p) x = 0)]
  · have hne' : rayPoly (renegarSmooth ε p) x ≠ 0 := by
      rwa [← Polynomial.support_nonempty, hsup, Polynomial.support_nonempty]
    rw [Polynomial.natDegree_eq_support_max' hne', Polynomial.natDegree_eq_support_max' hne]
    simp_rw [hsup]

/-- Ray-root multiplicity reduction: if `p.IsRealZero`, `0 < ε`, and `(rayPoly p x).IsRoot lam`,
then `lam` has multiplicity `(rayPoly p x).rootMultiplicity lam - 1` in the smoothed ray poly. -/
theorem rootMultiplicity_rayPoly_renegarSmooth_of_isRoot {ι : Type*} {p : MvPolynomial ι ℝ}
    (hp : p.IsRealZero) {ε : ℝ} (hε : 0 < ε) {x : ι → ℝ} {lam : ℝ}
    (hroot : (rayPoly p x).IsRoot lam) :
    (rayPoly (renegarSmooth ε p) x).rootMultiplicity lam =
      (rayPoly p x).rootMultiplicity lam - 1 := by
  have hlam0 : lam ≠ 0 := fun h0 ↦ hp.eval_zero_pos.ne' (by simpa [h0] using hroot.eq_zero)
  have hq := isRealZero_renegarSmooth hp hε
  rw [← rootMultiplicity_homogenizePoly_inv hq.eval_zero_pos.ne' (totalDegree_renegarSmooth hε.le
    p).le x hlam0, ← rootMultiplicity_homogenizePoly_inv hp.eval_zero_pos.ne' le_rfl x hlam0,
    homogenizePoly_renegarSmooth]
  refine Polynomial.rootMultiplicity_radialSmooth_of_isRoot hε (inv_ne_zero hlam0) ?_
  rw [Polynomial.IsRoot, eval_homogenizePoly, eval_homogenize_of_ne_zero le_rfl (inv_ne_zero
    hlam0), inv_inv, ← eval_rayPoly, hroot.eq_zero, mul_zero]

/-- Newly created ray roots are simple when `¬ (rayPoly p x).IsRoot lam`. -/
theorem rootMultiplicity_rayPoly_renegarSmooth_le_one_of_not_isRoot {ι : Type*} {p : MvPolynomial
    ι ℝ} (hp : p.IsRealZero) {ε : ℝ} (hε : 0 < ε) {x : ι → ℝ} {lam : ℝ} (hnot : ¬ (rayPoly p
    x).IsRoot lam) : (rayPoly (renegarSmooth ε p) x).rootMultiplicity lam ≤ 1 := by
  have hq := isRealZero_renegarSmooth hp hε; rcases eq_or_ne lam 0 with rfl | hlam0
  · rw [Polynomial.rootMultiplicity_eq_zero fun h0 ↦
      hq.eval_zero_pos.ne' (by simpa using h0.eq_zero)]; exact zero_le_one
  · rw [← rootMultiplicity_homogenizePoly_inv hq.eval_zero_pos.ne' (totalDegree_renegarSmooth
      hε.le p).le x hlam0, homogenizePoly_renegarSmooth]
    have hHp := (isRealZero_iff_isHyperbolic_homogenize hp.eval_zero_pos le_rfl).mp hp
    have hsp : (homogenizePoly p.totalDegree p x).Splits := by
      rw [homogenizePoly_eq_linePoly]; exact (isHyperbolic_iff.mp hHp).2.2 _
    refine Polynomial.rootMultiplicity_radialSmooth_le_one_of_not_isRoot hsp hε (inv_ne_zero
      hlam0) fun hroot ↦ hnot ?_
    rw [Polynomial.IsRoot, eval_homogenizePoly, eval_homogenize_of_ne_zero le_rfl (inv_ne_zero
      hlam0), inv_inv, ← eval_rayPoly] at hroot
    exact (mul_eq_zero.mp hroot).resolve_left (pow_ne_zero _ (inv_ne_zero hlam0))

/-- Uniform multiplicity bound after one smoothing step (`max k 1` form, valid for all `k`). -/
theorem rootMultiplicity_rayPoly_renegarSmooth_le_max {ι : Type*} {p : MvPolynomial ι ℝ} (hp :
    p.IsRealZero) {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hmult : ∀ x : ι → ℝ, x ≠ 0 → ∀ lam : ℝ, (rayPoly p
    x).rootMultiplicity lam ≤ k + 1) : ∀ x : ι → ℝ, x ≠ 0 → ∀ lam : ℝ, (rayPoly (renegarSmooth ε
    p) x).rootMultiplicity lam ≤ max k 1 := fun x hx lam ↦ by
  by_cases hr : (rayPoly p x).IsRoot lam
  · rw [rootMultiplicity_rayPoly_renegarSmooth_of_isRoot hp hε hr]
    exact (Nat.sub_le_sub_right (hmult x hx lam) 1).trans (le_max_left k 1)
  · exact (rootMultiplicity_rayPoly_renegarSmooth_le_one_of_not_isRoot hp hε hr).trans
      (le_max_right k 1)

/-- Uniform multiplicity reduction from `k + 1` to `k` when `1 ≤ k`. -/
theorem rootMultiplicity_rayPoly_renegarSmooth_le {ι : Type*} {p : MvPolynomial ι ℝ}
    (hp : p.IsRealZero) {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k)
    (hmult : ∀ x : ι → ℝ, x ≠ 0 → ∀ lam : ℝ, (rayPoly p x).rootMultiplicity lam ≤ k + 1) :
    ∀ x : ι → ℝ, x ≠ 0 → ∀ lam : ℝ, (rayPoly (renegarSmooth ε p) x).rootMultiplicity lam ≤ k :=
  fun x hx lam ↦ by
    simpa [Nat.max_eq_left hk] using
      rootMultiplicity_rayPoly_renegarSmooth_le_max hp hε hmult x hx lam

/-- If every ray polynomial `rayPoly p x` (`x ≠ 0`) has root multiplicities at most `2`, one
Nuij–Renegar smoothing step produces a smooth real-zero polynomial. -/
theorem isSmoothRealZero_renegarSmooth {ι : Type*} {p : MvPolynomial ι ℝ} (hp : p.IsRealZero) {ε :
    ℝ} (hε : 0 < ε) (hmult : ∀ x : ι → ℝ, x ≠ 0 → ∀ lam : ℝ, (rayPoly p x).rootMultiplicity lam ≤
    2) : (renegarSmooth ε p).IsSmoothRealZero := isSmoothRealZero_iff.mpr
    ⟨isRealZero_renegarSmooth hp hε, rootMultiplicity_rayPoly_renegarSmooth_le hp hε le_rfl hmult⟩

/-- Iterated Nuij–Renegar smoothing: for `p.IsRealZero`, `0 < ε`, and `p.totalDegree ≤ m + 1`,
`(renegarSmooth ε)^[m] p` is a smooth real-zero polynomial. -/
theorem isSmoothRealZero_iterate_renegarSmooth {ι : Type*} {p : MvPolynomial ι ℝ} (hp :
    p.IsRealZero) {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : p.totalDegree ≤ m + 1) : ((renegarSmooth
    ε)^[m] p).IsSmoothRealZero := by
  have hiter : ∀ n : ℕ, ((renegarSmooth ε)^[n] p).IsRealZero ∧ ((renegarSmooth ε)^[n]
    p).totalDegree = p.totalDegree ∧ ∀ x : ι → ℝ, x ≠ 0 → ∀ lam : ℝ, (rayPoly ((renegarSmooth
    ε)^[n] p) x).rootMultiplicity lam ≤ max (p.totalDegree - n) 1 := by
    intro n; induction n with
    | zero =>
      refine ⟨hp, rfl, fun x _ lam ↦ ?_⟩
      have hdeg := Polynomial.natDegree_le_of_dvd (Polynomial.pow_rootMultiplicity_dvd _ lam)
        (hp.rayPoly_ne_zero x)
      exact (by simpa [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C] using hdeg :
        (rayPoly p x).rootMultiplicity lam ≤ _).trans ((natDegree_rayPoly_le p x).trans (by simp))
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨isRealZero_renegarSmooth ih.1 hε, (totalDegree_renegarSmooth hε.le _).trans ih.2.1,
        fun x hx lam ↦ ?_⟩
      have hbound : ∀ y : ι → ℝ, y ≠ 0 → ∀ r : ℝ, (rayPoly ((renegarSmooth ε)^[k] p)
          y).rootMultiplicity r ≤ (max (p.totalDegree - k) 1 - 1) + 1 :=
        fun y hy r ↦ by have := ih.2.2 y hy r; omega
      exact (rootMultiplicity_rayPoly_renegarSmooth_le_max ih.1 hε hbound x hx lam).trans
        (by omega)
  rcases hiter m with ⟨hrz, _, hmult⟩
  exact isSmoothRealZero_iff.mpr ⟨hrz, fun x hx lam ↦ by
    simpa [show max (p.totalDegree - m) 1 = 1 by omega] using hmult x hx lam⟩

/-! ### Euclidean Hessian entries and Netzer–Sanyal strict quasi-concavity -/
/-- Entry `(j, k)` of the Euclidean Hessian matrix of `y ↦ eval y.ofLp p` at `x` equals `eval
x.ofLp (pderiv j (pderiv k p))`. -/
theorem hessianMatrix_eval_ofLp_apply {ι : Type*} [Finite ι] [DecidableEq ι] (p :
    MvPolynomial ι ℝ) (x : EuclideanSpace ℝ ι) (j k : ι) : Optimization.hessianMatrix (fun y :
    EuclideanSpace ℝ ι ↦ eval y.ofLp p) x j k = eval x.ofLp (pderiv j (pderiv k p)) := by
  have := Fintype.ofFinite ι; let φ : EuclideanSpace ℝ ι → ℝ := fun y ↦ eval y.ofLp p
  have hfderiv : fderiv ℝ φ = fun y ↦ ∑ i : ι, ((ContinuousLinearMap.id ℝ ℝ).smulRight
    (EuclideanSpace.proj (𝕜 := ℝ) i)) (eval y.ofLp (pderiv i p)) := by
    ext y v; rw [(hasGradientAt_eval_ofLp p y).hasFDerivAt.fderiv]
    simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm (v.ofLp i) _
  have h2 : HasFDerivAt (fderiv ℝ φ) (∑ i : ι, ((ContinuousLinearMap.id ℝ ℝ).smulRight
    (EuclideanSpace.proj (𝕜 := ℝ) i)).comp ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι))
    (WithLp.toLp 2 fun l ↦ eval x.ofLp (pderiv l (pderiv i p))))) x := by
    rw [hfderiv]; exact HasFDerivAt.fun_sum fun i _ ↦
      (((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.proj (𝕜 := ℝ) i)).hasFDerivAt.comp
        x (hasGradientAt_eval_ofLp (pderiv i p) x).hasFDerivAt)
  rw [Optimization.hessianMatrix_apply, h2.fderiv]
  simp only [sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, InnerProductSpace.toDual_apply_apply,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul, smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k (fun i _ hik ↦ ?_) (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
  · change eval x.ofLp (pderiv j (pderiv k p)) * (EuclideanSpace.single k (1 : ℝ)).ofLp k = _
    simp
  · change eval x.ofLp (pderiv j (pderiv i p)) * (EuclideanSpace.single k (1 : ℝ)).ofLp i = 0
    simp [hik]

private noncomputable def lineEvalPoly {ι : Type*} (p : MvPolynomial ι ℝ) (x v : ι → ℝ) :
    Polynomial ℝ := MvPolynomial.aeval (fun i ↦ Polynomial.C (x i) + Polynomial.C (v i) *
    Polynomial.X) p

private lemma lineEvalPoly_eq_linePoly {ι : Type*} (p : MvPolynomial ι ℝ) (x v : ι → ℝ) :
    lineEvalPoly p x v = linePoly p v (-x) := by
  simp [lineEvalPoly, linePoly_def, sub_eq_add_neg, add_comm]

private lemma eval_lineEvalPoly {ι : Type*} (p : MvPolynomial ι ℝ) (x v : ι → ℝ) (t : ℝ) :
    Polynomial.eval t (lineEvalPoly p x v) = eval (x + t • v) p := by
  rw [lineEvalPoly_eq_linePoly, eval_linePoly]
  exact congrArg (fun y ↦ eval y p) (by ext i; simp [sub_eq_add_neg, add_comm])

private lemma aeval_complex_lineEvalPoly {ι : Type*} (p : MvPolynomial ι ℝ) (x v : ι → ℝ)
    (z : ℂ) : Polynomial.aeval z (lineEvalPoly p x v) =
      MvPolynomial.aeval (fun i ↦ (x i : ℂ) + (v i : ℂ) * z) p := by
  rw [lineEvalPoly_eq_linePoly, aeval_complex_linePoly]
  exact congrArg (fun y ↦ MvPolynomial.aeval y p) (by ext i; simp [sub_eq_add_neg, add_comm])

private lemma derivative_lineEvalPoly {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℝ)
    (x v : ι → ℝ) : (lineEvalPoly p x v).derivative =
      ∑ i : ι, Polynomial.C (v i) * lineEvalPoly (pderiv i p) x v := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [lineEvalPoly]
  | add q₁ q₂ h₁ h₂ =>
    rw [show lineEvalPoly (q₁ + q₂) x v = lineEvalPoly q₁ x v + lineEvalPoly q₂ x v by
        simp [lineEvalPoly], Polynomial.derivative_add, h₁, h₂, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [lineEvalPoly, map_add, mul_add]
  | mul_X q₁ j h₁ =>
    let L : Polynomial ℝ := Polynomial.C (x j) + Polynomial.C (v j) * Polynomial.X
    rw [show lineEvalPoly (q₁ * X j) x v = lineEvalPoly q₁ x v * L by simp [lineEvalPoly, L],
      Polynomial.derivative_mul, h₁, show L.derivative = Polynomial.C (v j) by
        simp [L, Polynomial.derivative_add]]
    have hlin (i : ι) : lineEvalPoly (pderiv i (q₁ * X j)) x v =
        lineEvalPoly (pderiv i q₁) x v * L +
          lineEvalPoly q₁ x v * lineEvalPoly (pderiv i (X j)) x v := by
      simp [lineEvalPoly, L]; ring
    simp_rw [hlin, mul_add, Finset.sum_add_distrib]; congr 1
    · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · rw [Finset.sum_eq_single j (fun i _ hij ↦ ?_) (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
      · rw [pderiv_X_self,
          show lineEvalPoly (1 : MvPolynomial ι ℝ) x v = 1 by simp [lineEvalPoly], mul_one,
          mul_comm]
      · rw [pderiv_X_of_ne hij.symm,
          show lineEvalPoly (0 : MvPolynomial ι ℝ) x v = 0 by simp [lineEvalPoly],
          mul_zero, mul_zero]

private lemma eval_zero_derivative_lineEvalPoly {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℝ) (x
    v : EuclideanSpace ℝ ι) : Polynomial.eval 0 (lineEvalPoly p x.ofLp v.ofLp).derivative = inner
    ℝ v (gradient (fun y : EuclideanSpace ℝ ι ↦ eval y.ofLp p) x) := by
  rw [derivative_lineEvalPoly, ← Polynomial.coe_evalRingHom, map_sum, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, eval_lineEvalPoly,
      zero_smul, add_zero, RCLike.inner_apply, conj_trivial, gradient_eval_ofLp_apply, mul_comm]

private lemma eval_zero_snd_derivative_lineEvalPoly {ι : Type*} [Fintype ι] [DecidableEq ι] (p :
    MvPolynomial ι ℝ) (x v : EuclideanSpace ℝ ι) : Polynomial.eval 0 (lineEvalPoly p x.ofLp
    v.ofLp).derivative.derivative = v.ofLp ⬝ᵥ (Optimization.hessianMatrix (fun y : EuclideanSpace
    ℝ ι ↦ eval y.ofLp p) x *ᵥ v.ofLp) := by
  have hd2 : (lineEvalPoly p x.ofLp v.ofLp).derivative.derivative =
      ∑ i : ι, Polynomial.C (v.ofLp i) * ∑ j : ι,
        Polynomial.C (v.ofLp j) * lineEvalPoly (pderiv j (pderiv i p)) x.ofLp v.ofLp := by
    rw [derivative_lineEvalPoly, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Polynomial.derivative_C_mul, derivative_lineEvalPoly]
  rw [hd2, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, dotProduct,
    Matrix.mulVec, hessianMatrix_eval_ofLp_apply]
  have hinner (i : ι) : Polynomial.eval 0 (∑ j : ι, Polynomial.C (v.ofLp j) *
      lineEvalPoly (pderiv j (pderiv i p)) x.ofLp v.ofLp) =
      ∑ j : ι, v.ofLp j * eval x.ofLp (pderiv j (pderiv i p)) := by
    rw [← Polynomial.coe_evalRingHom, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, eval_lineEvalPoly,
        zero_smul, add_zero]
  simp_rw [hinner, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma eval_pullback2 {ι : Type*} (p : MvPolynomial ι ℝ) (x v : ι → ℝ) (u : Fin 2 → ℝ) :
    eval u (MvPolynomial.aeval (fun i : ι ↦ C (x i) * X 0 + C (v i) * X 1) p) = eval (u 0 • x + u
    1 • v) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p₁ p₂ h₁ h₂ => simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
  | mul_X p₁ i h₁ =>
    simp only [map_mul, aeval_X, map_add, eval_C, eval_X, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at h₁ ⊢; rw [h₁]; ring

private lemma deriv_sq_sub_deriv2_prod_linear (s : Multiset ℝ) (hs : ∀ a ∈ s, a ≠ 0) : ((s.map fun
    a : ℝ ↦ Polynomial.X - Polynomial.C a).prod.derivative.eval 0) ^ 2 - (s.map fun a : ℝ ↦
    Polynomial.X - Polynomial.C a).prod.derivative.derivative.eval 0 * (s.map fun a : ℝ ↦
    Polynomial.X - Polynomial.C a).prod.eval 0 = ((s.map fun a : ℝ ↦ Polynomial.X - Polynomial.C
    a).prod.eval 0) ^ 2 * (s.map fun a : ℝ ↦ (a ^ 2)⁻¹).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha0 : a ≠ 0 := hs a (Multiset.mem_cons_self a t)
    let P := (t.map fun b : ℝ ↦ Polynomial.X - Polynomial.C b).prod
    have h1 : ((Polynomial.X - Polynomial.C a) * P).derivative =
        P + (Polynomial.X - Polynomial.C a) * P.derivative := by simp [Polynomial.derivative_mul]
    have h2 : ((Polynomial.X - Polynomial.C a) * P).derivative.derivative =
        Polynomial.C 2 * P.derivative +
          (Polynomial.X - Polynomial.C a) * P.derivative.derivative :=
      Polynomial.funext fun _ ↦ by rw [h1]; simp [Polynomial.derivative_mul]; ring
    rw [Multiset.map_cons, Multiset.prod_cons, show (t.map fun b : ℝ ↦ Polynomial.X -
      Polynomial.C b).prod = P from rfl, h2, h1, Multiset.map_cons, Multiset.sum_cons]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, zero_sub]
    rw [show (P.eval 0 + -a * P.derivative.eval 0) ^ 2 - (2 * P.derivative.eval 0 + -a *
        P.derivative.derivative.eval 0) * (-a * P.eval 0) = (P.eval 0) ^ 2 + a ^ 2 *
        ((P.derivative.eval 0) ^ 2 - P.derivative.derivative.eval 0 * P.eval 0) by ring,
      ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)]; field_simp [ha0]; ring

private lemma deriv_sq_sub_deriv2_of_splits {f : Polynomial ℝ} (hf : f.Splits) (hf0 : f.eval 0 ≠
    0) : (f.derivative.eval 0) ^ 2 - f.derivative.derivative.eval 0 * f.eval 0 = (f.eval 0) ^ 2 *
    (f.roots.map fun a : ℝ ↦ (a ^ 2)⁻¹).sum := by
  have hne : f ≠ 0 := fun h0 ↦ hf0 (by simp [h0]); have hfac := hf.eq_prod_roots
  set P := (f.roots.map fun a : ℝ ↦ Polynomial.X - Polynomial.C a).prod
  have hev0 : f.eval 0 = f.leadingCoeff * P.eval 0 := by
    simpa [P] using congrArg (Polynomial.eval 0) hfac
  have hd1 : f.derivative.eval 0 = f.leadingCoeff * P.derivative.eval 0 := by
    simpa [P, Polynomial.derivative_C_mul] using
      congrArg (fun q : Polynomial ℝ ↦ q.derivative.eval 0) hfac
  have hd2 : f.derivative.derivative.eval 0 =
      f.leadingCoeff * P.derivative.derivative.eval 0 := by
    simpa [P, Polynomial.derivative_C_mul] using
      congrArg (fun q : Polynomial ℝ ↦ q.derivative.derivative.eval 0) hfac
  rw [hev0, hd1, hd2, show (f.leadingCoeff * P.derivative.eval 0) ^ 2 -
      f.leadingCoeff * P.derivative.derivative.eval 0 * (f.leadingCoeff * P.eval 0) =
      f.leadingCoeff ^ 2 * ((P.derivative.eval 0) ^ 2 - P.derivative.derivative.eval 0 * P.eval 0)
      by ring, deriv_sq_sub_deriv2_prod_linear f.roots fun a ha h0 ↦
        hf0 (h0 ▸ ((Polynomial.mem_roots hne).mp ha).eq_zero)]; ring

private lemma aeval_ne_zero_of_splits_im_pos {f : Polynomial ℝ} (hf0 : f ≠ 0) (hf : f.Splits)
    {z : ℂ} (hz : 0 < z.im) : Polynomial.aeval z f ≠ 0 := by
  rw [hf.eq_prod_roots, map_mul, map_multiset_prod, Polynomial.aeval_C]
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf0))
    (Multiset.prod_ne_zero fun h0 ↦ ?_)
  rcases Multiset.mem_map.mp h0 with ⟨_, hq, hq0⟩; rcases Multiset.mem_map.mp hq with ⟨_, _, rfl⟩
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hq0
  have him := congrArg Complex.im hq0; simp at him; linarith

private lemma aeval_homogenize_cpx {ι : Type*} {d : ℕ} {p : MvPolynomial ι ℝ} (hd : p.totalDegree
    ≤ d) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) (z : ι → ℂ) : MvPolynomial.aeval (fun o : Option ι ↦ Option.elim
    o z₀ z) (homogenize d p) = z₀ ^ d * MvPolynomial.aeval (fun i ↦ z₀⁻¹ * z i) p := by
  rw [homogenize_def, map_sum]; conv_rhs => rw [p.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : (∑ i ∈ m.support, m i) ≤ d := (Finset.le_sup (f := fun s : ι →₀ ℕ ↦ s.sum fun _ e ↦
    e) hm).trans hd
  rw [map_mul, map_pow, aeval_X, Option.elim_none, aeval_rename, Function.comp_def]
  simp only [Option.elim_some, aeval_monomial, Finsupp.prod]
  have hprod : ∏ i ∈ m.support, (z₀⁻¹ * z i) ^ m i = (z₀⁻¹) ^ (∑ i ∈ m.support, m i) * ∏ i ∈
    m.support, z i ^ m i := by
    simp_rw [mul_pow]; rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hpow : z₀ ^ (d - ∑ i ∈ m.support, m i) = z₀ ^ d * (z₀⁻¹) ^ (∑ i ∈ m.support, m i) := by
    rw [show z₀ ^ d = z₀ ^ (d - ∑ i ∈ m.support, m i) * z₀ ^ (∑ i ∈ m.support, m i) by
      rw [← pow_add, Nat.sub_add_cancel hm_le], mul_assoc, ← mul_pow, mul_inv_cancel₀ hz₀,
      one_pow, mul_one]
  rw [hprod, hpow]; ring

private lemma splits_lineEvalPoly_of_mem_openRigidlyConvexSet {ι : Type*} {p : MvPolynomial ι ℝ}
    (hp : p.IsRealZero) {x : ι → ℝ} (hx : x ∈ openRigidlyConvexSet p) (v : ι → ℝ) : (lineEvalPoly
    p x v).Splits := by
  let e₁ : Option ι → ℝ := fun o ↦ Option.elim o 1 x
  have hH := (isRealZero_iff_isHyperbolic_homogenize hp.eval_zero_pos le_rfl).mp hp
  have hHe₁ : (homogenize p.totalDegree p).IsHyperbolic p.totalDegree e₁ :=
    isHyperbolic_of_mem_openHyperbolicityCone hH
    ((mem_openRigidlyConvexSet_iff_mem_openHyperbolicityCone_homogenize hp le_rfl x).mp hx)
  have hx_pos := eval_pos_of_mem_openRigidlyConvexSet hp hx
  refine Polynomial.splits_of_aeval_complex_ne_zero
    (fun h0 ↦ hx_pos.ne' (by simpa [eval_lineEvalPoly] using congrArg (Polynomial.eval 0) h0))
    fun w hw hzero ↦ ?_
  have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hw
  let z : ℂ := -w⁻¹
  have hz_im : 0 < z.im := by
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hw (Complex.normSq_pos.mpr hw0)
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz_im
  let y : Option ι → ℝ := fun o ↦ Option.elim o 0 v; have hHe₁_iff := isHyperbolic_iff.mp hHe₁
  refine aeval_ne_zero_of_splits_im_pos (linePoly_ne_zero hHe₁_iff.1 hHe₁_iff.2.1 y) (hHe₁_iff.2.2
    y) hz_im ?_
  have hfun : (fun o : Option ι ↦ (e₁ o : ℂ) * z - (y o : ℂ)) = fun o ↦ Option.elim o z (fun i ↦
    (x i : ℂ) * z - (v i : ℂ)) := by ext o; cases o <;> simp [e₁, y]
  have hf_eq : (fun i : ι ↦ z⁻¹ * ((x i : ℂ) * z - (v i : ℂ))) =
      fun i ↦ (x i : ℂ) + (v i : ℂ) * w := by ext i; dsimp [z]; field_simp [hw0, hz0]; ring
  rw [aeval_complex_linePoly, hfun, aeval_homogenize_cpx le_rfl hz0, hf_eq, ←
    aeval_complex_lineEvalPoly, hzero, mul_zero]

private lemma mem_openRigidlyConvexSet_of_ray_eval_ne_zero {ι : Type*} {p : MvPolynomial ι ℝ}
    (hp : p.IsRealZero) {x₀ : ι → ℝ} (hx₀ : x₀ ∈ openRigidlyConvexSet p) (w : ι → ℝ)
    (hne : ∀ t : ℝ, 0 ≤ t → eval (x₀ + t • w) p ≠ 0) {T : ℝ} (hT : 0 ≤ T) :
    x₀ + T • w ∈ openRigidlyConvexSet p := by
  let H := homogenize p.totalDegree p
  have hH := (isRealZero_iff_isHyperbolic_homogenize hp.eval_zero_pos le_rfl).mp hp
  have hx₀_cone := (mem_openRigidlyConvexSet_iff_mem_openHyperbolicityCone_homogenize hp le_rfl
    x₀).mp hx₀
  rw [mem_openRigidlyConvexSet_iff_mem_openHyperbolicityCone_homogenize hp le_rfl,
    openHyperbolicityCone_eq_connectedComponentIn hH]
  rw [openHyperbolicityCone_eq_connectedComponentIn hH] at hx₀_cone
  rw [connectedComponentIn_eq hx₀_cone]
  let γ : ℝ → Option ι → ℝ := fun t o ↦ Option.elim o 1 (x₀ + t • w)
  have hγ_cont : Continuous γ := continuous_pi fun o ↦ by
    cases o with
    | none => exact continuous_const
    | some _ => exact continuous_const.add (continuous_id.mul continuous_const)
  exact ((isPreconnected_Icc.image γ hγ_cont.continuousOn).subset_connectedComponentIn
    ⟨0, ⟨le_rfl, hT⟩, by ext o; cases o <;> simp [γ]⟩ fun _ ⟨t, ht, hγt⟩ ↦ by
      rw [← hγt]; change eval (fun o ↦ Option.elim o 1 (x₀ + t • w)) H ≠ 0
      rw [eval_homogenize_one]; exact hne t ht.1) ⟨T, ⟨hT, le_rfl⟩, rfl⟩

private lemma complex_root_real_of_splits {p : Polynomial ℝ} (hp0 : p ≠ 0) (hp : p.Splits) {z : ℂ}
    (hz : Polynomial.aeval z p = 0) : z.im = 0 ∧ z.re ∈ p.roots := by
  rw [hp.eq_prod_roots, map_mul, map_multiset_prod, Polynomial.aeval_C] at hz
  have h0 := Multiset.prod_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left
    (Complex.ofReal_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp0)))
  rcases Multiset.mem_map.mp h0 with ⟨_, hq, hq0⟩; rcases Multiset.mem_map.mp hq with ⟨a, ha, rfl⟩
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hq0
  rw [sub_eq_zero.mp hq0]; exact ⟨Complex.ofReal_im a, by simpa using ha⟩

private lemma eventually_exists_root_ball_cpx {P : ℝ → Polynomial ℂ} {d : ℕ} (hdeg : ∀ δ, (P
    δ).natDegree ≤ d) (hcoeff : ∀ k, Continuous fun δ ↦ (P δ).coeff k) (hp0 : P 0 ≠ 0) (hw₀ :
    Polynomial.eval 0 (P 0) = 0) {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ δ in nhds (0 : ℝ), ∃ w ∈ Metric.ball (0
    : ℂ) ρ, Polynomial.eval w (P δ) = 0 := by
  classical
  have hcont : Continuous fun q : ℝ × ℂ ↦ Polynomial.eval q.2 (P q.1) := by
    rw [show (fun q : ℝ × ℂ ↦ Polynomial.eval q.2 (P q.1)) =
        fun q ↦ ∑ k ∈ Finset.range (d + 1), (P q.1).coeff k * q.2 ^ k from funext fun q ↦
      Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (hdeg q.1) (Nat.lt_succ_self d)) q.2]
    exact continuous_finsetSum (Finset.range (d + 1)) fun k _ ↦
      ((hcoeff k).comp continuous_fst).mul (continuous_snd.pow k)
  set bad : Finset ℝ := ((P 0).roots.map fun z ↦ ‖z‖).toFinset
  rcases ((Set.Ioo_infinite hρ).sdiff bad.finite_toSet).nonempty with ⟨r, hr_Ioo, hr_notMem⟩
  have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) r, Polynomial.eval z (P 0) ≠ 0 := fun z hz hzero ↦
    hr_notMem <| Multiset.mem_toFinset.mpr <| Multiset.mem_map.mpr
      ⟨z, (Polynomial.mem_roots hp0).mpr hzero, by simpa [dist_zero_right] using hz⟩
  let g : ℝ × ℂ → ℝ := fun q ↦ ‖Polynomial.eval q.2 (P 0)‖ - ‖Polynomial.eval q.2 (P 0) -
    Polynomial.eval q.2 (P q.1)‖
  have hg_cont : Continuous g := ((P 0).continuous.comp continuous_snd).norm.sub (((P
    0).continuous.comp continuous_snd).sub hcont).norm
  have hcomp : ∀ᶠ δ in nhds (0 : ℝ), ∀ z ∈ Metric.sphere (0 : ℂ) r, 0 < g (δ, z) := by
    refine (isCompact_sphere (0 : ℂ) r).induction_on (Filter.Eventually.of_forall fun _ _ h ↦
      h.elim) (fun _ _ hst hs ↦ hs.mono fun δ hδ z hz ↦ hδ z (hst hz)) (fun _ _ hs ht ↦ (hs.and
      ht).mono fun δ ⟨h1, h2⟩ z hz ↦ hz.elim (h1 z) (h2 z)) fun z hz ↦ ?_
    rcases mem_nhds_prod_iff.mp ((isOpen_lt continuous_const hg_cont).mem_nhds
      (by simp [g, norm_pos_iff.mpr (hsphere z hz)] : 0 < g (0, z))) with ⟨U, hU, V, hV, hsub⟩
    exact ⟨V, mem_nhdsWithin_of_mem_nhds hV,
      Filter.eventually_of_mem hU fun δ hδ z' hz' ↦ hsub ⟨hδ, hz'⟩⟩
  refine hcomp.mono fun δ hδ ↦ ?_
  rcases (TauCeti.rouche_exists_eq_zero_iff ((AnalyticOnNhd.eval_polynomial (P 0)).mono
    (Set.subset_univ _)) ((AnalyticOnNhd.eval_polynomial (P δ)).mono (Set.subset_univ _))
      fun z hz ↦ by have := hδ z hz; dsimp only [g] at this; linarith).mp
      ⟨0, Metric.mem_ball_self hr_Ioo.1, hw₀⟩ with ⟨w, hw, hw0⟩
  exact ⟨w, Metric.ball_subset_ball hr_Ioo.2.le hw, hw0⟩

private lemma bivariate_div_one_sub_X0 {r : MvPolynomial (Fin 2) ℝ} (hq0 : lineEvalPoly r ![1, 0]
    ![0, 1] = 0) : ∃ g : MvPolynomial (Fin 2) ℝ, r = (1 - X 0) * g := by
  have hcomp : ∀ p : MvPolynomial (Fin 2) ℝ, MvPolynomial.aeval (![1, X 1] :
      Fin 2 → MvPolynomial (Fin 2) ℝ) p =
      Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℝ) (lineEvalPoly p ![1, 0] ![0, 1]) := by
    intro p; induction p using MvPolynomial.induction_on with
    | C a => simp [lineEvalPoly]
    | add p₁ p₂ h₁ h₂ => simp only [lineEvalPoly, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
    | mul_X p₁ i h₁ =>
      simp only [lineEvalPoly, map_mul, aeval_X, map_add, Polynomial.aeval_C,
        Polynomial.aeval_X] at h₁ ⊢; rw [h₁]; fin_cases i <;> simp
  let g : MvPolynomial (Fin 2) ℝ :=
    -∑ m ∈ r.support, C (r.coeff m) * (∑ j ∈ Finset.range (m 0), X 0 ^ j) * X 1 ^ m 1
  refine ⟨g, ?_⟩
  have hdiff : r - MvPolynomial.aeval (![1, X 1] : Fin 2 → MvPolynomial (Fin 2) ℝ) r =
      (1 - X 0) * g := by
    conv_lhs => rw [r.as_sum]
    rw [map_sum, ← Finset.sum_sub_distrib]; dsimp only [g]
    rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hmon : monomial m (r.coeff m) = C (r.coeff m) * X 0 ^ m 0 * X 1 ^ m 1 := by
      rw [monomial_eq, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦
        pow_zero _), Fin.prod_univ_two, mul_assoc]
    rw [hmon, map_mul, map_mul, aeval_C, map_pow, map_pow, aeval_X, aeval_X]
    simp only [Matrix.cons_val_zero, one_pow, mul_one, Matrix.cons_val_one, algebraMap_eq]
    linear_combination C (r.coeff m) * X 1 ^ m 1 *
      geom_sum_mul_neg (X 0 : MvPolynomial (Fin 2) ℝ) (m 0)
  rw [hcomp, hq0, map_zero, sub_zero] at hdiff; exact hdiff

private lemma bivariate_boundary_second_deriv_neg {r : MvPolynomial (Fin 2) ℝ} (hr :
    r.IsSmoothRealZero) (hb : Bornology.IsBounded (rigidlyConvexSet r)) (h10_mem : (![1, 0] : Fin
    2 → ℝ) ∈ rigidlyConvexSet r) (hr10 : eval (![1, 0] : Fin 2 → ℝ) r = 0) (hdr0 : eval (![1, 0] :
    Fin 2 → ℝ) (pderiv 0 r) < 0) (hdr1 : eval (![1, 0] : Fin 2 → ℝ) (pderiv 1 r) = 0) :
    Polynomial.eval 0 (lineEvalPoly r ![1, 0] ![0, 1]).derivative.derivative < 0 := by
  have hr_rz : r.IsRealZero := hr.isRealZero; have hr_mult := (isSmoothRealZero_iff.mp hr).2
  let q := lineEvalPoly r ![1, 0] ![0, 1]
  have hq_ne : q ≠ 0 := by
    intro hq0; rcases bivariate_div_one_sub_X0 hq0 with ⟨g, hrg⟩
    have hg0_pos : 0 < eval 0 g := by simpa [hrg] using hr_rz.eval_zero_pos
    have hg_rz : g.IsRealZero := isRealZero_iff.mpr ⟨hg0_pos, fun u ↦ by
      have hfac : rayPoly r u = (1 - Polynomial.C (u 0) * Polynomial.X) * rayPoly g u := by
        rw [hrg, rayPoly_mul]; congr 1
        exact Polynomial.funext fun s ↦ by rw [eval_rayPoly]; simp; ring
      refine Polynomial.splits_of_aeval_complex_ne_zero
        (fun h0 ↦ hr_rz.rayPoly_ne_zero u (by rw [hfac, h0, mul_zero])) fun z hz hz0 ↦
        aeval_ne_zero_of_splits_im_pos (hr_rz.rayPoly_ne_zero u) (hr_rz.rayPoly_splits u) hz
          (by rw [hfac, map_mul, hz0, mul_zero])⟩
    have h10_g : (![1, 0] : Fin 2 → ℝ) ∈ rigidlyConvexSet g := by
      have hm := h10_mem; rw [hrg, rigidlyConvexSet_mul] at hm; exact hm.2
    have hno_vanish : ∀ b : ℝ, eval (![1, 0] + b • ![0, 1]) g ≠ 0 := fun b hgb ↦ by
      let w : Fin 2 → ℝ := ![1, 0] + b • ![0, 1]
      have hw_ne : w ≠ 0 := fun h0 ↦ by have := congrFun h0 0; simp [w] at this
      have hfac : rayPoly r w = -(Polynomial.X - 1) * rayPoly g w := Polynomial.funext fun s ↦ by
        rw [hrg, rayPoly_mul, Polynomial.eval_mul, eval_rayPoly]; simp [w]
      rcases Polynomial.dvd_iff_isRoot.mpr (show (rayPoly g w).IsRoot 1 by
        rw [Polynomial.IsRoot, eval_rayPoly, one_smul]; exact hgb) with ⟨u, hgu⟩
      have hdvd : (Polynomial.X - Polynomial.C 1) ^ 2 ∣ rayPoly r w :=
        ⟨-u, by rw [hfac, hgu]; simp; ring⟩
      have := (Polynomial.le_rootMultiplicity_iff (hr_rz.rayPoly_ne_zero w)).mpr hdvd
      have := hr_mult w hw_ne 1; omega
    have h10_open : (![1, 0] : Fin 2 → ℝ) ∈ openRigidlyConvexSet g := by
      rw [mem_openRigidlyConvexSet_iff]; intro s hs; rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
      · simpa using hno_vanish 0
      · exact (mem_rigidlyConvexSet_iff.mp h10_g) s ⟨hs.1, hs_lt⟩
    rcases (Metric.isBounded_iff_subset_closedBall 0).mp hb with ⟨R, hR⟩
    let b : ℝ := max R 0 + 1; have hb_nn : 0 ≤ b := by positivity
    let wb : Fin 2 → ℝ := ![1, 0] + b • ![0, 1]
    have hw_r : wb ∈ rigidlyConvexSet r := by
      rw [hrg, rigidlyConvexSet_mul]; refine ⟨mem_rigidlyConvexSet_iff.mpr fun s hs ↦ ?_,
        openRigidlyConvexSet_subset_rigidlyConvexSet g
          (mem_openRigidlyConvexSet_of_ray_eval_ne_zero hg_rz h10_open ![0, 1]
            (fun t _ ↦ hno_vanish t) hb_nn)⟩
      rw [eval_rayPoly]; simp [wb, smul_eq_mul]; linarith [hs.2]
    have hnorm := hR hw_r; rw [Metric.mem_closedBall, dist_zero_right] at hnorm
    have h1 := norm_le_pi_norm wb 1
    rw [show wb 1 = b by simp [wb], Real.norm_eq_abs, abs_of_nonneg hb_nn] at h1
    linarith [le_max_left R 0]
  let q_fam : ℝ → Polynomial ℝ := fun δ ↦ lineEvalPoly r ![1 - δ, 0] ![0, 1]
  have hq0_eq : q_fam 0 = q := by dsimp [q_fam, q]; congr 1; ext i; fin_cases i <;> simp
  have hq_sp : ∀ {δ : ℝ}, δ ∈ Set.Ioo (0 : ℝ) 1 → (q_fam δ).Splits ∧ 0 < (q_fam δ).eval 0 := by
    intro δ hδ
    have hmem : (![1 - δ, 0] : Fin 2 → ℝ) ∈ openRigidlyConvexSet r := by
      rw [mem_openRigidlyConvexSet_iff]; intro s hs
      rw [eval_rayPoly, show s • (![1 - δ, 0] : Fin 2 → ℝ) = (s * (1 - δ)) • ![1, 0] by
        ext i; fin_cases i <;> simp, ← eval_rayPoly]
      exact (mem_rigidlyConvexSet_iff.mp h10_mem) (s * (1 - δ))
        ⟨mul_nonneg hs.1 (by linarith [hδ.2]), by nlinarith [hs.1, hs.2, hδ.1, hδ.2]⟩
    exact ⟨splits_lineEvalPoly_of_mem_openRigidlyConvexSet hr_rz hmem ![0, 1],
      by simpa [q_fam, eval_lineEvalPoly] using eval_pos_of_mem_openRigidlyConvexSet hr_rz hmem⟩
  let A : Polynomial ℝ := lineEvalPoly r ![1, 0] ![-1, 0]
  let B : Polynomial ℝ := lineEvalPoly (pderiv 1 r) ![1, 0] ![-1, 0]
  let C : Polynomial ℝ := lineEvalPoly (pderiv 1 (pderiv 1 r)) ![1, 0] ![-1, 0]
  have hpt_δ (δ : ℝ) : (![1, 0] : Fin 2 → ℝ) + δ • ![-1, 0] = ![1 - δ, 0] := by
    ext i; fin_cases i <;> simp [sub_eq_add_neg]
  have hA_ev (δ : ℝ) : A.eval δ = (q_fam δ).eval 0 := by
    dsimp [A, q_fam]; rw [eval_lineEvalPoly, hpt_δ, eval_lineEvalPoly, zero_smul, add_zero]
  have hB_ev (δ : ℝ) : B.eval δ = (q_fam δ).derivative.eval 0 := by
    dsimp [B, q_fam]; rw [eval_lineEvalPoly, hpt_δ, derivative_lineEvalPoly, Fin.sum_univ_two]
    simp [eval_lineEvalPoly]
  have hC_ev (δ : ℝ) : C.eval δ = (q_fam δ).derivative.derivative.eval 0 := by
    dsimp [C, q_fam]; rw [eval_lineEvalPoly, hpt_δ, derivative_lineEvalPoly, Fin.sum_univ_two]
    simp [derivative_lineEvalPoly, Fin.sum_univ_two, eval_lineEvalPoly]
  have hA0 : A.IsRoot 0 := by
    rw [Polynomial.IsRoot, hA_ev 0, hq0_eq]; simpa [q, eval_lineEvalPoly] using hr10
  have hB0 : B.IsRoot 0 := by simp [Polynomial.IsRoot, B, eval_lineEvalPoly, hdr1]
  rcases (by simpa using Polynomial.dvd_iff_isRoot.mpr hA0 : Polynomial.X ∣ A) with ⟨A₁, hA_fac⟩
  rcases (by simpa using Polynomial.dvd_iff_isRoot.mpr hB0 : Polynomial.X ∣ B) with ⟨B₁, hB_fac⟩
  set α₁ : ℝ := -eval (![1, 0] : Fin 2 → ℝ) (pderiv 0 r)
  have hα₁_pos : 0 < α₁ := neg_pos.mpr hdr0
  have hA₁0 : A₁.eval 0 = α₁ := by
    have hd := congrArg (fun p : Polynomial ℝ ↦ p.derivative.eval 0) hA_fac
    simp [A, derivative_lineEvalPoly, Fin.sum_univ_two, eval_lineEvalPoly,
      Polynomial.derivative_mul] at hd; dsimp [α₁]; linarith
  have hC0 : C.eval 0 = q.derivative.derivative.eval 0 := by rw [hC_ev 0, hq0_eq]
  have hneBot : (nhdsWithin (0 : ℝ) (Set.Ioo (0 : ℝ) 1)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo zero_ne_one]; simp)
  have hle0 : q.derivative.derivative.eval 0 ≤ 0 := by
    have hnn : 0 ≤ 0 * (B₁.eval 0) ^ 2 - C.eval 0 * A₁.eval 0 := by
      refine ge_of_tendsto (((continuous_id.mul (B₁.continuous.pow 2)).sub (C.continuous.mul
        A₁.continuous)).tendsto 0 |>.mono_left (nhdsWithin_le_nhds (s := Set.Ioo (0 : ℝ) 1))) ?_
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      rcases hq_sp hδ with ⟨hsp, hpos⟩
      have hid := deriv_sq_sub_deriv2_of_splits hsp hpos.ne'
      rw [← hB_ev, ← hC_ev, ← hA_ev, hA_fac, hB_fac] at hid
      simp only [Polynomial.eval_mul, Polynomial.eval_X] at hid
      have hsum_nn : 0 ≤ (δ * A₁.eval δ) ^ 2 * ((q_fam δ).roots.map fun a ↦ (a ^ 2)⁻¹).sum :=
        mul_nonneg (sq_nonneg _) (Multiset.sum_nonneg fun y hy ↦ by
          rcases Multiset.mem_map.mp hy with ⟨a, _, rfl⟩; positivity)
      rw [← hid] at hsum_nn; exact nonneg_of_mul_nonneg_right
        (by linarith : 0 ≤ δ * (δ * (B₁.eval δ) ^ 2 - C.eval δ * A₁.eval δ)) hδ.1
    rw [zero_mul, zero_sub, hC0, hA₁0] at hnn; nlinarith
  refine lt_of_le_of_ne hle0 fun heq0 ↦ ?_
  have hC_root : C.IsRoot 0 := by rw [Polynomial.IsRoot, hC0]; exact heq0
  rcases (by simpa using Polynomial.dvd_iff_isRoot.mpr hC_root : Polynomial.X ∣ C) with
    ⟨C₁, hC_fac⟩
  let M : ℝ := |(B₁.eval 0) ^ 2 - C₁.eval 0 * A₁.eval 0| + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  let ρ₀ : ℝ := (α₁ / 2) / Real.sqrt M
  have hρ₀_pos : 0 < ρ₀ := div_pos (half_pos hα₁_pos) (Real.sqrt_pos.mpr hM_pos)
  let P_cpx : ℝ → Polynomial ℂ := fun δ ↦ (q_fam δ).map (algebraMap ℝ ℂ)
  have hP_deg (δ : ℝ) : (P_cpx δ).natDegree ≤ r.totalDegree := by
    rw [Polynomial.natDegree_map]; exact natDegree_aeval_linear_le r _ fun _ ↦
      (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
        ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
  have hP_coeff (k : ℕ) : Continuous fun δ : ℝ ↦ (P_cpx δ).coeff k := by
    have hq_sum (δ : ℝ) : (q_fam δ).coeff k = ∑ m ∈ r.support,
        r.coeff m * (1 - δ) ^ m 0 * (Polynomial.X ^ m 1 : Polynomial ℝ).coeff k := by
      dsimp [q_fam, lineEvalPoly]; conv_lhs => rw [r.as_sum]
      rw [← Polynomial.lcoeff_apply, map_sum, map_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [aeval_monomial, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
        (fun _ _ ↦ pow_zero _), Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_zero,
        zero_mul, add_zero, map_one, one_mul, zero_add, Polynomial.algebraMap_eq,
        ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul, Polynomial.lcoeff_apply,
        Polynomial.coeff_C_mul]
    simp_rw [P_cpx, Polynomial.coeff_map, hq_sum]
    exact Complex.continuous_ofReal.comp (continuous_finsetSum r.support fun m _ ↦
      (continuous_const.mul ((continuous_const.sub continuous_id).pow _)).mul continuous_const)
  have hP0_ne : P_cpx 0 ≠ 0 := by dsimp [P_cpx]; rw [hq0_eq]; exact Polynomial.map_ne_zero hq_ne
  have hP0_zero : Polynomial.eval 0 (P_cpx 0) = 0 := by
    dsimp [P_cpx]; rw [hq0_eq, show (0 : ℂ) = algebraMap ℝ ℂ 0 by simp, Polynomial.eval_map_apply,
      show Polynomial.eval 0 q = 0 by simpa [q, eval_lineEvalPoly] using hr10, map_zero]
  have hev_A₁ : ∀ᶠ δ in nhds (0 : ℝ), α₁ / 2 < A₁.eval δ :=
    (isOpen_lt continuous_const A₁.continuous).mem_nhds
      (show α₁ / 2 < A₁.eval 0 by rw [hA₁0]; linarith)
  have hev_M : ∀ᶠ δ in nhds (0 : ℝ), (B₁.eval δ) ^ 2 - C₁.eval δ * A₁.eval δ < M :=
    (isOpen_lt ((B₁.continuous.pow 2).sub (C₁.continuous.mul A₁.continuous))
      continuous_const).mem_nhds (show (B₁.eval 0) ^ 2 - C₁.eval 0 * A₁.eval 0 < M by
        dsimp [M]; linarith [le_abs_self ((B₁.eval 0) ^ 2 - C₁.eval 0 * A₁.eval 0)])
  rcases (((((hev_A₁.and hev_M).and (eventually_exists_root_ball_cpx hP_deg hP_coeff hP0_ne
    hP0_zero hρ₀_pos)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Ioo (0 : ℝ) 1)))).exists with
    ⟨δ, ⟨⟨hA₁_gt, hM_lt⟩, ⟨w, hw_ball, _⟩⟩, hδ⟩
  rcases hq_sp hδ with ⟨hsp, hpos⟩; have hqδ_ne : q_fam δ ≠ 0 := fun h0 ↦ hpos.ne' (by simp [h0])
  rcases complex_root_real_of_splits hqδ_ne hsp (show Polynomial.aeval w (q_fam δ) = 0 by
    rwa [Polynomial.aeval_def, ← Polynomial.eval_map]) with ⟨hw_im, hu_mem⟩
  set u : ℝ := w.re; have hu_ne : u ≠ 0 := fun hu0 ↦
    hpos.ne' (hu0 ▸ ((Polynomial.mem_roots hqδ_ne).mp hu_mem).eq_zero)
  rw [Metric.mem_ball, dist_zero_right, ← (Complex.ext rfl hw_im.symm : (u : ℂ) = w),
    Complex.norm_real, Real.norm_eq_abs] at hw_ball
  have hu_sq : u ^ 2 < ρ₀ ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hρ₀_pos])
  have hmul := mul_lt_mul_of_pos_right hu_sq hM_pos
  rw [show ρ₀ ^ 2 = (α₁ / 2) ^ 2 / M by dsimp [ρ₀]; rw [div_pow, Real.sq_sqrt hM_pos.le],
    div_mul_cancel₀ _ hM_pos.ne'] at hmul
  have hinv_gt : M < (α₁ / 2) ^ 2 * (u ^ 2)⁻¹ :=
    (lt_mul_inv_iff₀ (sq_pos_of_ne_zero hu_ne)).mpr (by linarith)
  have hle_sum : (u ^ 2)⁻¹ ≤ ((q_fam δ).roots.map fun ξ ↦ (ξ ^ 2)⁻¹).sum :=
    Multiset.single_le_sum (fun y hy ↦ by
      rcases Multiset.mem_map.mp hy with ⟨_, _, rfl⟩; positivity)
      (u ^ 2)⁻¹ (Multiset.mem_map.mpr ⟨u, hu_mem, rfl⟩)
  have hid := deriv_sq_sub_deriv2_of_splits hsp hpos.ne'
  rw [← hB_ev, ← hC_ev, ← hA_ev, hA_fac, hB_fac, hC_fac] at hid
  simp only [Polynomial.eval_mul, Polynomial.eval_X] at hid
  have hid2 : (B₁.eval δ) ^ 2 - C₁.eval δ * A₁.eval δ =
      (A₁.eval δ) ^ 2 * ((q_fam δ).roots.map fun ξ ↦ (ξ ^ 2)⁻¹).sum :=
    mul_left_cancel₀ (pow_ne_zero 2 hδ.1.ne') (by linear_combination hid)
  have htot := mul_le_mul (pow_le_pow_left₀ (half_pos hα₁_pos).le hA₁_gt.le 2) hle_sum
    (by positivity) (sq_nonneg (A₁.eval δ)); linarith

/-- Netzer–Sanyal strict quasi-concavity theorem: if `p` is a smooth real-zero polynomial with
bounded rigidly convex set, `x.ofLp ∈ rigidlyConvexSet p`, `v ≠ 0`, and `⟪v, ∇p(x)⟫ = 0`, then
`vᵀ ∇²p(x) v < 0`. -/
theorem strictlyQuasiConcave_of_isSmoothRealZero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : MvPolynomial ι ℝ} (hp : p.IsSmoothRealZero)
    (hb : Bornology.IsBounded (rigidlyConvexSet p)) {x v : EuclideanSpace ℝ ι}
    (hx : x.ofLp ∈ rigidlyConvexSet p) (hv : v ≠ 0)
    (horth : inner ℝ v (gradient (fun y : EuclideanSpace ℝ ι ↦ eval y.ofLp p) x) = 0) :
    v.ofLp ⬝ᵥ (Optimization.hessianMatrix
      (fun y : EuclideanSpace ℝ ι ↦ eval y.ofLp p) x *ᵥ v.ofLp) < 0 := by
  have hp_rz : p.IsRealZero := hp.isRealZero; have hp_mult := (isSmoothRealZero_iff.mp hp).2
  rw [← eval_zero_snd_derivative_lineEvalPoly]
  have hv_ne : v.ofLp ≠ 0 := fun h0 ↦ hv (WithLp.ofLp_injective 2 h0)
  have hqd0 : Polynomial.eval 0 (lineEvalPoly p x.ofLp v.ofLp).derivative = 0 := by
    rwa [eval_zero_derivative_lineEvalPoly]
  by_cases hx_open : x.ofLp ∈ openRigidlyConvexSet p
  · let q := lineEvalPoly p x.ofLp v.ofLp
    have hq_sp : q.Splits := splits_lineEvalPoly_of_mem_openRigidlyConvexSet hp_rz hx_open v.ofLp
    have hq0_pos : 0 < q.eval 0 := by
      simpa [q, eval_lineEvalPoly] using eval_pos_of_mem_openRigidlyConvexSet hp_rz hx_open
    have hq_ne : q ≠ 0 := fun h0 ↦ hq0_pos.ne' (by simp [h0])
    have hdeg_pos : 1 ≤ q.natDegree := by
      by_contra hdeg0; push Not at hdeg0
      have hconst := Polynomial.eq_C_of_natDegree_eq_zero (Nat.lt_one_iff.mp hdeg0)
      have hall_ne : ∀ t : ℝ, 0 ≤ t → eval (x.ofLp + t • v.ofLp) p ≠ 0 := fun t _ ↦ by
        rw [← eval_lineEvalPoly, show lineEvalPoly p x.ofLp v.ofLp = q from rfl]
        have ht := congrArg (Polynomial.eval t) hconst
        have h0 := congrArg (Polynomial.eval 0) hconst
        simp only [Polynomial.eval_C] at ht h0; linarith
      rcases (Metric.isBounded_iff_subset_closedBall 0).mp hb with ⟨R, hR⟩
      have hv_norm : 0 < ‖v.ofLp‖ := norm_pos_iff.mpr hv_ne
      let T : ℝ := (max R 0 + ‖x.ofLp‖ + 1) / ‖v.ofLp‖
      have hT_pos : 0 < T := div_pos (by positivity) hv_norm
      have hleR := hR (openRigidlyConvexSet_subset_rigidlyConvexSet p
        (mem_openRigidlyConvexSet_of_ray_eval_ne_zero hp_rz hx_open v.ofLp hall_ne hT_pos.le))
      rw [Metric.mem_closedBall, dist_zero_right] at hleR
      have htri : ‖T • v.ofLp‖ ≤ ‖x.ofLp + T • v.ofLp‖ + ‖x.ofLp‖ := by
        simpa using norm_sub_le (x.ofLp + T • v.ofLp) x.ofLp
      rw [norm_smul, Real.norm_of_nonneg hT_pos.le, div_mul_cancel₀ _ hv_norm.ne'] at htri
      linarith [le_max_left R 0]
    have hcard : 1 ≤ q.roots.card := by rwa [hq_sp.natDegree_eq_card_roots] at hdeg_pos
    rcases Multiset.card_pos_iff_exists_mem.mp hcard with ⟨ξ, hξ_mem⟩
    have hξ_ne : ξ ≠ 0 := fun h0 ↦
      hq0_pos.ne' (h0 ▸ ((Polynomial.mem_roots hq_ne).mp hξ_mem).eq_zero)
    have hsum_pos : 0 < (q.roots.map fun a : ℝ ↦ (a ^ 2)⁻¹).sum := lt_of_lt_of_le
      (inv_pos.mpr (sq_pos_of_ne_zero hξ_ne)) (Multiset.single_le_sum (fun y hy ↦ by
        rcases Multiset.mem_map.mp hy with ⟨_, _, rfl⟩; positivity)
        (ξ ^ 2)⁻¹ (Multiset.mem_map.mpr ⟨ξ, hξ_mem, rfl⟩))
    have hid := deriv_sq_sub_deriv2_of_splits hq_sp hq0_pos.ne'
    change Polynomial.eval 0 q.derivative.derivative < 0
    rw [hqd0, zero_pow two_ne_zero, zero_sub] at hid
    have hprod_pos := mul_pos (sq_pos_of_pos hq0_pos) hsum_pos; rw [← hid] at hprod_pos; nlinarith
  · have hx_fr : x.ofLp ∈ frontier (rigidlyConvexSet p) := by
      rw [frontier, (isClosed_rigidlyConvexSet hp_rz).closure_eq, interior_rigidlyConvexSet hp_rz]
      exact ⟨hx, hx_open⟩
    have hpx0 : eval x.ofLp p = 0 := eval_eq_zero_of_mem_frontier_rigidlyConvexSet hp_rz hx_fr
    have hx_ne : x.ofLp ≠ 0 := fun h0 ↦ hp_rz.eval_zero_pos.ne' (h0 ▸ hpx0)
    have hray_pos : ∀ s ∈ Set.Ico (0 : ℝ) 1, 0 < (rayPoly p x.ofLp).eval s := fun s hs ↦ by
      by_contra hle; push Not at hle; have hne := (mem_rigidlyConvexSet_iff.mp hx) s hs
      rcases intermediate_value_Icc' hs.1 (rayPoly p x.ofLp).continuous.continuousOn
        ⟨(lt_of_le_of_ne hle hne).le, by simpa using hp_rz.eval_zero_pos.le⟩ with ⟨c, hc, hc0⟩
      exact (mem_rigidlyConvexSet_iff.mp hx) c ⟨hc.1, lt_of_le_of_lt hc.2 hs.2⟩ hc0
    have hray_root1 : (rayPoly p x.ofLp).IsRoot 1 := by simp [Polynomial.IsRoot, hpx0]
    have hray_der_le : (rayPoly p x.ofLp).derivative.eval 1 ≤ 0 := by
      rcases Polynomial.dvd_iff_isRoot.mpr hray_root1 with ⟨u, hfu⟩
      rw [show (rayPoly p x.ofLp).derivative.eval 1 = u.eval 1 by
        rw [hfu, Polynomial.derivative_mul]; simp]
      have hneBot : (nhdsWithin (1 : ℝ) (Set.Ioo (0 : ℝ) 1)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo zero_ne_one]; simp)
      refine le_of_tendsto (u.continuous.tendsto 1 |>.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioo (0 : ℝ) 1))) ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      by_contra hu_pos; push Not at hu_pos; have hfs := hray_pos s ⟨hs.1.le, hs.2⟩
      rw [hfu] at hfs; simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C] at hfs; nlinarith [hs.2]
    have hray_der_ne : (rayPoly p x.ofLp).derivative.eval 1 ≠ 0 := fun hd0 ↦ by
      have hdeg_pos : 0 < (rayPoly p x.ofLp).natDegree := by
        by_contra h0; push Not at h0
        have heq := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h0)
        have e0 := congrArg (Polynomial.eval 0) heq; have e1 := congrArg (Polynomial.eval 1) heq
        simp only [eval_rayPoly, zero_smul, one_smul, Polynomial.eval_C, hpx0] at e0 e1
        linarith [hp_rz.eval_zero_pos]
      have hm_der := (Polynomial.rootMultiplicity_pos
        (Polynomial.derivative_ne_zero.mpr hdeg_pos.ne')).mpr hd0
      rw [Polynomial.rootMultiplicity_derivative_of_isRoot hray_root1] at hm_der
      have := hp_mult x.ofLp hx_ne 1; omega
    have hray_der_neg : (rayPoly p x.ofLp).derivative.eval 1 < 0 :=
      lt_of_le_of_ne hray_der_le hray_der_ne
    let g_grad := gradient (fun y : EuclideanSpace ℝ ι ↦ eval y.ofLp p) x
    have hinner_x : inner ℝ x g_grad = (rayPoly p x.ofLp).derivative.eval 1 := by
      rw [eval_derivative_rayPoly, one_smul, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [RCLike.inner_apply, conj_trivial, gradient_eval_ofLp_apply, mul_comm]
    let r : MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.aeval (fun i : ι ↦ C (x.ofLp i) * X 0 + C (v.ofLp i) * X 1) p
    have hev_r := eval_pullback2 p x.ofLp v.ofLp
    have hray_r (u : Fin 2 → ℝ) : rayPoly r u = rayPoly p (u 0 • x.ofLp + u 1 • v.ofLp) :=
      Polynomial.funext fun s ↦ by
        rw [eval_rayPoly, hev_r, eval_rayPoly]
        exact congrArg (fun z ↦ eval z p) (by ext i; simp [smul_eq_mul]; ring)
    have hlin_ind : ∀ u : Fin 2 → ℝ, u ≠ 0 → u 0 • x.ofLp + u 1 • v.ofLp ≠ 0 :=
      fun u hu hcomb ↦ by
      have heuc : u 0 • x + u 1 • v = 0 := WithLp.ofLp_injective 2 (by simpa using hcomb)
      have hin0 : inner ℝ (u 0 • x + u 1 • v) g_grad = 0 := by rw [heuc, inner_zero_left]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, horth, mul_zero, add_zero,
        hinner_x] at hin0
      have hu0 : u 0 = 0 := (mul_eq_zero.mp hin0).resolve_right hray_der_neg.ne
      rw [hu0, zero_smul, zero_add] at heuc
      have hu1 : u 1 = 0 := (smul_eq_zero.mp heuc).resolve_right hv
      exact hu (funext fun j ↦ by fin_cases j <;> simp [hu0, hu1])
    have hr_smooth : r.IsSmoothRealZero := isSmoothRealZero_iff.mpr
      ⟨isRealZero_iff.mpr ⟨by rw [hev_r]; simpa using hp_rz.eval_zero_pos,
        fun u ↦ by rw [hray_r]; exact hp_rz.rayPoly_splits _⟩,
        fun u hu lam ↦ by rw [hray_r]; exact hp_mult _ (hlin_ind u hu) lam⟩
    have hr_bdd : Bornology.IsBounded (rigidlyConvexSet r) := by
      rcases (Metric.isBounded_iff_subset_closedBall 0).mp hb with ⟨R, hR⟩
      let R₀ : ℝ := max R 0; let R₂ : ℝ := Real.sqrt (Fintype.card ι) * R₀
      let B₀ : ℝ := R₂ * ‖g_grad‖ / (-(rayPoly p x.ofLp).derivative.eval 1)
      let B₁ : ℝ := (R₂ + B₀ * ‖x‖) / ‖v‖
      rw [Metric.isBounded_iff_subset_closedBall 0]; refine ⟨max B₀ B₁, fun u hu ↦ ?_⟩
      have hw_mem : u 0 • x.ofLp + u 1 • v.ofLp ∈ rigidlyConvexSet p :=
        mem_rigidlyConvexSet_iff.mpr fun s hs ↦ by
          have h1 := (mem_rigidlyConvexSet_iff.mp hu) s hs; rwa [hray_r] at h1
      let w : EuclideanSpace ℝ ι := u 0 • x + u 1 • v
      have hw_sup : ‖w.ofLp‖ ≤ R₀ :=
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hw_mem :
          ‖u 0 • x.ofLp + u 1 • v.ofLp‖ ≤ R).trans (le_max_left R 0)
      have hw_euc : ‖w‖ ≤ R₂ := by
        rw [PiLp.norm_eq_of_L2]
        have hsum : ∑ i : ι, ‖w.ofLp i‖ ^ 2 ≤ (Fintype.card ι : ℝ) * R₀ ^ 2 :=
          (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
            ((norm_le_pi_norm w.ofLp i).trans hw_sup) 2).trans_eq (by simp)
        exact (Real.sqrt_le_sqrt hsum).trans_eq
          (by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (le_max_right R 0)])
      have hin_w : inner ℝ w g_grad = u 0 * (rayPoly p x.ofLp).derivative.eval 1 := by
        dsimp [w]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, horth,
          mul_zero, add_zero, hinner_x]
      have hu0_le : |u 0| ≤ B₀ := (le_div_iff₀ (neg_pos.mpr hray_der_neg)).mpr <| by
        have h1 := (abs_real_inner_le_norm w g_grad).trans
          (mul_le_mul_of_nonneg_right hw_euc (norm_nonneg _))
        rwa [hin_w, abs_mul, abs_of_neg hray_der_neg] at h1
      have hu1_le : |u 1| ≤ B₁ := (le_div_iff₀ (norm_pos_iff.mpr hv)).mpr <| by
        have h1 : |u 1| * ‖v‖ = ‖w - u 0 • x‖ := by
          dsimp [w]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        have h2 : ‖w - u 0 • x‖ ≤ ‖w‖ + |u 0| * ‖x‖ := by
          simpa [norm_smul, Real.norm_eq_abs] using norm_sub_le w (u 0 • x)
        linarith [hw_euc, mul_le_mul_of_nonneg_right hu0_le (norm_nonneg x)]
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg
        ((abs_nonneg (u 0)).trans (hu0_le.trans (le_max_left _ _)))]
      intro j; fin_cases j
      · simpa [Real.norm_eq_abs] using hu0_le.trans (le_max_left B₀ B₁)
      · simpa [Real.norm_eq_abs] using hu1_le.trans (le_max_right B₀ B₁)
    have h10_r : (![1, 0] : Fin 2 → ℝ) ∈ rigidlyConvexSet r :=
      mem_rigidlyConvexSet_iff.mpr fun s hs ↦ by
        rw [hray_r]; simpa using (mem_rigidlyConvexSet_iff.mp hx) s hs
    have hdr0_eq : eval (![1, 0] : Fin 2 → ℝ) (pderiv 0 r) =
        (rayPoly p x.ofLp).derivative.eval 1 := by
      have h2 : lineEvalPoly r ![1, 0] ![1, 0] = (rayPoly p x.ofLp).comp (1 + Polynomial.X) :=
        Polynomial.funext fun t ↦ by
          rw [eval_lineEvalPoly, hev_r, Polynomial.eval_comp, Polynomial.eval_add,
            Polynomial.eval_one, Polynomial.eval_X, eval_rayPoly]
          exact congrArg (fun z ↦ eval z p) (by ext i; simp [smul_eq_mul])
      have hd := congrArg (fun f : Polynomial ℝ ↦ f.derivative.eval 0) h2
      simpa [derivative_lineEvalPoly, Fin.sum_univ_two, eval_lineEvalPoly,
        Polynomial.derivative_comp] using hd
    have hline_eq : lineEvalPoly r ![1, 0] ![0, 1] = lineEvalPoly p x.ofLp v.ofLp :=
      Polynomial.funext fun t ↦ by rw [eval_lineEvalPoly, hev_r, eval_lineEvalPoly]; simp
    have hdr1_eq : eval (![1, 0] : Fin 2 → ℝ) (pderiv 1 r) = 0 := by
      rw [show eval (![1, 0] : Fin 2 → ℝ) (pderiv 1 r) =
          Polynomial.eval 0 (lineEvalPoly r ![1, 0] ![0, 1]).derivative by
        simp [derivative_lineEvalPoly, Fin.sum_univ_two, eval_lineEvalPoly], hline_eq, hqd0]
    rw [← hline_eq]; exact bivariate_boundary_second_deriv_neg hr_smooth hr_bdd h10_r
      (by rw [hev_r]; simpa using hpx0) (hdr0_eq ▸ hray_der_neg) hdr1_eq

/-! ### Concrete witnesses and sharpness of boundedness -/
private lemma splits_and_simple_one_sub_C_sq {a : ℝ} (ha : 0 ≤ a) :
    (1 - Polynomial.C a * Polynomial.X ^ 2).Splits ∧
      ∀ r : ℝ, (1 - Polynomial.C a * Polynomial.X ^ 2).rootMultiplicity r ≤ 1 := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · exact ⟨by simp, fun r ↦ by simp [Polynomial.rootMultiplicity_eq_zero]⟩
  set ρ : ℝ := Real.sqrt a; have hρ : 0 < ρ := Real.sqrt_pos.mpr hpos
  have hsq : ρ ^ 2 = a := Real.sq_sqrt hpos.le
  have hfac : 1 - Polynomial.C a * Polynomial.X ^ 2 =
      Polynomial.C (-a) * ((Polynomial.X - Polynomial.C ρ⁻¹) *
        (Polynomial.X - Polynomial.C (-ρ⁻¹))) := Polynomial.funext fun s ↦ by
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    field_simp [hρ.ne']; linear_combination hsq
  refine ⟨hfac ▸ (Polynomial.Splits.C _).mul
    ((Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)), fun r ↦ ?_⟩
  classical
  rw [hfac, Polynomial.rootMultiplicity_C_mul (neg_ne_zero.mpr hpos.ne'),
    Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)), Polynomial.rootMultiplicity_X_sub_C,
    Polynomial.rootMultiplicity_X_sub_C]
  split_ifs with h1 h2; · linarith [h1.symm.trans h2, inv_pos.mpr hρ]
  all_goals simp

/-- Euclidean unit-ball polynomial `1 - ∑ i : Fin n, X i ^ 2` on `Fin n → ℝ`. -/
noncomputable def unitBallPoly (n : ℕ) : MvPolynomial (Fin n) ℝ := 1 - ∑ i : Fin n, X i ^ 2

/-- Unfolded formula for `unitBallPoly`. -/
theorem unitBallPoly_def (n : ℕ) : unitBallPoly n = 1 - ∑ i : Fin n, X i ^ 2 := by rfl

private lemma rayPoly_unitBallPoly (n : ℕ) (x : Fin n → ℝ) : rayPoly (unitBallPoly n) x = 1 -
    Polynomial.C (∑ i : Fin n, x i ^ 2) * Polynomial.X ^ 2 := Polynomial.funext fun s ↦ by
    rw [eval_rayPoly, unitBallPoly_def, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_sub,
      map_one, map_sum, Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring

/-- For every `n : ℕ`, `unitBallPoly n` is a smooth real-zero polynomial. -/
theorem isSmoothRealZero_unitBallPoly (n : ℕ) : (unitBallPoly n).IsSmoothRealZero := by
  have hnn (x : Fin n → ℝ) : 0 ≤ ∑ i : Fin n, x i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)
  exact isSmoothRealZero_iff.mpr ⟨isRealZero_iff.mpr ⟨by rw [unitBallPoly_def]; simp,
    fun x ↦ by rw [rayPoly_unitBallPoly]; exact (splits_and_simple_one_sub_C_sq (hnn x)).1⟩,
    fun x _ r ↦ by rw [rayPoly_unitBallPoly]; exact (splits_and_simple_one_sub_C_sq (hnn x)).2 r⟩

/-- The rigidly convex set of `unitBallPoly n` is `{x : Fin n → ℝ | ∑ i, x i ^ 2 ≤ 1}`. -/
theorem rigidlyConvexSet_unitBallPoly (n : ℕ) : rigidlyConvexSet (unitBallPoly n) = {x : Fin n → ℝ
    | ∑ i : Fin n, x i ^ 2 ≤ 1} := by
  ext x; rw [mem_rigidlyConvexSet_iff, Set.mem_ofPred_eq]
  have hev (s : ℝ) : Polynomial.eval s (rayPoly (unitBallPoly n) x) =
      1 - s ^ 2 * ∑ i : Fin n, x i ^ 2 := by
    rw [eval_rayPoly, unitBallPoly_def]; simp [Finset.mul_sum, mul_pow]
  refine ⟨fun h ↦ ?_, fun hle s hs ↦ ?_⟩
  · by_contra hgt; push Not at hgt
    have hpos : 0 < ∑ i : Fin n, x i ^ 2 := lt_trans zero_lt_one hgt
    set ρ := Real.sqrt (∑ i : Fin n, x i ^ 2)
    have hρ_gt : 1 < ρ := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hgt
    have hρ_pos : 0 < ρ := lt_trans zero_lt_one hρ_gt
    refine h ρ⁻¹ ⟨inv_nonneg.mpr hρ_pos.le, inv_lt_one_of_one_lt₀ hρ_gt⟩ ?_
    rw [hev, inv_pow, ← Real.sq_sqrt hpos.le,
      inv_mul_cancel₀ (pow_ne_zero 2 hρ_pos.ne'), sub_self]
  · rw [hev]; have := mul_le_mul_of_nonneg_left hle (sq_nonneg s); nlinarith [hs.1, hs.2]

/-- The rigidly convex set of `unitBallPoly n` is bounded. -/
theorem isBounded_rigidlyConvexSet_unitBallPoly (n : ℕ) : Bornology.IsBounded (rigidlyConvexSet
    (unitBallPoly n)) := by
  rw [rigidlyConvexSet_unitBallPoly, Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨1, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]; intro i
  have hi := (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)).trans hx
  dsimp; rwa [← sq_le_one_iff_abs_le_one]

/-- Explicit Nuij–Renegar smoothing of `unitBallPoly (n + 1)`: `renegarSmooth ε (unitBallPoly (n +
1)) = C (1 + 2 * ε) - ∑ i, X i ^ 2`. -/
theorem renegarSmooth_unitBallPoly (n : ℕ) (ε : ℝ) : renegarSmooth ε (unitBallPoly (n + 1)) = C (1
    + 2 * ε) - ∑ i : Fin (n + 1), X i ^ 2 := by
  have hdeg : (unitBallPoly (n + 1)).totalDegree = 2 := le_antisymm
    (by
      rw [unitBallPoly_def]; refine (totalDegree_sub _ _).trans (max_le (by simp)
        (totalDegree_finsetSum_le fun _ _ ↦ (totalDegree_pow _ _).trans (by simp))))
    ((Polynomial.le_natDegree_of_ne_zero (n := 2) <| by
      rw [rayPoly_unitBallPoly, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      simp [Polynomial.coeff_one]; linarith [Nat.cast_nonneg (α := ℝ) n]).trans
      (natDegree_rayPoly_le _ fun _ ↦ 1))
  rw [renegarSmooth_eq_renegarSmoothDeg hdeg, renegarSmoothDeg_def,
    renegarDerivDeg_eq_sub_sum_X_mul_pderiv hdeg.le, unitBallPoly_def]
  have hpderiv (i : Fin (n + 1)) : pderiv i (1 - ∑ j : Fin (n + 1), (X j : MvPolynomial (Fin (n +
      1)) ℝ) ^ 2) = -2 * X i := by
    rw [map_sub, pderiv_one, zero_sub, map_sum, Finset.sum_eq_single i (fun j _ hji ↦ ?_)
      (fun h ↦ (h (Finset.mem_univ i)).elim)]
    · rw [sq, pderiv_mul, pderiv_X_self]; ring
    · rw [sq, pderiv_mul, pderiv_X_of_ne hji]; simp
  simp_rw [hpderiv]
  rw [show (∑ i : Fin (n + 1), (X i : MvPolynomial (Fin (n + 1)) ℝ) * (-2 * X i)) =
        -2 * ∑ i : Fin (n + 1), X i ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    show ((2 : ℕ) : MvPolynomial (Fin (n + 1)) ℝ) = 2 by norm_num, C_add, C_1, C_mul,
    show C (2 : ℝ) = (2 : MvPolynomial (Fin (n + 1)) ℝ) by rw [map_ofNat]]; ring

/-- Unit-square polynomial `(1 - X 0 ^ 2) * (1 - X 1 ^ 2)` on `Fin 2 → ℝ`. -/
noncomputable def unitSquarePoly : MvPolynomial (Fin 2) ℝ := (1 - X 0 ^ 2) * (1 - X 1 ^ 2)

/-- Unfolded formula for `unitSquarePoly`. -/
theorem unitSquarePoly_def : unitSquarePoly = (1 - X 0 ^ 2) * (1 - X 1 ^ 2) := by rfl

/-- Unit-strip polynomial `1 - X 0 ^ 2` on `Fin 2 → ℝ`. -/
noncomputable def unitStripPoly : MvPolynomial (Fin 2) ℝ := 1 - X 0 ^ 2

/-- Unfolded formula for `unitStripPoly`. -/
theorem unitStripPoly_def : unitStripPoly = 1 - X 0 ^ 2 := by rfl

private lemma isSmoothRealZero_one_sub_X_sq (i : Fin 2) : (1 - (X i : MvPolynomial (Fin 2) ℝ) ^
    2).IsSmoothRealZero := by
  have hray (x : Fin 2 → ℝ) : rayPoly (1 - (X i : MvPolynomial (Fin 2) ℝ) ^ 2) x =
      1 - Polynomial.C (x i ^ 2) * Polynomial.X ^ 2 :=
    Polynomial.funext fun s ↦ by rw [eval_rayPoly]; simp; ring
  exact isSmoothRealZero_iff.mpr ⟨isRealZero_iff.mpr ⟨by simp,
    fun x ↦ by rw [hray]; exact (splits_and_simple_one_sub_C_sq (sq_nonneg (x i))).1⟩,
    fun x _ r ↦ by rw [hray]; exact (splits_and_simple_one_sub_C_sq (sq_nonneg (x i))).2 r⟩

/-- `unitStripPoly` is a smooth real-zero polynomial on `Fin 2 → ℝ`. -/
theorem isSmoothRealZero_unitStripPoly : unitStripPoly.IsSmoothRealZero :=
    isSmoothRealZero_one_sub_X_sq 0

/-- `unitSquarePoly` is a real-zero polynomial on `Fin 2 → ℝ`. -/
theorem isRealZero_unitSquarePoly : unitSquarePoly.IsRealZero := (isSmoothRealZero_one_sub_X_sq
    0).isRealZero.mul (isSmoothRealZero_one_sub_X_sq 1).isRealZero

/-- `unitSquarePoly` is NOT a smooth real-zero polynomial (double root `1` along `![1, 1]`). -/
theorem not_isSmoothRealZero_unitSquarePoly : ¬ unitSquarePoly.IsSmoothRealZero := by
  intro hs
  have hle1 := (isSmoothRealZero_iff.mp hs).2 ![1, 1] (fun h0 ↦ one_ne_zero (congrFun h0 0)) 1
  have hray : rayPoly unitSquarePoly ![1, 1] =
      (Polynomial.X - Polynomial.C 1) ^ 2 * (Polynomial.X + 1) ^ 2 :=
    Polynomial.funext fun s ↦ by rw [eval_rayPoly, unitSquarePoly_def]; simp; ring
  have hrm := rootMultiplicity_eq_of_pow_mul hray (by norm_num); omega

/-- Explicit Nuij–Renegar smoothing of `unitSquarePoly`. -/
theorem renegarSmooth_unitSquarePoly (ε : ℝ) : renegarSmooth ε unitSquarePoly = C (1 + 4 * ε) - C
    (1 + 2 * ε) * (X 0 ^ 2 + X 1 ^ 2) + X 0 ^ 2 * X 1 ^ 2 := by
  have hexp : unitSquarePoly = 1 - X 0 ^ 2 - X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 2 := by
    rw [unitSquarePoly_def]; ring
  have hdeg : unitSquarePoly.totalDegree = 4 := le_antisymm
    (by
      rw [unitSquarePoly_def]; refine (totalDegree_mul _ _).trans ?_
      have h2 (i : Fin 2) : (1 - (X i : MvPolynomial (Fin 2) ℝ) ^ 2).totalDegree ≤ 2 :=
        (totalDegree_sub _ _).trans (max_le (by simp) ((totalDegree_pow _ _).trans (by simp)))
      linarith [h2 0, h2 1])
    ((Polynomial.le_natDegree_of_ne_zero (n := 4) <| by
      rw [show rayPoly unitSquarePoly ![1, 1] = 1 - 2 * Polynomial.X ^ 2 + Polynomial.X ^ 4 from
        Polynomial.funext fun s ↦ by rw [eval_rayPoly, unitSquarePoly_def]; simp; ring]
      simp [Polynomial.coeff_one]).trans (natDegree_rayPoly_le _ ![1, 1]))
  rw [renegarSmooth_eq_renegarSmoothDeg hdeg, renegarSmoothDeg_def,
    renegarDerivDeg_eq_sub_sum_X_mul_pderiv hdeg.le, Fin.sum_univ_two]
  have hd0 : pderiv 0 unitSquarePoly = -2 * X 0 + 2 * X 0 * X 1 ^ 2 := by
    simp [hexp, sq, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]; ring
  have hd1 : pderiv 1 unitSquarePoly = -2 * X 1 + 2 * X 0 ^ 2 * X 1 := by
    simp [hexp, sq, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]; ring
  rw [hd0, hd1, hexp, show ((4 : ℕ) : MvPolynomial (Fin 2) ℝ) = 4 by norm_num, C_add, C_1, C_mul,
    C_add, C_1, C_mul, show C (4 : ℝ) = (4 : MvPolynomial (Fin 2) ℝ) by rw [map_ofNat],
    show C (2 : ℝ) = (2 : MvPolynomial (Fin 2) ℝ) by rw [map_ofNat]]; ring

/-- For every `0 < ε`, `renegarSmooth ε unitSquarePoly` is a smooth real-zero polynomial. -/
theorem isSmoothRealZero_renegarSmooth_unitSquarePoly {ε : ℝ} (hε : 0 < ε) : (renegarSmooth ε
    unitSquarePoly).IsSmoothRealZero := by
  refine isSmoothRealZero_renegarSmooth isRealZero_unitSquarePoly hε fun x hx lam ↦ ?_
  have h0 := isSmoothRealZero_one_sub_X_sq 0; have h1 := isSmoothRealZero_one_sub_X_sq 1
  rw [unitSquarePoly_def, rayPoly_mul, Polynomial.rootMultiplicity_mul (mul_ne_zero
    (h0.isRealZero.rayPoly_ne_zero x) (h1.isRealZero.rayPoly_ne_zero x))]
  have hm0 := (isSmoothRealZero_iff.mp h0).2 x hx lam
  have hm1 := (isSmoothRealZero_iff.mp h1).2 x hx lam; omega

/-- The rigidly convex set of `unitStripPoly` is unbounded in `Fin 2 → ℝ`. -/
theorem not_isBounded_rigidlyConvexSet_unitStripPoly : ¬ Bornology.IsBounded (rigidlyConvexSet
    unitStripPoly) := by
  intro hbdd; rcases (Metric.isBounded_iff_subset_closedBall 0).mp hbdd with ⟨R, hR⟩
  let y : Fin 2 → ℝ := ![0, max R 0 + 1]
  have hy_mem : y ∈ rigidlyConvexSet unitStripPoly := mem_rigidlyConvexSet_iff.mpr fun s _ ↦ by
    rw [eval_rayPoly, unitStripPoly_def]; simp [y]
  have hle := hR hy_mem; rw [Metric.mem_closedBall, dist_zero_right] at hle
  have hy1 : |max R 0 + 1| ≤ ‖y‖ := (by simpa [y, Real.norm_eq_abs] using norm_le_pi_norm y 1)
  rw [abs_of_pos (by positivity)] at hy1; linarith [le_max_left R 0]

/-- Sharpness of boundedness in `strictlyQuasiConcave_of_isSmoothRealZero` via `unitStripPoly`. -/
theorem unitStripPoly_boundedness_sharpness :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    unitStripPoly.IsSmoothRealZero ∧ x.ofLp ∈ rigidlyConvexSet unitStripPoly ∧ v ≠ 0 ∧ inner ℝ v
      (gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ eval y.ofLp unitStripPoly) x) = 0 ∧ v.ofLp ⬝ᵥ
      (Optimization.hessianMatrix (fun y : EuclideanSpace ℝ (Fin 2) ↦ eval y.ofLp unitStripPoly) x
      *ᵥ v.ofLp) = 0 := by
  intro x v; have hl : lineEvalPoly unitStripPoly x.ofLp v.ofLp = 0 :=
    Polynomial.funext fun t ↦ by rw [eval_lineEvalPoly, unitStripPoly_def]; simp [x, v]
  refine ⟨isSmoothRealZero_unitStripPoly, ?_, ?_, ?_, ?_⟩
  · rw [mem_rigidlyConvexSet_iff]; intro s hs; rw [eval_rayPoly, unitStripPoly_def]
    simp only [x, map_sub, map_one, map_pow, eval_X, Pi.smul_apply, Matrix.cons_val_zero,
      smul_eq_mul, mul_one]; nlinarith [hs.1, hs.2]
  · intro hv0; have h1 := congrFun (congrArg WithLp.ofLp hv0) 1; simp [v] at h1
  · rw [← eval_zero_derivative_lineEvalPoly, hl]; simp
  · rw [← eval_zero_snd_derivative_lineEvalPoly, hl]; simp

end MvPolynomial
