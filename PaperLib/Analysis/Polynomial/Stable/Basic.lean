module

public import PaperLib.Analysis.Polynomial.PolarDerivative
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FinCases

/-!
# Upper-Half-Plane Stable Polynomials, Closure Laws, and Laguerre Polar Derivatives

This module develops the foundational complex-analytic and algebraic theory of univariate and
multivariate upper-half-plane stable polynomials over `ℂ` — polynomials omitting zeros on the open
upper half-plane `ℋ = {z : ℂ | 0 < z.im}` (and its Cartesian powers `ℋ^σ`) — together with the
real-rootedness and splitting characterizations of real polynomials with stable complexification,
Gauss–Lucas stability preservation under differentiation, and general-order Laguerre polar
derivative stability preservation proved via Möbius disk inversion under standard Lean axioms.

## Main declarations

* `PaperLib.Polynomial.IsUpperHalfPlaneStable`,
  `PaperLib.Polynomial.IsUpperHalfPlaneStableOrZero`: univariate upper-half-plane stability
  (`∀ z : ℂ, 0 < z.im → p.eval z ≠ 0`) and its zero-adjoining companion, with root-location
  characterizations (`PaperLib.Polynomial.isUpperHalfPlaneStable_iff_ne_zero_and_im_le_zero`),
  multiplicative closure, and the real-rootedness / `Polynomial.Splits` equivalences for real
  polynomials (`PaperLib.Polynomial.isUpperHalfPlaneStable_map_complex_iff_im_eq_zero`,
  `PaperLib.Polynomial.isUpperHalfPlaneStable_map_complex_iff_splits`).
* `PaperLib.MvPolynomial.IsUpperHalfPlaneStable`,
  `PaperLib.MvPolynomial.IsUpperHalfPlaneStableOrZero`: multivariate upper-half-plane stability
  over arbitrary index types `σ`, with variable-renaming transfer
  (`PaperLib.MvPolynomial.IsUpperHalfPlaneStable.rename`), diagonal specialization
  (`PaperLib.MvPolynomial.IsUpperHalfPlaneStable.aeval_const_X`), coordinate slices in `Fin 2`
  (`PaperLib.MvPolynomial.IsUpperHalfPlaneStable.aeval_fin_two_left`,
  `PaperLib.MvPolynomial.IsUpperHalfPlaneStable.aeval_fin_two_right`), and bivariate additive lifts
  (`PaperLib.Polynomial.IsUpperHalfPlaneStable.aeval_add_fin_two`).
* `PaperLib.Polynomial.IsUpperHalfPlaneStable.derivative_of_natDegree_pos`,
  `PaperLib.Polynomial.IsUpperHalfPlaneStableOrZero.derivative`: Gauss–Lucas preservation of
  upper-half-plane stability under differentiation.
* `PaperLib.Polynomial.IsUpperHalfPlaneStable.polarDeriv_of_natDegree_le`,
  `PaperLib.Polynomial.iterPolarDeriv`,
  `PaperLib.Polynomial.IsUpperHalfPlaneStable.iterPolarDeriv`: general-order and iterated Laguerre
  polar derivatives preserving upper-half-plane stability and reducing polynomials of bounded degree
  to nonzero constants.
* Canonical stability and instability witnesses
  (`PaperLib.Polynomial.isUpperHalfPlaneStable_X_sub_one`,
  `PaperLib.Polynomial.isUpperHalfPlaneStable_X_add_I`,
  `PaperLib.Polynomial.not_isUpperHalfPlaneStable_X_sub_I`,
  `PaperLib.MvPolynomial.isUpperHalfPlaneStable_X_zero_add_X_one`,
  `PaperLib.MvPolynomial.not_isUpperHalfPlaneStable_X_zero_mul_X_one_add_one`).

## References

* J. Borcea, P. Brändén, and T. M. Liggett, *Negative dependence and the geometry of polynomials*,
  J. Amer. Math. Soc. **22** (2009), no. 2, 521–567, `doi:10.1090/s0894-0347-08-00618-8`.
* D. G. Wagner, *Multivariate stable polynomials: theory and applications*, Bull. Amer. Math. Soc.
  (N.S.) **48** (2011), no. 1, 53–84, `doi:10.1090/s0273-0979-2010-01321-5`.
* A. Aziz, *Inequalities for the polar derivative of a polynomial*, J. Approx. Theory **55**
  (1988), no. 2, 183–193, `doi:10.1016/0021-9045(88)90085-8`.
* Q. I. Rahman and G. Schmeisser, *Analytic Theory of Polynomials*, Oxford University Press, 2002,
  ISBN 9780198534938.
-/

public section

open scoped Polynomial

namespace PaperLib.Polynomial

open _root_.Polynomial

section UnivariateBasic

/-- A univariate polynomial `p : ℂ[X]` is **upper-half-plane stable** (`ℋ`-stable) if `p.eval z ≠ 0`
for every `z : ℂ` in the open upper half-plane (`0 < z.im`). -/
@[expose]
def IsUpperHalfPlaneStable (p : ℂ[X]) : Prop :=
  ∀ z : ℂ, 0 < z.im → p.eval z ≠ 0

/-- Unfolding characterization of `PaperLib.Polynomial.IsUpperHalfPlaneStable`. -/
theorem isUpperHalfPlaneStable_def (p : ℂ[X]) :
    IsUpperHalfPlaneStable p ↔ ∀ z : ℂ, 0 < z.im → p.eval z ≠ 0 := Iff.rfl

/-- `grind` characterization of `PaperLib.Polynomial.IsUpperHalfPlaneStable`. -/
@[grind =]
theorem isUpperHalfPlaneStable_iff {p : ℂ[X]} :
    IsUpperHalfPlaneStable p ↔ ∀ z : ℂ, 0 < z.im → p.eval z ≠ 0 := Iff.rfl

/-- An upper-half-plane stable univariate polynomial takes nonzero values at every `z : ℂ` with
`0 < z.im`. -/
theorem IsUpperHalfPlaneStable.eval_ne_zero {p : ℂ[X]} (hp : IsUpperHalfPlaneStable p)
    {z : ℂ} (hz : 0 < z.im) : p.eval z ≠ 0 :=
  hp z hz

/-- A univariate polynomial `p : ℂ[X]` is **upper-half-plane stable or zero** if either `p = 0` or
`p` is upper-half-plane stable. -/
@[expose]
def IsUpperHalfPlaneStableOrZero (p : ℂ[X]) : Prop :=
  p = 0 ∨ IsUpperHalfPlaneStable p

/-- Unfolding characterization of `PaperLib.Polynomial.IsUpperHalfPlaneStableOrZero`. -/
theorem isUpperHalfPlaneStableOrZero_def (p : ℂ[X]) :
    IsUpperHalfPlaneStableOrZero p ↔ p = 0 ∨ IsUpperHalfPlaneStable p := Iff.rfl

/-- `grind` characterization of `PaperLib.Polynomial.IsUpperHalfPlaneStableOrZero`. -/
@[grind =]
theorem isUpperHalfPlaneStableOrZero_iff {p : ℂ[X]} :
    IsUpperHalfPlaneStableOrZero p ↔ p = 0 ∨ IsUpperHalfPlaneStable p := Iff.rfl

/-- Every upper-half-plane stable univariate polynomial is nonzero (witnessed by evaluation at
`Complex.I`). -/
theorem IsUpperHalfPlaneStable.ne_zero {p : ℂ[X]} (hp : IsUpperHalfPlaneStable p) :
    p ≠ 0 := by
  rintro rfl
  exact hp Complex.I (by simp) (by simp)

/-- Every upper-half-plane stable univariate polynomial satisfies
`PaperLib.Polynomial.IsUpperHalfPlaneStableOrZero`. -/
theorem IsUpperHalfPlaneStable.isUpperHalfPlaneStableOrZero {p : ℂ[X]}
    (hp : IsUpperHalfPlaneStable p) : IsUpperHalfPlaneStableOrZero p :=
  Or.inr hp

/-- The zero polynomial in `ℂ[X]` is not upper-half-plane stable. -/
theorem not_isUpperHalfPlaneStable_zero : ¬ IsUpperHalfPlaneStable (0 : ℂ[X]) :=
  fun h ↦ h.ne_zero rfl

/-- The zero polynomial in `ℂ[X]` satisfies `IsUpperHalfPlaneStableOrZero`. -/
theorem isUpperHalfPlaneStableOrZero_zero : IsUpperHalfPlaneStableOrZero (0 : ℂ[X]) :=
  Or.inl rfl

/-- Every complex zero `z` of an upper-half-plane stable polynomial `p : ℂ[X]` lies in the closed
lower half-plane (`z.im ≤ 0`). -/
theorem IsUpperHalfPlaneStable.im_le_zero_of_eval_eq_zero {p : ℂ[X]}
    (hp : IsUpperHalfPlaneStable p) {z : ℂ} (hz : p.eval z = 0) : z.im ≤ 0 := by
  by_contra! hpos
  exact hp z hpos hz

/-- Root-predicate form of `PaperLib.Polynomial.IsUpperHalfPlaneStable.im_le_zero_of_eval_eq_zero`:
if `IsUpperHalfPlaneStable p` and `p.IsRoot z`, then `z.im ≤ 0`. -/
theorem IsUpperHalfPlaneStable.im_le_zero_of_isRoot {p : ℂ[X]}
    (hp : IsUpperHalfPlaneStable p) {z : ℂ} (hz : p.IsRoot z) : z.im ≤ 0 :=
  hp.im_le_zero_of_eval_eq_zero hz

/-- Root characterization of univariate upper-half-plane stability: `p : ℂ[X]` is upper-half-plane
stable if and only if `p ≠ 0` and every complex root `z` of `p` satisfies `z.im ≤ 0`. -/
theorem isUpperHalfPlaneStable_iff_ne_zero_and_im_le_zero {p : ℂ[X]} :
    IsUpperHalfPlaneStable p ↔ p ≠ 0 ∧ ∀ z : ℂ, p.eval z = 0 → z.im ≤ 0 :=
  ⟨fun hp ↦ ⟨hp.ne_zero, fun _ hz ↦ hp.im_le_zero_of_eval_eq_zero hz⟩,
    fun h z hz hpz ↦ (h.2 z hpz).not_gt hz⟩

/-- Every nonzero constant polynomial `C c : ℂ[X]` (`c ≠ 0`) is upper-half-plane stable. -/
theorem isUpperHalfPlaneStable_C {c : ℂ} (hc : c ≠ 0) : IsUpperHalfPlaneStable (C c) :=
  fun _ _ ↦ by simpa using hc

/-- A constant polynomial `C c : ℂ[X]` is upper-half-plane stable if and only if `c ≠ 0`. -/
theorem isUpperHalfPlaneStable_C_iff {c : ℂ} : IsUpperHalfPlaneStable (C c) ↔ c ≠ 0 :=
  ⟨fun h hc ↦ h.ne_zero (by simp [hc]), isUpperHalfPlaneStable_C⟩

/-- The unit polynomial `1 : ℂ[X]` is upper-half-plane stable. -/
@[simp]
theorem isUpperHalfPlaneStable_one : IsUpperHalfPlaneStable (1 : ℂ[X]) :=
  fun _ _ ↦ by simp

/-- The product of two upper-half-plane stable univariate polynomials is upper-half-plane stable. -/
theorem IsUpperHalfPlaneStable.mul {p q : ℂ[X]} (hp : IsUpperHalfPlaneStable p)
    (hq : IsUpperHalfPlaneStable q) : IsUpperHalfPlaneStable (p * q) :=
  fun z hz ↦ by rw [eval_mul]; exact mul_ne_zero (hp z hz) (hq z hz)

/-- Multiplicative equivalence for univariate upper-half-plane stability: `(p * q)` is
upper-half-plane stable if and only if both `p` and `q` are upper-half-plane stable. -/
theorem isUpperHalfPlaneStable_mul_iff {p q : ℂ[X]} :
    IsUpperHalfPlaneStable (p * q) ↔ IsUpperHalfPlaneStable p ∧ IsUpperHalfPlaneStable q :=
  ⟨fun hpq ↦ ⟨fun z hz ↦ left_ne_zero_of_mul (by simpa [eval_mul] using hpq z hz),
      fun z hz ↦ right_ne_zero_of_mul (by simpa [eval_mul] using hpq z hz)⟩,
    fun ⟨hp, hq⟩ ↦ hp.mul hq⟩

/-- Powers of an upper-half-plane stable univariate polynomial are upper-half-plane stable. -/
theorem IsUpperHalfPlaneStable.pow {p : ℂ[X]} (hp : IsUpperHalfPlaneStable p) (n : ℕ) :
    IsUpperHalfPlaneStable (p ^ n) := by
  induction n with
  | zero => simp
  | succ m ih => rw [pow_succ]; exact ih.mul hp

/-- `PaperLib.Polynomial.IsUpperHalfPlaneStableOrZero` is closed under multiplication. -/
theorem IsUpperHalfPlaneStableOrZero.mul {p q : ℂ[X]} (hp : IsUpperHalfPlaneStableOrZero p)
    (hq : IsUpperHalfPlaneStableOrZero q) : IsUpperHalfPlaneStableOrZero (p * q) := by
  rcases hp with rfl | hp
  · simp [isUpperHalfPlaneStableOrZero_def]
  · rcases hq with rfl | hq
    · simp [isUpperHalfPlaneStableOrZero_def]
    · exact (hp.mul hq).isUpperHalfPlaneStableOrZero

/-- A monic linear polynomial `X - C r : ℂ[X]` is upper-half-plane stable if and only if
`r.im ≤ 0`. -/
theorem isUpperHalfPlaneStable_X_sub_C {r : ℂ} :
    IsUpperHalfPlaneStable (X - C r) ↔ r.im ≤ 0 := by
  refine ⟨fun h ↦ h.im_le_zero_of_eval_eq_zero (by simp), fun hr z hz hev ↦ ?_⟩
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hev
  subst hev
  exact hr.not_gt hz

/-- The coordinate polynomial `X : ℂ[X]` is upper-half-plane stable. -/
@[simp]
theorem isUpperHalfPlaneStable_X : IsUpperHalfPlaneStable (X : ℂ[X]) := by
  simpa using isUpperHalfPlaneStable_X_sub_C (r := 0) |>.mpr le_rfl

/-- A finite product of upper-half-plane stable univariate polynomials is upper-half-plane
stable. -/
theorem isUpperHalfPlaneStable_prod {ι : Type*} {s : Finset ι} {f : ι → ℂ[X]}
    (h : ∀ i ∈ s, IsUpperHalfPlaneStable (f i)) :
    IsUpperHalfPlaneStable (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat]
    exact (h a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Equivalence form of `PaperLib.Polynomial.isUpperHalfPlaneStable_prod`: `∏ i ∈ s, f i` is
upper-half-plane stable if and only if every factor `f i` (`i ∈ s`) is upper-half-plane stable. -/
theorem isUpperHalfPlaneStable_prod_iff {ι : Type*} {s : Finset ι} {f : ι → ℂ[X]} :
    IsUpperHalfPlaneStable (∏ i ∈ s, f i) ↔ ∀ i ∈ s, IsUpperHalfPlaneStable (f i) := by
  classical
  refine ⟨fun hprod i hi ↦ ?_, isUpperHalfPlaneStable_prod⟩
  rw [← Finset.mul_prod_erase s f hi, isUpperHalfPlaneStable_mul_iff] at hprod
  exact hprod.1

/-- List-product closure for univariate upper-half-plane stability. -/
theorem isUpperHalfPlaneStable_list_prod {l : List ℂ[X]}
    (h : ∀ p ∈ l, IsUpperHalfPlaneStable p) : IsUpperHalfPlaneStable l.prod := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    rw [List.prod_cons]
    exact (h p List.mem_cons_self).mul (ih fun q hq ↦ h q (List.mem_cons_of_mem p hq))

/-- Real-rootedness characterization of univariate upper-half-plane stability for real polynomials:
for `f : ℝ[X]`, its complexification `f.map (algebraMap ℝ ℂ)` is upper-half-plane stable if and
only if `f ≠ 0` and every complex zero `z : ℂ` of `f` is real (`z.im = 0`). -/
theorem isUpperHalfPlaneStable_map_complex_iff_im_eq_zero {f : ℝ[X]} :
    IsUpperHalfPlaneStable (f.map (algebraMap ℝ ℂ)) ↔
      f ≠ 0 ∧ ∀ z : ℂ, f.aeval z = 0 → z.im = 0 := by
  constructor
  · intro hf
    refine ⟨fun hf0 ↦ hf.ne_zero (by simp [hf0]), fun z hz ↦ ?_⟩
    have hz_eval : (f.map (algebraMap ℝ ℂ)).eval z = 0 := by
      rwa [eval_map_algebraMap]
    have him_le : z.im ≤ 0 := hf.im_le_zero_of_eval_eq_zero hz_eval
    have hconj_aeval : f.aeval (starRingEnd ℂ z) = 0 := by
      have h := aeval_algHom_apply Complex.conjAe z f
      rw [hz, map_zero, Complex.conjAe_coe] at h
      exact h
    have hconj_eval : (f.map (algebraMap ℝ ℂ)).eval (starRingEnd ℂ z) = 0 := by
      rwa [eval_map_algebraMap]
    have hconj_im_le : (starRingEnd ℂ z).im ≤ 0 := hf.im_le_zero_of_eval_eq_zero hconj_eval
    rw [Complex.conj_im] at hconj_im_le
    linarith
  · rintro ⟨hf0, hreal⟩
    refine isUpperHalfPlaneStable_iff_ne_zero_and_im_le_zero.mpr
      ⟨_root_.Polynomial.map_ne_zero hf0, fun z hz ↦ ?_⟩
    rw [eval_map_algebraMap] at hz
    exact (hreal z hz).le

/-- Splitting characterization of univariate upper-half-plane stability for real polynomials:
for `f : ℝ[X]`, its complexification `f.map (algebraMap ℝ ℂ)` is upper-half-plane stable if and
only if `f ≠ 0` and `f` splits into linear factors over `ℝ` (`f.Splits`). -/
theorem isUpperHalfPlaneStable_map_complex_iff_splits {f : ℝ[X]} :
    IsUpperHalfPlaneStable (f.map (algebraMap ℝ ℂ)) ↔ f ≠ 0 ∧ f.Splits := by
  rw [isUpperHalfPlaneStable_map_complex_iff_im_eq_zero]
  refine and_congr_right fun hf0 ↦ ⟨fun hreal ↦ ?_, fun hsp z hz ↦ ?_⟩
  · refine (IsAlgClosed.splits (f.map (algebraMap ℝ ℂ))).of_splits_algebraMap fun a ha ↦ ?_
    have ha_im : a.im = 0 := hreal a (aeval_eq_zero_of_mem_rootSet ha)
    exact ⟨a.re, Complex.ext rfl ha_im.symm⟩
  · have hmap0 : f.map (algebraMap ℝ ℂ) ≠ 0 := _root_.Polynomial.map_ne_zero hf0
    have hz_mem : z ∈ (f.map (algebraMap ℝ ℂ)).roots :=
      (mem_roots hmap0).mpr (by rwa [IsRoot.def, eval_map_algebraMap])
    rw [hsp.roots_map_of_injective Complex.ofReal_injective] at hz_mem
    rcases Multiset.mem_map.mp hz_mem with ⟨r, -, rfl⟩
    exact Complex.ofReal_im r

end UnivariateBasic

end PaperLib.Polynomial

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

section MultivariateBasic

/-- A multivariate polynomial `P : MvPolynomial σ ℂ` is **upper-half-plane stable** (`ℋ`-stable)
if `MvPolynomial.eval z P ≠ 0` for every tuple `z : σ → ℂ` satisfying `∀ i, 0 < (z i).im`. -/
@[expose]
def IsUpperHalfPlaneStable {σ : Type*} (P : MvPolynomial σ ℂ) : Prop :=
  ∀ z : σ → ℂ, (∀ i, 0 < (z i).im) → eval z P ≠ 0

/-- Unfolding characterization of `PaperLib.MvPolynomial.IsUpperHalfPlaneStable`. -/
theorem isUpperHalfPlaneStable_def {σ : Type*} (P : MvPolynomial σ ℂ) :
    IsUpperHalfPlaneStable P ↔ ∀ z : σ → ℂ, (∀ i, 0 < (z i).im) → eval z P ≠ 0 :=
  Iff.rfl

/-- `grind` characterization of `PaperLib.MvPolynomial.IsUpperHalfPlaneStable`. -/
@[grind =]
theorem isUpperHalfPlaneStable_iff {σ : Type*} {P : MvPolynomial σ ℂ} :
    IsUpperHalfPlaneStable P ↔ ∀ z : σ → ℂ, (∀ i, 0 < (z i).im) → eval z P ≠ 0 :=
  Iff.rfl

/-- An upper-half-plane stable multivariate polynomial evaluates to a nonzero complex number at
every tuple `z : σ → ℂ` with strictly positive imaginary parts. -/
theorem IsUpperHalfPlaneStable.eval_ne_zero {σ : Type*} {P : MvPolynomial σ ℂ}
    (hP : IsUpperHalfPlaneStable P) {z : σ → ℂ} (hz : ∀ i, 0 < (z i).im) :
    eval z P ≠ 0 :=
  hP z hz

/-- A multivariate polynomial `P : MvPolynomial σ ℂ` is **upper-half-plane stable or zero** if
either `P = 0` or `P` is upper-half-plane stable. -/
@[expose]
def IsUpperHalfPlaneStableOrZero {σ : Type*} (P : MvPolynomial σ ℂ) : Prop :=
  P = 0 ∨ IsUpperHalfPlaneStable P

/-- Unfolding characterization of `PaperLib.MvPolynomial.IsUpperHalfPlaneStableOrZero`. -/
theorem isUpperHalfPlaneStableOrZero_def {σ : Type*} (P : MvPolynomial σ ℂ) :
    IsUpperHalfPlaneStableOrZero P ↔ P = 0 ∨ IsUpperHalfPlaneStable P :=
  Iff.rfl

/-- `grind` characterization of `PaperLib.MvPolynomial.IsUpperHalfPlaneStableOrZero`. -/
@[grind =]
theorem isUpperHalfPlaneStableOrZero_iff {σ : Type*} {P : MvPolynomial σ ℂ} :
    IsUpperHalfPlaneStableOrZero P ↔ P = 0 ∨ IsUpperHalfPlaneStable P :=
  Iff.rfl

/-- Every upper-half-plane stable multivariate polynomial is nonzero (witnessed by evaluation at
the constant tuple `fun _ ↦ Complex.I`). -/
theorem IsUpperHalfPlaneStable.ne_zero {σ : Type*} {P : MvPolynomial σ ℂ}
    (hP : IsUpperHalfPlaneStable P) : P ≠ 0 := by
  rintro rfl
  exact hP (fun _ ↦ Complex.I) (fun _ ↦ by simp) (by simp)

/-- Every upper-half-plane stable multivariate polynomial satisfies
`PaperLib.MvPolynomial.IsUpperHalfPlaneStableOrZero`. -/
theorem IsUpperHalfPlaneStable.isUpperHalfPlaneStableOrZero {σ : Type*} {P : MvPolynomial σ ℂ}
    (hP : IsUpperHalfPlaneStable P) : IsUpperHalfPlaneStableOrZero P :=
  Or.inr hP

/-- The zero polynomial in `MvPolynomial σ ℂ` is not upper-half-plane stable. -/
theorem not_isUpperHalfPlaneStable_zero {σ : Type*} :
    ¬ IsUpperHalfPlaneStable (0 : MvPolynomial σ ℂ) :=
  fun h ↦ h.ne_zero rfl

/-- The zero polynomial in `MvPolynomial σ ℂ` satisfies `IsUpperHalfPlaneStableOrZero`. -/
theorem isUpperHalfPlaneStableOrZero_zero {σ : Type*} :
    IsUpperHalfPlaneStableOrZero (0 : MvPolynomial σ ℂ) :=
  Or.inl rfl

/-- Every nonzero constant polynomial `MvPolynomial.C c` (`c ≠ 0`) is upper-half-plane stable. -/
theorem isUpperHalfPlaneStable_C {σ : Type*} {c : ℂ} (hc : c ≠ 0) :
    IsUpperHalfPlaneStable (C c : MvPolynomial σ ℂ) :=
  fun _ _ ↦ by simpa using hc

/-- A constant multivariate polynomial `MvPolynomial.C c` is upper-half-plane stable if and only if
`c ≠ 0`. -/
theorem isUpperHalfPlaneStable_C_iff {σ : Type*} {c : ℂ} :
    IsUpperHalfPlaneStable (C c : MvPolynomial σ ℂ) ↔ c ≠ 0 :=
  ⟨fun h hc ↦ h.ne_zero (by simp [hc]), isUpperHalfPlaneStable_C⟩

/-- The unit polynomial `1 : MvPolynomial σ ℂ` is upper-half-plane stable. -/
@[simp]
theorem isUpperHalfPlaneStable_one {σ : Type*} :
    IsUpperHalfPlaneStable (1 : MvPolynomial σ ℂ) :=
  fun _ _ ↦ by simp

/-- Every coordinate variable `MvPolynomial.X i : MvPolynomial σ ℂ` is upper-half-plane stable. -/
@[simp]
theorem isUpperHalfPlaneStable_X {σ : Type*} (i : σ) :
    IsUpperHalfPlaneStable (X i : MvPolynomial σ ℂ) := by
  intro z hz hev
  rw [eval_X] at hev
  have him : (z i).im = 0 := by simp [hev]
  exact (hz i).ne' him

/-- The product of two upper-half-plane stable multivariate polynomials is upper-half-plane
stable. -/
theorem IsUpperHalfPlaneStable.mul {σ : Type*} {P Q : MvPolynomial σ ℂ}
    (hP : IsUpperHalfPlaneStable P) (hQ : IsUpperHalfPlaneStable Q) :
    IsUpperHalfPlaneStable (P * Q) :=
  fun z hz ↦ by rw [map_mul]; exact mul_ne_zero (hP z hz) (hQ z hz)

/-- Multiplicative equivalence for multivariate upper-half-plane stability: `(P * Q)` is
upper-half-plane stable if and only if both `P` and `Q` are upper-half-plane stable. -/
theorem isUpperHalfPlaneStable_mul_iff {σ : Type*} {P Q : MvPolynomial σ ℂ} :
    IsUpperHalfPlaneStable (P * Q) ↔ IsUpperHalfPlaneStable P ∧ IsUpperHalfPlaneStable Q :=
  ⟨fun hPQ ↦ ⟨fun z hz ↦ left_ne_zero_of_mul (by simpa [map_mul] using hPQ z hz),
      fun z hz ↦ right_ne_zero_of_mul (by simpa [map_mul] using hPQ z hz)⟩,
    fun ⟨hP, hQ⟩ ↦ hP.mul hQ⟩

/-- Powers of an upper-half-plane stable multivariate polynomial are upper-half-plane stable. -/
theorem IsUpperHalfPlaneStable.pow {σ : Type*} {P : MvPolynomial σ ℂ}
    (hP : IsUpperHalfPlaneStable P) (n : ℕ) : IsUpperHalfPlaneStable (P ^ n) := by
  induction n with
  | zero => simp
  | succ m ih => rw [pow_succ]; exact ih.mul hP

/-- `PaperLib.MvPolynomial.IsUpperHalfPlaneStableOrZero` is closed under multiplication. -/
theorem IsUpperHalfPlaneStableOrZero.mul {σ : Type*} {P Q : MvPolynomial σ ℂ}
    (hP : IsUpperHalfPlaneStableOrZero P) (hQ : IsUpperHalfPlaneStableOrZero Q) :
    IsUpperHalfPlaneStableOrZero (P * Q) := by
  rcases hP with rfl | hP
  · simp [isUpperHalfPlaneStableOrZero_def]
  · rcases hQ with rfl | hQ
    · simp [isUpperHalfPlaneStableOrZero_def]
    · exact (hP.mul hQ).isUpperHalfPlaneStableOrZero

/-- Variable renaming `MvPolynomial.rename φ` along any map `φ : σ → τ` preserves upper-half-plane
stability. -/
theorem IsUpperHalfPlaneStable.rename {σ τ : Type*} {P : MvPolynomial σ ℂ}
    (hP : IsUpperHalfPlaneStable P) (φ : σ → τ) :
    IsUpperHalfPlaneStable (rename φ P) := by
  intro w hw
  rw [eval_rename]
  exact hP (w ∘ φ) fun i ↦ hw (φ i)

/-- Univariate specialization along any tuple `f : σ → ℂ[X]` mapping the open upper half-plane into
`ℋ^σ` sends an upper-half-plane stable multivariate polynomial to an upper-half-plane stable
univariate polynomial. -/
theorem IsUpperHalfPlaneStable.aeval {σ : Type*} {P : MvPolynomial σ ℂ}
    (hP : IsUpperHalfPlaneStable P) {f : σ → ℂ[X]}
    (hf : ∀ z : ℂ, 0 < z.im → ∀ i, 0 < ((f i).eval z).im) :
    PaperLib.Polynomial.IsUpperHalfPlaneStable (_root_.MvPolynomial.aeval f P) := by
  intro z hz
  have hev : (_root_.MvPolynomial.aeval f P).eval z = eval (fun i ↦ (f i).eval z) P := by
    rw [← _root_.Polynomial.coe_aeval_eq_eval, comp_aeval_apply f (_root_.Polynomial.aeval z) P]
    simp [_root_.Polynomial.coe_aeval_eq_eval, aeval_eq_eval]
  rw [hev]
  exact hP (fun i ↦ (f i).eval z) (hf z hz)

/-- Diagonal univariate specialization (`z_i ↦ X` for all `i : σ`) sends an upper-half-plane
stable multivariate polynomial `P : MvPolynomial σ ℂ` to an upper-half-plane stable univariate
polynomial in `ℂ[X]`. -/
theorem IsUpperHalfPlaneStable.aeval_const_X {σ : Type*} {P : MvPolynomial σ ℂ}
    (hP : IsUpperHalfPlaneStable P) :
    PaperLib.Polynomial.IsUpperHalfPlaneStable
      (_root_.MvPolynomial.aeval (fun _ : σ ↦ (_root_.Polynomial.X : ℂ[X])) P) :=
  hP.aeval fun _ hz _ ↦ by simpa using hz

/-- Fixing the first coordinate of an upper-half-plane stable bivariate polynomial
`P : MvPolynomial (Fin 2) ℂ` at `z₀ : ℂ` with `0 < z₀.im` yields an upper-half-plane stable
univariate polynomial in the second coordinate. -/
theorem IsUpperHalfPlaneStable.aeval_fin_two_left {P : MvPolynomial (Fin 2) ℂ}
    (hP : IsUpperHalfPlaneStable P) {z₀ : ℂ} (hz₀ : 0 < z₀.im) :
    PaperLib.Polynomial.IsUpperHalfPlaneStable
      (_root_.MvPolynomial.aeval ![_root_.Polynomial.C z₀, _root_.Polynomial.X] P) := by
  refine hP.aeval fun z hz i ↦ ?_
  fin_cases i
  · simpa using hz₀
  · simpa using hz

/-- Fixing the second coordinate of an upper-half-plane stable bivariate polynomial
`P : MvPolynomial (Fin 2) ℂ` at `z₁ : ℂ` with `0 < z₁.im` yields an upper-half-plane stable
univariate polynomial in the first coordinate. -/
theorem IsUpperHalfPlaneStable.aeval_fin_two_right {P : MvPolynomial (Fin 2) ℂ}
    (hP : IsUpperHalfPlaneStable P) {z₁ : ℂ} (hz₁ : 0 < z₁.im) :
    PaperLib.Polynomial.IsUpperHalfPlaneStable
      (_root_.MvPolynomial.aeval ![_root_.Polynomial.X, _root_.Polynomial.C z₁] P) := by
  refine hP.aeval fun z hz i ↦ ?_
  fin_cases i
  · simpa using hz
  · simpa using hz₁

end MultivariateBasic

end PaperLib.MvPolynomial

namespace PaperLib.Polynomial

open _root_.Polynomial

section BivariateAdditiveLift

/-- Bivariate additive lift: if `q : ℂ[X]` is upper-half-plane stable, then
`q(X 0 + X 1) : MvPolynomial (Fin 2) ℂ` is upper-half-plane stable. -/
theorem IsUpperHalfPlaneStable.aeval_add_fin_two {q : ℂ[X]} (hq : IsUpperHalfPlaneStable q) :
    PaperLib.MvPolynomial.IsUpperHalfPlaneStable
      (_root_.Polynomial.aeval
        (_root_.MvPolynomial.X (0 : Fin 2) + _root_.MvPolynomial.X 1) q) := by
  intro z hz
  have hev :
      _root_.MvPolynomial.eval z
          (_root_.Polynomial.aeval
            (_root_.MvPolynomial.X (0 : Fin 2) + _root_.MvPolynomial.X 1) q) =
        q.eval (z 0 + z 1) := by
    rw [← _root_.MvPolynomial.aeval_eq_eval, ← aeval_algHom_apply]
    simp [coe_aeval_eq_eval]
  rw [hev]
  exact hq (z 0 + z 1) (by rw [Complex.add_im]; exact add_pos (hz 0) (hz 1))

/-- Bivariate additive lift allowing the zero polynomial. -/
theorem IsUpperHalfPlaneStableOrZero.aeval_add_fin_two {q : ℂ[X]}
    (hq : IsUpperHalfPlaneStableOrZero q) :
    PaperLib.MvPolynomial.IsUpperHalfPlaneStableOrZero
      (_root_.Polynomial.aeval
        (_root_.MvPolynomial.X (0 : Fin 2) + _root_.MvPolynomial.X 1) q) := by
  rcases hq with rfl | hq
  · simp [PaperLib.MvPolynomial.isUpperHalfPlaneStableOrZero_def]
  · exact hq.aeval_add_fin_two.isUpperHalfPlaneStableOrZero

end BivariateAdditiveLift

section GaussLucasAndPolarDeriv

/-- **Gauss–Lucas Stability Preservation on `ℋ`**: if `q : ℂ[X]` is upper-half-plane stable of
degree `1 ≤ q.natDegree`, then its derivative `q.derivative` is upper-half-plane stable. -/
theorem IsUpperHalfPlaneStable.derivative_of_natDegree_pos {q : ℂ[X]}
    (hq : IsUpperHalfPlaneStable q) (hd : 1 ≤ q.natDegree) :
    IsUpperHalfPlaneStable q.derivative := by
  intro w hw hderiv
  have hq0 : q ≠ 0 := hq.ne_zero
  have hqw : q.eval w ≠ 0 := hq w hw
  have hsp : q.Splits := IsAlgClosed.splits q
  have hlog : (q.roots.map fun r ↦ (w - r)⁻¹).sum = 0 := by
    have h := hsp.eval_derivative_div_eval_of_ne_zero hqw
    rw [hderiv, zero_div] at h
    simpa [one_div] using h.symm
  have him0 : (q.roots.map fun r ↦ ((w - r)⁻¹).im).sum = 0 := by
    simpa [← Complex.imLm_coe, map_multiset_sum] using congrArg Complex.im hlog
  have hcard : 0 < q.roots.card := by
    rw [← hsp.natDegree_eq_card_roots]
    omega
  obtain ⟨r₀, hr₀⟩ := Multiset.card_pos_iff_exists_mem.mp hcard
  have hneg : ∀ r ∈ q.roots, ((w - r)⁻¹).im < 0 := fun r hr ↦ by
    have hr_im : r.im ≤ 0 := hq.im_le_zero_of_eval_eq_zero ((mem_roots hq0).mp hr)
    have hwr_im : 0 < (w - r).im := by rw [Complex.sub_im]; linarith
    have hwr_ne : w - r ≠ 0 := fun h0 ↦ by simp [h0] at hwr_im
    rw [Complex.inv_im, neg_div]
    exact neg_lt_zero.mpr (div_pos hwr_im (Complex.normSq_pos.mpr hwr_ne))
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hr₀
  have htail : 0 ≤ (t.map fun r ↦ -((w - r)⁻¹).im).sum :=
    Multiset.sum_nonneg fun y hy ↦ by
      rcases Multiset.mem_map.mp hy with ⟨r, hr_t, rfl⟩
      linarith [hneg r (ht ▸ Multiset.mem_cons_of_mem hr_t)]
  rw [Multiset.sum_map_neg] at htail
  rw [ht, Multiset.map_cons, Multiset.sum_cons] at him0
  linarith [hneg r₀ hr₀]

/-- The derivative of an upper-half-plane stable polynomial is upper-half-plane stable or zero. -/
theorem IsUpperHalfPlaneStable.derivative {q : ℂ[X]} (hq : IsUpperHalfPlaneStable q) :
    IsUpperHalfPlaneStableOrZero q.derivative := by
  by_cases hd : q.natDegree = 0
  · exact Or.inl (derivative_of_natDegree_zero hd)
  · exact Or.inr (hq.derivative_of_natDegree_pos (by omega))

/-- Differentiation preserves `PaperLib.Polynomial.IsUpperHalfPlaneStableOrZero`. -/
theorem IsUpperHalfPlaneStableOrZero.derivative {q : ℂ[X]} (hq : IsUpperHalfPlaneStableOrZero q) :
    IsUpperHalfPlaneStableOrZero q.derivative := by
  rcases hq with rfl | hq
  · simp [isUpperHalfPlaneStableOrZero_def]
  · exact hq.derivative

/-- Iterated differentiation preserves `PaperLib.Polynomial.IsUpperHalfPlaneStableOrZero`. -/
theorem IsUpperHalfPlaneStableOrZero.iterate_derivative {q : ℂ[X]}
    (hq : IsUpperHalfPlaneStableOrZero q) (j : ℕ) :
    IsUpperHalfPlaneStableOrZero (_root_.Polynomial.derivative^[j] q) := by
  induction j generalizing q with
  | zero => exact hq
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact ih hq.derivative

private lemma norm_inv_add_I_div_two_mul_sq {u : ℂ} (hu : u ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ‖u⁻¹ + Complex.I / (2 * (δ : ℂ))‖ ^ 2 - (1 / (2 * δ)) ^ 2 =
      (δ - u.im) / (δ * ‖u‖ ^ 2) := by
  have h2δ : (0 : ℝ) < 2 * δ := by positivity
  have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  have hu2 : 0 < ‖u‖ ^ 2 := by positivity
  have halg : u⁻¹ + Complex.I / (2 * (δ : ℂ)) =
      (2 * (δ : ℂ) + Complex.I * u) / (u * (2 * (δ : ℂ))) := by
    field_simp [hu, hδc]
  have h2δ_norm : ‖(2 * (δ : ℂ))‖ = 2 * δ := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_of_nonneg h2δ.le]
  rw [halg, norm_div, norm_mul, h2δ_norm, div_pow, mul_pow]
  have hnum : ‖2 * (δ : ℂ) + Complex.I * u‖ ^ 2 = 4 * δ ^ 2 - 4 * δ * u.im + ‖u‖ ^ 2 := by
    have husq : u.re ^ 2 + u.im ^ 2 = ‖u‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re,
      Complex.im_ofNat, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im,
      Complex.mul_im]
    linear_combination husq
  rw [hnum]
  field_simp [hδ.ne', hu2.ne']
  ring

private lemma norm_inv_add_I_div_two_mul_le_iff {u : ℂ} (hu : u ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ‖u⁻¹ + Complex.I / (2 * (δ : ℂ))‖ ≤ 1 / (2 * δ) ↔ δ ≤ u.im := by
  have hsq := norm_inv_add_I_div_two_mul_sq hu hδ
  have hden : 0 < δ * ‖u‖ ^ 2 := by positivity
  refine ⟨fun hle ↦ ?_, fun him ↦ ?_⟩
  · have hsub : (δ - u.im) / (δ * ‖u‖ ^ 2) ≤ 0 := by
      rw [← hsq]
      linarith [pow_le_pow_left₀ (norm_nonneg _) hle 2]
    rw [div_le_iff₀ hden] at hsub
    linarith
  · have hsub : ‖u⁻¹ + Complex.I / (2 * (δ : ℂ))‖ ^ 2 - (1 / (2 * δ)) ^ 2 ≤ 0 := by
      rw [hsq]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
    exact le_of_sq_le_sq (by linarith) (by positivity)

/-- **General-Order Laguerre Polar-Derivative Stability Preservation on `ℋ`**: if `q : ℂ[X]` is
upper-half-plane stable, `1 ≤ k`, `q.natDegree ≤ k`, and `ζ : ℂ` lies in the open upper half-plane
(`0 < ζ.im`), then the order-`k` polar derivative `polarDeriv k ζ q` is upper-half-plane stable. -/
theorem IsUpperHalfPlaneStable.polarDeriv_of_natDegree_le {q : ℂ[X]}
    (hq : IsUpperHalfPlaneStable q) {k : ℕ} (hk : 1 ≤ k) (hdeg : q.natDegree ≤ k)
    {ζ : ℂ} (hζ : 0 < ζ.im) :
    IsUpperHalfPlaneStable (polarDeriv k ζ q) := by
  intro w hw hev
  have hq0 : q ≠ 0 := hq.ne_zero
  have hqw : q.eval w ≠ 0 := hq w hw
  have hkc : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hwζ : w ≠ ζ := by
    rintro rfl
    rw [eval_polarDeriv_self, mul_eq_zero] at hev
    exact hqw (hev.resolve_left hkc)
  have hdiv : (k : ℂ) + (ζ - w) * (q.derivative.eval w / q.eval w) = 0 := by
    rw [eval_polarDeriv] at hev
    have := congrArg (· / q.eval w) hev
    rwa [add_div, mul_div_cancel_right₀ _ hqw, mul_div_assoc, zero_div] at this
  have hsp : q.Splits := IsAlgClosed.splits q
  rw [hsp.eval_derivative_div_eval_of_ne_zero hqw] at hdiv
  simp only [one_div] at hdiv
  set S : ℂ := (q.roots.map fun ρ ↦ (w - ρ)⁻¹).sum
  have hsub_ne : w - ζ ≠ 0 := sub_ne_zero.mpr hwζ
  have hlin : (w - ζ) * S = (k : ℂ) := by linear_combination -hdiv
  have hinv_eq : (w - ζ)⁻¹ = (k : ℂ)⁻¹ * S := by
    calc
      (w - ζ)⁻¹ = (w - ζ)⁻¹ * ((k : ℂ)⁻¹ * ((w - ζ) * S)) := by
        rw [hlin, inv_mul_cancel₀ hkc, mul_one]
      _ = (k : ℂ)⁻¹ * (((w - ζ)⁻¹ * (w - ζ)) * S) := by ring
      _ = (k : ℂ)⁻¹ * S := by rw [inv_mul_cancel₀ hsub_ne, one_mul]
  set δ : ℝ := w.im
  set c : ℂ := Complex.I / (2 * (δ : ℂ))
  have hs_eq : q.roots.card = q.natDegree := hsp.natDegree_eq_card_roots.symm
  have hs_le : q.roots.card ≤ k := hs_eq ▸ hdeg
  have hk_split : (q.roots.card : ℂ) + ((k - q.roots.card : ℕ) : ℂ) = (k : ℂ) := by
    exact_mod_cast Nat.add_sub_of_le hs_le
  have hshift :
      (w - ζ)⁻¹ + c =
        (k : ℂ)⁻¹ * ((q.roots.map fun ρ ↦ (w - ρ)⁻¹ + c).sum +
          ((k - q.roots.card : ℕ) : ℂ) * c) := by
    rw [Multiset.sum_map_add, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, hinv_eq]
    calc
      (k : ℂ)⁻¹ * S + c = (k : ℂ)⁻¹ * S + (k : ℂ)⁻¹ * ((k : ℂ) * c) := by
        rw [inv_mul_cancel_left₀ hkc]
      _ = (k : ℂ)⁻¹ * (S + ((q.roots.card : ℂ) * c + ((k - q.roots.card : ℕ) : ℂ) * c)) := by
        rw [← add_mul, hk_split, mul_add]
      _ = (k : ℂ)⁻¹ * ((S + (q.roots.card : ℂ) * c) + ((k - q.roots.card : ℕ) : ℂ) * c) := by
        ring
  have hc_norm : ‖c‖ = 1 / (2 * δ) := by
    have h2δ : (0 : ℝ) < 2 * δ := by positivity
    rw [norm_div, Complex.norm_I, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
      Complex.norm_of_nonneg h2δ.le]
  have hroot_le : ∀ ρ ∈ q.roots, ‖(w - ρ)⁻¹ + c‖ ≤ 1 / (2 * δ) := fun ρ hρ ↦ by
    have hρ_im : ρ.im ≤ 0 := hq.im_le_zero_of_eval_eq_zero ((mem_roots hq0).mp hρ)
    have hwρ : w - ρ ≠ 0 := sub_ne_zero.mpr fun h ↦ hqw (h ▸ (mem_roots hq0).mp hρ)
    refine (norm_inv_add_I_div_two_mul_le_iff hwρ hw).mpr ?_
    rw [Complex.sub_im]
    linarith
  have hsum_le :
      ‖(q.roots.map fun ρ ↦ (w - ρ)⁻¹ + c).sum‖ ≤ (q.roots.card : ℝ) * (1 / (2 * δ)) := by
    calc
      ‖(q.roots.map fun ρ ↦ (w - ρ)⁻¹ + c).sum‖
          ≤ ((q.roots.map fun ρ ↦ (w - ρ)⁻¹ + c).map fun z ↦ ‖z‖).sum := norm_multiset_sum_le _
      _ = (q.roots.map fun ρ ↦ ‖(w - ρ)⁻¹ + c‖).sum := by rw [Multiset.map_map]; rfl
      _ ≤ (q.roots.map fun _ ↦ 1 / (2 * δ)).sum := Multiset.sum_map_le_sum_map _ _ hroot_le
      _ = (q.roots.card : ℝ) * (1 / (2 * δ)) := by
        rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
  have hpole_le : ‖(w - ζ)⁻¹ + c‖ ≤ 1 / (2 * δ) := by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hk_real : (q.roots.card : ℝ) + ((k - q.roots.card : ℕ) : ℝ) = (k : ℝ) := by
      exact_mod_cast Nat.add_sub_of_le hs_le
    rw [hshift, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hk_pos]
    calc
      ‖(q.roots.map fun ρ ↦ (w - ρ)⁻¹ + c).sum + ((k - q.roots.card : ℕ) : ℂ) * c‖
          ≤ ‖(q.roots.map fun ρ ↦ (w - ρ)⁻¹ + c).sum‖ +
              ‖((k - q.roots.card : ℕ) : ℂ) * c‖ := norm_add_le _ _
      _ ≤ (q.roots.card : ℝ) * (1 / (2 * δ)) +
            ((k - q.roots.card : ℕ) : ℝ) * (1 / (2 * δ)) := by
        rw [norm_mul, Complex.norm_natCast, hc_norm]
        linarith
      _ = (k : ℝ) * (1 / (2 * δ)) := by rw [← add_mul, hk_real]
  have him_le : δ ≤ (w - ζ).im := (norm_inv_add_I_div_two_mul_le_iff hsub_ne hw).mp hpole_le
  rw [Complex.sub_im] at him_le
  linarith

/-- Iterated Laguerre polar derivative along a list `rs : List ℂ` of roots, defined recursively by
`iterPolarDeriv [] = LinearMap.id` and
`iterPolarDeriv (r :: rs) = (iterPolarDeriv rs).comp (polarDeriv (r :: rs).length (-r))`. -/
@[expose]
noncomputable def iterPolarDeriv : List ℂ → (ℂ[X] →ₗ[ℂ] ℂ[X])
  | [] => LinearMap.id
  | r :: rs => (iterPolarDeriv rs).comp (polarDeriv (r :: rs).length (-r))

/-- Structural unfolding equation for `PaperLib.Polynomial.iterPolarDeriv`. -/
theorem iterPolarDeriv_def (rs : List ℂ) :
    iterPolarDeriv rs =
      match rs with
      | [] => LinearMap.id
      | r :: tail => (iterPolarDeriv tail).comp (polarDeriv (r :: tail).length (-r)) := by
  cases rs <;> rfl

/-- On the empty list, `PaperLib.Polynomial.iterPolarDeriv []` is the identity linear map. -/
@[simp, grind =]
theorem iterPolarDeriv_nil : iterPolarDeriv [] = LinearMap.id := rfl

/-- On `r :: rs`, `PaperLib.Polynomial.iterPolarDeriv` first applies
`polarDeriv (r :: rs).length (-r)` and then `iterPolarDeriv rs`. -/
@[simp, grind =]
theorem iterPolarDeriv_cons (r : ℂ) (rs : List ℂ) :
    iterPolarDeriv (r :: rs) =
      (iterPolarDeriv rs).comp (polarDeriv (r :: rs).length (-r)) := rfl

/-- Pointwise evaluation of `PaperLib.Polynomial.iterPolarDeriv []` on `q : ℂ[X]`. -/
theorem iterPolarDeriv_nil_apply (q : ℂ[X]) : iterPolarDeriv [] q = q := rfl

/-- Pointwise evaluation of `PaperLib.Polynomial.iterPolarDeriv (r :: rs)` on `q : ℂ[X]`. -/
theorem iterPolarDeriv_cons_apply (r : ℂ) (rs : List ℂ) (q : ℂ[X]) :
    iterPolarDeriv (r :: rs) q = iterPolarDeriv rs (polarDeriv (r :: rs).length (-r) q) := rfl

/-- Repeated degree drop for `PaperLib.Polynomial.iterPolarDeriv`: if `q.degree ≤ rs.length`, then
`(iterPolarDeriv rs q).degree ≤ 0`. -/
theorem degree_iterPolarDeriv_le_zero {rs : List ℂ} {q : ℂ[X]} (hq : q.degree ≤ rs.length) :
    (iterPolarDeriv rs q).degree ≤ 0 := by
  induction rs generalizing q with
  | nil => simpa using hq
  | cons r tail ih =>
    rw [iterPolarDeriv_cons_apply]
    refine ih ?_
    have hstep := degree_polarDeriv_le (n := (r :: tail).length) (by simp) (-r) hq
    simpa using hstep

/-- If `q.natDegree ≤ rs.length`, then `iterPolarDeriv rs q` is the constant polynomial
`C ((iterPolarDeriv rs q).coeff 0)`. -/
theorem iterPolarDeriv_eq_C_coeff_zero {rs : List ℂ} {q : ℂ[X]} (hq : q.natDegree ≤ rs.length) :
    iterPolarDeriv rs q = C ((iterPolarDeriv rs q).coeff 0) :=
  eq_C_of_degree_le_zero
    (degree_iterPolarDeriv_le_zero (degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hq)))

/-- Iterated polar-derivative stability preservation: if `q : ℂ[X]` is upper-half-plane stable,
every `r ∈ rs` lies in the open lower half-plane (`r.im < 0`), and `q.natDegree ≤ rs.length`,
then `iterPolarDeriv rs q` is upper-half-plane stable. -/
theorem IsUpperHalfPlaneStable.iterPolarDeriv {q : ℂ[X]} (hq : IsUpperHalfPlaneStable q)
    {rs : List ℂ} (hrs : ∀ r ∈ rs, r.im < 0) (hdeg : q.natDegree ≤ rs.length) :
    IsUpperHalfPlaneStable (iterPolarDeriv rs q) := by
  induction rs generalizing q with
  | nil => simpa using hq
  | cons r tail ih =>
    rw [iterPolarDeriv_cons_apply]
    have hr : 0 < (-r).im := by
      rw [Complex.neg_im, neg_pos]
      exact hrs r List.mem_cons_self
    have hq' : IsUpperHalfPlaneStable (polarDeriv (r :: tail).length (-r) q) :=
      hq.polarDeriv_of_natDegree_le (by simp) hdeg hr
    have hdeg' : (polarDeriv (r :: tail).length (-r) q).natDegree ≤ tail.length := by
      have hd := degree_polarDeriv_le (n := (r :: tail).length) (by simp) (-r)
        (degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hdeg))
      exact natDegree_le_of_degree_le (by simpa using hd)
    exact ih hq' (fun x hx ↦ hrs x (List.mem_cons_of_mem r hx)) hdeg'

end GaussLucasAndPolarDeriv

section UnivariateWitnesses

/-- Canonical real-root witness: `X - 1 : ℂ[X]` is upper-half-plane stable. -/
theorem isUpperHalfPlaneStable_X_sub_one : IsUpperHalfPlaneStable (X - 1 : ℂ[X]) := by
  simpa using isUpperHalfPlaneStable_X_sub_C (r := 1) |>.mpr (by simp)

/-- Canonical lower-half-plane root witness: `X + C Complex.I : ℂ[X]` is upper-half-plane
stable. -/
theorem isUpperHalfPlaneStable_X_add_I : IsUpperHalfPlaneStable (X + C Complex.I : ℂ[X]) := by
  have heq : (X + C Complex.I : ℂ[X]) = X - C (-Complex.I) := by simp [sub_neg_eq_add]
  rw [heq, isUpperHalfPlaneStable_X_sub_C]
  simp

/-- Canonical instability witness: `X - C Complex.I : ℂ[X]` vanishes at `Complex.I ∈ ℋ` and is not
upper-half-plane stable. -/
theorem not_isUpperHalfPlaneStable_X_sub_I :
    ¬ IsUpperHalfPlaneStable (X - C Complex.I : ℂ[X]) := by
  rw [isUpperHalfPlaneStable_X_sub_C]
  norm_num

end UnivariateWitnesses

end PaperLib.Polynomial

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

section MultivariateWitnesses

/-- Canonical bivariate stability witness: `X 0 + X 1 : MvPolynomial (Fin 2) ℂ` is upper-half-plane
stable. -/
theorem isUpperHalfPlaneStable_X_zero_add_X_one :
    IsUpperHalfPlaneStable (X 0 + X 1 : MvPolynomial (Fin 2) ℂ) := by
  simpa using PaperLib.Polynomial.isUpperHalfPlaneStable_X.aeval_add_fin_two

/-- Canonical bivariate instability witness: `X 0 * X 1 + 1 : MvPolynomial (Fin 2) ℂ` vanishes at
`(Complex.I, Complex.I) ∈ ℋ²` and is not upper-half-plane stable despite having positive real
coefficients. -/
theorem not_isUpperHalfPlaneStable_X_zero_mul_X_one_add_one :
    ¬ IsUpperHalfPlaneStable (X 0 * X 1 + 1 : MvPolynomial (Fin 2) ℂ) := by
  intro h
  refine h (fun _ ↦ Complex.I) (fun _ ↦ by simp) ?_
  simp

end MultivariateWitnesses

end PaperLib.MvPolynomial
