module

public import PaperLib.Algebra.Polynomial.BivariateShift
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import PaperLib.Algebra.Polynomial.BivariateDerivative
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Bivariate Resultant Projection

This module develops the bivariate resultant projection theorem for polynomials `P Q : K[X][Y]` over
an algebraically closed field `K`, together with variable-swap and base-change extensions for
`P Q : R[X][Y]` pushed to `K` along a ring homomorphism `φ : R →+* K`.

## Main declarations

* `Polynomial.not_isCoprime_iff_exists_eval_eq_zero`: over an algebraically closed field `K`, two
  polynomials `f g : K[X]` fail to be coprime if and only if they share a common root in `K`.
* `Polynomial.resultant_eq_zero_iff_of_natDegree_le`: bounded resultant vanishing criterion over
  `[Field K] [IsAlgClosed K]` for `f.natDegree ≤ m`, `g.natDegree ≤ n`, and `0 < m + n`.
* `Polynomial.Bivariate.swap_map_mapRingHom`, `Polynomial.Bivariate.eval_resultant`,
  `Polynomial.Bivariate.eval₂_resultant`,
  `Polynomial.Bivariate.resultant_mapRingHom_of_natDegree_eq`,
  `Polynomial.Bivariate.resultant_mapRingHom_of_injective`,
  `Polynomial.Bivariate.eval_resultant_mapRingHom_of_injective`: compatibility of `swap` and
  `resultant` with coefficient maps and specializations.
* `Polynomial.Bivariate.resultant_eval_eq_zero_iff`,
  `Polynomial.Bivariate.resultant_eval_eq_zero_iff_of_leadingCoeff_eval_ne_zero`: bivariate
  resultant projection theorem characterizing `(P.resultant Q).eval α = 0` via common vanishing
  of leading coefficients or existence of a common root `(α, β)` in `K × K`.
* `Polynomial.Bivariate.resultant_swap_eval_eq_zero_iff`,
  `Polynomial.Bivariate.resultant_swap_eval_eq_zero_iff_of_leadingCoeff_eval_ne_zero`: swapped
  projection theorem onto the second coordinate.
* `Polynomial.Bivariate.eval₂_resultant_eq_zero_iff`,
  `Polynomial.Bivariate.eval₂_resultant_swap_eq_zero_iff`,
  `Polynomial.Bivariate.eval₂_resultant_eq_zero_iff_of_natDegree_eq`,
  `Polynomial.Bivariate.eval₂_resultant_eq_zero_iff_of_injective`,
  `Polynomial.Bivariate.eval₂_resultant_swap_eq_zero_iff_of_injective`: base-change projection
  theorems for `P Q : R[X][Y]` pushed along `Polynomial.mapRingHom φ : R[X] →+* K[X]`.
* `Polynomial.Bivariate.resultant_hyperbola_circle_eq`,
  `Polynomial.Bivariate.hyperbola_circle_eval_zero_witness`,
  `Polynomial.Bivariate.hyperbola_circle_complex_common_root_witness`,
  `Polynomial.Bivariate.asymptotic_leadingCoeff_zero_witness`,
  `Polynomial.Bivariate.swap_asymmetric_witness`,
  `Polynomial.Bivariate.resultant_eval_eq_zero_degree_zero_sharpness`,
  `Polynomial.Bivariate.resultant_eval_eq_zero_not_isAlgClosed_sharpness`,
  `Polynomial.Bivariate.eval₂_resultant_not_injective_sharpness`: non-vacuity and sharpness
  witnesses on `ℤ[X][Y]`, `ℂ[X][Y]`, `ℝ[X][Y]`, and `AlgebraicClosure (ZMod 2)`.
-/

@[expose] public section

open scoped Polynomial.Bivariate

namespace Polynomial

section UnivariateBoundedResultant

/-- Over an algebraically closed field `K`, two univariate polynomials `f g : K[X]` fail to be
coprime if and only if they have a common root in `K`. -/
theorem not_isCoprime_iff_exists_eval_eq_zero {K : Type*} [Field K] [IsAlgClosed K]
    (f g : K[X]) :
    ¬ IsCoprime f g ↔ ∃ β : K, f.eval β = 0 ∧ g.eval β = 0 := by
  classical
  constructor
  · intro hnc
    by_cases hfg : f = 0 ∧ g = 0
    · exact ⟨0, by simp [hfg.1, hfg.2]⟩
    have hd_ne : EuclideanDomain.gcd f g ≠ 0 := by
      intro hd
      exact hfg (EuclideanDomain.gcd_eq_zero_iff.mp hd)
    have hdeg : (EuclideanDomain.gcd f g).degree ≠ 0 := by
      intro h0
      exact hnc (EuclideanDomain.gcd_isUnit_iff.mp (isUnit_iff_degree_eq_zero.mpr h0))
    obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root _ hdeg
    exact ⟨β, (isRoot_gcd_iff_isRoot_left_right.mp hβ).1,
      (isRoot_gcd_iff_isRoot_left_right.mp hβ).2⟩
  · rintro ⟨β, hfβ, hgβ⟩ ⟨a, b, hab⟩
    have h1 := congrArg (Polynomial.eval β) hab
    simp only [eval_add, eval_mul, eval_one, hfβ, hgβ, mul_zero, add_zero] at h1
    exact zero_ne_one h1

private lemma resultant_eq_zero_iff_of_coeff_ne_zero {K : Type*} [Field K] [IsAlgClosed K]
    {f g : K[X]} {m n : ℕ} (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (hfc : f.coeff m ≠ 0) :
    f.resultant g m n = 0 ↔
      (f.coeff m = 0 ∧ g.coeff n = 0) ∨ ∃ β : K, f.eval β = 0 ∧ g.eval β = 0 := by
  have hfdeg : f.natDegree = m := natDegree_eq_of_le_of_coeff_ne_zero hf hfc
  have hf0 : f ≠ 0 := fun h ↦ by simp [h] at hfc
  have hres : f.resultant g m n = f.coeff m ^ (n - g.natDegree) * f.resultant g := by
    conv_lhs => rw [← hfdeg, ← Nat.add_sub_cancel' hg]
    rw [resultant_add_right_deg _ _ _ _ _ le_rfl, hfdeg]
  rw [hres, mul_eq_zero, or_iff_right (pow_ne_zero _ hfc), resultant_eq_zero_iff,
    and_iff_right (Or.inl hf0), not_isCoprime_iff_exists_eval_eq_zero]
  exact ⟨Or.inr, fun h ↦ h.resolve_left (fun hc ↦ hfc hc.1)⟩

/-- **Bounded resultant vanishing criterion over an algebraically closed field.**
Let `K` be an algebraically closed field and let `f g : K[X]` have formal degree bounds `m` and `n`
satisfying `f.natDegree ≤ m`, `g.natDegree ≤ n`, and `0 < m + n`. Then `f.resultant g m n = 0` if
and only if either both formal leading coefficients `f.coeff m` and `g.coeff n` vanish, or `f` and
`g` share a common root in `K`. -/
theorem resultant_eq_zero_iff_of_natDegree_le {K : Type*} [Field K] [IsAlgClosed K]
    {f g : K[X]} {m n : ℕ} (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (hdeg : 0 < m + n) :
    f.resultant g m n = 0 ↔
      (f.coeff m = 0 ∧ g.coeff n = 0) ∨ ∃ β : K, f.eval β = 0 ∧ g.eval β = 0 := by
  by_cases hfc : f.coeff m = 0
  · by_cases hgc : g.coeff n = 0
    · refine iff_of_true ?_ (Or.inl ⟨hfc, hgc⟩)
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [resultant_zero_left_deg, hfc, zero_pow (by omega)]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [resultant_zero_right_deg, hgc, zero_pow (by omega)]
      have hf_lt : f.natDegree < m := lt_of_le_of_ne hf fun h ↦ by
        rcases eq_or_ne f 0 with rfl | hf0
        · simp at h; omega
        · exact leadingCoeff_ne_zero.mpr hf0 (by simpa [leadingCoeff, h] using hfc)
      have hg_lt : g.natDegree < n := lt_of_le_of_ne hg fun h ↦ by
        rcases eq_or_ne g 0 with rfl | hg0
        · simp at h; omega
        · exact leadingCoeff_ne_zero.mpr hg0 (by simpa [leadingCoeff, h] using hgc)
      exact resultant_eq_zero_of_lt_lt f g m n hf_lt hg_lt
    · rw [resultant_comm, mul_eq_zero, or_iff_right (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)),
        resultant_eq_zero_iff_of_coeff_ne_zero hg hf hgc]
      aesop
  · exact resultant_eq_zero_iff_of_coeff_ne_zero hf hg hfc

end UnivariateBoundedResultant

namespace Bivariate

section BaseChangeAndSwap

/-- Pushing coefficients along `Polynomial.mapRingHom φ` commutes with `Polynomial.Bivariate.swap`.
-/
theorem swap_map_mapRingHom {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (P : R[X][Y]) :
    (swap P).map (mapRingHom φ) = swap (P.map (mapRingHom φ)) := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ =>
    simp only [Polynomial.map_add, map_add, h₁, h₂]
  | monomial n p =>
    have hC : (mapRingHom φ).comp C = C.comp φ := RingHom.ext fun a ↦ by simp
    simp only [map_monomial, coe_mapRingHom, swap_monomial, Polynomial.map_mul,
      Polynomial.map_map, hC]
    rw [← Polynomial.map_map, Polynomial.map_C, coe_mapRingHom, Polynomial.map_pow,
      Polynomial.map_X]

/-- Evaluating the `Y`-resultant `P.resultant Q : R[X]` at `α : R` equals the bounded resultant of
the specialized univariate polynomials `P.map (evalRingHom α)` and `Q.map (evalRingHom α)` at degree
bounds `P.natDegree` and `Q.natDegree`. -/
theorem eval_resultant {R : Type*} [CommRing R] (P Q : R[X][Y]) (α : R) :
    (P.resultant Q).eval α =
      (P.map (evalRingHom α)).resultant (Q.map (evalRingHom α)) P.natDegree Q.natDegree := by
  rw [← coe_evalRingHom, resultant_map_map]

/-- Evaluating the `Y`-resultant `P.resultant Q : R[X]` along `φ : R →+* S` at `α : S` equals the
bounded resultant of `P.map (eval₂RingHom φ α)` and `Q.map (eval₂RingHom φ α)` at degree bounds
`P.natDegree` and `Q.natDegree`. -/
theorem eval₂_resultant {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (P Q : R[X][Y]) (α : S) :
    (P.resultant Q).eval₂ φ α =
      (P.map (eval₂RingHom φ α)).resultant (Q.map (eval₂RingHom φ α)) P.natDegree Q.natDegree := by
  rw [← coe_eval₂RingHom, resultant_map_map]

/-- Pushing `P Q : R[X][Y]` along `mapRingHom φ` commutes with `Polynomial.resultant` whenever
`mapRingHom φ` preserves both outer degrees. -/
theorem resultant_mapRingHom_of_natDegree_eq {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {P Q : R[X][Y]}
    (hP : (P.map (mapRingHom φ)).natDegree = P.natDegree)
    (hQ : (Q.map (mapRingHom φ)).natDegree = Q.natDegree) :
    (P.map (mapRingHom φ)).resultant (Q.map (mapRingHom φ)) = (P.resultant Q).map φ := by
  change resultant (P.map (mapRingHom φ)) (Q.map (mapRingHom φ))
    (P.map (mapRingHom φ)).natDegree (Q.map (mapRingHom φ)).natDegree = _
  rw [hP, hQ, resultant_map_map, coe_mapRingHom]

/-- Pushing `P Q : R[X][Y]` along `mapRingHom φ` for an injective ring homomorphism `φ : R →+* S`
commutes with `Polynomial.resultant`. -/
theorem resultant_mapRingHom_of_injective {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (hφ : Function.Injective φ) (P Q : R[X][Y]) :
    (P.map (mapRingHom φ)).resultant (Q.map (mapRingHom φ)) = (P.resultant Q).map φ := by
  have hmap : Function.Injective (mapRingHom φ) := by
    rw [coe_mapRingHom]
    exact Polynomial.map_injective φ hφ
  exact resultant_mapRingHom_of_natDegree_eq φ
    (natDegree_map_eq_of_injective hmap P) (natDegree_map_eq_of_injective hmap Q)

/-- For an injective ring homomorphism `φ : R →+* S`, evaluating the resultant of the pushed
polynomials `P.map (mapRingHom φ)` and `Q.map (mapRingHom φ)` at `α : S` equals
`(P.resultant Q).eval₂ φ α`. -/
theorem eval_resultant_mapRingHom_of_injective {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (hφ : Function.Injective φ) (P Q : R[X][Y]) (α : S) :
    ((P.map (mapRingHom φ)).resultant (Q.map (mapRingHom φ))).eval α =
      (P.resultant Q).eval₂ φ α := by
  rw [resultant_mapRingHom_of_injective φ hφ, eval_map]

end BaseChangeAndSwap

section BivariateProjection

/-- **Bivariate resultant projection theorem.**
Let `K` be an algebraically closed field and let `P Q : K[X][Y]` satisfy
`0 < P.natDegree + Q.natDegree`. Then for every `α : K`, `(P.resultant Q).eval α = 0` if and only
if either both outer leading coefficients `P.leadingCoeff` and `Q.leadingCoeff` vanish at `α`, or
there exists `β : K` such that `P.evalEval α β = 0` and `Q.evalEval α β = 0`. -/
theorem resultant_eval_eq_zero_iff {K : Type*} [Field K] [IsAlgClosed K]
    {P Q : K[X][Y]} (hdeg : 0 < P.natDegree + Q.natDegree) (α : K) :
    (P.resultant Q).eval α = 0 ↔
      (P.leadingCoeff.eval α = 0 ∧ Q.leadingCoeff.eval α = 0) ∨
        ∃ β : K, P.evalEval α β = 0 ∧ Q.evalEval α β = 0 := by
  rw [eval_resultant, resultant_eq_zero_iff_of_natDegree_le natDegree_map_le natDegree_map_le hdeg]
  simp only [coeff_map, coe_evalRingHom, map_evalRingHom_eval]
  rfl

/-- If at least one outer leading coefficient of `P, Q : K[X][Y]` is nonzero at `α : K`, then
`(P.resultant Q).eval α = 0` holds if and only if `P` and `Q` have a common root `(α, β)` in
`K × K`, with no positive-degree hypothesis needed. -/
theorem resultant_eval_eq_zero_iff_of_leadingCoeff_eval_ne_zero
    {K : Type*} [Field K] [IsAlgClosed K]
    {P Q : K[X][Y]} {α : K}
    (hlc : P.leadingCoeff.eval α ≠ 0 ∨ Q.leadingCoeff.eval α ≠ 0) :
    (P.resultant Q).eval α = 0 ↔ ∃ β : K, P.evalEval α β = 0 ∧ Q.evalEval α β = 0 := by
  rcases Nat.eq_zero_or_pos (P.natDegree + Q.natDegree) with h0 | hpos
  · have hP0 : P.natDegree = 0 := by omega
    have hQ0 : Q.natDegree = 0 := by omega
    have hP : P = C P.leadingCoeff := by
      rw [leadingCoeff, hP0]; exact eq_C_of_natDegree_eq_zero hP0
    have hQ : Q = C Q.leadingCoeff := by
      rw [leadingCoeff, hQ0]; exact eq_C_of_natDegree_eq_zero hQ0
    have hres : P.resultant Q = 1 := by
      change resultant P Q P.natDegree Q.natDegree = 1
      rw [hP0, hQ0, resultant_zero_left_deg, pow_zero]
    rw [hres, eval_one]
    refine iff_of_false one_ne_zero ?_
    rintro ⟨β, hPβ, hQβ⟩
    rw [hP, evalEval_C] at hPβ
    rw [hQ, evalEval_C] at hQβ
    exact hlc.elim (fun h ↦ h hPβ) (fun h ↦ h hQβ)
  · rw [resultant_eval_eq_zero_iff hpos α]
    exact or_iff_right fun h ↦ hlc.elim (fun hne ↦ hne h.1) (fun hne ↦ hne h.2)

/-- **Swapped bivariate resultant projection theorem.**
Let `K` be an algebraically closed field and let `P Q : K[X][Y]` satisfy
`0 < (swap P).natDegree + (swap Q).natDegree`. Then for every `α : K`,
`((swap P).resultant (swap Q)).eval α = 0` if and only if either both swapped outer leading
coefficients vanish at `α`, or there exists `β : K` such that `P.evalEval β α = 0` and
`Q.evalEval β α = 0`. -/
theorem resultant_swap_eval_eq_zero_iff {K : Type*} [Field K] [IsAlgClosed K]
    {P Q : K[X][Y]} (hdeg : 0 < (swap P).natDegree + (swap Q).natDegree) (α : K) :
    ((swap P).resultant (swap Q)).eval α = 0 ↔
      ((swap P).leadingCoeff.eval α = 0 ∧ (swap Q).leadingCoeff.eval α = 0) ∨
        ∃ β : K, P.evalEval β α = 0 ∧ Q.evalEval β α = 0 := by
  rw [resultant_eval_eq_zero_iff hdeg α]
  simp only [evalEval_swap]

/-- If at least one outer leading coefficient of `swap P` or `swap Q` is nonzero at `α : K`, then
`((swap P).resultant (swap Q)).eval α = 0` if and only if `P` and `Q` have a common root `(β, α)`
in `K × K`. -/
theorem resultant_swap_eval_eq_zero_iff_of_leadingCoeff_eval_ne_zero
    {K : Type*} [Field K] [IsAlgClosed K]
    {P Q : K[X][Y]} {α : K}
    (hlc : (swap P).leadingCoeff.eval α ≠ 0 ∨ (swap Q).leadingCoeff.eval α ≠ 0) :
    ((swap P).resultant (swap Q)).eval α = 0 ↔
      ∃ β : K, P.evalEval β α = 0 ∧ Q.evalEval β α = 0 := by
  rw [resultant_eval_eq_zero_iff_of_leadingCoeff_eval_ne_zero hlc]
  simp only [evalEval_swap]

/-- **Base-change bivariate resultant projection theorem.**
Let `R` be a commutative ring, `φ : R →+* K` a ring homomorphism into an algebraically closed field
`K`, and `P Q : R[X][Y]` satisfy `0 < P.natDegree + Q.natDegree`. Then for every `α : K`,
`(P.resultant Q).eval₂ φ α = 0` if and only if either both formal leading coefficients
`P.leadingCoeff` and `Q.leadingCoeff` vanish under `eval₂ φ α`, or the pushed polynomials
`P.map (mapRingHom φ)` and `Q.map (mapRingHom φ)` share a common root `(α, β)` in `K × K`.
No injectivity or degree-preservation hypothesis on `φ` is required. -/
theorem eval₂_resultant_eq_zero_iff {R K : Type*} [CommRing R] [Field K] [IsAlgClosed K]
    (φ : R →+* K) {P Q : R[X][Y]} (hdeg : 0 < P.natDegree + Q.natDegree) (α : K) :
    (P.resultant Q).eval₂ φ α = 0 ↔
      (P.leadingCoeff.eval₂ φ α = 0 ∧ Q.leadingCoeff.eval₂ φ α = 0) ∨
        ∃ β : K, (P.map (mapRingHom φ)).evalEval α β = 0 ∧
          (Q.map (mapRingHom φ)).evalEval α β = 0 := by
  rw [eval₂_resultant, resultant_eq_zero_iff_of_natDegree_le natDegree_map_le natDegree_map_le hdeg]
  simp only [coeff_map, coe_eval₂RingHom, eval_map, eval₂_eval₂RingHom_apply]
  rfl

/-- **Swapped base-change bivariate resultant projection theorem.**
Let `R` be a commutative ring, `φ : R →+* K` a ring homomorphism into an algebraically closed field
`K`, and `P Q : R[X][Y]` satisfy `0 < (swap P).natDegree + (swap Q).natDegree`. Then for every
`α : K`, `((swap P).resultant (swap Q)).eval₂ φ α = 0` if and only if either both swapped formal
leading coefficients vanish under `eval₂ φ α`, or the pushed polynomials `P.map (mapRingHom φ)`
and `Q.map (mapRingHom φ)` share a common root `(β, α)` in `K × K`. -/
theorem eval₂_resultant_swap_eq_zero_iff {R K : Type*} [CommRing R] [Field K] [IsAlgClosed K]
    (φ : R →+* K) {P Q : R[X][Y]}
    (hdeg : 0 < (swap P).natDegree + (swap Q).natDegree) (α : K) :
    ((swap P).resultant (swap Q)).eval₂ φ α = 0 ↔
      ((swap P).leadingCoeff.eval₂ φ α = 0 ∧ (swap Q).leadingCoeff.eval₂ φ α = 0) ∨
        ∃ β : K, (P.map (mapRingHom φ)).evalEval β α = 0 ∧
          (Q.map (mapRingHom φ)).evalEval β α = 0 := by
  rw [eval₂_resultant_eq_zero_iff φ hdeg α, swap_map_mapRingHom, swap_map_mapRingHom]
  simp only [evalEval_swap]

/-- **Degree-preserving base-change bivariate resultant projection theorem.**
When pushing `P Q : R[X][Y]` along `mapRingHom φ` preserves both outer degrees,
`(P.resultant Q).eval₂ φ α = 0` holds if and only if either the leading coefficients of the pushed
polynomials vanish at `α` or the pushed polynomials share a common root `(α, β)` in `K × K`. -/
theorem eval₂_resultant_eq_zero_iff_of_natDegree_eq
    {R K : Type*} [CommRing R] [Field K] [IsAlgClosed K]
    (φ : R →+* K) {P Q : R[X][Y]}
    (hP : (P.map (mapRingHom φ)).natDegree = P.natDegree)
    (hQ : (Q.map (mapRingHom φ)).natDegree = Q.natDegree)
    (hdeg : 0 < P.natDegree + Q.natDegree) (α : K) :
    (P.resultant Q).eval₂ φ α = 0 ↔
      ((P.map (mapRingHom φ)).leadingCoeff.eval α = 0 ∧
        (Q.map (mapRingHom φ)).leadingCoeff.eval α = 0) ∨
        ∃ β : K, (P.map (mapRingHom φ)).evalEval α β = 0 ∧
          (Q.map (mapRingHom φ)).evalEval α β = 0 := by
  rw [← eval_map, ← resultant_mapRingHom_of_natDegree_eq φ hP hQ]
  exact resultant_eval_eq_zero_iff (by omega) α

/-- **Injective base-change bivariate resultant projection theorem.**
If `φ : R →+* K` is an injective ring homomorphism into an algebraically closed field `K` and
`P Q : R[X][Y]` satisfy `0 < P.natDegree + Q.natDegree`, then `(P.resultant Q).eval₂ φ α = 0` if
and only if either the outer leading coefficients of `P.map (mapRingHom φ)` and
`Q.map (mapRingHom φ)` both vanish at `α`, or `P.map (mapRingHom φ)` and `Q.map (mapRingHom φ)`
share a common root `(α, β)` in `K × K`. -/
theorem eval₂_resultant_eq_zero_iff_of_injective
    {R K : Type*} [CommRing R] [Field K] [IsAlgClosed K]
    (φ : R →+* K) (hφ : Function.Injective φ) {P Q : R[X][Y]}
    (hdeg : 0 < P.natDegree + Q.natDegree) (α : K) :
    (P.resultant Q).eval₂ φ α = 0 ↔
      ((P.map (mapRingHom φ)).leadingCoeff.eval α = 0 ∧
        (Q.map (mapRingHom φ)).leadingCoeff.eval α = 0) ∨
        ∃ β : K, (P.map (mapRingHom φ)).evalEval α β = 0 ∧
          (Q.map (mapRingHom φ)).evalEval α β = 0 := by
  have hmap : Function.Injective (mapRingHom φ) := by
    rw [coe_mapRingHom]
    exact Polynomial.map_injective φ hφ
  exact eval₂_resultant_eq_zero_iff_of_natDegree_eq φ
    (natDegree_map_eq_of_injective hmap P) (natDegree_map_eq_of_injective hmap Q) hdeg α

/-- **Swapped injective base-change bivariate resultant projection theorem.**
If `φ : R →+* K` is an injective ring homomorphism into an algebraically closed field `K` and
`P Q : R[X][Y]` satisfy `0 < (swap P).natDegree + (swap Q).natDegree`, then
`((swap P).resultant (swap Q)).eval₂ φ α = 0` if and only if either the swapped outer leading
coefficients of `P.map (mapRingHom φ)` and `Q.map (mapRingHom φ)` both vanish at `α`, or
`P.map (mapRingHom φ)` and `Q.map (mapRingHom φ)` share a common root `(β, α)` in `K × K`. -/
theorem eval₂_resultant_swap_eq_zero_iff_of_injective
    {R K : Type*} [CommRing R] [Field K] [IsAlgClosed K]
    (φ : R →+* K) (hφ : Function.Injective φ) {P Q : R[X][Y]}
    (hdeg : 0 < (swap P).natDegree + (swap Q).natDegree) (α : K) :
    ((swap P).resultant (swap Q)).eval₂ φ α = 0 ↔
      ((swap (P.map (mapRingHom φ))).leadingCoeff.eval α = 0 ∧
        (swap (Q.map (mapRingHom φ))).leadingCoeff.eval α = 0) ∨
        ∃ β : K, (P.map (mapRingHom φ)).evalEval β α = 0 ∧
          (Q.map (mapRingHom φ)).evalEval β α = 0 := by
  rw [eval₂_resultant_eq_zero_iff_of_injective φ hφ hdeg α, swap_map_mapRingHom,
    swap_map_mapRingHom]
  simp only [evalEval_swap]

end BivariateProjection

section Witnesses

private lemma resultant_one_one {S : Type*} [CommRing S] (f g : S[X]) :
    resultant f g 1 1 = f.coeff 1 * g.coeff 0 - f.coeff 0 * g.coeff 1 := by
  rw [resultant, Matrix.det_fin_two]
  simp [sylvester, Fin.addCases]
  ring

private lemma resultant_one_two {S : Type*} [CommRing S] (f g : S[X]) :
    resultant f g 1 2 =
      g.coeff 0 * f.coeff 1 ^ 2 - g.coeff 1 * (f.coeff 0 * f.coeff 1) +
        g.coeff 2 * f.coeff 0 ^ 2 := by
  rw [resultant, Matrix.det_fin_three]
  simp [sylvester, Fin.addCases]
  ring

private lemma resultant_two_one {S : Type*} [CommRing S] (f g : S[X]) :
    resultant f g 2 1 =
      f.coeff 0 * g.coeff 1 ^ 2 - f.coeff 1 * (g.coeff 0 * g.coeff 1) +
        f.coeff 2 * g.coeff 0 ^ 2 := by
  rw [resultant_comm, resultant_one_two]
  simp

private lemma natDegree_bivarX_mul_Y_sub_C {R : Type*} [CommRing R] [Nontrivial R] (c : R) :
    ((bivarX : R[X][Y]) * Y - C (C c)).natDegree = 1 := by
  rw [bivarX_def, natDegree_sub_C, natDegree_C_mul_X (X : R[X]) X_ne_zero]

private lemma leadingCoeff_bivarX_mul_Y_sub_C {R : Type*} [CommRing R] [Nontrivial R] (c : R) :
    ((bivarX : R[X][Y]) * Y - C (C c)).leadingCoeff = X := by
  rw [leadingCoeff, natDegree_bivarX_mul_Y_sub_C, bivarX_def]
  simp

private lemma natDegree_hyperbola_circle_Q {R : Type*} [CommRing R] [Nontrivial R] :
    ((bivarX : R[X][Y]) ^ 2 + Y ^ 2 - 4).natDegree = 2 := by
  have hQ : (bivarX : R[X][Y]) ^ 2 + Y ^ 2 - 4 = Y ^ 2 + C (X ^ 2 - 4) := by
    rw [bivarX_def, ← C_pow, ← map_ofNat C 4, C_sub]
    ring
  rw [hQ, natDegree_add_C, natDegree_X_pow]

private lemma leadingCoeff_hyperbola_circle_Q {R : Type*} [CommRing R] [Nontrivial R] :
    ((bivarX : R[X][Y]) ^ 2 + Y ^ 2 - 4).leadingCoeff = 1 := by
  rw [leadingCoeff, natDegree_hyperbola_circle_Q, bivarX_def, coeff_sub, coeff_add,
    ← C_pow, coeff_C, ← map_ofNat C 4, coeff_C]
  simp

/-- Over any nontrivial commutative ring `R`, the hyperbola–circle pair
`P = bivarX * Y - 1` and `Q = bivarX ^ 2 + Y ^ 2 - 4` in `R[X][Y]` has outer degrees `1` and `2`,
outer leading coefficients `X` and `1`, and resultant `X ^ 4 - 4 * X ^ 2 + 1`. -/
theorem resultant_hyperbola_circle_eq {R : Type*} [CommRing R] [Nontrivial R] :
    let P : R[X][Y] := bivarX * Y - 1
    let Q : R[X][Y] := bivarX ^ 2 + Y ^ 2 - 4
    P.natDegree = 1 ∧ Q.natDegree = 2 ∧
      P.leadingCoeff = X ∧ Q.leadingCoeff = 1 ∧
      P.resultant Q = X ^ 4 - 4 * X ^ 2 + 1 := by
  intro P Q
  have hP1 : P = bivarX * Y - C (C (1 : R)) := by simp [P]
  have hPdeg : P.natDegree = 1 := hP1 ▸ natDegree_bivarX_mul_Y_sub_C 1
  have hPlc : P.leadingCoeff = X := hP1 ▸ leadingCoeff_bivarX_mul_Y_sub_C 1
  have hQdeg : Q.natDegree = 2 := natDegree_hyperbola_circle_Q
  have hQlc : Q.leadingCoeff = 1 := leadingCoeff_hyperbola_circle_Q
  refine ⟨hPdeg, hQdeg, hPlc, hQlc, ?_⟩
  change resultant P Q P.natDegree Q.natDegree = _
  rw [hPdeg, hQdeg, resultant_one_two]
  have hP0 : P.coeff 0 = -1 := by simp [P, bivarX_def]
  have hP1c : P.coeff 1 = X := by simp [P, bivarX_def, coeff_one]
  have hQeq : Q = Y ^ 2 + C (X ^ 2 - 4) := by
    rw [show Q = bivarX ^ 2 + Y ^ 2 - 4 from rfl, bivarX_def, ← C_pow, ← map_ofNat C 4, C_sub]
    ring
  have hQ0 : Q.coeff 0 = X ^ 2 - 4 := by
    rw [hQeq, coeff_add, coeff_X_pow, coeff_C]
    simp
  have hQ1 : Q.coeff 1 = 0 := by
    rw [hQeq, coeff_add, coeff_X_pow, coeff_C]
    simp
  have hQ2 : Q.coeff 2 = 1 := by
    rw [hQeq, coeff_add, coeff_X_pow, coeff_C]
    simp
  rw [hP0, hP1c, hQ0, hQ1, hQ2]
  ring

/-- On `(bivarX * Y - 1, bivarX ^ 2 + Y ^ 2 - 4)` in `ℤ[X][Y]` and pushed to `ℂ[X][Y]`,
evaluating the resultant at `α = 0` yields `1 ≠ 0` and there is no common complex root above
`α = 0`: vanishing of only one leading coefficient (`P.leadingCoeff.eval 0 = 0`, while
`Q.leadingCoeff.eval 0 = 1 ≠ 0`) does not force the resultant to vanish. -/
theorem hyperbola_circle_eval_zero_witness :
    let P : ℤ[X][Y] := bivarX * Y - 1
    let Q : ℤ[X][Y] := bivarX ^ 2 + Y ^ 2 - 4
    let φ := Int.castRingHom ℂ
    0 < P.natDegree + Q.natDegree ∧
      (P.resultant Q).eval 0 = 1 ∧
      (P.resultant Q).eval₂ φ 0 = 1 ∧
      P.leadingCoeff.eval 0 = 0 ∧
      Q.leadingCoeff.eval 0 = 1 ∧
      ¬ ∃ β : ℂ, (P.map (mapRingHom φ)).evalEval 0 β = 0 ∧
        (Q.map (mapRingHom φ)).evalEval 0 β = 0 := by
  intro P Q φ
  obtain ⟨hPdeg, hQdeg, hPlc, hQlc, hres⟩ := resultant_hyperbola_circle_eq (R := ℤ)
  have hres0 : (P.resultant Q).eval 0 = 1 := by rw [hres]; simp
  have hresC0 : (P.resultant Q).eval₂ φ 0 = 1 := by
    rw [← eval_map, hres]
    simp
  have hPlc0 : P.leadingCoeff.eval 0 = 0 := by rw [hPlc, eval_X]
  have hQlc0 : Q.leadingCoeff.eval 0 = 1 := by rw [hQlc, eval_one]
  refine ⟨by rw [hPdeg, hQdeg]; decide, hres0, hresC0, hPlc0, hQlc0, ?_⟩
  rintro ⟨β, hPβ, -⟩
  have hPmap : P.map (mapRingHom φ) = bivarX * Y - 1 := by
    simp [P, bivarX_def]
  rw [hPmap, evalEval_sub, evalEval_mul, evalEval_bivarX, evalEval_X, evalEval_one,
    zero_mul, zero_sub] at hPβ
  exact neg_ne_zero.mpr one_ne_zero hPβ

/-- Non-vacuity witness on `(bivarX * Y - 1, bivarX ^ 2 + Y ^ 2 - 4)` over `ℤ[X][Y]` and
`ℂ[X][Y]`: there exists `(α, β) : ℂ × ℂ` with `α ≠ 0`, `(P.resultant Q).eval₂ (Int.castRingHom ℂ)
α = 0`, and `(P_ℂ).evalEval α β = 0 ∧ (Q_ℂ).evalEval α β = 0` (explicitly `β = α⁻¹`). -/
theorem hyperbola_circle_complex_common_root_witness :
    let P : ℤ[X][Y] := bivarX * Y - 1
    let Q : ℤ[X][Y] := bivarX ^ 2 + Y ^ 2 - 4
    let φ := Int.castRingHom ℂ
    ∃ α β : ℂ, α ≠ 0 ∧
      (P.resultant Q).eval₂ φ α = 0 ∧
      (P.map (mapRingHom φ)).evalEval α β = 0 ∧
      (Q.map (mapRingHom φ)).evalEval α β = 0 := by
  intro P Q φ
  obtain ⟨_, _, _, _, hres⟩ := resultant_hyperbola_circle_eq (R := ℤ)
  let f : ℂ[X] := X ^ 4 - 4 * X ^ 2 + 1
  have hfdeg : f.degree ≠ 0 := by
    intro h0
    have h01 : f.eval 0 = f.eval 1 := by rw [eq_C_of_degree_le_zero h0.le]; simp
    have hf0 : f.eval 0 = 1 := by simp [f]
    have hf1 : f.eval 1 = -2 := by simp [f]; norm_num
    rw [hf0, hf1] at h01
    norm_num at h01
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root f hfdeg
  have hα_eq : α ^ 4 - 4 * α ^ 2 + 1 = 0 := by
    simpa [f, IsRoot.def] using hα
  have hα_ne : α ≠ 0 := by
    intro h0
    rw [h0] at hα_eq
    norm_num at hα_eq
  refine ⟨α, α⁻¹, hα_ne, ?_, ?_, ?_⟩
  · rw [← eval_map, hres]
    simpa [f] using hα_eq
  · have hPmap : P.map (mapRingHom φ) = bivarX * Y - 1 := by simp [P, bivarX_def]
    rw [hPmap, evalEval_sub, evalEval_mul, evalEval_bivarX, evalEval_X, evalEval_one,
      mul_inv_cancel₀ hα_ne, sub_self]
  · have hQmap : Q.map (mapRingHom φ) = bivarX ^ 2 + Y ^ 2 - 4 := by simp [Q, bivarX_def]
    rw [hQmap, evalEval_sub, evalEval_add, evalEval_pow, evalEval_pow, evalEval_bivarX,
      evalEval_X, show (4 : ℂ[X][Y]) = ((4 : ℕ) : ℂ[X][Y]) from rfl, evalEval_natCast]
    field_simp [hα_ne]
    linear_combination hα_eq

/-- Asymptotic common-leading-coefficient vanishing witness on `(bivarX * Y - 1, bivarX * Y - 2)`
over `ℤ[X][Y]` and `ℂ[X][Y]`: `P.resultant Q = -X` vanishes at `α = 0` because both
`P.leadingCoeff` and `Q.leadingCoeff` vanish at `0`, even though `P` and `Q` have no common
complex root anywhere in `ℂ × ℂ`. -/
theorem asymptotic_leadingCoeff_zero_witness :
    let P : ℤ[X][Y] := bivarX * Y - 1
    let Q : ℤ[X][Y] := bivarX * Y - 2
    let φ := Int.castRingHom ℂ
    0 < P.natDegree + Q.natDegree ∧
      P.resultant Q = -X ∧
      (P.resultant Q).eval 0 = 0 ∧
      (P.resultant Q).eval₂ φ 0 = 0 ∧
      (P.leadingCoeff.eval 0 = 0 ∧ Q.leadingCoeff.eval 0 = 0) ∧
      ¬ ∃ α β : ℂ, (P.map (mapRingHom φ)).evalEval α β = 0 ∧
        (Q.map (mapRingHom φ)).evalEval α β = 0 := by
  intro P Q φ
  have hP1 : P = bivarX * Y - C (C (1 : ℤ)) := by simp [P]
  have hQ2 : Q = bivarX * Y - C (C (2 : ℤ)) := by
    rw [show Q = bivarX * Y - 2 from rfl, ← map_ofNat (C : ℤ[X] →+* ℤ[X][Y]) 2,
      ← map_ofNat (C : ℤ →+* ℤ[X]) 2]
  have hPdeg : P.natDegree = 1 := hP1 ▸ natDegree_bivarX_mul_Y_sub_C 1
  have hQdeg : Q.natDegree = 1 := hQ2 ▸ natDegree_bivarX_mul_Y_sub_C 2
  have hPlc : P.leadingCoeff = X := hP1 ▸ leadingCoeff_bivarX_mul_Y_sub_C 1
  have hQlc : Q.leadingCoeff = X := hQ2 ▸ leadingCoeff_bivarX_mul_Y_sub_C 2
  have hres : P.resultant Q = -X := by
    change resultant P Q P.natDegree Q.natDegree = -X
    rw [hPdeg, hQdeg, resultant_one_one]
    have hP0 : P.coeff 0 = -1 := by simp [P, bivarX_def]
    have hP1c : P.coeff 1 = X := by simp [P, bivarX_def, coeff_one]
    have hQ0 : Q.coeff 0 = -2 := by rw [hQ2]; simp
    have hQ1 : Q.coeff 1 = X := by rw [hQ2, bivarX_def]; simp
    rw [hP0, hP1c, hQ0, hQ1]
    ring
  refine ⟨by rw [hPdeg, hQdeg]; decide, hres, by rw [hres]; simp,
    by rw [← eval_map, hres]; simp, ⟨by rw [hPlc, eval_X], by rw [hQlc, eval_X]⟩, ?_⟩
  rintro ⟨α, β, hPαβ, hQαβ⟩
  have hPmap : P.map (mapRingHom φ) = bivarX * Y - 1 := by simp [P, bivarX_def]
  have hQmap : Q.map (mapRingHom φ) = bivarX * Y - 2 := by simp [Q, bivarX_def]
  rw [hPmap, evalEval_sub, evalEval_mul, evalEval_bivarX, evalEval_X, evalEval_one] at hPαβ
  rw [hQmap, evalEval_sub, evalEval_mul, evalEval_bivarX, evalEval_X,
    show (2 : ℂ[X][Y]) = ((2 : ℕ) : ℂ[X][Y]) from rfl, evalEval_natCast] at hQαβ
  have hcontra : (1 : ℂ) = 2 := by linear_combination -hPαβ + hQαβ
  norm_num at hcontra

/-- Asymmetric variable-swap witness on `(Y ^ 2 - bivarX, bivarX * Y - 1)` over `ℤ[X][Y]` and
`ℂ[X][Y]`: swapping changes outer degrees `(2, 1)` to `(1, 1)`, yields
`(swap P).resultant (swap Q) = 1 - X ^ 3`, and vanishes at `α = 1` corresponding to the common
complex root `(β, α) = (1, 1)`. -/
theorem swap_asymmetric_witness :
    let P : ℤ[X][Y] := Y ^ 2 - bivarX
    let Q : ℤ[X][Y] := bivarX * Y - 1
    let φ := Int.castRingHom ℂ
    P.natDegree = 2 ∧ Q.natDegree = 1 ∧
      (swap P).natDegree = 1 ∧ (swap Q).natDegree = 1 ∧
      (swap P).resultant (swap Q) = 1 - X ^ 3 ∧
      ((swap P).resultant (swap Q)).eval₂ φ 1 = 0 ∧
      ∃ β : ℂ, (P.map (mapRingHom φ)).evalEval β 1 = 0 ∧
        (Q.map (mapRingHom φ)).evalEval β 1 = 0 := by
  intro P Q φ
  have hPdeg : P.natDegree = 2 := by
    rw [show P = Y ^ 2 - C (X : ℤ[X]) by simp [P, bivarX_def], natDegree_sub_C, natDegree_X_pow]
  have hQ1 : Q = bivarX * Y - C (C (1 : ℤ)) := by simp [Q]
  have hQdeg : Q.natDegree = 1 := hQ1 ▸ natDegree_bivarX_mul_Y_sub_C 1
  have hsP : swap P = -(Y : ℤ[X][Y]) + C (X ^ 2 : ℤ[X]) := by
    simp only [P, map_sub, map_pow, swap_Y, swap_bivarX]
    ring
  have hsQ : swap Q = bivarX * Y - 1 := by
    simp only [Q, map_sub, map_mul, map_one, swap_Y, bivarX_def, swap_C, map_X]
    ring
  have hsPdeg : (swap P).natDegree = 1 := by
    rw [hsP, natDegree_add_C, natDegree_neg, natDegree_X]
  have hsQdeg : (swap Q).natDegree = 1 := by
    rw [hsQ, show (bivarX : ℤ[X][Y]) * Y - 1 = bivarX * Y - C (C (1 : ℤ)) by simp]
    exact natDegree_bivarX_mul_Y_sub_C 1
  have hres : (swap P).resultant (swap Q) = 1 - X ^ 3 := by
    change resultant (swap P) (swap Q) (swap P).natDegree (swap Q).natDegree = 1 - X ^ 3
    rw [hsPdeg, hsQdeg, resultant_one_one]
    have hsP0 : (swap P).coeff 0 = X ^ 2 := by
      rw [hsP, coeff_add, coeff_neg, coeff_X, coeff_C]
      simp
    have hsP1 : (swap P).coeff 1 = -1 := by
      rw [hsP, coeff_add, coeff_neg, coeff_X, coeff_C]
      simp
    have hsQ0 : (swap Q).coeff 0 = -1 := by rw [hsQ, bivarX_def]; simp
    have hsQ1 : (swap Q).coeff 1 = X := by
      rw [hsQ, bivarX_def, coeff_sub, coeff_one]
      simp
    rw [hsP0, hsP1, hsQ0, hsQ1]
    ring
  refine ⟨hPdeg, hQdeg, hsPdeg, hsQdeg, hres, by rw [← eval_map, hres]; simp, ⟨1, ?_, ?_⟩⟩
  · have hPmap : P.map (mapRingHom φ) = Y ^ 2 - bivarX := by simp [P, bivarX_def]
    rw [hPmap, evalEval_sub, evalEval_pow, evalEval_X, evalEval_bivarX]
    norm_num
  · have hQmap : Q.map (mapRingHom φ) = bivarX * Y - 1 := by simp [Q, bivarX_def]
    rw [hQmap, evalEval_sub, evalEval_mul, evalEval_bivarX, evalEval_X, evalEval_one]
    norm_num

/-- **Degree-0 sharpness witness**: for `P = C X` and `Q = C X` in `R[X][Y]` over any nontrivial
commutative ring `R`, `P.natDegree + Q.natDegree = 0` and `(P.resultant Q).eval 0 = 1 ≠ 0`, even
though `P.leadingCoeff.eval 0 = Q.leadingCoeff.eval 0 = 0` and `P.evalEval 0 0 = Q.evalEval 0 0 =
0`. Thus the hypothesis `0 < P.natDegree + Q.natDegree` in `resultant_eval_eq_zero_iff` is sharp.
-/
theorem resultant_eval_eq_zero_degree_zero_sharpness {R : Type*} [CommRing R] [Nontrivial R] :
    let P : R[X][Y] := C X
    let Q : R[X][Y] := C X
    P.natDegree + Q.natDegree = 0 ∧
      (P.resultant Q).eval 0 = 1 ∧
      (P.resultant Q).eval 0 ≠ 0 ∧
      P.leadingCoeff.eval 0 = 0 ∧
      Q.leadingCoeff.eval 0 = 0 ∧
      P.evalEval 0 0 = 0 ∧
      Q.evalEval 0 0 = 0 := by
  intro P Q
  have hres : P.resultant Q = 1 := by
    change resultant (C X) (C X) (C X : R[X][Y]).natDegree (C X : R[X][Y]).natDegree = 1
    rw [natDegree_C, resultant_zero_left_deg, pow_zero]
  refine ⟨by simp [P, Q], by rw [hres, eval_one], by rw [hres, eval_one]; exact one_ne_zero, ?_, ?_,
    ?_, ?_⟩
  · simp [P]
  · simp [Q]
  · simp [P, evalEval_C]
  · simp [Q, evalEval_C]

/-- **Algebraic-closure sharpness witness**: over `ℝ` (which is not algebraically closed),
`P = Y ^ 2 + 1` and `Q = Y ^ 2 + 1` satisfy `0 < P.natDegree + Q.natDegree` and
`(P.resultant Q).eval 0 = 0`, yet `P.leadingCoeff.eval 0 = 1 ≠ 0`, `Q.leadingCoeff.eval 0 = 1 ≠ 0`,
and `P` and `Q` have no common root `(0, β)` in `ℝ × ℝ`. -/
theorem resultant_eval_eq_zero_not_isAlgClosed_sharpness :
    let P : ℝ[X][Y] := Y ^ 2 + 1
    let Q : ℝ[X][Y] := Y ^ 2 + 1
    0 < P.natDegree + Q.natDegree ∧
      (P.resultant Q).eval 0 = 0 ∧
      ¬ (P.leadingCoeff.eval 0 = 0 ∧ Q.leadingCoeff.eval 0 = 0) ∧
      ¬ ∃ β : ℝ, P.evalEval 0 β = 0 ∧ Q.evalEval 0 β = 0 := by
  intro P Q
  have hPdeg : P.natDegree = 2 := by
    rw [show P = Y ^ 2 + C (1 : ℝ[X]) by simp [P], natDegree_add_C, natDegree_X_pow]
  have hPlc : P.leadingCoeff = 1 := by
    rw [leadingCoeff, hPdeg, coeff_add, coeff_X_pow, coeff_one]
    simp
  have hres : P.resultant P = 0 := resultant_self_eq_zero P (by rw [hPdeg]; decide)
  refine ⟨by rw [show Q = P from rfl, hPdeg]; decide, by rw [show Q = P from rfl, hres, eval_zero],
    fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [hPlc] using h.1), ?_⟩
  rintro ⟨β, hβ, -⟩
  rw [evalEval_add, evalEval_pow, evalEval_X, evalEval_one] at hβ
  nlinarith

/-- **Injectivity sharpness witness**: pushing `P = C 2 * Y ^ 2 + Y + 1` and `Q = C 2 * Y + 1`
along the non-injective map `φ : ℤ →+* AlgebraicClosure (ZMod 2)` yields
`(P.resultant Q).eval₂ φ 0 = 0` with `0 < P.natDegree + Q.natDegree`, whereas the pushed
polynomials `P.map (mapRingHom φ)` and `Q.map (mapRingHom φ)` satisfy neither common
leading-coefficient vanishing nor existence of a common root at `0`. -/
theorem eval₂_resultant_not_injective_sharpness :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (φ : ℤ →+* K),
      let P : ℤ[X][Y] := C 2 * Y ^ 2 + Y + 1
      let Q : ℤ[X][Y] := C 2 * Y + 1
      0 < P.natDegree + Q.natDegree ∧
        (P.resultant Q).eval₂ φ 0 = 0 ∧
        ¬ (((P.map (mapRingHom φ)).leadingCoeff.eval 0 = 0 ∧
            (Q.map (mapRingHom φ)).leadingCoeff.eval 0 = 0) ∨
          ∃ β : K, (P.map (mapRingHom φ)).evalEval 0 β = 0 ∧
            (Q.map (mapRingHom φ)).evalEval 0 β = 0) := by
  refine ⟨AlgebraicClosure (ZMod 2), inferInstance, inferInstance,
    Int.castRingHom (AlgebraicClosure (ZMod 2)), ?_⟩
  intro P Q
  let K := AlgebraicClosure (ZMod 2)
  let φ : ℤ →+* K := Int.castRingHom K
  have h2 : (2 : K) = 0 := by
    have hz : (2 : ZMod 2) = 0 := by decide
    have hmap := congrArg (algebraMap (ZMod 2) K) hz
    simpa only [map_ofNat, map_zero] using hmap
  have hPdeg : P.natDegree = 2 := by
    have hP' : P = C (2 : ℤ[X]) * Y ^ 2 + (Y + 1) := by ring
    rw [hP', natDegree_add_eq_left_of_natDegree_lt]
    · exact natDegree_C_mul_X_pow 2 (2 : ℤ[X]) (by norm_num)
    · rw [natDegree_C_mul_X_pow 2 (2 : ℤ[X]) (by norm_num)]
      calc (Y + 1 : ℤ[X][Y]).natDegree ≤ max (Y : ℤ[X][Y]).natDegree (1 : ℤ[X][Y]).natDegree :=
            natDegree_add_le _ _
        _ < 2 := by simp
  have hQdeg : Q.natDegree = 1 := by
    rw [show Q = C (2 : ℤ[X]) * Y + C (1 : ℤ[X]) by simp [Q], natDegree_add_C,
      natDegree_C_mul_X (2 : ℤ[X]) (by norm_num)]
  have hres : P.resultant Q = 4 := by
    change resultant P Q P.natDegree Q.natDegree = 4
    rw [hPdeg, hQdeg, resultant_two_one]
    have hP' : P = C (2 : ℤ[X]) * Y ^ 2 + Y + 1 := by rfl
    have hQ' : Q = C (2 : ℤ[X]) * Y + 1 := by rfl
    have hP0 : P.coeff 0 = 1 := by simp [P]
    have hP1 : P.coeff 1 = 1 := by simp [P, coeff_one]
    have hP2 : P.coeff 2 = 2 := by
      rw [hP', coeff_add, coeff_add, coeff_C_mul_X_pow, coeff_X, coeff_one]
      simp
    have hQ0 : Q.coeff 0 = 1 := by simp [Q]
    have hQ1 : Q.coeff 1 = 2 := by
      rw [hQ', coeff_add, coeff_C_mul_X, coeff_one]
      simp
    rw [hP0, hP1, hP2, hQ0, hQ1]
    ring
  have heval : (P.resultant Q).eval₂ φ 0 = 0 := by
    rw [hres]
    have h4 : (4 : K) = 0 := by
      calc (4 : K) = 2 * 2 := by norm_num
        _ = 0 := by rw [h2, zero_mul]
    simpa [φ] using h4
  refine ⟨by rw [hPdeg, hQdeg]; decide, heval, ?_⟩
  have h2_poly : (2 : K[X]) = 0 := by
    rw [← map_ofNat (C : K →+* K[X]) 2, h2, C_0]
  have h2_map : (C (2 : ℤ[X])).map (mapRingHom φ) = 0 := by
    rw [Polynomial.map_C, coe_mapRingHom,
      show (2 : ℤ[X]).map φ = 0 from by rw [← coe_mapRingHom, map_ofNat, h2_poly], C_0]
  have hPmap : P.map (mapRingHom φ) = Y + 1 := by
    rw [show P = C (2 : ℤ[X]) * Y ^ 2 + Y + 1 from rfl,
      Polynomial.map_add, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one, h2_map, zero_mul, zero_add]
  have hQmap : Q.map (mapRingHom φ) = 1 := by
    rw [show Q = C (2 : ℤ[X]) * Y + 1 from rfl,
      Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_one,
      h2_map, zero_mul, zero_add]
  rw [hPmap, hQmap]
  rintro (⟨-, hQlc⟩ | ⟨β, -, hQβ⟩)
  · simp at hQlc
  · simp at hQβ

end Witnesses

end Bivariate

end Polynomial
