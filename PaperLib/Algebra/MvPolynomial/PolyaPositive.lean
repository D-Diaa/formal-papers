module

public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact

/-!
# Multinomial Norm and Multivariate Quantitative Pólya Positivity

This module develops the multinomial norm on multivariate real polynomials `MvPolynomial σ ℝ`
(Powers--Reznick 2001 / Nie--Schweighofer 2007) and the quantitative multivariate Pólya theorem on
the standard simplex:

1. **Multinomial norm (`PaperLib.MvPolynomial.multinomialNorm`)**:
   Defined as `sup_{α ∈ p.support} |p.coeff α| / α.multinomial`. We establish the full norm and
   coefficient API (`multinomialNorm_def`, `multinomialNorm_nonneg`, `multinomialNorm_zero`,
   `multinomialNorm_C`, `multinomialNorm_one`, `multinomialNorm_X`, `multinomialNorm_neg`,
   `multinomialNorm_smul`, `multinomialNorm_add_le`, `abs_coeff_div_multinomial_le_multinomialNorm`,
   `abs_coeff_le_multinomial_mul_multinomialNorm`, `multinomialNorm_le_iff`,
   `multinomialNorm_eq_zero_iff`, `multinomialNorm_homogeneousComponent_le`) and the
   Nie--Schweighofer product and power inequalities (`multinomialNorm_mul_le_of_isHomogeneous`,
   `multinomialNorm_sum_X_pow_le`, `multinomialNorm_sum_X_pow`,
   `multinomialNorm_mul_sum_X_pow_le`, `multinomialNorm_mul_le`, `multinomialNorm_pow_le_tight`,
   `multinomialNorm_pow_le`, `multinomialNorm_mul_sub_one_pow_le`).
2. **Powers--Reznick quantitative Pólya theorem (`PaperLib.MvPolynomial.polya_powersReznick`)**:
   If `p : MvPolynomial σ ℝ` is homogeneous of degree `d` on a nonempty finite type `σ` with
   `lam ≤ eval x p` (`0 < lam`) on the standard simplex, then whenever
   `d = 0 ∨ ((d * (d - 1) : ℕ) : ℝ) * multinomialNorm p < 2 * lam * (N + d : ℝ)`, every
   degree-`(N + d)` coefficient of `p * (∑ i : σ, X i) ^ N` is strictly positive. Includes the
   `Convexity.StdSimplex` form (`polya_powersReznick_stdSimplex`), qualitative corollary
   (`polya_exists_pos_coeffs`), and positive and sharpness witnesses on `Fin 2`.

## Main definitions

* `PaperLib.MvPolynomial.multinomialNorm`: the multinomial norm on `MvPolynomial σ ℝ`.

## Main results

* `PaperLib.MvPolynomial.multinomialNorm_mul_le_of_isHomogeneous`,
  `PaperLib.MvPolynomial.multinomialNorm_sum_X_pow`,
  `PaperLib.MvPolynomial.multinomialNorm_mul_sum_X_pow_le`,
  `PaperLib.MvPolynomial.multinomialNorm_mul_le`,
  `PaperLib.MvPolynomial.multinomialNorm_pow_le`,
  `PaperLib.MvPolynomial.multinomialNorm_mul_sub_one_pow_le`.
* `PaperLib.MvPolynomial.polya_powersReznick`,
  `PaperLib.MvPolynomial.polya_powersReznick_stdSimplex`,
  `PaperLib.MvPolynomial.polya_exists_pos_coeffs`.
* `PaperLib.MvPolynomial.polya_witness_fin_two`,
  `PaperLib.MvPolynomial.not_polya_nonneg_fin_two_sq`.

## References

* Victoria Powers and Bruce Reznick, *A new bound for Pólya's Theorem with applications to
  polynomials positive on polyhedra*, Journal of Pure and Applied Algebra **164** (2001),
  221--229, DOI `10.1016/s0022-4049(00)00155-9`.
* Jiawang Nie and Markus Schweighofer, *On the complexity of Putinar's Positivstellensatz*,
  Journal of Complexity **23** (2007), 135--150, DOI `10.1016/j.jco.2006.07.002`.
* Murray Marshall, *Positive Polynomials and Sums of Squares*, Mathematical Surveys and
  Monographs **146**, American Mathematical Society, 2008, DOI `10.1090/surv/146`.

## Tags

multivariate polynomial, Pólya theorem, multinomial norm, positive polynomial, simplex
-/

public section

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial
open Finsupp

section MultinomialNorm

variable {σ : Type*}

private lemma multinomial_real_pos (α : σ →₀ ℕ) : (0 : ℝ) < (α.multinomial : ℝ) :=
  Nat.cast_pos.mpr (Nat.multinomial_pos _ _)

/-- Multinomial norm of a multivariate real polynomial `p : MvPolynomial σ ℝ`, defined as
`sup_{α ∈ p.support} |p.coeff α| / α.multinomial` (with `0` on the zero polynomial). -/
@[expose] noncomputable def multinomialNorm (p : MvPolynomial σ ℝ) : ℝ :=
  p.support.fold max 0 fun α ↦ |p.coeff α| / (α.multinomial : ℝ)

/-- Unapplied unfolding equation for `PaperLib.MvPolynomial.multinomialNorm`. -/
theorem multinomialNorm_def :
    multinomialNorm (σ := σ) =
      fun p ↦ p.support.fold max 0 fun α ↦ |p.coeff α| / (α.multinomial : ℝ) :=
  rfl

/-- `PaperLib.MvPolynomial.multinomialNorm` is always nonnegative. -/
theorem multinomialNorm_nonneg (p : MvPolynomial σ ℝ) : 0 ≤ multinomialNorm p :=
  (Finset.le_fold_max (0 : ℝ)).mpr (Or.inl le_rfl)

/-- Every multi-index `α` satisfies `|p.coeff α| / α.multinomial ≤ multinomialNorm p`. -/
theorem abs_coeff_div_multinomial_le_multinomialNorm (p : MvPolynomial σ ℝ) (α : σ →₀ ℕ) :
    |p.coeff α| / (α.multinomial : ℝ) ≤ multinomialNorm p := by
  by_cases hα : α ∈ p.support
  · exact (Finset.le_fold_max _).mpr (Or.inr ⟨α, hα, le_rfl⟩)
  · rw [_root_.MvPolynomial.notMem_support_iff.mp hα, abs_zero, zero_div]
    exact multinomialNorm_nonneg p

/-- Every multi-index `α` satisfies `|p.coeff α| ≤ α.multinomial * multinomialNorm p`. -/
theorem abs_coeff_le_multinomial_mul_multinomialNorm (p : MvPolynomial σ ℝ) (α : σ →₀ ℕ) :
    |p.coeff α| ≤ (α.multinomial : ℝ) * multinomialNorm p := by
  rw [mul_comm]
  exact (div_le_iff₀ (multinomial_real_pos α)).mp (abs_coeff_div_multinomial_le_multinomialNorm p α)

/-- Characterization of `multinomialNorm p ≤ B` for `0 ≤ B`. -/
theorem multinomialNorm_le_iff {p : MvPolynomial σ ℝ} {B : ℝ} (hB : 0 ≤ B) :
    multinomialNorm p ≤ B ↔ ∀ α, |p.coeff α| / (α.multinomial : ℝ) ≤ B := by
  refine ⟨fun h α ↦ (abs_coeff_div_multinomial_le_multinomialNorm p α).trans h, fun h ↦ ?_⟩
  rw [multinomialNorm, Finset.fold_max_le]; exact ⟨hB, fun α _ ↦ h α⟩

/-- The multinomial norm of `0` is `0`. -/
@[simp]
theorem multinomialNorm_zero : multinomialNorm (0 : MvPolynomial σ ℝ) = 0 := by
  simp [multinomialNorm]

/-- The multinomial norm of a constant polynomial `C c` is `|c|`. -/
@[simp]
theorem multinomialNorm_C (c : ℝ) : multinomialNorm (C c : MvPolynomial σ ℝ) = |c| := by
  classical
  rw [multinomialNorm, support_C]; split_ifs with hc <;> simp [hc, Finsupp.multinomial]

/-- The multinomial norm of `1` is `1`. -/
@[simp]
theorem multinomialNorm_one : multinomialNorm (1 : MvPolynomial σ ℝ) = 1 := by
  simpa using multinomialNorm_C (σ := σ) 1

/-- The multinomial norm of a coordinate variable `X i` is `1`. -/
@[simp]
theorem multinomialNorm_X (i : σ) : multinomialNorm (X i : MvPolynomial σ ℝ) = 1 := by
  have hm : (Finsupp.single i 1 : σ →₀ ℕ).multinomial = 1 := by
    rw [Finsupp.multinomial, Finsupp.sum_single_index rfl, Finsupp.prod_single_index (by simp)]
    simp
  rw [multinomialNorm, support_X, Finset.fold_singleton, coeff_X_same, abs_one, hm]; simp

/-- Negating a polynomial preserves `PaperLib.MvPolynomial.multinomialNorm`. -/
@[simp]
theorem multinomialNorm_neg (p : MvPolynomial σ ℝ) : multinomialNorm (-p) = multinomialNorm p := by
  simp [multinomialNorm]

/-- Scaling by `c : ℝ` scales `PaperLib.MvPolynomial.multinomialNorm` by `|c|`. -/
@[simp]
theorem multinomialNorm_smul (c : ℝ) (p : MvPolynomial σ ℝ) :
    multinomialNorm (c • p) = |c| * multinomialNorm p := by
  refine le_antisymm ?_ ?_
  · rw [multinomialNorm_le_iff (mul_nonneg (abs_nonneg c) (multinomialNorm_nonneg p))]
    intro α; rw [coeff_smul, smul_eq_mul, abs_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (abs_coeff_div_multinomial_le_multinomialNorm p α) (abs_nonneg c)
  · by_cases hc : c = 0
    · simp [hc]
    · have hc_pos : 0 < |c| := abs_pos.mpr hc
      rw [← mul_le_mul_iff_right₀ (inv_pos.mpr hc_pos), ← mul_assoc, inv_mul_cancel₀ hc_pos.ne',
        one_mul, multinomialNorm_le_iff
          (mul_nonneg (inv_nonneg.mpr hc_pos.le) (multinomialNorm_nonneg (c • p)))]
      intro α
      have hα := abs_coeff_div_multinomial_le_multinomialNorm (c • p) α
      rw [coeff_smul, smul_eq_mul, abs_mul, mul_div_assoc] at hα
      calc |p.coeff α| / (α.multinomial : ℝ)
          = |c|⁻¹ * (|c| * (|p.coeff α| / (α.multinomial : ℝ))) := by
            rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
        _ ≤ |c|⁻¹ * multinomialNorm (c • p) := mul_le_mul_of_nonneg_left hα (inv_pos.mpr hc_pos).le

/-- Subadditivity (triangle inequality) for `PaperLib.MvPolynomial.multinomialNorm`. -/
theorem multinomialNorm_add_le (p q : MvPolynomial σ ℝ) :
    multinomialNorm (p + q) ≤ multinomialNorm p + multinomialNorm q := by
  rw [multinomialNorm_le_iff (add_nonneg (multinomialNorm_nonneg p) (multinomialNorm_nonneg q))]
  intro α; rw [show (p + q).coeff α = p.coeff α + q.coeff α from rfl]
  calc |p.coeff α + q.coeff α| / (α.multinomial : ℝ)
      ≤ (|p.coeff α| + |q.coeff α|) / (α.multinomial : ℝ) :=
        div_le_div_of_nonneg_right (abs_add_le _ _) (multinomial_real_pos α).le
    _ = |p.coeff α| / (α.multinomial : ℝ) + |q.coeff α| / (α.multinomial : ℝ) := add_div _ _ _
    _ ≤ multinomialNorm p + multinomialNorm q :=
        add_le_add (abs_coeff_div_multinomial_le_multinomialNorm p α)
          (abs_coeff_div_multinomial_le_multinomialNorm q α)

/-- `multinomialNorm p = 0 ↔ p = 0`. -/
@[simp]
theorem multinomialNorm_eq_zero_iff {p : MvPolynomial σ ℝ} : multinomialNorm p = 0 ↔ p = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  ext α
  have hle : |p.coeff α| / (α.multinomial : ℝ) ≤ 0 :=
    h ▸ abs_coeff_div_multinomial_le_multinomialNorm p α
  have hdiv : |p.coeff α| ≤ 0 := by
    by_contra hgt
    exact (lt_of_lt_of_le (div_pos (not_le.mp hgt) (multinomial_real_pos α)) hle).false
  rw [show (0 : MvPolynomial σ ℝ).coeff α = 0 from rfl,
    abs_eq_zero.mp (le_antisymm hdiv (abs_nonneg _))]

/-- Every homogeneous component has multinomial norm bounded by that of the full polynomial. -/
theorem multinomialNorm_homogeneousComponent_le (d : ℕ) (p : MvPolynomial σ ℝ) :
    multinomialNorm (homogeneousComponent d p) ≤ multinomialNorm p := by
  rw [multinomialNorm_le_iff (multinomialNorm_nonneg p)]
  intro α; rw [coeff_homogeneousComponent]
  split_ifs
  · exact abs_coeff_div_multinomial_le_multinomialNorm p α
  · simpa [abs_zero, zero_div] using multinomialNorm_nonneg p

private lemma finsupp_degree_eq_sum (α : σ →₀ ℕ) : α.degree = α.sum (fun _ m ↦ m) := rfl

private lemma multinomial_embDomain {τ : Type*} (f : τ ↪ σ) (β : τ →₀ ℕ) :
    (β.embDomain f).multinomial = β.multinomial := by
  simp only [Finsupp.multinomial]; rw [Finsupp.sum_embDomain, Finsupp.prod_embDomain]

private lemma sum_multinomial_mul_multinomial_eq [DecidableEq σ] {d₁ d₂ : ℕ} (γ : σ →₀ ℕ)
    (hγ : γ.sum (fun _ m ↦ m) = d₁ + d₂) :
    (∑ x ∈ Finset.antidiagonal γ with
        x.1.sum (fun _ m ↦ m) = d₁ ∧ x.2.sum (fun _ m ↦ m) = d₂,
      x.1.multinomial * x.2.multinomial) = γ.multinomial := by
  classical
  let S : Finset σ := γ.support
  let fEmb : S ↪ σ := ⟨Subtype.val, Subtype.coe_injective⟩
  let e : (S →₀ ℕ) ↪ (σ →₀ ℕ) := ⟨Finsupp.embDomain fEmb, Finsupp.embDomain_injective fEmb⟩
  let γ₀ : S →₀ ℕ := γ.comapDomain Subtype.val Subtype.coe_injective.injOn
  have hγ₀_emb : Finsupp.embDomain fEmb γ₀ = γ :=
    Finsupp.embDomain_comapDomain fun i hi ↦ ⟨⟨i, Finset.mem_coe.mp hi⟩, rfl⟩
  have hS_sum : γ₀.sum (fun _ m ↦ m) = d₁ + d₂ := by
    rw [← hγ, ← hγ₀_emb]
    exact (Finsupp.sum_embDomain (v := γ₀) (f := fEmb) (g := fun _ m ↦ m)).symm
  have hcoeff := congrArg (fun p : MvPolynomial S ℕ ↦ p.coeff γ₀)
    (show (∑ i : S, X i : MvPolynomial S ℕ) ^ d₁ * (∑ i : S, X i) ^ d₂ =
      (∑ i : S, X i) ^ (d₁ + d₂) by rw [pow_add])
  rw [coeff_sum_X_pow_of_fintype γ₀ (d₁ + d₂), ite_eq_left hS_sum, coeff_mul] at hcoeff
  simp only [coeff_sum_X_pow_of_fintype] at hcoeff
  have hLHS :
      (∑ x ∈ Finset.antidiagonal γ₀,
        (if x.1.sum (fun _ m ↦ m) = d₁ then x.1.multinomial else 0) *
          (if x.2.sum (fun _ m ↦ m) = d₂ then x.2.multinomial else 0)) =
      ∑ x ∈ Finset.antidiagonal γ with
          x.1.sum (fun _ m ↦ m) = d₁ ∧ x.2.sum (fun _ m ↦ m) = d₂,
        x.1.multinomial * x.2.multinomial := by
    rw [show (∑ x ∈ Finset.antidiagonal γ₀,
        (if x.1.sum (fun _ m ↦ m) = d₁ then x.1.multinomial else 0) *
          (if x.2.sum (fun _ m ↦ m) = d₂ then x.2.multinomial else 0)) =
        ∑ x ∈ Finset.antidiagonal γ₀ with
            x.1.sum (fun _ m ↦ m) = d₁ ∧ x.2.sum (fun _ m ↦ m) = d₂,
          x.1.multinomial * x.2.multinomial by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases h1 : x.1.sum (fun _ m ↦ m) = d₁ <;> by_cases h2 : x.2.sum (fun _ m ↦ m) = d₂ <;>
        simp [h1, h2]]
    refine Finset.sum_bij (fun x _ ↦ (e x.1, e x.2)) ?_ ?_ ?_ ?_
    · intro x hx; rw [Finset.mem_filter, Finset.mem_antidiagonal] at hx ⊢
      refine ⟨?_, (Finsupp.sum_embDomain (v := x.1) (f := fEmb) (g := fun _ m ↦ m)).trans hx.2.1,
        (Finsupp.sum_embDomain (v := x.2) (f := fEmb) (g := fun _ m ↦ m)).trans hx.2.2⟩
      change Finsupp.embDomain fEmb x.1 + Finsupp.embDomain fEmb x.2 = γ
      rw [← Finsupp.embDomain_add, hx.1, hγ₀_emb]
    · intro x₁ _ x₂ _ h; rw [Prod.mk.injEq] at h
      exact Prod.ext (e.injective h.1) (e.injective h.2)
    · intro y hy; rw [Finset.mem_filter, Finset.mem_antidiagonal] at hy
      have hsub : ∀ z : σ →₀ ℕ, (∀ i, γ i = 0 → z i = 0) → (z.support : Set σ) ⊆ Set.range fEmb :=
        fun z hz i hi ↦ ⟨⟨i, Finsupp.mem_support_iff.mpr fun hγi ↦
          Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hi) (hz i hγi)⟩, rfl⟩
      have hzero : ∀ i, γ i = 0 → y.1 i = 0 ∧ y.2 i = 0 := fun i hγi ↦ by
        simpa [Finsupp.add_apply, hγi] using congrFun (congrArg DFunLike.coe hy.1) i
      let y₁ : S →₀ ℕ := y.1.comapDomain Subtype.val Subtype.coe_injective.injOn
      let y₂ : S →₀ ℕ := y.2.comapDomain Subtype.val Subtype.coe_injective.injOn
      have hy₁_eq : e y₁ = y.1 := Finsupp.embDomain_comapDomain (hsub y.1 fun i h ↦ (hzero i h).1)
      have hy₂_eq : e y₂ = y.2 := Finsupp.embDomain_comapDomain (hsub y.2 fun i h ↦ (hzero i h).2)
      refine ⟨(y₁, y₂), Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (e.injective ?_),
        ?_, ?_⟩, Prod.ext hy₁_eq hy₂_eq⟩
      · change Finsupp.embDomain fEmb (y₁ + y₂) = Finsupp.embDomain fEmb γ₀
        rw [Finsupp.embDomain_add]
        exact (congrArg₂ (· + ·) hy₁_eq hy₂_eq).trans (hy.1.trans hγ₀_emb.symm)
      · rw [← Finsupp.sum_embDomain (v := y₁) (f := fEmb) (g := fun _ m ↦ m)]
        exact (congrArg (fun f : σ →₀ ℕ ↦ f.sum fun _ m ↦ m) hy₁_eq).trans hy.2.1
      · rw [← Finsupp.sum_embDomain (v := y₂) (f := fEmb) (g := fun _ m ↦ m)]
        exact (congrArg (fun f : σ →₀ ℕ ↦ f.sum fun _ m ↦ m) hy₂_eq).trans hy.2.2
    · intro x _
      change x.1.multinomial * x.2.multinomial =
        (x.1.embDomain fEmb).multinomial * (x.2.embDomain fEmb).multinomial
      rw [multinomial_embDomain, multinomial_embDomain]
  have hRHS : γ₀.multinomial = γ.multinomial := by rw [← hγ₀_emb, multinomial_embDomain]
  exact_mod_cast (hLHS.symm.trans (hcoeff.trans (congrArg Nat.cast hRHS)))

/-- **Nie--Schweighofer submultiplicativity for homogeneous polynomials**: if `p` is homogeneous of
degree `d₁` and `q` is homogeneous of degree `d₂`, then
`multinomialNorm (p * q) ≤ multinomialNorm p * multinomialNorm q`. -/
theorem multinomialNorm_mul_le_of_isHomogeneous {d₁ d₂ : ℕ} {p q : MvPolynomial σ ℝ}
    (hp : p.IsHomogeneous d₁) (hq : q.IsHomogeneous d₂) :
    multinomialNorm (p * q) ≤ multinomialNorm p * multinomialNorm q := by
  classical
  rw [multinomialNorm_le_iff (mul_nonneg (multinomialNorm_nonneg p) (multinomialNorm_nonneg q))]
  intro γ
  by_cases hγ : γ.sum (fun _ m ↦ m) = d₁ + d₂
  · rw [coeff_mul]
    let P := fun x : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ x.1.sum (fun _ m ↦ m) = d₁ ∧ x.2.sum (fun _ m ↦ m) = d₂
    have h0 : ∑ x ∈ Finset.antidiagonal γ with ¬ P x, p.coeff x.1 * q.coeff x.2 = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rcases not_and_or.mp (Finset.mem_filter.mp hx).2 with hx₁ | hx₂
      · rw [hp.coeff_eq_zero hx₁, zero_mul]
      · rw [hq.coeff_eq_zero hx₂, mul_zero]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal γ) P, h0, add_zero]
    refine (div_le_iff₀ (multinomial_real_pos γ)).mpr ?_
    calc |∑ x ∈ Finset.antidiagonal γ with P x, p.coeff x.1 * q.coeff x.2|
        ≤ ∑ x ∈ Finset.antidiagonal γ with P x, |p.coeff x.1 * q.coeff x.2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ Finset.antidiagonal γ with P x,
            ((x.1.multinomial : ℝ) * multinomialNorm p) *
              ((x.2.multinomial : ℝ) * multinomialNorm q) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_; rw [abs_mul]
          exact mul_le_mul (abs_coeff_le_multinomial_mul_multinomialNorm p x.1)
            (abs_coeff_le_multinomial_mul_multinomialNorm q x.2) (abs_nonneg _)
            (mul_nonneg (multinomial_real_pos x.1).le (multinomialNorm_nonneg p))
      _ = (multinomialNorm p * multinomialNorm q) *
          ∑ x ∈ Finset.antidiagonal γ with P x, ((x.1.multinomial * x.2.multinomial : ℕ) : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_; push_cast; ring
      _ = (multinomialNorm p * multinomialNorm q) * (γ.multinomial : ℝ) := by
          rw [← Nat.cast_sum, sum_multinomial_mul_multinomial_eq γ hγ]
  · rw [(hp.mul hq).coeff_eq_zero hγ, abs_zero, zero_div]
    exact mul_nonneg (multinomialNorm_nonneg p) (multinomialNorm_nonneg q)

/-- For any finite variable type `σ`, the multinomial norm of `(∑ i : σ, X i) ^ k` is at most
`1`. -/
theorem multinomialNorm_sum_X_pow_le [Fintype σ] (k : ℕ) :
    multinomialNorm ((∑ i : σ, X i : MvPolynomial σ ℝ) ^ k) ≤ 1 := by
  rw [multinomialNorm_le_iff zero_le_one]
  intro α; rw [coeff_sum_X_pow_of_fintype]
  split_ifs
  · rw [abs_of_nonneg (Nat.cast_nonneg _), div_self (multinomial_real_pos α).ne']
  · simp

/-- When `σ` is nonempty and finite, `multinomialNorm ((∑ i : σ, X i) ^ k) = 1` for every `k`. -/
@[simp]
theorem multinomialNorm_sum_X_pow [Fintype σ] [Nonempty σ] (k : ℕ) :
    multinomialNorm ((∑ i : σ, X i : MvPolynomial σ ℝ) ^ k) = 1 := by
  refine le_antisymm (multinomialNorm_sum_X_pow_le k) ?_
  obtain ⟨i₀⟩ := ‹Nonempty σ›
  let α : σ →₀ ℕ := Finsupp.single i₀ k
  have hsum : α.sum (fun _ m ↦ m) = k := Finsupp.sum_single_index rfl
  have hle := abs_coeff_div_multinomial_le_multinomialNorm ((∑ i : σ, X i : MvPolynomial σ ℝ) ^ k) α
  rwa [coeff_sum_X_pow_of_fintype, ite_eq_left hsum,
    abs_of_nonneg (Nat.cast_nonneg _), div_self (multinomial_real_pos α).ne'] at hle

/-- Multiplying a homogeneous polynomial `p` by `(∑ i : σ, X i) ^ k` does not increase its
multinomial norm. -/
theorem multinomialNorm_mul_sum_X_pow_le [Fintype σ] {d : ℕ} {p : MvPolynomial σ ℝ}
    (hp : p.IsHomogeneous d) (k : ℕ) :
    multinomialNorm (p * (∑ i : σ, X i) ^ k) ≤ multinomialNorm p := by
  have hS : ((∑ i : σ, X i : MvPolynomial σ ℝ) ^ k).IsHomogeneous k := by
    simpa only [one_mul] using
      (IsHomogeneous.sum Finset.univ _ 1 fun i _ ↦ isHomogeneous_X ℝ i).pow k
  simpa only [mul_one] using
    (multinomialNorm_mul_le_of_isHomogeneous hp hS).trans
      (mul_le_of_le_one_right (multinomialNorm_nonneg p) (multinomialNorm_sum_X_pow_le k))

/-- **Nie--Schweighofer general product inequality**: for arbitrary `p, q : MvPolynomial σ ℝ`,
`multinomialNorm (p * q) ≤ (min p.totalDegree q.totalDegree + 1) * multinomialNorm p *
multinomialNorm q`. -/
theorem multinomialNorm_mul_le (p q : MvPolynomial σ ℝ) :
    multinomialNorm (p * q) ≤
      (min p.totalDegree q.totalDegree + 1 : ℝ) * multinomialNorm p * multinomialNorm q := by
  suffices hleft : ∀ a b : MvPolynomial σ ℝ,
      multinomialNorm (a * b) ≤ (a.totalDegree + 1 : ℝ) * multinomialNorm a * multinomialNorm b by
    rcases le_total p.totalDegree q.totalDegree with hpq | hqp
    · simpa [min_eq_left hpq] using hleft p q
    · simpa [min_eq_right hqp, mul_comm p q, mul_comm (multinomialNorm p) (multinomialNorm q),
        mul_assoc] using hleft q p
  intro a b
  rw [multinomialNorm_le_iff (mul_nonneg (mul_nonneg (by positivity) (multinomialNorm_nonneg a))
    (multinomialNorm_nonneg b))]
  intro γ
  let k : ℕ := γ.sum (fun _ m ↦ m)
  by_cases hk : k ≤ a.totalDegree + b.totalDegree
  · let f : ℕ → ℝ := fun i ↦
      if i ≤ k ∧ k - i ≤ b.totalDegree then
        (homogeneousComponent i a * homogeneousComponent (k - i) b).coeff γ
      else 0
    have hcoeff_eq : (a * b).coeff γ = ∑ i ∈ Finset.range (a.totalDegree + 1), f i := by
      conv_lhs => rw [← sum_homogeneousComponent a, ← sum_homogeneousComponent b, Finset.sum_mul]
      simp only [Finset.mul_sum, coeff_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [f]
      by_cases hcond : i ≤ k ∧ k - i ≤ b.totalDegree
      · rw [ite_eq_left hcond, Finset.sum_eq_single (k - i)]
        · intro j _ hjk
          exact ((homogeneousComponent_isHomogeneous i a).mul
            (homogeneousComponent_isHomogeneous j b)).coeff_eq_zero
            (by simpa [finsupp_degree_eq_sum] using (show k ≠ i + j by omega))
        · intro hki; exact False.elim (hki (Finset.mem_range.mpr (Nat.lt_succ_of_le hcond.2)))
      · rw [ite_eq_right hcond]; refine Finset.sum_eq_zero fun j _ ↦ ?_
        rcases not_and_or.mp hcond with hik | hki
        · exact ((homogeneousComponent_isHomogeneous i a).mul
            (homogeneousComponent_isHomogeneous j b)).coeff_eq_zero
            (by simpa [finsupp_degree_eq_sum] using (show k ≠ i + j by omega))
        · by_cases hij : i + j = k
          · rw [homogeneousComponent_eq_zero j b (by omega), mul_zero]; rfl
          · exact ((homogeneousComponent_isHomogeneous i a).mul
              (homogeneousComponent_isHomogeneous j b)).coeff_eq_zero
              (by simpa [finsupp_degree_eq_sum] using fun h ↦ hij h.symm)
    rw [hcoeff_eq]
    calc |∑ i ∈ Finset.range (a.totalDegree + 1), f i| / (γ.multinomial : ℝ)
        ≤ (∑ i ∈ Finset.range (a.totalDegree + 1), |f i|) / (γ.multinomial : ℝ) :=
          div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (multinomial_real_pos γ).le
      _ = ∑ i ∈ Finset.range (a.totalDegree + 1), |f i| / (γ.multinomial : ℝ) :=
          Finset.sum_div _ _ _
      _ ≤ ∑ _i ∈ Finset.range (a.totalDegree + 1), multinomialNorm a * multinomialNorm b := by
          refine Finset.sum_le_sum fun i _ ↦ ?_; dsimp only [f]
          split_ifs
          · exact (abs_coeff_div_multinomial_le_multinomialNorm _ γ).trans
              ((multinomialNorm_mul_le_of_isHomogeneous
                (homogeneousComponent_isHomogeneous i a)
                (homogeneousComponent_isHomogeneous (k - i) b)).trans
                (mul_le_mul (multinomialNorm_homogeneousComponent_le i a)
                  (multinomialNorm_homogeneousComponent_le (k - i) b)
                  (multinomialNorm_nonneg _) (multinomialNorm_nonneg a)))
          · simpa [abs_zero, zero_div] using
              mul_nonneg (multinomialNorm_nonneg a) (multinomialNorm_nonneg b)
      _ = (a.totalDegree + 1 : ℝ) * multinomialNorm a * multinomialNorm b := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          ring
  · rw [coeff_eq_zero_of_totalDegree_lt ((totalDegree_mul a b).trans_lt (not_le.mp hk)),
      abs_zero, zero_div]
    exact mul_nonneg (mul_nonneg (by positivity) (multinomialNorm_nonneg a))
      (multinomialNorm_nonneg b)

/-- Power bound for the multinomial norm: for every `k ≥ 1`,
`multinomialNorm (p ^ k) ≤ (p.totalDegree + 1) ^ (k - 1) * multinomialNorm p ^ k`. -/
theorem multinomialNorm_pow_le_tight (p : MvPolynomial σ ℝ) :
    ∀ {k : ℕ}, 1 ≤ k →
      multinomialNorm (p ^ k) ≤ (p.totalDegree + 1 : ℝ) ^ (k - 1) * multinomialNorm p ^ k
  | 0, hk => absurd hk (by omega)
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := multinomialNorm_pow_le_tight p (k := k + 1) (by omega)
    have hmul : multinomialNorm (p ^ (k + 2)) ≤
        (p.totalDegree + 1 : ℝ) * multinomialNorm p * multinomialNorm (p ^ (k + 1)) := by
      rw [pow_succ']
      refine (multinomialNorm_mul_le p (p ^ (k + 1))).trans ?_
      have hmin : (min p.totalDegree (p ^ (k + 1)).totalDegree + 1 : ℝ) ≤ p.totalDegree + 1 := by
        exact_mod_cast Nat.succ_le_succ (min_le_left _ _)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hmin (multinomialNorm_nonneg p)) (multinomialNorm_nonneg _)
    calc multinomialNorm (p ^ (k + 2))
        ≤ (p.totalDegree + 1 : ℝ) * multinomialNorm p *
            ((p.totalDegree + 1 : ℝ) ^ k * multinomialNorm p ^ (k + 1)) :=
          hmul.trans (mul_le_mul_of_nonneg_left ih
            (mul_nonneg (by positivity) (multinomialNorm_nonneg p)))
      _ = (p.totalDegree + 1 : ℝ) ^ (k + 1) * multinomialNorm p ^ (k + 2) := by
          rw [pow_succ', pow_succ']; ring

/-- Power bound for the multinomial norm: for every `k ≥ 1`,
`multinomialNorm (p ^ k) ≤ ((p.totalDegree + 1) * multinomialNorm p) ^ k`. -/
theorem multinomialNorm_pow_le (p : MvPolynomial σ ℝ) {k : ℕ} (hk : 1 ≤ k) :
    multinomialNorm (p ^ k) ≤ ((p.totalDegree + 1 : ℝ) * multinomialNorm p) ^ k := by
  refine (multinomialNorm_pow_le_tight p hk).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith [show (0 : ℝ) ≤ p.totalDegree from Nat.cast_nonneg _])
      (Nat.sub_le k 1))
    (pow_nonneg (multinomialNorm_nonneg p) k)

/-- Multinomial norm bound for `g * (g - 1) ^ (2 * k)` used in quantitative Putinar bounds. -/
theorem multinomialNorm_mul_sub_one_pow_le (g : MvPolynomial σ ℝ) (k : ℕ) :
    multinomialNorm (g * (g - 1) ^ (2 * k)) ≤
      ((g.totalDegree + 1 : ℝ) * (multinomialNorm g + 1)) ^ (2 * k + 1) := by
  have hsub_norm : multinomialNorm (g - 1) ≤ multinomialNorm g + 1 := by
    rw [sub_eq_add_neg]; exact (multinomialNorm_add_le g (-1)).trans (by simp)
  have hsub_deg_real : ((g - 1).totalDegree + 1 : ℝ) ≤ g.totalDegree + 1 := by
    exact_mod_cast Nat.succ_le_succ (by simpa [totalDegree_one] using totalDegree_sub g 1)
  cases k with
  | zero =>
    simp only [mul_zero, pow_zero, mul_one, zero_add, pow_one]
    have hg := multinomialNorm_nonneg g
    have hd : (1 : ℝ) ≤ g.totalDegree + 1 := by exact_mod_cast Nat.succ_pos g.totalDegree
    nlinarith [hg, hd]
  | succ k =>
    have hpow' : multinomialNorm ((g - 1) ^ (2 * (k + 1))) ≤
        ((g.totalDegree + 1 : ℝ) * (multinomialNorm g + 1)) ^ (2 * (k + 1)) :=
      (multinomialNorm_pow_le (g - 1) (by omega)).trans
        (pow_le_pow_left₀ (mul_nonneg (by positivity) (multinomialNorm_nonneg _))
          (mul_le_mul hsub_deg_real hsub_norm (multinomialNorm_nonneg _) (by positivity)) _)
    have hmin : (min g.totalDegree ((g - 1) ^ (2 * (k + 1))).totalDegree + 1 : ℝ) ≤
        g.totalDegree + 1 := by exact_mod_cast Nat.succ_le_succ (min_le_left _ _)
    refine (multinomialNorm_mul_le g ((g - 1) ^ (2 * (k + 1)))).trans ?_
    calc (min g.totalDegree ((g - 1) ^ (2 * (k + 1))).totalDegree + 1 : ℝ) *
          multinomialNorm g * multinomialNorm ((g - 1) ^ (2 * (k + 1)))
        ≤ (g.totalDegree + 1 : ℝ) * (multinomialNorm g + 1) *
            ((g.totalDegree + 1 : ℝ) * (multinomialNorm g + 1)) ^ (2 * (k + 1)) :=
          mul_le_mul (mul_le_mul hmin (by linarith [multinomialNorm_nonneg g])
            (multinomialNorm_nonneg g) (by positivity)) hpow' (multinomialNorm_nonneg _)
            (mul_nonneg (by positivity) (by linarith [multinomialNorm_nonneg g]))
      _ = ((g.totalDegree + 1 : ℝ) * (multinomialNorm g + 1)) ^ (2 * (k + 1) + 1) := by
          rw [pow_succ']

end MultinomialNorm

section PolyaPowersReznick

variable {σ : Type*} [Fintype σ]

private lemma descFactorial_add_eq_vandermonde (a b n : ℕ) :
    ((a + b).descFactorial n : ℝ) / ((n.factorial : ℕ) : ℝ) =
      ∑ x ∈ Finset.antidiagonal n,
        ((a.descFactorial x.1 : ℝ) / ((x.1.factorial : ℕ) : ℝ)) *
          ((b.descFactorial x.2 : ℝ) / ((x.2.factorial : ℕ) : ℝ)) := by
  have hvan : ((a + b).choose n : ℝ) =
      ∑ x ∈ Finset.antidiagonal n, (a.choose x.1 : ℝ) * (b.choose x.2 : ℝ) := by
    exact_mod_cast Nat.add_choose_eq a b n
  have hch : ∀ m k : ℕ, (m.choose k : ℝ) = (m.descFactorial k : ℝ) / ((k.factorial : ℕ) : ℝ) :=
    fun m k ↦ by
      have hnat : (m.descFactorial k : ℝ) = ((k.factorial : ℕ) : ℝ) * (m.choose k : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose m k
      rw [hnat, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr k.factorial_ne_zero)]
  rw [hch] at hvan; simpa [hch] using hvan

private lemma descFactorial_sum_eq_vandermonde {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a : ι → ℕ) (n : ℕ) :
    ((∑ i ∈ s, a i).descFactorial n : ℝ) / ((n.factorial : ℕ) : ℝ) =
      ∑ k ∈ Finset.piAntidiag s n,
        ∏ i ∈ s, ((a i).descFactorial (k i) : ℝ) / (((k i).factorial : ℕ) : ℝ) := by
  classical
  induction s using Finset.cons_induction generalizing n with
  | empty => cases n <;> simp
  | cons j s hj ih =>
    rw [Finset.sum_cons, descFactorial_add_eq_vandermonde, Finset.piAntidiag_cons,
      Finset.sum_disjiUnion]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_map, ih p.2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    have hg_j : g j = 0 := not_imp_comm.mp ((Finset.mem_piAntidiag.mp hg).2 j) hj
    rw [Finset.prod_cons, addRightEmbedding_apply]
    refine congrArg₂ (· * ·) (by simp [hg_j]) (Finset.prod_congr rfl fun i hi ↦ ?_)
    simp [ne_of_mem_of_not_mem hi hj]

private lemma prod_factorial_mul_coeff_mul_sum_X_pow {d N : ℕ}
    {p : MvPolynomial σ ℝ} (hp : p.IsHomogeneous d) {α : σ →₀ ℕ}
    (hα : α.sum (fun _ m ↦ m) = N + d) :
    ((∏ i : σ, (α i).factorial : ℕ) : ℝ) * (p * (∑ i : σ, X i) ^ N).coeff α =
      ((N.factorial : ℕ) : ℝ) * ∑ β ∈ p.support,
        p.coeff β * ∏ i : σ, ((α i).descFactorial (β i) : ℝ) := by
  classical
  rw [coeff_mul]
  have hsplit :
      ∑ x ∈ Finset.antidiagonal α,
        p.coeff x.1 * ((∑ i : σ, X i : MvPolynomial σ ℝ) ^ N).coeff x.2 =
      ∑ β ∈ p.support,
        if β ≤ α then p.coeff β * ((∑ i : σ, X i : MvPolynomial σ ℝ) ^ N).coeff (α - β) else 0 := by
    symm
    calc ∑ β ∈ p.support,
          (if β ≤ α then p.coeff β * ((∑ i : σ, X i : MvPolynomial σ ℝ) ^ N).coeff (α - β) else 0)
        = ∑ β ∈ p.support with β ≤ α,
            p.coeff β * ((∑ i : σ, X i : MvPolynomial σ ℝ) ^ N).coeff (α - β) :=
          (Finset.sum_filter _ _).symm
      _ = ∑ x ∈ Finset.antidiagonal α with x.1 ∈ p.support,
            p.coeff x.1 * ((∑ i : σ, X i : MvPolynomial σ ℝ) ^ N).coeff x.2 := by
          refine Finset.sum_bij (fun β _ ↦ (β, α - β)) ?_ (fun _ _ _ _ h ↦ congrArg Prod.fst h)
            ?_ (fun _ _ ↦ rfl)
          · intro β hβ; rw [Finset.mem_filter] at hβ
            rw [Finset.mem_filter, Finset.mem_antidiagonal]
            exact ⟨add_tsub_cancel_of_le hβ.2, hβ.1⟩
          · intro x hx; rw [Finset.mem_filter, Finset.mem_antidiagonal] at hx
            refine ⟨x.1, Finset.mem_filter.mpr ⟨hx.2, le_iff_exists_add.mpr ⟨x.2, hx.1.symm⟩⟩,
              Prod.ext rfl (Finsupp.ext fun i ↦ ?_)⟩
            have hxi := congrFun (congrArg DFunLike.coe hx.1) i
            simp only [Finsupp.add_apply, Finsupp.tsub_apply] at hxi ⊢; omega
      _ = ∑ x ∈ Finset.antidiagonal α,
            p.coeff x.1 * ((∑ i : σ, X i : MvPolynomial σ ℝ) ^ N).coeff x.2 := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun x _ ↦ ?_
          split_ifs with hxp
          · rfl
          · rw [_root_.MvPolynomial.notMem_support_iff.mp hxp, zero_mul]
  rw [hsplit, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  have hβ_deg : β.sum (fun _ m ↦ m) = d := by
    simpa [Finsupp.weight_apply] using hp (_root_.MvPolynomial.mem_support_iff.mp hβ)
  by_cases hβα : β ≤ α
  · rw [ite_eq_left hβα]
    have hsub_sum : (α - β).sum (fun _ m ↦ m) = N := by
      have hadd := Finsupp.sum_add_index' (f := β) (g := α - β) (h := fun _ m ↦ m)
        (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
      rw [add_tsub_cancel_of_le hβα, hα, hβ_deg] at hadd; omega
    rw [coeff_sum_X_pow_of_fintype, ite_eq_left hsub_sum]
    have hmult_sub : ((α - β).multinomial : ℝ) *
        ∏ i : σ, (((α i - β i).factorial : ℕ) : ℝ) = ((N.factorial : ℕ) : ℝ) := by
      have hnat : (∏ i : σ, (α i - β i).factorial) * (α - β).multinomial = N.factorial := by
        have hspec := Nat.multinomial_spec Finset.univ (α - β)
        rw [Finsupp.multinomial_of_support_subset (Finset.subset_univ _)] at hspec
        simpa [Finsupp.tsub_apply,
          show ∑ i : σ, (α i - β i) = N by simpa [Finsupp.sum_fintype] using hsub_sum] using hspec
      exact_mod_cast (mul_comm _ _).trans hnat
    have hfac_split : ∏ i : σ, (((α i).factorial : ℕ) : ℝ) =
        (∏ i : σ, (((α i - β i).factorial : ℕ) : ℝ)) *
          (∏ i : σ, ((α i).descFactorial (β i) : ℝ)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by
        exact_mod_cast (Nat.factorial_mul_descFactorial (hβα i)).symm
    calc ((∏ i : σ, (α i).factorial : ℕ) : ℝ) * (p.coeff β * ((α - β).multinomial : ℝ))
        = (∏ i : σ, (((α i).factorial : ℕ) : ℝ)) * ((α - β).multinomial : ℝ) * p.coeff β := by
          push_cast; ring
      _ = ((α - β).multinomial : ℝ) * (∏ i : σ, (((α i - β i).factorial : ℕ) : ℝ)) *
            (∏ i : σ, ((α i).descFactorial (β i) : ℝ)) * p.coeff β := by rw [hfac_split]; ring
      _ = ((N.factorial : ℕ) : ℝ) * (p.coeff β * ∏ i : σ, ((α i).descFactorial (β i) : ℝ)) := by
          rw [hmult_sub]; ring
  · rw [ite_eq_right hβα, mul_zero]
    obtain ⟨i₀, hi₀⟩ := not_forall.mp ((Finsupp.le_def (f := β) (g := α)).not.mp hβα)
    have hdesc0 : ((α i₀).descFactorial (β i₀) : ℝ) = 0 := by
      exact_mod_cast Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp hi₀)
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hdesc0, mul_zero, mul_zero]

private lemma sum_multinomial_mul_prod_descFactorial [DecidableEq σ] {d N : ℕ} {α : σ →₀ ℕ}
    (hα : α.sum (fun _ m ↦ m) = N + d) :
    ∑ β ∈ (Finset.univ : Finset σ).finsuppAntidiag d,
      (β.multinomial : ℝ) * ∏ i : σ, ((α i).descFactorial (β i) : ℝ) =
        ((N + d).descFactorial d : ℝ) := by
  classical
  let s : Finset σ := Finset.univ
  have hvan := descFactorial_sum_eq_vandermonde s (fun i ↦ α i) d
  rw [show ∑ i ∈ s, α i = N + d by simpa [s, Finsupp.sum_fintype] using hα] at hvan
  have hd_ne : ((d.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
  have hpi :
      ∑ k ∈ Finset.piAntidiag s d,
        ∏ i ∈ s, ((α i).descFactorial (k i) : ℝ) / (((k i).factorial : ℕ) : ℝ) =
      ∑ β ∈ s.finsuppAntidiag d,
        ((β.multinomial : ℝ) / ((d.factorial : ℕ) : ℝ)) *
          ∏ i : σ, ((α i).descFactorial (β i) : ℝ) := by
    refine Finset.sum_bij (fun k _ ↦ Finsupp.equivFunOnFinite.symm k) ?_
      (fun _ _ _ _ h ↦ Finsupp.equivFunOnFinite.symm.injective h) ?_ ?_
    · intro k hk; rw [Finset.mem_finsuppAntidiag']
      exact ⟨by simpa [Finsupp.sum_fintype, s] using (Finset.mem_piAntidiag.mp hk).1,
        Finset.subset_univ _⟩
    · intro β hβ; rw [Finset.mem_finsuppAntidiag'] at hβ
      refine ⟨β, Finset.mem_piAntidiag.mpr ⟨by simpa [Finsupp.sum_fintype, s] using hβ.1,
        fun i _ ↦ Finset.mem_univ i⟩, by ext i; rfl⟩
    · intro k hk
      let β : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm k
      have hmult_spec : (∏ i : σ, (β i).factorial) * β.multinomial = d.factorial := by
        have h := Nat.multinomial_spec Finset.univ β
        rw [Finsupp.multinomial_of_support_subset (Finset.subset_univ _),
          show ∑ i : σ, β i = d by simpa [β, s] using (Finset.mem_piAntidiag.mp hk).1] at h
        exact h
      have hmult_div : (β.multinomial : ℝ) / ((d.factorial : ℕ) : ℝ) =
          (∏ i : σ, (((β i).factorial : ℕ) : ℝ))⁻¹ := by
        have hreal : (∏ i : σ, (((β i).factorial : ℕ) : ℝ)) * (β.multinomial : ℝ) =
            ((d.factorial : ℕ) : ℝ) := by exact_mod_cast hmult_spec
        rw [div_eq_iff hd_ne, ← hreal, inv_mul_cancel_left₀
          (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (β i).factorial_ne_zero)]
      rw [hmult_div, Finset.prod_div_distrib, ← Finset.prod_inv_distrib, mul_comm]
      dsimp only [s, β]; simp [div_eq_mul_inv]
  rw [hpi] at hvan
  have hvan2 := congrArg (· * ((d.factorial : ℕ) : ℝ)) hvan
  rw [div_mul_cancel₀ _ hd_ne, Finset.sum_mul] at hvan2
  rw [show ∑ β ∈ (Finset.univ : Finset σ).finsuppAntidiag d,
      (β.multinomial : ℝ) * ∏ i : σ, ((α i).descFactorial (β i) : ℝ) =
      ∑ i ∈ s.finsuppAntidiag d,
        ((i.multinomial : ℝ) / ((d.factorial : ℕ) : ℝ) *
          ∏ i_1 : σ, ((α i_1).descFactorial (i i_1) : ℝ)) * ((d.factorial : ℕ) : ℝ) by
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [mul_assoc, mul_comm (∏ i : σ, ((α i).descFactorial (β i) : ℝ)) ((d.factorial : ℕ) : ℝ),
      ← mul_assoc, div_mul_eq_mul_div, mul_div_cancel_right₀ _ hd_ne]]
  exact hvan2.symm

private lemma sum_multinomial_mul_prod_pow [DecidableEq σ] {d M : ℕ} (hM : 0 < M) {α : σ →₀ ℕ}
    (hα : α.sum (fun _ m ↦ m) = M) :
    ∑ β ∈ (Finset.univ : Finset σ).finsuppAntidiag d,
      (β.multinomial : ℝ) * ∏ i : σ, ((α i : ℝ) / (M : ℝ)) ^ (β i) = 1 := by
  classical
  have hx_sum : ∑ i : σ, (α i : ℝ) / (M : ℝ) = 1 := by
    rw [← Finset.sum_div, show ∑ i : σ, (α i : ℝ) = ((α.sum fun _ m ↦ m : ℕ) : ℝ) by
      simp [Finsupp.sum_fintype], hα, div_self (Nat.cast_ne_zero.mpr hM.ne')]
  have hpow := congrArg (· ^ d) hx_sum
  rw [one_pow, Finset.sum_pow_eq_sum_piAntidiag] at hpow
  rw [← hpow]
  refine Finset.sum_bij (fun β _ ↦ (β : σ → ℕ)) ?_
    (fun _ _ _ _ h ↦ Finsupp.ext fun i ↦ congrFun h i) ?_
    (fun β _ ↦ by rw [Finsupp.multinomial_of_support_subset (Finset.subset_univ _)])
  · intro β hβ; rw [Finset.mem_finsuppAntidiag'] at hβ
    exact Finset.mem_piAntidiag.mpr ⟨by simpa [Finsupp.sum_fintype] using hβ.1,
      fun i _ ↦ Finset.mem_univ i⟩
  · intro k hk; refine ⟨Finsupp.equivFunOnFinite.symm k, ?_, rfl⟩
    rw [Finset.mem_finsuppAntidiag']
    exact ⟨by simpa [Finsupp.sum_fintype] using (Finset.mem_piAntidiag.mp hk).1,
      Finset.subset_univ _⟩

private lemma mul_two_le_descFactorial_sub {M : ℕ} :
    ∀ d : ℕ, 2 * (M ^ d - M.descFactorial d) ≤ d * (d - 1) * M ^ (d - 1)
  | 0 => by simp
  | 1 => by simp
  | d + 2 => by
    have ih := mul_two_le_descFactorial_sub (M := M) (d + 1)
    by_cases hM : M < d + 2
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hM, Nat.sub_zero]
      have h2m : 2 * M ≤ (d + 2) * (d + 1) :=
        (Nat.mul_le_mul_left 2 (by omega : M ≤ d + 1)).trans (Nat.mul_le_mul_right _ (by omega))
      calc 2 * M ^ (d + 2) = (2 * M) * M ^ (d + 1) := by rw [pow_succ']; ring
        _ ≤ (d + 2) * (d + 1) * M ^ (d + 1) := Nat.mul_le_mul_right _ h2m
        _ = (d + 2) * (d + 2 - 1) * M ^ (d + 2 - 1) := by simp
    · have hge : d + 1 ≤ M := by omega
      have hdesc_le := Nat.descFactorial_le_pow M (d + 1)
      have hstep : M ^ (d + 2) - M.descFactorial (d + 2) =
          M * (M ^ (d + 1) - M.descFactorial (d + 1)) + (d + 1) * M.descFactorial (d + 1) := by
        rw [Nat.descFactorial_succ, pow_succ']
        have h1 : (M - (d + 1)) * M.descFactorial (d + 1) + (d + 1) * M.descFactorial (d + 1) =
            M * M.descFactorial (d + 1) := by rw [← Nat.add_mul, Nat.sub_add_cancel hge]
        have h2 := Nat.mul_le_mul_left M hdesc_le
        have h3 : M * (M ^ (d + 1) - M.descFactorial (d + 1)) + M * M.descFactorial (d + 1) =
            M * M ^ (d + 1) := by rw [← Nat.mul_add, Nat.sub_add_cancel hdesc_le]
        omega
      have hfirst : 2 * (M * (M ^ (d + 1) - M.descFactorial (d + 1))) ≤
          (d + 1) * d * M ^ (d + 1) := by
        have h1 := Nat.mul_le_mul_left M ih
        have h2 : M * ((d + 1) * ((d + 1) - 1) * M ^ ((d + 1) - 1)) = (d + 1) * d * M ^ (d + 1) :=
          by rw [Nat.add_sub_cancel, pow_succ']; ring
        linarith
      have hsecond : 2 * ((d + 1) * M.descFactorial (d + 1)) ≤ 2 * (d + 1) * M ^ (d + 1) := by
        simpa [mul_assoc] using Nat.mul_le_mul_left (2 * (d + 1)) hdesc_le
      rw [hstep, mul_add]; linarith [show (d + 2) * (d + 2 - 1) * M ^ (d + 2 - 1) =
        (d + 1) * d * M ^ (d + 1) + 2 * (d + 1) * M ^ (d + 1) by simp; ring]

private lemma one_sub_descFactorial_div_pow_le {M d : ℕ} (hM : 0 < M) :
    (1 : ℝ) - ((M.descFactorial d : ℝ) / (M : ℝ) ^ d) ≤
      ((d * (d - 1) : ℕ) : ℝ) / (2 * (M : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  cases d with
  | zero => simp
  | succ d =>
    have hnat_real :
        (2 : ℝ) * ((M : ℝ) ^ (d + 1) - (M.descFactorial (d + 1) : ℝ)) ≤
          (((d + 1) * d : ℕ) : ℝ) * (M : ℝ) ^ d := by
      have hcast : ((2 * (M ^ (d + 1) - M.descFactorial (d + 1)) : ℕ) : ℝ) ≤
          (((d + 1) * ((d + 1) - 1) * M ^ ((d + 1) - 1) : ℕ) : ℝ) := by
        exact_mod_cast mul_two_le_descFactorial_sub (M := M) (d + 1)
      rw [Nat.cast_mul, Nat.cast_sub (Nat.descFactorial_le_pow M (d + 1)), Nat.cast_pow] at hcast
      simpa using hcast
    have hpow_pos : (0 : ℝ) < (M : ℝ) ^ (d + 1) := pow_pos hM_pos (d + 1)
    rw [le_div_iff₀ (by positivity)]
    calc (1 - (M.descFactorial (d + 1) : ℝ) / (M : ℝ) ^ (d + 1)) * (2 * (M : ℝ))
        = (2 * ((M : ℝ) ^ (d + 1) - (M.descFactorial (d + 1) : ℝ))) * (M : ℝ) /
            (M : ℝ) ^ (d + 1) := by field_simp [hM_pos.ne']
      _ ≤ ((((d + 1) * d : ℕ) : ℝ) * (M : ℝ) ^ d) * (M : ℝ) / (M : ℝ) ^ (d + 1) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnat_real hM_pos.le) hpow_pos.le
      _ = (((d + 1) * ((d + 1) - 1) : ℕ) : ℝ) := by
          rw [mul_assoc, ← pow_succ, mul_div_cancel_right₀ _ hpow_pos.ne']; simp

/-- **Powers--Reznick (2001) Quantitative Pólya Theorem** on the standard simplex:
Let `p : MvPolynomial σ ℝ` be homogeneous of degree `d` over a nonempty finite variable type `σ`,
and suppose `0 < lam` satisfies `lam ≤ eval x p` for all `x : σ → ℝ` in the standard simplex
(`∀ i, 0 ≤ x i` and `∑ i, x i = 1`).
For any `N : ℕ` satisfying `d = 0 ∨ ((d * (d - 1) : ℕ) : ℝ) * multinomialNorm p < 2 * lam * (N + d)`
and every multi-index `α : σ →₀ ℕ` of degree `N + d`, the `α`-coefficient of
`p * (∑ i : σ, X i) ^ N` is strictly positive. -/
theorem polya_powersReznick [Nonempty σ] {d : ℕ} {p : MvPolynomial σ ℝ} (hp : p.IsHomogeneous d)
    {lam : ℝ} (hlam : 0 < lam)
    (hpos : ∀ x : σ → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 → lam ≤ eval x p)
    {N : ℕ} (hN : d = 0 ∨ ((d * (d - 1) : ℕ) : ℝ) * multinomialNorm p < 2 * lam * (N + d : ℝ))
    {α : σ →₀ ℕ} (hα : α.sum (fun _ m ↦ m) = N + d) :
    0 < (p * (∑ i : σ, X i) ^ N).coeff α := by
  classical
  rcases eq_or_ne d 0 with rfl | hd0
  · obtain ⟨i₀⟩ := ‹Nonempty σ›
    have hp0 : p = C (p.coeff 0) :=
      totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous (σ := σ)).mpr hp)
    have hc_ge : lam ≤ p.coeff 0 := by
      have hx := hpos (Pi.single i₀ (1 : ℝ)) (fun i ↦ by
        rcases eq_or_ne i i₀ with rfl | hne <;> simp [*]) (by simp)
      rwa [hp0, eval_C] at hx
    have hcoeff : (p * (∑ i : σ, X i) ^ N).coeff α = p.coeff 0 * (α.multinomial : ℝ) := by
      rw [hp0, coeff_C_mul, coeff_sum_X_pow_of_fintype, ite_eq_left (by simpa using hα)]; simp
    rw [hcoeff]; exact mul_pos (lt_of_lt_of_le hlam hc_ge) (multinomial_real_pos α)
  · have hN_bound := hN.resolve_left hd0
    let M : ℕ := N + d
    have hM_pos : 0 < M := by omega
    have hM_real_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    let x : σ → ℝ := fun i ↦ (α i : ℝ) / (M : ℝ)
    have hx_sum : ∑ i : σ, x i = 1 := by
      rw [← Finset.sum_div, show ∑ i : σ, (α i : ℝ) = ((α.sum fun _ m ↦ m : ℕ) : ℝ) by
        simp [Finsupp.sum_fintype], hα, div_self hM_real_pos.ne']
    have heval_ge : lam ≤ eval x p :=
      hpos x (fun i ↦ div_nonneg (Nat.cast_nonneg _) hM_real_pos.le) hx_sum
    let S_desc : ℝ :=
      ∑ β ∈ p.support, p.coeff β * ∏ i : σ, ((α i).descFactorial (β i) : ℝ) / (M : ℝ) ^ (β i)
    have hcoeff_rel := prod_factorial_mul_coeff_mul_sum_X_pow hp hα
    have hS_eq :
        S_desc =
          (((∏ i : σ, (α i).factorial : ℕ) : ℝ) / (((N.factorial : ℕ) : ℝ) * (M : ℝ) ^ d)) *
            (p * (∑ i : σ, X i) ^ N).coeff α := by
      have hN_fac_ne : ((N.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
      have h1 : S_desc = (∑ β ∈ p.support, p.coeff β *
          ∏ i : σ, ((α i).descFactorial (β i) : ℝ)) / (M : ℝ) ^ d := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun β hβ ↦ ?_
        have hβ_deg : ∑ i : σ, β i = d := by
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using
            hp (_root_.MvPolynomial.mem_support_iff.mp hβ)
        rw [mul_div_assoc, Finset.prod_div_distrib, ← hβ_deg, Finset.prod_pow_eq_pow_sum]
      rw [h1, ← mul_div_cancel_left₀ (∑ β ∈ p.support, p.coeff β *
        ∏ i : σ, ((α i).descFactorial (β i) : ℝ)) hN_fac_ne, ← hcoeff_rel]
      ring
    have hterm_nonneg : ∀ β : σ →₀ ℕ,
        0 ≤ (∏ i : σ, x i ^ (β i)) -
          (∏ i : σ, ((α i).descFactorial (β i) : ℝ) / (M : ℝ) ^ (β i)) := fun β ↦
      sub_nonneg.mpr <| Finset.prod_le_prod₀
        (fun i _ ↦ div_nonneg (Nat.cast_nonneg _) (pow_nonneg hM_real_pos.le _)) fun i _ ↦ by
          rw [div_pow]
          exact div_le_div_of_nonneg_right
            (by exact_mod_cast Nat.descFactorial_le_pow (α i) (β i)) (pow_nonneg hM_real_pos.le _)
    have hdiff :
        |eval x p - S_desc| ≤
          multinomialNorm p * (1 - ((M.descFactorial d : ℝ) / (M : ℝ) ^ d)) := by
      rw [eval_eq', ← Finset.sum_sub_distrib]
      have hsub_bound :
          |∑ β ∈ p.support, (p.coeff β * ∏ i : σ, x i ^ (β i) -
              p.coeff β * ∏ i : σ, ((α i).descFactorial (β i) : ℝ) / (M : ℝ) ^ (β i))| ≤
            multinomialNorm p *
              ∑ β ∈ (Finset.univ : Finset σ).finsuppAntidiag d,
                (β.multinomial : ℝ) * ((∏ i : σ, x i ^ (β i)) -
                  ∏ i : σ, ((α i).descFactorial (β i) : ℝ) / (M : ℝ) ^ (β i)) := by
        calc
          |∑ β ∈ p.support, (p.coeff β * ∏ i : σ, x i ^ (β i) -
              p.coeff β * ∏ i : σ, ((α i).descFactorial (β i) : ℝ) / (M : ℝ) ^ (β i))|
              ≤ ∑ β ∈ p.support, |p.coeff β * ((∏ i : σ, x i ^ (β i)) -
                  ∏ i : σ, ((α i).descFactorial (β i) : ℝ) / (M : ℝ) ^ (β i))| :=
                (Finset.abs_sum_le_sum_abs _ _).trans_eq
                  (Finset.sum_congr rfl fun β _ ↦ by rw [mul_sub])
          _ ≤ ∑ β ∈ p.support, multinomialNorm p * ((β.multinomial : ℝ) *
                ((∏ i : σ, x i ^ (β i)) -
                  ∏ i : σ, ((α i).descFactorial (β i) : ℝ) / (M : ℝ) ^ (β i))) := by
              refine Finset.sum_le_sum fun β _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (hterm_nonneg β), ← mul_assoc,
                mul_comm (multinomialNorm p)]
              exact mul_le_mul_of_nonneg_right
                (abs_coeff_le_multinomial_mul_multinomialNorm p β) (hterm_nonneg β)
          _ ≤ ∑ β ∈ (Finset.univ : Finset σ).finsuppAntidiag d,
                multinomialNorm p * ((β.multinomial : ℝ) * ((∏ i : σ, x i ^ (β i)) -
                  ∏ i : σ, ((α i).descFactorial (β i) : ℝ) / (M : ℝ) ^ (β i))) :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun β hβ ↦ Finset.mem_finsuppAntidiag'.mpr
                  ⟨by
                    simpa [Finsupp.weight_apply] using
                      hp (_root_.MvPolynomial.mem_support_iff.mp hβ),
                    Finset.subset_univ _⟩)
                (fun β _ _ ↦ mul_nonneg (multinomialNorm_nonneg p)
                  (mul_nonneg (multinomial_real_pos β).le (hterm_nonneg β)))
          _ = _ := (Finset.mul_sum _ _ _).symm
      refine hsub_bound.trans_eq ?_
      congr 1
      have hsum_desc :
          ∑ β ∈ (Finset.univ : Finset σ).finsuppAntidiag d, (β.multinomial : ℝ) *
              ∏ i : σ, ((α i).descFactorial (β i) : ℝ) / (M : ℝ) ^ (β i) =
            (M.descFactorial d : ℝ) / (M : ℝ) ^ d := by
        rw [← sum_multinomial_mul_prod_descFactorial (d := d) hα, Finset.sum_div]
        refine Finset.sum_congr rfl fun β hβ ↦ ?_
        have hβ_deg : ∑ i : σ, β i = d := by
          simpa [Finsupp.sum_fintype] using (Finset.mem_finsuppAntidiag'.mp hβ).1
        rw [mul_div_assoc, Finset.prod_div_distrib, ← hβ_deg, Finset.prod_pow_eq_pow_sum]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [sum_multinomial_mul_prod_pow (d := d) hM_pos hα, hsum_desc]
    have hgap : multinomialNorm p * (1 - ((M.descFactorial d : ℝ) / (M : ℝ) ^ d)) < lam :=
      lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left (one_sub_descFactorial_div_pow_le hM_pos)
          (multinomialNorm_nonneg p))
        (by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          simpa [M, mul_comm, mul_assoc, mul_left_comm] using hN_bound)
    have hS_pos : 0 < S_desc := by linarith [le_abs_self (eval x p - S_desc)]
    rw [hS_eq] at hS_pos
    exact pos_of_mul_pos_right hS_pos
      (div_pos (Nat.cast_pos.mpr (Finset.prod_pos fun i _ ↦ (α i).factorial_pos))
        (mul_pos (Nat.cast_pos.mpr N.factorial_pos) (pow_pos hM_real_pos d))).le

/-- Quantitative Powers--Reznick Pólya theorem phrased directly over `Convexity.StdSimplex ℝ σ`.
-/
theorem polya_powersReznick_stdSimplex [Nonempty σ] {d : ℕ} {p : MvPolynomial σ ℝ}
    (hp : p.IsHomogeneous d) {lam : ℝ} (hlam : 0 < lam)
    (hpos : ∀ w : Convexity.StdSimplex ℝ σ, lam ≤ eval (fun i ↦ w.weights i) p)
    {N : ℕ} (hN : d = 0 ∨ ((d * (d - 1) : ℕ) : ℝ) * multinomialNorm p < 2 * lam * (N + d : ℝ))
    {α : σ →₀ ℕ} (hα : α.sum (fun _ m ↦ m) = N + d) :
    0 < (p * (∑ i : σ, X i) ^ N).coeff α := by
  refine polya_powersReznick hp hlam (fun x hx_nonneg hx_sum ↦ ?_) hN hα
  let w : Convexity.StdSimplex ℝ σ :=
    { weights := Finsupp.equivFunOnFinite.symm x
      nonneg := fun i ↦ by simpa using hx_nonneg i
      total := by simpa [Finsupp.sum_fintype] using hx_sum }
  simpa [w] using hpos w

/-- **Qualitative Multivariate Pólya Theorem**: if `p : MvPolynomial σ ℝ` is homogeneous of degree
`d` on a nonempty finite variable type `σ` and strictly positive on the standard simplex, then
there exists `N : ℕ` such that all degree-`(N + d)` coefficients of `p * (∑ i : σ, X i) ^ N`
are strictly positive. -/
theorem polya_exists_pos_coeffs [Nonempty σ] {d : ℕ} {p : MvPolynomial σ ℝ}
    (hp : p.IsHomogeneous d)
    (hpos : ∀ x : σ → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 → 0 < eval x p) :
    ∃ N : ℕ, ∀ α : σ →₀ ℕ, α.sum (fun _ m ↦ m) = N + d →
      0 < (p * (∑ i : σ, X i) ^ N).coeff α := by
  classical
  let Δ : Set (σ → ℝ) := (⋂ i : σ, {x : σ → ℝ | 0 ≤ x i}) ∩ {x : σ → ℝ | ∑ i : σ, x i = 1}
  have hΔ_compact : IsCompact Δ := by
    refine IsCompact.of_isClosed_subset (s := Set.Icc (0 : σ → ℝ) 1) isCompact_Icc ?_ ?_
    · refine IsClosed.inter (isClosed_iInter fun i ↦ isClosed_le continuous_const
        (continuous_apply i)) (isClosed_eq ?_ continuous_const)
      exact continuous_finsetProd (M := Multiplicative ℝ) Finset.univ fun i _ ↦ continuous_apply i
    · intro x hx
      simp only [Δ, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq] at hx
      exact ⟨fun i ↦ hx.1 i, fun i ↦ by
        simpa [← hx.2] using Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)⟩
  have hΔ_nonempty : Δ.Nonempty := by
    obtain ⟨i₀⟩ := ‹Nonempty σ›
    refine ⟨Pi.single i₀ 1, ?_⟩
    simp only [Δ, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun i ↦ by rcases eq_or_ne i i₀ with rfl | hne <;> simp [*], by simp⟩
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
    hΔ_compact.exists_isMinOn hΔ_nonempty (continuous_eval p).continuousOn
  have hx₀_simp : (∀ i, 0 ≤ x₀ i) ∧ ∑ i, x₀ i = 1 := by
    simpa [Δ, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq] using hx₀_mem
  have hlam : 0 < eval x₀ p := hpos x₀ hx₀_simp.1 hx₀_simp.2
  have hmin : ∀ x : σ → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 → eval x₀ p ≤ eval x p :=
    fun x hx_nn hx_sum ↦ hx₀_min (by
      simp [Δ, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, hx_nn, hx_sum])
  obtain ⟨N, hN⟩ := exists_nat_gt (((d * (d - 1) : ℕ) : ℝ) * multinomialNorm p / (2 * eval x₀ p))
  refine ⟨N, fun α hα ↦ polya_powersReznick hp hlam hmin ?_ hα⟩
  exact Or.inr (by
    have h1 := (div_lt_iff₀' (by positivity)).mp hN
    nlinarith [Nat.cast_nonneg (α := ℝ) d])

end PolyaPowersReznick

section Witnesses

/-- Concrete positive witness for multivariate Pólya positivity: `X 0 ^ 2 - X 0 * X 1 + X 1 ^ 2`
is homogeneous of degree `2`, satisfies `1 / 4 ≤ eval x p` on the `Fin 2` standard simplex, and
multiplying by `(X 0 + X 1) ^ 3` gives strictly positive degree-`5` coefficients. -/
theorem polya_witness_fin_two :
    let p : MvPolynomial (Fin 2) ℝ := X 0 ^ 2 - X 0 * X 1 + X 1 ^ 2
    p.IsHomogeneous 2 ∧
      (∀ x : Fin 2 → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 → (1 / 4 : ℝ) ≤ eval x p) ∧
      (∀ α : Fin 2 →₀ ℕ, α.sum (fun _ m ↦ m) = 5 →
        0 < (p * (∑ i : Fin 2, X i) ^ 3).coeff α) := by
  intro p
  have hp_hom : p.IsHomogeneous 2 := by
    refine ((isHomogeneous_X_pow (R := ℝ) (0 : Fin 2) 2).sub ?_).add
      (isHomogeneous_X_pow (R := ℝ) (1 : Fin 2) 2)
    simpa using (isHomogeneous_X (R := ℝ) (0 : Fin 2)).mul (isHomogeneous_X (R := ℝ) (1 : Fin 2))
  have hp_pos : ∀ x : Fin 2 → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 → (1 / 4 : ℝ) ≤ eval x p := by
    intro x _ hx_sum
    have hx01 : x 0 + x 1 = 1 := by simpa [Fin.sum_univ_two] using hx_sum
    rw [show eval x p = x 0 ^ 2 - x 0 * x 1 + x 1 ^ 2 by
      simp [p, eval_add, eval_sub, eval_mul, eval_pow, eval_X]]
    nlinarith [sq_nonneg (x 0 - 1 / 2), hx01]
  have hp_coeffs : ∀ α : Fin 2 →₀ ℕ, α.sum (fun _ m ↦ m) = 5 →
      0 < (p * (∑ i : Fin 2, X i) ^ 3).coeff α := fun α hα ↦ by
    have hmn : multinomialNorm p ≤ 1 := by
      rw [multinomialNorm_le_iff zero_le_one]; intro β
      have h12 : (X (0 : Fin 2) * X 1 : MvPolynomial (Fin 2) ℝ) =
          monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
        rw [X, X, monomial_mul_monomial, one_mul]
      have hcoeff : p.coeff β =
          (if Finsupp.single 0 2 = β then (1 : ℝ) else 0) -
            (if Finsupp.single 0 1 + Finsupp.single 1 1 = β then 1 else 0) +
            (if Finsupp.single 1 2 = β then 1 else 0) := by
        simp only [p, X_pow_eq_monomial, h12, sub_eq_add_neg, AddMonoidAlgebra.coeff_add, coeff_neg,
          Finsupp.add_apply, coeff_monomial]
      have habs : |p.coeff β| ≤ 1 := by
        rw [hcoeff]
        have heq0 : ∀ {a b : Fin 2 →₀ ℕ}, a = β → b = β → a 0 = b 0 :=
          fun ha hb ↦ congrFun (congrArg DFunLike.coe (ha.trans hb.symm)) 0
        by_cases h0 : (Finsupp.single (0 : Fin 2) 2 : Fin 2 →₀ ℕ) = β <;>
          by_cases h1 : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 : Fin 2 →₀ ℕ) = β <;>
          by_cases h2 : (Finsupp.single (1 : Fin 2) 2 : Fin 2 →₀ ℕ) = β <;>
          simp only [h0, h1, h2, ↓reduceIte]
        · exact False.elim (by have h := heq0 h0 h1; simp at h)
        · exact False.elim (by have h := heq0 h0 h1; simp at h)
        · exact False.elim (by have h := heq0 h0 h2; simp at h)
        · norm_num
        · exact False.elim (by have h := heq0 h1 h2; simp at h)
        all_goals norm_num
      exact (div_le_one (multinomial_real_pos β)).mpr
        (habs.trans (by exact_mod_cast Nat.multinomial_pos β.support β))
    exact polya_powersReznick hp_hom (by norm_num) hp_pos (Or.inr (by norm_num; linarith)) hα
  exact ⟨hp_hom, hp_pos, hp_coeffs⟩

/-- Sharpness witness for strict positivity on the simplex: `(X 0 - X 1) ^ 2` is homogeneous of
degree `2` and nonnegative everywhere, yet for every `N : ℕ`,
`((X 0 - X 1) ^ 2 * (X 0 + X 1) ^ N)` cannot have all coefficients nonnegative. -/
theorem not_polya_nonneg_fin_two_sq (N : ℕ) :
    let q : MvPolynomial (Fin 2) ℝ := (X 0 - X 1) ^ 2
    q.IsHomogeneous 2 ∧
      (∀ x : Fin 2 → ℝ, 0 ≤ eval x q) ∧
      ¬ (∀ α : Fin 2 →₀ ℕ, 0 ≤ (q * (∑ i : Fin 2, X i) ^ N).coeff α) := by
  intro q
  have hq_hom : q.IsHomogeneous 2 :=
    ((isHomogeneous_X (R := ℝ) (0 : Fin 2)).sub (isHomogeneous_X (R := ℝ) (1 : Fin 2))).pow 2
  refine ⟨hq_hom, fun x ↦ by simp [q, eval_pow, eval_sub, eval_X, sq_nonneg], fun hnn ↦ ?_⟩
  let f : MvPolynomial (Fin 2) ℝ := q * (∑ i : Fin 2, X i) ^ N
  have hev0 : ∑ α ∈ f.support, f.coeff α = 0 := by
    have h1 : eval (![1, 1] : Fin 2 → ℝ) f = 0 := by
      simp [f, q, eval_mul, eval_pow, eval_sub, eval_X]
    rw [eval_eq'] at h1; simpa [Fin.prod_univ_two] using h1
  let α₀ : Fin 2 →₀ ℕ := Finsupp.single 0 (N + 2)
  have hcoeff0 : f.coeff α₀ = 1 := by
    have hdeg_f : f.IsHomogeneous (N + 2) := by
      have hS : ((∑ i : Fin 2, X i : MvPolynomial (Fin 2) ℝ) ^ N).IsHomogeneous N := by
        simpa only [one_mul] using
          (IsHomogeneous.sum Finset.univ _ 1 fun i _ ↦ isHomogeneous_X ℝ i).pow N
      simpa [f, add_comm] using hq_hom.mul hS
    have hf_10 : (1 : ℝ) = ∑ α ∈ f.support, (if α = α₀ then f.coeff α else 0) := by
      rw [show (1 : ℝ) = eval ![1, 0] f by
        simp [f, q, eval_mul, eval_pow, eval_sub, eval_X, Fin.sum_univ_two], eval_eq']
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hα_deg : α 0 + α 1 = N + 2 := by
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
          hdeg_f (_root_.MvPolynomial.mem_support_iff.mp hα)
      rw [Fin.prod_univ_two]
      by_cases h1 : α 1 = 0
      · have hα_eq : α = α₀ := by
          ext i; fin_cases i <;> simp [α₀, h1, show α 0 = N + 2 by omega]
        simp [hα_eq, show α₀ 1 = 0 by simp [α₀]]
      · simp [show α ≠ α₀ from fun h ↦ h1 (by simp [h, α₀]), zero_pow h1]
    by_cases hmem : α₀ ∈ f.support
    · rw [Finset.sum_ite_eq' f.support α₀ (fun α ↦ f.coeff α), ite_eq_left hmem] at hf_10
      exact hf_10.symm
    · simp [hmem] at hf_10
  have hle0 : f.coeff α₀ ≤ 0 :=
    hev0 ▸ Finset.single_le_sum (fun α _ ↦ hnn α)
      (_root_.MvPolynomial.mem_support_iff.mpr (by simp [hcoeff0]))
  rw [hcoeff0] at hle0; norm_num at hle0
end Witnesses
end PaperLib.MvPolynomial
