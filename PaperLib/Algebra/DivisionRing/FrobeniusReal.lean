module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Complex.Module
public import TauCeti.Algebra.Quaternion.Basic

import Mathlib.Algebra.QuaternionBasis
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Central.Quaternion
import TauCeti.Algebra.CentralSimple.SkolemNoether

/-!
# Frobenius's Theorem on Real Division Algebras and Rigidity of Positive Involutions

This module classifies finite-dimensional associative division algebras over $\mathbb{R}$ and
$\mathbb{C}$, and establishes rigidity of two-term positive involutions on $\mathbb{R}$,
$\mathbb{C}$, and the Hamilton quaternions $\mathbb{H} = \mathbb{H}[\mathbb{R}]$, culminating
in the $\star$-algebra classification of finite-dimensional real and complex division
$\star$-algebras.

## Main declarations

- `DivisionRing.exists_algEquiv_of_isAlgClosed`, `DivisionRing.exists_algEquiv_complex`: every
  finite-dimensional division algebra over an algebraically closed field $K$ (in particular
  $\mathbb{C}$) is isomorphic to $K$ as a $K$-algebra.
- `DivisionRing.pureImagSubmodule`: the $\mathbb{R}$-subspace
  $V = \{x \in D \mid \exists r \le 0,\, x^2 = r \cdot 1\}$ of pure imaginary elements of a
  finite-dimensional real division algebra $D$.
- `DivisionRing.exists_algEquiv_real_complex_or_quaternion`: **Frobenius's theorem** — every
  finite-dimensional associative division algebra over $\mathbb{R}$ is isomorphic as an
  $\mathbb{R}$-algebra to $\mathbb{R}$, $\mathbb{C}$, or $\mathbb{H}[\mathbb{R}]$.
- `DivisionRing.real_involution_eq_id`, `DivisionRing.complex_involution_eq_id_or_conj`,
  `DivisionRing.complex_involution_eq_conj_of_two_sum_eq_zero`,
  `DivisionRing.quaternion_involution_eq_star_of_two_sum_eq_zero`: rigidity of $\mathbb{R}$-linear
  involutions on $\mathbb{R}$, $\mathbb{C}$, and $\mathbb{H}[\mathbb{R}]$ under the two-term
  positivity condition $s(a) a + s(b) b = 0 \implies a = b = 0$.
- `DivisionRing.exists_starAlgEquiv_real_complex_or_quaternion`,
  `DivisionRing.exists_starAlgEquiv_complex`: $\star$-algebra classification over $\mathbb{R}$
  (under two-term positivity) and over $\mathbb{C}$.
- `DivisionRing.real_two_sum_eq_zero`, `DivisionRing.complex_two_sum_eq_zero`,
  `DivisionRing.quaternion_two_sum_eq_zero`,
  `DivisionRing.exists_not_two_sum_eq_zero_complex_id`: positive witnesses on $\mathbb{R}$,
  $\mathbb{C}$, $\mathbb{H}[\mathbb{R}]$ and a negative witness showing that the trivial
  involution on $\mathbb{C}$ fails two-term positivity.
-/

@[expose] public section

open scoped Quaternion
open Polynomial

namespace DivisionRing

/-! ### Division algebras over algebraically closed fields -/

section AlgClosed

/-- Every finite-dimensional associative division algebra over an algebraically closed field $K$
is isomorphic to $K$ as a $K$-algebra. -/
theorem exists_algEquiv_of_isAlgClosed (K D : Type*) [Field K] [IsAlgClosed K]
    [DivisionRing D] [Algebra K D] [FiniteDimensional K D] :
    Nonempty (D ≃ₐ[K] K) :=
  ⟨(AlgEquiv.ofBijective (Algebra.ofId K D)
    IsAlgClosed.algebraMap_bijective_of_isIntegral).symm⟩

/-- Every finite-dimensional associative division algebra over $\mathbb{C}$ is isomorphic to
$\mathbb{C}$ as a $\mathbb{C}$-algebra. -/
theorem exists_algEquiv_complex (D : Type*) [DivisionRing D] [Algebra ℂ D]
    [FiniteDimensional ℂ D] :
    Nonempty (D ≃ₐ[ℂ] ℂ) :=
  exists_algEquiv_of_isAlgClosed ℂ D

/-- Every finite-dimensional associative division $\star$-algebra over $\mathbb{C}$ (with
conjugate-linear $\star$) is $\star$-isomorphic to $\mathbb{C}$ as a $\mathbb{C}$-$\star$-algebra.
-/
theorem exists_starAlgEquiv_complex (D : Type*) [DivisionRing D] [Algebra ℂ D]
    [FiniteDimensional ℂ D] [StarRing D] [StarModule ℂ D] :
    Nonempty (D ≃⋆ₐ[ℂ] ℂ) := by
  obtain ⟨e⟩ := exists_algEquiv_complex D
  refine ⟨{ e with
    map_smul' := fun c x ↦ map_smul e c x
    map_star' := fun x ↦ ?_ }⟩
  have hx : x = (e x) • (1 : D) := by
    apply e.injective
    simp
  change e (star x) = star (e x)
  conv_lhs => rw [hx]
  rw [star_smul, star_one, map_smul, map_one, smul_eq_mul, mul_one]

end AlgClosed

/-! ### Pure imaginary subspace and Frobenius's theorem over $\mathbb{R}$ -/

section FrobeniusRealHelpers

variable {D : Type*} [DivisionRing D] [Algebra ℝ D]

private lemma algebraMap_real_injective : Function.Injective (algebraMap ℝ D) :=
  RingHom.injective (algebraMap ℝ D)

private lemma algebraMap_real_eq_zero {r : ℝ} (h : algebraMap ℝ D r = 0) : r = 0 :=
  algebraMap_real_injective (h.trans (map_zero (algebraMap ℝ D)).symm)

private lemma sq_eq_algebraMap_pos_iff {x : D} {r : ℝ} (hr : 0 ≤ r) :
    x ^ 2 = algebraMap ℝ D r ↔
      x = algebraMap ℝ D (Real.sqrt r) ∨ x = algebraMap ℝ D (-Real.sqrt r) := by
  have hsq : algebraMap ℝ D r = algebraMap ℝ D (Real.sqrt r) ^ 2 := by
    rw [← map_pow, Real.sq_sqrt hr]
  rw [hsq, map_neg]
  constructor
  · intro h
    have hfac : (x - algebraMap ℝ D (Real.sqrt r)) * (x + algebraMap ℝ D (Real.sqrt r)) = 0 := by
      rw [sub_mul, mul_add, mul_add, ← sq, ← sq, Algebra.commutes, sub_add_eq_sub_sub,
        add_sub_cancel_right, sub_eq_zero]
      exact h
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  · rintro (rfl | rfl) <;> simp

private lemma exists_quadratic_real [FiniteDimensional ℝ D] (x : D) :
    ∃ b c : ℝ, x ^ 2 + b • x + algebraMap ℝ D c = 0 := by
  have hint : IsIntegral ℝ x := Algebra.IsIntegral.isIntegral x
  have hirr : Irreducible (minpoly ℝ x) := minpoly.irreducible hint
  have hdeg : (minpoly ℝ x).natDegree ≤ 2 := hirr.natDegree_le_two
  have hpos : 0 < (minpoly ℝ x).natDegree := minpoly.natDegree_pos hint
  have hmon : (minpoly ℝ x).Monic := minpoly.monic hint
  have haev : aeval x (minpoly ℝ x) = 0 := minpoly.aeval ℝ x
  have hcase : (minpoly ℝ x).natDegree = 1 ∨ (minpoly ℝ x).natDegree = 2 := by omega
  rcases hcase with h1 | h2
  · have hlin : minpoly ℝ x = X + C ((minpoly ℝ x).coeff 0) := by
      have h := Polynomial.eq_X_add_C_of_degree_le_one (Polynomial.degree_le_of_natDegree_le h1.le)
      have hlc : (minpoly ℝ x).coeff 1 = 1 := by rw [← h1]; exact hmon.leadingCoeff
      simpa [hlc] using h
    rw [hlin, map_add, aeval_X, aeval_C] at haev
    refine ⟨(minpoly ℝ x).coeff 0, 0, ?_⟩
    rw [map_zero (algebraMap ℝ D), add_zero, sq, Algebra.smul_def, Algebra.commutes, ← mul_add,
      haev, mul_zero]
  · have hlc : (minpoly ℝ x).coeff 2 = 1 := by rw [← h2]; exact hmon.leadingCoeff
    have hquad : minpoly ℝ x =
        X ^ 2 + C ((minpoly ℝ x).coeff 1) * X + C ((minpoly ℝ x).coeff 0) := by
      ext n
      rcases lt_or_ge n 3 with hn | hn
      · interval_cases n
        · simp
        · simp
        · simp [hlc]
      · have hgt : (minpoly ℝ x).natDegree < n := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
          show n ≠ 2 by omega, show (1 : ℕ) ≠ n by omega, show n ≠ 0 by omega]
    rw [hquad, map_add, map_add, map_mul, map_pow, aeval_X, aeval_C, aeval_C,
      ← Algebra.smul_def] at haev
    exact ⟨(minpoly ℝ x).coeff 1, (minpoly ℝ x).coeff 0, haev⟩

private lemma exists_real_add_pure [FiniteDimensional ℝ D] (x : D) :
    ∃ r : ℝ, ∃ v : D, (∃ s : ℝ, s ≤ 0 ∧ v ^ 2 = algebraMap ℝ D s) ∧ x = algebraMap ℝ D r + v := by
  obtain ⟨b, c, hbc⟩ := exists_quadratic_real x
  set r : ℝ := -(b / 2)
  set v : D := x - algebraMap ℝ D r
  have hvsq : v ^ 2 = algebraMap ℝ D (b ^ 2 / 4 - c) := by
    have hvx : x = v + algebraMap ℝ D r := (sub_add_cancel x _).symm
    have hcalc : v ^ 2 + algebraMap ℝ D (c - b ^ 2 / 4) = 0 := by
      have hr : r = -(b / 2) := rfl
      have hrv : v * algebraMap ℝ D r = r • v := by
        rw [← Algebra.commutes, ← Algebra.smul_def]
      have h1 : x ^ 2 = v ^ 2 + (2 * r) • v + algebraMap ℝ D (r ^ 2) := by
        calc x ^ 2 = (v + algebraMap ℝ D r) * (v + algebraMap ℝ D r) := by rw [hvx, sq]
          _ = v ^ 2 + v * algebraMap ℝ D r + (algebraMap ℝ D r * v + algebraMap ℝ D (r ^ 2)) := by
                rw [add_mul, mul_add, mul_add, ← sq, ← sq, ← map_pow]
          _ = v ^ 2 + r • v + (r • v + algebraMap ℝ D (r ^ 2)) := by
                rw [hrv, ← Algebra.smul_def]
          _ = v ^ 2 + (2 * r) • v + algebraMap ℝ D (r ^ 2) := by
                rw [two_mul, add_smul]; abel
      have h2 : b • x = b • v + algebraMap ℝ D (b * r) := by
        rw [hvx, smul_add, Algebra.smul_def b (algebraMap ℝ D r), ← map_mul]
      have h3 : 2 * r + b = 0 := by rw [hr]; ring
      have h4 : r ^ 2 + b * r + c = c - b ^ 2 / 4 := by rw [hr]; ring
      calc v ^ 2 + algebraMap ℝ D (c - b ^ 2 / 4)
          = v ^ 2 + (2 * r + b) • v + algebraMap ℝ D (r ^ 2 + b * r + c) := by
              rw [h3, zero_smul, add_zero, h4]
        _ = (v ^ 2 + (2 * r) • v + algebraMap ℝ D (r ^ 2)) +
              (b • v + algebraMap ℝ D (b * r)) + algebraMap ℝ D c := by
              rw [add_smul, map_add, map_add]; abel
        _ = x ^ 2 + b • x + algebraMap ℝ D c := by rw [← h1, ← h2]
        _ = 0 := hbc
    have := eq_neg_of_add_eq_zero_left hcalc
    rw [this, ← map_neg, neg_sub]
  rcases le_or_gt (b ^ 2 / 4 - c) 0 with hle | hgt
  · exact ⟨r, v, ⟨b ^ 2 / 4 - c, hle, hvsq⟩, by simp [v]⟩
  · rcases (sq_eq_algebraMap_pos_iff hgt.le).mp hvsq with hv | hv
    · refine ⟨r + Real.sqrt (b ^ 2 / 4 - c), 0, ⟨0, le_rfl, by simp⟩, ?_⟩
      rw [add_zero, map_add, ← hv]
      simp [v]
    · refine ⟨r - Real.sqrt (b ^ 2 / 4 - c), 0, ⟨0, le_rfl, by simp⟩, ?_⟩
      rw [add_zero, map_sub, sub_eq_add_neg, ← map_neg, ← hv]
      simp [v]

private lemma pure_eq_zero_of_eq_algebraMap {x : D} {r s : ℝ} (hs : s ≤ 0)
    (hx : x ^ 2 = algebraMap ℝ D s) (hr : x = algebraMap ℝ D r) : x = 0 := by
  rw [hr, ← map_pow] at hx
  have hsq : r ^ 2 = s := algebraMap_real_injective hx
  have hr0 : r = 0 := by nlinarith [sq_nonneg r]
  rw [hr, hr0, map_zero]

private lemma pure_smul {x : D} (hx : ∃ s : ℝ, s ≤ 0 ∧ x ^ 2 = algebraMap ℝ D s) (c : ℝ) :
    ∃ s : ℝ, s ≤ 0 ∧ (c • x) ^ 2 = algebraMap ℝ D s := by
  obtain ⟨s, hs, hxs⟩ := hx
  refine ⟨c ^ 2 * s, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) hs, ?_⟩
  rw [sq, smul_mul_smul_comm, ← sq, ← sq, hxs, Algebra.smul_def, ← map_mul]

private lemma pure_add [FiniteDimensional ℝ D] {x y : D}
    (hx : ∃ s : ℝ, s ≤ 0 ∧ x ^ 2 = algebraMap ℝ D s)
    (hy : ∃ t : ℝ, t ≤ 0 ∧ y ^ 2 = algebraMap ℝ D t) :
    ∃ u : ℝ, u ≤ 0 ∧ (x + y) ^ 2 = algebraMap ℝ D u := by
  obtain ⟨s, hs, hxs⟩ := hx
  obtain ⟨t, ht, hyt⟩ := hy
  by_cases hdep : ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
      algebraMap ℝ D a + b • x + c • y = 0
  · obtain ⟨a, b, c, hne, hlin⟩ := hdep
    by_cases hc : c = 0
    · subst hc
      rw [zero_smul, add_zero] at hlin
      by_cases hb : b = 0
      · subst hb
        rw [zero_smul, add_zero] at hlin
        have ha : a = 0 := algebraMap_real_eq_zero hlin
        rcases hne with h | h | h <;> contradiction
      · have hxreal : x = algebraMap ℝ D (-a / b) := by
          have h1 : b • x = algebraMap ℝ D (-a) := by
            rw [map_neg]; exact eq_neg_of_add_eq_zero_right hlin
          calc x = b⁻¹ • (b • x) := by rw [inv_smul_smul₀ hb]
            _ = b⁻¹ • algebraMap ℝ D (-a) := by rw [h1]
            _ = algebraMap ℝ D (-a / b) := by
                rw [Algebra.smul_def, ← map_mul, div_eq_inv_mul]
        have hx0 : x = 0 := pure_eq_zero_of_eq_algebraMap hs hxs hxreal
        rw [hx0, zero_add]
        exact ⟨t, ht, hyt⟩
    · have hyexpr : y = algebraMap ℝ D (-a / c) + (-b / c) • x := by
        have h1 : c • y = -(algebraMap ℝ D a + b • x) := eq_neg_of_add_eq_zero_right hlin
        calc y = c⁻¹ • (c • y) := by rw [inv_smul_smul₀ hc]
          _ = c⁻¹ • -(algebraMap ℝ D a + b • x) := by rw [h1]
          _ = algebraMap ℝ D (-a / c) + (-b / c) • x := by
              rw [smul_neg, smul_add, neg_add, Algebra.smul_def, ← map_mul, ← map_neg, smul_smul]
              congr 1
              · congr 1; ring
              · rw [← neg_smul]; congr 1; ring
      have ha0 : a = 0 := by
        set p : ℝ := -a / c
        set q : ℝ := -b / c
        have hysq : y ^ 2 = algebraMap ℝ D (p ^ 2 + q ^ 2 * s) + (2 * p * q) • x := by
          have hcross : algebraMap ℝ D p * (q • x) = (p * q) • x := by
            rw [← Algebra.smul_def, smul_smul]
          have hcross' : (q • x) * algebraMap ℝ D p = (p * q) • x := by
            rw [← Algebra.commutes, hcross]
          have hqx2 : (q • x) * (q • x) = algebraMap ℝ D (q ^ 2 * s) := by
            rw [smul_mul_smul_comm, ← sq, ← sq, hxs, Algebra.smul_def, ← map_mul]
          calc y ^ 2 = (algebraMap ℝ D p + q • x) * (algebraMap ℝ D p + q • x) := by
                  rw [hyexpr, sq]
            _ = algebraMap ℝ D (p ^ 2) + (p * q) • x +
                  ((p * q) • x + algebraMap ℝ D (q ^ 2 * s)) := by
                  rw [add_mul, mul_add, mul_add, ← sq, ← map_pow, hcross, hcross', hqx2]
            _ = algebraMap ℝ D (p ^ 2 + q ^ 2 * s) + (2 * p * q) • x := by
                  rw [map_add]
                  have h2 : (p * q) • x + (p * q) • x = (2 * p * q) • x := by
                    rw [← add_smul]; congr 1; ring
                  calc algebraMap ℝ D (p ^ 2) + (p * q) • x +
                          ((p * q) • x + algebraMap ℝ D (q ^ 2 * s))
                      = algebraMap ℝ D (p ^ 2) + algebraMap ℝ D (q ^ 2 * s) +
                          ((p * q) • x + (p * q) • x) := by abel
                    _ = algebraMap ℝ D (p ^ 2) + algebraMap ℝ D (q ^ 2 * s) +
                          (2 * p * q) • x := by rw [h2]
        rw [hyt] at hysq
        by_cases hpq : 2 * p * q = 0
        · rw [hpq, zero_smul, add_zero] at hysq
          have heq : t = p ^ 2 + q ^ 2 * s := algebraMap_real_injective hysq
          have hp0 : p = 0 := by
            rcases mul_eq_zero.mp hpq with h2p | hq
            · linarith
            · rw [hq] at heq; nlinarith [sq_nonneg p]
          exact neg_eq_zero.mp ((div_eq_zero_iff.mp hp0).resolve_right hc)
        · have hxreal : x = algebraMap ℝ D ((t - (p ^ 2 + q ^ 2 * s)) / (2 * p * q)) := by
            have h1 : (2 * p * q) • x = algebraMap ℝ D (t - (p ^ 2 + q ^ 2 * s)) := by
              rw [map_sub]; exact eq_sub_of_add_eq' hysq.symm
            calc x = (2 * p * q)⁻¹ • ((2 * p * q) • x) := by rw [inv_smul_smul₀ hpq]
              _ = (2 * p * q)⁻¹ • algebraMap ℝ D (t - (p ^ 2 + q ^ 2 * s)) := by rw [h1]
              _ = algebraMap ℝ D ((t - (p ^ 2 + q ^ 2 * s)) / (2 * p * q)) := by
                  rw [Algebra.smul_def, ← map_mul, div_eq_inv_mul]
          have hx0 : x = 0 := pure_eq_zero_of_eq_algebraMap hs hxs hxreal
          rw [hx0, smul_zero, add_zero] at hyexpr
          have hy0 : y = 0 := pure_eq_zero_of_eq_algebraMap ht hyt hyexpr
          rw [hy0] at hyexpr
          have hp0 : p = 0 := algebraMap_real_eq_zero hyexpr.symm
          exact neg_eq_zero.mp ((div_eq_zero_iff.mp hp0).resolve_right hc)
      subst ha0
      have hyx : y = (-b / c) • x := by simpa using hyexpr
      have hxy : x + y = (1 + -b / c) • x := by rw [hyx, add_smul, one_smul]
      rw [hxy]
      exact pure_smul ⟨s, hs, hxs⟩ (1 + -b / c)
  · obtain ⟨β, α, hplus⟩ := exists_quadratic_real (x + y)
    obtain ⟨δ, γ, hminus⟩ := exists_quadratic_real (x - y)
    have hsum : algebraMap ℝ D (2 * s + 2 * t + α + γ) +
        (β + δ) • x + (β - δ) • y = 0 := by
      have hp' : (x + y) ^ 2 + β • x + β • y + algebraMap ℝ D α = 0 := by
        rw [smul_add] at hplus; convert hplus using 1; abel
      have hm' : (x - y) ^ 2 + δ • x - δ • y + algebraMap ℝ D γ = 0 := by
        rw [smul_sub] at hminus; convert hminus using 1; abel
      have hpar : (x + y) ^ 2 + (x - y) ^ 2 = algebraMap ℝ D (2 * s + 2 * t) := by
        have hsq : (x + y) ^ 2 + (x - y) ^ 2 = x ^ 2 + x ^ 2 + (y ^ 2 + y ^ 2) := by
          simp only [sq]
          noncomm_ring
        rw [hsq, hxs, hyt, ← map_add, ← map_add, ← map_add]
        congr 1; ring
      have hcomb : ((x + y) ^ 2 + β • x + β • y + algebraMap ℝ D α) +
          ((x - y) ^ 2 + δ • x - δ • y + algebraMap ℝ D γ) = 0 := by
        rw [hp', hm', add_zero]
      have hrw : ((x + y) ^ 2 + β • x + β • y + algebraMap ℝ D α) +
          ((x - y) ^ 2 + δ • x - δ • y + algebraMap ℝ D γ) =
          algebraMap ℝ D (2 * s + 2 * t + α + γ) + (β + δ) • x + (β - δ) • y := by
        rw [add_smul, sub_smul, map_add, map_add, ← hpar]
        abel
      rw [← hrw]
      exact hcomb
    have hzero : 2 * s + 2 * t + α + γ = 0 ∧ β + δ = 0 ∧ β - δ = 0 := by
      by_contra h
      push Not at h
      apply hdep
      refine ⟨2 * s + 2 * t + α + γ, β + δ, β - δ, ?_, hsum⟩
      by_cases h1 : 2 * s + 2 * t + α + γ = 0
      · by_cases h2 : β + δ = 0
        · exact Or.inr (Or.inr (h h1 h2))
        · exact Or.inr (Or.inl h2)
      · exact Or.inl h1
    have hβ : β = 0 := by linarith
    rw [hβ, zero_smul, add_zero] at hplus
    have hsq : (x + y) ^ 2 = algebraMap ℝ D (-α) := by
      rw [map_neg]; exact eq_neg_of_add_eq_zero_left hplus
    refine ⟨-α, ?_, hsq⟩
    by_contra hpos
    push Not at hpos
    rcases (sq_eq_algebraMap_pos_iff hpos.le).mp hsq with h1 | h1
    · apply hdep
      refine ⟨-Real.sqrt (-α), 1, 1, Or.inr (Or.inl one_ne_zero), ?_⟩
      rw [one_smul, one_smul, map_neg, add_assoc, h1, neg_add_cancel]
    · apply hdep
      refine ⟨Real.sqrt (-α), 1, 1, Or.inr (Or.inl one_ne_zero), ?_⟩
      rw [one_smul, one_smul, add_assoc, h1, map_neg, add_neg_cancel]

end FrobeniusRealHelpers

section FrobeniusReal

/-- The $\mathbb{R}$-subspace of pure imaginary elements of a finite-dimensional real division
algebra $D$:
$$V = \{x \in D \mid \exists r \le 0,\, x^2 = r \cdot 1\}.$$ -/
def pureImagSubmodule (D : Type*) [DivisionRing D] [Algebra ℝ D] [FiniteDimensional ℝ D] :
    Submodule ℝ D where
  carrier := {x : D | ∃ r : ℝ, r ≤ 0 ∧ x ^ 2 = algebraMap ℝ D r}
  add_mem' := by intro _ _ hx hy; exact pure_add hx hy
  zero_mem' := ⟨0, le_rfl, by simp⟩
  smul_mem' := by intro c _ hx; exact pure_smul hx c

/-- Definitional unfolding of `DivisionRing.pureImagSubmodule`. -/
lemma pureImagSubmodule_def {D : Type*} [DivisionRing D] [Algebra ℝ D] [FiniteDimensional ℝ D] :
    (pureImagSubmodule D : Set D) = {x : D | ∃ r : ℝ, r ≤ 0 ∧ x ^ 2 = algebraMap ℝ D r} :=
  rfl

/-- Membership criterion for `DivisionRing.pureImagSubmodule`. -/
@[simp, grind =]
lemma mem_pureImagSubmodule {D : Type*} [DivisionRing D] [Algebra ℝ D] [FiniteDimensional ℝ D]
    {x : D} :
    x ∈ pureImagSubmodule D ↔ ∃ r : ℝ, r ≤ 0 ∧ x ^ 2 = algebraMap ℝ D r :=
  Iff.rfl

section PureInner

variable {D : Type*} [DivisionRing D] [Algebra ℝ D] [FiniteDimensional ℝ D]

private noncomputable def pureNegSq (v : pureImagSubmodule D) : ℝ :=
  -(Classical.choose v.2)

private lemma pureNegSq_nonneg (v : pureImagSubmodule D) : 0 ≤ pureNegSq v :=
  neg_nonneg.mpr (Classical.choose_spec v.2).1

private lemma sq_eq_neg_pureNegSq (v : pureImagSubmodule D) :
    (v : D) ^ 2 = algebraMap ℝ D (-pureNegSq v) := by
  simpa [pureNegSq] using (Classical.choose_spec v.2).2

private lemma pureNegSq_pos_of_ne_zero {v : pureImagSubmodule D} (hv : v ≠ 0) :
    0 < pureNegSq v := by
  refine lt_of_le_of_ne (pureNegSq_nonneg v) fun h0 ↦ hv ?_
  have hsq : (v : D) ^ 2 = 0 := by rw [sq_eq_neg_pureNegSq, ← h0, neg_zero, map_zero]
  exact Subtype.ext (sq_eq_zero_iff.mp hsq)

private lemma exists_unit_pure_of_ne_zero {v : pureImagSubmodule D} (hv : v ≠ 0) :
    ∃ e : pureImagSubmodule D, (e : D) ^ 2 = -1 ∧ ∃ c : ℝ, c ≠ 0 ∧ v = c • e := by
  set n : ℝ := Real.sqrt (pureNegSq v)
  have hn_pos : 0 < n := Real.sqrt_pos.mpr (pureNegSq_pos_of_ne_zero hv)
  set e : pureImagSubmodule D := n⁻¹ • v
  refine ⟨e, ?_, n, hn_pos.ne', ?_⟩
  · change (n⁻¹ • (v : D)) ^ 2 = -1
    rw [sq, smul_mul_smul_comm, ← sq, ← sq, sq_eq_neg_pureNegSq, Algebra.smul_def, ← map_mul,
      inv_pow, Real.sq_sqrt (pureNegSq_nonneg v), mul_neg,
      inv_mul_cancel₀ (pureNegSq_pos_of_ne_zero hv).ne', map_neg, map_one]
  · simp [e, smul_smul, mul_inv_cancel₀ hn_pos.ne']

private noncomputable def pureInner (u v : pureImagSubmodule D) : ℝ :=
  (pureNegSq (u + v) - pureNegSq u - pureNegSq v) / 2

private lemma mul_add_mul_eq_pureInner (u v : pureImagSubmodule D) :
    (u : D) * (v : D) + (v : D) * (u : D) = algebraMap ℝ D (-2 * pureInner u v) := by
  have h1 : ((u + v : pureImagSubmodule D) : D) ^ 2 =
      (u : D) ^ 2 + ((u : D) * (v : D) + (v : D) * (u : D)) + (v : D) ^ 2 := by
    simp only [Submodule.coe_add, sq]
    noncomm_ring
  rw [sq_eq_neg_pureNegSq (u + v), sq_eq_neg_pureNegSq u, sq_eq_neg_pureNegSq v] at h1
  have h2 : (u : D) * (v : D) + (v : D) * (u : D) =
      algebraMap ℝ D (-pureNegSq (u + v)) - algebraMap ℝ D (-pureNegSq u) -
        algebraMap ℝ D (-pureNegSq v) := by
    rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq]
    calc (u : D) * (v : D) + (v : D) * (u : D) + algebraMap ℝ D (-pureNegSq v) +
            algebraMap ℝ D (-pureNegSq u)
        = algebraMap ℝ D (-pureNegSq u) + ((u : D) * (v : D) + (v : D) * (u : D)) +
            algebraMap ℝ D (-pureNegSq v) := by abel
      _ = algebraMap ℝ D (-pureNegSq (u + v)) := h1.symm
  rw [h2, ← map_sub, ← map_sub]
  congr 1
  simp only [pureInner]
  ring

private lemma pureInner_self (u : pureImagSubmodule D) : pureInner u u = pureNegSq u := by
  have h := mul_add_mul_eq_pureInner u u
  have hl : (u : D) * (u : D) + (u : D) * (u : D) = algebraMap ℝ D (-2 * pureNegSq u) := by
    rw [← sq, sq_eq_neg_pureNegSq, ← map_add]
    congr 1; ring
  rw [hl] at h
  linarith [algebraMap_real_injective h]

private lemma pureInner_comm (u v : pureImagSubmodule D) : pureInner u v = pureInner v u := by
  have h1 := mul_add_mul_eq_pureInner u v
  have h2 := mul_add_mul_eq_pureInner v u
  rw [add_comm] at h2
  linarith [algebraMap_real_injective (h1.symm.trans h2)]

private lemma pureInner_add_left (u₁ u₂ v : pureImagSubmodule D) :
    pureInner (u₁ + u₂) v = pureInner u₁ v + pureInner u₂ v := by
  have h := mul_add_mul_eq_pureInner (u₁ + u₂) v
  have h1 := mul_add_mul_eq_pureInner u₁ v
  have h2 := mul_add_mul_eq_pureInner u₂ v
  have hsum : ((u₁ + u₂ : pureImagSubmodule D) : D) * (v : D) +
      (v : D) * ((u₁ + u₂ : pureImagSubmodule D) : D) =
      algebraMap ℝ D (-2 * (pureInner u₁ v + pureInner u₂ v)) := by
    calc ((u₁ + u₂ : pureImagSubmodule D) : D) * (v : D) +
          (v : D) * ((u₁ + u₂ : pureImagSubmodule D) : D)
        = ((u₁ : D) * (v : D) + (v : D) * (u₁ : D)) +
          ((u₂ : D) * (v : D) + (v : D) * (u₂ : D)) := by
            simp only [Submodule.coe_add, add_mul, mul_add]; abel
      _ = algebraMap ℝ D (-2 * pureInner u₁ v) + algebraMap ℝ D (-2 * pureInner u₂ v) := by
            rw [h1, h2]
      _ = algebraMap ℝ D (-2 * (pureInner u₁ v + pureInner u₂ v)) := by
            rw [← map_add]; congr 1; ring
  linarith [algebraMap_real_injective (h.symm.trans hsum)]

private lemma pureInner_smul_left (c : ℝ) (u v : pureImagSubmodule D) :
    pureInner (c • u) v = c * pureInner u v := by
  have h := mul_add_mul_eq_pureInner (c • u) v
  have hu := mul_add_mul_eq_pureInner u v
  have hsm : ((c • u : pureImagSubmodule D) : D) * (v : D) +
      (v : D) * ((c • u : pureImagSubmodule D) : D) =
      algebraMap ℝ D (-2 * (c * pureInner u v)) := by
    calc ((c • u : pureImagSubmodule D) : D) * (v : D) +
          (v : D) * ((c • u : pureImagSubmodule D) : D)
        = c • ((u : D) * (v : D) + (v : D) * (u : D)) := by
            simp only [Submodule.coe_smul, smul_mul_assoc, mul_smul_comm, smul_add]
      _ = c • algebraMap ℝ D (-2 * pureInner u v) := by rw [hu]
      _ = algebraMap ℝ D (-2 * (c * pureInner u v)) := by
            rw [Algebra.smul_def, ← map_mul]; congr 1; ring
  linarith [algebraMap_real_injective (h.symm.trans hsm)]

private lemma pureInner_eq_zero_iff_anticomm (u v : pureImagSubmodule D) :
    pureInner u v = 0 ↔ (u : D) * (v : D) = -((v : D) * (u : D)) := by
  have h := mul_add_mul_eq_pureInner u v
  constructor
  · intro h0
    rw [h0, mul_zero, map_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  · intro hanti
    rw [hanti, neg_add_cancel] at h
    linarith [algebraMap_real_eq_zero h.symm]

private lemma mul_mem_pureImag_of_anticomm {i j : pureImagSubmodule D}
    (hi : (i : D) ^ 2 = -1) (hj : (j : D) ^ 2 = -1)
    (hij : (i : D) * (j : D) = -((j : D) * (i : D))) :
    (i : D) * (j : D) ∈ pureImagSubmodule D ∧ ((i : D) * (j : D)) ^ 2 = -1 := by
  have hksq : ((i : D) * (j : D)) ^ 2 = -1 := by
    calc ((i : D) * (j : D)) ^ 2
        = (i : D) * ((j : D) * (i : D)) * (j : D) := by simp only [sq, mul_assoc]
      _ = (i : D) * (-((i : D) * (j : D))) * (j : D) := by rw [← neg_eq_iff_eq_neg.mpr hij]
      _ = -(((i : D) ^ 2) * ((j : D) ^ 2)) := by simp only [sq, mul_neg, neg_mul, mul_assoc]
      _ = -((-1) * (-1)) := by rw [hi, hj]
      _ = -1 := by norm_num
  exact ⟨⟨-1, by norm_num, by simpa using hksq⟩, hksq⟩

private lemma pureInner_self_of_sq_eq_neg_one {e : pureImagSubmodule D} (he : (e : D) ^ 2 = -1) :
    pureInner e e = 1 := by
  rw [pureInner_self]
  have h := sq_eq_neg_pureNegSq e
  rw [he] at h
  have h' : algebraMap ℝ D (-1 : ℝ) = algebraMap ℝ D (-pureNegSq e) := by simpa using h
  linarith [algebraMap_real_injective h']

private lemma exists_orthogonal_unit {i w : pureImagSubmodule D} (hi : (i : D) ^ 2 = -1)
    (hw : ∀ c : ℝ, w ≠ c • i) :
    ∃ j : pureImagSubmodule D, (j : D) ^ 2 = -1 ∧ pureInner i j = 0 := by
  have hii : pureInner i i = 1 := pureInner_self_of_sq_eq_neg_one hi
  set w' : pureImagSubmodule D := w - pureInner w i • i
  have hw'ne : w' ≠ 0 := fun h0 ↦ hw (pureInner w i) (sub_eq_zero.mp h0)
  have horth : pureInner i w' = 0 := by
    rw [pureInner_comm]
    have hw'eq : w' = w + (-pureInner w i) • i := by simp only [w', sub_eq_add_neg, neg_smul]
    rw [hw'eq, pureInner_add_left, pureInner_smul_left, hii]
    ring
  obtain ⟨j, hj, c, hc, hcj⟩ := exists_unit_pure_of_ne_zero hw'ne
  refine ⟨j, hj, ?_⟩
  rw [hcj, pureInner_comm, pureInner_smul_left, pureInner_comm] at horth
  exact (mul_eq_zero.mp horth).resolve_left hc

private lemma algEquiv_real_of_pureImag_eq_bot (hbot : pureImagSubmodule D = ⊥) :
    Nonempty (D ≃ₐ[ℝ] ℝ) := by
  have hbij : Function.Bijective (Algebra.ofId ℝ D) := by
    refine ⟨algebraMap_real_injective, fun x ↦ ?_⟩
    obtain ⟨r, v, hv, rfl⟩ := exists_real_add_pure x
    have hv0 : v = 0 := by
      have hmem : v ∈ pureImagSubmodule D := hv
      rw [hbot, Submodule.mem_bot] at hmem
      exact hmem
    exact ⟨r, by simp [hv0]⟩
  exact ⟨(AlgEquiv.ofBijective (Algebra.ofId ℝ D) hbij).symm⟩

private lemma algEquiv_complex_of_pureImag_span {i : pureImagSubmodule D} (hi : (i : D) ^ 2 = -1)
    (hspan : ∀ w : pureImagSubmodule D, ∃ c : ℝ, w = c • i) :
    Nonempty (D ≃ₐ[ℝ] ℂ) := by
  have hi2 : (i : D) * (i : D) = -1 := by rwa [← sq]
  let f : ℂ →ₐ[ℝ] D := Complex.liftAux (i : D) hi2
  have hbij : Function.Bijective f := by
    refine ⟨RingHom.injective f.toRingHom, fun x ↦ ?_⟩
    obtain ⟨r, v, hv, rfl⟩ := exists_real_add_pure x
    obtain ⟨c, hc⟩ := hspan ⟨v, hv⟩
    refine ⟨⟨r, c⟩, ?_⟩
    change algebraMap ℝ D r + c • (i : D) = algebraMap ℝ D r + v
    have hvc : v = c • (i : D) := congrArg Subtype.val hc
    rw [hvc]
  exact ⟨(AlgEquiv.ofBijective f hbij).symm⟩

private lemma algEquiv_quaternion_of_two_units {i j : pureImagSubmodule D}
    (hi : (i : D) ^ 2 = -1) (hj : (j : D) ^ 2 = -1) (hij0 : pureInner i j = 0) :
    Nonempty (D ≃ₐ[ℝ] ℍ[ℝ]) := by
  have hij : (i : D) * (j : D) = -((j : D) * (i : D)) :=
    (pureInner_eq_zero_iff_anticomm i j).mp hij0
  obtain ⟨hk_mem, hk_sq⟩ := mul_mem_pureImag_of_anticomm hi hj hij
  set k : pureImagSubmodule D := ⟨(i : D) * (j : D), hk_mem⟩
  have hji : (j : D) * (i : D) = -((i : D) * (j : D)) := by rw [hij, neg_neg]
  have hik : (i : D) * (k : D) = -((k : D) * (i : D)) := by
    change (i : D) * ((i : D) * (j : D)) = -(((i : D) * (j : D)) * (i : D))
    calc (i : D) * ((i : D) * (j : D))
        = (i : D) ^ 2 * (j : D) := by rw [← mul_assoc, ← sq]
      _ = -(j : D) := by rw [hi, neg_one_mul]
      _ = -(-((i : D) ^ 2 * (j : D))) := by rw [hi, neg_one_mul, neg_neg]
      _ = -((i : D) * (-((i : D) * (j : D)))) := by rw [sq, mul_assoc, mul_neg]
      _ = -(((i : D) * (j : D)) * (i : D)) := by rw [← hji, ← mul_assoc]
  have hjk : (j : D) * (k : D) = -((k : D) * (j : D)) := by
    change (j : D) * ((i : D) * (j : D)) = -(((i : D) * (j : D)) * (j : D))
    rw [mul_assoc (i : D), ← sq, hj, mul_neg_one, neg_neg, ← mul_assoc, hji, neg_mul, mul_assoc,
      ← sq, hj, mul_neg_one, neg_neg]
  have hii : pureInner i i = 1 := pureInner_self_of_sq_eq_neg_one hi
  have hjj : pureInner j j = 1 := pureInner_self_of_sq_eq_neg_one hj
  have hkk : pureInner k k = 1 := pureInner_self_of_sq_eq_neg_one hk_sq
  have hik0 : pureInner i k = 0 := (pureInner_eq_zero_iff_anticomm i k).mpr hik
  have hjk0 : pureInner j k = 0 := (pureInner_eq_zero_iff_anticomm j k).mpr hjk
  have hspan : ∀ w : pureImagSubmodule D,
      w = pureInner w i • i + pureInner w j • j + pureInner w k • k := by
    intro w
    set u : pureImagSubmodule D :=
      w - pureInner w i • i - pureInner w j • j - pureInner w k • k
    have hueq : u = w + (-pureInner w i) • i + (-pureInner w j) • j + (-pureInner w k) • k := by
      simp only [u, sub_eq_add_neg, neg_smul]
    have hui : pureInner i u = 0 := by
      rw [pureInner_comm, hueq, pureInner_add_left, pureInner_add_left, pureInner_add_left,
        pureInner_smul_left, pureInner_smul_left, pureInner_smul_left,
        hii, pureInner_comm j i, hij0, pureInner_comm k i, hik0]
      ring
    have huj : pureInner j u = 0 := by
      rw [pureInner_comm, hueq, pureInner_add_left, pureInner_add_left, pureInner_add_left,
        pureInner_smul_left, pureInner_smul_left, pureInner_smul_left,
        hij0, hjj, pureInner_comm k j, hjk0]
      ring
    have huk : pureInner k u = 0 := by
      rw [pureInner_comm, hueq, pureInner_add_left, pureInner_add_left, pureInner_add_left,
        pureInner_smul_left, pureInner_smul_left, pureInner_smul_left,
        hik0, hjk0, hkk]
      ring
    have hu0 : u = 0 := by
      have hui' := (pureInner_eq_zero_iff_anticomm i u).mp hui
      have huj' := (pureInner_eq_zero_iff_anticomm j u).mp huj
      have huk' := (pureInner_eq_zero_iff_anticomm k u).mp huk
      have hcomm : (k : D) * (u : D) = (u : D) * (k : D) := by
        change ((i : D) * (j : D)) * (u : D) = (u : D) * ((i : D) * (j : D))
        calc ((i : D) * (j : D)) * (u : D)
            = (i : D) * ((j : D) * (u : D)) := by rw [mul_assoc]
          _ = (i : D) * (-((u : D) * (j : D))) := by rw [huj']
          _ = -(((i : D) * (u : D)) * (j : D)) := by rw [mul_neg, mul_assoc]
          _ = -((-((u : D) * (i : D))) * (j : D)) := by rw [hui']
          _ = (u : D) * ((i : D) * (j : D)) := by rw [neg_mul, neg_neg, mul_assoc]
      have hku0 : (k : D) * (u : D) = 0 := by
        have h2 : (k : D) * (u : D) + (k : D) * (u : D) = 0 := by
          calc (k : D) * (u : D) + (k : D) * (u : D)
              = -((u : D) * (k : D)) + (u : D) * (k : D) := by
                  conv_lhs => arg 1; rw [huk']
                  conv_lhs => arg 2; rw [hcomm]
            _ = 0 := neg_add_cancel _
        have h2' : (2 : ℝ) • ((k : D) * (u : D)) = 0 := by rw [two_smul]; exact h2
        exact (smul_eq_zero.mp h2').resolve_left two_ne_zero
      have hk_ne : (k : D) ≠ 0 := by
        intro h0
        have hksq' : (k : D) ^ 2 = -1 := hk_sq
        have : (-1 : D) = 0 := by rw [← hksq', h0]; simp
        exact neg_ne_zero.mpr one_ne_zero this
      exact Subtype.ext ((mul_eq_zero.mp hku0).resolve_left hk_ne)
    have hsub : w - (pureInner w i • i + pureInner w j • j + pureInner w k • k) = u := by
      simp only [u]; abel
    exact sub_eq_zero.mp (hsub.trans hu0)
  let B : QuaternionAlgebra.Basis D (-1 : ℝ) 0 (-1 : ℝ) :=
    { i := (i : D)
      j := (j : D)
      k := (k : D)
      i_mul_i := by rw [← sq, hi]; simp
      j_mul_j := by rw [← sq, hj]; simp
      i_mul_j := rfl
      j_mul_i := by
        change (j : D) * (i : D) = (0 : ℝ) • (j : D) - (i : D) * (j : D)
        rw [zero_smul, zero_sub, hij, neg_neg] }
  let f : ℍ[ℝ] →ₐ[ℝ] D := B.liftHom
  have hbij : Function.Bijective f := by
    refine ⟨RingHom.injective f.toRingHom, fun x ↦ ?_⟩
    obtain ⟨r, v, hv, rfl⟩ := exists_real_add_pure x
    set vm : pureImagSubmodule D := ⟨v, hv⟩
    have hv_span : (vm : D) = pureInner vm i • (i : D) + pureInner vm j • (j : D) +
        pureInner vm k • (k : D) := congrArg Subtype.val (hspan vm)
    refine ⟨⟨r, pureInner vm i, pureInner vm j, pureInner vm k⟩, ?_⟩
    change algebraMap ℝ D r + pureInner vm i • (i : D) +
      pureInner vm j • (j : D) + pureInner vm k • (k : D) = algebraMap ℝ D r + (vm : D)
    rw [hv_span]
    abel
  exact ⟨(AlgEquiv.ofBijective f hbij).symm⟩

end PureInner

/-- **Frobenius's theorem**: every finite-dimensional associative division algebra over
$\mathbb{R}$ is isomorphic as an $\mathbb{R}$-algebra to $\mathbb{R}$, $\mathbb{C}$, or the
Hamilton quaternions $\mathbb{H}[\mathbb{R}]$. -/
theorem exists_algEquiv_real_complex_or_quaternion (D : Type*) [DivisionRing D] [Algebra ℝ D]
    [FiniteDimensional ℝ D] :
    Nonempty (D ≃ₐ[ℝ] ℝ) ∨ Nonempty (D ≃ₐ[ℝ] ℂ) ∨ Nonempty (D ≃ₐ[ℝ] ℍ[ℝ]) := by
  by_cases hbot : pureImagSubmodule D = ⊥
  · exact Or.inl (algEquiv_real_of_pureImag_eq_bot hbot)
  · have hex : ∃ v : pureImagSubmodule D, v ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hbot
      ext x
      simp only [Submodule.mem_bot]
      exact ⟨fun hx ↦ congrArg Subtype.val (hall ⟨x, hx⟩), fun hx ↦ hx ▸ Submodule.zero_mem _⟩
    obtain ⟨v, hv⟩ := hex
    obtain ⟨i, hi, -, -, -⟩ := exists_unit_pure_of_ne_zero hv
    by_cases hspan : ∀ w : pureImagSubmodule D, ∃ c : ℝ, w = c • i
    · exact Or.inr (Or.inl (algEquiv_complex_of_pureImag_span hi hspan))
    · push Not at hspan
      obtain ⟨w, hw⟩ := hspan
      obtain ⟨j, hj, hij⟩ := exists_orthogonal_unit hi hw
      exact Or.inr (Or.inr (algEquiv_quaternion_of_two_units hi hj hij))

end FrobeniusReal

/-! ### Rigidity of positive involutions on $\mathbb{R}$, $\mathbb{C}$, and $\mathbb{H}[\mathbb{R}]$
-/

section InvolutionRigidity

/-- Any $\mathbb{R}$-linear ring involution on $\mathbb{R}$ is the identity. -/
theorem real_involution_eq_id (s : ℝ → ℝ) (h1 : s 1 = 1)
    (hsmul : ∀ r x : ℝ, s (r • x) = r • s x) (x : ℝ) : s x = x := by
  have h := hsmul x 1
  simpa [h1] using h

/-- Any $\mathbb{R}$-linear ring involution on $\mathbb{C}$ is either the identity or complex
conjugation. -/
theorem complex_involution_eq_id_or_conj (s : ℂ → ℂ) (h1 : s 1 = 1)
    (hmul : ∀ a b : ℂ, s (a * b) = s b * s a) (hadd : ∀ a b : ℂ, s (a + b) = s a + s b)
    (hsmul : ∀ (r : ℝ) (z : ℂ), s (r • z) = r • s z) :
    (∀ z : ℂ, s z = z) ∨ (∀ z : ℂ, s z = star z) := by
  have h0 : s 0 = 0 := by
    have h := hsmul 0 0
    simpa using h
  let f : ℂ →ₐ[ℝ] ℂ :=
    { toFun := s
      map_one' := h1
      map_mul' := fun x y ↦ by rw [hmul, mul_comm]
      map_zero' := h0
      map_add' := hadd
      commutes' := fun r ↦ by rw [Algebra.algebraMap_eq_smul_one, hsmul, h1] }
  rcases Complex.real_algHom_eq_id_or_conj f with hid | hconj
  · exact Or.inl fun z ↦ congrArg (fun g : ℂ →ₐ[ℝ] ℂ ↦ g z) hid
  · exact Or.inr fun z ↦ congrArg (fun g : ℂ →ₐ[ℝ] ℂ ↦ g z) hconj

/-- An $\mathbb{R}$-linear ring involution on $\mathbb{C}$ satisfying two-term positivity
($s(a) a + s(b) b = 0 \implies a = b = 0$) is necessarily complex conjugation. -/
theorem complex_involution_eq_conj_of_two_sum_eq_zero (s : ℂ → ℂ) (h1 : s 1 = 1)
    (hmul : ∀ a b : ℂ, s (a * b) = s b * s a) (hadd : ∀ a b : ℂ, s (a + b) = s a + s b)
    (hsmul : ∀ (r : ℝ) (z : ℂ), s (r • z) = r • s z)
    (hpos : ∀ a b : ℂ, s a * a + s b * b = 0 → a = 0 ∧ b = 0) (z : ℂ) : s z = star z := by
  rcases complex_involution_eq_id_or_conj s h1 hmul hadd hsmul with hid | hconj
  · exfalso
    have h := hpos 1 Complex.I (by rw [hid 1, hid Complex.I, mul_one, Complex.I_mul_I,
      add_neg_cancel])
    exact one_ne_zero h.1
  · exact hconj z

/-- Helper: given a pure quaternion `u`, there exists a unit pure quaternion `v`
anticommuting with `u`. -/
private lemma exists_pure_anticomm_unit_quaternion {u : ℍ[ℝ]} (hure : u.re = 0) :
    ∃ v : ℍ[ℝ], star v = -v ∧ v * v = -1 ∧ u * v = -(v * u) := by
  by_cases hI : u.imI = 0
  · refine ⟨⟨0, 1, 0, 0⟩, by ext <;> simp, by ext <;> simp, ?_⟩
    ext <;> simp [hure, hI]
  · set w : ℍ[ℝ] := ⟨0, u.imJ, -u.imI, 0⟩
    have hw_norm : u.imJ ^ 2 + u.imI ^ 2 > 0 := by positivity
    set n : ℝ := Real.sqrt (u.imJ ^ 2 + u.imI ^ 2)
    have hn_pos : 0 < n := Real.sqrt_pos.mpr hw_norm
    refine ⟨n⁻¹ • w, ?_, ?_, ?_⟩
    · ext <;> simp [w]
    · ext
      · simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
          QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, QuaternionAlgebra.re_neg,
          QuaternionAlgebra.re_one, w, smul_eq_mul, mul_zero, zero_mul, sub_zero, mul_neg,
          neg_mul, neg_neg]
        have hn2 : n ^ 2 = u.imJ ^ 2 + u.imI ^ 2 := Real.sq_sqrt hw_norm.le
        field_simp [hn_pos.ne']
        nlinarith [hn2]
      · simp [w]
      · simp [w]
      · simp [w]; ring
    · ext <;> simp [w, hure] <;> ring

/-- An $\mathbb{R}$-linear ring involution on $\mathbb{H}[\mathbb{R}]$ satisfying two-term
positivity ($s(a) a + s(b) b = 0 \implies a = b = 0$) is necessarily standard quaternion
conjugation. -/
theorem quaternion_involution_eq_star_of_two_sum_eq_zero (s : ℍ[ℝ] → ℍ[ℝ])
    (hinv : Function.Involutive s) (h1 : s 1 = 1)
    (hmul : ∀ a b : ℍ[ℝ], s (a * b) = s b * s a) (hadd : ∀ a b : ℍ[ℝ], s (a + b) = s a + s b)
    (hsmul : ∀ (r : ℝ) (q : ℍ[ℝ]), s (r • q) = r • s q)
    (hpos : ∀ a b : ℍ[ℝ], s a * a + s b * b = 0 → a = 0 ∧ b = 0) (x : ℍ[ℝ]) :
    s x = star x := by
  let φ : ℍ[ℝ] ≃ₐ[ℝ] ℍ[ℝ] :=
    { toFun := fun q ↦ s (star q)
      invFun := fun q ↦ star (s q)
      left_inv := fun q ↦ by simp only [hinv _, star_star]
      right_inv := fun q ↦ by simp only [star_star, hinv _]
      map_mul' := fun a b ↦ by simp only [star_mul, hmul]
      map_add' := fun a b ↦ by simp only [star_add, hadd]
      commutes' := fun r ↦ by
        simp only [Algebra.algebraMap_eq_smul_one, star_smul, star_trivial, star_one, hsmul, h1] }
  obtain ⟨u, hu⟩ := TauCeti.exists_unit_conj_of_algEquiv ℝ φ
  have hs_eq : ∀ q : ℍ[ℝ], s q = (u : ℍ[ℝ]) * star q * (↑u⁻¹ : ℍ[ℝ]) := fun q ↦ by
    have hq := hu (star q)
    simpa [φ] using hq
  have hcent : (star (u : ℍ[ℝ]) * (↑u⁻¹ : ℍ[ℝ])) ∈ Subalgebra.center ℝ ℍ[ℝ] := by
    rw [Subalgebra.mem_center_iff]
    intro y
    have hss : s (s y) = y := hinv y
    rw [hs_eq, hs_eq, star_mul, star_mul, star_star] at hss
    have hinv_u : star (↑u⁻¹ : ℍ[ℝ]) = (star (u : ℍ[ℝ]))⁻¹ := by
      have hm : star (u : ℍ[ℝ]) * star (↑u⁻¹ : ℍ[ℝ]) = 1 := by
        rw [← star_mul, Units.inv_mul, star_one]
      exact eq_inv_of_mul_eq_one_right hm
    have hsu_ne : star (u : ℍ[ℝ]) ≠ 0 := fun h0 ↦ by
      have hu0 : (u : ℍ[ℝ]) = 0 := by
        calc (u : ℍ[ℝ]) = star (star (u : ℍ[ℝ])) := (star_star _).symm
          _ = star (0 : ℍ[ℝ]) := by rw [h0]
          _ = 0 := star_zero _
      exact u.ne_zero hu0
    have h1' : (u : ℍ[ℝ]) * (star (↑u⁻¹ : ℍ[ℝ]) * y * star (u : ℍ[ℝ])) = y * (u : ℍ[ℝ]) := by
      calc (u : ℍ[ℝ]) * (star (↑u⁻¹ : ℍ[ℝ]) * y * star (u : ℍ[ℝ]))
          = (u : ℍ[ℝ]) * (star (↑u⁻¹ : ℍ[ℝ]) * (y * star (u : ℍ[ℝ]))) *
              ((↑u⁻¹ : ℍ[ℝ]) * (u : ℍ[ℝ])) := by rw [Units.inv_mul, mul_one, mul_assoc]
        _ = y * (u : ℍ[ℝ]) := by rw [← mul_assoc, hss]
    have h2 : (star (u : ℍ[ℝ]))⁻¹ * y * star (u : ℍ[ℝ]) =
        (↑u⁻¹ : ℍ[ℝ]) * (y * (u : ℍ[ℝ])) := by
      calc (star (u : ℍ[ℝ]))⁻¹ * y * star (u : ℍ[ℝ])
          = (↑u⁻¹ : ℍ[ℝ]) * (u : ℍ[ℝ]) * (star (↑u⁻¹ : ℍ[ℝ]) * y * star (u : ℍ[ℝ])) := by
              rw [Units.inv_mul, one_mul, hinv_u]
        _ = (↑u⁻¹ : ℍ[ℝ]) * (y * (u : ℍ[ℝ])) := by rw [mul_assoc, h1']
    have h3 : y * star (u : ℍ[ℝ]) = star (u : ℍ[ℝ]) * ((↑u⁻¹ : ℍ[ℝ]) * (y * (u : ℍ[ℝ]))) := by
      calc y * star (u : ℍ[ℝ])
          = star (u : ℍ[ℝ]) * ((star (u : ℍ[ℝ]))⁻¹ * y * star (u : ℍ[ℝ])) := by
              simp only [← mul_assoc, mul_inv_cancel₀ hsu_ne, one_mul]
        _ = star (u : ℍ[ℝ]) * ((↑u⁻¹ : ℍ[ℝ]) * (y * (u : ℍ[ℝ]))) := by rw [h2]
    calc y * (star (u : ℍ[ℝ]) * (↑u⁻¹ : ℍ[ℝ]))
        = y * star (u : ℍ[ℝ]) * (↑u⁻¹ : ℍ[ℝ]) := by rw [mul_assoc]
      _ = star (u : ℍ[ℝ]) * ((↑u⁻¹ : ℍ[ℝ]) * (y * (u : ℍ[ℝ]))) * (↑u⁻¹ : ℍ[ℝ]) := by rw [h3]
      _ = star (u : ℍ[ℝ]) * (↑u⁻¹ : ℍ[ℝ]) * y * ((u : ℍ[ℝ]) * (↑u⁻¹ : ℍ[ℝ])) := by
            simp only [mul_assoc]
      _ = star (u : ℍ[ℝ]) * (↑u⁻¹ : ℍ[ℝ]) * y := by rw [Units.mul_inv, mul_one]
  rw [TauCeti.Quaternion.center_eq_bot (by intro a b (h : 2 * a = 2 * b); linarith),
    Algebra.mem_bot] at hcent
  obtain ⟨c, hc⟩ := hcent
  have hstar_u : star (u : ℍ[ℝ]) = c • (u : ℍ[ℝ]) := by
    calc star (u : ℍ[ℝ])
        = (star (u : ℍ[ℝ]) * (↑u⁻¹ : ℍ[ℝ])) * (u : ℍ[ℝ]) := by
            rw [mul_assoc, Units.inv_mul, mul_one]
      _ = algebraMap ℝ ℍ[ℝ] c * (u : ℍ[ℝ]) := by rw [hc]
      _ = c • (u : ℍ[ℝ]) := by rw [Algebra.smul_def]
  have hc2 : c ^ 2 = 1 := by
    have hu_eq : (u : ℍ[ℝ]) = (c ^ 2) • (u : ℍ[ℝ]) := by
      calc (u : ℍ[ℝ]) = star (star (u : ℍ[ℝ])) := (star_star (u : ℍ[ℝ])).symm
        _ = star (c • (u : ℍ[ℝ])) := by rw [hstar_u]
        _ = c • star (u : ℍ[ℝ]) := by rw [star_smul, star_trivial]
        _ = c • (c • (u : ℍ[ℝ])) := by rw [hstar_u]
        _ = (c ^ 2) • (u : ℍ[ℝ]) := by rw [smul_smul, sq]
    have hdiff : (c ^ 2 - 1) • (u : ℍ[ℝ]) = 0 := by
      rw [sub_smul, one_smul, ← hu_eq, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right u.ne_zero)
  rcases sq_eq_one_iff.mp hc2 with rfl | rfl
  · rw [one_smul] at hstar_u
    have him0 : (u : ℍ[ℝ]).im = 0 := by
      have hre : (star (u : ℍ[ℝ])).im = (u : ℍ[ℝ]).im := congrArg QuaternionAlgebra.im hstar_u
      rw [Quaternion.im_star] at hre
      have h2 : (2 : ℝ) • (u : ℍ[ℝ]).im = 0 := by
        rw [two_smul]
        calc (u : ℍ[ℝ]).im + (u : ℍ[ℝ]).im = -(u : ℍ[ℝ]).im + (u : ℍ[ℝ]).im := by rw [hre]
          _ = 0 := neg_add_cancel _
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    have hcomm : (u : ℍ[ℝ]) * star x = star x * (u : ℍ[ℝ]) :=
      (TauCeti.Quaternion.forall_mul_comm_iff_im_eq_zero
        (by intro a b (h : 2 * a = 2 * b); linarith)).mpr him0 (star x)
    rw [hs_eq, hcomm, mul_assoc, Units.mul_inv, mul_one]
  · exfalso
    rw [neg_one_smul] at hstar_u
    have hure : (u : ℍ[ℝ]).re = 0 := by
      have hre : (star (u : ℍ[ℝ])).re = (-(u : ℍ[ℝ])).re := congrArg QuaternionAlgebra.re hstar_u
      simp only [QuaternionAlgebra.re_star, QuaternionAlgebra.re_neg] at hre
      linarith
    obtain ⟨v, hv_star, hv_sq, huv⟩ := exists_pure_anticomm_unit_quaternion hure
    have hsv : s v = v := by
      rw [hs_eq, hv_star, mul_neg, huv, neg_neg, mul_assoc, Units.mul_inv, mul_one]
    have hbad := hpos 1 v (by rw [h1, hsv, mul_one, hv_sq, add_neg_cancel])
    exact one_ne_zero hbad.1

/-- Transport two-term positivity of `star` across an `ℝ`-algebra equivalence. -/
private lemma transport_two_sum_eq_zero {D E : Type*} [Ring D] [Algebra ℝ D] [StarRing D]
    [Ring E] [Algebra ℝ E] (e : D ≃ₐ[ℝ] E)
    (hpos : ∀ a b : D, star a * a + star b * b = 0 → a = 0 ∧ b = 0) :
    ∀ a b : E, e (star (e.symm a)) * a + e (star (e.symm b)) * b = 0 → a = 0 ∧ b = 0 := by
  intro a b hab
  have hab' : star (e.symm a) * e.symm a + star (e.symm b) * e.symm b = 0 := by
    apply e.injective
    simpa using hab
  obtain ⟨ha, hb⟩ := hpos (e.symm a) (e.symm b) hab'
  exact ⟨e.symm.injective (by simpa using ha), e.symm.injective (by simpa using hb)⟩

/-- **Classification of finite-dimensional real division $\star$-algebras with two-term positive
involution**: every finite-dimensional associative division algebra $D$ over $\mathbb{R}$ equipped
with an $\mathbb{R}$-linear ring involution $\star$ satisfying
$a^* a + b^* b = 0 \implies a = b = 0$ is $\star$-isomorphic as an $\mathbb{R}$-$\star$-algebra
to $\mathbb{R}$, $\mathbb{C}$, or $\mathbb{H}[\mathbb{R}]$ with their standard involutions. -/
theorem exists_starAlgEquiv_real_complex_or_quaternion (D : Type*) [DivisionRing D] [Algebra ℝ D]
    [FiniteDimensional ℝ D] [StarRing D] [StarModule ℝ D]
    (hpos : ∀ a b : D, star a * a + star b * b = 0 → a = 0 ∧ b = 0) :
    Nonempty (D ≃⋆ₐ[ℝ] ℝ) ∨ Nonempty (D ≃⋆ₐ[ℝ] ℂ) ∨ Nonempty (D ≃⋆ₐ[ℝ] ℍ[ℝ]) := by
  rcases exists_algEquiv_real_complex_or_quaternion D with hR | hC | hH
  · obtain ⟨e⟩ := hR
    refine Or.inl ⟨{ e with
      map_smul' := fun r x ↦ map_smul e r x
      map_star' := fun x ↦ ?_ }⟩
    have hsm : ∀ (r a : ℝ), e (star (e.symm (r • a))) = r • e (star (e.symm a)) := fun r a ↦ by
      rw [map_smul, star_smul, star_trivial, map_smul]
    have h := real_involution_eq_id (fun r ↦ e (star (e.symm r))) (by simp) hsm (e x)
    simpa [star_trivial] using h
  · obtain ⟨e⟩ := hC
    refine Or.inr (Or.inl ⟨{ e with
      map_smul' := fun r x ↦ map_smul e r x
      map_star' := fun x ↦ ?_ }⟩)
    have hsm : ∀ (r : ℝ) (z : ℂ), e (star (e.symm (r • z))) = r • e (star (e.symm z)) :=
      fun r z ↦ by rw [map_smul, star_smul, star_trivial, map_smul]
    have h := complex_involution_eq_conj_of_two_sum_eq_zero (fun z ↦ e (star (e.symm z)))
      (by simp) (fun a b ↦ by simp [star_mul]) (fun a b ↦ by simp [star_add])
      hsm (transport_two_sum_eq_zero e hpos) (e x)
    simpa using h
  · obtain ⟨e⟩ := hH
    refine Or.inr (Or.inr ⟨{ e with
      map_smul' := fun r x ↦ map_smul e r x
      map_star' := fun x ↦ ?_ }⟩)
    have hsm : ∀ (r : ℝ) (q : ℍ[ℝ]), e (star (e.symm (r • q))) = r • e (star (e.symm q)) :=
      fun r q ↦ by rw [map_smul, star_smul, star_trivial, map_smul]
    have h := quaternion_involution_eq_star_of_two_sum_eq_zero (fun q ↦ e (star (e.symm q)))
      (fun q ↦ by simp) (by simp) (fun a b ↦ by simp [star_mul]) (fun a b ↦ by simp [star_add])
      hsm (transport_two_sum_eq_zero e hpos) (e x)
    simpa using h

end InvolutionRigidity

/-! ### Positive and negative witnesses -/

section Witnesses

/-- Positive witness: $\mathbb{R}$ with its trivial involution satisfies two-term positivity. -/
theorem real_two_sum_eq_zero (a b : ℝ) (h : star a * a + star b * b = 0) : a = 0 ∧ b = 0 := by
  simp only [star_trivial] at h
  exact ⟨by nlinarith [sq_nonneg a, sq_nonneg b], by nlinarith [sq_nonneg a, sq_nonneg b]⟩

/-- Positive witness: $\mathbb{C}$ with complex conjugation satisfies two-term positivity. -/
theorem complex_two_sum_eq_zero (a b : ℂ) (h : star a * a + star b * b = 0) : a = 0 ∧ b = 0 := by
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    neg_mul, sub_neg_eq_add, Complex.zero_re] at hre
  have h0 : 0 ≤ a.re ^ 2 ∧ 0 ≤ a.im ^ 2 ∧ 0 ≤ b.re ^ 2 ∧ 0 ≤ b.im ^ 2 :=
    ⟨sq_nonneg _, sq_nonneg _, sq_nonneg _, sq_nonneg _⟩
  refine ⟨Complex.ext ?_ ?_, Complex.ext ?_ ?_⟩ <;>
    simp only [Complex.zero_re, Complex.zero_im] <;> nlinarith

/-- Positive witness: $\mathbb{H}[\mathbb{R}]$ with quaternion conjugation satisfies two-term
positivity. -/
theorem quaternion_two_sum_eq_zero (a b : ℍ[ℝ]) (h : star a * a + star b * b = 0) :
    a = 0 ∧ b = 0 := by
  have hre := congrArg QuaternionAlgebra.re h
  simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star,
    QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star,
    QuaternionAlgebra.re_zero, neg_mul, sub_neg_eq_add] at hre
  have hsum : (a.re ^ 2 + a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2) +
      (b.re ^ 2 + b.imI ^ 2 + b.imJ ^ 2 + b.imK ^ 2) = 0 := by linarith
  have ha : a = 0 := by
    ext <;> simp <;>
      nlinarith [sq_nonneg a.re, sq_nonneg a.imI, sq_nonneg a.imJ, sq_nonneg a.imK,
        sq_nonneg b.re, sq_nonneg b.imI, sq_nonneg b.imJ, sq_nonneg b.imK]
  have hb : b = 0 := by
    ext <;> simp <;>
      nlinarith [sq_nonneg a.re, sq_nonneg a.imI, sq_nonneg a.imJ, sq_nonneg a.imK,
        sq_nonneg b.re, sq_nonneg b.imI, sq_nonneg b.imJ, sq_nonneg b.imK]
  exact ⟨ha, hb⟩

/-- Negative witness: $\mathbb{C}$ equipped with the trivial ($\mathrm{id}$) $\mathbb{R}$-linear
involution fails two-term positivity, since $\mathrm{id}(1)\cdot 1 + \mathrm{id}(i)\cdot i = 0$.
-/
theorem exists_not_two_sum_eq_zero_complex_id :
    ∃ s : ℂ → ℂ, Function.Involutive s ∧ s 1 = 1 ∧
      (∀ a b : ℂ, s (a * b) = s b * s a) ∧ (∀ a b : ℂ, s (a + b) = s a + s b) ∧
      (∀ (r : ℝ) (z : ℂ), s (r • z) = r • s z) ∧
      ¬ (∀ a b : ℂ, s a * a + s b * b = 0 → a = 0 ∧ b = 0) := by
  refine ⟨id, fun _ ↦ rfl, rfl, fun a b ↦ mul_comm a b, fun _ _ ↦ rfl, fun _ _ ↦ rfl, ?_⟩
  intro hpos
  have h := hpos 1 Complex.I (by simp)
  exact one_ne_zero h.1

end Witnesses

end DivisionRing
