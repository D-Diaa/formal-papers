/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Groebner.MinimalBasis

/-!
# Minimal Univariate Generators in Gröbner Bases

For any monomial order `m` on `MvPolynomial σ R` over a commutative ring `R`, if `G` is a Gröbner
basis of an ideal `I` and `g₀` achieves a lower bound on the `x₀`-degree among nonzero basis
elements whose leading-exponent support lies in `{x₀}`, then every nonzero univariate polynomial
`p : R[X]` with `p(X x₀) ∈ I` satisfies `(m.degree g₀) x₀ ≤ p.natDegree`.

## Main results

- `MonomialOrder.natDegree_le_of_aeval_X_mem`: lower bound on `p.natDegree` for nonzero univariate
  polynomials `p : R[X]` satisfying `p(X x₀) ∈ I`.
- `MonomialOrder.eq_zero_of_aeval_X_mem_of_natDegree_lt`: vanishing of univariate polynomials in
  `I` of degree strictly below the minimal univariate Gröbner basis degree.

## References

- [T. Becker and V. Weispfenning, *Gröbner Bases*][Becker-Weispfenning1993] (1993),
  Springer New York, doi:10.1007/978-1-4612-0913-3, ISBN 978-1-4612-6944-1.
- [D. A. Cox, J. Little, and D. O'Shea, *Ideals, Varieties, and Algorithms*][coxlittleoshea1997]
  (1997), 2nd ed., Springer, doi:10.1007/978-1-4757-2693-0, ISBN 978-0-387-94680-1.

## Tags

monomial order, Gröbner basis, elimination, univariate polynomial
-/

public section

namespace MonomialOrder

open MvPolynomial Polynomial

section MinimalUnivariate

variable {σ R : Type*} [CommRing R] {m : MonomialOrder σ}

/-- **Minimal univariate degree in a Gröbner basis**: if `G` is a Gröbner basis of `I` and
`g₀ : MvPolynomial σ R` satisfies `(m.degree g₀) x₀ ≤ (m.degree g) x₀` for every nonzero member
`g ∈ G` whose leading exponent is supported in `{x₀}`, then every nonzero univariate polynomial
`p : R[X]` whose evaluation at `X x₀` lies in `I` has `(m.degree g₀) x₀ ≤ p.natDegree`. -/
theorem natDegree_le_of_aeval_X_mem
    {G : Set (MvPolynomial σ R)} {I : Ideal (MvPolynomial σ R)}
    (hG : m.IsGroebnerBasis G I)
    {x₀ : σ} {g₀ : MvPolynomial σ R}
    (hmin : ∀ g ∈ G, g ≠ 0 → ↑(m.degree g).support ⊆ ({x₀} : Set σ) →
      (m.degree g₀) x₀ ≤ (m.degree g) x₀)
    {p : R[X]} (hp0 : p ≠ 0) (hpI : Polynomial.aeval (MvPolynomial.X x₀) p ∈ I) :
    (m.degree g₀) x₀ ≤ p.natDegree := by
  classical
  set f : MvPolynomial σ R := Polynomial.aeval (MvPolynomial.X x₀) p
  have hf_eq : f = ∑ i ∈ p.support, monomial (Finsupp.single x₀ i) (p.coeff i) := by
    simp only [f, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
      algebraMap_eq, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
  have hf_supp : ∀ c ∈ f.support, ∃ i ∈ p.support, c = Finsupp.single x₀ i := by
    intro c hc
    rw [hf_eq] at hc
    obtain ⟨i, hi, hci⟩ := Finset.mem_biUnion.mp (support_sum hc)
    exact ⟨i, hi, Finset.mem_singleton.mp (support_monomial_subset hci)⟩
  have hf0 : f ≠ 0 := by
    intro h0
    have hretract : MvPolynomial.aeval
        (fun y : σ ↦ if y = x₀ then (Polynomial.X : R[X]) else 0) f = p := by
      rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
      simp
    rw [h0, map_zero] at hretract
    exact hp0 hretract.symm
  obtain ⟨g, hgG, hg0, hgf⟩ := hG.exists_degree_le_degree hpI hf0
  obtain ⟨i, hi, hdegf⟩ := hf_supp (m.degree f) (m.degree_mem_support hf0)
  have hg_supp : ↑(m.degree g).support ⊆ ({x₀} : Set σ) := by
    intro y hy
    have hy' : y ∈ (m.degree f).support := Finsupp.support_mono hgf hy
    rw [hdegf] at hy'
    exact Set.mem_singleton_iff.mpr (Finset.mem_singleton.mp (Finsupp.support_single_subset hy'))
  calc
    (m.degree g₀) x₀ ≤ (m.degree g) x₀ := hmin g hgG hg0 hg_supp
    _ ≤ (m.degree f) x₀ := hgf x₀
    _ ≤ p.natDegree := by
      rw [hdegf, Finsupp.single_eq_same]
      exact Polynomial.le_natDegree_of_mem_supp i hi

/-- Vanishing of univariate polynomials in `I` below the minimal univariate Gröbner basis degree:
if `p(X x₀) ∈ I` and `p.natDegree < (m.degree g₀) x₀`, then `p = 0`. -/
theorem eq_zero_of_aeval_X_mem_of_natDegree_lt
    {G : Set (MvPolynomial σ R)} {I : Ideal (MvPolynomial σ R)}
    (hG : m.IsGroebnerBasis G I)
    {x₀ : σ} {g₀ : MvPolynomial σ R}
    (hmin : ∀ g ∈ G, g ≠ 0 → ↑(m.degree g).support ⊆ ({x₀} : Set σ) →
      (m.degree g₀) x₀ ≤ (m.degree g) x₀)
    {p : R[X]} (hpI : Polynomial.aeval (MvPolynomial.X x₀) p ∈ I)
    (hlt : p.natDegree < (m.degree g₀) x₀) :
    p = 0 := by
  by_contra hp0
  exact absurd (natDegree_le_of_aeval_X_mem hG hmin hp0 hpI) (not_le_of_gt hlt)

end MinimalUnivariate

end MonomialOrder
