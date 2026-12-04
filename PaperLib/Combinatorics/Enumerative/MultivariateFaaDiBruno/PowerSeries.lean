module

public import PaperLib.Combinatorics.Enumerative.MultivariateFaaDiBruno.MultiIndex
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.MvPowerSeries.Substitution

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.MvPowerSeries.Trunc
import Mathlib.Tactic

/-!
# Formal Power Series Multivariate Faà di Bruno Formula and Stirling Specialization

This module proves the characteristic-free multinomial and characteristic-zero derivative
multivariate Faà di Bruno formulas for substituted formal power series $(g \circ h)_\nu$ with
$h_i(0) = 0$, derives the univariate specialization to Stirling numbers of the second kind
$S(m, r)$, and introduces the elementary symmetric polynomial components $\sigma^k_R$.

## Main definitions

- `PaperLib.MvPowerSeries.tupleCoeff`, `PaperLib.MvPowerSeries.derivTupleCoeff`: tuple-indexed
  power-series coefficients and derivative-normalized coefficient tuples.
- `PaperLib.MvPolynomial.esymmComponent`: elementary symmetric polynomial components
  $\sigma^k_R = e_{k+1}$.

## Main results

- `PaperLib.MvPowerSeries.tupleCoeff_subst_eq_multinomial_sum`: characteristic-free multinomial
  Faà di Bruno formula over any commutative ring.
- `PaperLib.MvPowerSeries.tupleCoeff_subst_eq_faaDiBruno`: characteristic-zero derivative
  Faà di Bruno formula over any characteristic-zero field.
- `PaperLib.Fin.sum_faaPartitions_stirlingSecond`: univariate Stirling-number specialization
  $S(m, r)$.
- `PaperLib.MvPolynomial.esymmComponent_isSymmetric`,
  `PaperLib.MvPolynomial.coeff_esymmComponent`: symmetry and coefficient formula for
  elementary symmetric polynomial components.

## References

- G. M. Constantine and T. H. Savits (1996), *A Multivariate Faa di Bruno Formula with
  Applications*, Trans. Amer. Math. Soc. 348(2), 503--520, doi:10.1090/s0002-9947-96-01501-2.
- W. P. Johnson (2002), *The Curious History of Faà di Bruno's Formula*, Amer. Math. Monthly
  109(3), 217--234, doi:10.1080/00029890.2002.11919857.
- M. Hardy (2006), *Combinatorics of Partial Derivatives*, Electron. J. Combin. 13(1),
  doi:10.37236/1027.
- R. P. Stanley and S. Fomin (1999), *Enumerative Combinatorics*, Vol. 2, Cambridge University
  Press, doi:10.1017/cbo9780511609589.
- P. Flajolet and R. Sedgewick (2009), *Analytic Combinatorics*, Cambridge University Press,
  doi:10.1017/cbo9780511801655.
-/

public section

namespace PaperLib.MvPowerSeries

section FaaDiBruno

open _root_.MvPowerSeries PaperLib.Fin

variable {n : ℕ}

/-- Coefficient $f_\nu$ of $x^\nu$ in a multivariate formal power series
`f : MvPowerSeries (Fin n) R`, indexed directly by tuples `ν : Fin n → ℕ`. -/
@[expose] noncomputable def tupleCoeff {R : Type*} [Semiring R] (f : MvPowerSeries (Fin n) R)
    (ν : Fin n → ℕ) : R :=
  f.coeff (Finsupp.equivFunOnFinite.symm ν)

lemma tupleCoeff_def {R : Type*} [Semiring R] (f : MvPowerSeries (Fin n) R) (ν : Fin n → ℕ) :
    tupleCoeff f ν = f.coeff (Finsupp.equivFunOnFinite.symm ν) :=
  rfl

@[simp]
lemma tupleCoeff_zero_index {R : Type*} [Semiring R] (f : MvPowerSeries (Fin n) R) :
    tupleCoeff f (0 : Fin n → ℕ) = constantCoeff f := by
  have h0 : Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = 0 := by ext i; rfl
  rw [tupleCoeff_def, h0, coeff_zero_eq_constantCoeff]

lemma tupleCoeff_ext {R : Type*} [Semiring R] {f g : MvPowerSeries (Fin n) R}
    (h : ∀ ν : Fin n → ℕ, tupleCoeff f ν = tupleCoeff g ν) : f = g := by
  ext d
  simpa [tupleCoeff_def] using h (Finsupp.equivFunOnFinite d)

@[simp]
lemma tupleCoeff_add {R : Type*} [Semiring R] (f g : MvPowerSeries (Fin n) R) (ν : Fin n → ℕ) :
    tupleCoeff (f + g) ν = tupleCoeff f ν + tupleCoeff g ν := by
  simp [tupleCoeff_def]

@[simp]
lemma tupleCoeff_smul {R : Type*} [Semiring R] (c : R) (f : MvPowerSeries (Fin n) R)
    (ν : Fin n → ℕ) : tupleCoeff (c • f) ν = c * tupleCoeff f ν := by
  simp [tupleCoeff_def]

@[simp]
lemma tupleCoeff_monomial {R : Type*} [Semiring R] (μ ν : Fin n → ℕ) (c : R) :
    tupleCoeff (monomial (Finsupp.equivFunOnFinite.symm μ) c) ν = if ν = μ then c else 0 := by
  classical
  rw [tupleCoeff_def, coeff_monomial]
  by_cases h : ν = μ
  · subst h; simp
  · have hne : Finsupp.equivFunOnFinite.symm ν ≠ Finsupp.equivFunOnFinite.symm μ :=
      fun heq ↦ h (Finsupp.equivFunOnFinite.symm.injective heq)
    simp [h, hne]

/-- Derivative-normalized coefficient tuple $h_\nu = (\nu! \cdot (h^1)_\nu, \dots,
\nu! \cdot (h^n)_\nu)$ corresponding to writing $h^i(x) = \sum_\nu \frac{h^i_\nu}{\nu!} x^\nu$. -/
@[expose] noncomputable def derivTupleCoeff {R : Type*} [Semiring R]
    (h : Fin n → MvPowerSeries (Fin n) R) (l : Fin n → ℕ) : Fin n → R :=
  fun i ↦ (multiFactorial l : R) * tupleCoeff (h i) l

lemma derivTupleCoeff_def {R : Type*} [Semiring R] (h : Fin n → MvPowerSeries (Fin n) R)
    (l : Fin n → ℕ) :
    derivTupleCoeff h l = fun i ↦ (multiFactorial l : R) * tupleCoeff (h i) l :=
  rfl

@[simp]
lemma derivTupleCoeff_apply {R : Type*} [Semiring R] (h : Fin n → MvPowerSeries (Fin n) R)
    (l : Fin n → ℕ) (i : Fin n) :
    derivTupleCoeff h l i = (multiFactorial l : R) * tupleCoeff (h i) l :=
  rfl

private lemma finsupp_degree_eq_sum (μ : Fin n →₀ ℕ) :
    μ.degree = ∑ i : Fin n, μ i := by
  change (∑ i ∈ μ.support, μ i) = ∑ i : Fin n, μ i
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by simpa using hi

private lemma degree_symm_eq_multiDegree (ν : Fin n → ℕ) :
    (Finsupp.equivFunOnFinite.symm ν).degree = multiDegree ν := by
  rw [finsupp_degree_eq_sum, multiDegree_def]
  rfl

private lemma equivFunOnFinite_symm_eq_zero_iff {ν : Fin n → ℕ} :
    Finsupp.equivFunOnFinite.symm ν = 0 ↔ ν = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by subst h; ext i; rfl⟩
  simpa using congr_arg (fun f : Fin n →₀ ℕ ↦ f i) h

private lemma coeff_pow_eq_zero_of_constantCoeff_zero {R : Type*} [CommRing R]
    {φ : MvPowerSeries (Fin n) R} (hφ : constantCoeff φ = 0) :
    ∀ (e : ℕ) {μ : Fin n →₀ ℕ}, μ.degree < e → (φ ^ e).coeff μ = 0
  | 0, _, hμ => absurd hμ (Nat.not_lt_zero _)
  | e + 1, μ, hμ => by
    rw [pow_succ, coeff_mul]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab
    by_cases hb0 : ab.2 = 0
    · rw [hb0, coeff_zero_eq_constantCoeff, hφ, mul_zero]
    · obtain ⟨i, hi⟩ : ∃ i, ab.2 i ≠ 0 := by
        by_contra! hall
        exact hb0 (Finsupp.ext hall)
      have hbdeg : 1 ≤ ab.2.degree := by
        rw [finsupp_degree_eq_sum]
        exact le_trans (Nat.pos_of_ne_zero hi)
          (Finset.single_le_sum (f := fun j ↦ ab.2 j) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ i))
      have hadeg : ab.1.degree < e := by
        have hsum : ab.1.degree + ab.2.degree = μ.degree := by
          simp [finsupp_degree_eq_sum, ← hab, Finset.sum_add_distrib]
        omega
      rw [coeff_pow_eq_zero_of_constantCoeff_zero hφ e hadeg, zero_mul]

private lemma coeff_prod_pow_eq_zero_of_degree_lt {R : Type*} [CommRing R]
    {h : Fin n → MvPowerSeries (Fin n) R} (hh : ∀ i, constantCoeff (h i) = 0)
    (d : Fin n →₀ ℕ) {μ : Fin n →₀ ℕ} (hμ : μ.degree < d.degree) :
    (d.prod fun i e ↦ h i ^ e).coeff μ = 0 := by
  classical
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  suffices hfin : ∀ (s : Finset (Fin n)) {μ : Fin n →₀ ℕ},
      μ.degree < ∑ i ∈ s, d i → (∏ i ∈ s, h i ^ d i).coeff μ = 0 by
    rw [finsupp_degree_eq_sum d] at hμ
    exact hfin Finset.univ hμ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro μ hμ0
    simp only [Finset.sum_empty] at hμ0
    exact absurd hμ0 (Nat.not_lt_zero _)
  | @insert a s has ih =>
    intro μ hμs
    rw [Finset.sum_insert has] at hμs
    rw [Finset.prod_insert has, coeff_mul]
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    rw [Finset.mem_antidiagonal] at hpq
    have hdeg : pq.1.degree + pq.2.degree = μ.degree := by
      simp [finsupp_degree_eq_sum, ← hpq, Finset.sum_add_distrib]
    by_cases hp : pq.1.degree < d a
    · rw [coeff_pow_eq_zero_of_constantCoeff_zero (hh a) (d a) hp, zero_mul]
    · rw [ih (by omega), mul_zero]

private lemma mvPoly_prod_monomial {ι R : Type*} [CommSemiring R] (t : Finset ι)
    (d : ι → Fin n →₀ ℕ) (c : ι → R) :
    (∏ a ∈ t, MvPolynomial.monomial (d a) (c a)) =
      MvPolynomial.monomial (∑ a ∈ t, d a) (∏ a ∈ t, c a) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, ih, MvPolynomial.monomial_mul_monomial,
      Finset.sum_insert has, Finset.prod_insert has]

private lemma coeff_prod_pow_eq_poly_coeff {R : Type*} [CommRing R]
    (h : Fin n → MvPowerSeries (Fin n) R) (hh : ∀ i, constantCoeff (h i) = 0)
    (ν lmb : Fin n → ℕ) :
    tupleCoeff (∏ i : Fin n, h i ^ lmb i) ν =
      (∏ i : Fin n,
        (∑ u ∈ nonzeroSubMultiIndices ν,
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm u) (tupleCoeff (h i) u)) ^
            lmb i).coeff (Finsupp.equivFunOnFinite.symm ν) := by
  classical
  let ν₀ : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm ν
  let S := nonzeroSubMultiIndices ν
  let P : Fin n → MvPolynomial (Fin n) R := fun i ↦
    ∑ u ∈ S, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm u) (tupleCoeff (h i) u)
  have htrunc : ∀ i : Fin n, trunc' R ν₀ (h i) = trunc' R ν₀ (P i : MvPowerSeries (Fin n) R) := by
    intro i; ext μ; rw [coeff_trunc', coeff_trunc']
    split_ifs with hμ
    · rw [MvPolynomial.coeff_coe (P i) μ]
      let u := Finsupp.equivFunOnFinite μ
      have hμ_eq : μ = Finsupp.equivFunOnFinite.symm u := by simp [u]
      by_cases hu0 : u = 0
      · have hμ0 : μ = 0 := by rw [hμ_eq, hu0]; ext r; rfl
        rw [hμ0, coeff_zero_eq_constantCoeff, hh i]
        simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]; symm
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        have hv0 : Finsupp.equivFunOnFinite.symm v ≠ 0 :=
          equivFunOnFinite_symm_eq_zero_iff.not.2 (mem_nonzeroSubMultiIndices_iff.1 hv).1
        simp [hv0]
      · have huS : u ∈ S := mem_nonzeroSubMultiIndices_iff.2 ⟨hu0, fun r ↦ hμ r⟩
        rw [hμ_eq, ← tupleCoeff_def]
        simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        rw [Finset.sum_eq_single u]
        · simp
        · intro v _ hvu
          have hne : Finsupp.equivFunOnFinite.symm v ≠ Finsupp.equivFunOnFinite.symm u :=
            fun hc ↦ hvu (Finsupp.equivFunOnFinite.symm.injective hc)
          simp [hne]
        · exact fun hnot ↦ False.elim (hnot huS)
    · rfl
  have hcoe_mul : ∀ p q : MvPolynomial (Fin n) R,
      ((p * q : MvPolynomial (Fin n) R) : MvPowerSeries (Fin n) R) =
        (p : MvPowerSeries (Fin n) R) * (q : MvPowerSeries (Fin n) R) := fun p q ↦ by
    refine _root_.MvPowerSeries.ext fun μ ↦ ?_
    rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_mul, coeff_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [MvPolynomial.coeff_coe]
  have hcoe_one : ((1 : MvPolynomial (Fin n) R) : MvPowerSeries (Fin n) R) = 1 := by
    refine _root_.MvPowerSeries.ext fun μ ↦ ?_
    rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_one, coeff_one]; simp [eq_comm]
  have hcoe_pow : ∀ (p : MvPolynomial (Fin n) R) (k : ℕ),
      (p : MvPowerSeries (Fin n) R) ^ k =
        ((p ^ k : MvPolynomial (Fin n) R) : MvPowerSeries (Fin n) R) := by
    intro p k; induction k with
    | zero => simp [hcoe_one]
    | succ k ih => rw [pow_succ, pow_succ, ih, ← hcoe_mul]
  have hpow : ∀ i : Fin n,
      trunc' R ν₀ (h i ^ lmb i) = trunc' R ν₀ ((P i : MvPowerSeries (Fin n) R) ^ lmb i) := by
    intro i; rw [← trunc'_trunc'_pow, htrunc i, trunc'_trunc'_pow]
  have hfin : ∀ s : Finset (Fin n),
      trunc' R ν₀ (∏ i ∈ s, h i ^ lmb i) =
        trunc' R ν₀ (∏ i ∈ s, (P i : MvPowerSeries (Fin n) R) ^ lmb i) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.prod_insert has, Finset.prod_insert has]; ext μ
      rw [coeff_trunc', coeff_trunc']; split_ifs with hμ
      · rw [← coeff_trunc'_mul_trunc'_eq_coeff_mul ν₀ _ _ hμ, hpow a, ih,
          coeff_trunc'_mul_trunc'_eq_coeff_mul ν₀ _ _ hμ]
      · rfl
  have hc := congr_arg (fun q ↦ q.coeff ν₀) (hfin Finset.univ)
  simp only [coeff_trunc', le_rfl, ite_true] at hc
  have hcoe : ∀ s : Finset (Fin n),
      (∏ i ∈ s, (P i : MvPowerSeries (Fin n) R) ^ lmb i) =
        ((∏ i ∈ s, P i ^ lmb i : MvPolynomial (Fin n) R) : MvPowerSeries (Fin n) R) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp [hcoe_one]
    | @insert a s has ih =>
      rw [Finset.prod_insert has, Finset.prod_insert has, hcoe_pow, ih, ← hcoe_mul]
  rw [tupleCoeff_def]; change _ = (∏ i : Fin n, P i ^ lmb i).coeff ν₀
  rw [hc, hcoe Finset.univ, MvPolynomial.coeff_coe _ ν₀]

private lemma tupleCoeff_prod_pow_eq_active_sum {R : Type*} [CommRing R]
    (h : Fin n → MvPowerSeries (Fin n) R) (hh : ∀ i, constantCoeff (h i) = 0)
    (ν lmb : Fin n → ℕ) :
    tupleCoeff (∏ i : Fin n, h i ^ lmb i) ν =
      ∑ κ ∈ activeMultiplicityTables ν lmb,
        (∏ i : Fin n, (Nat.multinomial (nonzeroSubMultiIndices ν) (κ i) : R)) *
          ∏ u ∈ nonzeroSubMultiIndices ν,
            ∏ i : Fin n, tupleCoeff (h i) u ^ κ i u := by
  classical
  let ν₀ : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm ν
  let S := nonzeroSubMultiIndices ν
  let P : Fin n → MvPolynomial (Fin n) R := fun i ↦
    ∑ u ∈ S, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm u) (tupleCoeff (h i) u)
  rw [coeff_prod_pow_eq_poly_coeff h hh ν lmb]
  change (∏ i : Fin n, P i ^ lmb i).coeff ν₀ = _
  have hexpand : ∏ i : Fin n, P i ^ lmb i =
      ∑ κ ∈ Fintype.piFinset (fun i : Fin n ↦ S.piAntidiag (lmb i)),
        (∏ i : Fin n, (Nat.multinomial S (κ i) : MvPolynomial (Fin n) R)) *
          ∏ i : Fin n, ∏ u ∈ S,
            MvPolynomial.monomial (κ i u • Finsupp.equivFunOnFinite.symm u)
              (tupleCoeff (h i) u ^ κ i u) := by
    calc
      ∏ i : Fin n, P i ^ lmb i
          = ∏ i : Fin n, ∑ k ∈ S.piAntidiag (lmb i),
              (Nat.multinomial S k : MvPolynomial (Fin n) R) *
                ∏ u ∈ S, (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm u)
                  (tupleCoeff (h i) u)) ^ k u := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            simpa [P, nsmul_eq_mul] using
              (Finset.sum_pow_eq_sum_piAntidiag S
                (fun u ↦ MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm u)
                  (tupleCoeff (h i) u)) (lmb i))
      _ = _ := by
            rw [Finset.prod_univ_sum]
            refine Finset.sum_congr rfl fun κ _ ↦ ?_
            rw [Finset.prod_mul_distrib]
            congr 1
            refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun u _ ↦ ?_
            rw [MvPolynomial.monomial_pow]
  rw [hexpand, MvPolynomial.coeff_sum]
  have hterm : ∀ κ ∈ Fintype.piFinset (fun i : Fin n ↦ S.piAntidiag (lmb i)),
      ((∏ i : Fin n, (Nat.multinomial S (κ i) : MvPolynomial (Fin n) R)) *
        ∏ i : Fin n, ∏ u ∈ S,
          MvPolynomial.monomial (κ i u • Finsupp.equivFunOnFinite.symm u)
            (tupleCoeff (h i) u ^ κ i u)).coeff ν₀ =
      if (∑ u ∈ S, (∑ i : Fin n, κ i u) • u) = ν then
        (∏ i : Fin n, (Nat.multinomial S (κ i) : R)) *
          ∏ u ∈ S, ∏ i : Fin n, tupleCoeff (h i) u ^ κ i u
      else 0 := by
    intro κ _
    have hnat : (∏ i : Fin n, (Nat.multinomial S (κ i) : MvPolynomial (Fin n) R)) =
        MvPolynomial.C (∏ i : Fin n, (Nat.multinomial S (κ i) : R)) := by
      simp [map_prod]
    have hmon_inner : ∏ i : Fin n, ∏ u ∈ S,
          MvPolynomial.monomial (κ i u • Finsupp.equivFunOnFinite.symm u)
            (tupleCoeff (h i) u ^ κ i u) =
        MvPolynomial.monomial
          (∑ u ∈ S, ∑ i : Fin n, κ i u • Finsupp.equivFunOnFinite.symm u)
          (∏ u ∈ S, ∏ i : Fin n, tupleCoeff (h i) u ^ κ i u) := by
      rw [Finset.prod_comm]; simp_rw [mvPoly_prod_monomial]
    rw [hnat, hmon_inner, MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial]
    have hdeg_iff :
        (∑ u ∈ S, ∑ i : Fin n, κ i u • Finsupp.equivFunOnFinite.symm u) = ν₀ ↔
          (∑ u ∈ S, (∑ i : Fin n, κ i u) • u) = ν := by
      refine ⟨fun heq ↦ funext fun r ↦ ?_, fun heq ↦ Finsupp.ext fun r ↦ ?_⟩
      · simpa [ν₀, Finset.sum_apply, Finset.sum_smul] using
          congr_arg (fun f : Fin n →₀ ℕ ↦ f r) heq
      · simpa [ν₀, Finset.sum_apply, Finset.sum_smul] using congr_fun heq r
    by_cases hcond : (∑ u ∈ S, (∑ i : Fin n, κ i u) • u) = ν
    · rw [ite_eq_left (hdeg_iff.2 hcond), ite_eq_left hcond]
    · rw [ite_eq_right (mt hdeg_iff.1 hcond), ite_eq_right hcond]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, activeMultiplicityTables_def]
  congr 1; ext κ; simp [S]

/-- **Characteristic-free multivariate Faà di Bruno formula**: for any formal power series $g$
and family $h = (h^1, \dots, h^n)$ with $h(0) = 0$ over a commutative ring $R$, and any nonzero
$\nu \in \mathbb{N}^n$, the $\nu$-coefficient of $g \circ h$ equals the multinomial sum over
$1 \le \lvert \lambda \rvert \le \lvert \nu \rvert$ and $(k, l) \in p(\nu, \lambda)$. -/
theorem tupleCoeff_subst_eq_multinomial_sum {R : Type*} [CommRing R]
    (g : MvPowerSeries (Fin n) R) (h : Fin n → MvPowerSeries (Fin n) R)
    (hh : ∀ i, constantCoeff (h i) = 0) {ν : Fin n → ℕ} (hν : ν ≠ 0) :
    tupleCoeff (g.subst h) ν =
      ∑ lmb ∈ boundedDegreeMultiIndices n (multiDegree ν),
        tupleCoeff g lmb *
          ∑ kl ∈ faaPartitions ν lmb,
            (∏ i : Fin n, (Nat.multinomial Finset.univ (fun j ↦ kl.1 j i) : R)) *
              ∏ j : Fin (multiDegree ν),
                ∏ i : Fin n, tupleCoeff (h i) (kl.2 j) ^ kl.1 j i := by
  classical
  have ha : HasSubst h := hasSubst_of_constantCoeff_zero hh
  let ν₀ : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm ν
  have hν₀ : ν₀ ≠ 0 := equivFunOnFinite_symm_eq_zero_iff.not.2 hν
  rw [tupleCoeff_def, coeff_subst ha]
  let term : (Fin n →₀ ℕ) → R := fun d ↦ g.coeff d • (d.prod fun s e ↦ h s ^ e).coeff ν₀
  have hfin : (Function.support term).Finite := coeff_subst_finite ha g ν₀
  change finsum term = _
  rw [finsum_eq_sum term hfin]
  let B := boundedDegreeMultiIndices n (multiDegree ν)
  let B₀ : Finset (Fin n →₀ ℕ) := B.map Finsupp.equivFunOnFinite.symm.toEmbedding
  have hsub : hfin.toFinset ⊆ B₀ := by
    intro d hd
    rw [Set.Finite.mem_toFinset, Function.mem_support] at hd
    have hd0 : d ≠ 0 := by
      rintro rfl
      simp [term, coeff_one, hν₀] at hd
    have hd_le : d.degree ≤ ν₀.degree := by
      by_contra! hgt
      have hz := coeff_prod_pow_eq_zero_of_degree_lt hh d hgt
      exact hd (by dsimp only [term]; rw [hz, smul_zero])
    let lmb := Finsupp.equivFunOnFinite d
    have hlmb0 : lmb ≠ 0 := by
      intro hc
      exact hd0 (Finsupp.ext fun i ↦ by simpa [lmb] using congr_fun hc i)
    have hlmb_deg : multiDegree lmb = d.degree := by
      simpa [lmb] using (degree_symm_eq_multiDegree lmb).symm
    refine Finset.mem_map.2 ⟨lmb, mem_boundedDegreeMultiIndices_iff.2 ⟨multiDegree_pos_iff.2 hlmb0,
      by rwa [hlmb_deg, ← degree_symm_eq_multiDegree]⟩, by simp [lmb]⟩
  rw [Finset.sum_subset hsub (fun d _ hd ↦ by
    rwa [Set.Finite.mem_toFinset, Function.notMem_support] at hd), Finset.sum_map]
  refine Finset.sum_congr rfl fun lmb hlmb ↦ ?_
  have hlmb0 : lmb ≠ 0 := multiDegree_pos_iff.1 (mem_boundedDegreeMultiIndices_iff.1 hlmb).1
  have hprod_eq :
      ((Finsupp.equivFunOnFinite.symm lmb).prod fun i e ↦ h i ^ e) =
        ∏ i : Fin n, h i ^ lmb i :=
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)
  change tupleCoeff g lmb *
      tupleCoeff ((Finsupp.equivFunOnFinite.symm lmb).prod fun i e ↦ h i ^ e) ν = _
  rw [hprod_eq, tupleCoeff_prod_pow_eq_active_sum h hh ν lmb]
  congr 1
  rw [← Finset.sum_coe_sort (faaPartitions ν lmb),
    ← Finset.sum_coe_sort (activeMultiplicityTables ν lmb)]
  symm
  refine Fintype.sum_equiv (faaPartitionsEquivActiveSupport (ν := ν) hlmb0) _ _ fun ⟨kl, hkl⟩ ↦ ?_
  let κ : Fin n → (Fin n → ℕ) → ℕ := (faaPartitionsEquivActiveSupport (ν := ν) hlmb0 ⟨kl, hkl⟩).1
  have hκ_apply : ∀ i : Fin n, ∀ u : Fin n → ℕ,
      κ i u = ∑ j : Fin (multiDegree ν) with kl.2 j = u ∧ u ≠ 0, kl.1 j i := by
    intro i u
    dsimp only [κ]
    rw [faaPartitionsEquivActiveSupport_apply, faaPartitionToTable_def]
    congr 1; ext j; simp
  rcases faaPartition_active_props hkl with ⟨hz0, hmemS, hinj⟩
  rcases (mem_faaPartitions_iff ν lmb kl).1 hkl with ⟨_, _, _, _, _, _, _, hsumk, _⟩
  have hsingle_u : ∀ (u : Fin n → ℕ) (_hu : u ∈ nonzeroSubMultiIndices ν) (i : Fin n),
      (∏ j : Fin (multiDegree ν) with kl.2 j = u, (kl.1 j i).factorial) = (κ i u).factorial ∧
      (∏ j : Fin (multiDegree ν) with kl.2 j = u, tupleCoeff (h i) (kl.2 j) ^ kl.1 j i) =
        tupleCoeff (h i) u ^ κ i u := by
    intro u hu i
    have hu0 := (mem_nonzeroSubMultiIndices_iff.1 hu).1
    by_cases hex : ∃ j : Fin (multiDegree ν), kl.2 j = u
    · rcases hex with ⟨j₀, hj₀⟩
      have hκu : κ i u = kl.1 j₀ i := by
        rw [hκ_apply]
        refine Finset.sum_eq_single j₀ (fun j hj hne ↦ ?_) (fun hnot ↦
          False.elim (hnot (Finset.mem_filter.2 ⟨Finset.mem_univ j₀, hj₀, hu0⟩)))
        rcases (Finset.mem_filter.1 hj).2 with ⟨hlj, _⟩
        exact False.elim (hne (hinj j j₀ (hlj.symm ▸ hu0) (hj₀.symm ▸ hu0) (hlj.trans hj₀.symm)))
      rw [hκu]
      refine ⟨Finset.prod_eq_single j₀ (fun j hj hne ↦ ?_) (fun hnot ↦
        False.elim (hnot (Finset.mem_filter.2 ⟨Finset.mem_univ j₀, hj₀⟩))), ?_⟩
      · have hlj := (Finset.mem_filter.1 hj).2
        exact False.elim (hne (hinj j j₀ (hlj.symm ▸ hu0) (hj₀.symm ▸ hu0) (hlj.trans hj₀.symm)))
      · rw [Finset.prod_eq_single j₀]
        · simp [hj₀]
        · intro j hj hne
          have hlj := (Finset.mem_filter.1 hj).2
          exact False.elim (hne (hinj j j₀ (hlj.symm ▸ hu0) (hj₀.symm ▸ hu0) (hlj.trans hj₀.symm)))
        · intro hnot
          exact False.elim (hnot (Finset.mem_filter.2 ⟨Finset.mem_univ j₀, hj₀⟩))
    · push Not at hex
      have hκu : κ i u = 0 := by
        rw [hκ_apply]
        exact Finset.sum_eq_zero fun j hj ↦ False.elim (hex j (Finset.mem_filter.1 hj).2.1)
      rw [hκu]
      exact ⟨Finset.prod_eq_one fun j hj ↦ False.elim (hex j (Finset.mem_filter.1 hj).2),
        by simp [Finset.prod_eq_one fun j hj ↦ False.elim (hex j (Finset.mem_filter.1 hj).2)]⟩
  have hmult : ∀ i : Fin n,
      Nat.multinomial Finset.univ (fun j ↦ kl.1 j i) =
        Nat.multinomial (nonzeroSubMultiIndices ν) (κ i) := by
    intro i
    have hsum1 : ∑ j : Fin (multiDegree ν), kl.1 j i = lmb i := by
      simpa using congr_fun hsumk i
    have hsum2 : ∑ u ∈ nonzeroSubMultiIndices ν, κ i u = lmb i :=
      (Finset.mem_piAntidiag.1
        ((mem_activeMultiplicityTables_iff.1
          (faaPartitionsEquivActiveSupport hlmb0 ⟨kl, hkl⟩).2).1 i)).1
    have hprod_fact :
        (∏ j : Fin (multiDegree ν), (kl.1 j i).factorial) =
          ∏ u ∈ nonzeroSubMultiIndices ν, (κ i u).factorial := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := kl.2) (t := insert 0 (nonzeroSubMultiIndices ν))
        (fun j _ ↦ by
          by_cases hj : kl.2 j = 0
          · simp [hj]
          · exact Finset.mem_insert_of_mem (hmemS j hj)),
        Finset.prod_insert (by simp [mem_nonzeroSubMultiIndices_iff]),
        Finset.prod_eq_one (fun j hj ↦ by simp [hz0 j (Finset.mem_filter.1 hj).2]), one_mul]
      exact Finset.prod_congr rfl fun u hu ↦ (hsingle_u u hu i).1
    have hspec1 := Nat.multinomial_spec Finset.univ (fun j ↦ kl.1 j i)
    have hspec2 := Nat.multinomial_spec (nonzeroSubMultiIndices ν) (κ i)
    rw [hsum1, hprod_fact] at hspec1
    rw [hsum2] at hspec2
    exact Nat.eq_of_mul_eq_mul_left
      (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _) (hspec1.trans hspec2.symm)
  have hpow_prod :
      (∏ j : Fin (multiDegree ν), ∏ i : Fin n, tupleCoeff (h i) (kl.2 j) ^ kl.1 j i) =
        ∏ u ∈ nonzeroSubMultiIndices ν, ∏ i : Fin n, tupleCoeff (h i) u ^ κ i u := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := kl.2) (t := insert 0 (nonzeroSubMultiIndices ν))
      (fun j _ ↦ by
        by_cases hj : kl.2 j = 0
        · simp [hj]
        · exact Finset.mem_insert_of_mem (hmemS j hj)),
      Finset.prod_insert (by simp [mem_nonzeroSubMultiIndices_iff]),
      Finset.prod_eq_one (fun j hj ↦ by simp [hz0 j (Finset.mem_filter.1 hj).2]), one_mul]
    refine Finset.prod_congr rfl fun u hu ↦ ?_
    rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun i _ ↦ (hsingle_u u hu i).2
  simp_rw [hmult, hpow_prod]
  rfl

/-- **Multivariate Faà di Bruno formula**: over any characteristic-zero field $K$, for formal
power series $g \in K\llbracket x_1, \dots, x_n \rrbracket$ and $h = (h^1, \dots, h^n)$ with
$h(0) = 0$ and derivative-normalized coefficients $h_\mu = \mu! \cdot ((h^1)_\mu, \dots,
(h^n)_\mu)$, every nonzero $\nu \in \mathbb{N}^n$ satisfies
$$(g \circ h)_\nu = \sum_{1 \le \lvert \lambda \rvert \le \lvert \nu \rvert} g_\lambda \lambda!
  \sum_{(k, l) \in p(\nu, \lambda)} \prod_{j=1}^{\lvert \nu \rvert}
  \frac{(h_{l_j})^{k_j}}{k_j! (l_j!)^{\lvert k_j \rvert}}.$$ -/
theorem tupleCoeff_subst_eq_faaDiBruno {K : Type*} [Field K] [CharZero K]
    (g : MvPowerSeries (Fin n) K) (h : Fin n → MvPowerSeries (Fin n) K)
    (hh : ∀ i, constantCoeff (h i) = 0) {ν : Fin n → ℕ} (hν : ν ≠ 0) :
    tupleCoeff (g.subst h) ν =
      ∑ lmb ∈ boundedDegreeMultiIndices n (multiDegree ν),
        tupleCoeff g lmb * (multiFactorial lmb : K) *
          ∑ kl ∈ faaPartitions ν lmb,
            ∏ j : Fin (multiDegree ν),
              tupleMonomial (derivTupleCoeff h (kl.2 j)) (kl.1 j) /
                ((multiFactorial (kl.1 j) : K) *
                  (multiFactorial (kl.2 j) : K) ^ multiDegree (kl.1 j)) := by
  rw [tupleCoeff_subst_eq_multinomial_sum g h hh hν]
  refine Finset.sum_congr rfl fun lmb _ ↦ ?_
  have hinner :
      (∑ kl ∈ faaPartitions ν lmb,
        (∏ i : Fin n, (Nat.multinomial Finset.univ (fun j ↦ kl.1 j i) : K)) *
          ∏ j : Fin (multiDegree ν),
            ∏ i : Fin n, tupleCoeff (h i) (kl.2 j) ^ kl.1 j i) =
      (multiFactorial lmb : K) *
        ∑ kl ∈ faaPartitions ν lmb,
          ∏ j : Fin (multiDegree ν),
            tupleMonomial (derivTupleCoeff h (kl.2 j)) (kl.1 j) /
              ((multiFactorial (kl.1 j) : K) *
                (multiFactorial (kl.2 j) : K) ^ multiDegree (kl.1 j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    rcases (mem_faaPartitions_iff ν lmb kl).1 hkl with ⟨_, _, _, _, _, _, _, hsumk, _⟩
    have hmon_div : ∀ j : Fin (multiDegree ν),
        tupleMonomial (derivTupleCoeff h (kl.2 j)) (kl.1 j) /
          ((multiFactorial (kl.1 j) : K) *
            (multiFactorial (kl.2 j) : K) ^ multiDegree (kl.1 j)) =
        (∏ i : Fin n, tupleCoeff (h i) (kl.2 j) ^ kl.1 j i) /
          (multiFactorial (kl.1 j) : K) := by
      intro j
      have hfl_ne : (multiFactorial (kl.2 j) : K) ^ multiDegree (kl.1 j) ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.2 (multiFactorial_ne_zero (kl.2 j)))
      have hnum : tupleMonomial (derivTupleCoeff h (kl.2 j)) (kl.1 j) =
          ((multiFactorial (kl.2 j) : K) ^ multiDegree (kl.1 j)) *
            ∏ i : Fin n, tupleCoeff (h i) (kl.2 j) ^ kl.1 j i := by
        simp only [tupleMonomial_def, derivTupleCoeff_apply, mul_pow, Finset.prod_mul_distrib]
        rw [Finset.prod_pow_eq_pow_sum, ← multiDegree_def]
      rw [hnum, mul_comm (multiFactorial (kl.1 j) : K), mul_div_mul_left _ _ hfl_ne]
    simp_rw [hmon_div, Finset.prod_div_distrib]
    have hfk_prod : (∏ j : Fin (multiDegree ν), (multiFactorial (kl.1 j) : K)) =
        ∏ i : Fin n, ∏ j : Fin (multiDegree ν), ((kl.1 j i).factorial : K) := by
      simp only [multiFactorial_def, Nat.cast_prod]
      exact Finset.prod_comm
    have hfk_ne : (∏ j : Fin (multiDegree ν), (multiFactorial (kl.1 j) : K)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j _ ↦ Nat.cast_ne_zero.2 (multiFactorial_ne_zero (kl.1 j))
    rw [← mul_div_assoc, eq_div_iff hfk_ne]
    have hmult_eq : (multiFactorial lmb : K) =
        (∏ i : Fin n, (Nat.multinomial Finset.univ (fun j ↦ kl.1 j i) : K)) *
          ∏ j : Fin (multiDegree ν), (multiFactorial (kl.1 j) : K) := by
      rw [hfk_prod, ← Finset.prod_mul_distrib, multiFactorial_def, Nat.cast_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hspec := Nat.multinomial_spec Finset.univ (fun j ↦ kl.1 j i)
      have hsumi : (∑ j : Fin (multiDegree ν), kl.1 j i) = lmb i := by
        simpa using congr_fun hsumk i
      rw [hsumi, mul_comm] at hspec
      exact_mod_cast hspec.symm
    rw [hmult_eq]
    ring
  rw [hinner, ← mul_assoc]

end FaaDiBruno

end PaperLib.MvPowerSeries

namespace PaperLib.Fin

section UnivariateStirling

open _root_.MvPowerSeries PaperLib.MvPowerSeries

private lemma stirlingSecond_succ_one (n : ℕ) :
    Nat.stirlingSecond (n + 1) 1 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.stirlingSecond_succ_succ, ih]
    simp

private lemma sum_choose_stirlingSecond_range_succ (m r : ℕ) :
    (∑ a ∈ Finset.range (m + 1), m.choose a * Nat.stirlingSecond a r) =
      Nat.stirlingSecond (m + 1) (r + 1) := by
  induction m generalizing r with
  | zero => simp [Nat.stirlingSecond_succ_succ]
  | succ k ih =>
    rw [Finset.sum_range_succ', Nat.choose_zero_right, one_mul]
    simp_rw [Nat.choose_succ_succ, add_mul, Finset.sum_add_distrib]
    cases r with
    | zero =>
      have hz1 : ∑ x ∈ Finset.range (k + 1), k.choose x * (x + 1).stirlingSecond 0 = 0 := by
        simp
      have hz2 : ∑ x ∈ Finset.range (k + 1), k.choose (x + 1) * (x + 1).stirlingSecond 0 = 0 := by
        simp
      rw [hz1, hz2, stirlingSecond_succ_one]
      simp
    | succ c =>
      have hshift :
          Nat.stirlingSecond 0 (c + 1) +
            (∑ x ∈ Finset.range (k + 1), k.choose (x + 1) * (x + 1).stirlingSecond (c + 1)) =
            ∑ b ∈ Finset.range (k + 1), k.choose b * b.stirlingSecond (c + 1) := by
        rw [Finset.sum_range_succ (fun x ↦ k.choose (x + 1) * (x + 1).stirlingSecond (c + 1)),
          Nat.choose_succ_self, zero_mul, add_zero,
          Finset.sum_range_succ' (fun b ↦ k.choose b * b.stirlingSecond (c + 1)),
          Nat.choose_zero_right, one_mul, add_comm]
      have hrec :
          (∑ x ∈ Finset.range (k + 1), k.choose x * (x + 1).stirlingSecond (c + 1)) =
            (c + 1) * (∑ x ∈ Finset.range (k + 1), k.choose x * x.stirlingSecond (c + 1)) +
              ∑ x ∈ Finset.range (k + 1), k.choose x * x.stirlingSecond c := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Nat.stirlingSecond_succ_succ]
        ring
      have hassoc :
          (∑ x ∈ Finset.range (k + 1), k.choose x * (x + 1).stirlingSecond (c + 1)) +
              (∑ x ∈ Finset.range (k + 1), k.choose (x + 1) * (x + 1).stirlingSecond (c + 1)) +
              Nat.stirlingSecond 0 (c + 1) =
            (Nat.stirlingSecond 0 (c + 1) +
                ∑ x ∈ Finset.range (k + 1), k.choose (x + 1) * (x + 1).stirlingSecond (c + 1)) +
              ∑ x ∈ Finset.range (k + 1), k.choose x * (x + 1).stirlingSecond (c + 1) := by
        ring
      rw [hassoc, hshift, hrec, ih (c + 1), ih c, Nat.stirlingSecond_succ_succ (k + 1) (c + 1)]
      ring

private lemma sum_choose_stirlingSecond_range (m r : ℕ) :
    (∑ a ∈ Finset.range m, m.choose a * Nat.stirlingSecond a r) =
      (r + 1) * Nat.stirlingSecond m (r + 1) := by
  have h := sum_choose_stirlingSecond_range_succ m r
  rw [Finset.sum_range_succ, Nat.choose_self, one_mul, Nat.stirlingSecond_succ_succ] at h
  omega

private noncomputable def expSubOne : _root_.MvPowerSeries (Fin 1) ℚ :=
  fun d ↦ if d = 0 then 0 else ((d 0).factorial : ℚ)⁻¹

private lemma constantCoeff_expSubOne : constantCoeff expSubOne = 0 := by
  rw [← coeff_zero_eq_constantCoeff]
  change expSubOne 0 = 0
  simp [expSubOne]

private lemma tupleCoeff_expSubOne_of_ne_zero {l : Fin 1 → ℕ} (hl : l ≠ 0) :
    tupleCoeff expSubOne l = ((l 0).factorial : ℚ)⁻¹ := by
  have hl0 : Finsupp.equivFunOnFinite.symm l ≠ 0 := by
    rintro hc
    apply hl
    ext i; fin_cases i
    simpa using congr_arg (fun f : Fin 1 →₀ ℕ ↦ f 0) hc
  change (if Finsupp.equivFunOnFinite.symm l = 0 then (0 : ℚ) else _) = _
  simp [hl0]

private lemma derivTupleCoeff_expSubOne_of_ne_zero {l : Fin 1 → ℕ} (hl : l ≠ 0) :
    derivTupleCoeff (fun _ : Fin 1 ↦ expSubOne) l 0 = 1 := by
  rw [derivTupleCoeff_apply, tupleCoeff_expSubOne_of_ne_zero hl]
  have hmf : multiFactorial l = (l 0).factorial := by simp [multiFactorial_def]
  rw [hmf]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (l 0)))

private lemma tupleCoeff_expSubOne_pow (r m : ℕ) :
    tupleCoeff (expSubOne ^ r) ![m] =
      (r.factorial : ℚ) / (m.factorial : ℚ) * (Nat.stirlingSecond m r : ℚ) := by
  induction r generalizing m with
  | zero =>
    cases m with
    | zero =>
      have h0 : (![0] : Fin 1 → ℕ) = 0 := by ext i; fin_cases i; rfl
      simp [h0]
    | succ m =>
      have hne : Finsupp.equivFunOnFinite.symm (![m + 1] : Fin 1 → ℕ) ≠ 0 := by
        intro hc
        have := congr_arg (fun f : Fin 1 →₀ ℕ ↦ f 0) hc
        simp at this
      simp [tupleCoeff_def, coeff_one, hne]
  | succ r ih =>
    rw [pow_succ, tupleCoeff_def, coeff_mul]
    have hanti : (Finset.antidiagonal (Finsupp.equivFunOnFinite.symm (![m] : Fin 1 → ℕ))) =
        (Finset.antidiagonal m).map
          ⟨fun ab ↦ (Finsupp.equivFunOnFinite.symm ![ab.1],
            Finsupp.equivFunOnFinite.symm ![ab.2]),
            fun ab₁ ab₂ h ↦ by
              ext
              · exact congr_fun (Finsupp.equivFunOnFinite.symm.injective (Prod.mk.inj h).1) 0
              · exact congr_fun (Finsupp.equivFunOnFinite.symm.injective (Prod.mk.inj h).2) 0⟩ := by
      ext pq
      simp only [Finset.mem_antidiagonal, Finset.mem_map]
      refine ⟨fun hpq ↦ ⟨(pq.1 0, pq.2 0), ?_, ?_⟩, fun ⟨⟨a, b⟩, hab, habpq⟩ ↦ ?_⟩
      · simpa using congr_arg (fun f : Fin 1 →₀ ℕ ↦ f 0) hpq
      · refine Prod.ext (Finsupp.ext fun i ↦ ?_) (Finsupp.ext fun i ↦ ?_) <;>
          (fin_cases i; rfl)
      · rw [← habpq]
        refine Finsupp.ext fun i ↦ ?_
        fin_cases i
        exact hab
    rw [hanti, Finset.sum_map]
    change (∑ ab ∈ Finset.antidiagonal m,
        tupleCoeff (expSubOne ^ r) ![ab.1] * tupleCoeff expSubOne ![ab.2]) = _
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
    have hlast : tupleCoeff expSubOne ![m - m] = 0 := by
      have h0 : (![m - m] : Fin 1 → ℕ) = 0 := by ext i; fin_cases i; simp
      rw [h0, tupleCoeff_zero_index, constantCoeff_expSubOne]
    rw [hlast, mul_zero, add_zero]
    have hterms : ∀ a ∈ Finset.range m,
        tupleCoeff (expSubOne ^ r) ![a] * tupleCoeff expSubOne ![m - a] =
          (r.factorial : ℚ) / (m.factorial : ℚ) *
            ((m.choose a : ℚ) * (Nat.stirlingSecond a r : ℚ)) := by
      intro a ha
      rw [Finset.mem_range] at ha
      have hne : (![m - a] : Fin 1 → ℕ) ≠ 0 := by
        intro hc; have h0 := congr_fun hc 0; simp at h0; omega
      rw [ih a, tupleCoeff_expSubOne_of_ne_zero hne]
      have ha_ne : (a.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero a)
      have hma_ne : ((m - a).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (m - a))
      have hm_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
      have hch : (m.choose a : ℚ) * (a.factorial : ℚ) * ((m - a).factorial : ℚ) =
          (m.factorial : ℚ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial ha.le
      simp only [Matrix.cons_val_zero]
      field_simp [ha_ne, hma_ne, hm_ne]
      rw [← hch]
      ring
    rw [Finset.sum_congr rfl hterms, ← Finset.mul_sum]
    have hstirl : (∑ a ∈ Finset.range m, (m.choose a : ℚ) * (Nat.stirlingSecond a r : ℚ)) =
        ((r + 1 : ℚ) * (Nat.stirlingSecond m (r + 1) : ℚ)) := by
      exact_mod_cast sum_choose_stirlingSecond_range m r
    rw [hstirl, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

/-- **Univariate Stirling-number specialization**: for $1 \le r \le m$, summing the univariate
Faà di Bruno partition weights $\frac{m!}{\prod_{j=1}^m k_j! (l_j!)^{\lvert k_j \rvert}}$ over
$p((m), (r))$ yields the Stirling number of the second kind $S(m, r)$. -/
theorem sum_faaPartitions_stirlingSecond {m r : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) :
    (∑ kl ∈ faaPartitions (![m] : Fin 1 → ℕ) (![r] : Fin 1 → ℕ),
      (m.factorial : ℚ) /
        ∏ j : Fin (multiDegree (![m] : Fin 1 → ℕ)),
          ((multiFactorial (kl.1 j) : ℚ) *
            (multiFactorial (kl.2 j) : ℚ) ^ multiDegree (kl.1 j))) =
      (Nat.stirlingSecond m r : ℚ) := by
  have hm_pos : 1 ≤ m := le_trans hr hrm
  have hν : (![m] : Fin 1 → ℕ) ≠ 0 := by
    intro hc; have h0 := congr_fun hc 0; simp at h0; omega
  let g : _root_.MvPowerSeries (Fin 1) ℚ :=
    _root_.MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm (![r] : Fin 1 → ℕ)) 1
  let h : Fin 1 → _root_.MvPowerSeries (Fin 1) ℚ := fun _ ↦ expSubOne
  have hh : ∀ i, constantCoeff (h i) = 0 := fun _ ↦ constantCoeff_expSubOne
  have hsubst : g.subst h = expSubOne ^ r := by
    rw [subst_monomial (hasSubst_of_constantCoeff_zero hh)]
    simp [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), h]
  have hfaa := tupleCoeff_subst_eq_faaDiBruno g h hh hν
  rw [hsubst, tupleCoeff_expSubOne_pow] at hfaa
  have hr_mem : (![r] : Fin 1 → ℕ) ∈
      boundedDegreeMultiIndices 1 (multiDegree (![m] : Fin 1 → ℕ)) := by
    rw [mem_boundedDegreeMultiIndices_iff]
    simpa [multiDegree_def] using ⟨hr, hrm⟩
  have hsingle :
      (∑ lmb ∈ boundedDegreeMultiIndices 1 (multiDegree (![m] : Fin 1 → ℕ)),
        tupleCoeff g lmb * (multiFactorial lmb : ℚ) *
          ∑ kl ∈ faaPartitions (![m] : Fin 1 → ℕ) lmb,
            ∏ j : Fin (multiDegree (![m] : Fin 1 → ℕ)),
              tupleMonomial (derivTupleCoeff h (kl.2 j)) (kl.1 j) /
                ((multiFactorial (kl.1 j) : ℚ) *
                  (multiFactorial (kl.2 j) : ℚ) ^ multiDegree (kl.1 j))) =
      (r.factorial : ℚ) *
        ∑ kl ∈ faaPartitions (![m] : Fin 1 → ℕ) (![r] : Fin 1 → ℕ),
          1 / ∏ j : Fin (multiDegree (![m] : Fin 1 → ℕ)),
            ((multiFactorial (kl.1 j) : ℚ) *
              (multiFactorial (kl.2 j) : ℚ) ^ multiDegree (kl.1 j)) := by
    rw [Finset.sum_eq_single (![r] : Fin 1 → ℕ)]
    · have hgt : tupleCoeff g (![r] : Fin 1 → ℕ) = 1 := by simp [g]
      have hmf : multiFactorial (![r] : Fin 1 → ℕ) = r.factorial := by simp [multiFactorial_def]
      rw [hgt, hmf, one_mul]
      congr 1
      refine Finset.sum_congr (rfl : faaPartitions _ _ = _) fun kl hkl ↦ ?_
      rcases (mem_faaPartitions_iff _ _ kl).1 hkl with ⟨s, _, _, hz, _, hl0, _, _, _⟩
      have hfac : ∀ j ∈ (Finset.univ : Finset (Fin (multiDegree (![m] : Fin 1 → ℕ)))),
          tupleMonomial (derivTupleCoeff h (kl.2 j)) (kl.1 j) /
            ((multiFactorial (kl.1 j) : ℚ) *
              (multiFactorial (kl.2 j) : ℚ) ^ multiDegree (kl.1 j)) =
          1 / ((multiFactorial (kl.1 j) : ℚ) *
            (multiFactorial (kl.2 j) : ℚ) ^ multiDegree (kl.1 j)) := by
        intro j _
        congr 1
        by_cases hj : j.val < multiDegree (![m] : Fin 1 → ℕ) - s
        · rw [(hz j hj).1, tupleMonomial_zero]
        · have hlne : kl.2 j ≠ 0 := zero_gradedLexLt_iff.1 (hl0 j (Nat.le_of_not_lt hj))
          rw [tupleMonomial_def, Fin.prod_univ_one]
          have hd1 : derivTupleCoeff h (kl.2 j) 0 = 1 := derivTupleCoeff_expSubOne_of_ne_zero hlne
          rw [hd1, one_pow]
      rw [Finset.prod_congr rfl hfac, Finset.prod_div_distrib, Finset.prod_const_one]
    · intro lmb _ hne
      have hgt : tupleCoeff g lmb = 0 := by simp [g, hne]
      simp [hgt]
    · intro hnot
      exact False.elim (hnot hr_mem)
  rw [hsingle] at hfaa
  have hr_ne : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero r)
  have hm_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  have hsum_mul :
      (∑ kl ∈ faaPartitions (![m] : Fin 1 → ℕ) (![r] : Fin 1 → ℕ),
        (m.factorial : ℚ) /
          ∏ j : Fin (multiDegree (![m] : Fin 1 → ℕ)),
            ((multiFactorial (kl.1 j) : ℚ) *
              (multiFactorial (kl.2 j) : ℚ) ^ multiDegree (kl.1 j))) =
      (m.factorial : ℚ) *
        ∑ kl ∈ faaPartitions (![m] : Fin 1 → ℕ) (![r] : Fin 1 → ℕ),
          1 / ∏ j : Fin (multiDegree (![m] : Fin 1 → ℕ)),
            ((multiFactorial (kl.1 j) : ℚ) *
              (multiFactorial (kl.2 j) : ℚ) ^ multiDegree (kl.1 j)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum_mul]
  apply mul_left_cancel₀ hr_ne
  calc
    (r.factorial : ℚ) * ((m.factorial : ℚ) *
      ∑ kl ∈ faaPartitions (![m] : Fin 1 → ℕ) (![r] : Fin 1 → ℕ),
        1 / ∏ j : Fin (multiDegree (![m] : Fin 1 → ℕ)),
          ((multiFactorial (kl.1 j) : ℚ) *
            (multiFactorial (kl.2 j) : ℚ) ^ multiDegree (kl.1 j)))
        = (m.factorial : ℚ) * ((r.factorial : ℚ) *
            ∑ kl ∈ faaPartitions (![m] : Fin 1 → ℕ) (![r] : Fin 1 → ℕ),
              1 / ∏ j : Fin (multiDegree (![m] : Fin 1 → ℕ)),
                ((multiFactorial (kl.1 j) : ℚ) *
                  (multiFactorial (kl.2 j) : ℚ) ^ multiDegree (kl.1 j))) := by ring
    _ = (m.factorial : ℚ) *
          ((r.factorial : ℚ) / (m.factorial : ℚ) * (Nat.stirlingSecond m r : ℚ)) := by
          rw [← hfaa]
    _ = (r.factorial : ℚ) * (Nat.stirlingSecond m r : ℚ) := by
          field_simp [hm_ne]

end UnivariateStirling

end PaperLib.Fin

namespace PaperLib.MvPolynomial

section EsymmComponent

open _root_.MvPolynomial

variable (R : Type*) [CommSemiring R] (n : ℕ)

/-- The $k$-th elementary symmetric polynomial $\sigma^{k+1} \in R[x_1, \dots, x_n]$ for
`k : Fin n`, having homogeneous degree $k + 1$. -/
@[expose] noncomputable def esymmComponent (k : Fin n) : MvPolynomial (Fin n) R :=
  _root_.MvPolynomial.esymm (Fin n) R (k.val + 1)

lemma esymmComponent_def (k : Fin n) :
    esymmComponent R n k = _root_.MvPolynomial.esymm (Fin n) R (k.val + 1) :=
  rfl

@[simp]
lemma esymmComponent_isSymmetric (k : Fin n) :
    (esymmComponent R n k).IsSymmetric :=
  _root_.MvPolynomial.esymm_isSymmetric (Fin n) R (k.val + 1)

private lemma finsupp_sum_apply {ι : Type*} (s : Finset ι) (f : ι → (Fin n →₀ ℕ)) (i : Fin n) :
    (∑ x ∈ s, f x) i = ∑ x ∈ s, f x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, Finsupp.add_apply, ih]

lemma coeff_esymmComponent (k : Fin n) (d : Fin n →₀ ℕ) :
    (esymmComponent R n k).coeff d =
      if (∀ i : Fin n, d i ≤ 1) ∧ (∑ i : Fin n, d i) = k.val + 1 then 1 else 0 := by
  classical
  rw [esymmComponent_def, _root_.MvPolynomial.esymm_eq_sum_monomial, _root_.MvPolynomial.coeff_sum]
  by_cases h : (∀ i : Fin n, d i ≤ 1) ∧ (∑ i : Fin n, d i) = k.val + 1
  · rw [ite_eq_left h]
    let t₀ : Finset (Fin n) := Finset.univ.filter fun i ↦ d i = 1
    have hd_eq : (∑ i ∈ t₀, Finsupp.single i (1 : ℕ)) = d := by
      ext i
      rw [finsupp_sum_apply]
      simp only [Finsupp.single_apply]
      have hdi := h.1 i
      interval_cases hval : d i
      · simp [t₀, hval]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · intro hnot; exact False.elim (hnot (Finset.mem_filter.2 ⟨Finset.mem_univ i, hval⟩))
    have ht₀ : t₀ ∈ Finset.powersetCard (k.val + 1) Finset.univ := by
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [← h.2]
      trans ∑ i : Fin n, if d i = 1 then 1 else 0
      · simp [t₀]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hdi := h.1 i
        interval_cases d i <;> simp
    rw [Finset.sum_eq_single t₀]
    · simp [hd_eq]
    · intro t _ hne
      rw [_root_.MvPolynomial.coeff_monomial, ite_eq_right]
      intro hsum
      apply hne
      ext i
      have hi := congr_arg (fun f : Fin n →₀ ℕ ↦ f i) (hsum.trans hd_eq.symm)
      simp only [finsupp_sum_apply, Finsupp.single_apply, Finset.sum_ite_eq'] at hi
      by_cases hit : i ∈ t <;> by_cases hid : d i = 1 <;> simp [t₀, hit, hid] at hi ⊢
    · intro hnot
      exact False.elim (hnot ht₀)
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    rw [_root_.MvPolynomial.coeff_monomial, ite_eq_right]
    intro hsum
    apply h
    rw [← hsum]
    rw [Finset.mem_powersetCard] at ht
    refine ⟨fun i ↦ ?_, ?_⟩
    · simp only [finsupp_sum_apply, Finsupp.single_apply, Finset.sum_ite_eq']
      split_ifs <;> omega
    · simp only [finsupp_sum_apply, Finsupp.single_apply, Finset.sum_ite_eq']
      rw [← ht.2]
      simp

end EsymmComponent

end PaperLib.MvPolynomial
