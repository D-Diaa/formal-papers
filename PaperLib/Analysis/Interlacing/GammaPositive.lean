module

public import PaperLib.Algebra.Polynomial.GammaUnimodality
public import PaperLib.Algebra.Polynomial.ReciprocalSeries
public import PaperLib.Analysis.Interlacing.StrictULC
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# `γ`-Expansions and Strict `γ`-Positivity of Real-Rooted Polynomials

General, domain-agnostic theory of polynomial-indexed `γ`-expansions (`Polynomial.gammaPolyExpand`)
compatible with `Polynomial.gammaBasis` and `Polynomial.gammaExpand`
(`PaperLib.Algebra.Polynomial.GammaPositivity`), unique `γ`-expansions of fixed-degree
reciprocal polynomials over commutative rings (`Polynomial.polyGammaCoeff`, `Polynomial.polyGamma`),
extensions of `Polynomial.IsGammaPositiveAt` (`γ`-positivity / `γ`-nonnegativity) to
`Polynomial.IsReciprocalAt`, `polyGammaCoeff`, `Polynomial.isLefschetzAt_gammaBasis`, and
Charney–Davis inequalities (`Polynomial.IsGammaPositiveAt.charneyDavis_nonneg`), strict
`γ`-positivity (`Polynomial.IsStrictGammaPositiveAt`), reciprocal root pairing into quadratic
factors `(1 + X) ^ 2 + C δ * X`, elementary symmetric `γ`-coefficient formulas, strict
`γ`-positivity for self-reciprocal polynomials with simple negative real roots, and Brändén–Gal
`γ`-positivity for nonpositive real-rooted reciprocal polynomials.

## Main declarations

- `Polynomial.gammaPolyExpand`, `Polynomial.gammaPolyExpand_def`,
  `Polynomial.gammaPolyExpand_eq_gammaExpand`, `Polynomial.isReciprocalAt_gammaBasis`,
  `Polynomial.isReciprocalAt_gammaPolyExpand`, `Polynomial.isReciprocalAt_gammaExpand`,
  `Polynomial.gammaPolyExpand_X_mul`, `Polynomial.one_add_X_mul_gammaPolyExpand`,
  `Polynomial.gammaPolyExpand_mul`, `Polynomial.gammaPolyExpand_prod`,
  `Polynomial.map_gammaPolyExpand`:
  polynomial-indexed degree-`n` `γ`-expansion operator over semirings and commutative semirings,
  compatible with `Polynomial.gammaBasis` and `Polynomial.gammaExpand`.
- `Polynomial.polyGammaCoeff`, `Polynomial.polyGamma`, `Polynomial.map_polyGammaCoeff`,
  `Polynomial.map_polyGamma`, `Polynomial.eq_zero_of_gammaPolyExpand_eq_zero`,
  `Polynomial.gammaPolyExpand_injective`, `Polynomial.gammaPolyExpand_polyGamma_of_isReciprocalAt`,
  `Polynomial.eq_polyGamma_of_gammaPolyExpand_eq`, `Polynomial.polyGamma_mul`,
  `Polynomial.eval_neg_one_gammaPolyExpand_even`, `Polynomial.IsReciprocalAt.eval_neg_one_even`:
  triangular `γ`-coefficient extraction, existence/uniqueness of `γ`-expansions, multiplicativity,
  and the Charney–Davis identity.
- `Polynomial.IsGammaPositiveAt.isReciprocalAt`,
  `Polynomial.isGammaPositiveAt_iff_exists_gammaPolyExpand`,
  `Polynomial.isGammaPositiveAt_iff_polyGammaCoeff_nonneg`,
  `Polynomial.IsGammaPositiveAt.polyGammaCoeff_nonneg`, `Polynomial.isLefschetzAt_gammaBasis`,
  `Polynomial.IsGammaPositiveAt.charneyDavis_nonneg`, `Polynomial.IsStrictGammaPositiveAt`,
  `Polynomial.IsStrictGammaPositiveAt.isGammaPositiveAt`,
  `Polynomial.IsStrictGammaPositiveAt.coeff_pos`,
  `Polynomial.IsStrictGammaPositiveAt.charneyDavis_pos`,
  `Polynomial.IsStrictGammaPositiveAt.mul_of_even`:
  `polyGammaCoeff` characterization of `Polynomial.IsGammaPositiveAt`, strict `γ`-positivity,
  Charney–Davis inequalities, and even-degree product closure.
- `Polynomial.IsSelfReciprocal.eval_neg_one_ne_zero_of_even_of_nodup_roots`,
  `Polynomial.gammaPolyExpand_two_one_add_C_mul_X`,
  `Polynomial.polyGammaCoeff_two_mul_C_mul_prod_quad`,
  `Polynomial.X_add_C_mul_X_add_C_inv_eq`:
  even-degree `-1` non-vanishing under simple roots, quadratic reciprocal pairs, and elementary
  symmetric `γ`-coefficients.
- `Polynomial.HasSimpleNegRoots.exists_lam_eq_prod_reciprocal_pair`,
  `Polynomial.HasSimpleNegRoots.exists_pos_eq_gammaPolyExpand_prod`,
  `Polynomial.HasSimpleNegRoots.isStrictGammaPositiveAt`,
  `Polynomial.IsNonposRealRooted.isGammaPositiveAt`:
  reciprocal root pairing and strict `γ`-positivity for simple negative-rooted self-reciprocal
  polynomials, and Brändén–Gal `γ`-positivity for nonpositive real-rooted reciprocal polynomials,
  together with benchmark and hypothesis-sharpness witnesses.
-/

@[expose] public section

namespace Polynomial

/-! ### 1. General `γ`-basis and polynomial `γ`-expansion over semirings and commutative rings -/

section GammaBasisProps

/-- Every `gammaBasis R n i` with `2 * i ≤ n` is reciprocal at formal degree `n`. -/
theorem isReciprocalAt_gammaBasis (R : Type*) [Semiring R] {n i : ℕ} (hi : 2 * i ≤ n) :
    (gammaBasis R n i).IsReciprocalAt n := by
  rw [gammaBasis_def]
  have h1 : (1 + X : R[X]).IsReciprocalAt 1 := by rw [add_comm]; exact isReciprocalAt_X_add_one
  have hpow : ((1 + X : R[X]) ^ (n - 2 * i)).IsReciprocalAt (n - 2 * i) := by
    simpa only [mul_one] using h1.pow (n - 2 * i)
  simpa only [Nat.add_sub_of_le hi] using (isReciprocalAt_X_pow_two_mul (R := R) i).mul hpow

end GammaBasisProps

section GammaPolyExpandSemiring

variable {R : Type*} [Semiring R]

/-- Expanding a `γ`-polynomial `g : R[X]` in the degree-`n` `γ`-basis:
`∑_{i = 0}^{⌊n / 2⌋} C (g.coeff i) * X ^ i * (1 + X) ^ (n - 2 * i)`. -/
noncomputable def gammaPolyExpand (n : ℕ) (g : R[X]) : R[X] :=
  ∑ i ∈ Finset.range (n / 2 + 1), C (g.coeff i) * gammaBasis R n i

/-- Definitional expansion of `Polynomial.gammaPolyExpand`. -/
theorem gammaPolyExpand_def (n : ℕ) (g : R[X]) :
    gammaPolyExpand n g = ∑ i ∈ Finset.range (n / 2 + 1), C (g.coeff i) * gammaBasis R n i :=
  rfl

/-- Compatibility between polynomial-indexed `Polynomial.gammaPolyExpand` and sequence-indexed
`Polynomial.gammaExpand`. -/
theorem gammaPolyExpand_eq_gammaExpand (n : ℕ) (g : R[X]) :
    gammaPolyExpand n g = gammaExpand n (fun i ↦ g.coeff i) := rfl

@[simp, grind =]
theorem gammaPolyExpand_zero (n : ℕ) : gammaPolyExpand n (0 : R[X]) = 0 := by
  simp [gammaPolyExpand_def]

@[simp, grind =]
theorem gammaPolyExpand_add (n : ℕ) (g₁ g₂ : R[X]) :
    gammaPolyExpand n (g₁ + g₂) = gammaPolyExpand n g₁ + gammaPolyExpand n g₂ := by
  simp only [gammaPolyExpand_def, coeff_add, map_add, add_mul, Finset.sum_add_distrib]

@[simp, grind =]
theorem gammaPolyExpand_C_mul (n : ℕ) (c : R) (g : R[X]) :
    gammaPolyExpand n (C c * g) = C c * gammaPolyExpand n g := by
  simp only [gammaPolyExpand_def, coeff_C_mul, map_mul, mul_assoc, Finset.mul_sum]

@[simp, grind =]
theorem gammaPolyExpand_one (n : ℕ) : gammaPolyExpand n (1 : R[X]) = (1 + X) ^ n := by
  rw [gammaPolyExpand_def, Finset.sum_eq_single 0]
  · simp [gammaBasis_zero_right]
  · intro i _ hi0; simp [coeff_one, hi0]
  · exact fun h ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h

/-- Degree bound for `gammaPolyExpand n g`. -/
theorem natDegree_gammaPolyExpand_le (n : ℕ) (g : R[X]) : (gammaPolyExpand n g).natDegree ≤ n :=
  gammaPolyExpand_def n g ▸ natDegree_sum_le_of_forall_le _ _ fun i hi ↦ by
    have hi' : 2 * i ≤ n := by have := Finset.mem_range.mp hi; omega
    exact (natDegree_C_mul_le _ _).trans (natDegree_gammaBasis_le hi')

/-- Every `gammaPolyExpand n g` is reciprocal at formal degree `n`. -/
theorem isReciprocalAt_gammaPolyExpand (n : ℕ) (g : R[X]) :
    (gammaPolyExpand n g).IsReciprocalAt n :=
  gammaPolyExpand_def n g ▸ IsReciprocalAt.sum _ _ fun i hi ↦ by
    have hi' : 2 * i ≤ n := by have := Finset.mem_range.mp hi; omega
    simpa only [zero_add] using
      (isReciprocalAt_C_zero (g.coeff i)).mul (isReciprocalAt_gammaBasis R hi')

/-- Every `gammaExpand n γ` is reciprocal at formal degree `n`. -/
theorem isReciprocalAt_gammaExpand (n : ℕ) (γ : ℕ → R) :
    (gammaExpand n γ).IsReciprocalAt n :=
  gammaExpand_def n γ ▸ IsReciprocalAt.sum _ _ fun i hi ↦ by
    have hi' : 2 * i ≤ n := by have := Finset.mem_range.mp hi; omega
    simpa only [zero_add] using
      (isReciprocalAt_C_zero (γ i)).mul (isReciprocalAt_gammaBasis R hi')

/-- Multiplying `g` by `X` multiplies its `γ`-expansion by `X` while shifting formal degree by `2`.
-/
theorem gammaPolyExpand_X_mul {n : ℕ} (hn : 2 ≤ n) (g : R[X]) :
    gammaPolyExpand n (X * g) = X * gammaPolyExpand (n - 2) g := by
  rw [gammaPolyExpand_def, gammaPolyExpand_def, Finset.mul_sum,
    show n / 2 + 1 = (n - 2) / 2 + 1 + 1 by omega, Finset.sum_range_succ']
  simp only [coeff_X_mul_zero, map_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeff_X_mul, gammaBasis_def, gammaBasis_def,
    show n - 2 * (i + 1) = n - 2 - 2 * i by omega, pow_succ']
  simp only [← mul_assoc]
  rw [← (commute_X (C (g.coeff i))).eq]

/-- Multiplying `gammaPolyExpand n g` by `1 + X` raises the formal degree to `n + 1` whenever
`g.natDegree ≤ n / 2`. -/
theorem one_add_X_mul_gammaPolyExpand {n : ℕ} {g : R[X]} (hg : g.natDegree ≤ n / 2) :
    (1 + X) * gammaPolyExpand n g = gammaPolyExpand (n + 1) g := by
  rw [gammaPolyExpand_def, gammaPolyExpand_def, Finset.mul_sum]
  have hterm : ∀ i ∈ Finset.range (n / 2 + 1),
      (1 + X) * (C (g.coeff i) * gammaBasis R n i) =
        C (g.coeff i) * gammaBasis R (n + 1) i := fun i hi ↦ by
    have hi' : 2 * i ≤ n := by have := Finset.mem_range.mp hi; omega
    have hcommC : Commute (1 + X : R[X]) (C (g.coeff i)) :=
      (Commute.one_left _).add_left (commute_X _)
    have hcommX : Commute (1 + X : R[X]) (X ^ i) :=
      ((Commute.one_left X).add_left (Commute.refl X)).pow_right i
    rw [gammaBasis_def, gammaBasis_def,
      show n + 1 - 2 * i = (n - 2 * i) + 1 by omega, pow_succ',
      ← mul_assoc, hcommC.eq, mul_assoc, ← mul_assoc (1 + X), hcommX.eq, mul_assoc]
  rw [Finset.sum_congr rfl hterm]
  refine Finset.sum_subset (Finset.range_mono (by omega : n / 2 + 1 ≤ (n + 1) / 2 + 1))
    fun i _ hnot ↦ ?_
  have hgt : n / 2 < i := by by_contra h; exact hnot (Finset.mem_range.mpr (by omega))
  rw [coeff_eq_zero_of_natDegree_lt (hg.trans_lt hgt), map_zero, zero_mul]

/-- Degree-`2` `γ`-expansion of `1 + C δ * X` equals `(1 + X) ^ 2 + C δ * X`. -/
theorem gammaPolyExpand_two_one_add_C_mul_X (δ : R) :
    gammaPolyExpand 2 (1 + C δ * X) = (1 + X) ^ 2 + C δ * X := by
  rw [gammaPolyExpand_def, show 2 / 2 + 1 = 2 from rfl, Finset.sum_range_succ,
    Finset.sum_range_one, gammaBasis_def, gammaBasis_def]
  simp [coeff_one, coeff_X]

end GammaPolyExpandSemiring

/-- Semiring homomorphisms commute with `Polynomial.gammaPolyExpand`. -/
theorem map_gammaPolyExpand {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n : ℕ)
    (g : R[X]) : (gammaPolyExpand n g).map f = gammaPolyExpand n (g.map f) := by
  rw [gammaPolyExpand_def, gammaPolyExpand_def, Polynomial.map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Polynomial.map_mul, map_C, gammaBasis_map, coeff_map]

section GammaPolyExpandCommSemiring

variable {R : Type*} [CommSemiring R]

private lemma coeff_mul_eq_sum_range_of_natDegree_le {m n : ℕ} {p q : R[X]}
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) (k : ℕ) :
    (p * q).coeff k =
      ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (n + 1),
        if a + b = k then p.coeff a * q.coeff b else 0 := by
  have hprod :
      ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (n + 1),
          (if a + b = k then p.coeff a * q.coeff b else 0) =
        ∑ x ∈ (Finset.range (m + 1) ×ˢ Finset.range (n + 1)).filter
            (fun x : ℕ × ℕ ↦ x.1 + x.2 = k),
          p.coeff x.1 * q.coeff x.2 := by
    rw [← Finset.sum_product', Finset.sum_filter]
  rw [coeff_mul, hprod]
  symm
  refine Finset.sum_subset (fun x hx ↦ Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp hx).2)
    fun x hx hnot ↦ ?_
  have hab := Finset.mem_antidiagonal.mp hx
  have hgt : m < x.1 ∨ n < x.2 := by
    by_contra h; push Not at h
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, hab⟩)
  rcases hgt with h1 | h2
  · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt h1), zero_mul]
  · rw [coeff_eq_zero_of_natDegree_lt (hq.trans_lt h2), mul_zero]

/-- Multiplicativity of `Polynomial.gammaPolyExpand` over any commutative semiring `R` for
degree-bounded `γ`-polynomials. -/
theorem gammaPolyExpand_mul {m n : ℕ} {g₁ g₂ : R[X]}
    (hg₁ : g₁.natDegree ≤ m / 2) (hg₂ : g₂.natDegree ≤ n / 2) :
    gammaPolyExpand (m + n) (g₁ * g₂) = gammaPolyExpand m g₁ * gammaPolyExpand n g₂ := by
  rw [gammaPolyExpand_def, gammaPolyExpand_def, gammaPolyExpand_def, Finset.sum_mul_sum]
  simp_rw [coeff_mul_eq_sum_range_of_natDegree_le hg₁ hg₂, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b hb ↦ ?_
  have ha' : 2 * a ≤ m := by have := Finset.mem_range.mp ha; omega
  have hb' : 2 * b ≤ n := by have := Finset.mem_range.mp hb; omega
  rw [Finset.sum_eq_single (a + b)]
  · rw [ite_eq_left rfl, map_mul, ← gammaBasis_mul_gammaBasis ha' hb']
    ring
  · intro k _ hk; rw [ite_eq_right hk.symm, map_zero, zero_mul]
  · exact fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h

private lemma sum_div_two_le_div_two_sum {ι : Type*} (s : Finset ι) (D : ι → ℕ) :
    ∑ j ∈ s, D j / 2 ≤ (∑ j ∈ s, D j) / 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; omega

/-- Finite-product compatibility of `Polynomial.gammaPolyExpand` over any commutative semiring `R`.
-/
theorem gammaPolyExpand_prod {ι : Type*} (s : Finset ι) (D : ι → ℕ) (G : ι → R[X])
    (hG : ∀ j ∈ s, (G j).natDegree ≤ D j / 2) :
    gammaPolyExpand (∑ j ∈ s, D j) (∏ j ∈ s, G j) = ∏ j ∈ s, gammaPolyExpand (D j) (G j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hprod_deg : (∏ j ∈ s, G j).natDegree ≤ (∑ j ∈ s, D j) / 2 :=
      (natDegree_prod_le s G).trans
        ((Finset.sum_le_sum fun j hj ↦ hG j (Finset.mem_insert_of_mem hj)).trans
          (sum_div_two_le_div_two_sum s D))
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha,
      gammaPolyExpand_mul (hG a (Finset.mem_insert_self a s)) hprod_deg,
      ih fun j hj ↦ hG j (Finset.mem_insert_of_mem hj)]

/-- Degree-`2 * m` `γ`-expansion of `C c * ∏ j : Fin m, (1 + C (δ j) * X)` equals
`C c * ∏ j : Fin m, ((1 + X) ^ 2 + C (δ j) * X)`. -/
theorem gammaPolyExpand_two_mul_C_mul_prod_one_add_C_mul_X {m : ℕ} (c : R) (δ : Fin m → R) :
    gammaPolyExpand (2 * m) (C c * ∏ j : Fin m, (1 + C (δ j) * X)) =
      C c * ∏ j : Fin m, ((1 + X) ^ 2 + C (δ j) * X) := by
  have hsum : (∑ _j : Fin m, 2) = 2 * m := by simp [mul_comm]
  rw [gammaPolyExpand_C_mul, ← hsum,
    gammaPolyExpand_prod Finset.univ (fun _ ↦ 2) (fun j ↦ 1 + C (δ j) * X) fun j _ ↦
      (natDegree_add_le _ _).trans (max_le (by simp)
        ((natDegree_C_mul_le _ _).trans natDegree_X_le))]
  simp_rw [gammaPolyExpand_two_one_add_C_mul_X]

end GammaPolyExpandCommSemiring

section PolyGammaRing

variable {R : Type*} [Ring R]

@[simp, grind =]
theorem gammaPolyExpand_neg (n : ℕ) (g : R[X]) :
    gammaPolyExpand n (-g) = -gammaPolyExpand n g := by
  simp only [gammaPolyExpand_def, coeff_neg, map_neg, neg_mul, Finset.sum_neg_distrib]

@[simp, grind =]
theorem gammaPolyExpand_sub (n : ℕ) (g₁ g₂ : R[X]) :
    gammaPolyExpand n (g₁ - g₂) = gammaPolyExpand n g₁ - gammaPolyExpand n g₂ := by
  simp only [gammaPolyExpand_def, coeff_sub, map_sub, sub_mul, Finset.sum_sub_distrib]

/-- Recursive triangular extraction of the `i`-th degree-`n` `γ`-coefficient of `p : R[X]` over any
ring `R`. -/
def polyGammaCoeff (n : ℕ) (p : R[X]) (i : ℕ) : R :=
  if 2 * i ≤ n then
    p.coeff i - ∑ j : Fin i, polyGammaCoeff n p j.1 * ((n - 2 * j.1).choose (i - j.1) : R)
  else 0
termination_by i
decreasing_by exact j.2

/-- Definitional unfolding of `Polynomial.polyGammaCoeff`. -/
theorem polyGammaCoeff_def (n : ℕ) (p : R[X]) (i : ℕ) :
    polyGammaCoeff n p i =
      if 2 * i ≤ n then
        p.coeff i - ∑ j : Fin i, polyGammaCoeff n p j.1 * ((n - 2 * j.1).choose (i - j.1) : R)
      else 0 := by rw [polyGammaCoeff]

/-- Out-of-range vanishing of `polyGammaCoeff n p i` for `n / 2 < i`. -/
theorem polyGammaCoeff_eq_zero_of_gt {n : ℕ} (p : R[X]) {i : ℕ} (hi : n / 2 < i) :
    polyGammaCoeff n p i = 0 := by rw [polyGammaCoeff_def, ite_eq_right (by omega)]

/-- Triangular recurrence satisfied by `polyGammaCoeff n p i` for `2 * i ≤ n`. -/
theorem polyGammaCoeff_of_le {n : ℕ} (p : R[X]) {i : ℕ} (hi : 2 * i ≤ n) :
    polyGammaCoeff n p i =
      p.coeff i - ∑ j ∈ Finset.range i,
        polyGammaCoeff n p j * ((n - 2 * j).choose (i - j) : R) := by
  rw [polyGammaCoeff_def, ite_eq_left hi,
    Fin.sum_univ_eq_sum_range
      (fun j ↦ polyGammaCoeff n p j * ((n - 2 * j).choose (i - j) : R)) i]

@[simp, grind =]
theorem polyGammaCoeff_zero (n : ℕ) (p : R[X]) : polyGammaCoeff n p 0 = p.coeff 0 := by
  rw [polyGammaCoeff_of_le p (Nat.zero_le n)]; simp

/-- Linear-term `γ`-coefficient `polyGammaCoeff n p 1 = p.coeff 1 - p.coeff 0 * n` for `2 ≤ n`. -/
theorem polyGammaCoeff_one {n : ℕ} (p : R[X]) (hn : 2 ≤ n) :
    polyGammaCoeff n p 1 = p.coeff 1 - p.coeff 0 * (n : R) := by
  rw [polyGammaCoeff_of_le p hn, Finset.sum_range_one, polyGammaCoeff_zero]
  simp [Nat.choose_one_right]

/-- The extracted degree-`n` `γ`-polynomial `∑_{i = 0}^{⌊n / 2⌋} γ_{n, i}(p) X ^ i` of `p : R[X]`.
-/
noncomputable def polyGamma (n : ℕ) (p : R[X]) : R[X] :=
  ∑ i ∈ Finset.range (n / 2 + 1), C (polyGammaCoeff n p i) * X ^ i

/-- Definitional expansion of `Polynomial.polyGamma`. -/
theorem polyGamma_def (n : ℕ) (p : R[X]) :
    polyGamma n p = ∑ i ∈ Finset.range (n / 2 + 1), C (polyGammaCoeff n p i) * X ^ i := rfl

@[simp, grind =]
theorem coeff_polyGamma (n : ℕ) (p : R[X]) (i : ℕ) :
    (polyGamma n p).coeff i = polyGammaCoeff n p i := by
  rw [polyGamma_def, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hi : i ≤ n / 2
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · exact fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h
  · rw [Finset.sum_eq_zero, polyGammaCoeff_eq_zero_of_gt p (by omega)]
    intro j hj; simp [show i ≠ j by have := Finset.mem_range.mp hj; omega]

/-- `(polyGamma n p).natDegree ≤ n / 2` for every `p : R[X]`. -/
theorem natDegree_polyGamma_le (n : ℕ) (p : R[X]) : (polyGamma n p).natDegree ≤ n / 2 :=
  natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ by
    rw [coeff_polyGamma, polyGammaCoeff_eq_zero_of_gt p hi]

end PolyGammaRing

/-- Ring homomorphisms commute with `Polynomial.polyGammaCoeff`. -/
theorem map_polyGammaCoeff {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (n : ℕ) (p : R[X])
    (i : ℕ) : f (polyGammaCoeff n p i) = polyGammaCoeff n (p.map f) i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hi : 2 * i ≤ n
    · rw [polyGammaCoeff_of_le p hi, polyGammaCoeff_of_le (p.map f) hi, map_sub, coeff_map,
        map_sum]
      congr 1
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [map_mul, map_natCast, ih j (Finset.mem_range.mp hj)]
    · have hgt : n / 2 < i := by omega
      rw [polyGammaCoeff_eq_zero_of_gt p hgt, polyGammaCoeff_eq_zero_of_gt (p.map f) hgt, map_zero]

/-- Ring homomorphisms commute with `Polynomial.polyGamma`. -/
theorem map_polyGamma {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (n : ℕ) (p : R[X]) :
    (polyGamma n p).map f = polyGamma n (p.map f) := by
  ext i; rw [coeff_map, coeff_polyGamma, coeff_polyGamma, map_polyGammaCoeff]

section PolyGammaCommRing

variable {R : Type*} [CommRing R]

/-- Linear independence of the degree-`n` `γ`-basis over any commutative ring `R`: if
`g.natDegree ≤ n / 2` and `gammaPolyExpand n g = 0`, then `g = 0`. -/
theorem eq_zero_of_gammaPolyExpand_eq_zero {n : ℕ} {g : R[X]}
    (hg : g.natDegree ≤ n / 2) (h0 : gammaPolyExpand n g = 0) : g = 0 := by
  ext i; rw [coeff_zero]
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hi : i ≤ n / 2
    · have hc := congr_arg (fun p ↦ p.coeff i) h0
      rw [gammaPolyExpand_def, finsetSum_coeff, coeff_zero] at hc
      have hsingle :
          ∑ j ∈ Finset.range (n / 2 + 1),
            (C (g.coeff j) * gammaBasis R n j).coeff i = g.coeff i := by
        rw [Finset.sum_eq_single i]
        · rw [coeff_C_mul, coeff_gammaBasis_self, mul_one]
        · intro j _ hji; rw [coeff_C_mul]
          rcases lt_or_gt_of_ne hji with hlt | hgt
          · rw [ih j hlt, zero_mul]
          · rw [coeff_gammaBasis_of_lt hgt, mul_zero]
        · exact fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h
      exact hsingle.symm.trans hc
    · exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- Injectivity of `Polynomial.gammaPolyExpand n` on polynomials of degree at most `n / 2`. -/
theorem gammaPolyExpand_injective {n : ℕ} {g₁ g₂ : R[X]}
    (hg₁ : g₁.natDegree ≤ n / 2) (hg₂ : g₂.natDegree ≤ n / 2)
    (heq : gammaPolyExpand n g₁ = gammaPolyExpand n g₂) : g₁ = g₂ :=
  sub_eq_zero.mp (eq_zero_of_gammaPolyExpand_eq_zero
    ((natDegree_sub_le g₁ g₂).trans (max_le hg₁ hg₂))
    (by rw [gammaPolyExpand_sub, heq, sub_self]))

/-- Every polynomial `p : R[X]` reciprocal at formal degree `n` equals the `γ`-expansion of
`polyGamma n p`. -/
theorem gammaPolyExpand_polyGamma_of_isReciprocalAt {n : ℕ} {p : R[X]}
    (hp : p.IsReciprocalAt n) : gammaPolyExpand n (polyGamma n p) = p := by
  have hlow : ∀ k, 2 * k ≤ n → (gammaPolyExpand n (polyGamma n p)).coeff k = p.coeff k :=
    fun k hk ↦ by
      rw [gammaPolyExpand_def, finsetSum_coeff]
      have htrunc :
          ∑ j ∈ Finset.range (n / 2 + 1),
              (C ((polyGamma n p).coeff j) * gammaBasis R n j).coeff k =
            ∑ j ∈ Finset.range (k + 1),
              polyGammaCoeff n p j * ((n - 2 * j).choose (k - j) : R) := by
        rw [← Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ n / 2 + 1))]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [coeff_C_mul, coeff_polyGamma, coeff_gammaBasis, ite_eq_left hjk]
        · intro j _ hnot
          have hkj : k < j := by by_contra h; exact hnot (Finset.mem_range.mpr (by omega))
          rw [coeff_C_mul, coeff_gammaBasis_of_lt hkj, mul_zero]
      rw [htrunc, Finset.sum_range_succ, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one,
        mul_one, polyGammaCoeff_of_le p hk]
      ring
  ext k
  by_cases hkn : k ≤ n
  · by_cases h2k : 2 * k ≤ n
    · exact hlow k h2k
    · rw [(isReciprocalAt_gammaPolyExpand n (polyGamma n p)).coeff_sub hkn, hp.coeff_sub hkn]
      exact hlow (n - k) (by omega)
  · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_gammaPolyExpand_le n _).trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt (hp.natDegree_le.trans_lt (by omega))]

/-- Uniqueness of the `γ`-polynomial: if `g.natDegree ≤ n / 2` and `gammaPolyExpand n g = p`, then
`g = polyGamma n p`. -/
theorem eq_polyGamma_of_gammaPolyExpand_eq {n : ℕ} {g p : R[X]}
    (hg : g.natDegree ≤ n / 2) (heq : gammaPolyExpand n g = p) : g = polyGamma n p :=
  gammaPolyExpand_injective hg (natDegree_polyGamma_le n p)
    (by
      rw [heq,
        gammaPolyExpand_polyGamma_of_isReciprocalAt (heq ▸ isReciprocalAt_gammaPolyExpand n g)])

/-- Multiplicativity of `Polynomial.polyGamma` on fixed-degree reciprocal polynomials. -/
theorem polyGamma_mul {m n : ℕ} {p q : R[X]}
    (hp : p.IsReciprocalAt m) (hq : q.IsReciprocalAt n) :
    polyGamma (m + n) (p * q) = polyGamma m p * polyGamma n q := by
  symm
  refine eq_polyGamma_of_gammaPolyExpand_eq ?_ ?_
  · exact natDegree_mul_le.trans
      ((add_le_add (natDegree_polyGamma_le m p) (natDegree_polyGamma_le n q)).trans (by omega))
  · rw [gammaPolyExpand_mul (natDegree_polyGamma_le m p) (natDegree_polyGamma_le n q),
      gammaPolyExpand_polyGamma_of_isReciprocalAt hp,
      gammaPolyExpand_polyGamma_of_isReciprocalAt hq]

/-- Multiplying a degree-`n` reciprocal polynomial by `1 + X` leaves `polyGamma` unchanged at
formal degree `n + 1`. -/
theorem polyGamma_one_add_X_mul {n : ℕ} {p : R[X]} (hp : p.IsReciprocalAt n) :
    polyGamma (n + 1) ((1 + X) * p) = polyGamma n p := by
  symm
  refine eq_polyGamma_of_gammaPolyExpand_eq ((natDegree_polyGamma_le n p).trans (by omega)) ?_
  rw [← one_add_X_mul_gammaPolyExpand (natDegree_polyGamma_le n p),
    gammaPolyExpand_polyGamma_of_isReciprocalAt hp]

/-- Multiplying a degree-`n` reciprocal polynomial by `X` multiplies `polyGamma` by `X` at formal
degree `n + 2`. -/
theorem polyGamma_X_mul {n : ℕ} {p : R[X]} (hp : p.IsReciprocalAt n) :
    polyGamma (n + 2) (X * p) = X * polyGamma n p := by
  symm
  refine eq_polyGamma_of_gammaPolyExpand_eq ?_ ?_
  · calc (X * polyGamma n p).natDegree
        ≤ (X : R[X]).natDegree + (polyGamma n p).natDegree := natDegree_mul_le
      _ ≤ 1 + n / 2 := add_le_add natDegree_X_le (natDegree_polyGamma_le n p)
      _ = (n + 2) / 2 := by omega
  · rw [gammaPolyExpand_X_mul (by omega : 2 ≤ n + 2), Nat.add_sub_cancel,
      gammaPolyExpand_polyGamma_of_isReciprocalAt hp]

/-- **Charney–Davis evaluation of `gammaPolyExpand`**: evaluating `gammaPolyExpand (2 * m) g` at
`-1` isolates `(-1) ^ m * g.coeff m`. -/
theorem eval_neg_one_gammaPolyExpand_even (m : ℕ) (g : R[X]) :
    (gammaPolyExpand (2 * m) g).eval (-1) = (-1 : R) ^ m * g.coeff m := by
  have hdiv : 2 * m / 2 = m := by omega
  rw [gammaPolyExpand_def, hdiv, ← coe_evalRingHom, map_sum, Finset.sum_eq_single m]
  · rw [coe_evalRingHom, gammaBasis_def, Nat.sub_self, pow_zero, mul_one,
      eval_mul, eval_C, eval_pow, eval_X, mul_comm]
  · intro i hi him
    have hlt : i < m := by have := Finset.mem_range.mp hi; omega
    rw [coe_evalRingHom, gammaBasis_def, eval_mul, eval_mul,
      eval_pow, eval_pow, eval_add, eval_one, eval_X, add_neg_cancel,
      zero_pow (by omega : 2 * m - 2 * i ≠ 0), mul_zero, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) h

/-- **Charney–Davis identity**: for any polynomial `p : R[X]` reciprocal at even formal degree
`2 * m`, `p.eval (-1) = (-1) ^ m * polyGammaCoeff (2 * m) p m`. -/
theorem IsReciprocalAt.eval_neg_one_even {m : ℕ} {p : R[X]} (hp : p.IsReciprocalAt (2 * m)) :
    p.eval (-1) = (-1 : R) ^ m * polyGammaCoeff (2 * m) p m := by
  conv_lhs => rw [← gammaPolyExpand_polyGamma_of_isReciprocalAt hp]
  rw [eval_neg_one_gammaPolyExpand_even, coeff_polyGamma]

end PolyGammaCommRing

/-! ### 2. Extensions of `γ`-positivity, strict `γ`-positivity, and Charney–Davis inequalities -/

/-- Every `γ`-positive polynomial at formal degree `n` is reciprocal at formal degree `n`. -/
theorem IsGammaPositiveAt.isReciprocalAt {R : Type*} [Semiring R] [PartialOrder R] {n : ℕ}
    {p : R[X]} (hp : p.IsGammaPositiveAt n) : p.IsReciprocalAt n := by
  obtain ⟨γ, _, rfl⟩ := hp
  exact isReciprocalAt_gammaExpand n γ

section GammaPositivityCommRingPartialOrder

variable {R : Type*} [CommRing R] [PartialOrder R]

/-- Characterization of `Polynomial.IsGammaPositiveAt` via existence of a nonnegative-coefficient
`γ`-polynomial of degree at most `n / 2`. -/
theorem isGammaPositiveAt_iff_exists_gammaPolyExpand {n : ℕ} {p : R[X]} :
    p.IsGammaPositiveAt n ↔
      ∃ g : R[X], g.natDegree ≤ n / 2 ∧ (∀ i, 0 ≤ g.coeff i) ∧ gammaPolyExpand n g = p := by
  rw [isGammaPositiveAt_iff]
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    let g : R[X] := ∑ j ∈ Finset.range (n / 2 + 1), C (γ j) * X ^ j
    have hg_coeff : ∀ i, g.coeff i = if i ≤ n / 2 then γ i else 0 := fun i ↦ by
      rw [finsetSum_coeff]
      simp only [coeff_C_mul_X_pow]
      by_cases hi : i ≤ n / 2
      · rw [ite_eq_left hi, Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji.symm]
        · exact fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h
      · rw [ite_eq_right hi, Finset.sum_eq_zero]
        intro j hj; simp [show i ≠ j by have := Finset.mem_range.mp hj; omega]
    have hg_deg : g.natDegree ≤ n / 2 :=
      natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ by rw [hg_coeff, ite_eq_right (by omega)]
    have hg_nn : ∀ i, 0 ≤ g.coeff i := fun i ↦ by
      rw [hg_coeff]; split_ifs with hi
      · exact hγ i hi
      · exact le_rfl
    have h_eq : gammaPolyExpand n g = gammaExpand n γ := by
      rw [gammaPolyExpand_def, gammaExpand_def]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [hg_coeff, ite_eq_left hj']
    exact ⟨g, hg_deg, hg_nn, h_eq⟩
  · rintro ⟨g, _, hg_nn, rfl⟩
    exact ⟨fun j ↦ g.coeff j, fun j _ ↦ hg_nn j, gammaPolyExpand_eq_gammaExpand n g⟩

/-- Characterization of `Polynomial.IsGammaPositiveAt` via fixed-degree reciprocity and
nonnegativity of all extracted `γ`-coefficients `polyGammaCoeff n p i`. -/
theorem isGammaPositiveAt_iff_polyGammaCoeff_nonneg {n : ℕ} {p : R[X]} :
    p.IsGammaPositiveAt n ↔ p.IsReciprocalAt n ∧ ∀ i : ℕ, 0 ≤ polyGammaCoeff n p i := by
  rw [isGammaPositiveAt_iff_exists_gammaPolyExpand]
  refine ⟨?_, fun ⟨hrec, hnn⟩ ↦ ⟨polyGamma n p, natDegree_polyGamma_le n p,
    fun i ↦ coeff_polyGamma n p i ▸ hnn i, gammaPolyExpand_polyGamma_of_isReciprocalAt hrec⟩⟩
  rintro ⟨g, hg_deg, hg_nn, rfl⟩
  have hpg : g = polyGamma n (gammaPolyExpand n g) := eq_polyGamma_of_gammaPolyExpand_eq hg_deg rfl
  exact ⟨isReciprocalAt_gammaPolyExpand n g,
    fun i ↦ by rw [← coeff_polyGamma, ← hpg]; exact hg_nn i⟩

/-- Nonnegativity of the `i`-th `γ`-coefficient under `Polynomial.IsGammaPositiveAt`. -/
theorem IsGammaPositiveAt.polyGammaCoeff_nonneg {n : ℕ} {p : R[X]} (hp : p.IsGammaPositiveAt n)
    (i : ℕ) : 0 ≤ polyGammaCoeff n p i :=
  (isGammaPositiveAt_iff_polyGammaCoeff_nonneg.mp hp).2 i

/-- **Charney–Davis inequality** for `γ`-positive polynomials at even formal degree `2 * m`:
`0 ≤ (-1) ^ m * p.eval (-1)`. -/
theorem IsGammaPositiveAt.charneyDavis_nonneg {m : ℕ} {p : R[X]}
    (hp : p.IsGammaPositiveAt (2 * m)) : 0 ≤ (-1 : R) ^ m * p.eval (-1) := by
  rw [hp.isReciprocalAt.eval_neg_one_even, ← mul_assoc, ← pow_add, ← two_mul, pow_mul,
    neg_one_sq, one_pow, one_mul]
  exact hp.polyGammaCoeff_nonneg m

end GammaPositivityCommRingPartialOrder

/-- Every `gammaBasis R n i` with `2 * i ≤ n` over a partially ordered semiring is Lefschetz at
formal degree `n`. -/
theorem isLefschetzAt_gammaBasis (R : Type*) [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {n i : ℕ} (hi : 2 * i ≤ n) : PaperLib.Polynomial.IsLefschetzAt n (gammaBasis R n i) := by
  have hpos : (gammaBasis R n i).IsGammaPositiveAt n := by
    let γ : ℕ → R := fun j ↦ if j = i then 1 else 0
    have heq : gammaExpand n γ = gammaBasis R n i := by
      rw [gammaExpand_def, Finset.sum_eq_single i]
      · simp [γ]
      · intro j _ hji; simp [γ, hji]
      · exact fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h
    rw [← heq]
    refine isGammaPositiveAt_gammaExpand_of_nonneg fun j _ ↦ ?_
    dsimp only [γ]; split_ifs <;> [exact zero_le_one; exact le_rfl]
  exact hpos.isLefschetzAt

section StrictGammaPositivityPreorder

variable {R : Type*} [CommRing R] [Preorder R]

/-- A polynomial `p : R[X]` over a preordered commutative ring `R` is strictly `γ`-positive at
formal degree `n` if `p` is reciprocal at formal degree `n` and `0 < polyGammaCoeff n p i` for
every `i ≤ n / 2`. -/
def IsStrictGammaPositiveAt (n : ℕ) (p : R[X]) : Prop :=
  p.IsReciprocalAt n ∧ ∀ i ≤ n / 2, 0 < polyGammaCoeff n p i

theorem isStrictGammaPositiveAt_def (n : ℕ) (p : R[X]) :
    p.IsStrictGammaPositiveAt n = (p.IsReciprocalAt n ∧ ∀ i ≤ n / 2, 0 < polyGammaCoeff n p i) :=
  rfl

@[simp, grind =]
theorem isStrictGammaPositiveAt_iff {n : ℕ} {p : R[X]} :
    p.IsStrictGammaPositiveAt n ↔ p.IsReciprocalAt n ∧ ∀ i ≤ n / 2, 0 < polyGammaCoeff n p i :=
  Iff.rfl

/-- Extract fixed-degree reciprocity from `IsStrictGammaPositiveAt`. -/
lemma IsStrictGammaPositiveAt.isReciprocalAt {n : ℕ} {p : R[X]}
    (hp : p.IsStrictGammaPositiveAt n) : p.IsReciprocalAt n := hp.1

/-- Strict positivity of the `i`-th `γ`-coefficient (`i ≤ n / 2`) under
`IsStrictGammaPositiveAt`. -/
lemma IsStrictGammaPositiveAt.polyGammaCoeff_pos {n : ℕ} {p : R[X]}
    (hp : p.IsStrictGammaPositiveAt n) {i : ℕ} (hi : i ≤ n / 2) :
    0 < polyGammaCoeff n p i := hp.2 i hi

/-- Characterization of `IsStrictGammaPositiveAt` via existence of a strictly positive
`γ`-polynomial of degree at most `n / 2`. -/
theorem isStrictGammaPositiveAt_iff_exists_gammaPolyExpand {n : ℕ} {p : R[X]} :
    p.IsStrictGammaPositiveAt n ↔
      ∃ g : R[X], g.natDegree ≤ n / 2 ∧ (∀ i ≤ n / 2, 0 < g.coeff i) ∧
        gammaPolyExpand n g = p := by
  refine ⟨fun hp ↦ ⟨polyGamma n p, natDegree_polyGamma_le n p,
    fun i hi ↦ coeff_polyGamma n p i ▸ hp.polyGammaCoeff_pos hi,
    gammaPolyExpand_polyGamma_of_isReciprocalAt hp.isReciprocalAt⟩, ?_⟩
  rintro ⟨g, hg_deg, hg_pos, rfl⟩
  have hpg : g = polyGamma n (gammaPolyExpand n g) := eq_polyGamma_of_gammaPolyExpand_eq hg_deg rfl
  exact ⟨isReciprocalAt_gammaPolyExpand n g,
    fun i hi ↦ by rw [← coeff_polyGamma, ← hpg]; exact hg_pos i hi⟩

/-- Every polynomial strictly `γ`-positive at formal degree `n` has exact natural degree `n`. -/
theorem IsStrictGammaPositiveAt.natDegree_eq {n : ℕ} {p : R[X]}
    (hp : p.IsStrictGammaPositiveAt n) : p.natDegree = n := by
  have hc0 : 0 < p.coeff 0 := polyGammaCoeff_zero n p ▸ hp.polyGammaCoeff_pos (Nat.zero_le _)
  exact hp.isReciprocalAt.natDegree_eq_of_coeff_zero_ne_zero hc0.ne'

/-- Every polynomial strictly `γ`-positive at formal degree `n` is self-reciprocal. -/
theorem IsStrictGammaPositiveAt.isSelfReciprocal {n : ℕ} {p : R[X]}
    (hp : p.IsStrictGammaPositiveAt n) : p.IsSelfReciprocal := by
  have hc0 : 0 < p.coeff 0 := polyGammaCoeff_zero n p ▸ hp.polyGammaCoeff_pos (Nat.zero_le _)
  exact hp.isReciprocalAt.isSelfReciprocal_of_coeff_zero_ne_zero hc0.ne'

/-- **Strict Charney–Davis inequality**: if `p` is strictly `γ`-positive at even formal degree
`2 * m`, then `0 < (-1) ^ m * p.eval (-1)`. -/
theorem IsStrictGammaPositiveAt.charneyDavis_pos {m : ℕ} {p : R[X]}
    (hp : p.IsStrictGammaPositiveAt (2 * m)) : 0 < (-1 : R) ^ m * p.eval (-1) := by
  rw [hp.isReciprocalAt.eval_neg_one_even, ← mul_assoc, ← pow_add, ← two_mul, pow_mul,
    neg_one_sq, one_pow, one_mul]
  exact hp.polyGammaCoeff_pos (by omega : m ≤ 2 * m / 2)

end StrictGammaPositivityPreorder

/-- Every polynomial strictly `γ`-positive at formal degree `n` is `γ`-positive at formal degree
`n`. -/
theorem IsStrictGammaPositiveAt.isGammaPositiveAt {R : Type*} [CommRing R] [PartialOrder R]
    {n : ℕ} {p : R[X]} (hp : p.IsStrictGammaPositiveAt n) : p.IsGammaPositiveAt n :=
  isGammaPositiveAt_iff_polyGammaCoeff_nonneg.mpr
    ⟨hp.isReciprocalAt, fun i ↦ if hi : i ≤ n / 2 then (hp.polyGammaCoeff_pos hi).le
      else by rw [polyGammaCoeff_eq_zero_of_gt p (not_le.mp hi)]⟩

section GammaPositivityStrictOrderedRing

variable {R : Type*} [CommRing R] [PartialOrder R] [IsStrictOrderedRing R]

/-- Over a strictly ordered commutative ring, every polynomial strictly `γ`-positive at formal
degree `n` has strictly positive coefficients `0 < p.coeff k` for all `k ≤ n`. -/
theorem IsStrictGammaPositiveAt.coeff_pos {n : ℕ} {p : R[X]}
    (hp : p.IsStrictGammaPositiveAt n) {k : ℕ} (hk : k ≤ n) : 0 < p.coeff k := by
  rw [← gammaPolyExpand_polyGamma_of_isReciprocalAt hp.isReciprocalAt, gammaPolyExpand_def,
    finsetSum_coeff]
  have h0_pos : 0 < (C ((polyGamma n p).coeff 0) * gammaBasis R n 0).coeff k := by
    rw [coeff_C_mul, coeff_polyGamma, coeff_gammaBasis, ite_eq_left (Nat.zero_le k)]
    simp only [mul_zero, Nat.sub_zero]
    exact mul_pos (hp.polyGammaCoeff_pos (Nat.zero_le _)) (Nat.cast_pos.mpr (Nat.choose_pos hk))
  have hnn : ∀ i ∈ Finset.range (n / 2 + 1),
      0 ≤ (C ((polyGamma n p).coeff i) * gammaBasis R n i).coeff k := fun i _ ↦ by
    rw [coeff_C_mul, coeff_polyGamma, coeff_gammaBasis]
    split_ifs
    · exact mul_nonneg (hp.isGammaPositiveAt.polyGammaCoeff_nonneg i) (Nat.cast_nonneg _)
    · rw [mul_zero]
  exact lt_of_lt_of_le h0_pos (Finset.single_le_sum hnn (Finset.mem_range.mpr (Nat.succ_pos _)))

/-- Product closure of strict `γ`-positivity whenever at least one formal degree is even. -/
theorem IsStrictGammaPositiveAt.mul_of_even {m n : ℕ} {p q : R[X]}
    (hp : p.IsStrictGammaPositiveAt m) (hq : q.IsStrictGammaPositiveAt n)
    (heven : Even m ∨ Even n) : (p * q).IsStrictGammaPositiveAt (m + n) := by
  have hdiv : (m + n) / 2 = m / 2 + n / 2 := by rcases heven with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> omega
  refine ⟨hp.isReciprocalAt.mul hq.isReciprocalAt, fun k hk ↦ ?_⟩
  rw [hdiv] at hk
  rw [← coeff_polyGamma, polyGamma_mul hp.isReciprocalAt hq.isReciprocalAt, coeff_mul]
  set a := min k (m / 2); set b := k - a
  have hab : (a, b) ∈ Finset.antidiagonal k := Finset.mem_antidiagonal.mpr (by omega)
  have hpos : 0 < (polyGamma m p).coeff a * (polyGamma n q).coeff b := by
    rw [coeff_polyGamma, coeff_polyGamma]
    exact mul_pos (hp.polyGammaCoeff_pos (min_le_right k (m / 2)))
      (hq.polyGammaCoeff_pos (by omega))
  have hnn : ∀ x ∈ Finset.antidiagonal k,
      0 ≤ (polyGamma m p).coeff x.1 * (polyGamma n q).coeff x.2 := fun x _ ↦ by
    rw [coeff_polyGamma, coeff_polyGamma]
    exact mul_nonneg (hp.isGammaPositiveAt.polyGammaCoeff_nonneg x.1)
      (hq.isGammaPositiveAt.polyGammaCoeff_nonneg x.2)
  exact lt_of_lt_of_le hpos (Finset.single_le_sum hnn hab)

end GammaPositivityStrictOrderedRing

/-! ### 3. Quadratic reciprocal pairs, elementary symmetric formulas, and real-rooted positivity -/

section EvenNonVanishingField

private lemma exists_eq_X_add_one_mul_selfReciprocal {K : Type*} [Field K] {p : K[X]}
    (hp0 : p ≠ 0) (hp : p.IsSelfReciprocal) (hev : p.eval (-1) = 0) :
    ∃ q : K[X], q ≠ 0 ∧ p = (X + 1) * q ∧ p.natDegree = q.natDegree + 1 ∧ q.IsSelfReciprocal := by
  have hX1 : (X + 1 : K[X]) = X - C (-1) := by simp [sub_eq_add_neg]
  obtain ⟨q, hq⟩ := hX1 ▸ dvd_iff_isRoot.mpr hev
  have hmon : (X + 1 : K[X]).Monic := by rw [← C_1]; exact monic_X_add_C 1
  have hq0 : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hp0)
  have hdeg : p.natDegree = q.natDegree + 1 := by
    rw [hq, hmon.natDegree_mul' hq0, ← C_1, natDegree_X_add_C, add_comm]
  have hq_sr : q.IsSelfReciprocal := by
    rw [isSelfReciprocal_iff]
    have hrev := hp.reverse_eq
    rw [hq, reverse_mul_of_domain, isSelfReciprocal_X_add_one.reverse_eq] at hrev
    exact mul_left_cancel₀ hmon.ne_zero hrev
  exact ⟨q, hq0, hq, hdeg, hq_sr⟩

/-- Over any field `K`, a nonzero self-reciprocal polynomial of even degree whose roots in `K` are
simple (`p.roots.Nodup`) cannot vanish at `-1`. -/
theorem IsSelfReciprocal.eval_neg_one_ne_zero_of_even_of_nodup_roots {K : Type*} [Field K]
    {p : K[X]} (hp0 : p ≠ 0) (hp : p.IsSelfReciprocal) (heven : Even p.natDegree)
    (hnd : p.roots.Nodup) : p.eval (-1) ≠ 0 := fun hev ↦ by
  obtain ⟨q, hq0, hq, hdeg, hq_sr⟩ := exists_eq_X_add_one_mul_selfReciprocal hp0 hp hev
  obtain ⟨m, hm⟩ := heven
  have hq_root : (-1 : K) ∈ q.roots :=
    (mem_roots hq0).mpr (hq_sr.eval_neg_one_eq_zero_of_odd ⟨m - 1, by omega⟩)
  have hp_roots : p.roots = (-1 : K) ::ₘ q.roots := by
    have hX1 : (X + 1 : K[X]) = X - C (-1) := by simp [sub_eq_add_neg]
    rw [hq, hX1, roots_mul (mul_ne_zero (X_sub_C_ne_zero (-1)) hq0), roots_X_sub_C,
      Multiset.singleton_add]
  rw [hp_roots, Multiset.nodup_cons] at hnd
  exact hnd.1 hq_root

/-- Over any field `K`, for `lam ≠ 0`, `(X + C lam) * (X + C lam⁻¹)` equals
`(1 + X) ^ 2 + C (lam + lam⁻¹ - 2) * X`. -/
theorem X_add_C_mul_X_add_C_inv_eq {K : Type*} [Field K] {lam : K} (hlam : lam ≠ 0) :
    (X + C lam) * (X + C lam⁻¹) = (1 + X) ^ 2 + C (lam + lam⁻¹ - 2) * X := by
  have hmul : C lam * C lam⁻¹ = (1 : K[X]) := by rw [← map_mul, mul_inv_cancel₀ hlam, map_one]
  calc (X + C lam) * (X + C lam⁻¹)
      = X ^ 2 + (C lam + C lam⁻¹) * X + C lam * C lam⁻¹ := by ring
    _ = X ^ 2 + (C lam + C lam⁻¹) * X + 1 := by rw [hmul]
    _ = (1 + X) ^ 2 + (C lam + C lam⁻¹ - C 2) * X := by simp only [map_ofNat]; ring
    _ = (1 + X) ^ 2 + C (lam + lam⁻¹ - 2) * X := by simp [map_sub, map_add]

/-- Square completion `lam + lam⁻¹ - 2 = (lam - 1) ^ 2 / lam` for nonzero `lam` in any field. -/
theorem add_inv_sub_two_eq {K : Type*} [Field K] {lam : K} (hlam : lam ≠ 0) :
    lam + lam⁻¹ - 2 = (lam - 1) ^ 2 / lam :=
  (eq_div_iff hlam).mpr <| by
    calc (lam + lam⁻¹ - 2) * lam
        = lam * lam + lam⁻¹ * lam - 2 * lam := by ring
      _ = (lam - 1) ^ 2 := by rw [inv_mul_cancel₀ hlam]; ring

end EvenNonVanishingField

section QuadraticEsymm

private lemma coeff_multiset_prod_one_add_C_mul_X {R : Type*} [CommSemiring R] (s : Multiset R)
    (i : ℕ) : (s.map fun r ↦ 1 + C r * X).prod.coeff i = s.esymm i := by
  induction s using Multiset.induction_on generalizing i with
  | empty =>
    cases i with
    | zero => simp
    | succ i =>
      have hcard : (0 : Multiset R).card < i + 1 := by simp
      simp [coeff_one, Multiset.esymm_of_card_lt hcard]
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, add_mul, one_mul, mul_assoc,
      mul_comm X (t.map fun r ↦ 1 + C r * X).prod, ← mul_assoc, coeff_add]
    cases i with
    | zero => simp [ih 0]
    | succ i => rw [coeff_mul_X, coeff_C_mul, ih (i + 1), ih i, Multiset.esymm_cons]

private lemma natDegree_prod_one_add_C_mul_X_le {R : Type*} [CommSemiring R] {ι : Type*}
    (s : Finset ι) (δ : ι → R) : (∏ j ∈ s, (1 + C (δ j) * X)).natDegree ≤ s.card :=
  (natDegree_prod_le s _).trans <|
    (Finset.sum_le_sum fun _ _ ↦ (natDegree_add_le _ _).trans
      (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))).trans (by simp)

/-- Extracted `γ`-polynomial at formal degree `2 * m` of
`C c * ∏ j : Fin m, ((1 + X) ^ 2 + C (δ j) * X)`. -/
theorem polyGamma_two_mul_C_mul_prod_quad {R : Type*} [CommRing R] {m : ℕ} (c : R)
    (δ : Fin m → R) :
    polyGamma (2 * m) (C c * ∏ j : Fin m, ((1 + X) ^ 2 + C (δ j) * X)) =
      C c * ∏ j : Fin m, (1 + C (δ j) * X) := by
  symm
  refine eq_polyGamma_of_gammaPolyExpand_eq ?_
    (gammaPolyExpand_two_mul_C_mul_prod_one_add_C_mul_X c δ)
  have hdeg : (C c * ∏ j : Fin m, (1 + C (δ j) * X)).natDegree ≤ m :=
    (natDegree_C_mul_le c _).trans
      ((natDegree_prod_one_add_C_mul_X_le Finset.univ δ).trans (by simp))
  exact hdeg.trans (by omega)

/-- Elementary symmetric formula for the `i`-th `γ`-coefficient of
`C c * ∏ j : Fin m, ((1 + X) ^ 2 + C (δ j) * X)` at formal degree `2 * m`. -/
theorem polyGammaCoeff_two_mul_C_mul_prod_quad {R : Type*} [CommRing R] {m : ℕ} (c : R)
    (δ : Fin m → R) (i : ℕ) :
    polyGammaCoeff (2 * m) (C c * ∏ j : Fin m, ((1 + X) ^ 2 + C (δ j) * X)) i =
      c * (Finset.univ.val.map δ).esymm i := by
  rw [← coeff_polyGamma, polyGamma_two_mul_C_mul_prod_quad, coeff_C_mul]
  congr 1
  rw [Finset.prod_eq_multiset_prod, ← Function.comp_def (fun r ↦ 1 + C r * X) δ,
    ← Multiset.map_map, coeff_multiset_prod_one_add_C_mul_X]

/-- Over `ℝ`, if `0 < lam` and `lam ≠ 1`, then `0 < lam + lam⁻¹ - 2`. -/
theorem add_inv_sub_two_pos_of_pos_of_ne_one {lam : ℝ} (hpos : 0 < lam) (hne : lam ≠ 1) :
    0 < lam + lam⁻¹ - 2 := by
  rw [add_inv_sub_two_eq hpos.ne']
  exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) hpos

/-- Over `ℝ`, if `1 < lam`, then `0 < lam + lam⁻¹ - 2`. -/
theorem add_inv_sub_two_pos_of_one_lt {lam : ℝ} (hlam : 1 < lam) : 0 < lam + lam⁻¹ - 2 :=
  add_inv_sub_two_pos_of_pos_of_ne_one (zero_lt_one.trans hlam) hlam.ne'

end QuadraticEsymm

section RealRootedGamma

private lemma esymm_pos_of_forall_pos (s : Multiset ℝ) (hs : ∀ x ∈ s, 0 < x) :
    (∀ k, 0 ≤ s.esymm k) ∧ ∀ i ≤ s.card, 0 < s.esymm i := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨fun k ↦ ?_, fun i hi ↦ ?_⟩
    · cases k with | zero => simp | succ k => rw [Multiset.esymm_of_card_lt (by simp)]
    · obtain rfl : i = 0 := by simpa using hi
      simp
  | cons a t ih =>
    have ha : 0 < a := hs a (Multiset.mem_cons_self a t)
    obtain ⟨hnn, hpos⟩ := ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    refine ⟨fun k ↦ ?_, fun i hi ↦ ?_⟩
    · cases k with
      | zero => simp
      | succ k => rw [Multiset.esymm_cons]; exact add_nonneg (hnn _) (mul_nonneg ha.le (hnn k))
    · cases i with
      | zero => simp
      | succ i =>
        rw [Multiset.card_cons] at hi; rw [Multiset.esymm_cons]
        exact add_pos_of_nonneg_of_pos (hnn _) (mul_pos ha (hpos i (by omega)))

private lemma esymm_map_pos {m : ℕ} {δ : Fin m → ℝ} (hδ : ∀ j, 0 < δ j) {i : ℕ} (hi : i ≤ m) :
    0 < (Finset.univ.val.map δ).esymm i :=
  (esymm_pos_of_forall_pos _ fun _ hx ↦ by
    rcases Multiset.mem_map.mp hx with ⟨j, _, rfl⟩; exact hδ j).2 i (by simpa using hi)

private lemma isNonposRealRooted_of_mul_right {f q : ℝ[X]} (hfq : (f * q).IsNonposRealRooted)
    (hf : 0 < f.leadingCoeff) : q.IsNonposRealRooted := by
  have hf0 : f ≠ 0 := leadingCoeff_ne_zero.mp hf.ne'
  have hq0 : q ≠ 0 := right_ne_zero_of_mul hfq.ne_zero
  have hqlc : 0 < q.leadingCoeff :=
    pos_of_mul_pos_right (leadingCoeff_mul f q ▸ hfq.leadingCoeff_pos) hf.le
  refine ⟨isPosLeadRealRooted_of_dvd hfq.isPosLeadRealRooted (dvd_mul_left q f) hqlc,
    fun r hr ↦ hfq.root_le_zero ?_⟩
  rw [roots_mul (mul_ne_zero hf0 hq0)]; exact Multiset.mem_add.mpr (Or.inr hr)

private lemma hasSimpleNegRoots_of_mul_right {f q : ℝ[X]} (hfq : (f * q).HasSimpleNegRoots)
    (hf : 0 < f.leadingCoeff) : q.HasSimpleNegRoots := by
  have hf0 : f ≠ 0 := leadingCoeff_ne_zero.mp hf.ne'
  have hq0 : q ≠ 0 := right_ne_zero_of_mul hfq.ne_zero
  have hnp := isNonposRealRooted_of_mul_right hfq.isNonposRealRooted hf
  have hnd := hfq.nodup_roots
  rw [roots_mul (mul_ne_zero hf0 hq0), Multiset.nodup_add] at hnd
  refine ⟨hnp.isPosLeadRealRooted, hnd.2.1, fun r hr ↦ hfq.root_lt_zero ?_⟩
  rw [roots_mul (mul_ne_zero hf0 hq0)]; exact Multiset.mem_add.mpr (Or.inr hr)

private lemma exists_eq_reciprocal_pair_mul_of_root {p : ℝ[X]} (hp0 : p ≠ 0)
    (hsr : p.IsSelfReciprocal) {r : ℝ} (hr0 : r < 0) (hr1 : r ≠ -1) (hev : p.eval r = 0) :
    ∃ q : ℝ[X],
      p = ((X + C (-r)) * (X + C (-r)⁻¹)) * q ∧
      2 ≤ p.natDegree ∧
      q.natDegree = p.natDegree - 2 ∧
      q.leadingCoeff = p.leadingCoeff ∧
      q.IsSelfReciprocal ∧
      (p.IsNonposRealRooted → q.IsNonposRealRooted) ∧
      (p.HasSimpleNegRoots → q.HasSimpleNegRoots) := by
  set μ : ℝ := -r
  have hμ_pos : 0 < μ := neg_pos.mpr hr0
  have hr_ne_inv : r ≠ r⁻¹ := fun heq ↦ by
    have hsq : r * r = 1 := by
      calc r * r = r * r⁻¹ := by nth_rw 2 [heq]
        _ = 1 := mul_inv_cancel₀ hr0.ne
    have hprod0 : (r - 1) * (r + 1) = 0 := by
      have hring : (r - 1) * (r + 1) = r * r - 1 := by ring
      rw [hring, hsq, sub_self]
    rcases mul_eq_zero.mp hprod0 with h1 | h2 <;> [linarith; exact hr1 (by linarith)]
  have hev_inv : p.eval r⁻¹ = 0 := (hsr.eval_inv_eq_zero_iff hr0.ne).mp hev
  obtain ⟨p₁, hp₁⟩ := dvd_iff_isRoot.mpr hev
  have hp₁_ev : p₁.eval r⁻¹ = 0 := by
    have hmul : (r⁻¹ - r) * p₁.eval r⁻¹ = 0 := by
      have h := congr_arg (eval r⁻¹) hp₁
      simpa [eval_mul] using h.symm.trans hev_inv
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hr_ne_inv.symm)
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hp₁_ev
  set F : ℝ[X] := (X + C μ) * (X + C μ⁻¹)
  have hF_eq : (X - C r) * (X - C r⁻¹) = F := by
    have h1 : (X - C r : ℝ[X]) = X + C μ := by simp [μ, sub_eq_add_neg]
    have h2 : (X - C r⁻¹ : ℝ[X]) = X + C μ⁻¹ := by
      have hinv : -r⁻¹ = μ⁻¹ := by simp [μ, inv_neg]
      rw [sub_eq_add_neg, ← map_neg, hinv]
    rw [h1, h2]
  have hp_eq : p = F * q := by rw [hp₁, hq, ← mul_assoc, hF_eq]
  have hF_mon : F.Monic := (monic_X_add_C μ).mul (monic_X_add_C μ⁻¹)
  have hF_deg : F.natDegree = 2 := by
    rw [(monic_X_add_C μ).natDegree_mul (monic_X_add_C μ⁻¹), natDegree_X_add_C, natDegree_X_add_C]
  have hF_sr : F.IsSelfReciprocal := by
    refine (isReciprocalAt_iff_isSelfReciprocal hF_deg).mp ?_
    rw [show F = (X + C μ) * (X + C μ⁻¹) from rfl, X_add_C_mul_X_add_C_inv_eq hμ_pos.ne',
      ← gammaPolyExpand_two_one_add_C_mul_X]
    exact isReciprocalAt_gammaPolyExpand 2 _
  have hq0 : q ≠ 0 := right_ne_zero_of_mul (hp_eq ▸ hp0)
  have hp_deg : p.natDegree = 2 + q.natDegree := by rw [hp_eq, hF_mon.natDegree_mul' hq0, hF_deg]
  have hq_lc : q.leadingCoeff = p.leadingCoeff := by
    rw [hp_eq, leadingCoeff_mul, hF_mon.leadingCoeff, one_mul]
  have hq_sr : q.IsSelfReciprocal := by
    rw [isSelfReciprocal_iff]
    have hrev := hsr.reverse_eq
    rw [hp_eq, reverse_mul_of_domain, hF_sr.reverse_eq] at hrev
    exact mul_left_cancel₀ hF_mon.ne_zero hrev
  have hFlc : 0 < F.leadingCoeff := by rw [hF_mon.leadingCoeff]; exact zero_lt_one
  exact ⟨q, hp_eq, by omega, by omega, hq_lc, hq_sr,
    fun hp_np ↦ isNonposRealRooted_of_mul_right (hp_eq ▸ hp_np) hFlc,
    fun hp_sn ↦ hasSimpleNegRoots_of_mul_right (hp_eq ▸ hp_sn) hFlc⟩

/-- **Reciprocal Pairing and Elementary Symmetric `γ`-Formula**: if `p : ℝ[X]` is self-reciprocal
of even degree `2 * m` with simple negative real roots (`p.HasSimpleNegRoots`), then there exists a
tuple `lam : Fin m → ℝ` with `∀ j, 1 < lam j` such that, setting `δ j := lam j + (lam j)⁻¹ - 2`:
1. `p = C p.leadingCoeff * ∏ j : Fin m, (X + C (lam j)) * (X + C (lam j)⁻¹)`,
2. `∀ j, 0 < δ j` and `p = C p.leadingCoeff * ∏ j : Fin m, ((1 + X) ^ 2 + C (δ j) * X)`,
3. `∀ i, polyGammaCoeff (2 * m) p i = p.leadingCoeff * (Finset.univ.val.map δ).esymm i`, and
4. `p.IsStrictGammaPositiveAt (2 * m)`. -/
theorem HasSimpleNegRoots.exists_lam_eq_prod_reciprocal_pair {p : ℝ[X]} {m : ℕ}
    (hp : p.HasSimpleNegRoots) (hsr : p.IsSelfReciprocal) (hdeg : p.natDegree = 2 * m) :
    ∃ lam : Fin m → ℝ,
      (∀ j, 1 < lam j) ∧
      p = C p.leadingCoeff * ∏ j : Fin m, (X + C (lam j)) * (X + C (lam j)⁻¹) ∧
      (∀ j, 0 < lam j + (lam j)⁻¹ - 2) ∧
      p = C p.leadingCoeff *
        ∏ j : Fin m, ((1 + X) ^ 2 + C (lam j + (lam j)⁻¹ - 2) * X) ∧
      (∀ i, polyGammaCoeff (2 * m) p i =
        p.leadingCoeff * (Finset.univ.val.map (fun j ↦ lam j + (lam j)⁻¹ - 2)).esymm i) ∧
      p.IsStrictGammaPositiveAt (2 * m) := by
  have hpair : ∃ lam : Fin m → ℝ, (∀ j, 1 < lam j) ∧
      p = C p.leadingCoeff * ∏ j : Fin m, (X + C (lam j)) * (X + C (lam j)⁻¹) := by
    induction m generalizing p with
    | zero =>
      refine ⟨Fin.elim0, fun j ↦ j.elim0, ?_⟩
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      rw [Nat.mul_zero] at hdeg
      conv_lhs => rw [eq_C_of_natDegree_eq_zero hdeg]
      rw [leadingCoeff, hdeg]
    | succ m ih =>
      have hcard : 0 < p.roots.card := by
        rw [hp.isPosLeadRealRooted.card_roots_eq_natDegree, hdeg]; omega
      obtain ⟨r₀, hr₀_mem⟩ := Multiset.card_pos_iff_exists_mem.mp hcard
      have hr₀_neg : r₀ < 0 := hp.root_lt_zero hr₀_mem
      have hr₀_ev : p.eval r₀ = 0 := (mem_roots hp.ne_zero).mp hr₀_mem
      have hp_neg1 : p.eval (-1) ≠ 0 :=
        hsr.eval_neg_one_ne_zero_of_even_of_nodup_roots hp.ne_zero ⟨m + 1, by omega⟩ hp.nodup_roots
      have hr₀_ne1 : r₀ ≠ -1 := fun h1 ↦ hp_neg1 (h1 ▸ hr₀_ev)
      set r : ℝ := if r₀ < -1 then r₀ else r₀⁻¹
      have hr_lt : r < -1 := by
        dsimp only [r]; split_ifs with hlt
        · exact hlt
        · have hgt : -1 < r₀ := lt_of_le_of_ne (not_lt.mp hlt) hr₀_ne1.symm
          have hinv : 1 < (-r₀)⁻¹ := (one_lt_inv₀ (neg_pos.mpr hr₀_neg)).mpr (by linarith)
          have hneg : r₀⁻¹ = -((-r₀)⁻¹) := by simp [inv_neg]
          linarith
      have hr_ev : p.eval r = 0 := by
        dsimp only [r]; split_ifs with hlt
        · exact hr₀_ev
        · exact (hsr.eval_inv_eq_zero_iff hr₀_neg.ne).mp hr₀_ev
      obtain ⟨q, hp_eq, _, hq_deg, hq_lc, hq_sr, _, hq_sn⟩ :=
        exists_eq_reciprocal_pair_mul_of_root hp.ne_zero hsr (by linarith : r < 0)
          (by linarith : r ≠ -1) hr_ev
      obtain ⟨lam', hlam', hq_prod⟩ := ih (hq_sn hp) hq_sr (by omega)
      refine ⟨Fin.cons (-r) lam',
        fun j ↦ Fin.cases (by simp only [Fin.cons_zero]; linarith)
          (fun k ↦ by simp only [Fin.cons_succ]; exact hlam' k) j, ?_⟩
      rw [Fin.prod_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]
      rw [← mul_assoc, mul_comm (C p.leadingCoeff), mul_assoc, ← hq_lc, ← hq_prod, hp_eq]
  obtain ⟨lam, hlam, hp_prod⟩ := hpair
  set δ : Fin m → ℝ := fun j ↦ lam j + (lam j)⁻¹ - 2
  have hδ_pos : ∀ j, 0 < δ j := fun j ↦ add_inv_sub_two_pos_of_one_lt (hlam j)
  have hp_quad : p = C p.leadingCoeff * ∏ j : Fin m, ((1 + X) ^ 2 + C (δ j) * X) := by
    conv_lhs => rw [hp_prod]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦
      X_add_C_mul_X_add_C_inv_eq (zero_lt_one.trans (hlam j)).ne'
  have hgamma : ∀ i, polyGammaCoeff (2 * m) p i =
      p.leadingCoeff * (Finset.univ.val.map δ).esymm i := fun i ↦ by
    conv_lhs => rw [hp_quad]
    exact polyGammaCoeff_two_mul_C_mul_prod_quad p.leadingCoeff δ i
  have hrec : p.IsReciprocalAt (2 * m) := (isReciprocalAt_iff_isSelfReciprocal hdeg).mpr hsr
  have hpos : p.IsStrictGammaPositiveAt (2 * m) := ⟨hrec, fun i hi ↦ by
    rw [hgamma i]; exact mul_pos hp.leadingCoeff_pos (esymm_map_pos hδ_pos (by omega))⟩
  exact ⟨lam, hlam, hp_prod, hδ_pos, hp_quad, hgamma, hpos⟩

/-- Factored `γ`-expansion form for an even-degree self-reciprocal polynomial `p : ℝ[X]` with
simple negative real roots: there exist `δ : Fin m → ℝ` with `∀ j, 0 < δ j` such that
`p = gammaPolyExpand (2 * m) (C p.leadingCoeff * ∏ j : Fin m, (1 + C (δ j) * X))`. -/
theorem HasSimpleNegRoots.exists_pos_eq_gammaPolyExpand_prod {p : ℝ[X]} {m : ℕ}
    (hp : p.HasSimpleNegRoots) (hsr : p.IsSelfReciprocal) (hdeg : p.natDegree = 2 * m) :
    ∃ δ : Fin m → ℝ,
      (∀ j, 0 < δ j) ∧
      p = gammaPolyExpand (2 * m) (C p.leadingCoeff * ∏ j : Fin m, (1 + C (δ j) * X)) ∧
      (∀ i, polyGammaCoeff (2 * m) p i = p.leadingCoeff * (Finset.univ.val.map δ).esymm i) := by
  obtain ⟨lam, _, _, hδ_pos, hp_quad, hgamma, _⟩ :=
    hp.exists_lam_eq_prod_reciprocal_pair hsr hdeg
  exact ⟨fun j ↦ lam j + (lam j)⁻¹ - 2, hδ_pos,
    (gammaPolyExpand_two_mul_C_mul_prod_one_add_C_mul_X _ _).trans hp_quad.symm |>.symm, hgamma⟩

/-- **Strict `γ`-Positivity for Simple Negative-Rooted Self-Reciprocal Polynomials**: every
self-reciprocal real polynomial `p` with simple negative real roots is strictly `γ`-positive at
its own degree `p.natDegree` (both for even and odd degree). -/
theorem HasSimpleNegRoots.isStrictGammaPositiveAt {p : ℝ[X]} (hp : p.HasSimpleNegRoots)
    (hsr : p.IsSelfReciprocal) : p.IsStrictGammaPositiveAt p.natDegree := by
  rcases Nat.even_or_odd p.natDegree with ⟨m, hm⟩ | hodd
  · rw [← two_mul] at hm
    obtain ⟨_, _, _, _, _, _, hpos⟩ := hp.exists_lam_eq_prod_reciprocal_pair hsr hm
    rwa [← hm] at hpos
  · obtain ⟨q, hq_eq, hq_deg, ⟨m, hm⟩, hq_sr⟩ := hsr.exists_eq_X_add_one_mul_of_odd hodd
    rw [← two_mul] at hm
    have hX1_lc : 0 < (X + 1 : ℝ[X]).leadingCoeff := by
      rw [← C_1, (monic_X_add_C 1).leadingCoeff]; exact zero_lt_one
    have hq_sn : q.HasSimpleNegRoots := hasSimpleNegRoots_of_mul_right (hq_eq ▸ hp) hX1_lc
    obtain ⟨_, _, _, _, _, _, hq_pos⟩ := hq_sn.exists_lam_eq_prod_reciprocal_pair hq_sr hm
    have hp_deg : p.natDegree = 2 * m + 1 := by obtain ⟨k, hk⟩ := hodd; omega
    rw [hp_deg]
    refine ⟨hp_deg ▸ hsr.isReciprocalAt, fun i hi ↦ ?_⟩
    rw [show p = (1 + X) * q by rw [hq_eq, add_comm], ← coeff_polyGamma,
      polyGamma_one_add_X_mul hq_pos.isReciprocalAt, coeff_polyGamma]
    exact hq_pos.polyGammaCoeff_pos (by omega)

/-- Degree-indexed corollary of `HasSimpleNegRoots.isStrictGammaPositiveAt` when
`p.natDegree = n`. -/
theorem HasSimpleNegRoots.isStrictGammaPositiveAt_of_natDegree_eq {p : ℝ[X]} {n : ℕ}
    (hp : p.HasSimpleNegRoots) (hsr : p.IsSelfReciprocal) (hdeg : p.natDegree = n) :
    p.IsStrictGammaPositiveAt n := hdeg ▸ hp.isStrictGammaPositiveAt hsr

/-- **Brändén–Gal `γ`-Positivity Theorem**: every nonpositive real-rooted polynomial `p : ℝ[X]`
that is reciprocal at formal degree `n` is `γ`-positive at formal degree `n`. -/
theorem IsNonposRealRooted.isGammaPositiveAt {p : ℝ[X]} {n : ℕ}
    (hp : p.IsNonposRealRooted) (hrec : p.IsReciprocalAt n) : p.IsGammaPositiveAt n := by
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    by_cases h0 : p.coeff 0 = 0
    · have hn2 : 2 ≤ n := by
        by_contra hlt
        apply hp.ne_zero
        ext k
        rw [coeff_zero]
        by_cases hkn : k ≤ n
        · rcases k with _ | _ | k
          · exact h0
          · obtain rfl : n = 1 := by omega
            simpa using hrec.coeff_top_eq_coeff_zero.trans h0
          · omega
        · exact coeff_eq_zero_of_natDegree_lt (hrec.natDegree_le.trans_lt (by omega))
      have hp_eq : p = X * p.divX := by
        have hdiv := X_mul_divX_add p; rw [h0, map_zero, add_zero] at hdiv; exact hdiv.symm
      have hq_np : p.divX.IsNonposRealRooted :=
        isNonposRealRooted_of_mul_right (hp_eq ▸ hp) (by simp)
      have hp_gnn := (ih (n - 2) (by omega) hq_np (hrec.divX_of_two_le hn2 h0)).X_mul
      rwa [Nat.sub_add_cancel hn2, ← hp_eq] at hp_gnn
    · have hp_deg : p.natDegree = n := hrec.natDegree_eq_of_coeff_zero_ne_zero h0
      have hsr : p.IsSelfReciprocal := hrec.isSelfReciprocal_of_coeff_zero_ne_zero h0
      by_cases hneg1 : p.eval (-1) = 0
      · obtain ⟨q, _, hq_eq, hdeg1, hq_sr⟩ :=
          exists_eq_X_add_one_mul_selfReciprocal hp.ne_zero hsr hneg1
        have hn1 : 1 ≤ n := by omega
        have hq_deg : q.natDegree = n - 1 := by omega
        have hX1_lc : 0 < (X + 1 : ℝ[X]).leadingCoeff := by
          rw [← C_1, (monic_X_add_C 1).leadingCoeff]; exact zero_lt_one
        have hq_np : q.IsNonposRealRooted := isNonposRealRooted_of_mul_right (hq_eq ▸ hp) hX1_lc
        have h1X : (1 + X : ℝ[X]).IsGammaPositiveAt 1 := by
          simpa only [pow_one] using isGammaPositiveAt_one_add_X_pow ℝ 1
        have hq_gnn := h1X.mul (ih (n - 1) (by omega) hq_np (hq_deg ▸ hq_sr.isReciprocalAt))
        rwa [add_comm 1 X, add_comm 1 (n - 1), Nat.sub_add_cancel hn1, ← hq_eq] at hq_gnn
      · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
        · refine isGammaPositiveAt_iff_polyGammaCoeff_nonneg.mpr ⟨hrec, fun i ↦ ?_⟩
          rcases eq_or_ne i 0 with rfl | hi
          · rw [polyGammaCoeff_zero, ← hp_deg, ← leadingCoeff]; exact hp.leadingCoeff_pos.le
          · rw [polyGammaCoeff_eq_zero_of_gt p (by omega)]
        · have hcard : 0 < p.roots.card := by
            rw [hp.isPosLeadRealRooted.card_roots_eq_natDegree, hp_deg]; exact hn_pos
          obtain ⟨r, hr_mem⟩ := Multiset.card_pos_iff_exists_mem.mp hcard
          have hr_ev : p.eval r = 0 := (mem_roots hp.ne_zero).mp hr_mem
          have hr_ne0 : r ≠ 0 := by rintro rfl; exact h0 (coeff_zero_eq_eval_zero p ▸ hr_ev)
          have hr_lt0 : r < 0 := lt_of_le_of_ne (hp.root_le_zero hr_mem) hr_ne0
          have hr_ne1 : r ≠ -1 := fun hr1 ↦ hneg1 (hr1 ▸ hr_ev)
          obtain ⟨q, hp_eq, hn2, hq_deg, _, hq_sr, hq_np, _⟩ :=
            exists_eq_reciprocal_pair_mul_of_root hp.ne_zero hsr hr_lt0 hr_ne1 hr_ev
          rw [hp_deg] at hn2 hq_deg
          set δ : ℝ := (-r) + (-r)⁻¹ - 2
          have hδ_pos : 0 < δ :=
            add_inv_sub_two_pos_of_pos_of_ne_one (neg_pos.mpr hr_lt0)
              (fun h ↦ hr_ne1 (by linarith))
          have hF_gnn : ((X + C (-r)) * (X + C (-r)⁻¹)).IsGammaPositiveAt 2 := by
            rw [X_add_C_mul_X_add_C_inv_eq (neg_pos.mpr hr_lt0).ne',
              ← gammaPolyExpand_two_one_add_C_mul_X]
            refine isGammaPositiveAt_iff_exists_gammaPolyExpand.mpr
              ⟨1 + C δ * X, (natDegree_add_le _ _).trans (max_le (by simp)
                ((natDegree_C_mul_le _ _).trans natDegree_X_le)), fun i ↦ ?_, rfl⟩
            rcases i with _ | _ | i
            · simp
            · simp [coeff_one, hδ_pos.le]
            · simp [coeff_one]
          have hq_gnn : q.IsGammaPositiveAt (n - 2) :=
            ih (n - 2) (by omega) (hq_np hp) (hq_deg ▸ hq_sr.isReciprocalAt)
          simpa only [Nat.add_sub_of_le hn2, ← hp_eq] using hF_gnn.mul hq_gnn

/-- Every nonpositive real-rooted polynomial reciprocal at formal degree `n` is Lefschetz at
formal degree `n`. -/
theorem IsNonposRealRooted.isLefschetzAt {p : ℝ[X]} {n : ℕ}
    (hp : p.IsNonposRealRooted) (hrec : p.IsReciprocalAt n) :
    PaperLib.Polynomial.IsLefschetzAt n p :=
  (hp.isGammaPositiveAt hrec).isLefschetzAt

/-- **Charney–Davis inequality for real-rooted reciprocal polynomials**: every nonpositive
real-rooted polynomial reciprocal at even formal degree `2 * m` satisfies
`0 ≤ (-1) ^ m * p.eval (-1)`. -/
theorem IsNonposRealRooted.charneyDavis_nonneg {p : ℝ[X]} {m : ℕ}
    (hp : p.IsNonposRealRooted) (hrec : p.IsReciprocalAt (2 * m)) :
    0 ≤ (-1 : ℝ) ^ m * p.eval (-1) :=
  (hp.isGammaPositiveAt hrec).charneyDavis_nonneg

end RealRootedGamma

/-! ### 4. Benchmark examples and hypothesis-sharpness witnesses -/

section Witnesses

private lemma X_add_two_mul_X_add_half_eq_gammaPolyExpand :
    ((X + C 2) * (X + C (1 / 2)) : ℝ[X]) = gammaPolyExpand 2 (1 + C (1 / 2 : ℝ) * X) := by
  have hinv : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := one_div 2
  have hδ : (2 : ℝ) + (2 : ℝ)⁻¹ - 2 = 1 / 2 := by norm_num
  nth_rw 1 [hinv]
  rw [X_add_C_mul_X_add_C_inv_eq (two_ne_zero : (2 : ℝ) ≠ 0), hδ,
    gammaPolyExpand_two_one_add_C_mul_X]

/-- Positive witness: `(X + C 2) * (X + C (1 / 2))` has simple negative real roots. -/
theorem hasSimpleNegRoots_X_add_two_mul_X_add_half :
    ((X + C 2) * (X + C (1 / 2)) : ℝ[X]).HasSimpleNegRoots := by
  have h1 := isPosLeadRealRooted_X_add_C (2 : ℝ)
  have h2 := isPosLeadRealRooted_X_add_C (1 / 2 : ℝ)
  have hsub2 : (X + C 2 : ℝ[X]) = X - C (-2) := by rw [sub_eq_add_neg, ← map_neg]; norm_num
  have hsubh : (X + C (1 / 2) : ℝ[X]) = X - C (-1 / 2) := by
    rw [sub_eq_add_neg, ← map_neg]; congr 2; norm_num
  have hroots : ((X + C 2) * (X + C (1 / 2)) : ℝ[X]).roots = (-2 : ℝ) ::ₘ {(-1 / 2 : ℝ)} := by
    rw [roots_mul (mul_ne_zero h1.ne_zero h2.ne_zero), hsub2, hsubh, roots_X_sub_C, roots_X_sub_C]
    rfl
  refine ⟨isPosLeadRealRooted_mul h1 h2, ?_, fun r hr ↦ ?_⟩
  · rw [hroots, Multiset.nodup_cons]; norm_num
  · rw [hroots, Multiset.mem_cons, Multiset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> norm_num

/-- `(X + C 2) * (X + C (1 / 2))` is self-reciprocal of degree `2`. -/
theorem isSelfReciprocal_X_add_two_mul_X_add_half :
    ((X + C 2) * (X + C (1 / 2)) : ℝ[X]).IsSelfReciprocal := by
  have hdeg : ((X + C 2) * (X + C (1 / 2)) : ℝ[X]).natDegree = 2 := by
    rw [(monic_X_add_C (2 : ℝ)).natDegree_mul (monic_X_add_C (1 / 2 : ℝ)),
      natDegree_X_add_C, natDegree_X_add_C]
  refine (isReciprocalAt_iff_isSelfReciprocal hdeg).mp ?_
  rw [X_add_two_mul_X_add_half_eq_gammaPolyExpand]
  exact isReciprocalAt_gammaPolyExpand 2 _

/-- Constant `γ`-coefficient `γ_{2, 0}((X + 2)(X + 1/2)) = 1`. -/
theorem polyGammaCoeff_two_X_add_two_mul_X_add_half_zero :
    polyGammaCoeff 2 ((X + C 2) * (X + C (1 / 2)) : ℝ[X]) 0 = 1 := by
  rw [polyGammaCoeff_zero, coeff_zero_eq_eval_zero]; norm_num

/-- Linear `γ`-coefficient `γ_{2, 1}((X + 2)(X + 1/2)) = 1 / 2`. -/
theorem polyGammaCoeff_two_X_add_two_mul_X_add_half_one :
    polyGammaCoeff 2 ((X + C 2) * (X + C (1 / 2)) : ℝ[X]) 1 = 1 / 2 := by
  have hpg : polyGamma 2 ((X + C 2) * (X + C (1 / 2)) : ℝ[X]) = 1 + C (1 / 2 : ℝ) * X := by
    symm
    refine eq_polyGamma_of_gammaPolyExpand_eq ?_ X_add_two_mul_X_add_half_eq_gammaPolyExpand.symm
    exact (natDegree_add_le _ _).trans
      (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  rw [← coeff_polyGamma, hpg]; simp [coeff_one]

/-- Positive benchmark witness: `((X + C 2) * (X + C (1 / 2)) : ℝ[X])` satisfies
`IsStrictGammaPositiveAt 2`. -/
theorem isStrictGammaPositiveAt_two_X_add_two_mul_X_add_half :
    ((X + C 2) * (X + C (1 / 2)) : ℝ[X]).IsStrictGammaPositiveAt 2 := by
  have hdeg : ((X + C 2) * (X + C (1 / 2)) : ℝ[X]).natDegree = 2 := by
    rw [(monic_X_add_C (2 : ℝ)).natDegree_mul (monic_X_add_C (1 / 2 : ℝ)),
      natDegree_X_add_C, natDegree_X_add_C]
  exact hasSimpleNegRoots_X_add_two_mul_X_add_half.isStrictGammaPositiveAt_of_natDegree_eq
    isSelfReciprocal_X_add_two_mul_X_add_half hdeg

/-- Sharpness witness 1 (part a): `((X + 1) ^ 2 : ℝ[X])` is self-reciprocal, nonpositive
real-rooted, and `γ`-positive at formal degree `2`. -/
theorem isGammaPositiveAt_two_X_add_one_sq :
    ((X + 1) ^ 2 : ℝ[X]).IsSelfReciprocal ∧
      ((X + 1) ^ 2 : ℝ[X]).IsNonposRealRooted ∧
      ((X + 1) ^ 2 : ℝ[X]).IsGammaPositiveAt 2 := by
  have hnp : ((X + 1) ^ 2 : ℝ[X]).IsNonposRealRooted := by
    rw [sq]; exact isNonposRealRooted_mul isNonposRealRooted_X_add_one isNonposRealRooted_X_add_one
  have hrec : ((X + 1) ^ 2 : ℝ[X]).IsReciprocalAt 2 := by
    simpa using (isReciprocalAt_X_add_one (R := ℝ)).pow 2
  exact ⟨isSelfReciprocal_X_add_one.pow 2, hnp, hnp.isGammaPositiveAt hrec⟩

/-- Linear `γ`-coefficient `γ_{2, 1}((X + 1)^2) = 0`. -/
theorem polyGammaCoeff_two_X_add_one_sq_one :
    polyGammaCoeff 2 ((X + 1) ^ 2 : ℝ[X]) 1 = 0 := by
  have hpg : polyGamma 2 ((X + 1) ^ 2 : ℝ[X]) = 1 := by
    symm
    refine eq_polyGamma_of_gammaPolyExpand_eq (by simp) ?_
    rw [gammaPolyExpand_one, add_comm]
  rw [← coeff_polyGamma, hpg]; simp [coeff_one]

/-- Sharpness witness 1 (part b): `((X + 1) ^ 2 : ℝ[X])` fails strict `γ`-positivity at formal
degree `2` because `-1` is a repeated root (`γ_{2, 1} = 0`). -/
theorem not_isStrictGammaPositiveAt_two_X_add_one_sq :
    ¬ ((X + 1) ^ 2 : ℝ[X]).IsStrictGammaPositiveAt 2 := fun h ↦ by
  have h1 := h.polyGammaCoeff_pos (le_rfl : 1 ≤ 2 / 2)
  rw [polyGammaCoeff_two_X_add_one_sq_one] at h1
  exact lt_irrefl 0 h1

/-- Linear `γ`-coefficient `γ_{2, 1}(X^2 + 1) = -2`. -/
theorem polyGammaCoeff_two_X_sq_add_one_one :
    polyGammaCoeff 2 (X ^ 2 + 1 : ℝ[X]) 1 = -2 := by
  rw [polyGammaCoeff_one _ le_rfl]
  have hc0 : (X ^ 2 + 1 : ℝ[X]).coeff 0 = 1 := by simp
  have hc1 : (X ^ 2 + 1 : ℝ[X]).coeff 1 = 0 := by simp [coeff_one]
  rw [hc0, hc1]; norm_num

/-- Sharpness witness 2: `(X ^ 2 + 1 : ℝ[X])` is self-reciprocal of degree `2` with nonnegative
coefficients, yet fails `IsGammaPositiveAt 2` because it is not real-rooted (`γ_{2, 1} = -2 < 0`).
-/
theorem not_isGammaPositiveAt_two_X_sq_add_one :
    (X ^ 2 + 1 : ℝ[X]).IsSelfReciprocal ∧
      (X ^ 2 + 1 : ℝ[X]).natDegree = 2 ∧
      ¬ (X ^ 2 + 1 : ℝ[X]).IsGammaPositiveAt 2 := by
  have hdeg : (X ^ 2 + 1 : ℝ[X]).natDegree = 2 := by rw [← C_1]; exact natDegree_X_pow_add_C
  refine ⟨(isReciprocalAt_iff_isSelfReciprocal hdeg).mp isReciprocalAt_X_sq_add_one, hdeg,
    fun h ↦ ?_⟩
  have h1 := h.polyGammaCoeff_nonneg 1
  rw [polyGammaCoeff_two_X_sq_add_one_one] at h1; linarith

end Witnesses

end Polynomial
