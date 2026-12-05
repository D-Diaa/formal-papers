module

public import PaperLib.NumberTheory.UnitaryShimura.VerschiebungRankCore.OrdinaryReducedness
public import PaperLib.NumberTheory.UnitaryShimura.VerschiebungRankCore.SemilinearMatrix
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.FieldTheory.Separable

/-!
# Classical Legendre Hasse Polynomial, Finite-Field Witnesses, and Scheme-Theoretic Sharpness

Concrete arithmetic and scheme-theoretic witnesses synthesizing the semilinear Verschiebung matrix
calculus of `SemilinearMatrix` with the universal determinant divisor theory of
`OrdinaryReducedness` (Deuring 1941, Igusa 1958, Katz 1973, Springer LNM 350, Wedhorn 1999,
Goldring--Koskivirta 2019, *Invent. Math.* 217):

1. **Classical Deuring--Igusa--Katz Legendre Hasse polynomial** (`legendreHassePoly`,
   `legendreNegHassePoly`, `legendreHasseMatrix`): explicit truncated hypergeometric polynomial
   $H_p(\lambda) = \sum_{k=0}^{(p-1)/2} \binom{(p-1)/2}{k}^2 \lambda^k$
   in $(\mathbb{Z}/p\mathbb{Z})[\lambda]$,
   monicity and exact degree $(p - 1)/2$ for odd primes $p$, ordinary normalization $H_p(0) = 1$ at
   the degenerate Tate boundary $\lambda = 0$, palindromic coefficient symmetry, reciprocal modular
   involution law $u^{(p-1)/2} H_p(u^{-1}) = H_p(u)$, negated-parameter companion
   $H_p^-(\lambda) = H_p(-\lambda)$, and $1 \times 1$ Hasse--Witt matrix specialization.
2. **Explicit characteristic-$3$, $5$, and $7$ supersingular and ordinary witnesses**
   (`legendreHassePoly_three`, `legendreNegHassePoly_three`, `legendreHassePoly_five`,
   `legendreHassePoly_seven`):
   * $p = 3$: $H_3(X) = 1 + X$ (unique supersingular root $\lambda = 2 \equiv -1$, ordinary witness
     $\lambda = 1$) and negated-model $H_3^-(X) = 1 + 2 X$ (unique supersingular root $\lambda = 1$
     with derivative $2 \ne 0$, ordinary witness $\lambda = 2$), both `Polynomial.Separable`.
   * $p = 5$: $H_5(X) = 1 + 4 X + X^2$ with non-square discriminant $12 \equiv 2 \pmod 5$,
     `Irreducible` and `Polynomial.Separable` over $\mathbb{Z}/5\mathbb{Z}$, ordinary witnesses at
     $\lambda = 2, 3, 4$, and explicit supersingular splitting in
     $\mathbb{F}_{25} = (\mathbb{Z}/5\mathbb{Z})[\sqrt{2}]$.
   * $p = 7$: $H_7(X) = 1 + 2 X + 2 X^2 + X^3 = (X + 1)(X^2 + X + 1)$, `Polynomial.Separable` over
     $\mathbb{Z}/7\mathbb{Z}$, supersingular witness $\lambda = 6 \equiv -1$ with nonvanishing
     derivative, root classification $\{6, 2, 4\}$, and ordinary witnesses $\lambda = 3, 5$.
3. **Unitary PEL rank-$2$ framed matrix stratification witnesses** (`legendreProductMatrix`,
   `pelRankTwoOrdinaryMatrix`, `pelRankTwoAlmostOrdMatrix`, `pelRankTwoSuperspecialMatrix`,
   `pelRankTwo_gauge_strata_separation`): rank-$2$ ordinary, corank-$1$ almost-ordinary
   $\mathrm{diag}(1, 0)$, and corank-$2$ superspecial $0$ witnesses bridging `verschiebungConj`
   minor-rank gauge invariance with `universalHasseDet` and `Localization.Away`.
4. **Scheme-theoretic sharpness counterexample** (`vanishingLocus_universalHasseDet_pow_eq`,
   `not_isReduced_quotient_universalHasseDet_pow_zmod`,
   `scheme_sharpness_thickened_hasse_divisor`): the Frobenius-thickened polynomial
   $\mathcal{D}_r^p \in (\mathbb{Z}/p\mathbb{Z})[X_{i,j}]$ cuts out the exact same set-theoretic
   vanishing locus as $\mathcal{D}_r$ on $K$-points for every reduced
   $(\mathbb{Z}/p\mathbb{Z})$-algebra (including every field extension $K$), yet
   $(\mathbb{Z}/p\mathbb{Z})[X_{i,j}] / (\mathcal{D}_r^p)$ is **not reduced** for any $r \ge 1$ and
   $p \ge 2$, proving that set-theoretic point-vanishing does not imply scheme-theoretic
   reducedness.

## Main declarations

* `NumberTheory.UnitaryShimura.VerschiebungRankLocus.legendreHassePoly`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.degree_legendreHassePoly_odd_prime`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.eval_zero_legendreHassePoly`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.aeval_inv_legendreHassePoly_mul_pow`
* `NumberTheory.UnitaryShimura.VerschiebungRankLocus.legendreNegHassePoly_three_witnesses`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.separable_legendreHassePoly_three`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.discriminant_legendreHassePoly_five_nonSquare`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.irreducible_legendreHassePoly_five`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.separable_legendreHassePoly_five`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.legendreHassePoly_seven_factor_quad`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.separable_legendreHassePoly_seven`
* `NumberTheory.UnitaryShimura.VerschiebungRankLocus.legendreProductMatrix`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.pelRankTwoOrdinaryMatrix_properties`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.pelRankTwoAlmostOrdMatrix_properties`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.pelRankTwoSuperspecialMatrix_properties`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.pelRankTwo_gauge_strata_separation`
* `NumberTheory.UnitaryShimura.VerschiebungRankLocus.vanishingLocus_universalHasseDet_pow_eq`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.scheme_sharpness_thickened_hasse_divisor`
-/

@[expose] public section

namespace NumberTheory.UnitaryShimura.VerschiebungRankLocus

open Finset Matrix

/-! ### Part 1: Classical Deuring--Igusa--Katz Legendre Hasse Polynomial -/

section LegendrePolynomial

/-- The classical Deuring--Igusa--Katz Legendre Hasse polynomial over $\mathbb{Z}/p\mathbb{Z}$:
$H_p(X) = \sum_{k=0}^{(p-1)/2} \binom{(p-1)/2}{k}^2 X^k \in (\mathbb{Z}/p\mathbb{Z})[X]$. -/
noncomputable def legendreHassePoly (p : ℕ) : Polynomial (ZMod p) :=
  ∑ k ∈ Finset.range ((p - 1) / 2 + 1),
    ((Nat.choose ((p - 1) / 2) k : Polynomial (ZMod p)) ^ 2) *
      Polynomial.C (1 : ZMod p) * Polynomial.X ^ k

theorem legendreHassePoly_def (p : ℕ) :
    legendreHassePoly p =
      ∑ k ∈ Finset.range ((p - 1) / 2 + 1),
        ((Nat.choose ((p - 1) / 2) k : Polynomial (ZMod p)) ^ 2) *
          Polynomial.C (1 : ZMod p) * Polynomial.X ^ k := rfl

/-- Simplified monomial expansion of `legendreHassePoly p` using `Polynomial.C`. -/
theorem legendreHassePoly_eq_sum_C_mul_X_pow (p : ℕ) :
    legendreHassePoly p =
      ∑ k ∈ Finset.range ((p - 1) / 2 + 1),
        Polynomial.C ((Nat.choose ((p - 1) / 2) k : ZMod p) ^ 2) * Polynomial.X ^ k := by
  rw [legendreHassePoly]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

/-- Exact $k$-th coefficient of `legendreHassePoly p` for $0 \le k \le (p - 1)/2$. -/
theorem coeff_legendreHassePoly_of_le (p : ℕ) {k : ℕ} (hk : k ≤ (p - 1) / 2) :
    (legendreHassePoly p).coeff k = (Nat.choose ((p - 1) / 2) k : ZMod p) ^ 2 := by
  rw [legendreHassePoly_eq_sum_C_mul_X_pow, Polynomial.finsetSum_coeff]
  have hmem : k ∈ Finset.range ((p - 1) / 2 + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  rw [Finset.sum_eq_single k]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
  · intro j _ hjk
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hjk.symm, mul_zero]
  · intro hnot
    exact False.elim (hnot hmem)

/-- All coefficients of `legendreHassePoly p` strictly above $(p - 1)/2$ vanish. -/
theorem coeff_legendreHassePoly_of_gt (p : ℕ) {k : ℕ} (hk : (p - 1) / 2 < k) :
    (legendreHassePoly p).coeff k = 0 := by
  rw [legendreHassePoly_eq_sum_C_mul_X_pow, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hjk : k ≠ j := by
    have hj_lt : j < (p - 1) / 2 + 1 := Finset.mem_range.mp hj
    omega
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hjk, mul_zero]

/-- Constant coefficient of `legendreHassePoly p` equals $1$ (Tate-curve ordinary normalization). -/
@[scoped simp] theorem coeff_legendreHassePoly_zero (p : ℕ) :
    (legendreHassePoly p).coeff 0 = 1 := by
  rw [coeff_legendreHassePoly_of_le p (Nat.zero_le _)]
  simp

/-- Evaluating `legendreHassePoly p` at the degenerate Tate boundary $\lambda = 0$ yields $1$. -/
@[scoped simp] theorem eval_zero_legendreHassePoly (p : ℕ) :
    (legendreHassePoly p).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_legendreHassePoly_zero]

/-- Algebra-evaluation of `legendreHassePoly p` at $\lambda = 0 \in R$ yields $1 \in R$. -/
@[scoped simp] theorem aeval_zero_legendreHassePoly (p : ℕ) {R : Type*}
    [CommRing R] [Algebra (ZMod p) R] :
    Polynomial.aeval (0 : R) (legendreHassePoly p) = 1 := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, coeff_legendreHassePoly_zero, map_one]

/-- At the Tate boundary $\lambda = 0$, the Legendre Hasse invariant is always a unit. -/
theorem isUnit_eval_zero_legendreHassePoly (p : ℕ) :
    IsUnit ((legendreHassePoly p).eval 0) := by
  rw [eval_zero_legendreHassePoly]
  exact isUnit_one

/-- Top coefficient of `legendreHassePoly p` at index $(p - 1)/2$ equals $1$. -/
@[scoped simp] theorem coeff_legendreHassePoly_top (p : ℕ) :
    (legendreHassePoly p).coeff ((p - 1) / 2) = 1 := by
  rw [coeff_legendreHassePoly_of_le p le_rfl, Nat.choose_self]
  simp

/-- Upper degree bound $\deg(H_p) \le (p - 1)/2$ for all $p \in \mathbb{N}$. -/
theorem degree_legendreHassePoly_le (p : ℕ) :
    (legendreHassePoly p).degree ≤ (((p - 1) / 2 : ℕ) : WithBot ℕ) := by
  rw [Polynomial.degree_le_iff_coeff_zero]
  intro k hk
  have hk_nat : (p - 1) / 2 < k := WithBot.coe_lt_coe.mp hk
  exact coeff_legendreHassePoly_of_gt p hk_nat

/-- Exact degree formula $\deg(H_p) = (p - 1)/2$ whenever $\mathbb{Z}/p\mathbb{Z}$ is nontrivial
(in particular for every prime $p$). -/
theorem degree_legendreHassePoly (p : ℕ) [Nontrivial (ZMod p)] :
    (legendreHassePoly p).degree = (((p - 1) / 2 : ℕ) : WithBot ℕ) := by
  refine le_antisymm (degree_legendreHassePoly_le p) ?_
  refine Polynomial.le_degree_of_ne_zero ?_
  rw [coeff_legendreHassePoly_top]
  exact one_ne_zero

/-- For every odd prime $p$, $H_p(X) \in (\mathbb{Z}/p\mathbb{Z})[X]$ has exact degree $(p - 1)/2$
with $2 \cdot ((p - 1)/2) + 1 = p$. -/
theorem degree_legendreHassePoly_odd_prime (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    (legendreHassePoly p).degree = (((p - 1) / 2 : ℕ) : WithBot ℕ) ∧
      2 * ((p - 1) / 2) + 1 = p := by
  refine ⟨degree_legendreHassePoly p, ?_⟩
  have hodd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp
  omega

/-- Over any nontrivial $\mathbb{Z}/p\mathbb{Z}$, `legendreHassePoly p` is monic and nonzero. -/
theorem monic_legendreHassePoly (p : ℕ) [Nontrivial (ZMod p)] :
    (legendreHassePoly p).Monic := by
  have hdeg := Polynomial.natDegree_eq_of_degree_eq_some (degree_legendreHassePoly p)
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, coeff_legendreHassePoly_top]

theorem legendreHassePoly_ne_zero (p : ℕ) [Nontrivial (ZMod p)] :
    legendreHassePoly p ≠ 0 :=
  (monic_legendreHassePoly p).ne_zero

/-- Palindromic symmetry of the coefficients of `legendreHassePoly p`:
$c_{(p-1)/2 - k} = c_k$ for all $0 \le k \le (p - 1)/2$. -/
theorem coeff_legendreHassePoly_symm (p : ℕ) {k : ℕ} (hk : k ≤ (p - 1) / 2) :
    (legendreHassePoly p).coeff ((p - 1) / 2 - k) = (legendreHassePoly p).coeff k := by
  rw [coeff_legendreHassePoly_of_le p (Nat.sub_le _ _), coeff_legendreHassePoly_of_le p hk,
    Nat.choose_symm hk]

private theorem sum_range_succ_reflect {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    (∑ k ∈ Finset.range (m + 1), f (m - k)) = ∑ k ∈ Finset.range (m + 1), f k := by
  refine Finset.sum_bij (fun k _ ↦ m - k) ?_ ?_ ?_ ?_
  · intro k hk
    have hlt := Finset.mem_range.mp hk
    exact Finset.mem_range.mpr (by omega)
  · intro k₁ hk₁ k₂ hk₂ heq
    have h₁ := Finset.mem_range.mp hk₁
    have h₂ := Finset.mem_range.mp hk₂
    omega
  · intro j hj
    have hj_lt := Finset.mem_range.mp hj
    exact ⟨m - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _
    rfl

/-- **Reciprocal Modular Involution Identity for `legendreHassePoly`**:
for any commutative $(\mathbb{Z}/p\mathbb{Z})$-algebra $R$ and any unit $u \in R^\times$
(corresponding to the Legendre isomorphism $E_\lambda \simeq E_{\lambda^{-1}}$),
$u^{(p - 1)/2} H_p(u^{-1}) = H_p(u)$. -/
theorem aeval_inv_legendreHassePoly_mul_pow (p : ℕ) {R : Type*}
    [CommRing R] [Algebra (ZMod p) R] (u : Rˣ) :
    u.val ^ ((p - 1) / 2) * Polynomial.aeval u.inv (legendreHassePoly p) =
      Polynomial.aeval u.val (legendreHassePoly p) := by
  set m := (p - 1) / 2
  have haeval : ∀ x : R, Polynomial.aeval x (legendreHassePoly p) =
      ∑ k ∈ Finset.range (m + 1),
        algebraMap (ZMod p) R ((Nat.choose m k : ZMod p) ^ 2) * x ^ k := by
    intro x
    rw [legendreHassePoly_eq_sum_C_mul_X_pow, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [m]
  rw [haeval u.inv, haeval u.val, Finset.mul_sum,
    ← sum_range_succ_reflect m (fun k ↦
      algebraMap (ZMod p) R ((Nat.choose m k : ZMod p) ^ 2) * u.val ^ k)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsplit : m = (m - k) + k := (Nat.sub_add_cancel hk_le).symm
  have hpow : u.val ^ m * u.inv ^ k = u.val ^ (m - k) := by
    calc u.val ^ m * u.inv ^ k
        = (u.val ^ (m - k) * u.val ^ k) * u.inv ^ k := by rw [← pow_add, ← hsplit]
      _ = u.val ^ (m - k) * (u.val * u.inv) ^ k := by rw [mul_assoc, ← mul_pow]
      _ = u.val ^ (m - k) := by rw [u.val_inv, one_pow, mul_one]
  rw [Nat.choose_symm hk_le]
  calc u.val ^ m * (algebraMap (ZMod p) R ((Nat.choose m k : ZMod p) ^ 2) * u.inv ^ k)
      = algebraMap (ZMod p) R ((Nat.choose m k : ZMod p) ^ 2) * (u.val ^ m * u.inv ^ k) := by ring
    _ = algebraMap (ZMod p) R ((Nat.choose m k : ZMod p) ^ 2) * u.val ^ (m - k) := by rw [hpow]

/-- Reciprocal invariance of supersingular Legendre roots: $H_p(u^{-1}) = 0 \iff H_p(u) = 0$. -/
theorem aeval_inv_legendreHassePoly_eq_zero_iff (p : ℕ) {R : Type*}
    [CommRing R] [Algebra (ZMod p) R] (u : Rˣ) :
    Polynomial.aeval u.inv (legendreHassePoly p) = 0 ↔
      Polynomial.aeval u.val (legendreHassePoly p) = 0 := by
  have hu : IsUnit (u.val ^ ((p - 1) / 2)) := IsUnit.pow _ u.isUnit
  rw [← aeval_inv_legendreHassePoly_mul_pow p u]
  exact hu.mul_right_eq_zero.symm

/-- Reciprocal invariance of ordinary Legendre parameters:
$H_p(u^{-1}) \in R^\times \iff H_p(u) \in R^\times$. -/
theorem isUnit_aeval_inv_legendreHassePoly_iff (p : ℕ) {R : Type*}
    [CommRing R] [Algebra (ZMod p) R] (u : Rˣ) :
    IsUnit (Polynomial.aeval u.inv (legendreHassePoly p)) ↔
      IsUnit (Polynomial.aeval u.val (legendreHassePoly p)) := by
  have hu : IsUnit (u.val ^ ((p - 1) / 2)) := IsUnit.pow _ u.isUnit
  rw [← aeval_inv_legendreHassePoly_mul_pow p u, IsUnit.mul_iff]
  exact ⟨fun h ↦ ⟨hu, h⟩, fun h ↦ h.2⟩

/-- Negated-parameter Legendre Hasse polynomial $H_p^-(X) := H_p(-X)$ corresponding to the
sign-flipped Legendre curve model $y^2 = x(x - 1)(x + \lambda)$. -/
noncomputable def legendreNegHassePoly (p : ℕ) : Polynomial (ZMod p) :=
  (legendreHassePoly p).comp (-Polynomial.X)

@[scoped simp] theorem eval_legendreNegHassePoly (p : ℕ) (x : ZMod p) :
    (legendreNegHassePoly p).eval x = (legendreHassePoly p).eval (-x) := by
  simp [legendreNegHassePoly]

theorem eval_zero_legendreNegHassePoly (p : ℕ) :
    (legendreNegHassePoly p).eval 0 = 1 := by
  simp

/-- Framed $1 \times 1$ Hasse--Witt matrix $(H_p(\lambda)) \in M_1(R)$ of the Legendre elliptic
curve $E_\lambda$ over a $(\mathbb{Z}/p\mathbb{Z})$-algebra $R$. -/
noncomputable def legendreHasseMatrix (p : ℕ) {R : Type*}
    [CommRing R] [Algebra (ZMod p) R] (lam : R) : Matrix (Fin 1) (Fin 1) R :=
  Matrix.of ![![Polynomial.aeval lam (legendreHassePoly p)]]

@[scoped simp] theorem legendreHasseMatrix_apply (p : ℕ) {R : Type*}
    [CommRing R] [Algebra (ZMod p) R] (lam : R) (i j : Fin 1) :
    legendreHasseMatrix p lam i j = Polynomial.aeval lam (legendreHassePoly p) := by
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  rfl

theorem legendreHasseMatrix_det (p : ℕ) {R : Type*}
    [CommRing R] [Algebra (ZMod p) R] (lam : R) :
    (legendreHasseMatrix p lam).det = Polynomial.aeval lam (legendreHassePoly p) := by
  rw [legendreHasseMatrix, Matrix.det_fin_one]
  rfl

/-- Bridge to `OrdinaryReducedness`: specializing `universalHasseDet 1 (ZMod p)` at
`legendreHasseMatrix p lam` recovers $H_p(\lambda)$. -/
theorem evalMatrixHom_legendreHasseMatrix (p : ℕ) {R : Type*}
    [CommRing R] [Algebra (ZMod p) R] (lam : R) :
    evalMatrixHom (k := ZMod p) (legendreHasseMatrix p lam) (universalHasseDet 1 (ZMod p)) =
      Polynomial.aeval lam (legendreHassePoly p) := by
  rw [evalMatrixHom_universalHasseDet, legendreHasseMatrix_det]

/-- Bridge to `SemilinearMatrix`: under a differential basis change $g \in \mathrm{GL}_1(R)$, the
Legendre Hasse--Witt matrix transforms with Katz modular weight $p - 1$. -/
theorem verschiebungConj_legendreHasseMatrix_det (p : ℕ) [Fact p.Prime] {R : Type*}
    [CommRing R] [CharP R p] [Algebra (ZMod p) R]
    (g : Matrix.GeneralLinearGroup (Fin 1) R) (lam : R) :
    (verschiebungConj p g (legendreHasseMatrix p lam)).det =
      g.val.det ^ (p - 1) * Polynomial.aeval lam (legendreHassePoly p) := by
  rw [verschiebungConj_det, legendreHasseMatrix_det]

/-- Iterated $m$-step Hasse--Witt determinant on `legendreHasseMatrix p lam`. -/
theorem iterHasseMatrix_legendreHasseMatrix_det (p : ℕ) [Fact p.Prime] {R : Type*}
    [CommRing R] [CharP R p] [Algebra (ZMod p) R] (m : ℕ) (lam : R) :
    (iterHasseMatrix p m (legendreHasseMatrix p lam)).det =
      (Polynomial.aeval lam (legendreHassePoly p)) ^ ((p ^ m - 1) / (p - 1)) := by
  rw [iterHasseMatrix_det, legendreHasseMatrix_det]

/-- Bridge to `Localization.Away`: the affine ordinary open locus of `legendreHasseMatrix p lam`
collapses to the empty scheme iff $H_p(\lambda)$ lies in the nilradical of $R$. -/
theorem subsingleton_ordinaryLocus_legendreHasseMatrix_iff (p : ℕ) {R : Type*}
    [CommRing R] [Algebra (ZMod p) R] (lam : R) :
    Subsingleton (Localization.Away (legendreHasseMatrix p lam).det) ↔
      Polynomial.aeval lam (legendreHassePoly p) ∈ nilradical R := by
  rw [subsingleton_localizationAway_det_iff, legendreHasseMatrix_det]

end LegendrePolynomial

/-! ### Part 2: Explicit Characteristic-$3$, $5$, and $7$ Supersingular and Ordinary Witnesses -/

section PrimeWitnesses

local instance instFactPrimeThreeLeg : Fact (Nat.Prime 3) := ⟨by decide⟩

local instance instFactPrimeFiveLeg : Fact (Nat.Prime 5) := ⟨by decide⟩

local instance instFactPrimeSevenLeg : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Over any field $F$, a degree-$2$ polynomial with no roots in $F$ is irreducible in $F[X]$. -/
theorem irreducible_of_degree_eq_two_of_eval_ne_zero {F : Type*} [Field F] {P : Polynomial F}
    (hdeg : P.degree = 2) (hnoroot : ∀ x : F, P.eval x ≠ 0) :
    Irreducible P := by
  have hP0 : P ≠ 0 := by
    intro hz
    rw [hz, Polynomial.degree_zero] at hdeg
    exact absurd hdeg (by decide)
  have hnatP : P.natDegree = 2 := Polynomial.natDegree_eq_of_degree_eq_some hdeg
  refine ⟨fun hu ↦ ?_, fun f g hfg ↦ ?_⟩
  · have h0 := Polynomial.degree_eq_zero_of_isUnit hu
    rw [hdeg] at h0
    exact absurd h0 (by decide)
  · have hf0 : f ≠ 0 := left_ne_zero_of_mul (hfg ▸ hP0)
    have hg0 : g ≠ 0 := right_ne_zero_of_mul (hfg ▸ hP0)
    have hsum : f.natDegree + g.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg, hnatP]
    by_cases hfd0 : f.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hfd0] at hf0 ⊢
      have hc0 : f.coeff 0 ≠ 0 := fun hz ↦ hf0 (by simp [hz])
      exact Or.inl (IsUnit.map Polynomial.C (Ne.isUnit hc0))
    · by_cases hgd0 : g.natDegree = 0
      · rw [Polynomial.eq_C_of_natDegree_eq_zero hgd0] at hg0 ⊢
        have hc0 : g.coeff 0 ≠ 0 := fun hz ↦ hg0 (by simp [hz])
        exact Or.inr (IsUnit.map Polynomial.C (Ne.isUnit hc0))
      · have hfd1 : f.natDegree = 1 := by omega
        have hf_eq : f = Polynomial.C (f.coeff 1) * Polynomial.X + Polynomial.C (f.coeff 0) := by
          ext n
          rcases n with _ | _ | n
          · simp
          · simp
          · have hgt : f.natDegree < n + 2 := by omega
            simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        have hc1 : f.coeff 1 ≠ 0 := by
          rw [← hfd1]
          exact Polynomial.leadingCoeff_ne_zero.mpr hf0
        let root : F := -f.coeff 0 * (f.coeff 1)⁻¹
        have hf_root : f.eval root = 0 := by
          rw [hf_eq]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
            root]
          calc f.coeff 1 * (-f.coeff 0 * (f.coeff 1)⁻¹) + f.coeff 0
              = -f.coeff 0 * (f.coeff 1 * (f.coeff 1)⁻¹) + f.coeff 0 := by ring
            _ = -f.coeff 0 * 1 + f.coeff 0 := by rw [mul_inv_cancel₀ hc1]
            _ = 0 := by ring
        have hP_root : P.eval root = 0 := by
          rw [hfg, Polynomial.eval_mul, hf_root, zero_mul]
        exact False.elim (hnoroot root hP_root)

/-! #### Characteristic $p = 3$ -/

/-- Explicit expansion $H_3(X) = 1 + X$ over $\mathbb{Z}/3\mathbb{Z}$. -/
theorem legendreHassePoly_three :
    legendreHassePoly 3 = 1 + Polynomial.X := by
  have hm : (3 - 1) / 2 = 1 := rfl
  rw [legendreHassePoly_eq_sum_C_mul_X_pow, hm, Finset.sum_range_succ, Finset.sum_range_one]
  have hc0 : ((Nat.choose 1 0 : ZMod 3) ^ 2) = 1 := by decide
  have hc1 : ((Nat.choose 1 1 : ZMod 3) ^ 2) = 1 := by decide
  rw [hc0, hc1]
  simp

/-- Derivative of `legendreHassePoly 3` equals $1$. -/
theorem derivative_legendreHassePoly_three :
    Polynomial.derivative (legendreHassePoly 3) = 1 := by
  rw [legendreHassePoly_three, map_add, Polynomial.derivative_one, Polynomial.derivative_X,
    zero_add]

/-- `legendreHassePoly 3` is separable over $\mathbb{Z}/3\mathbb{Z}$. -/
theorem separable_legendreHassePoly_three :
    (legendreHassePoly 3).Separable := by
  rw [Polynomial.separable_def', derivative_legendreHassePoly_three]
  exact ⟨0, 1, by ring⟩

/-- Supersingular ($\lambda = 2 \equiv -1$) and ordinary ($\lambda = 0, 1$) witnesses for
`legendreHassePoly 3`. -/
theorem legendreHassePoly_three_witnesses :
    (legendreHassePoly 3).eval 2 = 0 ∧
      (Polynomial.derivative (legendreHassePoly 3)).eval 2 = 1 ∧
      (Polynomial.derivative (legendreHassePoly 3)).eval 2 ≠ 0 ∧
      (∀ x : ZMod 3, (legendreHassePoly 3).eval x = 0 ↔ x = 2) ∧
      (legendreHassePoly 3).eval 1 = 2 := by
  rw [derivative_legendreHassePoly_three, legendreHassePoly_three]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]
    decide
  · simp
  · simp only [Polynomial.eval_one]
    decide
  · intro x
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]
    revert x
    decide
  · simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]
    decide

/-- Explicit expansion $H_3^-(X) = 1 + 2 X$ over $\mathbb{Z}/3\mathbb{Z}$ for the negated-parameter
Legendre model $y^2 = x(x - 1)(x + \lambda)$. -/
theorem legendreNegHassePoly_three :
    legendreNegHassePoly 3 = 1 + 2 * Polynomial.X := by
  rw [legendreNegHassePoly, legendreHassePoly_three, Polynomial.add_comp, Polynomial.one_comp,
    Polynomial.X_comp]
  have hneg : (-1 : ZMod 3) = 2 := by decide
  calc (1 : Polynomial (ZMod 3)) + -Polynomial.X
      = 1 + Polynomial.C (-1 : ZMod 3) * Polynomial.X := by simp
    _ = 1 + Polynomial.C 2 * Polynomial.X := by rw [hneg]
    _ = 1 + 2 * Polynomial.X := by rw [map_ofNat]

/-- Derivative of `legendreNegHassePoly 3` equals $2 \in (\mathbb{Z}/3\mathbb{Z})[X]$. -/
theorem derivative_legendreNegHassePoly_three :
    Polynomial.derivative (legendreNegHassePoly 3) = 2 := by
  rw [legendreNegHassePoly_three, ← map_ofNat Polynomial.C 2, map_add,
    Polynomial.derivative_one, Polynomial.derivative_C_mul_X, zero_add, map_ofNat]

/-- `legendreNegHassePoly 3 = 1 + 2 X` is separable over $\mathbb{Z}/3\mathbb{Z}$. -/
theorem separable_legendreNegHassePoly_three :
    (legendreNegHassePoly 3).Separable := by
  rw [Polynomial.separable_def', derivative_legendreNegHassePoly_three]
  refine ⟨0, Polynomial.C 2, ?_⟩
  have h22 : (2 : ZMod 3) * 2 = 1 := by decide
  calc 0 * legendreNegHassePoly 3 + Polynomial.C (2 : ZMod 3) * 2
      = Polynomial.C (2 : ZMod 3) * Polynomial.C 2 := by rw [zero_mul, zero_add, map_ofNat]
    _ = Polynomial.C ((2 : ZMod 3) * 2) := (map_mul Polynomial.C 2 2).symm
    _ = 1 := by rw [h22, map_one]

/-- Unique root $\lambda = 1$ (with derivative $2 \ne 0$) and ordinary witness $\lambda = 2$
(`eval 2 = 2 ≠ 0`) for `legendreNegHassePoly 3 = 1 + 2 X`. -/
theorem legendreNegHassePoly_three_witnesses :
    (legendreNegHassePoly 3).eval 1 = 0 ∧
      (Polynomial.derivative (legendreNegHassePoly 3)).eval 1 = 2 ∧
      (Polynomial.derivative (legendreNegHassePoly 3)).eval 1 ≠ 0 ∧
      (∀ x : ZMod 3, (legendreNegHassePoly 3).eval x = 0 ↔ x = 1) ∧
      (legendreNegHassePoly 3).eval 2 = 2 ∧
      (legendreNegHassePoly 3).eval 2 ≠ 0 := by
  rw [derivative_legendreNegHassePoly_three, legendreNegHassePoly_three]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X]
    decide
  · simp only [Polynomial.eval_ofNat]
  · simp only [Polynomial.eval_ofNat]
    decide
  · intro x
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X]
    revert x
    decide
  · simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X]
    decide
  · simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X]
    decide

/-! #### Characteristic $p = 5$ -/

/-- Explicit expansion $H_5(X) = 1 + 4 X + X^2$ over $\mathbb{Z}/5\mathbb{Z}$
($\binom{2}{1}^2 = 4 \equiv -1 \pmod 5$). -/
theorem legendreHassePoly_five :
    legendreHassePoly 5 = 1 + 4 * Polynomial.X + Polynomial.X ^ 2 := by
  have hm : (5 - 1) / 2 = 2 := rfl
  rw [legendreHassePoly_eq_sum_C_mul_X_pow, hm,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hc0 : ((Nat.choose 2 0 : ZMod 5) ^ 2) = 1 := by decide
  have hc1 : ((Nat.choose 2 1 : ZMod 5) ^ 2) = 4 := by decide
  have hc2 : ((Nat.choose 2 2 : ZMod 5) ^ 2) = 1 := by decide
  rw [hc0, hc1, hc2, map_one, map_ofNat]
  ring

/-- Derivative $H_5'(X) = 4 + 2 X$ over $\mathbb{Z}/5\mathbb{Z}$. -/
theorem derivative_legendreHassePoly_five :
    Polynomial.derivative (legendreHassePoly 5) = 4 + 2 * Polynomial.X := by
  rw [legendreHassePoly_five, ← map_ofNat Polynomial.C 4, map_add, map_add,
    Polynomial.derivative_one, Polynomial.derivative_C_mul_X, Polynomial.derivative_X_sq,
    map_ofNat, map_ofNat]
  ring

/-- Quadratic discriminant $\Delta(H_5) = 4^2 - 4 = 12 \equiv 2 \pmod 5$ is a quadratic
non-residue in $\mathbb{Z}/5\mathbb{Z}$. -/
theorem discriminant_legendreHassePoly_five_nonSquare :
    (4 : ZMod 5) ^ 2 - 4 * 1 * 1 = 2 ∧ ∀ z : ZMod 5, z ^ 2 ≠ 2 := by
  exact ⟨by decide, by decide⟩

/-- `legendreHassePoly 5` has no roots in $\mathbb{Z}/5\mathbb{Z}$, with explicit ordinary values
at $\lambda = 2, 3, 4 \in \mathbb{Z}/5\mathbb{Z}$. -/
theorem legendreHassePoly_five_ordinary_witnesses :
    (∀ x : ZMod 5, (legendreHassePoly 5).eval x ≠ 0) ∧
      (legendreHassePoly 5).eval 2 = 3 ∧
      (legendreHassePoly 5).eval 3 = 2 ∧
      (legendreHassePoly 5).eval 4 = 3 ∧
      IsUnit ((legendreHassePoly 5).eval 2) ∧
      IsUnit ((legendreHassePoly 5).eval 3) ∧
      IsUnit ((legendreHassePoly 5).eval 4) := by
  have heval : ∀ x : ZMod 5, (legendreHassePoly 5).eval x = 1 + 4 * x + x ^ 2 := by
    intro x
    rw [legendreHassePoly_five]
    simp
  have h2 : (legendreHassePoly 5).eval 2 = 3 := by
    rw [heval]
    decide
  have h3 : (legendreHassePoly 5).eval 3 = 2 := by
    rw [heval]
    decide
  have h4 : (legendreHassePoly 5).eval 4 = 3 := by
    rw [heval]
    decide
  refine ⟨?_, h2, h3, h4, ?_, ?_, ?_⟩
  · intro x
    rw [heval]
    revert x
    decide
  · rw [h2]
    exact ⟨⟨3, 2, by decide, by decide⟩, rfl⟩
  · rw [h3]
    exact ⟨⟨2, 3, by decide, by decide⟩, rfl⟩
  · rw [h4]
    exact ⟨⟨3, 2, by decide, by decide⟩, rfl⟩

/-- `legendreHassePoly 5` is irreducible in $(\mathbb{Z}/5\mathbb{Z})[X]$. -/
theorem irreducible_legendreHassePoly_five :
    Irreducible (legendreHassePoly 5) :=
  irreducible_of_degree_eq_two_of_eval_ne_zero (degree_legendreHassePoly 5)
    legendreHassePoly_five_ordinary_witnesses.1

/-- `legendreHassePoly 5` is separable over $\mathbb{Z}/5\mathbb{Z}$ via the explicit B\'ezout
identity $3 H_5(X) + (X + 2) H_5'(X) = 1$. -/
theorem separable_legendreHassePoly_five :
    (legendreHassePoly 5).Separable := by
  rw [Polynomial.separable_def', derivative_legendreHassePoly_five, legendreHassePoly_five]
  refine ⟨Polynomial.C 3, Polynomial.X + Polynomial.C 2, ?_⟩
  simp only [← map_ofNat Polynomial.C 4, ← map_ofNat Polynomial.C 2]
  have hc0 : (3 : ZMod 5) + 2 * 4 = 1 := by decide
  have hc1 : (3 : ZMod 5) * 4 + 4 + 2 * 2 = 0 := by decide
  have hc2 : (3 : ZMod 5) + 2 = 0 := by decide
  calc Polynomial.C (3 : ZMod 5) * (1 + Polynomial.C 4 * Polynomial.X + Polynomial.X ^ 2) +
          (Polynomial.X + Polynomial.C 2) * (Polynomial.C 4 + Polynomial.C 2 * Polynomial.X)
      = Polynomial.C ((3 : ZMod 5) + 2 * 4) +
          Polynomial.C ((3 : ZMod 5) * 4 + 4 + 2 * 2) * Polynomial.X +
          Polynomial.C ((3 : ZMod 5) + 2) * Polynomial.X ^ 2 := by
            simp only [map_add, map_mul]
            ring
    _ = 1 := by
          rw [hc0, hc1, hc2, map_one, map_zero, zero_mul, zero_mul, add_zero, add_zero]

/-- Quadratic field extension $\mathbb{F}_{25} := (\mathbb{Z}/5\mathbb{Z})[\sqrt{2}]$ realized via
`QuadraticAlgebra (ZMod 5) 2 0`. -/
abbrev Fq25Carrier : Type :=
  QuadraticAlgebra (ZMod 5) 2 0

/-- First supersingular Legendre parameter $\lambda_+ = 3 + 3\sqrt{2} \in \mathbb{F}_{25}$ for
$p = 5$ (corresponding to $j = 0 \in \mathbb{F}_5$). -/
def fq25SupersingularPlus : Fq25Carrier :=
  ⟨3, 3⟩

/-- Conjugate supersingular Legendre parameter $\lambda_- = 3 + 2\sqrt{2} \in \mathbb{F}_{25}$ for
$p = 5$. -/
def fq25SupersingularMinus : Fq25Carrier :=
  ⟨3, 2⟩

/-- Over $\mathbb{F}_{25}$, `legendreHassePoly 5` splits with the two distinct simple roots
`fq25SupersingularPlus` and `fq25SupersingularMinus`. -/
theorem fq25_supersingular_roots_legendreHassePoly_five :
    Polynomial.aeval fq25SupersingularPlus (legendreHassePoly 5) = 0 ∧
      Polynomial.aeval fq25SupersingularMinus (legendreHassePoly 5) = 0 ∧
      fq25SupersingularPlus ≠ fq25SupersingularMinus ∧
      Polynomial.aeval fq25SupersingularPlus (Polynomial.derivative (legendreHassePoly 5)) ≠ 0 ∧
      Polynomial.aeval fq25SupersingularMinus
        (Polynomial.derivative (legendreHassePoly 5)) ≠ 0 := by
  rw [derivative_legendreHassePoly_five, legendreHassePoly_five]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [map_add, map_one, map_mul, map_ofNat, map_pow, Polynomial.aeval_X,
      fq25SupersingularPlus]
    ext
    · decide
    · decide
  · simp only [map_add, map_one, map_mul, map_ofNat, map_pow, Polynomial.aeval_X,
      fq25SupersingularMinus]
    ext
    · decide
    · decide
  · intro heq
    have him := congrArg QuadraticAlgebra.im heq
    exact absurd him (by decide)
  · simp only [map_add, map_mul, map_ofNat, Polynomial.aeval_X, fq25SupersingularPlus]
    intro hz
    have him := congrArg QuadraticAlgebra.im hz
    exact absurd him (by decide)
  · simp only [map_add, map_mul, map_ofNat, Polynomial.aeval_X, fq25SupersingularMinus]
    intro hz
    have him := congrArg QuadraticAlgebra.im hz
    exact absurd him (by decide)

/-! #### Characteristic $p = 7$ -/

/-- Explicit expansion $H_7(X) = 1 + 2 X + 2 X^2 + X^3$ over $\mathbb{Z}/7\mathbb{Z}$
($\binom{3}{1}^2 = 9 \equiv 2 \pmod 7$). -/
theorem legendreHassePoly_seven :
    legendreHassePoly 7 =
      1 + 2 * Polynomial.X + 2 * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
  have hm : (7 - 1) / 2 = 3 := rfl
  rw [legendreHassePoly_eq_sum_C_mul_X_pow, hm,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hc0 : ((Nat.choose 3 0 : ZMod 7) ^ 2) = 1 := by decide
  have hc1 : ((Nat.choose 3 1 : ZMod 7) ^ 2) = 2 := by decide
  have hc2 : ((Nat.choose 3 2 : ZMod 7) ^ 2) = 2 := by decide
  have hc3 : ((Nat.choose 3 3 : ZMod 7) ^ 2) = 1 := by decide
  rw [hc0, hc1, hc2, hc3, map_one, map_ofNat]
  ring

/-- Explicit factorization $H_7(X) = (X + 1)(X^2 + X + 1)$ in $(\mathbb{Z}/7\mathbb{Z})[X]$. -/
theorem legendreHassePoly_seven_factor_quad :
    legendreHassePoly 7 =
      (Polynomial.X + 1) * (Polynomial.X ^ 2 + Polynomial.X + 1) := by
  rw [legendreHassePoly_seven]
  ring

/-- Complete linear factorization $H_7(X) = (X + 1)(X + 5)(X + 3)$ over $\mathbb{Z}/7\mathbb{Z}$
(corresponding to the three supersingular Legendre parameters $\lambda \in \{6, 2, 4\}$ with
$j = 1728 \equiv 6 \pmod 7$). -/
theorem legendreHassePoly_seven_split_linear :
    legendreHassePoly 7 =
      (Polynomial.X + 1) *
        ((Polynomial.X + Polynomial.C 5) * (Polynomial.X + Polynomial.C 3)) := by
  rw [legendreHassePoly_seven_factor_quad]
  congr 1
  have h53 : (5 : ZMod 7) + 3 = 1 := by decide
  have hprod : (5 : ZMod 7) * 3 = 1 := by decide
  calc (Polynomial.X : Polynomial (ZMod 7)) ^ 2 + Polynomial.X + 1
      = Polynomial.X ^ 2 + Polynomial.C ((5 : ZMod 7) + 3) * Polynomial.X +
          Polynomial.C ((5 : ZMod 7) * 3) := by rw [h53, hprod, map_one, one_mul]
    _ = (Polynomial.X + Polynomial.C 5) * (Polynomial.X + Polynomial.C 3) := by
          simp only [map_add, map_mul]
          ring

/-- Derivative $H_7'(X) = 2 + 4 X + 3 X^2$ over $\mathbb{Z}/7\mathbb{Z}$. -/
theorem derivative_legendreHassePoly_seven :
    Polynomial.derivative (legendreHassePoly 7) =
      2 + 4 * Polynomial.X + 3 * Polynomial.X ^ 2 := by
  rw [legendreHassePoly_seven, ← map_ofNat Polynomial.C 2]
  have hd3 : Polynomial.derivative (Polynomial.X ^ 3 : Polynomial (ZMod 7)) =
      Polynomial.C 3 * Polynomial.X ^ 2 := by
    have h21 : ((2 : ℕ) + 1 : ZMod 7) = 3 := by decide
    rw [Polynomial.derivative_X_pow_succ 2, h21]
  rw [map_add, map_add, map_add, Polynomial.derivative_one, Polynomial.derivative_C_mul_X,
    Polynomial.derivative_C_mul_X_sq, hd3]
  have h22 : (2 : ZMod 7) * 2 = 4 := by decide
  rw [h22, map_ofNat, map_ofNat, map_ofNat]
  ring

/-- `legendreHassePoly 7` is separable over $\mathbb{Z}/7\mathbb{Z}$ via the explicit B\'ezout
identity $(2 + 3 X) H_7(X) + (3 + X + 6 X^2) H_7'(X) = 1$. -/
theorem separable_legendreHassePoly_seven :
    (legendreHassePoly 7).Separable := by
  rw [Polynomial.separable_def', derivative_legendreHassePoly_seven, legendreHassePoly_seven]
  refine ⟨Polynomial.C 2 + Polynomial.C 3 * Polynomial.X,
    Polynomial.C 3 + Polynomial.X + Polynomial.C 6 * Polynomial.X ^ 2, ?_⟩
  simp only [← map_ofNat Polynomial.C 2, ← map_ofNat Polynomial.C 4, ← map_ofNat Polynomial.C 3]
  have hc0 : (2 : ZMod 7) + 3 * 2 = 1 := by decide
  have hc1 : (2 : ZMod 7) * 2 + 3 + 3 * 4 + 2 = 0 := by decide
  have hc2 : (2 : ZMod 7) * 2 + 3 * 2 + 3 * 3 + 4 + 6 * 2 = 0 := by decide
  have hc3 : (2 : ZMod 7) + 3 * 2 + 3 + 6 * 4 = 0 := by decide
  have hc4 : (3 : ZMod 7) + 6 * 3 = 0 := by decide
  calc (Polynomial.C (2 : ZMod 7) + Polynomial.C 3 * Polynomial.X) *
          (1 + Polynomial.C 2 * Polynomial.X + Polynomial.C 2 * Polynomial.X ^ 2 +
            Polynomial.X ^ 3) +
        (Polynomial.C 3 + Polynomial.X + Polynomial.C 6 * Polynomial.X ^ 2) *
          (Polynomial.C 2 + Polynomial.C 4 * Polynomial.X + Polynomial.C 3 * Polynomial.X ^ 2)
      = Polynomial.C ((2 : ZMod 7) + 3 * 2) +
          Polynomial.C ((2 : ZMod 7) * 2 + 3 + 3 * 4 + 2) * Polynomial.X +
          Polynomial.C ((2 : ZMod 7) * 2 + 3 * 2 + 3 * 3 + 4 + 6 * 2) * Polynomial.X ^ 2 +
          Polynomial.C ((2 : ZMod 7) + 3 * 2 + 3 + 6 * 4) * Polynomial.X ^ 3 +
          Polynomial.C ((3 : ZMod 7) + 6 * 3) * Polynomial.X ^ 4 := by
            simp only [map_add, map_mul]
            ring
    _ = 1 := by
          rw [hc3, hc0, hc1, hc2, hc4, map_one, map_zero]
          ring

/-- Supersingular witness $\lambda = 6 \equiv -1 \pmod 7$ (with simple derivative value $1 \ne 0$)
and complete supersingular root classification $\{6, 2, 4\}$ in $\mathbb{Z}/7\mathbb{Z}$. -/
theorem legendreHassePoly_seven_supersingular_witnesses :
    (legendreHassePoly 7).eval 6 = 0 ∧
      (Polynomial.derivative (legendreHassePoly 7)).eval 6 = 1 ∧
      (Polynomial.derivative (legendreHassePoly 7)).eval 6 ≠ 0 ∧
      (∀ x : ZMod 7, (legendreHassePoly 7).eval x = 0 ↔ x = 6 ∨ x = 2 ∨ x = 4) := by
  have heval : ∀ x : ZMod 7, (legendreHassePoly 7).eval x = 1 + 2 * x + 2 * x ^ 2 + x ^ 3 := by
    intro x
    rw [legendreHassePoly_seven]
    simp
  have hderiv : ∀ x : ZMod 7,
      (Polynomial.derivative (legendreHassePoly 7)).eval x = 2 + 4 * x + 3 * x ^ 2 := by
    intro x
    rw [derivative_legendreHassePoly_seven]
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [heval]
    decide
  · rw [hderiv]
    decide
  · rw [hderiv]
    decide
  · intro x
    rw [heval]
    revert x
    decide

/-- Smooth ordinary Legendre witnesses at $\lambda = 3$ and $\lambda = 5$ in
$\mathbb{Z}/7\mathbb{Z}$. -/
theorem legendreHassePoly_seven_ordinary_witnesses :
    (legendreHassePoly 7).eval 3 = 3 ∧
      (legendreHassePoly 7).eval 5 = 4 ∧
      IsUnit ((legendreHassePoly 7).eval 3) ∧
      IsUnit ((legendreHassePoly 7).eval 5) := by
  have heval : ∀ x : ZMod 7, (legendreHassePoly 7).eval x = 1 + 2 * x + 2 * x ^ 2 + x ^ 3 := by
    intro x
    rw [legendreHassePoly_seven]
    simp
  have h3 : (legendreHassePoly 7).eval 3 = 3 := by
    rw [heval]
    decide
  have h5 : (legendreHassePoly 7).eval 5 = 4 := by
    rw [heval]
    decide
  refine ⟨h3, h5, ?_, ?_⟩
  · rw [h3]
    exact ⟨⟨3, 5, by decide, by decide⟩, rfl⟩
  · rw [h5]
    exact ⟨⟨4, 2, by decide, by decide⟩, rfl⟩

end PrimeWitnesses

/-! ### Part 3: Unitary PEL Rank-$2$ Framed Matrix Stratification Witnesses -/

section RankTwoPelWitnesses

/-- Framed $2 \times 2$ Hasse--Witt / Verschiebung matrix
$\mathrm{diag}(H_p(\lambda_1), H_p(\lambda_2)) \in M_2(R)$ of a product Legendre abelian surface
$E_{\lambda_1} \times E_{\lambda_2}$ (signature $(2, 2)$ unitary PEL prototype). -/
noncomputable def legendreProductMatrix (p : ℕ) {R : Type*}
    [CommRing R] [Algebra (ZMod p) R] (lam₁ lam₂ : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.diagonal ![Polynomial.aeval lam₁ (legendreHassePoly p),
    Polynomial.aeval lam₂ (legendreHassePoly p)]

@[scoped simp] theorem legendreProductMatrix_det (p : ℕ) {R : Type*}
    [CommRing R] [Algebra (ZMod p) R] (lam₁ lam₂ : R) :
    (legendreProductMatrix p lam₁ lam₂).det =
      Polynomial.aeval lam₁ (legendreHassePoly p) *
        Polynomial.aeval lam₂ (legendreHassePoly p) := by
  rw [legendreProductMatrix, Matrix.det_diagonal, Fin.prod_univ_two]
  rfl

/-- Specializing `universalHasseDet 2 (ZMod p)` at `legendreProductMatrix p lam₁ lam₂` yields the
product Hasse invariant $H_p(\lambda_1) H_p(\lambda_2)$. -/
theorem evalMatrixHom_legendreProductMatrix (p : ℕ) {R : Type*}
    [CommRing R] [Algebra (ZMod p) R] (lam₁ lam₂ : R) :
    evalMatrixHom (k := ZMod p) (legendreProductMatrix p lam₁ lam₂)
        (universalHasseDet 2 (ZMod p)) =
      Polynomial.aeval lam₁ (legendreHassePoly p) *
        Polynomial.aeval lam₂ (legendreHassePoly p) := by
  rw [evalMatrixHom_universalHasseDet, legendreProductMatrix_det]

/-- Weight-$(p - 1)$ determinant transformation law for `legendreProductMatrix` under arbitrary
$\mathrm{GL}_2(R)$ Verschiebung basis change. -/
theorem verschiebungConj_legendreProductMatrix_det (p : ℕ) [Fact p.Prime] {R : Type*}
    [CommRing R] [CharP R p] [Algebra (ZMod p) R]
    (g : Matrix.GeneralLinearGroup (Fin 2) R) (lam₁ lam₂ : R) :
    (verschiebungConj p g (legendreProductMatrix p lam₁ lam₂)).det =
      g.val.det ^ (p - 1) *
        (Polynomial.aeval lam₁ (legendreHassePoly p) *
          Polynomial.aeval lam₂ (legendreHassePoly p)) := by
  rw [verschiebungConj_det, legendreProductMatrix_det]

/-- Ordinariness of the product Legendre surface holds iff both elliptic factors are ordinary. -/
theorem isUnit_legendreProductMatrix_det_iff (p : ℕ) {R : Type*}
    [CommRing R] [Algebra (ZMod p) R] (lam₁ lam₂ : R) :
    IsUnit (legendreProductMatrix p lam₁ lam₂).det ↔
      IsUnit (Polynomial.aeval lam₁ (legendreHassePoly p)) ∧
        IsUnit (Polynomial.aeval lam₂ (legendreHassePoly p)) := by
  rw [legendreProductMatrix_det, IsUnit.mul_iff]

/-- Canonical rank-$2$ ordinary framed Verschiebung matrix $I_2 \in M_2(\mathbb{Z}/p\mathbb{Z})$
(attained at the Tate boundary $(\lambda_1, \lambda_2) = (0, 0)$). -/
def pelRankTwoOrdinaryMatrix (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  1

/-- Canonical corank-$1$ (almost-ordinary, Verschiebung rank $1$) framed matrix
$\mathrm{diag}(1, 0) \in M_2(\mathbb{Z}/p\mathbb{Z})$. -/
def pelRankTwoAlmostOrdMatrix (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  Matrix.diagonal ![1, 0]

/-- Canonical corank-$2$ (superspecial, Verschiebung rank $0$) framed matrix
$0 \in M_2(\mathbb{Z}/p\mathbb{Z})$. -/
def pelRankTwoSuperspecialMatrix (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  0

/-- `legendreProductMatrix p 0 0` recovers `pelRankTwoOrdinaryMatrix p`. -/
theorem legendreProductMatrix_zero_zero (p : ℕ) :
    legendreProductMatrix p (0 : ZMod p) (0 : ZMod p) = pelRankTwoOrdinaryMatrix p := by
  ext i j
  fin_cases i
  · fin_cases j
    · simp [legendreProductMatrix, pelRankTwoOrdinaryMatrix]
    · simp [legendreProductMatrix, pelRankTwoOrdinaryMatrix]
  · fin_cases j
    · simp [legendreProductMatrix, pelRankTwoOrdinaryMatrix]
    · simp [legendreProductMatrix, pelRankTwoOrdinaryMatrix]

/-- Complete ordinary, localization, and $\mathrm{GL}_2$-gauge properties of
`pelRankTwoOrdinaryMatrix p`. -/
theorem pelRankTwoOrdinaryMatrix_properties (p : ℕ) [Fact p.Prime] :
    evalMatrixHom (k := ZMod p) (pelRankTwoOrdinaryMatrix p) (universalHasseDet 2 (ZMod p)) = 1 ∧
      IsUnit (pelRankTwoOrdinaryMatrix p).det ∧
      Nontrivial (Localization.Away (pelRankTwoOrdinaryMatrix p).det) ∧
      ∀ g : Matrix.GeneralLinearGroup (Fin 2) (ZMod p),
        IsUnit (verschiebungConj p g (pelRankTwoOrdinaryMatrix p)).det := by
  have hdet : (pelRankTwoOrdinaryMatrix p).det = 1 := Matrix.det_one
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [evalMatrixHom_universalHasseDet, hdet]
  · rw [hdet]
    exact isUnit_one
  · rw [nontrivial_localizationAway_det_iff, hdet, mem_nilradical]
    rintro ⟨n, hn⟩
    rw [one_pow] at hn
    exact one_ne_zero hn
  · intro g
    rw [isUnit_verschiebungConj_det_iff, hdet]
    exact isUnit_one

/-- Complete corank-$1$ (almost-ordinary) properties of `pelRankTwoAlmostOrdMatrix p`:
vanishing $2 \times 2$ determinant, subsingleton ordinary localization, vanishing of all
$2 \times 2$ minors across its entire $\mathrm{GL}_2$ Verschiebung gauge orbit, and nonvanishing
of some $1 \times 1$ minor at every point of its $\mathrm{GL}_2$ gauge orbit. -/
theorem pelRankTwoAlmostOrdMatrix_properties (p : ℕ) [Fact p.Prime] :
    evalMatrixHom (k := ZMod p) (pelRankTwoAlmostOrdMatrix p) (universalHasseDet 2 (ZMod p)) = 0 ∧
      Subsingleton (Localization.Away (pelRankTwoAlmostOrdMatrix p).det) ∧
      (∀ (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) (f₁ f₂ : Fin 2 ↪ Fin 2),
        ((verschiebungConj p g (pelRankTwoAlmostOrdMatrix p)).submatrix f₁ f₂).det = 0) ∧
      ∀ g : Matrix.GeneralLinearGroup (Fin 2) (ZMod p),
        ∃ f₁ f₂ : Fin 1 ↪ Fin 2,
          ((verschiebungConj p g (pelRankTwoAlmostOrdMatrix p)).submatrix f₁ f₂).det ≠ 0 := by
  have hdet : (pelRankTwoAlmostOrdMatrix p).det = 0 := by
    rw [pelRankTwoAlmostOrdMatrix, Matrix.det_diagonal, Fin.prod_univ_two]
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [evalMatrixHom_universalHasseDet, hdet]
  · rw [subsingleton_localizationAway_det_iff, hdet, mem_nilradical]
    exact ⟨1, pow_one 0⟩
  · intro g
    rw [verschiebungConj_submatrix_det_eq_zero_iff p g (pelRankTwoAlmostOrdMatrix p) 1]
    intro f₁ f₂
    have hf₂ : Function.Bijective f₂ := (Fintype.bijective_iff_injective_and_card f₂).mpr
      ⟨f₂.injective, rfl⟩
    obtain ⟨j, hj⟩ := hf₂.2 1
    refine Matrix.det_eq_zero_of_column_eq_zero j fun i ↦ ?_
    simp only [Matrix.submatrix_apply, hj, pelRankTwoAlmostOrdMatrix]
    by_cases hi : f₁ i = 1
    · rw [hi, Matrix.diagonal_apply_eq]
      rfl
    · exact Matrix.diagonal_apply_ne _ hi
  · intro g
    by_contra hall
    simp only [not_exists, not_not] at hall
    have h0 := (verschiebungConj_submatrix_det_eq_zero_iff p g
      (pelRankTwoAlmostOrdMatrix p) 0).mp hall
    let ι₀ : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 0, fun a b _ ↦ Subsingleton.elim a b⟩
    have h10 := h0 ι₀ ι₀
    rw [Matrix.det_fin_one] at h10
    have hentry : ((pelRankTwoAlmostOrdMatrix p).submatrix ι₀ ι₀) 0 0 = 1 := rfl
    rw [hentry] at h10
    exact one_ne_zero h10

/-- Complete corank-$2$ (superspecial) properties of `pelRankTwoSuperspecialMatrix p`:
vanishing $2 \times 2$ determinant, subsingleton ordinary localization, and simultaneous vanishing
of all $2 \times 2$ and $1 \times 1$ minors across its entire $\mathrm{GL}_2$ Verschiebung orbit. -/
theorem pelRankTwoSuperspecialMatrix_properties (p : ℕ) [Fact p.Prime] :
    evalMatrixHom (k := ZMod p) (pelRankTwoSuperspecialMatrix p)
        (universalHasseDet 2 (ZMod p)) = 0 ∧
      Subsingleton (Localization.Away (pelRankTwoSuperspecialMatrix p).det) ∧
      (∀ (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) (f₁ f₂ : Fin 2 ↪ Fin 2),
        ((verschiebungConj p g (pelRankTwoSuperspecialMatrix p)).submatrix f₁ f₂).det = 0) ∧
      ∀ (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) (f₁ f₂ : Fin 1 ↪ Fin 2),
        ((verschiebungConj p g (pelRankTwoSuperspecialMatrix p)).submatrix f₁ f₂).det = 0 := by
  have hdet : (pelRankTwoSuperspecialMatrix p).det = 0 := by
    simp [pelRankTwoSuperspecialMatrix]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [evalMatrixHom_universalHasseDet, hdet]
  · rw [subsingleton_localizationAway_det_iff, hdet, mem_nilradical]
    exact ⟨1, pow_one 0⟩
  · intro g f₁ f₂
    simp [pelRankTwoSuperspecialMatrix]
  · intro g f₁ f₂
    simp [pelRankTwoSuperspecialMatrix]

/-- **Gauge Separation of the Three Rank-$2$ Verschiebung Strata**:
for every prime $p$, the ordinary ($I_2$), almost-ordinary ($\mathrm{diag}(1, 0)$), and superspecial
($0$) matrices lie in pairwise disjoint $\mathrm{GL}_2(\mathbb{Z}/p\mathbb{Z})$ Verschiebung gauge
orbits. -/
theorem pelRankTwo_gauge_strata_separation (p : ℕ) [Fact p.Prime]
    (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) :
    verschiebungConj p g (pelRankTwoOrdinaryMatrix p) ≠ pelRankTwoAlmostOrdMatrix p ∧
      verschiebungConj p g (pelRankTwoAlmostOrdMatrix p) ≠ pelRankTwoSuperspecialMatrix p ∧
      verschiebungConj p g (pelRankTwoOrdinaryMatrix p) ≠ pelRankTwoSuperspecialMatrix p := by
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    have hu : IsUnit (verschiebungConj p g (pelRankTwoOrdinaryMatrix p)).det :=
      (pelRankTwoOrdinaryMatrix_properties p).2.2.2 g
    have hz : (pelRankTwoAlmostOrdMatrix p).det = 0 := by
      rw [pelRankTwoAlmostOrdMatrix, Matrix.det_diagonal, Fin.prod_univ_two]
      simp
    rw [heq, hz] at hu
    exact not_isUnit_zero hu
  · intro heq
    obtain ⟨f₁, f₂, hne⟩ := (pelRankTwoAlmostOrdMatrix_properties p).2.2.2 g
    rw [heq] at hne
    exact hne (by simp [pelRankTwoSuperspecialMatrix])
  · intro heq
    have hu : IsUnit (verschiebungConj p g (pelRankTwoOrdinaryMatrix p)).det :=
      (pelRankTwoOrdinaryMatrix_properties p).2.2.2 g
    have hz0 : (pelRankTwoSuperspecialMatrix p).det = 0 := by
      simp [pelRankTwoSuperspecialMatrix]
    rw [heq, hz0] at hu
    exact not_isUnit_zero hu

/-- Concrete characteristic-$7$ Legendre product surface realization of all three Verschiebung
rank strata via smooth parameters $\lambda \in (\mathbb{Z}/7\mathbb{Z}) \setminus \{0, 1\}$:
$(\lambda_1, \lambda_2) = (3, 5)$ is ordinary ($\det = 5 \ne 0$),
$(\lambda_1, \lambda_2) = (3, 6)$ is corank-$1$ almost-ordinary ($\det = 0$, top entry $3 \ne 0$),
and $(\lambda_1, \lambda_2) = (6, 6)$ is corank-$2$ superspecial ($= 0$). -/
theorem legendreSurfaceSeven_three_strata :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    (legendreProductMatrix 7 (3 : ZMod 7) (5 : ZMod 7)).det = 5 ∧
      Nontrivial (Localization.Away (legendreProductMatrix 7 (3 : ZMod 7) (5 : ZMod 7)).det) ∧
      (legendreProductMatrix 7 (3 : ZMod 7) (6 : ZMod 7)).det = 0 ∧
      legendreProductMatrix 7 (3 : ZMod 7) (6 : ZMod 7) 0 0 = 3 ∧
      Subsingleton (Localization.Away (legendreProductMatrix 7 (3 : ZMod 7) (6 : ZMod 7)).det) ∧
      legendreProductMatrix 7 (6 : ZMod 7) (6 : ZMod 7) = 0 := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have haeval : ∀ x : ZMod 7,
      Polynomial.aeval x (legendreHassePoly 7) = (legendreHassePoly 7).eval x := fun _ ↦ rfl
  have h3 := legendreHassePoly_seven_ordinary_witnesses.1
  have h5 := legendreHassePoly_seven_ordinary_witnesses.2.1
  have h6 := legendreHassePoly_seven_supersingular_witnesses.1
  have hdet35 : (legendreProductMatrix 7 (3 : ZMod 7) (5 : ZMod 7)).det = 5 := by
    rw [legendreProductMatrix_det, haeval, haeval, h3, h5]
    decide
  have hdet36 : (legendreProductMatrix 7 (3 : ZMod 7) (6 : ZMod 7)).det = 0 := by
    rw [legendreProductMatrix_det, haeval, haeval, h3, h6, mul_zero]
  refine ⟨hdet35, ?_, hdet36, ?_, ?_, ?_⟩
  · rw [nontrivial_localizationAway_det_iff, hdet35, mem_nilradical]
    rintro ⟨n, hn⟩
    have hu : IsUnit ((5 : ZMod 7) ^ n) := IsUnit.pow n ⟨⟨5, 3, by decide, by decide⟩, rfl⟩
    rw [hn] at hu
    exact not_isUnit_zero hu
  · simp [legendreProductMatrix, haeval, h3]
  · rw [subsingleton_localizationAway_det_iff, hdet36, mem_nilradical]
    exact ⟨1, pow_one 0⟩
  · ext i j
    fin_cases i
    · fin_cases j
      · simp [legendreProductMatrix, haeval, h6]
      · simp [legendreProductMatrix]
    · fin_cases j
      · simp [legendreProductMatrix]
      · simp [legendreProductMatrix, haeval, h6]

end RankTwoPelWitnesses

/-! ### Part 4: Scheme-Theoretic Sharpness Counterexample (Thickened Hasse Divisor) -/

section SchemeSharpnessCounterexample

/-- Single-parameter diagonal slice homomorphism $k[X_{i,j}] \to+* k[T]$ sending
$X_{(0,0)} \mapsto T$, $X_{(i,i)} \mapsto 1$ for $i \ne 0$, and $X_{(i,j)} \mapsto 0$ for
$i \ne j$. -/
noncomputable def firstEntrySliceHom {r : ℕ} (hr : 1 ≤ r) (k : Type*) [CommRing k] :
    MvPolynomial (Fin r × Fin r) k →+* Polynomial k :=
  evalMatrixHom (k := k)
    (Matrix.diagonal fun i : Fin r ↦ if i = ⟨0, hr⟩ then Polynomial.X else 1)

/-- Along `firstEntrySliceHom`, `universalHasseDet r k` specializes to the monic coordinate $T$. -/
@[scoped simp] theorem firstEntrySliceHom_universalHasseDet {r : ℕ} (hr : 1 ≤ r)
    (k : Type*) [CommRing k] :
    firstEntrySliceHom hr k (universalHasseDet r k) = Polynomial.X := by
  rw [firstEntrySliceHom, evalMatrixHom_universalHasseDet, Matrix.det_diagonal]
  have hmem : (⟨0, hr⟩ : Fin r) ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ _
  rw [← Finset.mul_prod_erase Finset.univ _ hmem]
  have hrest : (∏ i ∈ (Finset.univ : Finset (Fin r)).erase ⟨0, hr⟩,
      (if i = ⟨0, hr⟩ then (Polynomial.X : Polynomial k) else 1)) = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    rw [ite_eq_right (Finset.mem_erase.mp hi).1]
  rw [ite_eq_left rfl, hrest, mul_one]

/-- Over any nontrivial commutative ring $k$, for $r \ge 1$ and $m \ge 2$, `universalHasseDet r k`
does not belong to the principal ideal generated by `(universalHasseDet r k) ^ m`. -/
theorem universalHasseDet_not_mem_span_pow {r m : ℕ} (hr : 1 ≤ r) (hm : 2 ≤ m)
    (k : Type*) [CommRing k] [Nontrivial k] :
    universalHasseDet r k ∉ Ideal.span {(universalHasseDet r k) ^ m} := by
  rw [Ideal.mem_span_singleton]
  rintro ⟨q, hq⟩
  have hslice := congrArg (firstEntrySliceHom hr k) hq
  rw [map_mul, map_pow, firstEntrySliceHom_universalHasseDet] at hslice
  have hcoeff := congrArg (fun P : Polynomial k ↦ P.coeff 1) hslice
  rw [Polynomial.coeff_X_one, Polynomial.coeff_X_pow_mul', ite_eq_right (by omega)] at hcoeff
  exact one_ne_zero hcoeff

/-- Over any nontrivial commutative ring $k$, for $r \ge 1$ and $m \ge 2$, the thickened Hasse
quotient $k[X_{i,j}] / (\mathcal{D}_r^m)$ has a nonzero nilpotent element and is therefore **not**
reduced (`¬ IsReduced`). -/
theorem not_isReduced_quotient_universalHasseDet_pow {r m : ℕ} (hr : 1 ≤ r) (hm : 2 ≤ m)
    (k : Type*) [CommRing k] [Nontrivial k] :
    ¬ IsReduced (MvPolynomial (Fin r × Fin r) k ⧸ Ideal.span {(universalHasseDet r k) ^ m}) := by
  intro hred
  let I : Ideal (MvPolynomial (Fin r × Fin r) k) := Ideal.span {(universalHasseDet r k) ^ m}
  let barD : MvPolynomial (Fin r × Fin r) k ⧸ I := Ideal.Quotient.mk I (universalHasseDet r k)
  have hpow : barD ^ m = 0 := by
    change Ideal.Quotient.mk I ((universalHasseDet r k) ^ m) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hzero : barD = 0 := eq_zero_of_pow_eq_zero hpow
  have hmem : universalHasseDet r k ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hzero
  exact universalHasseDet_not_mem_span_pow hr hm k hmem

/-- **Scheme-Theoretic Non-Reducedness of the Frobenius-Thickened Hasse Divisor**:
for every $r \ge 1$ and every integer $p \ge 2$ (without even requiring $p$ prime),
$(\mathbb{Z}/p\mathbb{Z})[X_{i,j}] / (\mathcal{D}_r^p)$ is **not** reduced. -/
theorem not_isReduced_quotient_universalHasseDet_pow_zmod {r p : ℕ}
    (hr : 1 ≤ r) (hp : 2 ≤ p) :
    ¬ IsReduced (MvPolynomial (Fin r × Fin r) (ZMod p) ⧸
        Ideal.span {(universalHasseDet r (ZMod p)) ^ p}) := by
  let _ : Fact (1 < p) := ⟨by omega⟩
  exact not_isReduced_quotient_universalHasseDet_pow hr hp (ZMod p)

/-- **Identical Set-Theoretic Vanishing Locus on Reduced Coordinate Points**:
for every $m \ge 1$ and every reduced $k$-algebra $K$ (in particular every field extension $K$ of
$k$), `(universalHasseDet r k) ^ m` and `universalHasseDet r k` cut out the exact same zero set in
`(Fin r × Fin r → K)`. -/
theorem vanishingLocus_universalHasseDet_pow_eq (r : ℕ) {m : ℕ} (hm : 1 ≤ m)
    {k K : Type*} [CommRing k] [CommRing K] [IsReduced K] [Algebra k K] :
    {x : Fin r × Fin r → K | MvPolynomial.aeval x ((universalHasseDet r k) ^ m) = 0} =
      {x : Fin r × Fin r → K | MvPolynomial.aeval x (universalHasseDet r k) = 0} := by
  ext x
  change MvPolynomial.aeval x ((universalHasseDet r k) ^ m) = 0 ↔
    MvPolynomial.aeval x (universalHasseDet r k) = 0
  rw [map_pow]
  constructor
  · exact eq_zero_of_pow_eq_zero
  · intro hz
    rw [hz, zero_pow (Nat.ne_of_gt hm)]

/-- Matrix-point formulation: on $M_r(K)$ over any reduced $k$-algebra $K$,
`(universalHasseDet r k) ^ m` vanishes at $A$ iff `universalHasseDet r k` vanishes at $A$. -/
theorem evalMatrixHom_universalHasseDet_pow_eq_zero_iff (r : ℕ) {m : ℕ} (hm : 1 ≤ m)
    {k K : Type*} [CommRing k] [CommRing K] [IsReduced K] [Algebra k K]
    (A : Matrix (Fin r) (Fin r) K) :
    evalMatrixHom (k := k) A ((universalHasseDet r k) ^ m) = 0 ↔
      evalMatrixHom (k := k) A (universalHasseDet r k) = 0 := by
  rw [map_pow]
  exact ⟨eq_zero_of_pow_eq_zero, fun hz ↦ by rw [hz, zero_pow (Nat.ne_of_gt hm)]⟩

/-- Frobenius bridge between `SemilinearMatrix.frobMatrix` and the thickened universal polynomial
`(universalHasseDet r (ZMod p)) ^ p`: over any characteristic-$p$ commutative ring $K$,
evaluating $\mathcal{D}_r^p$ at $A \in M_r(K)$ computes $\det(A^{(p)})$. -/
theorem evalMatrixHom_universalHasseDet_pow_eq_frobMatrix_det (r p : ℕ) [Fact p.Prime]
    {K : Type*} [CommRing K] [CharP K p] [Algebra (ZMod p) K]
    (A : Matrix (Fin r) (Fin r) K) :
    evalMatrixHom (k := ZMod p) A ((universalHasseDet r (ZMod p)) ^ p) =
      (frobMatrix p A).det := by
  rw [map_pow, evalMatrixHom_universalHasseDet, det_frobMatrix]

/-- **Master Scheme-Theoretic Sharpness Theorem (Set-Theoretic Vanishing vs Scheme Reducedness)**:
for every rank $r \ge 1$, every prime $p$, and every reduced $(\mathbb{Z}/p\mathbb{Z})$-algebra $K$
(including every field extension $K / \mathbb{F}_p$):
1. `(universalHasseDet r (ZMod p)) ^ p` and `universalHasseDet r (ZMod p)` have the **exact same**
   set-theoretic vanishing locus on `(Fin r × Fin r → K)` and on `Matrix (Fin r) (Fin r) K`,
2. the classical Hasse divisor coordinate ring
   $(\mathbb{Z}/p\mathbb{Z})[X_{i,j}] / (\mathcal{D}_r)$ **is reduced** (`IsReduced`),
3. the Frobenius-thickened divisor coordinate ring
   $(\mathbb{Z}/p\mathbb{Z})[X_{i,j}] / (\mathcal{D}_r^p)$ **is not reduced** (`¬ IsReduced`). -/
theorem scheme_sharpness_thickened_hasse_divisor {r p : ℕ} (hr : 1 ≤ r) [Fact p.Prime]
    (K : Type*) [CommRing K] [IsReduced K] [Algebra (ZMod p) K] :
    {x : Fin r × Fin r → K |
        MvPolynomial.aeval x ((universalHasseDet r (ZMod p)) ^ p) = 0} =
      {x : Fin r × Fin r → K |
        MvPolynomial.aeval x (universalHasseDet r (ZMod p)) = 0} ∧
      (∀ A : Matrix (Fin r) (Fin r) K,
        evalMatrixHom (k := ZMod p) A ((universalHasseDet r (ZMod p)) ^ p) = 0 ↔
          evalMatrixHom (k := ZMod p) A (universalHasseDet r (ZMod p)) = 0) ∧
      IsReduced (MvPolynomial (Fin r × Fin r) (ZMod p) ⧸
        Ideal.span {universalHasseDet r (ZMod p)}) ∧
      ¬ IsReduced (MvPolynomial (Fin r × Fin r) (ZMod p) ⧸
        Ideal.span {(universalHasseDet r (ZMod p)) ^ p}) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  exact ⟨vanishingLocus_universalHasseDet_pow_eq r hp1,
    evalMatrixHom_universalHasseDet_pow_eq_zero_iff r hp1,
    isReduced_quotient_universalHasseDet_of_ufd r (ZMod p),
    not_isReduced_quotient_universalHasseDet_pow_zmod hr hp2⟩

end SchemeSharpnessCounterexample

end NumberTheory.UnitaryShimura.VerschiebungRankLocus
