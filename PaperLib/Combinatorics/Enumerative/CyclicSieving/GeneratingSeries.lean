module

public import PaperLib.Combinatorics.Enumerative.CyclicSieving.Basic
public import PaperLib.RingTheory.PowerSeries.ContinuedFraction

/-!
# Bivariate Generating Series and Continued-Fraction Criteria for Cyclic Sieving

This module connects combinatorial statistic polynomials `PaperLib.CyclicSieving.statPoly` across
graded families `(S n, stat n)_{n ≥ 0}` via formal power series in `(R[X])⟦X⟧`, establishes
coefficient and full-series criteria for Stembridge's $q = -1$ phenomenon
(`PaperLib.CyclicSieving.StatExhibitsInvolutionCSP`), and bridges continued-fraction generating
functions `Ring.inverse (PowerSeries.cfLimit A B)` to involution cyclic sieving via coefficientwise
evaluation at $q = -1$.

For any commutative semiring `R`, `PaperLib.CyclicSieving.statGenSeries R S stat` packages the
degree-`n` statistic polynomials `statPoly R (stat n)` into `(R[X])⟦X⟧`, while
`PaperLib.CyclicSieving.evalAtSeries r : (R[X])⟦X⟧ →+* R⟦X⟧` specializes the polynomial
indeterminate at `r : R` on every power-series coefficient. Over `ℤ` or `ℝ`, matching
`evalAtSeries (-1) (statGenSeries ...)` with `∑ n, a_n X ^ n` proves
`StatExhibitsInvolutionCSP (stat n) ϕ hϕ` uniformly for all `n` and all involutions
`ϕ : S n → S n` having `a n` fixed points (with a single-degree companion for parity-conditional
cyclic sieving). When `statGenSeries R S stat = Ring.inverse (PowerSeries.cfLimit A B)` for
admissible continued-fraction partial sequences `(A, B)`, `PowerSeries.map_cfLimit` and unit
preservation transport `evalAtSeries r` directly inside the continued fraction.

## Main definitions

* `PaperLib.CyclicSieving.statGenSeries`, `PaperLib.CyclicSieving.evalAtSeries`:
  graded statistic generating series in `(R[X])⟦X⟧` and coefficientwise polynomial evaluation
  homomorphism `(R[X])⟦X⟧ →+* R⟦X⟧`.
* `PaperLib.CyclicSieving.finRev`: order-reversing involution on `Fin (n + 1)`.

## Main results

* `PaperLib.CyclicSieving.statExhibitsInvolutionCSP_iff_coeff_evalAtSeries_neg_one_int`,
  `PaperLib.CyclicSieving.statExhibitsInvolutionCSP_of_coeff_evalAtSeries_neg_one_int`,
  `PaperLib.CyclicSieving.statExhibitsInvolutionCSP_iff_coeff_evalAtSeries_neg_one_real`,
  `PaperLib.CyclicSieving.statExhibitsInvolutionCSP_of_coeff_evalAtSeries_neg_one_real`:
  single-degree generating-series criteria over `ℤ` and `ℝ` (supporting conditional-`n` CSP).
* `PaperLib.CyclicSieving.statExhibitsInvolutionCSP_of_evalAtSeries_neg_one_int`,
  `PaperLib.CyclicSieving.forall_statExhibitsInvolutionCSP_iff_evalAtSeries_neg_one_int`,
  `PaperLib.CyclicSieving.statExhibitsInvolutionCSP_of_evalAtSeries_neg_one_real`,
  `PaperLib.CyclicSieving.forall_statExhibitsInvolutionCSP_iff_evalAtSeries_neg_one_real`:
  uniform all-degree generating-series criteria and two-way family equivalences over `ℤ` and `ℝ`.
* `PaperLib.CyclicSieving.evalAtSeries_cfLimit`,
  `PaperLib.CyclicSieving.evalAtSeries_inv_cfLimit`,
  `PaperLib.CyclicSieving.evalAtSeries_statGenSeries_of_eq_inv_cfLimit`,
  `PaperLib.CyclicSieving.statExhibitsInvolutionCSP_of_statGenSeries_eq_inv_cfLimit_int`,
  `PaperLib.CyclicSieving.statExhibitsInvolutionCSP_of_statGenSeries_eq_inv_cfLimit_real`:
  functorial specialization of `PowerSeries.cfLimit` and its inverse under `evalAtSeries`, and
  continued-fraction $q = -1$ cyclic sieving criteria.
* `PaperLib.CyclicSieving.statGenSeries_unit_deg_eq_inv`,
  `PaperLib.CyclicSieving.statExhibitsInvolutionCSP_unit_even`,
  `PaperLib.CyclicSieving.not_statExhibitsInvolutionCSP_unit_odd`,
  `PaperLib.CyclicSieving.statGenSeries_fin_val_eq_inv`,
  `PaperLib.CyclicSieving.statExhibitsInvolutionCSP_fin_val_finRev`:
  concrete `(1 + X)⁻¹` parity-conditional CSP / odd-degree obstruction witness and uniform
  `((1 - X)(1 - qX))⁻¹ ↦ (1 - X²)⁻¹` interval-reversal CSP witness.

## References

* V. Reiner, D. Stanton, and D. White, *The cyclic sieving phenomenon*, J. Combin. Theory Ser. A
  **108** (2004), no. 1, 17–50, `doi:10.1016/j.jcta.2004.04.009`.
* B. Sagan, *The cyclic sieving phenomenon: a survey*, in *Surveys in Combinatorics 2011*,
  Cambridge University Press, 2011, 183–234, `doi:10.1017/cbo9781139004114.006`.
* C. G. Wagner, *Partition Statistics and q-Bell Numbers (q = -1)*, J. Integer Seq. **7** (2004),
  no. 1, Art. 04.1.1.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., Cambridge University Press, 2012.
-/

public section

open scoped Polynomial PowerSeries

namespace PaperLib.CyclicSieving

section Semiring

/-- **Graded statistic generating series** `∑_{n ≥ 0} (statPoly R (stat n)) X ^ n` in `(R[X])⟦X⟧`
attached to a graded family of finite types `S : ℕ → Type*` and statistics
`stat : ∀ n, S n → ℕ`. -/
noncomputable def statGenSeries (R : Type*) [CommSemiring R] (S : ℕ → Type*)
    [∀ n, Fintype (S n)] (stat : ∀ n, S n → ℕ) : (R[X])⟦X⟧ :=
  PowerSeries.mk fun n ↦ statPoly R (stat n)

/-- Definitional expansion of `PaperLib.CyclicSieving.statGenSeries`. -/
theorem statGenSeries_def (R : Type*) [CommSemiring R] (S : ℕ → Type*)
    [∀ n, Fintype (S n)] (stat : ∀ n, S n → ℕ) :
    statGenSeries R S stat = PowerSeries.mk fun n ↦ statPoly R (stat n) := by
  rfl

/-- Degree-`n` coefficient of `statGenSeries R S stat` is `statPoly R (stat n)`. -/
@[simp, grind =]
theorem coeff_statGenSeries (R : Type*) [CommSemiring R] (S : ℕ → Type*)
    [∀ n, Fintype (S n)] (stat : ∀ n, S n → ℕ) (n : ℕ) :
    PowerSeries.coeff n (statGenSeries R S stat) = statPoly R (stat n) :=
  PowerSeries.coeff_mk n _

/-- Constant coefficient of `statGenSeries R S stat` is `statPoly R (stat 0)`. -/
@[simp, grind =]
theorem constantCoeff_statGenSeries (R : Type*) [CommSemiring R] (S : ℕ → Type*)
    [∀ n, Fintype (S n)] (stat : ∀ n, S n → ℕ) :
    PowerSeries.constantCoeff (statGenSeries R S stat) = statPoly R (stat 0) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_statGenSeries]

/-- Scalar base change of `statGenSeries` along a semiring homomorphism `φ : R →+* T`. -/
@[simp, grind =]
theorem map_statGenSeries {R T : Type*} [CommSemiring R] [CommSemiring T] (φ : R →+* T)
    (S : ℕ → Type*) [∀ n, Fintype (S n)] (stat : ∀ n, S n → ℕ) :
    PowerSeries.map (Polynomial.mapRingHom φ) (statGenSeries R S stat) =
      statGenSeries T S stat := by
  ext n
  simp [Polynomial.coe_mapRingHom]

/-- Reindexing `statGenSeries` along degreewise equivalences `e : ∀ n, S' n ≃ S n`. -/
theorem statGenSeries_reindex (R : Type*) [CommSemiring R] {S S' : ℕ → Type*}
    [∀ n, Fintype (S n)] [∀ n, Fintype (S' n)] (stat : ∀ n, S n → ℕ)
    (e : ∀ n, S' n ≃ S n) :
    statGenSeries R S' (fun n x ↦ stat n (e n x)) = statGenSeries R S stat := by
  ext n
  simp [statPoly_reindex]

/-- Degreewise equidistributed graded families have equal `statGenSeries` over every commutative
semiring `R`. -/
theorem statGenSeries_eq_of_statPoly_nat_eq (R : Type*) [CommSemiring R] {S S' : ℕ → Type*}
    [∀ n, Fintype (S n)] [∀ n, Fintype (S' n)] {stat : ∀ n, S n → ℕ} {stat' : ∀ n, S' n → ℕ}
    (h : ∀ n, statPoly ℕ (stat n) = statPoly ℕ (stat' n)) :
    statGenSeries R S stat = statGenSeries R S' stat' := by
  ext n
  simp [statPoly_eq_of_statPoly_nat_eq R (h n)]

/-- **Coefficientwise polynomial specialization** `(R[X])⟦X⟧ →+* R⟦X⟧` evaluating each
polynomial coefficient at `r : R`. -/
noncomputable def evalAtSeries {R : Type*} [CommSemiring R] (r : R) : (R[X])⟦X⟧ →+* R⟦X⟧ :=
  PowerSeries.map (Polynomial.evalRingHom r)

/-- Definitional expansion of `PaperLib.CyclicSieving.evalAtSeries`. -/
theorem evalAtSeries_def {R : Type*} [CommSemiring R] (r : R) :
    evalAtSeries r = PowerSeries.map (Polynomial.evalRingHom r) := by
  rfl

/-- Degree-`n` coefficient of `evalAtSeries r F` is `(coeff n F).eval r`. -/
@[simp, grind =]
theorem coeff_evalAtSeries {R : Type*} [CommSemiring R] (r : R) (F : (R[X])⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (evalAtSeries r F) = (PowerSeries.coeff n F).eval r := by
  rfl

/-- Constant coefficient of `evalAtSeries r F` is `(constantCoeff F).eval r`. -/
@[simp, grind =]
theorem constantCoeff_evalAtSeries {R : Type*} [CommSemiring R] (r : R) (F : (R[X])⟦X⟧) :
    PowerSeries.constantCoeff (evalAtSeries r F) = (PowerSeries.constantCoeff F).eval r := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_evalAtSeries,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- `evalAtSeries r` maps a constant power series `C p` (`p : R[X]`) to `C (p.eval r)`. -/
@[simp, grind =]
theorem evalAtSeries_C {R : Type*} [CommSemiring R] (r : R) (p : R[X]) :
    evalAtSeries r (PowerSeries.C p) = PowerSeries.C (p.eval r) := by
  simp [evalAtSeries]

/-- `evalAtSeries r` preserves the power-series indeterminate `X`. -/
@[simp, grind =]
theorem evalAtSeries_X {R : Type*} [CommSemiring R] (r : R) :
    evalAtSeries r (PowerSeries.X : (R[X])⟦X⟧) = (PowerSeries.X : R⟦X⟧) := by
  simp [evalAtSeries]

/-- Naturality of `evalAtSeries` under a scalar semiring homomorphism `φ : R →+* T`. -/
theorem map_evalAtSeries {R T : Type*} [CommSemiring R] [CommSemiring T]
    (φ : R →+* T) (r : R) (F : (R[X])⟦X⟧) :
    PowerSeries.map φ (evalAtSeries r F) =
      evalAtSeries (φ r) (PowerSeries.map (Polynomial.mapRingHom φ) F) := by
  ext n
  simp [Polynomial.coe_mapRingHom, Polynomial.eval_map_apply]

/-- Degree-`n` coefficient of `evalAtSeries r (statGenSeries R S stat)` equals
`∑ x : S n, r ^ stat n x`. -/
theorem coeff_evalAtSeries_statGenSeries {R : Type*} [CommSemiring R] (r : R)
    (S : ℕ → Type*) [∀ n, Fintype (S n)] (stat : ∀ n, S n → ℕ) (n : ℕ) :
    PowerSeries.coeff n (evalAtSeries r (statGenSeries R S stat)) =
      ∑ x : S n, r ^ stat n x := by
  rw [coeff_evalAtSeries, coeff_statGenSeries, statPoly_eval]

/-- Specializing `statGenSeries R S stat` at `r = 1` produces the cardinality generating series
`∑_{n ≥ 0} |S n| X ^ n`. -/
theorem evalAtSeries_one_statGenSeries (R : Type*) [CommSemiring R] (S : ℕ → Type*)
    [∀ n, Fintype (S n)] (stat : ∀ n, S n → ℕ) :
    evalAtSeries (1 : R) (statGenSeries R S stat) =
      PowerSeries.mk fun n ↦ (Fintype.card (S n) : R) := by
  ext n
  simp

end Semiring

section CommRing

/-- Specializing `statGenSeries R S stat` at `r = -1` over a commutative ring produces the
alternating-sum generating series `∑_{n ≥ 0} (∑ x : S n, (-1) ^ stat n x) X ^ n`. -/
theorem evalAtSeries_neg_one_statGenSeries (R : Type*) [CommRing R] (S : ℕ → Type*)
    [∀ n, Fintype (S n)] (stat : ∀ n, S n → ℕ) :
    evalAtSeries (-1 : R) (statGenSeries R S stat) =
      PowerSeries.mk fun n ↦ ∑ x : S n, (-1 : R) ^ stat n x := by
  ext n
  simp

/-- `evalAtSeries r` preserves units in `(R[X])⟦X⟧`. -/
theorem isUnit_evalAtSeries_of_isUnit {R : Type*} [CommRing R] (r : R)
    {F : (R[X])⟦X⟧} (hF : IsUnit F) :
    IsUnit (evalAtSeries r F) :=
  hF.map (evalAtSeries r)

/-- `evalAtSeries r` commutes with `Ring.inverse` on units in `(R[X])⟦X⟧`. -/
theorem evalAtSeries_ringInverse_of_isUnit {R : Type*} [CommRing R] (r : R)
    {F : (R[X])⟦X⟧} (hF : IsUnit F) :
    evalAtSeries r (Ring.inverse F) = Ring.inverse (evalAtSeries r F) :=
  hF.map_ringInverse (evalAtSeries r)

end CommRing

section CSPCriteria

/-- Single-degree `Nat.card` integer generating-series criterion for `StatExhibitsInvolutionCSP`. -/
theorem statExhibitsInvolutionCSP_iff_coeff_evalAtSeries_neg_one_int_natCard
    {S : ℕ → Type*} [∀ n, Fintype (S n)] (stat : ∀ n, S n → ℕ)
    (n : ℕ) (ϕ : S n → S n) (hϕ : Function.Involutive ϕ) :
    StatExhibitsInvolutionCSP (stat n) ϕ hϕ ↔
      PowerSeries.coeff n (evalAtSeries (-1 : ℤ) (statGenSeries ℤ S stat)) =
        (Nat.card {x : S n // ϕ x = x} : ℤ) := by
  rw [coeff_evalAtSeries, coeff_statGenSeries,
    statExhibitsInvolutionCSP_iff_eval_neg_one_int_natCard]

/-- **Single-degree integer generating-series equivalence** for `StatExhibitsInvolutionCSP`:
at degree `n`, `stat n` exhibits involution cyclic sieving with respect to `ϕ` if and only if
`[X ^ n] evalAtSeries (-1) (statGenSeries ℤ S stat) = |S_n^ϕ|`. -/
theorem statExhibitsInvolutionCSP_iff_coeff_evalAtSeries_neg_one_int
    {S : ℕ → Type*} [∀ n, Fintype (S n)] (stat : ∀ n, S n → ℕ)
    (n : ℕ) (ϕ : S n → S n) (hϕ : Function.Involutive ϕ) [Fintype {x : S n // ϕ x = x}] :
    StatExhibitsInvolutionCSP (stat n) ϕ hϕ ↔
      PowerSeries.coeff n (evalAtSeries (-1 : ℤ) (statGenSeries ℤ S stat)) =
        (Fintype.card {x : S n // ϕ x = x} : ℤ) := by
  rw [statExhibitsInvolutionCSP_iff_coeff_evalAtSeries_neg_one_int_natCard,
    @Fintype.card_eq_nat_card {x : S n // ϕ x = x}]

/-- **Single-degree integer generating-series criterion** (supporting parity-conditional CSP):
if `[X ^ n] evalAtSeries (-1) (statGenSeries ℤ S stat) = k`, then every involution `ϕ` on `S n`
with `k` fixed points exhibits `StatExhibitsInvolutionCSP (stat n) ϕ hϕ`. -/
theorem statExhibitsInvolutionCSP_of_coeff_evalAtSeries_neg_one_int
    {S : ℕ → Type*} [∀ n, Fintype (S n)] {stat : ∀ n, S n → ℕ} {n k : ℕ}
    (hcoeff : PowerSeries.coeff n (evalAtSeries (-1 : ℤ) (statGenSeries ℤ S stat)) = (k : ℤ))
    (ϕ : S n → S n) (hϕ : Function.Involutive ϕ) [Fintype {x : S n // ϕ x = x}]
    (hfix : Fintype.card {x : S n // ϕ x = x} = k) :
    StatExhibitsInvolutionCSP (stat n) ϕ hϕ := by
  rw [statExhibitsInvolutionCSP_iff_coeff_evalAtSeries_neg_one_int, hfix]
  exact hcoeff

/-- Single-degree `Nat.card` real generating-series criterion for `StatExhibitsInvolutionCSP`. -/
theorem statExhibitsInvolutionCSP_iff_coeff_evalAtSeries_neg_one_real_natCard
    {S : ℕ → Type*} [∀ n, Fintype (S n)] (stat : ∀ n, S n → ℕ)
    (n : ℕ) (ϕ : S n → S n) (hϕ : Function.Involutive ϕ) :
    StatExhibitsInvolutionCSP (stat n) ϕ hϕ ↔
      PowerSeries.coeff n (evalAtSeries (-1 : ℝ) (statGenSeries ℝ S stat)) =
        (Nat.card {x : S n // ϕ x = x} : ℝ) := by
  rw [coeff_evalAtSeries, coeff_statGenSeries,
    statExhibitsInvolutionCSP_iff_eval_neg_one_real_natCard]

/-- **Single-degree real generating-series equivalence** for `StatExhibitsInvolutionCSP`:
at degree `n`, `stat n` exhibits involution cyclic sieving with respect to `ϕ` if and only if
`[X ^ n] evalAtSeries (-1) (statGenSeries ℝ S stat) = |S_n^ϕ|`. -/
theorem statExhibitsInvolutionCSP_iff_coeff_evalAtSeries_neg_one_real
    {S : ℕ → Type*} [∀ n, Fintype (S n)] (stat : ∀ n, S n → ℕ)
    (n : ℕ) (ϕ : S n → S n) (hϕ : Function.Involutive ϕ) [Fintype {x : S n // ϕ x = x}] :
    StatExhibitsInvolutionCSP (stat n) ϕ hϕ ↔
      PowerSeries.coeff n (evalAtSeries (-1 : ℝ) (statGenSeries ℝ S stat)) =
        (Fintype.card {x : S n // ϕ x = x} : ℝ) := by
  rw [statExhibitsInvolutionCSP_iff_coeff_evalAtSeries_neg_one_real_natCard,
    @Fintype.card_eq_nat_card {x : S n // ϕ x = x}]

/-- **Single-degree real generating-series criterion** (supporting parity-conditional CSP):
if `[X ^ n] evalAtSeries (-1) (statGenSeries ℝ S stat) = k`, then every involution `ϕ` on `S n`
with `k` fixed points exhibits `StatExhibitsInvolutionCSP (stat n) ϕ hϕ`. -/
theorem statExhibitsInvolutionCSP_of_coeff_evalAtSeries_neg_one_real
    {S : ℕ → Type*} [∀ n, Fintype (S n)] {stat : ∀ n, S n → ℕ} {n k : ℕ}
    (hcoeff : PowerSeries.coeff n (evalAtSeries (-1 : ℝ) (statGenSeries ℝ S stat)) = (k : ℝ))
    (ϕ : S n → S n) (hϕ : Function.Involutive ϕ) [Fintype {x : S n // ϕ x = x}]
    (hfix : Fintype.card {x : S n // ϕ x = x} = k) :
    StatExhibitsInvolutionCSP (stat n) ϕ hϕ := by
  rw [statExhibitsInvolutionCSP_iff_coeff_evalAtSeries_neg_one_real, hfix]
  exact hcoeff

/-- **Uniform integer generating-series CSP criterion**: if
`evalAtSeries (-1 : ℤ) (statGenSeries ℤ S stat) = PowerSeries.mk (fun n ↦ (a n : ℤ))`, then for
every `n : ℕ` and every involution `ϕ : S n → S n` with `a n` fixed points,
`StatExhibitsInvolutionCSP (stat n) ϕ hϕ` holds. -/
theorem statExhibitsInvolutionCSP_of_evalAtSeries_neg_one_int
    {S : ℕ → Type*} [∀ n, Fintype (S n)] {stat : ∀ n, S n → ℕ} {a : ℕ → ℕ}
    (hser : evalAtSeries (-1 : ℤ) (statGenSeries ℤ S stat) = PowerSeries.mk fun n ↦ (a n : ℤ))
    (n : ℕ) (ϕ : S n → S n) (hϕ : Function.Involutive ϕ) [Fintype {x : S n // ϕ x = x}]
    (hfix : Fintype.card {x : S n // ϕ x = x} = a n) :
    StatExhibitsInvolutionCSP (stat n) ϕ hϕ := by
  refine statExhibitsInvolutionCSP_of_coeff_evalAtSeries_neg_one_int ?_ ϕ hϕ hfix
  rw [hser, PowerSeries.coeff_mk]

/-- **Two-way integer generating-series equivalence** across a family of involutions `ϕ n` with
`|S_n^{ϕ_n}| = a n`: `StatExhibitsInvolutionCSP` holds at every degree `n` if and only if
`evalAtSeries (-1 : ℤ) (statGenSeries ℤ S stat) = PowerSeries.mk (fun n ↦ (a n : ℤ))`. -/
theorem forall_statExhibitsInvolutionCSP_iff_evalAtSeries_neg_one_int
    {S : ℕ → Type*} [∀ n, Fintype (S n)] (stat : ∀ n, S n → ℕ) {a : ℕ → ℕ}
    (ϕ : ∀ n, S n → S n) (hϕ : ∀ n, Function.Involutive (ϕ n))
    [∀ n, Fintype {x : S n // ϕ n x = x}]
    (hfix : ∀ n, Fintype.card {x : S n // ϕ n x = x} = a n) :
    (∀ n, StatExhibitsInvolutionCSP (stat n) (ϕ n) (hϕ n)) ↔
      evalAtSeries (-1 : ℤ) (statGenSeries ℤ S stat) = PowerSeries.mk fun n ↦ (a n : ℤ) := by
  rw [PowerSeries.ext_iff]
  refine forall_congr' fun n ↦ ?_
  rw [statExhibitsInvolutionCSP_iff_coeff_evalAtSeries_neg_one_int, hfix n, PowerSeries.coeff_mk]

/-- **Uniform real generating-series CSP criterion**: if
`evalAtSeries (-1 : ℝ) (statGenSeries ℝ S stat) = PowerSeries.mk (fun n ↦ (a n : ℝ))`, then for
every `n : ℕ` and every involution `ϕ : S n → S n` with `a n` fixed points,
`StatExhibitsInvolutionCSP (stat n) ϕ hϕ` holds. -/
theorem statExhibitsInvolutionCSP_of_evalAtSeries_neg_one_real
    {S : ℕ → Type*} [∀ n, Fintype (S n)] {stat : ∀ n, S n → ℕ} {a : ℕ → ℕ}
    (hser : evalAtSeries (-1 : ℝ) (statGenSeries ℝ S stat) = PowerSeries.mk fun n ↦ (a n : ℝ))
    (n : ℕ) (ϕ : S n → S n) (hϕ : Function.Involutive ϕ) [Fintype {x : S n // ϕ x = x}]
    (hfix : Fintype.card {x : S n // ϕ x = x} = a n) :
    StatExhibitsInvolutionCSP (stat n) ϕ hϕ := by
  refine statExhibitsInvolutionCSP_of_coeff_evalAtSeries_neg_one_real ?_ ϕ hϕ hfix
  rw [hser, PowerSeries.coeff_mk]

/-- **Two-way real generating-series equivalence** across a family of involutions `ϕ n` with
`|S_n^{ϕ_n}| = a n`: `StatExhibitsInvolutionCSP` holds at every degree `n` if and only if
`evalAtSeries (-1 : ℝ) (statGenSeries ℝ S stat) = PowerSeries.mk (fun n ↦ (a n : ℝ))`. -/
theorem forall_statExhibitsInvolutionCSP_iff_evalAtSeries_neg_one_real
    {S : ℕ → Type*} [∀ n, Fintype (S n)] (stat : ∀ n, S n → ℕ) {a : ℕ → ℕ}
    (ϕ : ∀ n, S n → S n) (hϕ : ∀ n, Function.Involutive (ϕ n))
    [∀ n, Fintype {x : S n // ϕ n x = x}]
    (hfix : ∀ n, Fintype.card {x : S n // ϕ n x = x} = a n) :
    (∀ n, StatExhibitsInvolutionCSP (stat n) (ϕ n) (hϕ n)) ↔
      evalAtSeries (-1 : ℝ) (statGenSeries ℝ S stat) = PowerSeries.mk fun n ↦ (a n : ℝ) := by
  rw [PowerSeries.ext_iff]
  refine forall_congr' fun n ↦ ?_
  rw [statExhibitsInvolutionCSP_iff_coeff_evalAtSeries_neg_one_real, hfix n, PowerSeries.coeff_mk]

end CSPCriteria

section ContinuedFraction

/-- `PaperLib.CyclicSieving.evalAtSeries r` commutes with formal generalized continued-fraction
limits `PowerSeries.cfLimit A B` whenever every `A k` has a unit constant coefficient and every
`B k` has zero constant coefficient. -/
theorem evalAtSeries_cfLimit {R : Type*} [CommRing R] (r : R)
    {A B : ℕ → (R[X])⟦X⟧}
    (hA : ∀ k, IsUnit (PowerSeries.constantCoeff (A k)))
    (hB : ∀ k, PowerSeries.constantCoeff (B k) = 0) :
    evalAtSeries r (PowerSeries.cfLimit A B) =
      PowerSeries.cfLimit (fun k ↦ evalAtSeries r (A k)) (fun k ↦ evalAtSeries r (B k)) :=
  PowerSeries.map_cfLimit (Polynomial.evalRingHom r) hA hB

/-- `PaperLib.CyclicSieving.evalAtSeries r` commutes with `Ring.inverse (PowerSeries.cfLimit A B)`
for admissible continued-fraction partial sequences `(A, B)`. -/
theorem evalAtSeries_inv_cfLimit {R : Type*} [CommRing R] (r : R)
    {A B : ℕ → (R[X])⟦X⟧}
    (hA : ∀ k, IsUnit (PowerSeries.constantCoeff (A k)))
    (hB : ∀ k, PowerSeries.constantCoeff (B k) = 0) :
    evalAtSeries r (Ring.inverse (PowerSeries.cfLimit A B)) =
      Ring.inverse
        (PowerSeries.cfLimit (fun k ↦ evalAtSeries r (A k)) (fun k ↦ evalAtSeries r (B k))) := by
  have hu : IsUnit (PowerSeries.cfLimit A B) := PowerSeries.isUnit_cfLimit (hA 0) (hB 0)
  rw [hu.map_ringInverse (evalAtSeries r), evalAtSeries_cfLimit r hA hB]

/-- **Continued-fraction specialization bridge**: if a graded statistic generating series equals
`Ring.inverse (PowerSeries.cfLimit A B)` with unit constant coefficients on `A` and zero constant
coefficients on `B`, then specializing at `r : R` equals the inverse of the specialized continued
fraction. -/
theorem evalAtSeries_statGenSeries_of_eq_inv_cfLimit {R : Type*} [CommRing R]
    {S : ℕ → Type*} [∀ n, Fintype (S n)] {stat : ∀ n, S n → ℕ}
    {A B : ℕ → (R[X])⟦X⟧}
    (hcf : statGenSeries R S stat = Ring.inverse (PowerSeries.cfLimit A B))
    (hA : ∀ k, IsUnit (PowerSeries.constantCoeff (A k)))
    (hB : ∀ k, PowerSeries.constantCoeff (B k) = 0) (r : R) :
    evalAtSeries r (statGenSeries R S stat) =
      Ring.inverse
        (PowerSeries.cfLimit (fun k ↦ evalAtSeries r (A k)) (fun k ↦ evalAtSeries r (B k))) := by
  rw [hcf, evalAtSeries_inv_cfLimit r hA hB]

/-- **Continued-fraction $q = -1$ CSP criterion over `ℤ`**: if `statGenSeries ℤ S stat` is the
inverse of `PowerSeries.cfLimit A B` and the specialized continued-fraction inverse at `q = -1`
equals `∑ n, a_n X ^ n`, then every involution on `S n` with `a n` fixed points exhibits
`StatExhibitsInvolutionCSP`. -/
theorem statExhibitsInvolutionCSP_of_statGenSeries_eq_inv_cfLimit_int
    {S : ℕ → Type*} [∀ n, Fintype (S n)] {stat : ∀ n, S n → ℕ}
    {A B : ℕ → (ℤ[X])⟦X⟧} {a : ℕ → ℕ}
    (hcf : statGenSeries ℤ S stat = Ring.inverse (PowerSeries.cfLimit A B))
    (hA : ∀ k, IsUnit (PowerSeries.constantCoeff (A k)))
    (hB : ∀ k, PowerSeries.constantCoeff (B k) = 0)
    (hspec : Ring.inverse
      (PowerSeries.cfLimit (fun k ↦ evalAtSeries (-1 : ℤ) (A k))
        (fun k ↦ evalAtSeries (-1 : ℤ) (B k))) =
      PowerSeries.mk fun n ↦ (a n : ℤ))
    (n : ℕ) (ϕ : S n → S n) (hϕ : Function.Involutive ϕ) [Fintype {x : S n // ϕ x = x}]
    (hfix : Fintype.card {x : S n // ϕ x = x} = a n) :
    StatExhibitsInvolutionCSP (stat n) ϕ hϕ := by
  refine statExhibitsInvolutionCSP_of_evalAtSeries_neg_one_int ?_ n ϕ hϕ hfix
  rw [evalAtSeries_statGenSeries_of_eq_inv_cfLimit hcf hA hB (-1), hspec]

/-- **Continued-fraction $q = -1$ CSP criterion over `ℝ`**: if `statGenSeries ℝ S stat` is the
inverse of `PowerSeries.cfLimit A B` and the specialized continued-fraction inverse at `q = -1`
equals `∑ n, a_n X ^ n`, then every involution on `S n` with `a n` fixed points exhibits
`StatExhibitsInvolutionCSP`. -/
theorem statExhibitsInvolutionCSP_of_statGenSeries_eq_inv_cfLimit_real
    {S : ℕ → Type*} [∀ n, Fintype (S n)] {stat : ∀ n, S n → ℕ}
    {A B : ℕ → (ℝ[X])⟦X⟧} {a : ℕ → ℕ}
    (hcf : statGenSeries ℝ S stat = Ring.inverse (PowerSeries.cfLimit A B))
    (hA : ∀ k, IsUnit (PowerSeries.constantCoeff (A k)))
    (hB : ∀ k, PowerSeries.constantCoeff (B k) = 0)
    (hspec : Ring.inverse
      (PowerSeries.cfLimit (fun k ↦ evalAtSeries (-1 : ℝ) (A k))
        (fun k ↦ evalAtSeries (-1 : ℝ) (B k))) =
      PowerSeries.mk fun n ↦ (a n : ℝ))
    (n : ℕ) (ϕ : S n → S n) (hϕ : Function.Involutive ϕ) [Fintype {x : S n // ϕ x = x}]
    (hfix : Fintype.card {x : S n // ϕ x = x} = a n) :
    StatExhibitsInvolutionCSP (stat n) ϕ hϕ := by
  refine statExhibitsInvolutionCSP_of_evalAtSeries_neg_one_real ?_ n ϕ hϕ hfix
  rw [evalAtSeries_statGenSeries_of_eq_inv_cfLimit hcf hA hB (-1), hspec]

end ContinuedFraction

section Witnesses

/-- Closed-form inverse identity `(1 - q X)⁻¹` in `(ℤ[X])⟦X⟧` for the degree-weighted singleton
family `S n = Unit`, `stat n _ = n`. -/
theorem statGenSeries_unit_deg_eq_inv :
    statGenSeries ℤ (fun _ ↦ Unit) (fun n _ ↦ n) =
      Ring.inverse (1 - PowerSeries.C (Polynomial.X : ℤ[X]) * PowerSeries.X) := by
  set D : (ℤ[X])⟦X⟧ := 1 - PowerSeries.C (Polynomial.X : ℤ[X]) * PowerSeries.X
  have hDu : IsUnit D := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [D]
  have hmul : statGenSeries ℤ (fun _ ↦ Unit) (fun n _ ↦ n) * D = 1 := by
    refine PowerSeries.ext fun n ↦ ?_
    rcases n with _ | n
    · simp [D, statPoly_def]
    · simp only [D, mul_sub, mul_one, map_sub, ← mul_assoc, PowerSeries.coeff_succ_mul_X,
        PowerSeries.coeff_mul_C, coeff_statGenSeries, statPoly_def,
        Fintype.univ_punit, Finset.sum_singleton, pow_succ, PowerSeries.coeff_one]
      simp
  calc
    statGenSeries ℤ (fun _ ↦ Unit) (fun n _ ↦ n)
      = statGenSeries ℤ (fun _ ↦ Unit) (fun n _ ↦ n) * (D * Ring.inverse D) := by
        rw [Ring.mul_inverse_cancel D hDu, mul_one]
    _ = (statGenSeries ℤ (fun _ ↦ Unit) (fun n _ ↦ n) * D) * Ring.inverse D := by ring
    _ = Ring.inverse D := by rw [hmul, one_mul]

/-- Specializing `statGenSeries ℤ (fun _ ↦ Unit) (fun n _ ↦ n)` at `q = -1` yields `(1 + X)⁻¹ =
∑_{n ≥ 0} (-1) ^ n X ^ n` in `ℤ⟦X⟧`. -/
theorem evalAtSeries_neg_one_unit_deg :
    evalAtSeries (-1 : ℤ) (statGenSeries ℤ (fun _ ↦ Unit) (fun n _ ↦ n)) =
      Ring.inverse (1 + (PowerSeries.X : ℤ⟦X⟧)) ∧
    evalAtSeries (-1 : ℤ) (statGenSeries ℤ (fun _ ↦ Unit) (fun n _ ↦ n)) =
      PowerSeries.mk fun n ↦ (-1 : ℤ) ^ n := by
  refine ⟨?_, ?_⟩
  · have hDu : IsUnit (1 - PowerSeries.C (Polynomial.X : ℤ[X]) * PowerSeries.X) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simp
    rw [statGenSeries_unit_deg_eq_inv, evalAtSeries_ringInverse_of_isUnit (-1) hDu]
    congr 1
    simp [sub_neg_eq_add]
  · ext n
    simp

/-- **Parity-even CSP witness**: for every `m : ℕ`, the degree-`2 * m` singleton statistic
exhibits `StatExhibitsInvolutionCSP` under `id`, proved via the single-degree `(1 + X)⁻¹`
specialization criterion. -/
theorem statExhibitsInvolutionCSP_unit_even (m : ℕ) :
    StatExhibitsInvolutionCSP (fun _ : Unit ↦ 2 * m) id (fun _ ↦ rfl) := by
  refine statExhibitsInvolutionCSP_of_coeff_evalAtSeries_neg_one_int
    (S := fun _ ↦ Unit) (stat := fun n _ ↦ n) (n := 2 * m) (k := 1) ?_
    id (fun _ ↦ rfl) (by simp)
  rw [evalAtSeries_neg_one_unit_deg.2, PowerSeries.coeff_mk]
  exact Even.neg_one_pow ⟨m, by ring⟩

/-- **Odd-degree sharpness obstruction**: for every `m : ℕ`, `[X ^ (2m + 1)] (1 + X)⁻¹ = -1 < 0`,
so *no* involution `ϕ : Unit → Unit` can exhibit `StatExhibitsInvolutionCSP` at odd degree
`2 * m + 1`. -/
theorem not_statExhibitsInvolutionCSP_unit_odd (m : ℕ) (ϕ : Unit → Unit)
    (hϕ : Function.Involutive ϕ) :
    ¬ StatExhibitsInvolutionCSP (fun _ : Unit ↦ 2 * m + 1) ϕ hϕ := by
  rw [statExhibitsInvolutionCSP_iff_coeff_evalAtSeries_neg_one_int
    (S := fun _ ↦ Unit) (stat := fun n _ ↦ n) (2 * m + 1) ϕ hϕ]
  rw [evalAtSeries_neg_one_unit_deg.2, PowerSeries.coeff_mk, Odd.neg_one_pow ⟨m, rfl⟩]
  omega

/-- Order-reversing involution `k ↦ n - k` on `Fin (n + 1)`. -/
def finRev (n : ℕ) (k : Fin (n + 1)) : Fin (n + 1) :=
  ⟨n - k.val, by omega⟩

/-- `PaperLib.CyclicSieving.finRev n` is an involution on `Fin (n + 1)`. -/
theorem finRev_involutive (n : ℕ) : Function.Involutive (finRev n) := fun k ↦ by
  ext
  simp only [finRev]
  omega

/-- Fixed-point cardinality of `PaperLib.CyclicSieving.finRev n` on `Fin (n + 1)`: `1` when `n`
is even and `0` when `n` is odd. -/
theorem card_fixed_finRev (n : ℕ) :
    Fintype.card {k : Fin (n + 1) // finRev n k = k} = if n % 2 = 0 then 1 else 0 := by
  split_ifs with hn
  · have huniq : Unique {k : Fin (n + 1) // finRev n k = k} :=
      { default := ⟨⟨n / 2, by omega⟩, by ext; simp only [finRev]; omega⟩
        uniq := fun ⟨k, hk⟩ ↦ by
          have hval : n - k.val = k.val := congrArg Fin.val hk
          ext
          dsimp only
          omega }
    exact Fintype.card_unique
  · have hempty : IsEmpty {k : Fin (n + 1) // finRev n k = k} :=
      ⟨fun ⟨k, hk⟩ ↦ by
        have hval : n - k.val = k.val := congrArg Fin.val hk
        omega⟩
    exact Fintype.card_eq_zero

/-- Closed-form bivariate generating series `((1 - X)(1 - q X))⁻¹` in `(ℤ[X])⟦X⟧` for
`S n = Fin (n + 1)` with `stat n k = k.val` (represented as an admissible depth-`1` continued
fraction inverse `Ring.inverse (PowerSeries.cfLimit A B)`). -/
theorem statGenSeries_fin_val_eq_inv :
    let D : (ℤ[X])⟦X⟧ :=
      (1 - PowerSeries.X) * (1 - PowerSeries.C (Polynomial.X : ℤ[X]) * PowerSeries.X)
    statGenSeries ℤ (fun n ↦ Fin (n + 1)) (fun _ k ↦ k.val) =
      Ring.inverse (PowerSeries.cfLimit (fun k ↦ if k = 0 then D else 1) (fun _ ↦ 0)) := by
  intro D
  have hcf_eq : PowerSeries.cfLimit (fun k ↦ if k = 0 then D else 1) (fun _ ↦ (0 : (ℤ[X])⟦X⟧)) =
      D := by
    have ha : ∀ k : ℕ,
        IsUnit (PowerSeries.constantCoeff (if k = 0 then D else (1 : (ℤ[X])⟦X⟧))) := fun k ↦ by
      split_ifs <;> simp [D]
    have hb : ∀ _ : ℕ, PowerSeries.constantCoeff (0 : (ℤ[X])⟦X⟧) = 0 := fun _ ↦ by simp
    rw [PowerSeries.cfLimit_eq_add_mul_inv ha hb]
    simp
  rw [hcf_eq]
  have hDu : IsUnit D := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [D]
  have hstep1 : statGenSeries ℤ (fun n ↦ Fin (n + 1)) (fun _ k ↦ k.val) *
      (1 - PowerSeries.C (Polynomial.X : ℤ[X]) * PowerSeries.X) =
      PowerSeries.mk fun _ ↦ (1 : ℤ[X]) := by
    refine PowerSeries.ext fun n ↦ ?_
    rcases n with _ | n
    · simp [statPoly_def]
    · rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mk]
      have hmulX : PowerSeries.coeff (n + 1)
          (statGenSeries ℤ (fun m ↦ Fin (m + 1)) (fun _ k ↦ k.val) *
            (PowerSeries.C (Polynomial.X : ℤ[X]) * PowerSeries.X)) =
          (Polynomial.X : ℤ[X]) * statPoly ℤ (fun k : Fin (n + 1) ↦ k.val) := by
        rw [← mul_assoc, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C,
          coeff_statGenSeries, mul_comm]
      rw [hmulX, coeff_statGenSeries]
      simp only [statPoly_def, Fin.sum_univ_eq_sum_range]
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [pow_zero, ← pow_succ']
      abel
  have hmul : statGenSeries ℤ (fun n ↦ Fin (n + 1)) (fun _ k ↦ k.val) * D = 1 := by
    have hgeom : (PowerSeries.mk fun _ ↦ (1 : ℤ[X])) * (1 - PowerSeries.X) = 1 := by
      refine PowerSeries.ext fun n ↦ ?_
      rcases n with _ | n
      · simp
      · simp [mul_sub, PowerSeries.coeff_succ_mul_X]
    calc
      statGenSeries ℤ (fun n ↦ Fin (n + 1)) (fun _ k ↦ k.val) * D
        = (statGenSeries ℤ (fun n ↦ Fin (n + 1)) (fun _ k ↦ k.val) *
            (1 - PowerSeries.C (Polynomial.X : ℤ[X]) * PowerSeries.X)) * (1 - PowerSeries.X) := by
          simp only [D]
          ring
      _ = 1 := by rw [hstep1, hgeom]
  calc
    statGenSeries ℤ (fun n ↦ Fin (n + 1)) (fun _ k ↦ k.val)
      = statGenSeries ℤ (fun n ↦ Fin (n + 1)) (fun _ k ↦ k.val) * (D * Ring.inverse D) := by
        rw [Ring.mul_inverse_cancel D hDu, mul_one]
    _ = (statGenSeries ℤ (fun n ↦ Fin (n + 1)) (fun _ k ↦ k.val) * D) * Ring.inverse D := by ring
    _ = Ring.inverse D := by rw [hmul, one_mul]

/-- Specializing the `Fin (n + 1)` continued fraction at `q = -1` yields `(1 - X ^ 2)⁻¹ =
∑_{m ≥ 0} X ^ (2m)` in `ℤ⟦X⟧`. -/
theorem evalAtSeries_neg_one_fin_val :
    evalAtSeries (-1 : ℤ) (statGenSeries ℤ (fun n ↦ Fin (n + 1)) (fun _ k ↦ k.val)) =
      Ring.inverse (1 - (PowerSeries.X : ℤ⟦X⟧) ^ 2) ∧
    evalAtSeries (-1 : ℤ) (statGenSeries ℤ (fun n ↦ Fin (n + 1)) (fun _ k ↦ k.val)) =
      PowerSeries.mk fun n ↦ ((if n % 2 = 0 then 1 else 0 : ℕ) : ℤ) := by
  set D : (ℤ[X])⟦X⟧ :=
    (1 - PowerSeries.X) * (1 - PowerSeries.C (Polynomial.X : ℤ[X]) * PowerSeries.X)
  have hA : ∀ k : ℕ,
      IsUnit (PowerSeries.constantCoeff (if k = 0 then D else (1 : (ℤ[X])⟦X⟧))) := fun k ↦ by
    split_ifs <;> simp [D]
  have hB : ∀ _ : ℕ, PowerSeries.constantCoeff (0 : (ℤ[X])⟦X⟧) = 0 := fun _ ↦ by simp
  have hspec_cf :
      PowerSeries.cfLimit
        (fun k ↦ evalAtSeries (-1 : ℤ) (if k = 0 then D else 1))
        (fun _ ↦ evalAtSeries (-1 : ℤ) (0 : (ℤ[X])⟦X⟧)) =
      1 - (PowerSeries.X : ℤ⟦X⟧) ^ 2 := by
    have ha' : ∀ k : ℕ, IsUnit (PowerSeries.constantCoeff
        (evalAtSeries (-1 : ℤ) (if k = 0 then D else 1))) := fun k ↦
      (hA k).map (Polynomial.evalRingHom (-1 : ℤ)) |> fun h ↦ by simpa using h
    have hb' : ∀ _ : ℕ,
        PowerSeries.constantCoeff (evalAtSeries (-1 : ℤ) (0 : (ℤ[X])⟦X⟧)) = 0 := fun _ ↦ by simp
    rw [PowerSeries.cfLimit_eq_add_mul_inv ha' hb']
    simp only [↓reduceIte, map_zero, zero_mul, add_zero, D, map_mul, map_sub, map_one, map_neg,
      evalAtSeries_X, evalAtSeries_C, Polynomial.eval_X]
    ring
  have h1 : evalAtSeries (-1 : ℤ) (statGenSeries ℤ (fun n ↦ Fin (n + 1)) (fun _ k ↦ k.val)) =
      Ring.inverse (1 - (PowerSeries.X : ℤ⟦X⟧) ^ 2) := by
    rw [evalAtSeries_statGenSeries_of_eq_inv_cfLimit statGenSeries_fin_val_eq_inv hA hB (-1),
      hspec_cf]
  refine ⟨h1, ?_⟩
  rw [h1]
  set E : ℤ⟦X⟧ := 1 - (PowerSeries.X : ℤ⟦X⟧) ^ 2
  have hEu : IsUnit E := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [E]
  set S₂ : ℤ⟦X⟧ := PowerSeries.mk fun n ↦ ((if n % 2 = 0 then 1 else 0 : ℕ) : ℤ)
  have hmul : S₂ * E = 1 := by
    refine PowerSeries.ext fun n ↦ ?_
    rcases n with _ | _ | n
    · simp [S₂, E]
    · simp [S₂, E, mul_sub, sq, ← mul_assoc, PowerSeries.coeff_succ_mul_X]
    · simp only [S₂, E, mul_sub, mul_one, map_sub, sq, ← mul_assoc,
        PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mk, PowerSeries.coeff_one]
      have hmod : (n + 1 + 1) % 2 = n % 2 := Nat.add_mod_right n 2
      simp [hmod]
  symm
  calc
    S₂ = S₂ * (E * Ring.inverse E) := by rw [Ring.mul_inverse_cancel E hEu, mul_one]
    _ = (S₂ * E) * Ring.inverse E := by ring
    _ = Ring.inverse E := by rw [hmul, one_mul]

/-- **Uniform continued-fraction CSP witness**: for every `n : ℕ`, the identity-value statistic
`k ↦ k.val` on `Fin (n + 1)` exhibits `StatExhibitsInvolutionCSP` with respect to order reversal
`finRev n`, proved uniformly via `statExhibitsInvolutionCSP_of_evalAtSeries_neg_one_int`. -/
theorem statExhibitsInvolutionCSP_fin_val_finRev (n : ℕ) :
    StatExhibitsInvolutionCSP (fun k : Fin (n + 1) ↦ k.val) (finRev n) (finRev_involutive n) :=
  statExhibitsInvolutionCSP_of_evalAtSeries_neg_one_int
    evalAtSeries_neg_one_fin_val.2 n (finRev n) (finRev_involutive n) (card_fixed_finRev n)

end Witnesses

end PaperLib.CyclicSieving
