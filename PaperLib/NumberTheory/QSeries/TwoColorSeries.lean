module

public import PaperLib.Analysis.QCalculus.QGauss
public import PaperLib.NumberTheory.QSeries.RamanujanTheta
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Shifted Infinite $q$-Pochhammer Products and Andrews--Bachraoui Generating Functions

Formal and analytic foundations for shifted infinite $q$-Pochhammer products $(X^a; X^s)_\infty$
over arbitrary commutative rings and the two-color partition generating functions
$$F_{k, m}(q) = \sum_{n = 0}^{\infty}
  \frac{(q^{2n+2}; q^2)_\infty (q^{2n+2k}; q^2)_\infty}{(q^{2n+1}; q^2)_\infty^2}\,
  q^{m(2n+1)},$$
together with formal-to-analytic evaluation bridges on the open unit disk $\lVert q \rVert < 1$,
a real-interval uniqueness principle for convergent integer formal power series, and the
Andrews--Bachraoui positivity conjecture.

## Main declarations

* `PowerSeries.qPochInfShift`, `PowerSeries.qPochInfShift_def`,
  `PowerSeries.coeff_qPochInfShift`, `PowerSeries.qPochInfShift_zero_left`,
  `PowerSeries.constantCoeff_qPochInfShift`, `PowerSeries.isUnit_qPochInfShift`,
  `PowerSeries.map_qPochInfShift`, `PowerSeries.hasProd_qPochInfShift`,
  `PowerSeries.qPochInfShift_eq_tprod`, `PowerSeries.qPochInfShift_eq_mul_shift`,
  `PowerSeries.qPochInfShift_eq_qPochhammer_mul_shift`, `PowerSeries.qPochInfShift_two_two`,
  `PowerSeries.qPochInfShift_one_two_mul_two_two`, `PowerSeries.qPochInfShift_one_two_eq_mul_inv`
* `PowerSeries.andrewsBachraouiTerm`, `PowerSeries.andrewsBachraouiTerm_def`,
  `PowerSeries.X_pow_dvd_andrewsBachraouiTerm`, `PowerSeries.andrewsBachraouiSeries`,
  `PowerSeries.andrewsBachraouiSeries_def`, `PowerSeries.coeff_andrewsBachraouiSeries`,
  `PowerSeries.map_andrewsBachraouiSeries`, `PowerSeries.hasSum_andrewsBachraouiSeries`,
  `PowerSeries.andrewsBachraouiSeries_eq_tsum`,
  `PowerSeries.constantCoeff_andrewsBachraouiSeries`,
  `PowerSeries.coeff_andrewsBachraouiSeries_zero`,
  `PowerSeries.coeff_andrewsBachraouiSeries_one`, `PowerSeries.andrewsBachraouiTerm_one_eq`,
  `PowerSeries.andrewsBachraouiSeries_witness`
* `QSeries.andrewsBachraouiAnalytic`, `QSeries.andrewsBachraouiAnalytic_def`,
  `QSeries.summable_norm_andrewsBachraouiAnalytic`,
  `QSeries.summable_norm_coeff_mul_of_summable_norm`,
  `QSeries.hasSum_coeff_mul_of_summable_norm`, `QSeries.summable_norm_coeff_qPochInfShift`,
  `QSeries.hasSum_coeff_qPochInfShift`, `QSeries.tsum_coeff_qPochInfShift`,
  `QSeries.summable_norm_coeff_invOfUnit_qPochInfShift`,
  `QSeries.hasSum_coeff_invOfUnit_qPochInfShift`, `QSeries.tsum_coeff_invOfUnit_qPochInfShift`,
  `QSeries.summable_norm_coeff_andrewsBachraouiSeries`,
  `QSeries.hasSum_coeff_andrewsBachraouiSeries`, `QSeries.tsum_coeff_andrewsBachraouiSeries`,
  `QSeries.powerSeries_eq_of_tsum_eq`, `QSeries.AndrewsBachraouiConjecture`,
  `QSeries.andrewsBachraouiConjecture_def`, `QSeries.andrewsBachraouiConjecture_iff`,
  `QSeries.andrewsBachraouiAnalytic_witness`,
  `QSeries.not_summable_andrewsBachraouiAnalytic_zero_mid`
-/

public section

namespace PowerSeries

open QAnalogue
open scoped PowerSeries.WithPiTopology

/-! ### Formal shifted infinite $q$-Pochhammer products -/

section QPochInfShift

private lemma X_pow_dvd_one_sub_X_pow_sub_one {R : Type*} [CommRing R] {d e : ℕ}
    (hde : d + 1 ≤ e) : (X : R⟦X⟧) ^ (d + 1) ∣ (1 - (X : R⟦X⟧) ^ e) - 1 := by
  rw [sub_sub_cancel_left]
  exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) hde)

private lemma coeff_eq_of_X_pow_dvd_sub {R : Type*} [CommRing R] {f g : R⟦X⟧} {d : ℕ}
    (h : (X : R⟦X⟧) ^ (d + 1) ∣ f - g) : coeff d f = coeff d g := by
  have h0 := X_pow_dvd_iff.mp h d (Nat.lt_succ_self d)
  rwa [map_sub, sub_eq_zero] at h0

private lemma map_invOfUnit {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {f : R⟦X⟧} {u : Rˣ} (hu : constantCoeff f = u) :
    map φ (invOfUnit f u) = invOfUnit (map φ f) (Units.map φ.toMonoidHom u) := by
  have hmap : constantCoeff (map φ f) = (Units.map φ.toMonoidHom u : S) := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff, hu]; rfl
  have h1 : map φ f * map φ (invOfUnit f u) = 1 := by
    rw [← map_mul, mul_invOfUnit f u hu, map_one]
  calc map φ (invOfUnit f u)
      = (invOfUnit (map φ f) (Units.map φ.toMonoidHom u) * map φ f) *
          map φ (invOfUnit f u) := by rw [invOfUnit_mul _ _ hmap, one_mul]
    _ = invOfUnit (map φ f) (Units.map φ.toMonoidHom u) := by rw [mul_assoc, h1, mul_one]

/-- Formal shifted infinite $q$-Pochhammer product
$(X^a; X^s)_\infty = \prod_{j=0}^{\infty} (1 - X^{a + s j}) \in R\llbracket X \rrbracket$. -/
noncomputable def qPochInfShift (R : Type*) [CommRing R] (a s : ℕ) : R⟦X⟧ :=
  mk fun d ↦ coeff d (∏ j ∈ Finset.range (d + 1), (1 - (X : R⟦X⟧) ^ (a + s * j)))

/-- Definitional unfolding of `PowerSeries.qPochInfShift`. -/
theorem qPochInfShift_def (R : Type*) [CommRing R] (a s : ℕ) :
    qPochInfShift R a s =
      mk fun d ↦ coeff d (∏ j ∈ Finset.range (d + 1), (1 - (X : R⟦X⟧) ^ (a + s * j))) := by
  rfl

/-- Coefficient formula for `PowerSeries.qPochInfShift`. -/
theorem coeff_qPochInfShift (R : Type*) [CommRing R] (a s d : ℕ) :
    coeff d (qPochInfShift R a s) =
      coeff d (∏ j ∈ Finset.range (d + 1), (1 - (X : R⟦X⟧) ^ (a + s * j))) := by
  exact coeff_mk d _

private lemma coeff_qPochInfShift_eq_coeff_prod (R : Type*) [CommRing R] {a s d N : ℕ}
    (hs : 1 ≤ s) (hdN : d + 1 ≤ N) :
    coeff d (qPochInfShift R a s) =
      coeff d (∏ j ∈ Finset.range N, (1 - (X : R⟦X⟧) ^ (a + s * j))) := by
  rw [coeff_qPochInfShift]
  refine (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (Finset.range_mono hdN)
    fun j hj ↦ ?_).symm
  have hj' : d + 1 ≤ j := Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hj).2)
  exact X_pow_dvd_one_sub_X_pow_sub_one
    (by have := Nat.le_mul_of_pos_left j hs; omega : d + 1 ≤ a + s * j)

/-- Degenerate shift `a = 0`: `(1; X^s)_∞ = 0` because the `j = 0` factor is `1 - X^0 = 0`. -/
@[simp, grind =]
theorem qPochInfShift_zero_left (R : Type*) [CommRing R] (s : ℕ) : qPochInfShift R 0 s = 0 := by
  ext d; rw [coeff_qPochInfShift, Finset.prod_range_succ']; simp

/-- Constant coefficient of `PowerSeries.qPochInfShift R a s` equals `1` when `1 ≤ a`. -/
@[simp, grind =]
theorem constantCoeff_qPochInfShift (R : Type*) [CommRing R] {a s : ℕ} (ha : 1 ≤ a) :
    constantCoeff (qPochInfShift R a s) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_qPochInfShift, Finset.range_one,
    Finset.prod_singleton, mul_zero, add_zero, coeff_zero_eq_constantCoeff, map_sub, map_one,
    map_pow, constantCoeff_X, zero_pow (by omega), sub_zero]

/-- Whenever `1 ≤ a`, `PowerSeries.qPochInfShift R a s` is a unit in `R⟦X⟧`. -/
theorem isUnit_qPochInfShift (R : Type*) [CommRing R] {a s : ℕ} (ha : 1 ≤ a) :
    IsUnit (qPochInfShift R a s) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_qPochInfShift R ha]; exact isUnit_one

/-- Ring homomorphisms commute with `PowerSeries.qPochInfShift`. -/
theorem map_qPochInfShift {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a s : ℕ) :
    map φ (qPochInfShift R a s) = qPochInfShift S a s := by
  ext d
  rw [coeff_map, coeff_qPochInfShift, coeff_qPochInfShift, ← coeff_map, map_prod]
  simp [map_sub, map_one, map_pow, map_X]

/-- Infinite-product convergence `HasProd (fun j ↦ 1 - X ^ (a + s * j)) (qPochInfShift R a s)`
for `1 ≤ s` in the coefficientwise topology. -/
theorem hasProd_qPochInfShift (R : Type*) [CommRing R] [TopologicalSpace R] (a : ℕ) {s : ℕ}
    (hs : 1 ≤ s) :
    HasProd (fun j : ℕ ↦ 1 - (X : R⟦X⟧) ^ (a + s * j)) (qPochInfShift R a s) := by
  rw [qPochInfShift_def]
  refine WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1))
    fun d j hj ↦ ?_
  have hj' : d + 1 ≤ j := Nat.le_of_not_lt (Finset.mem_range.not.mp hj)
  exact X_pow_dvd_one_sub_X_pow_sub_one
    (by have := Nat.le_mul_of_pos_left j hs; omega : d + 1 ≤ a + s * j)

/-- Infinite-product `tprod` representation of `PowerSeries.qPochInfShift` for `1 ≤ s` over a
Hausdorff topological ring `R`. -/
theorem qPochInfShift_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] (a : ℕ)
    {s : ℕ} (hs : 1 ≤ s) :
    qPochInfShift R a s = ∏' j : ℕ, (1 - (X : R⟦X⟧) ^ (a + s * j)) :=
  (hasProd_qPochInfShift R a hs).tprod_eq.symm

/-- Single-step algebraic recurrence `(X^a; X^s)_∞ = (1 - X^a) * (X^(a+s); X^s)_∞` for `1 ≤ s`,
without topological assumptions on `R`. -/
theorem qPochInfShift_eq_mul_shift (R : Type*) [CommRing R] (a s : ℕ) (hs : 1 ≤ s) :
    qPochInfShift R a s = (1 - (X : R⟦X⟧) ^ a) * qPochInfShift R (a + s) s := by
  ext d
  let P : R⟦X⟧ := ∏ j ∈ Finset.range (d + 1), (1 - (X : R⟦X⟧) ^ ((a + s) + s * j))
  have hdiv : (X : R⟦X⟧) ^ (d + 1) ∣ qPochInfShift R (a + s) s - P := by
    rw [X_pow_dvd_iff]; intro m hm
    rw [map_sub, coeff_qPochInfShift_eq_coeff_prod R hs (by omega : m + 1 ≤ d + 1), sub_self]
  have hmul : (X : R⟦X⟧) ^ (d + 1) ∣
      (1 - (X : R⟦X⟧) ^ a) * qPochInfShift R (a + s) s - (1 - (X : R⟦X⟧) ^ a) * P := by
    rw [← mul_sub]; exact dvd_mul_of_dvd_right hdiv _
  rw [coeff_eq_of_X_pow_dvd_sub hmul]
  have hprod : (1 - (X : R⟦X⟧) ^ a) * P =
      ∏ j ∈ Finset.range (d + 2), (1 - (X : R⟦X⟧) ^ (a + s * j)) := by
    rw [Finset.prod_range_succ' (fun j ↦ (1 - (X : R⟦X⟧) ^ (a + s * j))) (d + 1),
      mul_zero, add_zero, mul_comm _ (1 - (X : R⟦X⟧) ^ a)]
    refine congrArg ((1 - (X : R⟦X⟧) ^ a) * ·) (Finset.prod_congr rfl fun j _ ↦ ?_)
    rw [show a + s + s * j = a + s * (j + 1) by ring]
  rw [hprod, coeff_qPochInfShift_eq_coeff_prod R hs (by omega : d + 1 ≤ d + 2)]

/-- Finite-prefix factorization `(X^a; X^s)_∞ = (X^a; X^s)_n * (X^(a + s*n); X^s)_∞` for
`1 ≤ s`. -/
theorem qPochInfShift_eq_qPochhammer_mul_shift (R : Type*) [CommRing R] (a s n : ℕ) (hs : 1 ≤ s) :
    qPochInfShift R a s =
      QAnalogue.qPochhammer ((X : R⟦X⟧) ^ a) ((X : R⟦X⟧) ^ s) n *
        qPochInfShift R (a + s * n) s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, qPochInfShift_eq_mul_shift R (a + s * n) s hs,
      QAnalogue.qPochhammer_succ_right, ← pow_mul (X : R⟦X⟧), ← pow_add (X : R⟦X⟧),
      show a + s * (n + 1) = a + s * n + s by ring]
    ring

/-- Identification `(X^2; X^2)_∞ = expand 2 (pentagonalSeries R)` in `R⟦X⟧`. -/
theorem qPochInfShift_two_two (R : Type*) [CommRing R] :
    qPochInfShift R 2 2 = expand 2 (NeZero.ne 2) (pentagonalSeries R) := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  rw [qPochInfShift_eq_tprod R 2 (by omega),
    expand_pentagonalSeries_eq_tprod (R := R) (NeZero.ne 2)]
  exact tprod_congr fun j ↦ by rw [show 2 + 2 * j = 2 * (j + 1) by omega]

/-- Parity factorization `(X; X^2)_∞ * (X^2; X^2)_∞ = (X; X)_∞` in `R⟦X⟧`. -/
theorem qPochInfShift_one_two_mul_two_two (R : Type*) [CommRing R] :
    qPochInfShift R 1 2 * qPochInfShift R 2 2 = pentagonalSeries R := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  rw [qPochInfShift_eq_tprod R 1 (by omega), qPochInfShift_two_two]
  simpa only [add_comm 1] using tprod_one_sub_odd_mul_expand_two (R := R)

/-- Explicit unit-inverse formula `(X; X^2)_∞ = (X; X)_∞ * (X^2; X^2)_∞⁻¹` in `R⟦X⟧`. -/
theorem qPochInfShift_one_two_eq_mul_inv (R : Type*) [CommRing R] :
    qPochInfShift R 1 2 =
      pentagonalSeries R * invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1 := by
  have hcc : constantCoeff (expand 2 (NeZero.ne 2) (pentagonalSeries R)) = ((1 : Rˣ) : R) := by
    rw [← coeff_zero_eq_constantCoeff_apply, ← mul_zero 2, coeff_expand_mul,
      coeff_zero_eq_constantCoeff, constantCoeff_pentagonalSeries, Units.val_one]
  calc qPochInfShift R 1 2
      = qPochInfShift R 1 2 *
          (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
            invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1) := by
        rw [mul_invOfUnit _ 1 hcc, mul_one]
    _ = (qPochInfShift R 1 2 * qPochInfShift R 2 2) *
          invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1 := by
        rw [← qPochInfShift_two_two, mul_assoc]
    _ = pentagonalSeries R * invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1 := by
        rw [qPochInfShift_one_two_mul_two_two]

end QPochInfShift

/-! ### Formal Andrews--Bachraoui generating functions -/

section AndrewsBachraouiSeries

private lemma constantCoeff_qPochhammer_X_pow (R : Type*) [CommRing R] {a s : ℕ}
    (ha : 1 ≤ a) (n : ℕ) :
    constantCoeff (QAnalogue.qPochhammer ((X : R⟦X⟧) ^ a) ((X : R⟦X⟧) ^ s) n) = 1 := by
  rw [QAnalogue.qPochhammer_def, map_prod]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  rw [map_sub, map_one, map_mul, map_pow, map_pow, constantCoeff_X, zero_pow (by omega),
    zero_mul, sub_zero]

private lemma invOfUnit_mul_cancel_eq {R : Type*} [CommRing R] {a b : R⟦X⟧} {ua ub : Rˣ}
    (ha : constantCoeff a = ua) (hb : constantCoeff b = ub) (c : R⟦X⟧) (h : a = c * b) :
    invOfUnit b ub = c * invOfUnit a ua := by
  calc invOfUnit b ub
      = invOfUnit b ub * (a * invOfUnit a ua) := by rw [mul_invOfUnit a ua ha, mul_one]
    _ = (invOfUnit b ub * b) * (c * invOfUnit a ua) := by rw [h]; ring
    _ = c * invOfUnit a ua := by rw [invOfUnit_mul b ub hb, one_mul]

/-- The `n`-th formal summand of the Andrews--Bachraoui generating function $F_{k, m}(X)$:
$$(X^{2n+2}; X^2)_\infty (X^{2n+2k}; X^2)_\infty (X^{2n+1}; X^2)_\infty^{-2} X^{m(2n+1)}.$$ -/
noncomputable def andrewsBachraouiTerm (R : Type*) [CommRing R] (k m n : ℕ) : R⟦X⟧ :=
  qPochInfShift R (2 * n + 2) 2 * qPochInfShift R (2 * n + 2 * k) 2 *
    invOfUnit (qPochInfShift R (2 * n + 1) 2) 1 ^ 2 * (X : R⟦X⟧) ^ (m * (2 * n + 1))

/-- Definitional unfolding of `PowerSeries.andrewsBachraouiTerm`. -/
theorem andrewsBachraouiTerm_def (R : Type*) [CommRing R] (k m n : ℕ) :
    andrewsBachraouiTerm R k m n =
      qPochInfShift R (2 * n + 2) 2 * qPochInfShift R (2 * n + 2 * k) 2 *
        invOfUnit (qPochInfShift R (2 * n + 1) 2) 1 ^ 2 * (X : R⟦X⟧) ^ (m * (2 * n + 1)) := by
  rfl

/-- Divisibility of `PowerSeries.andrewsBachraouiTerm R k m n` by `X ^ (m * (2 * n + 1))`. -/
theorem X_pow_dvd_andrewsBachraouiTerm (R : Type*) [CommRing R] (k m n : ℕ) :
    (X : R⟦X⟧) ^ (m * (2 * n + 1)) ∣ andrewsBachraouiTerm R k m n := by
  rw [andrewsBachraouiTerm_def]; exact dvd_mul_left _ _

/-- The formal Andrews--Bachraoui two-color generating series
$$F_{k, m}(X) = \sum_{n=0}^{\infty} \mathrm{andrewsBachraouiTerm}_{k, m, n}(X)
  \in R\llbracket X \rrbracket.$$ -/
noncomputable def andrewsBachraouiSeries (R : Type*) [CommRing R] (k m : ℕ) : R⟦X⟧ :=
  mk fun d ↦ coeff d (∑ n ∈ Finset.range (d + 1), andrewsBachraouiTerm R k m n)

/-- Definitional unfolding of `PowerSeries.andrewsBachraouiSeries`. -/
theorem andrewsBachraouiSeries_def (R : Type*) [CommRing R] (k m : ℕ) :
    andrewsBachraouiSeries R k m =
      mk fun d ↦ coeff d (∑ n ∈ Finset.range (d + 1), andrewsBachraouiTerm R k m n) := by
  rfl

/-- Coefficient extraction formula for `PowerSeries.andrewsBachraouiSeries`. -/
theorem coeff_andrewsBachraouiSeries (R : Type*) [CommRing R] (k m d : ℕ) :
    coeff d (andrewsBachraouiSeries R k m) =
      coeff d (∑ n ∈ Finset.range (d + 1), andrewsBachraouiTerm R k m n) := by
  exact coeff_mk d _

private lemma map_andrewsBachraouiTerm {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (k m n : ℕ) : map φ (andrewsBachraouiTerm R k m n) = andrewsBachraouiTerm S k m n := by
  have hcc : constantCoeff (qPochInfShift R (2 * n + 1) 2) = ((1 : Rˣ) : R) := by
    rw [constantCoeff_qPochInfShift R (by omega), Units.val_one]
  rw [andrewsBachraouiTerm_def, andrewsBachraouiTerm_def, map_mul, map_mul, map_mul, map_pow,
    map_pow, map_X, map_qPochInfShift, map_qPochInfShift, map_invOfUnit φ hcc,
    map_qPochInfShift, map_one]

/-- Ring homomorphisms commute with `PowerSeries.andrewsBachraouiSeries`. -/
theorem map_andrewsBachraouiSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (k m : ℕ) : map φ (andrewsBachraouiSeries R k m) = andrewsBachraouiSeries S k m := by
  ext d
  rw [coeff_map, coeff_andrewsBachraouiSeries, coeff_andrewsBachraouiSeries, ← coeff_map, map_sum]
  exact congrArg (coeff d) (Finset.sum_congr rfl fun n _ ↦ map_andrewsBachraouiTerm φ k m n)

/-- Coefficientwise convergence of the defining series to `PowerSeries.andrewsBachraouiSeries`
when `1 ≤ m`. -/
theorem hasSum_andrewsBachraouiSeries (R : Type*) [CommRing R] [TopologicalSpace R] (k : ℕ)
    {m : ℕ} (hm : 1 ≤ m) :
    HasSum (andrewsBachraouiTerm R k m) (andrewsBachraouiSeries R k m) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d
  rw [coeff_andrewsBachraouiSeries, map_sum]
  refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
  have hn' : d + 1 ≤ n := Nat.le_of_not_lt (Finset.mem_range.not.mp hn)
  have hpow : d + 1 ≤ m * (2 * n + 1) := by
    have := Nat.le_mul_of_pos_left (2 * n + 1) hm; omega
  exact X_pow_dvd_iff.mp ((pow_dvd_pow (X : R⟦X⟧) hpow).trans
    (X_pow_dvd_andrewsBachraouiTerm R k m n)) d (Nat.lt_succ_self d)

/-- `tsum` identity for `PowerSeries.andrewsBachraouiSeries` when `1 ≤ m` over a Hausdorff
topological ring `R`. -/
theorem andrewsBachraouiSeries_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    (k : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    andrewsBachraouiSeries R k m = ∑' n : ℕ, andrewsBachraouiTerm R k m n :=
  (hasSum_andrewsBachraouiSeries R k hm).tsum_eq.symm

/-- Constant coefficient of `PowerSeries.andrewsBachraouiSeries R k m` vanishes when `1 ≤ m`. -/
@[simp, grind =]
theorem constantCoeff_andrewsBachraouiSeries (R : Type*) [CommRing R] (k : ℕ) {m : ℕ}
    (hm : 1 ≤ m) : constantCoeff (andrewsBachraouiSeries R k m) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_andrewsBachraouiSeries, Finset.range_one,
    Finset.sum_singleton]
  exact X_pow_dvd_iff.mp ((pow_dvd_pow (X : R⟦X⟧) (by simpa using hm)).trans
    (X_pow_dvd_andrewsBachraouiTerm R k m 0)) 0 zero_lt_one

/-- Constant coefficient `[X^0] F_{k, m}(X) = 0` when `1 ≤ m`. -/
theorem coeff_andrewsBachraouiSeries_zero (R : Type*) [CommRing R] (k : ℕ) {m : ℕ}
    (hm : 1 ≤ m) : coeff 0 (andrewsBachraouiSeries R k m) = 0 := by
  rw [coeff_zero_eq_constantCoeff, constantCoeff_andrewsBachraouiSeries R k hm]

/-- Linear coefficient `[X^1] F_{k, 1}(X) = 1` for every `k ≥ 1`. -/
@[simp, grind =]
theorem coeff_andrewsBachraouiSeries_one (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    coeff 1 (andrewsBachraouiSeries R k 1) = 1 := by
  rw [coeff_andrewsBachraouiSeries, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton, map_add]
  have h1 : coeff 1 (andrewsBachraouiTerm R k 1 1) = 0 :=
    X_pow_dvd_iff.mp ((pow_dvd_pow (X : R⟦X⟧) (by decide : 2 ≤ 1 * (2 * 1 + 1))).trans
      (X_pow_dvd_andrewsBachraouiTerm R k 1 1)) 1 (by decide)
  have h0 : coeff 1 (andrewsBachraouiTerm R k 1 0) = 1 := by
    rw [andrewsBachraouiTerm_def]
    simp only [mul_zero, zero_add, mul_one, pow_one]
    rw [show (1 : ℕ) = 0 + 1 by rfl, coeff_succ_mul_X, coeff_zero_eq_constantCoeff,
      map_mul, map_mul, map_pow, constantCoeff_qPochInfShift R (by decide),
      constantCoeff_qPochInfShift R (by omega : 1 ≤ 2 * k), constantCoeff_invOfUnit,
      inv_one, Units.val_one]
    ring
  rw [h0, h1, add_zero]

/-- Factored `q`-Pochhammer representation of `andrewsBachraouiTerm R k 1 n` for `1 ≤ k`. -/
theorem andrewsBachraouiTerm_one_eq (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    andrewsBachraouiTerm R k 1 n =
      qPochInfShift R 2 2 ^ 2 * invOfUnit (qPochInfShift R 1 2) 1 ^ 2 *
        invOfUnit (QAnalogue.qPochhammer ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 2) (k - 1)) 1 *
        ((X : R⟦X⟧) * QAnalogue.qPochhammer (X : R⟦X⟧) ((X : R⟦X⟧) ^ 2) n ^ 2 *
          invOfUnit (QAnalogue.qPochhammer ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 2) n) 1 *
          invOfUnit (QAnalogue.qPochhammer ((X : R⟦X⟧) ^ (2 * k)) ((X : R⟦X⟧) ^ 2) n) 1 *
          (X : R⟦X⟧) ^ (2 * n)) := by
  have hccS : ∀ a : ℕ, 1 ≤ a → constantCoeff (qPochInfShift R a 2) = ((1 : Rˣ) : R) :=
    fun a ha ↦ by rw [constantCoeff_qPochInfShift R ha, Units.val_one]
  have hccQ : ∀ a m : ℕ, 1 ≤ a →
      constantCoeff (QAnalogue.qPochhammer ((X : R⟦X⟧) ^ a) ((X : R⟦X⟧) ^ 2) m) =
        ((1 : Rˣ) : R) :=
    fun a m ha ↦ by rw [constantCoeff_qPochhammer_X_pow R ha, Units.val_one]
  have h2n : qPochInfShift R 2 2 =
      QAnalogue.qPochhammer ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 2) n *
        qPochInfShift R (2 * n + 2) 2 := by
    simpa only [show 2 + 2 * n = 2 * n + 2 by omega] using
      qPochInfShift_eq_qPochhammer_mul_shift R 2 2 n (by decide)
  have h2nk : qPochInfShift R 2 2 =
      QAnalogue.qPochhammer ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 2) (k - 1) *
        QAnalogue.qPochhammer ((X : R⟦X⟧) ^ (2 * k)) ((X : R⟦X⟧) ^ 2) n *
        qPochInfShift R (2 * n + 2 * k) 2 := by
    have h := qPochInfShift_eq_qPochhammer_mul_shift R 2 2 (k - 1 + n) (by decide)
    have hpow : (X : R⟦X⟧) ^ 2 * ((X : R⟦X⟧) ^ 2) ^ (k - 1) = (X : R⟦X⟧) ^ (2 * k) := by
      rw [← pow_mul (X : R⟦X⟧), ← pow_add (X : R⟦X⟧)]; congr 1; omega
    rwa [QAnalogue.qPochhammer_add, hpow, show 2 + 2 * (k - 1 + n) = 2 * n + 2 * k by omega] at h
  have h1n : qPochInfShift R 1 2 =
      QAnalogue.qPochhammer (X : R⟦X⟧) ((X : R⟦X⟧) ^ 2) n * qPochInfShift R (2 * n + 1) 2 := by
    simpa only [pow_one, show 1 + 2 * n = 2 * n + 1 by omega] using
      qPochInfShift_eq_qPochhammer_mul_shift R 1 2 n (by decide)
  have hinv_odd := invOfUnit_mul_cancel_eq (hccS 1 (by decide)) (hccS _ (by omega)) _ h1n
  let Q2n := QAnalogue.qPochhammer ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 2) n
  let Q1 := QAnalogue.qPochhammer ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 2) (k - 1)
  let Q2 := QAnalogue.qPochhammer ((X : R⟦X⟧) ^ (2 * k)) ((X : R⟦X⟧) ^ 2) n
  have hfac1 : qPochInfShift R (2 * n + 2) 2 = qPochInfShift R 2 2 * invOfUnit Q2n 1 := by
    calc qPochInfShift R (2 * n + 2) 2
        = (invOfUnit Q2n 1 * Q2n) * qPochInfShift R (2 * n + 2) 2 := by
          rw [invOfUnit_mul Q2n 1 (hccQ 2 n (by decide)), one_mul]
      _ = qPochInfShift R 2 2 * invOfUnit Q2n 1 := by rw [mul_assoc, ← h2n, mul_comm]
  have hfac2 : qPochInfShift R (2 * n + 2 * k) 2 =
      qPochInfShift R 2 2 * invOfUnit Q1 1 * invOfUnit Q2 1 := by
    calc qPochInfShift R (2 * n + 2 * k) 2
        = (invOfUnit Q1 1 * Q1) * (invOfUnit Q2 1 * Q2) * qPochInfShift R (2 * n + 2 * k) 2 := by
          rw [invOfUnit_mul Q1 1 (hccQ 2 _ (by decide)),
            invOfUnit_mul Q2 1 (hccQ (2 * k) n (by omega)), one_mul, one_mul]
      _ = (Q1 * Q2 * qPochInfShift R (2 * n + 2 * k) 2) *
            invOfUnit Q1 1 * invOfUnit Q2 1 := by ring
      _ = qPochInfShift R 2 2 * invOfUnit Q1 1 * invOfUnit Q2 1 := by rw [← h2nk]
  rw [andrewsBachraouiTerm_def, hfac1, hfac2, hinv_odd, one_mul, pow_add, pow_one]
  ring

end AndrewsBachraouiSeries

end PowerSeries

/-! ### Analytic two-color series, formal-to-analytic bridges, uniqueness, and conjecture -/

namespace QSeries

open scoped PowerSeries Polynomial

section AnalyticDef

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Analytic Andrews--Bachraoui two-color series on the open unit disk $\lVert q \rVert < 1$:
$$F_{k, m}(q) = \sum_{n = 0}^{\infty}
  \frac{(q^{2n+2}; q^2)_\infty (q^{2n+2k}; q^2)_\infty}{(q^{2n+1}; q^2)_\infty^2}\,
  q^{m(2n+1)}.$$ -/
noncomputable def andrewsBachraouiAnalytic (k m : ℕ) (q : 𝕜) : 𝕜 :=
  ∑' n : ℕ,
    (TauCeti.qPochhammerInf (q ^ (2 * n + 2)) (q ^ 2) *
        TauCeti.qPochhammerInf (q ^ (2 * n + 2 * k)) (q ^ 2)) /
      TauCeti.qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2) ^ 2 * q ^ (m * (2 * n + 1))

/-- Definitional unfolding of `QSeries.andrewsBachraouiAnalytic`. -/
theorem andrewsBachraouiAnalytic_def (k m : ℕ) (q : 𝕜) :
    andrewsBachraouiAnalytic k m q =
      ∑' n : ℕ,
        (TauCeti.qPochhammerInf (q ^ (2 * n + 2)) (q ^ 2) *
            TauCeti.qPochhammerInf (q ^ (2 * n + 2 * k)) (q ^ 2)) /
          TauCeti.qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2) ^ 2 * q ^ (m * (2 * n + 1)) := by
  rfl

end AnalyticDef

section AnalyticSummability

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

omit [CompleteSpace 𝕜] in
private lemma norm_pow_lt_one_pos {q : 𝕜} (hq : ‖q‖ < 1) {s : ℕ} (hs : 1 ≤ s) : ‖q ^ s‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)

omit [CompleteSpace 𝕜] in
private lemma norm_qPochhammerInf_pow_le {q : 𝕜} (hq : ‖q‖ < 1) (e : ℕ) :
    ‖TauCeti.qPochhammerInf (q ^ e) (q ^ 2)‖ ≤ 2 * Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖)) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_pos hq (by decide)
  have hpow : ‖q ^ e‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
  have h1 : ‖1 - q ^ e‖ ≤ 2 := (norm_sub_le (1 : 𝕜) _).trans (by rw [norm_one]; linarith)
  have h2 : ‖q ^ 2‖ * ‖q ^ e‖ / (1 - ‖q ^ 2‖) ≤ ‖q ^ 2‖ / (1 - ‖q ^ 2‖) :=
    div_le_div_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) hpow) (sub_pos.mpr hq2).le
  exact (TauCeti.norm_qPochhammerInf_le hq2 _).trans
    (mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_nonneg _) (by norm_num))

/-- Absolute summability of `QSeries.andrewsBachraouiAnalytic k m q` for `1 ≤ m` and `‖q‖ < 1`
in any complete normed field `𝕜`. -/
theorem summable_norm_andrewsBachraouiAnalytic (k : ℕ) {m : ℕ} (hm : 1 ≤ m) {q : 𝕜}
    (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      ‖(TauCeti.qPochhammerInf (q ^ (2 * n + 2)) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ (2 * n + 2 * k)) (q ^ 2)) /
        TauCeti.qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2) ^ 2 * q ^ (m * (2 * n + 1))‖ := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_pos hq (by decide)
  have hq12_ne : TauCeti.qPochhammerInf q (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
  let C₁ : ℝ := 2 * Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖))
  let C₂ : ℝ := Real.exp (‖q‖ / (1 - ‖q ^ 2‖)) / ‖TauCeti.qPochhammerInf q (q ^ 2)‖
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (C₁ * C₁ * C₂ ^ 2))
  have hden : ‖(TauCeti.qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2))⁻¹‖ ≤ C₂ := by
    have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 q n
    rw [show q * (q ^ 2) ^ n = q ^ (2 * n + 1) by
      rw [← pow_mul, mul_comm 2 n, ← pow_succ']] at hfac
    have hne : TauCeti.qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2) ≠ 0 :=
      right_ne_zero_of_mul (hfac ▸ hq12_ne)
    have hinveq : (TauCeti.qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2))⁻¹ =
        TauCeti.qPochhammer q (q ^ 2) n / TauCeti.qPochhammerInf q (q ^ 2) := by
      rw [hfac]; field_simp [hq12_ne, left_ne_zero_of_mul (hfac ▸ hq12_ne), hne]
    rw [hinveq, norm_div]
    exact div_le_div_of_nonneg_right (QCalculus.norm_qPochhammer_le_exp q hq2 n) (norm_nonneg _)
  have hpowq : ‖q ^ (m * (2 * n + 1))‖ ≤ ‖q‖ ^ n := by
    rw [norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le
      (by have := Nat.le_mul_of_pos_left (2 * n + 1) hm; omega)
  rw [norm_mul, div_eq_mul_inv, norm_mul, norm_mul, ← inv_pow, norm_pow]
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₂ : 0 ≤ C₂ := by positivity
  have h1 := norm_qPochhammerInf_pow_le hq (2 * n + 2)
  have h2 := norm_qPochhammerInf_pow_le hq (2 * n + 2 * k)
  calc ‖TauCeti.qPochhammerInf (q ^ (2 * n + 2)) (q ^ 2)‖ *
        ‖TauCeti.qPochhammerInf (q ^ (2 * n + 2 * k)) (q ^ 2)‖ *
        ‖(TauCeti.qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2))⁻¹‖ ^ 2 *
        ‖q ^ (m * (2 * n + 1))‖
      ≤ C₁ * C₁ * C₂ ^ 2 * ‖q‖ ^ n := by gcongr

end AnalyticSummability

section FormalAnalyticBridge

open PowerSeries (coeff qPochInfShift invOfUnit andrewsBachraouiTerm andrewsBachraouiSeries)

private lemma norm_intCast_le_abs {𝕜 : Type*} [NormedField 𝕜] (z : ℤ) :
    ‖(z : 𝕜)‖ ≤ |(z : ℝ)| := by
  have hnat : ∀ n : ℕ, ‖(n : 𝕜)‖ ≤ (n : ℝ) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, Nat.cast_succ]
      exact (norm_add_le (n : 𝕜) 1).trans (by rw [norm_one]; linarith)
  cases z with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    rw [Int.negSucc_eq]; push_cast
    rw [norm_neg, abs_neg, abs_of_nonneg (by positivity)]
    simpa using hnat (n + 1)

private abbrev coePS : ℤ[X] →+* ℤ⟦X⟧ := Polynomial.coeToPowerSeries.ringHom

private lemma coePS_apply (p : ℤ[X]) : coePS p = (p : ℤ⟦X⟧) :=
  Polynomial.coeToPowerSeries.ringHom_apply

private lemma polynomial_coe_coeff (p : ℤ[X]) (d : ℕ) : coeff d (p : ℤ⟦X⟧) = p.coeff d := by
  rw [Polynomial.coeff_coe]

private lemma sum_range_le_eval₂_of_nonneg (P : ℤ[X]) {f : ℕ → ℤ} {D : ℕ}
    (hf : ∀ d < D, f d = P.coeff d) (hP : ∀ d : ℕ, 0 ≤ P.coeff d) {r : ℝ} (hr0 : 0 ≤ r) :
    (∑ d ∈ Finset.range D, ((f d : ℤ) : ℝ) * r ^ d) ≤
      Polynomial.eval₂ (Int.castRingHom ℝ) r P := by
  let M : ℕ := max D (P.natDegree + 1)
  have h1 : (∑ d ∈ Finset.range D, ((f d : ℤ) : ℝ) * r ^ d) =
      ∑ d ∈ Finset.range D, ((P.coeff d : ℤ) : ℝ) * r ^ d :=
    Finset.sum_congr rfl fun d hd ↦ by rw [hf d (Finset.mem_range.mp hd)]
  have h2 : (∑ d ∈ Finset.range D, ((P.coeff d : ℤ) : ℝ) * r ^ d) ≤
      ∑ d ∈ Finset.range M, ((P.coeff d : ℤ) : ℝ) * r ^ d :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left _ _))
      fun d _ _ ↦ mul_nonneg (by exact_mod_cast hP d) (pow_nonneg hr0 d)
  have hdeg : P.natDegree < M := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right D _)
  have hev := Polynomial.eval₂_eq_sum_range' (Int.castRingHom ℝ) hdeg r
  simp only [Int.coe_castRingHom] at hev
  exact h1.trans_le (h2.trans_eq hev.symm)

private lemma norm_eval_data_of_le {𝕜 : Type*} [NormedField 𝕜] {f g : ℤ⟦X⟧} {q : 𝕜}
    (hfg : ∀ d : ℕ, |coeff d f| ≤ coeff d g)
    (hg : Summable fun d : ℕ ↦ ((coeff d g : ℤ) : ℝ) * ‖q‖ ^ d) :
    Summable (fun d : ℕ ↦ ‖((coeff d f : ℤ) : 𝕜) * q ^ d‖) ∧
      (∑' d : ℕ, ‖((coeff d f : ℤ) : 𝕜) * q ^ d‖) ≤
        ∑' d : ℕ, ((coeff d g : ℤ) : ℝ) * ‖q‖ ^ d := by
  have hle : ∀ d : ℕ, ‖((coeff d f : ℤ) : 𝕜) * q ^ d‖ ≤ ((coeff d g : ℤ) : ℝ) * ‖q‖ ^ d := by
    intro d; rw [norm_mul, norm_pow]
    have hc : |((coeff d f : ℤ) : ℝ)| ≤ ((coeff d g : ℤ) : ℝ) := by exact_mod_cast hfg d
    exact mul_le_mul_of_nonneg_right
      ((norm_intCast_le_abs _).trans hc) (pow_nonneg (norm_nonneg q) d)
  have hs0 : Summable fun d : ℕ ↦ ‖((coeff d f : ℤ) : 𝕜) * q ^ d‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hg
  exact ⟨hs0, hs0.tsum_le_tsum hle hg⟩

private noncomputable def qPochInfShiftPos (a s : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun d ↦
    coeff d (∏ j ∈ Finset.range (d + 1), (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (a + s * j)))

private lemma coeff_qPochInfShiftPos (a s d : ℕ) :
    coeff d (qPochInfShiftPos a s) =
      coeff d (∏ j ∈ Finset.range (d + 1), (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (a + s * j))) :=
  PowerSeries.coeff_mk d _

private lemma coeff_qPochInfShiftPos_eq_coeff_prod {a s d N : ℕ} (hs : 1 ≤ s) (hdN : d + 1 ≤ N) :
    coeff d (qPochInfShiftPos a s) =
      coeff d (∏ j ∈ Finset.range N, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (a + s * j))) := by
  rw [coeff_qPochInfShiftPos]
  refine (PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (Finset.range_mono hdN)
    fun j hj ↦ ?_).symm
  have hj' : d + 1 ≤ j := Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hj).2)
  rw [add_sub_cancel_left]
  exact pow_dvd_pow (PowerSeries.X : ℤ⟦X⟧)
    (by have := Nat.le_mul_of_pos_left j hs; omega : d + 1 ≤ a + s * j)

private lemma abs_coeff_prod_one_sub_le (a s : ℕ) (t : Finset ℕ) (d : ℕ) :
    |coeff d (∏ j ∈ t, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (a + s * j)))| ≤
      coeff d (∏ j ∈ t, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (a + s * j))) := by
  induction t using Finset.induction generalizing d with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, PowerSeries.coeff_one]
    split_ifs <;> norm_num
  | @insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, PowerSeries.coeff_mul,
      PowerSeries.coeff_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun kl _ ↦ ?_)
    rw [abs_mul]
    have h1 : |coeff kl.1 (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (a + s * j))| ≤
        coeff kl.1 (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (a + s * j)) := by
      rw [map_sub, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
      split_ifs <;> norm_num
    exact mul_le_mul h1 (ih kl.2) (abs_nonneg _) ((abs_nonneg _).trans h1)

private lemma coeff_prod_one_add_nonneg (a s : ℕ) (t : Finset ℕ) (d : ℕ) :
    0 ≤ coeff d (∏ j ∈ t, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (a + s * j))) :=
  (abs_nonneg _).trans (abs_coeff_prod_one_sub_le a s t d)

private lemma abs_coeff_prod_one_sub_le_pos {a s N d : ℕ} (hs : 1 ≤ s) :
    |coeff d (∏ j ∈ Finset.range N, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (a + s * j)))| ≤
      coeff d (qPochInfShiftPos a s) := by
  have hmono : ∀ {m N : ℕ}, m ≤ N →
      coeff d (∏ j ∈ Finset.range m, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (a + s * j))) ≤
        coeff d (∏ j ∈ Finset.range N, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (a + s * j))) := by
    intro m N hmn
    induction hmn with
    | refl => exact le_rfl
    | @step N _ ih =>
      refine ih.trans ?_
      rw [Finset.prod_range_succ, mul_add, mul_one, map_add, PowerSeries.coeff_mul_X_pow']
      split_ifs
      · exact le_add_of_nonneg_right (coeff_prod_one_add_nonneg a s (Finset.range N) _)
      · rw [add_zero]
  rcases le_or_gt N (d + 1) with hle | hlt
  · exact (abs_coeff_prod_one_sub_le a s (Finset.range N) d).trans
      ((hmono hle).trans_eq (coeff_qPochInfShiftPos a s d).symm)
  · rw [← PowerSeries.coeff_qPochInfShift_eq_coeff_prod ℤ hs hlt.le,
      PowerSeries.coeff_qPochInfShift]
    exact (abs_coeff_prod_one_sub_le a s (Finset.range (d + 1)) d).trans_eq
      (coeff_qPochInfShiftPos a s d).symm

private lemma abs_coeff_qPochInfShift_le_pos (a s d : ℕ) :
    |coeff d (qPochInfShift ℤ a s)| ≤ coeff d (qPochInfShiftPos a s) := by
  rw [PowerSeries.coeff_qPochInfShift, coeff_qPochInfShiftPos]
  exact abs_coeff_prod_one_sub_le a s (Finset.range (d + 1)) d

private lemma summable_qPochInfShiftPos_mul_pow {a s : ℕ} (ha : 1 ≤ a) (hs : 1 ≤ s)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun d : ℕ ↦ ((coeff d (qPochInfShiftPos a s) : ℤ) : ℝ) * r ^ d) ∧
      (∑' d : ℕ, ((coeff d (qPochInfShiftPos a s) : ℤ) : ℝ) * r ^ d) ≤
        Real.exp (r / (1 - r)) := by
  have hsum_le : ∀ D : ℕ,
      (∑ d ∈ Finset.range D, ((coeff d (qPochInfShiftPos a s) : ℤ) : ℝ) * r ^ d) ≤
        Real.exp (r / (1 - r)) := fun D ↦ by
    let P : ℤ[X] := ∏ j ∈ Finset.range D, (1 + (Polynomial.X : ℤ[X]) ^ (a + s * j))
    have hcoeP : (P : ℤ⟦X⟧) =
        ∏ j ∈ Finset.range D, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (a + s * j)) := by
      rw [← coePS_apply]
      simp only [P, map_prod, map_add, map_one, map_pow, coePS_apply, Polynomial.coe_X]
    have hmatch : ∀ d < D, coeff d (qPochInfShiftPos a s) = P.coeff d := fun d hd ↦ by
      rw [coeff_qPochInfShiftPos_eq_coeff_prod hs (by omega : d + 1 ≤ D), ← hcoeP,
        polynomial_coe_coeff]
    have hP_nn : ∀ d : ℕ, 0 ≤ P.coeff d := fun d ↦ by
      rw [← polynomial_coe_coeff, hcoeP]; exact coeff_prod_one_add_nonneg a s (Finset.range D) d
    have hev : Polynomial.eval₂ (Int.castRingHom ℝ) r P =
        ∏ j ∈ Finset.range D, (1 + r ^ (a + s * j)) := by
      rw [← Polynomial.coe_eval₂RingHom]
      simp only [P, map_prod, map_add, map_one, map_pow, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X]
    refine (sum_range_le_eval₂_of_nonneg P hmatch hP_nn hr0).trans (hev.symm ▸ ?_)
    refine (Real.prod_one_add_le_exp_sum (Finset.range D) fun j ↦ pow_nonneg hr0 _).trans
      (Real.exp_le_exp.mpr ?_)
    have hgeom : (∑ j ∈ Finset.range D, r ^ (a + s * j)) ≤ ∑ j ∈ Finset.range D, r ^ (j + 1) :=
      Finset.sum_le_sum fun j _ ↦ pow_le_pow_of_le_one hr0 hr1.le
        (by have := Nat.le_mul_of_pos_left j hs; omega)
    have hmul : (∑ j ∈ Finset.range D, r ^ (j + 1)) = r * ∑ j ∈ Finset.range D, r ^ j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ pow_succ' r j
    have hgs : (∑ j ∈ Finset.range D, r ^ j) * (1 - r) ≤ 1 := by
      rw [geom_sum_mul_neg]; exact sub_le_self 1 (pow_nonneg hr0 D)
    refine hgeom.trans ?_
    rw [hmul, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [one_mul] using (le_mul_inv_iff₀ (sub_pos.mpr hr1)).mpr hgs) hr0
  have hsumm : Summable fun d : ℕ ↦ ((coeff d (qPochInfShiftPos a s) : ℤ) : ℝ) * r ^ d :=
    summable_of_sum_range_le (fun d ↦ mul_nonneg (by
      rw [coeff_qPochInfShiftPos]
      exact_mod_cast coeff_prod_one_add_nonneg a s (Finset.range (d + 1)) d) (pow_nonneg hr0 d))
      hsum_le
  exact ⟨hsumm, hsumm.tsum_le_of_sum_range_le hsum_le⟩

/-- Norm-summability of the evaluation series of `PowerSeries.qPochInfShift ℤ a s` at `q : 𝕜`
for `1 ≤ a`, `1 ≤ s`, and `‖q‖ < 1`. -/
theorem summable_norm_coeff_qPochInfShift {𝕜 : Type*} [NormedField 𝕜] {a s : ℕ} (ha : 1 ≤ a)
    (hs : 1 ≤ s) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun d : ℕ ↦
      ‖((PowerSeries.coeff d (PowerSeries.qPochInfShift ℤ a s) : ℤ) : 𝕜) * q ^ d‖ :=
  (norm_eval_data_of_le (abs_coeff_qPochInfShift_le_pos a s)
    (summable_qPochInfShiftPos_mul_pow ha hs (norm_nonneg q) hq).1).1

/-- `HasSum` evaluation bridge for `PowerSeries.qPochInfShift ℤ a s` at `q : 𝕜` (`‖q‖ < 1`). -/
theorem hasSum_coeff_qPochInfShift {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {a s : ℕ}
    (ha : 1 ≤ a) (hs : 1 ≤ s) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum
      (fun d : ℕ ↦ ((PowerSeries.coeff d (PowerSeries.qPochInfShift ℤ a s) : ℤ) : 𝕜) * q ^ d)
      (TauCeti.qPochhammerInf (q ^ a) (q ^ s)) := by
  have hsumm := (summable_norm_coeff_qPochInfShift ha hs hq).of_norm
  have hpos := (summable_qPochInfShiftPos_mul_pow ha hs (norm_nonneg q) hq).1
  let P : ℕ → ℤ[X] := fun N ↦ ∏ j ∈ Finset.range N, (1 - (Polynomial.X : ℤ[X]) ^ (a + s * j))
  let f : ℕ → ℕ → 𝕜 := fun N d ↦ (((P N).coeff d : ℤ) : 𝕜) * q ^ d
  have hcoeP : ∀ N : ℕ, ((P N : ℤ⟦X⟧)) =
      ∏ j ∈ Finset.range N, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (a + s * j)) := fun N ↦ by
    rw [← coePS_apply]
    simp only [P, map_prod, map_sub, map_one, map_pow, coePS_apply, Polynomial.coe_X]
  have hlim_f : Filter.Tendsto (fun N : ℕ ↦ ∑' d : ℕ, f N d) Filter.atTop
      (nhds (∑' d : ℕ, ((coeff d (qPochInfShift ℤ a s) : ℤ) : 𝕜) * q ^ d)) := by
    refine tendsto_tsum_of_dominated_convergence hpos (fun d ↦ ?_)
      (Filter.Eventually.of_forall fun N d ↦ ?_)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (d + 1)] with N hN
      have hcf : (P N).coeff d = coeff d (qPochInfShift ℤ a s) := by
        rw [← polynomial_coe_coeff, hcoeP N,
          PowerSeries.coeff_qPochInfShift_eq_coeff_prod ℤ hs hN]
      dsimp only [f]; rw [hcf]
    · dsimp only [f]; rw [norm_mul, norm_pow]
      have hle : |(((P N).coeff d : ℤ) : ℝ)| ≤ ((coeff d (qPochInfShiftPos a s) : ℤ) : ℝ) := by
        exact_mod_cast (by
          rw [← polynomial_coe_coeff, hcoeP N]; exact abs_coeff_prod_one_sub_le_pos hs :
          |(P N).coeff d| ≤ coeff d (qPochInfShiftPos a s))
      exact mul_le_mul_of_nonneg_right ((norm_intCast_le_abs _).trans hle)
        (pow_nonneg (norm_nonneg q) d)
  have hpoly_tsum : ∀ N : ℕ, (∑' d : ℕ, f N d) = TauCeti.qPochhammer (q ^ a) (q ^ s) N :=
    fun N ↦ by
    rw [tsum_eq_sum (s := Finset.range ((P N).natDegree + 1)) fun d hd ↦ by
      dsimp only [f]
      have hlt : (P N).natDegree < d := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hd
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, Int.cast_zero, zero_mul]]
    have hev : (∑ d ∈ Finset.range ((P N).natDegree + 1), f N d) = Polynomial.aeval q (P N) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
      exact Finset.sum_congr rfl fun d _ ↦ by simp [f]
    rw [hev, map_prod, TauCeti.qPochhammer_def]
    exact Finset.prod_congr rfl fun j _ ↦ by simp [pow_add, pow_mul]
  have hlim_q : Filter.Tendsto (fun N : ℕ ↦ ∑' d : ℕ, f N d) Filter.atTop
      (nhds (TauCeti.qPochhammerInf (q ^ a) (q ^ s))) := by
    simpa only [hpoly_tsum] using TauCeti.tendsto_qPochhammer (norm_pow_lt_one_pos hq hs) (q ^ a)
  rw [← tendsto_nhds_unique hlim_f hlim_q]
  exact hsumm.hasSum

/-- `tsum` evaluation bridge for `PowerSeries.qPochInfShift ℤ a s` at `q : 𝕜` (`‖q‖ < 1`). -/
theorem tsum_coeff_qPochInfShift {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {a s : ℕ}
    (ha : 1 ≤ a) (hs : 1 ≤ s) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' d : ℕ, ((PowerSeries.coeff d (PowerSeries.qPochInfShift ℤ a s) : ℤ) : 𝕜) * q ^ d) =
      TauCeti.qPochhammerInf (q ^ a) (q ^ s) :=
  (hasSum_coeff_qPochInfShift ha hs hq).tsum_eq

/-- Norm-summability of the Cauchy product of two norm-summable `ℤ⟦X⟧` power series at `q : 𝕜`. -/
theorem summable_norm_coeff_mul_of_summable_norm {𝕜 : Type*} [NormedField 𝕜] {f g : ℤ⟦X⟧} {q : 𝕜}
    (hf : Summable fun d : ℕ ↦ ‖((PowerSeries.coeff d f : ℤ) : 𝕜) * q ^ d‖)
    (hg : Summable fun d : ℕ ↦ ‖((PowerSeries.coeff d g : ℤ) : 𝕜) * q ^ d‖) :
    Summable fun d : ℕ ↦ ‖((PowerSeries.coeff d (f * g) : ℤ) : 𝕜) * q ^ d‖ := by
  refine (summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg).congr fun d ↦ ?_
  rw [PowerSeries.coeff_mul, Int.cast_sum, Finset.sum_mul]
  refine congrArg norm (Finset.sum_congr rfl fun kl hkl ↦ ?_)
  rw [Finset.mem_antidiagonal] at hkl; rw [Int.cast_mul, ← hkl, pow_add]; ring

/-- Cauchy-product `HasSum` evaluation bridge for `ℤ⟦X⟧` power series at `q : 𝕜`. -/
theorem hasSum_coeff_mul_of_summable_norm {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {f g : ℤ⟦X⟧} {q A B : 𝕜}
    (hf : Summable fun d : ℕ ↦ ‖((PowerSeries.coeff d f : ℤ) : 𝕜) * q ^ d‖)
    (hg : Summable fun d : ℕ ↦ ‖((PowerSeries.coeff d g : ℤ) : 𝕜) * q ^ d‖)
    (hAf : HasSum (fun d : ℕ ↦ ((PowerSeries.coeff d f : ℤ) : 𝕜) * q ^ d) A)
    (hBg : HasSum (fun d : ℕ ↦ ((PowerSeries.coeff d g : ℤ) : 𝕜) * q ^ d) B) :
    HasSum (fun d : ℕ ↦ ((PowerSeries.coeff d (f * g) : ℤ) : 𝕜) * q ^ d) (A * B) := by
  have hfg := summable_norm_coeff_mul_of_summable_norm hf hg
  have hts : (∑' d : ℕ, ((coeff d (f * g) : ℤ) : 𝕜) * q ^ d) = A * B := by
    rw [← hAf.tsum_eq, ← hBg.tsum_eq,
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg]
    refine tsum_congr fun d ↦ ?_
    rw [PowerSeries.coeff_mul, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    rw [Finset.mem_antidiagonal] at hkl; rw [Int.cast_mul, ← hkl, pow_add]; ring
  exact hts ▸ hfg.of_norm.hasSum

private lemma tsum_norm_coeff_mul_le {𝕜 : Type*} [NormedField 𝕜] {f g : ℤ⟦X⟧} {q : 𝕜}
    (hf : Summable fun d : ℕ ↦ ‖((coeff d f : ℤ) : 𝕜) * q ^ d‖)
    (hg : Summable fun d : ℕ ↦ ‖((coeff d g : ℤ) : 𝕜) * q ^ d‖) :
    (∑' d : ℕ, ‖((coeff d (f * g) : ℤ) : 𝕜) * q ^ d‖) ≤
      (∑' d : ℕ, ‖((coeff d f : ℤ) : 𝕜) * q ^ d‖) *
        (∑' d : ℕ, ‖((coeff d g : ℤ) : 𝕜) * q ^ d‖) := by
  let S : ℕ → ℝ := fun d ↦ ∑ kl ∈ Finset.antidiagonal d,
    ‖((coeff kl.1 f : ℤ) : 𝕜) * q ^ kl.1‖ * ‖((coeff kl.2 g : ℤ) : 𝕜) * q ^ kl.2‖
  have hS_summ : Summable S :=
    (summable_norm_sum_mul_antidiagonal_of_summable_norm hf.norm hg.norm).congr fun d ↦
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hS_tsum : (∑' d : ℕ, S d) =
      (∑' d : ℕ, ‖((coeff d f : ℤ) : 𝕜) * q ^ d‖) *
        (∑' d : ℕ, ‖((coeff d g : ℤ) : 𝕜) * q ^ d‖) :=
    (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf.norm hg.norm).symm
  rw [← hS_tsum]
  refine Summable.tsum_le_tsum (fun d ↦ ?_) (summable_norm_coeff_mul_of_summable_norm hf hg)
    hS_summ
  have hrew : ((coeff d (f * g) : ℤ) : 𝕜) * q ^ d = ∑ kl ∈ Finset.antidiagonal d,
      (((coeff kl.1 f : ℤ) : 𝕜) * q ^ kl.1) * (((coeff kl.2 g : ℤ) : 𝕜) * q ^ kl.2) := by
    rw [PowerSeries.coeff_mul, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    rw [Finset.mem_antidiagonal] at hkl; rw [Int.cast_mul, ← hkl, pow_add]; ring
  rw [hrew]; exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun kl _ ↦ norm_mul _ _)

private lemma X_pow_dvd_prod_sub_one {R : Type*} [CommRing R] {N : ℕ} {f : ℕ → R⟦X⟧}
    (t : Finset ℕ) (hf : ∀ j ∈ t, (PowerSeries.X : R⟦X⟧) ^ N ∣ f j - 1) :
    (PowerSeries.X : R⟦X⟧) ^ N ∣ (∏ j ∈ t, f j) - 1 := by
  induction t using Finset.cons_induction with
  | empty => simp
  | cons j t hj ih =>
    rw [Finset.prod_cons, show f j * (∏ r ∈ t, f r) - 1 =
      (f j - 1) * (∏ r ∈ t, f r) + ((∏ r ∈ t, f r) - 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (hf j (Finset.mem_cons_self _ _)) _)
      (ih fun r hr ↦ hf r (Finset.mem_cons_of_mem hr))

private lemma inv_qPochInfShift_trunc_eq {a s D : ℕ} (ha : 1 ≤ a) (hs : 1 ≤ s) :
    let Q : ℤ[X] := ∏ j ∈ Finset.range (D + 1),
      ∑ t ∈ Finset.range (D + 1), (Polynomial.X : ℤ[X]) ^ ((a + s * j) * t)
    ∀ d ≤ D, coeff d (invOfUnit (qPochInfShift ℤ a s) 1) = Q.coeff d := by
  intro Q d hd
  let P : ℤ[X] := ∏ j ∈ Finset.range (D + 1), (1 - (Polynomial.X : ℤ[X]) ^ (a + s * j))
  have hcoeP : (P : ℤ⟦X⟧) =
      ∏ j ∈ Finset.range (D + 1), (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (a + s * j)) := by
    rw [← coePS_apply]
    simp only [P, map_prod, map_sub, map_one, map_pow, coePS_apply, Polynomial.coe_X]
  have hcoeQ : (Q : ℤ⟦X⟧) = ∏ j ∈ Finset.range (D + 1),
      ∑ t ∈ Finset.range (D + 1), (PowerSeries.X : ℤ⟦X⟧) ^ ((a + s * j) * t) := by
    rw [← coePS_apply]; simp only [Q, map_prod, map_sum, map_pow, coePS_apply, Polynomial.coe_X]
  have hPQ : (P : ℤ⟦X⟧) * (Q : ℤ⟦X⟧) =
      ∏ j ∈ Finset.range (D + 1), (1 - (PowerSeries.X : ℤ⟦X⟧) ^ ((a + s * j) * (D + 1))) := by
    rw [hcoeP, hcoeQ, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hg := geom_sum_mul_neg ((PowerSeries.X : ℤ⟦X⟧) ^ (a + s * j)) (D + 1)
    rw [mul_comm] at hg; simpa only [← pow_mul] using hg
  have hdvd1 : (PowerSeries.X : ℤ⟦X⟧) ^ (D + 1) ∣ (P : ℤ⟦X⟧) * (Q : ℤ⟦X⟧) - 1 := by
    rw [hPQ]
    exact X_pow_dvd_prod_sub_one (Finset.range (D + 1)) fun j _ ↦
      PowerSeries.X_pow_dvd_one_sub_X_pow_sub_one (Nat.le_mul_of_pos_left (D + 1) (by omega))
  have hdvd2 : (PowerSeries.X : ℤ⟦X⟧) ^ (D + 1) ∣ qPochInfShift ℤ a s - (P : ℤ⟦X⟧) := by
    rw [PowerSeries.X_pow_dvd_iff]; intro m hm
    rw [map_sub, PowerSeries.coeff_qPochInfShift_eq_coeff_prod ℤ hs (by omega : m + 1 ≤ D + 1),
      ← hcoeP, sub_self]
  have hdvd3 : (PowerSeries.X : ℤ⟦X⟧) ^ (D + 1) ∣ qPochInfShift ℤ a s * (Q : ℤ⟦X⟧) - 1 := by
    rw [show qPochInfShift ℤ a s * (Q : ℤ⟦X⟧) - 1 =
      (qPochInfShift ℤ a s - (P : ℤ⟦X⟧)) * (Q : ℤ⟦X⟧) + ((P : ℤ⟦X⟧) * (Q : ℤ⟦X⟧) - 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hdvd2 _) hdvd1
  have hcc : PowerSeries.constantCoeff (qPochInfShift ℤ a s) = ((1 : ℤˣ) : ℤ) := by
    rw [PowerSeries.constantCoeff_qPochInfShift ℤ ha, Units.val_one]
  have hdvd4 : (PowerSeries.X : ℤ⟦X⟧) ^ (D + 1) ∣
      (Q : ℤ⟦X⟧) - invOfUnit (qPochInfShift ℤ a s) 1 := by
    have hm := dvd_mul_of_dvd_left hdvd3 (invOfUnit (qPochInfShift ℤ a s) 1)
    rwa [sub_mul, one_mul, mul_right_comm, PowerSeries.mul_invOfUnit _ 1 hcc, one_mul] at hm
  have hdvd_d := (pow_dvd_pow (PowerSeries.X : ℤ⟦X⟧) (by omega : d + 1 ≤ D + 1)).trans hdvd4
  exact (PowerSeries.coeff_eq_of_X_pow_dvd_sub hdvd_d).symm.trans (polynomial_coe_coeff Q d)

private lemma coeff_prod_geom_poly_nonneg {a s D : ℕ} (d : ℕ) (t : Finset ℕ) :
    0 ≤ coeff d
      (∏ j ∈ t, ∑ k ∈ Finset.range (D + 1), (PowerSeries.X : ℤ⟦X⟧) ^ ((a + s * j) * k)) := by
  induction t using Finset.induction generalizing d with
  | empty => rw [Finset.prod_empty, PowerSeries.coeff_one]; split_ifs <;> norm_num
  | @insert j t hj ih =>
    rw [Finset.prod_insert hj, PowerSeries.coeff_mul]
    refine Finset.sum_nonneg fun kl _ ↦ mul_nonneg ?_ (ih kl.2)
    rw [map_sum]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    rw [PowerSeries.coeff_X_pow]; split_ifs <;> norm_num

private lemma coeff_invOfUnit_qPochInfShift_nonneg {a s : ℕ} (ha : 1 ≤ a) (hs : 1 ≤ s) (d : ℕ) :
    0 ≤ coeff d (invOfUnit (qPochInfShift ℤ a s) 1) := by
  rw [inv_qPochInfShift_trunc_eq ha hs d le_rfl, ← polynomial_coe_coeff, ← coePS_apply]
  simp only [map_prod, map_sum, map_pow, coePS_apply, Polynomial.coe_X]
  exact coeff_prod_geom_poly_nonneg d (Finset.range (d + 1))

private lemma real_qPochhammerInf_self_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 < TauCeti.qPochhammerInf r r := by
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
  have hle : 0 ≤ TauCeti.qPochhammerInf r r :=
    ge_of_tendsto (TauCeti.tendsto_qPochhammer hnorm r)
      (Filter.Eventually.of_forall fun m ↦ (TauCeti.qPochhammer_pos hr1 hr0 hr1.le m).le)
  exact lt_of_le_of_ne hle (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hnorm hnorm).symm

private lemma real_qPochhammerInf_le_qPochhammer {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    TauCeti.qPochhammerInf r r ≤ TauCeti.qPochhammer r r N := by
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
  have htail : TauCeti.qPochhammerInf (r * r ^ N) r ≤ 1 := by
    refine le_of_tendsto (TauCeti.tendsto_qPochhammer hnorm (r * r ^ N))
      (Filter.Eventually.of_forall fun M ↦ ?_)
    rw [TauCeti.qPochhammer_def]
    refine Finset.prod_le_one₀ (fun k _ ↦ sub_nonneg.mpr ?_) (fun k _ ↦ sub_le_self 1 ?_)
    · have hrrN : r * r ^ N ≤ 1 :=
        (mul_le_of_le_one_left (pow_nonneg hr0 N) hr1.le).trans (pow_le_one₀ hr0 hr1.le)
      exact (mul_le_of_le_one_left (pow_nonneg hr0 k) hrrN).trans (pow_le_one₀ hr0 hr1.le)
    · exact mul_nonneg (mul_nonneg hr0 (pow_nonneg hr0 N)) (pow_nonneg hr0 k)
  calc TauCeti.qPochhammerInf r r
      = TauCeti.qPochhammer r r N * TauCeti.qPochhammerInf (r * r ^ N) r :=
        TauCeti.qPochhammerInf_eq_qPochhammer_mul hnorm r N
    _ ≤ TauCeti.qPochhammer r r N * 1 :=
        mul_le_mul_of_nonneg_left htail (TauCeti.qPochhammer_pos hr1 hr0 hr1.le N).le
    _ = TauCeti.qPochhammer r r N := mul_one _

private lemma invOfUnit_qPochInfShift_real_data {a s : ℕ} (ha : 1 ≤ a) (hs : 1 ≤ s)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun d : ℕ ↦ ((coeff d (invOfUnit (qPochInfShift ℤ a s) 1) : ℤ) : ℝ) * r ^ d) ∧
      (∑' d : ℕ, ((coeff d (invOfUnit (qPochInfShift ℤ a s) 1) : ℤ) : ℝ) * r ^ d) ≤
        (TauCeti.qPochhammerInf r r)⁻¹ := by
  have hqpos := real_qPochhammerInf_self_pos hr0 hr1
  have hsum_le : ∀ D : ℕ,
      (∑ d ∈ Finset.range D,
        ((coeff d (invOfUnit (qPochInfShift ℤ a s) 1) : ℤ) : ℝ) * r ^ d) ≤
        (TauCeti.qPochhammerInf r r)⁻¹ := fun D ↦ by
    let Q : ℤ[X] := ∏ j ∈ Finset.range (D + 1),
      ∑ t ∈ Finset.range (D + 1), (Polynomial.X : ℤ[X]) ^ ((a + s * j) * t)
    have hmatch : ∀ d < D, coeff d (invOfUnit (qPochInfShift ℤ a s) 1) = Q.coeff d :=
      fun d hd ↦ inv_qPochInfShift_trunc_eq ha hs d (by omega)
    have hQ_nn : ∀ d : ℕ, 0 ≤ Q.coeff d := fun d ↦ by
      rw [← polynomial_coe_coeff, ← coePS_apply]
      simp only [Q, map_prod, map_sum, map_pow, coePS_apply, Polynomial.coe_X]
      exact coeff_prod_geom_poly_nonneg d (Finset.range (D + 1))
    have hev : Polynomial.eval₂ (Int.castRingHom ℝ) r Q =
        ∏ j ∈ Finset.range (D + 1), ∑ t ∈ Finset.range (D + 1), r ^ ((a + s * j) * t) := by
      rw [← Polynomial.coe_eval₂RingHom]
      simp only [Q, map_prod, map_sum, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    have hterm : ∀ j ∈ Finset.range (D + 1),
        (∑ t ∈ Finset.range (D + 1), r ^ ((a + s * j) * t)) ≤ (1 - r ^ (j + 1))⁻¹ := by
      intro j _
      have hjpow : j + 1 ≤ a + s * j := by have := Nat.le_mul_of_pos_left j hs; omega
      have hlt1 : r ^ (j + 1) < 1 := pow_lt_one₀ hr0 hr1 (Nat.succ_ne_zero j)
      have hlt2 : r ^ (a + s * j) ≤ r ^ (j + 1) := pow_le_pow_of_le_one hr0 hr1.le hjpow
      have hmul : (∑ t ∈ Finset.range (D + 1), r ^ ((a + s * j) * t)) *
          (1 - r ^ (a + s * j)) ≤ 1 := by
        have hg := geom_sum_mul_neg (r ^ (a + s * j)) (D + 1)
        simp_rw [← pow_mul] at hg; rw [hg]; exact sub_le_self 1 (pow_nonneg hr0 _)
      have hle_a : (∑ t ∈ Finset.range (D + 1), r ^ ((a + s * j) * t)) ≤
          (1 - r ^ (a + s * j))⁻¹ := by
        simpa only [one_mul] using (le_mul_inv_iff₀ (sub_pos.mpr (hlt2.trans_lt hlt1))).mpr hmul
      exact hle_a.trans (inv_anti₀ (sub_pos.mpr hlt1) (sub_le_sub_left hlt2 1))
    have hprod_le :
        (∏ j ∈ Finset.range (D + 1), ∑ t ∈ Finset.range (D + 1), r ^ ((a + s * j) * t)) ≤
          (∏ j ∈ Finset.range (D + 1), (1 - r ^ (j + 1)))⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      exact Finset.prod_le_prod₀ (fun j _ ↦ Finset.sum_nonneg fun t _ ↦ pow_nonneg hr0 _) hterm
    have hqp_eq : (∏ j ∈ Finset.range (D + 1), (1 - r ^ (j + 1))) =
        TauCeti.qPochhammer r r (D + 1) := by
      rw [TauCeti.qPochhammer_def]; exact Finset.prod_congr rfl fun j _ ↦ by rw [pow_succ']
    refine (sum_range_le_eval₂_of_nonneg Q hmatch hQ_nn hr0).trans (hev.symm ▸ hprod_le.trans ?_)
    rw [hqp_eq]; exact inv_anti₀ hqpos (real_qPochhammerInf_le_qPochhammer hr0 hr1 (D + 1))
  have hsumm : Summable fun d : ℕ ↦
      ((coeff d (invOfUnit (qPochInfShift ℤ a s) 1) : ℤ) : ℝ) * r ^ d :=
    summable_of_sum_range_le
      (fun d ↦ mul_nonneg (by exact_mod_cast coeff_invOfUnit_qPochInfShift_nonneg ha hs d)
        (pow_nonneg hr0 d)) hsum_le
  exact ⟨hsumm, hsumm.tsum_le_of_sum_range_le hsum_le⟩

/-- Norm-summability of the evaluation series of `invOfUnit (qPochInfShift ℤ a s) 1` at `q : 𝕜`
for `1 ≤ a`, `1 ≤ s`, and `‖q‖ < 1`. -/
theorem summable_norm_coeff_invOfUnit_qPochInfShift {𝕜 : Type*} [NormedField 𝕜] {a s : ℕ}
    (ha : 1 ≤ a) (hs : 1 ≤ s) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun d : ℕ ↦
      ‖((PowerSeries.coeff d (PowerSeries.invOfUnit (PowerSeries.qPochInfShift ℤ a s) 1) : ℤ) :
          𝕜) *
        q ^ d‖ :=
  (norm_eval_data_of_le (fun d ↦ by
    rw [abs_of_nonneg (coeff_invOfUnit_qPochInfShift_nonneg ha hs d)])
    (invOfUnit_qPochInfShift_real_data ha hs (norm_nonneg q) hq).1).1

/-- `HasSum` evaluation bridge for `invOfUnit (qPochInfShift ℤ a s) 1` at `q : 𝕜` (`‖q‖ < 1`). -/
theorem hasSum_coeff_invOfUnit_qPochInfShift {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {a s : ℕ} (ha : 1 ≤ a) (hs : 1 ≤ s) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum
      (fun d : ℕ ↦
        ((PowerSeries.coeff d (PowerSeries.invOfUnit (PowerSeries.qPochInfShift ℤ a s) 1) : ℤ) :
            𝕜) *
          q ^ d)
      (TauCeti.qPochhammerInf (q ^ a) (q ^ s))⁻¹ := by
  have hinv_norm := summable_norm_coeff_invOfUnit_qPochInfShift (𝕜 := 𝕜) ha hs hq
  have hinv_sum := hinv_norm.of_norm
  have hmul := hasSum_coeff_mul_of_summable_norm (summable_norm_coeff_qPochInfShift ha hs hq)
    hinv_norm (hasSum_coeff_qPochInfShift ha hs hq) hinv_sum.hasSum
  have hcc : PowerSeries.constantCoeff (qPochInfShift ℤ a s) = ((1 : ℤˣ) : ℤ) := by
    rw [PowerSeries.constantCoeff_qPochInfShift ℤ ha, Units.val_one]
  rw [PowerSeries.mul_invOfUnit _ 1 hcc] at hmul
  have h1 : HasSum (fun d : ℕ ↦ ((coeff d (1 : ℤ⟦X⟧) : ℤ) : 𝕜) * q ^ d) 1 := by
    have heq : (fun d : ℕ ↦ ((coeff d (1 : ℤ⟦X⟧) : ℤ) : 𝕜) * q ^ d) =
        fun d : ℕ ↦ if d = 0 then (1 : 𝕜) else 0 := funext fun d ↦ by
      rcases d with _ | d <;> simp [PowerSeries.coeff_one]
    rw [heq]; exact hasSum_ite_eq 0 (1 : 𝕜)
  have hprod_eq : TauCeti.qPochhammerInf (q ^ a) (q ^ s) *
      (∑' d : ℕ, ((coeff d (invOfUnit (qPochInfShift ℤ a s) 1) : ℤ) : 𝕜) * q ^ d) = 1 :=
    hmul.unique h1
  exact (eq_inv_of_mul_eq_one_right hprod_eq) ▸ hinv_sum.hasSum

/-- `tsum` evaluation bridge for `invOfUnit (qPochInfShift ℤ a s) 1` at `q : 𝕜` (`‖q‖ < 1`). -/
theorem tsum_coeff_invOfUnit_qPochInfShift {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {a s : ℕ} (ha : 1 ≤ a) (hs : 1 ≤ s) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' d : ℕ,
        ((PowerSeries.coeff d (PowerSeries.invOfUnit (PowerSeries.qPochInfShift ℤ a s) 1) : ℤ) :
            𝕜) *
          q ^ d) =
      (TauCeti.qPochhammerInf (q ^ a) (q ^ s))⁻¹ :=
  (hasSum_coeff_invOfUnit_qPochInfShift ha hs hq).tsum_eq

private lemma mul_eval_data {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {f g : ℤ⟦X⟧} {q A B : 𝕜} {Bf Bg : ℝ} (hBf : 0 ≤ Bf)
    (hf : Summable (fun d : ℕ ↦ ‖((coeff d f : ℤ) : 𝕜) * q ^ d‖) ∧
      HasSum (fun d : ℕ ↦ ((coeff d f : ℤ) : 𝕜) * q ^ d) A ∧
      (∑' d : ℕ, ‖((coeff d f : ℤ) : 𝕜) * q ^ d‖) ≤ Bf)
    (hg : Summable (fun d : ℕ ↦ ‖((coeff d g : ℤ) : 𝕜) * q ^ d‖) ∧
      HasSum (fun d : ℕ ↦ ((coeff d g : ℤ) : 𝕜) * q ^ d) B ∧
      (∑' d : ℕ, ‖((coeff d g : ℤ) : 𝕜) * q ^ d‖) ≤ Bg) :
    Summable (fun d : ℕ ↦ ‖((coeff d (f * g) : ℤ) : 𝕜) * q ^ d‖) ∧
      HasSum (fun d : ℕ ↦ ((coeff d (f * g) : ℤ) : 𝕜) * q ^ d) (A * B) ∧
      (∑' d : ℕ, ‖((coeff d (f * g) : ℤ) : 𝕜) * q ^ d‖) ≤ Bf * Bg :=
  ⟨summable_norm_coeff_mul_of_summable_norm hf.1 hg.1,
    hasSum_coeff_mul_of_summable_norm hf.1 hg.1 hf.2.1 hg.2.1,
    (tsum_norm_coeff_mul_le hf.1 hg.1).trans
      (mul_le_mul hf.2.2 hg.2.2 (tsum_nonneg fun _ ↦ norm_nonneg _) hBf)⟩

private lemma qPochInfShift_eval_data {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (a : ℕ) {s : ℕ} (hs : 1 ≤ s) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable (fun d : ℕ ↦ ‖((coeff d (qPochInfShift ℤ a s) : ℤ) : 𝕜) * q ^ d‖) ∧
      HasSum (fun d : ℕ ↦ ((coeff d (qPochInfShift ℤ a s) : ℤ) : 𝕜) * q ^ d)
        (TauCeti.qPochhammerInf (q ^ a) (q ^ s)) ∧
      (∑' d : ℕ, ‖((coeff d (qPochInfShift ℤ a s) : ℤ) : 𝕜) * q ^ d‖) ≤
        Real.exp (‖q‖ / (1 - ‖q‖)) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [PowerSeries.qPochInfShift_zero_left, (Real.exp_pos _).le]
  · have hpos := summable_qPochInfShiftPos_mul_pow ha hs (norm_nonneg q) hq
    have hnd := norm_eval_data_of_le (q := q) (abs_coeff_qPochInfShift_le_pos a s) hpos.1
    exact ⟨hnd.1, hasSum_coeff_qPochInfShift ha hs hq, hnd.2.trans hpos.2⟩

private noncomputable def abTermEval {𝕜 : Type*} [NormedField 𝕜] (k m : ℕ) (q : 𝕜)
    (p : ℕ × ℕ) : 𝕜 :=
  ((coeff p.2 (andrewsBachraouiTerm ℤ k m p.1) : ℤ) : 𝕜) * q ^ p.2

private lemma abTermEval_apply {𝕜 : Type*} [NormedField 𝕜] (k m : ℕ) (q : 𝕜) (n d : ℕ) :
    ((coeff d (andrewsBachraouiTerm ℤ k m n) : ℤ) : 𝕜) * q ^ d = abTermEval k m q (n, d) :=
  rfl

private lemma term_bridge_data {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (k m n : ℕ)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable (fun d : ℕ ↦ ‖abTermEval k m q (n, d)‖) ∧
      HasSum (fun d : ℕ ↦ abTermEval k m q (n, d))
        ((TauCeti.qPochhammerInf (q ^ (2 * n + 2)) (q ^ 2) *
            TauCeti.qPochhammerInf (q ^ (2 * n + 2 * k)) (q ^ 2)) /
          TauCeti.qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2) ^ 2 * q ^ (m * (2 * n + 1))) ∧
      (∑' d : ℕ, ‖abTermEval k m q (n, d)‖) ≤
        Real.exp (‖q‖ / (1 - ‖q‖)) ^ 2 * (TauCeti.qPochhammerInf ‖q‖ ‖q‖)⁻¹ ^ 2 *
          ‖q‖ ^ (m * (2 * n + 1)) := by
  have hf1 := qPochInfShift_eval_data (𝕜 := 𝕜) (2 * n + 2) (by decide : 1 ≤ 2) hq
  have hf2 := qPochInfShift_eval_data (𝕜 := 𝕜) (2 * n + 2 * k) (by decide : 1 ≤ 2) hq
  have hf3_r := invOfUnit_qPochInfShift_real_data (by omega : 1 ≤ 2 * n + 1) (by decide : 1 ≤ 2)
    (norm_nonneg q) hq
  have hf3_d := norm_eval_data_of_le (q := q) (fun d ↦ by
    rw [abs_of_nonneg (coeff_invOfUnit_qPochInfShift_nonneg (a := 2 * n + 1) (s := 2)
      (by omega) (by decide) d)]) hf3_r.1
  have hf3 := And.intro hf3_d.1
    (And.intro
      (hasSum_coeff_invOfUnit_qPochInfShift (𝕜 := 𝕜) (by omega : 1 ≤ 2 * n + 1)
        (by decide : 1 ≤ 2) hq)
      (hf3_d.2.trans hf3_r.2))
  have hf4 :
      Summable (fun d : ℕ ↦ ‖((coeff d ((PowerSeries.X : ℤ⟦X⟧) ^ (m * (2 * n + 1))) : ℤ) : 𝕜) *
        q ^ d‖) ∧
      HasSum (fun d : ℕ ↦ ((coeff d ((PowerSeries.X : ℤ⟦X⟧) ^ (m * (2 * n + 1))) : ℤ) : 𝕜) *
        q ^ d) (q ^ (m * (2 * n + 1))) ∧
      (∑' d : ℕ, ‖((coeff d ((PowerSeries.X : ℤ⟦X⟧) ^ (m * (2 * n + 1))) : ℤ) : 𝕜) * q ^ d‖) ≤
        ‖q‖ ^ (m * (2 * n + 1)) := by
    have heq : (fun d : ℕ ↦ ((coeff d ((PowerSeries.X : ℤ⟦X⟧) ^ (m * (2 * n + 1))) : ℤ) : 𝕜) *
        q ^ d) = fun d : ℕ ↦ if d = m * (2 * n + 1) then q ^ (m * (2 * n + 1)) else 0 :=
      funext fun d ↦ by rw [PowerSeries.coeff_X_pow]; split_ifs with h <;> simp [h]
    have hneq : (fun d : ℕ ↦ ‖((coeff d ((PowerSeries.X : ℤ⟦X⟧) ^ (m * (2 * n + 1))) : ℤ) : 𝕜) *
        q ^ d‖) = fun d : ℕ ↦ if d = m * (2 * n + 1) then ‖q‖ ^ (m * (2 * n + 1)) else 0 :=
      funext fun d ↦ by rw [PowerSeries.coeff_X_pow]; split_ifs with h <;> simp [h]
    rw [heq, hneq, tsum_ite_eq]
    exact ⟨(hasSum_ite_eq _ _).summable, hasSum_ite_eq _ _, le_rfl⟩
  have h12 := mul_eval_data (Real.exp_pos _).le hf1 hf2
  have hinv_nn : 0 ≤ (TauCeti.qPochhammerInf ‖q‖ ‖q‖)⁻¹ :=
    inv_nonneg.mpr (real_qPochhammerInf_self_pos (norm_nonneg q) hq).le
  have h33 := mul_eval_data hinv_nn hf3 hf3
  have h123 := mul_eval_data (by positivity) h12 h33
  have h1234 := mul_eval_data (by positivity) h123 hf4
  have hterm_eq : andrewsBachraouiTerm ℤ k m n =
      qPochInfShift ℤ (2 * n + 2) 2 * qPochInfShift ℤ (2 * n + 2 * k) 2 *
        (invOfUnit (qPochInfShift ℤ (2 * n + 1) 2) 1 *
          invOfUnit (qPochInfShift ℤ (2 * n + 1) 2) 1) *
        (PowerSeries.X : ℤ⟦X⟧) ^ (m * (2 * n + 1)) := by
    rw [PowerSeries.andrewsBachraouiTerm_def, sq]
  dsimp only [abTermEval]
  rw [hterm_eq]
  refine ⟨h1234.1, ?_, ?_⟩
  · convert h1234.2.1 using 1; rw [div_eq_mul_inv]; ring
  · convert h1234.2.2 using 1; ring

private lemma andrewsBachraoui_double_sum_data {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (k : ℕ) {m : ℕ} (hm : 1 ≤ m) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable (fun p : ℕ × ℕ ↦ ‖abTermEval k m q p‖) ∧
      (∀ n : ℕ, Summable fun d : ℕ ↦ ‖abTermEval k m q (n, d)‖) ∧
      (∀ d : ℕ, ((coeff d (andrewsBachraouiSeries ℤ k m) : ℤ) : 𝕜) * q ^ d =
        ∑' n : ℕ, abTermEval k m q (n, d)) ∧
      (∀ d : ℕ, ‖((coeff d (andrewsBachraouiSeries ℤ k m) : ℤ) : 𝕜) * q ^ d‖ ≤
        ∑' n : ℕ, ‖abTermEval k m q (n, d)‖) := by
  have hT_row : ∀ n : ℕ, Summable fun d : ℕ ↦ ‖abTermEval k m q (n, d)‖ := fun n ↦
    (term_bridge_data (𝕜 := 𝕜) k m n hq).1
  let M : ℝ := Real.exp (‖q‖ / (1 - ‖q‖)) ^ 2 * (TauCeti.qPochhammerInf ‖q‖ ‖q‖)⁻¹ ^ 2
  have hT_outer : Summable fun n : ℕ ↦ ∑' d : ℕ, ‖abTermEval k m q (n, d)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left M)
    have hpow : ‖q‖ ^ (m * (2 * n + 1)) ≤ ‖q‖ ^ n :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le
        (by have := Nat.le_mul_of_pos_left (2 * n + 1) hm; omega)
    exact (term_bridge_data (𝕜 := 𝕜) k m n hq).2.2.trans
      (mul_le_mul_of_nonneg_left hpow (by positivity))
  have hprod : Summable fun p : ℕ × ℕ ↦ ‖abTermEval k m q p‖ :=
    (summable_prod_of_nonneg fun p ↦ norm_nonneg (abTermEval k m q p)).mpr ⟨hT_row, hT_outer⟩
  have hvanish : ∀ d n : ℕ, n ∉ Finset.range (d + 1) → abTermEval k m q (n, d) = 0 := by
    intro d n hn
    have hn' : d + 1 ≤ n := Nat.le_of_not_lt (Finset.mem_range.not.mp hn)
    have hpow : d + 1 ≤ m * (2 * n + 1) := by
      have := Nat.le_mul_of_pos_left (2 * n + 1) hm; omega
    have hc0 := PowerSeries.X_pow_dvd_iff.mp
      ((pow_dvd_pow (PowerSeries.X : ℤ⟦X⟧) hpow).trans
        (PowerSeries.X_pow_dvd_andrewsBachraouiTerm ℤ k m n)) d (Nat.lt_succ_self d)
    rw [← abTermEval_apply, hc0, Int.cast_zero, zero_mul]
  have hcol : ∀ d : ℕ, ((coeff d (andrewsBachraouiSeries ℤ k m) : ℤ) : 𝕜) * q ^ d =
      ∑' n : ℕ, abTermEval k m q (n, d) := fun d ↦ by
    rw [PowerSeries.coeff_andrewsBachraouiSeries, map_sum, Int.cast_sum, Finset.sum_mul,
      Finset.sum_congr rfl fun n _ ↦ abTermEval_apply k m q n d]
    exact (tsum_eq_sum fun n hn ↦ hvanish d n hn).symm
  refine ⟨hprod, hT_row, hcol, fun d ↦ ?_⟩
  rw [PowerSeries.coeff_andrewsBachraouiSeries, map_sum, Int.cast_sum, Finset.sum_mul,
    Finset.sum_congr rfl fun n _ ↦ abTermEval_apply k m q n d]
  exact (norm_sum_le _ _).trans_eq (tsum_eq_sum fun n hn ↦ by rw [hvanish d n hn, norm_zero]).symm

/-- Norm-summability of the evaluation series of `PowerSeries.andrewsBachraouiSeries ℤ k m`
at `q : 𝕜` for `1 ≤ m` and `‖q‖ < 1`. -/
theorem summable_norm_coeff_andrewsBachraouiSeries {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (k : ℕ) {m : ℕ} (hm : 1 ≤ m) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun d : ℕ ↦
      ‖((PowerSeries.coeff d (PowerSeries.andrewsBachraouiSeries ℤ k m) : ℤ) : 𝕜) * q ^ d‖ := by
  have hd := andrewsBachraoui_double_sum_data k hm hq
  have hswap : Summable fun p : ℕ × ℕ ↦ ‖abTermEval k m q (p.2, p.1)‖ :=
    ((Equiv.prodComm ℕ ℕ).summable_iff.mpr hd.1).congr fun ⟨_, _⟩ ↦ rfl
  have hcol : Summable fun d : ℕ ↦ ∑' n : ℕ, ‖abTermEval k m q (n, d)‖ :=
    ((summable_prod_of_nonneg fun p ↦ norm_nonneg (abTermEval k m q (p.2, p.1))).mp hswap).2
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hd.2.2.2 hcol

/-- Formal-to-analytic `HasSum` bridge: for `1 ≤ m` and `‖q‖ < 1`, the Taylor expansion of
`PowerSeries.andrewsBachraouiSeries ℤ k m` converges to `QSeries.andrewsBachraouiAnalytic k m q`
in any complete normed field `𝕜`. -/
theorem hasSum_coeff_andrewsBachraouiSeries {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (k : ℕ) {m : ℕ} (hm : 1 ≤ m) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum
      (fun d : ℕ ↦
        ((PowerSeries.coeff d (PowerSeries.andrewsBachraouiSeries ℤ k m) : ℤ) : 𝕜) * q ^ d)
      (andrewsBachraouiAnalytic k m q) := by
  have hd := andrewsBachraoui_double_sum_data k hm hq
  have hprod : Summable (abTermEval k m q) := hd.1.of_norm
  have hrow : ∀ n : ℕ, (∑' d : ℕ, abTermEval k m q (n, d)) =
      (TauCeti.qPochhammerInf (q ^ (2 * n + 2)) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ (2 * n + 2 * k)) (q ^ 2)) /
        TauCeti.qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2) ^ 2 * q ^ (m * (2 * n + 1)) :=
    fun n ↦ (term_bridge_data (𝕜 := 𝕜) k m n hq).2.1.tsum_eq
  have hts : (∑' d : ℕ, ((coeff d (andrewsBachraouiSeries ℤ k m) : ℤ) : 𝕜) * q ^ d) =
      andrewsBachraouiAnalytic k m q := by
    calc (∑' d : ℕ, ((coeff d (andrewsBachraouiSeries ℤ k m) : ℤ) : 𝕜) * q ^ d)
        = ∑' d : ℕ, ∑' n : ℕ, abTermEval k m q (n, d) := tsum_congr hd.2.2.1
      _ = ∑' n : ℕ, ∑' d : ℕ, abTermEval k m q (n, d) :=
          Summable.tsum_comm' (f := fun n d ↦ abTermEval k m q (n, d))
            (hprod.congr fun ⟨_, _⟩ ↦ rfl) (fun n ↦ (hd.2.1 n).of_norm)
            (fun d ↦ hprod.comp_injective fun _ _ h ↦ by simpa using h)
      _ = andrewsBachraouiAnalytic k m q := by
          rw [andrewsBachraouiAnalytic_def]; exact tsum_congr hrow
  exact hts ▸ (summable_norm_coeff_andrewsBachraouiSeries k hm hq).of_norm.hasSum

/-- Formal-to-analytic `tsum` bridge for `PowerSeries.andrewsBachraouiSeries ℤ k m` at `q : 𝕜`
(`1 ≤ m`, `‖q‖ < 1`). -/
theorem tsum_coeff_andrewsBachraouiSeries {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (k : ℕ) {m : ℕ} (hm : 1 ≤ m) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' d : ℕ,
        ((PowerSeries.coeff d (PowerSeries.andrewsBachraouiSeries ℤ k m) : ℤ) : 𝕜) * q ^ d) =
      andrewsBachraouiAnalytic k m q :=
  (hasSum_coeff_andrewsBachraouiSeries k hm hq).tsum_eq

end FormalAnalyticBridge

/-! ### Real-interval uniqueness, Andrews--Bachraoui conjecture, and non-vacuity witnesses -/

section UniquenessAndConjecture

private lemma eq_zero_of_tsum_mul_pow_eq_zero {R : ℝ} (hR : 0 < R) (c : ℕ → ℝ)
    (hc : ∀ r ∈ Set.Ioo (0 : ℝ) R, Summable fun d : ℕ ↦ ‖c d * r ^ d‖)
    (hz : ∀ r ∈ Set.Ioo (0 : ℝ) R, (∑' d : ℕ, c d * r ^ d) = 0) (n : ℕ) : c n = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_contra hcn
    let r₀ : ℝ := R / 2
    have hr₀ : r₀ ∈ Set.Ioo (0 : ℝ) R := ⟨by positivity, by dsimp [r₀]; linarith⟩
    have hr₀_pos : 0 < r₀ := hr₀.1
    let B : ℝ := ∑' d : ℕ, ‖c d * r₀ ^ d‖
    have hB : 0 ≤ B := tsum_nonneg fun _ ↦ norm_nonneg _
    have hbound : ∀ r ∈ Set.Ioo (0 : ℝ) r₀, |c n| ≤ B / r₀ ^ (n + 1) * r := fun r hr ↦ by
      have hrR : r ∈ Set.Ioo (0 : ℝ) R := ⟨hr.1, hr.2.trans hr₀.2⟩
      have hsplit := (hc r hrR).of_norm.sum_add_tsum_nat_add (n + 1)
      have hhead : (∑ k ∈ Finset.range (n + 1), c k * r ^ k) = c n * r ^ n := by
        rw [Finset.sum_range_succ,
          Finset.sum_eq_zero fun k hk ↦ by rw [ih k (Finset.mem_range.mp hk), zero_mul], zero_add]
      rw [hz r hrR, hhead] at hsplit
      have hcn_eq : c n * r ^ n = -(∑' k : ℕ, c (k + (n + 1)) * r ^ (k + (n + 1))) := by linarith
      have hsr_shift : Summable fun k : ℕ ↦ ‖c (k + (n + 1)) * r ^ (k + (n + 1))‖ :=
        (summable_nat_add_iff (n + 1)).mpr (hc r hrR)
      have hr₀_shift : Summable fun k : ℕ ↦ ‖c (k + (n + 1)) * r₀ ^ (k + (n + 1))‖ :=
        (summable_nat_add_iff (n + 1)).mpr (hc r₀ hr₀)
      have hr₀_tail : (∑' k : ℕ, ‖c (k + (n + 1)) * r₀ ^ (k + (n + 1))‖) ≤ B := by
        have hsp := (hc r₀ hr₀).sum_add_tsum_nat_add (n + 1)
        have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (n + 1), ‖c k * r₀ ^ k‖ :=
          Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        linarith
      have hterm_le : ∀ k : ℕ, ‖c (k + (n + 1)) * r ^ (k + (n + 1))‖ ≤
          (r / r₀) ^ (n + 1) * ‖c (k + (n + 1)) * r₀ ^ (k + (n + 1))‖ := fun k ↦ by
        rw [norm_mul, norm_mul, norm_pow, norm_pow, Real.norm_of_nonneg hr.1.le,
          Real.norm_of_nonneg hr₀_pos.le, div_pow, pow_add r k (n + 1), pow_add r₀ k (n + 1)]
        have heq1 : r ^ (n + 1) / r₀ ^ (n + 1) * (‖c (k + (n + 1))‖ * (r₀ ^ k * r₀ ^ (n + 1))) =
            ‖c (k + (n + 1))‖ * (r₀ ^ k * r ^ (n + 1)) := by
          field_simp [pow_ne_zero (n + 1) hr₀_pos.ne']
        rw [heq1]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.1.le hr.2.le k) (pow_nonneg hr.1.le _))
          (norm_nonneg _)
      have hmul_le : |c n| * r ^ n ≤ B / r₀ ^ (n + 1) * r * r ^ n := by
        calc |c n| * r ^ n
            = ‖c n * r ^ n‖ := by
              rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg hr.1.le]
          _ ≤ ∑' k : ℕ, ‖c (k + (n + 1)) * r ^ (k + (n + 1))‖ := by
              rw [hcn_eq, norm_neg]; exact norm_tsum_le_tsum_norm hsr_shift
          _ ≤ (r / r₀) ^ (n + 1) * ∑' k : ℕ, ‖c (k + (n + 1)) * r₀ ^ (k + (n + 1))‖ := by
              rw [← tsum_mul_left]
              exact Summable.tsum_le_tsum hterm_le hsr_shift (hr₀_shift.mul_left _)
          _ ≤ (r / r₀) ^ (n + 1) * B :=
              mul_le_mul_of_nonneg_left hr₀_tail (pow_nonneg (div_nonneg hr.1.le hr₀_pos.le) _)
          _ = B / r₀ ^ (n + 1) * r * r ^ n := by
              rw [div_pow, pow_succ]; ring
      exact le_of_mul_le_mul_right hmul_le (pow_pos hr.1 n)
    let r : ℝ := min (r₀ / 2) (|c n| * r₀ ^ (n + 1) / (2 * (B + 1)))
    have hcn_pos : 0 < |c n| := abs_pos.mpr hcn
    have hr_mem : r ∈ Set.Ioo (0 : ℝ) r₀ :=
      ⟨lt_min (by positivity) (by positivity), (min_le_left _ _).trans_lt (by linarith)⟩
    have h1 : B / r₀ ^ (n + 1) * r ≤ B / (2 * (B + 1)) * |c n| := by
      calc B / r₀ ^ (n + 1) * r
          ≤ B / r₀ ^ (n + 1) * (|c n| * r₀ ^ (n + 1) / (2 * (B + 1))) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (div_nonneg hB (pow_nonneg hr₀_pos.le _))
        _ = B / (2 * (B + 1)) * |c n| := by field_simp [pow_ne_zero (n + 1) hr₀_pos.ne']
    have h2 : B / (2 * (B + 1)) * |c n| ≤ (1 / 2 : ℝ) * |c n| :=
      mul_le_mul_of_nonneg_right
        ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)) hcn_pos.le
    linarith [hbound r hr_mem]

/-- **Real-interval uniqueness for convergent integer power series**: if `f, g : ℤ⟦X⟧` both
converge absolutely on `(0, R)` (`R > 0`) and their evaluations agree on `Set.Ioo (0 : ℝ) R`,
then `f = g`. -/
theorem powerSeries_eq_of_tsum_eq {R : ℝ} (hR : 0 < R) {f g : ℤ⟦X⟧}
    (hf : ∀ r ∈ Set.Ioo (0 : ℝ) R,
      Summable fun d : ℕ ↦ ‖((PowerSeries.coeff d f : ℤ) : ℝ) * r ^ d‖)
    (hg : ∀ r ∈ Set.Ioo (0 : ℝ) R,
      Summable fun d : ℕ ↦ ‖((PowerSeries.coeff d g : ℤ) : ℝ) * r ^ d‖)
    (heq : ∀ r ∈ Set.Ioo (0 : ℝ) R,
      (∑' d : ℕ, ((PowerSeries.coeff d f : ℤ) : ℝ) * r ^ d) =
        ∑' d : ℕ, ((PowerSeries.coeff d g : ℤ) : ℝ) * r ^ d) :
    f = g := by
  ext d
  let c : ℕ → ℝ := fun n ↦ ((PowerSeries.coeff n f : ℤ) : ℝ) - ((PowerSeries.coeff n g : ℤ) : ℝ)
  have hc_summ : ∀ r ∈ Set.Ioo (0 : ℝ) R, Summable fun n : ℕ ↦ ‖c n * r ^ n‖ := fun r hr ↦ by
    refine ((hf r hr).add (hg r hr)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    dsimp only [c]; rw [sub_mul]; exact norm_sub_le _ _
  have hc_zero : ∀ r ∈ Set.Ioo (0 : ℝ) R, (∑' n : ℕ, c n * r ^ n) = 0 := fun r hr ↦ by
    have heq' : (fun n : ℕ ↦ c n * r ^ n) = fun n : ℕ ↦
        ((PowerSeries.coeff n f : ℤ) : ℝ) * r ^ n - ((PowerSeries.coeff n g : ℤ) : ℝ) * r ^ n :=
      funext fun n ↦ by dsimp only [c]; ring
    rw [heq', (hf r hr).of_norm.tsum_sub (hg r hr).of_norm, heq r hr, sub_self]
  have hcd := eq_zero_of_tsum_mul_pow_eq_zero hR c hc_summ hc_zero d
  dsimp only [c] at hcd
  exact Int.cast_injective (sub_eq_zero.mp hcd)

/-- **Andrews--Bachraoui two-color positivity conjecture**: for all integers `k ≥ 1` and `n ≥ 1`,
the `q^n` coefficient of `PowerSeries.andrewsBachraouiSeries ℤ k 1` is strictly positive. -/
def AndrewsBachraouiConjecture : Prop :=
  ∀ k n : ℕ, 1 ≤ k → 1 ≤ n →
    (0 : ℤ) < PowerSeries.coeff n (PowerSeries.andrewsBachraouiSeries ℤ k 1)

/-- Definitional unfolding of `QSeries.AndrewsBachraouiConjecture`. -/
theorem andrewsBachraouiConjecture_def :
    AndrewsBachraouiConjecture =
      ∀ k n : ℕ, 1 ≤ k → 1 ≤ n →
        (0 : ℤ) < PowerSeries.coeff n (PowerSeries.andrewsBachraouiSeries ℤ k 1) := by
  rfl

/-- Logical equivalence characterization of `QSeries.AndrewsBachraouiConjecture`. -/
@[simp]
theorem andrewsBachraouiConjecture_iff :
    AndrewsBachraouiConjecture ↔
      ∀ k n : ℕ, 1 ≤ k → 1 ≤ n →
        (0 : ℤ) < PowerSeries.coeff n (PowerSeries.andrewsBachraouiSeries ℤ k 1) := by
  rfl

end UniquenessAndConjecture

end QSeries

namespace PowerSeries

/-! ### Concrete low-degree coefficient witness -/

/-- Concrete coefficient witness for `PowerSeries.andrewsBachraouiSeries R 1 1` over any
commutative ring `R`: `[X^0] F_{1,1} = 0`, `[X^1] F_{1,1} = 1`, and `[X^2] F_{1,1} = 2`. -/
theorem andrewsBachraouiSeries_witness (R : Type*) [CommRing R] :
    coeff 0 (andrewsBachraouiSeries R 1 1) = 0 ∧
      coeff 1 (andrewsBachraouiSeries R 1 1) = 1 ∧
      coeff 2 (andrewsBachraouiSeries R 1 1) = 2 := by
  refine ⟨coeff_andrewsBachraouiSeries_zero R 1 (by decide),
    coeff_andrewsBachraouiSeries_one R (by decide), ?_⟩
  rw [coeff_andrewsBachraouiSeries, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.range_one, Finset.sum_singleton, map_add, map_add]
  have hdvd0 : ∀ n ≥ 1, coeff 2 (andrewsBachraouiTerm R 1 1 n) = 0 := fun n hn ↦
    X_pow_dvd_iff.mp ((pow_dvd_pow (X : R⟦X⟧) (by omega : 3 ≤ 1 * (2 * n + 1))).trans
      (X_pow_dvd_andrewsBachraouiTerm R 1 1 n)) 2 (by decide)
  have h0 : coeff 2 (andrewsBachraouiTerm R 1 1 0) = 2 := by
    rw [andrewsBachraouiTerm_def]
    simp only [mul_zero, zero_add, mul_one, pow_one]
    rw [show (2 : ℕ) = 1 + 1 by rfl, coeff_succ_mul_X]
    let u2 := qPochInfShift R 2 2; let u1 := qPochInfShift R 1 2; let v1 := invOfUnit u1 1
    have hant : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := rfl
    have hu2_0 : coeff 0 u2 = 1 := by
      rw [coeff_zero_eq_constantCoeff]; exact constantCoeff_qPochInfShift R (by decide)
    have hu2_1 : coeff 1 u2 = 0 := by
      dsimp only [u2]
      rw [coeff_qPochInfShift, Finset.prod_range_succ, Finset.range_one, Finset.prod_singleton,
        coeff_mul, hant, Finset.sum_pair (by decide)]
      simp [coeff_one, coeff_X_pow]
    have hu1_0 : coeff 0 u1 = 1 := by
      rw [coeff_zero_eq_constantCoeff]; exact constantCoeff_qPochInfShift R (by decide)
    have hu1_1 : coeff 1 u1 = -1 := by
      dsimp only [u1]
      rw [coeff_qPochInfShift, Finset.prod_range_succ, Finset.range_one, Finset.prod_singleton,
        coeff_mul, hant, Finset.sum_pair (by decide)]
      simp [coeff_one, coeff_X_pow]
    have hv1_0 : coeff 0 v1 = 1 := by
      dsimp only [v1]; rw [coeff_zero_eq_constantCoeff, constantCoeff_invOfUnit]; simp
    have hv1_1 : coeff 1 v1 = 1 := by
      have hcc1 : constantCoeff u1 = ((1 : Rˣ) : R) := by
        rw [constantCoeff_qPochInfShift R (by decide), Units.val_one]
      have hmul1 : coeff 1 (u1 * v1) = 0 := by
        rw [mul_invOfUnit u1 1 hcc1, coeff_one]; norm_num
      rw [coeff_mul, hant, Finset.sum_pair (by decide), hu1_0, hu1_1, hv1_0] at hmul1
      linear_combination hmul1
    have hmul : ∀ a b : R⟦X⟧, coeff 1 (a * b) =
        coeff 0 a * coeff 1 b + coeff 1 a * coeff 0 b := fun a b ↦ by
      rw [coeff_mul, hant, Finset.sum_pair (by decide)]
    have h0' : ∀ a b : R⟦X⟧, coeff 0 (a * b) = coeff 0 a * coeff 0 b := fun a b ↦ by
      simp only [coeff_zero_eq_constantCoeff, map_mul]
    rw [hmul, sq, h0', h0', hmul u2 u2, hmul v1 v1, hu2_0, hu2_1, hv1_0, hv1_1]; ring
  rw [h0, hdvd0 1 (by decide), hdvd0 2 (by decide), add_zero, add_zero]

end PowerSeries

namespace QSeries

/-! ### Analytic non-vacuity and sharpness witnesses -/

/-- Analytic non-vacuity witness: `andrewsBachraouiAnalytic 1 1 (1 / 2 : ℝ) > 0` (hence nonzero)
and the defining series is summable. -/
theorem andrewsBachraouiAnalytic_witness :
    0 < andrewsBachraouiAnalytic 1 1 (1 / 2 : ℝ) ∧
      andrewsBachraouiAnalytic 1 1 (1 / 2 : ℝ) ≠ 0 ∧
      Summable fun n : ℕ ↦
        (TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ (2 * n + 2)) ((1 / 2) ^ 2) *
            TauCeti.qPochhammerInf ((1 / 2) ^ (2 * n + 2)) ((1 / 2) ^ 2)) /
          TauCeti.qPochhammerInf ((1 / 2) ^ (2 * n + 1)) ((1 / 2) ^ 2) ^ 2 *
          (1 / 2 : ℝ) ^ (2 * n + 1) := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hsumm : Summable fun n : ℕ ↦
      (TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ (2 * n + 2)) ((1 / 2) ^ 2) *
          TauCeti.qPochhammerInf ((1 / 2) ^ (2 * n + 2)) ((1 / 2) ^ 2)) /
        TauCeti.qPochhammerInf ((1 / 2) ^ (2 * n + 1)) ((1 / 2) ^ 2) ^ 2 *
        (1 / 2 : ℝ) ^ (2 * n + 1) := by
    simpa only [mul_one, one_mul] using
      (summable_norm_andrewsBachraouiAnalytic 1 (by decide : 1 ≤ 1) hq).of_norm
  have hpos_qp : ∀ a : ℕ, 1 ≤ a →
      0 < TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ 2) := fun a ha ↦ by
    have hq2 : ‖(1 / 2 : ℝ) ^ 2‖ < 1 := by norm_num
    have ha_norm : ‖(1 / 2 : ℝ) ^ a‖ < 1 := by
      rw [Real.norm_eq_abs, abs_pow, abs_of_pos (by norm_num)]
      exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have hle : 0 ≤ TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ 2) :=
      ge_of_tendsto (TauCeti.tendsto_qPochhammer hq2 _)
        (Filter.Eventually.of_forall fun m ↦
          (TauCeti.qPochhammer_pos (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
            (by norm_num) (by norm_num) m).le)
    exact lt_of_le_of_ne hle
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 ha_norm).symm
  have hterm_pos : ∀ n : ℕ,
      0 < (TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ (2 * n + 2)) ((1 / 2) ^ 2) *
          TauCeti.qPochhammerInf ((1 / 2) ^ (2 * n + 2)) ((1 / 2) ^ 2)) /
        TauCeti.qPochhammerInf ((1 / 2) ^ (2 * n + 1)) ((1 / 2) ^ 2) ^ 2 *
        (1 / 2 : ℝ) ^ (2 * n + 1) := fun n ↦
    mul_pos (div_pos (mul_pos (hpos_qp _ (by omega)) (hpos_qp _ (by omega)))
      (pow_pos (hpos_qp _ (by omega)) 2)) (by positivity)
  have hpos : 0 < andrewsBachraouiAnalytic 1 1 (1 / 2 : ℝ) := by
    rw [andrewsBachraouiAnalytic_def]; simp only [mul_one, one_mul]
    have hle := hsumm.tsum_eq_zero_add
    have htail : 0 ≤ ∑' n : ℕ,
        (TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ (2 * (n + 1) + 2)) ((1 / 2) ^ 2) *
            TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ (2 * (n + 1) + 2)) ((1 / 2) ^ 2)) /
          TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ (2 * (n + 1) + 1)) ((1 / 2) ^ 2) ^ 2 *
          (1 / 2 : ℝ) ^ (2 * (n + 1) + 1) :=
      tsum_nonneg fun n ↦ (hterm_pos (n + 1)).le
    have := hterm_pos 0; linarith
  exact ⟨hpos, hpos.ne', hsumm⟩

/-- Sharpness witness for the `1 ≤ m` hypothesis: at `m = 0` and `q = 1 / 2`, the terms tend
to `1 ≠ 0`, so the analytic series diverges. -/
theorem not_summable_andrewsBachraouiAnalytic_zero_mid :
    ¬ Summable fun n : ℕ ↦
      (TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ (2 * n + 2)) ((1 / 2) ^ 2) *
          TauCeti.qPochhammerInf ((1 / 2) ^ (2 * n + 2 * 1)) ((1 / 2) ^ 2)) /
        TauCeti.qPochhammerInf ((1 / 2) ^ (2 * n + 1)) ((1 / 2) ^ 2) ^ 2 *
        (1 / 2 : ℝ) ^ (0 * (2 * n + 1)) := by
  intro hsumm
  have hq2 : ‖(1 / 2 : ℝ) ^ 2‖ < 1 := by norm_num
  have hpow2 : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (2 * n + 2)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).comp
      (Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) fun b ↦ ⟨b, by omega⟩)
  have hpow1 : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (2 * n + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).comp
      (Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) fun b ↦ ⟨b, by omega⟩)
  have hqp2 := TauCeti.tendsto_qPochhammerInf_of_tendsto_zero hq2 hpow2
  have hqp1 := TauCeti.tendsto_qPochhammerInf_of_tendsto_zero hq2 hpow1
  have hlim1 : Filter.Tendsto (fun n : ℕ ↦
      (TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ (2 * n + 2)) ((1 / 2) ^ 2) *
          TauCeti.qPochhammerInf ((1 / 2) ^ (2 * n + 2 * 1)) ((1 / 2) ^ 2)) /
        TauCeti.qPochhammerInf ((1 / 2) ^ (2 * n + 1)) ((1 / 2) ^ 2) ^ 2 *
        (1 / 2 : ℝ) ^ (0 * (2 * n + 1))) Filter.atTop (nhds 1) := by
    have hev : Filter.Tendsto (fun n : ℕ ↦
        (TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ (2 * n + 2)) ((1 / 2) ^ 2) *
            TauCeti.qPochhammerInf ((1 / 2) ^ (2 * n + 2 * 1)) ((1 / 2) ^ 2)) /
          TauCeti.qPochhammerInf ((1 / 2) ^ (2 * n + 1)) ((1 / 2) ^ 2) ^ 2 * 1)
        Filter.atTop (nhds ((1 * 1) / 1 ^ 2 * 1)) :=
      ((hqp2.mul hqp2).div (hqp1.pow 2) (by norm_num)).mul_const (1 : ℝ)
    simpa only [one_mul, mul_one, one_pow, div_one, zero_mul, pow_zero] using hev
  exact one_ne_zero (tendsto_nhds_unique hlim1 hsumm.tendsto_atTop_zero)

end QSeries
