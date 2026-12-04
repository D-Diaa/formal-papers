module

public import PaperLib.NumberTheory.Sieve.BetaSieve
public import PaperLib.NumberTheory.Sieve.BetaSieveLemma
public import PaperLib.NumberTheory.Sieve.FundamentalLemma
public import PaperLib.NumberTheory.Sieve.Buchstab
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import PaperLib.NumberTheory.EulerProduct.MertensProduct

/-!
# Linear Sieve Density, Weights, Fundamental Lemma Bridges, and Mertens Products

This module develops the $\kappa = 1$ linear sieve density predicate `Nat.IsLinearSieveDensity`,
the Rosser–Iwaniec linear sieve density predicate `Nat.IsRosserIwaniecDensity` with parameter
$L \ge 1$, the $\beta = 2$ linear sieve weights `Nat.linearSieveWeight`, Fundamental Lemma bridges
to `Finset.siftedSum` and `BoundingSieve`, and quantitative Mertens third product estimates on
`Nat.primorialLt`, using standard Lean axioms.

## Main declarations

- `Nat.IsLinearSieveDensity`, `Nat.IsRosserIwaniecDensity`, `Nat.linearSieveWeight` (with `_def`,
  `_apply`, `_iff` API, combinatorial majorant/minorant bounds, support truncation, and Buchstab
  identities).
- `Finset.siftedSum_Icc_le_linearSieve_fundamental`,
  `Finset.linearSieve_fundamental_lower_le_siftedSum_Icc`,
  `Finset.exists_abs_siftedSum_Icc_sub_le_rpow_of_isLinearSieveDensity`,
  `BoundingSieve.siftedSum_le_linearSieve_fundamental`,
  `BoundingSieve.linearSieve_fundamental_lower_le_siftedSum`,
  `BoundingSieve.exists_abs_siftedSum_sub_le_rpow_of_isLinearSieveDensity`.
- `Nat.exists_abs_prod_primeFactors_primorialLt_mul_log_sub_le`,
  `Nat.exists_abs_prod_primeFactors_primorialLt_inv_div_log_sub_le`,
  `Nat.tendsto_prod_primeFactors_primorialLt_mul_log`,
  `Nat.exists_isRosserIwaniecDensity_primorialLt_inv`: Mertens's third product formula and
  universal Rosser–Iwaniec density witness on `Nat.primorialLt`.
-/

public section

open ArithmeticFunction Complex Finset Filter MeasureTheory Metric Real Set Topology
open scoped ArithmeticFunction.Moebius

/-! ### Part 1: Linear Sieve Density, Rosser–Iwaniec Density, and Weights ($\beta = 2$) -/

namespace Nat

/-- Linear sieve dimension predicate ($\kappa = 1$ one-sided sieve dimension). -/
def IsLinearSieveDensity (P : ℕ) (g : ℕ → ℝ) (K : ℝ) : Prop := IsOneSidedSieveDimension P g 1 K

/-- Definitional unfolding lemma for `Nat.IsLinearSieveDensity`. -/
theorem isLinearSieveDensity_def (P : ℕ) (g : ℕ → ℝ) (K : ℝ) :
    IsLinearSieveDensity P g K = IsOneSidedSieveDimension P g 1 K := by
  rw [IsLinearSieveDensity]

/-- Characterization of `Nat.IsLinearSieveDensity`. -/
@[simp, grind =]
theorem isLinearSieveDensity_iff {P : ℕ} {g : ℕ → ℝ} {K : ℝ} :
    IsLinearSieveDensity P g K ↔ 1 ≤ K ∧ IsMultiplicativeOnDivisors P g ∧
      (∀ p ∈ P.primeFactors, 0 ≤ g p ∧ g p < 1) ∧ ∀ ⦃w z : ℝ⦄, 2 ≤ w → w ≤ z →
        (∏ p ∈ P.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ) ∧ (p : ℝ) < z),
          (1 - g p)⁻¹) ≤ K * (Real.log z / Real.log w) := by
  rw [isLinearSieveDensity_def, isOneSidedSieveDimension_iff]
  simp only [zero_lt_one, true_and, Real.rpow_one]

/-- Restriction of `Nat.IsLinearSieveDensity` to divisors of `P`. -/
lemma IsLinearSieveDensity.mono_dvd {P Q : ℕ} {g : ℕ → ℝ} {K : ℝ}
    (hdim : IsLinearSieveDensity P g K) (hQP : Q ∣ P) (hP0 : P ≠ 0) :
    IsLinearSieveDensity Q g K := IsOneSidedSieveDimension.mono_dvd hdim hQP hP0

/-- Active-locus witness with $g(2) = 1 / 2$ on $P = 2$. -/
lemma isLinearSieveDensity_two_half : IsLinearSieveDensity 2
    (fun d ↦ if d = 1 then 1 else if d = 2 then (1 / 2 : ℝ) else 0) 2 :=
  isOneSidedSieveDimension_two_half

/-- Satisfiability witness for `Nat.IsLinearSieveDensity`. -/
lemma exists_isLinearSieveDensity (P : ℕ) : ∃ (g : ℕ → ℝ) (K : ℝ), IsLinearSieveDensity P g K :=
  ⟨_, 1, isOneSidedSieveDimension_ite_eq_one P one_pos le_rfl⟩

/-- Zero density fails `Nat.IsLinearSieveDensity`. -/
lemma not_isLinearSieveDensity_zero (P : ℕ) (K : ℝ) : ¬ IsLinearSieveDensity P (fun _ ↦ 0) K :=
  not_isOneSidedSieveDimension_zero P 1 K

/-- Non-tautology witness for `Nat.IsLinearSieveDensity`. -/
lemma exists_not_isLinearSieveDensity (P : ℕ) (K : ℝ) :
    ∃ g : ℕ → ℝ, ¬ IsLinearSieveDensity P g K := ⟨_, not_isLinearSieveDensity_zero P K⟩

/-- Rosser–Iwaniec linear sieve density hypothesis with error parameter $L \ge 1$:
$\prod_{p \mid P,\, w \le p < z} (1 - g(p))^{-1} \le (\log z / \log w) (1 + L / \log w)$. -/
def IsRosserIwaniecDensity (P : ℕ) (g : ℕ → ℝ) (L : ℝ) : Prop :=
  1 ≤ L ∧ IsMultiplicativeOnDivisors P g ∧ (∀ p ∈ P.primeFactors, 0 ≤ g p ∧ g p < 1) ∧
    ∀ ⦃w z : ℝ⦄, 2 ≤ w → w ≤ z →
      (∏ p ∈ P.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ) ∧ (p : ℝ) < z),
        (1 - g p)⁻¹) ≤ (Real.log z / Real.log w) * (1 + L / Real.log w)

/-- Definitional unfolding lemma for `Nat.IsRosserIwaniecDensity`. -/
theorem isRosserIwaniecDensity_def (P : ℕ) (g : ℕ → ℝ) (L : ℝ) :
    IsRosserIwaniecDensity P g L =
      (1 ≤ L ∧ IsMultiplicativeOnDivisors P g ∧ (∀ p ∈ P.primeFactors, 0 ≤ g p ∧ g p < 1) ∧
        ∀ ⦃w z : ℝ⦄, 2 ≤ w → w ≤ z →
          (∏ p ∈ P.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ) ∧ (p : ℝ) < z),
            (1 - g p)⁻¹) ≤ (Real.log z / Real.log w) * (1 + L / Real.log w)) := by
  rw [IsRosserIwaniecDensity]

/-- Characterization of `Nat.IsRosserIwaniecDensity`. -/
@[simp, grind =]
theorem isRosserIwaniecDensity_iff {P : ℕ} {g : ℕ → ℝ} {L : ℝ} :
    IsRosserIwaniecDensity P g L ↔
      1 ≤ L ∧ IsMultiplicativeOnDivisors P g ∧ (∀ p ∈ P.primeFactors, 0 ≤ g p ∧ g p < 1) ∧
        ∀ ⦃w z : ℝ⦄, 2 ≤ w → w ≤ z →
          (∏ p ∈ P.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ) ∧ (p : ℝ) < z),
            (1 - g p)⁻¹) ≤ (Real.log z / Real.log w) * (1 + L / Real.log w) := Iff.rfl

/-- Restriction of `Nat.IsRosserIwaniecDensity` to divisors of `P`. -/
lemma IsRosserIwaniecDensity.mono_dvd {P Q : ℕ} {g : ℕ → ℝ} {L : ℝ}
    (hri : IsRosserIwaniecDensity P g L) (hQP : Q ∣ P) (hP0 : P ≠ 0) :
    IsRosserIwaniecDensity Q g L := by
  rcases hri with ⟨hL, hm, hgp, hbd⟩; have hsub := Nat.primeFactors_mono hQP hP0
  refine ⟨hL, hm.mono_dvd hQP, fun p hp ↦ hgp p (hsub hp), fun w z hw hwz ↦
    (Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.filter_subset_filter _ hsub)
      (fun p hp ↦ inv_nonneg.mpr (sub_pos.mpr (hgp p (hsub (Finset.mem_filter.mp hp).1)).2).le)
      fun p hp _ ↦ (one_le_inv₀ (sub_pos.mpr (hgp p (Finset.mem_filter.mp hp).1).2)).mpr
        (by linarith [(hgp p (Finset.mem_filter.mp hp).1).1])).trans (hbd hw hwz)⟩

/-- Every Rosser–Iwaniec density gives a `Nat.IsLinearSieveDensity` with $K = 1 + L / \log 2$. -/
theorem IsRosserIwaniecDensity.isLinearSieveDensity {P : ℕ} {g : ℕ → ℝ} {L : ℝ}
    (hri : IsRosserIwaniecDensity P g L) : IsLinearSieveDensity P g (1 + L / Real.log 2) := by
  rcases hri with ⟨hL1, hm, hgp, hbd⟩; have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine isLinearSieveDensity_iff.mpr ⟨le_add_of_nonneg_right (by positivity), hm, hgp,
    fun w z hw hwz ↦ (hbd hw hwz).trans ?_⟩
  have := Real.log_le_log zero_lt_two hw; rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by gcongr)
    (div_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by linarith)))

/-- A `Nat.IsLinearSieveDensity` with $K = 1$ yields `Nat.IsRosserIwaniecDensity` with $L = 1$. -/
theorem IsLinearSieveDensity.isRosserIwaniecDensity_of_one {P : ℕ} {g : ℕ → ℝ}
    (hdim : IsLinearSieveDensity P g 1) : IsRosserIwaniecDensity P g 1 := by
  rw [isLinearSieveDensity_iff] at hdim
  refine ⟨le_rfl, hdim.2.1, hdim.2.2.1, fun w z hw hwz ↦ ?_⟩
  have hlw : 0 < Real.log w := Real.log_pos (by linarith)
  exact ((hdim.2.2.2 hw hwz).trans_eq (one_mul _)).trans (le_mul_of_one_le_right
    (div_nonneg (Real.log_nonneg (by linarith)) hlw.le) (by linarith [one_div_pos.mpr hlw]))

/-- Active-locus witness for `Nat.IsRosserIwaniecDensity` with $g(2) = 1 / 2$ and $L = 1$. -/
lemma isRosserIwaniecDensity_two_half : IsRosserIwaniecDensity 2
    (fun d ↦ if d = 1 then 1 else if d = 2 then (1 / 2 : ℝ) else 0) 1 := by
  have hd := isLinearSieveDensity_iff.mp isLinearSieveDensity_two_half
  refine ⟨le_rfl, hd.2.1, hd.2.2.1, fun w z hw hwz ↦ ?_⟩
  rw [Nat.prime_two.primeFactors, Finset.filter_singleton]
  have hlw : 0 < Real.log w := Real.log_pos (by linarith)
  have hd1 := (one_le_div hlw).mpr (Real.log_le_log (by linarith) hwz)
  split_ifs with h2
  · rw [Finset.prod_singleton]; norm_num
    have hlt := (Real.log_le_log (by linarith) h2.1).trans_lt
      (Real.log_two_lt_d9.trans (by norm_num : (0.6931471808 : ℝ) < 1))
    simpa using mul_le_mul hd1 (by linarith [(one_lt_div hlw).mpr hlt] :
      (2 : ℝ) ≤ 1 + 1 / Real.log w) (by norm_num) (by positivity)
  · rw [Finset.prod_empty]
    exact one_le_mul_of_one_le_of_one_le hd1 (by linarith [one_div_pos.mpr hlw])

/-- Satisfiability witness for `Nat.IsRosserIwaniecDensity`. -/
lemma exists_isRosserIwaniecDensity (P : ℕ) : ∃ (g : ℕ → ℝ) (L : ℝ), IsRosserIwaniecDensity P g L :=
  ⟨_, 1, IsLinearSieveDensity.isRosserIwaniecDensity_of_one
    (isOneSidedSieveDimension_ite_eq_one P one_pos le_rfl)⟩

/-- Zero density fails `Nat.IsRosserIwaniecDensity`. -/
lemma not_isRosserIwaniecDensity_zero (P : ℕ) (L : ℝ) : ¬ IsRosserIwaniecDensity P (fun _ ↦ 0) L :=
  fun h ↦ not_isMultiplicativeOnDivisors_zero P h.2.1

/-- Non-tautology witness for `Nat.IsRosserIwaniecDensity`. -/
lemma exists_not_isRosserIwaniecDensity (P : ℕ) (L : ℝ) :
    ∃ g : ℕ → ℝ, ¬ IsRosserIwaniecDensity P g L := ⟨_, not_isRosserIwaniecDensity_zero P L⟩

/-- Rosser–Iwaniec linear sieve weights ($\beta = 2$) on divisors of `P` at level `D`. -/
noncomputable def linearSieveWeight (upper : Bool) (P : ℕ) (D : ℝ) (d : ℕ) : ℝ :=
  betaSieveWeight upper P D 2 d

/-- Definitional unfolding lemma for `Nat.linearSieveWeight`. -/
theorem linearSieveWeight_def (upper : Bool) (P : ℕ) (D : ℝ) (d : ℕ) :
    linearSieveWeight upper P D d = betaSieveWeight upper P D 2 d := by
  rw [linearSieveWeight]

/-- Pointwise evaluation of `Nat.linearSieveWeight`. -/
@[simp, grind =]
theorem linearSieveWeight_apply (upper : Bool) (P : ℕ) (D : ℝ) (d : ℕ) :
    linearSieveWeight upper P D d = betaSieveWeight upper P D 2 d := by
  rw [linearSieveWeight]

/-- The upper linear sieve weights form a valid upper Möbius sieve. -/
theorem isUpperMoebius_linearSieveWeight_true {P : ℕ} (hP : Squarefree P) (D : ℝ) :
    BoundingSieve.IsUpperMoebius (linearSieveWeight true P D) :=
  isUpperMoebius_betaSieveWeight_true hP D 2

/-- On divisors $b \mid P$ with $b \ge 2$, the lower linear sieve divisor sum is nonpositive. -/
theorem sum_divisors_linearSieveWeight_false_nonpos {P b : ℕ} (hP : Squarefree P) (D : ℝ)
    (hbP : b ∣ P) (hb2 : 2 ≤ b) : ∑ d ∈ b.divisors, linearSieveWeight false P D d ≤ 0 :=
  sum_divisors_betaSieveWeight_false_nonpos hP hbP hb2

/-- Every linear sieve weight satisfies $|\lambda_d^\pm| \le 1$. -/
theorem abs_linearSieveWeight_le_one (upper : Bool) (P : ℕ) (D : ℝ) (d : ℕ) :
    |linearSieveWeight upper P D d| ≤ 1 := abs_betaSieveWeight_le_one upper P D 2 d

/-- Support bound $\lambda_d^+ = 0$ for $d \ge D$ ($D > 1$). -/
theorem linearSieveWeight_true_eq_zero_of_le {P d : ℕ} {D : ℝ} (hD : 1 < D) (hd : D ≤ (d : ℝ)) :
    linearSieveWeight true P D d = 0 := betaSieveWeight_true_eq_zero_of_le hD (by norm_num) hd

/-- Support bound $\lambda_d^- = 0$ for $d \ge D$ ($D > 1$, primes of $P$ below $D$). -/
theorem linearSieveWeight_false_eq_zero_of_le {P d : ℕ} {D : ℝ} (hP : P ≠ 0) (hD : 1 < D)
    (hpD : ∀ p ∈ P.primeFactors, (p : ℝ) < D) (hd : D ≤ (d : ℝ)) :
    linearSieveWeight false P D d = 0 :=
  betaSieveWeight_false_eq_zero_of_le hP hD (by norm_num) hpD hd

private lemma sum_divisors_mul_prime_split {m p : ℕ} (hm0 : m ≠ 0) (hp : p.Prime)
    (hndvd : ¬ p ∣ m) (f : ℕ → ℝ) :
    ∑ d ∈ (m * p).divisors, f d = ∑ a ∈ m.divisors, (f a + f (a * p)) := by
  have hdiv : (m * p).divisors = m.divisors ∪ m.divisors.image (· * p) := by
    ext d; simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
    refine ⟨fun ⟨hd, _⟩ ↦ ?_, fun h ↦ h.elim
      (fun ⟨ha, _⟩ ↦ ⟨ha.trans (dvd_mul_right m p), mul_ne_zero hm0 hp.ne_zero⟩)
      fun ⟨a, ⟨ha, _⟩, e⟩ ↦ ⟨e ▸ mul_dvd_mul_right ha p, mul_ne_zero hm0 hp.ne_zero⟩⟩
    rcases em (p ∣ d) with ⟨a, rfl⟩ | hpd
    · exact Or.inr ⟨a, ⟨(Nat.mul_dvd_mul_iff_right hp.pos).mp (mul_comm a p ▸ hd), hm0⟩,
        mul_comm a p⟩
    · exact Or.inl ⟨(hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_right hd, hm0⟩
  rw [hdiv, Finset.sum_union (Finset.disjoint_left.mpr fun _ hd him ↦ by
    rcases Finset.mem_image.mp him with ⟨_, _, e⟩
    exact hndvd ((e ▸ dvd_mul_left p _).trans (Nat.dvd_of_mem_divisors hd))),
    Finset.sum_image fun _ _ _ _ h ↦ mul_right_cancel₀ hp.ne_zero h, ← Finset.sum_add_distrib]

private lemma isBetaSieveDivisor_mul_largest_prime_iff {upper : Bool} {D β : ℝ} {a p₀ : ℕ}
    (ha : Squarefree a) (hp₀ : p₀.Prime) (hlt : ∀ q ∈ a.primeFactors, q < p₀) :
    IsBetaSieveDivisor upper D β (a * p₀) ↔ (upper = true → (p₀ : ℝ) ^ (β + 1) < D) ∧
      IsBetaSieveDivisor (!upper) (D / (p₀ : ℝ)) β a := by
  have hcop : Nat.Coprime a p₀ := (hp₀.coprime_iff_not_dvd.mpr fun hd ↦
    lt_irrefl p₀ (hlt p₀ (Nat.mem_primeFactors.mpr ⟨hp₀, hd, ha.ne_zero⟩))).symm
  have hpf : (a * p₀).primeFactors = insert p₀ a.primeFactors := by
    rw [hcop.primeFactors_mul, hp₀.primeFactors, Finset.union_comm, Finset.singleton_union]
  have hflt : (insert p₀ a.primeFactors).filter (p₀ < ·) = ∅ := Finset.filter_eq_empty_iff.mpr
    fun q hq ↦ (Finset.mem_insert.mp hq).elim (· ▸ lt_irrefl p₀) fun h ↦ not_lt.mpr (hlt q h).le
  simp only [isBetaSieveDivisor_iff, Nat.squarefree_mul_iff.mpr ⟨hcop, ha, hp₀.squarefree⟩, ha,
    true_and, hpf, Finset.forall_mem_insert, hflt, Finset.prod_empty, one_mul, Finset.card_empty]
  rw [show ((if upper then Even 0 else Odd 0) → (p₀ : ℝ) ^ (β + 1) < D) ↔
    (upper = true → (p₀ : ℝ) ^ (β + 1) < D) by cases upper <;> simp]
  refine and_congr Iff.rfl (forall₂_congr fun q hq ↦ ?_)
  have hn : p₀ ∉ a.primeFactors.filter (q < ·) :=
    fun h ↦ lt_irrefl p₀ (hlt p₀ (Finset.mem_filter.mp h).1)
  rw [show (insert p₀ a.primeFactors).filter (q < ·) = insert p₀ (a.primeFactors.filter (q < ·)) by
      simp [Finset.filter_insert, hlt q hq], Finset.card_insert_of_notMem hn, Finset.prod_insert hn,
    show (if upper then Even ((a.primeFactors.filter (q < ·)).card + 1) else
      Odd ((a.primeFactors.filter (q < ·)).card + 1)) ↔ (if !upper then
      Even (a.primeFactors.filter (q < ·)).card else Odd (a.primeFactors.filter (q < ·)).card) by
      cases upper <;> simp [Nat.even_add_one, Nat.odd_add_one]]
  exact imp_congr_right fun _ ↦ by rw [lt_div_iff₀ (Nat.cast_pos.mpr hp₀.pos)]; ring_nf

/-- Single-prime largest-factor peeling identity for the linear sieve density sum. -/
theorem sum_divisors_linearSieveWeight_mul_prime {upper : Bool} {m p₀ : ℕ} {D : ℝ} {g : ℕ → ℝ}
    (hm : Squarefree m) (hp₀ : p₀.Prime) (hlt : ∀ q ∈ m.primeFactors, q < p₀)
    (hg : IsMultiplicativeOnDivisors (m * p₀) g) :
    ∑ d ∈ (m * p₀).divisors, linearSieveWeight upper (m * p₀) D d * g d =
      (∑ a ∈ m.divisors, linearSieveWeight upper m D a * g a) -
        (if upper = false ∨ (p₀ : ℝ) ^ 3 < D then g p₀ * ∑ a ∈ m.divisors,
          linearSieveWeight (!upper) m (D / (p₀ : ℝ)) a * g a else 0) := by
  have hndvd : ¬ p₀ ∣ m :=
    fun hd ↦ lt_irrefl p₀ (hlt p₀ (Nat.mem_primeFactors.mpr ⟨hp₀, hd, hm.ne_zero⟩))
  have hcop : Nat.Coprime m p₀ := (hp₀.coprime_iff_not_dvd.mpr hndvd).symm
  have hmain : ∑ a ∈ m.divisors, linearSieveWeight upper (m * p₀) D a * g a =
      ∑ a ∈ m.divisors, linearSieveWeight upper m D a * g a := Finset.sum_congr rfl fun a ha ↦ by
    have ham := Nat.dvd_of_mem_divisors ha
    simp only [linearSieveWeight_apply, betaSieveWeight_def, ham, ham.trans (dvd_mul_right m p₀)]
  have htail : ∑ a ∈ m.divisors, linearSieveWeight upper (m * p₀) D (a * p₀) * g (a * p₀) =
      -(if upper = false ∨ (p₀ : ℝ) ^ 3 < D then g p₀ * ∑ a ∈ m.divisors,
        linearSieveWeight (!upper) m (D / (p₀ : ℝ)) a * g a else 0) := by
    have hterm : ∀ a ∈ m.divisors, linearSieveWeight upper (m * p₀) D (a * p₀) * g (a * p₀) =
        -(if upper = false ∨ (p₀ : ℝ) ^ 3 < D then
          g p₀ * (linearSieveWeight (!upper) m (D / (p₀ : ℝ)) a * g a) else 0) := fun a ha ↦ by
      have ham := Nat.dvd_of_mem_divisors ha; have hcop_ap := hcop.coprime_dvd_left ham
      have hdiv := isBetaSieveDivisor_mul_largest_prime_iff (upper := upper) (D := D) (β := 2)
        (hm.squarefree_of_dvd ham) hp₀ fun q hq ↦ hlt q (Nat.primeFactors_mono ham hm.ne_zero hq)
      rw [show (2 : ℝ) + 1 = (3 : ℕ) by norm_num, Real.rpow_natCast] at hdiv
      have hmu : (μ (a * p₀) : ℝ) = -(μ a : ℝ) := by
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_ap,
          ArithmeticFunction.moebius_apply_prime hp₀]; push_cast; ring
      simp only [linearSieveWeight_apply, betaSieveWeight_def, mul_dvd_mul_right ham p₀, ham,
        true_and, hmu, hg.2 (ham.trans (dvd_mul_right m p₀)) (dvd_mul_left p₀ m) hcop_ap]
      by_cases hcond : upper = false ∨ (p₀ : ℝ) ^ 3 < D
      · have hiff : IsBetaSieveDivisor upper D 2 (a * p₀) ↔
            IsBetaSieveDivisor (!upper) (D / (p₀ : ℝ)) 2 a := by rw [hdiv]; cases upper <;> simp_all
        simp only [hiff, hcond, ↓reduceIte]; split_ifs <;> ring
      · have hnap : ¬ IsBetaSieveDivisor upper D 2 (a * p₀) := by
          rw [hdiv]; cases upper <;> simp_all
        simp only [hnap, hcond, ↓reduceIte, zero_mul, neg_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]; congr 1
    split_ifs <;> simp [Finset.mul_sum]
  rw [sum_divisors_mul_prime_split hm.ne_zero hp₀ hndvd, Finset.sum_add_distrib, hmain, htail,
    sub_eq_add_neg]

/-- Exact product formula $\sum_{d \mid Q} \lambda_d^\pm g(d) = \prod_{q \mid Q} (1 - g(q))$
whenever $Q^3 < D$ and $Q$ is squarefree. -/
theorem sum_divisors_linearSieveWeight_eq_prod_of_cube_lt {upper : Bool} {Q : ℕ} {D : ℝ}
    {g : ℕ → ℝ} (hQ : Squarefree Q) (hQ3 : (Q : ℝ) ^ 3 < D)
    (hg : IsMultiplicativeOnDivisors Q g) :
    ∑ d ∈ Q.divisors, linearSieveWeight upper Q D d * g d = ∏ q ∈ Q.primeFactors, (1 - g q) := by
  have hsub := sum_divisors_betaSieveWeight_mul_sub_prod (upper := upper) hQ D 2 hg
  have hrhs : (∑ p ∈ Q.primeFactors, g p * (∏ q ∈ Q.primeFactors with q < p, (1 - g q)) *
      ∑ a ∈ (∏ q ∈ Q.primeFactors with p < q, q).divisors with
        IsBetaSieveStoppedPair upper D 2 a p, g a) = 0 := Finset.sum_eq_zero fun p hp ↦ by
    have he : ((∏ q ∈ Q.primeFactors with p < q, q).divisors.filter
        fun a ↦ IsBetaSieveStoppedPair upper D 2 a p) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro a ha hstop
      have hS : p * ∏ q ∈ Q.primeFactors with p < q, q ∣ Q := by
        rw [← Finset.prod_insert (s := Q.primeFactors.filter (p < ·)) (f := fun q ↦ q)
          (fun h ↦ lt_irrefl p (Finset.mem_filter.mp h).2)]
        conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hQ]
        exact Finset.prod_dvd_prod_of_subset _ _ _
          (Finset.insert_subset_iff.mpr ⟨hp, Finset.filter_subset _ _⟩)
      have ha_le : (a : ℝ) * p ≤ Q := by
        exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hQ.ne_zero)
          ((mul_comm p a ▸ mul_dvd_mul_left p (Nat.dvd_of_mem_divisors ha)).trans hS)
      have hp_le : (p : ℝ) ≤ Q := by
        exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hQ.ne_zero)
          (Nat.dvd_of_mem_primeFactors hp)
      have hge := hstop.2.2.2; rw [show (2 : ℝ) + 1 = (3 : ℕ) by norm_num, Real.rpow_natCast] at hge
      nlinarith [mul_le_mul ha_le (pow_le_pow_left₀ (Nat.cast_nonneg p) hp_le 2)
        (by positivity) (by positivity)]
    rw [he, Finset.sum_empty, mul_zero]
  rw [hrhs, mul_zero] at hsub; simpa [linearSieveWeight_apply] using sub_eq_zero.mp hsub

/-- Restriction of upper linear sieve weights to primes satisfying $q^3 < D$. -/
theorem sum_divisors_linearSieveWeight_true_filter_cube_lt {Q : ℕ} {D : ℝ} {g : ℕ → ℝ}
    (hQ : Squarefree Q) :
    ∑ d ∈ Q.divisors, linearSieveWeight true Q D d * g d =
      ∑ d ∈ (∏ q ∈ Q.primeFactors.filter (fun q : ℕ ↦ (q : ℝ) ^ 3 < D), q).divisors,
        linearSieveWeight true
          (∏ q ∈ Q.primeFactors.filter (fun q : ℕ ↦ (q : ℝ) ^ 3 < D), q) D d * g d := by
  let S := Q.primeFactors.filter (fun q : ℕ ↦ (q : ℝ) ^ 3 < D); let Q' := ∏ q ∈ S, q
  have hQ'_dvd : Q' ∣ Q := (Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_of_squarefree hQ).dvd
  have hQ'_sq := hQ.squarefree_of_dvd hQ'_dvd
  have hQ'_pf : Q'.primeFactors = S :=
    Nat.primeFactors_prod fun q hq ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have hzero : ∀ d ∈ Q.divisors, ¬ d ∣ Q' → linearSieveWeight true Q D d = 0 := fun d hd hnd ↦ by
    by_contra hne; simp only [linearSieveWeight_apply, betaSieveWeight_def,
      Nat.dvd_of_mem_divisors hd, true_and] at hne
    have hdiv : IsBetaSieveDivisor true D 2 d :=
      by_contra fun hn ↦ hne (ite_eq_right_iff.mpr fun h ↦ absurd h hn)
    apply hnd; rw [← Nat.prod_primeFactors_of_squarefree hdiv.1,
      ← Nat.prod_primeFactors_of_squarefree hQ'_sq]
    refine Finset.prod_dvd_prod_of_subset _ _ _ fun p hp ↦ ?_
    rw [hQ'_pf]; refine Finset.mem_filter.mpr
      ⟨Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hQ.ne_zero hp, ?_⟩
    by_contra!; let qm := d.primeFactors.max' ⟨p, hp⟩
    have hflt : d.primeFactors.filter (qm < ·) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun r hr ↦ not_lt_of_ge (Finset.le_max' _ r hr)
    have hqm := hdiv.2 qm (Finset.max'_mem _ ⟨p, hp⟩) (by simp [hflt])
    rw [hflt, Finset.prod_empty, one_mul, show (2 : ℝ) + 1 = (3 : ℕ) by norm_num,
      Real.rpow_natCast] at hqm
    linarith [pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) p)
      (Nat.cast_le.mpr (Finset.le_max' _ p hp)) 3]
  have hfilt : Q.divisors.filter (· ∣ Q') = Q'.divisors := by
    ext d; simp only [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨fun ⟨_, h⟩ ↦ ⟨h, hQ'_sq.ne_zero⟩, fun ⟨h, _⟩ ↦ ⟨⟨h.trans hQ'_dvd, hQ.ne_zero⟩, h⟩⟩
  rw [← Finset.sum_filter_add_sum_filter_not Q.divisors (· ∣ Q'), add_comm, Finset.sum_eq_zero
    (fun d hd ↦ by rw [hzero d (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2, zero_mul]),
    zero_add, hfilt]
  exact Finset.sum_congr rfl fun d hd ↦ by
    have hdQ' := Nat.dvd_of_mem_divisors hd
    simp only [linearSieveWeight_apply, betaSieveWeight_def, hdQ', hdQ'.trans hQ'_dvd]

/-- Iterated Buchstab identity for `Nat.linearSieveWeight` down to cutoff `w₁`. -/
theorem sum_divisors_linearSieveWeight_buchstab {upper : Bool} {Q : ℕ} {D w₁ : ℝ} {g : ℕ → ℝ}
    (hQ : Squarefree Q) (hg : IsMultiplicativeOnDivisors Q g) :
    ∑ d ∈ Q.divisors, linearSieveWeight upper Q D d * g d =
      (∑ d ∈ (∏ q ∈ Q.primeFactors.filter (fun q : ℕ ↦ (q : ℝ) < w₁), q).divisors,
        linearSieveWeight upper
          (∏ q ∈ Q.primeFactors.filter (fun q : ℕ ↦ (q : ℝ) < w₁), q) D d * g d) -
      ∑ p ∈ Q.primeFactors.filter (fun p : ℕ ↦ w₁ ≤ (p : ℝ)),
        if upper = false ∨ (p : ℝ) ^ 3 < D then
          g p * ∑ a ∈ (∏ q ∈ Q.primeFactors with q < p, q).divisors,
            linearSieveWeight (!upper) (∏ q ∈ Q.primeFactors with q < p, q) (D / (p : ℝ)) a * g a
        else 0 := by
  induction hcard : (Q.primeFactors.filter (fun q : ℕ ↦ w₁ ≤ (q : ℝ))).card generalizing Q with
  | zero =>
    have hnone := Finset.card_eq_zero.mp hcard
    have hlt : Q.primeFactors.filter (fun q : ℕ ↦ (q : ℝ) < w₁) = Q.primeFactors :=
      Finset.filter_eq_self.mpr fun q hq ↦
        not_le.mp fun hge ↦ Finset.notMem_empty q (hnone ▸ Finset.mem_filter.mpr ⟨hq, hge⟩)
    rw [hlt, Nat.prod_primeFactors_of_squarefree hQ, hnone, Finset.sum_empty, sub_zero]
  | succ n ih =>
    have hne := Finset.card_pos.mp (hcard ▸ Nat.add_pos_right n Nat.one_pos)
    let p₀ := (Q.primeFactors.filter (fun q : ℕ ↦ w₁ ≤ (q : ℝ))).max' hne
    have hp₀_flt := Finset.mem_filter.mp (Finset.max'_mem _ hne)
    have hp₀ := Nat.prime_of_mem_primeFactors hp₀_flt.1; let m := Q / p₀
    have hQ_eq : m * p₀ = Q := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp₀_flt.1)
    have hm_dvd : m ∣ Q := hQ_eq ▸ dvd_mul_right m p₀; have hm_sq := hQ.squarefree_of_dvd hm_dvd
    have hmp_cop : Nat.Coprime m p₀ := (Nat.squarefree_mul_iff.mp (hQ_eq.symm ▸ hQ)).1
    have hmp_pf : Q.primeFactors = insert p₀ m.primeFactors := by
      rw [← hQ_eq, hmp_cop.primeFactors_mul, hp₀.primeFactors, Finset.union_comm,
        Finset.singleton_union]
    have hp₀_nmem : p₀ ∉ m.primeFactors := fun h ↦
      Nat.Prime.not_coprime_iff_dvd.mpr ⟨p₀, hp₀, Nat.dvd_of_mem_primeFactors h, dvd_rfl⟩ hmp_cop
    have hlt_m : ∀ q ∈ m.primeFactors, q < p₀ := fun q hq ↦ by
      by_cases hqw : w₁ ≤ (q : ℝ)
      · exact lt_of_le_of_ne (Finset.le_max' _ q (Finset.mem_filter.mpr
          ⟨hmp_pf ▸ Finset.mem_insert_of_mem hq, hqw⟩)) fun e ↦ hp₀_nmem (e ▸ hq)
      · exact Nat.cast_lt (α := ℝ).mp ((not_le.mp hqw).trans_le hp₀_flt.2)
    have hge_w1 : Q.primeFactors.filter (fun q : ℕ ↦ w₁ ≤ (q : ℝ)) =
        insert p₀ (m.primeFactors.filter (fun q : ℕ ↦ w₁ ≤ (q : ℝ))) := by
      rw [hmp_pf, Finset.filter_insert, ite_eq_left_iff.mpr fun h ↦ absurd hp₀_flt.2 h]
    have hp₀_nf : p₀ ∉ m.primeFactors.filter (fun q : ℕ ↦ w₁ ≤ (q : ℝ)) :=
      fun h ↦ hp₀_nmem (Finset.mem_filter.mp h).1
    have hcard_m : (m.primeFactors.filter (fun q : ℕ ↦ w₁ ≤ (q : ℝ))).card = n := by
      rw [hge_w1, Finset.card_insert_of_notMem hp₀_nf] at hcard; omega
    have hpeel := sum_divisors_linearSieveWeight_mul_prime (upper := upper) (D := D) hm_sq hp₀
      hlt_m (hQ_eq.symm ▸ hg); rw [hQ_eq] at hpeel
    rw [hpeel, ih hm_sq (hg.mono_dvd hm_dvd) hcard_m, show m.primeFactors.filter
      (fun q : ℕ ↦ (q : ℝ) < w₁) = Q.primeFactors.filter (fun q : ℕ ↦ (q : ℝ) < w₁) by
      rw [hmp_pf, Finset.filter_insert,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hp₀_flt.2)]]
    conv_rhs => rw [hge_w1, Finset.sum_insert hp₀_nf]
    have hsum_eq : ∑ p ∈ m.primeFactors.filter (fun q : ℕ ↦ w₁ ≤ (q : ℝ)),
          (if upper = false ∨ (p : ℝ) ^ 3 < D then g p * ∑ a ∈
            (∏ q ∈ m.primeFactors with q < p, q).divisors, linearSieveWeight (!upper)
            (∏ q ∈ m.primeFactors with q < p, q) (D / (p : ℝ)) a * g a else 0) =
        ∑ p ∈ m.primeFactors.filter (fun q : ℕ ↦ w₁ ≤ (q : ℝ)),
          (if upper = false ∨ (p : ℝ) ^ 3 < D then g p * ∑ a ∈
            (∏ q ∈ Q.primeFactors with q < p, q).divisors, linearSieveWeight (!upper)
            (∏ q ∈ Q.primeFactors with q < p, q) (D / (p : ℝ)) a * g a else 0) :=
      Finset.sum_congr rfl fun p hp ↦ by
        rw [show m.primeFactors.filter (· < p) = Q.primeFactors.filter (· < p) by
          rw [hmp_pf, Finset.filter_insert, ite_eq_right_iff.mpr fun h ↦
            absurd (hlt_m p (Finset.mem_filter.mp hp).1) (not_lt.mpr h.le)]]
    rw [show Q.primeFactors.filter (· < p₀) = m.primeFactors by
      rw [hmp_pf, Finset.filter_insert, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl p₀)]
      exact Finset.filter_eq_self.mpr hlt_m, Nat.prod_primeFactors_of_squarefree hm_sq, hsum_eq]
    ring

/-- Lower linear sieve coprimality minorant over divisors of $\gcd(n, P)$. -/
theorem sum_divisors_gcd_linearSieveWeight_false_le {P : ℕ} (hP : Squarefree P) (D : ℝ) (n : ℕ) :
    ∑ d ∈ (Nat.gcd n P).divisors, linearSieveWeight false P D d ≤
      if Nat.Coprime n P then 1 else 0 := sum_divisors_gcd_betaSieveWeight_false_le hP D 2 n

/-- Upper linear sieve coprimality majorant over divisors of $\gcd(n, P)$. -/
theorem le_sum_divisors_gcd_linearSieveWeight_true {P : ℕ} (hP : Squarefree P) (D : ℝ) (n : ℕ) :
    (if Nat.Coprime n P then (1 : ℝ) else 0) ≤
      ∑ d ∈ (Nat.gcd n P).divisors, linearSieveWeight true P D d :=
  le_sum_divisors_gcd_betaSieveWeight_true hP D 2 n

/-- Lower linear sieve coprimality minorant over divisors of $n \ge 1$. -/
theorem sum_divisors_linearSieveWeight_false_le {P : ℕ} (hP : Squarefree P) (D : ℝ) {n : ℕ}
    (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, linearSieveWeight false P D d ≤ if Nat.Coprime n P then 1 else 0 :=
  sum_divisors_betaSieveWeight_false_le hP D 2 hn

/-- Upper linear sieve coprimality majorant over divisors of $n \ge 1$. -/
theorem le_sum_divisors_linearSieveWeight_true {P : ℕ} (hP : Squarefree P) (D : ℝ) {n : ℕ}
    (hn : 1 ≤ n) :
    (if Nat.Coprime n P then (1 : ℝ) else 0) ≤
      ∑ d ∈ n.divisors, linearSieveWeight true P D d :=
  le_sum_divisors_betaSieveWeight_true hP D 2 hn

/-- Support-truncated sum for upper linear sieve weights ($\lambda_d^+ = 0$ for $d \ge D$). -/
theorem sum_divisors_linearSieveWeight_true_eq_filter_lt {P : ℕ} {D : ℝ} (hD : 1 < D) (f : ℕ → ℝ) :
    ∑ d ∈ P.divisors, linearSieveWeight true P D d * f d =
      ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D),
        linearSieveWeight true P D d * f d :=
  sum_divisors_betaSieveWeight_true_eq_filter_lt hD (by norm_num) f

/-- Support-truncated sum for lower linear sieve weights ($\lambda_d^- = 0$ for $d \ge D$). -/
theorem sum_divisors_linearSieveWeight_false_eq_filter_lt {P : ℕ} {D : ℝ} (hP : P ≠ 0)
    (hD : 1 < D) (hpD : ∀ p ∈ P.primeFactors, (p : ℝ) < D) (f : ℕ → ℝ) :
    ∑ d ∈ P.divisors, linearSieveWeight false P D d * f d =
      ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D),
        linearSieveWeight false P D d * f d :=
  sum_divisors_betaSieveWeight_false_eq_filter_lt hP hD (by norm_num) hpD f

/-- Universal lower bound $V(P) \le \sum_{d \mid P} \lambda_d^+ g(d)$. -/
theorem prod_one_sub_le_sum_divisors_linearSieveWeight_true_mul {P : ℕ} (hP : Squarefree P)
    (D : ℝ) {g : ℕ → ℝ} (hg : IsMultiplicativeOnDivisors P g)
    (hgp : ∀ p ∈ P.primeFactors, 0 ≤ g p ∧ g p < 1) :
    (∏ p ∈ P.primeFactors, (1 - g p)) ≤ ∑ d ∈ P.divisors, linearSieveWeight true P D d * g d :=
  prod_one_sub_le_sum_divisors_betaSieveWeight_true_mul hP D 2 hg hgp

/-- Universal upper bound $\sum_{d \mid P} \lambda_d^- g(d) \le V(P)$. -/
theorem sum_divisors_linearSieveWeight_false_mul_le_prod_one_sub {P : ℕ} (hP : Squarefree P)
    (D : ℝ) {g : ℕ → ℝ} (hg : IsMultiplicativeOnDivisors P g)
    (hgp : ∀ p ∈ P.primeFactors, 0 ≤ g p ∧ g p < 1) :
    ∑ d ∈ P.divisors, linearSieveWeight false P D d * g d ≤ ∏ p ∈ P.primeFactors, (1 - g p) :=
  sum_divisors_betaSieveWeight_false_mul_le_prod_one_sub hP D 2 hg hgp

end Nat

/-! ### Part 2: Fundamental Lemma Bridges and Mertens Product for `primorialLt` -/

namespace Finset

/-- Fundamental Lemma upper bound on intervals under `Nat.IsLinearSieveDensity` ($s \ge 10$). -/
theorem siftedSum_Icc_le_linearSieve_fundamental {P : ℕ} (hP : Squarefree P) {a g : ℕ → ℝ}
    {N : ℕ} (ha : ∀ n ∈ Finset.Icc 1 N, 0 ≤ a n) {X K z s D : ℝ} (hX : 0 ≤ X)
    (hdim : Nat.IsLinearSieveDensity P g K) (hz : 2 ≤ z)
    (hpz : ∀ p ∈ P.primeFactors, (p : ℝ) < z) (hs : 10 ≤ s) (hD : z ^ s = D) :
    (Finset.Icc 1 N).siftedSum a (Nat.gcd · P) ≤
      X * (1 + Real.exp (9 - s) * K ^ 10) * (∏ p ∈ P.primeFactors, (1 - g p)) +
        ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ D),
          |(∑ n ∈ Finset.Icc 1 N with d ∣ n, a n) - g d * X| := by
  rw [Nat.isLinearSieveDensity_def] at hdim
  simpa using siftedSum_Icc_le_betaSieve_upper hP ha hX hdim hz hpz (by linarith) hD

/-- Fundamental Lemma lower bound on intervals under `Nat.IsLinearSieveDensity` ($s \ge 10$). -/
theorem linearSieve_fundamental_lower_le_siftedSum_Icc {P : ℕ} (hP : Squarefree P)
    {a g : ℕ → ℝ} {N : ℕ} (ha : ∀ n ∈ Finset.Icc 1 N, 0 ≤ a n) {X K z s D : ℝ} (hX : 0 ≤ X)
    (hdim : Nat.IsLinearSieveDensity P g K) (hz : 2 ≤ z)
    (hpz : ∀ p ∈ P.primeFactors, (p : ℝ) < z) (hs : 10 ≤ s) (hD : z ^ s = D) :
    X * (1 - Real.exp (9 - s) * K ^ 10) * (∏ p ∈ P.primeFactors, (1 - g p)) -
      ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ D),
        |(∑ n ∈ Finset.Icc 1 N with d ∣ n, a n) - g d * X| ≤
      (Finset.Icc 1 N).siftedSum a (Nat.gcd · P) := by
  rw [Nat.isLinearSieveDensity_def] at hdim
  simpa using betaSieve_lower_le_siftedSum_Icc hP ha hX hdim hz hpz (by linarith) hD

/-- Super-exponential Fundamental Lemma on intervals under `Nat.IsLinearSieveDensity`. -/
theorem exists_abs_siftedSum_Icc_sub_le_rpow_of_isLinearSieveDensity {K : ℝ} (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : ℕ), Squarefree P → ∀ (a g : ℕ → ℝ) (N : ℕ),
      (∀ n ∈ Finset.Icc 1 N, 0 ≤ a n) → ∀ (X z : ℝ), 0 ≤ X → 2 ≤ z →
        Nat.IsLinearSieveDensity P g K → (∀ p ∈ P.primeFactors, (p : ℝ) ≤ z) → ∀ u : ℝ, 1 ≤ u →
          |(Finset.Icc 1 N).siftedSum a (Nat.gcd · P) - X * ∏ p ∈ P.primeFactors, (1 - g p)| ≤
            C * u ^ (-u / 2) * X * (∏ p ∈ P.primeFactors, (1 - g p)) +
              ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ z ^ u),
                |(∑ n ∈ Finset.Icc 1 N with d ∣ n, a n) - g d * X| := by
  simpa only [Nat.isLinearSieveDensity_def] using
    exists_abs_siftedSum_Icc_sub_le_rpow zero_lt_one hK

end Finset

namespace BoundingSieve

/-- Fundamental Lemma upper bound on `BoundingSieve` ($s \ge 10$). -/
theorem siftedSum_le_linearSieve_fundamental (bs : BoundingSieve) (hX : 0 ≤ bs.totalMass)
    {K z s D : ℝ} (hdim : Nat.IsLinearSieveDensity bs.prodPrimes bs.nu K) (hz : 2 ≤ z)
    (hpz : ∀ p ∈ bs.prodPrimes.primeFactors, (p : ℝ) < z) (hs : 10 ≤ s) (hD : z ^ s = D) :
    bs.siftedSum ≤ bs.totalMass * (1 + Real.exp (9 - s) * K ^ 10) *
        (∏ p ∈ bs.prodPrimes.primeFactors, (1 - bs.nu p)) +
      ∑ d ∈ bs.prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D), |bs.rem d| := by
  rw [Nat.isLinearSieveDensity_def] at hdim
  simpa using siftedSum_le_betaSieve_upper bs hX hdim hz hpz (by linarith) hD

/-- Fundamental Lemma lower bound on `BoundingSieve` ($s \ge 10$). -/
theorem linearSieve_fundamental_lower_le_siftedSum (bs : BoundingSieve) (hX : 0 ≤ bs.totalMass)
    {K z s D : ℝ} (hdim : Nat.IsLinearSieveDensity bs.prodPrimes bs.nu K) (hz : 2 ≤ z)
    (hpz : ∀ p ∈ bs.prodPrimes.primeFactors, (p : ℝ) < z) (hs : 10 ≤ s) (hD : z ^ s = D) :
    bs.totalMass * (1 - Real.exp (9 - s) * K ^ 10) *
      (∏ p ∈ bs.prodPrimes.primeFactors, (1 - bs.nu p)) -
      ∑ d ∈ bs.prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D), |bs.rem d| ≤
        bs.siftedSum := by
  rw [Nat.isLinearSieveDensity_def] at hdim
  simpa using betaSieve_lower_le_siftedSum bs hX hdim hz hpz (by linarith) hD

/-- Super-exponential Fundamental Lemma on `BoundingSieve` under `Nat.IsLinearSieveDensity`. -/
theorem exists_abs_siftedSum_sub_le_rpow_of_isLinearSieveDensity {K : ℝ} (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (bs : BoundingSieve), 0 ≤ bs.totalMass → ∀ z : ℝ, 2 ≤ z →
      Nat.IsLinearSieveDensity bs.prodPrimes bs.nu K →
      (∀ p ∈ bs.prodPrimes.primeFactors, (p : ℝ) < z) → ∀ u : ℝ, 1 ≤ u →
        |bs.siftedSum - bs.totalMass * ∏ p ∈ bs.prodPrimes.primeFactors, (1 - bs.nu p)| ≤
          C * u ^ (-u / 2) * bs.totalMass * (∏ p ∈ bs.prodPrimes.primeFactors, (1 - bs.nu p)) +
            ∑ d ∈ bs.prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ z ^ u), |bs.rem d| := by
  obtain ⟨C, hC, h⟩ := exists_abs_siftedSum_sub_le_rpow zero_lt_one hK
  exact ⟨C, hC, fun bs hX z hz hdim hpz u hu ↦
    h bs hX z hz (Nat.isLinearSieveDensity_def bs.prodPrimes bs.nu K ▸ hdim)
      (fun p hp ↦ (hpz p hp).le) u hu⟩

end BoundingSieve

namespace Nat

private lemma primeFactors_primorialLt (z : ℝ) : (primorialLt z).primeFactors = primesLt z :=
  primorialLt_eq_prod_primesLt z ▸ Nat.primeFactors_prod fun _ hp ↦ (mem_primesLt.mp hp).1

private lemma primesLt_primorialLt_empty_of_le_two {z : ℝ} (hz : z ≤ 2) :
    (primorialLt z).primeFactors = ∅ := by
  rw [primeFactors_primorialLt, Finset.eq_empty_iff_forall_notMem]; intro p hp
  exact absurd (Nat.cast_le.mpr (mem_primesLt.mp hp).1.two_le)
    (not_le.mpr ((mem_primesLt.mp hp).2.trans_le hz))

private lemma primorialLt_reduction_of_two_lt {z : ℝ} (hz : 2 < z) :
    let y : ℝ := (⌈z⌉₊ : ℝ) - 1
    2 ≤ y ∧ y < z ∧ Real.log z ≤ 2 * Real.log y ∧ Real.log z - Real.log y ≤ 1 / Real.log y ∧
      (primorialLt z).primeFactors = (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime := by
  intro y
  have hy2 : 2 ≤ y := by
    have : (3 : ℝ) ≤ ⌈z⌉₊ := Nat.cast_le.mpr (Nat.lt_ceil.mpr (by norm_num; linarith))
    dsimp [y]; linarith
  have hy_lt : y < z := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ z)]
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  have hlogz_2y : Real.log z ≤ 2 * Real.log y := by
    have h1 := (Real.log_le_log (by linarith) (by linarith [Nat.le_ceil z] : z ≤ 2 * y)).trans_eq
      (Real.log_mul two_ne_zero (by linarith))
    linarith [Real.log_le_log zero_lt_two hy2]
  have hdiff : Real.log z - Real.log y ≤ 1 / Real.log y := by
    rw [← Real.log_div (by linarith) (by linarith)]
    exact ((Real.log_le_sub_one_of_pos (_root_.div_pos (by linarith) (by linarith))).trans_eq
      (by field_simp : z / y - 1 = (z - y) / y)).trans ((div_le_div_of_nonneg_right
      (by dsimp [y]; linarith [Nat.le_ceil z]) (by linarith)).trans (one_div_le_one_div_of_le hlogy
      ((Real.log_le_sub_one_of_pos (by linarith : 0 < y)).trans (by linarith))))
  have hfl : ⌊y⌋₊ = ⌈z⌉₊ - 1 := by
    rw [show y = ((⌈z⌉₊ - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub (Nat.one_le_ceil_iff.mpr (by linarith)), Nat.cast_one], Nat.floor_natCast]
  refine ⟨hy2, hy_lt, hlogz_2y, hdiff, ?_⟩; rw [primeFactors_primorialLt]; ext p
  simp only [mem_primesLt, Finset.mem_filter, Finset.mem_Icc, hfl]
  exact ⟨fun ⟨hp, hpz⟩ ↦ ⟨⟨hp.one_le, Nat.le_sub_one_of_lt (Nat.lt_ceil.mpr hpz)⟩, hp⟩,
    fun ⟨⟨_, hp_le⟩, hp⟩ ↦ ⟨hp, Nat.lt_ceil.mp (by omega)⟩⟩

/-- Quantitative Mertens third theorem on `Nat.primorialLt z` ($z \ge 2$). -/
theorem exists_abs_prod_primeFactors_primorialLt_mul_log_sub_le :
    ∃ C > 0, ∀ z : ℝ, 2 ≤ z →
      |(∏ p ∈ (primorialLt z).primeFactors, (1 - 1 / (p : ℝ))) * Real.log z -
          Real.exp (-Real.eulerMascheroniConstant)| ≤ C / Real.log z := by
  obtain ⟨C₀, _, hM⟩ := EulerProduct.exists_abs_prod_prime_one_sub_one_div_mul_log_sub_le
  let E := Real.exp (-Real.eulerMascheroniConstant)
  refine ⟨max (2 * C₀ + 2) ((|Real.log 2 - E| + 1) * Real.log 2),
    lt_max_of_lt_left (by positivity), fun z hz ↦ ?_⟩
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  rcases eq_or_lt_of_le hz with rfl | hz2
  · rw [primesLt_primorialLt_empty_of_le_two le_rfl, Finset.prod_empty, one_mul, le_div_iff₀ hlogz]
    exact (by nlinarith [hlogz] : |Real.log 2 - E| * Real.log 2 ≤ _).trans (le_max_right _ _)
  obtain ⟨hy2, hy_lt_z, hlogz_2y, hdiff_log, hpf⟩ := primorialLt_reduction_of_two_lt hz2
  set y : ℝ := (⌈z⌉₊ : ℝ) - 1; have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  set Q : ℝ := ∏ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ))
  have hQ0 : ∀ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, (0 : ℝ) ≤ 1 - 1 / (p : ℝ) := fun p hp ↦
    sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos)).mpr
      (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le))
  have hQ1 : Q ≤ 1 := Finset.prod_le_one₀ hQ0 fun _ _ ↦ sub_le_self _ (by positivity)
  have hdn := sub_nonneg.mpr (Real.log_le_log (by linarith) hy_lt_z.le)
  have h2 : |Q * (Real.log z - Real.log y)| ≤ 1 / Real.log y := by
    rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg hQ0), abs_of_nonneg hdn]
    exact (mul_le_of_le_one_left hdn hQ1).trans hdiff_log
  have htri : |Q * Real.log z - E| ≤ (C₀ + 1) / Real.log y := by
    rw [show Q * Real.log z - E = (Q * Real.log y - E) + Q * (Real.log z - Real.log y) by ring]
    linarith [abs_add_le (Q * Real.log y - E) (Q * (Real.log z - Real.log y)), hM y hy2,
      show C₀ / Real.log y + 1 / Real.log y = (C₀ + 1) / Real.log y by ring]
  have hinv : (C₀ + 1) / Real.log y ≤ (2 * C₀ + 2) / Real.log z := by
    rw [div_le_div_iff₀ hlogy hlogz]; nlinarith [hlogz_2y]
  rw [hpf]; exact htri.trans (hinv.trans (div_le_div_of_nonneg_right (le_max_left _ _) hlogz.le))

/-- Quantitative reciprocal Mertens third theorem on `Nat.primorialLt z` ($z \ge 2$). -/
theorem exists_abs_prod_primeFactors_primorialLt_inv_div_log_sub_le :
    ∃ C > 0, ∀ z : ℝ, 2 ≤ z →
      |(∏ p ∈ (primorialLt z).primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) / Real.log z -
          Real.exp Real.eulerMascheroniConstant| ≤ C / Real.log z := by
  obtain ⟨C₀, _, hM⟩ := EulerProduct.exists_abs_prod_prime_div_sub_one_div_log_sub_le
  let E := Real.exp Real.eulerMascheroniConstant; have hE : 0 < E := Real.exp_pos _
  refine ⟨max (2 * C₀ + E / Real.log 2) ((|(Real.log 2)⁻¹ - E| + 1) * Real.log 2),
    lt_max_of_lt_left (by positivity), fun z hz ↦ ?_⟩
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  rcases eq_or_lt_of_le hz with rfl | hz2
  · rw [primesLt_primorialLt_empty_of_le_two le_rfl, Finset.prod_empty, one_div, le_div_iff₀ hlogz]
    exact (by nlinarith [hlogz] : |(Real.log 2)⁻¹ - E| * Real.log 2 ≤ _).trans (le_max_right _ _)
  obtain ⟨hy2, hy_lt_z, hlogz_2y, hdiff_log, hpf⟩ := primorialLt_reduction_of_two_lt hz2
  set y : ℝ := (⌈z⌉₊ : ℝ) - 1; have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  set P : ℝ := ∏ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, ((p : ℝ) / ((p : ℝ) - 1))
  have h1 : |(P / Real.log y - E) * (Real.log y / Real.log z)| ≤ 2 * C₀ / Real.log z := by
    rw [abs_mul, abs_of_nonneg (div_nonneg hlogy.le hlogz.le)]
    refine (mul_le_of_le_one_right (abs_nonneg _) ((div_le_one hlogz).mpr
      (Real.log_le_log (by linarith) hy_lt_z.le))).trans ((hM y hy2).trans ?_)
    rw [div_le_div_iff₀ hlogy hlogz]; nlinarith [hlogz_2y]
  have h2 : |E * ((Real.log z - Real.log y) / Real.log z)| ≤ (E / Real.log 2) / Real.log z := by
    rw [abs_mul, abs_of_pos hE, abs_of_nonneg (div_nonneg
      (sub_nonneg.mpr (Real.log_le_log (by linarith) hy_lt_z.le)) hlogz.le), mul_div_assoc']
    refine div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hdiff_log.trans ?_) hE.le) hlogz.le
    simpa [one_div] using one_div_le_one_div_of_le (Real.log_pos one_lt_two)
      (Real.log_le_log zero_lt_two hy2)
  rw [hpf, show P / Real.log z - E = (P / Real.log y - E) * (Real.log y / Real.log z) -
    E * ((Real.log z - Real.log y) / Real.log z) by field_simp [hlogy.ne', hlogz.ne']; ring]
  have hadd := div_le_div_of_nonneg_right (le_max_left (2 * C₀ + E / Real.log 2)
    ((|(Real.log 2)⁻¹ - E| + 1) * Real.log 2)) hlogz.le
  linarith [abs_sub ((P / Real.log y - E) * (Real.log y / Real.log z))
    (E * ((Real.log z - Real.log y) / Real.log z)), show 2 * C₀ / Real.log z +
    (E / Real.log 2) / Real.log z = (2 * C₀ + E / Real.log 2) / Real.log z by ring]

/-- Limit form of Mertens's third theorem on `Nat.primorialLt z`. -/
theorem tendsto_prod_primeFactors_primorialLt_mul_log :
    Tendsto (fun z : ℝ ↦ (∏ p ∈ (primorialLt z).primeFactors, (1 - 1 / (p : ℝ))) * Real.log z)
      atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
  obtain ⟨C, _, hbd⟩ := exists_abs_prod_primeFactors_primorialLt_mul_log_sub_le
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using (tendsto_const_nhds (x := C)).div_atTop Real.tendsto_log_atTop)
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with z hz
  simpa [Real.norm_eq_abs] using hbd z hz

/-- Universal Rosser–Iwaniec density witness for $g(d) = 1 / d$ on `Nat.primorialLt z'`. -/
theorem exists_isRosserIwaniecDensity_primorialLt_inv :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ z' : ℝ,
      IsRosserIwaniecDensity (primorialLt z') (fun d ↦ if d = 0 then 0 else 1 / (d : ℝ)) L := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_prod_primeFactors_primorialLt_inv_div_log_sub_le
  let E := Real.exp Real.eulerMascheroniConstant; have hE : 0 < E := Real.exp_pos _
  let W₀ := Real.exp (2 * C / E + 1)
  let L := max 1 (max ((E + C / Real.log 2) * (Real.log W₀) ^ 2) (4 * C / E))
  have hL1 : 1 ≤ L := le_max_left _ _
  refine ⟨L, hL1, fun z' ↦ isRosserIwaniecDensity_iff.mpr ⟨hL1, ⟨by simp, fun {a b} _ _ _ ↦ ?_⟩,
    fun p hp ↦ ?_, fun w z hw hwz ↦ ?_⟩⟩
  · by_cases ha0 : a = 0; · simp [ha0]
    by_cases hb0 : b = 0; · simp [hb0]
    simp only [mul_eq_zero, ha0, hb0, or_self, ↓reduceIte, Nat.cast_mul]; ring
  · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    simp only [(Nat.prime_of_mem_primeFactors hp).ne_zero, ↓reduceIte]
    exact ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩
  · have hlogw : 0 < Real.log w := Real.log_pos (by linarith)
    have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
    let f : ℕ → ℝ := fun p ↦ (p : ℝ) / ((p : ℝ) - 1)
    let S := (primorialLt z').primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ) ∧ (p : ℝ) < z)
    have hsub : S ⊆ (primorialLt z).primeFactors := fun p hp ↦ by
      rw [Finset.mem_filter] at hp; rw [primeFactors_primorialLt, mem_primesLt]
      exact ⟨Nat.prime_of_mem_primeFactors hp.1, hp.2.2⟩
    have hf1 : ∀ p ∈ (primorialLt z).primeFactors, 1 ≤ f p := fun p hp ↦ by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      rw [one_le_div (by linarith)]; linarith
    have hPz : ∏ p ∈ (primorialLt z).primeFactors, f p ≤ (E + C / Real.log z) * Real.log z := by
      have h := (abs_le.mp (hbd z (hw.trans hwz))).2
      rwa [sub_le_iff_le_add', div_le_iff₀ hlogz] at h
    rw [show (∏ p ∈ S, (1 - if p = 0 then 0 else 1 / (p : ℝ))⁻¹) = ∏ p ∈ S, f p from
      Finset.prod_congr rfl fun p hp ↦ by
        have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
        simp only [f, hpr.ne_zero, ↓reduceIte]; field_simp]
    by_cases hw_small : w < W₀
    · have hEC : E + C / Real.log z ≤ E + C / Real.log 2 := by
        linarith [div_le_div_of_nonneg_left hC.le (Real.log_pos one_lt_two)
          (Real.log_le_log zero_lt_two (hw.trans hwz))]
      have hM1 : (E + C / Real.log 2) * Real.log w ≤ 1 + L / Real.log w := by
        have h1 : (E + C / Real.log 2) * (Real.log w) ^ 2 ≤ L :=
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogw.le
            (Real.log_le_log (by linarith) hw_small.le) 2) (by positivity)).trans
            ((le_max_left _ _).trans (le_max_right _ _))
        linarith [(le_div_iff₀ hlogw).mpr (by nlinarith : (E + C / Real.log 2) * Real.log w *
          Real.log w ≤ L)]
      calc ∏ p ∈ S, f p ≤ ∏ p ∈ (primorialLt z).primeFactors, f p :=
            Finset.prod_le_prod_of_subset_of_one_le₀ hsub
              (fun p hp ↦ zero_le_one.trans (hf1 p (hsub hp))) fun p hp _ ↦ hf1 p hp
        _ ≤ (E + C / Real.log 2) * Real.log z := hPz.trans (mul_le_mul_of_nonneg_right hEC hlogz.le)
        _ = (Real.log z / Real.log w) * ((E + C / Real.log 2) * Real.log w) := by
            field_simp [hlogw.ne']
        _ ≤ (Real.log z / Real.log w) * (1 + L / Real.log w) :=
            mul_le_mul_of_nonneg_left hM1 (div_nonneg hlogz.le hlogw.le)
    · push Not at hw_small
      have hCw : C / Real.log w ≤ E / 2 := by
        have hlw : 2 * C / E + 1 ≤ Real.log w :=
          (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hw_small)
        rw [div_le_iff₀ hlogw]; have h1 : 2 * C / E ≤ Real.log w := by linarith
        rw [div_le_iff₀ hE] at h1; linarith
      have hdisj : Disjoint S (primorialLt w).primeFactors :=
        Finset.disjoint_left.mpr fun p h1 h2 ↦ by
          rw [primeFactors_primorialLt, mem_primesLt] at h2
          linarith [(Finset.mem_filter.mp h1).2.1]
      have hunion : S ∪ (primorialLt w).primeFactors ⊆ (primorialLt z).primeFactors :=
        Finset.union_subset hsub fun p hp ↦ by
          rw [primeFactors_primorialLt, mem_primesLt] at hp ⊢; exact ⟨hp.1, hp.2.trans_le hwz⟩
      have hmul : (∏ p ∈ S, f p) * (∏ p ∈ (primorialLt w).primeFactors, f p) ≤
          ∏ p ∈ (primorialLt z).primeFactors, f p := by
        rw [← Finset.prod_union hdisj]
        exact Finset.prod_le_prod_of_subset_of_one_le₀ hunion
          (fun p hp ↦ zero_le_one.trans (hf1 p (hunion hp))) fun p hp _ ↦ hf1 p hp
      have hPw : (E - C / Real.log w) * Real.log w ≤ ∏ p ∈ (primorialLt w).primeFactors, f p := by
        have h := (abs_le.mp (hbd w hw)).1; rw [← le_div_iff₀ hlogw]; linarith
      have hEsub : 0 < E - C / Real.log w := by linarith
      have hprod_div : ∏ p ∈ S, f p ≤
          (Real.log z / Real.log w) * ((E + C / Real.log z) / (E - C / Real.log w)) := by
        rw [show (Real.log z / Real.log w) * ((E + C / Real.log z) / (E - C / Real.log w)) =
          ((E + C / Real.log z) * Real.log z) / ((E - C / Real.log w) * Real.log w) by
          field_simp [hlogw.ne', hEsub.ne'], le_div_iff₀ (mul_pos hEsub hlogw)]
        exact (mul_le_mul_of_nonneg_left hPw (Finset.prod_nonneg fun p hp ↦
          zero_le_one.trans (hf1 p (hsub hp)))).trans (hmul.trans hPz)
      have hratio : (E + C / Real.log z) / (E - C / Real.log w) ≤ 1 + L / Real.log w := by
        have hCz := div_le_div_of_nonneg_left hC.le hlogw (Real.log_le_log (by linarith) hwz)
        have h4C : 4 * C / E ≤ L := (le_max_right _ _).trans (le_max_right _ _)
        have h2CE : 2 * C ≤ L * (E / 2) := by rw [div_le_iff₀ hE] at h4C; linarith
        have h1 : 2 * (C / Real.log w) ≤ (L / Real.log w) * (E - C / Real.log w) := by
          have : 2 * (C / Real.log w) ≤ (L / Real.log w) * (E / 2) :=
            (by ring : 2 * (C / Real.log w) = 2 * C / Real.log w).trans_le
              ((div_le_div_of_nonneg_right h2CE hlogw.le).trans_eq (by ring))
          nlinarith [show (0 : ℝ) ≤ L / Real.log w by positivity]
        rw [div_le_iff₀ hEsub]; linarith
      exact hprod_div.trans (mul_le_mul_of_nonneg_left hratio (div_nonneg hlogz.le hlogw.le))

end Nat
