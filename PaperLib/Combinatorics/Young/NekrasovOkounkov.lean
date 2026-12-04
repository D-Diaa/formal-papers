module

public import PaperLib.Combinatorics.Enumerative.Partition
public import PaperLib.NumberTheory.QSeries.QPochhammerSeries
public import Mathlib.RingTheory.Binomial
public import TauCeti.Combinatorics.Young.HookLength.Basic

import PaperLib.Combinatorics.Young.DysonMacdonald
import TauCeti.Algebra.Module.Rat

/-!
# Generalized Euler Products and the Nekrasov--Okounkov Hook-Length Identity

Over any commutative binomial ring $R$, generalized binomial coefficients define arbitrary-exponent
Euler factors $(1 - X^k)^w \in R\llbracket X \rrbracket$ (`PowerSeries.oneSubXPowBinom`) and
their convergent infinite product $\prod_{k = 1}^\infty (1 - X^k)^w$
(`PowerSeries.eulerPowerSeries`). Specializing $w$ to nonnegative integers recovers powers of
Euler's pentagonal series $(X; X)_\infty^m$, while $w = -1$ recovers the integer partition
generating series $\sum_{n = 0}^\infty p(n) X^n$.

Interpolating Dyson's $t$-core hook-product identity (`YoungDiagram.dyson_core_coeff_eq`) across
all positive squares $z = t^2$ in the binomial polynomial ring $\mathbb{Q}[Z]$ and specializing to
any field $K$ of characteristic zero yields the Nekrasov--Okounkov hook-length formula under
standard Lean axioms:
$$\sum_{n = 0}^\infty \left( \sum_{\lambda \vdash n}
  \prod_{h \in \mathcal{H}(\lambda)} \left(1 - \frac{z}{h^2}\right) \right) X^n
  = \prod_{k = 1}^\infty (1 - X^k)^{z - 1}.$$

## Main declarations

- `PowerSeries.oneSubXPowBinom`, `PowerSeries.eulerPowerSeries`,
  `PowerSeries.hasProd_eulerPowerSeries`: binomial Euler factors $(1 - X^k)^w$, the generalized
  Euler power series $E(w; X) = \prod_{k = 1}^\infty (1 - X^k)^w$, finite-cutoff stabilization,
  functoriality under ring homomorphisms, and infinite-product convergence in the coefficientwise
  topology.
- `PowerSeries.oneSubXPowBinom_zero`, `PowerSeries.oneSubXPowBinom_natCast`,
  `PowerSeries.oneSubXPowBinom_neg_one`, `PowerSeries.eulerPowerSeries_zero`,
  `PowerSeries.eulerPowerSeries_natCast`,
  `PowerSeries.eulerPowerSeries_natCast_eq_pentagonalSeries_pow`,
  `PowerSeries.eulerPowerSeries_neg_one`: specializations at $w = 0$, $w = m \in \mathbb{N}$, and
  $w = -1$.
- `YoungDiagram.hookMultiset`, `Nat.Partition.hookMultiset`: hook-length multisets of Young
  diagrams and integer partitions.
- `YoungDiagram.nekrasov_okounkov_coeff`, `YoungDiagram.nekrasov_okounkov`,
  `Nat.Partition.nekrasov_okounkov`, `Nat.Partition.nekrasov_okounkov_zero`,
  `Nat.Partition.nekrasov_okounkov_one`, `Nat.Partition.nekrasov_okounkov_four_coeff_three`: the
  Nekrasov--Okounkov hook-length identity over any characteristic-zero field together with the
  specializations at $z = 0, 1, 4$.
-/

public section

open scoped BigOperators PowerSeries PowerSeries.WithPiTopology

namespace PowerSeries

section EulerPowerSeries

variable {R : Type*} [CommRing R] [BinomialRing R]

/-- The **binomial Euler factor** $E_k(w; X) \in R\llbracket X \rrbracket$ representing
$(1 - X^k)^w$, with $n$-th coefficient $(-1)^{n/k} \binom{w}{n/k}$ when $k \ne 0$ and $k \mid n$,
and $0$ otherwise. -/
noncomputable def oneSubXPowBinom (k : ℕ) (w : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    if k ≠ 0 ∧ k ∣ n then (-1 : R) ^ (n / k) * Ring.choose w (n / k) else 0

/-- Definitional formula for `PowerSeries.oneSubXPowBinom`. -/
theorem oneSubXPowBinom_def (k : ℕ) (w : R) :
    oneSubXPowBinom k w =
      PowerSeries.mk fun n ↦
        if k ≠ 0 ∧ k ∣ n then (-1 : R) ^ (n / k) * Ring.choose w (n / k) else 0 := by
  rfl

/-- Coefficient formula for `PowerSeries.oneSubXPowBinom`. -/
theorem coeff_oneSubXPowBinom (k : ℕ) (w : R) (n : ℕ) :
    coeff n (oneSubXPowBinom k w) =
      if k ≠ 0 ∧ k ∣ n then (-1 : R) ^ (n / k) * Ring.choose w (n / k) else 0 := by
  rw [oneSubXPowBinom_def, coeff_mk]

/-- For $1 \le k$, the constant coefficient of `PowerSeries.oneSubXPowBinom k w` equals $1$. -/
theorem constantCoeff_oneSubXPowBinom {k : ℕ} (hk : 1 ≤ k) (w : R) :
    constantCoeff (oneSubXPowBinom k w) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_oneSubXPowBinom,
    ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨Nat.ne_of_gt hk, dvd_zero k⟩),
    Nat.zero_div, pow_zero, Ring.choose_zero_right, one_mul]

/-- For $1 \le k$, $X^k$ divides `oneSubXPowBinom k w - 1` in $R\llbracket X \rrbracket$. -/
theorem X_pow_dvd_oneSubXPowBinom_sub_one {k : ℕ} (hk : 1 ≤ k) (w : R) :
    X ^ k ∣ oneSubXPowBinom k w - 1 := by
  rw [X_pow_dvd_iff]
  intro m hm
  rw [map_sub, coeff_oneSubXPowBinom, coeff_one]
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp [Nat.ne_of_gt hk]
  · have hndvd : ¬ k ∣ m := Nat.not_dvd_of_pos_of_lt hm0 hm
    simp [hndvd, hm0.ne']

/-- Ring homomorphisms between binomial commutative rings commute with
`PowerSeries.oneSubXPowBinom`. -/
theorem map_oneSubXPowBinom {S : Type*} [CommRing S] [BinomialRing S] (φ : R →+* S)
    (k : ℕ) (w : R) :
    PowerSeries.map φ (oneSubXPowBinom k w) = oneSubXPowBinom k (φ w) := by
  ext n
  rw [coeff_map, coeff_oneSubXPowBinom, coeff_oneSubXPowBinom]
  split_ifs with h
  · rw [map_mul, map_pow, map_neg, map_one, Ring.map_choose]
  · rw [map_zero]

/-- The **generalized Euler power series** $E(w; X) = \prod_{k = 1}^\infty (1 - X^k)^w \in
R\llbracket X \rrbracket$, defined coefficientwise by
$[X^n] E(w; X) := [X^n] \prod_{k = 1}^n E_k(w; X)$. -/
noncomputable def eulerPowerSeries (w : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ PowerSeries.coeff n (∏ k ∈ Finset.Icc 1 n, oneSubXPowBinom k w)

/-- Definitional formula for `PowerSeries.eulerPowerSeries`. -/
theorem eulerPowerSeries_def (w : R) :
    eulerPowerSeries w =
      PowerSeries.mk fun n ↦ PowerSeries.coeff n (∏ k ∈ Finset.Icc 1 n, oneSubXPowBinom k w) := by
  rfl

/-- Finite-cutoff stabilization: for $n \le M$, the $n$-th coefficient of
`PowerSeries.eulerPowerSeries w` agrees with that of $\prod_{k = 1}^M E_k(w; X)$. -/
theorem coeff_eulerPowerSeries_eq_of_le (w : R) {n M : ℕ} (hM : n ≤ M) :
    coeff n (eulerPowerSeries w) = coeff n (∏ k ∈ Finset.Icc 1 M, oneSubXPowBinom k w) := by
  rw [eulerPowerSeries_def, coeff_mk]
  symm
  refine coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (Finset.Icc_subset_Icc_right hM) ?_
  intro k hk
  rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hk
  have hk1 : 1 ≤ k := hk.1.1
  have hkn : n + 1 ≤ k := by omega
  exact (pow_dvd_pow (X : R⟦X⟧) hkn).trans (X_pow_dvd_oneSubXPowBinom_sub_one hk1 w)

/-- For $n \le M$, $X^{n + 1}$ divides `eulerPowerSeries w - ∏ k ∈ Finset.Icc 1 M,
oneSubXPowBinom k w`. -/
theorem X_pow_dvd_eulerPowerSeries_sub (w : R) {n M : ℕ} (hM : n ≤ M) :
    X ^ (n + 1) ∣ eulerPowerSeries w - ∏ k ∈ Finset.Icc 1 M, oneSubXPowBinom k w := by
  rw [X_pow_dvd_iff]
  intro m hm
  rw [map_sub, coeff_eulerPowerSeries_eq_of_le w (by omega : m ≤ M), sub_self]

/-- The constant coefficient of `PowerSeries.eulerPowerSeries w` equals $1$. -/
@[simp]
theorem constantCoeff_eulerPowerSeries (w : R) :
    constantCoeff (eulerPowerSeries w) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_eulerPowerSeries_eq_of_le w le_rfl]
  simp

/-- Ring homomorphisms between binomial commutative rings commute with
`PowerSeries.eulerPowerSeries`. -/
theorem map_eulerPowerSeries {S : Type*} [CommRing S] [BinomialRing S] (φ : R →+* S) (w : R) :
    PowerSeries.map φ (eulerPowerSeries w) = eulerPowerSeries (φ w) := by
  ext n
  rw [coeff_map, coeff_eulerPowerSeries_eq_of_le w le_rfl,
    coeff_eulerPowerSeries_eq_of_le (φ w) le_rfl, ← coeff_map, map_prod]
  simp_rw [map_oneSubXPowBinom]

/-- Infinite-product convergence: $\prod_{k = 0}^\infty E_{k + 1}(w; X)$ converges to
`PowerSeries.eulerPowerSeries w` in the coefficientwise topology on $R\llbracket X \rrbracket$. -/
theorem hasProd_eulerPowerSeries [TopologicalSpace R] (w : R) :
    HasProd (fun k : ℕ ↦ oneSubXPowBinom (k + 1) w) (eulerPowerSeries w) := by
  have hp := PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one
    (g := fun k : ℕ ↦ oneSubXPowBinom (k + 1) w) Finset.range fun n i hi ↦ by
      rw [Finset.mem_range, not_lt] at hi
      exact (pow_dvd_pow (X : R⟦X⟧) (Nat.succ_le_succ hi)).trans
        (X_pow_dvd_oneSubXPowBinom_sub_one (Nat.succ_pos i) w)
  have heq : mk (fun n ↦ coeff n (∏ i ∈ Finset.range n, oneSubXPowBinom (i + 1) w)) =
      eulerPowerSeries w := by
    ext n
    rw [coeff_mk, coeff_eulerPowerSeries_eq_of_le w le_rfl]
    congr 1
    refine Finset.prod_bij (fun i _ ↦ i + 1)
      (fun i hi ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
        by have := Finset.mem_Icc.mp hk; omega⟩)
      (fun _ _ ↦ rfl)
  rwa [heq] at hp

/-- At $w = 0$, the binomial Euler factor `PowerSeries.oneSubXPowBinom k 0` equals $1$ for
$1 \le k$. -/
theorem oneSubXPowBinom_zero {k : ℕ} (hk : 1 ≤ k) :
    oneSubXPowBinom k (0 : R) = 1 := by
  ext n
  rw [coeff_oneSubXPowBinom, coeff_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.ne_of_gt hk]
  · rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hn.ne')]
    split_ifs with h
    · have hnk : 0 < n / k := Nat.div_pos (Nat.le_of_dvd hn h.2) hk
      rw [Ring.choose_zero_pos R hnk, mul_zero]
    · rfl

private theorem one_sub_X_pow_mul_oneSubXPowBinom {k : ℕ} (hk : 1 ≤ k) (w : R) :
    (1 - X ^ k) * oneSubXPowBinom k w = oneSubXPowBinom k (w + 1) := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul']
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk
  by_cases hkn : k ≤ n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkn h), coeff_oneSubXPowBinom,
      coeff_oneSubXPowBinom, coeff_oneSubXPowBinom]
    by_cases hd : k ∣ n
    · have hdk : k ∣ n - k := Nat.dvd_sub hd (dvd_refl k)
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hk0, hd⟩)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hk0, hdk⟩)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hk0, hd⟩))]
      have hdiv : n / k = (n - k) / k + 1 := by
        rw [Nat.div_eq_sub_div hk hkn, add_comm]
      rw [hdiv, pow_succ, Ring.choose_succ_succ]
      ring
    · have hnd : ¬ k ∣ n - k := fun hdk ↦ hd (by
        have hsum : k ∣ (n - k) + k := dvd_add hdk (dvd_refl k)
        rwa [Nat.sub_add_cancel hkn] at hsum)
      simp [hd, hnd]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkn), sub_zero,
      coeff_oneSubXPowBinom, coeff_oneSubXPowBinom]
    by_cases hd : k ∣ n
    · have hn0 : n = 0 := by
        rcases hd with ⟨r, rfl⟩
        rcases r with _ | r
        · simp
        · exfalso; exact hkn (Nat.le_mul_of_pos_right k (Nat.succ_pos r))
      subst hn0
      simp [hk0]
    · simp [hd]

/-- For $1 \le k$ and $m \in \mathbb{N}$, `PowerSeries.oneSubXPowBinom k (m : R)` equals
$(1 - X^k)^m$. -/
theorem oneSubXPowBinom_natCast {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    oneSubXPowBinom k (m : R) = (1 - X ^ k) ^ m := by
  induction m with
  | zero =>
    rw [Nat.cast_zero, pow_zero, oneSubXPowBinom_zero hk]
  | succ m ih =>
    rw [Nat.cast_succ, ← one_sub_X_pow_mul_oneSubXPowBinom hk (m : R), ih, pow_succ']

/-- For $1 \le k$, $(1 - X^k) \cdot E_k(-1; X) = 1$ in $R\llbracket X \rrbracket$. -/
theorem oneSubXPowBinom_neg_one {k : ℕ} (hk : 1 ≤ k) :
    (1 - X ^ k) * oneSubXPowBinom k (-1 : R) = 1 := by
  rw [one_sub_X_pow_mul_oneSubXPowBinom hk, neg_add_cancel, oneSubXPowBinom_zero hk]

/-- At $w = 0$, the generalized Euler power series `PowerSeries.eulerPowerSeries 0` equals $1$. -/
@[simp]
theorem eulerPowerSeries_zero : eulerPowerSeries (0 : R) = 1 := by
  ext n
  rw [coeff_eulerPowerSeries_eq_of_le (0 : R) le_rfl]
  have hprod : ∏ k ∈ Finset.Icc 1 n, oneSubXPowBinom k (0 : R) = 1 :=
    Finset.prod_eq_one fun k hk ↦ oneSubXPowBinom_zero (Finset.mem_Icc.mp hk).1
  rw [hprod]

/-- For $m \in \mathbb{N}$, `PowerSeries.eulerPowerSeries (m : R)` equals $(X; X)_\infty^m$. -/
theorem eulerPowerSeries_natCast (m : ℕ) :
    eulerPowerSeries (m : R) = qPochhammerInfSeries (X : R⟦X⟧) 1 ^ m := by
  ext n
  rw [coeff_eulerPowerSeries_eq_of_le (m : R) (Nat.le_succ n)]
  have hprod : ∏ k ∈ Finset.Icc 1 (n + 1), oneSubXPowBinom k (m : R) =
      QAnalogue.qPochhammer (X : R⟦X⟧) (X ^ 1) (n + 1) ^ m := by
    rw [Finset.prod_congr rfl fun k hk ↦ oneSubXPowBinom_natCast (Finset.mem_Icc.mp hk).1 m,
      Finset.prod_pow, QAnalogue.qPochhammer_def]
    congr 1
    symm
    refine Finset.prod_bij (fun i _ ↦ i + 1)
      (fun i hi ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
        by have := Finset.mem_Icc.mp hk; omega⟩)
      (fun i _ ↦ by rw [pow_one, ← pow_succ'])
  rw [hprod]
  have hdvd : (X : R⟦X⟧) ^ (n + 1) ∣
      qPochhammerInfSeries (X : R⟦X⟧) 1 ^ m -
        QAnalogue.qPochhammer (X : R⟦X⟧) (X ^ 1) (n + 1) ^ m :=
    (X_pow_dvd_qPochhammerInfSeries_sub (X : R⟦X⟧) 1 (by decide) (Nat.lt_succ_self n)).trans
      (sub_dvd_pow_sub_pow _ _ m)
  have hz := (X_pow_dvd_iff.mp hdvd) n (Nat.lt_succ_self n)
  rw [map_sub, sub_eq_zero] at hz
  exact hz.symm

private theorem pentagonalSeries_eq_qPochhammerInfSeries (S : Type*) [CommRing S] :
    pentagonalSeries S = qPochhammerInfSeries (X : S⟦X⟧) 1 := by
  let _ : TopologicalSpace S := ⊥
  have _ : DiscreteTopology S := ⟨rfl⟩
  let _ : TopologicalSpace S⟦X⟧ := PowerSeries.WithPiTopology.instTopologicalSpace S
  have h1 := PowerSeries.WithPiTopology.hasProd_one_sub_X_pow S
  have h2 : HasProd (fun k : ℕ ↦ 1 - (X : S⟦X⟧) ^ (k + 1))
      (qPochhammerInfSeries (X : S⟦X⟧) 1) := by
    simpa [pow_one, ← pow_succ'] using
      hasProd_qPochhammerInfSeries (R := S) (X : S⟦X⟧) 1 (by decide)
  ext n
  exact tendsto_nhds_unique
    ((PowerSeries.WithPiTopology.continuous_coeff S n).continuousAt.tendsto.comp h1)
    ((PowerSeries.WithPiTopology.continuous_coeff S n).continuousAt.tendsto.comp h2)

/-- For $m \in \mathbb{N}$, `PowerSeries.eulerPowerSeries (m : R)` equals the $m$-th power of
Euler's pentagonal series `PowerSeries.pentagonalSeries R`. -/
theorem eulerPowerSeries_natCast_eq_pentagonalSeries_pow (m : ℕ) :
    eulerPowerSeries (m : R) = pentagonalSeries R ^ m := by
  rw [eulerPowerSeries_natCast, pentagonalSeries_eq_qPochhammerInfSeries]

/-- At $w = -1$, `PowerSeries.eulerPowerSeries (-1 : R)` equals the partition generating series
`Nat.Partition.partitionSeries R`. -/
theorem eulerPowerSeries_neg_one :
    eulerPowerSeries (-1 : R) = Nat.Partition.partitionSeries R := by
  have hmul : pentagonalSeries R * eulerPowerSeries (-1 : R) = 1 := by
    ext n
    have h1 : (X : R⟦X⟧) ^ (n + 1) ∣
        pentagonalSeries R - ∏ k ∈ Finset.Icc 1 (n + 1), oneSubXPowBinom k (1 : R) := by
      have hp1 : pentagonalSeries R = eulerPowerSeries (1 : R) := by
        simpa using (eulerPowerSeries_natCast_eq_pentagonalSeries_pow (R := R) 1).symm
      rw [hp1]
      exact X_pow_dvd_eulerPowerSeries_sub (1 : R) (Nat.le_succ n)
    have h2 : (X : R⟦X⟧) ^ (n + 1) ∣
        eulerPowerSeries (-1 : R) - ∏ k ∈ Finset.Icc 1 (n + 1), oneSubXPowBinom k (-1 : R) :=
      X_pow_dvd_eulerPowerSeries_sub (-1 : R) (Nat.le_succ n)
    have hprod1 : (∏ k ∈ Finset.Icc 1 (n + 1), oneSubXPowBinom k (1 : R)) *
        (∏ k ∈ Finset.Icc 1 (n + 1), oneSubXPowBinom k (-1 : R)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hfactor1 : oneSubXPowBinom k (1 : R) = 1 - X ^ k := by
        simpa using oneSubXPowBinom_natCast (R := R) hk1 1
      rw [hfactor1, oneSubXPowBinom_neg_one hk1]
    set A := ∏ k ∈ Finset.Icc 1 (n + 1), oneSubXPowBinom k (1 : R)
    set B := ∏ k ∈ Finset.Icc 1 (n + 1), oneSubXPowBinom k (-1 : R)
    have hdvd : (X : R⟦X⟧) ^ (n + 1) ∣
        pentagonalSeries R * eulerPowerSeries (-1 : R) - 1 := by
      rw [← hprod1, show pentagonalSeries R * eulerPowerSeries (-1 : R) - A * B =
        (pentagonalSeries R - A) * eulerPowerSeries (-1 : R) +
          A * (eulerPowerSeries (-1 : R) - B) by ring]
      exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)
    have hz := (X_pow_dvd_iff.mp hdvd) n (Nat.lt_succ_self n)
    rwa [map_sub, sub_eq_zero] at hz
  calc eulerPowerSeries (-1 : R)
      = (Nat.Partition.partitionSeries R * pentagonalSeries R) * eulerPowerSeries (-1 : R) := by
        rw [Nat.Partition.partitionSeries_mul_pentagonalSeries, one_mul]
    _ = Nat.Partition.partitionSeries R * (pentagonalSeries R * eulerPowerSeries (-1 : R)) := by
        rw [mul_assoc]
    _ = Nat.Partition.partitionSeries R := by rw [hmul, mul_one]

end EulerPowerSeries

end PowerSeries

/-! ### Hook-length multisets -/

namespace YoungDiagram

/-- The **hook-length multiset** $\mathcal{H}(\mu)$ of a Young diagram `μ`, obtained by mapping
`YoungDiagram.hookLength` over `μ.cells.val`. -/
def hookMultiset (μ : YoungDiagram) : Multiset ℕ :=
  μ.cells.val.map μ.hookLength

/-- Definitional formula for `YoungDiagram.hookMultiset`. -/
theorem hookMultiset_def (μ : YoungDiagram) :
    μ.hookMultiset = μ.cells.val.map μ.hookLength := by
  rfl

/-- Product of `f` over `μ.hookMultiset` equals the `Finset` product over `μ.cells`. -/
theorem prod_hookMultiset {M : Type*} [CommMonoid M] (μ : YoungDiagram) (f : ℕ → M) :
    (μ.hookMultiset.map f).prod = ∏ c ∈ μ.cells, f (μ.hookLength c) := by
  rw [hookMultiset_def, Multiset.map_map, Finset.prod_eq_multiset_prod]
  rfl

end YoungDiagram

namespace Nat.Partition

/-- The **hook-length multiset** $\mathcal{H}(p)$ of an integer partition `p`, defined as
`(YoungDiagram.ofPartition p).hookMultiset`. -/
def hookMultiset {n : ℕ} (p : n.Partition) : Multiset ℕ :=
  (YoungDiagram.ofPartition p).hookMultiset

/-- Definitional formula for `Nat.Partition.hookMultiset`. -/
theorem hookMultiset_def {n : ℕ} (p : n.Partition) :
    p.hookMultiset = (YoungDiagram.ofPartition p).hookMultiset := by
  rfl

end Nat.Partition

/-! ### The Nekrasov--Okounkov hook-length identity -/

namespace YoungDiagram

/-- **Nekrasov--Okounkov hook-length identity (coefficient form)**: for any characteristic-zero
field `K`, any $z \in K$, and every $n \in \mathbb{N}$, the $X^n$ coefficient of
`PowerSeries.eulerPowerSeries (z - 1)` equals
$\sum_{\lambda \vdash n} \prod_{c \in \mu(\lambda)} (1 - z / h_{\mu(\lambda)}(c)^2)$. -/
theorem nekrasov_okounkov_coeff {K : Type*} [Field K] [CharZero K] (z : K) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.eulerPowerSeries (z - 1)) =
      ∑ p : n.Partition, ∏ c ∈ (YoungDiagram.ofPartition p).cells,
        (1 - z / ((YoungDiagram.ofPartition p).hookLength c : K) ^ 2) := by
  let _ : Module ℚ≥0 (Polynomial ℚ) := TauCeti.moduleNNRat
  let P : Polynomial ℚ := ∑ p : n.Partition, ∏ c ∈ (ofPartition p).cells,
    (1 - Polynomial.C (((ofPartition p).hookLength c : ℚ) ^ 2)⁻¹ * Polynomial.X)
  let Q : Polynomial ℚ :=
    PowerSeries.coeff n (PowerSeries.eulerPowerSeries (Polynomial.X - 1 : Polynomial ℚ))
  have heval_eq : ∀ t : ℕ, 1 ≤ t → P.eval ((t : ℚ) ^ 2) = Q.eval ((t : ℚ) ^ 2) := by
    intro t ht
    let ev : Polynomial ℚ →+* ℚ := Polynomial.evalRingHom ((t : ℚ) ^ 2)
    have hP : P.eval ((t : ℚ) ^ 2) = ∑ p : n.Partition, ∏ c ∈ (ofPartition p).cells,
        (1 - (t : ℚ) ^ 2 / ((ofPartition p).hookLength c : ℚ) ^ 2) := by
      change ev P = _
      simp only [P, ev, map_sum, map_prod, map_sub, map_one, map_mul, Polynomial.coe_evalRingHom,
        Polynomial.eval_C, Polynomial.eval_X]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.prod_congr rfl fun c _ ↦ ?_
      rw [div_eq_mul_inv, mul_comm]
    have hev_arg : ev (Polynomial.X - 1) = ((t ^ 2 - 1 : ℕ) : ℚ) := by
      simp only [ev, Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_one]
      have ht2 : 1 ≤ t ^ 2 := Nat.one_le_pow 2 t ht
      rw [Nat.cast_sub ht2, Nat.cast_pow, Nat.cast_one]
    have hQ : Q.eval ((t : ℚ) ^ 2) =
        PowerSeries.coeff n (PowerSeries.pentagonalSeries ℚ ^ (t ^ 2 - 1)) := by
      change ev Q = _
      rw [show Q = PowerSeries.coeff n (PowerSeries.eulerPowerSeries (Polynomial.X - 1)) from rfl,
        ← PowerSeries.coeff_map, PowerSeries.map_eulerPowerSeries, hev_arg,
        PowerSeries.eulerPowerSeries_natCast_eq_pentagonalSeries_pow]
    rw [hP, hQ, dyson_core_coeff_eq ht n]
  have hPQ : P = Q := by
    refine Polynomial.eq_of_infinite_eval_eq P Q ?_
    have hinj : Function.Injective (fun t : ℕ ↦ ((t + 1 : ℕ) : ℚ) ^ 2) := by
      intro t₁ t₂ h
      have h1 : (0 : ℚ) ≤ ((t₁ + 1 : ℕ) : ℚ) := Nat.cast_nonneg _
      have h2 : (0 : ℚ) ≤ ((t₂ + 1 : ℕ) : ℚ) := Nat.cast_nonneg _
      have heq : ((t₁ + 1 : ℕ) : ℚ) = ((t₂ + 1 : ℕ) : ℚ) := (sq_eq_sq₀ h1 h2).mp h
      exact Nat.succ_injective (Nat.cast_injective heq)
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro x ⟨t, rfl⟩
    exact heval_eq (t + 1) (Nat.succ_pos t)
  let φ : Polynomial ℚ →+* K := (Polynomial.aeval (R := ℚ) z).toRingHom
  have hφQ : φ Q = PowerSeries.coeff n (PowerSeries.eulerPowerSeries (z - 1)) := by
    change φ (PowerSeries.coeff n (PowerSeries.eulerPowerSeries (Polynomial.X - 1))) = _
    rw [← PowerSeries.coeff_map, PowerSeries.map_eulerPowerSeries]
    simp [φ]
  have hφP : φ P = ∑ p : n.Partition, ∏ c ∈ (ofPartition p).cells,
      (1 - z / ((ofPartition p).hookLength c : K) ^ 2) := by
    change Polynomial.aeval z P = _
    simp only [P, map_sum, map_prod, map_sub, map_one, map_mul, Polynomial.aeval_C,
      Polynomial.aeval_X, map_inv₀, map_pow, map_natCast]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.prod_congr rfl fun c _ ↦ ?_
    rw [div_eq_mul_inv, mul_comm]
  rw [← hφQ, ← hPQ, hφP]

/-- **Nekrasov--Okounkov hook-length identity (power-series form, `YoungDiagram`)**: over any
characteristic-zero field `K` and for any $z \in K$,
$\sum_{n = 0}^\infty \bigl(\sum_{p \vdash n} \prod_{c \in \mu(p)} (1 - z / h(c)^2)\bigr) X^n =
E(z - 1; X)$. -/
theorem nekrasov_okounkov {K : Type*} [Field K] [CharZero K] (z : K) :
    PowerSeries.mk (fun n ↦ ∑ p : n.Partition, ∏ c ∈ (YoungDiagram.ofPartition p).cells,
        (1 - z / ((YoungDiagram.ofPartition p).hookLength c : K) ^ 2)) =
      PowerSeries.eulerPowerSeries (z - 1) := by
  ext n
  rw [PowerSeries.coeff_mk, nekrasov_okounkov_coeff]

end YoungDiagram

namespace Nat.Partition

/-- **Nekrasov--Okounkov hook-length identity (power-series form, `Nat.Partition`)**: over any
characteristic-zero field `K` and for any $z \in K$,
$\sum_{n = 0}^\infty \bigl(\sum_{p \vdash n} \prod_{h \in \mathcal{H}(p)}
(1 - z / h^2)\bigr) X^n = E(z - 1; X)$. -/
theorem nekrasov_okounkov {K : Type*} [Field K] [CharZero K] (z : K) :
    PowerSeries.mk (fun n ↦ ∑ p : n.Partition,
        (p.hookMultiset.map fun h : ℕ ↦ 1 - z / (h : K) ^ 2).prod) =
      PowerSeries.eulerPowerSeries (z - 1) := by
  rw [← YoungDiagram.nekrasov_okounkov z]
  ext n
  simp [Nat.Partition.hookMultiset_def, YoungDiagram.prod_hookMultiset]

/-- Specialization of `Nat.Partition.nekrasov_okounkov` at $z = 0$, recovering the partition
generating series `Nat.Partition.partitionSeries K`. -/
theorem nekrasov_okounkov_zero {K : Type*} [Field K] [CharZero K] :
    PowerSeries.mk (fun n ↦ ∑ p : n.Partition,
        (p.hookMultiset.map fun h : ℕ ↦ 1 - (0 : K) / (h : K) ^ 2).prod) =
      Nat.Partition.partitionSeries K := by
  rw [nekrasov_okounkov (0 : K), zero_sub, PowerSeries.eulerPowerSeries_neg_one]

/-- Specialization of `Nat.Partition.nekrasov_okounkov` at $z = 1$, evaluating to $1$. -/
theorem nekrasov_okounkov_one {K : Type*} [Field K] [CharZero K] :
    PowerSeries.mk (fun n ↦ ∑ p : n.Partition,
        (p.hookMultiset.map fun h : ℕ ↦ 1 - (1 : K) / (h : K) ^ 2).prod) = 1 := by
  rw [nekrasov_okounkov (1 : K), sub_self, PowerSeries.eulerPowerSeries_zero]

/-- Specialization of `Nat.Partition.nekrasov_okounkov` at $z = 4$ and degree $n = 3$: the $X^3$
coefficient equals $5$. -/
theorem nekrasov_okounkov_four_coeff_three {K : Type*} [Field K] [CharZero K] :
    PowerSeries.coeff 3 (PowerSeries.mk (fun n ↦ ∑ p : n.Partition,
        (p.hookMultiset.map fun h : ℕ ↦ 1 - (4 : K) / (h : K) ^ 2).prod)) = 5 := by
  rw [nekrasov_okounkov (4 : K), show (4 : K) - 1 = ((3 : ℕ) : K) by norm_num,
    PowerSeries.eulerPowerSeries_natCast_eq_pentagonalSeries_pow,
    YoungDiagram.dyson_coeff_two_three]

end Nat.Partition

end
