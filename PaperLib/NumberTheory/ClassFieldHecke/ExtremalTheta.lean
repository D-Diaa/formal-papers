module

public import PaperLib.Combinatorics.Enumerative.Partition
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.NumberTheory.Divisors
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Formal Theta Series and Purely Algebraic Jacobi Triple Product

Under standard Lean axioms, formal power series foundations for theta and partition generating
series:
1. Substitution (`svSubPow`), sign-flip (`svNegX`), and formal `q`-series (`svPhiSeries`,
   `svPartSeries`, `svTheta4Series`, `svTheta3Series`, `svTriSeries`, `svTheta2Pow4`,
   `svE2Series`, `svE2Level2`, `svSoddSeries`).
2. Purely algebraic polynomial proof of the Jacobi triple product in `ℤ[q][z]`.
3. Specializations to `θ_4`, `θ_3`, Gauss's triangular series, and Euler's product identity
   `φ(X) φ(X^4) φ(-X) = φ(X^2)^3`.
-/

@[expose] public section

open scoped Finset PowerSeries

namespace TauCeti

/-! ### 3. Formal Power Series Operators and Purely Algebraic Jacobi Triple Product -/

/-- Substitution $f(X) \mapsto f(X^k)$ on $\mathbb{Z}\llbracket X \rrbracket$ ($k \ge 1$). -/
noncomputable def svSubPow (k : ℕ) (f : ℤ⟦X⟧) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ if k ∣ n then f.coeff (n / k) else 0

@[simp] theorem coeff_svSubPow (k : ℕ) (f : ℤ⟦X⟧) (n : ℕ) :
    (svSubPow k f).coeff n = if k ∣ n then f.coeff (n / k) else 0 :=
  PowerSeries.coeff_mk n _

theorem svSubPow_one (k : ℕ) (hk : 1 ≤ k) : svSubPow k (1 : ℤ⟦X⟧) = 1 := by
  ext n; simp only [coeff_svSubPow, PowerSeries.coeff_one]
  by_cases hn : n = 0
  · subst hn; simp
  · split_ifs with hd hq
    · exfalso; obtain ⟨q, rfl⟩ := hd
      have hq0 : q = 0 := by simpa [Nat.mul_div_cancel_left _ (by omega : 0 < k)] using hq
      exact hn (by simp [hq0])
    · rfl
    · rfl

theorem svSubPow_add (k : ℕ) (f g : ℤ⟦X⟧) :
    svSubPow k (f + g) = svSubPow k f + svSubPow k g := by
  ext n; simp only [coeff_svSubPow, map_add]; split_ifs <;> simp

theorem svSubPow_sub (k : ℕ) (f g : ℤ⟦X⟧) :
    svSubPow k (f - g) = svSubPow k f - svSubPow k g := by
  ext n; simp only [coeff_svSubPow, map_sub]; split_ifs <;> simp

theorem svSubPow_mul {k : ℕ} (hk : 1 ≤ k) (f g : ℤ⟦X⟧) :
    svSubPow k (f * g) = svSubPow k f * svSubPow k g := by
  ext n
  rw [coeff_svSubPow, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  by_cases hd : k ∣ n
  · simp only [hd, ↓reduceIte, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    obtain ⟨m, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left m (by omega : 0 < k)]
    refine Finset.sum_of_injOn (fun i ↦ k * i)
      (fun a _ b _ h ↦ Nat.eq_of_mul_eq_mul_left (by omega) h)
      (fun i hi ↦ ?_) (fun j hj hnot ↦ ?_) (fun i hi ↦ ?_)
    · simp only [Finset.mem_coe, Finset.mem_range] at hi ⊢
      have : k * i ≤ k * m := Nat.mul_le_mul_left k (by omega)
      omega
    · simp only [Finset.mem_range] at hj
      have hnd : ¬ k ∣ j := by
        rintro ⟨q, rfl⟩
        have hqm : q ≤ m := Nat.le_of_mul_le_mul_left (by omega : k * q ≤ k * m) (by omega)
        exact hnot ⟨q, by simp only [Finset.mem_coe, Finset.mem_range]; omega, rfl⟩
      simp only [coeff_svSubPow, hnd, ↓reduceIte, zero_mul]
    · simp only [Finset.mem_range] at hi
      have hsub : k * m - k * i = k * (m - i) := (Nat.mul_sub_left_distrib k m i).symm
      have hi_dvd : k ∣ k * i := ⟨i, rfl⟩
      have hmi_dvd : k ∣ k * (m - i) := ⟨m - i, rfl⟩
      simp only [hsub, coeff_svSubPow, hi_dvd, hmi_dvd, ↓reduceIte,
        Nat.mul_div_cancel_left i (by omega : 0 < k),
        Nat.mul_div_cancel_left (m - i) (by omega : 0 < k)]
  · simp only [hd, ↓reduceIte, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    symm
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    by_cases h1 : k ∣ j
    · have h2 : ¬ k ∣ (n - j) := by
        intro h2; exact hd (by
          have : n = j + (n - j) := (Nat.add_sub_cancel' (by omega)).symm
          rw [this]; exact dvd_add h1 h2)
      simp only [coeff_svSubPow, h2, ↓reduceIte, mul_zero]
    · simp only [coeff_svSubPow, h1, ↓reduceIte, zero_mul]

theorem svSubPow_pow {k : ℕ} (hk : 1 ≤ k) (f : ℤ⟦X⟧) (m : ℕ) :
    svSubPow k (f ^ m) = (svSubPow k f) ^ m := by
  induction m with
  | zero => simp [svSubPow_one k hk]
  | succ m ih => rw [pow_succ, pow_succ, svSubPow_mul hk, ih]

theorem svSubPow_X_pow {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    svSubPow k ((PowerSeries.X : ℤ⟦X⟧) ^ m) = (PowerSeries.X : ℤ⟦X⟧) ^ (k * m) := by
  ext n; simp only [coeff_svSubPow, PowerSeries.coeff_X_pow]
  by_cases h1 : k ∣ n
  · simp only [h1, ↓reduceIte]
    obtain ⟨q, rfl⟩ := h1
    rw [Nat.mul_div_cancel_left q (by omega : 0 < k)]
    by_cases hq : q = m
    · subst hq; simp
    · have hneq : k * q ≠ k * m := fun h ↦ hq (Nat.eq_of_mul_eq_mul_left (by omega) h)
      simp [hq, hneq]
  · simp only [h1, ↓reduceIte]
    have hneq : n ≠ k * m := fun h ↦ h1 ⟨m, h⟩
    simp [hneq]

theorem svSubPow_prod {k : ℕ} (hk : 1 ≤ k) {ι : Type*} (s : Finset ι)
    (g : ι → ℤ⟦X⟧) :
    svSubPow k (∏ i ∈ s, g i) = ∏ i ∈ s, svSubPow k (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [svSubPow_one k hk]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, svSubPow_mul hk, ih]

/-- Sign-flip automorphism $f(X) \mapsto f(-X)$ on $\mathbb{Z}\llbracket X \rrbracket$. -/
noncomputable def svNegX (f : ℤ⟦X⟧) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (-1 : ℤ) ^ n * f.coeff n

@[simp] theorem coeff_svNegX (f : ℤ⟦X⟧) (n : ℕ) :
    (svNegX f).coeff n = (-1 : ℤ) ^ n * f.coeff n :=
  PowerSeries.coeff_mk n _

@[simp] theorem svNegX_one : svNegX (1 : ℤ⟦X⟧) = 1 := by
  ext n; simp [PowerSeries.coeff_one]; split_ifs with h <;> simp [h]

theorem svNegX_add (f g : ℤ⟦X⟧) : svNegX (f + g) = svNegX f + svNegX g := by
  ext n; simp [mul_add]

theorem svNegX_sub (f g : ℤ⟦X⟧) : svNegX (f - g) = svNegX f - svNegX g := by
  ext n; simp [mul_sub]

theorem svNegX_mul (f g : ℤ⟦X⟧) : svNegX (f * g) = svNegX f * svNegX g := by
  ext n
  rw [coeff_svNegX, PowerSeries.coeff_mul, PowerSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  rw [coeff_svNegX, coeff_svNegX, ← hp, pow_add]; ring

theorem svNegX_pow (f : ℤ⟦X⟧) (m : ℕ) : svNegX (f ^ m) = (svNegX f) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_succ, svNegX_mul, ih]

theorem svNegX_X_pow (m : ℕ) :
    svNegX ((PowerSeries.X : ℤ⟦X⟧) ^ m) =
      PowerSeries.C ((-1 : ℤ) ^ m) * PowerSeries.X ^ m := by
  ext n
  simp only [coeff_svNegX, PowerSeries.coeff_X_pow, PowerSeries.coeff_C_mul]
  split_ifs with h
  · subst h; simp
  · simp

@[simp] theorem svNegX_svNegX (f : ℤ⟦X⟧) : svNegX (svNegX f) = f := by
  ext n
  rw [coeff_svNegX, coeff_svNegX, ← mul_assoc, ← mul_pow,
    neg_one_mul, neg_neg, one_pow, one_mul]

theorem svNegX_svSubPow_even {k : ℕ} (hk : Even k) (f : ℤ⟦X⟧) :
    svNegX (svSubPow k f) = svSubPow k f := by
  ext n; simp only [coeff_svNegX, coeff_svSubPow]
  split_ifs with hd
  · obtain ⟨q, rfl⟩ := hd
    obtain ⟨r, rfl⟩ := hk
    have hev : Even ((r + r) * q) := ⟨r * q, by ring⟩
    rw [hev.neg_one_pow, one_mul]
  · simp

theorem svNegX_prod {ι : Type*} (s : Finset ι) (g : ι → ℤ⟦X⟧) :
    svNegX (∏ i ∈ s, g i) = ∏ i ∈ s, svNegX (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, svNegX_mul, ih]

/-- Euler's pentagonal series $\varphi(X) = \prod_{n \ge 1} (1 - X^n)$. -/
noncomputable def svPhiSeries : ℤ⟦X⟧ := PowerSeries.pentagonalSeries ℤ

/-- Partition generating series $P(X) = \sum_{n \ge 0} p(n) X^n$. -/
noncomputable def svPartSeries : ℤ⟦X⟧ := Nat.Partition.partitionSeries ℤ

theorem svPartSeries_def : svPartSeries = Nat.Partition.partitionSeries ℤ := rfl

theorem svPhiSeries_mul_svPartSeries : svPhiSeries * svPartSeries = 1 :=
  Nat.Partition.pentagonalSeries_mul_partitionSeries ℤ

theorem svPartSeries_mul_svPhiSeries : svPartSeries * svPhiSeries = 1 :=
  Nat.Partition.partitionSeries_mul_pentagonalSeries ℤ

/-- Formal theta series $\theta_4(X) = \sum_{j \in \mathbb{Z}} (-1)^j X^{j^2}$. -/
noncomputable def svTheta4Series : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦
    if Nat.sqrt n * Nat.sqrt n = n then (if n = 0 then 1 else 2 * (-1 : ℤ) ^ Nat.sqrt n) else 0

theorem coeff_svTheta4Series (n : ℕ) :
    svTheta4Series.coeff n =
      if Nat.sqrt n * Nat.sqrt n = n then (if n = 0 then 1 else 2 * (-1 : ℤ) ^ Nat.sqrt n)
      else 0 :=
  PowerSeries.coeff_mk n _

/-- Formal theta series $\theta_3(X) = \theta_4(-X) = \sum_{j \in \mathbb{Z}} X^{j^2}$. -/
noncomputable def svTheta3Series : ℤ⟦X⟧ := svNegX svTheta4Series

theorem svTheta3Series_def : svTheta3Series = svNegX svTheta4Series := rfl

/-- Gauss's triangular number series $\sum_{a \ge 0} X^{a(a+1)/2}$. -/
noncomputable def svTriSeries : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦
    ∑ a ∈ Finset.range (n + 1), if a * (a + 1) / 2 = n then (1 : ℤ) else 0

theorem coeff_svTriSeries (n : ℕ) :
    svTriSeries.coeff n =
      ∑ a ∈ Finset.range (n + 1), if a * (a + 1) / 2 = n then (1 : ℤ) else 0 :=
  PowerSeries.coeff_mk n _

/-- Formal $\theta_2(X)^4 = 16 \sum_{n \text{ odd}} \sigma_1(n) X^n$. -/
noncomputable def svTheta2Pow4 : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ if n % 2 = 1 then 16 * ∑ d ∈ n.divisors, (d : ℤ) else 0

theorem coeff_svTheta2Pow4 (n : ℕ) :
    svTheta2Pow4.coeff n = if n % 2 = 1 then 16 * ∑ d ∈ n.divisors, (d : ℤ) else 0 :=
  PowerSeries.coeff_mk n _

/-- Formal Eisenstein series $E_2(X) = 1 - 24 \sum_{n \ge 1} \sigma_1(n) X^n$. -/
noncomputable def svE2Series : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ if n = 0 then 1 else -24 * ∑ d ∈ n.divisors, (d : ℤ)

theorem coeff_svE2Series (n : ℕ) :
    svE2Series.coeff n = if n = 0 then 1 else -24 * ∑ d ∈ n.divisors, (d : ℤ) :=
  PowerSeries.coeff_mk n _

/-- Formal weight-$2$ level-$2$ Eisenstein series
$E_2^{(2)}(X) = 1 + 24 \sum_{n \ge 1} \sigma_1^{\mathrm{odd}}(n) X^n$. -/
noncomputable def svE2Level2 : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦
    if n = 0 then 1 else 24 * ∑ d ∈ n.divisors.filter (fun d ↦ d % 2 = 1), (d : ℤ)

theorem coeff_svE2Level2 (n : ℕ) :
    svE2Level2.coeff n =
      if n = 0 then 1 else 24 * ∑ d ∈ n.divisors.filter (fun d ↦ d % 2 = 1), (d : ℤ) :=
  PowerSeries.coeff_mk n _

/-- Formal odd Lambert series $S_{\mathrm{odd}}(X) = \sum_{r \ge 1} X^{2r+1} / (1 - X^{2r+1})^2$. -/
noncomputable def svSoddSeries : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦
    ∑ d ∈ n.divisors.filter (fun d ↦ 3 ≤ d ∧ d % 2 = 1), ((n / d : ℕ) : ℤ)

theorem coeff_svSoddSeries (n : ℕ) :
    svSoddSeries.coeff n =
      ∑ d ∈ n.divisors.filter (fun d ↦ 3 ≤ d ∧ d % 2 = 1), ((n / d : ℕ) : ℤ) :=
  PowerSeries.coeff_mk n _

/-- Helper: coefficients of `svPhiSeries` agree with finite products `∏_{j < N} (1 - X^{j+1})`. -/
theorem coeff_svPhiSeries_eq_prod {n N : ℕ} (hN : n ≤ N) :
    svPhiSeries.coeff n =
      (∏ j ∈ Finset.range N, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (j + 1))).coeff n := by
  have hev := PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq ℤ n
  rw [Filter.eventually_atTop] at hev
  obtain ⟨s, hs⟩ := hev
  have hM : ∃ M : ℕ, N ≤ M ∧ s ⊆ Finset.range M := by
    refine ⟨max N (s.sup id + 1), le_max_left _ _, fun x hx ↦ ?_⟩
    rw [Finset.mem_range]
    have hle : x ≤ s.sup id := Finset.le_sup (f := id) hx
    omega
  obtain ⟨M, hNM, hsM⟩ := hM
  rw [svPhiSeries, ← hs (Finset.range M) hsM]
  symm
  clear hs hsM s
  induction M, hNM using Nat.le_induction with
  | base => rfl
  | succ M hNM ih =>
    rw [ih, Finset.prod_range_succ, mul_sub, mul_one, map_sub]
    have hzero : ((∏ j ∈ Finset.range M, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (j + 1))) *
        (PowerSeries.X : ℤ⟦X⟧) ^ (M + 1)).coeff n = 0 := by
      rw [PowerSeries.coeff_mul_X_pow']
      have hnot : ¬ M + 1 ≤ n := by omega
      simp [hnot]
    rw [hzero, sub_zero]

/-! #### Purely Algebraic Proof of the Jacobi Triple Product -/

private noncomputable def jtpPoly (N : ℕ) : Polynomial (Polynomial ℤ) :=
  ∏ j ∈ Finset.range N,
    (1 + Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ (j + 1)) * Polynomial.X) *
      (Polynomial.X + Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ j))

private noncomputable def jtpQProd (r : ℕ) : Polynomial ℤ :=
  ∏ j ∈ Finset.range r, (1 - (Polynomial.X : Polynomial ℤ) ^ (j + 1))

private def jtpTri (N m : ℕ) : ℕ :=
  (((m : ℤ) - (N : ℤ)) * ((m : ℤ) - (N : ℤ) + 1) / 2).toNat

private theorem two_mul_jtpTri (N m : ℕ) :
    2 * (jtpTri N m : ℤ) = ((m : ℤ) - (N : ℤ)) * ((m : ℤ) - (N : ℤ) + 1) := by
  set k : ℤ := (m : ℤ) - (N : ℤ)
  have hnonneg : 0 ≤ k * (k + 1) := by
    rcases le_or_gt 0 k with hk | hk
    · positivity
    · have : k + 1 ≤ 0 := by omega
      nlinarith
  have heven : 2 ∣ k * (k + 1) := Int.even_mul_succ_self k |>.two_dvd
  have hdiv0 : 0 ≤ k * (k + 1) / 2 := Int.ediv_nonneg hnonneg (by norm_num)
  rw [jtpTri, Int.toNat_of_nonneg hdiv0]
  exact Int.mul_ediv_cancel' heven

private theorem jtpTri_step {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    jtpTri N m + (N - 1) = jtpTri N (m - 1) + (m - 1) := by
  have h1 := two_mul_jtpTri N m
  have h2 := two_mul_jtpTri N (m - 1)
  have hm' : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
  have hN' : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
  rw [hm'] at h2
  zify
  rw [hm', hN']
  linarith

private theorem jtpTri_two_mul (N : ℕ) : jtpTri N (2 * N) = N * (N + 1) / 2 := by
  have h := two_mul_jtpTri N (2 * N)
  have hev : 2 ∣ N * (N + 1) := Nat.even_mul_succ_self N |>.two_dvd
  have h2 : 2 * (N * (N + 1) / 2) = N * (N + 1) := Nat.mul_div_cancel' hev
  have h2z : (2 : ℤ) * ((N * (N + 1) / 2 : ℕ) : ℤ) = (N : ℤ) * ((N : ℤ) + 1) := by
    exact_mod_cast h2
  have hN2 : ((2 * N : ℕ) : ℤ) = 2 * (N : ℤ) := by push_cast; ring
  rw [hN2] at h
  have heq : (jtpTri N (2 * N) : ℤ) = ((N * (N + 1) / 2 : ℕ) : ℤ) := by linarith
  exact_mod_cast heq

private theorem coeff_comp_C_mul_X {R : Type*} [CommSemiring R]
    (p : Polynomial R) (a : R) (m : ℕ) :
    (p.comp (Polynomial.C a * Polynomial.X)).coeff m = a ^ m * p.coeff m := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp [Polynomial.add_comp, ihp, ihq, mul_add]
  | monomial n c =>
    rw [Polynomial.monomial_comp, mul_pow, ← map_pow, Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.C_mul_monomial, Polynomial.coeff_monomial, Polynomial.coeff_monomial,
      Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; ring
    · simp

private theorem jtpPoly_funcEq {N : ℕ} (hN : 1 ≤ N) :
    (Polynomial.X + Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ (N - 1))) *
        (jtpPoly N).comp (Polynomial.C Polynomial.X * Polynomial.X) =
      Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ (N - 1)) *
        (1 + Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ (N + 1)) * Polynomial.X) *
        jtpPoly N := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  simp only [jtpPoly, Finset.prod_mul_distrib, Polynomial.mul_comp, Polynomial.prod_comp]
  set q : Polynomial ℤ := Polynomial.X
  set A : ℕ → Polynomial (Polynomial ℤ) :=
    fun j ↦ 1 + Polynomial.C (q ^ (j + 1)) * Polynomial.X
  set B : ℕ → Polynomial (Polynomial ℤ) := fun j ↦ Polynomial.X + Polynomial.C (q ^ j)
  have hA : ∀ j, (A j).comp (Polynomial.C q * Polynomial.X) = A (j + 1) := fun j ↦ by
    simp only [A, Polynomial.add_comp, Polynomial.one_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.X_comp]
    rw [← mul_assoc, ← map_mul, ← pow_succ]
  have hB0 : (B 0).comp (Polynomial.C q * Polynomial.X) = A 0 := by
    simp only [B, A, pow_zero, zero_add, pow_one, map_one, Polynomial.add_comp, Polynomial.X_comp,
      Polynomial.one_comp, add_comm]
  have hBs : ∀ j, (B (j + 1)).comp (Polynomial.C q * Polynomial.X) = Polynomial.C q * B j :=
    fun j ↦ by
      dsimp only [B]
      rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, pow_succ', map_mul, mul_add]
  have hP1 : A 0 * ∏ j ∈ Finset.range (M + 1), (A j).comp (Polynomial.C q * Polynomial.X) =
      (∏ j ∈ Finset.range (M + 1), A j) * A (M + 1) := by
    simp_rw [hA]
    rw [mul_comm (A 0), ← Finset.prod_range_succ', Finset.prod_range_succ]
  have hP2 : ∏ j ∈ Finset.range (M + 1), (B j).comp (Polynomial.C q * Polynomial.X) =
      Polynomial.C (q ^ M) * (∏ j ∈ Finset.range M, B j) * A 0 := by
    rw [Finset.prod_range_succ', hB0]
    simp_rw [hBs]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← map_pow]
  rw [hP2]
  have hBfull : (B M) * (∏ j ∈ Finset.range M, B j) = ∏ j ∈ Finset.range (M + 1), B j := by
    rw [Finset.prod_range_succ, mul_comm]
  change B M * ((∏ j ∈ Finset.range (M + 1), (A j).comp (Polynomial.C q * Polynomial.X)) *
      (Polynomial.C (q ^ M) * (∏ j ∈ Finset.range M, B j) * A 0)) =
    Polynomial.C (q ^ M) * A (M + 1) *
      ((∏ j ∈ Finset.range (M + 1), A j) * (∏ j ∈ Finset.range (M + 1), B j))
  calc
    B M * ((∏ j ∈ Finset.range (M + 1), (A j).comp (Polynomial.C q * Polynomial.X)) *
        (Polynomial.C (q ^ M) * (∏ j ∈ Finset.range M, B j) * A 0))
      = Polynomial.C (q ^ M) *
          (A 0 * ∏ j ∈ Finset.range (M + 1), (A j).comp (Polynomial.C q * Polynomial.X)) *
          (B M * ∏ j ∈ Finset.range M, B j) := by ring
    _ = Polynomial.C (q ^ M) * ((∏ j ∈ Finset.range (M + 1), A j) * A (M + 1)) *
          (∏ j ∈ Finset.range (M + 1), B j) := by rw [hP1, hBfull]
    _ = Polynomial.C (q ^ M) * A (M + 1) *
          ((∏ j ∈ Finset.range (M + 1), A j) * (∏ j ∈ Finset.range (M + 1), B j)) := by ring

private theorem jtpPoly_deg_and_top (N : ℕ) :
    (jtpPoly N).natDegree ≤ 2 * N ∧
      (jtpPoly N).coeff (2 * N) = (Polynomial.X : Polynomial ℤ) ^ (N * (N + 1) / 2) := by
  induction N with
  | zero => simp [jtpPoly]
  | succ N ih =>
    rw [jtpPoly, Finset.prod_range_succ]
    set q : Polynomial ℤ := Polynomial.X
    set F : Polynomial (Polynomial ℤ) :=
      (1 + Polynomial.C (q ^ (N + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C (q ^ N))
    change (jtpPoly N * F).natDegree ≤ 2 * (N + 1) ∧
      (jtpPoly N * F).coeff (2 * (N + 1)) = q ^ ((N + 1) * (N + 2) / 2)
    have hF_eq : F = Polynomial.C (q ^ (N + 1)) * Polynomial.X ^ 2 +
        Polynomial.C (1 + q ^ (2 * N + 1)) * Polynomial.X + Polynomial.C (q ^ N) := by
      have h2 : q ^ (N + 1) * q ^ N = q ^ (2 * N + 1) := by rw [← pow_add]; congr 1; omega
      dsimp only [F]
      rw [map_add, map_one, ← h2, map_mul]
      ring
    have hF_deg : F.natDegree ≤ 2 := by
      rw [hF_eq]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans le_rfl
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have hF_c2 : F.coeff 2 = q ^ (N + 1) := by
      rw [hF_eq, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      simp
    have hdeg : (jtpPoly N * F).natDegree ≤ 2 * (N + 1) :=
      (Polynomial.natDegree_mul_le).trans (by omega)
    have hc : (jtpPoly N * F).coeff (2 * (N + 1)) = (jtpPoly N).coeff (2 * N) * F.coeff 2 := by
      rw [show 2 * (N + 1) = 2 * N + 2 from by omega, Polynomial.coeff_mul,
        Finset.sum_eq_single (2 * N, 2)]
      · intro ⟨a, b⟩ hab hne
        rw [Finset.mem_antidiagonal] at hab
        by_cases ha : 2 * N < a
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (ih.1.trans_lt ha), zero_mul]
        · have hb : 2 < b := by
            by_contra hble
            have ha_eq : a = 2 * N := by omega
            have hb_eq : b = 2 := by omega
            exact hne (Prod.ext ha_eq hb_eq)
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hF_deg.trans_lt hb), mul_zero]
      · intro hnot; exfalso; exact hnot (by simp)
    refine ⟨hdeg, ?_⟩
    rw [hc, ih.2, hF_c2, ← pow_add]
    congr 1
    have h1 : 2 * (N * (N + 1) / 2) = N * (N + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self N).two_dvd
    have h2 : 2 * ((N + 1) * (N + 2) / 2) = (N + 1) * (N + 2) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self (N + 1)).two_dvd
    nlinarith

private theorem jtpQProd_mul_coeff_jtpPoly {N : ℕ} (hN : 1 ≤ N) :
    ∀ m ≤ 2 * N,
      jtpQProd m * jtpQProd (2 * N - m) * (jtpPoly N).coeff m =
        (Polynomial.X : Polynomial ℤ) ^ jtpTri N m * jtpQProd (2 * N) := by
  have haux : ∀ d ≤ 2 * N,
      jtpQProd (2 * N - d) * jtpQProd d * (jtpPoly N).coeff (2 * N - d) =
        (Polynomial.X : Polynomial ℤ) ^ jtpTri N (2 * N - d) * jtpQProd (2 * N) := by
    intro d hd
    induction d with
    | zero =>
      simp only [Nat.sub_zero, jtpQProd, Finset.prod_range_zero, mul_one,
        (jtpPoly_deg_and_top N).2, jtpTri_two_mul]
      ring
    | succ d ih =>
      have ih' := ih (by omega)
      set m := 2 * N - d
      have hm1 : 1 ≤ m := by omega
      have hm_sub : 2 * N - (d + 1) = m - 1 := by omega
      rw [hm_sub]
      have hfe := congrArg (fun p ↦ p.coeff m) (jtpPoly_funcEq hN)
      have hL : ((Polynomial.X + Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ (N - 1))) *
          (jtpPoly N).comp (Polynomial.C Polynomial.X * Polynomial.X)).coeff m =
          Polynomial.X ^ (m - 1) * (jtpPoly N).coeff (m - 1) +
          Polynomial.X ^ (N - 1) * (Polynomial.X ^ m * (jtpPoly N).coeff m) := by
        obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, coeff_comp_C_mul_X,
          hm', Polynomial.coeff_X_mul, coeff_comp_C_mul_X, Nat.succ_sub_one]
      have hR : (Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ (N - 1)) *
          (1 + Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ (N + 1)) * Polynomial.X) *
          jtpPoly N).coeff m =
          Polynomial.X ^ (N - 1) * (jtpPoly N).coeff m +
          Polynomial.X ^ (2 * N) * (jtpPoly N).coeff (m - 1) := by
        have hexp : Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ (N - 1)) *
            (1 + Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ (N + 1)) * Polynomial.X) *
            jtpPoly N =
            Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ (N - 1)) * jtpPoly N +
            Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ (2 * N)) *
              (Polynomial.X * jtpPoly N) := by
          have hp : (Polynomial.X : Polynomial ℤ) ^ (N - 1) * Polynomial.X ^ (N + 1) =
              Polynomial.X ^ (2 * N) := by rw [← pow_add]; congr 1; omega
          rw [← hp, map_mul]; ring
        obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        rw [hexp, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
          hm', Polynomial.coeff_X_mul, Nat.succ_sub_one]
      rw [hL, hR] at hfe
      have hrec : (Polynomial.X : Polynomial ℤ) ^ (N - 1) * (1 - Polynomial.X ^ m) *
            (jtpPoly N).coeff m =
          Polynomial.X ^ (m - 1) * (1 - Polynomial.X ^ (d + 1)) * (jtpPoly N).coeff (m - 1) := by
        have hpow : (Polynomial.X : Polynomial ℤ) ^ (2 * N) =
            Polynomial.X ^ (m - 1) * Polynomial.X ^ (d + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow] at hfe
        linear_combination -hfe
      have hPm : jtpQProd m = jtpQProd (m - 1) * (1 - Polynomial.X ^ m) := by
        conv_lhs => rw [show m = (m - 1) + 1 from by omega, jtpQProd, Finset.prod_range_succ]
        simp [jtpQProd, show (m - 1) + 1 = m from by omega]
      have hPd : jtpQProd (d + 1) = jtpQProd d * (1 - Polynomial.X ^ (d + 1)) := by
        rw [jtpQProd, Finset.prod_range_succ]; rfl
      have hstep : (Polynomial.X : Polynomial ℤ) ^ (m - 1) *
            (jtpQProd (m - 1) * jtpQProd (d + 1) * (jtpPoly N).coeff (m - 1)) =
          (Polynomial.X : Polynomial ℤ) ^ (m - 1) *
            (Polynomial.X ^ jtpTri N (m - 1) * jtpQProd (2 * N)) := by
        rw [hPd]
        calc
          Polynomial.X ^ (m - 1) *
              (jtpQProd (m - 1) * (jtpQProd d * (1 - Polynomial.X ^ (d + 1))) *
                (jtpPoly N).coeff (m - 1))
            = jtpQProd (m - 1) * jtpQProd d *
                (Polynomial.X ^ (m - 1) * (1 - Polynomial.X ^ (d + 1)) *
                  (jtpPoly N).coeff (m - 1)) := by ring
          _ = jtpQProd (m - 1) * jtpQProd d *
                (Polynomial.X ^ (N - 1) * (1 - Polynomial.X ^ m) * (jtpPoly N).coeff m) := by
                rw [← hrec]
          _ = Polynomial.X ^ (N - 1) *
                (jtpQProd m * jtpQProd d * (jtpPoly N).coeff m) := by
                rw [hPm]; ring
          _ = Polynomial.X ^ (N - 1) * (Polynomial.X ^ jtpTri N m * jtpQProd (2 * N)) := by
                rw [ih']
          _ = Polynomial.X ^ (jtpTri N m + (N - 1)) * jtpQProd (2 * N) := by
                rw [← mul_assoc, ← pow_add, add_comm]
          _ = Polynomial.X ^ (jtpTri N (m - 1) + (m - 1)) * jtpQProd (2 * N) := by
                rw [jtpTri_step hN hm1]
          _ = Polynomial.X ^ (m - 1) * (Polynomial.X ^ jtpTri N (m - 1) * jtpQProd (2 * N)) := by
                rw [pow_add]; ring
      exact mul_left_cancel₀ (pow_ne_zero (m - 1) Polynomial.X_ne_zero) hstep
  intro m hm
  have h := haux (2 * N - m) (by omega)
  rwa [Nat.sub_sub_self hm] at h

private theorem jtpQProd_eval_zero (r : ℕ) : (jtpQProd r).eval 0 = 1 := by
  rw [jtpQProd, Polynomial.eval_prod]
  exact Finset.prod_eq_one fun j _ ↦ by simp [zero_pow (Nat.succ_ne_zero j)]

private theorem jtpQProd_ne_zero (r : ℕ) : jtpQProd r ≠ 0 := fun h ↦ by
  have := jtpQProd_eval_zero r; rw [h, Polynomial.eval_zero] at this; omega

private theorem jtpQProd_split {a b : ℕ} (h : a ≤ b) :
    jtpQProd b =
      jtpQProd a * ∏ j ∈ Finset.Ico a b, (1 - (Polynomial.X : Polynomial ℤ) ^ (j + 1)) := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [jtpQProd, Finset.prod_range_succ, ← jtpQProd, ih, Finset.prod_Ico_succ_top hab, mul_assoc]

private theorem poly_coeff_mul_of_mod_one {M : ℕ} {p q : Polynomial ℤ}
    (hp : ∀ d ≤ M, p.coeff d = if d = 0 then 1 else 0) {d : ℕ} (hd : d ≤ M) :
    (p * q).coeff d = q.coeff d := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (0, d)]
  · rw [hp 0 (Nat.zero_le M)]; simp
  · intro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    have ha0 : a ≠ 0 := fun h ↦ hne (Prod.ext h (by omega))
    rw [hp a (by omega)]; simp [ha0]
  · intro hnot; exfalso; exact hnot (by simp)

private theorem jtpQProd_Ico_mod_one {M a b : ℕ} (ha : M ≤ a) :
    ∀ d ≤ M,
      (∏ j ∈ Finset.Ico a b, (1 - (Polynomial.X : Polynomial ℤ) ^ (j + 1))).coeff d =
        if d = 0 then 1 else 0 := by
  induction b with
  | zero =>
    intro d _
    simp [Polynomial.coeff_one]
  | succ b ih =>
    by_cases hab : a ≤ b
    · rw [Finset.prod_Ico_succ_top hab]
      intro d hd
      rw [mul_sub, mul_one, Polynomial.coeff_sub, ih d hd]
      have hz : ((∏ j ∈ Finset.Ico a b, (1 - (Polynomial.X : Polynomial ℤ) ^ (j + 1))) *
          Polynomial.X ^ (b + 1)).coeff d = 0 := by
        rw [Polynomial.coeff_mul_X_pow']
        have hnot : ¬ b + 1 ≤ d := by omega
        simp [hnot]
      rw [hz, sub_zero]
    · intro d _
      have heq : Finset.Ico a (b + 1) = ∅ := Finset.Ico_eq_empty (by omega)
      rw [heq, Finset.prod_empty, Polynomial.coeff_one]

private theorem poly_coeff_zero_of_mul_const_one {M : ℕ} {p f : Polynomial ℤ}
    (hp0 : p.coeff 0 = 1) (hpf : ∀ d ≤ M, (p * f).coeff d = 0) :
    ∀ d ≤ M, f.coeff d = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd
    have h0 := hpf d hd
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h0
    rw [Finset.sum_eq_single 0] at h0
    · simpa [hp0] using h0
    · intro i hi hi0
      rw [Finset.mem_range] at hi
      rw [ih (d - i) (by omega) (by omega), mul_zero]
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (Nat.succ_pos d))

private theorem coeff_jtpQProd_mul_coeff_jtpPoly (M : ℕ) :
    let N := 2 * M + 2
    ∀ m ≤ 2 * N, ∀ d ≤ M,
      (jtpQProd N * (jtpPoly N).coeff m).coeff d = if d = jtpTri N m then 1 else 0 := by
  intro N m hm d hd
  have hN1 : 1 ≤ N := by omega
  have hbase := jtpQProd_mul_coeff_jtpPoly hN1 m hm
  rw [jtpQProd_split hm] at hbase
  have hcancel : jtpQProd (2 * N - m) * (jtpPoly N).coeff m =
      (Polynomial.X : Polynomial ℤ) ^ jtpTri N m *
        ∏ j ∈ Finset.Ico m (2 * N), (1 - (Polynomial.X : Polynomial ℤ) ^ (j + 1)) := by
    apply mul_left_cancel₀ (jtpQProd_ne_zero m)
    linear_combination hbase
  by_cases htri : M < jtpTri N m
  · have hzero_f : ∀ r ≤ M, ((jtpPoly N).coeff m).coeff r = 0 := by
      refine poly_coeff_zero_of_mul_const_one (p := jtpQProd (2 * N - m)) ?_ ?_
      · rw [Polynomial.coeff_zero_eq_eval_zero, jtpQProd_eval_zero]
      · intro r hr
        rw [hcancel, mul_comm, Polynomial.coeff_mul_X_pow']
        have hnot : ¬ jtpTri N m ≤ r := by omega
        simp [hnot]
    have hne : d ≠ jtpTri N m := by omega
    simp only [hne, ↓reduceIte]
    rw [Polynomial.coeff_mul]
    exact Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ by
      rw [Finset.mem_antidiagonal] at hab
      rw [hzero_f b (by omega), mul_zero]
  · have htri_le : jtpTri N m ≤ M := by omega
    have h2tri := two_mul_jtpTri N m
    have hm_lo : M ≤ m := by
      by_contra hlt
      have h1 : (N : ℤ) - (m : ℤ) ≥ (M : ℤ) + 3 := by omega
      nlinarith
    have hm_hi : M ≤ 2 * N - m := by
      by_contra hlt
      have h1 : (m : ℤ) - (N : ℤ) ≥ (M : ℤ) + 3 := by omega
      nlinarith
    have hMN : M ≤ N := by omega
    have hrhs : ((Polynomial.X : Polynomial ℤ) ^ jtpTri N m *
        ∏ j ∈ Finset.Ico m (2 * N), (1 - (Polynomial.X : Polynomial ℤ) ^ (j + 1))).coeff d =
        if d = jtpTri N m then 1 else 0 := by
      rw [mul_comm, poly_coeff_mul_of_mod_one (jtpQProd_Ico_mod_one hm_lo) hd,
        Polynomial.coeff_X_pow]
    rcases le_or_gt m N with hle | hgt
    · have hNle : N ≤ 2 * N - m := by omega
      rw [jtpQProd_split hNle] at hcancel
      have hL : ((∏ j ∈ Finset.Ico N (2 * N - m),
            (1 - (Polynomial.X : Polynomial ℤ) ^ (j + 1))) *
          (jtpQProd N * (jtpPoly N).coeff m)).coeff d =
          (jtpQProd N * (jtpPoly N).coeff m).coeff d :=
        poly_coeff_mul_of_mod_one (jtpQProd_Ico_mod_one hMN) hd
      rw [← hL, show (∏ j ∈ Finset.Ico N (2 * N - m),
            (1 - (Polynomial.X : Polynomial ℤ) ^ (j + 1))) *
          (jtpQProd N * (jtpPoly N).coeff m) =
          jtpQProd N * (∏ j ∈ Finset.Ico N (2 * N - m),
            (1 - (Polynomial.X : Polynomial ℤ) ^ (j + 1))) * (jtpPoly N).coeff m by ring,
        hcancel, hrhs]
    · have hNgt : 2 * N - m ≤ N := by omega
      rw [jtpQProd_split hNgt]
      have h1 : jtpQProd (2 * N - m) *
          (∏ j ∈ Finset.Ico (2 * N - m) N, (1 - (Polynomial.X : Polynomial ℤ) ^ (j + 1))) *
          (jtpPoly N).coeff m =
          (∏ j ∈ Finset.Ico (2 * N - m) N, (1 - (Polynomial.X : Polynomial ℤ) ^ (j + 1))) *
          (jtpQProd (2 * N - m) * (jtpPoly N).coeff m) := by ring
      rw [h1, poly_coeff_mul_of_mod_one (jtpQProd_Ico_mod_one hm_hi) hd, hcancel, hrhs]

private theorem coeff_jtpQProd_mul_coeff_jtpPoly_eq_zero_of_lt {N m d : ℕ}
    (hN : 1 ≤ N) (hm : m ≤ 2 * N) (hd : d < jtpTri N m) :
    (jtpQProd N * (jtpPoly N).coeff m).coeff d = 0 := by
  have hbase := jtpQProd_mul_coeff_jtpPoly hN m hm
  rw [jtpQProd_split hm] at hbase
  have hcancel : jtpQProd (2 * N - m) * (jtpPoly N).coeff m =
      (Polynomial.X : Polynomial ℤ) ^ jtpTri N m *
        ∏ j ∈ Finset.Ico m (2 * N), (1 - (Polynomial.X : Polynomial ℤ) ^ (j + 1)) := by
    apply mul_left_cancel₀ (jtpQProd_ne_zero m)
    linear_combination hbase
  have hzero_f : ∀ r ≤ d, ((jtpPoly N).coeff m).coeff r = 0 := by
    refine poly_coeff_zero_of_mul_const_one (p := jtpQProd (2 * N - m)) ?_ ?_
    · rw [Polynomial.coeff_zero_eq_eval_zero, jtpQProd_eval_zero]
    · intro r hr
      rw [hcancel, mul_comm, Polynomial.coeff_mul_X_pow']
      have hnot : ¬ jtpTri N m ≤ r := by omega
      simp [hnot]
  rw [Polynomial.coeff_mul]
  exact Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ by
    rw [Finset.mem_antidiagonal] at hab
    rw [hzero_f b (by omega), mul_zero]

private noncomputable def jtpRevEval (d : ℕ) (P : Polynomial (Polynomial ℤ)) : Polynomial ℤ :=
  ∑ m ∈ Finset.range (d + 1),
    Polynomial.C ((-1 : ℤ) ^ m) * (Polynomial.X : Polynomial ℤ) ^ (d - m) *
      (P.coeff m).comp (Polynomial.X ^ 2)

private theorem jtpRevEval_mul {d₁ d₂ : ℕ} {P Q : Polynomial (Polynomial ℤ)}
    (hP : P.natDegree ≤ d₁) (hQ : Q.natDegree ≤ d₂) :
    jtpRevEval d₁ P * jtpRevEval d₂ Q = jtpRevEval (d₁ + d₂) (P * Q) := by
  simp only [jtpRevEval, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    ∑ a ∈ Finset.range (d₁ + 1), ∑ b ∈ Finset.range (d₂ + 1),
        Polynomial.C ((-1 : ℤ) ^ a) * Polynomial.X ^ (d₁ - a) *
          (P.coeff a).comp (Polynomial.X ^ 2) *
        (Polynomial.C ((-1 : ℤ) ^ b) * Polynomial.X ^ (d₂ - b) *
          (Q.coeff b).comp (Polynomial.X ^ 2))
      = ∑ a ∈ Finset.range (d₁ + 1), ∑ b ∈ Finset.range (d₂ + 1),
          Polynomial.C ((-1 : ℤ) ^ (a + b)) * Polynomial.X ^ (d₁ + d₂ - (a + b)) *
            (P.coeff a * Q.coeff b).comp (Polynomial.X ^ 2) := by
        refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
        rw [Finset.mem_range] at ha hb
        rw [Polynomial.mul_comp, pow_add, map_mul]
        have hexp : d₁ - a + (d₂ - b) = d₁ + d₂ - (a + b) := by omega
        rw [← hexp, pow_add]
        ring
    _ = ∑ m ∈ Finset.range (d₁ + d₂ + 1),
          Polynomial.C ((-1 : ℤ) ^ m) * Polynomial.X ^ (d₁ + d₂ - m) *
            ((P * Q).coeff m).comp (Polynomial.X ^ 2) := by
        rw [← Finset.sum_product']
        symm
        calc
          ∑ m ∈ Finset.range (d₁ + d₂ + 1),
              Polynomial.C ((-1 : ℤ) ^ m) * Polynomial.X ^ (d₁ + d₂ - m) *
                ((P * Q).coeff m).comp (Polynomial.X ^ 2)
            = ∑ m ∈ Finset.range (d₁ + d₂ + 1),
                ∑ p ∈ Finset.antidiagonal m,
                  Polynomial.C ((-1 : ℤ) ^ (p.1 + p.2)) *
                    Polynomial.X ^ (d₁ + d₂ - (p.1 + p.2)) *
                    (P.coeff p.1 * Q.coeff p.2).comp (Polynomial.X ^ 2) := by
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [Polynomial.coeff_mul, Polynomial.sum_comp, Finset.mul_sum]
              refine Finset.sum_congr rfl fun p hp ↦ ?_
              rw [Finset.mem_antidiagonal] at hp
              rw [hp]
          _ = ∑ x ∈ (Finset.range (d₁ + d₂ + 1)).sigma Finset.antidiagonal,
                Polynomial.C ((-1 : ℤ) ^ (x.2.1 + x.2.2)) *
                  Polynomial.X ^ (d₁ + d₂ - (x.2.1 + x.2.2)) *
                  (P.coeff x.2.1 * Q.coeff x.2.2).comp (Polynomial.X ^ 2) := by
              rw [Finset.sum_sigma]
          _ = ∑ p ∈ Finset.range (d₁ + 1) ×ˢ Finset.range (d₂ + 1),
                Polynomial.C ((-1 : ℤ) ^ (p.1 + p.2)) *
                  Polynomial.X ^ (d₁ + d₂ - (p.1 + p.2)) *
                  (P.coeff p.1 * Q.coeff p.2).comp (Polynomial.X ^ 2) := by
              symm
              refine Finset.sum_of_injOn
                (fun p : ℕ × ℕ ↦ (⟨p.1 + p.2, p⟩ : (m : ℕ) × (ℕ × ℕ)))
                (fun p _ q _ h ↦ by simpa using congrArg Sigma.snd h)
                (fun ⟨a, b⟩ hp ↦ ?_)
                (fun ⟨m, ⟨a, b⟩⟩ hx hnot ↦ ?_) (fun _ _ ↦ rfl)
              · simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hp
                simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range,
                  Finset.mem_antidiagonal]
                exact ⟨by omega, trivial⟩
              · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hx
                have hgt : d₁ < a ∨ d₂ < b := by
                  by_contra hle
                  push Not at hle
                  exact hnot ⟨(a, b), by
                    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]; omega,
                    Sigma.ext hx.2 (by simp)⟩
                rcases hgt with ha | hb
                · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hP.trans_lt ha), zero_mul,
                    Polynomial.zero_comp, mul_zero]
                · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hQ.trans_lt hb), mul_zero,
                    Polynomial.zero_comp, mul_zero]

private theorem jtpRevEval_jtpPoly (N : ℕ) :
    jtpRevEval (2 * N) (jtpPoly N) =
      Polynomial.C ((-1 : ℤ) ^ N) * (Polynomial.X : Polynomial ℤ) ^ N *
        ∏ j ∈ Finset.range N, (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * j + 1)) ^ 2 := by
  induction N with
  | zero => simp [jtpRevEval, jtpPoly]
  | succ N ih =>
    rw [jtpPoly, Finset.prod_range_succ, ← jtpPoly]
    set q : Polynomial ℤ := Polynomial.X
    set F : Polynomial (Polynomial ℤ) :=
      (1 + Polynomial.C (q ^ (N + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C (q ^ N))
    have hF_eq : F = Polynomial.C (q ^ (N + 1)) * Polynomial.X ^ 2 +
        Polynomial.C (1 + q ^ (2 * N + 1)) * Polynomial.X + Polynomial.C (q ^ N) := by
      have h2 : q ^ (N + 1) * q ^ N = q ^ (2 * N + 1) := by rw [← pow_add]; congr 1; omega
      dsimp only [F]; rw [map_add, map_one, ← h2, map_mul]; ring
    have hF_deg : F.natDegree ≤ 2 := by
      rw [hF_eq]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans le_rfl
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have hF_c0 : F.coeff 0 = q ^ N := by
      rw [hF_eq, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_C_mul_X, Polynomial.coeff_C]; simp
    have hF_c1 : F.coeff 1 = 1 + q ^ (2 * N + 1) := by
      rw [hF_eq, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_C_mul_X, Polynomial.coeff_C]; simp
    have hF_c2 : F.coeff 2 = q ^ (N + 1) := by
      rw [hF_eq, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_C_mul_X, Polynomial.coeff_C]; simp
    have hrevF : jtpRevEval 2 F =
        Polynomial.C (-1 : ℤ) * Polynomial.X * (1 - Polynomial.X ^ (2 * N + 1)) ^ 2 := by
      simp only [jtpRevEval, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        hF_c0, hF_c1, hF_c2, Polynomial.add_comp, Polynomial.one_comp, Polynomial.pow_comp]
      dsimp only [q]
      rw [Polynomial.X_comp]
      have hp1 : ((Polynomial.X : Polynomial ℤ) ^ 2) ^ N = Polynomial.X ^ (2 * N) := by
        rw [← pow_mul]
      have hp2 : ((Polynomial.X : Polynomial ℤ) ^ 2) ^ (N + 1) = Polynomial.X ^ (2 * N + 2) := by
        rw [← pow_mul]; ring
      have hp3 : ((Polynomial.X : Polynomial ℤ) ^ 2) ^ (2 * N + 1) =
          Polynomial.X ^ (4 * N + 2) := by
        rw [← pow_mul]; congr 1; omega
      rw [hp1, hp2, hp3]
      have hsq : (Polynomial.X : Polynomial ℤ) ^ (4 * N + 2) =
          (Polynomial.X ^ (2 * N + 1)) ^ 2 := by rw [← pow_mul]; congr 1; omega
      have hmid : (Polynomial.X : Polynomial ℤ) ^ 2 * Polynomial.X ^ (2 * N) =
          Polynomial.X ^ (2 * N + 2) := by rw [← pow_add]; congr 1; omega
      have hmid2 : (Polynomial.X : Polynomial ℤ) ^ (2 * N + 2) =
          Polynomial.X * Polynomial.X ^ (2 * N + 1) := by rw [← pow_succ']
      norm_num
      rw [hsq, hmid, hmid2]
      ring
    rw [show 2 * (N + 1) = 2 * N + 2 from by omega,
      ← jtpRevEval_mul (jtpPoly_deg_and_top N).1 hF_deg, ih, hrevF, Finset.prod_range_succ]
    dsimp only [q]
    rw [pow_succ (-1 : ℤ) N, pow_succ (Polynomial.X : Polynomial ℤ) N, map_mul]
    ring

private theorem coeff_comp_X_sq (p : Polynomial ℤ) (k : ℕ) :
    (p.comp ((Polynomial.X : Polynomial ℤ) ^ 2)).coeff k =
      if 2 ∣ k then p.coeff (k / 2) else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, ihp, ihq, Polynomial.coeff_add]
    split_ifs <;> simp
  | monomial n c =>
    rw [Polynomial.monomial_comp, ← pow_mul, Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    by_cases hk : 2 ∣ k
    · simp only [hk, ↓reduceIte]
      obtain ⟨q, rfl⟩ := hk
      rw [Nat.mul_div_cancel_left q (by omega : 0 < 2)]
      by_cases hqn : n = q
      · subst hqn; simp
      · have hne : 2 * n ≠ 2 * q := by omega
        simp [hqn, hne]
    · simp only [hk, ↓reduceIte]
      have hne : 2 * n ≠ k := fun h ↦ hk ⟨n, h.symm⟩
      simp [hne]

private theorem coeff_jtpQProd_eq_svPhiSeries {d N : ℕ} (hd : d ≤ N) :
    (jtpQProd N).coeff d = svPhiSeries.coeff d := by
  rw [coeff_svPhiSeries_eq_prod hd, jtpQProd]
  have hcoe :
      ((∏ j ∈ Finset.range N, (1 - (Polynomial.X : Polynomial ℤ) ^ (j + 1)) :
        Polynomial ℤ) : ℤ⟦X⟧) =
        ∏ j ∈ Finset.range N, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (j + 1)) := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by
      simp [Polynomial.coeToPowerSeries.ringHom_apply]
  rw [← hcoe, Polynomial.coeff_coe]

private theorem coeff_jtpQProd_comp_X_sq_eq {d N : ℕ} (hd : d ≤ 2 * N) :
    ((jtpQProd N).comp ((Polynomial.X : Polynomial ℤ) ^ 2)).coeff d =
      (svSubPow 2 svPhiSeries).coeff d := by
  rw [coeff_comp_X_sq, coeff_svSubPow]
  split_ifs with h2
  · exact coeff_jtpQProd_eq_svPhiSeries (by omega)
  · rfl

private theorem jtpQProd_comp_X_sq_mul_odd (N : ℕ) :
    (jtpQProd N).comp ((Polynomial.X : Polynomial ℤ) ^ 2) *
        ∏ j ∈ Finset.range N, (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * j + 1)) =
      jtpQProd (2 * N) := by
  induction N with
  | zero => simp [jtpQProd]
  | succ N ih =>
    have h1 : (jtpQProd (N + 1)).comp ((Polynomial.X : Polynomial ℤ) ^ 2) =
        (jtpQProd N).comp (Polynomial.X ^ 2) * (1 - Polynomial.X ^ (2 * N + 2)) := by
      rw [jtpQProd, Finset.prod_range_succ, ← jtpQProd, Polynomial.mul_comp, Polynomial.sub_comp,
        Polynomial.one_comp, Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul,
        show 2 * (N + 1) = 2 * N + 2 from by omega]
    rw [h1, Finset.prod_range_succ]
    conv_rhs =>
      rw [show 2 * (N + 1) = (2 * N + 1) + 1 from by omega, jtpQProd,
        Finset.prod_range_succ, Finset.prod_range_succ, ← jtpQProd]
    rw [← ih]
    ring

/-- Jacobi triple product specialization for $\theta_4$:
$\varphi(X^2)\,\theta_4(X) = \varphi(X)^2$. -/
theorem svSubPow_two_svPhiSeries_mul_svTheta4Series :
    svSubPow 2 svPhiSeries * svTheta4Series = svPhiSeries ^ 2 := by
  ext n
  set N := 2 * n + 2
  have hN1 : 1 ≤ N := by omega
  have hrev := congrArg (fun p ↦ Polynomial.C ((-1 : ℤ) ^ N) *
      ((jtpQProd N).comp (Polynomial.X ^ 2)) ^ 2 * p) (jtpRevEval_jtpPoly N)
  have hL : (Polynomial.C ((-1 : ℤ) ^ N) * ((jtpQProd N).comp (Polynomial.X ^ 2)) ^ 2 *
      jtpRevEval (2 * N) (jtpPoly N)).coeff (N + n) =
      (svSubPow 2 svPhiSeries * svTheta4Series).coeff n := by
    have hfactor : Polynomial.C ((-1 : ℤ) ^ N) * ((jtpQProd N).comp (Polynomial.X ^ 2)) ^ 2 *
        jtpRevEval (2 * N) (jtpPoly N) =
        (jtpQProd N).comp (Polynomial.X ^ 2) *
          ∑ m ∈ Finset.range (2 * N + 1),
            Polynomial.C ((-1 : ℤ) ^ (N + m)) * Polynomial.X ^ (2 * N - m) *
              (jtpQProd N * (jtpPoly N).coeff m).comp (Polynomial.X ^ 2) := by
      simp only [jtpRevEval, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Polynomial.mul_comp, pow_add (-1 : ℤ) N m, map_mul]
      ring
    set S : Polynomial ℤ := ∑ m ∈ Finset.range (2 * N + 1),
      Polynomial.C ((-1 : ℤ) ^ (N + m)) * Polynomial.X ^ (2 * N - m) *
        (jtpQProd N * (jtpPoly N).coeff m).comp (Polynomial.X ^ 2)
    have hS_lt : ∀ r < N, S.coeff r = 0 := by
      intro r hr
      change (Polynomial.lcoeff ℤ r) S = 0
      rw [show S = ∑ m ∈ Finset.range (2 * N + 1),
          Polynomial.C ((-1 : ℤ) ^ (N + m)) *
            (Polynomial.X ^ (2 * N - m) *
              (jtpQProd N * (jtpPoly N).coeff m).comp (Polynomial.X ^ 2)) from
        Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _, map_sum]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      change (Polynomial.C ((-1 : ℤ) ^ (N + m)) *
        (Polynomial.X ^ (2 * N - m) *
          (jtpQProd N * (jtpPoly N).coeff m).comp (Polynomial.X ^ 2))).coeff r = 0
      rw [Polynomial.coeff_C_mul]
      rw [Finset.mem_range] at hm
      rw [mul_comm (Polynomial.X ^ (2 * N - m)), Polynomial.coeff_mul_X_pow']
      split_ifs with hle
      · rw [coeff_comp_X_sq]
        split_ifs with h2
        · have hlt : (r - (2 * N - m)) / 2 < jtpTri N m := by
            have h2t := two_mul_jtpTri N m
            have hdiv : 2 * ((r - (2 * N - m)) / 2) = r - (2 * N - m) := Nat.mul_div_cancel' h2
            have : ((r - (2 * N - m) : ℕ) : ℤ) =
                (r : ℤ) - (2 * (N : ℤ) - (m : ℤ)) := by omega
            have hsq : 0 ≤ ((m : ℤ) - (N : ℤ)) ^ 2 := sq_nonneg _
            zify at hdiv ⊢
            nlinarith
          rw [coeff_jtpQProd_mul_coeff_jtpPoly_eq_zero_of_lt hN1 (by omega) hlt, mul_zero]
        · rw [mul_zero]
      · rw [mul_zero]
    have hS_ge : ∀ k ≤ n, S.coeff (N + k) = svTheta4Series.coeff k := by
      intro k hk
      have hS_coeff : S.coeff (N + k) = ∑ m ∈ Finset.range (2 * N + 1),
          (-1 : ℤ) ^ (N + m) *
            ((Polynomial.X : Polynomial ℤ) ^ (2 * N - m) *
              (jtpQProd N * (jtpPoly N).coeff m).comp (Polynomial.X ^ 2)).coeff (N + k) := by
        change (Polynomial.lcoeff ℤ (N + k)) S = _
        rw [show S = ∑ m ∈ Finset.range (2 * N + 1),
            Polynomial.C ((-1 : ℤ) ^ (N + m)) *
              (Polynomial.X ^ (2 * N - m) *
                (jtpQProd N * (jtpPoly N).coeff m).comp (Polynomial.X ^ 2)) from
          Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _, map_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        exact Polynomial.coeff_C_mul _
      rw [hS_coeff]
      have hterm : ∀ m ∈ Finset.range (2 * N + 1),
          (-1 : ℤ) ^ (N + m) *
            ((Polynomial.X : Polynomial ℤ) ^ (2 * N - m) *
              (jtpQProd N * (jtpPoly N).coeff m).comp (Polynomial.X ^ 2)).coeff (N + k) =
          if ((m : ℤ) - (N : ℤ)) ^ 2 = (k : ℤ) then (-1 : ℤ) ^ (N + m) else 0 := by
        intro m hm
        rw [Finset.mem_range] at hm
        rw [mul_comm (Polynomial.X ^ (2 * N - m)), Polynomial.coeff_mul_X_pow']
        by_cases hsq : ((m : ℤ) - (N : ℤ)) ^ 2 = (k : ℤ)
        · simp only [hsq, ↓reduceIte]
          have hm_ge : 2 * N - m ≤ N + k := by
            have : (N : ℤ) - (m : ℤ) ≤ (k : ℤ) := by nlinarith
            omega
          simp only [hm_ge, ↓reduceIte, coeff_comp_X_sq]
          have h2t := two_mul_jtpTri N m
          have hdiff : N + k - (2 * N - m) = 2 * jtpTri N m := by
            have : ((N + k - (2 * N - m) : ℕ) : ℤ) =
                (N : ℤ) + (k : ℤ) - (2 * (N : ℤ) - (m : ℤ)) := by omega
            zify
            nlinarith
          have h2 : 2 ∣ (N + k - (2 * N - m)) := ⟨jtpTri N m, hdiff⟩
          simp only [hdiff, Nat.mul_div_cancel_left _ (by omega : 0 < 2), dvd_mul_right,
            ↓reduceIte]
          have hdle : jtpTri N m ≤ n := by
            have : ((m : ℤ) - (N : ℤ)) ≤ (k : ℤ) := by nlinarith
            nlinarith
          have hjtp : (jtpQProd N * (jtpPoly N).coeff m).coeff (jtpTri N m) = 1 := by
            have h := coeff_jtpQProd_mul_coeff_jtpPoly n m (by omega) (jtpTri N m) hdle
            simpa [N] using h
          rw [hjtp, mul_one]
        · simp only [hsq, ↓reduceIte]
          split_ifs with hle
          · rw [coeff_comp_X_sq]
            split_ifs with h2
            · set d := (N + k - (2 * N - m)) / 2
              have h2d : 2 * d = N + k - (2 * N - m) := Nat.mul_div_cancel' h2
              have h2t := two_mul_jtpTri N m
              by_cases hlt : d < jtpTri N m
              · rw [coeff_jtpQProd_mul_coeff_jtpPoly_eq_zero_of_lt hN1 (by omega) hlt, mul_zero]
              · have hdle : d ≤ n := by
                  have hsq_le : ((m : ℤ) - (N : ℤ)) ^ 2 ≤ (k : ℤ) := by
                    have : ((N + k - (2 * N - m) : ℕ) : ℤ) =
                        (N : ℤ) + (k : ℤ) - (2 * (N : ℤ) - (m : ℤ)) := by omega
                    zify at h2d hlt
                    nlinarith
                  have : (m : ℤ) - (N : ℤ) ≤ (k : ℤ) := by nlinarith
                  zify at h2d ⊢
                  omega
                have hne : d ≠ jtpTri N m := by
                  intro heq
                  apply hsq
                  have : ((N + k - (2 * N - m) : ℕ) : ℤ) =
                      (N : ℤ) + (k : ℤ) - (2 * (N : ℤ) - (m : ℤ)) := by omega
                  zify at h2d heq
                  nlinarith
                have hjtp : (jtpQProd N * (jtpPoly N).coeff m).coeff d = 0 := by
                  have h := coeff_jtpQProd_mul_coeff_jtpPoly n m (by omega) d hdle
                  simpa [N, hne] using h
                rw [hjtp, mul_zero]
            · rw [mul_zero]
          · rw [mul_zero]
      rw [Finset.sum_congr rfl hterm]
      rw [svTheta4Series, PowerSeries.coeff_mk]
      by_cases hsqk : Nat.sqrt k * Nat.sqrt k = k
      · simp only [hsqk, ↓reduceIte]
        set s := Nat.sqrt k
        by_cases hk0 : k = 0
        · subst hk0
          simp only [↓reduceIte]
          rw [Finset.sum_eq_single N]
          · rw [show (-1 : ℤ) ^ (N + N) = 1 from Even.neg_one_pow ⟨N, rfl⟩]; simp
          · intro m _ hmN
            have hne : ((m : ℤ) - (N : ℤ)) ^ 2 ≠ 0 := by
              intro h; exact hmN (by nlinarith)
            simp [hne]
          · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
        · simp only [hk0, ↓reduceIte]
          have hspos : 1 ≤ s := by
            by_contra h0; have : s = 0 := by omega
            rw [this] at hsqk; omega
          have hsle : s ≤ n := by
            have : s ≤ k := Nat.sqrt_le_self k
            omega
          have hpair : ∑ m ∈ Finset.range (2 * N + 1),
              (if ((m : ℤ) - (N : ℤ)) ^ 2 = (k : ℤ) then (-1 : ℤ) ^ (N + m) else 0) =
              ∑ m ∈ ({N - s, N + s} : Finset ℕ),
                (if ((m : ℤ) - (N : ℤ)) ^ 2 = (k : ℤ) then (-1 : ℤ) ^ (N + m) else 0) := by
            symm
            refine Finset.sum_subset (fun m hm ↦ ?_) (fun m _ hmnot ↦ ?_)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rw [Finset.mem_range]
              rcases hm with rfl | rfl <;> omega
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmnot
              have hne : ((m : ℤ) - (N : ℤ)) ^ 2 ≠ (k : ℤ) := by
                intro heq
                have hks : (k : ℤ) = (s : ℤ) ^ 2 := by
                  have : (s : ℤ) * (s : ℤ) = (k : ℤ) := by exact_mod_cast hsqk
                  linarith
                rw [hks] at heq
                have hfact :
                    ((m : ℤ) - (N : ℤ) - (s : ℤ)) *
                      ((m : ℤ) - (N : ℤ) + (s : ℤ)) = 0 := by
                  linarith
                rcases mul_eq_zero.mp hfact with h1 | h2
                · exact hmnot.2 (by omega)
                · exact hmnot.1 (by omega)
              simp [hne]
          rw [hpair, Finset.sum_pair (by omega : N - s ≠ N + s)]
          have hks : (k : ℤ) = (s : ℤ) ^ 2 := by
            have : (s : ℤ) * (s : ℤ) = (k : ℤ) := by exact_mod_cast hsqk
            linarith
          have h1 : (((N - s : ℕ) : ℤ) - (N : ℤ)) ^ 2 = (k : ℤ) := by
            rw [hks, Nat.cast_sub (by omega : s ≤ N)]; ring
          have h2 : (((N + s : ℕ) : ℤ) - (N : ℤ)) ^ 2 = (k : ℤ) := by
            rw [hks]; push_cast; ring
          have hp1 : (-1 : ℤ) ^ (N + (N - s)) = (-1 : ℤ) ^ s := by
            have hev : Even (2 * N - 2 * s) := ⟨N - s, by omega⟩
            have hadd : N + (N - s) = (2 * N - 2 * s) + s := by omega
            rw [hadd, pow_add, hev.neg_one_pow, one_mul]
          have hp2 : (-1 : ℤ) ^ (N + (N + s)) = (-1 : ℤ) ^ s := by
            have hev : Even (2 * N) := ⟨N, by omega⟩
            have hadd : N + (N + s) = 2 * N + s := by omega
            rw [hadd, pow_add, hev.neg_one_pow, one_mul]
          simp only [h1, h2, ↓reduceIte, hp1, hp2]
          ring
      · simp only [hsqk, ↓reduceIte]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        have hne : ((m : ℤ) - (N : ℤ)) ^ 2 ≠ (k : ℤ) := by
          intro heq
          set a := ((m : ℤ) - (N : ℤ)).natAbs
          have ha : a * a = k := by
            have h1 : (a : ℤ) ^ 2 = ((m : ℤ) - (N : ℤ)) ^ 2 := Int.natAbs_sq _
            have h2 : (a : ℤ) * (a : ℤ) = (k : ℤ) := by linarith
            exact_mod_cast h2
          have hsqrt : Nat.sqrt k = a := by rw [← ha, Nat.sqrt_eq]
          rw [hsqrt] at hsqk
          exact hsqk ha
        simp [hne]
    rw [hfactor, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [← Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ N + n + 1))]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [show N + n - i = N + (n - i) from by omega, hS_ge (n - i) (by omega),
        coeff_jtpQProd_comp_X_sq_eq (by omega)]
    · intro i hi hni
      rw [Finset.mem_range] at hi hni
      rw [hS_lt (N + n - i) (by omega), mul_zero]
  have hR : (Polynomial.C ((-1 : ℤ) ^ N) * ((jtpQProd N).comp (Polynomial.X ^ 2)) ^ 2 *
      (Polynomial.C ((-1 : ℤ) ^ N) * Polynomial.X ^ N *
        ∏ j ∈ Finset.range N, (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * j + 1)) ^ 2)).coeff
      (N + n) = (svPhiSeries ^ 2).coeff n := by
    have hsimp : Polynomial.C ((-1 : ℤ) ^ N) * ((jtpQProd N).comp (Polynomial.X ^ 2)) ^ 2 *
        (Polynomial.C ((-1 : ℤ) ^ N) * Polynomial.X ^ N *
          ∏ j ∈ Finset.range N, (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * j + 1)) ^ 2) =
        (jtpQProd (2 * N)) ^ 2 * Polynomial.X ^ N := by
      have hsq1 : Polynomial.C ((-1 : ℤ) ^ N) * Polynomial.C ((-1 : ℤ) ^ N) = 1 := by
        rw [← map_mul, ← pow_add, Even.neg_one_pow ⟨N, rfl⟩, map_one]
      have hprod : (jtpQProd (2 * N)) ^ 2 =
          ((jtpQProd N).comp (Polynomial.X ^ 2)) ^ 2 *
            ∏ j ∈ Finset.range N, (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * j + 1)) ^ 2 := by
        rw [← jtpQProd_comp_X_sq_mul_odd N, mul_pow, Finset.prod_pow]
      calc
        Polynomial.C ((-1 : ℤ) ^ N) * ((jtpQProd N).comp (Polynomial.X ^ 2)) ^ 2 *
            (Polynomial.C ((-1 : ℤ) ^ N) * Polynomial.X ^ N *
              ∏ j ∈ Finset.range N, (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * j + 1)) ^ 2)
          = (Polynomial.C ((-1 : ℤ) ^ N) * Polynomial.C ((-1 : ℤ) ^ N)) *
              (((jtpQProd N).comp (Polynomial.X ^ 2)) ^ 2 *
                ∏ j ∈ Finset.range N, (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * j + 1)) ^ 2) *
              Polynomial.X ^ N := by ring
        _ = (jtpQProd (2 * N)) ^ 2 * Polynomial.X ^ N := by rw [hsq1, one_mul, ← hprod]
    rw [hsimp, Polynomial.coeff_mul_X_pow']
    simp only [show N ≤ N + n from by omega, ↓reduceIte,
      show N + n - N = n from by omega, sq, Polynomial.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [coeff_jtpQProd_eq_svPhiSeries (by omega), coeff_jtpQProd_eq_svPhiSeries (by omega)]
  have hEq := congrArg (fun p ↦ p.coeff (N + n)) hrev
  rw [hL, hR] at hEq
  exact hEq

/-- Jacobi triple product specialization for $\theta_3$:
$\varphi(X^2)\,\theta_3(X) = \varphi(-X)^2$. -/
theorem svSubPow_two_svPhiSeries_mul_svTheta3Series :
    svSubPow 2 svPhiSeries * svTheta3Series = (svNegX svPhiSeries) ^ 2 := by
  have h := congrArg svNegX svSubPow_two_svPhiSeries_mul_svTheta4Series
  rw [svNegX_mul, svNegX_svSubPow_even ⟨1, rfl⟩, svNegX_pow] at h
  exact h

/-- Gauss's triangular number identity:
$\varphi(X)\,\sum_{a \ge 0} X^{a(a+1)/2} = \varphi(X^2)^2$. -/
theorem svPhiSeries_mul_svTriSeries :
    svPhiSeries * svTriSeries = (svSubPow 2 svPhiSeries) ^ 2 := by
  ext n
  set N := 2 * n + 2
  have hN1 : 1 ≤ N := by omega
  have heval1 : (jtpPoly N).eval 1 =
      ∑ m ∈ Finset.range (2 * N + 1), (jtpPoly N).coeff m := by
    rw [Polynomial.eval_eq_sum_range' ((jtpPoly_deg_and_top N).1.trans_lt (Nat.lt_succ_self _))]
    simp
  have hprod1 : (jtpPoly N).eval 1 =
      ∏ j ∈ Finset.range N,
        (1 + (Polynomial.X : Polynomial ℤ) ^ (j + 1)) * (1 + Polynomial.X ^ j) := by
    rw [jtpPoly, Polynomial.eval_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by simp
  have hid : (jtpQProd N) ^ 2 * (jtpPoly N).eval 1 =
      jtpQProd N * ∑ m ∈ Finset.range (2 * N + 1), jtpQProd N * (jtpPoly N).coeff m := by
    rw [heval1, ← Finset.mul_sum]; ring
  have hR_sum : ∀ d ≤ n,
      (∑ m ∈ Finset.range (2 * N + 1), jtpQProd N * (jtpPoly N).coeff m).coeff d =
        2 * svTriSeries.coeff d := by
    intro d hd
    have hcoeff_sum :
        (∑ m ∈ Finset.range (2 * N + 1), jtpQProd N * (jtpPoly N).coeff m).coeff d =
          ∑ m ∈ Finset.range (2 * N + 1), (jtpQProd N * (jtpPoly N).coeff m).coeff d := by
      exact map_sum (Polynomial.lcoeff ℤ d) _ _
    rw [hcoeff_sum, svTriSeries, PowerSeries.coeff_mk, Finset.mul_sum]
    have h1 : ∀ m ∈ Finset.range (2 * N + 1),
        (jtpQProd N * (jtpPoly N).coeff m).coeff d = if d = jtpTri N m then 1 else 0 :=
      fun m hm ↦ coeff_jtpQProd_mul_coeff_jtpPoly n m (by rw [Finset.mem_range] at hm; omega) d hd
    rw [Finset.sum_congr rfl h1]
    have hsplit : Finset.range (2 * N + 1) =
        Finset.Ico 0 N ∪ Finset.Ico N (2 * N + 1) := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 0 N (2 * N + 1))]
    have hpos : ∑ m ∈ Finset.Ico N (2 * N + 1), (if d = jtpTri N m then (1 : ℤ) else 0) =
        ∑ a ∈ Finset.range (d + 1), (if a * (a + 1) / 2 = d then (1 : ℤ) else 0) := by
      symm
      refine Finset.sum_of_injOn (fun a ↦ N + a) (fun a _ b _ h ↦ by dsimp only at h; omega)
        (fun a ha ↦ ?_) (fun m hm hnot ↦ ?_) (fun a ha ↦ ?_)
      · simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_Ico] at ha ⊢; omega
      · simp only [Finset.mem_Ico] at hm
        have hne : d ≠ jtpTri N m := by
          intro heq
          have h2t := two_mul_jtpTri N m
          set a := m - N
          have ha_eq : (a : ℤ) = (m : ℤ) - (N : ℤ) := by omega
          have hle : a ≤ d := by
            have : (a : ℤ) * ((a : ℤ) + 1) = 2 * (d : ℤ) := by rw [ha_eq, ← h2t, ← heq]
            nlinarith
          exact hnot ⟨a, by simp only [Finset.mem_coe, Finset.mem_range]; omega,
            by dsimp only; omega⟩
        simp [hne]
      · simp only [Finset.mem_range] at ha
        have htri : jtpTri N (N + a) = a * (a + 1) / 2 := by
          have h2t := two_mul_jtpTri N (N + a)
          have h2a : 2 * (a * (a + 1) / 2) = a * (a + 1) :=
            Nat.mul_div_cancel' (Nat.even_mul_succ_self a).two_dvd
          have h2az :
              (2 : ℤ) * ((a * (a + 1) / 2 : ℕ) : ℤ) = (a : ℤ) * ((a : ℤ) + 1) := by
            exact_mod_cast h2a
          have heq : (jtpTri N (N + a) : ℤ) = ((a * (a + 1) / 2 : ℕ) : ℤ) := by
            push_cast at h2t; linarith
          exact_mod_cast heq
        rw [htri]; simp [eq_comm]
    have hneg : ∑ m ∈ Finset.Ico 0 N, (if d = jtpTri N m then (1 : ℤ) else 0) =
        ∑ a ∈ Finset.range (d + 1), (if a * (a + 1) / 2 = d then (1 : ℤ) else 0) := by
      symm
      refine Finset.sum_of_injOn (fun a ↦ N - 1 - a)
        (fun a ha b hb h ↦ by
          simp only [Finset.mem_coe, Finset.mem_range] at ha hb; dsimp only at h; omega)
        (fun a ha ↦ ?_) (fun m hm hnot ↦ ?_) (fun a ha ↦ ?_)
      · simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_Ico] at ha ⊢; omega
      · simp only [Finset.mem_Ico] at hm
        have hne : d ≠ jtpTri N m := by
          intro heq
          have h2t := two_mul_jtpTri N m
          set a := N - 1 - m
          have ha_eq : (m : ℤ) - (N : ℤ) = -((a : ℤ) + 1) := by omega
          have hle : a ≤ d := by
            have : (a : ℤ) * ((a : ℤ) + 1) = 2 * (d : ℤ) := by
              rw [ha_eq] at h2t; linarith
            nlinarith
          exact hnot ⟨a, by simp only [Finset.mem_coe, Finset.mem_range]; omega,
            by dsimp only; omega⟩
        simp [hne]
      · simp only [Finset.mem_range] at ha
        have htri : jtpTri N (N - 1 - a) = a * (a + 1) / 2 := by
          have h2t := two_mul_jtpTri N (N - 1 - a)
          have h2a : 2 * (a * (a + 1) / 2) = a * (a + 1) :=
            Nat.mul_div_cancel' (Nat.even_mul_succ_self a).two_dvd
          have h2az :
              (2 : ℤ) * ((a * (a + 1) / 2 : ℕ) : ℤ) = (a : ℤ) * ((a : ℤ) + 1) := by
            exact_mod_cast h2a
          have hcast : ((N - 1 - a : ℕ) : ℤ) - (N : ℤ) = -((a : ℤ) + 1) := by omega
          rw [hcast] at h2t
          have heq : (jtpTri N (N - 1 - a) : ℤ) = ((a * (a + 1) / 2 : ℕ) : ℤ) := by linarith
          exact_mod_cast heq
        rw [htri]; simp [eq_comm]
    rw [hpos, hneg, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> norm_num
  have hR_coeff :
      (jtpQProd N * ∑ m ∈ Finset.range (2 * N + 1), jtpQProd N * (jtpPoly N).coeff m).coeff n =
        2 * (svPhiSeries * svTriSeries).coeff n := by
    rw [Polynomial.coeff_mul, PowerSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [coeff_jtpQProd_eq_svPhiSeries (by omega), hR_sum p.2 (by omega)]
    ring
  have hL_prod : (jtpQProd N) ^ 2 * (jtpPoly N).eval 1 =
      Polynomial.C (2 : ℤ) * (1 - Polynomial.X ^ N) *
        (jtpQProd N).comp (Polynomial.X ^ 2) *
        (jtpQProd (N - 1)).comp (Polynomial.X ^ 2) := by
    rw [hprod1, Finset.prod_mul_distrib]
    have hshift : ∏ j ∈ Finset.range N, (1 + (Polynomial.X : Polynomial ℤ) ^ j) =
        Polynomial.C (2 : ℤ) * ∏ j ∈ Finset.range (N - 1), (1 + Polynomial.X ^ (j + 1)) := by
      conv_lhs => rw [show N = (N - 1) + 1 from by omega, Finset.prod_range_succ']
      rw [pow_zero, mul_comm]
      simp [show (1 : Polynomial ℤ) + 1 = Polynomial.C 2 from by norm_num]
    have hdiff : ∀ K,
        jtpQProd K * ∏ j ∈ Finset.range K, (1 + (Polynomial.X : Polynomial ℤ) ^ (j + 1)) =
          (jtpQProd K).comp (Polynomial.X ^ 2) := fun K ↦ by
      rw [jtpQProd, ← Finset.prod_mul_distrib, Polynomial.prod_comp]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp only [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.pow_comp, Polynomial.X_comp,
        ← pow_mul]
      have h2 : (Polynomial.X : Polynomial ℤ) ^ (2 * (j + 1)) = (Polynomial.X ^ (j + 1)) ^ 2 := by
        rw [← pow_mul]; congr 1; omega
      rw [h2]; ring
    have hsplitN : jtpQProd N = jtpQProd (N - 1) * (1 - Polynomial.X ^ N) := by
      conv_lhs => rw [show N = (N - 1) + 1 from by omega, jtpQProd, Finset.prod_range_succ]
      simp [jtpQProd, show N - 1 + 1 = N from by omega]
    have hsqN : (jtpQProd N) ^ 2 = jtpQProd N * (jtpQProd (N - 1) * (1 - Polynomial.X ^ N)) := by
      rw [sq]
      conv_lhs => rhs; rw [hsplitN]
    calc
      (jtpQProd N) ^ 2 * ((∏ j ∈ Finset.range N, (1 + Polynomial.X ^ (j + 1))) *
          ∏ j ∈ Finset.range N, (1 + Polynomial.X ^ j))
        = Polynomial.C (2 : ℤ) * (1 - Polynomial.X ^ N) *
            (jtpQProd N * ∏ j ∈ Finset.range N, (1 + Polynomial.X ^ (j + 1))) *
            (jtpQProd (N - 1) * ∏ j ∈ Finset.range (N - 1), (1 + Polynomial.X ^ (j + 1))) := by
          rw [hshift, hsqN]; ring
      _ = Polynomial.C (2 : ℤ) * (1 - Polynomial.X ^ N) *
            (jtpQProd N).comp (Polynomial.X ^ 2) *
            (jtpQProd (N - 1)).comp (Polynomial.X ^ 2) := by
          rw [hdiff N, hdiff (N - 1)]
  have hL_coeff : ((jtpQProd N) ^ 2 * (jtpPoly N).eval 1).coeff n =
      2 * ((svSubPow 2 svPhiSeries) ^ 2).coeff n := by
    rw [hL_prod, mul_assoc (Polynomial.C (2 : ℤ) * (1 - Polynomial.X ^ N)),
      mul_assoc (Polynomial.C (2 : ℤ)), Polynomial.coeff_C_mul]
    congr 1
    have hmod : ∀ d ≤ n, (1 - (Polynomial.X : Polynomial ℤ) ^ N).coeff d =
        if d = 0 then 1 else 0 := fun d hd ↦ by
      rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow]
      have hne : d ≠ N := by omega
      simp [hne]
    rw [poly_coeff_mul_of_mod_one hmod le_rfl, Polynomial.coeff_mul,
      sq (svSubPow 2 svPhiSeries), PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [coeff_jtpQProd_comp_X_sq_eq (by omega), coeff_jtpQProd_comp_X_sq_eq (by omega)]
  have hEq := congrArg (fun p ↦ p.coeff n) hid
  rw [hL_coeff, hR_coeff] at hEq
  omega

/-- Euler product identity $\varphi(X)\,\varphi(X^4)\,\varphi(-X) = \varphi(X^2)^3$. -/
theorem svPhiSeries_mul_svSubPow_four_mul_svNegX :
    svPhiSeries * svSubPow 4 svPhiSeries * svNegX svPhiSeries =
      (svSubPow 2 svPhiSeries) ^ 3 := by
  ext n
  set N := n + 1
  have hfin : (∏ r ∈ Finset.range (2 * N), (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (r + 1))) *
      (∏ r ∈ Finset.range N, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (4 * (r + 1)))) *
      (∏ r ∈ Finset.range (2 * N),
        (1 - PowerSeries.C ((-1 : ℤ) ^ (r + 1)) * (PowerSeries.X : ℤ⟦X⟧) ^ (r + 1))) =
      (∏ r ∈ Finset.range N, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (r + 1)))) ^ 2 *
      (∏ r ∈ Finset.range N, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (2 * r + 1)))) *
      (∏ r ∈ Finset.range N, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (2 * r + 2)))) := by
    have hsplit : ∀ f : ℕ → ℤ⟦X⟧,
        ∏ r ∈ Finset.range (2 * N), f r =
          (∏ r ∈ Finset.range N, f (2 * r)) * ∏ r ∈ Finset.range N, f (2 * r + 1) := by
      intro f
      induction N with
      | zero => simp
      | succ K ih =>
        rw [show 2 * (K + 1) = (2 * K + 1) + 1 from by omega, Finset.prod_range_succ,
          Finset.prod_range_succ, ih, Finset.prod_range_succ, Finset.prod_range_succ]
        ring
    rw [hsplit (fun r ↦ 1 - (PowerSeries.X : ℤ⟦X⟧) ^ (r + 1)),
      hsplit (fun r ↦
        1 - PowerSeries.C ((-1 : ℤ) ^ (r + 1)) * (PowerSeries.X : ℤ⟦X⟧) ^ (r + 1))]
    have hodd : (∏ r ∈ Finset.range N, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 1))) *
        (∏ r ∈ Finset.range N,
          (1 - PowerSeries.C ((-1 : ℤ) ^ (2 * r + 1)) *
            (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 1))) =
        ∏ r ∈ Finset.range N, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (2 * r + 1))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      have hneg : (-1 : ℤ) ^ (2 * r + 1) = -1 := Odd.neg_one_pow ⟨r, rfl⟩
      rw [hneg, map_neg, map_one, neg_one_mul, sub_neg_eq_add]
      have hp : (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (2 * r + 1)) =
          ((PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 1)) ^ 2 := by rw [← pow_mul]; congr 1; omega
      rw [hp]; ring
    have heven : ∏ r ∈ Finset.range N,
        (1 - PowerSeries.C ((-1 : ℤ) ^ (2 * r + 1 + 1)) *
          (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 1 + 1)) =
        ∏ r ∈ Finset.range N, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (r + 1))) := by
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      have hpos : (-1 : ℤ) ^ (2 * r + 1 + 1) = 1 := Even.neg_one_pow ⟨r + 1, by omega⟩
      rw [hpos, map_one, one_mul, show 2 * r + 1 + 1 = 2 * (r + 1) from by omega]
    have heven2 : ∏ r ∈ Finset.range N, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 1 + 1)) =
        ∏ r ∈ Finset.range N, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (r + 1))) := by
      refine Finset.prod_congr rfl fun r _ ↦ by
        rw [show 2 * r + 1 + 1 = 2 * (r + 1) from by omega]
    have hfour : ∏ r ∈ Finset.range N, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (4 * (r + 1))) =
        ∏ r ∈ Finset.range N, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (2 * r + 2))) := by
      refine Finset.prod_congr rfl fun r _ ↦ by congr 2; omega
    rw [heven, heven2, hfour]
    calc
      (∏ r ∈ Finset.range N, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 1))) *
          (∏ r ∈ Finset.range N, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (r + 1)))) *
          (∏ r ∈ Finset.range N, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (2 * r + 2)))) *
          ((∏ r ∈ Finset.range N,
            (1 - PowerSeries.C ((-1 : ℤ) ^ (2 * r + 1)) *
              (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 1))) *
          (∏ r ∈ Finset.range N, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (r + 1)))))
        = (∏ r ∈ Finset.range N, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (r + 1)))) ^ 2 *
            ((∏ r ∈ Finset.range N, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 1))) *
              ∏ r ∈ Finset.range N,
                (1 - PowerSeries.C ((-1 : ℤ) ^ (2 * r + 1)) *
                  (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 1))) *
            (∏ r ∈ Finset.range N,
              (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (2 * r + 2)))) := by ring
      _ = _ := by rw [hodd]
  have hmerge : (∏ r ∈ Finset.range N, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (2 * r + 1)))) *
      (∏ r ∈ Finset.range N, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (2 * r + 2)))) =
      ∏ r ∈ Finset.range (2 * N), (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (r + 1))) := by
    induction N with
    | zero => simp
    | succ K ih =>
      rw [show 2 * (K + 1) = (2 * K + 1) + 1 from by omega, Finset.prod_range_succ,
        Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, ← ih]
      have h2 : 2 * (2 * K + 2) = 2 * (2 * K + 1 + 1) := by omega
      rw [h2]; ring
  rw [mul_assoc
      ((∏ r ∈ Finset.range N, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (r + 1)))) ^ 2),
    hmerge] at hfin
  have hEq := congrArg (fun f : ℤ⟦X⟧ ↦ f.coeff n) hfin
  have hcoeff_mul3 : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ : ℤ⟦X⟧},
      (∀ d ≤ n, a₁.coeff d = a₂.coeff d) →
      (∀ d ≤ n, b₁.coeff d = b₂.coeff d) →
      (∀ d ≤ n, c₁.coeff d = c₂.coeff d) →
      (a₁ * b₁ * c₁).coeff n = (a₂ * b₂ * c₂).coeff n := by
    intro a₁ a₂ b₁ b₂ c₁ c₂ ha hb hc
    have hab : ∀ d ≤ n, (a₁ * b₁).coeff d = (a₂ * b₂).coeff d := fun d hd ↦ by
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp
      rw [ha p.1 (by omega), hb p.2 (by omega)]
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [hab p.1 (by omega), hc p.2 (by omega)]
  have hP1 : ∀ d ≤ n,
      (∏ r ∈ Finset.range (2 * N), (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (r + 1))).coeff d =
      svPhiSeries.coeff d := fun d hd ↦ (coeff_svPhiSeries_eq_prod (by omega)).symm
  have hP4 : ∀ d ≤ n,
      (∏ r ∈ Finset.range N, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (4 * (r + 1)))).coeff d =
      (svSubPow 4 svPhiSeries).coeff d := fun d hd ↦ by
    have hsub :
        svSubPow 4 (∏ r ∈ Finset.range N, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (r + 1))) =
        ∏ r ∈ Finset.range N, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (4 * (r + 1))) := by
      rw [svSubPow_prod (by omega)]
      refine Finset.prod_congr rfl fun r _ ↦ by
        rw [svSubPow_sub, svSubPow_one 4 (by omega), svSubPow_X_pow (by omega)]
    rw [← hsub, coeff_svSubPow, coeff_svSubPow]
    split_ifs with h4
    · exact (coeff_svPhiSeries_eq_prod (by omega)).symm
    · rfl
  have hPneg : ∀ d ≤ n,
      (∏ r ∈ Finset.range (2 * N),
        (1 - PowerSeries.C ((-1 : ℤ) ^ (r + 1)) *
          (PowerSeries.X : ℤ⟦X⟧) ^ (r + 1))).coeff d =
      (svNegX svPhiSeries).coeff d := fun d hd ↦ by
    have hneg :
        svNegX (∏ r ∈ Finset.range (2 * N), (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (r + 1))) =
        ∏ r ∈ Finset.range (2 * N),
          (1 - PowerSeries.C ((-1 : ℤ) ^ (r + 1)) * (PowerSeries.X : ℤ⟦X⟧) ^ (r + 1)) := by
      rw [svNegX_prod]
      refine Finset.prod_congr rfl fun r _ ↦ by
        rw [svNegX_sub, svNegX_one, svNegX_X_pow]
    rw [← hneg, coeff_svNegX, coeff_svNegX,
      (coeff_svPhiSeries_eq_prod (by omega : d ≤ 2 * N)).symm]
  have hP2 : ∀ K, n ≤ K → ∀ d ≤ n,
      (∏ r ∈ Finset.range K, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (r + 1)))).coeff d =
      (svSubPow 2 svPhiSeries).coeff d := fun K hK d hd ↦ by
    have hsub :
        svSubPow 2 (∏ r ∈ Finset.range K, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (r + 1))) =
        ∏ r ∈ Finset.range K, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (r + 1))) := by
      rw [svSubPow_prod (by omega)]
      refine Finset.prod_congr rfl fun r _ ↦ by
        rw [svSubPow_sub, svSubPow_one 2 (by omega), svSubPow_X_pow (by omega)]
    rw [← hsub, coeff_svSubPow, coeff_svSubPow]
    split_ifs with h2
    · exact (coeff_svPhiSeries_eq_prod (by omega)).symm
    · rfl
  rw [hcoeff_mul3 hP1 hP4 hPneg, sq] at hEq
  rw [hcoeff_mul3 (hP2 N (by omega)) (hP2 N (by omega)) (hP2 (2 * N) (by omega))] at hEq
  simpa [pow_succ, sq, mul_assoc] using hEq

end TauCeti
