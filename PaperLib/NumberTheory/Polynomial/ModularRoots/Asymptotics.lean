module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.PrimeCounting
public import PaperLib.NumberTheory.Polynomial.ModularRoots.Basic

import PaperLib.NumberTheory.Polynomial.ModularRoots.SchmidtStewart
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient

/-!
# Asymptotic Reciprocal Root-Sum Bounds via Finite Euler Products

This module establishes finite Euler-product upper bounds for nonnegative multiplicative functions
and combines them with the local prime-power estimates of
`PaperLib.NumberTheory.Polynomial.ModularRoots.SchmidtStewart` to prove logarithmic upper bounds on
the univariate reciprocal modular root sums $\sum_{1 \le r \le X} n_f(r) / r$ and the bivariate
quadratic reciprocal common-root sums $\sum_{1 \le r \le X} n_{f,g}(r) / r^2$.

## Main declarations

- `PaperLib.Nat.sum_Icc_multiplicative_le_exp_primesLE`: finite Euler-product exponential bound
  for any nonnegative multiplicative arithmetic function over `Finset.Icc 1 M`.
- `PaperLib.Nat.sum_primesLE_inv_sq_lt_one`, `PaperLib.Nat.sum_Icc_primesLE_inv_sq_lt_one`:
  telescoping upper bounds $\sum_{p \le M} p^{-2} < 1$ (and $\le 1$) over primes.
- `PaperLib.Nat.sum_Icc_multiplicative_le_rpow_log`: logarithmic power bound
  $\sum_{1 \le r \le \lfloor X \rfloor_+} \psi(r) \le e^{6\kappa + A} (\log X)^\kappa$ for
  nonnegative multiplicative functions satisfying prime-power bounds
  $\sum_{e=1}^E \psi(p^e) \le \kappa / p + A / p^2$.
- `PaperLib.Polynomial.rootSumExp`, `PaperLib.Polynomial.rootSumExp_def`,
  `PaperLib.Polynomial.rootSumExp_one`, `PaperLib.Polynomial.rootSumExp_two`,
  `PaperLib.Polynomial.rootSumExp_three`, `PaperLib.Polynomial.rootSumExp_of_four_le`:
  logarithmic exponent $\chi(D)$ matching the sharp degree exponent $D$ for $D \in \{1, 2, 3\}$
  and taking the non-sharp Schmidt--Stewart value $D^2$ for $D \ge 4$.
- `PaperLib.Polynomial.sum_Icc_modRootCount_div_le`: for each degree $D \ge 1$, there exists
  $C > 0$ such that every monic polynomial $f \in \mathbb{Z}[X]$ of degree $D$ and every $X \ge 2$
  satisfy $\sum_{1 \le r \le \lfloor X \rfloor_+} n_f(r) / r \le C (\log X)^{\chi(D)}$.
- `PaperLib.MvPolynomial.commonModRootCount_prime_sq_sum_le`,
  `PaperLib.MvPolynomial.commonModRootCount_prime_pow_sum_le`: prime-power fiber estimates at
  $p, p^2$ and over all $p^e$ ($1 \le e \le E$) for bivariate quadratic systems with coprime
  nonzero leading coefficients.
- `PaperLib.MvPolynomial.sum_Icc_commonModRootCount_div_sq_le`: uniform $O((\log X)^2)$ upper
  bound for $\sum_{1 \le r \le \lfloor X \rfloor_+} n_{f,g}(r) / r^2$ over bivariate quadratic
  pairs $f = f_0 X_0^2 + \tilde{f}$, $g = g_0 X_1^2 + \tilde{g}$ with coprime nonzero $f_0, g_0$.
- Concrete evaluations: `PaperLib.Polynomial.rootSumExp_four`,
  `PaperLib.Polynomial.sum_Icc_modRootCount_X_sq_sub_one_div_three`,
  `PaperLib.Polynomial.sum_Icc_modRootCount_X_sq_sub_one_div_le`,
  `PaperLib.MvPolynomial.sum_Icc_commonModRootCount_X_sq_sub_one_div_sq_three`.

## References

- Gérald Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*,
  American Mathematical Society, Providence, RI, 2015, doi:10.1090/gsm/163.
- Tom M. Apostol, *Introduction to Analytic Number Theory*,
  Springer-Verlag, New York, 1976, doi:10.1007/978-3-662-28579-4.
- Harold Davenport, *Multiplicative Number Theory*,
  Springer-Verlag, New York, 1980, doi:10.1007/978-1-4757-5927-3.
- Wolfgang M. Schmidt and Cameron L. Stewart, *Congruences, Trees, and p-adic Integers*,
  Transactions of the American Mathematical Society, 1997,
  doi:10.1090/s0002-9947-97-01547-x.
- Cameron L. Stewart, *On the Number of Solutions of Polynomial Congruences and Thue Equations*,
  Journal of the American Mathematical Society, 1991,
  doi:10.1090/s0894-0347-1991-1119199-x.
- Christopher Hooley, *On the distribution of the roots of polynomial congruences*,
  Mathematika, 1964, doi:10.1112/s0025579300003466.
-/

public section

namespace PaperLib.Nat

open _root_.Nat

/-! ### Finite Multiplicative Euler-Product Bounds -/

private lemma sum_filter_primeFactors_subset_le_prod {ψ : ℕ → ℝ} (hnn : ∀ r, 0 ≤ ψ r)
    (h1 : ψ 1 = 1) (hmul : ∀ {a b : ℕ}, a.Coprime b → ψ (a * b) = ψ a * ψ b)
    (M : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∑ r ∈ (Finset.Icc 1 M).filter (fun r ↦ r.primeFactors ⊆ P), ψ r ≤
      ∏ p ∈ P, (1 + ∑ e ∈ Finset.Icc 1 M, ψ (p ^ e)) := by
  classical
  induction P using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty]
    have hsub : (Finset.Icc 1 M).filter (fun r ↦ r.primeFactors ⊆ ∅) ⊆ {1} := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.subset_empty,
        Nat.primeFactors_eq_empty, Finset.mem_singleton] at hr ⊢
      rcases hr.2 with rfl | rfl
      · omega
      · rfl
    calc
      ∑ r ∈ (Finset.Icc 1 M).filter (fun r ↦ r.primeFactors ⊆ ∅), ψ r
          ≤ ∑ r ∈ ({1} : Finset ℕ), ψ r :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hnn _
      _ = 1 := by simp [h1]
  | insert q P hqP ih =>
    have hq : q.Prime := hP q (Finset.mem_insert_self q P)
    have hP' : ∀ p ∈ P, p.Prime := fun p hp ↦ hP p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hqP]
    let f : ℕ → ℕ × ℕ := fun r ↦ (r.factorization q, ordCompl[q] r)
    let S₁ := (Finset.Icc 1 M).filter (fun r ↦ r.primeFactors ⊆ insert q P)
    let S₀ := (Finset.Icc 1 M).filter (fun r ↦ r.primeFactors ⊆ P)
    have hf_inj : Set.InjOn f S₁ := by
      intro r₁ _ r₂ _ hf
      calc
        r₁ = q ^ (f r₁).1 * (f r₁).2 := (Nat.ordProj_mul_ordCompl_eq_self r₁ q).symm
        _ = q ^ (f r₂).1 * (f r₂).2 := by rw [hf]
        _ = r₂ := Nat.ordProj_mul_ordCompl_eq_self r₂ q
    have hf_sub : S₁.image f ⊆ (insert 0 (Finset.Icc 1 M)) ×ˢ S₀ := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
      simp only [S₁, Finset.mem_filter, Finset.mem_Icc] at hr
      have hr0 : r ≠ 0 := by omega
      simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_Icc, S₀, Finset.mem_filter]
      refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
      · by_cases he0 : r.factorization q = 0
        · exact Or.inl he0
        · refine Or.inr ⟨Nat.pos_of_ne_zero he0, ?_⟩
          have hlt : r.factorization q < r :=
            (Nat.lt_pow_self hq.one_lt).trans_le (Nat.le_of_dvd hr.1.1 (Nat.ordProj_dvd r q))
          exact hlt.le.trans hr.1.2
      · exact Nat.ordCompl_pos q hr0
      · exact (Nat.div_le_self r _).trans hr.1.2
      · intro p hp
        have hp_dvd : p ∣ ordCompl[q] r := Nat.dvd_of_mem_primeFactors hp
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hp_r : p ∈ r.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd.trans (Nat.ordCompl_dvd r q), hr0⟩
        rcases Finset.mem_insert.mp (hr.2 hp_r) with rfl | hpP
        · exact False.elim (Nat.not_dvd_ordCompl hq hr0 hp_dvd)
        · exact hpP
    have hterm : ∀ r ∈ S₁, ψ r = ψ (q ^ (f r).1) * ψ (f r).2 := by
      intro r hr
      simp only [S₁, Finset.mem_filter, Finset.mem_Icc] at hr
      have hr0 : r ≠ 0 := by omega
      have hr_eq : r = q ^ (f r).1 * (f r).2 := (Nat.ordProj_mul_ordCompl_eq_self r q).symm
      have hcop : (q ^ (f r).1).Coprime (f r).2 :=
        Nat.Coprime.pow_left _ (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hq hr0))
      conv_lhs => rw [hr_eq]
      exact hmul hcop
    have hsum_e : ∑ e ∈ insert 0 (Finset.Icc 1 M), ψ (q ^ e) =
        1 + ∑ e ∈ Finset.Icc 1 M, ψ (q ^ e) := by
      rw [Finset.sum_insert (by simp), pow_zero, h1]
    have hsum_q_nn : 0 ≤ 1 + ∑ e ∈ Finset.Icc 1 M, ψ (q ^ e) :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ hnn _)
    calc
      ∑ r ∈ S₁, ψ r = ∑ r ∈ S₁, ψ (q ^ (f r).1) * ψ (f r).2 := Finset.sum_congr rfl hterm
      _ = ∑ x ∈ S₁.image f, ψ (q ^ x.1) * ψ x.2 :=
          (Finset.sum_image (f := fun x : ℕ × ℕ ↦ ψ (q ^ x.1) * ψ x.2) hf_inj).symm
      _ ≤ ∑ x ∈ (insert 0 (Finset.Icc 1 M)) ×ˢ S₀, ψ (q ^ x.1) * ψ x.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hf_sub fun _ _ _ ↦ mul_nonneg (hnn _) (hnn _)
      _ = (∑ e ∈ insert 0 (Finset.Icc 1 M), ψ (q ^ e)) * ∑ d ∈ S₀, ψ d := by
          simp only [Finset.sum_product, ← Finset.sum_mul_sum]
      _ = (1 + ∑ e ∈ Finset.Icc 1 M, ψ (q ^ e)) * ∑ d ∈ S₀, ψ d := by rw [hsum_e]
      _ ≤ (1 + ∑ e ∈ Finset.Icc 1 M, ψ (q ^ e)) *
            ∏ p ∈ P, (1 + ∑ e ∈ Finset.Icc 1 M, ψ (p ^ e)) :=
          mul_le_mul_of_nonneg_left (ih hP') hsum_q_nn

/-- Finite Euler-product exponential bound: if $\psi : \mathbb{N} \to \mathbb{R}_{\ge 0}$ is
multiplicative ($\psi(1) = 1$, $\psi(a b) = \psi(a)\psi(b)$ for coprime $a, b$) and satisfies
$\sum_{e=1}^M \psi(p^e) \le c(p)$ for all primes $p \le M$, then
$\sum_{r=1}^M \psi(r) \le \exp\bigl(\sum_{p \le M} c(p)\bigr)$. -/
theorem sum_Icc_multiplicative_le_exp_primesLE {ψ c : ℕ → ℝ} (hnn : ∀ r, 0 ≤ ψ r)
    (h1 : ψ 1 = 1) (hmul : ∀ {a b : ℕ}, a.Coprime b → ψ (a * b) = ψ a * ψ b) (M : ℕ)
    (hc : ∀ p : ℕ, p.Prime → p ≤ M → ∑ e ∈ Finset.Icc 1 M, ψ (p ^ e) ≤ c p) :
    ∑ r ∈ Finset.Icc 1 M, ψ r ≤ Real.exp (∑ p ∈ Nat.primesLE M, c p) := by
  have hfilt : Finset.Icc 1 M =
      (Finset.Icc 1 M).filter (fun r ↦ r.primeFactors ⊆ Nat.primesLE M) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun hr ↦ ⟨hr, fun p hp ↦ Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_dvd hr.1 (Nat.dvd_of_mem_primeFactors hp)).trans hr.2,
        Nat.prime_of_mem_primeFactors hp⟩⟩, fun hr ↦ hr.1⟩
  rw [hfilt]
  calc
    ∑ r ∈ (Finset.Icc 1 M).filter (fun r ↦ r.primeFactors ⊆ Nat.primesLE M), ψ r
        ≤ ∏ p ∈ Nat.primesLE M, (1 + ∑ e ∈ Finset.Icc 1 M, ψ (p ^ e)) :=
      sum_filter_primeFactors_subset_le_prod hnn h1 hmul M (Nat.primesLE M)
        fun _ hp ↦ Nat.prime_of_mem_primesLE hp
    _ ≤ ∏ p ∈ Nat.primesLE M, Real.exp (c p) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ add_nonneg zero_le_one
        (Finset.sum_nonneg fun _ _ ↦ hnn _)) fun p hp ↦ ?_
      have hp_mem := Nat.mem_primesLE.mp hp
      have hpc : 1 + ∑ e ∈ Finset.Icc 1 M, ψ (p ^ e) ≤ c p + 1 := by
        linarith [hc p hp_mem.2 hp_mem.1]
      exact hpc.trans (Real.add_one_le_exp (c p))
    _ = Real.exp (∑ p ∈ Nat.primesLE M, c p) := (Real.exp_sum _ _).symm

/-- Strict telescoping bound on prime reciprocal squares: $\sum_{p \le M} p^{-2} < 1$ for every
$M \in \mathbb{N}$. -/
theorem sum_primesLE_inv_sq_lt_one (M : ℕ) :
    ∑ p ∈ Nat.primesLE M, ((p : ℝ) ^ 2)⁻¹ < 1 := by
  rcases lt_or_ge M 2 with hM | hM
  · have h_empty : Nat.primesLE M = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have hp_mem := Nat.mem_primesLE.mp hp
      have := hp_mem.2.two_le
      omega
    rw [h_empty, Finset.sum_empty]
    exact zero_lt_one
  · have htele : ∑ m ∈ Finset.Icc 2 M, (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) = 1 - 1 / (M : ℝ) := by
      induction M, hM using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
          ext m
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hIcc, Finset.sum_insert (by simp), ih]
        push_cast
        ring
    have hsub : Nat.primesLE M ⊆ Finset.Icc 2 M := by
      intro p hp
      have hp_mem := Nat.mem_primesLE.mp hp
      exact Finset.mem_Icc.mpr ⟨hp_mem.2.two_le, hp_mem.1⟩
    have hle1 : ∑ p ∈ Nat.primesLE M, ((p : ℝ) ^ 2)⁻¹ ≤
        ∑ m ∈ Finset.Icc 2 M, ((m : ℝ) ^ 2)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    have hle2 : ∑ m ∈ Finset.Icc 2 M, ((m : ℝ) ^ 2)⁻¹ ≤
        ∑ m ∈ Finset.Icc 2 M, (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) := by
      refine Finset.sum_le_sum fun m hm ↦ ?_
      have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      have hm_pos : (0 : ℝ) < m := by linarith
      have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
      have hdiff : 1 / ((m : ℝ) - 1) - 1 / (m : ℝ) = 1 / ((m : ℝ) * ((m : ℝ) - 1)) := by
        field_simp [hm_pos.ne', hm1_pos.ne']
        ring
      rw [hdiff, one_div]
      refine inv_anti₀ (mul_pos hm_pos hm1_pos) ?_
      nlinarith
    have hlt3 : 1 - 1 / (M : ℝ) < 1 := by
      have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
      have hpos : (0 : ℝ) < 1 / (M : ℝ) := div_pos zero_lt_one hM_pos
      linarith
    exact (hle1.trans (hle2.trans htele.le)).trans_lt hlt3

/-- Telescoping bound on prime reciprocal squares: $\sum_{p \le M} p^{-2} \le 1$ for every
$M \in \mathbb{N}$. -/
theorem sum_Icc_primesLE_inv_sq_lt_one (M : ℕ) :
    ∑ p ∈ Nat.primesLE M, ((p : ℝ) ^ 2)⁻¹ ≤ 1 :=
  (sum_primesLE_inv_sq_lt_one M).le

/-- Finite Euler-product logarithmic-power bound: if $\psi : \mathbb{N} \to \mathbb{R}_{\ge 0}$ is
multiplicative ($\psi(1) = 1$, $\psi(a b) = \psi(a)\psi(b)$ for coprime $a, b$) and satisfies
$\sum_{e=1}^E \psi(p^e) \le \kappa / p + A / p^2$ for all primes $p$ and all $E \in \mathbb{N}$
with $\kappa, A \ge 0$, then for every $X \ge 2$,
$\sum_{r=1}^{\lfloor X \rfloor_+} \psi(r) \le e^{6\kappa + A} (\log X)^\kappa$. -/
theorem sum_Icc_multiplicative_le_rpow_log {ψ : ℕ → ℝ} (hnn : ∀ r, 0 ≤ ψ r)
    (h1 : ψ 1 = 1) (hmul : ∀ {a b : ℕ}, a.Coprime b → ψ (a * b) = ψ a * ψ b)
    {κ A : ℝ} (hκ : 0 ≤ κ) (hA : 0 ≤ A)
    (hp_bd : ∀ p : ℕ, p.Prime → ∀ E : ℕ, ∑ e ∈ Finset.Icc 1 E, ψ (p ^ e) ≤ κ / p + A / p ^ 2)
    {X : ℝ} (hX : 2 ≤ X) :
    ∑ r ∈ Finset.Icc 1 ⌊X⌋₊, ψ r ≤ Real.exp (6 * κ + A) * (Real.log X) ^ κ := by
  have hexp := sum_Icc_multiplicative_le_exp_primesLE hnn h1 hmul ⌊X⌋₊
    (c := fun p ↦ κ / (p : ℝ) + A / (p : ℝ) ^ 2)
    fun p hp _ ↦ hp_bd p hp ⌊X⌋₊
  have hsum_c : ∑ p ∈ Nat.primesLE ⌊X⌋₊, (κ / (p : ℝ) + A / (p : ℝ) ^ 2) =
      κ * (∑ p ∈ Nat.primesLE ⌊X⌋₊, (p : ℝ)⁻¹) +
        A * (∑ p ∈ Nat.primesLE ⌊X⌋₊, ((p : ℝ) ^ 2)⁻¹) := by
    simp_rw [div_eq_mul_inv]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hmertens : ∑ p ∈ Nat.primesLE ⌊X⌋₊, (p : ℝ)⁻¹ ≤ Real.log (Real.log X) + 6 :=
    _root_.Nat.sum_primesLE_floor_inv_le hX
  have hinv_sq : ∑ p ∈ Nat.primesLE ⌊X⌋₊, ((p : ℝ) ^ 2)⁻¹ ≤ 1 :=
    sum_Icc_primesLE_inv_sq_lt_one ⌊X⌋₊
  have hexp_le : ∑ p ∈ Nat.primesLE ⌊X⌋₊, (κ / (p : ℝ) + A / (p : ℝ) ^ 2) ≤
      6 * κ + A + Real.log (Real.log X) * κ := by
    rw [hsum_c]
    nlinarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  calc
    ∑ r ∈ Finset.Icc 1 ⌊X⌋₊, ψ r
        ≤ Real.exp (∑ p ∈ Nat.primesLE ⌊X⌋₊, (κ / (p : ℝ) + A / (p : ℝ) ^ 2)) := hexp
    _ ≤ Real.exp (6 * κ + A + Real.log (Real.log X) * κ) := Real.exp_le_exp.mpr hexp_le
    _ = Real.exp (6 * κ + A) * Real.exp (Real.log (Real.log X) * κ) := Real.exp_add _ _
    _ = Real.exp (6 * κ + A) * (Real.log X) ^ κ := by
      rw [Real.rpow_def_of_pos hlogX_pos]

end PaperLib.Nat

namespace PaperLib

/-! ### Shared Prime-Power Geometric and Schmidt--Stewart Tail Helpers -/

private lemma sum_Icc_two_inv_pow_le {p : ℕ} (hp : p.Prime) (K : ℕ) :
    ∑ m ∈ Finset.Icc 2 K, ((p : ℝ) ^ m)⁻¹ ≤ 2 / (p : ℝ) ^ 2 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  rcases lt_or_ge K 2 with hK | hK
  · have h_empty : Finset.Icc 2 K = ∅ := Finset.Icc_eq_empty (by omega)
    rw [h_empty, Finset.sum_empty]
    positivity
  · have himg : Finset.Icc 2 K = (Finset.range (K - 1)).image (· + 2) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hm
        exact ⟨m - 2, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩
        omega
    rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
    have hterm : ∀ j ∈ Finset.range (K - 1),
        ((p : ℝ) ^ (j + 2))⁻¹ = ((p : ℝ) ^ 2)⁻¹ * ((p : ℝ)⁻¹) ^ j := by
      intro j _
      rw [pow_add, mul_inv, mul_comm (((p : ℝ) ^ j)⁻¹), inv_pow]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hgeom : ∑ j ∈ Finset.range (K - 1), ((p : ℝ)⁻¹) ^ j ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
      rw [geom_sum_eq hinv_lt.ne]
      have hpos : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr hinv_lt
      have hpow_nn : 0 ≤ ((p : ℝ)⁻¹) ^ (K - 1) := by positivity
      rw [← neg_div_neg_eq, neg_sub, neg_sub]
      calc
        (1 - ((p : ℝ)⁻¹) ^ (K - 1)) / (1 - (p : ℝ)⁻¹) ≤ 1 / (1 - (p : ℝ)⁻¹) :=
          div_le_div_of_nonneg_right (by linarith) hpos.le
        _ = (1 - (p : ℝ)⁻¹)⁻¹ := one_div _
    calc
      ((p : ℝ) ^ 2)⁻¹ * ∑ j ∈ Finset.range (K - 1), ((p : ℝ)⁻¹) ^ j
          ≤ ((p : ℝ) ^ 2)⁻¹ * (1 - (p : ℝ)⁻¹)⁻¹ := by gcongr
      _ = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
          field_simp [hp_pos.ne', (show (p : ℝ) - 1 ≠ 0 by linarith)]
      _ ≤ 2 / (p : ℝ) ^ 2 := by
          have hp1_pos : 0 < (p : ℝ) - 1 := by linarith
          rw [div_le_div_iff₀ (mul_pos hp_pos hp1_pos) (sq_pos_of_pos hp_pos)]
          nlinarith

private lemma schmidtStewart_block_exp_eq {D m e : ℕ} (hD : 1 ≤ D) (hm : 1 ≤ m)
    (he : e ∈ Finset.Icc (D * (m - 1) + 1) (D * m)) :
    (D - 1) * e / D = e - m ∧ m ≤ e := by
  rw [Finset.mem_Icc] at he
  have hme : m ≤ e := by
    have hmul : m - 1 ≤ D * (m - 1) := Nat.le_mul_of_pos_left _ hD
    omega
  have hD_pos : 0 < D := by omega
  have he1 : D * (m - 1) + 1 ≤ e := he.1
  have he2 : e ≤ D * m := he.2
  have hlow : (e - m) * D ≤ (D - 1) * e := by
    zify [hD, hme] at he2 ⊢
    nlinarith
  have hhigh : (D - 1) * e < (e - m + 1) * D := by
    zify [hD, hme, hm] at he1 ⊢
    nlinarith
  have hdiv1 : e - m ≤ (D - 1) * e / D := (Nat.le_div_iff_mul_le hD_pos).mpr hlow
  have hdiv2 : (D - 1) * e / D < e - m + 1 := (Nat.div_lt_iff_lt_mul hD_pos).mpr hhigh
  exact ⟨by omega, hme⟩

private lemma sum_Icc_schmidtStewart_tail_le {D p : ℕ} (hD : 1 ≤ D) (hp : p.Prime) (E : ℕ) :
    ∑ e ∈ Finset.Icc (D + 1) E,
      ((D : ℝ) * ((p ^ ((D - 1) * e / D) : ℕ) : ℝ)) / (p : ℝ) ^ e ≤
      2 * (D : ℝ) ^ 2 / (p : ℝ) ^ 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hD_pos : 0 < D := by omega
  let blk : ℕ → Finset ℕ := fun m ↦ Finset.Icc (D * (m - 1) + 1) (D * m)
  have hsub : Finset.Icc (D + 1) E ⊆ (Finset.Icc 2 (E + 1)).biUnion blk := by
    intro e he
    rw [Finset.mem_Icc] at he
    refine Finset.mem_biUnion.mpr ⟨(e - 1) / D + 1, Finset.mem_Icc.mpr ⟨?_, ?_⟩,
      Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
    · have h1 : 1 ≤ (e - 1) / D := (Nat.le_div_iff_mul_le hD_pos).mpr (by omega)
      omega
    · have hle : (e - 1) / D ≤ e - 1 := Nat.div_le_self (e - 1) D
      omega
    · rw [Nat.add_sub_cancel]
      have hmul : D * ((e - 1) / D) ≤ e - 1 := Nat.mul_div_le (e - 1) D
      omega
    · have hlt : e - 1 < ((e - 1) / D) * D + D := Nat.lt_div_mul_add hD_pos
      have he1 : 1 ≤ e := by omega
      zify [he1] at hlt ⊢
      nlinarith
  have hdisj : ((Finset.Icc 2 (E + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint blk := by
    intro m₁ _ m₂ _ hne
    change Disjoint (blk m₁) (blk m₂)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [blk, Finset.mem_Icc] at he₁ he₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmul : D * m₁ ≤ D * (m₂ - 1) := Nat.mul_le_mul_left D (by omega)
      omega
    · have hmul : D * m₂ ≤ D * (m₁ - 1) := Nat.mul_le_mul_left D (by omega)
      omega
  have hblk_sum : ∀ m ∈ Finset.Icc 2 (E + 1),
      ∑ e ∈ blk m, ((D : ℝ) * ((p ^ ((D - 1) * e / D) : ℕ) : ℝ)) / (p : ℝ) ^ e =
        (D : ℝ) ^ 2 * ((p : ℝ) ^ m)⁻¹ := by
    intro m hm
    have hm1 : 1 ≤ m := by
      have := (Finset.mem_Icc.mp hm).1
      omega
    have hterm : ∀ e ∈ blk m,
        ((D : ℝ) * ((p ^ ((D - 1) * e / D) : ℕ) : ℝ)) / (p : ℝ) ^ e =
          (D : ℝ) * ((p : ℝ) ^ m)⁻¹ := by
      intro e he
      obtain ⟨hexp, hme⟩ := schmidtStewart_block_exp_eq hD hm1 he
      rw [hexp, Nat.cast_pow]
      have hpow : (p : ℝ) ^ e = (p : ℝ) ^ (e - m) * (p : ℝ) ^ m := by
        rw [← pow_add, Nat.sub_add_cancel hme]
      rw [hpow]
      field_simp [hp_pos.ne']
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard : (blk m).card = D := by
      simp only [blk, Nat.card_Icc]
      have hle : D * (m - 1) ≤ D * m := Nat.mul_le_mul_left D (by omega)
      zify [hle, show 1 ≤ D * m + 1 by omega, show D * (m - 1) + 1 ≤ D * m + 1 by omega, hm1]
      ring
    rw [hcard]
    ring
  calc
    ∑ e ∈ Finset.Icc (D + 1) E,
        ((D : ℝ) * ((p ^ ((D - 1) * e / D) : ℕ) : ℝ)) / (p : ℝ) ^ e
        ≤ ∑ e ∈ (Finset.Icc 2 (E + 1)).biUnion blk,
            ((D : ℝ) * ((p ^ ((D - 1) * e / D) : ℕ) : ℝ)) / (p : ℝ) ^ e :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = ∑ m ∈ Finset.Icc 2 (E + 1),
          ∑ e ∈ blk m, ((D : ℝ) * ((p ^ ((D - 1) * e / D) : ℕ) : ℝ)) / (p : ℝ) ^ e :=
        Finset.sum_biUnion hdisj
    _ = ∑ m ∈ Finset.Icc 2 (E + 1), (D : ℝ) ^ 2 * ((p : ℝ) ^ m)⁻¹ :=
        Finset.sum_congr rfl hblk_sum
    _ = (D : ℝ) ^ 2 * ∑ m ∈ Finset.Icc 2 (E + 1), ((p : ℝ) ^ m)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ (D : ℝ) ^ 2 * (2 / (p : ℝ) ^ 2) := by
        gcongr
        exact sum_Icc_two_inv_pow_le hp (E + 1)
    _ = 2 * (D : ℝ) ^ 2 / (p : ℝ) ^ 2 := by ring

private lemma sum_Icc_split_le {g : ℕ → ℝ} (hg : ∀ e, 0 ≤ g e) (k E : ℕ) :
    ∑ e ∈ Finset.Icc 1 E, g e ≤
      (∑ e ∈ Finset.Icc 1 k, g e) + (∑ e ∈ Finset.Icc (k + 1) E, g e) := by
  have hsub : Finset.Icc 1 E ⊆ Finset.Icc 1 k ∪ Finset.Icc (k + 1) E := by
    intro e he
    rw [Finset.mem_Icc] at he
    rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) E) := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rw [Finset.mem_Icc] at he₁ he₂
    omega
  calc
    ∑ e ∈ Finset.Icc 1 E, g e
        ≤ ∑ e ∈ Finset.Icc 1 k ∪ Finset.Icc (k + 1) E, g e :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hg _
    _ = (∑ e ∈ Finset.Icc 1 k, g e) + (∑ e ∈ Finset.Icc (k + 1) E, g e) :=
      Finset.sum_union hdisj

end PaperLib

namespace PaperLib.Polynomial

open _root_.Polynomial

/-! ### Univariate Exponent and Euler-Product Reciprocal Root-Sum Bounds -/

/-- Logarithmic exponent $\chi(D)$ in the univariate reciprocal modular root-sum bound:
$\chi(2) = 2$, $\chi(3) = 3$, and $\chi(D) = D^2$ otherwise. This gives the sharp exponent $D$
for $D \in \{1, 2, 3\}$ and the non-sharp Schmidt--Stewart exponent $D^2$ for $D \ge 4$. -/
@[expose]
def rootSumExp (D : ℕ) : ℕ :=
  if D = 2 then 2 else if D = 3 then 3 else D ^ 2

/-- Definitional unfolding of `PaperLib.Polynomial.rootSumExp`. -/
lemma rootSumExp_def (D : ℕ) :
    rootSumExp D = if D = 2 then 2 else if D = 3 then 3 else D ^ 2 :=
  rfl

/-- At degree $D = 1$, `PaperLib.Polynomial.rootSumExp 1 = 1`. -/
@[simp, grind =]
lemma rootSumExp_one : rootSumExp 1 = 1 := by
  rw [rootSumExp_def]
  norm_num

/-- At degree $D = 2$, `PaperLib.Polynomial.rootSumExp 2 = 2`. -/
@[simp, grind =]
lemma rootSumExp_two : rootSumExp 2 = 2 := by
  rw [rootSumExp_def]
  norm_num

/-- At degree $D = 3$, `PaperLib.Polynomial.rootSumExp 3 = 3`. -/
@[simp, grind =]
lemma rootSumExp_three : rootSumExp 3 = 3 := by
  rw [rootSumExp_def]
  norm_num

/-- For every degree $D \ge 4$, `PaperLib.Polynomial.rootSumExp D = D ^ 2`. -/
lemma rootSumExp_of_four_le {D : ℕ} (hD : 4 ≤ D) : rootSumExp D = D ^ 2 := by
  rw [rootSumExp_def]
  have h2 : D ≠ 2 := by omega
  have h3 : D ≠ 3 := by omega
  simp [h2, h3]

private lemma sum_Icc_modRootCount_prime_pow_deg_one {f : ℤ[X]} (hf : f.Monic)
    (hdeg : f.degree = ((1 : ℕ) : WithBot ℕ)) {p : ℕ} (hp : p.Prime) (E : ℕ) :
    ∑ e ∈ Finset.Icc 1 E, (modRootCount f (p ^ e) : ℝ) / (p : ℝ) ^ e ≤
      (1 : ℝ) / p + 2 / (p : ℝ) ^ 2 := by
  have hdeg1 : f.degree = 1 := by simpa using hdeg
  have hterm : ∀ e ∈ Finset.Icc 1 E,
      (modRootCount f (p ^ e) : ℝ) / (p : ℝ) ^ e =
        ((1 : ℝ) * ((p ^ ((1 - 1) * e / 1) : ℕ) : ℝ)) / (p : ℝ) ^ e := by
    intro e _
    have hpe : 1 ≤ p ^ e := Nat.one_le_pow e p hp.pos
    rw [modRootCount_eq_one_of_monic_degree_one hf hdeg1 hpe]
    simp
  rw [Finset.sum_congr rfl hterm]
  have hsplit := sum_Icc_split_le
    (g := fun e ↦ ((1 : ℝ) * ((p ^ ((1 - 1) * e / 1) : ℕ) : ℝ)) / (p : ℝ) ^ e)
    (fun _ ↦ by positivity) 1 E
  rw [show (1 + 1 : ℕ) = 2 from rfl] at hsplit
  have hhead : ∑ e ∈ Finset.Icc 1 1,
      ((1 : ℝ) * ((p ^ ((1 - 1) * e / 1) : ℕ) : ℝ)) / (p : ℝ) ^ e = (1 : ℝ) / p := by
    simp
  have htail := sum_Icc_schmidtStewart_tail_le (D := 1) le_rfl hp E
  have htail' : ∑ e ∈ Finset.Icc 2 E,
      ((1 : ℝ) * ((p ^ ((1 - 1) * e / 1) : ℕ) : ℝ)) / (p : ℝ) ^ e ≤ 2 / (p : ℝ) ^ 2 := by
    simpa using htail
  exact hsplit.trans (by rw [hhead]; exact add_le_add le_rfl htail')

private lemma sum_Icc_modRootCount_prime_pow_deg_two {f : ℤ[X]} (hf : f.Monic)
    (hdeg : f.degree = ((2 : ℕ) : WithBot ℕ)) {p : ℕ} (hp : p.Prime) (E : ℕ) :
    ∑ e ∈ Finset.Icc 1 E, (modRootCount f (p ^ e) : ℝ) / (p : ℝ) ^ e ≤
      (2 : ℝ) / p + 8 / (p : ℝ) ^ 2 := by
  have hdeg2 : f.degree = 2 := by simpa using hdeg
  have hf_nz : f.map (Int.castRingHom (ZMod p)) ≠ 0 :=
    map_intCastRingHom_zmod_ne_zero_of_monic hf hp.one_lt
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  by_cases hdisc : (p : ℤ) ∣ f.discr
  · have hsplit := sum_Icc_split_le
      (g := fun e ↦ (modRootCount f (p ^ e) : ℝ) / (p : ℝ) ^ e)
      (fun _ ↦ by positivity) 2 E
    rw [show (2 + 1 : ℕ) = 3 from rfl] at hsplit
    have h1 : (modRootCount f p : ℝ) / p ≤ 1 / (p : ℝ) := by
      have hc := modRootCount_prime_pow_le_pow_pred_of_degree_two hdeg2 hp hf_nz hdisc
        (e := 1) le_rfl
      simp only [pow_one, Nat.sub_self, pow_zero] at hc
      have hcr : (modRootCount f p : ℝ) ≤ 1 := by exact_mod_cast hc
      gcongr
    have h2 : (modRootCount f (p ^ 2) : ℝ) / (p : ℝ) ^ 2 ≤ 1 / (p : ℝ) := by
      have hc := modRootCount_prime_pow_le_pow_pred_of_degree_two hdeg2 hp hf_nz hdisc
        (e := 2) (by norm_num)
      simp only [Nat.reduceSub, pow_one] at hc
      have hcr : (modRootCount f (p ^ 2) : ℝ) ≤ p := by exact_mod_cast hc
      calc
        (modRootCount f (p ^ 2) : ℝ) / (p : ℝ) ^ 2 ≤ (p : ℝ) / (p : ℝ) ^ 2 := by gcongr
        _ = 1 / (p : ℝ) := by field_simp [hp_pos.ne']
    have hhead : ∑ e ∈ Finset.Icc 1 2, (modRootCount f (p ^ e) : ℝ) / (p : ℝ) ^ e ≤
        2 / (p : ℝ) := by
      have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
      rw [hIcc, Finset.sum_pair (by decide)]
      simp only [pow_one]
      calc
        (modRootCount f p : ℝ) / (p : ℝ) + (modRootCount f (p ^ 2) : ℝ) / (p : ℝ) ^ 2
            ≤ 1 / (p : ℝ) + 1 / (p : ℝ) := add_le_add h1 h2
        _ = 2 / (p : ℝ) := by ring
    have htail_le : ∑ e ∈ Finset.Icc 3 E, (modRootCount f (p ^ e) : ℝ) / (p : ℝ) ^ e ≤
        ∑ e ∈ Finset.Icc 3 E,
          ((2 : ℝ) * ((p ^ ((2 - 1) * e / 2) : ℕ) : ℝ)) / (p : ℝ) ^ e := by
      refine Finset.sum_le_sum fun e _ ↦ ?_
      have hc := modRootCount_prime_pow_le_schmidtStewart (by norm_num : 1 ≤ 2) hdeg hp hf_nz e
      have hcr : (modRootCount f (p ^ e) : ℝ) ≤ (2 : ℝ) * ((p ^ ((2 - 1) * e / 2) : ℕ) : ℝ) := by
        exact_mod_cast hc
      gcongr
    have htail : ∑ e ∈ Finset.Icc 3 E, (modRootCount f (p ^ e) : ℝ) / (p : ℝ) ^ e ≤
        8 / (p : ℝ) ^ 2 := by
      calc
        ∑ e ∈ Finset.Icc 3 E, (modRootCount f (p ^ e) : ℝ) / (p : ℝ) ^ e
            ≤ ∑ e ∈ Finset.Icc 3 E,
                ((2 : ℝ) * ((p ^ ((2 - 1) * e / 2) : ℕ) : ℝ)) / (p : ℝ) ^ e := htail_le
        _ ≤ 2 * (2 : ℝ) ^ 2 / (p : ℝ) ^ 2 :=
            sum_Icc_schmidtStewart_tail_le (D := 2) (by norm_num) hp E
        _ = 8 / (p : ℝ) ^ 2 := by ring
    calc
      ∑ e ∈ Finset.Icc 1 E, (modRootCount f (p ^ e) : ℝ) / (p : ℝ) ^ e
          ≤ ∑ e ∈ Finset.Icc 1 2, (modRootCount f (p ^ e) : ℝ) / (p : ℝ) ^ e +
              ∑ e ∈ Finset.Icc 3 E, (modRootCount f (p ^ e) : ℝ) / (p : ℝ) ^ e := hsplit
      _ ≤ 2 / (p : ℝ) + 8 / (p : ℝ) ^ 2 := add_le_add hhead htail
  · have hle1 : ∑ e ∈ Finset.Icc 1 E, (modRootCount f (p ^ e) : ℝ) / (p : ℝ) ^ e ≤
        2 * ∑ e ∈ Finset.Icc 1 E,
          ((1 : ℝ) * ((p ^ ((1 - 1) * e / 1) : ℕ) : ℝ)) / (p : ℝ) ^ e := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e he ↦ ?_
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
      have hc := modRootCount_prime_pow_le_two_of_degree_two hdeg2 hp hf_nz hdisc he1
      have hcr : (modRootCount f (p ^ e) : ℝ) ≤ 2 := by exact_mod_cast hc
      simp only [Nat.sub_self, zero_mul, Nat.div_one, pow_zero, Nat.cast_one, mul_one]
      rw [mul_div_assoc', mul_one]
      gcongr
    have hsplit := sum_Icc_split_le
      (g := fun e ↦ ((1 : ℝ) * ((p ^ ((1 - 1) * e / 1) : ℕ) : ℝ)) / (p : ℝ) ^ e)
      (fun _ ↦ by positivity) 1 E
    rw [show (1 + 1 : ℕ) = 2 from rfl] at hsplit
    have hhead : ∑ e ∈ Finset.Icc 1 1,
        ((1 : ℝ) * ((p ^ ((1 - 1) * e / 1) : ℕ) : ℝ)) / (p : ℝ) ^ e = (1 : ℝ) / p := by
      simp
    have htail : ∑ e ∈ Finset.Icc 2 E,
        ((1 : ℝ) * ((p ^ ((1 - 1) * e / 1) : ℕ) : ℝ)) / (p : ℝ) ^ e ≤ 2 / (p : ℝ) ^ 2 := by
      simpa using sum_Icc_schmidtStewart_tail_le (D := 1) le_rfl hp E
    calc
      ∑ e ∈ Finset.Icc 1 E, (modRootCount f (p ^ e) : ℝ) / (p : ℝ) ^ e
          ≤ 2 * ∑ e ∈ Finset.Icc 1 E,
              ((1 : ℝ) * ((p ^ ((1 - 1) * e / 1) : ℕ) : ℝ)) / (p : ℝ) ^ e := hle1
      _ ≤ 2 * (1 / (p : ℝ) + 2 / (p : ℝ) ^ 2) := by linarith
      _ = 2 / (p : ℝ) + 4 / (p : ℝ) ^ 2 := by ring
      _ ≤ 2 / (p : ℝ) + 8 / (p : ℝ) ^ 2 := by
          refine add_le_add le_rfl ?_
          gcongr
          norm_num

private lemma sum_Icc_modRootCount_prime_pow_deg_three {f : ℤ[X]} (hf : f.Monic)
    (hdeg : f.degree = ((3 : ℕ) : WithBot ℕ)) {p : ℕ} (hp : p.Prime) (E : ℕ) :
    ∑ e ∈ Finset.Icc 1 E, (modRootCount f (p ^ e) : ℝ) / (p : ℝ) ^ e ≤
      (3 : ℝ) / p + 23 / (p : ℝ) ^ 2 := by
  have hdeg3 : f.degree = 3 := by simpa using hdeg
  have hf_nz : f.map (Int.castRingHom (ZMod p)) ≠ 0 :=
    map_intCastRingHom_zmod_ne_zero_of_monic hf hp.one_lt
  have hsplit := sum_Icc_split_le
    (g := fun e ↦ (modRootCount f (p ^ e) : ℝ) / (p : ℝ) ^ e)
    (fun _ ↦ by positivity) 3 E
  rw [show (3 + 1 : ℕ) = 4 from rfl] at hsplit
  have hhead : ∑ e ∈ Finset.Icc 1 3, (modRootCount f (p ^ e) : ℝ) / (p : ℝ) ^ e ≤
      3 / (p : ℝ) + 5 / (p : ℝ) ^ 2 := by
    have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp only [pow_one]
    have hcub := modRootCount_prime_pow_cubic_sum_le hdeg3 hp hf_nz
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hp_pos : (0 : ℝ) < p := by linarith
    have hp3_le : 3 / (p : ℝ) ^ 3 ≤ 2 / (p : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (pow_pos hp_pos 3) (sq_pos_of_pos hp_pos)]
      nlinarith [sq_nonneg (p : ℝ)]
    calc
      (modRootCount f p : ℝ) / (p : ℝ) +
          ((modRootCount f (p ^ 2) : ℝ) / (p : ℝ) ^ 2 +
            (modRootCount f (p ^ 3) : ℝ) / (p : ℝ) ^ 3)
          = (modRootCount f p : ℝ) / (p : ℝ) + (modRootCount f (p ^ 2) : ℝ) / (p : ℝ) ^ 2 +
              (modRootCount f (p ^ 3) : ℝ) / (p : ℝ) ^ 3 := by ring
      _ ≤ 3 / (p : ℝ) + 3 / (p : ℝ) ^ 2 + 3 / (p : ℝ) ^ 3 := hcub
      _ ≤ 3 / (p : ℝ) + 3 / (p : ℝ) ^ 2 + 2 / (p : ℝ) ^ 2 := by linarith
      _ = 3 / (p : ℝ) + 5 / (p : ℝ) ^ 2 := by ring
  have htail_le : ∑ e ∈ Finset.Icc 4 E, (modRootCount f (p ^ e) : ℝ) / (p : ℝ) ^ e ≤
      ∑ e ∈ Finset.Icc 4 E,
        ((3 : ℝ) * ((p ^ ((3 - 1) * e / 3) : ℕ) : ℝ)) / (p : ℝ) ^ e := by
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have hc := modRootCount_prime_pow_le_schmidtStewart (by norm_num : 1 ≤ 3) hdeg hp hf_nz e
    have hcr : (modRootCount f (p ^ e) : ℝ) ≤ (3 : ℝ) * ((p ^ ((3 - 1) * e / 3) : ℕ) : ℝ) := by
      exact_mod_cast hc
    gcongr
  have htail : ∑ e ∈ Finset.Icc 4 E, (modRootCount f (p ^ e) : ℝ) / (p : ℝ) ^ e ≤
      18 / (p : ℝ) ^ 2 := by
    calc
      ∑ e ∈ Finset.Icc 4 E, (modRootCount f (p ^ e) : ℝ) / (p : ℝ) ^ e
          ≤ ∑ e ∈ Finset.Icc 4 E,
              ((3 : ℝ) * ((p ^ ((3 - 1) * e / 3) : ℕ) : ℝ)) / (p : ℝ) ^ e := htail_le
      _ ≤ 2 * (3 : ℝ) ^ 2 / (p : ℝ) ^ 2 :=
          sum_Icc_schmidtStewart_tail_le (D := 3) (by norm_num) hp E
      _ = 18 / (p : ℝ) ^ 2 := by ring
  calc
    ∑ e ∈ Finset.Icc 1 E, (modRootCount f (p ^ e) : ℝ) / (p : ℝ) ^ e
        ≤ ∑ e ∈ Finset.Icc 1 3, (modRootCount f (p ^ e) : ℝ) / (p : ℝ) ^ e +
            ∑ e ∈ Finset.Icc 4 E, (modRootCount f (p ^ e) : ℝ) / (p : ℝ) ^ e := hsplit
    _ ≤ (3 / (p : ℝ) + 5 / (p : ℝ) ^ 2) + 18 / (p : ℝ) ^ 2 := add_le_add hhead htail
    _ = 3 / (p : ℝ) + 23 / (p : ℝ) ^ 2 := by ring

private lemma sum_Icc_modRootCount_prime_pow_deg_ge_four {D : ℕ} (hD : 4 ≤ D) {f : ℤ[X]}
    (hf : f.Monic) (hdeg : f.degree = (D : WithBot ℕ)) {p : ℕ} (hp : p.Prime) (E : ℕ) :
    ∑ e ∈ Finset.Icc 1 E, (modRootCount f (p ^ e) : ℝ) / (p : ℝ) ^ e ≤
      (D : ℝ) ^ 2 / p + (2 * (D : ℝ) ^ 2) / (p : ℝ) ^ 2 := by
  have hD1 : 1 ≤ D := by omega
  have hf_nz : f.map (Int.castRingHom (ZMod p)) ≠ 0 :=
    map_intCastRingHom_zmod_ne_zero_of_monic hf hp.one_lt
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hle_sch : ∀ K : ℕ, ∑ e ∈ Finset.Icc K E, (modRootCount f (p ^ e) : ℝ) / (p : ℝ) ^ e ≤
      ∑ e ∈ Finset.Icc K E,
        ((D : ℝ) * ((p ^ ((D - 1) * e / D) : ℕ) : ℝ)) / (p : ℝ) ^ e := by
    intro K
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have hc := modRootCount_prime_pow_le_schmidtStewart hD1 hdeg hp hf_nz e
    have hcr : (modRootCount f (p ^ e) : ℝ) ≤ (D : ℝ) * ((p ^ ((D - 1) * e / D) : ℕ) : ℝ) := by
      exact_mod_cast hc
    gcongr
  have hsplit := sum_Icc_split_le
    (g := fun e ↦ (modRootCount f (p ^ e) : ℝ) / (p : ℝ) ^ e)
    (fun _ ↦ by positivity) D E
  have hhead : ∑ e ∈ Finset.Icc 1 D, (modRootCount f (p ^ e) : ℝ) / (p : ℝ) ^ e ≤
      (D : ℝ) ^ 2 / p := by
    have hle1 : ∑ e ∈ Finset.Icc 1 D, (modRootCount f (p ^ e) : ℝ) / (p : ℝ) ^ e ≤
        ∑ _ ∈ Finset.Icc 1 D, (D : ℝ) / p := by
      refine Finset.sum_le_sum fun e he ↦ ?_
      have he' : e ∈ Finset.Icc (D * (1 - 1) + 1) (D * 1) := by simpa using he
      obtain ⟨hexp, _⟩ := schmidtStewart_block_exp_eq hD1 le_rfl he'
      have hc := modRootCount_prime_pow_le_schmidtStewart hD1 hdeg hp hf_nz e
      rw [hexp] at hc
      have hcr : (modRootCount f (p ^ e) : ℝ) ≤ (D : ℝ) * (p : ℝ) ^ (e - 1) := by
        exact_mod_cast hc
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
      have hpow : (p : ℝ) ^ e = (p : ℝ) ^ (e - 1) * (p : ℝ) := by
        rw [← pow_succ, Nat.sub_add_cancel he1]
      calc
        (modRootCount f (p ^ e) : ℝ) / (p : ℝ) ^ e
            ≤ ((D : ℝ) * (p : ℝ) ^ (e - 1)) / ((p : ℝ) ^ (e - 1) * (p : ℝ)) := by
              rw [← hpow]
              gcongr
        _ = (D : ℝ) / p := by field_simp [hp_pos.ne']
    calc
      ∑ e ∈ Finset.Icc 1 D, (modRootCount f (p ^ e) : ℝ) / (p : ℝ) ^ e
          ≤ ∑ _ ∈ Finset.Icc 1 D, (D : ℝ) / p := hle1
      _ = (D : ℝ) ^ 2 / p := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have hcard : D + 1 - 1 = D := by omega
          rw [hcard]
          ring
  have htail := (hle_sch (D + 1)).trans (sum_Icc_schmidtStewart_tail_le hD1 hp E)
  linarith

/-- **Univariate Euler-product reciprocal root-sum bound**: for every degree $D \ge 1$, there
exists a constant $C > 0$ depending only on $D$ such that for every monic polynomial
$f \in \mathbb{Z}[X]$ with $\deg f = D$ and every real number $X \ge 2$,
$\sum_{r=1}^{\lfloor X \rfloor_+} \frac{n_f(r)}{r} \le C (\log X)^{\chi(D)}$, where
$\chi$ is `PaperLib.Polynomial.rootSumExp`. -/
theorem sum_Icc_modRootCount_div_le :
    ∀ D : ℕ, 1 ≤ D → ∃ C : ℝ, 0 < C ∧ ∀ (f : ℤ[X]), f.Monic → f.degree = (D : WithBot ℕ) →
      ∀ X : ℝ, 2 ≤ X →
        ∑ r ∈ Finset.Icc 1 ⌊X⌋₊, (modRootCount f r : ℝ) / (r : ℝ) ≤
          C * (Real.log X) ^ rootSumExp D := by
  intro D hD
  let A : ℝ :=
    if D = 1 then 2 else if D = 2 then 8 else if D = 3 then 23 else 2 * (D : ℝ) ^ 2
  have hA : 0 ≤ A := by
    dsimp [A]
    split_ifs <;> positivity
  refine ⟨Real.exp (6 * (rootSumExp D : ℝ) + A), Real.exp_pos _, fun f hf hdeg X hX ↦ ?_⟩
  let ψ : ℕ → ℝ := fun r ↦ (modRootCount f r : ℝ) / (r : ℝ)
  have hnn : ∀ r, 0 ≤ ψ r := fun r ↦ by dsimp [ψ]; positivity
  have h1 : ψ 1 = 1 := by simp [ψ, modRootCount_one]
  have hmul : ∀ {a b : ℕ}, a.Coprime b → ψ (a * b) = ψ a * ψ b := by
    intro a b hcop
    dsimp [ψ]
    rw [modRootCount_mul_of_coprime f hcop]
    push_cast
    ring
  have hp_bd : ∀ p : ℕ, p.Prime → ∀ E : ℕ,
      ∑ e ∈ Finset.Icc 1 E, ψ (p ^ e) ≤ (rootSumExp D : ℝ) / p + A / p ^ 2 := by
    intro p hp E
    have hterm : ∀ e ∈ Finset.Icc 1 E,
        ψ (p ^ e) = (modRootCount f (p ^ e) : ℝ) / (p : ℝ) ^ e := by
      intro e _
      simp [ψ]
    rw [Finset.sum_congr rfl hterm]
    rcases (by omega : D = 1 ∨ D = 2 ∨ D = 3 ∨ 4 ≤ D) with rfl | rfl | rfl | hD4
    · simpa [A, rootSumExp_one] using sum_Icc_modRootCount_prime_pow_deg_one hf hdeg hp E
    · simpa [A, rootSumExp_two] using sum_Icc_modRootCount_prime_pow_deg_two hf hdeg hp E
    · simpa [A, rootSumExp_three] using sum_Icc_modRootCount_prime_pow_deg_three hf hdeg hp E
    · have h2 : D ≠ 2 := by omega
      have h3 : D ≠ 3 := by omega
      have h1' : D ≠ 1 := by omega
      simp only [A, h1', h2, h3, ↓reduceIte, rootSumExp_of_four_le hD4, Nat.cast_pow]
      exact sum_Icc_modRootCount_prime_pow_deg_ge_four hD4 hf hdeg hp E
  have hbound := PaperLib.Nat.sum_Icc_multiplicative_le_rpow_log hnn h1 hmul
    (Nat.cast_nonneg (rootSumExp D)) hA hp_bd hX
  simpa [ψ, Real.rpow_natCast] using hbound

/-- At degree $D = 4$, `PaperLib.Polynomial.rootSumExp 4 = 16`. -/
theorem rootSumExp_four : rootSumExp 4 = 16 := by
  rw [rootSumExp_of_four_le (le_refl 4)]
  norm_num

/-- Concrete univariate reciprocal root-sum evaluation for $X^2 - 1$ up to $X = 3$:
$\sum_{r=1}^3 n_{X^2-1}(r)/r = 13/6$. -/
theorem sum_Icc_modRootCount_X_sq_sub_one_div_three :
    ∑ r ∈ Finset.Icc 1 ⌊(3 : ℝ)⌋₊, (modRootCount (X ^ 2 - 1 : ℤ[X]) r : ℝ) / (r : ℝ) = 13 / 6 := by
  have hfl : ⌊(3 : ℝ)⌋₊ = 3 := by norm_num
  have h1 : modRootCount (X ^ 2 - 1 : ℤ[X]) 1 = 1 := modRootCount_one _
  have h2 : modRootCount (X ^ 2 - 1 : ℤ[X]) 2 = 1 := by
    rw [modRootCount_eq_card_range]
    simp only [eval_sub, eval_pow, eval_X, eval_one]
    decide
  have h3 : modRootCount (X ^ 2 - 1 : ℤ[X]) 3 = 2 := by
    rw [modRootCount_eq_card_range]
    simp only [eval_sub, eval_pow, eval_X, eval_one]
    decide
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hfl, hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide), h1, h2, h3]
  norm_num

/-- Concrete application of `PaperLib.Polynomial.sum_Icc_modRootCount_div_le` to $X^2 - 1$,
yielding an $O((\log X)^2)$ bound for $X \ge 2$. -/
theorem sum_Icc_modRootCount_X_sq_sub_one_div_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ∑ r ∈ Finset.Icc 1 ⌊x⌋₊, (modRootCount (X ^ 2 - 1 : ℤ[X]) r : ℝ) / (r : ℝ) ≤
        C * (Real.log x) ^ 2 := by
  obtain ⟨C, hC, hbd⟩ := sum_Icc_modRootCount_div_le 2 (by norm_num)
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have hmon : (X ^ 2 - 1 : ℤ[X]).Monic := by
    simpa only [map_one] using monic_X_pow_sub_C (1 : ℤ) (n := 2) (by norm_num)
  have hdeg : (X ^ 2 - 1 : ℤ[X]).degree = ((2 : ℕ) : WithBot ℕ) := by
    simpa only [map_one] using degree_X_pow_sub_C (R := ℤ) (n := 2) (by norm_num) 1
  simpa [rootSumExp_two] using hbd (X ^ 2 - 1) hmon hdeg x hx

end PaperLib.Polynomial

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

/-! ### Bivariate Quadratic Local Estimates and Reciprocal Root-Sum Bounds -/

private lemma commonModRootCount_comm {σ : Type*} [Fintype σ]
    (f g : _root_.MvPolynomial σ ℤ) (r : ℕ) :
    commonModRootCount f g r = commonModRootCount g f r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp only [commonModRootCount_zero]
  · classical
    have : NeZero r := ⟨hr⟩
    rw [commonModRootCount_eq_card_zmod, commonModRootCount_eq_card_zmod]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]

private lemma eval₂_fin_two_degree_le_one (ftilde : _root_.MvPolynomial (Fin 2) ℤ)
    (hft : ftilde.degreeOf 0 ≤ 1) (y : ℤ) :
    (eval₂ _root_.Polynomial.C ![_root_.Polynomial.X, _root_.Polynomial.C y] ftilde).degree ≤
      (1 : WithBot ℕ) := by
  rw [ftilde.as_sum, eval₂_sum]
  refine (_root_.Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun d hd ↦ ?_)
  have hd0 : d 0 ≤ 1 := (_root_.MvPolynomial.degreeOf_le_iff.mp hft) d hd
  rw [eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    ← _root_.Polynomial.C_pow]
  have hrew : _root_.Polynomial.C (ftilde.coeff d) *
        (_root_.Polynomial.X ^ d 0 * _root_.Polynomial.C (y ^ d 1)) =
      _root_.Polynomial.C (ftilde.coeff d * y ^ d 1) * _root_.Polynomial.X ^ d 0 := by
    rw [_root_.Polynomial.C_mul]
    ring
  rw [hrew]
  exact (_root_.Polynomial.degree_C_mul_X_pow_le (d 0) _).trans (WithBot.coe_le_coe.mpr hd0)

private lemma spec_quadratic_props {f ftilde : _root_.MvPolynomial (Fin 2) ℤ} {f₀ : ℤ}
    (hf₀ : f₀ ≠ 0) (hft : ftilde.degreeOf 0 ≤ 1)
    (hf_eq : f = _root_.MvPolynomial.C f₀ * X 0 ^ 2 + ftilde) {p : ℕ}
    (hp_f₀ : ¬ (p : ℤ) ∣ f₀) (y : ℤ) :
    let h : _root_.Polynomial ℤ :=
      eval₂ _root_.Polynomial.C ![_root_.Polynomial.X, _root_.Polynomial.C y] f
    h.degree = 2 ∧ h.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  intro h
  let u : _root_.Polynomial ℤ :=
    eval₂ _root_.Polynomial.C ![_root_.Polynomial.X, _root_.Polynomial.C y] ftilde
  have hu_deg : u.degree ≤ (1 : WithBot ℕ) := eval₂_fin_two_degree_le_one ftilde hft y
  have hlead_deg : (_root_.Polynomial.C f₀ * _root_.Polynomial.X ^ 2).degree = (2 : WithBot ℕ) :=
    _root_.Polynomial.degree_C_mul_X_pow 2 hf₀
  have h_eq : h = _root_.Polynomial.C f₀ * _root_.Polynomial.X ^ 2 + u := by
    dsimp [h, u]
    rw [hf_eq, eval₂_add, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X]
    simp
  have hu_lt : u.degree < (_root_.Polynomial.C f₀ * _root_.Polynomial.X ^ 2).degree := by
    rw [hlead_deg]
    exact hu_deg.trans_lt (WithBot.coe_lt_coe.mpr (by norm_num))
  have hdeg2 : h.degree = 2 := by
    rw [h_eq, _root_.Polynomial.degree_add_eq_left_of_degree_lt hu_lt, hlead_deg]
  have hcoeff2 : h.coeff 2 = f₀ := by
    have hu2 : u.coeff 2 = 0 := _root_.Polynomial.coeff_eq_zero_of_degree_lt
      (hu_deg.trans_lt (WithBot.coe_lt_coe.mpr (by norm_num)))
    rw [h_eq, _root_.Polynomial.coeff_add, _root_.Polynomial.coeff_C_mul_X_pow]
    simp [hu2]
  have hnz : h.map (Int.castRingHom (ZMod p)) ≠ 0 := by
    rw [PaperLib.Polynomial.map_intCastRingHom_zmod_ne_zero_iff]
    exact ⟨2, hcoeff2 ▸ hp_f₀⟩
  exact ⟨hdeg2, hnz⟩

private lemma spec_quadratic_discr_mod_eq {f ftilde : _root_.MvPolynomial (Fin 2) ℤ} {f₀ : ℤ}
    (hf₀ : f₀ ≠ 0) (hft : ftilde.degreeOf 0 ≤ 1)
    (hf_eq : f = _root_.MvPolynomial.C f₀ * X 0 ^ 2 + ftilde) {p : ℕ}
    (hp_f₀ : ¬ (p : ℤ) ∣ f₀) {y₁ y₂ : ℤ} (hy : (y₁ : ZMod p) = (y₂ : ZMod p)) :
    (p : ℤ) ∣
        (eval₂ _root_.Polynomial.C ![_root_.Polynomial.X, _root_.Polynomial.C y₁] f).discr ↔
      (p : ℤ) ∣
        (eval₂ _root_.Polynomial.C ![_root_.Polynomial.X, _root_.Polynomial.C y₂] f).discr := by
  have hdeg₁ := (spec_quadratic_props hf₀ hft hf_eq hp_f₀ y₁).1
  have hdeg₂ := (spec_quadratic_props hf₀ hft hf_eq hp_f₀ y₂).1
  have hmap_eq :
      (eval₂ _root_.Polynomial.C ![_root_.Polynomial.X, _root_.Polynomial.C y₁] f).map
          (Int.castRingHom (ZMod p)) =
        (eval₂ _root_.Polynomial.C ![_root_.Polynomial.X, _root_.Polynomial.C y₂] f).map
          (Int.castRingHom (ZMod p)) := by
    change (_root_.Polynomial.mapRingHom (Int.castRingHom (ZMod p)))
        (eval₂ _root_.Polynomial.C ![_root_.Polynomial.X, _root_.Polynomial.C y₁] f) =
      (_root_.Polynomial.mapRingHom (Int.castRingHom (ZMod p)))
        (eval₂ _root_.Polynomial.C ![_root_.Polynomial.X, _root_.Polynomial.C y₂] f)
    rw [hom_eval₂, hom_eval₂]
    congr 1
    funext i
    fin_cases i
    · simp
    · change _root_.Polynomial.map (Int.castRingHom (ZMod p)) (y₁ : _root_.Polynomial ℤ) =
        _root_.Polynomial.map (Int.castRingHom (ZMod p)) (y₂ : _root_.Polynomial ℤ)
      rw [_root_.Polynomial.map_intCast, _root_.Polynomial.map_intCast,
        ← _root_.Polynomial.C_eq_intCast, ← _root_.Polynomial.C_eq_intCast, hy]
  have hcoeff_eq : ∀ k : ℕ,
      (((eval₂ _root_.Polynomial.C ![_root_.Polynomial.X, _root_.Polynomial.C y₁] f).coeff k :
          ℤ) : ZMod p) =
        (((eval₂ _root_.Polynomial.C ![_root_.Polynomial.X, _root_.Polynomial.C y₂] f).coeff k :
          ℤ) : ZMod p) := by
    intro k
    have hc := congrArg (fun q : _root_.Polynomial (ZMod p) ↦ q.coeff k) hmap_eq
    simpa [_root_.Polynomial.coeff_map] using hc
  have hdiscr_zmod :
      (((eval₂ _root_.Polynomial.C ![_root_.Polynomial.X, _root_.Polynomial.C y₁] f).discr : ℤ) :
          ZMod p) =
        (((eval₂ _root_.Polynomial.C ![_root_.Polynomial.X, _root_.Polynomial.C y₂] f).discr : ℤ) :
          ZMod p) := by
    rw [_root_.Polynomial.discr_of_degree_eq_two hdeg₁,
      _root_.Polynomial.discr_of_degree_eq_two hdeg₂]
    push_cast
    rw [hcoeff_eq 0, hcoeff_eq 1, hcoeff_eq 2]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, hdiscr_zmod]

private lemma sum_range_sq_eq_sum_range_sum_range {p : ℕ} (hp : 0 < p) (F : ℕ → ℝ) :
    ∑ y ∈ Finset.range (p ^ 2), F y =
      ∑ y₀ ∈ Finset.range p, ∑ j ∈ Finset.range p, F (y₀ + p * j) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun x _ ↦ x.1 + p * x.2) (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
    (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_product, Finset.mem_range] at hx ⊢
    nlinarith
  · simp only [Finset.mem_product, Finset.mem_range] at hx₁ hx₂
    have hmod : (x₁.1 + p * x₁.2) % p = (x₂.1 + p * x₂.2) % p := congrArg (· % p) heq
    have hdiv : (x₁.1 + p * x₁.2) / p = (x₂.1 + p * x₂.2) / p := congrArg (· / p) heq
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx₁.1,
      Nat.mod_eq_of_lt hx₂.1] at hmod
    rw [Nat.add_mul_div_left _ _ hp, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hx₁.1,
      Nat.div_eq_of_lt hx₂.1, zero_add, zero_add] at hdiv
    exact Prod.ext hmod hdiv
  · simp only [Finset.mem_range] at hy
    refine ⟨(y % p, y / p),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt y hp),
        Finset.mem_range.mpr ?_⟩,
      Nat.mod_add_div y p⟩
    rw [pow_two] at hy
    exact Nat.div_lt_of_lt_mul hy

private lemma prime_sq_sum_le_of_not_dvd {f g ftilde : _root_.MvPolynomial (Fin 2) ℤ} {f₀ : ℤ}
    (hf₀ : f₀ ≠ 0) (hft : ftilde.degreeOf 0 ≤ 1)
    (hf_eq : f = _root_.MvPolynomial.C f₀ * X 0 ^ 2 + ftilde) {p : ℕ} (hp : p.Prime)
    (hp_f₀ : ¬ (p : ℤ) ∣ f₀) :
    (commonModRootCount f g p : ℝ) / (p : ℝ) ^ 2 +
        (commonModRootCount f g (p ^ 2) : ℝ) / (p : ℝ) ^ 4 ≤
      2 / (p : ℝ) + 2 / (p : ℝ) ^ 2 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  let spec : ℤ → _root_.Polynomial ℤ :=
    fun y ↦ eval₂ _root_.Polynomial.C ![_root_.Polynomial.X, _root_.Polynomial.C y] f
  have h1_le : (commonModRootCount f g p : ℝ) / (p : ℝ) ^ 2 ≤
      ∑ y₀ ∈ Finset.range p, (PaperLib.Polynomial.modRootCount (spec (y₀ : ℤ)) p : ℝ) /
        (p : ℝ) ^ 2 := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    gcongr
    exact_mod_cast commonModRootCount_fin_two_le_sum_modRootCount f g p
  have h2_le : (commonModRootCount f g (p ^ 2) : ℝ) / (p : ℝ) ^ 4 ≤
      ∑ y₀ ∈ Finset.range p,
        (∑ j ∈ Finset.range p,
          (PaperLib.Polynomial.modRootCount (spec ((y₀ + p * j : ℕ) : ℤ)) (p ^ 2) : ℝ)) /
          (p : ℝ) ^ 4 := by
    have hsum2 : (commonModRootCount f g (p ^ 2) : ℝ) ≤
        ∑ y ∈ Finset.range (p ^ 2),
          (PaperLib.Polynomial.modRootCount (spec (y : ℤ)) (p ^ 2) : ℝ) := by
      exact_mod_cast commonModRootCount_fin_two_le_sum_modRootCount f g (p ^ 2)
    rw [sum_range_sq_eq_sum_range_sum_range hp.pos] at hsum2
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hsum2 (by positivity)
  have hfib : ∀ y₀ ∈ Finset.range p,
      (PaperLib.Polynomial.modRootCount (spec (y₀ : ℤ)) p : ℝ) / (p : ℝ) ^ 2 +
        (∑ j ∈ Finset.range p,
          (PaperLib.Polynomial.modRootCount (spec ((y₀ + p * j : ℕ) : ℤ)) (p ^ 2) : ℝ)) /
          (p : ℝ) ^ 4 ≤
        2 / (p : ℝ) ^ 2 + 2 / (p : ℝ) ^ 3 := by
    intro y₀ _
    obtain ⟨hdeg₀, hnz₀⟩ := spec_quadratic_props hf₀ hft hf_eq hp_f₀ (y₀ : ℤ)
    have hcong : ∀ j : ℕ, (((y₀ + p * j : ℕ) : ℤ) : ZMod p) = ((y₀ : ℤ) : ZMod p) := by
      intro j
      push_cast
      simp
    by_cases hdisc : (p : ℤ) ∣ (spec (y₀ : ℤ)).discr
    · have hN1 : PaperLib.Polynomial.modRootCount (spec (y₀ : ℤ)) p ≤ 1 := by
        have hc := PaperLib.Polynomial.modRootCount_prime_pow_le_pow_pred_of_degree_two
          hdeg₀ hp hnz₀ hdisc (e := 1) le_rfl
        rw [pow_one, Nat.sub_self, pow_zero] at hc
        exact hc
      have hN2 : ∑ j ∈ Finset.range p,
          (PaperLib.Polynomial.modRootCount (spec ((y₀ + p * j : ℕ) : ℤ)) (p ^ 2) : ℝ) ≤
            (p : ℝ) ^ 2 := by
        calc
          ∑ j ∈ Finset.range p,
              (PaperLib.Polynomial.modRootCount (spec ((y₀ + p * j : ℕ) : ℤ)) (p ^ 2) : ℝ)
              ≤ ∑ _ ∈ Finset.range p, (p : ℝ) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            obtain ⟨hdegj, hnzj⟩ :=
              spec_quadratic_props hf₀ hft hf_eq hp_f₀ ((y₀ + p * j : ℕ) : ℤ)
            have hdiscj : (p : ℤ) ∣ (spec ((y₀ + p * j : ℕ) : ℤ)).discr :=
              (spec_quadratic_discr_mod_eq hf₀ hft hf_eq hp_f₀ (hcong j)).mpr hdisc
            have hc := PaperLib.Polynomial.modRootCount_prime_pow_le_pow_pred_of_degree_two
              hdegj hp hnzj hdiscj (e := 2) (by norm_num)
            simp only [Nat.reduceSub, pow_one] at hc
            exact_mod_cast hc
          _ = (p : ℝ) ^ 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sq]
      have h1r : (PaperLib.Polynomial.modRootCount (spec (y₀ : ℤ)) p : ℝ) ≤ 1 := by
        exact_mod_cast hN1
      calc
        (PaperLib.Polynomial.modRootCount (spec (y₀ : ℤ)) p : ℝ) / (p : ℝ) ^ 2 +
            (∑ j ∈ Finset.range p,
              (PaperLib.Polynomial.modRootCount (spec ((y₀ + p * j : ℕ) : ℤ)) (p ^ 2) : ℝ)) /
              (p : ℝ) ^ 4
            ≤ 1 / (p : ℝ) ^ 2 + (p : ℝ) ^ 2 / (p : ℝ) ^ 4 := by gcongr
        _ = 2 / (p : ℝ) ^ 2 := by field_simp [hp_pos.ne']; ring
        _ ≤ 2 / (p : ℝ) ^ 2 + 2 / (p : ℝ) ^ 3 := by
            have hpos3 : 0 ≤ 2 / (p : ℝ) ^ 3 := by positivity
            linarith
    · have hN1 : PaperLib.Polynomial.modRootCount (spec (y₀ : ℤ)) p ≤ 2 := by
        have hc := PaperLib.Polynomial.modRootCount_prime_pow_le_two_of_degree_two
          hdeg₀ hp hnz₀ hdisc (e := 1) le_rfl
        rw [pow_one] at hc
        exact hc
      have hN2 : ∑ j ∈ Finset.range p,
          (PaperLib.Polynomial.modRootCount (spec ((y₀ + p * j : ℕ) : ℤ)) (p ^ 2) : ℝ) ≤
            2 * (p : ℝ) := by
        calc
          ∑ j ∈ Finset.range p,
              (PaperLib.Polynomial.modRootCount (spec ((y₀ + p * j : ℕ) : ℤ)) (p ^ 2) : ℝ)
              ≤ ∑ _ ∈ Finset.range p, (2 : ℝ) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            obtain ⟨hdegj, hnzj⟩ :=
              spec_quadratic_props hf₀ hft hf_eq hp_f₀ ((y₀ + p * j : ℕ) : ℤ)
            have hdiscj : ¬ (p : ℤ) ∣ (spec ((y₀ + p * j : ℕ) : ℤ)).discr := by
              intro hd
              exact hdisc ((spec_quadratic_discr_mod_eq hf₀ hft hf_eq hp_f₀ (hcong j)).mp hd)
            have hc := PaperLib.Polynomial.modRootCount_prime_pow_le_two_of_degree_two
              hdegj hp hnzj hdiscj (e := 2) (by norm_num)
            exact_mod_cast hc
          _ = 2 * (p : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
      have h1r : (PaperLib.Polynomial.modRootCount (spec (y₀ : ℤ)) p : ℝ) ≤ 2 := by
        exact_mod_cast hN1
      calc
        (PaperLib.Polynomial.modRootCount (spec (y₀ : ℤ)) p : ℝ) / (p : ℝ) ^ 2 +
            (∑ j ∈ Finset.range p,
              (PaperLib.Polynomial.modRootCount (spec ((y₀ + p * j : ℕ) : ℤ)) (p ^ 2) : ℝ)) /
              (p : ℝ) ^ 4
            ≤ 2 / (p : ℝ) ^ 2 + (2 * (p : ℝ)) / (p : ℝ) ^ 4 := by gcongr
        _ = 2 / (p : ℝ) ^ 2 + 2 / (p : ℝ) ^ 3 := by field_simp [hp_pos.ne']
  calc
    (commonModRootCount f g p : ℝ) / (p : ℝ) ^ 2 +
        (commonModRootCount f g (p ^ 2) : ℝ) / (p : ℝ) ^ 4
        ≤ ∑ y₀ ∈ Finset.range p,
            ((PaperLib.Polynomial.modRootCount (spec (y₀ : ℤ)) p : ℝ) / (p : ℝ) ^ 2 +
            (∑ j ∈ Finset.range p,
              (PaperLib.Polynomial.modRootCount (spec ((y₀ + p * j : ℕ) : ℤ)) (p ^ 2) : ℝ)) /
              (p : ℝ) ^ 4) := by
          rw [Finset.sum_add_distrib]
          exact add_le_add h1_le h2_le
    _ ≤ ∑ y₀ ∈ Finset.range p, (2 / (p : ℝ) ^ 2 + 2 / (p : ℝ) ^ 3) := Finset.sum_le_sum hfib
    _ = 2 / (p : ℝ) + 2 / (p : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [hp_pos.ne']

private lemma prime_pow_sum_le_of_not_dvd {f g ftilde : _root_.MvPolynomial (Fin 2) ℤ} {f₀ : ℤ}
    (hf₀ : f₀ ≠ 0) (hft : ftilde.degreeOf 0 ≤ 1)
    (hf_eq : f = _root_.MvPolynomial.C f₀ * X 0 ^ 2 + ftilde) {p : ℕ} (hp : p.Prime)
    (hp_f₀ : ¬ (p : ℤ) ∣ f₀) (E : ℕ) :
    ∑ e ∈ Finset.Icc 1 E, (commonModRootCount f g (p ^ e) : ℝ) / (p : ℝ) ^ (2 * e) ≤
      2 / (p : ℝ) + 10 / (p : ℝ) ^ 2 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hsplit := sum_Icc_split_le
    (g := fun e ↦ (commonModRootCount f g (p ^ e) : ℝ) / (p : ℝ) ^ (2 * e))
    (fun _ ↦ by positivity) 2 E
  rw [show (2 + 1 : ℕ) = 3 from rfl] at hsplit
  have hhead : ∑ e ∈ Finset.Icc 1 2,
      (commonModRootCount f g (p ^ e) : ℝ) / (p : ℝ) ^ (2 * e) ≤
      2 / (p : ℝ) + 2 / (p : ℝ) ^ 2 := by
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide), pow_one]
    simpa [show 2 * 1 = 2 by rfl, show 2 * 2 = 4 by rfl] using
      prime_sq_sum_le_of_not_dvd (g := g) hf₀ hft hf_eq hp hp_f₀
  have htail_le : ∑ e ∈ Finset.Icc 3 E,
      (commonModRootCount f g (p ^ e) : ℝ) / (p : ℝ) ^ (2 * e) ≤
      ∑ e ∈ Finset.Icc 3 E,
        ((2 : ℝ) * ((p ^ ((2 - 1) * e / 2) : ℕ) : ℝ)) / (p : ℝ) ^ e := by
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have hsum_e : commonModRootCount f g (p ^ e) ≤ p ^ e * (2 * p ^ ((2 - 1) * e / 2)) := by
      calc
        commonModRootCount f g (p ^ e)
            ≤ ∑ y ∈ Finset.range (p ^ e),
                PaperLib.Polynomial.modRootCount
                  (eval₂ _root_.Polynomial.C ![_root_.Polynomial.X, _root_.Polynomial.C (y : ℤ)] f)
                  (p ^ e) :=
          commonModRootCount_fin_two_le_sum_modRootCount f g (p ^ e)
        _ ≤ ∑ y ∈ Finset.range (p ^ e), 2 * p ^ ((2 - 1) * e / 2) := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          obtain ⟨hdeg, hnz⟩ := spec_quadratic_props hf₀ hft hf_eq hp_f₀ (y : ℤ)
          exact PaperLib.Polynomial.modRootCount_prime_pow_le_schmidtStewart
            (by norm_num : 1 ≤ 2) hdeg hp hnz e
        _ = p ^ e * (2 * p ^ ((2 - 1) * e / 2)) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hreal : (commonModRootCount f g (p ^ e) : ℝ) ≤
        (p : ℝ) ^ e * ((2 : ℝ) * ((p ^ ((2 - 1) * e / 2) : ℕ) : ℝ)) := by
      exact_mod_cast hsum_e
    have hpow2 : (p : ℝ) ^ (2 * e) = (p : ℝ) ^ e * (p : ℝ) ^ e := by
      rw [← pow_add, two_mul]
    calc
      (commonModRootCount f g (p ^ e) : ℝ) / (p : ℝ) ^ (2 * e)
          ≤ ((p : ℝ) ^ e * ((2 : ℝ) * ((p ^ ((2 - 1) * e / 2) : ℕ) : ℝ))) /
              ((p : ℝ) ^ e * (p : ℝ) ^ e) := by
            rw [← hpow2]
            gcongr
      _ = ((2 : ℝ) * ((p ^ ((2 - 1) * e / 2) : ℕ) : ℝ)) / (p : ℝ) ^ e := by
          field_simp [pow_ne_zero e hp_pos.ne']
  have htail : ∑ e ∈ Finset.Icc 3 E,
      (commonModRootCount f g (p ^ e) : ℝ) / (p : ℝ) ^ (2 * e) ≤ 8 / (p : ℝ) ^ 2 := by
    calc
      ∑ e ∈ Finset.Icc 3 E, (commonModRootCount f g (p ^ e) : ℝ) / (p : ℝ) ^ (2 * e)
          ≤ ∑ e ∈ Finset.Icc 3 E,
              ((2 : ℝ) * ((p ^ ((2 - 1) * e / 2) : ℕ) : ℝ)) / (p : ℝ) ^ e := htail_le
      _ ≤ 2 * (2 : ℝ) ^ 2 / (p : ℝ) ^ 2 :=
          sum_Icc_schmidtStewart_tail_le (D := 2) (by norm_num) hp E
      _ = 8 / (p : ℝ) ^ 2 := by ring
  calc
    ∑ e ∈ Finset.Icc 1 E, (commonModRootCount f g (p ^ e) : ℝ) / (p : ℝ) ^ (2 * e)
        ≤ ∑ e ∈ Finset.Icc 1 2, (commonModRootCount f g (p ^ e) : ℝ) / (p : ℝ) ^ (2 * e) +
            ∑ e ∈ Finset.Icc 3 E, (commonModRootCount f g (p ^ e) : ℝ) / (p : ℝ) ^ (2 * e) :=
          hsplit
    _ ≤ (2 / (p : ℝ) + 2 / (p : ℝ) ^ 2) + 8 / (p : ℝ) ^ 2 := add_le_add hhead htail
    _ = 2 / (p : ℝ) + 10 / (p : ℝ) ^ 2 := by ring

private lemma coprime_prime_not_dvd_left_or_right {f₀ g₀ : ℤ} (hcop : IsCoprime f₀ g₀)
    {p : ℕ} (hp : p.Prime) : ¬ (p : ℤ) ∣ f₀ ∨ ¬ (p : ℤ) ∣ g₀ := by
  by_contra h
  push Not at h
  obtain ⟨u, v, huv⟩ := hcop
  have hdvd1 : (p : ℤ) ∣ 1 := by
    rw [← huv]
    exact dvd_add (dvd_mul_of_dvd_right h.1 u) (dvd_mul_of_dvd_right h.2 v)
  exact hp.ne_one (Nat.dvd_one.mp (Int.ofNat_dvd.mp hdvd1))

private lemma swap_quadratic_system {g gtilde : _root_.MvPolynomial (Fin 2) ℤ} {g₀ : ℤ}
    (hgt : gtilde.degreeOf 1 ≤ 1) (hg_eq : g = _root_.MvPolynomial.C g₀ * X 1 ^ 2 + gtilde) :
    let sw : Equiv.Perm (Fin 2) := Equiv.swap (0 : Fin 2) 1
    (rename sw gtilde).degreeOf 0 ≤ 1 ∧
      rename sw g = _root_.MvPolynomial.C g₀ * X 0 ^ 2 + rename sw gtilde := by
  intro sw
  constructor
  · have hsw1 : sw 1 = 0 := Equiv.swap_apply_right 0 1
    rw [← hsw1, degreeOf_rename_of_injective sw.injective 1]
    exact hgt
  · rw [hg_eq, map_add, map_mul, rename_C, map_pow, rename_X]
    simp [sw]

/-- **Prime-power fiber estimate at $p$ and $p^2$ for bivariate quadratic systems**: if
$f = f_0 X_0^2 + \tilde{f}$ and $g = g_0 X_1^2 + \tilde{g}$ in $\mathbb{Z}[X_0, X_1]$ satisfy
$f_0 \ne 0$, $g_0 \ne 0$, `IsCoprime f₀ g₀`, $\deg_{X_0}\tilde{f} \le 1$, and
$\deg_{X_1}\tilde{g} \le 1$, then for every prime $p$,
$n_{f,g}(p) / p^2 + n_{f,g}(p^2) / p^4 \le 2/p + 2/p^2$. -/
theorem commonModRootCount_prime_sq_sum_le {f g : _root_.MvPolynomial (Fin 2) ℤ} {f₀ g₀ : ℤ}
    (hf₀ : f₀ ≠ 0) (hg₀ : g₀ ≠ 0) (hcop : IsCoprime f₀ g₀)
    (hf : ∃ ftilde : _root_.MvPolynomial (Fin 2) ℤ, ftilde.degreeOf 0 ≤ 1 ∧
      f = _root_.MvPolynomial.C f₀ * X 0 ^ 2 + ftilde)
    (hg : ∃ gtilde : _root_.MvPolynomial (Fin 2) ℤ, gtilde.degreeOf 1 ≤ 1 ∧
      g = _root_.MvPolynomial.C g₀ * X 1 ^ 2 + gtilde)
    {p : ℕ} (hp : p.Prime) :
    (commonModRootCount f g p : ℝ) / (p : ℝ) ^ 2 +
        (commonModRootCount f g (p ^ 2) : ℝ) / (p : ℝ) ^ 4 ≤
      2 / (p : ℝ) + 2 / (p : ℝ) ^ 2 := by
  rcases coprime_prime_not_dvd_left_or_right hcop hp with hp_f₀ | hp_g₀
  · obtain ⟨ftilde, hft, hf_eq⟩ := hf
    exact prime_sq_sum_le_of_not_dvd hf₀ hft hf_eq hp hp_f₀
  · obtain ⟨gtilde, hgt, hg_eq⟩ := hg
    obtain ⟨hgt', hg_eq'⟩ := swap_quadratic_system hgt hg_eq
    let sw := Equiv.swap (0 : Fin 2) 1
    have h1 : commonModRootCount (rename sw g) (rename sw f) p = commonModRootCount f g p := by
      rw [commonModRootCount_rename_swap, commonModRootCount_comm]
    have h2 : commonModRootCount (rename sw g) (rename sw f) (p ^ 2) =
        commonModRootCount f g (p ^ 2) := by
      rw [commonModRootCount_rename_swap, commonModRootCount_comm]
    rw [← h1, ← h2]
    exact prime_sq_sum_le_of_not_dvd hg₀ hgt' hg_eq' hp hp_g₀

/-- **Prime-power sum estimate for bivariate quadratic systems**: under the hypotheses of
`PaperLib.MvPolynomial.commonModRootCount_prime_sq_sum_le`, for every prime $p$ and every
$E \in \mathbb{N}$, $\sum_{e=1}^E n_{f,g}(p^e) / p^{2e} \le 2/p + 10/p^2$. -/
theorem commonModRootCount_prime_pow_sum_le {f g : _root_.MvPolynomial (Fin 2) ℤ} {f₀ g₀ : ℤ}
    (hf₀ : f₀ ≠ 0) (hg₀ : g₀ ≠ 0) (hcop : IsCoprime f₀ g₀)
    (hf : ∃ ftilde : _root_.MvPolynomial (Fin 2) ℤ, ftilde.degreeOf 0 ≤ 1 ∧
      f = _root_.MvPolynomial.C f₀ * X 0 ^ 2 + ftilde)
    (hg : ∃ gtilde : _root_.MvPolynomial (Fin 2) ℤ, gtilde.degreeOf 1 ≤ 1 ∧
      g = _root_.MvPolynomial.C g₀ * X 1 ^ 2 + gtilde)
    {p : ℕ} (hp : p.Prime) (E : ℕ) :
    ∑ e ∈ Finset.Icc 1 E, (commonModRootCount f g (p ^ e) : ℝ) / (p : ℝ) ^ (2 * e) ≤
      2 / (p : ℝ) + 10 / (p : ℝ) ^ 2 := by
  rcases coprime_prime_not_dvd_left_or_right hcop hp with hp_f₀ | hp_g₀
  · obtain ⟨ftilde, hft, hf_eq⟩ := hf
    exact prime_pow_sum_le_of_not_dvd hf₀ hft hf_eq hp hp_f₀ E
  · obtain ⟨gtilde, hgt, hg_eq⟩ := hg
    obtain ⟨hgt', hg_eq'⟩ := swap_quadratic_system hgt hg_eq
    let sw := Equiv.swap (0 : Fin 2) 1
    have heq : ∀ e : ℕ, commonModRootCount (rename sw g) (rename sw f) (p ^ e) =
        commonModRootCount f g (p ^ e) := by
      intro e
      rw [commonModRootCount_rename_swap, commonModRootCount_comm]
    simp_rw [← heq]
    exact prime_pow_sum_le_of_not_dvd hg₀ hgt' hg_eq' hp hp_g₀ E

/-- **Bivariate quadratic reciprocal root-sum bound**: there exists an absolute constant $C > 0$
such that for all polynomials $f = f_0 X_0^2 + \tilde{f}$ and $g = g_0 X_1^2 + \tilde{g}$ in
$\mathbb{Z}[X_0, X_1]$ with $f_0, g_0 \ne 0$ coprime, $\deg_{X_0}\tilde{f} \le 1$, and
$\deg_{X_1}\tilde{g} \le 1$, and every real number $X \ge 2$,
$\sum_{r=1}^{\lfloor X \rfloor_+} \frac{n_{f,g}(r)}{r^2} \le C (\log X)^2$. -/
theorem sum_Icc_commonModRootCount_div_sq_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (f g : _root_.MvPolynomial (Fin 2) ℤ) (f₀ g₀ : ℤ),
      f₀ ≠ 0 → g₀ ≠ 0 → IsCoprime f₀ g₀ →
      (∃ ftilde : _root_.MvPolynomial (Fin 2) ℤ, ftilde.degreeOf 0 ≤ 1 ∧
        f = _root_.MvPolynomial.C f₀ * X 0 ^ 2 + ftilde) →
      (∃ gtilde : _root_.MvPolynomial (Fin 2) ℤ, gtilde.degreeOf 1 ≤ 1 ∧
        g = _root_.MvPolynomial.C g₀ * X 1 ^ 2 + gtilde) →
      ∀ X : ℝ, 2 ≤ X →
        ∑ r ∈ Finset.Icc 1 ⌊X⌋₊, (commonModRootCount f g r : ℝ) / (r : ℝ) ^ 2 ≤
          C * (Real.log X) ^ 2 := by
  refine ⟨Real.exp 22, Real.exp_pos 22, fun f g f₀ g₀ hf₀ hg₀ hcop hf hg X hX ↦ ?_⟩
  let ψ : ℕ → ℝ := fun r ↦ (commonModRootCount f g r : ℝ) / (r : ℝ) ^ 2
  have hnn : ∀ r, 0 ≤ ψ r := fun r ↦ by dsimp [ψ]; positivity
  have h1 : ψ 1 = 1 := by simp [ψ, commonModRootCount_one]
  have hmul : ∀ {a b : ℕ}, a.Coprime b → ψ (a * b) = ψ a * ψ b := by
    intro a b hcop_ab
    dsimp [ψ]
    rw [commonModRootCount_mul_of_coprime f g hcop_ab]
    push_cast
    ring
  have hp_bd : ∀ p : ℕ, p.Prime → ∀ E : ℕ,
      ∑ e ∈ Finset.Icc 1 E, ψ (p ^ e) ≤ (2 : ℝ) / p + 10 / p ^ 2 := by
    intro p hp E
    have hterm : ∀ e ∈ Finset.Icc 1 E,
        ψ (p ^ e) = (commonModRootCount f g (p ^ e) : ℝ) / (p : ℝ) ^ (2 * e) := by
      intro e _
      dsimp [ψ]
      push_cast
      rw [← pow_mul, mul_comm 2 e]
    rw [Finset.sum_congr rfl hterm]
    exact commonModRootCount_prime_pow_sum_le hf₀ hg₀ hcop hf hg hp E
  have hbound := PaperLib.Nat.sum_Icc_multiplicative_le_rpow_log hnn h1 hmul
    (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 10) hp_bd hX
  have hnorm : Real.exp ((6 : ℝ) * 2 + 10) * (Real.log X) ^ (2 : ℝ) =
      Real.exp 22 * (Real.log X) ^ 2 := by
    rw [show (6 : ℝ) * 2 + 10 = 22 by norm_num, Real.rpow_two]
  rw [hnorm] at hbound
  exact hbound

/-- Concrete bivariate common-root reciprocal sum evaluation for $(X_0^2 - 1, X_1^2 - 1)$ up to
$X = 3$: $\sum_{r=1}^3 n_{X_0^2-1, X_1^2-1}(r)/r^2 = 61/36$. -/
theorem sum_Icc_commonModRootCount_X_sq_sub_one_div_sq_three :
    ∑ r ∈ Finset.Icc 1 ⌊(3 : ℝ)⌋₊,
      (commonModRootCount (X (0 : Fin 2) ^ 2 - 1 : _root_.MvPolynomial (Fin 2) ℤ)
        (X (1 : Fin 2) ^ 2 - 1 : _root_.MvPolynomial (Fin 2) ℤ) r : ℝ) / (r : ℝ) ^ 2 =
      61 / 36 := by
  have hfl : ⌊(3 : ℝ)⌋₊ = 3 := by norm_num
  have h1 : commonModRootCount (X (0 : Fin 2) ^ 2 - 1 : _root_.MvPolynomial (Fin 2) ℤ)
      (X (1 : Fin 2) ^ 2 - 1 : _root_.MvPolynomial (Fin 2) ℤ) 1 = 1 :=
    commonModRootCount_one _ _
  have h2 : commonModRootCount (X (0 : Fin 2) ^ 2 - 1 : _root_.MvPolynomial (Fin 2) ℤ)
      (X (1 : Fin 2) ^ 2 - 1 : _root_.MvPolynomial (Fin 2) ℤ) 2 = 1 := by
    rw [commonModRootCount_eq_card_zmod]
    simp only [← coe_eval₂Hom, map_sub, map_pow, map_one, eval₂Hom_X']
    decide
  have h3 := commonModRootCount_X_sq_sub_one_three
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hfl, hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide), h1, h2, h3]
  norm_num

/- Non-vacuity check instantiating `PaperLib.MvPolynomial.sum_Icc_commonModRootCount_div_sq_le`
on the coupled non-monic system $(2 X_0^2 + X_0 X_1 - 1,\; 3 X_1^2 + X_0 - 2)$. -/
example :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ∑ r ∈ Finset.Icc 1 ⌊x⌋₊,
        (commonModRootCount
          (_root_.MvPolynomial.C (2 : ℤ) * X (0 : Fin 2) ^ 2 + X 0 * X 1 - 1)
          (_root_.MvPolynomial.C (3 : ℤ) * X (1 : Fin 2) ^ 2 + X 0 - 2) r : ℝ) / (r : ℝ) ^ 2 ≤
          C * (Real.log x) ^ 2 := by
  obtain ⟨C, hC, hbd⟩ := sum_Icc_commonModRootCount_div_sq_le
  have hcop : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
  have hf : ∃ ftilde : _root_.MvPolynomial (Fin 2) ℤ, ftilde.degreeOf 0 ≤ 1 ∧
      _root_.MvPolynomial.C (2 : ℤ) * X (0 : Fin 2) ^ 2 + X 0 * X 1 - 1 =
        _root_.MvPolynomial.C (2 : ℤ) * X 0 ^ 2 + ftilde := by
    refine ⟨X 0 * X 1 - 1, ?_, by ring⟩
    rw [sub_eq_add_neg, ← map_one _root_.MvPolynomial.C, ← map_neg]
    refine (degreeOf_add_le 0 _ _).trans (max_le ?_ ?_)
    · refine (degreeOf_mul_le 0 _ _).trans ?_
      simp [degreeOf_X]
    · rw [degreeOf_C]
      exact zero_le_one
  have hg : ∃ gtilde : _root_.MvPolynomial (Fin 2) ℤ, gtilde.degreeOf 1 ≤ 1 ∧
      _root_.MvPolynomial.C (3 : ℤ) * X (1 : Fin 2) ^ 2 + X 0 - 2 =
        _root_.MvPolynomial.C (3 : ℤ) * X 1 ^ 2 + gtilde := by
    refine ⟨X 0 - 2, ?_, by ring⟩
    rw [sub_eq_add_neg,
      show (2 : _root_.MvPolynomial (Fin 2) ℤ) = _root_.MvPolynomial.C 2 from rfl, ← map_neg]
    refine (degreeOf_add_le 1 _ _).trans (max_le ?_ ?_)
    · simp [degreeOf_X]
    · rw [degreeOf_C]
      exact zero_le_one
  exact ⟨C, hC, hbd _ _ 2 3 (by norm_num) (by norm_num) hcop hf hg⟩

end PaperLib.MvPolynomial
