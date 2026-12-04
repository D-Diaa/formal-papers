module

public import PaperLib.RingTheory.HabiroRing.Cyclotomic
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cyclotomic Valuations of Shifted $q$-Pochhammer Symbols and Multivariate Relative Primality

Over a characteristic-zero field `F`, cyclotomic polynomials $\Phi_m(X) \in F[X]$ are pairwise
coprime, so every binomial factor $1 - X^r$ ($r \ge 1$) is either coprime to $\Phi_m(X)$ (when
$m \nmid r$) or factors as $\Phi_m(X) g(X)$ with $g(X)$ coprime to $\Phi_m(X)$ (when $m \mid r$).
Tracking this simple-factor dichotomy across arithmetic progressions $a_0 + d j$ yields exact
block-end $\Phi_m(X)$-valuations and modulo-$\Phi_m(X)$ periodicity identities for shifted
$q$-Pochhammer symbols $(X^{a_0}; X^d)_k$ and $(X^d; X^d)_k$. Complementarily, in integral
domains and unique factorization domains, primitive linear factors
$u X_i + v \in \text{MvPolynomial }\sigma\ R$ satisfy clean `IsRelPrime` criteria providing Chinese
remainder theorem coprimality inputs for creative microscoping moduli.

## Main declarations

- `QAnalogue.isCoprime_cyclotomic_of_ne`, `QAnalogue.isCoprime_X_pow_cyclotomic`,
  `QAnalogue.isCoprime_one_sub_X_pow_cyclotomic`,
  `QAnalogue.exists_one_sub_X_pow_eq_cyclotomic_mul`,
  `QAnalogue.polyQInt_eq_prod_erase_mul_cyclotomic`, `QAnalogue.isCoprime_prod_erase_cyclotomic`,
  `QAnalogue.exists_polyQInt_eq_mul_cyclotomic`, `QAnalogue.polyQInt_mul_cyclotomic_pow_dvd`.
- `QAnalogue.exists_qPochhammer_X_pow_self_eq_cyclotomic_pow_mul`,
  `QAnalogue.existsUnique_lt_add_mul_mod_eq_zero`,
  `QAnalogue.exists_qPochhammer_X_pow_eq_cyclotomic_pow_mul_of_mod_eq_zero`,
  `QAnalogue.exists_qPochhammer_X_pow_eq_cyclotomic_pow_div_mul`,
  `QAnalogue.cyclotomic_pow_div_dvd_qPochhammer_X_pow`,
  `QAnalogue.exists_qPochhammer_X_eq_cyclotomic_pow_div_mul`.
- `QAnalogue.isCoprime_qPochhammer_X_pow_self_of_lt`,
  `QAnalogue.isCoprime_qPochhammer_X_pow_self_of_mod_eq_one_of_lt`,
  `QAnalogue.isCoprime_qPochhammer_X_pow_self_of_mod_eq_one_of_le`,
  `QAnalogue.exists_qPochhammer_X_eq_cyclotomic_pow_mul_of_mod_eq_one`,
  `QAnalogue.isCoprime_qPochhammer_X_of_mod_eq_one_of_le`,
  `QAnalogue.exists_qPochhammer_X_eq_cyclotomic_mul_of_mod_eq_one`,
  `QAnalogue.cyclotomic_dvd_qPochhammer_X_of_mod_eq_one`.
- `QAnalogue.exists_qPochhammer_X_pow_self_mul`, `QAnalogue.exists_qPochhammer_X_mul`,
  `QAnalogue.qPochhammer_X_pow_self_mul_add`, `QAnalogue.qPochhammer_X_mul_add`,
  `QAnalogue.dvd_qPochhammer_sub_qPochhammer`, `QAnalogue.cyclotomic_dvd_qPochhammer_mul_X_pow_sub`,
  `QAnalogue.cyclotomic_dvd_qPochhammer_X_shift_sub`,
  `QAnalogue.cyclotomic_dvd_qPochhammer_X_pow_shift_sub`,
  `QAnalogue.cyclotomic_dvd_polyQInt_add_mul_sub`.
- `RingEquiv.isRelPrime_iff`, `AlgEquiv.isRelPrime_iff`, `Polynomial.isRelPrime_C_C_mul_X_add_C`,
  `Polynomial.isRelPrime_C_mul_X_add_C_C`, `Polynomial.isRelPrime_C_mul_X_add_C`,
  `MvPolynomial.isRelPrime_of_notMem_vars_mul_X_add`,
  `MvPolynomial.isRelPrime_mul_X_add_of_notMem_vars`, `MvPolynomial.isRelPrime_mul_X_add`,
  `MvPolynomial.isRelPrime_rename_finSucc_mul_X_zero_add`,
  `MvPolynomial.isRelPrime_rename_finSucc_mul_X_zero_add_pair`,
  `MvPolynomial.isRelPrime_qInt_one_sub_X_mul_pow`, `MvPolynomial.isRelPrime_qInt_X_sub_pow`,
  `MvPolynomial.isRelPrime_one_sub_X_mul_pow_X_sub_pow`,
  `MvPolynomial.isRelPrime_qInt_microscoping_pair`, `MvPolynomial.isRelPrime_microscoping_pairs`,
  `MvPolynomial.mvPolynomial_and_qPochhammer_rat_witness`.
-/

@[expose] public section

namespace QAnalogue

open scoped Polynomial

/-! ### Section 1: Cyclotomic Coprimality and Shifted $q$-Pochhammer Valuations -/

section CyclotomicCoprime

variable {F : Type*} [Field F] [CharZero F]

/-- Over any characteristic-zero field `F`, distinct cyclotomic polynomials $\Phi_m(X)$ and
$\Phi_n(X)$ are coprime in `F[X]`. -/
theorem isCoprime_cyclotomic_of_ne {m n : ℕ} (h : m ≠ n) :
    IsCoprime (Polynomial.cyclotomic m F) (Polynomial.cyclotomic n F) := by
  simpa [Polynomial.map_cyclotomic] using
    (Polynomial.cyclotomic.isCoprime_rat h).map (Polynomial.mapRingHom (Rat.castHom F))

/-- Over any field `K`, every monomial power $X^r$ is coprime to $\Phi_m(X)$ in `K[X]`. -/
theorem isCoprime_X_pow_cyclotomic {K : Type*} [Field K] (m r : ℕ) :
    IsCoprime (Polynomial.X ^ r : K[X]) (Polynomial.cyclotomic m K) := by
  refine IsCoprime.pow_left ?_
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [Polynomial.cyclotomic_zero]
    exact isCoprime_one_right
  rcases eq_or_ne m 1 with rfl | hm1
  · rw [Polynomial.cyclotomic_one]
    exact ⟨1, -1, by ring⟩
  · have hm : 1 < m := by omega
    have h0 : Polynomial.IsRoot (Polynomial.cyclotomic m K - 1) 0 := by
      rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_one,
        ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.cyclotomic_coeff_zero K hm, sub_self]
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr h0
    rw [map_zero, sub_zero] at hq
    exact ⟨-q, 1, by linear_combination hq⟩

/-- Over `F`, if $r \ge 1$ and $m \nmid r$, then $1 - X^r$ is coprime to $\Phi_m(X)$ in `F[X]`. -/
theorem isCoprime_one_sub_X_pow_cyclotomic {m r : ℕ} (hr : 1 ≤ r) (hndvd : ¬ m ∣ r) :
    IsCoprime (1 - Polynomial.X ^ r : F[X]) (Polynomial.cyclotomic m F) := by
  rw [show (1 - Polynomial.X ^ r : F[X]) = -(Polynomial.X ^ r - 1) by ring,
    IsCoprime.neg_left_iff, ← Polynomial.prod_cyclotomic_eq_X_pow_sub_one hr F]
  refine IsCoprime.prod_left fun d hd ↦ isCoprime_cyclotomic_of_ne ?_
  rintro rfl
  exact hndvd (Nat.dvd_of_mem_divisors hd)

/-- Over `F`, if $r \ge 1$ and $m \mid r$, then $1 - X^r = \Phi_m(X) g(X)$ with $g(X)$ coprime to
$\Phi_m(X)$ in `F[X]`. -/
theorem exists_one_sub_X_pow_eq_cyclotomic_mul {m r : ℕ} (hr : 1 ≤ r) (hdvd : m ∣ r) :
    ∃ g : F[X],
      1 - Polynomial.X ^ r = Polynomial.cyclotomic m F * g ∧
        IsCoprime g (Polynomial.cyclotomic m F) := by
  have hm_mem : m ∈ r.divisors := Nat.mem_divisors.mpr ⟨hdvd, by omega⟩
  refine ⟨-(∏ d ∈ r.divisors.erase m, Polynomial.cyclotomic d F), ?_, ?_⟩
  · have hprod := Polynomial.prod_cyclotomic_eq_X_pow_sub_one hr F
    rw [← Finset.mul_prod_erase r.divisors (fun d ↦ Polynomial.cyclotomic d F) hm_mem] at hprod
    rw [mul_neg, hprod]
    ring
  · rw [IsCoprime.neg_left_iff]
    exact IsCoprime.prod_left fun _ hd ↦ isCoprime_cyclotomic_of_ne (Finset.ne_of_mem_erase hd)

/-- Over any commutative ring `R` and for $n > 1$,
$[n]_X = \bigl(\prod_{d \mid n,\, d \ne 1, n} \Phi_d(X)\bigr) \Phi_n(X)$. -/
theorem polyQInt_eq_prod_erase_mul_cyclotomic (R : Type*) [CommRing R] {n : ℕ} (hn : 1 < n) :
    polyQInt R n =
      (∏ d ∈ (n.divisors.erase 1).erase n, Polynomial.cyclotomic d R) *
        Polynomial.cyclotomic n R := by
  have hn_mem : n ∈ n.divisors.erase 1 :=
    Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩⟩
  rw [polyQInt_eq_prod_cyclotomic R (by omega),
    ← Finset.prod_erase_mul (n.divisors.erase 1) (fun d ↦ Polynomial.cyclotomic d R) hn_mem]

/-- Over `F`, $\prod_{d \mid n,\, d \ne 1, n} \Phi_d(X)$ is coprime to $\Phi_n(X)$. -/
theorem isCoprime_prod_erase_cyclotomic (n : ℕ) :
    IsCoprime (∏ d ∈ (n.divisors.erase 1).erase n, Polynomial.cyclotomic d F)
      (Polynomial.cyclotomic n F) :=
  IsCoprime.prod_left fun _ hd ↦ isCoprime_cyclotomic_of_ne (Finset.ne_of_mem_erase hd)

/-- Over `F` and for $n > 1$, $[n]_X = Q \Phi_n(X)$ with $Q$ coprime to $\Phi_n(X)$. -/
theorem exists_polyQInt_eq_mul_cyclotomic {n : ℕ} (hn : 1 < n) :
    ∃ Q : F[X],
      polyQInt F n = Q * Polynomial.cyclotomic n F ∧ IsCoprime Q (Polynomial.cyclotomic n F) :=
  ⟨∏ d ∈ (n.divisors.erase 1).erase n, Polynomial.cyclotomic d F,
    polyQInt_eq_prod_erase_mul_cyclotomic F hn, isCoprime_prod_erase_cyclotomic n⟩

/-- Least-common-multiple upgrade in `F[X]`: for $n > 1$, if $[n]_X \mid P$ and
$\Phi_n(X)^{r + 1} \mid P$, then $[n]_X \Phi_n(X)^r \mid P$. -/
theorem polyQInt_mul_cyclotomic_pow_dvd {n r : ℕ} {P : F[X]} (hn : 1 < n)
    (h₁ : polyQInt F n ∣ P) (h₂ : Polynomial.cyclotomic n F ^ (r + 1) ∣ P) :
    polyQInt F n * Polynomial.cyclotomic n F ^ r ∣ P := by
  obtain ⟨Q, hQ_eq, hQ_cop⟩ := exists_polyQInt_eq_mul_cyclotomic (F := F) hn
  refine dvd_trans ?_ ((hQ_cop.pow_right).mul_dvd (dvd_trans ⟨_, hQ_eq⟩ h₁) h₂)
  rw [hQ_eq, pow_succ', ← mul_assoc]

end CyclotomicCoprime

section ShiftedQPochhammer

variable {F : Type*} [Field F] [CharZero F]

/-- Base denominator factorization: for $d \ge 1$ with $\gcd(d, m) = 1$ and any $k \in \mathbb{N}$,
$(X^d; X^d)_k = \Phi_m(X)^{\lfloor k / m \rfloor} D$ with $D$ coprime to $\Phi_m(X)$. -/
theorem exists_qPochhammer_X_pow_self_eq_cyclotomic_pow_mul {m d : ℕ}
    (hd : 1 ≤ d) (hcop : Nat.Coprime d m) (k : ℕ) :
    ∃ D : F[X],
      qPochhammer (Polynomial.X ^ d : F[X]) (Polynomial.X ^ d) k =
        Polynomial.cyclotomic m F ^ (k / m) * D ∧
      IsCoprime D (Polynomial.cyclotomic m F) := by
  induction k with
  | zero => exact ⟨1, by rw [qPochhammer_zero, Nat.zero_div, pow_zero, mul_one], isCoprime_one_left⟩
  | succ k ih =>
    obtain ⟨D, hD_eq, hD_cop⟩ := ih
    have hexp : (Polynomial.X ^ d : F[X]) * (Polynomial.X ^ d) ^ k =
        Polynomial.X ^ (d * (k + 1)) := by
      rw [← pow_mul, ← pow_add, show d + d * k = d * (k + 1) by ring]
    have hpos : 1 ≤ d * (k + 1) := by nlinarith
    by_cases hdvd : m ∣ k + 1
    · obtain ⟨g, hg_eq, hg_cop⟩ :=
        exists_one_sub_X_pow_eq_cyclotomic_mul (F := F) hpos (dvd_mul_of_dvd_right hdvd d)
      refine ⟨D * g, ?_, hD_cop.mul_left hg_cop⟩
      rw [qPochhammer_succ_right, hexp, hD_eq, hg_eq, Nat.succ_div_of_dvd hdvd, pow_succ]
      ring
    · have hndvd : ¬ m ∣ d * (k + 1) := fun h ↦ hdvd (hcop.symm.dvd_of_dvd_mul_left h)
      have hcop_step := isCoprime_one_sub_X_pow_cyclotomic (F := F) hpos hndvd
      refine ⟨D * (1 - Polynomial.X ^ (d * (k + 1))), ?_, hD_cop.mul_left hcop_step⟩
      rw [qPochhammer_succ_right, hexp, hD_eq, Nat.succ_div_of_not_dvd hdvd, mul_assoc]

private lemma dvd_add_mul_iff_mod_eq {m d a₀ j₀ : ℕ} (hcop : Nat.Coprime d m) (hj₀ : j₀ < m)
    (hmod : (a₀ + d * j₀) % m = 0) (j : ℕ) :
    m ∣ a₀ + d * j ↔ j % m = j₀ := by
  have hm_pos : 0 < m := by omega
  have hdvd₀ : (m : ℤ) ∣ (a₀ + d * j₀ : ℤ) := by exact_mod_cast Nat.dvd_of_mod_eq_zero hmod
  constructor
  · intro hj
    have hzj : (m : ℤ) ∣ (a₀ + d * j : ℤ) := by exact_mod_cast hj
    have hsub : (m : ℤ) ∣ (d : ℤ) * ((j : ℤ) - (j₀ : ℤ)) := by
      have h := dvd_sub hzj hdvd₀
      rwa [show (a₀ + d * j : ℤ) - (a₀ + d * j₀ : ℤ) = (d : ℤ) * ((j : ℤ) - (j₀ : ℤ)) by ring]
        at h
    obtain ⟨c, hc⟩ := hcop.symm.isCoprime.dvd_of_dvd_mul_left hsub
    have hdiv : (j : ℤ) = (m : ℤ) * ((j / m : ℕ) : ℤ) + ((j % m : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod j m).symm
    set q : ℤ := c - ((j / m : ℕ) : ℤ)
    have hrem : ((j % m : ℕ) : ℤ) - (j₀ : ℤ) = (m : ℤ) * q := by linear_combination hc - hdiv
    have hlt1 : j % m < m := Nat.mod_lt j hm_pos
    have hlt_z : ((j % m : ℕ) : ℤ) < m ∧ (j₀ : ℤ) < m ∧ 0 ≤ ((j % m : ℕ) : ℤ) ∧ 0 ≤ (j₀ : ℤ) :=
      ⟨by omega, by omega, by omega, by omega⟩
    have hq0 : q = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : q ≤ -1 := by omega
        nlinarith
      · have : 1 ≤ q := by omega
        nlinarith
    rw [hq0, mul_zero] at hrem
    omega
  · intro hrem
    have hdiv : j = m * (j / m) + j₀ := by have := Nat.div_add_mod j m; omega
    rw [hdiv, show a₀ + d * (m * (j / m) + j₀) = (a₀ + d * j₀) + m * (d * (j / m)) by ring]
    exact dvd_add (Nat.dvd_of_mod_eq_zero hmod) (dvd_mul_right m _)

/-- For $m \ge 1$ and $\gcd(d, m) = 1$, every shift $a_0 \in \mathbb{N}$ admits a unique residue
$j_0 < m$ satisfying $(a_0 + d j_0) \bmod m = 0$. -/
theorem existsUnique_lt_add_mul_mod_eq_zero {m d : ℕ} (hm : 1 ≤ m)
    (hcop : Nat.Coprime d m) (a₀ : ℕ) :
    ∃! j₀ : ℕ, j₀ < m ∧ (a₀ + d * j₀) % m = 0 := by
  have hbez := Nat.gcd_eq_gcd_ab d m
  rw [hcop.gcd_eq_one] at hbez
  set x : ℤ := (-(a₀ : ℤ) * d.gcdA m) % (m : ℤ)
  have hx_nonneg : 0 ≤ x := Int.emod_nonneg _ (by omega)
  have hx_lt : x < (m : ℤ) := Int.emod_lt_of_pos _ (by omega)
  set j₀ : ℕ := x.toNat
  have hj₀_z : (j₀ : ℤ) = x := Int.toNat_of_nonneg hx_nonneg
  have hj₀_lt : j₀ < m := by omega
  have hj₀_mod : (a₀ + d * j₀) % m = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    suffices h : (m : ℤ) ∣ (a₀ + d * j₀ : ℤ) by exact_mod_cast h
    have hdiv := Int.mul_ediv_add_emod (-(a₀ : ℤ) * d.gcdA m) (m : ℤ)
    refine ⟨(a₀ : ℤ) * d.gcdB m - (d : ℤ) * ((-(a₀ : ℤ) * d.gcdA m) / (m : ℤ)), ?_⟩
    rw [hj₀_z]
    linear_combination (a₀ : ℤ) * hbez + (d : ℤ) * hdiv
  refine ⟨j₀, ⟨hj₀_lt, hj₀_mod⟩, fun j ⟨hj_lt, hj_mod⟩ ↦ ?_⟩
  have hiff := (dvd_add_mul_iff_mod_eq hcop hj₀_lt hj₀_mod j).mp (Nat.dvd_of_mod_eq_zero hj_mod)
  rwa [Nat.mod_eq_of_lt hj_lt] at hiff

private lemma shift_exp_succ {m j₀ : ℕ} (hm : 1 ≤ m) (hj₀ : j₀ < m) (k : ℕ) :
    (k + 1) / m + (if j₀ < (k + 1) % m then 1 else 0) =
      (k / m + (if j₀ < k % m then 1 else 0)) + (if k % m = j₀ then 1 else 0) := by
  have hlt : k % m < m := Nat.mod_lt k hm
  have hdiv_mod := Nat.div_add_mod k m
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hlt'
  · have heq' : k % m + 1 = m := heq
    have hk1 : k + 1 = m * (k / m + 1) := by linear_combination -hdiv_mod + heq'
    rw [show (k + 1) / m = k / m + 1 by rw [hk1, Nat.mul_div_right _ hm],
      show (k + 1) % m = 0 by rw [hk1, Nat.mul_mod_right]]
    split_ifs <;> omega
  · have hk1 : k + 1 = (k % m + 1) + m * (k / m) := by linear_combination -hdiv_mod
    rw [show (k + 1) / m = k / m by
        rw [hk1, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hlt', zero_add],
      show (k + 1) % m = k % m + 1 by
        rw [hk1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt']]
    split_ifs <;> omega

/-- Exact shifted $q$-Pochhammer factorization: for $m \ge 1$, $\gcd(d, m) = 1$, $a_0 \ge 1$, and
the unique residue $j_0 < m$ with $(a_0 + d j_0) \bmod m = 0$, we have
$(X^{a_0}; X^d)_k = \Phi_m(X)^{\lfloor k / m \rfloor + [j_0 < k \bmod m]} N_0$ with $N_0$ coprime
to $\Phi_m(X)$. -/
theorem exists_qPochhammer_X_pow_eq_cyclotomic_pow_mul_of_mod_eq_zero {m d a₀ j₀ : ℕ}
    (hm : 1 ≤ m) (hcop : Nat.Coprime d m) (ha₀ : 1 ≤ a₀) (hj₀ : j₀ < m)
    (hmod : (a₀ + d * j₀) % m = 0) (k : ℕ) :
    ∃ N₀ : F[X],
      qPochhammer (Polynomial.X ^ a₀ : F[X]) (Polynomial.X ^ d) k =
        Polynomial.cyclotomic m F ^ (k / m + if j₀ < k % m then 1 else 0) * N₀ ∧
      IsCoprime N₀ (Polynomial.cyclotomic m F) := by
  induction k with
  | zero => exact ⟨1, by simp, isCoprime_one_left⟩
  | succ k ih =>
    obtain ⟨N₀, hN_eq, hN_cop⟩ := ih
    have hexp : (Polynomial.X ^ a₀ : F[X]) * (Polynomial.X ^ d) ^ k =
        Polynomial.X ^ (a₀ + d * k) := by rw [← pow_mul, ← pow_add]
    have hpos : 1 ≤ a₀ + d * k := by omega
    have hstep := shift_exp_succ hm hj₀ k
    by_cases hrem : k % m = j₀
    · have hdvd : m ∣ a₀ + d * k := (dvd_add_mul_iff_mod_eq hcop hj₀ hmod k).mpr hrem
      obtain ⟨g, hg_eq, hg_cop⟩ := exists_one_sub_X_pow_eq_cyclotomic_mul (F := F) hpos hdvd
      refine ⟨N₀ * g, ?_, hN_cop.mul_left hg_cop⟩
      rw [qPochhammer_succ_right, hexp, hN_eq, hg_eq, hstep, ite_eq_left hrem, pow_succ]
      ring
    · have hndvd : ¬ m ∣ a₀ + d * k := fun h ↦
        hrem ((dvd_add_mul_iff_mod_eq hcop hj₀ hmod k).mp h)
      have hcop_step := isCoprime_one_sub_X_pow_cyclotomic (F := F) hpos hndvd
      refine ⟨N₀ * (1 - Polynomial.X ^ (a₀ + d * k)), ?_, hN_cop.mul_left hcop_step⟩
      rw [qPochhammer_succ_right, hexp, hN_eq, hstep, ite_eq_right hrem, add_zero, mul_assoc]

/-- Lower-bound shifted $q$-Pochhammer factorization: for $m \ge 1$, $\gcd(d, m) = 1$, and
$a_0 \ge 1$, $(X^{a_0}; X^d)_k$ is a multiple of $\Phi_m(X)^{\lfloor k / m \rfloor}$ in `F[X]`. -/
theorem exists_qPochhammer_X_pow_eq_cyclotomic_pow_div_mul {m d a₀ : ℕ} (hm : 1 ≤ m)
    (hcop : Nat.Coprime d m) (ha₀ : 1 ≤ a₀) (k : ℕ) :
    ∃ N : F[X], qPochhammer (Polynomial.X ^ a₀ : F[X]) (Polynomial.X ^ d) k =
      Polynomial.cyclotomic m F ^ (k / m) * N := by
  obtain ⟨j₀, ⟨hj₀_lt, hj₀_mod⟩, -⟩ := existsUnique_lt_add_mul_mod_eq_zero hm hcop a₀
  obtain ⟨N₀, hN_eq, -⟩ := exists_qPochhammer_X_pow_eq_cyclotomic_pow_mul_of_mod_eq_zero (F := F)
    hm hcop ha₀ hj₀_lt hj₀_mod k
  exact ⟨Polynomial.cyclotomic m F ^ (if j₀ < k % m then 1 else 0) * N₀,
    by rw [hN_eq, pow_add, mul_assoc]⟩

/-- Divisibility form of `exists_qPochhammer_X_pow_eq_cyclotomic_pow_div_mul`. -/
theorem cyclotomic_pow_div_dvd_qPochhammer_X_pow {m d a₀ : ℕ} (hm : 1 ≤ m)
    (hcop : Nat.Coprime d m) (ha₀ : 1 ≤ a₀) (k : ℕ) :
    Polynomial.cyclotomic m F ^ (k / m) ∣
      qPochhammer (Polynomial.X ^ a₀ : F[X]) (Polynomial.X ^ d) k :=
  exists_qPochhammer_X_pow_eq_cyclotomic_pow_div_mul hm hcop ha₀ k

/-- Specialization of `exists_qPochhammer_X_pow_eq_cyclotomic_pow_div_mul` to $a_0 = 1$. -/
theorem exists_qPochhammer_X_eq_cyclotomic_pow_div_mul {m d : ℕ} (hm : 1 ≤ m)
    (hcop : Nat.Coprime d m) (k : ℕ) :
    ∃ N : F[X], qPochhammer (Polynomial.X : F[X]) (Polynomial.X ^ d) k =
      Polynomial.cyclotomic m F ^ (k / m) * N := by
  simpa only [pow_one] using
    exists_qPochhammer_X_pow_eq_cyclotomic_pow_div_mul (F := F) hm hcop (le_refl 1) k

end ShiftedQPochhammer

section PartialBlockModOne

variable {F : Type*} [Field F] [CharZero F]

private lemma two_le_and_coprime_of_mod_eq_one {m d : ℕ} (hm : 1 < m) (hmd : m % d = 1) :
    2 ≤ d ∧ Nat.Coprime d m ∧ (m - 1) / d < m ∧ (1 + d * ((m - 1) / d)) % m = 0 := by
  have hd0 : d ≠ 0 := by rintro rfl; rw [Nat.mod_zero] at hmd; omega
  have hd1 : d ≠ 1 := by rintro rfl; rw [Nat.mod_one] at hmd; omega
  have hd2 : 2 ≤ d := by omega
  have hdiv_mod := Nat.div_add_mod m d
  have hdiv_eq : (m - 1) / d = m / d := by
    rw [show m - 1 = d * (m / d) by omega, Nat.mul_div_right _ (by omega)]
  have hcop : Nat.Coprime d m := by rw [Nat.Coprime, Nat.gcd_rec d m, hmd, Nat.gcd_one_left]
  refine ⟨hd2, hcop, ?_, ?_⟩
  · rw [hdiv_eq]; exact Nat.div_lt_self (by omega) hd2
  · rw [hdiv_eq, show 1 + d * (m / d) = m by omega, Nat.mod_self]

/-- For $d \ge 1$, $\gcd(d, m) = 1$, and $k < m$, $(X^d; X^d)_k$ is coprime to $\Phi_m(X)$. -/
theorem isCoprime_qPochhammer_X_pow_self_of_lt {m d k : ℕ} (hd : 1 ≤ d)
    (hcop : Nat.Coprime d m) (hk : k < m) :
    IsCoprime (qPochhammer (Polynomial.X ^ d : F[X]) (Polynomial.X ^ d) k)
      (Polynomial.cyclotomic m F) := by
  obtain ⟨D, hD_eq, hD_cop⟩ :=
    exists_qPochhammer_X_pow_self_eq_cyclotomic_pow_mul (F := F) hd hcop k
  rw [Nat.div_eq_of_lt hk, pow_zero, one_mul] at hD_eq
  rwa [hD_eq]

/-- When $m \bmod d = 1$ and $k < m$, $(X^d; X^d)_k$ is coprime to $\Phi_m(X)$ in `F[X]`. -/
theorem isCoprime_qPochhammer_X_pow_self_of_mod_eq_one_of_lt {m d k : ℕ}
    (hmd : m % d = 1) (hk : k < m) :
    IsCoprime (qPochhammer (Polynomial.X ^ d : F[X]) (Polynomial.X ^ d) k)
      (Polynomial.cyclotomic m F) := by
  rcases le_or_gt m 1 with hm1 | hm
  · obtain rfl : k = 0 := by omega
    simpa using isCoprime_one_left
  · obtain ⟨hd2, hcop, -, -⟩ := two_le_and_coprime_of_mod_eq_one hm hmd
    exact isCoprime_qPochhammer_X_pow_self_of_lt (by omega) hcop hk

/-- When $m \bmod d = 1$ and $k \le (m - 1) / d$, $(X^d; X^d)_k$ is coprime to $\Phi_m(X)$. -/
theorem isCoprime_qPochhammer_X_pow_self_of_mod_eq_one_of_le {m d k : ℕ}
    (hmd : m % d = 1) (hk : k ≤ (m - 1) / d) :
    IsCoprime (qPochhammer (Polynomial.X ^ d : F[X]) (Polynomial.X ^ d) k)
      (Polynomial.cyclotomic m F) := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hmd
  exact isCoprime_qPochhammer_X_pow_self_of_mod_eq_one_of_lt hmd
    (lt_of_le_of_lt hk (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)))

/-- Exact cyclotomic factorization of $(X; X^d)_k$ when $m > 1$ and $m \bmod d = 1$: the unique
modular root in $[0, m)$ is $j_0 = (m - 1) / d$. -/
theorem exists_qPochhammer_X_eq_cyclotomic_pow_mul_of_mod_eq_one {m d : ℕ}
    (hm : 1 < m) (hmd : m % d = 1) (k : ℕ) :
    ∃ N₀ : F[X],
      qPochhammer (Polynomial.X : F[X]) (Polynomial.X ^ d) k =
        Polynomial.cyclotomic m F ^ (k / m + if (m - 1) / d < k % m then 1 else 0) * N₀ ∧
      IsCoprime N₀ (Polynomial.cyclotomic m F) := by
  obtain ⟨-, hcop, hj₀_lt, hj₀_mod⟩ := two_le_and_coprime_of_mod_eq_one hm hmd
  simpa only [pow_one] using
    exists_qPochhammer_X_pow_eq_cyclotomic_pow_mul_of_mod_eq_zero (F := F)
      (by omega) hcop (le_refl 1) hj₀_lt hj₀_mod k

/-- When $m \bmod d = 1$ and $k \le (m - 1) / d$, $(X; X^d)_k$ is coprime to $\Phi_m(X)$. -/
theorem isCoprime_qPochhammer_X_of_mod_eq_one_of_le {m d k : ℕ}
    (hmd : m % d = 1) (hk : k ≤ (m - 1) / d) :
    IsCoprime (qPochhammer (Polynomial.X : F[X]) (Polynomial.X ^ d) k)
      (Polynomial.cyclotomic m F) := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hmd
  rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hm0) with rfl | hm
  · simp only [Nat.sub_self, Nat.zero_div, Nat.le_zero] at hk
    subst hk
    simpa using isCoprime_one_left
  · obtain ⟨-, -, hj₀_lt, -⟩ := two_le_and_coprime_of_mod_eq_one hm hmd
    obtain ⟨N₀, hN_eq, hN_cop⟩ :=
      exists_qPochhammer_X_eq_cyclotomic_pow_mul_of_mod_eq_one (F := F) hm hmd k
    have hk_lt : k < m := lt_of_le_of_lt hk hj₀_lt
    have hexp : k / m + (if (m - 1) / d < k % m then 1 else 0) = 0 := by
      rw [Nat.div_eq_of_lt hk_lt, Nat.mod_eq_of_lt hk_lt, ite_eq_right (not_lt.mpr hk), add_zero]
    rw [hexp, pow_zero, one_mul] at hN_eq
    rwa [hN_eq]

/-- When $m \bmod d = 1$ and $(m - 1) / d < k < m$, $(X; X^d)_k = \Phi_m(X) N_0$ with $N_0$
coprime to $\Phi_m(X)$ in `F[X]`. -/
theorem exists_qPochhammer_X_eq_cyclotomic_mul_of_mod_eq_one {m d k : ℕ}
    (hmd : m % d = 1) (hk₁ : (m - 1) / d < k) (hk₂ : k < m) :
    ∃ N₀ : F[X],
      qPochhammer (Polynomial.X : F[X]) (Polynomial.X ^ d) k =
        Polynomial.cyclotomic m F * N₀ ∧
      IsCoprime N₀ (Polynomial.cyclotomic m F) := by
  have hm : 1 < m := lt_of_le_of_lt (Nat.succ_le_of_lt (Nat.zero_lt_of_lt hk₁)) hk₂
  obtain ⟨N₀, hN_eq, hN_cop⟩ :=
    exists_qPochhammer_X_eq_cyclotomic_pow_mul_of_mod_eq_one (F := F) hm hmd k
  have hexp : k / m + (if (m - 1) / d < k % m then 1 else 0) = 1 := by
    rw [Nat.div_eq_of_lt hk₂, Nat.mod_eq_of_lt hk₂, ite_eq_left hk₁, zero_add]
  rw [hexp, pow_one] at hN_eq
  exact ⟨N₀, hN_eq, hN_cop⟩

/-- Vanishing in the partial block: when $m \bmod d = 1$ and $(m - 1) / d < k < m$, $\Phi_m(X)$
divides $(X; X^d)_k$ in `F[X]`. -/
theorem cyclotomic_dvd_qPochhammer_X_of_mod_eq_one {m d k : ℕ}
    (hmd : m % d = 1) (hk₁ : (m - 1) / d < k) (hk₂ : k < m) :
    Polynomial.cyclotomic m F ∣ qPochhammer (Polynomial.X : F[X]) (Polynomial.X ^ d) k := by
  obtain ⟨N₀, hN_eq, -⟩ := exists_qPochhammer_X_eq_cyclotomic_mul_of_mod_eq_one (F := F) hmd hk₁ hk₂
  exact ⟨N₀, hN_eq⟩

end PartialBlockModOne

section PeriodicShift

/-- At $l m$ ($m, d \ge 1$, $\gcd(d, m) = 1$), $(X^d; X^d)_{l m} = \Phi_m(X)^l D_{l m}$ with
$D_{l m}$ coprime to $\Phi_m(X)$. -/
theorem exists_qPochhammer_X_pow_self_mul {F : Type*} [Field F] [CharZero F] {m d : ℕ}
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hcop : Nat.Coprime d m) (l : ℕ) :
    ∃ D_lm : F[X], qPochhammer (Polynomial.X ^ d : F[X]) (Polynomial.X ^ d) (l * m) =
      Polynomial.cyclotomic m F ^ l * D_lm ∧ IsCoprime D_lm (Polynomial.cyclotomic m F) := by
  simpa [Nat.mul_div_cancel _ hm] using
    exists_qPochhammer_X_pow_self_eq_cyclotomic_pow_mul (F := F) hd hcop (l * m)

/-- At $l m$ ($m \ge 1$, $\gcd(d, m) = 1$), $(X; X^d)_{l m} = \Phi_m(X)^l N_{l m}$ with $N_{l m}$
coprime to $\Phi_m(X)$. -/
theorem exists_qPochhammer_X_mul {F : Type*} [Field F] [CharZero F] {m d : ℕ}
    (hm : 1 ≤ m) (hcop : Nat.Coprime d m) (l : ℕ) :
    ∃ N_lm : F[X], qPochhammer (Polynomial.X : F[X]) (Polynomial.X ^ d) (l * m) =
      Polynomial.cyclotomic m F ^ l * N_lm ∧ IsCoprime N_lm (Polynomial.cyclotomic m F) := by
  obtain ⟨j₀, ⟨hj₀_lt, hj₀_mod⟩, -⟩ := existsUnique_lt_add_mul_mod_eq_zero hm hcop 1
  obtain ⟨N₀, hN_eq, hN_cop⟩ := exists_qPochhammer_X_pow_eq_cyclotomic_pow_mul_of_mod_eq_zero
    (F := F) hm hcop (le_refl 1) hj₀_lt hj₀_mod (l * m)
  rw [pow_one, Nat.mul_div_cancel _ hm, Nat.mul_mod_left, ite_eq_right (Nat.not_lt_zero j₀),
    add_zero] at hN_eq
  exact ⟨N₀, hN_eq, hN_cop⟩

/-- Block-plus-remainder decomposition of $(X^d; X^d)_{l m + s}$ given a $\Phi_m(X)^l$-stripped
quotient $D_{l m}$ at $l m$. -/
theorem qPochhammer_X_pow_self_mul_add {R : Type*} [CommRing R] {m d l : ℕ} {D_lm : R[X]}
    (hD : qPochhammer (Polynomial.X ^ d : R[X]) (Polynomial.X ^ d) (l * m) =
      Polynomial.cyclotomic m R ^ l * D_lm) (s : ℕ) :
    qPochhammer (Polynomial.X ^ d : R[X]) (Polynomial.X ^ d) (l * m + s) =
      Polynomial.cyclotomic m R ^ l *
        (D_lm * qPochhammer (Polynomial.X ^ (d * l * m + d)) (Polynomial.X ^ d) s) := by
  rw [qPochhammer_add, hD, mul_assoc, ← pow_mul, ← pow_add,
    show d + d * (l * m) = d * l * m + d by ring]

/-- Block-plus-remainder decomposition of $(X; X^d)_{l m + s}$ given a $\Phi_m(X)^l$-stripped
quotient $N_{l m}$ at $l m$. -/
theorem qPochhammer_X_mul_add {R : Type*} [CommRing R] {m d l : ℕ} {N_lm : R[X]}
    (hN : qPochhammer (Polynomial.X : R[X]) (Polynomial.X ^ d) (l * m) =
      Polynomial.cyclotomic m R ^ l * N_lm) (s : ℕ) :
    qPochhammer (Polynomial.X : R[X]) (Polynomial.X ^ d) (l * m + s) =
      Polynomial.cyclotomic m R ^ l *
        (N_lm * qPochhammer (Polynomial.X ^ (1 + d * l * m)) (Polynomial.X ^ d) s) := by
  rw [qPochhammer_add, hN, mul_assoc, ← pow_mul, ← pow_succ',
    show d * (l * m) + 1 = 1 + d * l * m by ring]

/-- In any commutative ring `A`, congruence of the initial parameter modulo `p` propagates to
`QAnalogue.qPochhammer` of arbitrary length `s`. -/
theorem dvd_qPochhammer_sub_qPochhammer {A : Type*} [CommRing A] {p a b : A} (q : A)
    (h : p ∣ a - b) (s : ℕ) :
    p ∣ qPochhammer a q s - qPochhammer b q s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [qPochhammer_succ_right, qPochhammer_succ_right,
      show qPochhammer a q s * (1 - a * q ^ s) - qPochhammer b q s * (1 - b * q ^ s) =
        (qPochhammer a q s - qPochhammer b q s) * (1 - a * q ^ s) -
          qPochhammer b q s * q ^ s * (a - b) by ring]
    exact dvd_sub (dvd_mul_of_dvd_left ih _) (dvd_mul_of_dvd_right h _)

/-- Over any commutative ring `R`, if $m \mid M$, then $\Phi_m(X)$ divides
$(u X^M; q)_s - (u; q)_s$ in `R[X]`. -/
theorem cyclotomic_dvd_qPochhammer_mul_X_pow_sub {R : Type*} [CommRing R] (u q : R[X])
    {m M : ℕ} (hdvd : m ∣ M) (s : ℕ) :
    Polynomial.cyclotomic m R ∣ qPochhammer (u * Polynomial.X ^ M) q s - qPochhammer u q s := by
  refine dvd_qPochhammer_sub_qPochhammer q ?_ s
  obtain ⟨r, rfl⟩ := hdvd
  rw [show u * Polynomial.X ^ (m * r) - u = u * (Polynomial.X ^ (m * r) - 1) by ring,
    pow_sub_one_eq_mul_qInt]
  exact dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_left (Polynomial.cyclotomic.dvd_X_pow_sub_one m R) _) _

/-- Periodic shift congruence: $\Phi_m(X) \mid (X^{1 + d l m}; X^d)_s - (X; X^d)_s$ in `R[X]`. -/
theorem cyclotomic_dvd_qPochhammer_X_shift_sub {R : Type*} [CommRing R] (m d l s : ℕ) :
    Polynomial.cyclotomic m R ∣
      qPochhammer (Polynomial.X ^ (1 + d * l * m) : R[X]) (Polynomial.X ^ d) s -
        qPochhammer Polynomial.X (Polynomial.X ^ d) s := by
  rw [show (Polynomial.X ^ (1 + d * l * m) : R[X]) =
      Polynomial.X * Polynomial.X ^ (d * l * m) by rw [pow_add, pow_one]]
  exact cyclotomic_dvd_qPochhammer_mul_X_pow_sub Polynomial.X (Polynomial.X ^ d)
    (dvd_mul_left m (d * l)) s

/-- Periodic shift congruence: $\Phi_m(X) \mid (X^{d l m + d}; X^d)_s - (X^d; X^d)_s$ in `R[X]`. -/
theorem cyclotomic_dvd_qPochhammer_X_pow_shift_sub {R : Type*} [CommRing R] (m d l s : ℕ) :
    Polynomial.cyclotomic m R ∣
      qPochhammer (Polynomial.X ^ (d * l * m + d) : R[X]) (Polynomial.X ^ d) s -
        qPochhammer (Polynomial.X ^ d) (Polynomial.X ^ d) s := by
  rw [show (Polynomial.X ^ (d * l * m + d) : R[X]) =
      Polynomial.X ^ d * Polynomial.X ^ (d * l * m) by rw [← pow_add, add_comm]]
  exact cyclotomic_dvd_qPochhammer_mul_X_pow_sub (Polynomial.X ^ d) (Polynomial.X ^ d)
    (dvd_mul_left m (d * l)) s

/-- Periodic index congruence for polynomial $q$-integers: for $m > 1$ over any commutative
ring `R`, $\Phi_m(X) \mid [r + c m]_X - [r]_X$ in `R[X]`. -/
theorem cyclotomic_dvd_polyQInt_add_mul_sub {R : Type*} [CommRing R] {m : ℕ} (hm : 1 < m)
    (r c : ℕ) :
    Polynomial.cyclotomic m R ∣ polyQInt R (r + c * m) - polyQInt R r := by
  rw [show polyQInt R (r + c * m) - polyQInt R r = Polynomial.X ^ r * polyQInt R (c * m) by
    rw [polyQInt_def, polyQInt_def, polyQInt_def, qInt_add, add_sub_cancel_left]]
  exact dvd_mul_of_dvd_right (cyclotomic_dvd_polyQInt R (dvd_mul_left m c) (by omega)) _

end PeriodicShift

end QAnalogue

/-! ### Section 2: Ring-Equivalence Transfer and Multivariate `IsRelPrime` Lemmas -/

section EquivRelPrime

/-- Any ring equivalence preserves and reflects relative primality (`IsRelPrime`). -/
theorem RingEquiv.isRelPrime_iff {A B : Type*} [Semiring A] [Semiring B] (e : A ≃+* B) {x y : A} :
    IsRelPrime (e x) (e y) ↔ IsRelPrime x y :=
  ⟨IsRelPrime.of_map e, fun h ↦ IsRelPrime.of_map e.symm (a := e x) (b := e y) (by simpa using h)⟩

/-- Any algebra equivalence preserves and reflects relative primality (`IsRelPrime`). -/
theorem AlgEquiv.isRelPrime_iff {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) {x y : A} :
    IsRelPrime (e x) (e y) ↔ IsRelPrime x y :=
  e.toRingEquiv.isRelPrime_iff

end EquivRelPrime

namespace Polynomial

section DomainRelPrime

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Over an integral domain `R`, any nonzero constant polynomial `C p` is relatively prime to any
primitive linear polynomial `C u * X + C v` (`IsRelPrime u v`). -/
theorem isRelPrime_C_C_mul_X_add_C {p u v : R} (hp : p ≠ 0) (huv : IsRelPrime u v) :
    IsRelPrime (C p) (C u * X + C v) := by
  by_cases hu : u = 0
  · subst hu
    simpa using ((huv (dvd_zero v) dvd_rfl).map C).isRelPrime_right
  · rw [isRelPrime_comm, (irreducible_C_mul_X_add_C hu huv).isRelPrime_iff_not_dvd]
    rintro ⟨g, hg⟩
    have hg0 : g ≠ 0 := right_ne_zero_of_mul (hg ▸ C_ne_zero.mpr hp)
    have hdeg_lin : (C u * X + C v).natDegree = 1 := by compute_degree!
    have hne : C u * X + C v ≠ 0 := fun h0 ↦ by simp [h0] at hdeg_lin
    have hdeg : (C p).natDegree = 1 + g.natDegree := by rw [hg, natDegree_mul hne hg0, hdeg_lin]
    rw [natDegree_C] at hdeg
    omega

/-- Symmetric form of `Polynomial.isRelPrime_C_C_mul_X_add_C`. -/
theorem isRelPrime_C_mul_X_add_C_C {p u v : R} (hp : p ≠ 0) (huv : IsRelPrime u v) :
    IsRelPrime (C u * X + C v) (C p) :=
  (isRelPrime_C_C_mul_X_add_C hp huv).symm

/-- Over an integral domain `R`, a primitive linear polynomial `C u₁ * X + C v₁`
(`IsRelPrime u₁ v₁`) is relatively prime to `C u₂ * X + C v₂` whenever $u_1 v_2 \ne u_2 v_1$. -/
theorem isRelPrime_C_mul_X_add_C {u₁ v₁ u₂ v₂ : R} (h₁ : IsRelPrime u₁ v₁)
    (hdet : u₁ * v₂ ≠ u₂ * v₁) :
    IsRelPrime (C u₁ * X + C v₁) (C u₂ * X + C v₂) := by
  by_cases hu₁ : u₁ = 0
  · subst hu₁
    simpa using ((h₁ (dvd_zero v₁) dvd_rfl).map C).isRelPrime_left
  · rw [(irreducible_C_mul_X_add_C hu₁ h₁).isRelPrime_iff_not_dvd]
    rintro ⟨q, hq⟩
    have hf₁_deg : (C u₁ * X + C v₁).natDegree = 1 := by compute_degree!
    have hf₁_ne : C u₁ * X + C v₁ ≠ 0 := fun h0 ↦ by simp [h0] at hf₁_deg
    by_cases hq0 : q = 0
    · rw [hq0, mul_zero] at hq
      have hu₂ : u₂ = 0 := by simpa using congr_arg (fun f ↦ f.coeff 1) hq
      have hv₂ : v₂ = 0 := by simpa using congr_arg (fun f ↦ f.coeff 0) hq
      exact hdet (by simp [hu₂, hv₂])
    · have hle : (C u₂ * X + C v₂).natDegree ≤ 1 := by compute_degree!
      rw [hq, natDegree_mul hf₁_ne hq0, hf₁_deg] at hle
      rw [eq_C_of_natDegree_eq_zero (by omega : q.natDegree = 0)] at hq
      have hu₂ : u₂ = u₁ * q.coeff 0 := by simpa [coeff_C] using congr_arg (fun f ↦ f.coeff 1) hq
      have hv₂ : v₂ = v₁ * q.coeff 0 := by simpa [coeff_C] using congr_arg (fun f ↦ f.coeff 0) hq
      exact hdet (by rw [hu₂, hv₂]; ring)

end DomainRelPrime

end Polynomial

namespace MvPolynomial

open scoped Polynomial

section CommRingMvHelpers

variable {σ R : Type*} [CommRing R]

private lemma finSuccEquiv_rename_succ {r : ℕ} (p : MvPolynomial (Fin r) R) :
    finSuccEquiv R r (rename Fin.succ p) = Polynomial.C p := by
  have hcomp : (finSuccEquiv R r).toAlgHom.comp (rename Fin.succ) = Polynomial.CAlgHom := by
    ext j
    simp [finSuccEquiv_X_succ]
  exact DFunLike.congr_fun hcomp p

private lemma notMem_vars_X_pow {i j : σ} (hne : i ≠ j) (n : ℕ) :
    i ∉ ((X j : MvPolynomial σ R) ^ n).vars := by
  rw [show (X j : MvPolynomial σ R) ^ n = rename (fun _ : Unit ↦ j) (X () ^ n) by simp]
  intro hmem
  obtain ⟨_, -, rfl⟩ := mem_vars_rename _ _ hmem
  exact hne rfl

private lemma notMem_vars_qInt_X {i j : σ} (hne : i ≠ j) (n : ℕ) :
    i ∉ (QAnalogue.qInt (X j : MvPolynomial σ R) n).vars := by
  have hren : QAnalogue.qInt (X j : MvPolynomial σ R) n =
      rename (fun _ : Unit ↦ j) (QAnalogue.qInt (X () : MvPolynomial Unit R) n) := by
    simpa using (QAnalogue.map_qInt (rename (fun _ : Unit ↦ j)).toRingHom
      (X () : MvPolynomial Unit R) n).symm
  rw [hren]
  intro hmem
  obtain ⟨_, -, rfl⟩ := mem_vars_rename _ _ hmem
  exact hne rfl

private noncomputable def isolateVarEquiv [DecidableEq σ] (i : σ) :
    MvPolynomial σ R ≃ₐ[R] (MvPolynomial { j : σ // j ≠ i } R)[X] :=
  (renameEquiv R (Equiv.optionSubtypeNe i).symm).trans (optionEquivLeft R _)

private lemma exists_isolateVar_C [DecidableEq σ] {f : MvPolynomial σ R} {i : σ}
    (hif : i ∉ f.vars) :
    ∃ f' : MvPolynomial { j : σ // j ≠ i } R,
      (isolateVarEquiv (R := R) i).symm (Polynomial.C f') = f := by
  have he : (isolateVarEquiv (R := R) i).symm.toAlgHom.comp Polynomial.CAlgHom =
      rename Subtype.val := by ext; simp [isolateVarEquiv]
  obtain ⟨f', hf'⟩ :
      f ∈ ((isolateVarEquiv (R := R) i).symm.toAlgHom.comp Polynomial.CAlgHom).range :=
    he ▸ exists_rename_eq_of_vars_subset_range _ _ Subtype.val_injective (by simpa [Set.subset_def])
  exact ⟨f', hf'⟩

private lemma isolateVarEquiv_X [DecidableEq σ] (i : σ) :
    isolateVarEquiv (R := R) i (X i) = Polynomial.X := by
  simp [isolateVarEquiv, optionEquivLeft_apply]

end CommRingMvHelpers

section DomainMvRelPrime

variable {σ R : Type*} [CommRing R] [IsDomain R]

/-- In `MvPolynomial σ R` over an integral domain `R`, if `p ≠ 0` and none of `p, u, v` contain
the variable `i`, while `IsRelPrime u v`, then `IsRelPrime p (u * X i + v)`. -/
theorem isRelPrime_of_notMem_vars_mul_X_add {p u v : MvPolynomial σ R} {i : σ}
    (hp : p ≠ 0) (hip : i ∉ p.vars) (hiu : i ∉ u.vars) (hiv : i ∉ v.vars) (huv : IsRelPrime u v) :
    IsRelPrime p (u * X i + v) := by
  classical
  let e := isolateVarEquiv (R := R) i
  obtain ⟨p', rfl⟩ := exists_isolateVar_C hip
  obtain ⟨u', rfl⟩ := exists_isolateVar_C hiu
  obtain ⟨v', rfl⟩ := exists_isolateVar_C hiv
  have hp' : p' ≠ 0 := fun h0 ↦ hp (by simp [h0])
  have huv' : IsRelPrime u' v' := IsRelPrime.of_map Polynomial.C (e.symm.isRelPrime_iff.mp huv)
  rw [← e.isRelPrime_iff]
  simpa [e, e.apply_symm_apply, isolateVarEquiv_X] using
    Polynomial.isRelPrime_C_C_mul_X_add_C hp' huv'

/-- Symmetric form of `MvPolynomial.isRelPrime_of_notMem_vars_mul_X_add`. -/
theorem isRelPrime_mul_X_add_of_notMem_vars {p u v : MvPolynomial σ R} {i : σ}
    (hp : p ≠ 0) (hip : i ∉ p.vars) (hiu : i ∉ u.vars) (hiv : i ∉ v.vars) (huv : IsRelPrime u v) :
    IsRelPrime (u * X i + v) p :=
  (isRelPrime_of_notMem_vars_mul_X_add hp hip hiu hiv huv).symm

/-- In `MvPolynomial σ R` over an integral domain `R`, two polynomials linear in `X i` with
`X i`-free coefficients `u₁, v₁, u₂, v₂` are relatively prime whenever `IsRelPrime u₁ v₁` and
`u₁ * v₂ ≠ u₂ * v₁`. -/
theorem isRelPrime_mul_X_add {u₁ v₁ u₂ v₂ : MvPolynomial σ R} {i : σ}
    (hiu₁ : i ∉ u₁.vars) (hiv₁ : i ∉ v₁.vars) (hiu₂ : i ∉ u₂.vars) (hiv₂ : i ∉ v₂.vars)
    (h₁ : IsRelPrime u₁ v₁) (hdet : u₁ * v₂ ≠ u₂ * v₁) :
    IsRelPrime (u₁ * X i + v₁) (u₂ * X i + v₂) := by
  classical
  let e := isolateVarEquiv (R := R) i
  obtain ⟨u₁', rfl⟩ := exists_isolateVar_C hiu₁
  obtain ⟨v₁', rfl⟩ := exists_isolateVar_C hiv₁
  obtain ⟨u₂', rfl⟩ := exists_isolateVar_C hiu₂
  obtain ⟨v₂', rfl⟩ := exists_isolateVar_C hiv₂
  have h₁' : IsRelPrime u₁' v₁' := IsRelPrime.of_map Polynomial.C (e.symm.isRelPrime_iff.mp h₁)
  have hdet' : u₁' * v₂' ≠ u₂' * v₁' := fun heq ↦
    hdet (by rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, heq])
  rw [← e.isRelPrime_iff]
  simpa [e, e.apply_symm_apply, isolateVarEquiv_X] using
    Polynomial.isRelPrime_C_mul_X_add_C h₁' hdet'

/-- `MvPolynomial.finSuccEquiv` specialization: in `MvPolynomial (Fin (r + 1)) R`, any nonzero
`Fin.succ`-lifted polynomial is relatively prime to `rename Fin.succ u * X 0 + rename Fin.succ v`
when `IsRelPrime u v`. -/
theorem isRelPrime_rename_finSucc_mul_X_zero_add {r : ℕ} {p u v : MvPolynomial (Fin r) R}
    (hp : p ≠ 0) (huv : IsRelPrime u v) :
    IsRelPrime (rename Fin.succ p) (rename Fin.succ u * X 0 + rename Fin.succ v) := by
  rw [← (finSuccEquiv R r).isRelPrime_iff]
  simpa [finSuccEquiv_rename_succ, finSuccEquiv_X_zero] using
    Polynomial.isRelPrime_C_C_mul_X_add_C hp huv

/-- `MvPolynomial.finSuccEquiv` specialization for two linear polynomials in `X 0` over
`MvPolynomial (Fin r) R`. -/
theorem isRelPrime_rename_finSucc_mul_X_zero_add_pair {r : ℕ}
    {u₁ v₁ u₂ v₂ : MvPolynomial (Fin r) R} (h₁ : IsRelPrime u₁ v₁) (hdet : u₁ * v₂ ≠ u₂ * v₁) :
    IsRelPrime (rename Fin.succ u₁ * X 0 + rename Fin.succ v₁)
      (rename Fin.succ u₂ * X 0 + rename Fin.succ v₂) := by
  rw [← (finSuccEquiv R r).isRelPrime_iff]
  simpa [finSuccEquiv_rename_succ, finSuccEquiv_X_zero] using
    Polynomial.isRelPrime_C_mul_X_add_C h₁ hdet

private lemma qInt_X_ne_zero {n : ℕ} (hn : 1 ≤ n) (i : σ) :
    QAnalogue.qInt (X i : MvPolynomial σ R) n ≠ 0 := by
  intro h0
  have heval : (aeval (fun _ : σ ↦ (0 : R))).toRingHom
      (QAnalogue.qInt (X i : MvPolynomial σ R) n) = 0 := by rw [h0, map_zero]
  rw [QAnalogue.map_qInt] at heval
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr hn
  simp [QAnalogue.qInt_succ'] at heval

private lemma one_sub_X_mul_pow_ne_zero (i_a i_q : σ) (n : ℕ) :
    (1 - X i_a * X i_q ^ n : MvPolynomial σ R) ≠ 0 := fun h0 ↦ by
  simpa using congr_arg (aeval (fun _ : σ ↦ (0 : R))) h0

private lemma X_sub_pow_ne_zero {i_a i_q : σ} (hne : i_a ≠ i_q) (n : ℕ) :
    (X i_a - X i_q ^ n : MvPolynomial σ R) ≠ 0 := by
  classical
  intro h0
  rcases eq_or_ne n 0 with rfl | hn0
  · simpa using congr_arg (aeval (fun _ : σ ↦ (0 : R))) h0
  · have heval := congr_arg (aeval (fun k : σ ↦ if k = i_a then (1 : R) else 0)) h0
    simp [hne.symm, zero_pow hn0] at heval

/-- In `MvPolynomial σ R` over an integral domain `R`, for $n \ge 1$ and $i_a \ne i_q$, the
$q$-integer $[n]_{X_{i_q}}$ is relatively prime to $1 - X_{i_a} X_{i_q}^n$. -/
theorem isRelPrime_qInt_one_sub_X_mul_pow {i_q i_a : σ} {n : ℕ} (hne : i_a ≠ i_q) (hn : 1 ≤ n) :
    IsRelPrime (QAnalogue.qInt (X i_q : MvPolynomial σ R) n) (1 - X i_a * X i_q ^ n) := by
  rw [show (1 - X i_a * X i_q ^ n : MvPolynomial σ R) = (-X i_q ^ n) * X i_a + 1 by ring]
  refine isRelPrime_of_notMem_vars_mul_X_add (qInt_X_ne_zero hn i_q)
    (notMem_vars_qInt_X hne n) ?_ (by simp) isRelPrime_one_right
  rw [vars_neg]; exact notMem_vars_X_pow hne n

/-- In `MvPolynomial σ R` over an integral domain `R`, for $n \ge 1$ and $i_a \ne i_q$, the
$q$-integer $[n]_{X_{i_q}}$ is relatively prime to $X_{i_a} - X_{i_q}^n$. -/
theorem isRelPrime_qInt_X_sub_pow {i_q i_a : σ} {n : ℕ} (hne : i_a ≠ i_q) (hn : 1 ≤ n) :
    IsRelPrime (QAnalogue.qInt (X i_q : MvPolynomial σ R) n) (X i_a - X i_q ^ n) := by
  rw [show (X i_a - X i_q ^ n : MvPolynomial σ R) = 1 * X i_a + (-X i_q ^ n) by ring]
  refine isRelPrime_of_notMem_vars_mul_X_add (qInt_X_ne_zero hn i_q)
    (notMem_vars_qInt_X hne n) (by simp) ?_ isRelPrime_one_left
  rw [vars_neg]; exact notMem_vars_X_pow hne n

/-- In `MvPolynomial σ R` over an integral domain `R`, for $n \ge 1$ and $i_a \ne i_q$, the
creative microscoping factors $1 - X_{i_a} X_{i_q}^n$ and $X_{i_a} - X_{i_q}^n$ are relatively
prime. -/
theorem isRelPrime_one_sub_X_mul_pow_X_sub_pow {i_q i_a : σ} {n : ℕ} (hne : i_a ≠ i_q)
    (hn : 1 ≤ n) :
    IsRelPrime (1 - X i_a * X i_q ^ n : MvPolynomial σ R) (X i_a - X i_q ^ n) := by
  rw [show (1 - X i_a * X i_q ^ n : MvPolynomial σ R) = (-X i_q ^ n) * X i_a + 1 by ring,
    show (X i_a - X i_q ^ n : MvPolynomial σ R) = 1 * X i_a + (-X i_q ^ n) by ring]
  refine isRelPrime_mul_X_add ?_ (by simp) (by simp) ?_ isRelPrime_one_right ?_
  · rw [vars_neg]; exact notMem_vars_X_pow hne n
  · rw [vars_neg]; exact notMem_vars_X_pow hne n
  · intro hdet
    have heval := congr_arg (aeval (fun _ : σ ↦ (0 : R))) hdet
    simp [zero_pow (by omega : n ≠ 0)] at heval

end DomainMvRelPrime

section UFDMvRelPrime

variable {σ R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]

/-- In `MvPolynomial σ R` over a UFD `R`, for $n \ge 1$ and $i_a \ne i_q$, $[n]_{X_{i_q}}$ is
relatively prime to $(1 - X_{i_a} X_{i_q}^n)(X_{i_a} - X_{i_q}^n)$. -/
theorem isRelPrime_qInt_microscoping_pair {i_q i_a : σ} {n : ℕ} (hne : i_a ≠ i_q) (hn : 1 ≤ n) :
    IsRelPrime (QAnalogue.qInt (X i_q : MvPolynomial σ R) n)
      ((1 - X i_a * X i_q ^ n) * (X i_a - X i_q ^ n)) :=
  (isRelPrime_qInt_one_sub_X_mul_pow hne hn).mul_right (isRelPrime_qInt_X_sub_pow hne hn)

/-- In `MvPolynomial σ R` over a UFD `R`, for pairwise distinct variables $i_q, i_a, i_b$, the two
parameter moduli $(1 - X_{i_a} X_{i_q}^n)(X_{i_a} - X_{i_q}^n)$ and
$(1 - X_{i_b} X_{i_q}^n)(X_{i_b} - X_{i_q}^n)$ are relatively prime. -/
theorem isRelPrime_microscoping_pairs {i_q i_a i_b : σ} (haq : i_a ≠ i_q) (hbq : i_b ≠ i_q)
    (hba : i_b ≠ i_a) (n : ℕ) :
    IsRelPrime ((1 - X i_a * X i_q ^ n : MvPolynomial σ R) * (X i_a - X i_q ^ n))
      ((1 - X i_b * X i_q ^ n) * (X i_b - X i_q ^ n)) := by
  set P := (1 - X i_a * X i_q ^ n : MvPolynomial σ R) * (X i_a - X i_q ^ n)
  have hP_ne : P ≠ 0 := mul_ne_zero (one_sub_X_mul_pow_ne_zero i_a i_q n) (X_sub_pow_ne_zero haq n)
  have hP_vars : i_b ∉ P.vars := by
    have hren : P = rename (Bool.rec i_q i_a)
        ((1 - X true * X false ^ n : MvPolynomial Bool R) * (X true - X false ^ n)) := by simp [P]
    rw [hren]
    intro hmem
    obtain ⟨b, -, hb⟩ := mem_vars_rename _ _ hmem
    cases b <;> simp_all
  have h₁ : IsRelPrime P (1 - X i_b * X i_q ^ n) := by
    rw [show (1 - X i_b * X i_q ^ n : MvPolynomial σ R) = (-X i_q ^ n) * X i_b + 1 by ring]
    refine isRelPrime_of_notMem_vars_mul_X_add hP_ne hP_vars ?_ (by simp) isRelPrime_one_right
    rw [vars_neg]; exact notMem_vars_X_pow hbq n
  have h₂ : IsRelPrime P (X i_b - X i_q ^ n) := by
    rw [show (X i_b - X i_q ^ n : MvPolynomial σ R) = 1 * X i_b + (-X i_q ^ n) by ring]
    refine isRelPrime_of_notMem_vars_mul_X_add hP_ne hP_vars (by simp) ?_ isRelPrime_one_left
    rw [vars_neg]; exact notMem_vars_X_pow hbq n
  exact h₁.mul_right h₂

/-- Concrete intended-domain non-vacuity check over $\mathbb{Q}$ for multivariate creative
microscoping coprimality ($n = 5$) and shifted $q$-Pochhammer cyclotomic valuations
($m = 7$, $d = 3$, $k = 10$). -/
theorem mvPolynomial_and_qPochhammer_rat_witness :
    (let q : MvPolynomial (Fin 3) ℚ := X 0; let a : MvPolynomial (Fin 3) ℚ := X 1
     let b : MvPolynomial (Fin 3) ℚ := X 2
     IsRelPrime (QAnalogue.qInt q 5) ((1 - a * q ^ 5) * (a - q ^ 5)) ∧
       IsRelPrime (QAnalogue.qInt q 5) ((1 - b * q ^ 5) * (b - q ^ 5)) ∧
       IsRelPrime ((1 - a * q ^ 5) * (a - q ^ 5)) ((1 - b * q ^ 5) * (b - q ^ 5))) ∧
    ((∃ N₀ : ℚ[X], QAnalogue.qPochhammer Polynomial.X (Polynomial.X ^ 3) 10 =
          Polynomial.cyclotomic 7 ℚ ^ 2 * N₀ ∧ IsCoprime N₀ (Polynomial.cyclotomic 7 ℚ)) ∧
      (∃ D₀ : ℚ[X], QAnalogue.qPochhammer (Polynomial.X ^ 3 : ℚ[X]) (Polynomial.X ^ 3) 10 =
          Polynomial.cyclotomic 7 ℚ ^ 1 * D₀ ∧ IsCoprime D₀ (Polynomial.cyclotomic 7 ℚ))) :=
  ⟨⟨isRelPrime_qInt_microscoping_pair (by decide) (by omega),
    isRelPrime_qInt_microscoping_pair (by decide) (by omega),
    isRelPrime_microscoping_pairs (by decide) (by decide) (by decide) 5⟩,
   ⟨by simpa using QAnalogue.exists_qPochhammer_X_eq_cyclotomic_pow_mul_of_mod_eq_one
         (F := ℚ) (m := 7) (d := 3) (by decide) (by decide) 10,
    by simpa using QAnalogue.exists_qPochhammer_X_pow_self_eq_cyclotomic_pow_mul
         (F := ℚ) (m := 7) (d := 3) (by decide) (by decide) 10⟩⟩

end UFDMvRelPrime

end MvPolynomial
