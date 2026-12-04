module

public import PaperLib.NumberTheory.LegendreSymbol.GaussSum
public import PaperLib.NumberTheory.UnitaryShimura.VolumeFactor
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.NumberTheory.HilbertSymbol.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Padic

/-!
# Space-Dependent Volume Factors and Miyake Eisenstein Parameters

Space-dependent local-global volume factors $\mathbf{b}_{V,k}(s)$ and $\mathbf{A}_V(s)$, signed
ramified prime invariants, and Miyake Eisenstein-series parameters for unitary Shimura varieties
associated with an imaginary quadratic field of odd fundamental discriminant $-D$.

## Main declarations

* `UnitaryShimura.ellStar`, `UnitaryShimura.bangBeta`, `UnitaryShimura.bangBetaProd`:
  signed ramified prime $\ell^*$, local parameter $\beta_\ell$, and divisor product $\beta_r$.
* `UnitaryShimura.volFactorB`, `UnitaryShimura.volFactorAProd`,
  `UnitaryShimura.volFactorB_mul_succ`, `UnitaryShimura.volFactorAProd_eq_prod_volFactorB`,
  `UnitaryShimura.volFactorB_zero_pos_rat`, `UnitaryShimura.volFactorAProd_zero_pos_rat`,
  `UnitaryShimura.volFactorAProd_two_zero_eq`, `UnitaryShimura.two_mul_logDeriv_volFactorAProd_two`:
  space-dependent volume factors, factorization, positive rationality, and surface-case formulas.
* `UnitaryShimura.epsFactor`, `UnitaryShimura.quadTau`, `UnitaryShimura.unitaryLFuncImprim`,
  `UnitaryShimura.miyakeA`, `UnitaryShimura.miyakeB`, `UnitaryShimura.gammaFactor`,
  `UnitaryShimura.gammaProd`, `UnitaryShimura.inv_volFactorB_zero_eq_neg_miyakeA_mul_prod`,
  `UnitaryShimura.bangBetaProd_eq_gammaProd_mul_miyakeB`,
  `UnitaryShimura.prod_inv_one_add_bangBeta_mul_sum_log`,
  `UnitaryShimura.neg_log_add_sum_bangBeta_div`:
  Gauss-sum factors, Miyake Eisenstein parameters, cusp factors, and divisor/logarithmic identities.
-/

public section

open Complex Filter Topology
open scoped Real Nat

namespace UnitaryShimura

section SpaceDependentFactors

private lemma mod_four_eq_three_of_odd {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (hodd : Odd D) : D % 4 = 3 := by
  have := hD.emod_four_eq_zero_or_one; have := Nat.odd_iff.mp hodd; omega

private lemma squarefree_of_odd {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D) :
    Squarefree D := by
  have hmod := mod_four_eq_three_of_odd hD hodd
  have hsf : Squarefree (-(D : ℤ)) := by
    rcases Int.isFundamentalDiscr_iff_squarefree.mp hD with ⟨_, h⟩ | ⟨h0, _⟩
    · exact h
    · omega
  exact Int.squarefree_natCast.mp (fun x hx ↦ hsf x (hx.trans (dvd_neg.mpr dvd_rfl)))

private lemma nat_cpow_half_eq_sqrt (n : ℕ) : (n : ℂ) ^ ((1 : ℂ) / 2) = (Real.sqrt n : ℂ) := by
  rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow (Nat.cast_nonneg n), Real.sqrt_eq_rpow]

private lemma nat_cpow_odd_half {n : ℕ} (hn : n ≠ 0) (m : ℕ) :
    (n : ℂ) ^ (((2 * m + 1 : ℕ) : ℂ) / 2) = (n : ℂ) ^ m * (Real.sqrt n : ℂ) := by
  rw [show ((2 * m + 1 : ℕ) : ℂ) / 2 = (m : ℂ) + (1 / 2 : ℂ) by push_cast; ring,
    Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn), Complex.cpow_natCast, nat_cpow_half_eq_sqrt]

private lemma nat_cpow_even_half (n m : ℕ) :
    (n : ℂ) ^ (((m + m : ℕ) : ℂ) / 2) = (n : ℂ) ^ m := by
  rw [← two_mul, Nat.cast_mul, Nat.cast_ofNat,
    mul_div_cancel_left₀ _ (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_natCast]

/-- The signed ramified prime factor
$\ell^* = \left(\frac{-1}{\ell}\right) \mathrm{inv}_\ell(V) \ell$. -/
noncomputable def ellStar (inv : ℕ → ℤ) (ℓ : ℕ) : ℝ :=
  (jacobiSym (-1) ℓ : ℝ) * (inv ℓ : ℝ) * (ℓ : ℝ)

/-- Defining formula for `UnitaryShimura.ellStar`. -/
theorem ellStar_def (inv : ℕ → ℤ) (ℓ : ℕ) :
    ellStar inv ℓ = (jacobiSym (-1) ℓ : ℝ) * (inv ℓ : ℝ) * (ℓ : ℝ) := by rw [ellStar]

/-- For prime `ℓ`, `ellStar inv ℓ = (legendreSym ℓ (-1) : ℝ) * (inv ℓ : ℝ) * (ℓ : ℝ)`. -/
theorem ellStar_eq_legendreSym (inv : ℕ → ℤ) (ℓ : ℕ) [Fact ℓ.Prime] :
    ellStar inv ℓ = (legendreSym ℓ (-1) : ℝ) * (inv ℓ : ℝ) * (ℓ : ℝ) := by
  rw [ellStar_def, jacobiSym.legendreSym.to_jacobiSym]

/-- The local Euler-factor sign-power parameter $\beta_\ell$ for dimension `n` and `inv`. -/
noncomputable def bangBeta (inv : ℕ → ℤ) (n ℓ : ℕ) : ℝ :=
  (-1 : ℝ) ^ (n + 1) *
    if Even n then (jacobiSym (-1) ℓ : ℝ) ^ (n / 2) * (inv ℓ : ℝ) * (ℓ : ℝ) ^ (n / 2)
    else (jacobiSym (-1) ℓ : ℝ) ^ ((n - 1) / 2) * (inv ℓ : ℝ) * (ℓ : ℝ) ^ ((n - 1) / 2)

/-- Defining formula for `UnitaryShimura.bangBeta`. -/
theorem bangBeta_def (inv : ℕ → ℤ) (n ℓ : ℕ) :
    bangBeta inv n ℓ = (-1 : ℝ) ^ (n + 1) *
      if Even n then (jacobiSym (-1) ℓ : ℝ) ^ (n / 2) * (inv ℓ : ℝ) * (ℓ : ℝ) ^ (n / 2)
      else (jacobiSym (-1) ℓ : ℝ) ^ ((n - 1) / 2) * (inv ℓ : ℝ) * (ℓ : ℝ) ^ ((n - 1) / 2) := by
  rw [bangBeta]

/-- Multiplicative divisor product $\beta_r = \prod_{\ell \mid r} \beta_\ell$. -/
noncomputable def bangBetaProd (inv : ℕ → ℤ) (n r : ℕ) : ℝ := ∏ ℓ ∈ r.primeFactors, bangBeta inv n ℓ

/-- Defining formula for `UnitaryShimura.bangBetaProd`. -/
theorem bangBetaProd_def (inv : ℕ → ℤ) (n r : ℕ) :
    bangBetaProd inv n r = ∏ ℓ ∈ r.primeFactors, bangBeta inv n ℓ := by rw [bangBetaProd]

/-- The space-dependent factor $\mathbf{b}_{V,k}(s)$. -/
noncomputable def volFactorB (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (inv : ℕ → ℤ)
    (k : ℕ) (s : ℂ) : ℂ :=
  if k ≤ 1 then volFactorA D hD k s
  else if Even k then
    volFactorA D hD k s *
      ∏ ℓ ∈ D.primeFactors,
        (1 + (jacobiSym (-1) ℓ : ℂ) ^ (k / 2) * (inv ℓ : ℂ) * (ℓ : ℂ) ^ (-s - (k : ℂ) / 2))
  else
    volFactorA D hD k s *
      ∏ ℓ ∈ D.primeFactors,
        (1 + (jacobiSym (-1) ℓ : ℂ) ^ ((k - 1) / 2) * (inv ℓ : ℂ) *
          (ℓ : ℂ) ^ (-s + (1 - (k : ℂ)) / 2))⁻¹

/-- Defining formula for `UnitaryShimura.volFactorB`. -/
theorem volFactorB_def (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (inv : ℕ → ℤ)
    (k : ℕ) (s : ℂ) :
    volFactorB D hD inv k s =
      if k ≤ 1 then volFactorA D hD k s
      else if Even k then
        volFactorA D hD k s *
          ∏ ℓ ∈ D.primeFactors,
            (1 + (jacobiSym (-1) ℓ : ℂ) ^ (k / 2) * (inv ℓ : ℂ) * (ℓ : ℂ) ^ (-s - (k : ℂ) / 2))
      else
        volFactorA D hD k s *
          ∏ ℓ ∈ D.primeFactors,
            (1 + (jacobiSym (-1) ℓ : ℂ) ^ ((k - 1) / 2) * (inv ℓ : ℂ) *
              (ℓ : ℂ) ^ (-s + (1 - (k : ℂ)) / 2))⁻¹ := by
  rw [volFactorB]

/-- At `k = 1`, `volFactorB D hD inv 1 s = volFactorA D hD 1 s`. -/
@[simp] theorem volFactorB_one (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (inv : ℕ → ℤ)
    (s : ℂ) : volFactorB D hD inv 1 s = volFactorA D hD 1 s := by
  rw [volFactorB_def, ite_eq_left le_rfl]

/-- The total volume factor $\mathbf{A}_V(s)$. -/
noncomputable def volFactorAProd (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (inv : ℕ → ℤ)
    (n : ℕ) (s : ℂ) : ℂ :=
  (∏ k ∈ Finset.Icc 1 n, volFactorA D hD k s) *
    if Even n then
      ∏ ℓ ∈ D.primeFactors,
        (1 + (jacobiSym (-1) ℓ : ℂ) ^ (n / 2) * (inv ℓ : ℂ) * (ℓ : ℂ) ^ (-s - (n : ℂ) / 2))
    else 1

/-- Defining formula for `UnitaryShimura.volFactorAProd`. -/
theorem volFactorAProd_def (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (inv : ℕ → ℤ)
    (n : ℕ) (s : ℂ) :
    volFactorAProd D hD inv n s =
      (∏ k ∈ Finset.Icc 1 n, volFactorA D hD k s) *
        if Even n then
          ∏ ℓ ∈ D.primeFactors,
            (1 + (jacobiSym (-1) ℓ : ℂ) ^ (n / 2) * (inv ℓ : ℂ) * (ℓ : ℂ) ^ (-s - (n : ℂ) / 2))
        else 1 := by
  rw [volFactorAProd]

private lemma odd_of_mem_pf {D ℓ : ℕ} (hodd : Odd D) (hℓ : ℓ ∈ D.primeFactors) : Odd ℓ :=
  hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hℓ)

private lemma jacobiSym_neg_one_sq {ℓ : ℕ} (hℓ : Odd ℓ) : jacobiSym (-1) ℓ ^ 2 = 1 := by
  rw [jacobiSym.at_neg_one hℓ, ZMod.χ₄_nat_mod_four]
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hℓ) with h | h <;> rw [h] <;> decide

private lemma prime_ge_three_of_mem_odd {D ℓ : ℕ} (hodd : Odd D) (hℓ : ℓ ∈ D.primeFactors) :
    3 ≤ ℓ := by
  have hp := (Nat.prime_of_mem_primeFactors hℓ).two_le
  have h2 := Nat.odd_iff.mp (odd_of_mem_pf hodd hℓ); omega

private lemma one_add_local_ne_zero {D ℓ k : ℕ} {inv : ℕ → ℤ} (hodd : Odd D)
    (hℓ : ℓ ∈ D.primeFactors) (hinv : ∀ p ∈ D.primeFactors, inv p = 1 ∨ inv p = -1)
    {s : ℂ} (hs : -((k : ℝ) / 2) < s.re) :
    (1 : ℂ) + (jacobiSym (-1) ℓ : ℂ) ^ k * (inv ℓ : ℂ) * (ℓ : ℂ) ^ (-s - (k : ℂ)) ≠ 0 := by
  have hℓ3 := prime_ge_three_of_mem_odd hodd hℓ
  have hJ : ‖(jacobiSym (-1) ℓ : ℂ)‖ = 1 := by
    rcases sq_eq_one_iff.mp (jacobiSym_neg_one_sq (odd_of_mem_pf hodd hℓ)) with h | h <;> simp [h]
  have hI : ‖(inv ℓ : ℂ)‖ = 1 := by rcases hinv ℓ hℓ with h | h <;> simp [h]
  have hnorm : ‖(jacobiSym (-1) ℓ : ℂ) ^ k * (inv ℓ : ℂ) * (ℓ : ℂ) ^ (-s - (k : ℂ))‖ < 1 := by
    rw [norm_mul, norm_mul, norm_pow, hJ, one_pow, one_mul, hI, one_mul,
      Complex.norm_natCast_cpow_of_pos (by omega)]
    have : (-s - (k : ℂ)).re < 0 := by
      simp only [Complex.sub_re, Complex.neg_re, Complex.natCast_re]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < ℓ)) this
  intro h0
  have h1 := eq_neg_of_add_eq_zero_right h0
  rw [h1, norm_neg, norm_one] at hnorm; exact lt_irrefl 1 hnorm

private lemma prod_local_mul_inv_eq_one {D m : ℕ} {inv : ℕ → ℤ} (hodd : Odd D)
    (hinv : ∀ ℓ ∈ D.primeFactors, inv ℓ = 1 ∨ inv ℓ = -1) {s : ℂ} (hs : -((m : ℝ) / 2) < s.re) :
    (∏ ℓ ∈ D.primeFactors,
      (1 + (jacobiSym (-1) ℓ : ℂ) ^ m * (inv ℓ : ℂ) * (ℓ : ℂ) ^ (-s - (m : ℂ)))) *
    (∏ ℓ ∈ D.primeFactors,
      (1 + (jacobiSym (-1) ℓ : ℂ) ^ m * (inv ℓ : ℂ) * (ℓ : ℂ) ^ (-s - (m : ℂ)))⁻¹) = 1 := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun ℓ hℓ ↦ mul_inv_cancel₀ (one_add_local_ne_zero hodd hℓ hinv hs)

/-- Pairwise cancellation for `volFactorB` for even `k ≥ 2` and `Re(s) > -(k/2)/2`. -/
theorem volFactorB_mul_succ (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    {inv : ℕ → ℤ} (hinv : ∀ ℓ ∈ D.primeFactors, inv ℓ = 1 ∨ inv ℓ = -1)
    {k : ℕ} (hk : 2 ≤ k) (heven : Even k) {s : ℂ} (hs : -((k / 2 : ℕ) : ℝ) / 2 < s.re) :
    volFactorB D hD inv k s * volFactorB D hD inv (k + 1) s =
      volFactorA D hD k s * volFactorA D hD (k + 1) s := by
  obtain ⟨m, rfl⟩ := heven
  have hm : 1 ≤ m := by omega
  have hdiv : (m + m) / 2 = m := by omega
  have hodd1 : ¬ Even (m + m + 1) := by rw [Nat.even_add_one]; exact not_not.mpr ⟨m, rfl⟩
  rw [volFactorB_def, volFactorB_def, ite_eq_right (by omega : ¬ m + m ≤ 1),
    ite_eq_left ⟨m, rfl⟩, ite_eq_right (by omega : ¬ m + m + 1 ≤ 1), ite_eq_right hodd1,
    Nat.add_sub_cancel, hdiv]
  have hhs : -((m : ℝ) / 2) < s.re := by rw [hdiv] at hs; linarith
  have hcan := prod_local_mul_inv_eq_one hodd hinv hhs
  simp_rw [show -s + (1 - ((m + m + 1 : ℕ) : ℂ)) / 2 = -s - (m : ℂ) by push_cast; ring,
    show -s - ((m + m : ℕ) : ℂ) / 2 = -s - (m : ℂ) by push_cast; ring] at hcan ⊢
  set P := ∏ ℓ ∈ D.primeFactors,
    (1 + (jacobiSym (-1) ℓ : ℂ) ^ m * (inv ℓ : ℂ) * (ℓ : ℂ) ^ (-s - (m : ℂ)))
  set Q := ∏ ℓ ∈ D.primeFactors,
    (1 + (jacobiSym (-1) ℓ : ℂ) ^ m * (inv ℓ : ℂ) * (ℓ : ℂ) ^ (-s - (m : ℂ)))⁻¹
  calc volFactorA D hD (m + m) s * P * (volFactorA D hD (m + m + 1) s * Q)
      = volFactorA D hD (m + m) s * volFactorA D hD (m + m + 1) s * (P * Q) := by ring
    _ = volFactorA D hD (m + m) s * volFactorA D hD (m + m + 1) s := by rw [hcan, mul_one]

/-- Factorization $\mathbf{A}_V(s) = \prod_{k = 1}^{n} \mathbf{b}_{V,k}(s)$ for $n \ge 1$ and
$\mathrm{Re}(s) > -1/2$. -/
theorem volFactorAProd_eq_prod_volFactorB (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (hodd : Odd D) {inv : ℕ → ℤ} (hinv : ∀ ℓ ∈ D.primeFactors, inv ℓ = 1 ∨ inv ℓ = -1)
    {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : -(1 / 2 : ℝ) < s.re) :
    volFactorAProd D hD inv n s = ∏ k ∈ Finset.Icc 1 n, volFactorB D hD inv k s := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [volFactorAProd_def, Finset.Icc_self, Finset.prod_singleton, Finset.prod_singleton,
      ite_eq_right (Nat.not_even_iff_odd.mpr odd_one), mul_one, volFactorB_one]
  | succ m hm ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1), ← ih]
    rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ho
    · have hr : 1 ≤ r := by omega
      have hdiv : (r + r) / 2 = r := by omega
      have hodd1 : ¬ Even (r + r + 1) := by rw [Nat.even_add_one]; exact not_not.mpr ⟨r, rfl⟩
      rw [volFactorAProd_def, volFactorAProd_def,
        Finset.prod_Icc_succ_top (by omega : 1 ≤ r + r + 1),
        ite_eq_right hodd1, mul_one, ite_eq_left ⟨r, rfl⟩, volFactorB_def,
        ite_eq_right (by omega : ¬ r + r + 1 ≤ 1), ite_eq_right hodd1, Nat.add_sub_cancel, hdiv]
      have hhs : -((r : ℝ) / 2) < s.re := by linarith [show (1 : ℝ) ≤ r from by exact_mod_cast hr]
      have hcan := prod_local_mul_inv_eq_one hodd hinv hhs
      simp_rw [show -s + (1 - ((r + r + 1 : ℕ) : ℂ)) / 2 = -s - (r : ℂ) by push_cast; ring,
        show -s - ((r + r : ℕ) : ℂ) / 2 = -s - (r : ℂ) by push_cast; ring] at hcan ⊢
      set P := ∏ ℓ ∈ D.primeFactors,
        (1 + (jacobiSym (-1) ℓ : ℂ) ^ r * (inv ℓ : ℂ) * (ℓ : ℂ) ^ (-s - (r : ℂ)))
      set Q := ∏ ℓ ∈ D.primeFactors,
        (1 + (jacobiSym (-1) ℓ : ℂ) ^ r * (inv ℓ : ℂ) * (ℓ : ℂ) ^ (-s - (r : ℂ)))⁻¹
      calc (∏ k ∈ Finset.Icc 1 (r + r), volFactorA D hD k s) * volFactorA D hD (r + r + 1) s
          = (∏ k ∈ Finset.Icc 1 (r + r), volFactorA D hD k s) * volFactorA D hD (r + r + 1) s *
              (P * Q) := by rw [hcan, mul_one]
        _ = (∏ k ∈ Finset.Icc 1 (r + r), volFactorA D hD k s) * P *
              (volFactorA D hD (r + r + 1) s * Q) := by ring
    · have he1 : Even (m + 1) := ho.add_one
      rw [volFactorAProd_def, volFactorAProd_def, Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1),
        ite_eq_left he1, ite_eq_right (Nat.not_even_iff_odd.mpr ho), mul_one,
        volFactorB_def, ite_eq_right (by omega : ¬ m + 1 ≤ 1), ite_eq_left he1]; ring

/-- Multiplicative step recurrence
$\mathbf{A}_V^{(n+1)}(s) = \mathbf{A}_V^{(n)}(s) \mathbf{b}_{V,n+1}(s)$. -/
theorem volFactorAProd_succ (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    {inv : ℕ → ℤ} (hinv : ∀ ℓ ∈ D.primeFactors, inv ℓ = 1 ∨ inv ℓ = -1)
    {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : -(1 / 2 : ℝ) < s.re) :
    volFactorAProd D hD inv (n + 1) s =
      volFactorAProd D hD inv n s * volFactorB D hD inv (n + 1) s := by
  rw [volFactorAProd_eq_prod_volFactorB D hD hodd hinv (by omega : 1 ≤ n + 1) hs,
    Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1),
    ← volFactorAProd_eq_prod_volFactorB D hD hodd hinv hn hs]

private lemma local_euler_zero_pos_rat {D ℓ m : ℕ} {inv : ℕ → ℤ} (hodd : Odd D)
    (hℓ : ℓ ∈ D.primeFactors) (hinv : ∀ p ∈ D.primeFactors, inv p = 1 ∨ inv p = -1)
    (hm : 1 ≤ m) :
    ∃ q : ℚ, 0 < q ∧
      (1 : ℂ) + (jacobiSym (-1) ℓ : ℂ) ^ m * (inv ℓ : ℂ) * (ℓ : ℂ) ^ (-(m : ℂ)) = (q : ℂ) := by
  have hℓ3 := prime_ge_three_of_mem_odd hodd hℓ
  refine ⟨1 + (jacobiSym (-1) ℓ : ℚ) ^ m * (inv ℓ : ℚ) * ((ℓ : ℚ) ^ m)⁻¹, ?_, ?_⟩
  · have hJ : |(jacobiSym (-1) ℓ : ℚ)| = 1 := by
      rcases sq_eq_one_iff.mp (jacobiSym_neg_one_sq (odd_of_mem_pf hodd hℓ)) with h | h <;> simp [h]
    have hI : |(inv ℓ : ℚ)| = 1 := by rcases hinv ℓ hℓ with h | h <;> simp [h]
    have hpow : (3 : ℚ) ≤ (ℓ : ℚ) ^ m := by
      calc (3 : ℚ) ≤ (ℓ : ℚ) := by exact_mod_cast hℓ3
        _ = (ℓ : ℚ) ^ 1 := (pow_one _).symm
        _ ≤ (ℓ : ℚ) ^ m := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ ℓ)) hm
    have hlt : |(jacobiSym (-1) ℓ : ℚ) ^ m * (inv ℓ : ℚ) * ((ℓ : ℚ) ^ m)⁻¹| < 1 := by
      rw [abs_mul, abs_mul, abs_pow, hJ, one_pow, one_mul, hI, one_mul, abs_inv,
        abs_of_pos (by positivity : (0 : ℚ) < (ℓ : ℚ) ^ m)]
      exact inv_lt_one_of_one_lt₀ (by linarith)
    linarith [(abs_lt.mp hlt).1]
  · rw [Complex.cpow_neg, Complex.cpow_natCast]; push_cast; rfl

/-- For `k ≥ 1`, `volFactorB D hD inv k 0` is a positive rational number. -/
theorem volFactorB_zero_pos_rat (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    {inv : ℕ → ℤ} (hinv : ∀ ℓ ∈ D.primeFactors, inv ℓ = 1 ∨ inv ℓ = -1) {k : ℕ} (hk : 1 ≤ k) :
    ∃ q : ℚ, 0 < q ∧ volFactorB D hD inv k 0 = (q : ℂ) := by
  obtain ⟨qa, hqa_pos, hqa⟩ := volFactorA_zero_rational D hD hk
  by_cases hk1 : k ≤ 1
  · exact ⟨qa, hqa_pos, by rw [volFactorB_def, ite_eq_left hk1, hqa]⟩
  · rw [volFactorB_def, ite_eq_right hk1]
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm : 1 ≤ m := by omega
      classical
      choose f hf_pos hf_eq using fun ℓ (hℓ : ℓ ∈ D.primeFactors) ↦
        local_euler_zero_pos_rat hodd hℓ hinv hm
      refine ⟨qa * ∏ ℓ ∈ D.primeFactors.attach, f ℓ.1 ℓ.2,
        mul_pos hqa_pos (Finset.prod_pos fun x _ ↦ hf_pos x.1 x.2), ?_⟩
      rw [ite_eq_left ⟨m, rfl⟩, hqa, Rat.cast_mul, Rat.cast_prod,
        ← Finset.prod_attach (s := D.primeFactors), show (m + m) / 2 = m by omega,
        show -(0 : ℂ) - ((m + m : ℕ) : ℂ) / 2 = -(m : ℂ) by push_cast; ring]
      congr 1; exact Finset.prod_congr rfl fun x _ ↦ hf_eq x.1 x.2
    · have hm : 1 ≤ m := by omega
      classical
      choose f hf_pos hf_eq using fun ℓ (hℓ : ℓ ∈ D.primeFactors) ↦
        local_euler_zero_pos_rat hodd hℓ hinv hm
      refine ⟨qa * ∏ ℓ ∈ D.primeFactors.attach, (f ℓ.1 ℓ.2)⁻¹,
        mul_pos hqa_pos (Finset.prod_pos fun x _ ↦ inv_pos.mpr (hf_pos x.1 x.2)), ?_⟩
      rw [ite_eq_right (Nat.not_even_iff_odd.mpr ⟨m, rfl⟩), hqa, Rat.cast_mul, Rat.cast_prod,
        ← Finset.prod_attach (s := D.primeFactors), show (2 * m + 1 - 1) / 2 = m by omega]
      congr 1; refine Finset.prod_congr rfl fun x _ ↦ ?_
      rw [show -(0 : ℂ) + (1 - ((2 * m + 1 : ℕ) : ℂ)) / 2 = -(m : ℂ) by push_cast; ring,
        hf_eq x.1 x.2, Rat.cast_inv]

/-- For `n ≥ 1`, `volFactorAProd D hD inv n 0` is a positive rational number. -/
theorem volFactorAProd_zero_pos_rat (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    {inv : ℕ → ℤ} (hinv : ∀ ℓ ∈ D.primeFactors, inv ℓ = 1 ∨ inv ℓ = -1) {n : ℕ} (hn : 1 ≤ n) :
    ∃ q : ℚ, 0 < q ∧ volFactorAProd D hD inv n 0 = (q : ℂ) := by
  rw [volFactorAProd_eq_prod_volFactorB D hD hodd hinv hn (by norm_num)]
  classical
  choose f hf_pos hf_eq using fun k (hk : k ∈ Finset.Icc 1 n) ↦
    volFactorB_zero_pos_rat D hD hodd hinv (Finset.mem_Icc.mp hk).1
  refine ⟨∏ k ∈ (Finset.Icc 1 n).attach, f k.1 k.2, Finset.prod_pos fun x _ ↦ hf_pos x.1 x.2, ?_⟩
  rw [Rat.cast_prod, ← Finset.prod_attach (s := Finset.Icc 1 n)]
  exact Finset.prod_congr rfl fun x _ ↦ hf_eq x.1 x.2

private lemma prod_jacobiSym_neg_one (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (hodd : Odd D) : ∏ ℓ ∈ D.primeFactors, jacobiSym (-1) ℓ = -1 := by
  have hmul : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      ∏ ℓ ∈ s, jacobiSym (-1) ℓ = jacobiSym (-1) (∏ ℓ ∈ s, ℓ) := by
    intro s hs; induction s using Finset.cons_induction with
    | empty => simp
    | cons p s hp ih =>
      rw [Finset.prod_cons, Finset.prod_cons, ih fun q hq ↦ hs q (Finset.mem_cons_of_mem hq),
        jacobiSym.mul_right' (-1) (hs p (Finset.mem_cons_self p s)).ne_zero
          (Finset.prod_ne_zero_iff.mpr fun q hq ↦ (hs q (Finset.mem_cons_of_mem hq)).ne_zero)]
  rw [hmul D.primeFactors fun _ h ↦ Nat.prime_of_mem_primeFactors h,
    Nat.prod_primeFactors_of_squarefree (squarefree_of_odd hD hodd), jacobiSym.at_neg_one hodd,
    ZMod.χ₄_nat_mod_four, mod_four_eq_three_of_odd hD hodd]
  decide

private lemma prod_legendreSym_neg_one_mul_inv (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (hodd : Odd D) {inv : ℕ → ℤ} (hprod : ∏ ℓ ∈ D.primeFactors, inv ℓ = -1) :
    ∏ ℓ ∈ D.primeFactors, jacobiSym (-1) ℓ * inv ℓ = 1 := by
  rw [Finset.prod_mul_distrib, prod_jacobiSym_neg_one D hD hodd, hprod]; norm_num

/-- Surface-case volume formula at `n = 2`. -/
theorem volFactorAProd_two_zero_eq (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    {inv : ℕ → ℤ} (hinv : ∀ ℓ ∈ D.primeFactors, inv ℓ = 1 ∨ inv ℓ = -1)
    (hprod : ∏ ℓ ∈ D.primeFactors, inv ℓ = -1)
    {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K = -(D : ℤ)) :
    volFactorAProd D hD inv 2 0 =
      (NumberField.classNumber K : ℂ) / (24 * (Nat.card (NumberField.RingOfIntegers K)ˣ : ℂ)) *
        ∏ ℓ ∈ D.primeFactors, (1 + (ellStar inv ℓ : ℂ)) := by
  have hprod_D : (D : ℂ) = ∏ ℓ ∈ D.primeFactors, (ℓ : ℂ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree (squarefree_of_odd hD hodd)]
  have hsign1 : (∏ ℓ ∈ D.primeFactors, (jacobiSym (-1) ℓ : ℂ) * (inv ℓ : ℂ)) = 1 := by
    exact_mod_cast prod_legendreSym_neg_one_mul_inv D hD hodd hprod
  rw [volFactorAProd_def, show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide,
    Finset.prod_pair (by decide), ite_eq_left even_two,
    volFactorA_one_zero_eq D hD hK hdiscr, volFactorA_two_zero_eq D hD]
  set P := ∏ ℓ ∈ D.primeFactors, (1 + (jacobiSym (-1) ℓ : ℂ) ^ (2 / 2) * (inv ℓ : ℂ) *
    (ℓ : ℂ) ^ (-(0 : ℂ) - ((2 : ℕ) : ℂ) / 2))
  have hprod_eq : (D : ℂ) * P = ∏ ℓ ∈ D.primeFactors, (1 + (ellStar inv ℓ : ℂ)) := by
    calc (D : ℂ) * P
        = (∏ ℓ ∈ D.primeFactors, (ℓ : ℂ)) * P *
            (∏ ℓ ∈ D.primeFactors, (jacobiSym (-1) ℓ : ℂ) * (inv ℓ : ℂ)) := by
          rw [← hprod_D, hsign1, mul_one]
      _ = ∏ ℓ ∈ D.primeFactors, ((ℓ : ℂ) *
            (1 + (jacobiSym (-1) ℓ : ℂ) ^ (2 / 2) * (inv ℓ : ℂ) *
              (ℓ : ℂ) ^ (-(0 : ℂ) - ((2 : ℕ) : ℂ) / 2)) *
            ((jacobiSym (-1) ℓ : ℂ) * (inv ℓ : ℂ))) := by
          simp only [P]; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      _ = ∏ ℓ ∈ D.primeFactors, (1 + (ellStar inv ℓ : ℂ)) := by
          refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
          have hℓne : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hℓ).ne_zero
          have hJsq : (jacobiSym (-1) ℓ : ℂ) ^ 2 = 1 := by
            exact_mod_cast jacobiSym_neg_one_sq (odd_of_mem_pf hodd hℓ)
          have hIsq : (inv ℓ : ℂ) ^ 2 = 1 := by rcases hinv ℓ hℓ with h | h <;> simp [h]
          rw [ellStar_def, show (2 / 2 : ℕ) = 1 by rfl, pow_one,
            show -(0 : ℂ) - ((2 : ℕ) : ℂ) / 2 = (-1 : ℂ) by norm_num, Complex.cpow_neg_one]
          push_cast; field_simp
          linear_combination (inv ℓ : ℂ) ^ 2 * hJsq + hIsq
  calc _ = (NumberField.classNumber K : ℂ) / (24 * (Nat.card (NumberField.RingOfIntegers K)ˣ : ℂ)) *
          ((D : ℂ) * P) := by ring
    _ = _ := by rw [hprod_eq]

private lemma abs_bangBeta_ge_three {D ℓ n : ℕ} {inv : ℕ → ℤ} (hodd : Odd D)
    (hℓ : ℓ ∈ D.primeFactors) (hinv : ∀ p ∈ D.primeFactors, inv p = 1 ∨ inv p = -1) (hn : 2 ≤ n) :
    3 ≤ |bangBeta inv n ℓ| := by
  have hℓ3 := prime_ge_three_of_mem_odd hodd hℓ
  have hJ : |(jacobiSym (-1) ℓ : ℝ)| = 1 := by
    rcases sq_eq_one_iff.mp (jacobiSym_neg_one_sq (odd_of_mem_pf hodd hℓ)) with h | h <;> simp [h]
  have hI : |(inv ℓ : ℝ)| = 1 := by rcases hinv ℓ hℓ with h | h <;> simp [h]
  rw [bangBeta_def, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  split_ifs with he
  · rw [abs_mul, abs_mul, abs_pow, hJ, one_pow, one_mul, hI, one_mul, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg ℓ)]
    calc (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ3
      _ = (ℓ : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (ℓ : ℝ) ^ (n / 2) := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ ℓ)) (by omega)
  · have h2 : 1 ≤ (n - 1) / 2 := by obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp he; omega
    rw [abs_mul, abs_mul, abs_pow, hJ, one_pow, one_mul, hI, one_mul, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg ℓ)]
    calc (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ3
      _ = (ℓ : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (ℓ : ℝ) ^ ((n - 1) / 2) :=
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ ℓ)) h2

private lemma one_add_ellStar_ne_zero {D ℓ : ℕ} {inv : ℕ → ℤ} (hodd : Odd D)
    (hℓ : ℓ ∈ D.primeFactors) (hinv : ∀ p ∈ D.primeFactors, inv p = 1 ∨ inv p = -1) :
    1 + ellStar inv ℓ ≠ 0 := by
  have h1 := abs_bangBeta_ge_three (n := 2) hodd hℓ hinv le_rfl
  rw [bangBeta_def, ite_eq_left even_two, show (2 : ℕ) / 2 = 1 by rfl, pow_one, pow_one,
    Odd.neg_one_pow (by decide : Odd (2 + 1)), neg_one_mul, abs_neg, ← ellStar_def] at h1
  intro h0; have : ellStar inv ℓ = -1 := by linarith
  rw [this, abs_neg, abs_one] at h1; linarith

/-- Surface-case logarithmic derivative relation at `n = 2`. -/
theorem two_mul_logDeriv_volFactorAProd_two (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (hodd : Odd D) {inv : ℕ → ℤ} (hinv : ∀ ℓ ∈ D.primeFactors, inv ℓ = 1 ∨ inv ℓ = -1) :
    2 * (logDeriv (volFactorAProd D hD inv 2) 0).re - 2 * volConstC0 D hD 2 + Real.log D =
      -2 - 4 * (logDeriv riemannZeta (-1)).re -
        ∑ ℓ ∈ D.primeFactors, (1 - ellStar inv ℓ) / (1 + ellStar inv ℓ) * Real.log ℓ := by
  have : NeZero D := neZero_of_isFundamentalDiscr_neg hD
  have hsf := squarefree_of_odd hD hodd
  let Lfac : ℕ → ℂ → ℂ := fun ℓ s ↦
    1 + (jacobiSym (-1) ℓ : ℂ) * (inv ℓ : ℂ) * (ℓ : ℂ) ^ (-s - 1)
  have hfun : volFactorAProd D hD inv 2 = fun s ↦
      (volFactorA D hD 1 s * volFactorA D hD 2 s) * ∏ ℓ ∈ D.primeFactors, Lfac ℓ s := by
    funext s
    rw [volFactorAProd_def, show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide,
      Finset.prod_pair (by decide), ite_eq_left even_two]
    congr 1; refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
    simp [Lfac, show (2 / 2 : ℕ) = 1 by rfl]
  have hdA (k : ℕ) (hk : 1 ≤ k) : DifferentiableAt ℂ (volFactorA D hD k) 0 :=
    differentiableAt_volFactorA_zero D hD hk
  have hfac_ne (ℓ : ℕ) (hℓ : ℓ ∈ D.primeFactors) : Lfac ℓ 0 ≠ 0 := by
    simpa [Lfac] using one_add_local_ne_zero hodd hℓ hinv (k := 1) (s := 0) (by norm_num)
  have hd_fac (ℓ : ℕ) (hℓ : ℓ ∈ D.primeFactors) : DifferentiableAt ℂ (Lfac ℓ) 0 :=
    (differentiableAt_const _).add ((differentiableAt_const _).mul
      (((hasDerivAt_neg' (0 : ℂ)).sub_const 1).differentiableAt.const_cpow
        (Or.inl (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hℓ).ne_zero))))
  have hld_fac (ℓ : ℕ) (hℓ : ℓ ∈ D.primeFactors) :
      logDeriv (Lfac ℓ) 0 = -(((Real.log ℓ / (1 + ellStar inv ℓ) : ℝ) : ℂ)) := by
    have hℓpos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hℓ).pos
    have hℓne : (ℓ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℓpos.ne'
    have hJsq : (jacobiSym (-1) ℓ : ℂ) ^ 2 = 1 := by
      exact_mod_cast jacobiSym_neg_one_sq (odd_of_mem_pf hodd hℓ)
    have hIsq : (inv ℓ : ℂ) ^ 2 = 1 := by rcases hinv ℓ hℓ with h | h <;> simp [h]
    have hd : HasDerivAt (Lfac ℓ)
        ((jacobiSym (-1) ℓ : ℂ) * (inv ℓ : ℂ) *
          ((ℓ : ℂ) ^ (-(0 : ℂ) - 1) * Complex.log ℓ * (-1))) 0 := by
      simpa [Lfac, Pi.add_def] using (hasDerivAt_const (0 : ℂ) (1 : ℂ)).add
        ((((hasDerivAt_neg' (0 : ℂ)).sub_const 1).const_cpow (Or.inl hℓne)).const_mul
          ((jacobiSym (-1) ℓ : ℂ) * (inv ℓ : ℂ)))
    have hden1 : Lfac ℓ 0 ≠ 0 := hfac_ne ℓ hℓ
    have hden2 : (1 : ℂ) + (ellStar inv ℓ : ℂ) ≠ 0 := by
      exact_mod_cast one_add_ellStar_ne_zero hodd hℓ hinv
    have hlog : Complex.log (ℓ : ℂ) = (Real.log ℓ : ℂ) := by
      rw [show (ℓ : ℂ) = ((ℓ : ℝ) : ℂ) by norm_cast, ← Complex.ofReal_log hℓpos.le]
    rw [logDeriv_apply, hd.deriv]
    simp only [Lfac, neg_zero, zero_sub, Complex.cpow_neg_one] at hden1 ⊢
    have hden1' : (ℓ : ℂ) + (jacobiSym (-1) ℓ : ℂ) * (inv ℓ : ℂ) ≠ 0 := fun h0 ↦
      hden1 (by field_simp; linear_combination h0)
    rw [ellStar_def] at hden2; push_cast at hden2
    rw [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, ellStar_def]
    push_cast; rw [hlog]; field_simp; ring_nf; rw [hJsq, hIsq]; ring
  have hld : logDeriv (volFactorAProd D hD inv 2) 0 =
      logDeriv (volFactorA D hD 1) 0 + logDeriv (volFactorA D hD 2) 0 -
        ∑ ℓ ∈ D.primeFactors, (((Real.log ℓ / (1 + ellStar inv ℓ) : ℝ) : ℂ)) := by
    rw [hfun,
      logDeriv_fun_mul (f := fun s ↦ volFactorA D hD 1 s * volFactorA D hD 2 s)
        (g := fun s ↦ ∏ ℓ ∈ D.primeFactors, Lfac ℓ s) 0
        (mul_ne_zero (volFactorA_zero_ne_zero D hD le_rfl)
          (volFactorA_zero_ne_zero D hD (by decide)))
        (Finset.prod_ne_zero_iff.mpr hfac_ne) ((hdA 1 le_rfl).mul (hdA 2 (by decide)))
        (DifferentiableAt.fun_finsetProd hd_fac),
      logDeriv_fun_mul (f := volFactorA D hD 1) (g := volFactorA D hD 2) 0
        (volFactorA_zero_ne_zero D hD le_rfl) (volFactorA_zero_ne_zero D hD (by decide))
        (hdA 1 le_rfl) (hdA 2 (by decide)),
      logDeriv_fun_prod hfac_ne hd_fac, Finset.sum_congr rfl hld_fac,
      Finset.sum_neg_distrib, ← sub_eq_add_neg]
  have hre := congrArg Complex.re hld
  rw [Complex.sub_re, Complex.add_re, Complex.re_sum] at hre; simp_rw [Complex.ofReal_re] at hre
  have hlogD : Real.log D = ∑ ℓ ∈ D.primeFactors, Real.log ℓ := by
    rw [show (D : ℝ) = ∏ ℓ ∈ D.primeFactors, (ℓ : ℝ) by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsf],
      Real.log_prod fun ℓ hℓ ↦ Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hℓ).ne_zero]
  have hsum_eq : Real.log D - 2 * ∑ ℓ ∈ D.primeFactors, Real.log ℓ / (1 + ellStar inv ℓ) =
      -∑ ℓ ∈ D.primeFactors, (1 - ellStar inv ℓ) / (1 + ellStar inv ℓ) * Real.log ℓ := by
    rw [hlogD, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hden := one_add_ellStar_ne_zero hodd hℓ hinv; field_simp; ring
  have h12 := logDeriv_volFactorA_one_add_two D hD; linarith

/-- The Gauss-sum fourth-root-of-unity factor $\epsilon_r \in \{1, i\}$ for odd $r$. -/
noncomputable def epsFactor (r : ℕ) : ℂ := if r % 4 = 1 then 1 else Complex.I

/-- Defining formula for `UnitaryShimura.epsFactor`. -/
theorem epsFactor_def (r : ℕ) :
    epsFactor r = if r % 4 = 1 then 1 else Complex.I := by rw [epsFactor]

/-- The quadratic Gauss sum $\tau(\varepsilon_r) = \epsilon_r \sqrt{r}$. -/
noncomputable def quadTau (r : ℕ) : ℂ := epsFactor r * (Real.sqrt r : ℂ)

/-- Defining formula for `UnitaryShimura.quadTau`. -/
theorem quadTau_def (r : ℕ) : quadTau r = epsFactor r * (Real.sqrt r : ℂ) := by rw [quadTau]

/-- For odd `r`, `quadTau r = ZMod.quadGaussSum 1 r`. -/
theorem quadTau_eq_quadGaussSum {r : ℕ} (hr : Odd r) : quadTau r = ZMod.quadGaussSum 1 r := by
  rw [quadTau_def, epsFactor_def, ZMod.quadGaussSum_one_of_odd_eq_I_pow hr]
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hr) with h | h
  · rw [ite_eq_left h, show (r - 1) / 2 % 2 = 0 by omega, pow_zero]
  · rw [ite_eq_right (by omega : r % 4 ≠ 1), show (r - 1) / 2 % 2 = 1 by omega, pow_one]

/-- The $L$-function $L_D(s, \varepsilon_D^n)$ with Euler factors at $\ell \mid D$ removed. -/
noncomputable def unitaryLFuncImprim (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (n : ℕ)
    (s : ℂ) : ℂ :=
  unitaryLFunc D hD n s * if Even n then ∏ ℓ ∈ D.primeFactors, (1 - (ℓ : ℂ) ^ (-s)) else 1

/-- Defining formula for `UnitaryShimura.unitaryLFuncImprim`. -/
theorem unitaryLFuncImprim_def (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (n : ℕ) (s : ℂ) :
    unitaryLFuncImprim D hD n s = unitaryLFunc D hD n s *
      if Even n then ∏ ℓ ∈ D.primeFactors, (1 - (ℓ : ℂ) ^ (-s)) else 1 := by rw [unitaryLFuncImprim]

/-- Miyake Eisenstein-series parameter $a$. -/
noncomputable def miyakeA (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (n : ℕ) : ℂ :=
  if Even n then (-2 * Real.pi * Complex.I) ^ n * (ArithmeticFunction.moebius D : ℂ) /
      ((D : ℂ) ^ n * Complex.Gamma n * unitaryLFuncImprim D hD n n)
  else (-2 * Real.pi * Complex.I) ^ n * quadTau D /
      ((D : ℂ) ^ n * Complex.Gamma n * unitaryLFuncImprim D hD n n)

/-- Defining formula for `UnitaryShimura.miyakeA`. -/
theorem miyakeA_def (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (n : ℕ) :
    miyakeA D hD n = if Even n then
        (-2 * Real.pi * Complex.I) ^ n * (ArithmeticFunction.moebius D : ℂ) /
          ((D : ℂ) ^ n * Complex.Gamma n * unitaryLFuncImprim D hD n n)
      else (-2 * Real.pi * Complex.I) ^ n * quadTau D /
          ((D : ℂ) ^ n * Complex.Gamma n * unitaryLFuncImprim D hD n n) := by rw [miyakeA]

/-- Miyake Eisenstein-series parameter $b_r$ for $r \mid D$. -/
noncomputable def miyakeB (D : ℕ) (n r : ℕ) : ℂ :=
  if Even n then (r : ℂ) ^ ((n : ℂ) / 2) * (ArithmeticFunction.moebius r : ℂ)
  else (r : ℂ) ^ ((n : ℂ) / 2) * (jacobiSym (D / r : ℕ) r : ℂ) * quadTau (D / r) / quadTau D

/-- Defining formula for `UnitaryShimura.miyakeB`. -/
theorem miyakeB_def (D : ℕ) (n r : ℕ) :
    miyakeB D n r = if Even n then (r : ℂ) ^ ((n : ℂ) / 2) * (ArithmeticFunction.moebius r : ℂ)
      else (r : ℂ) ^ ((n : ℂ) / 2) * (jacobiSym (D / r : ℕ) r : ℂ) *
        quadTau (D / r) / quadTau D := by rw [miyakeB]

/-- Local cusp factor $\gamma_\ell = \epsilon_\ell^{-n} (D, \ell)_\ell^n \mathrm{inv}_\ell(V)$. -/
noncomputable def gammaFactor (D : ℕ) (inv : ℕ → ℤ) (n ℓ : ℕ) : ℂ :=
  if h : ℓ.Prime then
    have : Fact ℓ.Prime := ⟨h⟩
    if hD : D ≠ 0 then (epsFactor ℓ)⁻¹ ^ n * ((TauCeti.hilbertSymbol
        (Units.mk0 (D : ℚ_[ℓ]) (Nat.cast_ne_zero.mpr hD))
        (Units.mk0 (ℓ : ℚ_[ℓ]) (Nat.cast_ne_zero.mpr h.ne_zero)) : ℤˣ) : ℂ) ^ n * (inv ℓ : ℂ)
    else 0 else 0

/-- Defining formula for `UnitaryShimura.gammaFactor`. -/
theorem gammaFactor_def (D : ℕ) (inv : ℕ → ℤ) (n ℓ : ℕ) :
    gammaFactor D inv n ℓ = if h : ℓ.Prime then
        have : Fact ℓ.Prime := ⟨h⟩
        if hD : D ≠ 0 then (epsFactor ℓ)⁻¹ ^ n * ((TauCeti.hilbertSymbol
          (Units.mk0 (D : ℚ_[ℓ]) (Nat.cast_ne_zero.mpr hD))
          (Units.mk0 (ℓ : ℚ_[ℓ]) (Nat.cast_ne_zero.mpr h.ne_zero)) : ℤˣ) : ℂ) ^ n * (inv ℓ : ℂ)
        else 0 else 0 := by rw [gammaFactor]

/-- Divisor product $\gamma_r = \prod_{\ell \mid r} \gamma_\ell$. -/
noncomputable def gammaProd (D : ℕ) (inv : ℕ → ℤ) (n r : ℕ) : ℂ :=
  ∏ ℓ ∈ r.primeFactors, gammaFactor D inv n ℓ

/-- Defining formula for `UnitaryShimura.gammaProd`. -/
theorem gammaProd_def (D : ℕ) (inv : ℕ → ℤ) (n r : ℕ) :
    gammaProd D inv n r = ∏ ℓ ∈ r.primeFactors, gammaFactor D inv n ℓ := by rw [gammaProd]

private lemma sum_powerset_primeFactors_eq_divisors {D : ℕ} (hsf : Squarefree D) (hD0 : D ≠ 0)
    {M : Type*} [AddCommMonoid M] (f : Finset ℕ → M) (g : ℕ → M)
    (hfg : ∀ s ⊆ D.primeFactors, f s = g (∏ ℓ ∈ s, ℓ)) :
    ∑ s ∈ D.primeFactors.powerset, f s = ∑ r ∈ D.divisors, g r := by
  refine Finset.sum_bij (fun s _ ↦ ∏ ℓ ∈ s, ℓ) (fun s hs ↦ Nat.mem_divisors.mpr ⟨by
      rw [← Nat.prod_primeFactors_of_squarefree hsf]
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp hs), hD0⟩)
    (fun s₁ hs₁ s₂ hs₂ h ↦ by
      rw [← Nat.primeFactors_prod fun p hp ↦
          Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs₁ hp),
        ← Nat.primeFactors_prod fun p hp ↦
          Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs₂ hp), h])
    (fun r hr ↦ let ⟨hrD, _⟩ := Nat.mem_divisors.mp hr
      ⟨r.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hrD hD0),
        Nat.prod_primeFactors_of_squarefree (hsf.squarefree_of_dvd hrD)⟩)
    (fun s hs ↦ hfg s (Finset.mem_powerset.mp hs))

/-- Product-to-divisor-sum expansion
$\prod_{\ell \mid D} (1 + \beta_\ell) = \sum_{r \mid D} \beta_r$. -/
theorem prod_one_add_bangBeta_eq_sum_divisors (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (hodd : Odd D) (inv : ℕ → ℤ) (n : ℕ) :
    ∏ ℓ ∈ D.primeFactors, (1 + (bangBeta inv n ℓ : ℂ)) =
      ∑ r ∈ D.divisors, (bangBetaProd inv n r : ℂ) := by
  rw [Finset.prod_one_add]
  refine sum_powerset_primeFactors_eq_divisors (squarefree_of_odd hD hodd)
    (neZero_of_isFundamentalDiscr_neg hD).ne _ _ fun s hs ↦ ?_
  rw [bangBetaProd_def, Nat.primeFactors_prod fun p hp ↦ Nat.prime_of_mem_primeFactors (hs hp),
    Complex.ofReal_prod]

private lemma moebius_of_squarefree {r : ℕ} (hr : Squarefree r) :
    (ArithmeticFunction.moebius r : ℂ) = (-1 : ℂ) ^ r.primeFactors.card := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree hr,
    ← (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hr.ne_zero).mpr hr,
    ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
  push_cast; rfl

/-- Inverse of the local-global volume factor at $s = 0$:
$(\mathbf{b}_{V,n}(0))^{-1} = -a \prod_{\ell \mid D} (1 + \beta_\ell)$ for $n \ge 2$. -/
theorem inv_volFactorB_zero_eq_neg_miyakeA_mul_prod (D : ℕ)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D) {inv : ℕ → ℤ}
    (hinv : ∀ ℓ ∈ D.primeFactors, inv ℓ = 1 ∨ inv ℓ = -1)
    (hprod : ∏ ℓ ∈ D.primeFactors, inv ℓ = -1) {n : ℕ} (hn : 2 ≤ n) :
    (volFactorB D hD inv n 0)⁻¹ =
      -miyakeA D hD n * ∏ ℓ ∈ D.primeFactors, (1 + (bangBeta inv n ℓ : ℂ)) := by
  have hsf := squarefree_of_odd hD hodd
  have hDne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (neZero_of_isFundamentalDiscr_neg hD).ne
  have hDprod : (D : ℂ) = ∏ ℓ ∈ D.primeFactors, (ℓ : ℂ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsf]
  have hLne : unitaryLFunc D hD n n ≠ 0 := fun h ↦ by
    have hpos := unitaryLFunc_nat_pos D hD (by omega : 1 ≤ n)
    have hre := congrArg Complex.re h; rw [Complex.zero_re] at hre; linarith [hpos.1]
  have hΓne : Complex.Gamma (n : ℂ) ≠ 0 := Complex.Gamma_ne_zero fun m h ↦ by
    have hre := congrArg Complex.re h; simp at hre
    linarith [show (2 : ℝ) ≤ n from by exact_mod_cast hn, show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
  have hJprod := prod_jacobiSym_neg_one D hD hodd
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : 1 ≤ m := by omega
    have hdiv : (m + m) / 2 = m := by omega
    have hsign : (∏ ℓ ∈ D.primeFactors, (jacobiSym (-1) ℓ : ℂ) ^ m * (inv ℓ : ℂ)) =
        (-1 : ℂ) ^ m * (-1 : ℂ) := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow,
        show (∏ ℓ ∈ D.primeFactors, (jacobiSym (-1) ℓ : ℂ)) = (-1 : ℂ) by exact_mod_cast hJprod,
        show (∏ ℓ ∈ D.primeFactors, (inv ℓ : ℂ)) = (-1 : ℂ) by exact_mod_cast hprod]
    have hpf : (∏ _ℓ ∈ D.primeFactors, (-1 : ℂ)) *
        (∏ ℓ ∈ D.primeFactors, (1 + (bangBeta inv (m + m) ℓ : ℂ))) /
          ((D : ℂ) ^ m * ∏ ℓ ∈ D.primeFactors, (1 - (ℓ : ℂ) ^ (-((m + m : ℕ) : ℂ)))) =
        ((-1 : ℂ) ^ m * (-1 : ℂ)) * (∏ ℓ ∈ D.primeFactors, (1 + (jacobiSym (-1) ℓ : ℂ) ^ m *
          (inv ℓ : ℂ) * (ℓ : ℂ) ^ (-(m : ℂ))))⁻¹ := by
      rw [← hsign, hDprod, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
        ← Finset.prod_div_distrib, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
      have hℓ3 := prime_ge_three_of_mem_odd hodd hℓ
      have hℓne : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hJsq : (jacobiSym (-1) ℓ : ℂ) ^ 2 = 1 := by
        exact_mod_cast jacobiSym_neg_one_sq (odd_of_mem_pf hodd hℓ)
      have hIsq : (inv ℓ : ℂ) ^ 2 = 1 := by rcases hinv ℓ hℓ with h | h <;> simp [h]
      have hεsq : ((jacobiSym (-1) ℓ : ℂ) ^ m * (inv ℓ : ℂ)) ^ 2 = 1 := by
        rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul, hJsq, one_pow, one_mul, hIsq]
      rw [bangBeta_def, ite_eq_left ⟨m, rfl⟩, hdiv,
        Odd.neg_one_pow (show Odd (m + m + 1) from ⟨m, by omega⟩),
        Complex.cpow_neg, Complex.cpow_natCast, Complex.cpow_neg, Complex.cpow_natCast,
        pow_add (ℓ : ℂ) m m]
      push_cast
      have h1ne : (1 : ℂ) + (jacobiSym (-1) ℓ : ℂ) ^ m * (inv ℓ : ℂ) * ((ℓ : ℂ) ^ m)⁻¹ ≠ 0 := by
        simpa [Complex.cpow_neg, Complex.cpow_natCast] using one_add_local_ne_zero hodd hℓ hinv
          (k := m) (s := 0) (by rw [Complex.zero_re]; exact neg_neg_of_pos (by positivity))
      have h2ne : (1 : ℂ) - ((ℓ : ℂ) ^ m * (ℓ : ℂ) ^ m)⁻¹ ≠ 0 := fun h0 ↦ by
        have hre := congrArg Complex.re (inv_eq_one.mp (sub_eq_zero.mp h0).symm)
        have h3 : (3 : ℝ) ≤ (ℓ : ℝ) ^ m := by
          calc (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ3
            _ = (ℓ : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (ℓ : ℝ) ^ m := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ ℓ)) hm
        rw [show ((ℓ : ℂ) ^ m * (ℓ : ℂ) ^ m) = (((ℓ : ℝ) ^ m * (ℓ : ℝ) ^ m : ℝ) : ℂ) by
          push_cast; rfl, Complex.ofReal_re, Complex.one_re] at hre
        nlinarith
      have hLm : (ℓ : ℂ) ^ m ≠ 0 := pow_ne_zero m hℓne
      have hdenA : ((ℓ : ℂ) ^ m) ^ 2 - 1 ≠ 0 := fun h0 ↦ h2ne (by field_simp; linear_combination h0)
      have hdenB : (ℓ : ℂ) ^ m + (jacobiSym (-1) ℓ : ℂ) ^ m * (inv ℓ : ℂ) ≠ 0 := fun h0 ↦
        h1ne (by field_simp; linear_combination h0)
      field_simp; linear_combination (ℓ : ℂ) ^ m * hεsq
    rw [volFactorB_def, ite_eq_right (by omega : ¬ m + m ≤ 1), ite_eq_left ⟨m, rfl⟩,
      volFactorA_def, zero_add, mul_zero, zero_add, miyakeA_def, ite_eq_left ⟨m, rfl⟩,
      unitaryLFuncImprim_def, ite_eq_left ⟨m, rfl⟩, moebius_of_squarefree hsf, nat_cpow_even_half,
      pow_add (D : ℂ) m m,
      show (-2 * (Real.pi : ℂ) * Complex.I) ^ (m + m) =
          (-1 : ℂ) ^ m * (2 : ℂ) ^ (m + m) * (Real.pi : ℂ) ^ (m + m) by
        rw [← two_mul, mul_pow, mul_pow, show (-2 : ℂ) ^ (2 * m) = (2 : ℂ) ^ (2 * m) by
          rw [pow_mul, pow_mul]; norm_num, pow_mul Complex.I 2 m, Complex.I_sq]; ring,
      show ((-1 : ℂ) ^ D.primeFactors.card) = ∏ _ℓ ∈ D.primeFactors, (-1 : ℂ) by simp,
      Complex.cpow_natCast, hdiv,
      show -(0 : ℂ) - ((m + m : ℕ) : ℂ) / 2 = -(m : ℂ) by push_cast; ring]
    have : (Real.pi : ℂ) ^ (m + m) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have : (2 : ℂ) ^ (m + m) ≠ 0 := pow_ne_zero _ (by norm_num)
    have : (D : ℂ) ^ m ≠ 0 := pow_ne_zero m hDne
    have : (∏ ℓ ∈ D.primeFactors, (1 - (ℓ : ℂ) ^ (-((m + m : ℕ) : ℂ)))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun ℓ hℓ ↦ by
        have hℓ3 := prime_ge_three_of_mem_odd hodd hℓ; rw [Complex.cpow_neg, Complex.cpow_natCast]
        intro h0; have hre := congrArg Complex.re (inv_eq_one.mp (sub_eq_zero.mp h0).symm)
        rw [show (ℓ : ℂ) ^ (m + m) = (((ℓ : ℝ) ^ (m + m) : ℝ) : ℂ) by push_cast; rfl,
          Complex.ofReal_re, Complex.one_re] at hre
        linarith [show (1 : ℝ) < (ℓ : ℝ) ^ (m + m) from
          one_lt_pow₀ (by exact_mod_cast (by omega : 1 < ℓ)) (by omega : m + m ≠ 0)]
    have hsq : ((-1 : ℂ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    set P1 := ∏ ℓ ∈ D.primeFactors,
      (1 + (jacobiSym (-1) ℓ : ℂ) ^ m * (inv ℓ : ℂ) * (ℓ : ℂ) ^ (-(m : ℂ)))
    have hP1ne : P1 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun ℓ hℓ ↦ by
      simpa using one_add_local_ne_zero hodd hℓ hinv (k := m) (s := 0)
        (by rw [Complex.zero_re]; exact neg_neg_of_pos (by positivity))
    calc ((D : ℂ) ^ m * Complex.Gamma (m + m : ℕ) * unitaryLFunc D hD (m + m) (m + m : ℕ) /
          ((2 : ℂ) ^ (m + m) * (Real.pi : ℂ) ^ (m + m)) * P1)⁻¹
        = -((-1 : ℂ) ^ m * (2 : ℂ) ^ (m + m) * (Real.pi : ℂ) ^ (m + m) /
            ((D : ℂ) ^ m * Complex.Gamma (m + m : ℕ) * unitaryLFunc D hD (m + m) (m + m : ℕ))) *
            (((-1 : ℂ) ^ m * (-1 : ℂ)) * P1⁻¹) := by
          field_simp; rw [hsq]
      _ = _ := by simp only [P1]; rw [← hpf]; field_simp
  · have hm : 1 ≤ m := by omega
    have hdiv : (2 * m + 1 - 1) / 2 = m := by omega
    have hnot : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
    have hDmod := mod_four_eq_three_of_odd hD hodd
    have hτD : quadTau D = Complex.I * (Real.sqrt D : ℂ) := by
      rw [quadTau_def, epsFactor_def, ite_eq_right (by omega : D % 4 ≠ 1)]
    have hsqrt_sq : (Real.sqrt D : ℂ) ^ 2 = (D : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg D), Complex.ofReal_natCast]
    have hsqrt_ne : (Real.sqrt D : ℂ) ≠ 0 := fun hz ↦ by
      rw [hz, zero_pow two_ne_zero] at hsqrt_sq; exact hDne hsqrt_sq.symm
    have hIpow : (-2 * (Real.pi : ℂ) * Complex.I) ^ (2 * m + 1) * Complex.I =
        (-1 : ℂ) ^ m * (2 : ℂ) ^ (2 * m + 1) * (Real.pi : ℂ) ^ (2 * m + 1) := by
      rw [mul_pow, mul_pow, show (-2 : ℂ) ^ (2 * m + 1) = -((2 : ℂ) ^ (2 * m + 1)) by
        rw [neg_eq_neg_one_mul, mul_pow, Odd.neg_one_pow ⟨m, rfl⟩]; ring,
        pow_succ Complex.I (2 * m), pow_mul Complex.I 2 m, Complex.I_sq]
      linear_combination -(2 : ℂ) ^ (2 * m + 1) * (Real.pi : ℂ) ^ (2 * m + 1) * (-1 : ℂ) ^ m *
        Complex.I_sq
    have hpf : (∏ ℓ ∈ D.primeFactors, (1 + (bangBeta inv (2 * m + 1) ℓ : ℂ))) / (D : ℂ) ^ m =
        ((-1 : ℂ) ^ m * (-1 : ℂ)) * ∏ ℓ ∈ D.primeFactors,
          (1 + (jacobiSym (-1) ℓ : ℂ) ^ m * (inv ℓ : ℂ) * (ℓ : ℂ) ^ (-(m : ℂ))) := by
      have hsign : (∏ ℓ ∈ D.primeFactors, (jacobiSym (-1) ℓ : ℂ) ^ m * (inv ℓ : ℂ)) =
          (-1 : ℂ) ^ m * (-1 : ℂ) := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow,
          show (∏ ℓ ∈ D.primeFactors, (jacobiSym (-1) ℓ : ℂ)) = (-1 : ℂ) by exact_mod_cast hJprod,
          show (∏ ℓ ∈ D.primeFactors, (inv ℓ : ℂ)) = (-1 : ℂ) by exact_mod_cast hprod]
      rw [← hsign, hDprod, ← Finset.prod_pow, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
      have hℓne : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hℓ).ne_zero
      have hJsq : (jacobiSym (-1) ℓ : ℂ) ^ 2 = 1 := by
        exact_mod_cast jacobiSym_neg_one_sq (odd_of_mem_pf hodd hℓ)
      have hIsq : (inv ℓ : ℂ) ^ 2 = 1 := by rcases hinv ℓ hℓ with h | h <;> simp [h]
      have hεsq : ((jacobiSym (-1) ℓ : ℂ) ^ m * (inv ℓ : ℂ)) ^ 2 = 1 := by
        rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul, hJsq, one_pow, one_mul, hIsq]
      rw [bangBeta_def, ite_eq_right hnot, hdiv,
        Even.neg_one_pow (show Even (2 * m + 1 + 1) from ⟨m + 1, by omega⟩), one_mul]
      push_cast; rw [Complex.cpow_neg, Complex.cpow_natCast]
      have : (ℓ : ℂ) ^ m ≠ 0 := pow_ne_zero m hℓne
      field_simp; linear_combination -hεsq
    rw [volFactorB_def, ite_eq_right (by omega : ¬ 2 * m + 1 ≤ 1), ite_eq_right hnot,
      volFactorA_def, zero_add, mul_zero, zero_add, miyakeA_def, ite_eq_right hnot,
      unitaryLFuncImprim_def, ite_eq_right hnot, mul_one, hτD,
      nat_cpow_odd_half (neZero_of_isFundamentalDiscr_neg hD).ne m,
      hdiv, Complex.cpow_natCast,
      show -(0 : ℂ) + (1 - ((2 * m + 1 : ℕ) : ℂ)) / 2 = -(m : ℂ) by push_cast; ring,
      mul_inv, inv_div, Finset.prod_inv_distrib, inv_inv]
    have hDpow_split :
        (D : ℂ) ^ (2 * m + 1) = (D : ℂ) ^ m * (D : ℂ) ^ m * (Real.sqrt D : ℂ) ^ 2 := by
      rw [hsqrt_sq, pow_succ, ← pow_add, two_mul]
    have hsq : ((-1 : ℂ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    have : (D : ℂ) ^ m ≠ 0 := pow_ne_zero m hDne
    have : (Real.pi : ℂ) ^ (2 * m + 1) ≠ 0 :=
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have : (2 : ℂ) ^ (2 * m + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    set P2 := ∏ ℓ ∈ D.primeFactors,
      (1 + (jacobiSym (-1) ℓ : ℂ) ^ m * (inv ℓ : ℂ) * (ℓ : ℂ) ^ (-(m : ℂ)))
    calc (2 : ℂ) ^ (2 * m + 1) * (Real.pi : ℂ) ^ (2 * m + 1) /
          ((D : ℂ) ^ m * (Real.sqrt D : ℂ) * Complex.Gamma (2 * m + 1 : ℕ) *
            unitaryLFunc D hD (2 * m + 1) (2 * m + 1 : ℕ)) * P2
        = -((-1 : ℂ) ^ m * (2 : ℂ) ^ (2 * m + 1) * (Real.pi : ℂ) ^ (2 * m + 1) /
            ((D : ℂ) ^ m * (Real.sqrt D : ℂ) * Complex.Gamma (2 * m + 1 : ℕ) *
              unitaryLFunc D hD (2 * m + 1) (2 * m + 1 : ℕ))) *
            (((-1 : ℂ) ^ m * (-1 : ℂ)) * P2) := by
          field_simp; rw [hsq, mul_one]
      _ = _ := by simp only [P2]; rw [← hpf, ← hIpow, hDpow_split]; field_simp

private lemma epsFactor_sq {r : ℕ} (hr : Odd r) : epsFactor r ^ 2 = (jacobiSym (-1) r : ℂ) := by
  rw [epsFactor_def, jacobiSym.at_neg_one hr, ZMod.χ₄_nat_mod_four]
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hr) with h | h <;> rw [h] <;> norm_num

private lemma epsFactor_inv_sq {r : ℕ} (hr : Odd r) :
    (epsFactor r)⁻¹ ^ 2 = (jacobiSym (-1) r : ℂ) := by
  rw [inv_pow, epsFactor_sq hr]
  rcases sq_eq_one_iff.mp (jacobiSym_neg_one_sq hr) with h | h <;> simp [h]

private lemma miyakeB_odd_eq_prod {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    {n r : ℕ} (hn : Odd n) (hr : r ∣ D) :
    miyakeB D n r = ∏ ℓ ∈ r.primeFactors, miyakeB D n ℓ := by
  have hsf := squarefree_of_odd hD hodd
  have hDne : D ≠ 0 := (neZero_of_isFundamentalDiscr_neg hD).ne
  have hnot : ¬ Even n := Nat.not_even_iff_odd.mpr hn
  have hτDne : quadTau D ≠ 0 := by
    rw [quadTau_def, epsFactor_def]
    refine mul_ne_zero ?_ (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hodd.pos)).ne')
    split_ifs <;> simp [Complex.I_ne_zero]
  have h_ind : ∀ s : Finset ℕ, s ⊆ D.primeFactors →
      miyakeB D n (∏ ℓ ∈ s, ℓ) = ∏ ℓ ∈ s, miyakeB D n ℓ := by
    intro s hs; induction s using Finset.cons_induction with
    | empty => simp [miyakeB_def, hnot, div_self hτDne]
    | cons p s hp ih =>
      set q : ℕ := ∏ ℓ ∈ s, ℓ
      have hp_mem : p ∈ D.primeFactors := hs (Finset.mem_cons_self p s)
      have hs_sub : s ⊆ D.primeFactors := fun x hx ↦ hs (Finset.mem_cons_of_mem hx)
      have hp_prime := Nat.prime_of_mem_primeFactors hp_mem
      have hq_dvd : q ∣ D := by
        rw [← Nat.prod_primeFactors_of_squarefree hsf]
        exact Finset.prod_dvd_prod_of_subset _ _ _ hs_sub
      have hpq_dvd : p * q ∣ D := by
        rw [← Nat.prod_primeFactors_of_squarefree hsf]
        have hdvd := Finset.prod_dvd_prod_of_subset (Finset.cons p s hp) D.primeFactors id hs
        simpa only [id_eq, Finset.prod_cons, q] using hdvd
      have hp_odd := odd_of_mem_pf hodd hp_mem
      have hq_odd : Odd q := hodd.of_dvd_nat hq_dvd
      have hDp_odd : Odd (D / p) :=
        hodd.of_dvd_nat (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp_mem))
      have hDq_odd : Odd (D / q) := hodd.of_dvd_nat (Nat.div_dvd_of_dvd hq_dvd)
      have hDpq_odd : Odd (D / (p * q)) := hodd.of_dvd_nat (Nat.div_dvd_of_dvd hpq_dvd)
      have hDp_eq : D / p = q * (D / (p * q)) := Nat.eq_of_mul_eq_mul_left hp_prime.pos
        (by rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp_mem), ← mul_assoc,
          Nat.mul_div_cancel' hpq_dvd])
      have hDq_eq : D / q = p * (D / (p * q)) := Nat.eq_of_mul_eq_mul_left hq_odd.pos
        (by rw [Nat.mul_div_cancel' hq_dvd, ← mul_assoc, mul_comm q p,
          Nat.mul_div_cancel' hpq_dvd])
      have hD_eq : D = p * (D / p) :=
        (Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp_mem)).symm
      rw [Finset.prod_cons, Finset.prod_cons, ← ih hs_sub, miyakeB_def, miyakeB_def, miyakeB_def,
        ite_eq_right hnot, ite_eq_right hnot, ite_eq_right hnot]
      have hpow : ((p * q : ℕ) : ℂ) ^ ((n : ℂ) / 2) =
          (p : ℂ) ^ ((n : ℂ) / 2) * (q : ℂ) ^ ((n : ℂ) / 2) := by
        rw [show ((p * q : ℕ) : ℂ) = ((p : ℝ) : ℂ) * ((q : ℝ) : ℂ) by push_cast; rfl,
          Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg q),
          Complex.ofReal_natCast, Complex.ofReal_natCast]
      have hjac : (jacobiSym (D / (p * q) : ℕ) (p * q) : ℂ) =
          (jacobiSym (D / p : ℕ) p : ℂ) * (jacobiSym (D / q : ℕ) q : ℂ) *
            (if p % 4 = 3 ∧ q % 4 = 3 then (-1 : ℂ) else 1) := by
        have hcop : Nat.Coprime p q := hp_prime.coprime_iff_not_dvd.mpr fun hd ↦ by
          have hmem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hd, hq_odd.pos.ne'⟩
          rw [Nat.primeFactors_prod fun x hx ↦ Nat.prime_of_mem_primeFactors (hs_sub hx)] at hmem
          exact hp hmem
        have hsq : (jacobiSym q p : ℂ) * (jacobiSym p q : ℂ) =
            if p % 4 = 3 ∧ q % 4 = 3 then (-1 : ℂ) else 1 := by
          have h1 : jacobiSym q p * jacobiSym p q = (-1) ^ (p / 2 * (q / 2)) := by
            rw [mul_comm, jacobiSym.quadratic_reciprocity hp_odd hq_odd, mul_assoc, ← sq,
              jacobiSym.sq_one (by exact_mod_cast hcop.symm.gcd_eq_one), mul_one]
          rw [← Int.cast_mul, h1]
          rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hp_odd) with hp4 | hp4 <;>
            rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hq_odd) with hq4 | hq4
          · have hev : Even (p / 2 * (q / 2)) :=
              Even.mul_right (show Even (p / 2) from ⟨p / 4, by omega⟩) (q / 2)
            simp [hp4, hq4, Even.neg_one_pow hev]
          · have hev : Even (p / 2 * (q / 2)) :=
              Even.mul_right (show Even (p / 2) from ⟨p / 4, by omega⟩) (q / 2)
            simp [hp4, hq4, Even.neg_one_pow hev]
          · have hev : Even (p / 2 * (q / 2)) :=
              Even.mul_left (show Even (q / 2) from ⟨q / 4, by omega⟩) (p / 2)
            simp [hp4, hq4, Even.neg_one_pow hev]
          · have hod : Odd (p / 2 * (q / 2)) :=
              Odd.mul (show Odd (p / 2) from ⟨p / 4, by omega⟩)
                (show Odd (q / 2) from ⟨q / 4, by omega⟩)
            simp [hp4, hq4, Odd.neg_one_pow hod]
        rw [jacobiSym.mul_right' (D / (p * q) : ℕ) hp_odd.pos.ne' hq_odd.pos.ne']
        conv_rhs => rw [hDp_eq, hDq_eq, Nat.cast_mul, Nat.cast_mul, jacobiSym.mul_left,
          jacobiSym.mul_left]
        have hssq : (if p % 4 = 3 ∧ q % 4 = 3 then (-1 : ℂ) else 1) ^ 2 = 1 := by
          split_ifs <;> norm_num
        simp only [Int.cast_mul]
        linear_combination
          -((jacobiSym (D / (p * q) : ℕ) p : ℂ) * (jacobiSym (D / (p * q) : ℕ) q : ℂ)) *
            ((if p % 4 = 3 ∧ q % 4 = 3 then (-1 : ℂ) else 1) * hsq + hssq)
      have htau : (if p % 4 = 3 ∧ q % 4 = 3 then (-1 : ℂ) else 1) *
          (quadTau (D / (p * q)) / quadTau D) =
          (quadTau (D / p) / quadTau D) * (quadTau (D / q) / quadTau D) := by
        have hsqrt_eq : (Real.sqrt ((D / (p * q) : ℕ)) : ℂ) * (Real.sqrt D : ℂ) =
            (Real.sqrt ((D / p : ℕ)) : ℂ) * (Real.sqrt ((D / q : ℕ)) : ℂ) := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul,
            ← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul (Nat.cast_nonneg _),
            ← Nat.cast_mul, ← Nat.cast_mul]
          congr 3; rw [hDq_eq, hDp_eq]
          conv_lhs => rhs; rw [hD_eq, hDp_eq]
          ring
        have hε_eq : (if p % 4 = 3 ∧ q % 4 = 3 then (-1 : ℂ) else 1) *
            (epsFactor (D / (p * q)) * epsFactor D) =
            epsFactor (D / p) * epsFactor (D / q) := by
          have hm1 : (D / p) % 4 = (q * (D / (p * q))) % 4 := by rw [hDp_eq]
          have hm2 : (D / q) % 4 = (p * (D / (p * q))) % 4 := by rw [hDq_eq]
          have hm3 : D % 4 = (p * (q * (D / (p * q)))) % 4 := by
            conv_lhs => rw [hD_eq, hDp_eq]
          rw [epsFactor_def, epsFactor_def, epsFactor_def, epsFactor_def, hm1, hm2, hm3]
          rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hp_odd) with hp4 | hp4 <;>
            rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hq_odd) with hq4 | hq4 <;>
            rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hDpq_odd) with hd4 | hd4 <;>
            simp [Nat.mul_mod, hp4, hq4, hd4]
        rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hτDne hτDne)]
        have hmul : quadTau (D / (p * q)) / quadTau D * (quadTau D * quadTau D) =
            quadTau (D / (p * q)) * quadTau D := by field_simp
        rw [mul_assoc, hmul, quadTau_def, quadTau_def, quadTau_def, quadTau_def]
        calc _ = ((if p % 4 = 3 ∧ q % 4 = 3 then (-1 : ℂ) else 1) *
              (epsFactor (D / (p * q)) * epsFactor D)) *
              ((Real.sqrt ((D / (p * q) : ℕ)) : ℂ) * (Real.sqrt D : ℂ)) := by ring
          _ = _ := by rw [hε_eq, hsqrt_eq]; ring
      rw [hpow, hjac]
      calc (p : ℂ) ^ ((n : ℂ) / 2) * (q : ℂ) ^ ((n : ℂ) / 2) *
            ((jacobiSym (D / p : ℕ) p : ℂ) * (jacobiSym (D / q : ℕ) q : ℂ) *
              (if p % 4 = 3 ∧ q % 4 = 3 then (-1 : ℂ) else 1)) *
            quadTau (D / (p * q)) / quadTau D
          = (p : ℂ) ^ ((n : ℂ) / 2) * (jacobiSym (D / p : ℕ) p : ℂ) *
              ((q : ℂ) ^ ((n : ℂ) / 2) * (jacobiSym (D / q : ℕ) q : ℂ)) *
              ((if p % 4 = 3 ∧ q % 4 = 3 then (-1 : ℂ) else 1) *
                (quadTau (D / (p * q)) / quadTau D)) := by ring
        _ = _ := by rw [htau]; ring
  have hr_eq : ∏ ℓ ∈ r.primeFactors, ℓ = r :=
    Nat.prod_primeFactors_of_squarefree (hsf.squarefree_of_dvd hr)
  conv_lhs => rw [← hr_eq]
  exact h_ind r.primeFactors (Nat.primeFactors_mono hr hDne)

/-- Local-global divisor factorization: for every divisor `r ∣ D`,
`(bangBetaProd inv n r : ℂ) = gammaProd D inv n r * miyakeB D n r`. -/
theorem bangBetaProd_eq_gammaProd_mul_miyakeB (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (hodd : Odd D) (inv : ℕ → ℤ) (n : ℕ) {r : ℕ} (hr : r ∣ D) :
    (bangBetaProd inv n r : ℂ) = gammaProd D inv n r * miyakeB D n r := by
  have hsf := squarefree_of_odd hD hodd
  have hDne : D ≠ 0 := (neZero_of_isFundamentalDiscr_neg hD).ne
  have hr_odd : Odd r := hodd.of_dvd_nat hr
  have hr_sf : Squarefree r := hsf.squarefree_of_dvd hr
  have hhilb (ℓ : ℕ) (hℓ : ℓ ∈ r.primeFactors) :
      have : Fact ℓ.Prime := ⟨Nat.prime_of_mem_primeFactors hℓ⟩
      ((TauCeti.hilbertSymbol (Units.mk0 (D : ℚ_[ℓ]) (Nat.cast_ne_zero.mpr hDne))
        (Units.mk0 (ℓ : ℚ_[ℓ]) (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hℓ).ne_zero)) :
        ℤˣ) : ℤ) = jacobiSym (-1) ℓ * jacobiSym (D / ℓ : ℕ) ℓ := by
    dsimp only
    have hp := Nat.prime_of_mem_primeFactors hℓ
    have : Fact ℓ.Prime := ⟨hp⟩
    have hℓ_odd : Odd ℓ := hr_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hℓ)
    have hℓ2 : ℓ ≠ 2 := by have := Nat.odd_iff.mp hℓ_odd; omega
    have hℓD : ℓ ∣ D := (Nat.dvd_of_mem_primeFactors hℓ).trans hr
    have hndvd : ¬ (ℓ : ℤ) ∣ ((D / ℓ : ℕ) : ℤ) := by
      rw [Int.natCast_dvd_natCast]
      exact fun hd ↦ hp.not_isUnit (hsf ℓ (by
        have h1 := mul_dvd_mul_left ℓ hd; rwa [Nat.mul_div_cancel' hℓD] at h1))
    have h1ndvd : ¬ (ℓ : ℤ) ∣ (1 : ℤ) := by exact_mod_cast hp.not_dvd_one
    have hserre := TauCeti.Padic.coe_hilbertSymbol_pow_mul_intCast_pow_mul_intCast
      (p := ℓ) hℓ2 1 1 hndvd h1ndvd
    have hcastD : Units.mk0 (D : ℚ_[ℓ]) (Nat.cast_ne_zero.mpr hDne) =
        Units.mk0 ((ℓ : ℚ_[ℓ]) ^ 1 * ((D / ℓ : ℕ) : ℤ))
          (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero))
            (Int.cast_ne_zero.mpr fun h ↦ hndvd (h ▸ dvd_zero _))) :=
      Units.ext (by
        rw [Units.val_mk0, Units.val_mk0, pow_one, Int.cast_natCast, ← Nat.cast_mul,
          Nat.mul_div_cancel' hℓD])
    have hcastℓ : Units.mk0 (ℓ : ℚ_[ℓ]) (Nat.cast_ne_zero.mpr hp.ne_zero) =
        Units.mk0 ((ℓ : ℚ_[ℓ]) ^ 1 * (1 : ℤ))
          (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero))
            (Int.cast_ne_zero.mpr fun h ↦ h1ndvd (h ▸ dvd_zero _))) := Units.ext (by simp)
    rw [hcastD, hcastℓ, hserre, one_mul, one_mul, pow_one, pow_one,
      legendreSym.at_one, mul_one, jacobiSym.legendreSym.to_jacobiSym, jacobiSym.at_neg_one hℓ_odd]
    congr 1
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hℓ_odd) with h4 | h4
    · rw [ZMod.χ₄_nat_mod_four, h4]; exact Even.neg_one_pow ⟨(ℓ - 1) / 4, by omega⟩
    · rw [ZMod.χ₄_nat_mod_four, h4]; exact Odd.neg_one_pow ⟨(ℓ - 1) / 4, by omega⟩
  have hB_prod : miyakeB D n r = ∏ ℓ ∈ r.primeFactors, miyakeB D n ℓ := by
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ho
    · rw [miyakeB_def, ite_eq_left ⟨m, rfl⟩, moebius_of_squarefree hr_sf, nat_cpow_even_half,
        show (r : ℂ) = ∏ ℓ ∈ r.primeFactors, (ℓ : ℂ) by
          rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hr_sf],
        ← Finset.prod_pow, show (-1 : ℂ) ^ r.primeFactors.card = ∏ _ℓ ∈ r.primeFactors, (-1 : ℂ) by
          simp, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
      rw [miyakeB_def, ite_eq_left ⟨m, rfl⟩, nat_cpow_even_half,
        ArithmeticFunction.moebius_apply_prime (Nat.prime_of_mem_primeFactors hℓ)]; simp
    · exact miyakeB_odd_eq_prod hD hodd ho hr
  rw [bangBetaProd_def, Complex.ofReal_prod, gammaProd_def, hB_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
  have hp := Nat.prime_of_mem_primeFactors hℓ
  have : Fact ℓ.Prime := ⟨hp⟩
  have hℓ_odd : Odd ℓ := hr_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hℓ)
  have hℓD : ℓ ∣ D := (Nat.dvd_of_mem_primeFactors hℓ).trans hr
  rw [gammaFactor_def, dite_eq_left hp, dite_eq_left hDne]
  have hh := hhilb ℓ hℓ
  rw [show ((TauCeti.hilbertSymbol (Units.mk0 (D : ℚ_[ℓ]) (Nat.cast_ne_zero.mpr hDne))
      (Units.mk0 (ℓ : ℚ_[ℓ]) (Nat.cast_ne_zero.mpr hp.ne_zero)) : ℤˣ) : ℂ) =
      (jacobiSym (-1) ℓ : ℂ) * (jacobiSym (D / ℓ : ℕ) ℓ : ℂ) by exact_mod_cast hh]
  have hJsq : (jacobiSym (-1) ℓ : ℂ) ^ 2 = 1 := by
    exact_mod_cast jacobiSym_neg_one_sq hℓ_odd
  have hDℓ_cop : Nat.Coprime (D / ℓ) ℓ := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    exact fun hd ↦ hp.not_isUnit (hsf ℓ (by
      have h1 := mul_dvd_mul_left ℓ hd; rwa [Nat.mul_div_cancel' hℓD] at h1))
  have hJ2sq : (jacobiSym (D / ℓ : ℕ) ℓ : ℂ) ^ 2 = 1 := by
    exact_mod_cast jacobiSym.sq_one (show (((D / ℓ : ℕ) : ℤ)).gcd ℓ = 1 by
      rw [Int.gcd_natCast_natCast]; exact hDℓ_cop.gcd_eq_one)
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [bangBeta_def, ite_eq_left ⟨m, rfl⟩, show (m + m) / 2 = m by omega,
      Odd.neg_one_pow (show Odd (m + m + 1) from ⟨m, by omega⟩), miyakeB_def,
      ite_eq_left ⟨m, rfl⟩, ArithmeticFunction.moebius_apply_prime hp, nat_cpow_even_half,
      ← two_mul, pow_mul, pow_mul, epsFactor_inv_sq hℓ_odd, mul_pow, hJsq, hJ2sq, one_mul,
      one_pow, mul_one]
    push_cast; ring
  · have hnot : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
    have hD_odd' : Odd (D / ℓ) := hodd.of_dvd_nat (Nat.div_dvd_of_dvd hℓD)
    have hD_eq : D = ℓ * (D / ℓ) := (Nat.mul_div_cancel' hℓD).symm
    have htau_ratio : quadTau (D / ℓ) / quadTau D = (epsFactor ℓ)⁻¹ * (Real.sqrt ℓ : ℂ)⁻¹ := by
      have hsqrt_D : (Real.sqrt D : ℂ) = (Real.sqrt ℓ : ℂ) * (Real.sqrt ((D / ℓ : ℕ)) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg ℓ), ← Nat.cast_mul, ← hD_eq]
      have hε_rel : epsFactor (D / ℓ) * epsFactor ℓ = epsFactor D := by
        have hDmod := mod_four_eq_three_of_odd hD hodd
        rw [epsFactor_def, epsFactor_def, epsFactor_def, ite_eq_right (by omega : D % 4 ≠ 1)]
        have hmod : (ℓ * (D / ℓ)) % 4 = 3 := by rw [← hD_eq]; exact hDmod
        rw [Nat.mul_mod] at hmod
        rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hℓ_odd) with h1 | h1 <;>
          rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hD_odd') with h2 | h2 <;>
          simp [h1, h2] at hmod ⊢
      have : epsFactor ℓ ≠ 0 := by rw [epsFactor_def]; split_ifs <;> simp [Complex.I_ne_zero]
      have : epsFactor (D / ℓ) ≠ 0 := by rw [epsFactor_def]; split_ifs <;> simp [Complex.I_ne_zero]
      have : epsFactor D ≠ 0 := by rw [epsFactor_def]; split_ifs <;> simp [Complex.I_ne_zero]
      have : (Real.sqrt ℓ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp.pos)).ne'
      have : (Real.sqrt ((D / ℓ : ℕ)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hD_odd'.pos)).ne'
      rw [quadTau_def, quadTau_def, hsqrt_D, ← hε_rel]; field_simp
    have hsq_ne : (Real.sqrt ℓ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp.pos)).ne'
    have hεpow :
        (epsFactor ℓ)⁻¹ ^ (2 * m + 1) * (epsFactor ℓ)⁻¹ = (jacobiSym (-1) ℓ : ℂ) ^ (m + 1) := by
      rw [← pow_succ, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul, epsFactor_inv_sq hℓ_odd]
    have hJpow : ((jacobiSym (-1) ℓ : ℂ) * (jacobiSym (D / ℓ : ℕ) ℓ : ℂ)) ^ (2 * m + 1) *
        (jacobiSym (D / ℓ : ℕ) ℓ : ℂ) = (jacobiSym (-1) ℓ : ℂ) := by
      rw [mul_pow, mul_assoc, ← pow_succ, show 2 * m + 1 + 1 = 2 * (m + 1) by ring,
        pow_mul _ 2 (m + 1), hJ2sq, one_pow, mul_one, pow_succ, pow_mul, hJsq, one_pow, one_mul]
    have hJstep : (jacobiSym (-1) ℓ : ℂ) ^ (m + 1) * (jacobiSym (-1) ℓ : ℂ) =
        (jacobiSym (-1) ℓ : ℂ) ^ m := by
      rw [pow_succ, mul_assoc, ← sq, hJsq, mul_one]
    rw [bangBeta_def, ite_eq_right hnot, show (2 * m + 1 - 1) / 2 = m by omega,
      Even.neg_one_pow (show Even (2 * m + 1 + 1) from ⟨m + 1, by omega⟩), one_mul,
      miyakeB_def, ite_eq_right hnot, mul_div_assoc, htau_ratio, nat_cpow_odd_half hp.ne_zero m]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_intCast,
      Complex.ofReal_natCast]
    calc (jacobiSym (-1) ℓ : ℂ) ^ m * (inv ℓ : ℂ) * (ℓ : ℂ) ^ m
        = ((jacobiSym (-1) ℓ : ℂ) ^ (m + 1) * (jacobiSym (-1) ℓ : ℂ)) * (inv ℓ : ℂ) *
            ((ℓ : ℂ) ^ m * ((Real.sqrt ℓ : ℂ) * (Real.sqrt ℓ : ℂ)⁻¹)) := by
          rw [hJstep, mul_inv_cancel₀ hsq_ne, mul_one]
      _ = ((epsFactor ℓ)⁻¹ ^ (2 * m + 1) * (epsFactor ℓ)⁻¹) *
            (((jacobiSym (-1) ℓ : ℂ) * (jacobiSym (D / ℓ : ℕ) ℓ : ℂ)) ^ (2 * m + 1) *
              (jacobiSym (D / ℓ : ℕ) ℓ : ℂ)) * (inv ℓ : ℂ) *
            ((ℓ : ℂ) ^ m * ((Real.sqrt ℓ : ℂ) * (Real.sqrt ℓ : ℂ)⁻¹)) := by
          rw [hεpow, hJpow]
      _ = _ := by ring

private lemma one_add_bangBeta_ne_zero {D ℓ n : ℕ} {inv : ℕ → ℤ} (hodd : Odd D)
    (hℓ : ℓ ∈ D.primeFactors) (hinv : ∀ p ∈ D.primeFactors, inv p = 1 ∨ inv p = -1) (hn : 2 ≤ n) :
    1 + bangBeta inv n ℓ ≠ 0 := by
  have habs := abs_bangBeta_ge_three hodd hℓ hinv hn
  intro h0; have : bangBeta inv n ℓ = -1 := by linarith
  rw [this, abs_neg, abs_one] at habs; linarith

/-- Vertical-height log-sum identity (Part 1). -/
theorem prod_inv_one_add_bangBeta_mul_sum_log (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (hodd : Odd D) {inv : ℕ → ℤ} (hinv : ∀ ℓ ∈ D.primeFactors, inv ℓ = 1 ∨ inv ℓ = -1)
    {n : ℕ} (hn : 2 ≤ n) :
    (∏ ℓ ∈ D.primeFactors, (1 + bangBeta inv n ℓ)⁻¹) *
        (∑ r ∈ D.divisors, bangBetaProd inv n r * Real.log r) =
      ∑ ℓ ∈ D.primeFactors, bangBeta inv n ℓ / (1 + bangBeta inv n ℓ) * Real.log ℓ := by
  have hsf := squarefree_of_odd hD hodd
  have hsum_pow : ∑ r ∈ D.divisors, bangBetaProd inv n r * Real.log r =
      ∑ s ∈ D.primeFactors.powerset, (∏ ℓ ∈ s, bangBeta inv n ℓ) * ∑ ℓ ∈ s, Real.log ℓ := by
    symm
    refine sum_powerset_primeFactors_eq_divisors hsf (neZero_of_isFundamentalDiscr_neg hD).ne _ _
      fun s hs ↦ ?_
    have hp : ∀ p ∈ s, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors (hs hp)
    rw [bangBetaProd_def, Nat.primeFactors_prod hp, Nat.cast_prod,
      Real.log_prod fun ℓ hℓ ↦ Nat.cast_ne_zero.mpr (hp ℓ hℓ).ne_zero]
  have hswap : ∑ s ∈ D.primeFactors.powerset, (∏ p ∈ s, bangBeta inv n p) * ∑ ℓ ∈ s, Real.log ℓ =
      ∑ ℓ ∈ D.primeFactors,
        (bangBeta inv n ℓ * ∏ p ∈ D.primeFactors.erase ℓ, (1 + bangBeta inv n p)) * Real.log ℓ := by
    simp_rw [Finset.mul_sum]
    have hite : ∀ s ∈ D.primeFactors.powerset,
        ∑ ℓ ∈ s, (∏ p ∈ s, bangBeta inv n p) * Real.log ℓ =
          ∑ ℓ ∈ D.primeFactors, if ℓ ∈ s then (∏ p ∈ s, bangBeta inv n p) * Real.log ℓ else 0 :=
      fun s hs ↦ by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hs)]
    rw [Finset.sum_congr rfl hite, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [← Finset.sum_filter, Finset.prod_one_add, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_bij (fun s _ ↦ s.erase ℓ)
      (fun s hs ↦ Finset.mem_powerset.mpr
        (Finset.erase_subset_erase ℓ (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1)))
      (fun s₁ hs₁ s₂ hs₂ h ↦ by
        rw [← Finset.insert_erase (Finset.mem_filter.mp hs₁).2,
          ← Finset.insert_erase (Finset.mem_filter.mp hs₂).2, h])
      (fun t ht ↦ ⟨insert ℓ t, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hℓ ((Finset.mem_powerset.mp ht).trans
          (Finset.erase_subset _ _))), Finset.mem_insert_self _ _⟩,
        Finset.erase_insert (fun hm ↦ Finset.notMem_erase ℓ D.primeFactors
          (Finset.mem_powerset.mp ht hm))⟩)
      (fun s hs ↦ by rw [← Finset.mul_prod_erase s _ (Finset.mem_filter.mp hs).2])
  rw [hsum_pow, hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hprod_split : (∏ p ∈ D.primeFactors, (1 + bangBeta inv n p)⁻¹) =
      (1 + bangBeta inv n ℓ)⁻¹ * (∏ p ∈ D.primeFactors.erase ℓ, (1 + bangBeta inv n p))⁻¹ := by
    rw [← Finset.mul_prod_erase D.primeFactors _ hℓ, Finset.prod_inv_distrib]
  have : ∏ p ∈ D.primeFactors.erase ℓ, (1 + bangBeta inv n p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp ↦
      one_add_bangBeta_ne_zero hodd (Finset.mem_of_mem_erase hp) hinv hn
  have : 1 + bangBeta inv n ℓ ≠ 0 := one_add_bangBeta_ne_zero hodd hℓ hinv hn
  rw [hprod_split]; field_simp

/-- Vertical-height log-sum identity (Part 2). -/
theorem neg_log_add_sum_bangBeta_div (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (hodd : Odd D) {inv : ℕ → ℤ} (hinv : ∀ ℓ ∈ D.primeFactors, inv ℓ = 1 ∨ inv ℓ = -1)
    {n : ℕ} (hn : 2 ≤ n) :
    -Real.log D + ∑ ℓ ∈ D.primeFactors, bangBeta inv n ℓ / (1 + bangBeta inv n ℓ) * Real.log ℓ =
      -∑ ℓ ∈ D.primeFactors, Real.log ℓ / (1 + bangBeta inv n ℓ) := by
  have hlogD : Real.log D = ∑ ℓ ∈ D.primeFactors, Real.log ℓ := by
    rw [show (D : ℝ) = ∏ ℓ ∈ D.primeFactors, (ℓ : ℝ) by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree (squarefree_of_odd hD hodd)],
      Real.log_prod fun ℓ hℓ ↦ Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hℓ).ne_zero]
  rw [hlogD, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have : 1 + bangBeta inv n ℓ ≠ 0 := one_add_bangBeta_ne_zero hodd hℓ hinv hn
  field_simp; ring

end SpaceDependentFactors

end UnitaryShimura
