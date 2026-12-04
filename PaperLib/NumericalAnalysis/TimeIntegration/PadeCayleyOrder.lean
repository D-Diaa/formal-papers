module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Matrix.Normed
public import PaperLib.NumericalAnalysis.TimeIntegration.PadeCayleySymplectic

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum

/-!
# Order of Accuracy of Diagonal Padé Symplectic Integrators

This module formalizes the combinatorial Cauchy-product cancellation identity for diagonal Padé
polynomials and proves the $2\ell$-th order remainder and matrix approximation error bounds
$\|g_\ell(\tau A) - \exp(\tau A)\| = \mathcal{O}(|\tau|^{2\ell + 1})$ as $\tau \to 0$, together
with the single-step accuracy and symplecticity theorem for linear Hamiltonian difference schemes.
All results depend only on standard Lean axioms.

## Main declarations

* `Matrix.diagPadeCauchyCoeffEq`: combinatorial identity cancelling terms of order $n \le 2\ell$
  in $P_\ell(x) - \exp(x) P_\ell(-x)$.
* `Matrix.diagPadePolySubExpMulNegIsBigO`: Banach algebra remainder bound
  $\|P_\ell(\tau A) - \exp(\tau A) P_\ell(-\tau A)\| = \mathcal{O}(|\tau|^{2\ell + 1})$ as
  $\tau \to 0$.
* `Matrix.diagPadeMatSubExpIsBigO`: rational diagonal Padé matrix error bound
  $\|g_\ell(\tau A) - \exp(\tau A)\| = \mathcal{O}(|\tau|^{2\ell + 1})$ as $\tau \to 0$.
* `Matrix.diagPadeSchemeStepErrorIsBigO`: single-step error bound
  $\|g_\ell(\tau F) z - \exp(\tau F) z\| = \mathcal{O}(|\tau|^{2\ell + 1})$ for any square real
  matrix $F$.
* `Matrix.eventually_diagPadeMat_mem_symplecticGroup`: eventual symplecticity
  $g_\ell(\tau F) \in \mathrm{Sp}_{2m}(\mathbb{R})$ as $\tau \to 0$ for infinitesimally
  symplectic $F$.
* `Matrix.sds2LSymplecticAndOrder`: combined symplecticity and $2\ell$-th order accuracy theorem
  for linear Hamiltonian systems $\dot{z} = J^{-1} C z$ ($C^T = C$).
-/

public section

open scoped Matrix BigOperators Topology Polynomial Nat

namespace Matrix

/-! ### Combinatorial Cancellation and $2\ell$-th Order Accuracy -/

section PadeOrder

/-- Combinatorial identity for diagonal Padé coefficients: for every $n \le 2\ell$,
$$\sum_{k=0}^{\min(n, \ell)} \frac{(-1)^k}{(n - k)!}
  \frac{(2\ell - k)! \ell!}{(2\ell)! (\ell - k)! k!}
  = \begin{cases} \frac{(2\ell - n)! \ell!}{(2\ell)! (\ell - n)! n!} & n \le \ell, \\
    0 & \ell < n \le 2\ell. \end{cases}$$ -/
lemma diagPadeCauchyCoeffEq {l n : ℕ} (hn : n ≤ 2 * l) :
    (∑ k ∈ Finset.range (min n l + 1),
      ((1 : ℝ) / (Nat.factorial (n - k) : ℝ)) * ((-1 : ℝ) ^ k * diagPadeCoeff l k)) =
    if n ≤ l then diagPadeCoeff l n else 0 := by
  have hpoly :
      (∑ k ∈ Finset.range (n + 1),
        ((-1 : ℝ) ^ k * (Nat.choose n k : ℝ)) • (1 + Polynomial.X : ℝ[X]) ^ (2 * l - k)) =
      (1 + Polynomial.X : ℝ[X]) ^ (2 * l - n) * Polynomial.X ^ n := by
    have hsplit : ∀ k ∈ Finset.range (n + 1),
        (1 + Polynomial.X : ℝ[X]) ^ (2 * l - k) =
          (1 + Polynomial.X : ℝ[X]) ^ (2 * l - n) * (1 + Polynomial.X : ℝ[X]) ^ (n - k) := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [← pow_add]
      congr 1
      omega
    calc
      (∑ k ∈ Finset.range (n + 1),
          ((-1 : ℝ) ^ k * (Nat.choose n k : ℝ)) • (1 + Polynomial.X : ℝ[X]) ^ (2 * l - k))
          = ∑ k ∈ Finset.range (n + 1),
              (1 + Polynomial.X : ℝ[X]) ^ (2 * l - n) *
                (((-1 : ℝ) ^ k * (Nat.choose n k : ℝ)) •
                  (1 + Polynomial.X : ℝ[X]) ^ (n - k)) := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              rw [hsplit k hk, Algebra.mul_smul_comm]
      _ = (1 + Polynomial.X : ℝ[X]) ^ (2 * l - n) *
            ∑ k ∈ Finset.range (n + 1),
              ((-1 : ℝ) ^ k * (Nat.choose n k : ℝ)) • (1 + Polynomial.X : ℝ[X]) ^ (n - k) := by
              rw [← Finset.mul_sum]
      _ = (1 + Polynomial.X : ℝ[X]) ^ (2 * l - n) *
            ((1 + Polynomial.X : ℝ[X]) + (-1 : ℝ[X])) ^ n := by
              congr 1
              rw [add_comm (1 + Polynomial.X : ℝ[X]) (-1 : ℝ[X]), add_pow]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [← Polynomial.C_eq_natCast]
              have hneg1 : ((-1 : ℝ[X]) ^ k) = Polynomial.C ((-1 : ℝ) ^ k) := by simp
              rw [hneg1, Polynomial.smul_eq_C_mul, Polynomial.C_mul]
              ring
      _ = (1 + Polynomial.X : ℝ[X]) ^ (2 * l - n) * Polynomial.X ^ n := by
              ring
  have hsum_coeff : ∀ (s : Finset ℕ) (f : ℕ → ℝ[X]),
      (∑ k ∈ s, f k).coeff l = ∑ k ∈ s, (f k).coeff l := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha _ => simp [Finset.sum_insert ha]
  have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff l) hpoly
  rw [hsum_coeff] at hcoeff
  simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
    Polynomial.coeff_one_add_X_pow] at hcoeff
  have hExtend :
      (∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) * (Nat.choose (2 * l - k) l : ℝ)) =
      ∑ k ∈ Finset.range (min n l + 1),
        (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) * (Nat.choose (2 * l - k) l : ℝ) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hknot ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hkl : l < k := by
      rw [Finset.mem_range, not_lt] at hknot
      omega
    have hlt : 2 * l - k < l := by omega
    simp [Nat.choose_eq_zero_of_lt hlt]
  rw [hExtend] at hcoeff
  have hscale :
      (∑ k ∈ Finset.range (min n l + 1),
        ((1 : ℝ) / (Nat.factorial (n - k) : ℝ)) * ((-1 : ℝ) ^ k * diagPadeCoeff l k)) =
      ((Nat.factorial l : ℝ) ^ 2 / ((Nat.factorial (2 * l) : ℝ) * (Nat.factorial n : ℝ))) *
        (∑ k ∈ Finset.range (min n l + 1),
          (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) * (Nat.choose (2 * l - k) l : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkmin : k ≤ min n l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hkn : k ≤ n := le_trans hkmin (min_le_left _ _)
    have hkl : k ≤ l := le_trans hkmin (min_le_right _ _)
    have h2lk : l ≤ 2 * l - k := by omega
    rw [Nat.cast_choose (K := ℝ) hkn, Nat.cast_choose (K := ℝ) h2lk, diagPadeCoeff_def]
    have hsub : 2 * l - k - l = l - k := by omega
    rw [hsub]
    have hf1 : (Nat.factorial (n - k) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hf2 : (Nat.factorial k : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hf3 : (Nat.factorial (l - k) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hf4 : (Nat.factorial (2 * l) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hf5 : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hf6 : (Nat.factorial l : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    field_simp [hf1, hf2, hf3, hf4, hf5, hf6]
    push_cast
    ring
  rw [hscale, hcoeff]
  split_ifs with hnl
  · have hmul : (1 + Polynomial.X : ℝ[X]) ^ (2 * l - n) * Polynomial.X ^ n =
        Polynomial.X ^ n * (1 + Polynomial.X : ℝ[X]) ^ (2 * l - n) := mul_comm _ _
    have hl : l = (l - n) + n := (Nat.sub_add_cancel hnl).symm
    rw [hmul]
    conv_lhs => rhs; rw [hl]
    rw [Polynomial.coeff_X_pow_mul, Polynomial.coeff_one_add_X_pow, ← hl,
      Nat.cast_choose (K := ℝ) (by omega : l - n ≤ 2 * l - n), diagPadeCoeff_def]
    have hsub : 2 * l - n - (l - n) = l := by omega
    rw [hsub]
    have hf1 : (Nat.factorial (2 * l) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hf2 : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hf3 : (Nat.factorial (l - n) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hf4 : (Nat.factorial l : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    field_simp [hf1, hf2, hf3, hf4]
    push_cast
    ring
  · have hlt : l < n := Nat.lt_of_not_le hnl
    have hmul : (1 + Polynomial.X : ℝ[X]) ^ (2 * l - n) * Polynomial.X ^ n =
        Polynomial.X ^ n * (1 + Polynomial.X : ℝ[X]) ^ (2 * l - n) := mul_comm _ _
    have hzero : (Polynomial.X ^ n * (1 + Polynomial.X : ℝ[X]) ^ (2 * l - n)).coeff l = 0 := by
      rw [Polynomial.coeff_X_pow_mul']
      simp [Nat.not_le_of_lt hlt]
    rw [hmul, hzero, mul_zero]

/-- Diagonal Padé remainder bound in any Banach algebra over $\mathbb{R}$:
$\|P_\ell(\tau A) - \exp(\tau A) P_\ell(-\tau A)\| = \mathcal{O}(|\tau|^{2\ell + 1})$ as
$\tau \to 0$. -/
theorem diagPadePolySubExpMulNegIsBigO {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] (l : ℕ) (A : B) :
    (fun τ : ℝ ↦ ‖diagPadePoly l (τ • A) -
      NormedSpace.exp (τ • A) * diagPadePoly l (-(τ • A))‖) =O[𝓝 (0 : ℝ)]
      fun τ : ℝ ↦ |τ| ^ (2 * l + 1) := by
  let Cpoly : ℝ := ∑ k ∈ Finset.range (l + 1), |diagPadeCoeff l k| * ‖A‖ ^ k
  let Ctrunc : ℝ :=
    ∑ m ∈ Finset.range (2 * l + 1), ∑ k ∈ Finset.range (l + 1),
      if 2 * l + 1 ≤ m + k then
        ((m ! : ℝ)⁻¹ * |diagPadeCoeff l k| * ‖A‖ ^ (m + k))
      else 0
  let c1 : ℝ := max 1 ‖(1 : B)‖
  have hc1_ge_one : 1 ≤ c1 := le_max_left 1 _
  have hc1_pos : 0 < c1 := lt_of_lt_of_le zero_lt_one hc1_ge_one
  have hnorm_pow : ∀ (x : B) (k : ℕ), ‖x ^ k‖ ≤ c1 * ‖x‖ ^ k := by
    intro x k
    induction k with
    | zero =>
      simp only [pow_zero, mul_one]
      exact le_max_right 1 _
    | succ k ih =>
      calc
        ‖x ^ (k + 1)‖ = ‖x ^ k * x‖ := by rw [pow_succ]
        _ ≤ ‖x ^ k‖ * ‖x‖ := norm_mul_le _ _
        _ ≤ (c1 * ‖x‖ ^ k) * ‖x‖ := mul_le_mul_of_nonneg_right ih (norm_nonneg _)
        _ = c1 * ‖x‖ ^ (k + 1) := by rw [pow_succ]; ring
  have hbound : ∀ τ : ℝ, |τ| ≤ 1 →
      ‖diagPadePoly l (τ • A) - NormedSpace.exp (τ • A) * diagPadePoly l (-(τ • A))‖ ≤
        (c1 * Real.exp ‖A‖ * ‖A‖ ^ (2 * l + 1) * (c1 * Cpoly) + c1 * Ctrunc) *
          |τ| ^ (2 * l + 1) := by
    intro τ hτ1
    have hsumm : Summable fun m : ℕ ↦ ((m ! : ℝ)⁻¹) • (τ • A) ^ m := by
      have h1 := NormedSpace.expSeries_summable (𝕂 := ℝ) (τ • A)
      simpa [NormedSpace.expSeries_apply_eq] using h1
    have hexp_split :
        NormedSpace.exp (τ • A) =
          (∑ m ∈ Finset.range (2 * l + 1), ((m ! : ℝ)⁻¹) • (τ • A) ^ m) +
            (∑' m : ℕ, (((m + (2 * l + 1))! : ℝ)⁻¹) • (τ • A) ^ (m + (2 * l + 1))) := by
      rw [NormedSpace.exp_eq_tsum ℝ]
      dsimp only
      rw [← hsumm.sum_add_tsum_nat_add (2 * l + 1)]
    set S_trunc := ∑ m ∈ Finset.range (2 * l + 1), ((m ! : ℝ)⁻¹) • (τ • A) ^ m
    set S_tail := ∑' m : ℕ, (((m + (2 * l + 1))! : ℝ)⁻¹) • (τ • A) ^ (m + (2 * l + 1))
    have hP_pos : diagPadePoly l (τ • A) =
        ∑ n ∈ Finset.range (2 * l + 1),
          ((if n ≤ l then diagPadeCoeff l n else 0) * τ ^ n) • A ^ n := by
      rw [diagPadePoly_def, ← Finset.sum_subset (Finset.range_mono (by omega : l + 1 ≤ 2 * l + 1))]
      · refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hnl : n ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        simp only [hnl, ↓reduceIte, smul_pow, smul_smul, ← diagPadeCoeff_def]
      · intro n _ hknot
        have hnl : ¬ n ≤ l := fun h ↦ hknot (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
        simp [hnl]
    have hS_prod0 :
        S_trunc * diagPadePoly l (-(τ • A)) =
          ∑ m ∈ Finset.range (2 * l + 1), ∑ k ∈ Finset.range (l + 1),
            (((m ! : ℝ)⁻¹ * ((-1 : ℝ) ^ k * diagPadeCoeff l k)) * τ ^ (m + k)) • A ^ (m + k) := by
      dsimp only [S_trunc]
      rw [diagPadePoly_def, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      have hterm : ∀ m k : ℕ,
          ((m ! : ℝ)⁻¹ • (τ • A) ^ m) * (diagPadeCoeff l k • (-(τ • A)) ^ k) =
            (((m ! : ℝ)⁻¹ * ((-1 : ℝ) ^ k * diagPadeCoeff l k)) * τ ^ (m + k)) • A ^ (m + k) := by
        intro m k
        have hneg : -(τ • A) = (-τ) • A := by rw [neg_smul]
        rw [hneg, smul_pow, smul_pow, neg_pow, smul_smul, smul_smul, smul_mul_smul_comm]
        congr 1
        · rw [pow_add τ m k]
          ring
        · rw [pow_add A m k]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← diagPadeCoeff_def]
      exact hterm m k
    have hS_prod' :
        S_trunc * diagPadePoly l (-(τ • A)) =
          (∑ n ∈ Finset.range (2 * l + 1),
            ((if n ≤ l then diagPadeCoeff l n else 0) * τ ^ n) • A ^ n) +
          (∑ m ∈ Finset.range (2 * l + 1), ∑ k ∈ Finset.range (l + 1),
            if 2 * l + 1 ≤ m + k then
              (((m ! : ℝ)⁻¹ * ((-1 : ℝ) ^ k * diagPadeCoeff l k)) * τ ^ (m + k)) • A ^ (m + k)
            else 0) := by
      rw [hS_prod0, ← Finset.sum_product']
      let lowSet := (Finset.range (2 * l + 1) ×ˢ Finset.range (l + 1)).filter
        fun p ↦ p.1 + p.2 < 2 * l + 1
      rw [← Finset.sum_filter_add_sum_filter_not
        (Finset.range (2 * l + 1) ×ˢ Finset.range (l + 1)) (fun p ↦ p.1 + p.2 < 2 * l + 1)]
      congr 1
      · have hfiber :
            (∑ p ∈ lowSet,
              (((p.1 ! : ℝ)⁻¹ * ((-1 : ℝ) ^ p.2 * diagPadeCoeff l p.2)) * τ ^ (p.1 + p.2)) •
                A ^ (p.1 + p.2)) =
            ∑ n ∈ Finset.range (2 * l + 1),
              ∑ p ∈ lowSet with p.1 + p.2 = n,
                (((p.1 ! : ℝ)⁻¹ * ((-1 : ℝ) ^ p.2 * diagPadeCoeff l p.2)) * τ ^ n) • A ^ n := by
          have hlow_eq :
              lowSet = (Finset.range (2 * l + 1)).biUnion
                (fun n ↦ lowSet.filter (fun p ↦ p.1 + p.2 = n)) := by
            ext p
            simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, lowSet]
            exact ⟨fun h ↦ ⟨p.1 + p.2, h.2, h, rfl⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
          conv_lhs => rw [hlow_eq]
          rw [Finset.sum_biUnion]
          · refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
            simp only [Finset.mem_filter, lowSet] at hp
            rw [hp.2]
          · intro a _ b _ hab
            exact Finset.disjoint_left.mpr fun p hp1 hp2 ↦ hab <| by
              simp only [Finset.mem_filter] at hp1 hp2
              exact hp1.2.symm.trans hp2.2
        rw [hfiber]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hn2l : n ≤ 2 * l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        have hbij :
            (∑ p ∈ lowSet with p.1 + p.2 = n,
              (((p.1 ! : ℝ)⁻¹ * ((-1 : ℝ) ^ p.2 * diagPadeCoeff l p.2)) * τ ^ n) • A ^ n) =
            ∑ k ∈ Finset.range (min n l + 1),
              (((1 : ℝ) / ((n - k)! : ℝ)) *
                ((-1 : ℝ) ^ k * diagPadeCoeff l k) * τ ^ n) • A ^ n := by
          refine Finset.sum_nbij' (fun p ↦ p.2) (fun k ↦ (n - k, k)) ?_ ?_ ?_ ?_ ?_
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, lowSet] at hp
            rw [Finset.mem_range]
            omega
          · intro k hk
            rw [Finset.mem_range] at hk
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, lowSet]
            refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
          · intro p hp
            simp only [Finset.mem_filter, lowSet] at hp
            exact Prod.ext (by omega) (by omega)
          · intro k _
            rfl
          · intro p hp
            simp only [Finset.mem_filter, lowSet] at hp
            have h1 : p.1 = n - p.2 := by omega
            rw [h1, one_div]
        rw [hbij, ← Finset.sum_smul, ← Finset.sum_mul]
        congr 2
        simpa [mul_assoc] using diagPadeCauchyCoeffEq hn2l
      · rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only
        split_ifs with h1 h2
        · omega
        · rfl
        · rfl
        · omega
    have hdiff :
        diagPadePoly l (τ • A) - NormedSpace.exp (τ • A) * diagPadePoly l (-(τ • A)) =
          -(∑ m ∈ Finset.range (2 * l + 1), ∑ k ∈ Finset.range (l + 1),
              if 2 * l + 1 ≤ m + k then
                (((m ! : ℝ)⁻¹ * ((-1 : ℝ) ^ k * diagPadeCoeff l k)) * τ ^ (m + k)) • A ^ (m + k)
              else 0) -
            S_tail * diagPadePoly l (-(τ • A)) := by
      rw [hexp_split, add_mul, hS_prod', hP_pos]
      abel
    have htail_norm :
        ‖S_tail‖ ≤ c1 * Real.exp ‖A‖ * ‖A‖ ^ (2 * l + 1) * |τ| ^ (2 * l + 1) := by
      have hsumm_dom : Summable fun m : ℕ ↦
          ((m ! : ℝ)⁻¹ * ‖A‖ ^ m) * (c1 * (‖A‖ ^ (2 * l + 1) * |τ| ^ (2 * l + 1))) := by
        simpa [div_eq_inv_mul] using
          (Real.summable_pow_div_factorial ‖A‖).mul_right
            (c1 * (‖A‖ ^ (2 * l + 1) * |τ| ^ (2 * l + 1)))
      have hterm_le : ∀ m : ℕ,
          ‖(((m + (2 * l + 1))! : ℝ)⁻¹) • (τ • A) ^ (m + (2 * l + 1))‖ ≤
            ((m ! : ℝ)⁻¹ * ‖A‖ ^ m) * (c1 * (‖A‖ ^ (2 * l + 1) * |τ| ^ (2 * l + 1))) := by
        intro m
        rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
        have hpow_le : ‖(τ • A) ^ (m + (2 * l + 1))‖ ≤
            c1 * (‖A‖ ^ m * (‖A‖ ^ (2 * l + 1) * |τ| ^ (2 * l + 1))) := by
          calc
            ‖(τ • A) ^ (m + (2 * l + 1))‖ ≤ c1 * ‖τ • A‖ ^ (m + (2 * l + 1)) :=
              hnorm_pow _ _
            _ = c1 * ((|τ| * ‖A‖) ^ m * (|τ| * ‖A‖) ^ (2 * l + 1)) := by
              rw [norm_smul, Real.norm_eq_abs, pow_add]
            _ ≤ c1 * ((1 * ‖A‖) ^ m * (|τ| ^ (2 * l + 1) * ‖A‖ ^ (2 * l + 1))) := by
              rw [mul_pow |τ| ‖A‖, mul_pow |τ| ‖A‖, one_mul]
              gcongr
              simpa using
                mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg τ) hτ1)
                  (pow_nonneg (norm_nonneg A) m)
            _ = c1 * (‖A‖ ^ m * (‖A‖ ^ (2 * l + 1) * |τ| ^ (2 * l + 1))) := by ring
        have hfac_le : ((m + (2 * l + 1))! : ℝ)⁻¹ ≤ (m ! : ℝ)⁻¹ := by
          gcongr
          exact Nat.le_add_right m (2 * l + 1)
        calc
          (((m + (2 * l + 1))! : ℝ)⁻¹) * ‖(τ • A) ^ (m + (2 * l + 1))‖
              ≤ (m ! : ℝ)⁻¹ * (c1 * (‖A‖ ^ m * (‖A‖ ^ (2 * l + 1) * |τ| ^ (2 * l + 1)))) := by
                gcongr
          _ = ((m ! : ℝ)⁻¹ * ‖A‖ ^ m) * (c1 * (‖A‖ ^ (2 * l + 1) * |τ| ^ (2 * l + 1))) := by
                ring
      have hsumm_tail_norm : Summable fun m : ℕ ↦
          ‖(((m + (2 * l + 1))! : ℝ)⁻¹) • (τ • A) ^ (m + (2 * l + 1))‖ :=
        hsumm_dom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
      calc
        ‖S_tail‖ ≤ ∑' m : ℕ, ‖(((m + (2 * l + 1))! : ℝ)⁻¹) • (τ • A) ^ (m + (2 * l + 1))‖ :=
          norm_tsum_le_tsum_norm hsumm_tail_norm
        _ ≤ ∑' m : ℕ, ((m ! : ℝ)⁻¹ * ‖A‖ ^ m) * (c1 * (‖A‖ ^ (2 * l + 1) * |τ| ^ (2 * l + 1))) :=
          Summable.tsum_le_tsum hterm_le hsumm_tail_norm hsumm_dom
        _ = c1 * Real.exp ‖A‖ * ‖A‖ ^ (2 * l + 1) * |τ| ^ (2 * l + 1) := by
          rw [tsum_mul_right]
          have hexpA : (∑' m : ℕ, (m ! : ℝ)⁻¹ * ‖A‖ ^ m) = Real.exp ‖A‖ := by
            have h1 : (fun m : ℕ ↦ (m ! : ℝ)⁻¹ * ‖A‖ ^ m) =
                (fun m : ℕ ↦ ‖A‖ ^ m / (m ! : ℝ)) := by ext m; ring
            rw [h1, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
          rw [hexpA]
          ring
    have hPneg_norm : ‖diagPadePoly l (-(τ • A))‖ ≤ c1 * Cpoly := by
      dsimp only [Cpoly]
      rw [diagPadePoly_def, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, ← diagPadeCoeff_def]
      have hpow : ‖(-(τ • A)) ^ k‖ ≤ c1 * ‖A‖ ^ k := by
        calc
          ‖(-(τ • A)) ^ k‖ ≤ c1 * ‖-(τ • A)‖ ^ k := hnorm_pow _ _
          _ = c1 * (|τ| * ‖A‖) ^ k := by rw [norm_neg, norm_smul, Real.norm_eq_abs]
          _ ≤ c1 * (1 * ‖A‖) ^ k := by gcongr
          _ = c1 * ‖A‖ ^ k := by ring
      calc
        |diagPadeCoeff l k| * ‖(-(τ • A)) ^ k‖
            ≤ |diagPadeCoeff l k| * (c1 * ‖A‖ ^ k) :=
              mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
        _ = c1 * (|diagPadeCoeff l k| * ‖A‖ ^ k) := by ring
    have htrunc_norm :
        ‖∑ m ∈ Finset.range (2 * l + 1), ∑ k ∈ Finset.range (l + 1),
          if 2 * l + 1 ≤ m + k then
            (((m ! : ℝ)⁻¹ * ((-1 : ℝ) ^ k * diagPadeCoeff l k)) * τ ^ (m + k)) • A ^ (m + k)
          else 0‖ ≤ c1 * Ctrunc * |τ| ^ (2 * l + 1) := by
      dsimp only [Ctrunc]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
      rw [Finset.mul_sum, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      split_ifs with hge
      · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_inv, Nat.abs_cast,
          abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow]
        have hτ_pow : |τ| ^ (m + k) ≤ |τ| ^ (2 * l + 1) :=
          pow_le_pow_of_le_one (abs_nonneg _) hτ1 hge
        have hA_pow : ‖A ^ (m + k)‖ ≤ c1 * ‖A‖ ^ (m + k) := hnorm_pow _ _
        calc
          ((m ! : ℝ)⁻¹ * |diagPadeCoeff l k| * |τ| ^ (m + k)) * ‖A ^ (m + k)‖
              ≤ ((m ! : ℝ)⁻¹ * |diagPadeCoeff l k| * |τ| ^ (2 * l + 1)) * (c1 * ‖A‖ ^ (m + k)) := by
                gcongr
          _ = c1 * ((m ! : ℝ)⁻¹ * |diagPadeCoeff l k| * ‖A‖ ^ (m + k)) * |τ| ^ (2 * l + 1) := by
                ring
      · simp
    rw [hdiff]
    calc
      ‖-(∑ m ∈ Finset.range (2 * l + 1), ∑ k ∈ Finset.range (l + 1),
            if 2 * l + 1 ≤ m + k then
              (((m ! : ℝ)⁻¹ * ((-1 : ℝ) ^ k * diagPadeCoeff l k)) * τ ^ (m + k)) • A ^ (m + k)
            else 0) - S_tail * diagPadePoly l (-(τ • A))‖
          ≤ ‖∑ m ∈ Finset.range (2 * l + 1), ∑ k ∈ Finset.range (l + 1),
              if 2 * l + 1 ≤ m + k then
                (((m ! : ℝ)⁻¹ * ((-1 : ℝ) ^ k * diagPadeCoeff l k)) * τ ^ (m + k)) • A ^ (m + k)
              else 0‖ + ‖S_tail‖ * ‖diagPadePoly l (-(τ • A))‖ := by
            rw [sub_eq_add_neg]
            refine (norm_add_le _ _).trans ?_
            rw [norm_neg, norm_neg]
            gcongr
            exact norm_mul_le _ _
      _ ≤ c1 * Ctrunc * |τ| ^ (2 * l + 1) +
            (c1 * Real.exp ‖A‖ * ‖A‖ ^ (2 * l + 1) * |τ| ^ (2 * l + 1)) * (c1 * Cpoly) := by
            gcongr
      _ = (c1 * Real.exp ‖A‖ * ‖A‖ ^ (2 * l + 1) * (c1 * Cpoly) + c1 * Ctrunc) *
            |τ| ^ (2 * l + 1) := by ring
  rw [Asymptotics.isBigO_iff]
  refine ⟨c1 * Real.exp ‖A‖ * ‖A‖ ^ (2 * l + 1) * (c1 * Cpoly) + c1 * Ctrunc, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with τ hτ
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hτ
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact hbound τ hτ.le

/-- Rational diagonal Padé approximation error bound: for any square real matrix $A$ and
order $\ell \in \mathbb{N}$,
$$\|g_\ell(\tau A) - \exp(\tau A)\| = \mathcal{O}(|\tau|^{2\ell+1}) \quad (\tau \to 0).$$ -/
theorem diagPadeMatSubExpIsBigO {n : Type*} [Fintype n] [DecidableEq n]
    (l : ℕ) (A : Matrix n n ℝ) :
    open scoped Matrix.Norms.Operator in
    (fun τ : ℝ ↦ diagPadeMat l (τ • A) - NormedSpace.exp (τ • A)) =O[𝓝 (0 : ℝ)]
      fun τ : ℝ ↦ |τ| ^ (2 * l + 1) := by
  open scoped Matrix.Norms.Operator in
  by_cases hn : Nonempty n
  · have : Nontrivial (Matrix n n ℝ) := inferInstance
    let Q : ℝ → Matrix n n ℝ := fun τ ↦ diagPadePoly l (-(τ • A))
    have hQ0 : Q 0 = 1 := by
      simp only [Q, zero_smul, neg_zero, diagPadePoly_def, Finset.sum_range_succ']
      have hzero : ∀ k ∈ Finset.range l,
          (((Nat.factorial (2 * l - (k + 1)) * Nat.factorial l : ℕ) : ℝ) /
            ((Nat.factorial (2 * l) * Nat.factorial (l - (k + 1)) *
              Nat.factorial (k + 1) : ℕ) : ℝ)) • (0 : Matrix n n ℝ) ^ (k + 1) = 0 := by
        intro k _
        rw [zero_pow (Nat.succ_ne_zero k), smul_zero]
      rw [Finset.sum_eq_zero hzero, zero_add, pow_zero, ← diagPadeCoeff_def,
        diagPadeCoeff_zero, one_smul]
    have hQ_cont : Continuous Q := by
      simp only [Q, diagPadePoly_def]
      fun_prop
    have hQ_nhds : ∀ᶠ τ : ℝ in 𝓝 (0 : ℝ), ‖1 - Q τ‖ ≤ 1 / 2 := by
      have hball : Metric.ball (Q 0) (1 / 2) ∈ 𝓝 (Q 0) :=
        Metric.ball_mem_nhds _ (by norm_num)
      filter_upwards [hQ_cont.continuousAt hball] with τ hτ
      rw [Set.mem_preimage, hQ0, Metric.mem_ball, dist_comm, dist_eq_norm] at hτ
      exact hτ.le
    obtain ⟨C, hC⟩ := (diagPadePolySubExpMulNegIsBigO l A).bound
    have hC0 : 0 ≤ C := by
      have h0 := hC.self_of_nhds
      simp only [zero_smul, neg_zero, NormedSpace.exp_zero, one_mul, sub_self, norm_zero,
        abs_zero, zero_pow (by omega : 2 * l + 1 ≠ 0), mul_zero] at h0
      exact le_of_not_gt fun hlt ↦ by
        obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hC
        have h1 := hball (by
          rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
          exact half_lt_self hr)
        rw [norm_norm, Real.norm_of_nonneg (by positivity)] at h1
        have hpos : 0 < |r / 2| ^ (2 * l + 1) := by positivity
        have hneg : C * |r / 2| ^ (2 * l + 1) < 0 := mul_neg_of_neg_of_pos hlt hpos
        have hnn := norm_nonneg (diagPadePoly l ((r / 2) • A) -
          NormedSpace.exp ((r / 2) • A) * diagPadePoly l (-((r / 2) • A)))
        exact not_lt_of_ge hnn (lt_of_le_of_lt h1 hneg)
    rw [Asymptotics.isBigO_iff]
    refine ⟨2 * C, ?_⟩
    filter_upwards [hQ_nhds, hC] with τ hQτ hnum
    have h1B : ‖1 - Q τ‖ < 1 := lt_of_le_of_lt hQτ (by norm_num)
    have hunit : IsUnit (Q τ) := by
      have hu := isUnit_one_sub_of_norm_lt_one h1B
      rwa [sub_sub_cancel] at hu
    obtain ⟨u, hu⟩ := hunit
    let v : Matrix n n ℝ := ↑u⁻¹
    have hv_mul : v * Q τ = 1 := by
      dsimp [v]
      rw [← hu]
      exact Units.inv_mul u
    have hmul_v : Q τ * v = 1 := by
      dsimp [v]
      rw [← hu]
      exact Units.mul_inv u
    have hv_norm : ‖v‖ ≤ 2 := by
      have heq : v = 1 + v * (1 - Q τ) := by
        calc
          v = v * 1 := (mul_one _).symm
          _ = v * (Q τ + (1 - Q τ)) := by rw [add_sub_cancel]
          _ = v * Q τ + v * (1 - Q τ) := mul_add _ _ _
          _ = 1 + v * (1 - Q τ) := by rw [hv_mul]
      have hle : ‖v‖ ≤ 1 + ‖v‖ * (1 / 2) := by
        calc
          ‖v‖ = ‖1 + v * (1 - Q τ)‖ := by conv_lhs => rw [heq]
          _ ≤ ‖(1 : Matrix n n ℝ)‖ + ‖v * (1 - Q τ)‖ := norm_add_le _ _
          _ ≤ 1 + ‖v‖ * ‖1 - Q τ‖ := by
                rw [norm_one]
                gcongr
                exact norm_mul_le _ _
          _ ≤ 1 + ‖v‖ * (1 / 2) := by gcongr
      linarith
    have hdet : IsUnit (Q τ).det := (Matrix.isUnit_iff_isUnit_det (Q τ)).mp ⟨u, hu⟩
    have hQinv_eq : (Q τ)⁻¹ = v := by
      calc
        (Q τ)⁻¹ = (Q τ)⁻¹ * 1 := (mul_one _).symm
        _ = (Q τ)⁻¹ * (Q τ * v) := by rw [hmul_v]
        _ = ((Q τ)⁻¹ * Q τ) * v := (Matrix.mul_assoc _ _ _).symm
        _ = 1 * v := by rw [Matrix.nonsing_inv_mul _ hdet]
        _ = v := one_mul _
    have hfactor :
        diagPadeMat l (τ • A) - NormedSpace.exp (τ • A) =
          (diagPadePoly l (τ • A) - NormedSpace.exp (τ • A) * Q τ) * (Q τ)⁻¹ := by
      rw [diagPadeMat_def]
      dsimp only [Q]
      rw [sub_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, mul_one]
    rw [norm_norm, Real.norm_of_nonneg (by positivity)] at hnum
    change ‖diagPadePoly l (τ • A) - NormedSpace.exp (τ • A) * Q τ‖ ≤
      C * |τ| ^ (2 * l + 1) at hnum
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      ‖diagPadeMat l (τ • A) - NormedSpace.exp (τ • A)‖
          = ‖(diagPadePoly l (τ • A) - NormedSpace.exp (τ • A) * Q τ) * (Q τ)⁻¹‖ := by
              rw [hfactor]
      _ ≤ ‖diagPadePoly l (τ • A) - NormedSpace.exp (τ • A) * Q τ‖ * ‖(Q τ)⁻¹‖ :=
              norm_mul_le _ _
      _ ≤ (C * |τ| ^ (2 * l + 1)) * 2 := by
              rw [hQinv_eq]
              gcongr
      _ = 2 * C * |τ| ^ (2 * l + 1) := by ring
  · rw [not_nonempty_iff] at hn
    rw [Asymptotics.isBigO_iff]
    refine ⟨0, Filter.Eventually.of_forall fun τ ↦ ?_⟩
    have hzero : diagPadeMat l (τ • A) - NormedSpace.exp (τ • A) = 0 := by
      ext i j
      exact (hn.false i).elim
    simp [hzero]

/-- Single-step accuracy of the diagonal Padé difference scheme
$z_{k+1} = g_\ell(\tau F) z_k$ for any square real matrix $F$:
$$\|g_\ell(\tau F) z - \exp(\tau F) z\|
  = \mathcal{O}(|\tau|^{2\ell + 1}) \quad (\tau \to 0).$$ -/
theorem diagPadeSchemeStepErrorIsBigO {n : Type*} [Fintype n] [DecidableEq n]
    (l : ℕ) (F : Matrix n n ℝ) (z : n → ℝ) :
    (fun τ : ℝ ↦ diagPadeMat l (τ • F) *ᵥ z - NormedSpace.exp (τ • F) *ᵥ z) =O[𝓝 (0 : ℝ)]
      fun τ : ℝ ↦ |τ| ^ (2 * l + 1) := by
  open scoped Matrix.Norms.Operator in
  have h1 : (fun τ : ℝ ↦ diagPadeMat l (τ • F) *ᵥ z - NormedSpace.exp (τ • F) *ᵥ z) =O[𝓝 (0 : ℝ)]
      fun τ : ℝ ↦ diagPadeMat l (τ • F) - NormedSpace.exp (τ • F) := by
    refine Asymptotics.IsBigO.of_bound ‖z‖ (Filter.Eventually.of_forall fun τ ↦ ?_)
    rw [← Matrix.sub_mulVec, mul_comm]
    exact Matrix.linfty_opNorm_mulVec _ _
  exact h1.trans (diagPadeMatSubExpIsBigO l F)

/-- Eventual symplecticity of diagonal Padé approximations: for any infinitesimally symplectic
real matrix $F$ ($J F + F^T J = 0$) and any order $\ell \in \mathbb{N}$, the rational diagonal
Padé matrix $g_\ell(\tau F)$ lies in $\mathrm{Sp}_{2m}(\mathbb{R})$ for all sufficiently small
$\tau$ near $0$. -/
theorem eventually_diagPadeMat_mem_symplecticGroup {m : Type*} [Fintype m] [DecidableEq m]
    {F : Matrix (m ⊕ m) (m ⊕ m) ℝ} (hF : J m ℝ * F + Fᵀ * J m ℝ = 0) (l : ℕ) :
    ∀ᶠ τ : ℝ in 𝓝 (0 : ℝ), diagPadeMat l (τ • F) ∈ symplecticGroup m ℝ := by
  have hdet0 : (diagPadePoly l (-((0 : ℝ) • F))).det ≠ 0 := by
    have hP0 : diagPadePoly l (-((0 : ℝ) • F)) = 1 := by
      rw [zero_smul, neg_zero, diagPadePoly_eq_one_add_sum_prod]
      simp
    rw [hP0, Matrix.det_one]
    exact one_ne_zero
  have hdet_cont : Continuous fun τ : ℝ ↦ (diagPadePoly l (-(τ • F))).det := by
    have hQ_cont : Continuous fun τ : ℝ ↦ diagPadePoly l (-(τ • F)) := by
      simp only [diagPadePoly_def]
      fun_prop
    exact hQ_cont.matrix_det
  filter_upwards [hdet_cont.continuousAt.eventually_ne hdet0] with τ hτ
  exact diagPadeMat_mem_symplecticGroup hF l τ (isUnit_iff_ne_zero.mpr hτ)

/-- Symplecticity and $2\ell$-th order accuracy for linear Hamiltonian systems: for
$\dot{z} = F z$ with $F = J^{-1} C$ ($C^T = C$), the diagonal Padé difference scheme
$z_{k+1} = g_\ell(\tau F) z_k$ satisfies:
1. $F$ is infinitesimally symplectic ($J F + F^T J = 0$);
2. $g_\ell(\tau F) \in \mathrm{Sp}_{2m}(\mathbb{R})$ whenever
   $\det P_\ell(-\tau F)$ is a unit, and unconditionally for all sufficiently small $\tau$
   near $0$;
3. single-step error $\|g_\ell(\tau F) z - \exp(\tau F) z\| = \mathcal{O}(|\tau|^{2\ell + 1})$
   as $\tau \to 0$. -/
theorem sds2LSymplecticAndOrder {m : Type*} [Fintype m] [DecidableEq m]
    {C : Matrix (m ⊕ m) (m ⊕ m) ℝ} (hC : Cᵀ = C) (l : ℕ) (z : m ⊕ m → ℝ) :
    let F := (J m ℝ)⁻¹ * C
    (J m ℝ * F + Fᵀ * J m ℝ = 0) ∧
    (∀ τ : ℝ, IsUnit (diagPadePoly l (-(τ • F))).det →
      diagPadeMat l (τ • F) ∈ symplecticGroup m ℝ) ∧
    (∀ᶠ τ : ℝ in 𝓝 (0 : ℝ), diagPadeMat l (τ • F) ∈ symplecticGroup m ℝ) ∧
    ((fun τ : ℝ ↦ diagPadeMat l (τ • F) *ᵥ z - NormedSpace.exp (τ • F) *ᵥ z) =O[𝓝 (0 : ℝ)]
      fun τ : ℝ ↦ |τ| ^ (2 * l + 1)) := by
  intro F
  have hF : J m ℝ * F + Fᵀ * J m ℝ = 0 :=
    infinitesimalSymplecticOfJInvMulSymm hC
  exact ⟨hF, fun τ hunit ↦ diagPadeMat_mem_symplecticGroup hF l τ hunit,
    eventually_diagPadeMat_mem_symplecticGroup hF l,
    diagPadeSchemeStepErrorIsBigO l F z⟩

end PadeOrder

end Matrix
