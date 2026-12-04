module

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.ScrambledNet.ShellEnergyBound
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-!
# Scrambled `(t, m, s)`-Net Variance Convergence Rates

This module establishes convergence rates for the variance of Owen-scrambled `(t, m, s)`-net
quasi-Monte Carlo estimators `QMC.scrambledQMC` under Hardy–Krause generalized Vitali variation
(`0 < α ≤ 1`) and mixed weak derivatives in `L^p([0, 1]^s)` (`1 ≤ p ≤ 2`), together with concrete
non-vacuity and sharpness witnesses on the two-dimensional Hammersley net, under standard Lean
axioms.

## Main declarations

- `QMC.hasSum_pow_sum_fin`, `QMC.tsum_tail_pow_sum_le`: multi-index geometric series identity and
  polynomial-exponential tail bound over `{ℓ : Fin s → ℕ | K < ∑ j, ℓ j}`.
- `QMC.scrambledNetVitaliConst`, `QMC.scrambledNetLogConst`: explicit positive constants governing
  scrambled `(t, m, s)`-net variance bounds.
- `QMC.variance_scrambledQMC_le_hardyKrauseVitaliVarSq`,
  `QMC.variance_scrambledQMC_le_hardyKrauseVitaliVarSq_log`,
  `QMC.variance_scrambledQMC_le_generalizedVitaliVarReal_sq_log`: Dick–Pillichshammer scrambled
  `(t, m, s)`-net variance `O(N^{-1-2α} (log N)^{s-1})` bounds.
- `QMC.variance_scrambledQMC_rate_of_memLp_log`,
  `QMC.variance_scrambledQMC_rate_of_memLp_proper_zero_log`,
  `QMC.variance_scrambledQMC_rate_oneDim_of_memLp_log`: Sobolev `L^p` mixed-weak-derivative
  variance `O(N^{-4+2/p} (log N)^{s-1})` rates for `1 ≤ p ≤ 2`.
- `QMC.variance_scrambledQMC_kink2D_rate`,
  `QMC.variance_scrambledQMC_hammersley2D_coord0_sharpness`,
  `QMC.variance_scrambledQMC_hammersley2D_coord0_pos`: non-vacuous rate on `MixedWeakDeriv.kink2D`
  and smooth counterexample proving both necessity of lower-dimensional marginals and optimality of
  the `N^{-3}` decay rate.
-/

public section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set Filter
open PaperLib.MeasureTheory

namespace QMC

/-! ### Multi-index geometric series and tail shell bounds -/

private def finConsEquivNat (s : ℕ) : ℕ × (Fin s → ℕ) ≃ (Fin (s + 1) → ℕ) where
  toFun p := Fin.cons p.1 p.2
  invFun ℓ := (ℓ 0, Fin.tail ℓ)
  left_inv p := by ext <;> simp
  right_inv ℓ := Fin.cons_self_tail ℓ

private lemma sum_finConsEquivNat (s : ℕ) (p : ℕ × (Fin s → ℕ)) :
    (∑ j : Fin (s + 1), finConsEquivNat s p j) = p.1 + ∑ j : Fin s, p.2 j := by
  rw [Fin.sum_univ_succ]
  simp [finConsEquivNat]

/-- Multi-index geometric series over `Fin s → ℕ` for `0 ≤ r < 1`:
`∑' ℓ : Fin s → ℕ, r ^ (∑ j, ℓ j) = ((1 - r)⁻¹) ^ s`. -/
theorem hasSum_pow_sum_fin {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (s : ℕ) :
    HasSum (fun ℓ : Fin s → ℕ ↦ r ^ (∑ j : Fin s, ℓ j)) (((1 - r)⁻¹) ^ s) := by
  induction s with
  | zero =>
    have hsub : Subsingleton (Fin 0 → ℕ) := inferInstance
    have hfun : (fun ℓ : Fin 0 → ℕ ↦ r ^ (∑ j : Fin 0, ℓ j)) = fun ℓ ↦ if ℓ = 0 then 1 else 0 := by
      ext ℓ
      rw [Subsingleton.elim ℓ 0]
      simp
    rw [hfun, pow_zero]
    exact hasSum_ite_eq (0 : Fin 0 → ℕ) 1
  | succ s ih =>
    have h1 : HasSum (fun n : ℕ ↦ r ^ n) ((1 - r)⁻¹) := hasSum_geometric_of_lt_one hr0 hr1
    have hprod_sum : Summable (fun p : ℕ × (Fin s → ℕ) ↦ r ^ p.1 * r ^ (∑ j : Fin s, p.2 j)) := by
      classical
      refine summable_of_sum_le (fun p ↦ mul_nonneg (pow_nonneg hr0 _) (pow_nonneg hr0 _))
        (c := (1 - r)⁻¹ * ((1 - r)⁻¹) ^ s) fun u ↦ ?_
      calc ∑ p ∈ u, r ^ p.1 * r ^ (∑ j : Fin s, p.2 j)
          ≤ ∑ p ∈ u.image Prod.fst ×ˢ u.image Prod.snd, r ^ p.1 * r ^ (∑ j : Fin s, p.2 j) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_product fun p _ _ ↦
              mul_nonneg (pow_nonneg hr0 _) (pow_nonneg hr0 _)
        _ = (∑ n ∈ u.image Prod.fst, r ^ n) *
              (∑ ℓ ∈ u.image Prod.snd, r ^ (∑ j : Fin s, ℓ j)) := by
            rw [Finset.sum_product, Finset.sum_mul]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            dsimp only
            exact (Finset.mul_sum _ _ _).symm
        _ ≤ (1 - r)⁻¹ * ((1 - r)⁻¹) ^ s :=
            mul_le_mul
              ((h1.summable.sum_le_tsum _ fun n _ ↦ pow_nonneg hr0 n).trans_eq h1.tsum_eq)
              ((ih.summable.sum_le_tsum _ fun _ _ ↦ pow_nonneg hr0 _).trans_eq ih.tsum_eq)
              (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hr0 _)
              (inv_nonneg.2 (by linarith))
    have hfib : HasSum (fun n : ℕ ↦ r ^ n * ((1 - r)⁻¹) ^ s)
        (∑' p : ℕ × (Fin s → ℕ), r ^ p.1 * r ^ (∑ j : Fin s, p.2 j)) :=
      hprod_sum.hasSum.prod_fiberwise fun n ↦ ih.mul_left (r ^ n)
    have hprod : HasSum (fun p : ℕ × (Fin s → ℕ) ↦ r ^ p.1 * r ^ (∑ j : Fin s, p.2 j))
        ((1 - r)⁻¹ * ((1 - r)⁻¹) ^ s) := by
      rw [← hfib.unique (h1.mul_right (((1 - r)⁻¹) ^ s))]
      exact hprod_sum.hasSum
    have heq : ((fun ℓ : Fin (s + 1) → ℕ ↦ r ^ (∑ j : Fin (s + 1), ℓ j)) ∘ finConsEquivNat s) =
        fun p : ℕ × (Fin s → ℕ) ↦ r ^ p.1 * r ^ (∑ j : Fin s, p.2 j) := by
      ext p
      simp only [Function.comp_apply, sum_finConsEquivNat, pow_add]
    rw [pow_succ']
    exact (finConsEquivNat s).hasSum_iff.1 (heq ▸ hprod)

private lemma summable_tail_pow_sum_fin {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (s K : ℕ) :
    Summable (fun ℓ : Fin s → ℕ ↦ if K < ∑ j : Fin s, ℓ j then r ^ (∑ j : Fin s, ℓ j) else 0) := by
  refine Summable.of_nonneg_of_le (fun ℓ ↦ ?_) (fun ℓ ↦ ?_) (hasSum_pow_sum_fin hr0 hr1 s).summable
  · split_ifs
    · exact pow_nonneg hr0 _
    · exact le_rfl
  · split_ifs
    · exact le_rfl
    · exact pow_nonneg hr0 _

/-- Polynomial-exponential tail bound for the multi-index geometric series (`0 ≤ r < 1`):
`∑' ℓ : Fin s → ℕ, (if K < ∑ j, ℓ j then r ^ (∑ j, ℓ j) else 0)` is at most
`(max s 1) * ((1 - r)⁻¹) ^ s * (K + 1) ^ (s - 1) * r ^ (K + 1)`. -/
theorem tsum_tail_pow_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (s K : ℕ) :
    (∑' ℓ : Fin s → ℕ, if K < ∑ j : Fin s, ℓ j then r ^ (∑ j : Fin s, ℓ j) else 0) ≤
      (max s 1 : ℝ) * ((1 - r)⁻¹) ^ s * (K + 1 : ℝ) ^ (s - 1) * r ^ (K + 1) := by
  induction s generalizing K with
  | zero =>
    have hzero : ∀ ℓ : Fin 0 → ℕ,
        (if K < ∑ j : Fin 0, ℓ j then r ^ (∑ j : Fin 0, ℓ j) else 0) = 0 := fun _ ↦ by simp
    simp_rw [hzero, tsum_zero]
    have h1mr : 0 ≤ 1 - r := by linarith
    positivity
  | succ s ih =>
    have h1mr_pos : 0 < 1 - r := by linarith
    have h1mr_le1 : 1 - r ≤ 1 := by linarith
    have hinv_ge1 : 1 ≤ (1 - r)⁻¹ := one_le_inv₀ h1mr_pos |>.2 h1mr_le1
    let g : ℕ × (Fin s → ℕ) → ℝ := fun p ↦
      if K < p.1 + ∑ j : Fin s, p.2 j then r ^ (p.1 + ∑ j : Fin s, p.2 j) else 0
    have hcomp : ((fun ℓ : Fin (s + 1) → ℕ ↦
        if K < ∑ j : Fin (s + 1), ℓ j then r ^ (∑ j : Fin (s + 1), ℓ j) else 0) ∘
          finConsEquivNat s) = g := by
      ext p; simp [g, sum_finConsEquivNat]
    have hg_sum : Summable g := by
      rw [← hcomp]
      exact (finConsEquivNat s).summable_iff.2 (summable_tail_pow_sum_fin hr0 hr1 (s + 1) K)
    let row : ℕ → ℝ := fun n ↦ ∑' ℓ' : Fin s → ℕ, g (n, ℓ')
    have hrow_hasSum : HasSum row (∑' p : ℕ × (Fin s → ℕ), g p) :=
      hg_sum.hasSum.prod_fiberwise fun n ↦ (hg_sum.prod_factor n).hasSum
    have hrow_sum : Summable row := hrow_hasSum.summable
    have htsum_eq :
        (∑' ℓ : Fin (s + 1) → ℕ,
          if K < ∑ j : Fin (s + 1), ℓ j then r ^ (∑ j : Fin (s + 1), ℓ j) else 0) =
        ∑' n : ℕ, row n := by
      rw [← (finConsEquivNat s).tsum_eq]
      simp only [sum_finConsEquivNat]
      exact hrow_hasSum.tsum_eq.symm
    rw [htsum_eq, ← hrow_sum.sum_add_tsum_nat_add (K + 1)]
    have htail_eq : (∑' k : ℕ, row (k + (K + 1))) = ((1 - r)⁻¹) ^ (s + 1) * r ^ (K + 1) := by
      have hrow_hi : ∀ k : ℕ, row (k + (K + 1)) =
          (r ^ (K + 1) * ((1 - r)⁻¹) ^ s) * r ^ k := fun k ↦ by
        dsimp only [row, g]
        have hcond : ∀ ℓ' : Fin s → ℕ, K < (k + (K + 1)) + ∑ j : Fin s, ℓ' j := fun _ ↦ by omega
        have hfun : (fun ℓ' : Fin s → ℕ ↦
            if K < (k + (K + 1)) + ∑ j : Fin s, ℓ' j then
              r ^ ((k + (K + 1)) + ∑ j : Fin s, ℓ' j) else 0) =
            fun ℓ' ↦ r ^ (k + (K + 1)) * r ^ (∑ j : Fin s, ℓ' j) := by
          ext ℓ'
          simp [hcond ℓ', pow_add]
        rw [hfun, tsum_mul_left, (hasSum_pow_sum_fin hr0 hr1 s).tsum_eq, pow_add]
        ring
      simp_rw [hrow_hi, tsum_mul_left, (hasSum_geometric_of_lt_one hr0 hr1).tsum_eq, pow_succ]
      ring
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · have hhead0 : ∑ n ∈ Finset.range (K + 1), row n = 0 := by
        refine Finset.sum_eq_zero fun n hn ↦ ?_
        have hn_le : n ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
        dsimp only [row, g]
        have h0 : ∀ ℓ' : Fin 0 → ℕ,
            (if K < n + ∑ j : Fin 0, ℓ' j then r ^ (n + ∑ j : Fin 0, ℓ' j) else 0) = 0 :=
          fun _ ↦ by simp [show ¬ K < n by omega]
        simp_rw [h0, tsum_zero]
      rw [hhead0, zero_add, htail_eq]
      simp
    · have hrow_lo : ∀ n ∈ Finset.range (K + 1),
          row n ≤ (s : ℝ) * ((1 - r)⁻¹) ^ (s + 1) * (K + 1 : ℝ) ^ (s - 1) * r ^ (K + 1) := by
        intro n hn
        have hn_le : n ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
        have hfun : (fun ℓ' : Fin s → ℕ ↦ g (n, ℓ')) =
            fun ℓ' ↦ r ^ n *
              (if K - n < ∑ j : Fin s, ℓ' j then r ^ (∑ j : Fin s, ℓ' j) else 0) := by
          ext ℓ'
          dsimp only [g]
          have hiff : K < n + ∑ j : Fin s, ℓ' j ↔ K - n < ∑ j : Fin s, ℓ' j := by omega
          by_cases hlt : K - n < ∑ j : Fin s, ℓ' j
          · simp [hlt, hiff.2 hlt, pow_add]
          · simp [hlt, show ¬ K < n + ∑ j : Fin s, ℓ' j from fun h ↦ hlt (hiff.1 h)]
        dsimp only [row]
        rw [hfun, tsum_mul_left]
        have hih := ih (K - n)
        have hmax_s : (max s 1 : ℝ) = (s : ℝ) := by
          exact_mod_cast Nat.max_eq_left hs
        rw [hmax_s] at hih
        have hpow_r : r ^ n * r ^ (K - n + 1) = r ^ (K + 1) := by
          rw [← pow_add, show n + (K - n + 1) = K + 1 by omega]
        have hK_le : ((K - n : ℕ) + 1 : ℝ) ^ (s - 1) ≤ (K + 1 : ℝ) ^ (s - 1) := by
          refine pow_le_pow_left₀ (by positivity) ?_ _
          have hle_nat : K - n ≤ K := Nat.sub_le K n
          have hle_R : ((K - n : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hle_nat
          linarith
        have hinv_pow : ((1 - r)⁻¹) ^ s ≤ ((1 - r)⁻¹) ^ (s + 1) :=
          pow_le_pow_right₀ hinv_ge1 (Nat.le_succ s)
        calc r ^ n * ∑' ℓ' : Fin s → ℕ,
                (if K - n < ∑ j : Fin s, ℓ' j then r ^ (∑ j : Fin s, ℓ' j) else 0)
            ≤ r ^ n * ((s : ℝ) * ((1 - r)⁻¹) ^ s *
                ((K - n : ℕ) + 1 : ℝ) ^ (s - 1) * r ^ (K - n + 1)) :=
              mul_le_mul_of_nonneg_left hih (pow_nonneg hr0 n)
          _ = (s : ℝ) * ((1 - r)⁻¹) ^ s * ((K - n : ℕ) + 1 : ℝ) ^ (s - 1) *
                (r ^ n * r ^ (K - n + 1)) := by ring
          _ = (s : ℝ) * ((1 - r)⁻¹) ^ s * ((K - n : ℕ) + 1 : ℝ) ^ (s - 1) * r ^ (K + 1) := by
              rw [hpow_r]
          _ ≤ (s : ℝ) * ((1 - r)⁻¹) ^ (s + 1) * (K + 1 : ℝ) ^ (s - 1) * r ^ (K + 1) := by
              gcongr
      have hhead_le : ∑ n ∈ Finset.range (K + 1), row n ≤
          (s : ℝ) * ((1 - r)⁻¹) ^ (s + 1) * (K + 1 : ℝ) ^ s * r ^ (K + 1) := by
        calc ∑ n ∈ Finset.range (K + 1), row n
            ≤ ∑ _n ∈ Finset.range (K + 1),
                ((s : ℝ) * ((1 - r)⁻¹) ^ (s + 1) * (K + 1 : ℝ) ^ (s - 1) * r ^ (K + 1)) :=
              Finset.sum_le_sum hrow_lo
          _ = ((K + 1 : ℕ) : ℝ) *
                ((s : ℝ) * ((1 - r)⁻¹) ^ (s + 1) * (K + 1 : ℝ) ^ (s - 1) * r ^ (K + 1)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ = (s : ℝ) * ((1 - r)⁻¹) ^ (s + 1) *
                ((K + 1 : ℝ) * (K + 1 : ℝ) ^ (s - 1)) * r ^ (K + 1) := by push_cast; ring
          _ = (s : ℝ) * ((1 - r)⁻¹) ^ (s + 1) * (K + 1 : ℝ) ^ s * r ^ (K + 1) := by
              rw [← pow_succ', Nat.sub_add_cancel hs]
      have htail_le : ((1 - r)⁻¹) ^ (s + 1) * r ^ (K + 1) ≤
          1 * ((1 - r)⁻¹) ^ (s + 1) * (K + 1 : ℝ) ^ s * r ^ (K + 1) := by
        have hK1 : (1 : ℝ) ≤ (K + 1 : ℝ) ^ s :=
          one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) K])
        have hnn : 0 ≤ ((1 - r)⁻¹) ^ (s + 1) * r ^ (K + 1) :=
          mul_nonneg (pow_nonneg (inv_nonneg.2 h1mr_pos.le) _) (pow_nonneg hr0 _)
        nlinarith
      have hmax_succ : max ((s + 1 : ℕ) : ℝ) 1 = (s : ℝ) + 1 := by
        rw [max_eq_left (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le s)),
          Nat.cast_add, Nat.cast_one]
      rw [htail_eq, hmax_succ, Nat.add_sub_cancel]
      linarith

/-! ### Explicit constants for scrambled `(t, m, s)`-net variance bounds -/

/-- Explicit prefactor for the scrambled `(t, m, s)`-net variance bound in terms of
`hardyKrauseVitaliVarSq α f * (m + 1) ^ (s - 1) * (b ^ m) ^ (-1 - 2 * α)`. -/
noncomputable def scrambledNetVitaliConst (α : ℝ) (b s t : ℕ) : ℝ :=
  (((b : ℝ) + 1) / ((b : ℝ) - 1)) ^ s *
    (max 1 (((b : ℝ) - 1) ^ 3 / (b : ℝ))) ^ s *
    (max s 1 : ℝ) *
    ((1 - (b : ℝ) ^ (-(2 * α)))⁻¹) ^ s *
    (b : ℝ) ^ ((1 + 2 * α) * (t : ℝ) - 2 * α)

lemma scrambledNetVitaliConst_def (α : ℝ) (b s t : ℕ) :
    scrambledNetVitaliConst α b s t =
      (((b : ℝ) + 1) / ((b : ℝ) - 1)) ^ s *
        (max 1 (((b : ℝ) - 1) ^ 3 / (b : ℝ))) ^ s *
        (max s 1 : ℝ) *
        ((1 - (b : ℝ) ^ (-(2 * α)))⁻¹) ^ s *
        (b : ℝ) ^ ((1 + 2 * α) * (t : ℝ) - 2 * α) := by rfl

/-- Strict positivity of `scrambledNetVitaliConst α b s t` for `1 < b` and `0 < α`. -/
theorem scrambledNetVitaliConst_pos {α : ℝ} {b : ℕ} (hb : 1 < b) (hα : 0 < α) (s t : ℕ) :
    0 < scrambledNetVitaliConst α b s t := by
  rw [scrambledNetVitaliConst_def]
  have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb1_pos : (0 : ℝ) < (b : ℝ) - 1 := by linarith
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by linarith
  have hr_lt1 : (b : ℝ) ^ (-(2 * α)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hb_gt1 (by linarith)
  have h1mr_pos : 0 < 1 - (b : ℝ) ^ (-(2 * α)) := by linarith
  have hmax_pos : (0 : ℝ) < (max s 1 : ℝ) := by
    have : 1 ≤ max s 1 := le_max_right s 1
    exact_mod_cast (by omega : 0 < max s 1)
  have hmax_b : (0 : ℝ) < max 1 (((b : ℝ) - 1) ^ 3 / (b : ℝ)) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbt_pos : 0 < (b : ℝ) ^ ((1 + 2 * α) * (t : ℝ) - 2 * α) :=
    Real.rpow_pos_of_pos (by linarith) _
  exact mul_pos (mul_pos (mul_pos (mul_pos
    (pow_pos (div_pos (by linarith) hb1_pos) s)
    (pow_pos hmax_b s))
    hmax_pos)
    (pow_pos (inv_pos.2 h1mr_pos) s))
    hbt_pos

/-- Non-negativity of `scrambledNetVitaliConst α b s t` for `1 < b` and `0 < α`. -/
theorem scrambledNetVitaliConst_nonneg {α : ℝ} {b : ℕ} (hb : 1 < b) (hα : 0 < α) (s t : ℕ) :
    0 ≤ scrambledNetVitaliConst α b s t :=
  (scrambledNetVitaliConst_pos hb hα s t).le

/-- Explicit logarithmic prefactor for the scrambled `(t, m, s)`-net variance bound in terms of
`(b ^ m) ^ (-1 - 2 * α) * (Real.log (b ^ m)) ^ (s - 1)` for `1 ≤ m`. -/
noncomputable def scrambledNetLogConst (α : ℝ) (b s t : ℕ) : ℝ :=
  scrambledNetVitaliConst α b s t * (2 / Real.log (b : ℝ)) ^ (s - 1)

lemma scrambledNetLogConst_def (α : ℝ) (b s t : ℕ) :
    scrambledNetLogConst α b s t =
      scrambledNetVitaliConst α b s t * (2 / Real.log (b : ℝ)) ^ (s - 1) := by rfl

/-- Strict positivity of `scrambledNetLogConst α b s t` for `1 < b` and `0 < α`. -/
theorem scrambledNetLogConst_pos {α : ℝ} {b : ℕ} (hb : 1 < b) (hα : 0 < α) (s t : ℕ) :
    0 < scrambledNetLogConst α b s t := by
  rw [scrambledNetLogConst_def]
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  exact mul_pos (scrambledNetVitaliConst_pos hb hα s t)
    (pow_pos (div_pos two_pos (Real.log_pos hb_gt1)) (s - 1))

/-- Non-negativity of `scrambledNetLogConst α b s t` for `1 < b` and `0 < α`. -/
theorem scrambledNetLogConst_nonneg {α : ℝ} {b : ℕ} (hb : 1 < b) (hα : 0 < α) (s t : ℕ) :
    0 ≤ scrambledNetLogConst α b s t :=
  (scrambledNetLogConst_pos hb hα s t).le

/-! ### Dick–Pillichshammer variance bounds via Hardy–Krause generalized Vitali variation -/

private lemma unitCube_isProbabilityMeasure_vr (s : ℕ) :
    IsProbabilityMeasure ((volume : Measure (Fin s → ℝ)).restrict (unitCube s)) :=
  ⟨by rw [Measure.restrict_apply_univ, unitCube_def, volume_pi_pi]; simp⟩

private lemma memLp_two_of_continuousOn_unitCube {s : ℕ} {f : (Fin s → ℝ) → ℝ}
    (hf : ContinuousOn f (unitCube s)) :
    MemLp f 2 ((volume : Measure (Fin s → ℝ)).restrict (unitCube s)) := by
  have : IsProbabilityMeasure ((volume : Measure (Fin s → ℝ)).restrict (unitCube s)) :=
    unitCube_isProbabilityMeasure_vr s
  have hc : IsCompact (unitCube s) := by
    rw [unitCube_def]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hm : MeasurableSet (unitCube s) := hc.measurableSet
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hf
  exact MemLp.of_bound (hf.aestronglyMeasurable hm) C (ae_restrict_of_forall_mem hm hC)

/-- **Dick–Pillichshammer scrambled `(t, m, s)`-net variance bound** via Hardy–Krause generalized
Vitali variation (`0 < α ≤ 1`):
`Var[I_N(f)] ≤ C_{α,b,s,t} * HK_α(f)^2 * (m + 1)^{s-1} * (b^m)^{-1 - 2α}`. -/
theorem variance_scrambledQMC_le_hardyKrauseVitaliVarSq {b t m s : ℕ} (hb : 1 < b)
    {P : Fin (b ^ m) → Fin s → ℝ} (hnet : IsTMSNet b t m s P) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) {f : (Fin s → ℝ) → ℝ} (hf : ContinuousOn f (unitCube s))
    (hfin : eHardyKrauseVitaliVar α f ≠ ∞) :
    Var[scrambledQMC b m s P f; owenMeasure b s] ≤
      scrambledNetVitaliConst α b s t * hardyKrauseVitaliVarSq α f *
        ((m + 1 : ℝ) ^ (s - 1) * ((b : ℝ) ^ m) ^ (-1 - 2 * α)) := by
  have htm : t ≤ m := hnet.le
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hf_L2 : MemLp f 2 ((volume : Measure (Fin s → ℝ)).restrict (unitCube s)) :=
    memLp_two_of_continuousOn_unitCube hf
  have hfin_u := (eHardyKrauseVitaliVar_ne_top_iff α f).1 hfin
  let r : ℝ := (b : ℝ) ^ (-(2 * α))
  have hr0 : 0 ≤ r := Real.rpow_nonneg hb_pos.le _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb_gt1 (by linarith)
  let A : ℝ := (((b : ℝ) + 1) / ((b : ℝ) - 1)) ^ s * (b : ℝ) ^ t / ((b : ℝ) ^ m) *
    (max 1 (((b : ℝ) - 1) ^ 3 / (b : ℝ))) ^ s * hardyKrauseVitaliVarSq α f
  have hA_nn : 0 ≤ A := by
    have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hb1_nn : 0 ≤ (b : ℝ) - 1 := by linarith
    have hmax_nn : 0 ≤ max 1 (((b : ℝ) - 1) ^ 3 / (b : ℝ)) :=
      le_trans zero_le_one (le_max_left _ _)
    exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg
      (pow_nonneg (div_nonneg (by positivity) hb1_nn) s) (pow_nonneg hb_pos.le t))
      (pow_nonneg hb_pos.le m)) (pow_nonneg hmax_nn s)) (hardyKrauseVitaliVarSq_nonneg α f)
  have hterm : ∀ ℓ : Fin s → ℕ,
      (if ∑ j, ℓ j ≤ m - t then 0 else owenGainCoeff b m s P ℓ * walshShellEnergy b ℓ f) ≤
        A * (if m - t < ∑ j, ℓ j then r ^ (∑ j, ℓ j) else 0) := fun ℓ ↦ by
    by_cases hsum : ∑ j, ℓ j ≤ m - t
    · have hnot : ¬ (m - t < ∑ j, ℓ j) := by omega
      simp [hsum, hnot]
    · have hgt : m - t < ∑ j, ℓ j := by omega
      have hℓ_ne : ℓ ≠ 0 := fun h0 ↦ by subst h0; simp at hgt
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hℓ_ne
      simp only [Pi.zero_apply] at hj₀
      let u := Finset.univ.filter fun j : Fin s ↦ ℓ j ≠ 0
      have hu : u.Nonempty := ⟨j₀, Finset.mem_filter.2 ⟨Finset.mem_univ j₀, hj₀⟩⟩
      have hgain := owenGainCoeff_le_of_isTMSNet hb hnet hℓ_ne
      have hshell := walshShellEnergy_le_of_generalizedVitaliVar hb hα0 hα1 hℓ_ne hf (hfin_u u hu)
      have hhk := generalizedVitaliVarReal_unitCubeMarginal_sq_le_hardyKrauseVitaliVarSq α f hu
      have hr_pow : (b : ℝ) ^ (-(2 * α * (∑ j : Fin s, ℓ j : ℝ))) = r ^ (∑ j : Fin s, ℓ j) := by
        dsimp only [r]
        rw [← Real.rpow_natCast _ (∑ j : Fin s, ℓ j), ← Real.rpow_mul hb_pos.le, Nat.cast_sum]
        congr 1; ring
      simp only [hsum, hgt, ↓reduceIte]
      have hshell' : walshShellEnergy b ℓ f ≤
          (max 1 (((b : ℝ) - 1) ^ 3 / (b : ℝ))) ^ s * r ^ (∑ j : Fin s, ℓ j) *
            hardyKrauseVitaliVarSq α f := by
        refine hshell.trans ?_
        rw [hr_pow]
        have hmax_nn : 0 ≤ (max 1 (((b : ℝ) - 1) ^ 3 / (b : ℝ))) ^ s * r ^ (∑ j : Fin s, ℓ j) :=
          mul_nonneg (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) s) (pow_nonneg hr0 _)
        exact mul_le_mul_of_nonneg_left hhk hmax_nn
      have hprod := mul_le_mul hgain hshell' (walshShellEnergy_nonneg b ℓ f) (by
        have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
        exact div_nonneg (mul_nonneg (pow_nonneg (div_nonneg (by positivity) (by linarith)) s)
          (pow_nonneg hb_pos.le t)) (pow_nonneg hb_pos.le m))
      refine hprod.trans_eq ?_
      dsimp only [A]
      ring
  have hvar_sum : Summable (fun ℓ : Fin s → ℕ ↦
      if ∑ j, ℓ j ≤ m - t then 0 else owenGainCoeff b m s P ℓ * walshShellEnergy b ℓ f) := by
    refine (hasSum_variance_scrambledQMC hb P hf_L2).summable.congr fun ℓ ↦ ?_
    by_cases hℓ : ℓ = 0
    · subst hℓ; simp
    · by_cases hsum : ∑ j, ℓ j ≤ m - t
      · simp [hℓ, hsum, owenGainCoeff_eq_zero_of_isTMSNet hb hnet hℓ hsum]
      · simp [hℓ, hsum]
  have htsum_le : Var[scrambledQMC b m s P f; owenMeasure b s] ≤
      A * ((max s 1 : ℝ) * ((1 - r)⁻¹) ^ s * ((m - t : ℕ) + 1 : ℝ) ^ (s - 1) *
        r ^ (m - t + 1)) := by
    rw [variance_scrambledQMC_eq_tsum_gt_of_isTMSNet hb hnet hf_L2]
    calc (∑' ℓ : Fin s → ℕ,
            if ∑ j, ℓ j ≤ m - t then 0 else owenGainCoeff b m s P ℓ * walshShellEnergy b ℓ f)
        ≤ ∑' ℓ : Fin s → ℕ, A * (if m - t < ∑ j, ℓ j then r ^ (∑ j, ℓ j) else 0) :=
          hvar_sum.tsum_le_tsum hterm ((summable_tail_pow_sum_fin hr0 hr1 s (m - t)).mul_left A)
      _ = A * ∑' ℓ : Fin s → ℕ, (if m - t < ∑ j, ℓ j then r ^ (∑ j, ℓ j) else 0) :=
          tsum_mul_left
      _ ≤ A * ((max s 1 : ℝ) * ((1 - r)⁻¹) ^ s * ((m - t : ℕ) + 1 : ℝ) ^ (s - 1) *
            r ^ (m - t + 1)) :=
          mul_le_mul_of_nonneg_left (tsum_tail_pow_sum_le hr0 hr1 s (m - t)) hA_nn
  refine htsum_le.trans ?_
  have hm_le : ((m - t : ℕ) + 1 : ℝ) ^ (s - 1) ≤ (m + 1 : ℝ) ^ (s - 1) := by
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have : ((m - t : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m t
    linarith
  have hexp_ident : (b : ℝ) ^ t / ((b : ℝ) ^ m) * r ^ (m - t + 1) =
      (b : ℝ) ^ ((1 + 2 * α) * (t : ℝ) - 2 * α) * ((b : ℝ) ^ m) ^ (-1 - 2 * α) := by
    have hbm_pos : 0 < (b : ℝ) ^ m := pow_pos hb_pos m
    have hr_pow : r ^ (m - t + 1) = (b : ℝ) ^ (-(2 * α) * ((m - t + 1 : ℕ) : ℝ)) := by
      dsimp only [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hb_pos.le]
    have hsub_cast : ((m - t + 1 : ℕ) : ℝ) = (m : ℝ) - (t : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub htm, Nat.cast_one]
    have hbm_rpow : ((b : ℝ) ^ m) ^ (-1 - 2 * α) = (b : ℝ) ^ ((m : ℝ) * (-1 - 2 * α)) := by
      rw [← Real.rpow_natCast (b : ℝ) m, ← Real.rpow_mul hb_pos.le]
    have hbt_div : (b : ℝ) ^ t / ((b : ℝ) ^ m) = (b : ℝ) ^ ((t : ℝ) - (m : ℝ)) := by
      rw [← Real.rpow_natCast (b : ℝ) t, ← Real.rpow_natCast (b : ℝ) m,
        ← Real.rpow_sub hb_pos]
    rw [hr_pow, hsub_cast, hbt_div, hbm_rpow, ← Real.rpow_add hb_pos, ← Real.rpow_add hb_pos]
    congr 1; ring
  calc A * ((max s 1 : ℝ) * ((1 - r)⁻¹) ^ s * ((m - t : ℕ) + 1 : ℝ) ^ (s - 1) * r ^ (m - t + 1))
      ≤ A * ((max s 1 : ℝ) * ((1 - r)⁻¹) ^ s * (m + 1 : ℝ) ^ (s - 1) * r ^ (m - t + 1)) := by
        gcongr
    _ = scrambledNetVitaliConst α b s t * hardyKrauseVitaliVarSq α f *
          ((m + 1 : ℝ) ^ (s - 1) * ((b : ℝ) ^ m) ^ (-1 - 2 * α)) := by
        rw [scrambledNetVitaliConst_def]
        dsimp only [A, r] at hexp_ident ⊢
        calc (((b : ℝ) + 1) / ((b : ℝ) - 1)) ^ s * (b : ℝ) ^ t / (b : ℝ) ^ m *
              (max 1 (((b : ℝ) - 1) ^ 3 / (b : ℝ))) ^ s * hardyKrauseVitaliVarSq α f *
              ((max s 1 : ℝ) * ((1 - (b : ℝ) ^ (-(2 * α)))⁻¹) ^ s *
                (m + 1 : ℝ) ^ (s - 1) * ((b : ℝ) ^ (-(2 * α))) ^ (m - t + 1))
            = (((b : ℝ) + 1) / ((b : ℝ) - 1)) ^ s *
                (max 1 (((b : ℝ) - 1) ^ 3 / (b : ℝ))) ^ s *
                (max s 1 : ℝ) *
                ((1 - (b : ℝ) ^ (-(2 * α)))⁻¹) ^ s *
                ((b : ℝ) ^ t / (b : ℝ) ^ m * ((b : ℝ) ^ (-(2 * α))) ^ (m - t + 1)) *
                hardyKrauseVitaliVarSq α f * (m + 1 : ℝ) ^ (s - 1) := by ring
          _ = _ := by rw [hexp_ident]; ring

/-- Logarithmic sample-size form (`N = b ^ m`, `1 ≤ m`) of the Dick–Pillichshammer scrambled
`(t, m, s)`-net variance bound:
`Var[I_N(f)] ≤ C'_{α,b,s,t} * HK_α(f)^2 * N^{-1 - 2α} * (log N)^{s - 1}`. -/
theorem variance_scrambledQMC_le_hardyKrauseVitaliVarSq_log {b t m s : ℕ} (hb : 1 < b)
    {P : Fin (b ^ m) → Fin s → ℝ} (hnet : IsTMSNet b t m s P) (hm : 1 ≤ m) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) {f : (Fin s → ℝ) → ℝ} (hf : ContinuousOn f (unitCube s))
    (hfin : eHardyKrauseVitaliVar α f ≠ ∞) :
    Var[scrambledQMC b m s P f; owenMeasure b s] ≤
      scrambledNetLogConst α b s t * hardyKrauseVitaliVarSq α f *
        ((b ^ m : ℝ) ^ (-1 - 2 * α) * (Real.log (b ^ m : ℝ)) ^ (s - 1)) := by
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hlog_pos : 0 < Real.log (b : ℝ) := Real.log_pos hb_gt1
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlog_bm : Real.log (b ^ m : ℝ) = (m : ℝ) * Real.log (b : ℝ) := Real.log_pow (b : ℝ) m
  have hm_le_log : (m + 1 : ℝ) ≤ (2 / Real.log (b : ℝ)) * Real.log (b ^ m : ℝ) := by
    rw [hlog_bm]
    have hcancel : (2 / Real.log (b : ℝ)) * ((m : ℝ) * Real.log (b : ℝ)) = 2 * (m : ℝ) := by
      field_simp [hlog_pos.ne']
    linarith
  have hpow_le : (m + 1 : ℝ) ^ (s - 1) ≤
      (2 / Real.log (b : ℝ)) ^ (s - 1) * (Real.log (b ^ m : ℝ)) ^ (s - 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hm_le_log (s - 1)
  refine (variance_scrambledQMC_le_hardyKrauseVitaliVarSq hb hnet hα0 hα1 hf hfin).trans ?_
  have hconst_nn : 0 ≤ scrambledNetVitaliConst α b s t * hardyKrauseVitaliVarSq α f *
      (b ^ m : ℝ) ^ (-1 - 2 * α) :=
    mul_nonneg (mul_nonneg (scrambledNetVitaliConst_nonneg hb hα0 s t)
      (hardyKrauseVitaliVarSq_nonneg α f))
      (Real.rpow_nonneg (pow_nonneg (Nat.cast_nonneg b) m) _)
  have hmul := mul_le_mul_of_nonneg_left hpow_le hconst_nn
  rw [scrambledNetLogConst_def]
  linarith [show scrambledNetVitaliConst α b s t * hardyKrauseVitaliVarSq α f *
      ((m + 1 : ℝ) ^ (s - 1) * (b ^ m : ℝ) ^ (-1 - 2 * α)) =
    (scrambledNetVitaliConst α b s t * hardyKrauseVitaliVarSq α f *
      (b ^ m : ℝ) ^ (-1 - 2 * α)) * (m + 1 : ℝ) ^ (s - 1) by ring,
    show scrambledNetVitaliConst α b s t * (2 / Real.log (b : ℝ)) ^ (s - 1) *
      hardyKrauseVitaliVarSq α f *
      ((b ^ m : ℝ) ^ (-1 - 2 * α) * (Real.log (b ^ m : ℝ)) ^ (s - 1)) =
    (scrambledNetVitaliConst α b s t * hardyKrauseVitaliVarSq α f *
      (b ^ m : ℝ) ^ (-1 - 2 * α)) *
      ((2 / Real.log (b : ℝ)) ^ (s - 1) * (Real.log (b ^ m : ℝ)) ^ (s - 1)) by ring]

/-- When all proper nonempty marginals have zero generalized Vitali variation, the Hardy–Krause
generalized Vitali variation reduces to the full-dimensional generalized Vitali variation. -/
theorem hardyKrauseVitaliVarSq_le_of_proper_marginal_zero {s : ℕ} (α : ℝ)
    (f : (Fin s → ℝ) → ℝ) (hfin : generalizedVitaliVar α f ≠ ∞)
    (hproper : ∀ u : Finset (Fin s), u.Nonempty → u ≠ Finset.univ →
      generalizedVitaliVar α (unitCubeMarginal u f) = 0) :
    eHardyKrauseVitaliVar α f ≠ ∞ ∧
      hardyKrauseVitaliVarSq α f ≤ generalizedVitaliVarReal α f ^ 2 := by
  have hne : eHardyKrauseVitaliVar α f ≠ ∞ := by
    rw [eHardyKrauseVitaliVar_ne_top_iff]
    intro u hu
    by_cases huniv : u = Finset.univ
    · subst huniv
      rwa [generalizedVitaliVar_unitCubeMarginal_univ]
    · rw [hproper u hu huniv]
      exact ENNReal.zero_ne_top
  refine ⟨hne, ?_⟩
  rw [hardyKrauseVitaliVarSq_def]
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hemp : ((Finset.univ : Finset (Finset (Fin 0))).filter Finset.Nonempty) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro u _ ⟨j, _⟩
      exact j.elim0
    rw [hemp, Finset.sum_empty]
    exact sq_nonneg _
  · have huniv_mem : (Finset.univ : Finset (Fin s)) ∈
        (Finset.univ : Finset (Finset (Fin s))).filter Finset.Nonempty :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.univ_nonempty_iff.2 ⟨⟨0, hs⟩⟩⟩
    rw [Finset.sum_eq_single_of_mem Finset.univ huniv_mem]
    · rw [generalizedVitaliVarReal_unitCubeMarginal_univ]
    · intro u hu huniv
      have h0 := hproper u (Finset.mem_filter.1 hu).2 huniv
      rw [generalizedVitaliVarReal_def, h0, ENNReal.toReal_zero, sq, zero_mul]

/-- Pure Vitali-variation variance rate (`N = b ^ m`, `1 ≤ m`) for integrands whose proper nonempty
coordinate marginals have zero generalized Vitali variation. -/
theorem variance_scrambledQMC_le_generalizedVitaliVarReal_sq_log {b t m s : ℕ} (hb : 1 < b)
    {P : Fin (b ^ m) → Fin s → ℝ} (hnet : IsTMSNet b t m s P) (hm : 1 ≤ m) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) {f : (Fin s → ℝ) → ℝ} (hf : ContinuousOn f (unitCube s))
    (hfin : generalizedVitaliVar α f ≠ ∞)
    (hproper : ∀ u : Finset (Fin s), u.Nonempty → u ≠ Finset.univ →
      generalizedVitaliVar α (unitCubeMarginal u f) = 0) :
    Var[scrambledQMC b m s P f; owenMeasure b s] ≤
      scrambledNetLogConst α b s t * generalizedVitaliVarReal α f ^ 2 *
        ((b ^ m : ℝ) ^ (-1 - 2 * α) * (Real.log (b ^ m : ℝ)) ^ (s - 1)) := by
  obtain ⟨hhk_fin, hhk_le⟩ := hardyKrauseVitaliVarSq_le_of_proper_marginal_zero α f hfin hproper
  refine (variance_scrambledQMC_le_hardyKrauseVitaliVarSq_log hb hnet hm hα0 hα1
    hf hhk_fin).trans ?_
  have hlog_nn : 0 ≤ Real.log (b ^ m : ℝ) := by
    rw [Real.log_pow]
    exact mul_nonneg (Nat.cast_nonneg m) (Real.log_nonneg (by exact_mod_cast hb.le))
  have hrhs_nn : 0 ≤ (b ^ m : ℝ) ^ (-1 - 2 * α) * (Real.log (b ^ m : ℝ)) ^ (s - 1) :=
    mul_nonneg (Real.rpow_nonneg (pow_nonneg (Nat.cast_nonneg b) m) _) (pow_nonneg hlog_nn _)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hhk_le (scrambledNetLogConst_nonneg hb hα0 s t)) hrhs_nn

/-! ### Sobolev mixed-weak-derivative `L^p` convergence rates (`1 ≤ p ≤ 2`) -/

private lemma unitBox_Ioo_opens_eq (s : ℕ) :
    (⟨BoxIntegral.Box.Ioo (unitBox s), (unitBox s).isOpen_Ioo⟩ :
        TopologicalSpace.Opens (Fin s → ℝ)) =
      ⟨MixedWeakDeriv.openBoxPi 0 1, MixedWeakDeriv.isOpen_openBoxPi 0 1⟩ :=
  TopologicalSpace.Opens.ext (boxIoo_unitBox s)

/-- **Mixed-weak-derivative `L^p` variance convergence rate** (`1 ≤ p ≤ 2`, `1 ≤ m`):
if `f` is continuous on `[0, 1]^s` and every nonempty coordinate subset `u` admits a weak mixed
derivative `∂^u f = g u ∈ L^p([0, 1]^s)` on `(0, 1)^s`, then the scrambled `(t, m, s)`-net variance
decays as `O(N^{-4 + 2/p} (log N)^{s - 1})` with `N = b ^ m`. -/
theorem variance_scrambledQMC_rate_of_memLp_log {b t m s : ℕ} (hb : 1 < b)
    {P : Fin (b ^ m) → Fin s → ℝ} (hnet : IsTMSNet b t m s P) (hm : 1 ≤ m) {p : ℝ}
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) {f : (Fin s → ℝ) → ℝ} (hf : ContinuousOn f (unitCube s))
    {g : Finset (Fin s) → (Fin s → ℝ) → ℝ}
    (hweak : ∀ u : Finset (Fin s), u.Nonempty →
      MixedWeakDeriv.HasWeakMixedDerivOn volume
        ⟨MixedWeakDeriv.openBoxPi 0 1, MixedWeakDeriv.isOpen_openBoxPi 0 1⟩ f (g u) u)
    (hg : ∀ u : Finset (Fin s), u.Nonempty →
      MemLp (g u) (ENNReal.ofReal p) ((volume : Measure (Fin s → ℝ)).restrict (unitCube s))) :
    Var[scrambledQMC b m s P f; owenMeasure b s] ≤
      scrambledNetLogConst ((3 - 2 / p) / 2) b s t *
        (∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).filter Finset.Nonempty,
          (eLpNorm (g u) (ENNReal.ofReal p)
            ((volume : Measure (Fin s → ℝ)).restrict (unitCube s))).toReal ^ 2) *
        ((b ^ m : ℝ) ^ (-4 + 2 / p) * (Real.log (b ^ m : ℝ)) ^ (s - 1)) := by
  let α : ℝ := (3 - 2 / p) / 2
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have h2p_le2 : 2 / p ≤ 2 := (div_le_iff₀ hp_pos).2 (by linarith)
  have h2p_ge1 : 1 ≤ 2 / p := (one_le_div hp_pos).2 hp2
  have hα_lo : 1 / 2 ≤ α := by dsimp only [α]; linarith
  have hα_hi : α ≤ 1 := by dsimp only [α]; linarith
  have hα_pos : 0 < α := by linarith
  have hp_eq : 2 / (3 - 2 * α) = p := by
    dsimp only [α]
    field_simp [hp_pos.ne']
    ring
  have hexp_eq : -1 - 2 * α = -4 + 2 / p := by
    dsimp only [α]
    ring
  have hweak' : ∀ u : Finset (Fin s), u.Nonempty →
      MixedWeakDeriv.HasWeakMixedDerivOn volume
        ⟨BoxIntegral.Box.Ioo (unitBox s), (unitBox s).isOpen_Ioo⟩ f (g u) u := by
    rw [unitBox_Ioo_opens_eq s]
    exact hweak
  have hg' : ∀ u : Finset (Fin s), u.Nonempty →
      MemLp (g u) (ENNReal.ofReal (2 / (3 - 2 * α)))
        ((volume : Measure (Fin s → ℝ)).restrict (unitCube s)) := by
    rw [hp_eq]
    exact hg
  obtain ⟨hhk_fin, hhk_le⟩ := hardyKrauseVitaliVarSq_le_sum_eLpNorm hα_lo hα_hi hf hweak' hg'
  rw [hp_eq] at hhk_le
  have hvar :=
    variance_scrambledQMC_le_hardyKrauseVitaliVarSq_log hb hnet hm hα_pos hα_hi hf hhk_fin
  rw [hexp_eq] at hvar
  refine hvar.trans ?_
  have hlog_nn : 0 ≤ Real.log (b ^ m : ℝ) := by
    rw [Real.log_pow]
    exact mul_nonneg (Nat.cast_nonneg m) (Real.log_nonneg (by exact_mod_cast hb.le))
  have hrhs_nn : 0 ≤ (b ^ m : ℝ) ^ (-4 + 2 / p) * (Real.log (b ^ m : ℝ)) ^ (s - 1) :=
    mul_nonneg (Real.rpow_nonneg (pow_nonneg (Nat.cast_nonneg b) m) _) (pow_nonneg hlog_nn _)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hhk_le (scrambledNetLogConst_nonneg hb hα_pos s t)) hrhs_nn

/-- Pure full-derivative `∂^{1:s} f = g ∈ L^p([0, 1]^s)` variance convergence rate (`1 ≤ p ≤ 2`)
when all proper nonempty coordinate marginals have zero generalized Vitali variation. -/
theorem variance_scrambledQMC_rate_of_memLp_proper_zero_log {b t m s : ℕ} (hb : 1 < b)
    {P : Fin (b ^ m) → Fin s → ℝ} (hnet : IsTMSNet b t m s P) (hm : 1 ≤ m) {p : ℝ}
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) {f g : (Fin s → ℝ) → ℝ} (hf : ContinuousOn f (unitCube s))
    (hweak : MixedWeakDeriv.HasWeakMixedDerivOn volume
      ⟨MixedWeakDeriv.openBoxPi 0 1, MixedWeakDeriv.isOpen_openBoxPi 0 1⟩ f g Finset.univ)
    (hg : MemLp g (ENNReal.ofReal p) ((volume : Measure (Fin s → ℝ)).restrict (unitCube s)))
    (hproper : ∀ u : Finset (Fin s), u.Nonempty → u ≠ Finset.univ →
      generalizedVitaliVar ((3 - 2 / p) / 2) (unitCubeMarginal u f) = 0) :
    Var[scrambledQMC b m s P f; owenMeasure b s] ≤
      scrambledNetLogConst ((3 - 2 / p) / 2) b s t *
        (eLpNorm g (ENNReal.ofReal p)
          ((volume : Measure (Fin s → ℝ)).restrict (unitCube s))).toReal ^ 2 *
        ((b ^ m : ℝ) ^ (-4 + 2 / p) * (Real.log (b ^ m : ℝ)) ^ (s - 1)) := by
  let α : ℝ := (3 - 2 / p) / 2
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have h2p_le2 : 2 / p ≤ 2 := (div_le_iff₀ hp_pos).2 (by linarith)
  have h2p_ge1 : 1 ≤ 2 / p := (one_le_div hp_pos).2 hp2
  have hα_lo : 1 / 2 ≤ α := by dsimp only [α]; linarith
  have hα_hi : α ≤ 1 := by dsimp only [α]; linarith
  have hα_pos : 0 < α := by linarith
  have hp_eq : 2 / (3 - 2 * α) = p := by
    dsimp only [α]
    field_simp [hp_pos.ne']
    ring
  have hexp_eq : -1 - 2 * α = -4 + 2 / p := by
    dsimp only [α]
    ring
  have hweak' : MixedWeakDeriv.HasWeakMixedDerivOn volume
      ⟨BoxIntegral.Box.Ioo (unitBox s), (unitBox s).isOpen_Ioo⟩ f g Finset.univ := by
    rwa [unitBox_Ioo_opens_eq s]
  have hg' : MemLp g (ENNReal.ofReal (2 / (3 - 2 * α)))
      ((volume : Measure (Fin s → ℝ)).restrict (unitCube s)) := by
    rwa [hp_eq]
  have hfin : generalizedVitaliVar α f ≠ ∞ :=
    (generalizedVitaliVar_lt_top_of_memLp hα_lo hα_hi hf hweak' hg').ne
  have hv_le : generalizedVitaliVarReal α f ≤
      (eLpNorm g (ENNReal.ofReal p)
        ((volume : Measure (Fin s → ℝ)).restrict (unitCube s))).toReal := by
    simpa only [hp_eq] using generalizedVitaliVarReal_le_toReal_eLpNorm hα_lo hα_hi hf hweak' hg'
  have hv_sq : generalizedVitaliVarReal α f ^ 2 ≤
      (eLpNorm g (ENNReal.ofReal p)
        ((volume : Measure (Fin s → ℝ)).restrict (unitCube s))).toReal ^ 2 :=
    pow_le_pow_left₀ (generalizedVitaliVarReal_nonneg α f) hv_le 2
  have hvar := variance_scrambledQMC_le_generalizedVitaliVarReal_sq_log hb hnet hm hα_pos hα_hi hf
    hfin hproper
  rw [hexp_eq] at hvar
  refine hvar.trans ?_
  have hlog_nn : 0 ≤ Real.log (b ^ m : ℝ) := by
    rw [Real.log_pow]
    exact mul_nonneg (Nat.cast_nonneg m) (Real.log_nonneg (by exact_mod_cast hb.le))
  have hrhs_nn : 0 ≤ (b ^ m : ℝ) ^ (-4 + 2 / p) * (Real.log (b ^ m : ℝ)) ^ (s - 1) :=
    mul_nonneg (Real.rpow_nonneg (pow_nonneg (Nat.cast_nonneg b) m) _) (pow_nonneg hlog_nn _)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hv_sq (scrambledNetLogConst_nonneg hb hα_pos s t)) hrhs_nn

/-- One-dimensional (`s = 1`) weak-derivative `L^p` scrambled `(t, m, 1)`-net variance rate
(`1 ≤ p ≤ 2`, `O(N^{-4 + 2/p})` with no logarithmic factor or marginal side conditions). -/
theorem variance_scrambledQMC_rate_oneDim_of_memLp_log {b t m : ℕ} (hb : 1 < b)
    {P : Fin (b ^ m) → Fin 1 → ℝ} (hnet : IsTMSNet b t m 1 P) (hm : 1 ≤ m) {p : ℝ}
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) {f g : (Fin 1 → ℝ) → ℝ} (hf : ContinuousOn f (unitCube 1))
    (hweak : MixedWeakDeriv.HasWeakMixedDerivOn volume
      ⟨MixedWeakDeriv.openBoxPi 0 1, MixedWeakDeriv.isOpen_openBoxPi 0 1⟩ f g Finset.univ)
    (hg : MemLp g (ENNReal.ofReal p) ((volume : Measure (Fin 1 → ℝ)).restrict (unitCube 1))) :
    Var[scrambledQMC b m 1 P f; owenMeasure b 1] ≤
      scrambledNetLogConst ((3 - 2 / p) / 2) b 1 t *
        (eLpNorm g (ENNReal.ofReal p)
          ((volume : Measure (Fin 1 → ℝ)).restrict (unitCube 1))).toReal ^ 2 *
        (b ^ m : ℝ) ^ (-4 + 2 / p) := by
  have hproper : ∀ u : Finset (Fin 1), u.Nonempty → u ≠ Finset.univ →
      generalizedVitaliVar ((3 - 2 / p) / 2) (unitCubeMarginal u f) = 0 := by
    intro u ⟨i, hi⟩ huniv
    refine (huniv ?_).elim
    ext j
    simp [Fin.eq_zero j, ← Fin.eq_zero i, hi]
  simpa using variance_scrambledQMC_rate_of_memLp_proper_zero_log hb hnet hm hp1 hp2 hf hweak hg
    hproper

/-! ### Non-vacuous `kink2D` rate and smooth marginal sharpness witness on `hammersley2D` -/

/-- Non-vacuous convergence rate on the non-smooth kinked test function `MixedWeakDeriv.kink2D`
and the base-`b` Hammersley `(0, m, 2)`-net (`1 < b`, `1 ≤ m`, `1 ≤ p ≤ 2`). -/
theorem variance_scrambledQMC_kink2D_rate {b m : ℕ} (hb : 1 < b) (hm : 1 ≤ m) {p : ℝ}
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    Var[scrambledQMC b m 2 (hammersley2D b m) MixedWeakDeriv.kink2D; owenMeasure b 2] ≤
      3 * scrambledNetLogConst ((3 - 2 / p) / 2) b 2 0 *
        ((b ^ m : ℝ) ^ (-4 + 2 / p) * Real.log (b ^ m : ℝ)) := by
  have hnet : IsTMSNet b 0 m 2 (hammersley2D b m) := isTMSNet_hammersley2D hb m
  have hk_cont : ContinuousOn MixedWeakDeriv.kink2D (unitCube 2) := by
    rw [show MixedWeakDeriv.kink2D = fun x : Fin 2 → ℝ ↦ |x 0 - 1 / 4| * |x 1 - 1 / 4| from
      funext fun x ↦ by simp [MixedWeakDeriv.kink2D_def, MixedWeakDeriv.kink1D_def]]
    exact Continuous.continuousOn (by fun_prop)
  let g : Finset (Fin 2) → (Fin 2 → ℝ) → ℝ := fun u x ↦
    ∏ j : Fin 2, if j ∈ u then MixedWeakDeriv.kinkDeriv1D (x j) else MixedWeakDeriv.kink1D (x j)
  have hweak : ∀ u : Finset (Fin 2), u.Nonempty →
      MixedWeakDeriv.HasWeakMixedDerivOn volume
        ⟨MixedWeakDeriv.openBoxPi 0 1, MixedWeakDeriv.isOpen_openBoxPi 0 1⟩
        MixedWeakDeriv.kink2D (g u) u := by
    intro u _
    have hk_loc : LocallyIntegrableOn MixedWeakDeriv.kink1D (Set.Ioo 0 1) volume := by
      rw [funext MixedWeakDeriv.kink1D_def]
      exact (Continuous.continuousOn (by fun_prop)).locallyIntegrableOn measurableSet_Ioo
    have hprod := MixedWeakDeriv.hasWeakMixedDerivOn_pi_prod (a := (0 : Fin 2 → ℝ)) (b := 1)
      (u := fun _ ↦ MixedWeakDeriv.kink1D) (u' := fun _ ↦ MixedWeakDeriv.kinkDeriv1D) (S := u)
      (fun _ ↦ by simpa using hk_loc)
      (fun _ _ ↦ by simpa using MixedWeakDeriv.hasWeakLineDerivOn_kink1D)
    exact hprod.congr_ae (Filter.Eventually.of_forall fun x ↦ by
      simp [MixedWeakDeriv.kink2D_def, Fin.prod_univ_two])
  have hprob : IsProbabilityMeasure ((volume : Measure (Fin 2 → ℝ)).restrict (unitCube 2)) :=
    unitCube_isProbabilityMeasure_vr 2
  have hm_cube : MeasurableSet (unitCube 2) := by
    rw [unitCube_def]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hg_bdd : ∀ u : Finset (Fin 2),
      AEStronglyMeasurable (g u) ((volume : Measure (Fin 2 → ℝ)).restrict (unitCube 2)) ∧
        ∀ᵐ x ∂((volume : Measure (Fin 2 → ℝ)).restrict (unitCube 2)), ‖g u x‖ ≤ 1 := by
    intro u
    have hm1D : Measurable MixedWeakDeriv.kinkDeriv1D := by
      rw [funext MixedWeakDeriv.kinkDeriv1D_def]
      exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
        measurable_const measurable_const
    have hk1D : Measurable MixedWeakDeriv.kink1D := by
      rw [funext MixedWeakDeriv.kink1D_def]; fun_prop
    refine ⟨(Finset.measurable_prod Finset.univ fun j _ ↦ by
      split_ifs <;> [exact hm1D.comp (measurable_pi_apply j);
        exact hk1D.comp (measurable_pi_apply j)]).aestronglyMeasurable,
      ae_restrict_of_forall_mem hm_cube fun x hx ↦ ?_⟩
    rw [unitCube_def, Set.mem_pi] at hx
    rw [Real.norm_eq_abs, show g u x = ∏ j : Fin 2,
      if j ∈ u then MixedWeakDeriv.kinkDeriv1D (x j) else MixedWeakDeriv.kink1D (x j) from rfl,
      Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ by
      split_ifs
      · rw [MixedWeakDeriv.kinkDeriv1D_def]; split_ifs <;> norm_num
      · have hj := hx j (Set.mem_univ j)
        rw [MixedWeakDeriv.kink1D_def, abs_abs, abs_le]
        constructor <;> linarith [hj.1, hj.2]
  have hg_mem : ∀ u : Finset (Fin 2), u.Nonempty →
      MemLp (g u) (ENNReal.ofReal p) ((volume : Measure (Fin 2 → ℝ)).restrict (unitCube 2)) :=
    fun u _ ↦ MemLp.of_bound (hg_bdd u).1 1 (hg_bdd u).2
  have hsum_le : (∑ u ∈ (Finset.univ : Finset (Finset (Fin 2))).filter Finset.Nonempty,
      (eLpNorm (g u) (ENNReal.ofReal p)
        ((volume : Measure (Fin 2 → ℝ)).restrict (unitCube 2))).toReal ^ 2) ≤ 3 := by
    have hcard : ((Finset.univ : Finset (Finset (Fin 2))).filter Finset.Nonempty).card = 3 := by
      decide
    calc (∑ u ∈ (Finset.univ : Finset (Finset (Fin 2))).filter Finset.Nonempty,
            (eLpNorm (g u) (ENNReal.ofReal p)
              ((volume : Measure (Fin 2 → ℝ)).restrict (unitCube 2))).toReal ^ 2)
        ≤ ∑ _u ∈ (Finset.univ : Finset (Finset (Fin 2))).filter Finset.Nonempty, (1 : ℝ) := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          have hle1 : eLpNorm (g u) (ENNReal.ofReal p)
              ((volume : Measure (Fin 2 → ℝ)).restrict (unitCube 2)) ≤ 1 := by
            refine (eLpNorm_le_of_ae_bound (hg_bdd u).1 (hg_bdd u).2).trans ?_
            rw [Measure.restrict_apply_univ]
            have hvol1 : (volume : Measure (Fin 2 → ℝ)) (unitCube 2) = 1 := by
              rw [unitCube_def, volume_pi_pi]; simp
            rw [hvol1]
            simp
          have hto1 : (eLpNorm (g u) (ENNReal.ofReal p)
              ((volume : Measure (Fin 2 → ℝ)).restrict (unitCube 2))).toReal ≤ 1 :=
            ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle1)
          nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (g u) (ENNReal.ofReal p)
            ((volume : Measure (Fin 2 → ℝ)).restrict (unitCube 2)))]
      _ = 3 := by rw [Finset.sum_const, hcard]; norm_num
  have hmain := variance_scrambledQMC_rate_of_memLp_log hb hnet hm hp1 hp2 hk_cont hweak hg_mem
  rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one] at hmain
  have hα_pos : 0 < (3 - 2 / p) / 2 := by
    have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp1
    have : 2 / p ≤ 2 := (div_le_iff₀ hp_pos).2 (by linarith)
    linarith
  have hlog_nn : 0 ≤ Real.log (b ^ m : ℝ) := by
    rw [Real.log_pow]
    exact mul_nonneg (Nat.cast_nonneg m) (Real.log_nonneg (by exact_mod_cast hb.le))
  have hrhs_nn : 0 ≤ (b ^ m : ℝ) ^ (-4 + 2 / p) * Real.log (b ^ m : ℝ) :=
    mul_nonneg (Real.rpow_nonneg (pow_nonneg (Nat.cast_nonneg b) m) _) hlog_nn
  refine hmain.trans ?_
  calc scrambledNetLogConst ((3 - 2 / p) / 2) b 2 0 *
          (∑ u ∈ (Finset.univ : Finset (Finset (Fin 2))).filter Finset.Nonempty,
            (eLpNorm (g u) (ENNReal.ofReal p)
              ((volume : Measure (Fin 2 → ℝ)).restrict (unitCube 2))).toReal ^ 2) *
          ((b ^ m : ℝ) ^ (-4 + 2 / p) * Real.log (b ^ m : ℝ))
      ≤ scrambledNetLogConst ((3 - 2 / p) / 2) b 2 0 * 3 *
          ((b ^ m : ℝ) ^ (-4 + 2 / p) * Real.log (b ^ m : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsum_le (scrambledNetLogConst_nonneg hb hα_pos 2 0))
          hrhs_nn
    _ = 3 * scrambledNetLogConst ((3 - 2 / p) / 2) b 2 0 *
          ((b ^ m : ℝ) ^ (-4 + 2 / p) * Real.log (b ^ m : ℝ)) := by ring

private lemma digitLen_two_pow (m : ℕ) : digitLen 2 (2 ^ m) = m + 1 := by
  rw [digitLen_def]
  simp [Nat.log_pow (by decide : 1 < 2) m]

private lemma digit_two_pow (m j : ℕ) : digit 2 (2 ^ m) j = if j = m then 1 else 0 := by
  rw [digit_def]
  split_ifs with hjm
  · subst hjm
    rw [Nat.div_self (pow_pos (by decide : 0 < 2) _)]
  · rcases lt_trichotomy j m with hlt | heq | hgt
    · have hsub : 2 ^ m = 2 ^ (m - j - 1) * 2 * 2 ^ j := by
        rw [← pow_succ, ← pow_add, show m - j - 1 + 1 + j = m by omega]
      rw [hsub, Nat.mul_div_cancel _ (pow_pos (by decide : 0 < 2) j), Nat.mul_mod_left]
    · exact (hjm heq).elim
    · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hgt), Nat.zero_mod]

private lemma walsh_two_pow_shift (m c : ℕ) (r : Fin 2) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    walsh 2 (2 ^ m) (((c * 2 + r.1 : ℕ) + t) / (2 : ℝ) ^ (m + 1)) = (-1 : ℂ) ^ r.1 := by
  have hb : 1 < 2 := by decide
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
  let a : ℕ := c * 2 + r.1
  have hx1 : (a : ℝ) / (2 : ℝ) ^ (m + 1) ≤ ((a : ℝ) + t) / (2 : ℝ) ^ (m + 1) :=
    div_le_div_of_nonneg_right (by linarith) hpow_pos.le
  have hx2 : ((a : ℝ) + t) / (2 : ℝ) ^ (m + 1) < ((a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) := by
    push_cast
    exact div_lt_div_of_pos_right (by linarith) hpow_pos
  have hrd : realDigit 2 (((a : ℝ) + t) / (2 : ℝ) ^ (m + 1)) m = r.1 := by
    rw [realDigit_of_mem_cell hb (Nat.lt_succ_self m) hx1 hx2,
      show m + 1 - 1 - m = 0 by omega, digit_def, pow_zero, Nat.div_one]
    dsimp only [a]
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.isLt]
  have hroot : walshRoot 2 = (-1 : ℂ) := by
    rw [walshRoot_def]
    have hexp : 2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ) = Real.pi * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.exp_pi_mul_I]
  rw [walsh_def, digitLen_two_pow, hroot]
  have hprod : (∏ j ∈ Finset.range (m + 1),
      (-1 : ℂ) ^ (digit 2 (2 ^ m) j * realDigit 2 (((a : ℝ) + t) / (2 : ℝ) ^ (m + 1)) j)) =
      (-1 : ℂ) ^ (digit 2 (2 ^ m) m * realDigit 2 (((a : ℝ) + t) / (2 : ℝ) ^ (m + 1)) m) := by
    refine Finset.prod_eq_single_of_mem m (Finset.mem_range.2 (Nat.lt_succ_self m)) fun j _ hne ↦ ?_
    simp [digit_two_pow m j, hne]
  have hd1 : digit 2 (2 ^ m) m = 1 := by simp [digit_two_pow]
  rw [show (((c * 2 + r.1 : ℕ) : ℝ) + t) = (a : ℝ) + t from rfl, hprod, hd1, one_mul, hrd]

private lemma walshCoeffMulti_coord0_two_pow (m : ℕ) :
    walshCoeffMulti 2 ![2 ^ m, 0] (fun x : Fin 2 → ℝ ↦ x 0) =
      (-((2 : ℝ) ^ (m + 2))⁻¹ : ℂ) := by
  let f : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0
  have hf_int : IntegrableOn f (unitCube 2) volume := by
    have hc : IsCompact (unitCube 2) := by
      rw [unitCube_def]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc
    exact (continuous_apply 0).continuousOn.integrableOn_compact hc
  let u : Finset (Fin 2) := {0}
  have hk_out : ∀ j ∉ u, (![2 ^ m, 0] : Fin 2 → ℕ) j = 0 := by
    intro j hj
    fin_cases j
    · exact (hj (Finset.mem_singleton_self 0)).elim
    · rfl
  rw [walshCoeffMulti_eq_walshCoeffMulti_unitCubeMarginal u hk_out hf_int]
  have hu_card : u.card = 1 := rfl
  have : Subsingleton (Fin u.card) := hu_card ▸ inferInstance
  have hmarg : ∀ y : Fin u.card → ℝ, unitCubeMarginal u f y = y ⟨0, by simp [u]⟩ := fun y ↦ by
    rw [unitCubeMarginal_def]
    have h0 : coordSplitEquiv u (Sum.inl ⟨0, by simp [u]⟩) = 0 :=
      Finset.mem_singleton.1 (coordSplitEquiv_inl_mem u ⟨0, by simp [u]⟩)
    have hval : ∀ z : Fin uᶜ.card → ℝ, f (mergeCoords u y z) = y ⟨0, by simp [u]⟩ := fun z ↦ by
      dsimp only [f]
      rw [← h0, mergeCoords_inl]
    simp_rw [hval, setIntegral_const, smul_eq_mul, measureReal_def]
    have hvol : (volume : Measure (Fin uᶜ.card → ℝ)) (unitCube uᶜ.card) = 1 := by
      rw [unitCube_def, volume_pi_pi]; simp
    rw [hvol, ENNReal.toReal_one, one_mul]
  have hmode : (fun i : Fin u.card ↦ (![2 ^ m, 0] : Fin 2 → ℕ) (coordSplitEquiv u (Sum.inl i))) =
      fun _ ↦ 2 ^ m := by
    ext ⟨i, hi⟩
    have hi0 : i = 0 := by simp [u] at hi; omega
    subst hi0
    have h0 : coordSplitEquiv u (Sum.inl ⟨0, hi⟩) = 0 :=
      Finset.mem_singleton.1 (coordSplitEquiv_inl_mem u ⟨0, hi⟩)
    rw [h0]
    rfl
  rw [walshCoeffMulti_def, hmode]
  let g : (Fin u.card → ℝ) → ℂ := fun y ↦
    (unitCubeMarginal u f y : ℂ) * star (walshMulti 2 (fun _ ↦ 2 ^ m) y)
  have hg_int : IntegrableOn g (unitCube u.card) volume := by
    have hc : IsCompact (unitCube u.card) := by
      rw [unitCube_def]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hmeas : AEStronglyMeasurable g ((volume : Measure (Fin u.card → ℝ)).restrict
        (unitCube u.card)) := by
      refine ((Complex.continuous_ofReal.measurable.comp ?_).mul
        (continuous_star.measurable.comp (measurable_walshMulti 2 _))).aestronglyMeasurable
      have : unitCubeMarginal u f = fun y ↦ y ⟨0, by simp [u]⟩ := funext hmarg
      rw [this]; exact measurable_pi_apply _
    refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (by
      rw [unitCube_def, volume_pi_pi]; simp)) hmeas
      (ae_restrict_of_forall_mem hc.measurableSet fun y hy ↦ ?_)
    dsimp only [g]
    rw [hmarg y, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star, norm_walshMulti, mul_one]
    rw [unitCube_def, Set.mem_pi] at hy
    have hy0 := hy ⟨0, by simp [u]⟩ (Set.mem_univ _)
    rw [abs_of_nonneg hy0.1]
    exact hy0.2
  have hpart := integral_unitCube_eq_sum_bAdicShift (d := u.card) (by decide : 0 < 2)
    (ℓ := fun _ ↦ m + 1) (fun _ ↦ Nat.succ_pos m) hg_int
  change ∫ x in unitCube u.card, g x = _
  rw [hpart]
  have hsum_r : ∀ c ∈ Fintype.piFinset (fun _ : Fin u.card ↦ Finset.range (2 ^ m)),
      (∑ r : Fin u.card → Fin 2,
        ∫ y in unitCube u.card, g (bAdicShiftPoint 2 (fun _ ↦ m + 1) c (fun j ↦ (r j).1) y)) =
      (-((2 : ℝ) ^ (m + 1))⁻¹ : ℂ) := by
    intro c _
    have hho : (halfOpenUnitCube u.card : Set (Fin u.card → ℝ)) =ᵐ[volume] unitCube u.card := by
      have hsub : halfOpenUnitCube u.card ⊆ unitCube u.card := fun y hy ↦ by
        rw [halfOpenUnitCube_def, Set.mem_pi] at hy
        rw [unitCube_def, Set.mem_pi]
        intro j _; exact Set.Ico_subset_Icc_self (hy j (Set.mem_univ j))
      have hnull : (volume : Measure (Fin u.card → ℝ))
          (unitCube u.card \ halfOpenUnitCube u.card) = 0 := by
        have hdiff : unitCube u.card \ halfOpenUnitCube u.card ⊆
            Set.pi Set.univ (fun _ : Fin u.card ↦ ({1} : Set ℝ)) := fun y ⟨h1, h2⟩ ↦ by
          rw [unitCube_def, Set.mem_pi] at h1
          rw [halfOpenUnitCube_def, Set.mem_pi] at h2
          push Not at h2
          rcases h2 with ⟨j, _, hj⟩
          intro i _
          have hi : i = j := Subsingleton.elim i j
          subst hi
          have hic := h1 i (Set.mem_univ i)
          simp only [Set.mem_singleton_iff]
          linarith [hic.2, show ¬ y i < 1 from fun hlt ↦ hj ⟨hic.1, hlt⟩]
        refine measure_mono_null hdiff ?_
        rw [volume_pi_pi]
        exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, by simp [u]⟩) (by simp)
      rw [ae_eq_set, Set.sdiff_eq_empty.2 hsub, measure_empty]
      exact ⟨rfl, hnull⟩
    let i₀ : Fin u.card := ⟨0, by simp [u]⟩
    have hr_int : ∀ r : Fin u.card → Fin 2,
        IntegrableOn (fun y ↦ g (bAdicShiftPoint 2 (fun _ ↦ m + 1) c (fun j ↦ (r j).1) y))
          (halfOpenUnitCube u.card) volume := fun r ↦ by
      have hmeas : AEStronglyMeasurable
          (fun y ↦ g (bAdicShiftPoint 2 (fun _ ↦ m + 1) c (fun j ↦ (r j).1) y))
          ((volume : Measure (Fin u.card → ℝ)).restrict (halfOpenUnitCube u.card)) := by
        refine ((Complex.continuous_ofReal.measurable.comp ?_).mul
          (continuous_star.measurable.comp
            ((measurable_walshMulti 2 _).comp ?_))).aestronglyMeasurable
        · have : (fun y ↦ unitCubeMarginal u f
              (bAdicShiftPoint 2 (fun _ ↦ m + 1) c (fun j ↦ (r j).1) y)) =
              fun y ↦ bAdicShiftPoint 2 (fun _ ↦ m + 1) c (fun j ↦ (r j).1) y i₀ :=
            funext fun y ↦ hmarg _
          rw [this]
          simp only [bAdicShiftPoint_def]
          exact (measurable_const.add (measurable_pi_apply i₀)).div_const _
        · exact measurable_pi_iff.2 fun j ↦ by
            simp only [bAdicShiftPoint_def]
            exact (measurable_const.add (measurable_pi_apply j)).div_const _
      refine Integrable.mono' (integrableOn_const (C := ((c i₀ * 2 + (r i₀).1 + 1 : ℕ) : ℝ)) (by
        rw [halfOpenUnitCube_def, volume_pi_pi]; simp)) hmeas
        (ae_restrict_of_forall_mem (by
          rw [halfOpenUnitCube_def]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico)
          fun y hy ↦ ?_)
      dsimp only [g]
      rw [hmarg _, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star, norm_walshMulti,
        mul_one, bAdicShiftPoint_def]
      change |(((c i₀ : ℝ) * (2 : ℕ) + (r i₀).1) + y i₀) / ((2 : ℕ) : ℝ) ^ (m + 1)| ≤ _
      rw [halfOpenUnitCube_def, Set.mem_pi] at hy
      have hy0 := hy i₀ (Set.mem_univ i₀)
      have hpos_p : (1 : ℝ) ≤ ((2 : ℕ) : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
      have hnum_nn : 0 ≤ ((c i₀ : ℝ) * (2 : ℕ) + (r i₀).1) + y i₀ :=
        add_nonneg (by positivity) hy0.1
      have hdiv_nn : 0 ≤ (((c i₀ : ℝ) * (2 : ℕ) + (r i₀).1) + y i₀) / ((2 : ℕ) : ℝ) ^ (m + 1) :=
        div_nonneg hnum_nn (by positivity)
      rw [abs_of_nonneg hdiv_nn]
      refine (div_le_self hnum_nn hpos_p).trans ?_
      push_cast; linarith [hy0.2]
    have hcongr_ho : (∑ r : Fin u.card → Fin 2,
          ∫ y in unitCube u.card, g (bAdicShiftPoint 2 (fun _ ↦ m + 1) c (fun j ↦ (r j).1) y)) =
        ∫ y in halfOpenUnitCube u.card, ∑ r : Fin u.card → Fin 2,
          g (bAdicShiftPoint 2 (fun _ ↦ m + 1) c (fun j ↦ (r j).1) y) := by
      rw [Finset.sum_congr rfl fun r _ ↦ (setIntegral_congr_set hho).symm,
        ← integral_finsetSum _ fun r _ ↦ hr_int r]
    rw [hcongr_ho]
    have hpt : ∀ y ∈ halfOpenUnitCube u.card,
        (∑ r : Fin u.card → Fin 2,
          g (bAdicShiftPoint 2 (fun _ ↦ m + 1) c (fun j ↦ (r j).1) y)) =
        (-((2 : ℝ) ^ (m + 1))⁻¹ : ℂ) := by
      intro y hy
      rw [halfOpenUnitCube_def, Set.mem_pi] at hy
      have hy0 := hy i₀ (Set.mem_univ i₀)
      let e : Fin 2 ≃ (Fin u.card → Fin 2) :=
        { toFun := fun a _ ↦ a
          invFun := fun r ↦ r i₀
          left_inv := fun _ ↦ rfl
          right_inv := fun r ↦ funext fun j ↦ congrArg r (Subsingleton.elim i₀ j) }
      rw [← e.sum_comp]
      have hterm_a : ∀ a : Fin 2,
          g (bAdicShiftPoint 2 (fun _ ↦ m + 1) c (fun j ↦ (e a j).1) y) =
            ((((c i₀ * 2 + a.1 : ℕ) + y i₀) / (2 : ℝ) ^ (m + 1) : ℝ) : ℂ) * (-1 : ℂ) ^ a.1 := by
        intro a
        have he : (fun j : Fin u.card ↦ (e a j).1) = fun _ ↦ a.1 := rfl
        rw [he]
        dsimp only [g]
        rw [hmarg _]
        have hw : walshMulti 2 (fun _ ↦ 2 ^ m)
            (bAdicShiftPoint 2 (fun _ ↦ m + 1) c (fun _ ↦ a.1) y) = (-1 : ℂ) ^ a.1 := by
          rw [walshMulti_def, Finset.prod_eq_single_of_mem i₀ (Finset.mem_univ i₀)
            (fun j _ hne ↦ (hne (Subsingleton.elim j i₀)).elim), bAdicShiftPoint_def]
          simpa using walsh_two_pow_shift m (c i₀) a hy0.1 hy0.2
        rw [hw, bAdicShiftPoint_def]
        have hstar : star ((-1 : ℂ) ^ a.1) = (-1 : ℂ) ^ a.1 := by simp
        rw [hstar]
        push_cast; rfl
      rw [Fin.sum_univ_two, hterm_a 0, hterm_a 1]
      simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one, add_zero]
      push_cast; ring
    rw [setIntegral_congr_fun (by
        rw [halfOpenUnitCube_def]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico) hpt,
      setIntegral_const, Complex.real_smul, measureReal_def]
    have hvol_ho : (volume : Measure (Fin u.card → ℝ)) (halfOpenUnitCube u.card) = 1 := by
      rw [halfOpenUnitCube_def, volume_pi_pi]; simp
    rw [hvol_ho, ENNReal.toReal_one]
    simp
  have hcard_c : (Fintype.piFinset (fun _ : Fin u.card ↦ Finset.range (2 ^ m))).card = 2 ^ m := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ,
      Fintype.card_fin, hu_card, pow_one]
  have hsum_l : (∑ _j : Fin u.card, (m + 1)) = m + 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hu_card, one_smul]
  have hrange : (fun _ : Fin u.card ↦ Finset.range (2 ^ (m + 1 - 1))) =
      fun _ ↦ Finset.range (2 ^ m) := by simp
  rw [hsum_l, hrange, Finset.sum_congr rfl hsum_r, Finset.sum_const, hcard_c, nsmul_eq_mul,
    Complex.real_smul]
  have h2ne : (2 : ℂ) ≠ 0 := two_ne_zero
  push_cast
  rw [pow_succ (2 : ℂ) (m + 1), pow_succ (2 : ℂ) m]
  field_simp [pow_ne_zero m h2ne]

/-- **Smooth marginal sharpness and `N^{-3}` optimality witness**: on `[0, 1]^2`, the smooth
coordinate projection `f(x_0, x_1) = x_0` has identically vanishing full mixed weak derivative
`∂^{1:2} f = 0` and zero full generalized Vitali variation `V_α(f) = 0` for every `α ∈ ℝ`, yet on
the base-`2` Hammersley `(0, m, 2)`-net (`N = 2 ^ m`) its Owen-scrambled variance satisfies
`Var[I_N(f)] ≥ (1 / 16) * N^{-3} > 0` for all `m : ℕ`. -/
theorem variance_scrambledQMC_hammersley2D_coord0_sharpness (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 2 → ℝ ↦ x 0) ∧
      MixedWeakDeriv.HasWeakMixedDerivOn volume
        ⟨MixedWeakDeriv.openBoxPi 0 1, MixedWeakDeriv.isOpen_openBoxPi 0 1⟩
        (fun x : Fin 2 → ℝ ↦ x 0) 0 Finset.univ ∧
      (∀ α : ℝ, generalizedVitaliVar α (fun x : Fin 2 → ℝ ↦ x 0) = 0) ∧
      (1 / 16 : ℝ) * ((2 ^ m : ℝ) ^ 3)⁻¹ ≤
        Var[scrambledQMC 2 m 2 (hammersley2D 2 m) (fun x : Fin 2 → ℝ ↦ x 0); owenMeasure 2 2] := by
  let f : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0
  let Ω : TopologicalSpace.Opens (Fin 2 → ℝ) :=
    ⟨MixedWeakDeriv.openBoxPi 0 1, MixedWeakDeriv.isOpen_openBoxPi 0 1⟩
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) f := by fun_prop
  have hweak : MixedWeakDeriv.HasWeakMixedDerivOn volume Ω f 0 Finset.univ := by
    have hf_loc : LocallyIntegrableOn f Ω volume :=
      (continuous_apply 0).continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet
    have h0_loc : LocallyIntegrableOn (0 : (Fin 2 → ℝ) → ℝ) Ω volume :=
      (continuousOn_const).locallyIntegrableOn Ω.isOpen.measurableSet
    let e₁ : Fin 2 → ℝ := Pi.single 1 1
    have hline1 : TauCeti.HasWeakLineDerivOn volume Ω f 0 e₁ := by
      refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt hf_loc h0_loc fun x _ ↦ ?_
      change HasDerivAt (fun t : ℝ ↦ (x + t • e₁) 0) 0 0
      have hconst : (fun t : ℝ ↦ (x + t • e₁) 0) = fun _ ↦ x 0 := by
        ext t; simp [e₁]
      rw [hconst]
      exact hasDerivAt_const 0 (x 0)
    have hsing1 : MixedWeakDeriv.HasWeakMixedDerivOn volume Ω f 0 ({1} : Finset (Fin 2)) :=
      (MixedWeakDeriv.hasWeakMixedDerivOn_singleton_iff (1 : Fin 2)).2 hline1
    have hins := hsing1.insert (j := (0 : Fin 2)) TauCeti.hasWeakLineDerivOn_zero (by decide)
    have huniv : Insert.insert (0 : Fin 2) ({1} : Finset (Fin 2)) = Finset.univ := by decide
    rwa [huniv] at hins
  have hvitali : ∀ α : ℝ, generalizedVitaliVar α f = 0 := fun α ↦
    generalizedVitaliVar_eq_zero_of_independent α (1 : Fin 2) fun x y h ↦ h 0 (by decide)
  have hvar_lb : (1 / 16 : ℝ) * ((2 ^ m : ℝ) ^ 3)⁻¹ ≤
      Var[scrambledQMC 2 m 2 (hammersley2D 2 m) f; owenMeasure 2 2] := by
    have hb : 1 < 2 := by decide
    have hf_L2 : MemLp f 2 ((volume : Measure (Fin 2 → ℝ)).restrict (unitCube 2)) :=
      memLp_two_of_continuousOn_unitCube (continuous_apply 0).continuousOn
    have hsum := hasSum_variance_scrambledQMC hb (hammersley2D 2 m) hf_L2
    let ℓ₀ : Fin 2 → ℕ := ![m + 1, 0]
    have hℓ₀_ne : ℓ₀ ≠ 0 := fun h ↦ by
      have h0 := congrFun h 0
      simp [ℓ₀] at h0
    have hterm_le : owenGainCoeff 2 m 2 (hammersley2D 2 m) ℓ₀ * walshShellEnergy 2 ℓ₀ f ≤
        Var[scrambledQMC 2 m 2 (hammersley2D 2 m) f; owenMeasure 2 2] := by
      have hle := le_hasSum hsum ℓ₀ fun ℓ _ ↦ by
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (owenGainCoeff_nonneg hb _ ℓ) (walshShellEnergy_nonneg 2 ℓ f)
      simpa [hℓ₀_ne] using hle
    have hgain : owenGainCoeff 2 m 2 (hammersley2D 2 m) ℓ₀ = ((2 : ℝ) ^ m)⁻¹ :=
      owenGainCoeff_hammersley2D hb
    have hk_mem : (![2 ^ m, 0] : Fin 2 → ℕ) ∈ walshShell 2 ℓ₀ := by
      rw [mem_walshShell hb]
      intro j
      fin_cases j
      · exact digitLen_two_pow m
      · exact digitLen_zero 2
    have hshell_lb : ((2 : ℝ) ^ (m + 2))⁻¹ ^ 2 ≤ walshShellEnergy 2 ℓ₀ f := by
      rw [walshShellEnergy_def]
      refine le_trans ?_ (Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖walshCoeffMulti 2 k f‖) hk_mem)
      rw [walshCoeffMulti_coord0_two_pow m, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
    calc (1 / 16 : ℝ) * ((2 ^ m : ℝ) ^ 3)⁻¹
        = ((2 : ℝ) ^ m)⁻¹ * (((2 : ℝ) ^ (m + 2))⁻¹ ^ 2) := by
          have h2m : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
          rw [show m + 2 = m + 1 + 1 by ring, pow_succ (2 : ℝ) (m + 1), pow_succ (2 : ℝ) m]
          field_simp [h2m]
          ring
      _ ≤ owenGainCoeff 2 m 2 (hammersley2D 2 m) ℓ₀ * walshShellEnergy 2 ℓ₀ f := by
          rw [hgain]
          exact mul_le_mul_of_nonneg_left hshell_lb (by positivity)
      _ ≤ Var[scrambledQMC 2 m 2 (hammersley2D 2 m) f; owenMeasure 2 2] := hterm_le
  exact ⟨hsmooth, hweak, hvitali, hvar_lb⟩

/-- Strict positivity of the scrambled variance of `x ↦ x 0` on the base-`2` Hammersley
`(0, m, 2)`-net for every `m : ℕ`. -/
theorem variance_scrambledQMC_hammersley2D_coord0_pos (m : ℕ) :
    0 < Var[scrambledQMC 2 m 2 (hammersley2D 2 m) (fun x : Fin 2 → ℝ ↦ x 0); owenMeasure 2 2] :=
  lt_of_lt_of_le (by positivity) (variance_scrambledQMC_hammersley2D_coord0_sharpness m).2.2.2

end QMC
