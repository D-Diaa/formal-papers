module

public import PaperLib.Probability.RandomMatrixUniversality.GoeOddFredholm
public import PaperLib.Probability.RandomMatrixUniversality.HermiteSineLimit

import PaperLib.Probability.RandomMatrixUniversality.GoeEdgeConvergence.HermiteVolterraEdge
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder

/-!
# GOE Bulk Matrix Kernel Convergence to the GOE Dyson Sine Kernel

This module establishes the bulk asymptotics of the finite-`N` GOE `2 × 2` block kernel
`(S_N, D_N, I_N)` (for both even `N = 2(m+1)` and odd `N = 2m + 1`):
1. Uniform bulk bounds for `TauCeti.hermiteFunction`, its derivative, and `hermiteEps`
   (including the exact odd-parity telescoping bound `|hermiteEps (2m + 1) 0| ≤ C (m+1)^{-1/4}`
   and Hermite-ODE integration by parts).
2. The limiting GOE Dyson sine `2 × 2` matrix kernel `(goeSineS, goeSineD, goeSineI)` and its
   antisymmetry and continuity properties.
3. Locally uniform convergence on compact bulk subsets `u ∈ Icc a₀ b₀ ⊂ (-2, 2)` and
   `s, t ∈ Icc (-R) R` of the rescaled GOE `(S_N, D_N, I_N^{\text{smooth}})` entries.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators Matrix

namespace ProbabilityTheory

/-! ### Part 1: Bulk Hermite-function, ODE, and `hermiteEps` bounds -/

/-- Exact second-derivative Hermite ODE:
`(d/dx) (deriv ψ_n) x = (x^2 - (2 n + 1)) * ψ_n x`. -/
theorem hasDerivAt_deriv_hermiteFunction_eq_ode (n : ℕ) (x : ℝ) :
    HasDerivAt (deriv (TauCeti.hermiteFunction n))
      ((x ^ 2 - (2 * (n : ℝ) + 1)) * TauCeti.hermiteFunction n x) x := by
  have hfun : deriv (TauCeti.hermiteFunction n) = fun t : ℝ ↦
      Real.sqrt ((n : ℝ) / 2) * TauCeti.hermiteFunction (n - 1) t -
        Real.sqrt (((n : ℝ) + 1) / 2) * TauCeti.hermiteFunction (n + 1) t :=
    funext fun t ↦ TauCeti.deriv_hermiteFunction n t
  rw [hfun]
  have hd : HasDerivAt (fun t : ℝ ↦
      Real.sqrt ((n : ℝ) / 2) * TauCeti.hermiteFunction (n - 1) t -
        Real.sqrt (((n : ℝ) + 1) / 2) * TauCeti.hermiteFunction (n + 1) t)
      (Real.sqrt ((n : ℝ) / 2) *
          (Real.sqrt (((n - 1 : ℕ) : ℝ) / 2) * TauCeti.hermiteFunction (n - 1 - 1) x -
            Real.sqrt ((((n - 1 : ℕ) : ℝ) + 1) / 2) * TauCeti.hermiteFunction (n - 1 + 1) x) -
        Real.sqrt (((n : ℝ) + 1) / 2) *
          (Real.sqrt (((n + 1 : ℕ) : ℝ) / 2) * TauCeti.hermiteFunction (n + 1 - 1) x -
            Real.sqrt ((((n + 1 : ℕ) : ℝ) + 1) / 2) *
              TauCeti.hermiteFunction (n + 1 + 1) x)) x :=
    ((TauCeti.hasDerivAt_hermiteFunction (n - 1) x).const_mul _).sub
      ((TauCeti.hasDerivAt_hermiteFunction (n + 1) x).const_mul _)
  refine hd.congr_deriv ?_
  have hmul_n := TauCeti.mul_hermiteFunction n x
  have hmul_succ := TauCeti.mul_hermiteFunction (n + 1) x
  have hmul_pred := TauCeti.mul_hermiteFunction (n - 1) x
  have hx2 : x ^ 2 * TauCeti.hermiteFunction n x =
      x * (Real.sqrt (((n : ℝ) + 1) / 2) * TauCeti.hermiteFunction (n + 1) x +
        Real.sqrt ((n : ℝ) / 2) * TauCeti.hermiteFunction (n - 1) x) := by
    rw [← hmul_n]; ring
  rw [mul_add, mul_left_comm x, hmul_succ, mul_left_comm x, hmul_pred] at hx2
  rcases n with _ | m
  · simp only [Nat.zero_sub, Nat.cast_zero, zero_div, Real.sqrt_zero, zero_mul,
      Nat.zero_add, Nat.cast_one, add_zero, Nat.sub_self] at hx2 ⊢
    have hsq1 : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 / 2 :=
      Real.mul_self_sqrt (by norm_num)
    have hsq01 : Real.sqrt ((0 + 1 : ℝ) / 2) = Real.sqrt (1 / 2) := by
      congr 1; norm_num
    rw [hsq01] at hx2 ⊢
    have hlhs : 0 - Real.sqrt (1 / 2) *
          (Real.sqrt (1 / 2) * TauCeti.hermiteFunction 0 x -
            Real.sqrt ((1 + 1) / 2) * TauCeti.hermiteFunction (1 + 1) x) =
        (x ^ 2 - 2 * (Real.sqrt (1 / 2) * Real.sqrt (1 / 2))) *
          TauCeti.hermiteFunction 0 x := by
      linear_combination -hx2
    rw [hlhs, hsq1]; ring
  · simp only [Nat.add_sub_cancel] at hx2 ⊢
    have hsq1 : Real.sqrt (((m + 1 : ℕ) : ℝ) / 2) * Real.sqrt (((m + 1 : ℕ) : ℝ) / 2) =
        ((m + 1 : ℕ) : ℝ) / 2 := Real.mul_self_sqrt (by positivity)
    have hsq2 : Real.sqrt ((((m + 1 : ℕ) : ℝ) + 1) / 2) *
        Real.sqrt ((((m + 1 : ℕ) : ℝ) + 1) / 2) = (((m + 1 : ℕ) : ℝ) + 1) / 2 :=
      Real.mul_self_sqrt (by positivity)
    have hcast1 : ((((m : ℕ) : ℝ) + 1) / 2) = ((m + 1 : ℕ) : ℝ) / 2 := by push_cast; ring
    have hcast2 : (((m + 1 + 1 : ℕ) : ℝ) / 2) = (((m + 1 : ℕ) : ℝ) + 1) / 2 := by
      push_cast; ring
    rw [hcast1, hcast2] at hx2 ⊢
    have hlhs : Real.sqrt (((m + 1 : ℕ) : ℝ) / 2) *
          (Real.sqrt ((m : ℝ) / 2) * TauCeti.hermiteFunction (m - 1) x -
            Real.sqrt (((m + 1 : ℕ) : ℝ) / 2) * TauCeti.hermiteFunction (m + 1) x) -
          Real.sqrt ((((m + 1 : ℕ) : ℝ) + 1) / 2) *
            (Real.sqrt ((((m + 1 : ℕ) : ℝ) + 1) / 2) * TauCeti.hermiteFunction (m + 1) x -
              Real.sqrt ((((m + 1 + 1 : ℕ) : ℝ) + 1) / 2) *
                TauCeti.hermiteFunction (m + 1 + 1 + 1) x) =
        x ^ 2 * TauCeti.hermiteFunction (m + 1) x -
          2 * (Real.sqrt (((m + 1 : ℕ) : ℝ) / 2) * Real.sqrt (((m + 1 : ℕ) : ℝ) / 2) +
            Real.sqrt ((((m + 1 : ℕ) : ℝ) + 1) / 2) *
              Real.sqrt ((((m + 1 : ℕ) : ℝ) + 1) / 2)) *
            TauCeti.hermiteFunction (m + 1) x := by
      linear_combination -hx2
    rw [hlhs, hsq1, hsq2]; ring

private lemma sin_ge_of_mem_bulkIcc {δ θ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi / 2)
    (hθ : θ ∈ Icc δ (Real.pi - δ)) : Real.sin δ ≤ Real.sin θ := by
  rcases le_total θ (Real.pi / 2) with hhalf | hhalf
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hhalf hθ.1
  · rw [← Real.sin_pi_sub θ]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [hθ.2])
      (by linarith [hθ.2])

/-- Uniform `O(N^{-1/4})` bulk bound on `TauCeti.hermiteFunction (N - k)` from
Plancherel--Rotach. -/
theorem exists_abs_hermiteFunction_bulk_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (k : ℕ) :
    ∃ C > 0, ∃ N₀ : ℕ, 2 * k + 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ x : ℝ, |x / Real.sqrt (2 * (N : ℝ))| ≤ 1 - δ →
        |TauCeti.hermiteFunction (N - k) x| ≤ C * (N : ℝ) ^ (-(1 : ℝ) / 4) := by
  set α : ℝ := Real.arccos (1 - δ)
  have hα0 : 0 < α := by
    have hlt : 1 - δ < 1 := by linarith
    simpa [α, Real.arccos_one] using
      Real.strictAntiOn_arccos ⟨by linarith, hlt.le⟩ ⟨by norm_num, le_rfl⟩ hlt
  have hαpi : α < Real.pi / 2 := by
    have hpos : (0 : ℝ) < 1 - δ := by linarith
    simpa [α, Real.arccos_zero] using
      Real.strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ hpos
  have hsinα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith)
  obtain ⟨C₀, hC₀, N₀, hN₀, hPR⟩ :=
    exists_abs_hermiteFunction_sub_plancherelRotach_le hα0 hαpi k
  set C : ℝ := Real.sqrt (2 / Real.pi) * (Real.sin α) ^ (-(1 : ℝ) / 2) + C₀ + 1
  refine ⟨C, by positivity, max N₀ 1, le_trans hN₀ (le_max_left _ _), fun N hN x hx ↦ ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right N₀ 1) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hs2N : 0 < Real.sqrt (2 * (N : ℝ)) := by positivity
  set t : ℝ := x / Real.sqrt (2 * (N : ℝ))
  have htabs := abs_le.mp hx
  set θ : ℝ := Real.arccos t
  have hθ_mem : θ ∈ Icc α (Real.pi - α) :=
    ⟨Real.arccos_le_arccos htabs.2,
     by rw [← Real.arccos_neg (1 - δ)]; exact Real.arccos_le_arccos htabs.1⟩
  have hx_eq : x = Real.sqrt (2 * (N : ℝ)) * Real.cos θ := by
    rw [Real.cos_arccos (by linarith) (by linarith)]
    dsimp only [t]; field_simp [hs2N.ne']
  have hsinθ : Real.sin α ≤ Real.sin θ := sin_ge_of_mem_bulkIcc hα0 hαpi hθ_mem
  have hbd := hPR N (le_trans (le_max_left N₀ 1) hN) θ hθ_mem
  rw [← hx_eq] at hbd
  have hmain_bd : |Real.sqrt (2 / Real.pi) * (2 * (N : ℝ)) ^ (-(1 : ℝ) / 4) *
      (Real.sin θ) ^ (-(1 : ℝ) / 2) * Real.cos (hermiteBulkPhase N θ + (k : ℝ) * θ)| ≤
      Real.sqrt (2 / Real.pi) * (Real.sin α) ^ (-(1 : ℝ) / 2) *
        (N : ℝ) ^ (-(1 : ℝ) / 4) := by
    rw [abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos (Real.rpow_pos_of_pos (by positivity) _),
      abs_of_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le hsinα hsinθ) _)]
    have h2N : (2 * (N : ℝ)) ^ (-(1 : ℝ) / 4) ≤ (N : ℝ) ^ (-(1 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_nonpos hNpos (by linarith) (by norm_num)
    have hsin_rpow : (Real.sin θ) ^ (-(1 : ℝ) / 2) ≤ (Real.sin α) ^ (-(1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos hsinα hsinθ (by norm_num)
    have hcos1 : |Real.cos (hermiteBulkPhase N θ + (k : ℝ) * θ)| ≤ 1 := Real.abs_cos_le_one _
    have hsin_nn : 0 ≤ (Real.sin θ) ^ (-(1 : ℝ) / 2) :=
      Real.rpow_nonneg (lt_of_lt_of_le hsinα hsinθ).le _
    calc Real.sqrt (2 / Real.pi) * (2 * (N : ℝ)) ^ (-(1 : ℝ) / 4) *
          (Real.sin θ) ^ (-(1 : ℝ) / 2) * |Real.cos (hermiteBulkPhase N θ + (k : ℝ) * θ)|
        ≤ Real.sqrt (2 / Real.pi) * (N : ℝ) ^ (-(1 : ℝ) / 4) *
            (Real.sin α) ^ (-(1 : ℝ) / 2) * 1 := by gcongr
      _ = Real.sqrt (2 / Real.pi) * (Real.sin α) ^ (-(1 : ℝ) / 2) *
            (N : ℝ) ^ (-(1 : ℝ) / 4) := by ring
  have hN_pow : (N : ℝ) ^ (-(5 : ℝ) / 4) ≤ (N : ℝ) ^ (-(1 : ℝ) / 4) := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have htri : |TauCeti.hermiteFunction (N - k) x| ≤
      |TauCeti.hermiteFunction (N - k) x -
        Real.sqrt (2 / Real.pi) * (2 * (N : ℝ)) ^ (-(1 : ℝ) / 4) *
          (Real.sin θ) ^ (-(1 : ℝ) / 2) *
          Real.cos (hermiteBulkPhase N θ + (k : ℝ) * θ)| +
      |Real.sqrt (2 / Real.pi) * (2 * (N : ℝ)) ^ (-(1 : ℝ) / 4) *
          (Real.sin θ) ^ (-(1 : ℝ) / 2) *
          Real.cos (hermiteBulkPhase N θ + (k : ℝ) * θ)| := by
    simpa [sub_add_cancel] using abs_add_le
      (TauCeti.hermiteFunction (N - k) x -
        Real.sqrt (2 / Real.pi) * (2 * (N : ℝ)) ^ (-(1 : ℝ) / 4) *
          (Real.sin θ) ^ (-(1 : ℝ) / 2) * Real.cos (hermiteBulkPhase N θ + (k : ℝ) * θ))
      (Real.sqrt (2 / Real.pi) * (2 * (N : ℝ)) ^ (-(1 : ℝ) / 4) *
        (Real.sin θ) ^ (-(1 : ℝ) / 2) * Real.cos (hermiteBulkPhase N θ + (k : ℝ) * θ))
  have h54 : ((N : ℝ) ^ ((5 : ℝ) / 4))⁻¹ = (N : ℝ) ^ (-(5 : ℝ) / 4) := by
    rw [show (-(5 : ℝ) / 4) = -((5 : ℝ) / 4) by ring, Real.rpow_neg hNpos.le]
  calc |TauCeti.hermiteFunction (N - k) x|
      ≤ C₀ / (N : ℝ) ^ ((5 : ℝ) / 4) +
          Real.sqrt (2 / Real.pi) * (Real.sin α) ^ (-(1 : ℝ) / 2) *
            (N : ℝ) ^ (-(1 : ℝ) / 4) :=
        htri.trans (add_le_add hbd hmain_bd)
    _ = C₀ * (N : ℝ) ^ (-(5 : ℝ) / 4) +
          Real.sqrt (2 / Real.pi) * (Real.sin α) ^ (-(1 : ℝ) / 2) *
            (N : ℝ) ^ (-(1 : ℝ) / 4) := by
        rw [div_eq_mul_inv, h54]
    _ ≤ C₀ * (N : ℝ) ^ (-(1 : ℝ) / 4) +
          Real.sqrt (2 / Real.pi) * (Real.sin α) ^ (-(1 : ℝ) / 2) *
            (N : ℝ) ^ (-(1 : ℝ) / 4) := by
        gcongr
    _ ≤ C * (N : ℝ) ^ (-(1 : ℝ) / 4) := by
        dsimp only [C]
        nlinarith [Real.rpow_pos_of_pos hNpos (-(1 : ℝ) / 4)]

/-- Uniform `O(n^{1/4})` bulk bound for `deriv (TauCeti.hermiteFunction n)` on
`|x / √(2n)| ≤ 1 - δ`. -/
theorem exists_abs_deriv_hermiteFunction_bulk_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      ∀ x : ℝ, |x / Real.sqrt (2 * (n : ℝ))| ≤ 1 - δ →
        |TauCeti.hermiteFunction n x| ≤ C * (n : ℝ) ^ (-(1 : ℝ) / 4) ∧
        |deriv (TauCeti.hermiteFunction n) x| ≤ C * (n : ℝ) ^ ((1 : ℝ) / 4) := by
  obtain ⟨C₀, hC₀, N₀, _, hbd₀⟩ :=
    exists_abs_hermiteFunction_bulk_le (hδ0 := half_pos hδ0) (by linarith) 0
  obtain ⟨C₁, hC₁, N₁, _, hbd₁⟩ :=
    exists_abs_hermiteFunction_bulk_le (hδ0 := half_pos hδ0) (by linarith) 1
  obtain ⟨C₂, hC₂, N₂, _, hbd₂⟩ :=
    exists_abs_hermiteFunction_bulk_le (hδ0 := half_pos hδ0) (by linarith) 2
  set Cmax : ℝ := max C₀ (max C₁ C₂)
  set C : ℝ := 2 * Cmax + 1
  refine ⟨C, by positivity, max (max N₀ N₁) (max N₂ 2),
    le_trans (by norm_num) ((le_max_right N₂ 2).trans (le_max_right _ _)), fun n hn x hx ↦ ?_⟩
  have hn0 : N₀ ≤ n := le_trans ((le_max_left N₀ N₁).trans (le_max_left _ _)) hn
  have hn1 : N₁ ≤ n + 1 := by
    have : N₁ ≤ n := le_trans ((le_max_right N₀ N₁).trans (le_max_left _ _)) hn; omega
  have hn2 : N₂ ≤ n + 1 := by
    have : N₂ ≤ n := le_trans ((le_max_left N₂ 2).trans (le_max_right _ _)) hn; omega
  have hn_ge2 : 2 ≤ n := le_trans ((le_max_right N₂ 2).trans (le_max_right _ _)) hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hs2n : 0 < Real.sqrt (2 * (n : ℝ)) := by positivity
  have hx_le : |x / Real.sqrt (2 * (n : ℝ))| ≤ 1 - δ / 2 := hx.trans (by linarith)
  have hx_succ : |x / Real.sqrt (2 * ((n + 1 : ℕ) : ℝ))| ≤ 1 - δ / 2 := by
    have hpos : 0 < Real.sqrt (2 * ((n + 1 : ℕ) : ℝ)) := by positivity
    rw [abs_div, abs_of_pos hpos]
    calc |x| / Real.sqrt (2 * ((n + 1 : ℕ) : ℝ))
        ≤ |x| / Real.sqrt (2 * (n : ℝ)) :=
          div_le_div_of_nonneg_left (abs_nonneg _) hs2n
            (Real.sqrt_le_sqrt (by push_cast; linarith))
      _ = |x / Real.sqrt (2 * (n : ℝ))| := by rw [abs_div, abs_of_pos hs2n]
      _ ≤ 1 - δ / 2 := hx_le
  have hψn : |TauCeti.hermiteFunction n x| ≤ Cmax * (n : ℝ) ^ (-(1 : ℝ) / 4) := by
    have h := hbd₀ n hn0 x hx_le
    simp only [Nat.sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hψn_pred : |TauCeti.hermiteFunction (n - 1) x| ≤
      Cmax * ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) := by
    have h := hbd₂ (n + 1) hn2 x hx_succ
    rw [show n + 1 - 2 = n - 1 by omega] at h
    exact h.trans (mul_le_mul_of_nonneg_right ((le_max_right C₁ C₂).trans (le_max_right _ _))
      (by positivity))
  have hψn_succ : |TauCeti.hermiteFunction (n + 1) x| ≤
      Cmax * ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) := by
    have h := hbd₀ (n + 1) (by omega) x hx_succ
    simp only [Nat.sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hpow_le : ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) ≤ (n : ℝ) ^ (-(1 : ℝ) / 4) :=
    Real.rpow_le_rpow_of_nonpos hnpos (by push_cast; linarith) (by norm_num)
  have hsqrt1 : Real.sqrt ((n : ℝ) / 2) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsqrt2 : Real.sqrt (((n : ℝ) + 1) / 2) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      linarith)
  have hpow_mul : (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (-(1 : ℝ) / 4) =
      (n : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_add hnpos]; norm_num
  refine ⟨hψn.trans (mul_le_mul_of_nonneg_right
    (by dsimp only [C]; linarith [le_max_left C₀ (max C₁ C₂)]) (by positivity)), ?_⟩
  rw [TauCeti.deriv_hermiteFunction]
  have h1 : |Real.sqrt ((n : ℝ) / 2) * TauCeti.hermiteFunction (n - 1) x| ≤
      Cmax * (n : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt ((n : ℝ) / 2) * |TauCeti.hermiteFunction (n - 1) x|
        ≤ (n : ℝ) ^ ((1 : ℝ) / 2) * (Cmax * ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4)) := by
          gcongr
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) * (Cmax * (n : ℝ) ^ (-(1 : ℝ) / 4)) := by gcongr
      _ = Cmax * (n : ℝ) ^ ((1 : ℝ) / 4) := by rw [mul_left_comm, hpow_mul]
  have h2 : |Real.sqrt (((n : ℝ) + 1) / 2) * TauCeti.hermiteFunction (n + 1) x| ≤
      Cmax * (n : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt (((n : ℝ) + 1) / 2) * |TauCeti.hermiteFunction (n + 1) x|
        ≤ (n : ℝ) ^ ((1 : ℝ) / 2) * (Cmax * ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4)) := by
          gcongr
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) * (Cmax * (n : ℝ) ^ (-(1 : ℝ) / 4)) := by gcongr
      _ = Cmax * (n : ℝ) ^ ((1 : ℝ) / 4) := by rw [mul_left_comm, hpow_mul]
  calc |Real.sqrt ((n : ℝ) / 2) * TauCeti.hermiteFunction (n - 1) x -
        Real.sqrt (((n : ℝ) + 1) / 2) * TauCeti.hermiteFunction (n + 1) x|
      ≤ _ + _ := abs_sub _ _
    _ ≤ Cmax * (n : ℝ) ^ ((1 : ℝ) / 4) +
          Cmax * (n : ℝ) ^ ((1 : ℝ) / 4) := add_le_add h1 h2
    _ ≤ C * (n : ℝ) ^ ((1 : ℝ) / 4) := by
        dsimp only [C]; nlinarith [Real.rpow_pos_of_pos hnpos ((1 : ℝ) / 4)]

/-- Vanishing of `hermiteEps (2 * m)` at the origin `0` by odd symmetry. -/
theorem hermiteEps_even_zero (m : ℕ) : hermiteEps (2 * m) 0 = 0 := by
  have h := hermiteEps_neg (2 * m) 0
  simp only [neg_zero, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one,
    neg_one_mul] at h
  linarith

/-- Bulk `O(n^{-3/4})` bound on the centered integral `∫ t in 0..y, ψ_n t` via
Hermite-ODE IBP. -/
theorem exists_abs_integral_zero_hermiteFunction_bulk_le
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      ∀ y : ℝ, |y / Real.sqrt (2 * (n : ℝ))| ≤ 1 - δ →
        |∫ t in (0 : ℝ)..y, TauCeti.hermiteFunction n t| ≤
          C * (n : ℝ) ^ (-(3 : ℝ) / 4) := by
  obtain ⟨C₁, hC₁, N₀, hN₀, hbd⟩ := exists_abs_deriv_hermiteFunction_bulk_le hδ0 hδ1
  set γ : ℝ := 2 * δ * (2 - δ)
  have hγ : 0 < γ := by
    dsimp [γ]; exact mul_pos (mul_pos two_pos hδ0) (sub_pos.mpr (by linarith))
  set C : ℝ := 2 * C₁ / γ + 4 * C₁ / γ ^ 2 + 1
  refine ⟨C, by positivity, max N₀ 1, le_trans hN₀ (le_max_left _ _), fun n hn y hy ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hs2n : 0 < Real.sqrt (2 * (n : ℝ)) := by positivity
  have hden_ge : ∀ t ∈ Set.uIcc (0 : ℝ) y, γ * (n : ℝ) ≤ 2 * (n : ℝ) + 1 - t ^ 2 := by
    intro t ht
    have ht_abs : |t| ≤ |y| := by
      rcases le_total 0 y with h0y | hy0
      · rw [Set.uIcc_of_le h0y] at ht
        rw [abs_of_nonneg ht.1, abs_of_nonneg h0y]; exact ht.2
      · rw [Set.uIcc_of_ge hy0] at ht
        rw [abs_of_nonpos ht.2, abs_of_nonpos hy0]; linarith [ht.1]
    have ht_rat : |t / Real.sqrt (2 * (n : ℝ))| ≤ 1 - δ := by
      rw [abs_div, abs_of_pos hs2n]
      exact (div_le_div_of_nonneg_right ht_abs hs2n.le).trans (by
        rwa [← abs_of_pos hs2n, ← abs_div])
    have ht2 : t ^ 2 ≤ (1 - δ) ^ 2 * (2 * (n : ℝ)) := by
      have hsq : |t / Real.sqrt (2 * (n : ℝ))| ^ 2 ≤ (1 - δ) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) ht_rat 2
      rw [sq_abs, div_pow, Real.sq_sqrt (by positivity), div_le_iff₀ (by positivity)] at hsq
      exact hsq
    have hcoef : 2 * (1 - (1 - δ) ^ 2) = γ := by simp only [γ]; ring
    nlinarith
  have hden_pos : ∀ t ∈ Set.uIcc (0 : ℝ) y, 0 < 2 * (n : ℝ) + 1 - t ^ 2 := fun t ht ↦
    lt_of_lt_of_le (by positivity) (hden_ge t ht)
  let F : ℝ → ℝ := fun t ↦ deriv (TauCeti.hermiteFunction n) t / (2 * (n : ℝ) + 1 - t ^ 2)
  let G : ℝ → ℝ := fun t ↦
    deriv (TauCeti.hermiteFunction n) t * (2 * t / (2 * (n : ℝ) + 1 - t ^ 2) ^ 2)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) y,
      HasDerivAt F (G t - TauCeti.hermiteFunction n t) t := fun t ht ↦ by
    have h1 := hasDerivAt_deriv_hermiteFunction_eq_ode n t
    have h2 : HasDerivAt (fun s : ℝ ↦ 2 * (n : ℝ) + 1 - s ^ 2) (-2 * t) t := by
      simpa using ((hasDerivAt_pow 2 t).const_sub (2 * (n : ℝ) + 1)).congr_deriv (by ring)
    have hq := h1.div h2 (hden_pos t ht).ne'
    refine hq.congr_deriv ?_
    have hne : 2 * (n : ℝ) + 1 - t ^ 2 ≠ 0 := (hden_pos t ht).ne'
    dsimp only [G]; field_simp [hne]; ring
  have hcont_G : ContinuousOn G (Set.uIcc 0 y) := by
    refine ContinuousOn.mul ?_ (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦
      pow_ne_zero 2 (hden_pos t ht).ne')
    have hfun : deriv (TauCeti.hermiteFunction n) = fun t : ℝ ↦
        Real.sqrt ((n : ℝ) / 2) * TauCeti.hermiteFunction (n - 1) t -
          Real.sqrt (((n : ℝ) + 1) / 2) * TauCeti.hermiteFunction (n + 1) t :=
      funext fun t ↦ TauCeti.deriv_hermiteFunction n t
    rw [hfun]
    exact (((TauCeti.continuous_hermiteFunction _).const_mul _).sub
      ((TauCeti.continuous_hermiteFunction _).const_mul _)).continuousOn
  have hInt_G : IntervalIntegrable G volume 0 y :=
    hcont_G.intervalIntegrable
  have hInt_ψ : IntervalIntegrable (TauCeti.hermiteFunction n) volume 0 y :=
    (TauCeti.continuous_hermiteFunction n).intervalIntegrable 0 y
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hInt_G.sub hInt_ψ)
  rw [intervalIntegral.integral_sub hInt_G hInt_ψ] at hftc
  have hint_eq : ∫ t in (0 : ℝ)..y, TauCeti.hermiteFunction n t =
      (∫ t in (0 : ℝ)..y, G t) - (F y - F 0) := by linarith
  have hd_bd : ∀ t ∈ Set.uIcc (0 : ℝ) y,
      |deriv (TauCeti.hermiteFunction n) t| ≤
        C₁ * (n : ℝ) ^ ((1 : ℝ) / 4) := fun t ht ↦ by
    have ht_abs : |t| ≤ |y| := by
      rcases le_total 0 y with h0y | hy0
      · rw [Set.uIcc_of_le h0y] at ht; rw [abs_of_nonneg ht.1, abs_of_nonneg h0y]; exact ht.2
      · rw [Set.uIcc_of_ge hy0] at ht
        rw [abs_of_nonpos ht.2, abs_of_nonpos hy0]; linarith [ht.1]
    have ht_rat : |t / Real.sqrt (2 * (n : ℝ))| ≤ 1 - δ := by
      rw [abs_div, abs_of_pos hs2n]
      exact (div_le_div_of_nonneg_right ht_abs hs2n.le).trans (by
        rwa [← abs_of_pos hs2n, ← abs_div])
    exact (hbd n (le_trans (le_max_left N₀ 1) hn) t ht_rat).2
  have hF_bd : ∀ t ∈ Set.uIcc (0 : ℝ) y,
      |F t| ≤ (C₁ / γ) * (n : ℝ) ^ (-(3 : ℝ) / 4) :=
    fun t ht ↦ by
      rw [show F t = deriv (TauCeti.hermiteFunction n) t / (2 * (n : ℝ) + 1 - t ^ 2) from rfl,
        abs_div, abs_of_pos (hden_pos t ht)]
      have h1 : |deriv (TauCeti.hermiteFunction n) t| ≤
          C₁ * (n : ℝ) ^ ((1 : ℝ) / 4) := hd_bd t ht
      have h2 : γ * (n : ℝ) ≤ 2 * (n : ℝ) + 1 - t ^ 2 := hden_ge t ht
      calc |deriv (TauCeti.hermiteFunction n) t| / (2 * (n : ℝ) + 1 - t ^ 2)
          ≤ (C₁ * (n : ℝ) ^ ((1 : ℝ) / 4)) / (γ * (n : ℝ)) :=
            div_le_div₀ (by positivity) h1 (by positivity) h2
        _ = (C₁ / γ) * ((n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ (-1 : ℝ)) := by
            rw [Real.rpow_neg_one]; ring
        _ = (C₁ / γ) * (n : ℝ) ^ (-(3 : ℝ) / 4) := by
            rw [← Real.rpow_add hnpos]; congr 2; norm_num
  have hy_le : |y| ≤ Real.sqrt (2 * (n : ℝ)) := by
    have h := hy.trans (by linarith : 1 - δ ≤ 1)
    rw [abs_div, abs_of_pos hs2n, div_le_one hs2n] at h; exact h
  have hG_bd : ∀ t ∈ Set.uIcc (0 : ℝ) y,
      |G t| ≤ (2 * C₁ * Real.sqrt 2 / γ ^ 2) * (n : ℝ) ^ (-(5 : ℝ) / 4) := fun t ht ↦ by
    have ht_abs : |t| ≤ Real.sqrt (2 * (n : ℝ)) := by
      have : |t| ≤ |y| := by
        rcases le_total 0 y with h0y | hy0
        · rw [Set.uIcc_of_le h0y] at ht; rw [abs_of_nonneg ht.1, abs_of_nonneg h0y]; exact ht.2
        · rw [Set.uIcc_of_ge hy0] at ht
          rw [abs_of_nonpos ht.2, abs_of_nonpos hy0]; linarith [ht.1]
      exact this.trans hy_le
    simp only [G, abs_mul, abs_div, abs_pow, abs_of_pos (two_pos : (0 : ℝ) < 2),
      abs_of_pos (hden_pos t ht)]
    have h2n_eq : Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [Real.sqrt_mul two_pos.le, Real.sqrt_eq_rpow (n : ℝ)]
    have ht_pow : |t| ≤ Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := ht_abs.trans_eq h2n_eq
    have hden2 : (γ * (n : ℝ)) ^ 2 ≤ (2 * (n : ℝ) + 1 - t ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hden_ge t ht) 2
    have h1 := hd_bd t ht
    calc |deriv (TauCeti.hermiteFunction n) t| * (2 * |t| / (2 * (n : ℝ) + 1 - t ^ 2) ^ 2)
        ≤ (C₁ * (n : ℝ) ^ ((1 : ℝ) / 4)) *
            (2 * (Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 2)) / (γ * (n : ℝ)) ^ 2) := by
          gcongr
      _ = (2 * C₁ * Real.sqrt 2 / γ ^ 2) *
            ((n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 2) *
              (n : ℝ) ^ (-2 : ℝ)) := by
          rw [show ((-2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hnpos.le,
            Real.rpow_natCast, mul_pow]
          ring
      _ = (2 * C₁ * Real.sqrt 2 / γ ^ 2) * (n : ℝ) ^ (-(5 : ℝ) / 4) := by
          rw [← Real.rpow_add hnpos, ← Real.rpow_add hnpos]; congr 2; norm_num
  have hInt_G_bd :
      |∫ t in (0 : ℝ)..y, G t| ≤ (4 * C₁ / γ ^ 2) * (n : ℝ) ^ (-(3 : ℝ) / 4) := by
    let M : ℝ := (2 * C₁ * Real.sqrt 2 / γ ^ 2) * (n : ℝ) ^ (-(5 : ℝ) / 4)
    have hM_nn : 0 ≤ M := by positivity
    have hle : |∫ t in (0 : ℝ)..y, G t| ≤ M * |y| := by
      rcases le_total 0 y with hy0 | hy0
      · calc |∫ t in (0 : ℝ)..y, G t|
            ≤ ∫ t in (0 : ℝ)..y, |G t| := intervalIntegral.abs_integral_le_integral_abs hy0
          _ ≤ ∫ _ in (0 : ℝ)..y, M := by
              refine intervalIntegral.integral_mono_on hy0 hInt_G.abs
                intervalIntegrable_const fun t ht ↦ hG_bd t (Set.uIcc_of_le hy0 ▸ ht)
          _ = M * |y| := by simp [abs_of_nonneg hy0, mul_comm]
      · rw [intervalIntegral.integral_symm, abs_neg]
        calc |∫ t in y..(0 : ℝ), G t|
            ≤ ∫ t in y..(0 : ℝ), |G t| := intervalIntegral.abs_integral_le_integral_abs hy0
          _ ≤ ∫ _ in y..(0 : ℝ), M := by
              refine intervalIntegral.integral_mono_on hy0 hInt_G.symm.abs
                intervalIntegrable_const fun t ht ↦ hG_bd t (Set.uIcc_of_ge hy0 ▸ ht)
          _ = M * |y| := by simp [abs_of_nonpos hy0, mul_comm]
    have h2n_eq : Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [Real.sqrt_mul two_pos.le, Real.sqrt_eq_rpow (n : ℝ)]
    have hpow :
        (n : ℝ) ^ (-(5 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 2) =
          (n : ℝ) ^ (-(3 : ℝ) / 4) := by
      rw [← Real.rpow_add hnpos]; congr 1; norm_num
    have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
    calc |∫ t in (0 : ℝ)..y, G t|
        ≤ M * |y| := hle
      _ ≤ M * (Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 2)) := by
          gcongr; exact hy_le.trans_eq h2n_eq
      _ = (2 * C₁ * (Real.sqrt 2 * Real.sqrt 2) / γ ^ 2) *
            ((n : ℝ) ^ (-(5 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 2)) := by dsimp [M]; ring
      _ = (4 * C₁ / γ ^ 2) * (n : ℝ) ^ (-(3 : ℝ) / 4) := by rw [hs2, hpow]; ring
  rw [hint_eq]
  have hFy := hF_bd y Set.right_mem_uIcc
  have hF0 := hF_bd 0 Set.left_mem_uIcc
  have hcoef : (4 * C₁ / γ ^ 2 + (C₁ / γ + C₁ / γ)) * (n : ℝ) ^ (-(3 : ℝ) / 4) ≤
      C * (n : ℝ) ^ (-(3 : ℝ) / 4) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h2c : C₁ / γ + C₁ / γ = 2 * C₁ / γ := by ring
    dsimp only [C]; linarith
  calc |((∫ t in (0 : ℝ)..y, G t) - (F y - F 0))|
      ≤ |∫ t in (0 : ℝ)..y, G t| + |F y - F 0| := abs_sub _ _
    _ ≤ |∫ t in (0 : ℝ)..y, G t| + (|F y| + |F 0|) := add_le_add le_rfl (abs_sub _ _)
    _ ≤ (4 * C₁ / γ ^ 2) * (n : ℝ) ^ (-(3 : ℝ) / 4) +
          ((C₁ / γ) * (n : ℝ) ^ (-(3 : ℝ) / 4) +
            (C₁ / γ) * (n : ℝ) ^ (-(3 : ℝ) / 4)) :=
        add_le_add hInt_G_bd (add_le_add hFy hF0)
    _ = (4 * C₁ / γ ^ 2 + (C₁ / γ + C₁ / γ)) * (n : ℝ) ^ (-(3 : ℝ) / 4) := by ring
    _ ≤ C * (n : ℝ) ^ (-(3 : ℝ) / 4) := hcoef

/-- Uniform `O(m^{-3/4})` bulk bound on `hermiteEps (2 * m) y` for `|y / √(4m)| ≤ 1 - δ`. -/
theorem exists_abs_hermiteEps_even_bulk_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C > 0, ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      ∀ y : ℝ, |y / Real.sqrt (2 * ((2 * m : ℕ) : ℝ))| ≤ 1 - δ →
        |hermiteEps (2 * m) y| ≤ C * (m : ℝ) ^ (-(3 : ℝ) / 4) := by
  obtain ⟨C₀, hC₀, N₀, hN₀, hbd⟩ :=
    exists_abs_integral_zero_hermiteFunction_bulk_le hδ0 hδ1
  refine ⟨C₀, hC₀, max N₀ 1, le_max_right N₀ 1, fun m hm y hy ↦ ?_⟩
  have h2m : N₀ ≤ 2 * m := le_trans (le_trans (le_max_left N₀ 1) hm) (by omega)
  have hm1 : 1 ≤ m := le_trans (le_max_right N₀ 1) hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hint_eq :
      hermiteEps (2 * m) y = ∫ t in (0 : ℝ)..y, TauCeti.hermiteFunction (2 * m) t := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_hermiteEps (2 * m) t)
      ((TauCeti.continuous_hermiteFunction (2 * m)).intervalIntegrable 0 y)
    rw [hermiteEps_even_zero m, sub_zero] at hftc
    exact hftc.symm
  rw [hint_eq]
  have h1 := hbd (2 * m) h2m y hy
  have hpow : ((2 * m : ℕ) : ℝ) ^ (-(3 : ℝ) / 4) ≤ (m : ℝ) ^ (-(3 : ℝ) / 4) :=
    Real.rpow_le_rpow_of_nonpos hmpos (by push_cast; linarith) (by norm_num)
  exact h1.trans (mul_le_mul_of_nonneg_left hpow hC₀.le)

/-- Uniform upper bound `(hermitePsiTotal (2 * m))⁻¹ ≤ C * (m + 1)^{1/4}`. -/
theorem exists_inv_hermitePsiTotal_even_le :
    ∃ C > 0, ∀ m : ℕ,
      (hermitePsiTotal (2 * m))⁻¹ ≤ C * ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
  have hlim := tendsto_hermitePsiTotal_even
  have hhalf : 0 < (2 : ℝ) ^ ((3 : ℝ) / 4) / 2 := by positivity
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim ((2 : ℝ) ^ ((3 : ℝ) / 4) / 2) hhalf
  have hlow_tail : ∀ m : ℕ, M ≤ m →
      (2 : ℝ) ^ ((3 : ℝ) / 4) / 2 ≤
        ((2 * (m + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * hermitePsiTotal (2 * m) := fun m hm ↦ by
    have hd := hM m hm
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  let Ctail : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 4) / ((2 : ℝ) ^ ((3 : ℝ) / 4) / 2)
  let Cfin : ℝ := (Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
    fun m ↦ (hermitePsiTotal (2 * m))⁻¹
  refine ⟨max Ctail Cfin + 1, by positivity, fun m ↦ ?_⟩
  by_cases hm : M ≤ m
  · have hge := hlow_tail m hm
    have hpos_I : 0 < hermitePsiTotal (2 * m) := hermitePsiTotal_even_pos m
    have h2m1_eq : ((2 * (m + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 4) =
        (2 : ℝ) ^ ((1 : ℝ) / 4) * ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (by positivity)]
    rw [h2m1_eq] at hge
    have hinv :
        (hermitePsiTotal (2 * m))⁻¹ ≤ Ctail * ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [inv_le_iff_one_le_mul₀ hpos_I]
      have h1 : (2 : ℝ) ^ ((3 : ℝ) / 4) / 2 ≤
          (2 : ℝ) ^ ((1 : ℝ) / 4) * ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) *
            hermitePsiTotal (2 * m) :=
        hge
      calc (1 : ℝ) = ((2 : ℝ) ^ ((3 : ℝ) / 4) / 2) / ((2 : ℝ) ^ ((3 : ℝ) / 4) / 2) := by
            rw [div_self hhalf.ne']
        _ ≤ ((2 : ℝ) ^ ((1 : ℝ) / 4) * ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) *
              hermitePsiTotal (2 * m)) / ((2 : ℝ) ^ ((3 : ℝ) / 4) / 2) := by gcongr
        _ = Ctail * ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * hermitePsiTotal (2 * m) := by
            dsimp only [Ctail]; ring
    refine hinv.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact (le_max_left Ctail Cfin).trans (by linarith)
  · push Not at hm
    have hmem : m ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
    have hle : (hermitePsiTotal (2 * m))⁻¹ ≤ Cfin :=
      Finset.le_sup' (fun k ↦ (hermitePsiTotal (2 * k))⁻¹) hmem
    have hpow : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.one_le_rpow (by exact_mod_cast Nat.succ_pos m) (by positivity)
    have hCfin_nn : 0 ≤ Cfin := le_trans (inv_nonneg.mpr (hermitePsiTotal_even_pos m).le) hle
    calc (hermitePsiTotal (2 * m))⁻¹
        ≤ Cfin * 1 := by linarith
      _ ≤ (max Ctail Cfin + 1) * ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
          gcongr
          exact le_trans (le_max_right Ctail Cfin) (by linarith)

private lemma hermitePsiTotal_even_rec_mul (j : ℕ) :
    Real.sqrt ((j + 1 : ℕ) : ℝ) * hermitePsiTotal (2 * (j + 1)) =
      Real.sqrt (((2 * j + 1 : ℕ) : ℝ) / 2) * hermitePsiTotal (2 * j) := by
  have hrec := sqrt_succ_mul_hermitePsiTotal (2 * j + 1)
  rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega, show 2 * j + 1 - 1 = 2 * j by omega] at hrec
  have hsq : Real.sqrt ((((2 * j + 1 : ℕ) : ℝ) + 1) / 2) = Real.sqrt ((j + 1 : ℕ) : ℝ) := by
    congr 1; push_cast; ring
  rwa [hsq] at hrec

private lemma alternating_nonneg_decreasing_sum_le {a : ℕ → ℝ}
    (ha_nonneg : ∀ j, 0 ≤ a j) (ha_antitone : ∀ j, a (j + 1) ≤ a j) (m : ℕ) :
    0 ≤ (∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * a j) ∧
      (∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * a j) ≤ a 0 := by
  have hpair : ∀ k : ℕ,
      (∑ j ∈ Finset.range (2 * k), (-1 : ℝ) ^ j * a j) ≥ 0 ∧
      (∑ j ∈ Finset.range (2 * k + 1), (-1 : ℝ) ^ j * a j) ≤ a 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h2k : ∑ j ∈ Finset.range (2 * (k + 1)), (-1 : ℝ) ^ j * a j =
          (∑ j ∈ Finset.range (2 * k), (-1 : ℝ) ^ j * a j) + (a (2 * k) - a (2 * k + 1)) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ]
        simp [pow_add, pow_mul]; ring
      have h2k1 : ∑ j ∈ Finset.range (2 * (k + 1) + 1), (-1 : ℝ) ^ j * a j =
          (∑ j ∈ Finset.range (2 * k + 1), (-1 : ℝ) ^ j * a j) +
            (-a (2 * k + 1) + a (2 * k + 2)) := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ]
        simp [pow_add, pow_mul]; ring
      refine ⟨?_, ?_⟩
      · rw [h2k]; linarith [ih.1, ha_antitone (2 * k)]
      · rw [h2k1]; linarith [ih.2, ha_antitone (2 * k + 1)]
  rcases Nat.even_or_odd (m + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hm_eq : m + 1 = 2 * k := by omega
    rw [hm_eq]
    rcases k with _ | k'
    · omega
    · refine ⟨(hpair (k' + 1)).1, ?_⟩
      rw [show 2 * (k' + 1) = (2 * k' + 1) + 1 by omega, Finset.sum_range_succ]
      have hodd : (-1 : ℝ) ^ (2 * k' + 1) * a (2 * k' + 1) = -a (2 * k' + 1) := by
        simp [pow_add, pow_mul]
      rw [hodd]
      linarith [(hpair k').2, ha_nonneg (2 * k' + 1)]
  · have hm_eq : m + 1 = 2 * k + 1 := by omega
    rw [hm_eq]
    refine ⟨?_, (hpair k).2⟩
    rw [Finset.sum_range_succ]
    have hev : (-1 : ℝ) ^ (2 * k) * a (2 * k) = a (2 * k) := by simp [pow_mul]
    rw [hev]
    linarith [(hpair k).1, ha_nonneg (2 * k)]

/-- Uniform `O((m + 1)^{-1/4})` bound on `|hermiteEps (2 * m + 1) 0|` via the exact
telescoping alternating-sum identity. -/
theorem exists_abs_hermiteEps_odd_zero_le :
    ∃ C > 0, ∀ m : ℕ,
      |hermiteEps (2 * m + 1) 0| ≤ C * ((m + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) := by
  let J : ℕ → ℝ := fun k ↦ ∫ t in Ioi (0 : ℝ), TauCeti.hermiteFunction k t
  have hJ_rec : ∀ j : ℕ,
      Real.sqrt (((2 * j + 1 : ℕ) : ℝ) / 2) * J (2 * j + 1) -
        Real.sqrt (j : ℝ) * J (2 * j - 1) = TauCeti.hermiteFunction (2 * j) 0 := fun j ↦ by
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ))
      (fun t _ ↦ (TauCeti.hasDerivAt_hermiteFunction (2 * j) t).differentiableAt.hasDerivAt)
      (integrable_deriv_hermiteFunction (2 * j)).integrableOn
      (tendsto_hermiteFunction_atTop_edge (2 * j))
    have heq : deriv (TauCeti.hermiteFunction (2 * j)) = fun t : ℝ ↦
        Real.sqrt (((2 * j : ℕ) : ℝ) / 2) * TauCeti.hermiteFunction (2 * j - 1) t -
          Real.sqrt ((((2 * j : ℕ) : ℝ) + 1) / 2) * TauCeti.hermiteFunction (2 * j + 1) t :=
      funext fun t ↦ TauCeti.deriv_hermiteFunction (2 * j) t
    rw [heq, integral_sub
      ((TauCeti.integrable_hermiteFunction (2 * j - 1)).integrableOn.const_mul _)
      ((TauCeti.integrable_hermiteFunction (2 * j + 1)).integrableOn.const_mul _),
      integral_const_mul, integral_const_mul] at hftc
    have hsq1 : Real.sqrt (((2 * j : ℕ) : ℝ) / 2) = Real.sqrt (j : ℝ) := by
      congr 1; push_cast; ring
    have hsq2 : Real.sqrt ((((2 * j : ℕ) : ℝ) + 1) / 2) =
        Real.sqrt (((2 * j + 1 : ℕ) : ℝ) / 2) := by
      congr 1; push_cast; ring
    rw [hsq1, hsq2] at hftc
    dsimp only [J]; linarith
  have htele : ∀ m : ℕ,
      hermitePsiTotal (2 * m) * Real.sqrt (((2 * m + 1 : ℕ) : ℝ) / 2) * J (2 * m + 1) =
        ∑ j ∈ Finset.range (m + 1),
          hermitePsiTotal (2 * j) * TauCeti.hermiteFunction (2 * j) 0 :=
    fun m ↦ by
      induction m with
      | zero =>
        have h0 := hJ_rec 0
        simp only [mul_zero, Nat.cast_zero, Real.sqrt_zero, zero_mul, sub_zero, zero_add,
          Finset.range_one, Finset.sum_singleton] at h0 ⊢
        rw [mul_assoc, h0]
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih]
        have hm := hJ_rec (m + 1)
        have hrec := hermitePsiTotal_even_rec_mul m
        rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] at hm
        have hmul := congrArg (fun x ↦ hermitePsiTotal (2 * (m + 1)) * x) hm
        have hmatch : hermitePsiTotal (2 * (m + 1)) * Real.sqrt ((m + 1 : ℕ) : ℝ) =
            hermitePsiTotal (2 * m) * Real.sqrt (((2 * m + 1 : ℕ) : ℝ) / 2) := by
          linarith [hrec]
        linear_combination hmul + J (2 * m + 1) * hmatch
  have hψ_rec : ∀ j : ℕ,
      Real.sqrt ((j + 1 : ℕ) : ℝ) * TauCeti.hermiteFunction (2 * (j + 1)) 0 =
        -Real.sqrt (((2 * j + 1 : ℕ) : ℝ) / 2) *
          TauCeti.hermiteFunction (2 * j) 0 := fun j ↦ by
    have hm := TauCeti.mul_hermiteFunction (2 * j + 1) 0
    rw [zero_mul, show 2 * j + 1 + 1 = 2 * (j + 1) by omega,
      show 2 * j + 1 - 1 = 2 * j by omega] at hm
    have hsq1 : Real.sqrt ((((2 * j + 1 : ℕ) : ℝ) + 1) / 2) =
        Real.sqrt ((j + 1 : ℕ) : ℝ) := by
      congr 1; push_cast; ring
    rw [hsq1] at hm
    linarith
  let a : ℕ → ℝ := fun j ↦
    (-1 : ℝ) ^ j * (hermitePsiTotal (2 * j) * TauCeti.hermiteFunction (2 * j) 0)
  have ha0 : 0 ≤ a 0 := by
    dsimp only [a]; simp only [pow_zero, one_mul, mul_zero]
    exact mul_nonneg (hermitePsiTotal_even_pos 0).le
      (by rw [TauCeti.hermiteFunction_zero]; positivity)
  have ha_step : ∀ j : ℕ, a (j + 1) =
      (((2 * j + 1 : ℕ) : ℝ) / ((2 * j + 2 : ℕ) : ℝ)) * a j := fun j ↦ by
    have h1 := hermitePsiTotal_even_rec_mul j
    have h2 := hψ_rec j
    have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2j2 : ((2 * j + 2 : ℕ) : ℝ) = 2 * ((j + 1 : ℕ) : ℝ) := by push_cast; ring
    have hprod : ((j + 1 : ℕ) : ℝ) *
        (hermitePsiTotal (2 * (j + 1)) * TauCeti.hermiteFunction (2 * (j + 1)) 0) =
        -((((2 * j + 1 : ℕ) : ℝ) / 2) *
          (hermitePsiTotal (2 * j) * TauCeti.hermiteFunction (2 * j) 0)) := by
      have hsqA : Real.sqrt ((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ) =
          ((j + 1 : ℕ) : ℝ) := Real.mul_self_sqrt (by positivity)
      have hsqB : Real.sqrt (((2 * j + 1 : ℕ) : ℝ) / 2) *
          Real.sqrt (((2 * j + 1 : ℕ) : ℝ) / 2) = ((2 * j + 1 : ℕ) : ℝ) / 2 :=
        Real.mul_self_sqrt (by positivity)
      calc ((j + 1 : ℕ) : ℝ) *
            (hermitePsiTotal (2 * (j + 1)) * TauCeti.hermiteFunction (2 * (j + 1)) 0)
          = (Real.sqrt ((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ)) *
              (hermitePsiTotal (2 * (j + 1)) * TauCeti.hermiteFunction (2 * (j + 1)) 0) := by
            rw [hsqA]
        _ = (Real.sqrt ((j + 1 : ℕ) : ℝ) * hermitePsiTotal (2 * (j + 1))) *
              (Real.sqrt ((j + 1 : ℕ) : ℝ) * TauCeti.hermiteFunction (2 * (j + 1)) 0) := by
            ring
        _ = (Real.sqrt (((2 * j + 1 : ℕ) : ℝ) / 2) * hermitePsiTotal (2 * j)) *
              (-Real.sqrt (((2 * j + 1 : ℕ) : ℝ) / 2) * TauCeti.hermiteFunction (2 * j) 0) := by
            rw [h1, h2]
        _ = -(((Real.sqrt (((2 * j + 1 : ℕ) : ℝ) / 2) *
              Real.sqrt (((2 * j + 1 : ℕ) : ℝ) / 2)) *
              (hermitePsiTotal (2 * j) * TauCeti.hermiteFunction (2 * j) 0))) := by ring
        _ = -((((2 * j + 1 : ℕ) : ℝ) / 2) *
              (hermitePsiTotal (2 * j) * TauCeti.hermiteFunction (2 * j) 0)) := by rw [hsqB]
    have hdiv : hermitePsiTotal (2 * (j + 1)) * TauCeti.hermiteFunction (2 * (j + 1)) 0 =
        -((((2 * j + 1 : ℕ) : ℝ) / ((2 * j + 2 : ℕ) : ℝ)) *
          (hermitePsiTotal (2 * j) * TauCeti.hermiteFunction (2 * j) 0)) := by
      rw [h2j2]; field_simp [hj1]; linarith
    dsimp only [a]
    calc (-1 : ℝ) ^ (j + 1) *
          (hermitePsiTotal (2 * (j + 1)) * TauCeti.hermiteFunction (2 * (j + 1)) 0)
        = (-1 : ℝ) ^ j * (-1) *
            (-((((2 * j + 1 : ℕ) : ℝ) / ((2 * j + 2 : ℕ) : ℝ)) *
              (hermitePsiTotal (2 * j) * TauCeti.hermiteFunction (2 * j) 0))) := by
          rw [pow_succ, hdiv]
      _ = (((2 * j + 1 : ℕ) : ℝ) / ((2 * j + 2 : ℕ) : ℝ)) *
            ((-1 : ℝ) ^ j * (hermitePsiTotal (2 * j) * TauCeti.hermiteFunction (2 * j) 0)) := by
          ring
  have ha_nonneg : ∀ j : ℕ, 0 ≤ a j := fun j ↦ by
    induction j with
    | zero => exact ha0
    | succ j ih => rw [ha_step j]; exact mul_nonneg (by positivity) ih
  have ha_antitone : ∀ j : ℕ, a (j + 1) ≤ a j := fun j ↦ by
    rw [ha_step j]
    have hle : (((2 * j + 1 : ℕ) : ℝ) / ((2 * j + 2 : ℕ) : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; push_cast; linarith
    exact mul_le_of_le_one_left (ha_nonneg j) hle
  obtain ⟨Cinv, hCinv, hinv⟩ := exists_inv_hermitePsiTotal_even_le
  set B₀ : ℝ := a 0
  refine ⟨Cinv * Real.sqrt 2 * B₀ + 1, by positivity, fun m ↦ ?_⟩
  have heps_eq : hermiteEps (2 * m + 1) 0 = -J (2 * m + 1) := by
    rw [hermiteEps_def, skewEps_eq_half_sub_Ioi (TauCeti.integrable_hermiteFunction (2 * m + 1)),
      ← hermitePsiTotal_def, hermitePsiTotal_odd m, mul_zero, zero_sub]
  have hsum_eq : ∑ j ∈ Finset.range (m + 1),
      hermitePsiTotal (2 * j) * TauCeti.hermiteFunction (2 * j) 0 =
      ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * a j :=
    Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [a]; rw [← mul_assoc, ← mul_pow]; simp
  have hsum_bd := alternating_nonneg_decreasing_sum_le ha_nonneg ha_antitone m
  have hsum_abs : |∑ j ∈ Finset.range (m + 1),
      hermitePsiTotal (2 * j) * TauCeti.hermiteFunction (2 * j) 0| ≤ B₀ := by
    rw [hsum_eq, abs_of_nonneg hsum_bd.1]; exact hsum_bd.2
  have hpos_I : 0 < hermitePsiTotal (2 * m) := hermitePsiTotal_even_pos m
  have hpos_sq : 0 < Real.sqrt (((2 * m + 1 : ℕ) : ℝ) / 2) := by positivity
  have hsq_ge : Real.sqrt (((m + 1 : ℕ) : ℝ)) / Real.sqrt 2 ≤
      Real.sqrt (((2 * m + 1 : ℕ) : ℝ) / 2) := by
    rw [← Real.sqrt_div (by positivity)]
    exact Real.sqrt_le_sqrt (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m])
  have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hJ_abs : |J (2 * m + 1)| =
      |∑ j ∈ Finset.range (m + 1),
        hermitePsiTotal (2 * j) * TauCeti.hermiteFunction (2 * j) 0| *
      (hermitePsiTotal (2 * m))⁻¹ * (Real.sqrt (((2 * m + 1 : ℕ) : ℝ) / 2))⁻¹ := by
    have ht := congrArg abs (htele m)
    rw [abs_mul, abs_mul, abs_of_pos hpos_I, abs_of_pos hpos_sq] at ht
    rw [← ht]
    field_simp [hpos_I.ne', hpos_sq.ne']
  rw [heps_eq, abs_neg, hJ_abs]
  have hinv_sq : (Real.sqrt (((2 * m + 1 : ℕ) : ℝ) / 2))⁻¹ ≤
      Real.sqrt 2 * ((m + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) := by
    have h1 : (Real.sqrt (((m + 1 : ℕ) : ℝ)) / Real.sqrt 2)⁻¹ =
        Real.sqrt 2 * ((m + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) := by
      rw [inv_div, div_eq_mul_inv, mul_comm, Real.sqrt_eq_rpow, neg_div,
        Real.rpow_neg hm1pos.le]
      ring
    rw [← h1]
    exact inv_anti₀ (by positivity) hsq_ge
  have hpow_comb :
      ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * ((m + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) =
        ((m + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) := by
    rw [← Real.rpow_add hm1pos]; congr 1; norm_num
  calc |∑ j ∈ Finset.range (m + 1),
          hermitePsiTotal (2 * j) * TauCeti.hermiteFunction (2 * j) 0| *
        (hermitePsiTotal (2 * m))⁻¹ * (Real.sqrt (((2 * m + 1 : ℕ) : ℝ) / 2))⁻¹
      ≤ B₀ * (Cinv * ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) *
          (Real.sqrt 2 * ((m + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2)) := by
        have hinv_m := hinv m
        gcongr
    _ = Cinv * Real.sqrt 2 * B₀ *
          (((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) *
            ((m + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2)) := by ring
    _ = Cinv * Real.sqrt 2 * B₀ * ((m + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) := by rw [hpow_comb]
    _ ≤ (Cinv * Real.sqrt 2 * B₀ + 1) * ((m + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) := by
        nlinarith [Real.rpow_pos_of_pos hm1pos (-(1 : ℝ) / 4)]

/-- Uniform `O((m + 1)^{-1/4})` bulk bound on `hermiteEps (2 * m + 1) y` for
`|y / √(2 * (2m + 1))| ≤ 1 - δ`. -/
theorem exists_abs_hermiteEps_odd_bulk_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C > 0, ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      ∀ y : ℝ, |y / Real.sqrt (2 * ((2 * m + 1 : ℕ) : ℝ))| ≤ 1 - δ →
        |hermiteEps (2 * m + 1) y| ≤ C * ((m + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) := by
  obtain ⟨C₀, hC₀, hbd0⟩ := exists_abs_hermiteEps_odd_zero_le
  obtain ⟨C₁, hC₁, N₁, hN₁, hbd1⟩ :=
    exists_abs_integral_zero_hermiteFunction_bulk_le hδ0 hδ1
  refine ⟨C₀ + C₁, by positivity, max N₁ 1, le_max_right N₁ 1, fun m hm y hy ↦ ?_⟩
  have h2m1 : N₁ ≤ 2 * m + 1 := by
    have : N₁ ≤ m := le_trans (le_max_left N₁ 1) hm
    omega
  have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hint_eq : hermiteEps (2 * m + 1) y = hermiteEps (2 * m + 1) 0 +
      ∫ t in (0 : ℝ)..y, TauCeti.hermiteFunction (2 * m + 1) t := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_hermiteEps (2 * m + 1) t)
      ((TauCeti.continuous_hermiteFunction (2 * m + 1)).intervalIntegrable 0 y)
    linarith
  have h0 := hbd0 m
  have h1 := hbd1 (2 * m + 1) h2m1 y hy
  have hpow : ((2 * m + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 4) ≤
      ((m + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) := by
    have hle : ((m + 1 : ℕ) : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hm1_ge : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_pos m
    calc ((2 * m + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 4)
        ≤ ((m + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 4) :=
          Real.rpow_le_rpow_of_nonpos hm1pos hle (by norm_num)
      _ ≤ ((m + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) :=
          Real.rpow_le_rpow_of_exponent_le hm1_ge (by norm_num)
  calc |hermiteEps (2 * m + 1) y|
      ≤ |hermiteEps (2 * m + 1) 0| +
          |∫ t in (0 : ℝ)..y, TauCeti.hermiteFunction (2 * m + 1) t| := by
        rw [hint_eq]; exact abs_add_le _ _
    _ ≤ C₀ * ((m + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) +
          C₁ * ((2 * m + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 4) := add_le_add h0 h1
    _ ≤ C₀ * ((m + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) +
          C₁ * ((m + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) := by gcongr
    _ = (C₀ + C₁) * ((m + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) := by ring

/-! ### Part 2: Limiting GOE Dyson sine `2 × 2` matrix kernel -/

/-- Limiting GOE Dyson sine `(1, 1)` entry `S(s, t) = sineKernel s t`. -/
def goeSineS (s t : ℝ) : ℝ := sineKernel s t

/-- Definitional expansion of `ProbabilityTheory.goeSineS`. -/
theorem goeSineS_def (s t : ℝ) : goeSineS s t = sineKernel s t := rfl

/-- Limiting GOE Dyson `(1, 2)` entry `D(s, t) = -∂_t S(s, t) = ∂_s S(s, t)`. -/
def goeSineD (s t : ℝ) : ℝ :=
  if s = t then 0 else
    (Real.pi * (s - t) * Real.cos (Real.pi * (s - t)) -
      Real.sin (Real.pi * (s - t))) / (Real.pi * (s - t) ^ 2)

/-- Off-diagonal formula for `ProbabilityTheory.goeSineD`. -/
theorem goeSineD_of_ne {s t : ℝ} (hst : s ≠ t) :
    goeSineD s t =
      (Real.pi * (s - t) * Real.cos (Real.pi * (s - t)) -
        Real.sin (Real.pi * (s - t))) / (Real.pi * (s - t) ^ 2) :=
  ite_eq_right hst

/-- Diagonal value `goeSineD s s = 0`. -/
@[simp] theorem goeSineD_self (s : ℝ) : goeSineD s s = 0 := ite_eq_left rfl

/-- Antisymmetry of `goeSineD`: `D(t, s) = -D(s, t)`. -/
theorem goeSineD_swap (s t : ℝ) : goeSineD t s = -goeSineD s t := by
  by_cases hst : s = t
  · subst hst; simp
  · rw [goeSineD_of_ne (Ne.symm hst), goeSineD_of_ne hst]
    have hcos : Real.cos (Real.pi * (t - s)) = Real.cos (Real.pi * (s - t)) := by
      rw [show Real.pi * (t - s) = -(Real.pi * (s - t)) by ring, Real.cos_neg]
    have hsin : Real.sin (Real.pi * (t - s)) = -Real.sin (Real.pi * (s - t)) := by
      rw [show Real.pi * (t - s) = -(Real.pi * (s - t)) by ring, Real.sin_neg]
    rw [hcos, hsin]
    have hden : Real.pi * (s - t) ^ 2 ≠ 0 :=
      mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hst))
    have hden' : Real.pi * (t - s) ^ 2 = Real.pi * (s - t) ^ 2 := by ring
    rw [hden']
    field_simp [hden]; ring

/-- Quadratic bound `|x cos x - sin x| ≤ |x|^3` for all `x : ℝ`. -/
private lemma abs_mul_cos_sub_sin_le (x : ℝ) :
    |x * Real.cos x - Real.sin x| ≤ |x| ^ 3 := by
  let g : ℝ → ℝ := fun u ↦ u * Real.cos u - Real.sin u
  have hdg : ∀ u : ℝ, HasDerivAt g (-u * Real.sin u) u := fun u ↦ by
    have h1 := (hasDerivAt_id' u).mul (Real.hasDerivAt_cos u)
    have h2 := Real.hasDerivAt_sin u
    refine (h1.sub h2).congr_deriv ?_
    ring
  have hbd : ∀ u ∈ Set.uIcc 0 x, ‖-u * Real.sin u‖ ≤ |x| ^ 2 := fun u hu ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_neg]
    have hu_le : |u| ≤ |x| := by
      rcases le_total 0 x with hx | hx
      · rw [Set.uIcc_of_le hx] at hu
        rw [abs_of_nonneg hu.1, abs_of_nonneg hx]; exact hu.2
      · rw [Set.uIcc_of_ge hx] at hu
        rw [abs_of_nonpos hu.2, abs_of_nonpos hx]; linarith [hu.1]
    have hsin_le : |Real.sin u| ≤ |u| := by
      simpa using Real.abs_sin_sub_sin_le u 0
    calc |u| * |Real.sin u| ≤ |u| * |u| := by gcongr
      _ ≤ |x| * |x| := by gcongr
      _ = |x| ^ 2 := (sq |x|).symm
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := fun u ↦ -u * Real.sin u) (s := Set.uIcc 0 x) (x := 0) (y := x)
    (C := |x| ^ 2) (fun u _ ↦ (hdg u).hasDerivWithinAt) hbd (convex_uIcc 0 x)
    Set.left_mem_uIcc Set.right_mem_uIcc
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  calc |x * Real.cos x - Real.sin x| ≤ |x| ^ 2 * |x| := hmvt
    _ = |x| ^ 3 := by ring

/-- Global linear bound `|goeSineD s t| ≤ π^2 * |s - t|`. -/
theorem abs_goeSineD_le (s t : ℝ) : |goeSineD s t| ≤ Real.pi ^ 2 * |s - t| := by
  by_cases hst : s = t
  · subst hst; simp
  · rw [goeSineD_of_ne hst, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_pow]
    have hnum := abs_mul_cos_sub_sin_le (Real.pi * (s - t))
    rw [abs_mul, abs_of_pos Real.pi_pos] at hnum
    have hden_pos : 0 < Real.pi * |s - t| ^ 2 :=
      mul_pos Real.pi_pos (sq_pos_of_ne_zero (abs_ne_zero.mpr (sub_ne_zero.mpr hst)))
    have hst_ne : |s - t| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hst)
    calc |Real.pi * (s - t) * Real.cos (Real.pi * (s - t)) -
            Real.sin (Real.pi * (s - t))| / (Real.pi * |s - t| ^ 2)
        ≤ (Real.pi * |s - t|) ^ 3 / (Real.pi * |s - t| ^ 2) :=
          div_le_div_of_nonneg_right hnum hden_pos.le
      _ = Real.pi ^ 2 * |s - t| := by
          field_simp [Real.pi_ne_zero, hst_ne]

/-- Joint continuity of `(s, t) ↦ goeSineD s t`. -/
theorem continuous_goeSineD : Continuous (Function.uncurry goeSineD) := by
  rw [continuous_iff_continuousAt]
  intro ⟨s, t⟩
  by_cases hst : s = t
  · subst hst
    rw [ContinuousAt, Function.uncurry_apply_pair, goeSineD_self, Metric.tendsto_nhds]
    intro ε hε
    rw [Metric.eventually_nhds_iff]
    refine ⟨ε / (2 * Real.pi ^ 2), by positivity, fun ⟨s', t'⟩ hdist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, Function.uncurry_apply_pair]
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hdist
    have hst' : |s' - t'| < ε / Real.pi ^ 2 := by
      have h1 : |s' - t'| ≤ |s' - s| + |s - t'| := abs_sub_le s' s t'
      have hhalf : ε / (2 * Real.pi ^ 2) + ε / (2 * Real.pi ^ 2) = ε / Real.pi ^ 2 := by ring
      rw [abs_sub_comm s t'] at h1
      dsimp only at hdist
      linarith [hdist.1, hdist.2, hhalf]
    calc |goeSineD s' t'| ≤ Real.pi ^ 2 * |s' - t'| := abs_goeSineD_le s' t'
      _ < Real.pi ^ 2 * (ε / Real.pi ^ 2) := by gcongr
      _ = ε := by field_simp [Real.pi_ne_zero]
  · have hopen : IsOpen {p : ℝ × ℝ | p.1 ≠ p.2} := by
      have heq : {p : ℝ × ℝ | p.1 ≠ p.2} =
          (fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' ({0}ᶜ) := by
        ext p; simp [sub_ne_zero]
      rw [heq]
      exact isOpen_compl_singleton.preimage (continuous_fst.sub continuous_snd)
    have hmem : (s, t) ∈ {p : ℝ × ℝ | p.1 ≠ p.2} := hst
    let g : ℝ × ℝ → ℝ := fun p ↦
      (Real.pi * (p.1 - p.2) * Real.cos (Real.pi * (p.1 - p.2)) -
        Real.sin (Real.pi * (p.1 - p.2))) / (Real.pi * (p.1 - p.2) ^ 2)
    have hg : ContinuousOn g {p : ℝ × ℝ | p.1 ≠ p.2} := by
      refine ContinuousOn.div ?_ ?_ fun p hp ↦
        mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hp))
      · fun_prop
      · fun_prop
    have hcongr : Function.uncurry goeSineD =ᶠ[𝓝 (s, t)] g := by
      filter_upwards [hopen.mem_nhds hmem] with p hp
      exact goeSineD_of_ne hp
    exact (hg.continuousAt (hopen.mem_nhds hmem)).congr hcongr.symm

/-- Right partial derivative of `goeSineS`: `∂_t S(s, t) = -D(s, t)`. -/
theorem hasDerivAt_goeSineS_right (s t : ℝ) :
    HasDerivAt (goeSineS s) (-goeSineD s t) t := by
  by_cases hst : s = t
  · subst hst
    rw [goeSineD_self, neg_zero, hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
    intro ε hε
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨ε / Real.pi ^ 2, by positivity, fun h hh_dist hh_mem ↦ ?_⟩
    have hh0 : h ≠ 0 := hh_mem
    have hsin_le : |Real.sin (Real.pi * h) - Real.pi * h| ≤ (Real.pi * |h|) ^ 3 := by
      let g : ℝ → ℝ := fun u ↦ Real.sin u - u
      have hdg : ∀ u : ℝ, HasDerivAt g (Real.cos u - 1) u := fun u ↦
        (Real.hasDerivAt_sin u).sub (hasDerivAt_id' u)
      have hbd : ∀ u ∈ Set.uIcc 0 (Real.pi * h), ‖Real.cos u - 1‖ ≤ (Real.pi * |h|) ^ 2 :=
        fun u hu ↦ by
          rw [Real.norm_eq_abs, abs_sub_comm]
          have h1cos : 1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := by
            have hc := Real.cos_sq_add_sin_sq (u / 2)
            have h2 := Real.cos_two_mul (u / 2)
            rw [show 2 * (u / 2) = u by ring] at h2
            linarith
          have hu_le : |u| ≤ Real.pi * |h| := by
            have := abs_le.mp (show |u| ≤ |Real.pi * h| by
              rcases le_total 0 (Real.pi * h) with hp | hp
              · rw [Set.uIcc_of_le hp] at hu
                rw [abs_of_nonneg hu.1, abs_of_nonneg hp]; exact hu.2
              · rw [Set.uIcc_of_ge hp] at hu
                rw [abs_of_nonpos hu.2, abs_of_nonpos hp]; linarith [hu.1])
            rw [abs_mul, abs_of_pos Real.pi_pos] at this
            exact abs_le.mpr this
          have hsin_u : |Real.sin (u / 2)| ≤ |u / 2| := by
            simpa using Real.abs_sin_sub_sin_le (u / 2) 0
          have hsq : Real.sin (u / 2) ^ 2 ≤ (u / 2) ^ 2 := by
            rw [← sq_abs (Real.sin (u / 2)), ← sq_abs (u / 2)]
            exact pow_le_pow_left₀ (abs_nonneg _) hsin_u 2
          have hnn : 0 ≤ 1 - Real.cos u := sub_nonneg.mpr (Real.cos_le_one u)
          rw [abs_of_nonneg hnn, h1cos]
          calc 2 * Real.sin (u / 2) ^ 2 ≤ 2 * (u / 2) ^ 2 := by gcongr
            _ = (1 / 2) * |u| ^ 2 := by rw [sq_abs]; ring
            _ ≤ 1 * (Real.pi * |h|) ^ 2 := by gcongr; norm_num
            _ = (Real.pi * |h|) ^ 2 := one_mul _
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := g) (f' := fun u ↦ Real.cos u - 1) (s := Set.uIcc 0 (Real.pi * h))
        (x := 0) (y := Real.pi * h) (C := (Real.pi * |h|) ^ 2)
        (fun u _ ↦ (hdg u).hasDerivWithinAt) hbd (convex_uIcc 0 (Real.pi * h))
        Set.left_mem_uIcc Set.right_mem_uIcc
      have hg0 : g 0 = 0 := by simp [g]
      rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_pos Real.pi_pos] at hmvt
      calc |Real.sin (Real.pi * h) - Real.pi * h| ≤ (Real.pi * |h|) ^ 2 * (Real.pi * |h|) := hmvt
        _ = (Real.pi * |h|) ^ 3 := by ring
    have hsne : s ≠ s + h := fun heq ↦ hh0 (by linarith)
    rw [Real.dist_eq, sub_zero, smul_eq_mul, goeSineS_def, goeSineS_def, sineKernel_self,
      sineKernel_of_ne hsne]
    have heq_sin : Real.sin (Real.pi * (s - (s + h))) / (Real.pi * (s - (s + h))) =
        Real.sin (Real.pi * h) / (Real.pi * h) := by
      have : s - (s + h) = -h := by ring
      rw [this, mul_neg, Real.sin_neg]; ring
    rw [heq_sin, show h⁻¹ * (Real.sin (Real.pi * h) / (Real.pi * h) - 1) =
        (Real.sin (Real.pi * h) - Real.pi * h) / (Real.pi * h ^ 2) by
      field_simp [hh0, Real.pi_ne_zero]]
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_pow]
    have hh_abs_lt : |h| < ε / Real.pi ^ 2 := by simpa [Real.dist_eq] using hh_dist
    have hden_pos : 0 < Real.pi * |h| ^ 2 :=
      mul_pos Real.pi_pos (sq_pos_of_ne_zero (abs_ne_zero.mpr hh0))
    calc |Real.sin (Real.pi * h) - Real.pi * h| / (Real.pi * |h| ^ 2)
        ≤ (Real.pi * |h|) ^ 3 / (Real.pi * |h| ^ 2) :=
          div_le_div_of_nonneg_right hsin_le hden_pos.le
      _ = Real.pi ^ 2 * |h| := by field_simp [Real.pi_ne_zero, abs_ne_zero.mpr hh0]
      _ < Real.pi ^ 2 * (ε / Real.pi ^ 2) := by gcongr
      _ = ε := by field_simp [Real.pi_ne_zero]
  · have hopen : IsOpen {t' : ℝ | s ≠ t'} := by
      have heq : {t' : ℝ | s ≠ t'} = (fun t' : ℝ ↦ s - t') ⁻¹' ({0}ᶜ) := by
        ext t'; simp [sub_ne_zero]
      rw [heq]
      exact isOpen_compl_singleton.preimage (continuous_const.sub continuous_id)
    have hmem : t ∈ {t' : ℝ | s ≠ t'} := hst
    have hnum : HasDerivAt (fun t' : ℝ ↦ Real.sin (Real.pi * (s - t')))
        (Real.cos (Real.pi * (s - t)) * (-Real.pi)) t := by
      have harg : HasDerivAt (fun t' : ℝ ↦ Real.pi * (s - t')) (-Real.pi) t := by
        simpa using ((hasDerivAt_id' t).const_sub s).const_mul Real.pi
      exact (Real.hasDerivAt_sin _).comp t harg
    have hden : HasDerivAt (fun t' : ℝ ↦ Real.pi * (s - t')) (-Real.pi) t := by
      simpa using ((hasDerivAt_id' t).const_sub s).const_mul Real.pi
    have hden_ne : Real.pi * (s - t) ≠ 0 := mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hst)
    have hquot := hnum.div hden hden_ne
    have hev : goeSineS s =ᶠ[𝓝 t]
        fun t' : ℝ ↦ Real.sin (Real.pi * (s - t')) / (Real.pi * (s - t')) := by
      filter_upwards [hopen.mem_nhds hmem] with t' ht'
      rw [goeSineS_def, sineKernel_of_ne ht']
    refine (hquot.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [goeSineD_of_ne hst]
    field_simp [hden_ne, Real.pi_ne_zero, sub_ne_zero.mpr hst]
    ring

/-- Smooth `(2, 1)` entry `I^{\text{smooth}}(s, t) = ∫ u in t..s, S(u, t)`. -/
def goeSineISmooth (s t : ℝ) : ℝ :=
  ∫ u in t..s, goeSineS u t

/-- Definitional expansion of `ProbabilityTheory.goeSineISmooth`. -/
theorem goeSineISmooth_def (s t : ℝ) :
    goeSineISmooth s t = ∫ u in t..s, goeSineS u t := rfl

/-- Translation-invariant reduction `goeSineISmooth s t = ∫ w in 0..(s - t), sineKernel w 0`. -/
theorem goeSineISmooth_eq_zero_sub (s t : ℝ) :
    goeSineISmooth s t = ∫ w in (0 : ℝ)..(s - t), sineKernel w 0 := by
  rw [goeSineISmooth]
  have heq : (fun u : ℝ ↦ goeSineS u t) = fun u ↦ sineKernel (u - t) 0 := by
    ext u
    rw [goeSineS_def]
    by_cases hut : u = t
    · subst hut; simp [sineKernel_self]
    · have h0 : u - t ≠ 0 := sub_ne_zero.mpr hut
      rw [sineKernel_of_ne hut, sineKernel_of_ne h0, sub_zero]
  rw [heq]
  have hcomp := intervalIntegral.integral_comp_sub_right (fun w : ℝ ↦ sineKernel w 0) t
    (a := t) (b := s)
  simpa only [sub_self] using hcomp

/-- Antisymmetry of `goeSineISmooth`: `I^{\text{smooth}}(t, s) = -I^{\text{smooth}}(s, t)`. -/
theorem goeSineISmooth_swap (s t : ℝ) : goeSineISmooth t s = -goeSineISmooth s t := by
  rw [goeSineISmooth_eq_zero_sub t s, goeSineISmooth_eq_zero_sub s t]
  have heven : ∀ w : ℝ, sineKernel (-w) 0 = sineKernel w 0 := fun w ↦ by
    by_cases hw : w = 0
    · subst hw; simp
    · rw [sineKernel_of_ne (neg_ne_zero.mpr hw), sineKernel_of_ne hw, sub_zero, sub_zero]
      rw [show Real.pi * -w = -(Real.pi * w) by ring, Real.sin_neg]
      ring
  have h2 : ∫ w in (0 : ℝ)..(s - t), sineKernel (-w) 0 =
      ∫ w in (0 : ℝ)..(s - t), sineKernel w 0 :=
    intervalIntegral.integral_congr fun w _ ↦ heven w
  have hneg := intervalIntegral.integral_comp_neg (fun w : ℝ ↦ sineKernel w 0)
    (a := 0) (b := s - t)
  simp only [neg_zero] at hneg
  rw [← h2, hneg, intervalIntegral.integral_symm 0 (-(s - t)), show -(s - t) = t - s by ring,
    neg_neg]

/-- Joint continuity of `(s, t) ↦ goeSineISmooth s t`. -/
theorem continuous_goeSineISmooth : Continuous (Function.uncurry goeSineISmooth) := by
  have heq : Function.uncurry goeSineISmooth =
      (fun x : ℝ ↦ ∫ w in (0 : ℝ)..x, sineKernel w 0) ∘
        (fun p : ℝ × ℝ ↦ p.1 - p.2) := by
    ext ⟨s, t⟩
    exact goeSineISmooth_eq_zero_sub s t
  rw [heq]
  refine Continuous.comp ?_ (continuous_fst.sub continuous_snd)
  have hcont : Continuous (fun w : ℝ ↦ sineKernel w 0) :=
    continuous_sineKernel.comp (continuous_id.prodMk continuous_const)
  exact intervalIntegral.continuous_primitive (fun a b ↦ hcont.intervalIntegrable a b) 0

/-- Full `(2, 1)` entry `I(s, t) = I^{\text{smooth}}(s, t) - skewSign (s - t)`. -/
def goeSineI (s t : ℝ) : ℝ :=
  goeSineISmooth s t - skewSign (s - t)

/-- Definitional expansion of `ProbabilityTheory.goeSineI`. -/
theorem goeSineI_def (s t : ℝ) :
    goeSineI s t = goeSineISmooth s t - skewSign (s - t) := rfl

/-- Antisymmetry of `goeSineI`: `I(t, s) = -I(s, t)`. -/
theorem goeSineI_swap (s t : ℝ) : goeSineI t s = -goeSineI s t := by
  rw [goeSineI_def, goeSineI_def, goeSineISmooth_swap s t,
    show t - s = -(s - t) by ring, skewSign_neg]
  ring

end ProbabilityTheory

end
