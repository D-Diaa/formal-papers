/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.GeneralizedDrazin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Canonical Splitting, Preimage Invariance, and Defect Dichotomies for Generalized Drazin Operators

Uniqueness of the topological generalized Drazin splitting, the Mbekhta--Daji\'c--Koliha
characterization of generalized Drazin invertibility via topological complementarity of
$\mathcal{K}(T)$ and $\mathcal{H}_0(T)$, Drazin canonical subspace identifications,
preimage invariance of $\mathcal{K}(T) + \mathcal{H}_0(T)$ and
$\mathcal{K}(T) + \mathcal{N}^\infty(T)$ under $T - \lambda I$, and zero-or-infinity defect
dichotomies over algebraically closed normed fields.

## Main declarations

* Splitting uniqueness & Mbekhta--Daji\'c--Koliha characterization:
  `ContinuousLinearMap.eq_analyticCore_of_isTopCompl_isUnit_isQuasinilpotent`,
  `ContinuousLinearMap.eq_quasinilpotentPart_of_isTopCompl_isUnit_isQuasinilpotent`,
  `ContinuousLinearMap.isQuasinilpotent_restrict_quasinilpotentPart_of_isClosed`,
  `ContinuousLinearMap.isUnit_restrict_analyticCore_of_isClosed_of_disjoint`,
  `ContinuousLinearMap.isGeneralizedDrazinInvertible_iff_isTopCompl_analyticCore_quasinilpotentPart`
  (canonical topological splitting equivalence).
* Drazin canonical subspace identifications:
  `IsDrazinInvertible.analyticCore_eq_range_pow`,
  `IsDrazinInvertible.analyticCore_eq_hyperrange`,
  `IsDrazinInvertible.quasinilpotentPart_eq_ker_pow`,
  `IsDrazinInvertible.quasinilpotentPart_eq_hyperkernel`.
* Preimage invariance under $T - c I$:
  `ContinuousLinearMap.exists_mem_quasinilpotentPart_sub_smul_eq`,
  `ContinuousLinearMap.exists_mem_hyperkernel_sub_smul_eq`,
  `ContinuousLinearMap.mem_analyticCore_of_sub_smul_mem`,
  `ContinuousLinearMap.comap_sub_smul_analyticCore_sup_quasinilpotentPart`,
  `ContinuousLinearMap.comap_sub_smul_analyticCore_sup_hyperkernel`.
* Zero-or-infinity defect dichotomies:
  `ContinuousLinearMap.map_analyticCore_inf_quasinilpotentPart`,
  `ContinuousLinearMap.finite_analyticCore_inf_quasinilpotentPart_iff`,
  `ContinuousLinearMap.finite_quotient_analyticCore_sup_quasinilpotentPart_iff`,
  `ContinuousLinearMap.finite_analyticCore_inf_hyperkernel_iff`,
  `ContinuousLinearMap.finite_quotient_analyticCore_sup_hyperkernel_iff`.
* Concrete witnesses on `ℂ`, `ℂ × ℂ`, and `ℕ →ᵇ ℂ`.
-/

@[expose] public section

open Filter Topology
open scoped BoundedContinuousFunction

namespace ContinuousLinearMap

/-! ### Private helpers -/

section PrivateHelpers

variable {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma tendsto_const_rpow_inv_nat {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ a ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
  simpa [Function.comp_def] using
    ((Real.continuous_const_rpow ha.ne').tendsto' 0 1 (Real.rpow_zero _)).comp
      tendsto_inv_atTop_nhds_zero_nat

private lemma coe_pow_restrict_apply {T : X →L[𝕜] X} {p : Submodule 𝕜 X} (hp : ∀ x ∈ p, T x ∈ p)
    (n : ℕ) (x : p) : (((T.restrict hp) ^ n) x : X) = (T ^ n) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', _root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp,
      coe_restrict_apply, ih]

private lemma toLinearMap_pow_eq (T : X →L[𝕜] X) (n : ℕ) :
    (T ^ n).toLinearMap = T.toLinearMap ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, toLinearMap_mul, ih]

private lemma pow_apply_eq_toLinearMap_pow (T : X →L[𝕜] X) (n : ℕ) (x : X) :
    (T ^ n) x = (T.toLinearMap ^ n) x := by
  rw [← toLinearMap_pow_eq]; rfl

private lemma projectionOntoL_apply_apply {T : X →L[𝕜] X} {M N : Submodule 𝕜 X}
    (hMN : M.IsTopCompl N) (hM : ∀ x ∈ M, T x ∈ M) (hN : ∀ x ∈ N, T x ∈ N) (x : X) :
    M.projectionOntoL N hMN (T x) = T.restrict hM (M.projectionOntoL N hMN x) := by
  have hsplit : x = (M.projectionOntoL N hMN x : X) + (N.projectionOntoL M hMN.symm x : X) :=
    (Submodule.projectionL_add_projectionL_eq_self hMN x).symm
  conv_lhs => rw [hsplit]
  rw [map_add, map_add,
    Submodule.projectionOntoL_apply_eq_zero_of_mem_right hMN
      (hN _ (N.projectionOntoL M hMN.symm x).2),
    add_zero]
  exact Submodule.projectionOntoL_apply_left hMN (T.restrict hM (M.projectionOntoL N hMN x))

private lemma projectionOntoL_pow_apply {T : X →L[𝕜] X} {M N : Submodule 𝕜 X}
    (hMN : M.IsTopCompl N) (hM : ∀ x ∈ M, T x ∈ M) (hN : ∀ x ∈ N, T x ∈ N) (n : ℕ) (x : X) :
    M.projectionOntoL N hMN ((T ^ n) x) = ((T.restrict hM) ^ n) (M.projectionOntoL N hMN x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', _root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp,
      projectionOntoL_apply_apply hMN hM hN, ih]

private lemma exists_norm_pow_apply_le {T : X →L[𝕜] X} {h : X} (hh : h ∈ T.quasinilpotentPart)
    {r : ℝ} (hr : 0 < r) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖(T ^ n) h‖ ≤ C * r ^ n := by
  have hlt : ∀ᶠ n : ℕ in atTop, ‖(T ^ n) h‖ / r ^ n ≤ 1 := by
    filter_upwards [hh.eventually_le_const hr, eventually_ne_atTop 0] with n hn hn0
    rwa [div_le_one (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_inv_le_iff_of_pos (by positivity) hr.le (by positivity)]
  obtain ⟨C, hC⟩ := (isBoundedUnder_of_eventually_le hlt).bddAbove_range
  refine ⟨max C 0, le_max_right _ _, fun n ↦ ?_⟩
  exact (div_le_iff₀ (by positivity)).mp ((hC ⟨n, rfl⟩).trans (le_max_left _ _))

private lemma mem_quasinilpotentPart_of_forall_pos {T : X →L[𝕜] X} {u : X}
    (hu : ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖(T ^ n) u‖ ≤ C * r ^ n) :
    u ∈ T.quasinilpotentPart := by
  rw [mem_quasinilpotentPart_iff, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨C, _, hC⟩ := hu (ε / 2) (half_pos hε)
  set C₁ : ℝ := max C 1
  have hC₁ : 0 < C₁ := by positivity
  have hlim : Tendsto (fun n : ℕ ↦ C₁ ^ (n : ℝ)⁻¹ * (ε / 2)) atTop (𝓝 (ε / 2)) := by
    simpa using (tendsto_const_rpow_inv_nat hC₁).mul_const (ε / 2)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hlim.eventually_lt_const (by linarith : ε / 2 < ε)).and (eventually_ne_atTop 0))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hlt, hn0⟩ := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  calc ‖(T ^ n) u‖ ^ (n : ℝ)⁻¹
      ≤ (C₁ * (ε / 2) ^ n) ^ (n : ℝ)⁻¹ := by
        gcongr
        exact (hC n).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity))
    _ = C₁ ^ (n : ℝ)⁻¹ * (ε / 2) := by
        rw [Real.mul_rpow hC₁.le (by positivity), Real.pow_rpow_inv_natCast (by positivity) hn0]
    _ < ε := hlt

end PrivateHelpers

/-! ### 1. Uniqueness and Mbekhta--Daji\'c--Koliha canonical topological splitting -/

section CanonicalSplittingUniqueness

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Uniqueness of the invertible summand**: in any $T$-invariant topological direct-sum
decomposition $X = M \oplus N$ with $T|_M$ invertible and $T|_N$ quasinilpotent, $M$ equals the
analytic core $\mathcal{K}(T)$. -/
theorem eq_analyticCore_of_isTopCompl_isUnit_isQuasinilpotent {T : X →L[𝕜] X}
    {M N : Submodule 𝕜 X} (hMN : M.IsTopCompl N) {hM : ∀ x ∈ M, T x ∈ M}
    {hN : ∀ x ∈ N, T x ∈ N} (hunit : IsUnit (T.restrict hM))
    (hqn : IsQuasinilpotent (T.restrict hN)) : M = T.analyticCore := by
  apply le_antisymm
  · intro x hx
    let u := hunit.unit
    have hu : (u : M →L[𝕜] M) = T.restrict hM := hunit.unit_spec
    let v : M →L[𝕜] M := ↑u⁻¹
    refine ⟨fun n ↦ ((v ^ n) ⟨x, hx⟩ : X), ‖v‖ + 1, by positivity, rfl, fun n ↦ ?_, fun n ↦ ?_⟩
    · change ((T.restrict hM * v ^ (n + 1)) ⟨x, hx⟩ : X) = ((v ^ n) ⟨x, hx⟩ : X)
      rw [← hu, pow_succ', ← mul_assoc, u.mul_inv, one_mul]
    · cases n with
      | zero => simp
      | succ n =>
        calc ‖((v ^ (n + 1)) ⟨x, hx⟩ : X)‖
            ≤ ‖v ^ (n + 1)‖ * ‖(⟨x, hx⟩ : M)‖ := le_opNorm (v ^ (n + 1)) ⟨x, hx⟩
          _ ≤ ‖v‖ ^ (n + 1) * ‖x‖ :=
              mul_le_mul_of_nonneg_right (norm_pow_le' v (Nat.succ_pos n)) (norm_nonneg _)
          _ ≤ (‖v‖ + 1) ^ (n + 1) * ‖x‖ := by gcongr; linarith
  · rintro x ⟨w, c, hc, hw0, hwT, hwb⟩
    have hpow : ∀ n : ℕ, (T ^ n) (w n) = x := by
      intro n
      induction n with
      | zero => exact hw0
      | succ n ih => rw [pow_succ, _root_.mul_apply_eq_comp, hwT n, ih]
    let Q := N.projectionOntoL M hMN.symm
    have hr : gelfandRadius (T.restrict hN) < (2 * c)⁻¹ := by
      rw [hqn]; positivity
    obtain ⟨C, hCpos, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt (T.restrict hN) hr
    have hQx_le : ∀ n : ℕ, ‖Q x‖ ≤ (C * ‖Q‖ * ‖x‖) * (2⁻¹ : ℝ) ^ n := fun n ↦ by
      have hQeq : Q x = ((T.restrict hN) ^ n) (Q (w n)) := by
        rw [← hpow n, projectionOntoL_pow_apply hMN.symm hN hM n (w n)]
      calc ‖Q x‖
          = ‖((T.restrict hN) ^ n) (Q (w n))‖ := congrArg norm hQeq
        _ ≤ ‖(T.restrict hN) ^ n‖ * ‖Q (w n)‖ := le_opNorm _ _
        _ ≤ (C * ((2 * c)⁻¹) ^ n) * (‖Q‖ * (c ^ n * ‖x‖)) := by
            gcongr
            · exact hC n
            · exact (le_opNorm Q (w n)).trans
                (mul_le_mul_of_nonneg_left (hwb n) (opNorm_nonneg Q))
        _ = (C * ‖Q‖ * ‖x‖) * (((2 * c)⁻¹) ^ n * c ^ n) := by ring
        _ = (C * ‖Q‖ * ‖x‖) * (2⁻¹ : ℝ) ^ n := by
            have hmul_c : (2 * c)⁻¹ * c = (2⁻¹ : ℝ) := by
              rw [mul_inv, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
            rw [← mul_pow, hmul_c]
    have hlim : Tendsto (fun n : ℕ ↦ (C * ‖Q‖ * ‖x‖) * (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (by norm_num : (2⁻¹ : ℝ) < 1)).const_mul (C * ‖Q‖ * ‖x‖)
    have hzero : ‖Q x‖ ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim (.of_forall hQx_le)
    exact (Submodule.projectionOntoL_apply_eq_zero_iff hMN.symm).mp
      (norm_le_zero_iff.mp hzero)

/-- **Uniqueness of the quasinilpotent summand**: in any $T$-invariant topological direct-sum
decomposition $X = M \oplus N$ with $T|_M$ invertible and $T|_N$ quasinilpotent, $N$ equals the
quasinilpotent part $\mathcal{H}_0(T)$. -/
theorem eq_quasinilpotentPart_of_isTopCompl_isUnit_isQuasinilpotent {T : X →L[𝕜] X}
    {M N : Submodule 𝕜 X} (hMN : M.IsTopCompl N) {hM : ∀ x ∈ M, T x ∈ M}
    {hN : ∀ x ∈ N, T x ∈ N} (hunit : IsUnit (T.restrict hM))
    (hqn : IsQuasinilpotent (T.restrict hN)) : N = T.quasinilpotentPart := by
  apply le_antisymm
  · intro y hy
    rw [mem_quasinilpotentPart_iff]
    simpa [coe_pow_restrict_apply hN] using hqn.tendsto_norm_pow_apply_rpow ⟨y, hy⟩
  · intro x hx
    let P := M.projectionOntoL N hMN
    let u := hunit.unit
    have hu : (u : M →L[𝕜] M) = T.restrict hM := hunit.unit_spec
    let v : M →L[𝕜] M := ↑u⁻¹
    refine (Submodule.projectionOntoL_apply_eq_zero_iff hMN).mp ?_
    by_contra hPx
    have hpos : 0 < ‖P x‖ := norm_pos_iff.mpr hPx
    have hlhs : Tendsto (fun n : ℕ ↦ ‖P x‖ ^ (n : ℝ)⁻¹) atTop (𝓝 1) :=
      tendsto_const_rpow_inv_nat hpos
    have hP1 : 0 < ‖P‖ + 1 := by positivity
    have hrhs : Tendsto
        (fun n : ℕ ↦ (‖v‖ + 1) * (‖P‖ + 1) ^ (n : ℝ)⁻¹ * ‖(T ^ n) x‖ ^ (n : ℝ)⁻¹)
        atTop (𝓝 0) := by
      simpa using (((tendsto_const_rpow_inv_nat hP1).const_mul (‖v‖ + 1)).mul hx)
    have hle : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto hlhs hrhs <| by
      filter_upwards [eventually_ne_atTop 0] with n hn
      have hvu : v ^ n * (u : M →L[𝕜] M) ^ n = 1 := by
        have hcomm : Commute v (u : M →L[𝕜] M) := by
          rw [Commute, SemiconjBy, u.inv_mul, u.mul_inv]
        rw [← hcomm.mul_pow, u.inv_mul, one_pow]
      have hrec : P x = (v ^ n) (P ((T ^ n) x)) := by
        rw [projectionOntoL_pow_apply hMN hM hN n x, ← hu, ← _root_.mul_apply_eq_comp, hvu]
        rfl
      have hbound : ‖P x‖ ≤ (‖v‖ + 1) ^ n * (‖P‖ + 1) * ‖(T ^ n) x‖ := by
        calc ‖P x‖
            = ‖(v ^ n) (P ((T ^ n) x))‖ := congrArg norm hrec
          _ ≤ ‖v ^ n‖ * ‖P ((T ^ n) x)‖ := le_opNorm _ _
          _ ≤ ‖v‖ ^ n * (‖P‖ * ‖(T ^ n) x‖) :=
              mul_le_mul (norm_pow_le' v (Nat.pos_of_ne_zero hn)) (le_opNorm P _)
                (norm_nonneg _) (by positivity)
          _ ≤ (‖v‖ + 1) ^ n * ((‖P‖ + 1) * ‖(T ^ n) x‖) := by gcongr <;> linarith
          _ = (‖v‖ + 1) ^ n * (‖P‖ + 1) * ‖(T ^ n) x‖ := by ring
      calc ‖P x‖ ^ (n : ℝ)⁻¹
          ≤ ((‖v‖ + 1) ^ n * (‖P‖ + 1) * ‖(T ^ n) x‖) ^ (n : ℝ)⁻¹ := by gcongr
        _ = ((‖v‖ + 1) ^ n * (‖P‖ + 1)) ^ (n : ℝ)⁻¹ * ‖(T ^ n) x‖ ^ (n : ℝ)⁻¹ :=
            Real.mul_rpow (by positivity) (norm_nonneg _)
        _ = (‖v‖ + 1) * (‖P‖ + 1) ^ (n : ℝ)⁻¹ * ‖(T ^ n) x‖ ^ (n : ℝ)⁻¹ := by
            rw [Real.mul_rpow (by positivity) hP1.le,
              Real.pow_rpow_inv_natCast (by positivity) hn]
    linarith

/-- If $T \in \mathcal{B}(X)$ is generalized Drazin invertible, then $\mathcal{K}(T)$ and
$\mathcal{H}_0(T)$ are topological complements in $X$. -/
theorem IsGeneralizedDrazinInvertible.isTopCompl
    {T : X →L[𝕜] X} (hT : T.IsGeneralizedDrazinInvertible) :
    T.analyticCore.IsTopCompl T.quasinilpotentPart := by
  obtain ⟨M, N, hMN, hM, hN, hunit, hqn⟩ := hT
  rwa [← eq_analyticCore_of_isTopCompl_isUnit_isQuasinilpotent hMN hunit hqn,
    ← eq_quasinilpotentPart_of_isTopCompl_isUnit_isQuasinilpotent hMN hunit hqn]

/-- The kernel $\ker(T)$ is contained in the hyperkernel $\mathcal{N}^\infty(T)$. -/
theorem ker_le_hyperkernel (T : X →L[𝕜] X) : LinearMap.ker T.toLinearMap ≤ T.hyperkernel :=
  fun x hx ↦ mem_hyperkernel_iff.mpr ⟨1, by simpa using LinearMap.mem_ker.mp hx⟩

/-- The kernel $\ker(T)$ is contained in the quasinilpotent part $\mathcal{H}_0(T)$. -/
theorem ker_le_quasinilpotentPart (T : X →L[𝕜] X) :
    LinearMap.ker T.toLinearMap ≤ T.quasinilpotentPart :=
  (T.ker_le_hyperkernel).trans T.hyperkernel_le_quasinilpotentPart

end CanonicalSplittingUniqueness

section MbekhtaDajicKoliha

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

/-- On a Banach space $X$, if $\mathcal{H}_0(T)$ is closed, then the restriction of $T$ to
$\mathcal{H}_0(T)$ is quasinilpotent (by the Banach--Steinhaus theorem). -/
theorem isQuasinilpotent_restrict_quasinilpotentPart_of_isClosed {T : X →L[𝕜] X}
    (hclosed : IsClosed (T.quasinilpotentPart : Set X)) :
    IsQuasinilpotent (T.restrict T.mapsTo_quasinilpotentPart) := by
  let T₀ := T.restrict T.mapsTo_quasinilpotentPart
  have : CompleteSpace T.quasinilpotentPart := hclosed.completeSpace_coe
  rw [isQuasinilpotent_iff]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (gelfandRadius_nonneg T₀)
  rw [zero_add]
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm 𝕜 ε⁻¹
  have hc_pos : 0 < ‖c‖ := (inv_pos.mpr hε).trans hc
  have hcinv_le : ‖c‖⁻¹ ≤ ε := ((inv_lt_comm₀ hε hc_pos).mp hc).le
  have hpt : ∀ x : T.quasinilpotentPart, ∃ C : ℝ, ∀ n : ℕ, ‖((c • T₀) ^ n) x‖ ≤ C := fun x ↦ by
    obtain ⟨C, hC0, hC⟩ := exists_norm_pow_apply_le x.2 (inv_pos.mpr hc_pos)
    refine ⟨C, fun n ↦ ?_⟩
    rw [smul_pow, smul_apply, norm_smul, norm_pow]
    change ‖c‖ ^ n * ‖((T₀ ^ n) x : X)‖ ≤ C
    rw [coe_pow_restrict_apply T.mapsTo_quasinilpotentPart n x]
    calc ‖c‖ ^ n * ‖(T ^ n) x.1‖
        ≤ ‖c‖ ^ n * (C * (‖c‖⁻¹) ^ n) := mul_le_mul_of_nonneg_left (hC n) (by positivity)
      _ = C * (‖c‖ * ‖c‖⁻¹) ^ n := by rw [mul_pow]; ring
      _ = C := by rw [mul_inv_cancel₀ hc_pos.ne', one_pow, mul_one]
  obtain ⟨C, hC⟩ := banach_steinhaus hpt
  refine (gelfandRadius_le_of_bound (C := C) (inv_nonneg.mpr (norm_nonneg c)) fun n ↦ ?_).trans
    hcinv_le
  have hnorm : ‖(c • T₀) ^ n‖ = ‖c‖ ^ n * ‖T₀ ^ n‖ := by rw [smul_pow, norm_smul, norm_pow]
  have hle := hC n
  rw [hnorm] at hle
  calc ‖T₀ ^ n‖
      = (‖c‖ ^ n * ‖T₀ ^ n‖) * (‖c‖⁻¹) ^ n := by
        rw [mul_assoc, mul_comm ‖T₀ ^ n‖, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc_pos.ne',
          one_pow, one_mul]
    _ ≤ C * (‖c‖⁻¹) ^ n := mul_le_mul_of_nonneg_right hle (by positivity)

/-- On a Banach space $X$, if $\mathcal{K}(T)$ is closed and disjoint from $\ker(T)$, then the
restriction of $T$ to $\mathcal{K}(T)$ is invertible (by the bounded inverse theorem). -/
theorem isUnit_restrict_analyticCore_of_isClosed_of_disjoint {T : X →L[𝕜] X}
    (hclosed : IsClosed (T.analyticCore : Set X))
    (hdisj : Disjoint T.analyticCore (LinearMap.ker T.toLinearMap)) :
    IsUnit (T.restrict T.mapsTo_analyticCore) := by
  have : CompleteSpace T.analyticCore := hclosed.completeSpace_coe
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ Subtype.ext ?_, fun y ↦ ?_⟩
  · exact Submodule.disjoint_def.mp hdisj x.1 x.2 (LinearMap.mem_ker.mpr (congrArg Subtype.val hx))
  · have hy : y.1 ∈ T.analyticCore.map T.toLinearMap := by rw [T.map_analyticCore]; exact y.2
    obtain ⟨x, hx, hTx⟩ := hy
    exact ⟨⟨x, hx⟩, Subtype.ext hTx⟩

/-- **Mbekhta--Daji\'c--Koliha characterization**: on a Banach space $X$, a bounded linear
operator $T \in \mathcal{B}(X)$ is generalized Drazin invertible iff $\mathcal{K}(T)$ and
$\mathcal{H}_0(T)$ are topological complements in $X$. -/
theorem isGeneralizedDrazinInvertible_iff_isTopCompl_analyticCore_quasinilpotentPart
    {T : X →L[𝕜] X} :
    T.IsGeneralizedDrazinInvertible ↔ T.analyticCore.IsTopCompl T.quasinilpotentPart := by
  refine ⟨IsGeneralizedDrazinInvertible.isTopCompl, fun htop ↦ ?_⟩
  exact ⟨T.analyticCore, T.quasinilpotentPart, htop, T.mapsTo_analyticCore,
    T.mapsTo_quasinilpotentPart,
    isUnit_restrict_analyticCore_of_isClosed_of_disjoint htop.isClosed
      (htop.isCompl.disjoint.mono_right T.ker_le_quasinilpotentPart),
    isQuasinilpotent_restrict_quasinilpotentPart_of_isClosed htop.isClosed'⟩

end MbekhtaDajicKoliha

/-! ### 2. Drazin canonical subspace identifications -/

section DrazinSubspaces

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma drazin_spectral_idempotent_subspaces {T : X →L[𝕜] X} (hT : IsDrazinInvertible T) :
    let P := T * drazinInverse T
    T.analyticCore = P.range ∧ T.quasinilpotentPart = P.ker := by
  intro P
  have hinv := hT.isDrazinInverseOf_drazinInverse
  have hc : Commute T (drazinInverse T) := hinv.commute
  have hSTS : drazinInverse T * T * drazinInverse T = drazinInverse T := hinv.mul_self
  have hP_idem : IsIdempotentElem P := isIdempotentElem_mul_of_mul_self hSTS
  have hTP : Commute T P := (Commute.refl T).mul_right hc
  have hSP : Commute (drazinInverse T) P := hc.symm.mul_right (Commute.refl _)
  have hM : ∀ x ∈ P.range, T x ∈ P.range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨T x, by change (P * T) x = (T * P) x; rw [hTP.eq]⟩
  have hSM : ∀ x ∈ P.range, drazinInverse T x ∈ P.range := by
    rintro _ ⟨x, rfl⟩
    refine ⟨drazinInverse T x, ?_⟩
    change (P * drazinInverse T) x = (drazinInverse T * P) x
    rw [hSP.eq]
  have hN : ∀ x ∈ P.ker, T x ∈ P.ker := fun x hx ↦ by
    rw [LinearMap.mem_ker] at hx ⊢
    change (P * T) x = 0
    rw [← hTP.eq, _root_.mul_apply_eq_comp]
    change T ((P : X →ₗ[𝕜] X) x) = 0
    rw [hx, map_zero]
  have hP_on_M : ∀ x : P.range, P x = x := fun ⟨x, hx⟩ ↦ by
    rcases hx with ⟨y, rfl⟩
    change (P * P) y = P y
    rw [hP_idem.eq]
  have hunit : IsUnit (T.restrict hM) :=
    ⟨⟨T.restrict hM, (drazinInverse T).restrict hSM,
      by ext x; change (T * drazinInverse T) (x : X) = x; exact hP_on_M x,
      by ext x; change (drazinInverse T * T) (x : X) = x; rw [← hc.eq]; exact hP_on_M x⟩, rfl⟩
  have hnil : IsNilpotent (T.restrict hN) := by
    refine ⟨drazinIndex T, ?_⟩
    ext y
    change (((T.restrict hN) ^ drazinIndex T) y : X) = 0
    rw [coe_pow_restrict_apply hN]
    have hpow : T ^ drazinIndex T * P = T ^ drazinIndex T := by
      calc T ^ drazinIndex T * (T * drazinInverse T)
          = T ^ drazinIndex T * (drazinInverse T * T) := by rw [hc.eq]
        _ = T ^ drazinIndex T * drazinInverse T * T := by rw [mul_assoc]
        _ = T ^ drazinIndex T := hinv.pow_mul_self
    rw [← hpow, _root_.mul_apply_eq_comp]
    change (T ^ drazinIndex T) ((P : X →ₗ[𝕜] X) y.1) = 0
    rw [LinearMap.mem_ker.mp y.2, map_zero]
  have hMN : P.range.IsTopCompl P.ker := ContinuousLinearMap.IsIdempotentElem.isTopCompl hP_idem
  have hK := eq_analyticCore_of_isTopCompl_isUnit_isQuasinilpotent hMN hunit hnil.isQuasinilpotent
  have hH :=
    eq_quasinilpotentPart_of_isTopCompl_isUnit_isQuasinilpotent hMN hunit hnil.isQuasinilpotent
  exact ⟨hK.symm, hH.symm⟩

/-- For a Drazin-invertible operator $T \in \mathcal{B}(X)$, $\mathcal{K}(T) = \mathrm{im}(T^n)$
for every $n \ge \mathrm{ind}(T)$. -/
theorem _root_.IsDrazinInvertible.analyticCore_eq_range_pow {T : X →L[𝕜] X}
    (hT : IsDrazinInvertible T) {n : ℕ} (hn : drazinIndex T ≤ n) :
    T.analyticCore = LinearMap.range (T.toLinearMap ^ n) := by
  have hinv := hT.isDrazinInverseOf_drazinInverse.mono hn
  have hc : Commute T (drazinInverse T) := hinv.commute
  have hP_idem : IsIdempotentElem (T * drazinInverse T) :=
    isIdempotentElem_mul_of_mul_self hinv.mul_self
  rw [(drazin_spectral_idempotent_subspaces hT).1]
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    cases n with
    | zero => exact ⟨(T * drazinInverse T) x, by simp⟩
    | succ m =>
      have hpow : (T * drazinInverse T) ^ (m + 1) = T * drazinInverse T :=
        hP_idem.pow_succ_eq m
      refine ⟨(drazinInverse T ^ (m + 1)) x, ?_⟩
      change (T.toLinearMap ^ (m + 1)) ((drazinInverse T ^ (m + 1)) x) = (T * drazinInverse T) x
      rw [← pow_apply_eq_toLinearMap_pow, ← _root_.mul_apply_eq_comp, ← hc.mul_pow, hpow]
  · rintro _ ⟨x, rfl⟩
    refine ⟨(T ^ n) x, ?_⟩
    change (T * drazinInverse T) ((T ^ n) x) = (T.toLinearMap ^ n) x
    rw [← pow_apply_eq_toLinearMap_pow, ← _root_.mul_apply_eq_comp]
    have hmul : T * drazinInverse T * T ^ n = T ^ n := by
      calc T * drazinInverse T * T ^ n
          = T ^ n * (T * drazinInverse T) := (((Commute.refl T).mul_right hc).symm.pow_right n).eq
        _ = T ^ n * drazinInverse T * T := by rw [hc.eq, mul_assoc]
        _ = T ^ n := hinv.pow_mul_self
    rw [hmul]

/-- For a Drazin-invertible operator $T \in \mathcal{B}(X)$, the analytic core equals the
hyperrange: $\mathcal{K}(T) = \mathcal{R}^\infty(T)$. -/
theorem _root_.IsDrazinInvertible.analyticCore_eq_hyperrange {T : X →L[𝕜] X}
    (hT : IsDrazinInvertible T) : T.analyticCore = T.hyperrange :=
  le_antisymm T.analyticCore_le_hyperrange <|
    (T.hyperrange_def ▸ iInf_le (fun n : ℕ ↦ LinearMap.range (T.toLinearMap ^ n))
      (drazinIndex T)).trans (hT.analyticCore_eq_range_pow le_rfl).ge

/-- For a Drazin-invertible operator $T \in \mathcal{B}(X)$, $\mathcal{H}_0(T) = \ker(T^n)$ for
every $n \ge \mathrm{ind}(T)$. -/
theorem _root_.IsDrazinInvertible.quasinilpotentPart_eq_ker_pow {T : X →L[𝕜] X}
    (hT : IsDrazinInvertible T) {n : ℕ} (hn : drazinIndex T ≤ n) :
    T.quasinilpotentPart = LinearMap.ker (T.toLinearMap ^ n) := by
  have hinv := hT.isDrazinInverseOf_drazinInverse.mono hn
  have hc : Commute T (drazinInverse T) := hinv.commute
  have hP_idem : IsIdempotentElem (T * drazinInverse T) :=
    isIdempotentElem_mul_of_mul_self hinv.mul_self
  rw [(drazin_spectral_idempotent_subspaces hT).2]
  apply le_antisymm
  · intro x hx
    rw [LinearMap.mem_ker, ← pow_apply_eq_toLinearMap_pow]
    have hmul : T ^ n * (T * drazinInverse T) = T ^ n := by
      calc T ^ n * (T * drazinInverse T)
          = T ^ n * drazinInverse T * T := by rw [hc.eq, mul_assoc]
        _ = T ^ n := hinv.pow_mul_self
    have hx' : (T * drazinInverse T) x = 0 := LinearMap.mem_ker.mp hx
    rw [← hmul, _root_.mul_apply_eq_comp, hx', map_zero]
  · intro x hx
    rw [LinearMap.mem_ker, ← pow_apply_eq_toLinearMap_pow] at hx
    rw [LinearMap.mem_ker]
    cases n with
    | zero =>
      have hx0 : x = 0 := by simpa using hx
      subst hx0; exact map_zero _
    | succ m =>
      have hpow : (T * drazinInverse T) ^ (m + 1) = T * drazinInverse T :=
        hP_idem.pow_succ_eq m
      change (T * drazinInverse T) x = 0
      rw [← hpow, hc.eq, hc.symm.mul_pow, _root_.mul_apply_eq_comp, hx, map_zero]

/-- For a Drazin-invertible operator $T \in \mathcal{B}(X)$, the quasinilpotent part equals the
hyperkernel: $\mathcal{H}_0(T) = \mathcal{N}^\infty(T)$. -/
theorem _root_.IsDrazinInvertible.quasinilpotentPart_eq_hyperkernel {T : X →L[𝕜] X}
    (hT : IsDrazinInvertible T) : T.quasinilpotentPart = T.hyperkernel :=
  le_antisymm
    ((hT.quasinilpotentPart_eq_ker_pow le_rfl).le.trans
      (T.hyperkernel_def ▸ le_iSup (fun n : ℕ ↦ LinearMap.ker (T.toLinearMap ^ n)) (drazinIndex T)))
    T.hyperkernel_le_quasinilpotentPart

end DrazinSubspaces

/-! ### 3. Preimage invariance under $T - c I$ -/

section PreimageInvariance

variable {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- For every nonzero scalar $c$ and every $h \in \mathcal{H}_0(T)$ on a Banach space $X$,
there exists $u \in \mathcal{H}_0(T)$ such that $(T - c I) u = h$. -/
theorem exists_mem_quasinilpotentPart_sub_smul_eq [CompleteSpace X] {T : X →L[𝕜] X} {c : 𝕜}
    (hc : c ≠ 0) {h : X} (hh : h ∈ T.quasinilpotentPart) :
    ∃ u ∈ T.quasinilpotentPart, (T - c • (1 : X →L[𝕜] X)) u = h := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  let f : ℕ → X := fun n ↦ (c⁻¹ ^ (n + 1)) • (T ^ n) h
  have hbound : ∀ r : ℝ, 0 < r → r < ‖c‖ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ j n : ℕ,
        ‖(T ^ j) (f n)‖ ≤ (‖c‖⁻¹ * C * r ^ j) * (r * ‖c‖⁻¹) ^ n := fun r hr hrc ↦ by
    obtain ⟨C, hC0, hC⟩ := exists_norm_pow_apply_le hh hr
    refine ⟨C, hC0, fun j n ↦ ?_⟩
    have hTfn : (T ^ j) (f n) = (c⁻¹ ^ (n + 1)) • (T ^ (j + n)) h := by
      dsimp only [f]
      rw [map_smul, ← _root_.mul_apply_eq_comp, ← pow_add]
    rw [hTfn, norm_smul, norm_pow, norm_inv, pow_succ']
    calc ‖c‖⁻¹ * (‖c‖⁻¹) ^ n * ‖(T ^ (j + n)) h‖
        ≤ ‖c‖⁻¹ * (‖c‖⁻¹) ^ n * (C * (r ^ j * r ^ n)) := by
          gcongr; simpa [pow_add] using hC (j + n)
      _ = (‖c‖⁻¹ * C * r ^ j) * (r * ‖c‖⁻¹) ^ n := by rw [mul_pow]; ring
  have hsum_f : Summable f := by
    obtain ⟨C, _, hC⟩ := hbound (‖c‖ / 2) (half_pos hc_pos) (half_lt_self hc_pos)
    have hq_lt : (‖c‖ / 2) * ‖c‖⁻¹ < 1 := by
      rw [div_mul_eq_mul_div, mul_inv_cancel₀ hc_pos.ne']; norm_num
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (by positivity) hq_lt).mul_left (‖c‖⁻¹ * C * 1))
      fun n ↦ ?_
    simpa using hC 0 n
  refine ⟨-∑' n : ℕ, f n, ?_, ?_⟩
  · refine mem_quasinilpotentPart_of_forall_pos fun r₀ hr₀ ↦ ?_
    set r : ℝ := min r₀ (‖c‖ / 2)
    have hr : 0 < r := lt_min hr₀ (half_pos hc_pos)
    have hrc : r < ‖c‖ := (min_le_right _ _).trans_lt (half_lt_self hc_pos)
    have hq_lt : r * ‖c‖⁻¹ < 1 := by
      calc r * ‖c‖⁻¹ < ‖c‖ * ‖c‖⁻¹ := mul_lt_mul_of_pos_right hrc (inv_pos.mpr hc_pos)
        _ = 1 := mul_inv_cancel₀ hc_pos.ne'
    obtain ⟨C, hC0, hC⟩ := hbound r hr hrc
    have hgeom : Summable (fun n : ℕ ↦ (r * ‖c‖⁻¹) ^ n) :=
      summable_geometric_of_lt_one (by positivity) hq_lt
    refine ⟨‖c‖⁻¹ * C * ∑' n : ℕ, (r * ‖c‖⁻¹) ^ n,
      mul_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg c)) hC0)
        (tsum_nonneg fun _ ↦ by positivity), fun j ↦ ?_⟩
    have hsum_j : Summable (fun n : ℕ ↦ ‖(T ^ j) (f n)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hC j)
        (hgeom.mul_left (‖c‖⁻¹ * C * r ^ j))
    rw [map_neg, norm_neg, (T ^ j).map_tsum hsum_f]
    calc ‖∑' n : ℕ, (T ^ j) (f n)‖
        ≤ ∑' n : ℕ, ‖(T ^ j) (f n)‖ := norm_tsum_le_tsum_norm hsum_j
      _ ≤ ∑' n : ℕ, (‖c‖⁻¹ * C * r ^ j) * (r * ‖c‖⁻¹) ^ n :=
          hsum_j.tsum_le_tsum (hC j) (hgeom.mul_left _)
      _ = (‖c‖⁻¹ * C * ∑' n : ℕ, (r * ‖c‖⁻¹) ^ n) * r ^ j := by rw [tsum_mul_left]; ring
      _ ≤ (‖c‖⁻¹ * C * ∑' n : ℕ, (r * ‖c‖⁻¹) ^ n) * r₀ ^ j :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le (min_le_left _ _) j)
            (mul_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg c)) hC0)
              (tsum_nonneg fun _ ↦ by positivity))
  · change T (-∑' n : ℕ, f n) - c • (-∑' n : ℕ, f n) = h
    rw [map_neg, smul_neg, sub_neg_eq_add, T.map_tsum hsum_f, ← hsum_f.tsum_const_smul c,
      (hsum_f.const_smul c).tsum_eq_zero_add]
    have hf0 : c • f 0 = h := by
      simp [f, smul_smul, mul_inv_cancel₀ hc]
    have hshift : (fun n : ℕ ↦ c • f (n + 1)) = fun n : ℕ ↦ T (f n) := by
      ext n
      dsimp only [f]
      rw [map_smul, ← _root_.mul_apply_eq_comp, ← pow_succ', smul_smul, pow_succ' c⁻¹,
        ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    rw [hf0, hshift]
    abel

/-- For every nonzero scalar $c$ and every $h \in \mathcal{N}^\infty(T)$, there exists
$u \in \mathcal{N}^\infty(T)$ such that $(T - c I) u = h$. -/
theorem exists_mem_hyperkernel_sub_smul_eq {T : X →L[𝕜] X} {c : 𝕜} (hc : c ≠ 0) {h : X}
    (hh : h ∈ T.hyperkernel) :
    ∃ u ∈ T.hyperkernel, (T - c • (1 : X →L[𝕜] X)) u = h := by
  obtain ⟨q, hq⟩ := mem_hyperkernel_iff.mp hh
  let S : X := ∑ j ∈ Finset.range q, (c⁻¹ ^ (j + 1)) • (T ^ j) h
  refine ⟨-S, mem_hyperkernel_iff.mpr ⟨q, ?_⟩, ?_⟩
  · rw [map_neg, neg_eq_zero, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, ← _root_.mul_apply_eq_comp, ← pow_add T q j, Nat.add_comm q j, pow_add T j q,
      _root_.mul_apply_eq_comp, hq, map_zero, smul_zero]
  · change T (-S) - c • (-S) = h
    rw [map_neg, smul_neg, sub_neg_eq_add, add_comm, ← sub_eq_add_neg, Finset.smul_sum, map_sum,
      ← Finset.sum_sub_distrib]
    have hterm : ∀ j : ℕ,
        c • ((c⁻¹ ^ (j + 1)) • (T ^ j) h) - T ((c⁻¹ ^ (j + 1)) • (T ^ j) h) =
          (c⁻¹ ^ j) • (T ^ j) h - (c⁻¹ ^ (j + 1)) • (T ^ (j + 1)) h := fun j ↦ by
      rw [smul_smul, pow_succ' c⁻¹, ← mul_assoc, mul_inv_cancel₀ hc, one_mul,
        map_smul, ← _root_.mul_apply_eq_comp, ← pow_succ' T j]
    simp_rw [hterm]
    rw [Finset.sum_range_sub' (fun j ↦ (c⁻¹ ^ j) • (T ^ j) h) q]
    simp [hq]

/-- Backward-chain lift for $\mathcal{K}(T)$: if $c \ne 0$ and $(T - c I) z \in \mathcal{K}(T)$,
then $z \in \mathcal{K}(T)$. -/
theorem mem_analyticCore_of_sub_smul_mem {T : X →L[𝕜] X} {c : 𝕜} (hc : c ≠ 0) {z : X}
    (hz : (T - c • (1 : X →L[𝕜] X)) z ∈ T.analyticCore) : z ∈ T.analyticCore := by
  obtain ⟨k, a, ha, hk0, hkT, hkb⟩ := hz
  let w : ℕ → X := Nat.rec z (fun n prev ↦ c⁻¹ • (prev - k (n + 1)))
  have hw0 : w 0 = z := rfl
  have hw_succ : ∀ n : ℕ, w (n + 1) = c⁻¹ • (w n - k (n + 1)) := fun _ ↦ rfl
  have hwT : ∀ n : ℕ, T (w (n + 1)) = w n := by
    intro n
    induction n with
    | zero =>
      rw [hw_succ 0, hw0, map_smul, map_sub, hkT 0, hk0]
      change c⁻¹ • (T z - (T z - c • z)) = z
      rw [sub_sub_cancel, smul_smul, inv_mul_cancel₀ hc, one_smul]
    | succ n ih =>
      rw [hw_succ (n + 1), map_smul, map_sub, ih, hkT (n + 1), ← hw_succ n]
  set b : ℝ := max a 1
  set M : ℝ := (‖c‖⁻¹ + 1) * (b + 1)
  set C : ℝ := ‖z‖ + ‖(T - c • (1 : X →L[𝕜] X)) z‖
  have hb_ge1 : 1 ≤ b := le_max_right a 1
  have hb_leM : b ≤ M := by
    dsimp only [M]
    nlinarith [inv_nonneg.mpr (norm_nonneg c), hb_ge1]
  have hw_bound : ∀ n : ℕ, ‖w n‖ ≤ C * M ^ n := by
    intro n
    induction n with
    | zero =>
      rw [hw0, pow_zero, mul_one]
      exact le_add_of_nonneg_right (norm_nonneg _)
    | succ n ih =>
      have hk_le : ‖k (n + 1)‖ ≤ C * (M ^ n * b) := by
        calc ‖k (n + 1)‖
            ≤ a ^ (n + 1) * ‖(T - c • (1 : X →L[𝕜] X)) z‖ := hkb (n + 1)
          _ ≤ b ^ (n + 1) * C :=
              mul_le_mul (pow_le_pow_left₀ ha.le (le_max_left a 1) _)
                (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _) (by positivity)
          _ = C * (b ^ n * b) := by rw [pow_succ]; ring
          _ ≤ C * (M ^ n * b) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb_leM n)
                  (by positivity))
                (by positivity)
      rw [hw_succ n, norm_smul, norm_inv]
      calc ‖c‖⁻¹ * ‖w n - k (n + 1)‖
          ≤ ‖c‖⁻¹ * (‖w n‖ + ‖k (n + 1)‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
        _ ≤ ‖c‖⁻¹ * (C * M ^ n + C * (M ^ n * b)) :=
            mul_le_mul_of_nonneg_left (add_le_add ih hk_le) (by positivity)
        _ = C * (‖c‖⁻¹ * (b + 1)) * M ^ n := by ring
        _ ≤ C * M * M ^ n := by
            have hstep : ‖c‖⁻¹ * (b + 1) ≤ M := by
              dsimp only [M]
              nlinarith [hb_ge1]
            gcongr
        _ = C * M ^ (n + 1) := by rw [pow_succ']; ring
  exact mem_analyticCore_iff_exists_const.mpr ⟨w, C, M, by positivity, by positivity,
    hw0, hwT, hw_bound⟩

private lemma comap_sub_smul_analyticCore_sup_of_inv {T : X →L[𝕜] X} {N : Submodule 𝕜 X}
    (hN_comap : N.comap T.toLinearMap = N)
    (hN_surj : ∀ c : 𝕜, c ≠ 0 → ∀ h ∈ N, ∃ u ∈ N, (T - c • (1 : X →L[𝕜] X)) u = h) (c : 𝕜) :
    (T.analyticCore ⊔ N).comap (T - c • (1 : X →L[𝕜] X)).toLinearMap = T.analyticCore ⊔ N := by
  have hN_maps : ∀ x ∈ N, T x ∈ N := fun x hx ↦ (SetLike.ext_iff.mp hN_comap x).mpr hx
  apply le_antisymm
  · intro x hx
    rw [Submodule.mem_comap, coe_coe, Submodule.mem_sup] at hx
    obtain ⟨k, hk, h, hh, hkh⟩ := hx
    by_cases hc : c = 0
    · subst hc
      have hTx : T x = k + h := by simpa using hkh.symm
      have hk_map : k ∈ T.analyticCore.map T.toLinearMap := by rw [T.map_analyticCore]; exact hk
      obtain ⟨k₁, hk₁, hk₁T⟩ := hk_map
      have hk₁T' : T k₁ = k := hk₁T
      have hsub : x - k₁ ∈ N := (SetLike.ext_iff.mp hN_comap (x - k₁)).mp <| by
        change T (x - k₁) ∈ N
        rw [map_sub, hTx, hk₁T', add_sub_cancel_left]
        exact hh
      simpa [add_sub_cancel] using Submodule.add_mem_sup hk₁ hsub
    · obtain ⟨u, hu, hu_eq⟩ := hN_surj c hc h hh
      have hz_mem : (T - c • (1 : X →L[𝕜] X)) (x - u) ∈ T.analyticCore := by
        rw [map_sub, ← hkh, hu_eq, add_sub_cancel_right]
        exact hk
      have hz : x - u ∈ T.analyticCore := mem_analyticCore_of_sub_smul_mem hc hz_mem
      simpa [sub_add_cancel] using Submodule.add_mem_sup hz hu
  · intro x hx
    rw [Submodule.mem_comap, coe_coe]
    change T x - c • x ∈ T.analyticCore ⊔ N
    refine Submodule.sub_mem _ ?_ (Submodule.smul_mem _ c hx)
    obtain ⟨k, hk, h, hh, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    exact Submodule.add_mem_sup (T.mapsTo_analyticCore hk) (hN_maps h hh)

/-- **Preimage invariance** for $\mathcal{K}(T) + \mathcal{H}_0(T)$: on a Banach space $X$,
$(T - c I)^{-1}(\mathcal{K}(T) + \mathcal{H}_0(T)) = \mathcal{K}(T) + \mathcal{H}_0(T)$
for every scalar $c$. -/
theorem comap_sub_smul_analyticCore_sup_quasinilpotentPart [CompleteSpace X] (T : X →L[𝕜] X)
    (c : 𝕜) :
    (T.analyticCore ⊔ T.quasinilpotentPart).comap (T - c • (1 : X →L[𝕜] X)).toLinearMap =
      T.analyticCore ⊔ T.quasinilpotentPart :=
  comap_sub_smul_analyticCore_sup_of_inv T.comap_quasinilpotentPart
    (fun _ hc _ hh ↦ exists_mem_quasinilpotentPart_sub_smul_eq hc hh) c

/-- **Preimage invariance** for $\mathcal{K}(T) + \mathcal{N}^\infty(T)$:
$(T - c I)^{-1}(\mathcal{K}(T) + \mathcal{N}^\infty(T)) = \mathcal{K}(T) + \mathcal{N}^\infty(T)$
for every scalar $c$. -/
theorem comap_sub_smul_analyticCore_sup_hyperkernel (T : X →L[𝕜] X) (c : 𝕜) :
    (T.analyticCore ⊔ T.hyperkernel).comap (T - c • (1 : X →L[𝕜] X)).toLinearMap =
      T.analyticCore ⊔ T.hyperkernel :=
  comap_sub_smul_analyticCore_sup_of_inv T.comap_hyperkernel
    (fun _ hc _ hh ↦ exists_mem_hyperkernel_sub_smul_eq hc hh) c

end PreimageInvariance

/-! ### 4. Zero-or-infinity defect dichotomies -/

section DefectDichotomies

variable {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma map_analyticCore_inf_of_comap {T : X →L[𝕜] X} {N : Submodule 𝕜 X}
    (hN_comap : N.comap T.toLinearMap = N) :
    (T.analyticCore ⊓ N).map T.toLinearMap = T.analyticCore ⊓ N := by
  apply le_antisymm
  · rintro _ ⟨x, ⟨hxK, hxN⟩, rfl⟩
    exact ⟨T.mapsTo_analyticCore hxK, (SetLike.ext_iff.mp hN_comap x).mpr hxN⟩
  · rintro y ⟨hyK, hyN⟩
    have hy_map : y ∈ T.analyticCore.map T.toLinearMap := by rw [T.map_analyticCore]; exact hyK
    obtain ⟨x, hxK, hTx⟩ := hy_map
    have hTx' : T x = y := hTx
    have hxN : x ∈ N := (SetLike.ext_iff.mp hN_comap x).mp (by change T x ∈ N; rwa [hTx'])
    exact ⟨x, ⟨hxK, hxN⟩, hTx⟩

/-- The intersection $\mathcal{K}(T) \cap \mathcal{H}_0(T)$ satisfies
$T(\mathcal{K}(T) \cap \mathcal{H}_0(T)) = \mathcal{K}(T) \cap \mathcal{H}_0(T)$. -/
theorem map_analyticCore_inf_quasinilpotentPart (T : X →L[𝕜] X) :
    (T.analyticCore ⊓ T.quasinilpotentPart).map T.toLinearMap =
      T.analyticCore ⊓ T.quasinilpotentPart :=
  map_analyticCore_inf_of_comap T.comap_quasinilpotentPart

section AlgClosed

variable [IsAlgClosed 𝕜]

private lemma finite_analyticCore_inf_iff_of_le {T : X →L[𝕜] X} {N : Submodule 𝕜 X}
    (hN_le : N ≤ T.quasinilpotentPart) (hN_comap : N.comap T.toLinearMap = N) :
    Module.Finite 𝕜 ↥(T.analyticCore ⊓ N) ↔ T.analyticCore ⊓ N = ⊥ := by
  refine ⟨fun hfin ↦ ?_, fun hbot ↦ by rw [hbot]; infer_instance⟩
  set E : Submodule 𝕜 X := T.analyticCore ⊓ N
  by_contra hE
  have : Nontrivial ↥E := Submodule.nontrivial_iff_ne_bot.mpr hE
  have hE_inv : ∀ x ∈ E, T.toLinearMap x ∈ E := fun x hx ↦
    ⟨T.mapsTo_analyticCore hx.1, (SetLike.ext_iff.mp hN_comap x).mpr hx.2⟩
  let f : Module.End 𝕜 ↥E := T.toLinearMap.restrict hE_inv
  have hf_surj : Function.Surjective f := fun y ↦ by
    have hy : y.1 ∈ E.map T.toLinearMap := by
      rw [map_analyticCore_inf_of_comap hN_comap]; exact y.2
    obtain ⟨x, hx, hTx⟩ := hy
    exact ⟨⟨x, hx⟩, Subtype.ext hTx⟩
  have hf_inj : Function.Injective f := LinearMap.injective_iff_surjective.mpr hf_surj
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv_ne : (v : X) ≠ 0 := fun h0 ↦ hv.2 (Subtype.ext h0)
  have hμ_ne : μ ≠ 0 := by
    intro h0
    have hfv : f v = f 0 := by rw [hv.apply_eq_smul, h0, zero_smul, map_zero]
    exact hv.2 (hf_inj hfv)
  have hTv : T (v : X) = μ • (v : X) := congrArg Subtype.val hv.apply_eq_smul
  have hpow : ∀ n : ℕ, (T ^ n) (v : X) = μ ^ n • (v : X) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', _root_.mul_apply_eq_comp, ih, map_smul, hTv, ← mul_smul, ← pow_succ]
  have hv_qn : Tendsto (fun n : ℕ ↦ ‖(T ^ n) (v : X)‖ ^ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    hN_le v.2.2
  have hv_lim : Tendsto (fun n : ℕ ↦ ‖(T ^ n) (v : X)‖ ^ (n : ℝ)⁻¹) atTop (𝓝 ‖μ‖) := by
    refine (by simpa using (tendsto_const_rpow_inv_nat (norm_pos_iff.mpr hv_ne)).const_mul ‖μ‖ :
      Tendsto (fun n : ℕ ↦ ‖μ‖ * ‖(v : X)‖ ^ (n : ℝ)⁻¹) atTop (𝓝 ‖μ‖)).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [hpow n, norm_smul, norm_pow, Real.mul_rpow (by positivity) (norm_nonneg _),
      Real.pow_rpow_inv_natCast (norm_nonneg _) hn]
  exact (norm_ne_zero_iff.mpr hμ_ne) (tendsto_nhds_unique hv_lim hv_qn)

private lemma finite_quotient_iff_of_comap_sub_smul {T : X →L[𝕜] X} {L : Submodule 𝕜 X}
    (hL : ∀ c : 𝕜, L.comap (T - c • (1 : X →L[𝕜] X)).toLinearMap = L) :
    Module.Finite 𝕜 (X ⧸ L) ↔ L = ⊤ := by
  refine ⟨fun hfin ↦ ?_, fun htop ↦ by rw [htop]; infer_instance⟩
  by_contra hLtop
  have : Nontrivial (X ⧸ L) := Submodule.Quotient.nontrivial_iff.mpr hLtop
  have hL_inv : L ≤ L.comap T.toLinearMap := by
    have h0 := hL 0
    simp only [zero_smul, sub_zero] at h0
    exact h0.ge
  let Tbar : Module.End 𝕜 (X ⧸ L) := L.mapQ L T.toLinearMap hL_inv
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue Tbar
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective L v
  have hsub_mem : (T - c • (1 : X →L[𝕜] X)) x ∈ L := by
    rw [← Submodule.Quotient.mk_eq_zero]
    have hmk : Submodule.Quotient.mk (p := L) ((T - c • (1 : X →L[𝕜] X)) x) =
        Tbar (Submodule.Quotient.mk x) - c • Submodule.Quotient.mk x := by
      change Submodule.Quotient.mk (p := L) (T x - c • x) = _
      rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul]
      rfl
    rw [hmk, hv.apply_eq_smul, sub_self]
  have hxL : x ∈ L := (SetLike.ext_iff.mp (hL c) x).mp hsub_mem
  exact hv.2 ((Submodule.Quotient.mk_eq_zero L).mpr hxL)

/-- **Zero-or-infinity intersection dichotomy**: over an algebraically closed normed field,
$\mathcal{K}(T) \cap \mathcal{H}_0(T)$ is finite-dimensional iff it is trivial. -/
theorem finite_analyticCore_inf_quasinilpotentPart_iff {T : X →L[𝕜] X} :
    Module.Finite 𝕜 ↥(T.analyticCore ⊓ T.quasinilpotentPart) ↔
      T.analyticCore ⊓ T.quasinilpotentPart = ⊥ :=
  finite_analyticCore_inf_iff_of_le le_rfl T.comap_quasinilpotentPart

/-- **Zero-or-infinity codimension dichotomy**: on a Banach space over an algebraically closed
normed field, $\mathcal{K}(T) + \mathcal{H}_0(T)$ has finite codimension iff it is the whole
space. -/
theorem finite_quotient_analyticCore_sup_quasinilpotentPart_iff [CompleteSpace X]
    {T : X →L[𝕜] X} :
    Module.Finite 𝕜 (X ⧸ (T.analyticCore ⊔ T.quasinilpotentPart)) ↔
      T.analyticCore ⊔ T.quasinilpotentPart = ⊤ :=
  finite_quotient_iff_of_comap_sub_smul (comap_sub_smul_analyticCore_sup_quasinilpotentPart T)

/-- **Zero-or-infinity hyperkernel intersection dichotomy**: over an algebraically closed normed
field, $\mathcal{K}(T) \cap \mathcal{N}^\infty(T)$ is finite-dimensional iff it is trivial. -/
theorem finite_analyticCore_inf_hyperkernel_iff {T : X →L[𝕜] X} :
    Module.Finite 𝕜 ↥(T.analyticCore ⊓ T.hyperkernel) ↔
      T.analyticCore ⊓ T.hyperkernel = ⊥ :=
  finite_analyticCore_inf_iff_of_le T.hyperkernel_le_quasinilpotentPart T.comap_hyperkernel

/-- **Zero-or-infinity hyperkernel codimension dichotomy**: over an algebraically closed normed
field, $\mathcal{K}(T) + \mathcal{N}^\infty(T)$ has finite codimension iff it is the whole
space. -/
theorem finite_quotient_analyticCore_sup_hyperkernel_iff {T : X →L[𝕜] X} :
    Module.Finite 𝕜 (X ⧸ (T.analyticCore ⊔ T.hyperkernel)) ↔
      T.analyticCore ⊔ T.hyperkernel = ⊤ :=
  finite_quotient_iff_of_comap_sub_smul (comap_sub_smul_analyticCore_sup_hyperkernel T)

end AlgClosed

end DefectDichotomies

/-! ### 5. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- Active positive witness of the Mbekhta--Daji\'c--Koliha characterization on `ℂ`. -/
theorem isTopCompl_analyticCore_quasinilpotentPart_one_complex :
    (1 : ℂ →L[ℂ] ℂ).analyticCore.IsTopCompl (1 : ℂ →L[ℂ] ℂ).quasinilpotentPart :=
  isGeneralizedDrazinInvertible_one_complex.isTopCompl

/-- Negative witness of the Mbekhta--Daji\'c--Koliha characterization on `ℕ →ᵇ ℂ`. -/
theorem not_isTopCompl_analyticCore_quasinilpotentPart_reciprocalDiag :
    ¬ reciprocalDiag.analyticCore.IsTopCompl reciprocalDiag.quasinilpotentPart :=
  fun h ↦ not_isGeneralizedDrazinInvertible_reciprocalDiag
    (isGeneralizedDrazinInvertible_iff_isTopCompl_analyticCore_quasinilpotentPart.mpr h)

/-- The analytic core of `ContinuousLinearMap.complexShear` is `⊥`. -/
theorem analyticCore_complexShear : complexShear.analyticCore = ⊥ := by
  have hsq : complexShear ^ 2 = 0 := by ext <;> simp [sq, _root_.mul_apply_eq_comp]
  have h2 : drazinIndex complexShear ≤ 2 :=
    (IsDrazinInverseOf.zero_of_pow_eq_zero hsq).drazinIndex_le
  rw [isNilpotent_complexShear.isDrazinInvertible.analyticCore_eq_range_pow h2,
    ← toLinearMap_pow_eq, hsq, toLinearMap_zero, LinearMap.range_zero]

/-- The quasinilpotent part of `ContinuousLinearMap.complexShear` is `⊤`. -/
theorem quasinilpotentPart_complexShear : complexShear.quasinilpotentPart = ⊤ :=
  quasinilpotentPart_eq_top_of_isQuasinilpotent isQuasinilpotent_complexShear

/-- The hyperkernel of `ContinuousLinearMap.complexShear` is `⊤`. -/
theorem hyperkernel_complexShear : complexShear.hyperkernel = ⊤ := by
  rw [← isNilpotent_complexShear.isDrazinInvertible.quasinilpotentPart_eq_hyperkernel,
    quasinilpotentPart_complexShear]

private lemma reciprocalDiag_pow_apply (k : ℕ) (f : ℕ →ᵇ ℂ) (n : ℕ) :
    (reciprocalDiag ^ k) f n = (((n + 1 : ℕ) : ℂ)⁻¹) ^ k * f n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', _root_.mul_apply_eq_comp, reciprocalDiag_apply, ih, pow_succ', mul_assoc]

/-- The quasinilpotent part of `ContinuousLinearMap.reciprocalDiag` is `⊥`. -/
theorem quasinilpotentPart_reciprocalDiag : reciprocalDiag.quasinilpotentPart = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  ext n
  by_contra hfn
  have hfn_pos : 0 < ‖f n‖ := norm_pos_iff.mpr hfn
  have hlhs : Tendsto (fun k : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ‖f n‖ ^ (k : ℝ)⁻¹) atTop
      (𝓝 ((n + 1 : ℕ) : ℝ)⁻¹) := by
    simpa using (tendsto_const_rpow_inv_nat hfn_pos).const_mul ((n + 1 : ℕ) : ℝ)⁻¹
  have hle : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ 0 := le_of_tendsto_of_tendsto hlhs hf <| by
    filter_upwards [eventually_ne_atTop 0] with k hk
    have hnorm : ((n + 1 : ℕ) : ℝ)⁻¹ ^ k * ‖f n‖ ≤ ‖(reciprocalDiag ^ k) f‖ := by
      have h1 : ‖(reciprocalDiag ^ k) f n‖ ≤ ‖(reciprocalDiag ^ k) f‖ :=
        BoundedContinuousFunction.norm_coe_le_norm _ n
      rwa [reciprocalDiag_pow_apply, norm_mul, norm_pow, norm_inv, Complex.norm_natCast] at h1
    calc ((n + 1 : ℕ) : ℝ)⁻¹ * ‖f n‖ ^ (k : ℝ)⁻¹
        = (((n + 1 : ℕ) : ℝ)⁻¹ ^ k * ‖f n‖) ^ (k : ℝ)⁻¹ := by
          rw [Real.mul_rpow (by positivity) (norm_nonneg _),
            Real.pow_rpow_inv_natCast (by positivity) hk]
      _ ≤ ‖(reciprocalDiag ^ k) f‖ ^ (k : ℝ)⁻¹ := by gcongr
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
  linarith

/-- On `ℕ →ᵇ ℂ`, the sum $\mathcal{K}(\mathrm{reciprocalDiag}) +
\mathcal{H}_0(\mathrm{reciprocalDiag})$ is proper and therefore has infinite codimension. -/
theorem not_finite_quotient_analyticCore_sup_quasinilpotentPart_reciprocalDiag :
    ¬ Module.Finite ℂ
      ((ℕ →ᵇ ℂ) ⧸ (reciprocalDiag.analyticCore ⊔ reciprocalDiag.quasinilpotentPart)) := by
  rw [finite_quotient_analyticCore_sup_quasinilpotentPart_iff, quasinilpotentPart_reciprocalDiag,
    sup_bot_eq]
  intro htop
  have h1 : (1 : ℕ →ᵇ ℂ) ∈ reciprocalDiag.analyticCore := by rw [htop]; trivial
  obtain ⟨u, c, hc, hu0, huT, hub⟩ := h1
  have hpow : ∀ k : ℕ, (reciprocalDiag ^ k) (u k) = 1 := by
    intro k
    induction k with
    | zero => exact hu0
    | succ k ih => rw [pow_succ, _root_.mul_apply_eq_comp, huT k, ih]
  obtain ⟨n, hn⟩ := exists_nat_gt c
  have h1_le : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * c * ‖(1 : ℕ →ᵇ ℂ)‖ := by
    have hval := congrArg (fun f : ℕ →ᵇ ℂ ↦ f n) (hpow 1)
    rw [reciprocalDiag_pow_apply, pow_one] at hval
    have hnorm : (1 : ℝ) = ((n + 1 : ℕ) : ℝ)⁻¹ * ‖u 1 n‖ := by
      have h0 := congrArg norm hval.symm
      have hone : (1 : ℕ →ᵇ ℂ) n = 1 := rfl
      rwa [hone, norm_one, norm_mul, norm_inv, Complex.norm_natCast] at h0
    calc (1 : ℝ) = ((n + 1 : ℕ) : ℝ)⁻¹ * ‖u 1 n‖ := hnorm
      _ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ‖u 1‖ :=
          mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm _ n) (by positivity)
      _ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * (c * ‖(1 : ℕ →ᵇ ℂ)‖) := by
          gcongr; simpa using hub 1
      _ = ((n + 1 : ℕ) : ℝ)⁻¹ * c * ‖(1 : ℕ →ᵇ ℂ)‖ := by ring
  have hnorm_one : ‖(1 : ℕ →ᵇ ℂ)‖ ≤ 1 :=
    BoundedContinuousFunction.norm_le zero_le_one |>.mpr fun _ ↦ by simp
  have hlt : ((n + 1 : ℕ) : ℝ)⁻¹ * c * ‖(1 : ℕ →ᵇ ℂ)‖ < 1 := by
    calc ((n + 1 : ℕ) : ℝ)⁻¹ * c * ‖(1 : ℕ →ᵇ ℂ)‖
        ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * c * 1 := by gcongr
      _ = c / ((n + 1 : ℕ) : ℝ) := by rw [mul_one, div_eq_inv_mul]
      _ < 1 := (div_lt_one (by positivity)).mpr (by push_cast; linarith)
  linarith

end Witnesses

end ContinuousLinearMap
