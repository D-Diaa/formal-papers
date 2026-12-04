/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.NormedSpace.Opial
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import Mathlib.Analysis.Normed.Module.DoubleDual

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Quasi-Monotone Sequences, Quadratic Gronwall Bounds, and Opial Weak Convergence

This module develops the domain-agnostic real-sequence convergence lemmas and Banach/Hilbert-space
Opial weak convergence principles underlying accelerated inertial forward-backward splitting:

1. **Quasi-monotone sequence convergence, harmonic vanishing, and logarithmic `liminf`**:
   convergence of lower-bounded sequences with summable positive increments
   (`PaperLib.Optimization.exists_tendsto_of_succ_sub_le_summable`), vanishing of nonnegative
   convergent sequences under harmonic-weighted summability
   (`PaperLib.Optimization.tendsto_zero_of_tendsto_of_summable_div_add_one`,
   `PaperLib.Optimization.tendsto_zero_of_tendsto_of_summable_div_nat`), divergence of
   `∑ 1 / (k * log k)` (`PaperLib.Optimization.not_summable_one_div_mul_log`), and the logarithmic
   refinement `liminf (β_k * log k) = 0`
   (`PaperLib.Optimization.liminf_mul_log_eq_zero_of_summable_div`).
2. **Discrete quadratic Gronwall and variable-damping differences**: the discrete Bihari–Brezis
   quadratic Gronwall bound (`PaperLib.Optimization.quad_gronwall_le_of_sq_le_add_sum_Icc`,
   `PaperLib.Optimization.quad_gronwall_le_tsum_of_sq_le_add_sum`) and convergence of the
   second-order damped difference sequence `PaperLib.Optimization.dampedNormDiffSeq`.
3. **Opial's weak convergence lemma and convex weak cluster optimality**: weak convergence of
   anchor-convergent sequences whose weak subsequential limits lie in a target set `S` on any
   reflexive real Banach space with `NormedSpace.HasOpial`
   (`PaperLib.Optimization.exists_unique_tendsto_toWeakSpace_of_hasOpial`), its Hilbert-space and
   finite-dimensional norm-convergence specializations
   (`PaperLib.Optimization.exists_unique_tendsto_toWeakSpace_hilbert`,
   `PaperLib.Optimization.tendsto_norm_of_tendsto_toWeakSpace_finiteDimensional`,
   `PaperLib.Optimization.exists_unique_tendsto_norm_of_finiteDimensional_hilbert`), and weak
   cluster optimality for composite convex objectives
   (`PaperLib.Optimization.mem_minimizers_compositeObj_of_tendsto_toWeakSpace`).

## Main definitions

* `PaperLib.Optimization.dampedNormDiffSeq`.

## Main results

* `PaperLib.Optimization.exists_tendsto_of_succ_sub_le_summable`,
  `PaperLib.Optimization.tendsto_zero_of_tendsto_of_summable_div_nat`,
  `PaperLib.Optimization.liminf_mul_log_eq_zero_of_summable_div`.
* `PaperLib.Optimization.quad_gronwall_le_of_sq_le_add_sum_Icc`,
  `PaperLib.Optimization.quad_gronwall_le_tsum_of_sq_le_add_sum`,
  `PaperLib.Optimization.exists_tendsto_dampedNormDiffSeq`.
* `PaperLib.Optimization.surjective_inclusionInDoubleDual_real_hilbert`,
  `PaperLib.Optimization.exists_unique_tendsto_toWeakSpace_of_hasOpial`,
  `PaperLib.Optimization.exists_unique_tendsto_toWeakSpace_hilbert`,
  `PaperLib.Optimization.mem_minimizers_compositeObj_of_tendsto_toWeakSpace`.

## References

* Z. Opial, *Weak convergence of the sequence of successive approximations for nonexpansive
  mappings*, Bull. Amer. Math. Soc. 73 (1967), 591–597, DOI `10.1090/s0002-9904-1967-11761-0`.
* A. Chambolle and Ch. Dossal, *On the convergence of the iterates of the "Fast Iterative
  Shrinkage/Thresholding Algorithm"*, J. Optim. Theory Appl. 166 (2015), 968–982,
  DOI `10.1007/s10957-015-0746-4`.
* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, DOI `10.1007/978-3-319-48311-5`.
* A. Beck, *First-Order Methods in Optimization*, SIAM, 2017, DOI `10.1137/1.9781611974997`.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators InnerProductSpace NNReal

namespace PaperLib.Optimization

/-! ### 1. Quasi-Monotone Convergence, Harmonic Vanishing, and Logarithmic Liminf -/

section RealSequences

/-- **Quasi-monotone sequence convergence**: if `w : ℕ → ℝ` is bounded below by `B` and satisfies
`w (k + 1) - w k ≤ η k` for a nonnegative summable sequence `η : ℕ → ℝ`, then `w` is bounded above
by `w 0 + ∑' i, η i` and converges to a finite limit `L ≥ B`. -/
theorem exists_tendsto_of_succ_sub_le_summable {w η : ℕ → ℝ} {B : ℝ}
    (hB : ∀ k : ℕ, B ≤ w k) (hη_nn : ∀ k : ℕ, 0 ≤ η k) (hη_sum : Summable η)
    (hstep : ∀ k : ℕ, w (k + 1) - w k ≤ η k) :
    (∀ k : ℕ, w k ≤ w 0 + ∑' i : ℕ, η i) ∧ ∃ L : ℝ, B ≤ L ∧ Tendsto w atTop (𝓝 L) := by
  let u : ℕ → ℝ := fun k ↦ w k - ∑ i ∈ Finset.range k, η i
  have hu_anti : Antitone u := antitone_nat_of_succ_le fun k ↦ by
    dsimp only [u]
    rw [Finset.sum_range_succ]
    linarith [hstep k]
  have hsum_le : ∀ k : ℕ, ∑ i ∈ Finset.range k, η i ≤ ∑' i : ℕ, η i := fun k ↦
    hη_sum.sum_le_tsum (Finset.range k) fun i _ ↦ hη_nn i
  have hu_bdd : BddBelow (range u) := by
    refine ⟨B - ∑' i : ℕ, η i, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp only [u]
    linarith [hB k, hsum_le k]
  have hu_tend : Tendsto u atTop (𝓝 (⨅ k : ℕ, u k)) := tendsto_atTop_ciInf hu_anti hu_bdd
  have hw_eq : w = fun k ↦ u k + ∑ i ∈ Finset.range k, η i := by
    ext k; dsimp only [u]; ring
  have hw_tend : Tendsto w atTop (𝓝 ((⨅ k : ℕ, u k) + ∑' i : ℕ, η i)) := by
    rw [hw_eq]
    exact hu_tend.add hη_sum.hasSum.tendsto_sum_nat
  refine ⟨fun k ↦ ?_, (⨅ k : ℕ, u k) + ∑' i : ℕ, η i,
    ge_of_tendsto' hw_tend hB, hw_tend⟩
  have huk_le : u k ≤ u 0 := hu_anti (Nat.zero_le k)
  dsimp only [u] at huk_le
  rw [Finset.sum_range_zero, sub_zero] at huk_le
  linarith [hsum_le k]

/-- **Harmonic-series vanishing (`k + 1` denominator)**: if `w : ℕ → ℝ` is nonnegative, converges to
`L`, and satisfies `Summable (fun k ↦ w k / (k + 1))`, then `L = 0` and `w → 0`. -/
theorem tendsto_zero_of_tendsto_of_summable_div_add_one {w : ℕ → ℝ} {L : ℝ}
    (hw_nn : ∀ k : ℕ, 0 ≤ w k) (hw_lim : Tendsto w atTop (𝓝 L))
    (hsum : Summable fun k : ℕ ↦ w k / ((k : ℝ) + 1)) :
    L = 0 ∧ Tendsto w atTop (𝓝 0) := by
  have hL_nn : 0 ≤ L := ge_of_tendsto' hw_lim hw_nn
  have hL_zero : L = 0 := by
    by_contra hne
    have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hne)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hw_lim.eventually (Ici_mem_nhds (half_lt_self hL_pos)))
    have htail : Summable fun k : ℕ ↦ w (k + N) / (((k + N : ℕ) : ℝ) + 1) :=
      (summable_nat_add_iff N).2 hsum
    have hlow : Summable fun k : ℕ ↦ (L / 2) * (((k + (N + 1) : ℕ) : ℝ)⁻¹) := by
      refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) htail
      have hwN : L / 2 ≤ w (k + N) := hN (k + N) (Nat.le_add_left N k)
      have hcast : ((k + (N + 1) : ℕ) : ℝ) = ((k + N : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right hwN (by positivity)
    have hharm_shift : Summable fun k : ℕ ↦ ((k + (N + 1) : ℕ) : ℝ)⁻¹ := by
      have hm := hlow.mul_left (2 / L)
      refine hm.congr fun k ↦ ?_
      field_simp [hL_pos.ne']
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff (N + 1)).1 hharm_shift)
  exact ⟨hL_zero, hL_zero ▸ hw_lim⟩

/-- **Harmonic-series vanishing (`k` denominator)**: if `w : ℕ → ℝ` is nonnegative, converges to
`L`, and satisfies `Summable (fun k ↦ w k / k)`, then `L = 0` and `w → 0`. -/
theorem tendsto_zero_of_tendsto_of_summable_div_nat {w : ℕ → ℝ} {L : ℝ}
    (hw_nn : ∀ k : ℕ, 0 ≤ w k) (hw_lim : Tendsto w atTop (𝓝 L))
    (hsum : Summable fun k : ℕ ↦ w k / (k : ℝ)) :
    L = 0 ∧ Tendsto w atTop (𝓝 0) := by
  have hshift : Summable fun k : ℕ ↦ w (k + 1) / ((k : ℝ) + 1) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 hsum
  have h1 := tendsto_zero_of_tendsto_of_summable_div_add_one (fun k ↦ hw_nn (k + 1))
    (hw_lim.comp (tendsto_add_atTop_nat 1)) hshift
  exact ⟨h1.1, h1.1 ▸ hw_lim⟩

private lemma log_log_succ_sub_le {k : ℕ} (hk : 2 ≤ k) :
    Real.log (Real.log ((k : ℝ) + 1)) - Real.log (Real.log (k : ℝ)) ≤
      1 / ((k : ℝ) * Real.log (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le zero_lt_two hk)
  have hk_gt1 : (1 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le one_lt_two hk)
  have hlog_k : 0 < Real.log (k : ℝ) := Real.log_pos hk_gt1
  have hlog_succ : 0 < Real.log ((k : ℝ) + 1) := Real.log_pos (by linarith)
  have hstep1 : Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
    rw [← Real.log_div (by positivity) hk_pos.ne']
    have hle :=
      Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1) hk_pos)
    have hid : ((k : ℝ) + 1) / (k : ℝ) - 1 = 1 / (k : ℝ) := by field_simp [hk_pos.ne']; ring
    linarith
  rw [← Real.log_div hlog_succ.ne' hlog_k.ne']
  have hstep2 := Real.log_le_sub_one_of_pos (div_pos hlog_succ hlog_k)
  have hid2 : Real.log ((k : ℝ) + 1) / Real.log (k : ℝ) - 1 =
      (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) / Real.log (k : ℝ) := by
    field_simp [hlog_k.ne']
  calc Real.log (Real.log ((k : ℝ) + 1) / Real.log (k : ℝ))
      ≤ (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) / Real.log (k : ℝ) := by linarith
    _ ≤ (1 / (k : ℝ)) / Real.log (k : ℝ) := div_le_div_of_nonneg_right hstep1 hlog_k.le
    _ = 1 / ((k : ℝ) * Real.log (k : ℝ)) := by rw [div_div, one_div]

/-- Divergence of the logarithmic harmonic series `∑_{k} 1 / (k * log k)`. -/
theorem not_summable_one_div_mul_log :
    ¬ Summable (fun k : ℕ ↦ 1 / ((k : ℝ) * Real.log (k : ℝ))) := by
  intro hsum
  have hshift : Summable fun m : ℕ ↦ 1 / (((m + 2 : ℕ) : ℝ) * Real.log ((m + 2 : ℕ) : ℝ)) :=
    (summable_nat_add_iff 2).2 hsum
  have htel : ∀ M : ℕ,
      Real.log (Real.log (((M + 2 : ℕ) : ℝ))) - Real.log (Real.log (2 : ℝ)) ≤
        ∑' m : ℕ, 1 / (((m + 2 : ℕ) : ℝ) * Real.log ((m + 2 : ℕ) : ℝ)) := fun M ↦ by
    have hfin : Real.log (Real.log (((M + 2 : ℕ) : ℝ))) - Real.log (Real.log (2 : ℝ)) ≤
        ∑ m ∈ Finset.range M,
          1 / (((m + 2 : ℕ) : ℝ) * Real.log ((m + 2 : ℕ) : ℝ)) := by
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ]
        have hstep := log_log_succ_sub_le (k := M + 2) (by omega)
        have hcast : (((M + 1 + 2 : ℕ) : ℝ)) = ((M + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        linarith
    refine hfin.trans (hshift.sum_le_tsum (Finset.range M) fun m _ ↦ ?_)
    have hm_gt1 : (1 : ℝ) < ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < m + 2)
    have hlog_pos : 0 < Real.log ((m + 2 : ℕ) : ℝ) := Real.log_pos hm_gt1
    positivity
  have htend : Tendsto (fun M : ℕ ↦ Real.log (Real.log (((M + 2 : ℕ) : ℝ)))) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
  obtain ⟨M, hM⟩ := eventually_atTop.1 (htend.eventually_gt_atTop
    (Real.log (Real.log (2 : ℝ)) +
      ∑' m : ℕ, 1 / (((m + 2 : ℕ) : ℝ) * Real.log ((m + 2 : ℕ) : ℝ))))
  linarith [htel M, hM M le_rfl]

/-- If `β : ℕ → ℝ` satisfies `∑ β_k / k < ∞`, then `β_k * log k` falls strictly below any
`ε > 0` infinitely often. -/
theorem exists_ge_mul_log_lt_of_summable_div {β : ℕ → ℝ}
    (hsum : Summable fun k : ℕ ↦ β k / (k : ℝ)) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ k ≥ N, β k * Real.log (k : ℝ) < ε := by
  by_contra! hge
  set N₀ := max N 2
  have hshift_β : Summable fun m : ℕ ↦ β (m + N₀) / ((m + N₀ : ℕ) : ℝ) :=
    (summable_nat_add_iff N₀).2 hsum
  have hlow : Summable fun m : ℕ ↦
      ε * (1 / (((m + N₀ : ℕ) : ℝ) * Real.log ((m + N₀ : ℕ) : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_) hshift_β
    · have hm1 : (1 : ℝ) < ((m + N₀ : ℕ) : ℝ) := by
        have : 2 ≤ m + N₀ := le_trans (le_max_right N 2) (Nat.le_add_left N₀ m)
        exact_mod_cast lt_of_lt_of_le one_lt_two this
      have hlp : 0 < Real.log ((m + N₀ : ℕ) : ℝ) := Real.log_pos hm1
      positivity
    · set k := m + N₀
      have hkN : N ≤ k := le_trans (le_max_left N 2) (Nat.le_add_left N₀ m)
      have hk2 : 2 ≤ k := le_trans (le_max_right N 2) (Nat.le_add_left N₀ m)
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast lt_of_lt_of_le zero_lt_two hk2
      have hlog_pos : 0 < Real.log (k : ℝ) :=
        Real.log_pos (by exact_mod_cast lt_of_lt_of_le one_lt_two hk2)
      have hε_le : ε ≤ β k * Real.log (k : ℝ) := hge k hkN
      calc ε * (1 / ((k : ℝ) * Real.log (k : ℝ)))
          = ε / ((k : ℝ) * Real.log (k : ℝ)) := by ring
        _ ≤ (β k * Real.log (k : ℝ)) / ((k : ℝ) * Real.log (k : ℝ)) :=
            div_le_div_of_nonneg_right hε_le (by positivity)
        _ = β k / (k : ℝ) := by field_simp [hk_pos.ne', hlog_pos.ne']
  have hdiv : Summable fun m : ℕ ↦ 1 / (((m + N₀ : ℕ) : ℝ) * Real.log ((m + N₀ : ℕ) : ℝ)) := by
    have hm := hlow.mul_left ε⁻¹
    refine hm.congr fun m ↦ ?_
    field_simp [hε.ne']
  exact not_summable_one_div_mul_log ((summable_nat_add_iff N₀).1 hdiv)

/-- **Logarithmic `liminf` refinement**: for any nonnegative sequence `β : ℕ → ℝ` satisfying
`Summable (fun k ↦ β k / k)`, `Filter.liminf (fun k ↦ β k * Real.log k) atTop = 0`. -/
theorem liminf_mul_log_eq_zero_of_summable_div {β : ℕ → ℝ} (hβ : ∀ k : ℕ, 0 ≤ β k)
    (hsum : Summable fun k : ℕ ↦ β k / (k : ℝ)) :
    Filter.liminf (fun k : ℕ ↦ β k * Real.log (k : ℝ)) atTop = 0 := by
  rw [Filter.liminf_eq]
  set S : Set ℝ := {a : ℝ | ∀ᶠ k : ℕ in atTop, a ≤ β k * Real.log (k : ℝ)}
  have h0_mem : (0 : ℝ) ∈ S := by
    refine eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩
    exact mul_nonneg (hβ k) (Real.log_nonneg (by exact_mod_cast hk))
  have hle_zero : ∀ a ∈ S, a ≤ 0 := fun a ha ↦ by
    by_contra! ha_pos
    obtain ⟨N, hN⟩ := eventually_atTop.1 ha
    obtain ⟨k, hkN, hlt⟩ := exists_ge_mul_log_lt_of_summable_div hsum ha_pos N
    linarith [hN k hkN]
  exact le_antisymm (csSup_le ⟨0, h0_mem⟩ hle_zero) (le_csSup ⟨0, hle_zero⟩ h0_mem)

end RealSequences

/-! ### 2. Discrete Quadratic Gronwall and Variable-Damping Difference Sequences -/

section GronwallAndDampedDiff

/-- **Discrete quadratic Gronwall / Bihari–Brezis bound on `[0, K]`**: if `a_0 ≤ c` (`c ≥ 0`),
`a_k ≥ 0`, `lam_j ≥ 0`, and `a_k^2 ≤ c^2 + ∑_{j=1}^k lam_j * a_j` for all `1 ≤ k ≤ K`, then
`a_k ≤ c + ∑_{j=1}^K lam_j` for all `0 ≤ k ≤ K`. -/
theorem quad_gronwall_le_of_sq_le_add_sum_Icc {a lam : ℕ → ℝ} {c : ℝ} {K : ℕ}
    (hc : 0 ≤ c) (ha : ∀ k ≤ K, 0 ≤ a k) (hlam : ∀ j ≤ K, 0 ≤ lam j) (ha0 : a 0 ≤ c)
    (hsq : ∀ k : ℕ, 1 ≤ k → k ≤ K → a k ^ 2 ≤ c ^ 2 + ∑ j ∈ Finset.Icc 1 k, lam j * a j) :
    ∀ k ≤ K, a k ≤ c + ∑ j ∈ Finset.Icc 1 K, lam j := by
  set M := (Finset.Iic K).sup' Finset.nonempty_Iic a
  have hM_ge : ∀ j ≤ K, a j ≤ M := fun j hj ↦ Finset.le_sup' a (Finset.mem_Iic.2 hj)
  have hM_nn : 0 ≤ M := (ha 0 (Nat.zero_le K)).trans (hM_ge 0 (Nat.zero_le K))
  obtain ⟨kStar, hkStar_mem, hkStar_eq⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_Iic a
  have hkStar_le : kStar ≤ K := Finset.mem_Iic.1 hkStar_mem
  set S := ∑ j ∈ Finset.Icc 1 K, lam j
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j hj ↦ hlam j (Finset.mem_Icc.1 hj).2
  have hM_bound : M ≤ c + S := by
    rcases Nat.eq_zero_or_pos kStar with rfl | hk_pos
    · linarith [hkStar_eq, ha0]
    · have h1 := hsq kStar hk_pos hkStar_le
      rw [← hkStar_eq] at h1
      have hsum_le : ∑ j ∈ Finset.Icc 1 kStar, lam j * a j ≤ S * M := by
        calc ∑ j ∈ Finset.Icc 1 kStar, lam j * a j
            ≤ ∑ j ∈ Finset.Icc 1 kStar, lam j * M := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hjK : j ≤ K := (Finset.mem_Icc.1 hj).2.trans hkStar_le
              exact mul_le_mul_of_nonneg_left (hM_ge j hjK) (hlam j hjK)
          _ ≤ ∑ j ∈ Finset.Icc 1 K, lam j * M := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j hj _ ↦
                mul_nonneg (hlam j (Finset.mem_Icc.1 hj).2) hM_nn
              intro j hj
              exact Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hj).1,
                (Finset.mem_Icc.1 hj).2.trans hkStar_le⟩
          _ = S * M := (Finset.sum_mul _ _ M).symm
      have hquad : (M - S / 2) ^ 2 ≤ (c + S / 2) ^ 2 := by nlinarith
      rcases le_or_gt (M - S / 2) 0 with hneg | hpos
      · linarith
      · have hsqrt := Real.sqrt_le_sqrt hquad
        rw [Real.sqrt_sq hpos.le, Real.sqrt_sq (by positivity)] at hsqrt
        linarith
  exact fun k hk ↦ (hM_ge k hk).trans hM_bound

/-- Global summable version of the discrete quadratic Gronwall inequality: if `a_k^2 ≤ c^2 +
∑_{j=1}^k lam_j * a_j` for all `k ≥ 1` with `Summable lam`, then `a_k ≤ c + ∑' j, lam j` for all
`k : ℕ`. -/
theorem quad_gronwall_le_tsum_of_sq_le_add_sum {a lam : ℕ → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (ha : ∀ k : ℕ, 0 ≤ a k) (hlam : ∀ j : ℕ, 0 ≤ lam j)
    (hsum : Summable lam) (ha0 : a 0 ≤ c)
    (hsq : ∀ k : ℕ, 1 ≤ k → a k ^ 2 ≤ c ^ 2 + ∑ j ∈ Finset.Icc 1 k, lam j * a j) (k : ℕ) :
    a k ≤ c + ∑' j : ℕ, lam j := by
  have hfin := quad_gronwall_le_of_sq_le_add_sum_Icc (K := k) hc (fun j _ ↦ ha j)
    (fun j _ ↦ hlam j) ha0 (fun j hj1 _ ↦ hsq j hj1) k le_rfl
  exact hfin.trans (add_le_add le_rfl (hsum.sum_le_tsum (Finset.Icc 1 k) fun j _ ↦ hlam j))

/-- Second-order variable-damping difference sequence
`dampedNormDiffSeq α h m = m * (h (m + 1) - h m) + (α - 1) * h (m + 1)`. -/
def dampedNormDiffSeq (α : ℝ) (h : ℕ → ℝ) (m : ℕ) : ℝ :=
  (m : ℝ) * (h (m + 1) - h m) + (α - 1) * h (m + 1)

/-- Defining formula for `PaperLib.Optimization.dampedNormDiffSeq`. -/
theorem dampedNormDiffSeq_def (α : ℝ) (h : ℕ → ℝ) (m : ℕ) :
    dampedNormDiffSeq α h m = (m : ℝ) * (h (m + 1) - h m) + (α - 1) * h (m + 1) := by
  rw [dampedNormDiffSeq]

/-- Exact step difference identity for `dampedNormDiffSeq`:
`dampedNormDiffSeq α h (m + 1) - dampedNormDiffSeq α h m =
  (m + α) * (h (m + 2) - h (m + 1)) - m * (h (m + 1) - h m)`. -/
theorem dampedNormDiffSeq_succ_sub (α : ℝ) (h : ℕ → ℝ) (m : ℕ) :
    dampedNormDiffSeq α h (m + 1) - dampedNormDiffSeq α h m =
      ((m : ℝ) + α) * (h (m + 2) - h (m + 1)) - (m : ℝ) * (h (m + 1) - h m) := by
  simp only [dampedNormDiffSeq_def, Nat.cast_add, Nat.cast_one]
  ring

/-- Convergence of `dampedNormDiffSeq α h` when bounded below and with summable damped second
differences. -/
theorem exists_tendsto_dampedNormDiffSeq {α B : ℝ} {h ξ : ℕ → ℝ}
    (hB : ∀ m : ℕ, B ≤ dampedNormDiffSeq α h m) (hξ_nn : ∀ m : ℕ, 0 ≤ ξ m)
    (hξ_sum : Summable ξ)
    (hdiff : ∀ m : ℕ,
      ((m : ℝ) + α) * (h (m + 2) - h (m + 1)) - (m : ℝ) * (h (m + 1) - h m) ≤ ξ m) :
    ∃ L : ℝ, B ≤ L ∧ Tendsto (dampedNormDiffSeq α h) atTop (𝓝 L) :=
  (exists_tendsto_of_succ_sub_le_summable hB hξ_nn hξ_sum fun m ↦ by
    rw [dampedNormDiffSeq_succ_sub]; exact hdiff m).2

end GronwallAndDampedDiff

/-! ### 3. Opial Weak Convergence Lemma and Composite Weak Cluster Optimality -/

section OpialWeakConvergence

private lemma exists_strictMono_notMem_of_frequently {α : Type*} {p : ℕ → α} {U : Set α}
    (hfreq : ∃ᶠ k in atTop, p k ∉ U) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ n : ℕ, p (τ n) ∉ U := by
  rw [Filter.frequently_atTop] at hfreq
  choose next hnext_ge hnext_notMem using fun m : ℕ ↦ hfreq m
  let τ : ℕ → ℕ := fun n ↦ Nat.rec (next 0) (fun _ prev ↦ next (prev + 1)) n
  have hτ_mono : StrictMono τ := strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_of_succ_le (hnext_ge (τ n + 1))
  have hτ_not : ∀ n : ℕ, p (τ n) ∉ U := fun n ↦ by
    cases n with
    | zero => exact hnext_notMem 0
    | succ m => exact hnext_notMem (τ m + 1)
  exact ⟨τ, hτ_mono, hτ_not⟩

/-- Reflexivity of every complete real Hilbert space `H` via the Fréchet–Riesz representation
`InnerProductSpace.toDual ℝ H`. -/
theorem surjective_inclusionInDoubleDual_real_hilbert {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
  intro Φ
  let J := InnerProductSpace.toDual ℝ H
  let L : StrongDual ℝ H := Φ.comp J.toLinearIsometry.toContinuousLinearMap
  let x : H := J.symm L
  refine ⟨x, ContinuousLinearMap.ext fun f ↦ ?_⟩
  have hf : J (J.symm f) = f := J.apply_symm_apply f
  have hx : J x = L := J.apply_symm_apply L
  calc (NormedSpace.inclusionInDoubleDual ℝ H x) f
      = f x := rfl
    _ = (J (J.symm f)) x := by rw [hf]
    _ = ⟪J.symm f, x⟫_ℝ := InnerProductSpace.toDual_apply_apply
    _ = ⟪x, J.symm f⟫_ℝ := real_inner_comm x (J.symm f)
    _ = (J x) (J.symm f) := InnerProductSpace.toDual_apply_apply.symm
    _ = L (J.symm f) := by rw [hx]
    _ = Φ (J (J.symm f)) := rfl
    _ = Φ f := by rw [hf]

/-- **Opial's Weak Convergence Lemma in reflexive Opial Banach spaces**: if `E` is reflexive over
`ℝ` and satisfies `NormedSpace.HasOpial ℝ E`, `S ⊆ E` is nonempty, `lim_{k → ∞} ‖x_k - z‖` exists
for every `z ∈ S`, and every weak subsequential limit of `(x_k)` belongs to `S`, then `(x_k)`
converges weakly in `E` to a unique point `xInf ∈ S`. -/
theorem exists_unique_tendsto_toWeakSpace_of_hasOpial {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace.HasOpial ℝ E]
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {S : Set E} (hS : S.Nonempty) {x : ℕ → E}
    (hnorm : ∀ z ∈ S, ∃ ℓ : ℝ, Tendsto (fun k ↦ ‖x k - z‖) atTop (𝓝 ℓ))
    (hcluster : ∀ (φ : ℕ → ℕ) (xBar : E), StrictMono φ →
      Tendsto (fun n ↦ toWeakSpace ℝ E (x (φ n))) atTop (𝓝 (toWeakSpace ℝ E xBar)) → xBar ∈ S) :
    ∃ xInf ∈ S, Tendsto (fun k ↦ toWeakSpace ℝ E (x k)) atTop (𝓝 (toWeakSpace ℝ E xInf)) ∧
      ∀ y : E, Tendsto (fun k ↦ toWeakSpace ℝ E (x k)) atTop (𝓝 (toWeakSpace ℝ E y)) →
        y = xInf := by
  obtain ⟨z₀, hz₀⟩ := hS
  obtain ⟨ℓ₀, hℓ₀⟩ := hnorm z₀ hz₀
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hℓ₀.eventually (Iio_mem_nhds (lt_add_one ℓ₀)))
  have hne_fin : (Finset.range (N₀ + 1)).Nonempty :=
    ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ N₀)⟩
  let C₀ := max (ℓ₀ + 1) ((Finset.range (N₀ + 1)).sup' hne_fin (fun k ↦ ‖x k - z₀‖))
  have hx_bdd : ∃ R : ℝ, ∀ k : ℕ, x k ∈ closedBall (0 : E) R := by
    refine ⟨C₀ + ‖z₀‖, fun k ↦ ?_⟩
    rw [mem_closedBall_zero_iff]
    have h1 : ‖x k - z₀‖ ≤ C₀ := by
      rcases le_or_gt N₀ k with hk | hk
      · exact (hN₀ k hk).le.trans (le_max_left _ _)
      · exact (Finset.le_sup' (fun i ↦ ‖x i - z₀‖)
          (Finset.mem_range.2 (Nat.lt_succ_of_lt hk))).trans (le_max_right _ _)
    have h2 : ‖x k‖ ≤ ‖z₀‖ + ‖x k - z₀‖ := norm_le_insert' (x k) z₀
    linarith
  obtain ⟨R, hR⟩ := hx_bdd
  have hK_seq : IsSeqCompact (toWeakSpace ℝ E '' closedBall (0 : E) R) :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact
      (TauCeti.isCompact_toWeakSpace_closedBall hE 0 R)
  let w : ℕ → WeakSpace ℝ E := fun k ↦ toWeakSpace ℝ E (x k)
  have hw_mem : ∀ k : ℕ, w k ∈ toWeakSpace ℝ E '' closedBall (0 : E) R :=
    fun k ↦ mem_image_of_mem _ (hR k)
  obtain ⟨w₀, ⟨xInf, _, hw₀_eq⟩, φ₀, hφ₀_mono, hφ₀_lim⟩ := hK_seq hw_mem
  rw [← hw₀_eq] at hφ₀_lim
  have hxInf_S : xInf ∈ S := hcluster φ₀ xInf hφ₀_mono hφ₀_lim
  have huniq_subseq : ∀ (ψ : ℕ → ℕ) (y : E), StrictMono ψ →
      Tendsto (fun n ↦ w (ψ n)) atTop (𝓝 (toWeakSpace ℝ E y)) → y = xInf := by
    intro ψ y hψ_mono hψ_lim
    have hy_S : y ∈ S := hcluster ψ y hψ_mono hψ_lim
    by_contra hy_ne
    obtain ⟨ℓ₁, hℓ₁⟩ := hnorm xInf hxInf_S
    obtain ⟨ℓ₂, hℓ₂⟩ := hnorm y hy_S
    have hop1 := NormedSpace.HasOpialShifted.liminf_sub_lt_liminf_sub hφ₀_lim hy_ne
    have hop2 := NormedSpace.HasOpialShifted.liminf_sub_lt_liminf_sub hψ_lim (Ne.symm hy_ne)
    have heq1 : liminf (fun n ↦ ‖x (φ₀ n) - xInf‖) atTop = ℓ₁ :=
      (hℓ₁.comp hφ₀_mono.tendsto_atTop).liminf_eq
    have heq2 : liminf (fun n ↦ ‖x (φ₀ n) - y‖) atTop = ℓ₂ :=
      (hℓ₂.comp hφ₀_mono.tendsto_atTop).liminf_eq
    have heq3 : liminf (fun n ↦ ‖x (ψ n) - y‖) atTop = ℓ₂ :=
      (hℓ₂.comp hψ_mono.tendsto_atTop).liminf_eq
    have heq4 : liminf (fun n ↦ ‖x (ψ n) - xInf‖) atTop = ℓ₁ :=
      (hℓ₁.comp hψ_mono.tendsto_atTop).liminf_eq
    linarith
  have hw_tend : Tendsto w atTop (𝓝 (toWeakSpace ℝ E xInf)) := by
    by_contra hnot
    rw [Filter.tendsto_def] at hnot
    push Not at hnot
    obtain ⟨U, hU_nhds, hnot_mem⟩ := hnot
    have hfreq : ∃ᶠ k in atTop, w k ∉ U := Filter.not_eventually.1 hnot_mem
    obtain ⟨τ, hτ_mono, hτ_not⟩ := exists_strictMono_notMem_of_frequently hfreq
    obtain ⟨w₁, ⟨y, _, hw₁_eq⟩, σ, hσ_mono, hσ_lim⟩ := hK_seq fun n ↦ hw_mem (τ n)
    rw [← hw₁_eq] at hσ_lim
    have hy_eq : y = xInf := huniq_subseq (τ ∘ σ) y (hτ_mono.comp hσ_mono) hσ_lim
    rw [hy_eq] at hσ_lim
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hσ_lim.eventually hU_nhds)
    exact hτ_not (σ N) (hN N le_rfl)
  refine ⟨xInf, hxInf_S, hw_tend, fun y hy_lim ↦
    huniq_subseq id y strictMono_id hy_lim⟩

/-- **Opial's Weak Convergence Lemma on complete real Hilbert spaces**: if `S ⊆ H` is nonempty,
`lim_{k → ∞} ‖x_k - z‖` exists for every `z ∈ S`, and every weak subsequential limit of `(x_k)`
belongs to `S`, then `(x_k)` converges weakly in `H` to a unique `xInf ∈ S`. -/
theorem exists_unique_tendsto_toWeakSpace_hilbert {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {S : Set H} (hS : S.Nonempty) {x : ℕ → H}
    (hnorm : ∀ z ∈ S, ∃ ℓ : ℝ, Tendsto (fun k ↦ ‖x k - z‖) atTop (𝓝 ℓ))
    (hcluster : ∀ (φ : ℕ → ℕ) (xBar : H), StrictMono φ →
      Tendsto (fun n ↦ toWeakSpace ℝ H (x (φ n))) atTop (𝓝 (toWeakSpace ℝ H xBar)) → xBar ∈ S) :
    ∃ xInf ∈ S, Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xInf)) ∧
      ∀ y : H, Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H y)) →
        y = xInf :=
  exists_unique_tendsto_toWeakSpace_of_hasOpial surjective_inclusionInDoubleDual_real_hilbert
    hS hnorm hcluster

/-- On any finite-dimensional real Hilbert space `H`, weak convergence to `xInf` upgrades to norm
convergence `Tendsto x atTop (𝓝 xInf)`. -/
theorem tendsto_norm_of_tendsto_toWeakSpace_finiteDimensional {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {x : ℕ → H} {xInf : H}
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xInf))) :
    Tendsto x atTop (𝓝 xInf) := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : H)).1
    hw.isBounded_range_of_toWeakSpace
  have hx_mem : ∀ᶠ k in atTop, x k ∈ closedBall (0 : H) C :=
    Eventually.of_forall fun k ↦ hC (mem_range_self k)
  exact TauCeti.tendsto_of_tendsto_toWeakSpace_of_isCompact (isCompact_closedBall (0 : H) C)
    hx_mem hw

/-- **Opial's norm convergence lemma on finite-dimensional real Hilbert spaces**: if `S ⊆ H` is
nonempty, `lim_{k → ∞} ‖x_k - z‖` exists for every `z ∈ S`, and every weak subsequential limit of
`(x_k)` belongs to `S`, then `(x_k)` converges in norm to a unique `xInf ∈ S`. -/
theorem exists_unique_tendsto_norm_of_finiteDimensional_hilbert {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {S : Set H} (hS : S.Nonempty) {x : ℕ → H}
    (hnorm : ∀ z ∈ S, ∃ ℓ : ℝ, Tendsto (fun k ↦ ‖x k - z‖) atTop (𝓝 ℓ))
    (hcluster : ∀ (φ : ℕ → ℕ) (xBar : H), StrictMono φ →
      Tendsto (fun n ↦ toWeakSpace ℝ H (x (φ n))) atTop (𝓝 (toWeakSpace ℝ H xBar)) → xBar ∈ S) :
    ∃ xInf ∈ S, Tendsto x atTop (𝓝 xInf) ∧ ∀ y : H, Tendsto x atTop (𝓝 y) → y = xInf := by
  obtain ⟨xInf, hxInf_S, hw, huniq⟩ :=
    exists_unique_tendsto_toWeakSpace_hilbert hS hnorm hcluster
  have hstrong := tendsto_norm_of_tendsto_toWeakSpace_finiteDimensional hw
  refine ⟨xInf, hxInf_S, hstrong, fun y hy ↦ huniq y ?_⟩
  exact ((toWeakSpaceCLM ℝ H).continuous.tendsto y).comp hy

/-- **Composite convex weak cluster optimality**: if `f : E → ℝ` is continuous and convex,
`ψ : E → EReal` is proper, lower semicontinuous, with convex epigraph, `xStar` minimizes
`TauCeti.compositeObj f ψ` on `{w | ψ w ≠ ⊤}`, and a subsequence `x (φ n)` in `{w | ψ w ≠ ⊤}`
satisfies `compositeObj f ψ (x (φ n)) → compositeObj f ψ xStar` and converges weakly to `xBar`,
then `ψ xBar ≠ ⊤` and `xBar` also minimizes `compositeObj f ψ` with
`compositeObj f ψ xBar = compositeObj f ψ xStar`. -/
theorem mem_minimizers_compositeObj_of_tendsto_toWeakSpace {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {ψ : E → EReal}
    (hf_cont : Continuous f) (hf_conv : ConvexOn ℝ univ f)
    (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : E × ℝ | ψ p.1 ≤ p.2})
    {xStar : E} (hxStar_dom : ψ xStar ≠ ⊤)
    (hxStar_min : ∀ w : E, ψ w ≠ ⊤ → TauCeti.compositeObj f ψ xStar ≤ TauCeti.compositeObj f ψ w)
    {x : ℕ → E} {φ : ℕ → ℕ} {xBar : E}
    (hdom_seq : ∀ n : ℕ, ψ (x (φ n)) ≠ ⊤)
    (hval_lim : Tendsto (fun n ↦ TauCeti.compositeObj f ψ (x (φ n))) atTop
      (𝓝 (TauCeti.compositeObj f ψ xStar)))
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ E (x (φ n))) atTop (𝓝 (toWeakSpace ℝ E xBar))) :
    ψ xBar ≠ ⊤ ∧ TauCeti.compositeObj f ψ xBar = TauCeti.compositeObj f ψ xStar ∧
      TauCeti.erealCompositeObj f ψ xBar = TauCeti.erealCompositeObj f ψ xStar ∧
      ∀ w : E, ψ w ≠ ⊤ → TauCeti.compositeObj f ψ xBar ≤ TauCeti.compositeObj f ψ w := by
  set Fstar := TauCeti.compositeObj f ψ xStar
  have hsublevel : ∀ ε : ℝ, 0 < ε → ψ xBar ≤ ((Fstar + ε - f xBar : ℝ) : EReal) := fun ε hε ↦ by
    set c := Fstar + ε
    let C : Set E := {w : E | ψ w ≤ ((c - f w : ℝ) : EReal)}
    have hC_conv : Convex ℝ C := by
      intro w₁ hw₁ w₂ hw₂ a b ha hb hab
      change ψ (a • w₁ + b • w₂) ≤ ((c - f (a • w₁ + b • w₂) : ℝ) : EReal)
      have hepi : (a • (w₁, c - f w₁) + b • (w₂, c - f w₂)) ∈ {p : E × ℝ | ψ p.1 ≤ p.2} :=
        hconv hw₁ hw₂ ha hb hab
      change ψ (a • w₁ + b • w₂) ≤ ((a * (c - f w₁) + b * (c - f w₂) : ℝ) : EReal) at hepi
      have hf_j := hf_conv.2 (mem_univ w₁) (mem_univ w₂) ha hb hab
      simp only [smul_eq_mul] at hf_j
      have hlin : a * (c - f w₁) + b * (c - f w₂) ≤ c - f (a • w₁ + b • w₂) := by
        have hc1 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
        linarith
      exact hepi.trans (EReal.coe_le_coe_iff.2 hlin)
    have hC_closed : IsClosed C := by
      rw [← isOpen_compl_iff]
      refine isOpen_iff_mem_nhds.2 fun w₀ hw₀ ↦ ?_
      change ¬ ψ w₀ ≤ ((c - f w₀ : ℝ) : EReal) at hw₀
      push Not at hw₀
      obtain ⟨r, hr_gt, hr_lt⟩ : ∃ r : ℝ, c - f w₀ < r ∧ (r : EReal) < ψ w₀ := by
        rcases eq_or_ne (ψ w₀) ⊤ with htop | hntop
        · exact ⟨c - f w₀ + 1, by linarith, htop ▸ EReal.coe_lt_top _⟩
        · set s₀ := (ψ w₀).toReal
          have hcoe : ψ w₀ = (s₀ : EReal) := (EReal.coe_toReal hntop (hψ.ne_bot w₀)).symm
          have hlt_real : c - f w₀ < s₀ := by
            rw [hcoe, EReal.coe_lt_coe_iff] at hw₀; exact hw₀
          refine ⟨(c - f w₀ + s₀) / 2, by linarith, ?_⟩
          rw [hcoe, EReal.coe_lt_coe_iff]
          linarith
      have hU1 : IsOpen {w : E | (r : EReal) < ψ w} := hlsc.isOpen_preimage r
      have hU2 : IsOpen {w : E | c - f w < r} :=
        isOpen_lt (continuous_const.sub hf_cont) continuous_const
      refine Filter.mem_of_superset ((hU1.inter hU2).mem_nhds ⟨hr_lt, hr_gt⟩) ?_
      rintro w ⟨hw1, hw2⟩ hwC
      exact not_lt_of_ge hwC ((EReal.coe_lt_coe_iff.2 hw2).trans hw1)
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hval_lim.eventually (Iio_mem_nhds (by linarith : Fstar < c)))
    have hmem_tail : ∀ k : ℕ, x (φ (k + N)) ∈ C := fun k ↦ by
      have hlt : TauCeti.compositeObj f ψ (x (φ (k + N))) < c := hN (k + N) (Nat.le_add_left N k)
      rw [TauCeti.compositeObj_def] at hlt
      have hdom := hdom_seq (k + N)
      change ψ (x (φ (k + N))) ≤ ((c - f (x (φ (k + N))) : ℝ) : EReal)
      rw [← EReal.coe_toReal hdom (hψ.ne_bot _), EReal.coe_le_coe_iff]
      linarith
    have hweak_tail : Tendsto (fun k ↦ toWeakSpace ℝ E (x (φ (k + N)))) atTop
        (𝓝 (toWeakSpace ℝ E xBar)) := hweak.comp (tendsto_add_atTop_nat N)
    exact hC_conv.mem_of_tendsto_weak hC_closed hmem_tail hweak_tail
  have hxBar_dom : ψ xBar ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) (hsublevel 1 zero_lt_one)
  have hle_star : TauCeti.compositeObj f ψ xBar ≤ Fstar := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hle := hsublevel ε hε
    rw [← EReal.coe_toReal hxBar_dom (hψ.ne_bot xBar), EReal.coe_le_coe_iff] at hle
    rw [TauCeti.compositeObj_def]
    linarith
  have hge_star : Fstar ≤ TauCeti.compositeObj f ψ xBar := hxStar_min xBar hxBar_dom
  have heq : TauCeti.compositeObj f ψ xBar = Fstar := le_antisymm hle_star hge_star
  have hereal : TauCeti.erealCompositeObj f ψ xBar = TauCeti.erealCompositeObj f ψ xStar := by
    rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ.ne_bot xBar) hxBar_dom,
      TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ.ne_bot xStar) hxStar_dom, heq]
  exact ⟨hxBar_dom, heq, hereal, fun w hw ↦ heq ▸ hxStar_min w hw⟩

/-- Nonzero harmonic-scaled trajectory on any nontrivial real inner product space achieving
weak convergence to `0` together with logarithmic `liminf` vanishing. -/
theorem exists_ne_zero_tendsto_toWeakSpace_smul_inv {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (v : H) (x : ℕ → H), v ≠ 0 ∧ x 1 ≠ 0 ∧
      Filter.liminf (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) * Real.log (k : ℝ)) atTop = 0 ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H 0)) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let x : ℕ → H := fun k ↦ (1 / ((k : ℝ) + 1)) • v
  have hx1 : x 1 ≠ 0 := by
    dsimp only [x]
    exact smul_ne_zero (by norm_num) hv
  have hsum_β : Summable fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) / (k : ℝ) := by
    have hp2 : Summable fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
      (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
    have hshift : Summable fun m : ℕ ↦
        (1 / (((m + 1 : ℕ) : ℝ) + 1)) / ((m + 1 : ℕ) : ℝ) := by
      refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_) hp2
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      rw [div_div, one_div]
      refine inv_anti₀ (pow_pos hm_pos 2) ?_
      nlinarith
    exact (summable_nat_add_iff 1).1 hshift
  have hliminf := liminf_mul_log_eq_zero_of_summable_div (fun k ↦ by positivity) hsum_β
  have hx_norm : Tendsto x atTop (𝓝 0) := by
    simpa only [zero_smul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const v
  have hx_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H 0)) :=
    ((toWeakSpaceCLM ℝ H).continuous.tendsto 0).comp hx_norm
  exact ⟨v, x, hv, hx1, hliminf, hx_weak⟩

end OpialWeakConvergence

end PaperLib.Optimization

end
