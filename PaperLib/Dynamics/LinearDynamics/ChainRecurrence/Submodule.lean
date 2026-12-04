/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.LinearDynamics.ChainRecurrence.Basic
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.Analysis.LocallyConvex.BalancedCoreHull
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Linear Dynamics: Unique Chain Recurrent Class and the Chain Recurrent Submodule

This module establishes the linear structure and invariance properties of the chain recurrent locus
of a continuous linear endomorphism `T : X →L[𝕜] X` under standard Lean axioms:

- **Additive and scalar closure of chain reachability through `0`**: pointwise sums of chains
  reaching `0` (`Dynamics.ChainReaches.add_zero`) and starting at `0`
  (`Dynamics.ChainReaches.zero_add`) via zero-padding, together with negation
  (`Dynamics.ChainReaches.neg`, `Dynamics.IsTopChainRecurrentVector.neg`) and scalar multiplication
  (`Dynamics.ChainReaches.smul`, `Dynamics.IsTopChainRecurrentVector.smul`).
- **Unique chain recurrent class through `0`**: on any topological vector space over an `RCLike`
  field `𝕜`, block-ramp scalar homotopy shows that `x` is chain recurrent for `T` if and only if
  `x` chain-reaches `0` and `0` chain-reaches `x`
  (`Dynamics.isTopChainRecurrentVector_iff_chainReaches_zero`).
- **Closed invariant submodule and restricted operator**: the closed `T`-invariant `𝕜`-submodule
  `Dynamics.chainRecurrentSubmodule`, the induced continuous linear restriction
  `Dynamics.chainRecurrentRestrict`, invariant subspace inclusion
  (`Dynamics.chainRecurrentSubmodule_restrict_map_le`), inversion symmetry
  (`Dynamics.chainRecurrentSubmodule_symm`), restricted continuous linear automorphism
  (`Dynamics.chainRecurrentEquiv`), and topological conjugacy transport
  (`Dynamics.chainRecurrentSubmodule_conj`).

## Main declarations

- `Dynamics.ChainReaches.add_zero`, `Dynamics.ChainReaches.zero_add`, `Dynamics.ChainReaches.neg`,
  `Dynamics.ChainReaches.smul`: additive and scalar closure of `Dynamics.ChainReaches`.
- `Dynamics.isTopChainRecurrentVector_iff_chainReaches_zero`: characterization of chain recurrent
  vectors via bidirectional chain reachability through `0` over `RCLike` fields.
- `Dynamics.chainRecurrentSubmodule`, `Dynamics.isClosed_chainRecurrentSubmodule`,
  `Dynamics.chainRecurrentRestrict`, `Dynamics.chainRecurrentEquiv`: the closed `T`-invariant
  submodule `CR(T)` and its restricted endomorphism and automorphism.
- `Dynamics.chainRecurrentSubmodule_restrict_map_le`, `Dynamics.chainRecurrentSubmodule_symm`,
  `Dynamics.chainRecurrentSubmodule_conj`: subspace monotonicity, inversion symmetry, and
  conjugacy equivariance of `Dynamics.chainRecurrentSubmodule`.
-/

public section

open Filter Set Topology

namespace Dynamics

/-! ### Additive and scalar closure of chain reachability -/

section AdditiveChainClosure
variable {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
  [IsTopologicalAddGroup X]

private lemma exists_symm_add_nhds_zero {U : Set X} (hU : U ∈ 𝓝 (0 : X)) :
    ∃ V ∈ 𝓝 (0 : X), (0 : X) ∈ V ∧ (∀ v ∈ V, -v ∈ V) ∧ ∀ a ∈ V, ∀ b ∈ V, a + b ∈ U := by
  have hadd : Tendsto (fun p : X × X ↦ p.1 + p.2) (𝓝 ((0 : X), (0 : X))) (𝓝 (0 : X)) := by
    simpa only [add_zero] using continuous_add.tendsto ((0 : X), (0 : X))
  rw [nhds_prod_eq] at hadd
  obtain ⟨V₀, hV₀, hV₀U⟩ := Filter.mem_prod_self_iff.mp (hadd hU)
  let V : Set X := V₀ ∩ Neg.neg ⁻¹' V₀
  have hV : V ∈ 𝓝 (0 : X) :=
    Filter.inter_mem hV₀ (continuous_neg.continuousAt.preimage_mem_nhds (by simpa using hV₀))
  refine ⟨V, hV, mem_of_mem_nhds hV, fun v hv ↦ ⟨hv.2, by simpa only [Set.mem_preimage,
    neg_neg] using hv.1⟩, fun a ha b hb ↦ @hV₀U (a, b) ⟨ha.1, hb.1⟩⟩

/-- Pointwise sum of two chains reaching `0` reaches `0` (via right zero-padding to `max m₁ m₂`). -/
theorem ChainReaches.add_zero {T : X →L[𝕜] X} {x₁ x₂ : X}
    (h₁ : ChainReaches T x₁ 0) (h₂ : ChainReaches T x₂ 0) :
    ChainReaches T (x₁ + x₂) 0 := by
  rw [chainReaches_iff]
  intro U hU
  obtain ⟨V, hV, h0V, _, hVVU⟩ := exists_symm_add_nhds_zero hU
  obtain ⟨m₁, u₁, hu₁⟩ := chainReaches_iff.mp h₁ V hV
  obtain ⟨m₂, u₂, hu₂⟩ := chainReaches_iff.mp h₂ V hV
  let M : ℕ := max m₁ m₂
  let w₁ : ℕ → X := fun i ↦ if i ≤ m₁ then u₁ i else 0
  let w₂ : ℕ → X := fun i ↦ if i ≤ m₂ then u₂ i else 0
  have hp₁ : IsNhdsChain T V x₁ 0 M w₁ := hu₁.padRightZero h0V (le_max_left m₁ m₂)
  have hp₂ : IsNhdsChain T V x₂ 0 M w₂ := hu₂.padRightZero h0V (le_max_right m₁ m₂)
  rcases isNhdsChain_iff.mp hp₁ with ⟨hM, hp₁0, hp₁M, hstep₁⟩
  rcases isNhdsChain_iff.mp hp₂ with ⟨_, hp₂0, hp₂M, hstep₂⟩
  refine ⟨M, fun i ↦ w₁ i + w₂ i, isNhdsChain_iff.mpr ⟨hM, by rw [hp₁0, hp₂0],
    by simp [hp₁M, hp₂M], fun i hi ↦ ?_⟩⟩
  rw [show (w₁ (i + 1) + w₂ (i + 1)) - T (w₁ i + w₂ i) =
    (w₁ (i + 1) - T (w₁ i)) + (w₂ (i + 1) - T (w₂ i)) by rw [map_add]; abel]
  exact hVVU _ (hstep₁ i hi) _ (hstep₂ i hi)

/-- Pointwise sum of two chains starting at `0` reaches `y₁ + y₂` (via left zero-padding to
`max m₁ m₂`). -/
theorem ChainReaches.zero_add {T : X →L[𝕜] X} {y₁ y₂ : X}
    (h₁ : ChainReaches T 0 y₁) (h₂ : ChainReaches T 0 y₂) :
    ChainReaches T 0 (y₁ + y₂) := by
  rw [chainReaches_iff]
  intro U hU
  obtain ⟨V, hV, h0V, _, hVVU⟩ := exists_symm_add_nhds_zero hU
  obtain ⟨m₁, u₁, hu₁⟩ := chainReaches_iff.mp h₁ V hV
  obtain ⟨m₂, u₂, hu₂⟩ := chainReaches_iff.mp h₂ V hV
  let M : ℕ := max m₁ m₂
  let w₁ : ℕ → X := fun i ↦ if i ≤ M - m₁ then 0 else u₁ (i - (M - m₁))
  let w₂ : ℕ → X := fun i ↦ if i ≤ M - m₂ then 0 else u₂ (i - (M - m₂))
  have hp₁ : IsNhdsChain T V 0 y₁ M w₁ := hu₁.padLeftZero h0V (le_max_left m₁ m₂)
  have hp₂ : IsNhdsChain T V 0 y₂ M w₂ := hu₂.padLeftZero h0V (le_max_right m₁ m₂)
  rcases isNhdsChain_iff.mp hp₁ with ⟨hM, hp₁0, hp₁M, hstep₁⟩
  rcases isNhdsChain_iff.mp hp₂ with ⟨_, hp₂0, hp₂M, hstep₂⟩
  refine ⟨M, fun i ↦ w₁ i + w₂ i, isNhdsChain_iff.mpr ⟨hM, by simp [hp₁0, hp₂0],
    by rw [hp₁M, hp₂M], fun i hi ↦ ?_⟩⟩
  rw [show (w₁ (i + 1) + w₂ (i + 1)) - T (w₁ i + w₂ i) =
    (w₁ (i + 1) - T (w₁ i)) + (w₂ (i + 1) - T (w₂ i)) by rw [map_add]; abel]
  exact hVVU _ (hstep₁ i hi) _ (hstep₂ i hi)

/-- Negation preserves `Dynamics.ChainReaches`. -/
theorem ChainReaches.neg {T : X →L[𝕜] X} {x y : X} (h : ChainReaches T x y) :
    ChainReaches T (-x) (-y) := by
  rw [chainReaches_iff]
  intro U hU
  obtain ⟨m, u, hu⟩ := chainReaches_iff.mp h (Neg.neg ⁻¹' U)
    (continuous_neg.continuousAt.preimage_mem_nhds (by simpa using hU))
  rcases isNhdsChain_iff.mp hu with ⟨hm, hu0, hum, hstep⟩
  refine ⟨m, fun i ↦ -u i, isNhdsChain_iff.mpr ⟨hm, by simp [hu0], by simp [hum], fun i hi ↦ ?_⟩⟩
  rw [show -u (i + 1) - T (-u i) = -(u (i + 1) - T (u i)) by rw [map_neg]; abel]
  exact hstep i hi

/-- Negation preserves `Dynamics.IsTopChainRecurrentVector`. -/
theorem IsTopChainRecurrentVector.neg {T : X →L[𝕜] X} {x : X}
    (hx : IsTopChainRecurrentVector T x) : IsTopChainRecurrentVector T (-x) := by
  rw [isTopChainRecurrentVector_def] at hx ⊢
  exact hx.neg
end AdditiveChainClosure

section ScalarChainClosure
variable {𝕜 X : Type*} [CommSemiring 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
  [ContinuousConstSMul 𝕜 X]

/-- Scalar multiplication preserves `Dynamics.ChainReaches`. -/
theorem ChainReaches.smul {T : X →L[𝕜] X} {x y : X} (h : ChainReaches T x y) (c : 𝕜) :
    ChainReaches T (c • x) (c • y) :=
  h.map_of_intertwine (c • ContinuousLinearMap.id 𝕜 X) fun z ↦ by simp

/-- Scalar multiplication preserves `Dynamics.IsTopChainRecurrentVector`. -/
theorem IsTopChainRecurrentVector.smul {T : X →L[𝕜] X} {x : X}
    (hx : IsTopChainRecurrentVector T x) (c : 𝕜) : IsTopChainRecurrentVector T (c • x) := by
  rw [isTopChainRecurrentVector_def] at hx ⊢
  exact hx.smul c
end ScalarChainClosure

/-! ### Block-ramp scalar homotopy and the chain recurrent submodule -/

section BlockRampHelper
private def blockRamp {𝕜 X : Type*} [SMul 𝕜 X] (m : ℕ) (u : ℕ → X) (c : ℕ → 𝕜) (k : ℕ) : X :=
  if k = 0 then c 0 • u 0 else c ((k - 1) / m + 1) • u ((k - 1) % m + 1)

private lemma blockRamp_mul {𝕜 X : Type*} [SMul 𝕜 X] (m : ℕ) (hm : 1 ≤ m) (u : ℕ → X) (x : X)
    (hu0 : u 0 = x) (hum : u m = x) (c : ℕ → 𝕜) (b : ℕ) : blockRamp m u c (m * b) = c b • x := by
  by_cases hb : b = 0
  · subst hb; simp [blockRamp, hu0]
  · have hpos : 0 < m := hm
    have hmb_ne : m * b ≠ 0 := Nat.mul_ne_zero (by omega) hb
    have hdecomp : m * b - 1 = m * (b - 1) + (m - 1) := by
      rcases Nat.exists_eq_succ_of_ne_zero hb with ⟨b', rfl⟩
      change m * (b' + 1) - 1 = m * b' + (m - 1); rw [Nat.mul_succ]; omega
    have hdiv : (m * b - 1) / m + 1 = b := by
      rw [hdecomp, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega : m - 1 < m), add_zero]; omega
    have hmod : (m * b - 1) % m + 1 = m := by
      rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : m - 1 < m)]; omega
    simp only [blockRamp, hmb_ne, ↓reduceIte, hdiv, hmod, hum]

private lemma isNhdsChain_blockRamp {𝕜 X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] {T : X →L[𝕜] X} {U V₁ W : Set X} {x : X} {m N : ℕ} {u : ℕ → X}
    (h0V₁ : (0 : X) ∈ V₁) (hV₁U : ∀ a ∈ V₁, ∀ b ∈ V₁, a + b ∈ U) (hWV₁ : W ⊆ V₁)
    (hWbal : Balanced 𝕜 W) (hN : 1 ≤ N) (hu : IsNhdsChain T W x x m u) (c : ℕ → 𝕜)
    (hc_norm : ∀ b < N, ‖c (b + 1)‖ ≤ 1) (hc_step : ∀ b < N, (c (b + 1) - c b) • T x ∈ V₁) :
    IsNhdsChain T U (c 0 • x) (c N • x) (m * N) (blockRamp m u c) := by
  rcases isNhdsChain_iff.mp hu with ⟨hm, hu0, hum, hstep⟩
  have hm_pos : 0 < m := hm
  refine isNhdsChain_iff.mpr
    ⟨Nat.mul_le_mul hm hN, ?_, blockRamp_mul m hm u x hu0 hum c N, fun i hi ↦ ?_⟩
  · simpa only [Nat.mul_zero] using blockRamp_mul m hm u x hu0 hum c 0
  · let b : ℕ := i / m
    let r₀ : ℕ := i % m
    have hbN : b < N := (Nat.div_lt_iff_lt_mul hm_pos).mpr (by simpa only [mul_comm] using hi)
    have hr₀m : r₀ < m := Nat.mod_lt i hm_pos
    rw [show blockRamp m u c (i + 1) = c (b + 1) • u (r₀ + 1) by simp [blockRamp, b, r₀]]
    by_cases hr₀ : r₀ = 0
    · have hi_eq : i = m * b := by have := Nat.div_add_mod i m; dsimp only [b, r₀] at hr₀ ⊢; omega
      rw [hi_eq, blockRamp_mul m hm u x hu0 hum c b, map_smul]; simp only [hr₀, zero_add]
      rw [show c (b + 1) • u 1 - c b • T x =
          c (b + 1) • (u 1 - T (u 0)) + (c (b + 1) - c b) • T x by
        rw [hu0, smul_sub, sub_smul]; abel]
      exact hV₁U _ (hWV₁ (hWbal _ (hc_norm b hbN) (smul_mem_smul_set (hstep 0 hm_pos)))) _
        (hc_step b hbN)
    · have hi_ne : i ≠ 0 := fun h0 ↦ hr₀ (by simp [r₀, h0])
      have hdecomp : i - 1 = m * b + (r₀ - 1) := by
        have := Nat.div_add_mod i m; dsimp only [b, r₀] at hr₀ ⊢; omega
      have hdiv : (i - 1) / m + 1 = b + 1 := by
        rw [hdecomp, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt (by omega : r₀ - 1 < m), add_zero]
      have hmod : (i - 1) % m + 1 = r₀ := by
        rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : r₀ - 1 < m)]; omega
      rw [show blockRamp m u c i = c (b + 1) • u r₀ by
        simp only [blockRamp, hi_ne, ↓reduceIte, hdiv, hmod], map_smul, ← smul_sub]
      simpa only [add_zero] using hV₁U _
        (hWV₁ (hWbal _ (hc_norm b hbN) (smul_mem_smul_set (hstep r₀ hr₀m)))) 0 h0V₁
end BlockRampHelper

section RCLikeSubmodule
variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X]

/-- **Unique chain recurrent class through `0`**: on a topological vector space over an `RCLike`
field `𝕜`, a vector `x` is chain recurrent for `T` if and only if `x` chain-reaches `0` and `0`
chain-reaches `x`. -/
theorem isTopChainRecurrentVector_iff_chainReaches_zero (T : X →L[𝕜] X) (x : X) :
    IsTopChainRecurrentVector T x ↔ ChainReaches T x 0 ∧ ChainReaches T 0 x := by
  refine ⟨fun hx ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have hboth : ∀ U ∈ 𝓝 (0 : X), (∃ m : ℕ, ∃ u : ℕ → X, IsNhdsChain T U x 0 m u) ∧
        (∃ m : ℕ, ∃ u : ℕ → X, IsNhdsChain T U 0 x m u) := fun U hU ↦ by
      obtain ⟨V₁, hV₁, h0V₁, hV₁symm, hV₁U⟩ := exists_symm_add_nhds_zero hU
      have htend_k : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : 𝕜))⁻¹) atTop (𝓝 (0 : 𝕜)) := by
        have hnorm : (fun n : ℕ ↦ ‖(((n + 1 : ℕ) : 𝕜))⁻¹‖) = fun n : ℕ ↦ 1 / ((n : ℝ) + 1) :=
          funext fun n ↦ by rw [norm_inv, RCLike.norm_natCast]; push_cast; rw [one_div]
        rw [tendsto_zero_iff_norm_tendsto_zero, hnorm]
        exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have htend_smul : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : 𝕜))⁻¹ • T x) atTop (𝓝 (0 : X)) := by
        simpa only [zero_smul] using htend_k.smul_const (T x)
      obtain ⟨n₀, hn₀⟩ := (htend_smul.eventually hV₁).exists
      let N : ℕ := n₀ + 1
      have hN : 1 ≤ N := Nat.succ_pos n₀
      have hN_ne : (N : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      obtain ⟨m, u, hu⟩ := isTopChainRecurrentVector_iff.mp hx
        (balancedCore 𝕜 V₁) (balancedCore_mem_nhds_zero hV₁)
      refine ⟨?_, ?_⟩
      · let c₁ : ℕ → 𝕜 := fun b ↦ ((N - b : ℕ) : 𝕜) / (N : 𝕜)
        have hchain := isNhdsChain_blockRamp h0V₁ hV₁U (balancedCore_subset V₁)
          (balancedCore.balanced V₁) hN hu c₁
          (fun b _ ↦ by simp only [c₁, norm_div, RCLike.norm_natCast]; rw [div_le_one
            (Nat.cast_pos.mpr (by omega))]; exact_mod_cast Nat.sub_le N (b + 1))
          (fun b hb ↦ by
            have hcast : ((N - b : ℕ) : 𝕜) = ((N - (b + 1) : ℕ) : 𝕜) + 1 := by
              exact_mod_cast (by omega : N - b = N - (b + 1) + 1)
            rw [show c₁ (b + 1) - c₁ b = -((N : 𝕜))⁻¹ by
              dsimp only [c₁]; rw [hcast]; ring, neg_smul]
            exact hV₁symm _ hn₀)
        rw [show c₁ 0 = 1 by simp [c₁, hN_ne], one_smul, show c₁ N = 0 by simp [c₁],
          zero_smul] at hchain
        exact ⟨m * N, blockRamp m u c₁, hchain⟩
      · let c₂ : ℕ → 𝕜 := fun b ↦ (b : 𝕜) / (N : 𝕜)
        have hchain := isNhdsChain_blockRamp h0V₁ hV₁U (balancedCore_subset V₁)
          (balancedCore.balanced V₁) hN hu c₂
          (fun b hb ↦ by simp only [c₂, norm_div, RCLike.norm_natCast]; rw [div_le_one
            (Nat.cast_pos.mpr (by omega))]; exact_mod_cast (by omega : b + 1 ≤ N))
          (fun b _ ↦ by
            rw [show c₂ (b + 1) - c₂ b = ((N : 𝕜))⁻¹ by dsimp only [c₂]; push_cast; ring]
            exact hn₀)
        rw [show c₂ 0 = 0 by simp [c₂], zero_smul, show c₂ N = 1 by simp [c₂, hN_ne],
          one_smul] at hchain
        exact ⟨m * N, blockRamp m u c₂, hchain⟩
    exact ⟨chainReaches_iff.mpr fun U hU ↦ (hboth U hU).1,
      chainReaches_iff.mpr fun U hU ↦ (hboth U hU).2⟩
  · rw [isTopChainRecurrentVector_def]
    exact h1.trans h2

/-- Sum of two chain recurrent vectors is chain recurrent. -/
theorem IsTopChainRecurrentVector.add {T : X →L[𝕜] X} {x y : X}
    (hx : IsTopChainRecurrentVector T x) (hy : IsTopChainRecurrentVector T y) :
    IsTopChainRecurrentVector T (x + y) := by
  obtain ⟨hx0, h0x⟩ := (isTopChainRecurrentVector_iff_chainReaches_zero T x).mp hx
  obtain ⟨hy0, h0y⟩ := (isTopChainRecurrentVector_iff_chainReaches_zero T y).mp hy
  exact (isTopChainRecurrentVector_iff_chainReaches_zero T (x + y)).mpr
    ⟨hx0.add_zero hy0, h0x.zero_add h0y⟩

/-- Difference of two chain recurrent vectors is chain recurrent. -/
theorem IsTopChainRecurrentVector.sub {T : X →L[𝕜] X} {x y : X}
    (hx : IsTopChainRecurrentVector T x) (hy : IsTopChainRecurrentVector T y) :
    IsTopChainRecurrentVector T (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

/-- The `𝕜`-submodule `CR(T)` of chain recurrent vectors for `T : X →L[𝕜] X`. -/
def chainRecurrentSubmodule (T : X →L[𝕜] X) : Submodule 𝕜 X where
  carrier := {x : X | IsTopChainRecurrentVector T x}
  zero_mem' := isTopChainRecurrentVector_zero T
  add_mem' hx hy := hx.add hy
  smul_mem' c _ hx := hx.smul c

/-- Carrier characterization of `Dynamics.chainRecurrentSubmodule`. -/
lemma coe_chainRecurrentSubmodule (T : X →L[𝕜] X) :
    (chainRecurrentSubmodule T : Set X) = {x : X | IsTopChainRecurrentVector T x} := by rfl

/-- Membership equivalence for `Dynamics.chainRecurrentSubmodule`. -/
@[simp, grind =] lemma mem_chainRecurrentSubmodule_iff {T : X →L[𝕜] X} {x : X} :
    x ∈ chainRecurrentSubmodule T ↔ IsTopChainRecurrentVector T x := Iff.rfl

/-- An operator `T` is chain recurrent if and only if `chainRecurrentSubmodule T = ⊤`. -/
theorem isTopChainRecurrent_iff_chainRecurrentSubmodule_eq_top (T : X →L[𝕜] X) :
    IsTopChainRecurrent T ↔ chainRecurrentSubmodule T = ⊤ := by
  simp only [isTopChainRecurrent_iff, Submodule.eq_top_iff', mem_chainRecurrentSubmodule_iff]

/-- The chain recurrent submodule `chainRecurrentSubmodule T` is closed in `X`. -/
theorem isClosed_chainRecurrentSubmodule (T : X →L[𝕜] X) :
    IsClosed (chainRecurrentSubmodule T : Set X) :=
  isClosed_setOf_isTopChainRecurrentVector T

/-- Forward `T`-invariance of `chainRecurrentSubmodule T`. -/
theorem chainRecurrentSubmodule_map_le (T : X →L[𝕜] X) :
    (chainRecurrentSubmodule T).map T.toLinearMap ≤ chainRecurrentSubmodule T := by
  rintro _ ⟨x, hx, rfl⟩; exact hx.map

/-- The continuous linear restriction `T|_{CR(T)}` of `T` to `chainRecurrentSubmodule T`. -/
def chainRecurrentRestrict (T : X →L[𝕜] X) :
    chainRecurrentSubmodule T →L[𝕜] chainRecurrentSubmodule T :=
  T.restrict (p := chainRecurrentSubmodule T) (q := chainRecurrentSubmodule T) fun _ hx ↦
    mem_chainRecurrentSubmodule_iff.mpr (mem_chainRecurrentSubmodule_iff.mp hx).map

/-- Definitional equality for `Dynamics.chainRecurrentRestrict`. -/
lemma chainRecurrentRestrict_def (T : X →L[𝕜] X) :
    chainRecurrentRestrict T =
      T.restrict (p := chainRecurrentSubmodule T) (q := chainRecurrentSubmodule T) (fun _ hx ↦
        mem_chainRecurrentSubmodule_iff.mpr (mem_chainRecurrentSubmodule_iff.mp hx).map) := by
  rfl

/-- Coercion evaluation for `Dynamics.chainRecurrentRestrict`. -/
@[simp, grind =] lemma coe_chainRecurrentRestrict_apply (T : X →L[𝕜] X)
    (x : chainRecurrentSubmodule T) : (chainRecurrentRestrict T x : X) = T x := by rfl

/-- Iterated operator powers of `Dynamics.chainRecurrentRestrict` agree with `T ^ n` on `X`. -/
@[simp] lemma coe_chainRecurrentRestrict_pow_apply (T : X →L[𝕜] X) (n : ℕ)
    (x : chainRecurrentSubmodule T) :
    (((chainRecurrentRestrict T ^ n) x : chainRecurrentSubmodule T) : X) = (T ^ n) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, coe_chainRecurrentRestrict_apply, ih, ← mul_apply_eq_comp,
      ← pow_succ']

/-- For any `T`-invariant submodule `Y`, `CR(T|_Y)` embeds into `CR(T)`. -/
theorem chainRecurrentSubmodule_restrict_map_le {T : X →L[𝕜] X} {Y : Submodule 𝕜 X}
    (hY : ∀ y ∈ Y, T y ∈ Y) :
    (chainRecurrentSubmodule (T.restrict hY)).map Y.subtype ≤ chainRecurrentSubmodule T := by
  rintro _ ⟨y, hy, rfl⟩; exact IsTopChainRecurrentVector.of_restrict hy

/-- Inversion symmetry of the chain recurrent submodule: `CR(e.symm) = CR(e)`. -/
theorem chainRecurrentSubmodule_symm (e : X ≃L[𝕜] X) :
    chainRecurrentSubmodule (e.symm : X →L[𝕜] X) = chainRecurrentSubmodule (e : X →L[𝕜] X) := by
  ext x; exact isTopChainRecurrentVector_symm_iff e x

/-- For `e : X ≃L[𝕜] X`, `CR(e)` restricts to an automorphism `CR(e) ≃L[𝕜] CR(e)`. -/
def chainRecurrentEquiv (e : X ≃L[𝕜] X) :
    chainRecurrentSubmodule (e : X →L[𝕜] X) ≃L[𝕜] chainRecurrentSubmodule (e : X →L[𝕜] X) where
  toFun x := ⟨e x, x.2.map⟩
  invFun x := ⟨e.symm x, x.2.symm_map⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv x := Subtype.ext (e.apply_symm_apply x.1)
  map_add' x y := Subtype.ext (e.map_add x.1 y.1)
  map_smul' c x := Subtype.ext (e.map_smul c x.1)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- Coercion evaluation for `Dynamics.chainRecurrentEquiv`. -/
@[simp, grind =] lemma coe_chainRecurrentEquiv_apply (e : X ≃L[𝕜] X)
    (x : chainRecurrentSubmodule (e : X →L[𝕜] X)) : (chainRecurrentEquiv e x : X) = e x := by rfl

/-- Inverse coercion evaluation for `Dynamics.chainRecurrentEquiv`. -/
@[simp, grind =] lemma coe_chainRecurrentEquiv_symm_apply (e : X ≃L[𝕜] X)
    (x : chainRecurrentSubmodule (e : X →L[𝕜] X)) :
    ((chainRecurrentEquiv e).symm x : X) = e.symm x := by rfl
end RCLikeSubmodule

section ConjugacySubmodule
variable {𝕜 X Y : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X] [AddCommGroup Y] [Module 𝕜 Y]
  [TopologicalSpace Y] [IsTopologicalAddGroup Y] [ContinuousSMul 𝕜 Y]

/-- Conjugation by `e : X ≃L[𝕜] Y` maps `chainRecurrentSubmodule T` onto the conjugated
submodule. -/
theorem chainRecurrentSubmodule_conj (e : X ≃L[𝕜] Y) (T : X →L[𝕜] X) :
    chainRecurrentSubmodule ((e : X →L[𝕜] Y).comp (T.comp (e.symm : Y →L[𝕜] X))) =
      (chainRecurrentSubmodule T).map e.toLinearMap := by
  ext y; rw [mem_chainRecurrentSubmodule_iff, Submodule.mem_map]
  refine ⟨fun hy ↦ ⟨e.symm y, (isTopChainRecurrentVector_conj_iff e T (e.symm y)).mp
    (by simpa only [e.apply_symm_apply] using hy), e.apply_symm_apply y⟩, ?_⟩
  rintro ⟨x, hx, rfl⟩; exact (isTopChainRecurrentVector_conj_iff e T x).mpr hx
end ConjugacySubmodule

end Dynamics
