/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.AdelicTheta.Sec2_2_1.Cocompact
public import PaperLib.NumberTheory.AdelicTheta.Sec2_2_1.NormShell
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn

import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

/-!
# Averaging norm powers over a full lattice

This file develops convergence, uniform convergence, continuity, and shell-decomposition bounds for
sums of negative powers of norms over a full `ℤ`-lattice in a finite-dimensional real normed space
(and in particular `Fin N → ℝ` equipped with the `ℓ∞` norm), building on the cocompactness,
seminorm-equivalence, uniform-separation, and unit-width norm-shell counting results of
`PaperLib.NumberTheory.AdelicTheta.Sec2_2_1.Cocompact` and
`PaperLib.NumberTheory.AdelicTheta.Sec2_2_1.NormShell`.

## Main declarations

* `ZLattice.shiftedShellSet`: the set `{(ξ, x) ∈ ((Γ : Set E) \ (-K)) × K | ‖ξ + x‖ ∈ [m, m + 1)}`
  of pairs with shifted vector in the `m`-th unit-width norm shell.
* `ZLattice.shiftedShellFiber`: the fiber `{ξ ∈ (Γ : Set E) \ (-K) | ‖ξ + x‖ ∈ [m, m + 1)}` over
  `x`.
* `ZLattice.finite_shiftedShellFiber`: finiteness of each shell fiber.
* `ZLattice.shiftedShellFiber_subset_biUnion_zero`: triangle-inequality inclusion of the fiber over
  `x` into the union of unshifted shells with indices in `[m - ⌈‖x‖⌉₊, m + ⌈‖x‖⌉₊]`.
* `ZLattice.exists_ncard_shiftedShellFiber_le`, `ZLattice.exists_ncard_shiftedShellFiber_le_of_pos`:
  uniform-in-`x` polynomial upper bounds `|Z_{m,x}| ≤ C * (m + 1) ^ (finrank ℝ E - 1)` and
  `|Z_{m,x}| ≤ C * m ^ (finrank ℝ E - 1)` (for `1 ≤ m`) over all `x : E`.
* `ZLattice.summable_seminorm_add_rpow_of_notMem_neg`: pointwise absolute summability of
  `ξ ↦ p (ξ + x) ^ (-σ)` on `(Γ : Set E) \ (-K)` for `σ > finrank ℝ E`.
* `ZLattice.exists_tsum_seminorm_add_rpow_le_shell_pseries`: uniform shell-decomposition `p`-series
  bound for `∑' ξ : ((Γ : Set E) \ (-K)), p (ξ + x) ^ (-σ)` over `x ∈ K` and `σ > finrank ℝ E`.
* `ZLattice.hasSumUniformlyOn_seminorm_add_rpow_prod`,
  `ZLattice.summableUniformlyOn_seminorm_add_rpow_prod`: uniform convergence of
  `∑ ξ ∈ (Γ : Set E) \ (-K), p (ξ + x) ^ (-σ)` for `(σ, x) ∈ [finrank ℝ E + ε, ∞) × K` for every
  `ε > 0`.
* `ZLattice.hasSumUniformlyOn_seminorm_add_rpow`, `ZLattice.summableUniformlyOn_seminorm_add_rpow`:
  uniform convergence in `x ∈ K` for fixed `σ > finrank ℝ E`.
* `ZLattice.continuousOn_tsum_seminorm_add_rpow_prod`,
  `ZLattice.continuousOn_tsum_seminorm_add_rpow`: continuity of the lattice sum on
  `(finrank ℝ E, ∞) × K` and on `K`.
* `ZLattice.hasSumUniformlyOn_seminorm_sub_rpow_prod`,
  `ZLattice.hasSumUniformlyOn_seminorm_sub_rpow`,
  `ZLattice.hasSumUniformlyOn_seminorm_add_rpow_prod_of_neg_eq`,
  `ZLattice.hasSumUniformlyOn_seminorm_add_rpow_of_neg_eq`: subtraction-form and symmetric-compact
  versions indexed by `(Γ : Set E) \ K`.
* `ZLattice.hasSumUniformlyOn_pi_seminorm_add_rpow_prod`,
  `ZLattice.hasSumUniformlyOn_pi_seminorm_add_rpow`,
  `ZLattice.hasSumUniformlyOn_pi_norm_add_rpow_prod`,
  `ZLattice.hasSumUniformlyOn_pi_norm_add_rpow`: direct specializations to `Fin N → ℝ`.
* `ZLattice.stdLattice`, `ZLattice.instDiscreteTopology_stdLattice`,
  `ZLattice.instIsZLattice_stdLattice`, `ZLattice.stdLattice_isBigO_ncard_inter_normShell`,
  `ZLattice.stdLattice_hasSumUniformlyOn_norm_add_rpow_prod`: specializations to the standard
  integer lattice `ℤ^N ⊂ Fin N → ℝ`.
-/

public section

open Filter MeasureTheory Topology
open scoped Pointwise

namespace ZLattice

section ShiftedShell

variable {E : Type*} [NormedAddCommGroup E]

/-- The set of pairs `(ξ, x)` with `ξ ∈ (Γ : Set E) \ (-K)`, `x ∈ K`, and
`ξ + x ∈ normShell E m`. -/
def shiftedShellSet (Γ : Submodule ℤ E) (K : Set E) (m : ℕ) : Set (E × E) :=
  {p | p.1 ∈ (Γ : Set E) \ (-K) ∧ p.2 ∈ K ∧ p.1 + p.2 ∈ normShell E (m : ℝ)}

/-- The fiber of `shiftedShellSet Γ K m` over `x : E`, consisting of lattice vectors
`ξ ∈ (Γ : Set E) \ (-K)` with `‖ξ + x‖ ∈ [m, m + 1)`. -/
def shiftedShellFiber (Γ : Submodule ℤ E) (K : Set E) (m : ℕ) (x : E) : Set E :=
  {ξ | ξ ∈ (Γ : Set E) \ (-K) ∧ ξ + x ∈ normShell E (m : ℝ)}

@[simp]
theorem mem_shiftedShellSet {Γ : Submodule ℤ E} {K : Set E} {m : ℕ} {p : E × E} :
    p ∈ shiftedShellSet Γ K m ↔
      p.1 ∈ (Γ : Set E) \ (-K) ∧ p.2 ∈ K ∧ p.1 + p.2 ∈ normShell E (m : ℝ) :=
  (Iff.rfl)

@[simp]
theorem mem_shiftedShellFiber {Γ : Submodule ℤ E} {K : Set E} {m : ℕ} {x ξ : E} :
    ξ ∈ shiftedShellFiber Γ K m x ↔
      ξ ∈ (Γ : Set E) \ (-K) ∧ ξ + x ∈ normShell E (m : ℝ) :=
  (Iff.rfl)

theorem mem_shiftedShellSet_iff {Γ : Submodule ℤ E} {K : Set E} {m : ℕ} {ξ x : E} :
    (ξ, x) ∈ shiftedShellSet Γ K m ↔ x ∈ K ∧ ξ ∈ shiftedShellFiber Γ K m x := by
  simp only [mem_shiftedShellSet, mem_shiftedShellFiber]
  tauto

/-- Each fiber `shiftedShellFiber Γ K m x` is finite for any discrete `ℤ`-submodule `Γ` in a proper
normed additive group. -/
theorem finite_shiftedShellFiber [ProperSpace E] (Γ : Submodule ℤ E) [DiscreteTopology Γ]
    (K : Set E) (m : ℕ) (x : E) : (shiftedShellFiber Γ K m x).Finite := by
  have hfin : (normShell E (m : ℝ) ∩ (x +ᵥ (Γ : Set E))).Finite :=
    finite_normShell_inter_vadd Γ x (m : ℝ)
  refine Set.Finite.of_finite_image (f := fun ξ : E ↦ ξ + x) (hfin.subset ?_)
    (add_left_injective x).injOn
  rintro _ ⟨ξ, hξ, rfl⟩
  rw [mem_shiftedShellFiber] at hξ
  refine ⟨hξ.2, ?_⟩
  rw [Set.mem_vadd_set]
  exact ⟨ξ, hξ.1.1, by simp [vadd_eq_add, add_comm]⟩

/-- By the triangle inequality, every `ξ ∈ shiftedShellFiber Γ K m x` lies in an unshifted lattice
shell `Γ ∩ normShell E k` with `m - ⌈‖x‖⌉₊ ≤ k ≤ m + ⌈‖x‖⌉₊`. -/
theorem shiftedShellFiber_subset_biUnion_zero (Γ : Submodule ℤ E) (K : Set E) (m : ℕ) (x : E) :
    shiftedShellFiber Γ K m x ⊆
      ⋃ k ∈ Finset.Icc (m - ⌈‖x‖⌉₊) (m + ⌈‖x‖⌉₊), (Γ : Set E) ∩ normShell E (k : ℝ) := by
  intro ξ hξ
  rw [mem_shiftedShellFiber] at hξ
  obtain ⟨⟨hξΓ, -⟩, hξShell⟩ := hξ
  rw [mem_normShell] at hξShell
  set k : ℕ := ⌊‖ξ‖⌋₊
  have hk_le : (k : ℝ) ≤ ‖ξ‖ := Nat.floor_le (norm_nonneg ξ)
  have hk_lt : ‖ξ‖ < (k : ℝ) + 1 := Nat.lt_floor_add_one ‖ξ‖
  have hceil : ‖x‖ ≤ (⌈‖x‖⌉₊ : ℝ) := Nat.le_ceil ‖x‖
  have hlo : (m : ℝ) - (⌈‖x‖⌉₊ : ℝ) ≤ ‖ξ‖ := by
    have htri : ‖ξ + x‖ ≤ ‖ξ‖ + ‖x‖ := norm_add_le ξ x
    linarith [hξShell.1]
  have hhi : ‖ξ‖ < (m : ℝ) + (⌈‖x‖⌉₊ : ℝ) + 1 := by
    have htri : ‖ξ‖ ≤ ‖ξ + x‖ + ‖x‖ := by
      have := norm_sub_le (ξ + x) x
      simpa using this
    linarith [hξShell.2]
  have hk_ge : m - ⌈‖x‖⌉₊ ≤ k := by
    by_cases hm : m ≤ ⌈‖x‖⌉₊
    · simp [Nat.sub_eq_zero_of_le hm]
    · have hm' : ⌈‖x‖⌉₊ < m := lt_of_not_ge hm
      have hcast : ((m - ⌈‖x‖⌉₊ : ℕ) : ℝ) < (k : ℝ) + 1 := by
        rw [Nat.cast_sub hm'.le]
        linarith
      have hnat : m - ⌈‖x‖⌉₊ < k + 1 := by exact_mod_cast hcast
      exact Nat.lt_succ_iff.mp hnat
  have hk_le' : k ≤ m + ⌈‖x‖⌉₊ := by
    have hcast : (k : ℝ) < ((m + ⌈‖x‖⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have hnat : k < m + ⌈‖x‖⌉₊ + 1 := by exact_mod_cast hcast
    exact Nat.lt_succ_iff.mp hnat
  refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk_ge, hk_le'⟩, hξΓ, ?_⟩
  rw [mem_normShell]
  exact ⟨hk_le, hk_lt⟩

/-- The cardinality of `shiftedShellFiber Γ K m x` is bounded above by the cardinality of the
coset shell `normShell E m ∩ (x +ᵥ Γ)`. -/
theorem ncard_shiftedShellFiber_le_ncard_vadd [ProperSpace E] (Γ : Submodule ℤ E)
    [DiscreteTopology Γ] (K : Set E) (m : ℕ) (x : E) :
    (shiftedShellFiber Γ K m x).ncard ≤ (normShell E (m : ℝ) ∩ (x +ᵥ (Γ : Set E))).ncard := by
  have hfin : (normShell E (m : ℝ) ∩ (x +ᵥ (Γ : Set E))).Finite :=
    finite_normShell_inter_vadd Γ x (m : ℝ)
  have hsub : (fun ξ : E ↦ ξ + x) '' shiftedShellFiber Γ K m x ⊆
      normShell E (m : ℝ) ∩ (x +ᵥ (Γ : Set E)) := by
    rintro _ ⟨ξ, hξ, rfl⟩
    rw [mem_shiftedShellFiber] at hξ
    refine ⟨hξ.2, ?_⟩
    rw [Set.mem_vadd_set]
    exact ⟨ξ, hξ.1.1, by simp [vadd_eq_add, add_comm]⟩
  calc
    (shiftedShellFiber Γ K m x).ncard
        = ((fun ξ : E ↦ ξ + x) '' shiftedShellFiber Γ K m x).ncard :=
          (Set.ncard_image_of_injective _ (add_left_injective x)).symm
    _ ≤ (normShell E (m : ℝ) ∩ (x +ᵥ (Γ : Set E))).ncard := Set.ncard_le_ncard hsub hfin

/-- For a full lattice `Γ` in a positive-dimensional finite-dimensional real normed space `E`,
the shell fiber cardinality `|shiftedShellFiber Γ K m x|` is bounded by
`C * (m + 1) ^ (finrank ℝ E - 1)` uniformly in `x : E` and `m : ℕ` (independently of `K`). -/
theorem exists_ncard_shiftedShellFiber_le [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Γ : Submodule ℤ E) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (hE : 0 < Module.finrank ℝ E) :
    ∃ C ≥ 0, ∀ (K : Set E) (x : E) (m : ℕ),
      ((shiftedShellFiber Γ K m x).ncard : ℝ) ≤
        C * ((m : ℝ) + 1) ^ (Module.finrank ℝ E - 1) := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  obtain ⟨C, hC, hbound⟩ := exists_ncard_normShell_inter_vadd_le_of_nonneg Γ μ hE
  refine ⟨C, hC, fun K x m ↦ ?_⟩
  have hle : ((shiftedShellFiber Γ K m x).ncard : ℝ) ≤
      ((normShell E (m : ℝ) ∩ (x +ᵥ (Γ : Set E))).ncard : ℝ) := by
    exact_mod_cast ncard_shiftedShellFiber_le_ncard_vadd Γ K m x
  exact hle.trans (hbound x (m : ℝ) (Nat.cast_nonneg m))

/-- For `1 ≤ m`, the shell fiber cardinality `|shiftedShellFiber Γ K m x|` is bounded by
`C * m ^ (finrank ℝ E - 1)` uniformly in `x : E` and `m ≥ 1`. -/
theorem exists_ncard_shiftedShellFiber_le_of_pos [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Γ : Submodule ℤ E) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (hE : 0 < Module.finrank ℝ E) :
    ∃ C ≥ 0, ∀ (K : Set E) (x : E) {m : ℕ}, 1 ≤ m →
      ((shiftedShellFiber Γ K m x).ncard : ℝ) ≤
        C * (m : ℝ) ^ (Module.finrank ℝ E - 1) := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  obtain ⟨C, hC, hbound⟩ := exists_ncard_normShell_inter_vadd_le Γ μ hE
  refine ⟨C, hC, fun K x {m} hm ↦ ?_⟩
  have hle : ((shiftedShellFiber Γ K m x).ncard : ℝ) ≤
      ((normShell E (m : ℝ) ∩ (x +ᵥ (Γ : Set E))).ncard : ℝ) := by
    exact_mod_cast ncard_shiftedShellFiber_le_ncard_vadd Γ K m x
  exact hle.trans (hbound x (m : ℝ) (by exact_mod_cast hm))

end ShiftedShell

section UniformConvergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Helper: on a compact set `K`, cofinitely many lattice points `ξ ∈ (Γ : Set E) \ (-K)`
satisfy `0 < ‖ξ‖`, `1 ≤ p (ξ + x)`, and `c * ‖ξ‖ ≤ p (ξ + x)` uniformly for all `x ∈ K`. -/
private theorem eventually_cofinite_seminorm_add_ge {Γ : Submodule ℤ E} [DiscreteTopology Γ]
    {K : Set E} (hK : IsCompact K) (p : Seminorm ℝ E) (hp : ∀ x : E, p x = 0 → x = 0) :
    ∃ c > 0, ∀ᶠ ξ : {ξ : E // ξ ∈ (Γ : Set E) \ (-K)} in Filter.cofinite,
      0 < ‖ξ.1‖ ∧ ∀ x ∈ K, 1 ≤ p (ξ.1 + x) ∧ c * ‖ξ.1‖ ≤ p (ξ.1 + x) := by
  obtain ⟨c₀, _, hc₀, _, hcp⟩ := p.exists_pos_mul_norm_le hp
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  set M : ℝ := max (max (2 * max R 0) (max R 0 + c₀⁻¹)) 1
  refine ⟨c₀ / 2, by positivity, ?_⟩
  have hfin : (Metric.closedBall (0 : E) M ∩ (Γ : Set E)).Finite := by
    have hcover : (⋃ k ∈ (Finset.range (⌊M⌋₊ + 1) : Set ℕ),
        normShell E (k : ℝ) ∩ ((0 : E) +ᵥ (Γ : Set E))).Finite :=
      (Finset.range (⌊M⌋₊ + 1)).finite_toSet.biUnion fun k _ ↦
        finite_normShell_inter_vadd Γ 0 (k : ℝ)
    refine hcover.subset ?_
    rintro ξ ⟨hξM, hξΓ⟩
    refine Set.mem_iUnion₂.mpr ⟨⌊‖ξ‖⌋₊, ?_, ?_, ?_⟩
    · exact Finset.mem_coe.mpr (Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.floor_mono (mem_closedBall_zero_iff.mp hξM))))
    · rw [mem_normShell]
      exact ⟨Nat.floor_le (norm_nonneg ξ), Nat.lt_floor_add_one ‖ξ‖⟩
    · rw [Set.mem_vadd_set]
      exact ⟨ξ, hξΓ, by rw [vadd_eq_add, zero_add]⟩
  have hfinSub : ({ξ : {ξ : E // ξ ∈ (Γ : Set E) \ (-K)} |
      ξ.1 ∈ Metric.closedBall (0 : E) M}).Finite := by
    refine Set.Finite.of_finite_image (f := Subtype.val) (hfin.subset ?_)
      Subtype.val_injective.injOn
    rintro _ ⟨ξ, hξM, rfl⟩
    exact ⟨hξM, ξ.2.1⟩
  rw [Filter.eventually_cofinite]
  refine hfinSub.subset fun ξ hξ ↦ ?_
  by_contra hnotM
  apply hξ
  have hMlt : M < ‖ξ.1‖ := lt_of_not_ge (by simpa [mem_closedBall_zero_iff] using hnotM)
  have h1lt : 1 < ‖ξ.1‖ := (le_max_right _ _).trans_lt hMlt
  have hleft : max (2 * max R 0) (max R 0 + c₀⁻¹) < ‖ξ.1‖ :=
    (le_max_left _ _).trans_lt hMlt
  have h2R : 2 * max R 0 < ‖ξ.1‖ := (le_max_left _ _).trans_lt hleft
  have hc0lt : max R 0 + c₀⁻¹ < ‖ξ.1‖ := (le_max_right _ _).trans_lt hleft
  refine ⟨zero_lt_one.trans h1lt, fun x hxK ↦ ?_⟩
  have hR0 : ‖x‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp (hR hxK)).trans (le_max_left R 0)
  have htri : ‖ξ.1‖ - ‖x‖ ≤ ‖ξ.1 + x‖ := by
    have := norm_sub_le (ξ.1 + x) x
    simpa using this
  have hhalf : ‖ξ.1‖ / 2 ≤ ‖ξ.1 + x‖ := by linarith
  have hge_inv : c₀⁻¹ ≤ ‖ξ.1 + x‖ := by linarith
  refine ⟨?_, ?_⟩
  · calc
      (1 : ℝ) = c₀ * c₀⁻¹ := (mul_inv_cancel₀ hc₀.ne').symm
      _ ≤ c₀ * ‖ξ.1 + x‖ := mul_le_mul_of_nonneg_left hge_inv hc₀.le
      _ ≤ p (ξ.1 + x) := (hcp (ξ.1 + x)).1
  · calc
      c₀ / 2 * ‖ξ.1‖ = c₀ * (‖ξ.1‖ / 2) := by ring
      _ ≤ c₀ * ‖ξ.1 + x‖ := mul_le_mul_of_nonneg_left hhalf hc₀.le
      _ ≤ p (ξ.1 + x) := (hcp (ξ.1 + x)).1

/-- Helper: summability of `ξ ↦ ‖ξ.1‖ ^ (-σ)` on `{ξ : E // ξ ∈ (Γ : Set E) \ (-K)}` when
`finrank ℝ E < σ`. -/
private theorem summable_norm_rpow_on_sdiff (Γ : Submodule ℤ E) [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] (K : Set E) {σ : ℝ} (hσ : (Module.finrank ℝ E : ℝ) < σ) :
    Summable fun ξ : {ξ : E // ξ ∈ (Γ : Set E) \ (-K)} ↦ ‖ξ.1‖ ^ (-σ) := by
  have hlt : -σ < -(Module.finrank ℤ Γ : ℝ) := by
    rw [ZLattice.rank ℝ Γ]
    linarith
  have hsumΓ : Summable fun g : Γ ↦ ‖g‖ ^ (-σ) :=
    ZLattice.summable_norm_rpow Γ (-σ) hlt
  let ι : {ξ : E // ξ ∈ (Γ : Set E) \ (-K)} → Γ := fun ξ ↦ ⟨ξ.1, ξ.2.1⟩
  have hinj : Function.Injective ι := fun a b hab ↦
    Subtype.ext (congrArg (Subtype.val : Γ → E) hab)
  have hcomp : Summable fun ξ : {ξ : E // ξ ∈ (Γ : Set E) \ (-K)} ↦ ‖ι ξ‖ ^ (-σ) :=
    hsumΓ.comp_injective hinj
  exact hcomp.congr fun _ ↦ rfl

/-- Uniform convergence of `∑ ξ ∈ (Γ : Set E) \ (-K), p (ξ + x) ^ (-σ)` for `(σ, x)` in
`Set.Ici (finrank ℝ E + ε) ×ˢ K`, for every `ε > 0`, compact `K`, full lattice `Γ`, and
positive-definite real seminorm `p`. -/
theorem hasSumUniformlyOn_seminorm_add_rpow_prod (Γ : Submodule ℤ E) [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] (p : Seminorm ℝ E) (hp : ∀ x : E, p x = 0 → x = 0) {K : Set E}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    HasSumUniformlyOn
      (fun (ξ : {ξ : E // ξ ∈ (Γ : Set E) \ (-K)}) (q : ℝ × E) ↦ p (ξ.1 + q.2) ^ (-q.1))
      (fun q : ℝ × E ↦ ∑' ξ : {ξ : E // ξ ∈ (Γ : Set E) \ (-K)}, p (ξ.1 + q.2) ^ (-q.1))
      (Set.Ici ((Module.finrank ℝ E : ℝ) + ε) ×ˢ K) := by
  set σ₀ : ℝ := (Module.finrank ℝ E : ℝ) + ε
  have hσ₀ : (Module.finrank ℝ E : ℝ) < σ₀ := by linarith
  have hσ₀_nonneg : 0 ≤ σ₀ := (Nat.cast_nonneg (Module.finrank ℝ E)).trans hσ₀.le
  obtain ⟨c, hc, hev⟩ := eventually_cofinite_seminorm_add_ge (Γ := Γ) hK p hp
  have hmaj : Summable fun ξ : {ξ : E // ξ ∈ (Γ : Set E) \ (-K)} ↦ c ^ (-σ₀) * ‖ξ.1‖ ^ (-σ₀) :=
    (summable_norm_rpow_on_sdiff Γ K hσ₀).mul_left (c ^ (-σ₀))
  refine HasSumUniformlyOn.of_norm_le_summable_eventually hmaj ?_
  filter_upwards [hev] with ξ ⟨hnorm_pos, hξ⟩ q ⟨hqσ, hqx⟩
  obtain ⟨hge1, hgec⟩ := hξ q.2 hqx
  have hp_pos : 0 < p (ξ.1 + q.2) := zero_lt_one.trans_le hge1
  have hpow_nonneg : 0 ≤ p (ξ.1 + q.2) ^ (-q.1) := Real.rpow_nonneg hp_pos.le _
  rw [Real.norm_of_nonneg hpow_nonneg]
  calc
    p (ξ.1 + q.2) ^ (-q.1)
        ≤ p (ξ.1 + q.2) ^ (-σ₀) :=
          Real.rpow_le_rpow_of_exponent_le hge1 (neg_le_neg hqσ)
    _ ≤ (c * ‖ξ.1‖) ^ (-σ₀) :=
          Real.rpow_le_rpow_of_nonpos (mul_pos hc hnorm_pos) hgec (neg_nonpos.mpr hσ₀_nonneg)
    _ = c ^ (-σ₀) * ‖ξ.1‖ ^ (-σ₀) := Real.mul_rpow hc.le hnorm_pos.le

/-- `SummableUniformlyOn` form of `hasSumUniformlyOn_seminorm_add_rpow_prod`. -/
theorem summableUniformlyOn_seminorm_add_rpow_prod (Γ : Submodule ℤ E) [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] (p : Seminorm ℝ E) (hp : ∀ x : E, p x = 0 → x = 0) {K : Set E}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    SummableUniformlyOn
      (fun (ξ : {ξ : E // ξ ∈ (Γ : Set E) \ (-K)}) (q : ℝ × E) ↦ p (ξ.1 + q.2) ^ (-q.1))
      (Set.Ici ((Module.finrank ℝ E : ℝ) + ε) ×ˢ K) :=
  (hasSumUniformlyOn_seminorm_add_rpow_prod Γ p hp hK hε).summableUniformlyOn

/-- Uniform convergence of `∑ ξ ∈ (Γ : Set E) \ (-K), p (ξ + x) ^ (-σ)` with respect to `x ∈ K`
for fixed `σ > finrank ℝ E`. -/
theorem hasSumUniformlyOn_seminorm_add_rpow (Γ : Submodule ℤ E) [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] (p : Seminorm ℝ E) (hp : ∀ x : E, p x = 0 → x = 0) {K : Set E}
    (hK : IsCompact K) {σ : ℝ} (hσ : (Module.finrank ℝ E : ℝ) < σ) :
    HasSumUniformlyOn
      (fun (ξ : {ξ : E // ξ ∈ (Γ : Set E) \ (-K)}) (x : E) ↦ p (ξ.1 + x) ^ (-σ))
      (fun x : E ↦ ∑' ξ : {ξ : E // ξ ∈ (Γ : Set E) \ (-K)}, p (ξ.1 + x) ^ (-σ))
      K := by
  have hε : 0 < σ - (Module.finrank ℝ E : ℝ) := sub_pos.mpr hσ
  have hprod := hasSumUniformlyOn_seminorm_add_rpow_prod Γ p hp hK hε
  have hσ_mem : σ ∈ Set.Ici ((Module.finrank ℝ E : ℝ) + (σ - (Module.finrank ℝ E : ℝ))) := by
    simp
  rw [hasSumUniformlyOn_iff_tendstoUniformlyOn] at hprod ⊢
  exact (hprod.comp (fun x : E ↦ (σ, x))).mono fun x hx ↦ ⟨hσ_mem, hx⟩

/-- `SummableUniformlyOn` form of `hasSumUniformlyOn_seminorm_add_rpow`. -/
theorem summableUniformlyOn_seminorm_add_rpow (Γ : Submodule ℤ E) [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] (p : Seminorm ℝ E) (hp : ∀ x : E, p x = 0 → x = 0) {K : Set E}
    (hK : IsCompact K) {σ : ℝ} (hσ : (Module.finrank ℝ E : ℝ) < σ) :
    SummableUniformlyOn
      (fun (ξ : {ξ : E // ξ ∈ (Γ : Set E) \ (-K)}) (x : E) ↦ p (ξ.1 + x) ^ (-σ))
      K :=
  (hasSumUniformlyOn_seminorm_add_rpow Γ p hp hK hσ).summableUniformlyOn

/-- Pointwise summability of `ξ ↦ p (ξ + x) ^ (-σ)` over `ξ ∈ (Γ : Set E) \ (-K)` for `x ∈ K` and
`σ > finrank ℝ E`. -/
theorem summable_seminorm_add_rpow_of_notMem_neg (Γ : Submodule ℤ E) [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] (p : Seminorm ℝ E) (hp : ∀ x : E, p x = 0 → x = 0) {K : Set E}
    (hK : IsCompact K) {σ : ℝ} (hσ : (Module.finrank ℝ E : ℝ) < σ) {x : E} (hx : x ∈ K) :
    Summable fun ξ : {ξ : E // ξ ∈ (Γ : Set E) \ (-K)} ↦ p (ξ.1 + x) ^ (-σ) :=
  (summableUniformlyOn_seminorm_add_rpow Γ p hp hK hσ).summable hx

/-- Explicit shell-decomposition `p`-series upper bound: there exist constants `C, δ > 0` and
`B ≥ 0` (depending only on `Γ`, `p`, `K`) such that for every `x ∈ K` and every
`σ > finrank ℝ E`, the lattice sum `∑' ξ : ((Γ : Set E) \ (-K)), p (ξ + x) ^ (-σ)` is bounded by
`C ^ σ * (B * δ ^ (-σ) + B * ∑' m : ℕ, (m : ℝ) ^ (finrank ℝ E - 1 - σ))`. -/
theorem exists_tsum_seminorm_add_rpow_le_shell_pseries (Γ : Submodule ℤ E) [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] (hE : 0 < Module.finrank ℝ E) (p : Seminorm ℝ E)
    (hp : ∀ x : E, p x = 0 → x = 0) {K : Set E} (hK : IsCompact K) :
    ∃ C > 0, ∃ δ > 0, ∃ B ≥ 0, ∀ {σ : ℝ}, (Module.finrank ℝ E : ℝ) < σ → ∀ x ∈ K,
      ∑' ξ : {ξ : E // ξ ∈ (Γ : Set E) \ (-K)}, p (ξ.1 + x) ^ (-σ) ≤
        C ^ σ * (B * δ ^ (-σ) +
          B * ∑' m : ℕ, ((m : ℝ) ^ ((Module.finrank ℝ E : ℝ) - 1 - σ))) := by
  classical
  obtain ⟨C, hC, hnorm_le⟩ := p.exists_norm_le_mul hp
  obtain ⟨δ, hδ, hsep⟩ := exists_pos_le_norm_add_of_notMem_neg Γ hK
  obtain ⟨B₁, hB₁, hshell1⟩ := exists_ncard_shiftedShellFiber_le_of_pos Γ hE
  obtain ⟨B₀, hB₀, hshell0⟩ := exists_ncard_shiftedShellFiber_le Γ hE
  set B : ℝ := max B₀ B₁
  have hB : 0 ≤ B := le_trans hB₀ (le_max_left _ _)
  refine ⟨C, hC, δ, hδ, B, hB, fun {σ} hσ x hxK ↦ ?_⟩
  have hσ_pos : 0 < σ := lt_of_le_of_lt (Nat.cast_nonneg _) hσ
  have hp_sum : Summable fun ξ : {ξ : E // ξ ∈ (Γ : Set E) \ (-K)} ↦ p (ξ.1 + x) ^ (-σ) :=
    summable_seminorm_add_rpow_of_notMem_neg Γ p hp hK hσ hxK
  have hps_sum : Summable fun m : ℕ ↦ (m : ℝ) ^ ((Module.finrank ℝ E : ℝ) - 1 - σ) := by
    rw [Real.summable_nat_rpow]
    linarith
  refine hp_sum.tsum_le_of_sum_le fun s ↦ ?_
  have hstep1 :
      ∑ ξ ∈ s, p (ξ.1 + x) ^ (-σ) ≤ C ^ σ * ∑ ξ ∈ s, ‖ξ.1 + x‖ ^ (-σ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ξ _ ↦ ?_
    have hnx_pos : 0 < ‖ξ.1 + x‖ := lt_of_lt_of_le hδ (hsep ξ.1 ξ.2 x hxK)
    have hle : p (ξ.1 + x) ^ (-σ) ≤ (C⁻¹ * ‖ξ.1 + x‖) ^ (-σ) := by
      refine Real.rpow_le_rpow_of_nonpos (mul_pos (inv_pos.mpr hC) hnx_pos) ?_
        (neg_nonpos.mpr hσ_pos.le)
      exact (inv_mul_le_iff₀ hC).mpr (hnorm_le (ξ.1 + x))
    calc
      p (ξ.1 + x) ^ (-σ) ≤ (C⁻¹ * ‖ξ.1 + x‖) ^ (-σ) := hle
      _ = (C⁻¹) ^ (-σ) * ‖ξ.1 + x‖ ^ (-σ) := Real.mul_rpow (inv_pos.mpr hC).le hnx_pos.le
      _ = C ^ σ * ‖ξ.1 + x‖ ^ (-σ) := by rw [Real.inv_rpow hC.le, Real.rpow_neg hC.le, inv_inv]
  set M : ℕ := s.sup (fun ξ ↦ ⌊‖ξ.1 + x‖⌋₊) + 1
  have hgroup :
      ∑ ξ ∈ s, ‖ξ.1 + x‖ ^ (-σ) =
        ∑ m ∈ Finset.range M,
          ∑ ξ ∈ s.filter (fun ξ ↦ ⌊‖ξ.1 + x‖⌋₊ = m), ‖ξ.1 + x‖ ^ (-σ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun ξ ↦ ⌊‖ξ.1 + x‖⌋₊)]
    intro ξ hξs
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := fun ξ ↦ ⌊‖ξ.1 + x‖⌋₊) hξs))
  have hslice0 :
      ∑ ξ ∈ s.filter (fun ξ ↦ ⌊‖ξ.1 + x‖⌋₊ = 0), ‖ξ.1 + x‖ ^ (-σ) ≤ B * δ ^ (-σ) := by
    set s0 := s.filter (fun ξ ↦ ⌊‖ξ.1 + x‖⌋₊ = 0)
    have hterm : ∀ ξ ∈ s0, ‖ξ.1 + x‖ ^ (-σ) ≤ δ ^ (-σ) := fun ξ _ ↦
      Real.rpow_le_rpow_of_nonpos hδ (hsep ξ.1 ξ.2 x hxK) (neg_nonpos.mpr hσ_pos.le)
    have hcard : (s0.card : ℝ) ≤ B := by
      have hsub : Subtype.val '' (s0 : Set {ξ : E // ξ ∈ (Γ : Set E) \ (-K)}) ⊆
          shiftedShellFiber Γ K 0 x := by
        rintro _ ⟨ξ, hξ, rfl⟩
        have hfl : ⌊‖ξ.1 + x‖⌋₊ = 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hξ)).2
        refine ⟨ξ.2, ?_⟩
        rw [mem_normShell]
        refine ⟨by simp [norm_nonneg], ?_⟩
        have hlt := Nat.lt_floor_add_one ‖ξ.1 + x‖
        simpa [hfl] using hlt
      have hnc : s0.card ≤ (shiftedShellFiber Γ K 0 x).ncard := by
        have himg : (Subtype.val '' (s0 : Set {ξ : E // ξ ∈ (Γ : Set E) \ (-K)})).ncard =
            s0.card := by
          rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
        rw [← himg]
        exact Set.ncard_le_ncard hsub (finite_shiftedShellFiber Γ K 0 x)
      have hncR : (s0.card : ℝ) ≤ ((shiftedShellFiber Γ K 0 x).ncard : ℝ) := by exact_mod_cast hnc
      have h0 := hshell0 K x 0
      simp only [Nat.cast_zero, zero_add, one_pow, mul_one] at h0
      exact hncR.trans (h0.trans (le_max_left _ _))
    calc
      ∑ ξ ∈ s0, ‖ξ.1 + x‖ ^ (-σ)
          ≤ ∑ _ξ ∈ s0, δ ^ (-σ) := Finset.sum_le_sum hterm
      _ = (s0.card : ℝ) * δ ^ (-σ) := by simp
      _ ≤ B * δ ^ (-σ) := mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hδ.le _)
  have hslice_pos : ∀ m : ℕ, 1 ≤ m →
      ∑ ξ ∈ s.filter (fun ξ ↦ ⌊‖ξ.1 + x‖⌋₊ = m), ‖ξ.1 + x‖ ^ (-σ) ≤
        B * (m : ℝ) ^ ((Module.finrank ℝ E : ℝ) - 1 - σ) := by
    intro m hm
    set sm := s.filter (fun ξ ↦ ⌊‖ξ.1 + x‖⌋₊ = m)
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
    have hterm : ∀ ξ ∈ sm, ‖ξ.1 + x‖ ^ (-σ) ≤ (m : ℝ) ^ (-σ) := by
      intro ξ hξ
      have hfl : ⌊‖ξ.1 + x‖⌋₊ = m := (Finset.mem_filter.mp hξ).2
      have hle : (m : ℝ) ≤ ‖ξ.1 + x‖ := by
        rw [← hfl]
        exact Nat.floor_le (norm_nonneg _)
      exact Real.rpow_le_rpow_of_nonpos hm_pos hle (neg_nonpos.mpr hσ_pos.le)
    have hcard : (sm.card : ℝ) ≤ B * (m : ℝ) ^ (Module.finrank ℝ E - 1) := by
      have hsub : Subtype.val '' (sm : Set {ξ : E // ξ ∈ (Γ : Set E) \ (-K)}) ⊆
          shiftedShellFiber Γ K m x := by
        rintro _ ⟨ξ, hξ, rfl⟩
        have hfl : ⌊‖ξ.1 + x‖⌋₊ = m := (Finset.mem_filter.mp (Finset.mem_coe.mp hξ)).2
        refine ⟨ξ.2, ?_⟩
        rw [mem_normShell]
        refine ⟨?_, ?_⟩
        · rw [← hfl]
          exact Nat.floor_le (norm_nonneg _)
        · have hlt := Nat.lt_floor_add_one ‖ξ.1 + x‖
          simpa [hfl] using hlt
      have hnc : sm.card ≤ (shiftedShellFiber Γ K m x).ncard := by
        have himg : (Subtype.val '' (sm : Set {ξ : E // ξ ∈ (Γ : Set E) \ (-K)})).ncard =
            sm.card := by
          rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
        rw [← himg]
        exact Set.ncard_le_ncard hsub (finite_shiftedShellFiber Γ K m x)
      have hncR : (sm.card : ℝ) ≤ ((shiftedShellFiber Γ K m x).ncard : ℝ) := by exact_mod_cast hnc
      exact hncR.trans ((hshell1 K x hm).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hm_pos.le _)))
    calc
      ∑ ξ ∈ sm, ‖ξ.1 + x‖ ^ (-σ)
          ≤ ∑ _ξ ∈ sm, (m : ℝ) ^ (-σ) := Finset.sum_le_sum hterm
      _ = (sm.card : ℝ) * (m : ℝ) ^ (-σ) := by simp
      _ ≤ (B * (m : ℝ) ^ (Module.finrank ℝ E - 1)) * (m : ℝ) ^ (-σ) :=
          mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hm_pos.le _)
      _ = B * ((m : ℝ) ^ ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (m : ℝ) ^ (-σ)) := by
          rw [Real.rpow_natCast, mul_assoc]
      _ = B * (m : ℝ) ^ ((Module.finrank ℝ E : ℝ) - 1 - σ) := by
          rw [← Real.rpow_add hm_pos, Nat.cast_sub hE, Nat.cast_one, sub_eq_add_neg,
            sub_eq_add_neg]
  have hstep2 :
      ∑ ξ ∈ s, ‖ξ.1 + x‖ ^ (-σ) ≤
        B * δ ^ (-σ) + B * ∑' m : ℕ, (m : ℝ) ^ ((Module.finrank ℝ E : ℝ) - 1 - σ) := by
    rw [hgroup, Finset.sum_range_succ']
    have hrest :
        ∑ k ∈ Finset.range (s.sup (fun ξ ↦ ⌊‖ξ.1 + x‖⌋₊)),
            ∑ ξ ∈ s.filter (fun ξ ↦ ⌊‖ξ.1 + x‖⌋₊ = k + 1), ‖ξ.1 + x‖ ^ (-σ) ≤
          B * ∑' m : ℕ, (m : ℝ) ^ ((Module.finrank ℝ E : ℝ) - 1 - σ) := by
      calc
        ∑ k ∈ Finset.range (s.sup (fun ξ ↦ ⌊‖ξ.1 + x‖⌋₊)),
            ∑ ξ ∈ s.filter (fun ξ ↦ ⌊‖ξ.1 + x‖⌋₊ = k + 1), ‖ξ.1 + x‖ ^ (-σ)
            ≤ ∑ k ∈ Finset.range (s.sup (fun ξ ↦ ⌊‖ξ.1 + x‖⌋₊)),
                B * ((k + 1 : ℕ) : ℝ) ^ ((Module.finrank ℝ E : ℝ) - 1 - σ) :=
              Finset.sum_le_sum fun k _ ↦ hslice_pos (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
        _ = B * ∑ k ∈ Finset.range (s.sup (fun ξ ↦ ⌊‖ξ.1 + x‖⌋₊)),
                ((k + 1 : ℕ) : ℝ) ^ ((Module.finrank ℝ E : ℝ) - 1 - σ) := by
              rw [Finset.mul_sum]
        _ ≤ B * ∑ m ∈ Finset.range M, (m : ℝ) ^ ((Module.finrank ℝ E : ℝ) - 1 - σ) := by
              refine mul_le_mul_of_nonneg_left ?_ hB
              rw [Finset.sum_range_succ']
              have h0 : 0 ≤ ((0 : ℕ) : ℝ) ^ ((Module.finrank ℝ E : ℝ) - 1 - σ) :=
                Real.rpow_nonneg (Nat.cast_nonneg 0) _
              linarith
        _ ≤ B * ∑' m : ℕ, (m : ℝ) ^ ((Module.finrank ℝ E : ℝ) - 1 - σ) := by
              refine mul_le_mul_of_nonneg_left ?_ hB
              exact hps_sum.sum_le_tsum (Finset.range M) fun m _ ↦
                Real.rpow_nonneg (Nat.cast_nonneg m) _
    linarith [hslice0, hrest]
  exact hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (Real.rpow_nonneg hC.le _))

/-- Continuity of `(σ, x) ↦ ∑' ξ : ((Γ : Set E) \ (-K)), p (ξ + x) ^ (-σ)` on
`Set.Ioi (finrank ℝ E : ℝ) ×ˢ K`. -/
theorem continuousOn_tsum_seminorm_add_rpow_prod (Γ : Submodule ℤ E) [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] (p : Seminorm ℝ E) (hp : ∀ x : E, p x = 0 → x = 0) {K : Set E}
    (hK : IsCompact K) :
    ContinuousOn
      (fun q : ℝ × E ↦ ∑' ξ : {ξ : E // ξ ∈ (Γ : Set E) \ (-K)}, p (ξ.1 + q.2) ^ (-q.1))
      (Set.Ioi (Module.finrank ℝ E : ℝ) ×ˢ K) := by
  obtain ⟨δ, hδ, hsep⟩ := exists_pos_le_seminorm_add_of_notMem_neg Γ hK p hp
  intro q₀ hq₀
  obtain ⟨hσ₀, hx₀⟩ := hq₀
  have hσ₀' : (Module.finrank ℝ E : ℝ) < q₀.1 := Set.mem_Ioi.mp hσ₀
  set ε : ℝ := (q₀.1 - (Module.finrank ℝ E : ℝ)) / 2
  have hε : 0 < ε := by
    change 0 < (q₀.1 - (Module.finrank ℝ E : ℝ)) / 2
    linarith
  have hunif := hasSumUniformlyOn_seminorm_add_rpow_prod Γ p hp hK hε
  rw [hasSumUniformlyOn_iff_tendstoUniformlyOn] at hunif
  have hcont_sub :
      ContinuousOn
        (fun q : ℝ × E ↦ ∑' ξ : {ξ : E // ξ ∈ (Γ : Set E) \ (-K)}, p (ξ.1 + q.2) ^ (-q.1))
        (Set.Ici ((Module.finrank ℝ E : ℝ) + ε) ×ˢ K) := by
    refine hunif.continuousOn (Filter.Frequently.of_forall fun t ↦ ?_)
    refine continuousOn_finsetSum t fun ξ _ ↦ ?_
    have hbase : ContinuousOn (fun q : ℝ × E ↦ p (ξ.1 + q.2))
        (Set.Ici ((Module.finrank ℝ E : ℝ) + ε) ×ˢ K) :=
      (p.continuous_of_finiteDimensional.comp (continuous_const.add continuous_snd)).continuousOn
    have hexp : ContinuousOn (fun q : ℝ × E ↦ -q.1)
        (Set.Ici ((Module.finrank ℝ E : ℝ) + ε) ×ˢ K) :=
      continuous_fst.neg.continuousOn
    refine hbase.rpow hexp fun q hq ↦ Or.inl ?_
    exact (lt_of_lt_of_le hδ (hsep ξ.1 ξ.2 q.2 hq.2)).ne'
  have hq₀_in : q₀ ∈ Set.Ici ((Module.finrank ℝ E : ℝ) + ε) ×ˢ K := by
    refine ⟨?_, hx₀⟩
    change (Module.finrank ℝ E : ℝ) + (q₀.1 - (Module.finrank ℝ E : ℝ)) / 2 ≤ q₀.1
    linarith
  have hnhds : Set.Ici ((Module.finrank ℝ E : ℝ) + ε) ×ˢ K ∈
      𝓝[Set.Ioi (Module.finrank ℝ E : ℝ) ×ˢ K] q₀ := by
    have hopen : IsOpen (Set.Ioi ((Module.finrank ℝ E : ℝ) + ε) ×ˢ (Set.univ : Set E)) :=
      isOpen_Ioi.prod isOpen_univ
    have hq₀_open : q₀ ∈ Set.Ioi ((Module.finrank ℝ E : ℝ) + ε) ×ˢ (Set.univ : Set E) := by
      refine ⟨?_, trivial⟩
      change (Module.finrank ℝ E : ℝ) + (q₀.1 - (Module.finrank ℝ E : ℝ)) / 2 < q₀.1
      linarith
    refine Filter.mem_of_superset
      (inter_mem_nhdsWithin (Set.Ioi (Module.finrank ℝ E : ℝ) ×ˢ K) (hopen.mem_nhds hq₀_open)) ?_
    rintro q ⟨⟨-, hqK⟩, ⟨hq1, -⟩⟩
    exact ⟨le_of_lt (Set.mem_Ioi.mp hq1), hqK⟩
  exact ContinuousWithinAt.mono_of_mem_nhdsWithin (hcont_sub q₀ hq₀_in) hnhds

/-- Continuity of `x ↦ ∑' ξ : ((Γ : Set E) \ (-K)), p (ξ + x) ^ (-σ)` on a compact set `K` for
fixed `σ > finrank ℝ E`. -/
theorem continuousOn_tsum_seminorm_add_rpow (Γ : Submodule ℤ E) [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] (p : Seminorm ℝ E) (hp : ∀ x : E, p x = 0 → x = 0) {K : Set E}
    (hK : IsCompact K) {σ : ℝ} (hσ : (Module.finrank ℝ E : ℝ) < σ) :
    ContinuousOn
      (fun x : E ↦ ∑' ξ : {ξ : E // ξ ∈ (Γ : Set E) \ (-K)}, p (ξ.1 + x) ^ (-σ)) K := by
  have hprod := continuousOn_tsum_seminorm_add_rpow_prod Γ p hp hK
  exact hprod.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦ ⟨hσ, hx⟩

/-! ### Subtraction form and symmetric-compact specializations -/

/-- Subtraction form: uniform convergence of `∑ ξ ∈ (Γ : Set E) \ K, p (ξ - x) ^ (-σ)` for
`(σ, x) ∈ Set.Ici (finrank ℝ E + ε) ×ˢ K`, for arbitrary compact `K` and `ε > 0`. -/
theorem hasSumUniformlyOn_seminorm_sub_rpow_prod (Γ : Submodule ℤ E) [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] (p : Seminorm ℝ E) (hp : ∀ x : E, p x = 0 → x = 0) {K : Set E}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    HasSumUniformlyOn
      (fun (ξ : {ξ : E // ξ ∈ (Γ : Set E) \ K}) (q : ℝ × E) ↦ p (ξ.1 - q.2) ^ (-q.1))
      (fun q : ℝ × E ↦ ∑' ξ : {ξ : E // ξ ∈ (Γ : Set E) \ K}, p (ξ.1 - q.2) ^ (-q.1))
      (Set.Ici ((Module.finrank ℝ E : ℝ) + ε) ×ˢ K) := by
  have hneg := hasSumUniformlyOn_seminorm_add_rpow_prod Γ p hp hK.neg hε
  rw [neg_neg] at hneg
  rw [hasSumUniformlyOn_iff_tendstoUniformlyOn] at hneg ⊢
  have hsub : Set.Ici ((Module.finrank ℝ E : ℝ) + ε) ×ˢ K ⊆
      (fun q : ℝ × E ↦ (q.1, -q.2)) ⁻¹' (Set.Ici ((Module.finrank ℝ E : ℝ) + ε) ×ˢ (-K)) :=
    fun q hq ↦ ⟨hq.1, Set.neg_mem_neg.mpr hq.2⟩
  have hcomp := (hneg.comp (fun q : ℝ × E ↦ (q.1, -q.2))).mono hsub
  simpa only [Function.comp_def, sub_eq_add_neg] using hcomp

/-- Subtraction form: uniform convergence of `∑ ξ ∈ (Γ : Set E) \ K, p (ξ - x) ^ (-σ)` for `x ∈ K`
and fixed `σ > finrank ℝ E`. -/
theorem hasSumUniformlyOn_seminorm_sub_rpow (Γ : Submodule ℤ E) [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] (p : Seminorm ℝ E) (hp : ∀ x : E, p x = 0 → x = 0) {K : Set E}
    (hK : IsCompact K) {σ : ℝ} (hσ : (Module.finrank ℝ E : ℝ) < σ) :
    HasSumUniformlyOn
      (fun (ξ : {ξ : E // ξ ∈ (Γ : Set E) \ K}) (x : E) ↦ p (ξ.1 - x) ^ (-σ))
      (fun x : E ↦ ∑' ξ : {ξ : E // ξ ∈ (Γ : Set E) \ K}, p (ξ.1 - x) ^ (-σ))
      K := by
  have hneg := hasSumUniformlyOn_seminorm_add_rpow Γ p hp hK.neg hσ
  rw [neg_neg] at hneg
  rw [hasSumUniformlyOn_iff_tendstoUniformlyOn] at hneg ⊢
  have hsub : K ⊆ (fun x : E ↦ -x) ⁻¹' (-K) := fun x hx ↦ Set.neg_mem_neg.mpr hx
  have hcomp := (hneg.comp (fun x : E ↦ -x)).mono hsub
  simpa only [Function.comp_def, sub_eq_add_neg] using hcomp

/-- Symmetric-compact form: when `-K = K`, the series
`∑ ξ ∈ (Γ : Set E) \ K, p (ξ + x) ^ (-σ)` converges uniformly for
`(σ, x) ∈ Set.Ici (finrank ℝ E + ε) ×ˢ K`. -/
theorem hasSumUniformlyOn_seminorm_add_rpow_prod_of_neg_eq (Γ : Submodule ℤ E) [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] (p : Seminorm ℝ E) (hp : ∀ x : E, p x = 0 → x = 0) {K : Set E}
    (hK : IsCompact K) (hKsymm : -K = K) {ε : ℝ} (hε : 0 < ε) :
    HasSumUniformlyOn
      (fun (ξ : {ξ : E // ξ ∈ (Γ : Set E) \ K}) (q : ℝ × E) ↦ p (ξ.1 + q.2) ^ (-q.1))
      (fun q : ℝ × E ↦ ∑' ξ : {ξ : E // ξ ∈ (Γ : Set E) \ K}, p (ξ.1 + q.2) ^ (-q.1))
      (Set.Ici ((Module.finrank ℝ E : ℝ) + ε) ×ˢ K) := by
  have h := hasSumUniformlyOn_seminorm_add_rpow_prod Γ p hp hK hε
  rwa [hKsymm] at h

/-- Symmetric-compact form: when `-K = K`, the series
`∑ ξ ∈ (Γ : Set E) \ K, p (ξ + x) ^ (-σ)` converges uniformly for `x ∈ K` for fixed
`σ > finrank ℝ E`. -/
theorem hasSumUniformlyOn_seminorm_add_rpow_of_neg_eq (Γ : Submodule ℤ E) [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] (p : Seminorm ℝ E) (hp : ∀ x : E, p x = 0 → x = 0) {K : Set E}
    (hK : IsCompact K) (hKsymm : -K = K) {σ : ℝ} (hσ : (Module.finrank ℝ E : ℝ) < σ) :
    HasSumUniformlyOn
      (fun (ξ : {ξ : E // ξ ∈ (Γ : Set E) \ K}) (x : E) ↦ p (ξ.1 + x) ^ (-σ))
      (fun x : E ↦ ∑' ξ : {ξ : E // ξ ∈ (Γ : Set E) \ K}, p (ξ.1 + x) ^ (-σ))
      K := by
  have h := hasSumUniformlyOn_seminorm_add_rpow Γ p hp hK hσ
  rwa [hKsymm] at h

end UniformConvergence

section PiSpecializations

/-- Specialization of `hasSumUniformlyOn_seminorm_add_rpow_prod` to `Fin N → ℝ`. -/
theorem hasSumUniformlyOn_pi_seminorm_add_rpow_prod {N : ℕ} (Γ : Submodule ℤ (Fin N → ℝ))
    [DiscreteTopology Γ] [IsZLattice ℝ Γ] (p : Seminorm ℝ (Fin N → ℝ))
    (hp : ∀ x : Fin N → ℝ, p x = 0 → x = 0) {K : Set (Fin N → ℝ)} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    HasSumUniformlyOn
      (fun (ξ : {ξ : Fin N → ℝ // ξ ∈ (Γ : Set (Fin N → ℝ)) \ (-K)}) (q : ℝ × (Fin N → ℝ)) ↦
        p (ξ.1 + q.2) ^ (-q.1))
      (fun q : ℝ × (Fin N → ℝ) ↦
        ∑' ξ : {ξ : Fin N → ℝ // ξ ∈ (Γ : Set (Fin N → ℝ)) \ (-K)}, p (ξ.1 + q.2) ^ (-q.1))
      (Set.Ici ((N : ℝ) + ε) ×ˢ K) := by
  simpa [Module.finrank_fin_fun] using
    hasSumUniformlyOn_seminorm_add_rpow_prod Γ p hp hK hε

/-- Specialization of `hasSumUniformlyOn_seminorm_add_rpow` to `Fin N → ℝ`. -/
theorem hasSumUniformlyOn_pi_seminorm_add_rpow {N : ℕ} (Γ : Submodule ℤ (Fin N → ℝ))
    [DiscreteTopology Γ] [IsZLattice ℝ Γ] (p : Seminorm ℝ (Fin N → ℝ))
    (hp : ∀ x : Fin N → ℝ, p x = 0 → x = 0) {K : Set (Fin N → ℝ)} (hK : IsCompact K)
    {σ : ℝ} (hσ : (N : ℝ) < σ) :
    HasSumUniformlyOn
      (fun (ξ : {ξ : Fin N → ℝ // ξ ∈ (Γ : Set (Fin N → ℝ)) \ (-K)}) (x : Fin N → ℝ) ↦
        p (ξ.1 + x) ^ (-σ))
      (fun x : Fin N → ℝ ↦
        ∑' ξ : {ξ : Fin N → ℝ // ξ ∈ (Γ : Set (Fin N → ℝ)) \ (-K)}, p (ξ.1 + x) ^ (-σ))
      K := by
  have hσ' : (Module.finrank ℝ (Fin N → ℝ) : ℝ) < σ := by
    simpa [Module.finrank_fin_fun] using hσ
  exact hasSumUniformlyOn_seminorm_add_rpow Γ p hp hK hσ'

/-- Specialization of `hasSumUniformlyOn_pi_seminorm_add_rpow_prod` to the `ℓ∞` norm on
`Fin N → ℝ`. -/
theorem hasSumUniformlyOn_pi_norm_add_rpow_prod {N : ℕ} (Γ : Submodule ℤ (Fin N → ℝ))
    [DiscreteTopology Γ] [IsZLattice ℝ Γ] {K : Set (Fin N → ℝ)} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    HasSumUniformlyOn
      (fun (ξ : {ξ : Fin N → ℝ // ξ ∈ (Γ : Set (Fin N → ℝ)) \ (-K)}) (q : ℝ × (Fin N → ℝ)) ↦
        ‖ξ.1 + q.2‖ ^ (-q.1))
      (fun q : ℝ × (Fin N → ℝ) ↦
        ∑' ξ : {ξ : Fin N → ℝ // ξ ∈ (Γ : Set (Fin N → ℝ)) \ (-K)}, ‖ξ.1 + q.2‖ ^ (-q.1))
      (Set.Ici ((N : ℝ) + ε) ×ˢ K) :=
  hasSumUniformlyOn_pi_seminorm_add_rpow_prod Γ (normSeminorm ℝ (Fin N → ℝ))
    (fun _ hx ↦ norm_eq_zero.mp hx) hK hε

/-- Specialization of `hasSumUniformlyOn_pi_seminorm_add_rpow` to the `ℓ∞` norm on `Fin N → ℝ`. -/
theorem hasSumUniformlyOn_pi_norm_add_rpow {N : ℕ} (Γ : Submodule ℤ (Fin N → ℝ))
    [DiscreteTopology Γ] [IsZLattice ℝ Γ] {K : Set (Fin N → ℝ)} (hK : IsCompact K)
    {σ : ℝ} (hσ : (N : ℝ) < σ) :
    HasSumUniformlyOn
      (fun (ξ : {ξ : Fin N → ℝ // ξ ∈ (Γ : Set (Fin N → ℝ)) \ (-K)}) (x : Fin N → ℝ) ↦
        ‖ξ.1 + x‖ ^ (-σ))
      (fun x : Fin N → ℝ ↦
        ∑' ξ : {ξ : Fin N → ℝ // ξ ∈ (Γ : Set (Fin N → ℝ)) \ (-K)}, ‖ξ.1 + x‖ ^ (-σ))
      K :=
  hasSumUniformlyOn_pi_seminorm_add_rpow Γ (normSeminorm ℝ (Fin N → ℝ))
    (fun _ hx ↦ norm_eq_zero.mp hx) hK hσ

end PiSpecializations

section StandardLatticeExamples

/-- The standard integer lattice `ℤ^N ⊂ Fin N → ℝ`, generated over `ℤ` by the standard basis. -/
noncomputable def stdLattice (N : ℕ) : Submodule ℤ (Fin N → ℝ) :=
  Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin N)))

/-- The standard integer lattice `ℤ^N ⊂ Fin N → ℝ` is discrete. -/
instance instDiscreteTopology_stdLattice (N : ℕ) : DiscreteTopology (stdLattice N) := by
  unfold stdLattice
  infer_instance

/-- The standard integer lattice `ℤ^N ⊂ Fin N → ℝ` is a full `ℤ`-lattice. -/
instance instIsZLattice_stdLattice (N : ℕ) : IsZLattice ℝ (stdLattice N) := by
  unfold stdLattice
  infer_instance

/-- For every `N ≥ 1`, the standard lattice `ℤ^N ⊂ Fin N → ℝ` satisfies the asymptotic unit-width
norm-shell count bound `|ℤ^N ∩ normShell (Fin N → ℝ) r| = O(r^{N-1})`. -/
theorem stdLattice_isBigO_ncard_inter_normShell {N : ℕ} (hN : 0 < N) :
    (fun r : ℝ ↦ (((stdLattice N : Set (Fin N → ℝ)) ∩ normShell (Fin N → ℝ) r).ncard : ℝ))
      =O[Filter.atTop] fun r : ℝ ↦ r ^ (N - 1) := by
  have hE : 0 < Module.finrank ℝ (Fin N → ℝ) := by
    simpa [Module.finrank_fin_fun] using hN
  simpa [Module.finrank_fin_fun] using
    isBigO_ncard_inter_normShell (stdLattice N) (volume : Measure (Fin N → ℝ)) hE

/-- On the standard lattice `ℤ^N ⊂ Fin N → ℝ` and the closed unit cube `Metric.closedBall 0 1`,
the shifted `ℓ∞`-norm power series converges uniformly on `[N + ε, ∞) × closedBall 0 1` for every
`ε > 0`. -/
theorem stdLattice_hasSumUniformlyOn_norm_add_rpow_prod (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    HasSumUniformlyOn
      (fun (ξ : {ξ : Fin N → ℝ //
          ξ ∈ (stdLattice N : Set (Fin N → ℝ)) \ Metric.closedBall (0 : Fin N → ℝ) 1})
          (q : ℝ × (Fin N → ℝ)) ↦ ‖ξ.1 + q.2‖ ^ (-q.1))
      (fun q : ℝ × (Fin N → ℝ) ↦
        ∑' ξ : {ξ : Fin N → ℝ //
          ξ ∈ (stdLattice N : Set (Fin N → ℝ)) \ Metric.closedBall (0 : Fin N → ℝ) 1},
          ‖ξ.1 + q.2‖ ^ (-q.1))
      (Set.Ici ((N : ℝ) + ε) ×ˢ Metric.closedBall (0 : Fin N → ℝ) 1) := by
  have hsymm : -(Metric.closedBall (0 : Fin N → ℝ) 1) = Metric.closedBall (0 : Fin N → ℝ) 1 := by
    ext x
    simp
  simpa [Module.finrank_fin_fun] using
    hasSumUniformlyOn_seminorm_add_rpow_prod_of_neg_eq (stdLattice N)
      (normSeminorm ℝ (Fin N → ℝ)) (fun _ hx ↦ norm_eq_zero.mp hx)
      (isCompact_closedBall (0 : Fin N → ℝ) 1) hsymm hε

end StandardLatticeExamples

end ZLattice
