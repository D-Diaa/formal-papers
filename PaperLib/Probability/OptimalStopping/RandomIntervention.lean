/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Process.Stopping

/-!
# Random-Intervention and Sampled Stopping Times

This module formalizes the Dupuis–Wang random-intervention and sampled stopping-time framework on a
general linearly ordered time index `ι`, proved unconditionally under standard Lean axioms:

1. **Induced discrete stopped filtration (`PaperLib.ProbabilityTheory.stoppedFiltration`)**:
   Given a filtration `ℱ : Filtration ι mΩ` and a pointwise nondecreasing sequence
   `T : ℕ → Ω → WithTop ι` of `ℱ`-stopping times, `stoppedFiltration hT hmono : Filtration ℕ mΩ`
   assigns to each `n : ℕ` the stopping-time `σ`-algebra `(hT n).measurableSpace`.
2. **Sampled stopping times and forward stopping-time transfer
   (`PaperLib.ProbabilityTheory.sampledStoppingTime`)**:
   Evaluates `T` along an extended-natural random index `N : Ω → ℕ∞` (mapping `⊤` to `⊤` and
   `(n : ℕ)` to `T n ω`), satisfies exact minimum-commutation identities
   `sampledStoppingTime_min` and `sampledStoppingTime_min_const` under `hmono` alone, and
   transfers any `stoppedFiltration`-stopping time `N` to an `ℱ`-stopping time
   (`isStoppingTime_sampledStoppingTime`) without any topological assumptions on `ι`.
3. **Intervention indices, reconstruction, uniqueness, and full `iff` characterizations
   (`PaperLib.ProbabilityTheory.interventionIndex`,
   `PaperLib.ProbabilityTheory.posInterventionIndex`)**:
   Establishes order-theoretic level sets, exact pathwise reconstruction without any `T n ω → ⊤`
   unboundedness hypothesis, index uniqueness on finite sample sequences, converse stopping-time
   measurability on second-countable order topologies (`isStoppingTime_interventionIndex`,
   `isStoppingTime_posInterventionIndex`), and full bidirectional `iff` characterizations on both
   the full `ℕ` grid (`isStoppingTime_and_mem_grid_iff`) and the constrained positive-index `1 ≤ n`
   grid (`isStoppingTime_and_mem_posGrid_iff`).
4. **First sampled hitting times (`PaperLib.ProbabilityTheory.firstSampledHittingTime`)**:
   Defines the first positive-index hitting time `N = inf {n ≥ 1 : Z n ω ∈ A}` of a sampled state
   sequence, proves its level-set, attainment, pre-hit avoidance, and discrete stopping-time
   properties, and includes negative sharpness separations on `(Bool, ℝ≥0)`.

## Main definitions

* `PaperLib.ProbabilityTheory.stoppedFiltration`: discrete `ℕ`-filtration
  `n ↦ (hT n).measurableSpace` induced by a nondecreasing sequence of `ℱ`-stopping times.
* `PaperLib.ProbabilityTheory.sampledStoppingTime`: random-intervention stopping time `T_{N(ω)}(ω)`
  along a random index `N : Ω → ℕ∞`.
* `PaperLib.ProbabilityTheory.interventionIndex`,
  `PaperLib.ProbabilityTheory.posInterventionIndex`: full and positive-index (`1 ≤ n`) intervention
  indices in `ℕ∞`.
* `PaperLib.ProbabilityTheory.firstSampledHittingTime`: first positive-index hitting time of a
  sampled observation sequence `Z` into `A`.

## Main results

* `PaperLib.ProbabilityTheory.sampledStoppingTime_min`,
  `PaperLib.ProbabilityTheory.sampledStoppingTime_min_const`,
  `PaperLib.ProbabilityTheory.isStoppingTime_sampledStoppingTime`: minimum commutation and forward
  stopping-time transfer.
* `PaperLib.ProbabilityTheory.sampledStoppingTime_interventionIndex`,
  `PaperLib.ProbabilityTheory.sampledStoppingTime_posInterventionIndex`,
  `PaperLib.ProbabilityTheory.sampledStoppingTime_eq_iff`,
  `PaperLib.ProbabilityTheory.sampledStoppingTime_eq_iff_of_one_le`: exact reconstruction and
  pointwise index uniqueness.
* `PaperLib.ProbabilityTheory.isStoppingTime_interventionIndex`,
  `PaperLib.ProbabilityTheory.isStoppingTime_posInterventionIndex`,
  `PaperLib.ProbabilityTheory.isStoppingTime_and_mem_grid_iff`,
  `PaperLib.ProbabilityTheory.isStoppingTime_and_mem_posGrid_iff`,
  `PaperLib.ProbabilityTheory.existsUnique_sampledStoppingTime_of_lt_top`,
  `PaperLib.ProbabilityTheory.existsUnique_posSampledStoppingTime_of_lt_top`: converse
  measurability and bidirectional characterizations of unconstrained and constrained sampled
  stopping times.
* `PaperLib.ProbabilityTheory.isStoppingTime_firstSampledHittingTime`,
  `PaperLib.ProbabilityTheory.isStoppingTime_sampledStoppingTime_firstSampledHittingTime`:
  measurability and forward transfer for first sampled hitting times.
* `PaperLib.ProbabilityTheory.exists_offGrid_isStoppingTime_not_sampledStoppingTime`,
  `PaperLib.ProbabilityTheory.exists_zeroIndex_sampledStoppingTime_not_posSampledStoppingTime`,
  `PaperLib.ProbabilityTheory.exists_mem_grid_not_isStoppingTime`: sharpness separations on
  `(Bool, ℝ≥0)`.

## References

* P. Dupuis and H. Wang, *Optimal stopping with random intervention times*, Adv. Appl. Probab.
  **34** (2002), 141–157, `doi:10.1017/s0001867800011435`.
* G. Peskir and A. N. Shiryaev, *Optimal Stopping and Free-Boundary Problems*, Birkhäuser, 2006,
  `doi:10.1007/978-3-7643-7390-0`.
* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, Springer, 1998,
  `doi:10.1007/978-1-4612-0949-2`.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  `doi:10.1007/978-3-030-61871-1`.
-/

public section

namespace PaperLib

namespace ProbabilityTheory

open MeasureTheory Set
open scoped NNReal ENNReal Topology

/-! ### Private order helpers for `ℕ∞`-valued infima -/

private lemma biInf_nat_le_coe_iff {P : ℕ → Prop} (n : ℕ) :
    (⨅ (k : ℕ) (_ : P k), (k : ℕ∞)) ≤ (n : ℕ∞) ↔ ∃ k ≤ n, P k := by
  classical
  have hite :
      (⨅ (k : ℕ) (_ : P k), (k : ℕ∞)) = ⨅ k : ℕ, if P k then (k : ℕ∞) else ⊤ := by
    congr 1 with k
    by_cases hk : P k <;> simp [hk]
  rw [hite]
  refine ⟨fun hle ↦ ?_, fun ⟨k, hkn, hk⟩ ↦ ?_⟩
  · obtain ⟨k, hk⟩ := ENat.exists_eq_iInf (fun k : ℕ ↦ if P k then (k : ℕ∞) else ⊤)
    rw [← hk] at hle
    split_ifs at hle with hPk
    · exact ⟨k, by exact_mod_cast hle, hPk⟩
    · exact absurd hle (not_le_of_gt (ENat.natCast_lt_top n))
  · exact (iInf_le (fun k : ℕ ↦ if P k then (k : ℕ∞) else ⊤) k).trans
      (by simp only [hk, ↓reduceIte]; exact_mod_cast hkn)

private lemma iInf_nat_ite_le_coe_iff {P : ℕ → Prop} [DecidablePred P] (n : ℕ) :
    (⨅ k : ℕ, if P k then (k : ℕ∞) else ⊤) ≤ (n : ℕ∞) ↔ ∃ k ≤ n, P k := by
  have hite : (⨅ k : ℕ, if P k then (k : ℕ∞) else ⊤) = ⨅ (k : ℕ) (_ : P k), (k : ℕ∞) := by
    congr 1 with k
    by_cases hk : P k <;> simp [hk]
  exact hite ▸ biInf_nat_le_coe_iff n

/-! ### Induced discrete stopped filtration -/

section StoppedFiltration

variable {Ω ι : Type*} [LinearOrder ι] {mΩ : MeasurableSpace Ω}

/-- Discrete-time filtration $\mathcal{G}^T_\bullet = (\mathcal{F}_{T_n})_{n \in \mathbb{N}}$
induced by a pointwise nondecreasing sequence $T = (T_n)_{n \in \mathbb{N}}$ of
$\mathcal{F}_\bullet$-stopping times. -/
@[expose] def stoppedFiltration {ℱ : Filtration ι mΩ} {T : ℕ → Ω → WithTop ι}
    (hT : ∀ n, IsStoppingTime ℱ (T n)) (hmono : ∀ n ω, T n ω ≤ T (n + 1) ω) :
    Filtration ℕ mΩ where
  seq n := (hT n).measurableSpace
  mono' := monotone_nat_of_le_succ fun n ↦ (hT n).measurableSpace_mono (hT (n + 1)) (hmono n)
  le' n := (hT n).measurableSpace_le

/-- At index `n : ℕ`, `stoppedFiltration hT hmono n` equals the stopping-time `σ`-algebra
`(hT n).measurableSpace`. -/
@[simp, grind =]
theorem stoppedFiltration_apply {ℱ : Filtration ι mΩ} {T : ℕ → Ω → WithTop ι}
    (hT : ∀ n, IsStoppingTime ℱ (T n)) (hmono : ∀ n ω, T n ω ≤ T (n + 1) ω) (n : ℕ) :
    stoppedFiltration hT hmono n = (hT n).measurableSpace := rfl

end StoppedFiltration

/-! ### Sampled stopping times and forward stopping-time transfer -/

section SampledStoppingTimeDefs

variable {Ω ι : Type*}

/-- Sampled stopping time $T_N(\omega) \in \mathcal{I} \sqcup \{\top\}$ associated with a sequence
$T : \mathbb{N} \to \Omega \to \mathrm{WithTop}\,\iota$ and a random index $N : \Omega \to
\mathbb{N}_\infty$, mapping $N(\omega) = \top$ to $\top$ and $N(\omega) = (n : \mathbb{N})$ to
$T_n(\omega)$. -/
@[expose] def sampledStoppingTime (T : ℕ → Ω → WithTop ι) (N : Ω → ℕ∞) (ω : Ω) : WithTop ι :=
  ENat.recTopCoe ⊤ (fun n ↦ T n ω) (N ω)

/-- Pointwise evaluation of `sampledStoppingTime` at the cast `(n : Ω → ℕ∞)`. -/
@[simp, grind =]
theorem sampledStoppingTime_coe (T : ℕ → Ω → WithTop ι) (n : ℕ) (ω : Ω) :
    sampledStoppingTime T (n : Ω → ℕ∞) ω = T n ω := rfl

/-- Pointwise evaluation of `sampledStoppingTime` at `⊤ : Ω → ℕ∞`. -/
@[simp, grind =]
theorem sampledStoppingTime_top (T : ℕ → Ω → WithTop ι) (ω : Ω) :
    sampledStoppingTime T ⊤ ω = ⊤ := rfl

/-- Function-level evaluation of `sampledStoppingTime` at a constant finite index `n : ℕ`. -/
theorem sampledStoppingTime_const (T : ℕ → Ω → WithTop ι) (n : ℕ) :
    sampledStoppingTime T (fun _ ↦ (n : ℕ∞)) = T n := rfl

/-- Function-level evaluation of `sampledStoppingTime` at the constant infinite index `⊤`. -/
theorem sampledStoppingTime_const_top (T : ℕ → Ω → WithTop ι) :
    sampledStoppingTime T (fun _ ↦ ⊤) = fun _ ↦ ⊤ := rfl

/-- Pointwise evaluation of `sampledStoppingTime T N ω` when `N ω = (n : ℕ∞)`. -/
theorem sampledStoppingTime_of_eq_coe (T : ℕ → Ω → WithTop ι) {N : Ω → ℕ∞} {ω : Ω} {n : ℕ}
    (h : N ω = (n : ℕ∞)) : sampledStoppingTime T N ω = T n ω := by
  rw [sampledStoppingTime, h, ENat.recTopCoe_natCast]

/-- Pointwise evaluation of `sampledStoppingTime T N ω` when `N ω = ⊤`. -/
theorem sampledStoppingTime_of_eq_top (T : ℕ → Ω → WithTop ι) {N : Ω → ℕ∞} {ω : Ω}
    (h : N ω = ⊤) : sampledStoppingTime T N ω = ⊤ := by
  rw [sampledStoppingTime, h, ENat.recTopCoe_top]

/-- `sampledStoppingTime T N ω` depends on `N` only through `N ω`. -/
theorem sampledStoppingTime_congr_apply (T : ℕ → Ω → WithTop ι) {N₁ N₂ : Ω → ℕ∞} {ω : Ω}
    (h : N₁ ω = N₂ ω) : sampledStoppingTime T N₁ ω = sampledStoppingTime T N₂ ω := by
  rw [sampledStoppingTime, sampledStoppingTime, h]

/-- Every sampled stopping time takes values in `{T n ω | n : ℕ} ∪ {⊤}`. -/
theorem sampledStoppingTime_mem_grid (T : ℕ → Ω → WithTop ι) (N : Ω → ℕ∞) (ω : Ω) :
    (∃ n : ℕ, sampledStoppingTime T N ω = T n ω) ∨ sampledStoppingTime T N ω = ⊤ := by
  cases hN : N ω with
  | top => exact Or.inr (sampledStoppingTime_of_eq_top T hN)
  | coe n => exact Or.inl ⟨n, sampledStoppingTime_of_eq_coe T hN⟩

/-- If `1 ≤ N ω`, then `sampledStoppingTime T N ω` takes values in `{T n ω | 1 ≤ n} ∪ {⊤}`. -/
theorem sampledStoppingTime_mem_posGrid (T : ℕ → Ω → WithTop ι) {N : Ω → ℕ∞} {ω : Ω}
    (hN : 1 ≤ N ω) :
    (∃ n : ℕ, 1 ≤ n ∧ sampledStoppingTime T N ω = T n ω) ∨ sampledStoppingTime T N ω = ⊤ := by
  cases hNω : N ω with
  | top => exact Or.inr (sampledStoppingTime_of_eq_top T hNω)
  | coe n =>
    rw [hNω] at hN
    exact Or.inl ⟨n, by exact_mod_cast hN, sampledStoppingTime_of_eq_coe T hNω⟩

end SampledStoppingTimeDefs

section SampledStoppingTimeOrder

variable {Ω ι : Type*} [LinearOrder ι]

/-- Under pointwise monotonicity of `T`, `sampledStoppingTime T` is monotone in the index `N ω`. -/
@[gcongr only]
theorem sampledStoppingTime_mono_index {T : ℕ → Ω → WithTop ι}
    (hmono : ∀ n ω, T n ω ≤ T (n + 1) ω) {N₁ N₂ : Ω → ℕ∞} {ω : Ω} (hle : N₁ ω ≤ N₂ ω) :
    sampledStoppingTime T N₁ ω ≤ sampledStoppingTime T N₂ ω := by
  have hTmono : Monotone (fun n ↦ T n ω) := monotone_nat_of_le_succ (fun n ↦ hmono n ω)
  cases h₂ : N₂ ω with
  | top => rw [sampledStoppingTime_of_eq_top T h₂]; exact le_top
  | coe n₂ =>
    cases h₁ : N₁ ω with
    | top => rw [h₁, h₂] at hle; exact absurd hle (not_le_of_gt (ENat.natCast_lt_top n₂))
    | coe n₁ =>
      rw [sampledStoppingTime_of_eq_coe T h₁, sampledStoppingTime_of_eq_coe T h₂]
      rw [h₁, h₂] at hle; exact hTmono (by exact_mod_cast hle)

/-- Under pointwise monotonicity of `T`, sampling at `min (N₁ ω) (N₂ ω)` equals the minimum of the
sampled stopping times `sampledStoppingTime T N₁ ω` and `sampledStoppingTime T N₂ ω`. -/
theorem sampledStoppingTime_min {T : ℕ → Ω → WithTop ι} (hmono : ∀ n ω, T n ω ≤ T (n + 1) ω)
    (N₁ N₂ : Ω → ℕ∞) (ω : Ω) :
    sampledStoppingTime T (fun ω' ↦ min (N₁ ω') (N₂ ω')) ω =
      min (sampledStoppingTime T N₁ ω) (sampledStoppingTime T N₂ ω) := by
  rcases le_total (N₁ ω) (N₂ ω) with hle | hle
  · rw [sampledStoppingTime_congr_apply T (N₂ := N₁) (min_eq_left hle),
      min_eq_left (sampledStoppingTime_mono_index hmono hle)]
  · rw [sampledStoppingTime_congr_apply T (N₂ := N₂) (min_eq_right hle),
      min_eq_right (sampledStoppingTime_mono_index hmono hle)]

/-- Under pointwise monotonicity of `T`, truncating the intervention index `N` at any constant
`n : ℕ` commutes identically with `sampledStoppingTime`, with no finiteness assumption on
`T n ω`. -/
theorem sampledStoppingTime_min_const {T : ℕ → Ω → WithTop ι} (hmono : ∀ n ω, T n ω ≤ T (n + 1) ω)
    (N : Ω → ℕ∞) (n : ℕ) (ω : Ω) :
    sampledStoppingTime T (fun ω' ↦ min (N ω') (n : ℕ∞)) ω =
      min (sampledStoppingTime T N ω) (T n ω) :=
  sampledStoppingTime_min hmono N (n : Ω → ℕ∞) ω

/-- Forward stopping-time transfer: if `N : Ω → ℕ∞` is a stopping time with respect to
`stoppedFiltration hT hmono`, then `sampledStoppingTime T N` is an `ℱ`-stopping time (requiring no
topology on `ι`). -/
theorem isStoppingTime_sampledStoppingTime {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ}
    {T : ℕ → Ω → WithTop ι} (hT : ∀ n, IsStoppingTime ℱ (T n))
    (hmono : ∀ n ω, T n ω ≤ T (n + 1) ω) {N : Ω → ℕ∞}
    (hN : IsStoppingTime (stoppedFiltration hT hmono) N) :
    IsStoppingTime ℱ (sampledStoppingTime T N) := fun t ↦ by
  have hset : {ω | sampledStoppingTime T N ω ≤ (t : WithTop ι)} =
      ⋃ n : ℕ, ({ω | N ω = (n : ℕ∞)} ∩ {ω | T n ω ≤ (t : WithTop ι)}) := by
    ext ω; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    cases hNω : N ω with
    | top => rw [sampledStoppingTime_of_eq_top T hNω]; simp [WithTop.coe_ne_top]
    | coe m =>
      rw [sampledStoppingTime_of_eq_coe T hNω]
      exact ⟨fun hm ↦ ⟨m, rfl, hm⟩, fun ⟨n, hmn, hn⟩ ↦ ENat.natCast_inj.mp hmn ▸ hn⟩
  rw [hset]
  exact MeasurableSet.iUnion fun n ↦
    (((hT n).measurableSet _).mp (hN.measurableSet_eq_of_countable n)).2 t

end SampledStoppingTimeOrder

/-! ### Intervention indices, reconstruction, and uniqueness -/

section InterventionIndexOrder

variable {Ω ι : Type*} [LinearOrder ι]

/-- Full-grid intervention index $\nu_T(\tau)(\omega) = \inf\{n \in \mathbb{N} : \tau(\omega) \le
T_n(\omega)\} \in \mathbb{N}_\infty$ of a random time $\tau$ along $T$. -/
@[expose] noncomputable def interventionIndex (T : ℕ → Ω → WithTop ι) (τ : Ω → WithTop ι)
    (ω : Ω) : ℕ∞ :=
  ⨅ n : ℕ, if τ ω ≤ T n ω then (n : ℕ∞) else ⊤

/-- Pointwise evaluation of `interventionIndex`. -/
@[grind =]
theorem interventionIndex_apply (T : ℕ → Ω → WithTop ι) (τ : Ω → WithTop ι) (ω : Ω) :
    interventionIndex T τ ω = ⨅ n : ℕ, if τ ω ≤ T n ω then (n : ℕ∞) else ⊤ := rfl

/-- Positive-index intervention index $\nu^+_T(\tau)(\omega) = \inf\{n \in \mathbb{N} : 1 \le n
\text{ and } \tau(\omega) \le T_n(\omega)\} \in \mathbb{N}_\infty$, excluding the $n = 0$ stage. -/
@[expose] noncomputable def posInterventionIndex (T : ℕ → Ω → WithTop ι) (τ : Ω → WithTop ι)
    (ω : Ω) : ℕ∞ :=
  ⨅ n : ℕ, if 1 ≤ n ∧ τ ω ≤ T n ω then (n : ℕ∞) else ⊤

/-- Pointwise evaluation of `posInterventionIndex`. -/
@[grind =]
theorem posInterventionIndex_apply (T : ℕ → Ω → WithTop ι) (τ : Ω → WithTop ι) (ω : Ω) :
    posInterventionIndex T τ ω = ⨅ n : ℕ, if 1 ≤ n ∧ τ ω ≤ T n ω then (n : ℕ∞) else ⊤ := rfl

/-- `posInterventionIndex T τ ω` is bounded below by `1` for every `ω`. -/
theorem one_le_posInterventionIndex (T : ℕ → Ω → WithTop ι) (τ : Ω → WithTop ι) (ω : Ω) :
    1 ≤ posInterventionIndex T τ ω := by
  rw [posInterventionIndex_apply]
  refine le_iInf fun n ↦ ?_
  split_ifs with h
  · exact_mod_cast h.1
  · exact le_top

/-- Sublevel set at `0` of `posInterventionIndex` is empty. -/
theorem posInterventionIndex_le_zero_iff (T : ℕ → Ω → WithTop ι) (τ : Ω → WithTop ι) (ω : Ω) :
    posInterventionIndex T τ ω ≤ 0 ↔ False := by
  refine ⟨fun hle ↦ ?_, False.elim⟩
  have h1 : (1 : ℕ∞) ≤ 0 := (one_le_posInterventionIndex T τ ω).trans hle
  norm_cast at h1

/-- Under pointwise monotonicity of `T`, `interventionIndex T τ ω ≤ (n : ℕ∞)` holds if and only if
`τ ω ≤ T n ω`. -/
theorem interventionIndex_le_coe_iff {T : ℕ → Ω → WithTop ι} (hmono : ∀ k ω, T k ω ≤ T (k + 1) ω)
    (τ : Ω → WithTop ι) (ω : Ω) (n : ℕ) :
    interventionIndex T τ ω ≤ (n : ℕ∞) ↔ τ ω ≤ T n ω := by
  have hTmono : Monotone (fun k ↦ T k ω) := monotone_nat_of_le_succ (fun k ↦ hmono k ω)
  rw [interventionIndex_apply, iInf_nat_ite_le_coe_iff]
  exact ⟨fun ⟨k, hkn, hτk⟩ ↦ hτk.trans (hTmono hkn), fun hτn ↦ ⟨n, le_rfl, hτn⟩⟩

/-- `interventionIndex T τ ω = ⊤` holds if and only if `T n ω < τ ω` for every `n : ℕ`. -/
theorem interventionIndex_eq_top_iff (T : ℕ → Ω → WithTop ι) (τ : Ω → WithTop ι) (ω : Ω) :
    interventionIndex T τ ω = ⊤ ↔ ∀ n : ℕ, T n ω < τ ω := by
  rw [interventionIndex_apply, iInf_eq_top]
  refine forall_congr' fun n ↦ ?_
  split_ifs with h <;> simp [ENat.natCast_ne_top, h, not_lt.mpr, not_le.mp]

/-- Under pointwise monotonicity of `T`, for every `n ≥ 1`, `posInterventionIndex T τ ω ≤ (n : ℕ∞)`
holds if and only if `τ ω ≤ T n ω`. -/
theorem posInterventionIndex_le_coe_iff {T : ℕ → Ω → WithTop ι}
    (hmono : ∀ k ω, T k ω ≤ T (k + 1) ω) (τ : Ω → WithTop ι) (ω : Ω) {n : ℕ} (hn : 1 ≤ n) :
    posInterventionIndex T τ ω ≤ (n : ℕ∞) ↔ τ ω ≤ T n ω := by
  have hTmono : Monotone (fun k ↦ T k ω) := monotone_nat_of_le_succ (fun k ↦ hmono k ω)
  rw [posInterventionIndex_apply, iInf_nat_ite_le_coe_iff]
  exact ⟨fun ⟨k, hkn, _, hτk⟩ ↦ hτk.trans (hTmono hkn), fun hτn ↦ ⟨n, le_rfl, hn, hτn⟩⟩

/-- `posInterventionIndex T τ ω = ⊤` holds if and only if `T n ω < τ ω` for every `n ≥ 1`. -/
theorem posInterventionIndex_eq_top_iff (T : ℕ → Ω → WithTop ι) (τ : Ω → WithTop ι) (ω : Ω) :
    posInterventionIndex T τ ω = ⊤ ↔ ∀ n : ℕ, 1 ≤ n → T n ω < τ ω := by
  rw [posInterventionIndex_apply, iInf_eq_top]
  refine forall_congr' fun n ↦ ?_
  split_ifs with h
  · simp [ENat.natCast_ne_top n, h.1, not_lt.mpr h.2]
  · simp only [true_iff]
    exact fun hn1 ↦ not_le.mp fun hle ↦ h ⟨hn1, hle⟩

private lemma iInf_nat_ite_ge_eq_coe_of_eq {T : ℕ → Ω → WithTop ι} {τ : Ω → WithTop ι} {ω : Ω}
    {m n : ℕ} (hmono : ∀ k ω, T k ω ≤ T (k + 1) ω)
    (hsep : ∀ k ω, m ≤ k → T k ω < ⊤ → T k ω < T (k + 1) ω)
    (hm : m ≤ n) (hτ : τ ω = T n ω) (hfin : T n ω < ⊤) :
    (⨅ k : ℕ, if m ≤ k ∧ τ ω ≤ T k ω then (k : ℕ∞) else ⊤) = (n : ℕ∞) := by
  have hTmono : Monotone (fun k ↦ T k ω) := monotone_nat_of_le_succ (fun k ↦ hmono k ω)
  refine le_antisymm ((iInf_nat_ite_le_coe_iff n).mpr ⟨n, le_rfl, hm, hτ.le⟩) (le_iInf fun k ↦ ?_)
  split_ifs with hk
  · by_contra hlt
    have hkn : k + 1 ≤ n := Nat.succ_le_of_lt (by exact_mod_cast not_le.mp hlt)
    have hk_fin : T k ω < ⊤ := (hTmono (Nat.le_of_succ_le hkn)).trans_lt hfin
    have hstrict : T k ω < T n ω := (hsep k ω hk.1 hk_fin).trans_le (hTmono hkn)
    exact not_le_of_gt hstrict (hτ ▸ hk.2)
  · exact le_top

/-- Under monotonicity and finite separation of `T`, if `τ ω = T n ω < ⊤`, then
`interventionIndex T τ ω = (n : ℕ∞)`. -/
theorem interventionIndex_eq_coe_of_eq {T : ℕ → Ω → WithTop ι} {τ : Ω → WithTop ι} {ω : Ω} {n : ℕ}
    (hmono : ∀ k ω, T k ω ≤ T (k + 1) ω) (hsep : ∀ k ω, T k ω < ⊤ → T k ω < T (k + 1) ω)
    (hτ : τ ω = T n ω) (hfin : T n ω < ⊤) :
    interventionIndex T τ ω = (n : ℕ∞) := by
  have heq := iInf_nat_ite_ge_eq_coe_of_eq hmono (fun k ω _ ↦ hsep k ω) (Nat.zero_le n) hτ hfin
  rw [interventionIndex_apply]
  simpa using heq

/-- Exact pathwise reconstruction of a sample-grid random time via `interventionIndex`, requiring no
unboundedness hypothesis on `T`. -/
theorem sampledStoppingTime_interventionIndex {T : ℕ → Ω → WithTop ι} {τ : Ω → WithTop ι} {ω : Ω}
    (hmono : ∀ k ω, T k ω ≤ T (k + 1) ω) (hsep : ∀ k ω, T k ω < ⊤ → T k ω < T (k + 1) ω)
    (hgrid : (∃ n : ℕ, τ ω = T n ω) ∨ τ ω = ⊤) :
    sampledStoppingTime T (interventionIndex T τ) ω = τ ω := by
  by_cases htop : τ ω = ⊤
  · cases hN : interventionIndex T τ ω with
    | top => rw [sampledStoppingTime_of_eq_top T hN, htop]
    | coe k =>
      have hle : τ ω ≤ T k ω := (interventionIndex_le_coe_iff hmono τ ω k).mp hN.le
      rw [sampledStoppingTime_of_eq_coe T hN, htop]
      exact top_le_iff.mp (htop ▸ hle)
  · rcases hgrid with ⟨n, hτn⟩ | htop'
    · exact sampledStoppingTime_of_eq_coe T (interventionIndex_eq_coe_of_eq hmono hsep hτn
        (lt_top_iff_ne_top.mpr (hτn ▸ htop))) |>.trans hτn.symm
    · exact absurd htop' htop

/-- Function-level reconstruction of a sample-grid random time via `interventionIndex`. -/
theorem sampledStoppingTime_interventionIndex_eq {T : ℕ → Ω → WithTop ι} {τ : Ω → WithTop ι}
    (hmono : ∀ k ω, T k ω ≤ T (k + 1) ω) (hsep : ∀ k ω, T k ω < ⊤ → T k ω < T (k + 1) ω)
    (hgrid : ∀ ω, (∃ n : ℕ, τ ω = T n ω) ∨ τ ω = ⊤) :
    sampledStoppingTime T (interventionIndex T τ) = τ :=
  funext fun ω ↦ sampledStoppingTime_interventionIndex hmono hsep (hgrid ω)

/-- Left inverse property of `interventionIndex` on finite strictly separated sample sequences. -/
theorem interventionIndex_sampledStoppingTime {T : ℕ → Ω → WithTop ι} (N : Ω → ℕ∞) {ω : Ω}
    (hmono : ∀ k ω, T k ω ≤ T (k + 1) ω) (hsep : ∀ k ω, T k ω < ⊤ → T k ω < T (k + 1) ω)
    (hfin : ∀ n, T n ω < ⊤) :
    interventionIndex T (sampledStoppingTime T N) ω = N ω := by
  cases hN : N ω with
  | top =>
    rw [interventionIndex_eq_top_iff]
    intro k
    rw [sampledStoppingTime_of_eq_top T hN]
    exact hfin k
  | coe n =>
    exact interventionIndex_eq_coe_of_eq hmono hsep (sampledStoppingTime_of_eq_coe T hN) (hfin n)

/-- Under monotonicity and positive-index finite separation of `T`, if `1 ≤ n` and
`τ ω = T n ω < ⊤`, then `posInterventionIndex T τ ω = (n : ℕ∞)`. -/
theorem posInterventionIndex_eq_coe_of_eq {T : ℕ → Ω → WithTop ι} {τ : Ω → WithTop ι} {ω : Ω}
    {n : ℕ} (hmono : ∀ k ω, T k ω ≤ T (k + 1) ω)
    (hsep : ∀ k ω, 1 ≤ k → T k ω < ⊤ → T k ω < T (k + 1) ω)
    (hn : 1 ≤ n) (hτ : τ ω = T n ω) (hfin : T n ω < ⊤) :
    posInterventionIndex T τ ω = (n : ℕ∞) :=
  iInf_nat_ite_ge_eq_coe_of_eq hmono hsep hn hτ hfin

/-- Exact pathwise reconstruction of a positive-index sample-grid random time via
`posInterventionIndex`, requiring no unboundedness hypothesis on `T`. -/
theorem sampledStoppingTime_posInterventionIndex {T : ℕ → Ω → WithTop ι} {τ : Ω → WithTop ι}
    {ω : Ω} (hmono : ∀ k ω, T k ω ≤ T (k + 1) ω)
    (hsep : ∀ k ω, 1 ≤ k → T k ω < ⊤ → T k ω < T (k + 1) ω)
    (hgrid : (∃ n : ℕ, 1 ≤ n ∧ τ ω = T n ω) ∨ τ ω = ⊤) :
    sampledStoppingTime T (posInterventionIndex T τ) ω = τ ω := by
  by_cases htop : τ ω = ⊤
  · cases hN : posInterventionIndex T τ ω with
    | top => rw [sampledStoppingTime_of_eq_top T hN, htop]
    | coe k =>
      have hk1 : 1 ≤ k := by
        have h1 := one_le_posInterventionIndex T τ ω
        rw [hN] at h1
        exact_mod_cast h1
      have hle : τ ω ≤ T k ω := (posInterventionIndex_le_coe_iff hmono τ ω hk1).mp hN.le
      rw [sampledStoppingTime_of_eq_coe T hN, htop]
      exact top_le_iff.mp (htop ▸ hle)
  · rcases hgrid with ⟨n, hn1, hτn⟩ | htop'
    · exact sampledStoppingTime_of_eq_coe T
        (posInterventionIndex_eq_coe_of_eq hmono hsep hn1 hτn
          (lt_top_iff_ne_top.mpr (hτn ▸ htop))) |>.trans hτn.symm
    · exact absurd htop' htop

/-- Function-level reconstruction of a positive-index sample-grid random time via
`posInterventionIndex`. -/
theorem sampledStoppingTime_posInterventionIndex_eq {T : ℕ → Ω → WithTop ι} {τ : Ω → WithTop ι}
    (hmono : ∀ k ω, T k ω ≤ T (k + 1) ω)
    (hsep : ∀ k ω, 1 ≤ k → T k ω < ⊤ → T k ω < T (k + 1) ω)
    (hgrid : ∀ ω, (∃ n : ℕ, 1 ≤ n ∧ τ ω = T n ω) ∨ τ ω = ⊤) :
    sampledStoppingTime T (posInterventionIndex T τ) = τ :=
  funext fun ω ↦ sampledStoppingTime_posInterventionIndex hmono hsep (hgrid ω)

/-- Left inverse property of `posInterventionIndex` on finite positive-index separated sample
sequences when `1 ≤ N ω`. -/
theorem posInterventionIndex_sampledStoppingTime {T : ℕ → Ω → WithTop ι} {N : Ω → ℕ∞} {ω : Ω}
    (hmono : ∀ k ω, T k ω ≤ T (k + 1) ω)
    (hsep : ∀ k ω, 1 ≤ k → T k ω < ⊤ → T k ω < T (k + 1) ω)
    (hN : 1 ≤ N ω) (hfin : ∀ n, 1 ≤ n → T n ω < ⊤) :
    posInterventionIndex T (sampledStoppingTime T N) ω = N ω := by
  cases hNω : N ω with
  | top =>
    rw [posInterventionIndex_eq_top_iff]
    intro k hk1
    rw [sampledStoppingTime_of_eq_top T hNω]
    exact hfin k hk1
  | coe n =>
    have hn1 : 1 ≤ n := by rw [hNω] at hN; exact_mod_cast hN
    exact posInterventionIndex_eq_coe_of_eq hmono hsep hn1
      (sampledStoppingTime_of_eq_coe T hNω) (hfin n hn1)

private lemma sampledStoppingTime_eq_iff_of_ge {T : ℕ → Ω → WithTop ι} {N₁ N₂ : Ω → ℕ∞} {ω : Ω}
    {m : ℕ} (hfin : ∀ n, m ≤ n → T n ω < ⊤)
    (hsep : ∀ n ω, m ≤ n → T n ω < ⊤ → T n ω < T (n + 1) ω)
    (hN₁ : (m : ℕ∞) ≤ N₁ ω) (hN₂ : (m : ℕ∞) ≤ N₂ ω) :
    sampledStoppingTime T N₁ ω = sampledStoppingTime T N₂ ω ↔ N₁ ω = N₂ ω := by
  have hstrict : StrictMono (fun k ↦ T (m + k) ω) := strictMono_nat_of_lt_succ fun k ↦ by
    have hmk : m ≤ m + k := Nat.le_add_right m k
    simpa [Nat.add_assoc] using hsep (m + k) ω hmk (hfin (m + k) hmk)
  refine ⟨fun heq ↦ ?_, sampledStoppingTime_congr_apply T⟩
  cases h₁ : N₁ ω with
  | top =>
    cases h₂ : N₂ ω with
    | top => rfl
    | coe n₂ =>
      have hn₂ : m ≤ n₂ := by rw [h₂] at hN₂; exact_mod_cast hN₂
      rw [sampledStoppingTime_of_eq_top T h₁, sampledStoppingTime_of_eq_coe T h₂] at heq
      exact absurd heq.symm (hfin n₂ hn₂).ne
  | coe n₁ =>
    cases h₂ : N₂ ω with
    | top =>
      have hn₁ : m ≤ n₁ := by rw [h₁] at hN₁; exact_mod_cast hN₁
      rw [sampledStoppingTime_of_eq_coe T h₁, sampledStoppingTime_of_eq_top T h₂] at heq
      exact absurd heq (hfin n₁ hn₁).ne
    | coe n₂ =>
      have hn₁ : m ≤ n₁ := by rw [h₁] at hN₁; exact_mod_cast hN₁
      have hn₂ : m ≤ n₂ := by rw [h₂] at hN₂; exact_mod_cast hN₂
      obtain ⟨k₁, rfl⟩ := Nat.exists_eq_add_of_le hn₁
      obtain ⟨k₂, rfl⟩ := Nat.exists_eq_add_of_le hn₂
      rw [sampledStoppingTime_of_eq_coe T h₁, sampledStoppingTime_of_eq_coe T h₂] at heq
      exact ENat.natCast_inj.mpr (congrArg (m + ·) (hstrict.injective heq))

/-- Pointwise injectivity / uniqueness of the intervention index on finite strictly separated sample
sequences: `sampledStoppingTime T N₁ ω = sampledStoppingTime T N₂ ω ↔ N₁ ω = N₂ ω`. -/
theorem sampledStoppingTime_eq_iff {T : ℕ → Ω → WithTop ι} {N₁ N₂ : Ω → ℕ∞} {ω : Ω}
    (hfin : ∀ n, T n ω < ⊤) (hsep : ∀ n ω, T n ω < ⊤ → T n ω < T (n + 1) ω) :
    sampledStoppingTime T N₁ ω = sampledStoppingTime T N₂ ω ↔ N₁ ω = N₂ ω :=
  sampledStoppingTime_eq_iff_of_ge (fun n _ ↦ hfin n) (fun n ω _ ↦ hsep n ω) zero_le zero_le

/-- Pointwise uniqueness of positive intervention indices (`1 ≤ N₁ ω`, `1 ≤ N₂ ω`) when `T n ω < ⊤`
and `T n ω < T (n + 1) ω` hold for all `1 ≤ n`. -/
theorem sampledStoppingTime_eq_iff_of_one_le {T : ℕ → Ω → WithTop ι} {N₁ N₂ : Ω → ℕ∞} {ω : Ω}
    (hfin : ∀ n, 1 ≤ n → T n ω < ⊤) (hsep : ∀ n ω, 1 ≤ n → T n ω < ⊤ → T n ω < T (n + 1) ω)
    (hN₁ : 1 ≤ N₁ ω) (hN₂ : 1 ≤ N₂ ω) :
    sampledStoppingTime T N₁ ω = sampledStoppingTime T N₂ ω ↔ N₁ ω = N₂ ω :=
  sampledStoppingTime_eq_iff_of_ge hfin hsep hN₁ hN₂

end InterventionIndexOrder

/-! ### Converse measurability and full `iff` characterizations -/

section TopologicalCharacterization

variable {Ω ι : Type*} [LinearOrder ι] [TopologicalSpace ι] [SecondCountableTopology ι]
  [OrderTopology ι] {mΩ : MeasurableSpace Ω}

/-- Converse stopping-time measurability: on a second-countable linearly ordered topological time
domain `ι`, if `τ` is an `ℱ`-stopping time, then `interventionIndex T τ` is a stopping time for
`stoppedFiltration hT hmono`. -/
theorem isStoppingTime_interventionIndex {ℱ : Filtration ι mΩ} {T : ℕ → Ω → WithTop ι}
    (hT : ∀ n, IsStoppingTime ℱ (T n)) (hmono : ∀ n ω, T n ω ≤ T (n + 1) ω)
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime ℱ τ) :
    IsStoppingTime (stoppedFiltration hT hmono) (interventionIndex T τ) := fun n ↦ by
  have hset : {ω | interventionIndex T τ ω ≤ (n : ℕ∞)} = {ω | τ ω ≤ T n ω} :=
    Set.ext fun ω ↦ interventionIndex_le_coe_iff hmono τ ω n
  change MeasurableSet[(hT n).measurableSpace] {ω | interventionIndex T τ ω ≤ (n : ℕ∞)}
  exact hset ▸ hτ.measurableSet_stopping_time_le (hT n)

/-- Converse stopping-time measurability for positive indices: on a second-countable linearly
ordered topological time domain `ι`, if `τ` is an `ℱ`-stopping time, then
`posInterventionIndex T τ` is a stopping time for `stoppedFiltration hT hmono`. -/
theorem isStoppingTime_posInterventionIndex {ℱ : Filtration ι mΩ} {T : ℕ → Ω → WithTop ι}
    (hT : ∀ n, IsStoppingTime ℱ (T n)) (hmono : ∀ n ω, T n ω ≤ T (n + 1) ω)
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime ℱ τ) :
    IsStoppingTime (stoppedFiltration hT hmono) (posInterventionIndex T τ) := fun n ↦ by
  rcases n with _ | m
  · have hemp : {ω | posInterventionIndex T τ ω ≤ (0 : ℕ∞)} = ∅ :=
      Set.ext fun ω ↦ posInterventionIndex_le_zero_iff T τ ω
    change MeasurableSet[(hT 0).measurableSpace] {ω | posInterventionIndex T τ ω ≤ (0 : ℕ∞)}
    exact hemp ▸ @MeasurableSet.empty Ω (hT 0).measurableSpace
  · have hset : {ω | posInterventionIndex T τ ω ≤ ((m + 1 : ℕ) : ℕ∞)} =
        {ω | τ ω ≤ T (m + 1) ω} :=
      Set.ext fun ω ↦ posInterventionIndex_le_coe_iff hmono τ ω (Nat.succ_pos m)
    change MeasurableSet[(hT (m + 1)).measurableSpace]
      {ω | posInterventionIndex T τ ω ≤ ((m + 1 : ℕ) : ℕ∞)}
    exact hset ▸ hτ.measurableSet_stopping_time_le (hT (m + 1))

/-- Full `ℕ∞`-grid characterization of sampled stopping times: under monotonicity and finite
separation of `T`, `τ` is an `ℱ`-stopping time taking values in `{T n ω | n : ℕ} ∪ {⊤}` if and only
if `τ = sampledStoppingTime T N` for some `stoppedFiltration hT hmono`-stopping time `N : Ω → ℕ∞`
(realized explicitly by `N = interventionIndex T τ`). -/
theorem isStoppingTime_and_mem_grid_iff {ℱ : Filtration ι mΩ} {T : ℕ → Ω → WithTop ι}
    (hT : ∀ n, IsStoppingTime ℱ (T n)) (hmono : ∀ n ω, T n ω ≤ T (n + 1) ω)
    (hsep : ∀ n ω, T n ω < ⊤ → T n ω < T (n + 1) ω) (τ : Ω → WithTop ι) :
    (IsStoppingTime ℱ τ ∧ ∀ ω, (∃ n : ℕ, τ ω = T n ω) ∨ τ ω = ⊤) ↔
      ∃ N : Ω → ℕ∞, IsStoppingTime (stoppedFiltration hT hmono) N ∧
        τ = sampledStoppingTime T N := by
  constructor
  · rintro ⟨hτ, hgrid⟩
    exact ⟨interventionIndex T τ, isStoppingTime_interventionIndex hT hmono hτ,
      (sampledStoppingTime_interventionIndex_eq hmono hsep hgrid).symm⟩
  · rintro ⟨N, hN, rfl⟩
    exact ⟨isStoppingTime_sampledStoppingTime hT hmono hN, sampledStoppingTime_mem_grid T N⟩

/-- Constrained positive-index (`1 ≤ n`) characterization of sampled stopping times: under
monotonicity and positive-index finite separation of `T`, `τ` is an `ℱ`-stopping time taking values
in `{T n ω | 1 ≤ n} ∪ {⊤}` if and only if `τ = sampledStoppingTime T N` for some
`stoppedFiltration hT hmono`-stopping time `N : Ω → ℕ∞` with `1 ≤ N ω` everywhere (realized
explicitly by `N = posInterventionIndex T τ`). -/
theorem isStoppingTime_and_mem_posGrid_iff {ℱ : Filtration ι mΩ} {T : ℕ → Ω → WithTop ι}
    (hT : ∀ n, IsStoppingTime ℱ (T n)) (hmono : ∀ n ω, T n ω ≤ T (n + 1) ω)
    (hsep : ∀ n ω, 1 ≤ n → T n ω < ⊤ → T n ω < T (n + 1) ω) (τ : Ω → WithTop ι) :
    (IsStoppingTime ℱ τ ∧ ∀ ω, (∃ n : ℕ, 1 ≤ n ∧ τ ω = T n ω) ∨ τ ω = ⊤) ↔
      ∃ N : Ω → ℕ∞, IsStoppingTime (stoppedFiltration hT hmono) N ∧ (∀ ω, 1 ≤ N ω) ∧
        τ = sampledStoppingTime T N := by
  constructor
  · rintro ⟨hτ, hgrid⟩
    exact ⟨posInterventionIndex T τ, isStoppingTime_posInterventionIndex hT hmono hτ,
      one_le_posInterventionIndex T τ,
      (sampledStoppingTime_posInterventionIndex_eq hmono hsep hgrid).symm⟩
  · rintro ⟨N, hN, hN1, rfl⟩
    exact ⟨isStoppingTime_sampledStoppingTime hT hmono hN,
      fun ω ↦ sampledStoppingTime_mem_posGrid T (hN1 ω)⟩

/-- Unique full-grid intervention representation when `T n ω < ⊤` for all `n` and `ω`. -/
theorem existsUnique_sampledStoppingTime_of_lt_top {ℱ : Filtration ι mΩ} {T : ℕ → Ω → WithTop ι}
    (hT : ∀ n, IsStoppingTime ℱ (T n)) (hmono : ∀ n ω, T n ω ≤ T (n + 1) ω)
    (hfin : ∀ n ω, T n ω < ⊤) (hsep : ∀ n ω, T n ω < ⊤ → T n ω < T (n + 1) ω)
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime ℱ τ)
    (hgrid : ∀ ω, (∃ n : ℕ, τ ω = T n ω) ∨ τ ω = ⊤) :
    ∃! N : Ω → ℕ∞, IsStoppingTime (stoppedFiltration hT hmono) N ∧
      τ = sampledStoppingTime T N := by
  refine ⟨interventionIndex T τ, ⟨isStoppingTime_interventionIndex hT hmono hτ,
    (sampledStoppingTime_interventionIndex_eq hmono hsep hgrid).symm⟩, ?_⟩
  rintro N ⟨-, hN_eq⟩
  ext ω
  exact (sampledStoppingTime_eq_iff (fun n ↦ hfin n ω) hsep).mp <|
    (congrFun hN_eq ω).symm.trans (sampledStoppingTime_interventionIndex hmono hsep (hgrid ω)).symm

/-- Unique positive-index intervention representation when `T n ω < ⊤` for all `1 ≤ n` and `ω`. -/
theorem existsUnique_posSampledStoppingTime_of_lt_top {ℱ : Filtration ι mΩ}
    {T : ℕ → Ω → WithTop ι} (hT : ∀ n, IsStoppingTime ℱ (T n))
    (hmono : ∀ n ω, T n ω ≤ T (n + 1) ω) (hfin : ∀ n ω, 1 ≤ n → T n ω < ⊤)
    (hsep : ∀ n ω, 1 ≤ n → T n ω < ⊤ → T n ω < T (n + 1) ω) {τ : Ω → WithTop ι}
    (hτ : IsStoppingTime ℱ τ)
    (hgrid : ∀ ω, (∃ n : ℕ, 1 ≤ n ∧ τ ω = T n ω) ∨ τ ω = ⊤) :
    ∃! N : Ω → ℕ∞, IsStoppingTime (stoppedFiltration hT hmono) N ∧ (∀ ω, 1 ≤ N ω) ∧
      τ = sampledStoppingTime T N := by
  refine ⟨posInterventionIndex T τ, ⟨isStoppingTime_posInterventionIndex hT hmono hτ,
    one_le_posInterventionIndex T τ,
    (sampledStoppingTime_posInterventionIndex_eq hmono hsep hgrid).symm⟩, ?_⟩
  rintro N ⟨-, hN1, hN_eq⟩
  ext ω
  exact (sampledStoppingTime_eq_iff_of_one_le (fun n hn ↦ hfin n ω hn) hsep (hN1 ω)
    (one_le_posInterventionIndex T τ ω)).mp <|
    (congrFun hN_eq ω).symm.trans
      (sampledStoppingTime_posInterventionIndex hmono hsep (hgrid ω)).symm

end TopologicalCharacterization

/-! ### First sampled hitting time -/

section FirstSampledHittingTime

variable {Ω E : Type*}

/-- First positive-index sampled hitting time $N_{Z, A}(\omega) = \inf\{n \in \mathbb{N} : 1 \le n
\text{ and } Z_n(\omega) \in A\} \in \mathbb{N}_\infty$ of a sequence $Z : \mathbb{N} \to \Omega
\to E$ into a target set $A \subseteq E$. -/
@[expose] noncomputable def firstSampledHittingTime (Z : ℕ → Ω → E) (A : Set E) (ω : Ω) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : 1 ≤ n ∧ Z n ω ∈ A), (n : ℕ∞)

/-- Bounded-infimum evaluation of `firstSampledHittingTime`. -/
@[grind =]
theorem firstSampledHittingTime_apply (Z : ℕ → Ω → E) (A : Set E) (ω : Ω) :
    firstSampledHittingTime Z A ω = ⨅ (n : ℕ) (_ : 1 ≤ n ∧ Z n ω ∈ A), (n : ℕ∞) := rfl

/-- `firstSampledHittingTime Z A ω` is bounded below by `1` for every `ω`. -/
theorem one_le_firstSampledHittingTime (Z : ℕ → Ω → E) (A : Set E) (ω : Ω) :
    1 ≤ firstSampledHittingTime Z A ω :=
  le_iInf₂ fun _ hn ↦ by exact_mod_cast hn.1

/-- Sublevel set at `0` of `firstSampledHittingTime` is empty. -/
theorem firstSampledHittingTime_le_zero_iff (Z : ℕ → Ω → E) (A : Set E) (ω : Ω) :
    firstSampledHittingTime Z A ω ≤ 0 ↔ False := by
  refine ⟨fun hle ↦ ?_, False.elim⟩
  have h1 : (1 : ℕ∞) ≤ 0 := (one_le_firstSampledHittingTime Z A ω).trans hle
  norm_cast at h1

/-- Sublevel-set characterization of `firstSampledHittingTime`:
`firstSampledHittingTime Z A ω ≤ (n : ℕ∞)` holds if and only if some index `k` with `1 ≤ k ≤ n`
satisfies `Z k ω ∈ A`. -/
theorem firstSampledHittingTime_le_coe_iff (Z : ℕ → Ω → E) (A : Set E) (ω : Ω) (n : ℕ) :
    firstSampledHittingTime Z A ω ≤ (n : ℕ∞) ↔ ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Z k ω ∈ A := by
  rw [firstSampledHittingTime_apply, biInf_nat_le_coe_iff]
  exact ⟨fun ⟨k, hkn, hk1, hkA⟩ ↦ ⟨k, hk1, hkn, hkA⟩,
    fun ⟨k, hk1, hkn, hkA⟩ ↦ ⟨k, hkn, hk1, hkA⟩⟩

/-- `firstSampledHittingTime Z A ω = ⊤` holds if and only if `Z n ω ∉ A` for every `n ≥ 1`. -/
theorem firstSampledHittingTime_eq_top_iff (Z : ℕ → Ω → E) (A : Set E) (ω : Ω) :
    firstSampledHittingTime Z A ω = ⊤ ↔ ∀ n : ℕ, 1 ≤ n → Z n ω ∉ A := by
  rw [firstSampledHittingTime_apply, iInf₂_eq_top]
  exact ⟨fun h n hn1 hnA ↦ ENat.natCast_ne_top n (h n ⟨hn1, hnA⟩),
    fun h n ⟨hn1, hnA⟩ ↦ absurd hnA (h n hn1)⟩

/-- Attainment at a finite hitting index: if `firstSampledHittingTime Z A ω = (n : ℕ∞)`, then
`1 ≤ n` and `Z n ω ∈ A`. -/
theorem mem_of_firstSampledHittingTime_eq_coe {Z : ℕ → Ω → E} {A : Set E} {ω : Ω} {n : ℕ}
    (h : firstSampledHittingTime Z A ω = (n : ℕ∞)) : 1 ≤ n ∧ Z n ω ∈ A := by
  classical
  obtain ⟨m, hm1, hmn, hmA⟩ := (firstSampledHittingTime_le_coe_iff Z A ω n).mp h.le
  have hnm : n ≤ m := by exact_mod_cast (h ▸ iInf₂_le m ⟨hm1, hmA⟩ : (n : ℕ∞) ≤ m)
  exact (le_antisymm hnm hmn) ▸ ⟨hm1, hmA⟩

/-- Pre-hit avoidance: for every `1 ≤ k` strictly preceding `firstSampledHittingTime Z A ω`,
`Z k ω ∉ A`. -/
theorem notMem_of_lt_firstSampledHittingTime {Z : ℕ → Ω → E} {A : Set E} {ω : Ω} {k : ℕ}
    (hk : 1 ≤ k) (hlt : (k : ℕ∞) < firstSampledHittingTime Z A ω) : Z k ω ∉ A :=
  fun hkA ↦ not_le_of_gt hlt (iInf₂_le k ⟨hk, hkA⟩)

/-- Exact finite-value characterization of `firstSampledHittingTime`. -/
theorem firstSampledHittingTime_eq_coe_iff (Z : ℕ → Ω → E) (A : Set E) (ω : Ω) (n : ℕ) :
    firstSampledHittingTime Z A ω = (n : ℕ∞) ↔
      1 ≤ n ∧ Z n ω ∈ A ∧ ∀ k : ℕ, 1 ≤ k → k < n → Z k ω ∉ A := by
  refine ⟨fun heq ↦ ?_, fun ⟨hn1, hnA, hbefore⟩ ↦ ?_⟩
  · obtain ⟨hn1, hnA⟩ := mem_of_firstSampledHittingTime_eq_coe heq
    exact ⟨hn1, hnA, fun k hk1 hkn ↦
      notMem_of_lt_firstSampledHittingTime hk1 (heq ▸ by exact_mod_cast hkn)⟩
  · refine le_antisymm ((firstSampledHittingTime_le_coe_iff Z A ω n).mpr ⟨n, hn1, le_rfl, hnA⟩) ?_
    refine le_iInf₂ fun k hk ↦ ?_
    exact_mod_cast (show n ≤ k by by_contra hlt; exact hbefore k hk.1 (not_le.mp hlt) hk.2)

/-- On any discrete filtration `𝒢 : Filtration ℕ mΩ`, if `A` is measurable and `Z n` is
`𝒢 n`-measurable for every `1 ≤ n`, then `firstSampledHittingTime Z A` is a `𝒢`-stopping time. -/
theorem isStoppingTime_firstSampledHittingTime {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    {𝒢 : Filtration ℕ mΩ} {Z : ℕ → Ω → E} {A : Set E}
    (hZ : ∀ n, 1 ≤ n → Measurable[𝒢 n] (Z n)) (hA : MeasurableSet A) :
    IsStoppingTime 𝒢 (firstSampledHittingTime Z A) := fun n ↦ by
  have hset : {ω | firstSampledHittingTime Z A ω ≤ (n : ℕ∞)} = ⋃ k ∈ Icc 1 n, Z k ⁻¹' A := by
    ext ω; simp only [mem_ofPred_eq, firstSampledHittingTime_le_coe_iff, mem_iUnion, mem_Icc,
      mem_preimage]
    exact ⟨fun ⟨k, hk1, hkn, hkA⟩ ↦ ⟨k, ⟨hk1, hkn⟩, hkA⟩,
      fun ⟨k, ⟨hk1, hkn⟩, hkA⟩ ↦ ⟨k, hk1, hkn, hkA⟩⟩
  change MeasurableSet[𝒢 n] {ω | firstSampledHittingTime Z A ω ≤ (n : ℕ∞)}
  exact hset ▸ MeasurableSet.biUnion (finite_Icc 1 n).countable fun k hk ↦
    𝒢.mono hk.2 _ (hZ k hk.1 hA)

/-- Corollary: if `Z n` is measurable with respect to `stoppedFiltration hT hmono n` for every
`1 ≤ n` and `A` is measurable, then `sampledStoppingTime T (firstSampledHittingTime Z A)` is an
`ℱ`-stopping time (requiring no topology on `ι`). -/
theorem isStoppingTime_sampledStoppingTime_firstSampledHittingTime {ι : Type*} [LinearOrder ι]
    {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {ℱ : Filtration ι mΩ} {T : ℕ → Ω → WithTop ι}
    (hT : ∀ n, IsStoppingTime ℱ (T n)) (hmono : ∀ n ω, T n ω ≤ T (n + 1) ω)
    {Z : ℕ → Ω → E} {A : Set E}
    (hZ : ∀ n, 1 ≤ n → Measurable[stoppedFiltration hT hmono n] (Z n)) (hA : MeasurableSet A) :
    IsStoppingTime ℱ (sampledStoppingTime T (firstSampledHittingTime Z A)) :=
  isStoppingTime_sampledStoppingTime hT hmono (isStoppingTime_firstSampledHittingTime hZ hA)

/-- `sampledStoppingTime T (firstSampledHittingTime Z A)` takes values in the positive-index sample
grid `{T n ω | 1 ≤ n} ∪ {⊤}` for every `ω : Ω`. -/
theorem sampledStoppingTime_firstSampledHittingTime_mem_posGrid {ι : Type*}
    (T : ℕ → Ω → WithTop ι) (Z : ℕ → Ω → E) (A : Set E) (ω : Ω) :
    (∃ n : ℕ, 1 ≤ n ∧ sampledStoppingTime T (firstSampledHittingTime Z A) ω = T n ω) ∨
      sampledStoppingTime T (firstSampledHittingTime Z A) ω = ⊤ :=
  sampledStoppingTime_mem_posGrid T (one_le_firstSampledHittingTime Z A ω)

end FirstSampledHittingTime

/-! ### Non-vacuity and sharpness separations on `(Bool, ℝ≥0)` -/

section Witnesses

private noncomputable def stepBoolFiltration : Filtration ℝ≥0 (⊤ : MeasurableSpace Bool) where
  seq t := if (1 : ℝ≥0) ≤ t then ⊤ else ⊥
  mono' s t hst := by
    dsimp only; split_ifs with h1s h1t h1t
    · exact le_rfl
    · exact absurd (h1s.trans hst) h1t
    · exact bot_le
    · exact le_rfl
  le' _ := le_top

private lemma stepBoolFiltration_zero : stepBoolFiltration 0 = ⊥ := by
  change (if (1 : ℝ≥0) ≤ 0 then (⊤ : MeasurableSpace Bool) else ⊥) = ⊥
  simp

private lemma stepBoolFiltration_of_one_le {t : ℝ≥0} (ht : 1 ≤ t) : stepBoolFiltration t = ⊤ := by
  change (if (1 : ℝ≥0) ≤ t then (⊤ : MeasurableSpace Bool) else ⊥) = ⊤
  simp [ht]

private lemma not_measurableSet_bot_singleton_true :
    ¬ MeasurableSet[(⊥ : MeasurableSpace Bool)] ({true} : Set Bool) := by
  intro h
  rcases MeasurableSpace.measurableSet_bot_iff.mp h with hemp | huniv
  · exact singleton_ne_empty true hemp
  · have hfalse : false ∈ ({true} : Set Bool) := huniv ▸ mem_univ false
    simp at hfalse

private def natGridStoppingTimes (n : ℕ) : Bool → WithTop ℝ≥0 :=
  fun _ ↦ ((n : ℝ≥0) : WithTop ℝ≥0)

private lemma isStoppingTime_natGridStoppingTimes (n : ℕ) :
    IsStoppingTime stepBoolFiltration (natGridStoppingTimes n) :=
  isStoppingTime_const stepBoolFiltration (n : ℝ≥0)

private lemma natGridStoppingTimes_mono (n : ℕ) (b : Bool) :
    natGridStoppingTimes n b ≤ natGridStoppingTimes (n + 1) b := by
  change ((n : ℝ≥0) : WithTop ℝ≥0) ≤ (((n + 1 : ℕ) : ℝ≥0) : WithTop ℝ≥0)
  exact_mod_cast Nat.le_succ n

private lemma natGridStoppingTimes_lt_succ (n : ℕ) (b : Bool) :
    natGridStoppingTimes n b < natGridStoppingTimes (n + 1) b := by
  change ((n : ℝ≥0) : WithTop ℝ≥0) < (((n + 1 : ℕ) : ℝ≥0) : WithTop ℝ≥0)
  exact_mod_cast Nat.lt_succ_self n

private theorem exists_admissible_posSampledStoppingTime_witness :
    ∃ (ℱ : Filtration ℝ≥0 (⊤ : MeasurableSpace Bool)) (T : ℕ → Bool → WithTop ℝ≥0)
      (hT : ∀ n, IsStoppingTime ℱ (T n)) (hmono : ∀ n b, T n b ≤ T (n + 1) b)
      (Z : ℕ → Bool → ℝ) (A : Set ℝ),
      ℱ 0 ≠ ℱ 1 ∧ (∀ n, 1 ≤ n → Measurable[stoppedFiltration hT hmono n] (Z n)) ∧
      MeasurableSet A ∧
      let τ := sampledStoppingTime T (firstSampledHittingTime Z A)
      IsStoppingTime ℱ τ ∧ (∀ b, (∃ n : ℕ, 1 ≤ n ∧ τ b = T n b) ∨ τ b = ⊤) ∧
      τ true = T 1 true ∧ τ false = ⊤ ∧ τ true ≠ τ false ∧
      posInterventionIndex T τ = firstSampledHittingTime Z A := by
  let Z : ℕ → Bool → ℝ := fun n b ↦ if b then (n : ℝ) else 0
  let A : Set ℝ := Ici (1 : ℝ)
  have hF01 : stepBoolFiltration 0 ≠ stepBoolFiltration 1 := fun heq ↦ by
    have htrue : MeasurableSet[stepBoolFiltration 1] ({true} : Set Bool) := by
      rw [stepBoolFiltration_of_one_le le_rfl]; trivial
    rw [← heq, stepBoolFiltration_zero] at htrue
    exact not_measurableSet_bot_singleton_true htrue
  have hZ : ∀ n, 1 ≤ n → Measurable[stoppedFiltration isStoppingTime_natGridStoppingTimes
      natGridStoppingTimes_mono n] (Z n) := fun n hn1 ↦ by
    have htop : stoppedFiltration isStoppingTime_natGridStoppingTimes
        natGridStoppingTimes_mono n = ⊤ := by
      rw [stoppedFiltration_apply]
      exact (IsStoppingTime.measurableSpace_const stepBoolFiltration (n : ℝ≥0)).trans
        (stepBoolFiltration_of_one_le (by exact_mod_cast hn1))
    rw [htop]; exact fun _ _ ↦ trivial
  have hhit_true : firstSampledHittingTime Z A true = 1 :=
    (firstSampledHittingTime_eq_coe_iff Z A true 1).mpr ⟨le_rfl, by simp [Z, A], by omega⟩
  have hhit_false : firstSampledHittingTime Z A false = ⊤ :=
    (firstSampledHittingTime_eq_top_iff Z A false).mpr fun n _ ↦ by simp [Z, A]
  refine ⟨stepBoolFiltration, natGridStoppingTimes, isStoppingTime_natGridStoppingTimes,
    natGridStoppingTimes_mono, Z, A, hF01, hZ, measurableSet_Ici, ?_⟩
  dsimp only
  have hτ_true := sampledStoppingTime_of_eq_coe natGridStoppingTimes hhit_true
  have hτ_false := sampledStoppingTime_of_eq_top natGridStoppingTimes hhit_false
  refine ⟨isStoppingTime_sampledStoppingTime_firstSampledHittingTime
    isStoppingTime_natGridStoppingTimes natGridStoppingTimes_mono hZ measurableSet_Ici,
    sampledStoppingTime_firstSampledHittingTime_mem_posGrid natGridStoppingTimes Z A,
    hτ_true, hτ_false, hτ_true.trans_ne (WithTop.coe_ne_top.trans_eq hτ_false.symm), ?_⟩
  ext b
  exact posInterventionIndex_sampledStoppingTime natGridStoppingTimes_mono
    (fun k b' _ _ ↦ natGridStoppingTimes_lt_succ k b') (one_le_firstSampledHittingTime Z A b)
    (fun n _ ↦ WithTop.coe_lt_top (n : ℝ≥0))

/-- Off-grid separation: there exists a genuine `ℱ`-stopping time on `(Bool, ℝ≥0)` taking the
value `1 / 2` outside the sample grid `T`, hence admitting no `sampledStoppingTime`
representation. -/
theorem exists_offGrid_isStoppingTime_not_sampledStoppingTime :
    ∃ (ℱ : Filtration ℝ≥0 (⊤ : MeasurableSpace Bool)) (T : ℕ → Bool → WithTop ℝ≥0)
      (hT : ∀ n, IsStoppingTime ℱ (T n)) (hmono : ∀ n b, T n b ≤ T (n + 1) b)
      (τ : Bool → WithTop ℝ≥0),
      IsStoppingTime ℱ τ ∧
      ¬ (∃ N : Bool → ℕ∞, IsStoppingTime (stoppedFiltration hT hmono) N ∧
        τ = sampledStoppingTime T N) := by
  refine ⟨stepBoolFiltration, natGridStoppingTimes, isStoppingTime_natGridStoppingTimes,
    natGridStoppingTimes_mono, fun _ ↦ ((1 / 2 : ℝ≥0) : WithTop ℝ≥0),
    isStoppingTime_const stepBoolFiltration (1 / 2 : ℝ≥0), fun ⟨N, hN, h_eq⟩ ↦ ?_⟩
  rcases ((isStoppingTime_and_mem_grid_iff isStoppingTime_natGridStoppingTimes
    natGridStoppingTimes_mono (fun n b _ ↦ natGridStoppingTimes_lt_succ n b) _).mpr
    ⟨N, hN, h_eq⟩).2 true with ⟨n, hn⟩ | htop
  · dsimp only [natGridStoppingTimes] at hn
    have hreal : ((1 / 2 : ℝ≥0) : ℝ) = ((n : ℝ≥0) : ℝ) :=
      congrArg NNReal.toReal (WithTop.coe_inj.mp hn)
    push_cast at hreal
    rcases n with _ | m
    · norm_num at hreal
    · linarith [show (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_pos m]
  · exact WithTop.coe_ne_top htop

/-- Positive-index (`n = 0` exclusion) sharpness: stopping at `T 0` yields an unconstrained
sampled stopping time (`N = 0`) that fails the positive-index constrained representation
(`1 ≤ N`). -/
theorem exists_zeroIndex_sampledStoppingTime_not_posSampledStoppingTime :
    ∃ (ℱ : Filtration ℝ≥0 (⊤ : MeasurableSpace Bool)) (T : ℕ → Bool → WithTop ℝ≥0)
      (hT : ∀ n, IsStoppingTime ℱ (T n)) (hmono : ∀ n b, T n b ≤ T (n + 1) b)
      (τ : Bool → WithTop ℝ≥0),
      (∃ N : Bool → ℕ∞, IsStoppingTime (stoppedFiltration hT hmono) N ∧
        τ = sampledStoppingTime T N) ∧
      ¬ (∃ N : Bool → ℕ∞, IsStoppingTime (stoppedFiltration hT hmono) N ∧
        (∀ b, 1 ≤ N b) ∧ τ = sampledStoppingTime T N) := by
  refine ⟨stepBoolFiltration, natGridStoppingTimes, isStoppingTime_natGridStoppingTimes,
    natGridStoppingTimes_mono, natGridStoppingTimes 0,
    ⟨0, isStoppingTime_const _ (0 : ℕ), rfl⟩, fun ⟨N, hN, hN1, h_eq⟩ ↦ ?_⟩
  rcases ((isStoppingTime_and_mem_posGrid_iff isStoppingTime_natGridStoppingTimes
    natGridStoppingTimes_mono (fun n b _ _ ↦ natGridStoppingTimes_lt_succ n b) _).mpr
    ⟨N, hN, hN1, h_eq⟩).2 true with ⟨n, hn1, hn⟩ | htop
  · dsimp only [natGridStoppingTimes] at hn
    have h0n : 0 = n := by exact_mod_cast WithTop.coe_inj.mp hn
    omega
  · exact WithTop.coe_ne_top htop

/-- Adaptivity sharpness: there exists a random time `τ` on `(Bool, ℝ≥0)` taking values strictly in
the sample grid `{T n b | n : ℕ}` that fails `IsStoppingTime ℱ` and hence admits no
`stoppedFiltration`-adapted index representation. -/
theorem exists_mem_grid_not_isStoppingTime :
    ∃ (ℱ : Filtration ℝ≥0 (⊤ : MeasurableSpace Bool)) (T : ℕ → Bool → WithTop ℝ≥0)
      (hT : ∀ n, IsStoppingTime ℱ (T n)) (hmono : ∀ n b, T n b ≤ T (n + 1) b)
      (τ : Bool → WithTop ℝ≥0),
      (∀ b, ∃ n : ℕ, τ b = T n b) ∧ ¬ IsStoppingTime ℱ τ ∧
      ¬ (∃ N : Bool → ℕ∞, IsStoppingTime (stoppedFiltration hT hmono) N ∧
        τ = sampledStoppingTime T N) := by
  let τ : Bool → WithTop ℝ≥0 := fun b ↦
    if b then natGridStoppingTimes 0 b else natGridStoppingTimes 1 b
  have hnot_st : ¬ IsStoppingTime stepBoolFiltration τ := fun hτ ↦ by
    have h0 : MeasurableSet[stepBoolFiltration 0] {b : Bool | τ b ≤ (0 : ℝ≥0)} := hτ 0
    have hset : {b : Bool | τ b ≤ (0 : ℝ≥0)} = {true} := by
      ext b; cases b <;> simp [τ, natGridStoppingTimes]
    rw [hset, stepBoolFiltration_zero] at h0
    exact not_measurableSet_bot_singleton_true h0
  refine ⟨stepBoolFiltration, natGridStoppingTimes, isStoppingTime_natGridStoppingTimes,
    natGridStoppingTimes_mono, τ, fun b ↦ by cases b; exacts [⟨1, rfl⟩, ⟨0, rfl⟩], hnot_st,
    fun ⟨N, hN, h_eq⟩ ↦ hnot_st (h_eq ▸ isStoppingTime_sampledStoppingTime
      isStoppingTime_natGridStoppingTimes natGridStoppingTimes_mono hN)⟩

end Witnesses

end ProbabilityTheory

end PaperLib

end
