/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.CommunicationComplexity.RandomizedNOF
public import PaperLib.Computability.CommunicationComplexity.BooleanFourier
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiparty NOF Discrepancy and Protocol Partition Lower Bounds

This module develops multiparty Number-on-the-Forehead (NOF) cylinder-intersection discrepancy and
monochromatic / biased partition lower bounds for deterministic and bounded-error public-coin
randomized NOF protocols on top of `PaperLib.Computability.CommunicationComplexity.NumberOnForehead`
and `PaperLib.Computability.CommunicationComplexity.RandomizedNOF`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Cylinder-intersection structure and partitions**:
   `isCylinder_iff_update`, `isCylinderIntersection_singleton` (for `k ≥ 2`),
   `isCylinderIntersection_iff_exists_indicators`, and
   `NOFProtocol.monochromatic_cylinderIntersection_partition` (partitioning into `2 ^ c`
   pairwise-disjoint cylinder intersections).
2. **NOF discrepancy and randomized lower bound**:
   `nofDistError`, `cylinderDiscrepancy`, `nofDiscrepancy`, `boolNofDiscrepancy`, Yao averaging
   (`PublicCoinNOFProtocol.exists_protocol_nofDistError_le`), and the discrepancy lower bound
   `logb 2 ((1 - 2 * ε) / boolNofDiscrepancy μ f) ≤ randomizedNOFComplexityWith f ε`.

## Main definitions

- `PaperLib.CommunicationComplexity.nofDistError`: distributional error of a deterministic NOF
  protocol under `μ : PMF (∀ j, X j)`.
- `PaperLib.CommunicationComplexity.cylinderDiscrepancy`,
  `PaperLib.CommunicationComplexity.nofDiscrepancy`,
  `PaperLib.CommunicationComplexity.boolNofDiscrepancy`: real-valued and Boolean NOF discrepancy
  over cylinder intersections.

## Main results

- `PaperLib.CommunicationComplexity.NOFProtocol.monochromatic_cylinderIntersection_partition`:
  every $c$-bit deterministic NOF protocol partitions the input space into $2^c$ monochromatic
  cylinder intersections.
- `PaperLib.CommunicationComplexity.NOFProtocol.one_sub_two_mul_nofDistError_le`,
  `PaperLib.CommunicationComplexity.PublicCoinNOFProtocol.exists_protocol_nofDistError_le`,
  `PaperLib.CommunicationComplexity.logb_discrepancy_le_randomizedNOFComplexityWith`,
  `PaperLib.CommunicationComplexity.logb_discrepancy_le_nofComplexity`:
  biased partition bounds and the discrepancy lower bound
  $R^{\mathrm{pub}}_{k,\varepsilon}(f) \ge \log_2((1 - 2\varepsilon) / \mathrm{disc}_\mu(f))$.

## References

- L. Babai, N. Nisan, and M. Szegedy, *Multiparty protocols, pseudorandom generators for
  Logspace, and time-space trade-offs*, J. Comput. System Sci. **45** (1992), no. 2, 204–232,
  `doi:10.1016/0022-0000(92)90047-M`, `Zbl 0769.68040`.
- E. Kushilevitz and N. Nisan, *Communication Complexity*, Cambridge University Press, 1997,
  `ISBN 0-521-56067-5`, `Zbl 0869.68048`.
- S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Springer, 2012,
  `ISBN 978-3-642-24507-7`, `Zbl 1235.94005`.
- A. Rao and A. Yehudayoff, *Communication Complexity: and Applications*, Cambridge University
  Press, 2020, `ISBN 978-1-108-49798-5`, `Zbl 1436.68005`.

## Tags

communication complexity, number-on-the-forehead, cylinder intersection, discrepancy
-/

public section

open CommunicationComplexity Finset Function
open scoped BigOperators

namespace PaperLib.CommunicationComplexity

/-! ### Cylinders, Cylinder Intersections, and Deterministic NOF Partitions -/

section CylinderStructure

variable {k : ℕ} {X : Fin k → Type*}

/-- Characterization of `IsCylinder i C` by coordinate-`i` updates. -/
theorem isCylinder_iff_update {i : Fin k} {C : Set (∀ j : Fin k, X j)} :
    IsCylinder i C ↔
      ∀ (x : ∀ j : Fin k, X j) (a : X i), Function.update x i a ∈ C ↔ x ∈ C := by
  constructor
  · intro hC x a
    constructor
    · intro ha
      refine hC (fun j hj ↦ ?_) ha
      exact Function.update_of_ne hj a x
    · intro hx
      refine hC (fun j hj ↦ ?_) hx
      exact (Function.update_of_ne hj a x).symm
  · intro h x y hxy hx
    have hy : y = Function.update x i (y i) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · rw [Function.update_of_ne hj, hxy j hj]
    rw [hy]
    exact (h x (y i)).mpr hx

/-- For `k ≥ 2`, every singleton `{x₀}` in `∀ j : Fin k, X j` is a cylinder intersection. -/
theorem isCylinderIntersection_singleton (hk : 2 ≤ k) (x₀ : ∀ j : Fin k, X j) :
    IsCylinderIntersection ({x₀} : Set (∀ j : Fin k, X j)) := by
  refine ⟨fun i ↦ {x | ∀ j : Fin k, j ≠ i → x j = x₀ j}, fun i x y hxy hx j hj ↦ ?_, ?_⟩
  · rw [← hxy j hj]; exact hx j hj
  · refine Set.ext fun x ↦ ?_
    simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro rfl i j _; rfl
    · intro h
      funext j
      have hex : ∃ i : Fin k, j ≠ i := by
        by_cases hj0 : j.1 = 0
        · exact ⟨⟨1, hk⟩, fun heq ↦ by simpa [hj0] using congrArg Fin.val heq⟩
        · exact ⟨⟨0, by omega⟩, fun heq ↦ hj0 (by simpa using congrArg Fin.val heq)⟩
      rcases hex with ⟨i, hi⟩
      exact h i j hi

/-- Characterization of `IsCylinderIntersection R` via playerwise `{0, 1}`-valued indicators
`g : Fin k → (∀ j, X j) → ℝ`, each independent of its own coordinate. -/
theorem isCylinderIntersection_iff_exists_indicators {R : Set (∀ j : Fin k, X j)} :
    IsCylinderIntersection R ↔
      ∃ g : Fin k → (∀ j : Fin k, X j) → ℝ,
        (∀ i x (e : X i), g i (Function.update x i e) = g i x) ∧
        (∀ i x, g i x = 0 ∨ g i x = 1) ∧
        ∀ x, x ∈ R ↔ ∏ i : Fin k, g i x = 1 := by
  classical
  constructor
  · rintro ⟨C, hC, rfl⟩
    refine ⟨fun i x ↦ if x ∈ C i then 1 else 0, fun i x e ↦ ?_, fun i x ↦ ?_, fun x ↦ ?_⟩
    · simp only [(isCylinder_iff_update.mp (hC i)) x e]
    · by_cases hx : x ∈ C i <;> simp [hx]
    · simp only [Set.mem_iInter]
      constructor
      · intro hx
        exact Finset.prod_eq_one fun i _ ↦ by simp [hx i]
      · intro hprod i
        by_contra hni
        have hzero : (∏ j : Fin k, if x ∈ C j then (1 : ℝ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hni])
        linarith
  · rintro ⟨g, hg_upd, hg01, hR⟩
    refine ⟨fun i ↦ {x | g i x = 1}, fun i ↦ isCylinder_iff_update.mpr fun x a ↦ ?_, ?_⟩
    · simp [hg_upd i x a]
    · ext x
      rw [hR x, Set.mem_iInter]
      constructor
      · intro h i
        by_contra hne
        have h0 : g i x = 0 := (hg01 i x).resolve_right hne
        have hprod0 : (∏ j : Fin k, g j x) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) h0
        linarith
      · intro h
        exact Finset.prod_eq_one fun i _ ↦ h i

/-- Every $c$-bit deterministic NOF protocol computing `f` partitions the input space into
`2 ^ c` (`Fin c → Bool`) pairwise disjoint `f`-monochromatic cylinder intersections. -/
theorem NOFProtocol.monochromatic_cylinderIntersection_partition {c : ℕ} {Z : Type*}
    (P : NOFProtocol X Z c) {f : (∀ j : Fin k, X j) → Z} (hP : P.Computes f) :
    Fintype.card (Fin c → Bool) = 2 ^ c ∧
      (∀ τ : Fin c → Bool, IsCylinderIntersection (P.transcriptFiber τ)) ∧
      (∀ τ : Fin c → Bool, ∀ ⦃x y : ∀ j : Fin k, X j⦄,
        x ∈ P.transcriptFiber τ → y ∈ P.transcriptFiber τ → f x = f y) ∧
      Pairwise (fun τ₁ τ₂ : Fin c → Bool ↦
        Disjoint (P.transcriptFiber τ₁) (P.transcriptFiber τ₂)) ∧
      (⋃ τ : Fin c → Bool, P.transcriptFiber τ) = Set.univ := by
  refine ⟨by simp, P.isCylinderIntersection_transcriptFiber,
    P.isMonochromatic_transcriptFiber hP, P.pairwise_disjoint_transcriptFiber,
    P.iUnion_transcriptFiber⟩

private lemma sum_testBit_two_pow : ∀ {b m : ℕ}, m < 2 ^ b → ∀ {τ : Fin b → Bool},
    (∀ t : Fin b, τ t = m.testBit t.1) →
    (∑ t : Fin b, if τ t then 2 ^ t.1 else 0) = m
  | 0, m, hm, _, _ => by
    simp only [Nat.pow_zero, Nat.lt_one_iff] at hm
    simp [hm]
  | b + 1, m, hm, τ, hτ => by
    have hm2 : m / 2 < 2 ^ b := by
      rw [Nat.pow_succ, Nat.mul_comm] at hm
      exact Nat.div_lt_of_lt_mul hm
    have ih := sum_testBit_two_pow hm2 (τ := fun i : Fin b ↦ τ i.succ) fun i ↦ by
      rw [hτ i.succ, Fin.val_succ, Nat.testBit_succ]
    rw [Fin.sum_univ_succ]
    have htail :
        (∑ i : Fin b, if τ i.succ then 2 ^ i.succ.1 else 0) =
          2 * ∑ i : Fin b, if τ i.succ then 2 ^ i.1 else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.val_succ, Nat.pow_succ, Nat.mul_comm]
      split_ifs <;> rfl
    rw [htail, ih, hτ 0, Fin.val_zero, Nat.testBit_zero, Nat.pow_zero]
    rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

/-- For `2 ≤ k` and finite input domains, every function `f : (∀ j : Fin k, X j) → Z` with
nonempty codomain admits a finite-bit deterministic NOF protocol. -/
theorem exists_hasNOFComplexity_of_two_le (hk : 2 ≤ k) [∀ j : Fin k, Finite (X j)]
    {Z : Type*} [Nonempty Z] (f : (∀ j : Fin k, X j) → Z) :
    ∃ c : ℕ, HasNOFComplexity f c := by
  classical
  have : ∀ j : Fin k, Fintype (X j) := fun j ↦ Fintype.ofFinite (X j)
  let p₀ : Fin k := ⟨0, by omega⟩
  let p₁ : Fin k := ⟨1, hk⟩
  have hp01 : p₀ ≠ p₁ := Fin.ne_of_val_ne (by simp [p₀, p₁])
  let c₀ := Nat.clog 2 (Fintype.card (X p₀))
  let Y₁ := ∀ j : Fin k, j ≠ p₀ → X j
  let c₁ := Nat.clog 2 (Fintype.card Y₁)
  let P : NOFProtocol X Z (c₀ + c₁) :=
    { speaker := fun t _ ↦ if t.1 < c₀ then p₁ else p₀
      sendBit := fun t i others _ ↦
        if _ : t.1 < c₀ then
          if hi : i = p₁ then
            (Fintype.equivFin (X p₀) (others p₀ (hi ▸ hp01))).1.testBit t.1
          else false
        else
          if hi : i = p₀ then
            (Fintype.equivFin Y₁ (fun j hj ↦ others j (hi ▸ hj))).1.testBit (t.1 - c₀)
          else false
      out := fun τ ↦
        let m₀ := ∑ i : Fin c₀, if τ ⟨i.1, Nat.lt_add_right c₁ i.2⟩ then 2 ^ i.1 else 0
        let m₁ := ∑ j : Fin c₁, if τ ⟨c₀ + j.1, Nat.add_lt_add_left j.2 c₀⟩ then 2 ^ j.1 else 0
        if hm₀ : m₀ < Fintype.card (X p₀) then
          if hm₁ : m₁ < Fintype.card Y₁ then
            let x₀ := (Fintype.equivFin (X p₀)).symm ⟨m₀, hm₀⟩
            let y₁ := (Fintype.equivFin Y₁).symm ⟨m₁, hm₁⟩
            f (fun j ↦ if hj : j = p₀ then hj ▸ x₀ else y₁ j hj)
          else Classical.arbitrary Z
        else Classical.arbitrary Z }
  have hpart : ∀ (x : ∀ j : Fin k, X j) (m : ℕ) (hm : m ≤ c₀ + c₁) (i : Fin m),
      P.partialTranscript x m hm i =
        if i.1 < c₀ then (Fintype.equivFin (X p₀) (x p₀)).1.testBit i.1
        else (Fintype.equivFin Y₁ (fun j _ ↦ x j)).1.testBit (i.1 - c₀) := by
    intro x m
    induction m with
    | zero => intro _ i; exact Fin.elim0 i
    | succ m ih =>
      intro hm i
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp i.2) with hi | heq
      · rw [P.partialTranscript_succ_lt x m hm hi]
        exact ih (Nat.le_of_succ_le hm) ⟨i.1, hi⟩
      · have him : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext heq
        subst him
        rw [P.partialTranscript_succ_self, P.stepBit_eq]
        by_cases hmc : m < c₀
        · simp [P, hmc]
        · simp [P, hmc]
  refine ⟨c₀ + c₁, P, fun x ↦ ?_⟩
  have hm₀_lt : (Fintype.equivFin (X p₀) (x p₀)).1 < 2 ^ c₀ :=
    lt_of_lt_of_le (Fintype.equivFin (X p₀) (x p₀)).2
      (Nat.le_pow_clog Nat.one_lt_two _)
  have hm₁_lt : (Fintype.equivFin Y₁ (fun j _ ↦ x j)).1 < 2 ^ c₁ :=
    lt_of_lt_of_le (Fintype.equivFin Y₁ (fun j _ ↦ x j)).2
      (Nat.le_pow_clog Nat.one_lt_two _)
  have h0 : (∑ i : Fin c₀,
      if P.transcript x ⟨i.1, Nat.lt_add_right c₁ i.2⟩ then 2 ^ i.1 else 0) =
      (Fintype.equivFin (X p₀) (x p₀)).1 := by
    refine sum_testBit_two_pow hm₀_lt fun i ↦ ?_
    rw [P.transcript_eq, hpart x (c₀ + c₁) le_rfl ⟨i.1, Nat.lt_add_right c₁ i.2⟩]
    simp [i.2]
  have h1 : (∑ j : Fin c₁,
      if P.transcript x ⟨c₀ + j.1, Nat.add_lt_add_left j.2 c₀⟩ then 2 ^ j.1 else 0) =
      (Fintype.equivFin Y₁ (fun j _ ↦ x j)).1 := by
    refine sum_testBit_two_pow hm₁_lt fun j ↦ ?_
    rw [P.transcript_eq, hpart x (c₀ + c₁) le_rfl ⟨c₀ + j.1, Nat.add_lt_add_left j.2 c₀⟩]
    have hge : ¬ c₀ + j.1 < c₀ := by omega
    simp [hge]
  have hout : P.run x =
      let m₀ := ∑ i : Fin c₀,
        if P.transcript x ⟨i.1, Nat.lt_add_right c₁ i.2⟩ then 2 ^ i.1 else 0
      let m₁ := ∑ j : Fin c₁,
        if P.transcript x ⟨c₀ + j.1, Nat.add_lt_add_left j.2 c₀⟩ then 2 ^ j.1 else 0
      if hm₀ : m₀ < Fintype.card (X p₀) then
        if hm₁ : m₁ < Fintype.card Y₁ then
          let x₀ := (Fintype.equivFin (X p₀)).symm ⟨m₀, hm₀⟩
          let y₁ := (Fintype.equivFin Y₁).symm ⟨m₁, hm₁⟩
          f (fun j ↦ if hj : j = p₀ then hj ▸ x₀ else y₁ j hj)
        else Classical.arbitrary Z
      else Classical.arbitrary Z := rfl
  rw [hout]
  simp only [h0, h1, (Fintype.equivFin (X p₀) (x p₀)).2,
    (Fintype.equivFin Y₁ (fun j _ ↦ x j)).2, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
  congr 1
  funext j
  by_cases hj : j = p₀
  · subst hj; simp
  · simp [hj]

/-- For `2 ≤ k`, `0 ≤ ε`, and finite input domains, every function `f : (∀ j : Fin k, X j) → Z`
with `[DecidableEq Z]` and `[Nonempty Z]` admits a finite-bit `ε`-error randomized NOF
protocol. -/
theorem exists_hasRandomizedNOFComplexityWith_of_two_le (hk : 2 ≤ k)
    [∀ j : Fin k, Finite (X j)] {Z : Type*} [DecidableEq Z] [Nonempty Z]
    (f : (∀ j : Fin k, X j) → Z) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ c : ℕ, HasRandomizedNOFComplexityWith f ε c :=
  let ⟨c, hc⟩ := exists_hasNOFComplexity_of_two_le hk f
  ⟨c, hasRandomizedNOFComplexityWith_of_hasNOFComplexity hc hε⟩

end CylinderStructure

/-! ### NOF Discrepancy, Protocol Bias Bounds, and Randomized Lower Bound -/

section DiscrepancyAndLowerBounds

variable {k c m : ℕ} {X : Fin k → Type*}

private lemma pmf_sum_toReal_eq_one {α : Type*} [Fintype α] (μ : PMF α) :
    ∑ x : α, (μ x).toReal = 1 := by
  have hsum : ∑ x : α, μ x = 1 := by
    simpa [tsum_fintype] using μ.tsum_coe
  have hreal : (∑ x : α, μ x).toReal = 1 := by rw [hsum]; simp
  rwa [ENNReal.toReal_sum (fun x _ ↦ μ.apply_ne_top x)] at hreal

/-- Distributional error of a deterministic NOF protocol `P` relative to `f` under a probability
distribution `μ : PMF (∀ j, X j)`. -/
noncomputable def nofDistError [Fintype (∀ j : Fin k, X j)] {Z : Type*} [DecidableEq Z]
    (μ : PMF (∀ j : Fin k, X j)) (P : NOFProtocol X Z c) (f : (∀ j : Fin k, X j) → Z) : ℝ :=
  ∑ x : ∀ j : Fin k, X j, if P.run x = f x then 0 else (μ x).toReal

/-- Definitional unfolding of `nofDistError`. -/
lemma nofDistError_def [Fintype (∀ j : Fin k, X j)] {Z : Type*} [DecidableEq Z]
    (μ : PMF (∀ j : Fin k, X j)) (P : NOFProtocol X Z c) (f : (∀ j : Fin k, X j) → Z) :
    nofDistError μ P f =
      ∑ x : ∀ j : Fin k, X j, if P.run x = f x then 0 else (μ x).toReal := by
  unfold nofDistError; rfl

/-- `nofDistError` is always nonnegative. -/
theorem nofDistError_nonneg [Fintype (∀ j : Fin k, X j)] {Z : Type*} [DecidableEq Z]
    (μ : PMF (∀ j : Fin k, X j)) (P : NOFProtocol X Z c) (f : (∀ j : Fin k, X j) → Z) :
    0 ≤ nofDistError μ P f := by
  refine Finset.sum_nonneg fun x _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact ENNReal.toReal_nonneg

/-- `nofDistError` is always at most `1`. -/
theorem nofDistError_le_one [Fintype (∀ j : Fin k, X j)] {Z : Type*} [DecidableEq Z]
    (μ : PMF (∀ j : Fin k, X j)) (P : NOFProtocol X Z c) (f : (∀ j : Fin k, X j) → Z) :
    nofDistError μ P f ≤ 1 := by
  calc nofDistError μ P f
      ≤ ∑ x : ∀ j : Fin k, X j, (μ x).toReal := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        split_ifs
        · exact ENNReal.toReal_nonneg
        · exact le_rfl
    _ = 1 := pmf_sum_toReal_eq_one μ

/-- A deterministic protocol computing `f` everywhere has zero distributional error under every
distribution `μ`. -/
theorem nofDistError_eq_zero_of_computes [Fintype (∀ j : Fin k, X j)]
    {Z : Type*} [DecidableEq Z] (μ : PMF (∀ j : Fin k, X j)) {P : NOFProtocol X Z c}
    {f : (∀ j : Fin k, X j) → Z} (hP : P.Computes f) :
    nofDistError μ P f = 0 := by
  rw [nofDistError_def]
  simp only [hP _, ↓reduceIte, Finset.sum_const_zero]

/-- Cylinder discrepancy `|∑_{x ∈ R} μ(x) f(x)|` of a real-valued function `f` on a subset
`R ⊆ ∀ j, X j` under `μ`. -/
noncomputable def cylinderDiscrepancy [Fintype (∀ j : Fin k, X j)]
    (μ : PMF (∀ j : Fin k, X j)) (f : (∀ j : Fin k, X j) → ℝ)
    (R : Set (∀ j : Fin k, X j)) : ℝ :=
  |∑ x : ∀ j : Fin k, X j, R.indicator (fun y ↦ (μ y).toReal * f y) x|

/-- Definitional unfolding of `cylinderDiscrepancy`. -/
lemma cylinderDiscrepancy_def [Fintype (∀ j : Fin k, X j)]
    (μ : PMF (∀ j : Fin k, X j)) (f : (∀ j : Fin k, X j) → ℝ)
    (R : Set (∀ j : Fin k, X j)) :
    cylinderDiscrepancy μ f R =
      |∑ x : ∀ j : Fin k, X j, R.indicator (fun y ↦ (μ y).toReal * f y) x| := by
  unfold cylinderDiscrepancy; rfl

/-- `cylinderDiscrepancy` is always nonnegative. -/
theorem cylinderDiscrepancy_nonneg [Fintype (∀ j : Fin k, X j)]
    (μ : PMF (∀ j : Fin k, X j)) (f : (∀ j : Fin k, X j) → ℝ)
    (R : Set (∀ j : Fin k, X j)) : 0 ≤ cylinderDiscrepancy μ f R := abs_nonneg _

/-- `cylinderDiscrepancy` on the empty set is `0`. -/
@[simp, grind =] theorem cylinderDiscrepancy_empty [Fintype (∀ j : Fin k, X j)]
    (μ : PMF (∀ j : Fin k, X j)) (f : (∀ j : Fin k, X j) → ℝ) :
    cylinderDiscrepancy μ f ∅ = 0 := by
  simp [cylinderDiscrepancy_def]

/-- `cylinderDiscrepancy` on a singleton `{x₀}` equals `(μ x₀).toReal * |f x₀|`. -/
@[simp, grind =] theorem cylinderDiscrepancy_singleton [Fintype (∀ j : Fin k, X j)]
    (μ : PMF (∀ j : Fin k, X j)) (f : (∀ j : Fin k, X j) → ℝ) (x₀ : ∀ j : Fin k, X j) :
    cylinderDiscrepancy μ f {x₀} = (μ x₀).toReal * |f x₀| := by
  rw [cylinderDiscrepancy_def, Finset.sum_eq_single x₀]
  · simp [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  · intro x _ hx
    simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hx)]
  · simp

/-- If `∀ x, |f x| ≤ 1`, then `cylinderDiscrepancy μ f R ≤ 1`. -/
theorem cylinderDiscrepancy_le_one [Fintype (∀ j : Fin k, X j)]
    (μ : PMF (∀ j : Fin k, X j)) {f : (∀ j : Fin k, X j) → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (R : Set (∀ j : Fin k, X j)) : cylinderDiscrepancy μ f R ≤ 1 := by
  rw [cylinderDiscrepancy_def]
  calc |∑ x : ∀ j : Fin k, X j, R.indicator (fun y ↦ (μ y).toReal * f y) x|
      ≤ ∑ x : ∀ j : Fin k, X j, |R.indicator (fun y ↦ (μ y).toReal * f y) x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : ∀ j : Fin k, X j, (μ x).toReal := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        by_cases hx : x ∈ R
        · rw [Set.indicator_of_mem hx, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hf x)
        · rw [Set.indicator_of_notMem hx, abs_zero]
          exact ENNReal.toReal_nonneg
    _ = 1 := pmf_sum_toReal_eq_one μ

/-- NOF discrepancy of `f : (∀ j, X j) → ℝ` under `μ`: the supremum of `cylinderDiscrepancy μ f R`
over all $k$-party cylinder intersections `R`. -/
noncomputable def nofDiscrepancy [Fintype (∀ j : Fin k, X j)]
    (μ : PMF (∀ j : Fin k, X j)) (f : (∀ j : Fin k, X j) → ℝ) : ℝ :=
  sSup {d : ℝ | ∃ R : Set (∀ j : Fin k, X j), IsCylinderIntersection R ∧
    d = cylinderDiscrepancy μ f R}

/-- Definitional unfolding of `nofDiscrepancy`. -/
lemma nofDiscrepancy_def [Fintype (∀ j : Fin k, X j)]
    (μ : PMF (∀ j : Fin k, X j)) (f : (∀ j : Fin k, X j) → ℝ) :
    nofDiscrepancy μ f =
      sSup {d : ℝ | ∃ R : Set (∀ j : Fin k, X j), IsCylinderIntersection R ∧
        d = cylinderDiscrepancy μ f R} := by
  unfold nofDiscrepancy; rfl

private lemma nofDiscrepancy_set_nonempty [Fintype (∀ j : Fin k, X j)]
    (μ : PMF (∀ j : Fin k, X j)) (f : (∀ j : Fin k, X j) → ℝ) :
    {d : ℝ | ∃ R : Set (∀ j : Fin k, X j), IsCylinderIntersection R ∧
      d = cylinderDiscrepancy μ f R}.Nonempty :=
  ⟨cylinderDiscrepancy μ f Set.univ, Set.univ, isCylinderIntersection_univ, rfl⟩

private lemma nofDiscrepancy_set_finite [Fintype (∀ j : Fin k, X j)]
    (μ : PMF (∀ j : Fin k, X j)) (f : (∀ j : Fin k, X j) → ℝ) :
    {d : ℝ | ∃ R : Set (∀ j : Fin k, X j), IsCylinderIntersection R ∧
      d = cylinderDiscrepancy μ f R}.Finite := by
  have hfin : (Set.univ : Set (Set (∀ j : Fin k, X j))).Finite := Set.finite_univ
  exact (hfin.image (cylinderDiscrepancy μ f)).subset
    fun d ⟨R, _, hd⟩ ↦ ⟨R, Set.mem_univ R, hd.symm⟩

private lemma nofDiscrepancy_set_bddAbove [Fintype (∀ j : Fin k, X j)]
    (μ : PMF (∀ j : Fin k, X j)) (f : (∀ j : Fin k, X j) → ℝ) :
    BddAbove {d : ℝ | ∃ R : Set (∀ j : Fin k, X j), IsCylinderIntersection R ∧
      d = cylinderDiscrepancy μ f R} :=
  (nofDiscrepancy_set_finite μ f).bddAbove

/-- `nofDiscrepancy` is attained by some cylinder intersection `R`. -/
theorem exists_cylinderDiscrepancy_eq_nofDiscrepancy [Fintype (∀ j : Fin k, X j)]
    (μ : PMF (∀ j : Fin k, X j)) (f : (∀ j : Fin k, X j) → ℝ) :
    ∃ R : Set (∀ j : Fin k, X j), IsCylinderIntersection R ∧
      cylinderDiscrepancy μ f R = nofDiscrepancy μ f := by
  have hmem := (nofDiscrepancy_set_finite μ f).isCompact.sSup_mem
    (nofDiscrepancy_set_nonempty μ f)
  rcases hmem with ⟨R, hR, hEq⟩
  exact ⟨R, hR, hEq.symm⟩

/-- Every cylinder intersection has discrepancy at most `nofDiscrepancy μ f`. -/
theorem cylinderDiscrepancy_le_nofDiscrepancy [Fintype (∀ j : Fin k, X j)]
    (μ : PMF (∀ j : Fin k, X j)) (f : (∀ j : Fin k, X j) → ℝ)
    {R : Set (∀ j : Fin k, X j)} (hR : IsCylinderIntersection R) :
    cylinderDiscrepancy μ f R ≤ nofDiscrepancy μ f :=
  le_csSup (nofDiscrepancy_set_bddAbove μ f) ⟨R, hR, rfl⟩

/-- `nofDiscrepancy` is always nonnegative. -/
theorem nofDiscrepancy_nonneg [Fintype (∀ j : Fin k, X j)]
    (μ : PMF (∀ j : Fin k, X j)) (f : (∀ j : Fin k, X j) → ℝ) :
    0 ≤ nofDiscrepancy μ f :=
  (cylinderDiscrepancy_nonneg μ f Set.univ).trans
    (cylinderDiscrepancy_le_nofDiscrepancy μ f isCylinderIntersection_univ)

/-- Upper-bound characterization of `nofDiscrepancy μ f`. -/
theorem nofDiscrepancy_le_iff [Fintype (∀ j : Fin k, X j)]
    (μ : PMF (∀ j : Fin k, X j)) (f : (∀ j : Fin k, X j) → ℝ) {b : ℝ} :
    nofDiscrepancy μ f ≤ b ↔
      0 ≤ b ∧ ∀ R : Set (∀ j : Fin k, X j),
        IsCylinderIntersection R → cylinderDiscrepancy μ f R ≤ b := by
  constructor
  · intro hb
    refine ⟨(nofDiscrepancy_nonneg μ f).trans hb, fun R hR ↦
      (cylinderDiscrepancy_le_nofDiscrepancy μ f hR).trans hb⟩
  · rintro ⟨_, hR⟩
    exact csSup_le (nofDiscrepancy_set_nonempty μ f) fun d ⟨R, hRi, hd⟩ ↦ hd ▸ hR R hRi

/-- If `∀ x, |f x| ≤ 1`, then `nofDiscrepancy μ f ≤ 1`. -/
theorem nofDiscrepancy_le_one [Fintype (∀ j : Fin k, X j)]
    (μ : PMF (∀ j : Fin k, X j)) {f : (∀ j : Fin k, X j) → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    nofDiscrepancy μ f ≤ 1 :=
  (nofDiscrepancy_le_iff μ f).mpr ⟨zero_le_one, fun R _ ↦ cylinderDiscrepancy_le_one μ hf R⟩

/-- For `2 ≤ k`, if `0 < (μ x₀).toReal` and `f x₀ ≠ 0`, then `0 < nofDiscrepancy μ f`. -/
theorem nofDiscrepancy_pos_of_two_le (hk : 2 ≤ k) [Fintype (∀ j : Fin k, X j)]
    (μ : PMF (∀ j : Fin k, X j)) {f : (∀ j : Fin k, X j) → ℝ} {x₀ : ∀ j : Fin k, X j}
    (hμ : 0 < (μ x₀).toReal) (hf : f x₀ ≠ 0) :
    0 < nofDiscrepancy μ f := by
  have hpos : 0 < cylinderDiscrepancy μ f {x₀} := by
    rw [cylinderDiscrepancy_singleton]
    exact mul_pos hμ (abs_pos.mpr hf)
  exact hpos.trans_le
    (cylinderDiscrepancy_le_nofDiscrepancy μ f (isCylinderIntersection_singleton hk x₀))

/-- Boolean NOF discrepancy `boolNofDiscrepancy μ f := nofDiscrepancy μ (fun x ↦ boolSign (f x))`.
-/
noncomputable def boolNofDiscrepancy [Fintype (∀ j : Fin k, X j)]
    (μ : PMF (∀ j : Fin k, X j)) (f : (∀ j : Fin k, X j) → Bool) : ℝ :=
  nofDiscrepancy μ (fun x ↦ boolSign (f x))

/-- Definitional unfolding of `boolNofDiscrepancy`. -/
lemma boolNofDiscrepancy_def [Fintype (∀ j : Fin k, X j)]
    (μ : PMF (∀ j : Fin k, X j)) (f : (∀ j : Fin k, X j) → Bool) :
    boolNofDiscrepancy μ f = nofDiscrepancy μ (fun x ↦ boolSign (f x)) := by
  unfold boolNofDiscrepancy; rfl

/-- `boolNofDiscrepancy` is always nonnegative. -/
theorem boolNofDiscrepancy_nonneg [Fintype (∀ j : Fin k, X j)]
    (μ : PMF (∀ j : Fin k, X j)) (f : (∀ j : Fin k, X j) → Bool) :
    0 ≤ boolNofDiscrepancy μ f :=
  nofDiscrepancy_nonneg μ _

/-- `boolNofDiscrepancy` is always at most `1`. -/
theorem boolNofDiscrepancy_le_one [Fintype (∀ j : Fin k, X j)]
    (μ : PMF (∀ j : Fin k, X j)) (f : (∀ j : Fin k, X j) → Bool) :
    boolNofDiscrepancy μ f ≤ 1 :=
  nofDiscrepancy_le_one μ fun x ↦ (abs_boolSign (f x)).le

/-- For `2 ≤ k`, `boolNofDiscrepancy μ f` is unconditionally strictly positive for any distribution
`μ` and any Boolean function `f`. -/
theorem boolNofDiscrepancy_pos_of_two_le (hk : 2 ≤ k) [Fintype (∀ j : Fin k, X j)]
    (μ : PMF (∀ j : Fin k, X j)) (f : (∀ j : Fin k, X j) → Bool) :
    0 < boolNofDiscrepancy μ f := by
  have hsum : ∑ x : ∀ j : Fin k, X j, (μ x).toReal = 1 := pmf_sum_toReal_eq_one μ
  have hex : ∃ x₀ : ∀ j : Fin k, X j, 0 < (μ x₀).toReal := by
    by_contra hall
    push Not at hall
    have hle : (∑ x : ∀ j : Fin k, X j, (μ x).toReal) ≤ 0 :=
      Finset.sum_nonpos fun x _ ↦ hall x
    linarith
  rcases hex with ⟨x₀, hx₀⟩
  have hne : boolSign (f x₀) ≠ 0 := by
    cases f x₀ <;> norm_num
  exact nofDiscrepancy_pos_of_two_le hk μ hx₀ hne

/-- Correlation identity: `∑ x, (μ x).toReal * boolSign (f x) * boolSign (P.run x) =
1 - 2 * nofDistError μ P f`. -/
theorem NOFProtocol.sum_mul_boolSign_eq [Fintype (∀ j : Fin k, X j)]
    (μ : PMF (∀ j : Fin k, X j)) (P : NOFProtocol X Bool c)
    (f : (∀ j : Fin k, X j) → Bool) :
    ∑ x : ∀ j : Fin k, X j, (μ x).toReal * boolSign (f x) * boolSign (P.run x) =
      1 - 2 * nofDistError μ P f := by
  rw [nofDistError_def, ← pmf_sum_toReal_eq_one μ, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  cases hP : P.run x <;> cases hf : f x <;> simp [boolSign_def] <;> ring

/-- **Biased Partition Bound for Deterministic NOF Protocols**: on any $c$-bit deterministic NOF
protocol `P`, partitioning the input space into the $2^c$ cylinder-intersection transcript fibers
shows `|∑ x, μ(x) * boolSign (f x) * boolSign (P.run x)| ≤ 2 ^ c * boolNofDiscrepancy μ f`. -/
theorem NOFProtocol.abs_sum_mul_boolSign_le [Fintype (∀ j : Fin k, X j)]
    (μ : PMF (∀ j : Fin k, X j)) (P : NOFProtocol X Bool c)
    (f : (∀ j : Fin k, X j) → Bool) :
    |∑ x : ∀ j : Fin k, X j, (μ x).toReal * boolSign (f x) * boolSign (P.run x)| ≤
      (2 : ℝ) ^ c * boolNofDiscrepancy μ f := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := P.transcript) (t := Finset.univ)
    fun _ _ ↦ Finset.mem_univ _]
  have hfib_sum :
      (∑ τ : Fin c → Bool, ∑ x ∈ Finset.univ.filter (fun x ↦ P.transcript x = τ),
        (μ x).toReal * boolSign (f x) * boolSign (P.run x)) =
      ∑ τ : Fin c → Bool, boolSign (P.out τ) *
        ∑ x : ∀ j : Fin k, X j,
          (P.transcriptFiber τ).indicator (fun y ↦ (μ y).toReal * boolSign (f y)) x := by
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ P.transcriptFiber τ
    · have htr : P.transcript x = τ := (P.mem_transcriptFiber τ x).mp hx
      rw [Set.indicator_of_mem hx, ite_eq_left htr, P.run_eq_out_of_mem_transcriptFiber hx]
      ring
    · have htr : P.transcript x ≠ τ := fun h ↦ hx ((P.mem_transcriptFiber τ x).mpr h)
      rw [Set.indicator_of_notMem hx, ite_eq_right htr]
      ring
  rw [hfib_sum]
  calc |∑ τ : Fin c → Bool, boolSign (P.out τ) *
          ∑ x : ∀ j : Fin k, X j,
            (P.transcriptFiber τ).indicator (fun y ↦ (μ y).toReal * boolSign (f y)) x|
      ≤ ∑ τ : Fin c → Bool, |boolSign (P.out τ) *
          ∑ x : ∀ j : Fin k, X j,
            (P.transcriptFiber τ).indicator (fun y ↦ (μ y).toReal * boolSign (f y)) x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ τ : Fin c → Bool,
          cylinderDiscrepancy μ (fun x ↦ boolSign (f x)) (P.transcriptFiber τ) := by
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [abs_mul, abs_boolSign, one_mul, cylinderDiscrepancy_def]
    _ ≤ ∑ _τ : Fin c → Bool, boolNofDiscrepancy μ f := by
        refine Finset.sum_le_sum fun τ _ ↦ ?_
        exact cylinderDiscrepancy_le_nofDiscrepancy μ _ (P.isCylinderIntersection_transcriptFiber τ)
    _ = (2 : ℝ) ^ c * boolNofDiscrepancy μ f := by
        simp [Finset.card_univ, Fintype.card_bool]

/-- **Distributional Advantage Bound**:
`1 - 2 * nofDistError μ P f ≤ 2 ^ c * boolNofDiscrepancy μ f`
for every $c$-bit deterministic NOF protocol `P`. -/
theorem NOFProtocol.one_sub_two_mul_nofDistError_le [Fintype (∀ j : Fin k, X j)]
    (μ : PMF (∀ j : Fin k, X j)) (P : NOFProtocol X Bool c)
    (f : (∀ j : Fin k, X j) → Bool) :
    1 - 2 * nofDistError μ P f ≤ (2 : ℝ) ^ c * boolNofDiscrepancy μ f := by
  rw [← NOFProtocol.sum_mul_boolSign_eq μ P f]
  exact (le_abs_self _).trans (NOFProtocol.abs_sum_mul_boolSign_le μ P f)

/-- If a $c$-bit deterministic NOF protocol computes `f`, then
`1 ≤ (2 : ℝ) ^ c * boolNofDiscrepancy μ f`. -/
theorem NOFProtocol.one_le_two_pow_mul_boolNofDiscrepancy [Fintype (∀ j : Fin k, X j)]
    (μ : PMF (∀ j : Fin k, X j)) {P : NOFProtocol X Bool c}
    {f : (∀ j : Fin k, X j) → Bool} (hP : P.Computes f) :
    1 ≤ (2 : ℝ) ^ c * boolNofDiscrepancy μ f := by
  have h := NOFProtocol.one_sub_two_mul_nofDistError_le μ P f
  rwa [nofDistError_eq_zero_of_computes μ hP, mul_zero, sub_zero] at h

/-- **Yao Averaging for Public-Coin NOF Protocols**: if `P : PublicCoinNOFProtocol X Bool m c`
computes `f` with worst-case error at most `ε`, then for every input distribution `μ` there exists
a coin string `r₀ : Fin m → Bool` whose deterministic $c$-bit protocol `P.protocol r₀` achieves
distributional error at most `ε` under `μ` (and hence partitions the input space into at most
`2 ^ c` cylinder intersections with bias at least `1 - 2 * ε`). -/
theorem PublicCoinNOFProtocol.exists_protocol_nofDistError_le [Fintype (∀ j : Fin k, X j)]
    {Z : Type*} [DecidableEq Z] (μ : PMF (∀ j : Fin k, X j))
    {P : PublicCoinNOFProtocol X Z m c} {f : (∀ j : Fin k, X j) → Z} {ε : ℝ}
    (hP : P.ComputesWithError f ε) :
    ∃ r₀ : Fin m → Bool, nofDistError μ (P.protocol r₀) f ≤ ε := by
  classical
  have hsum_coins :
      ∑ r : Fin m → Bool, nofDistError μ (P.protocol r) f ≤ (2 : ℝ) ^ m * ε := by
    have hswap :
        (∑ r : Fin m → Bool, nofDistError μ (P.protocol r) f) =
          ∑ x : ∀ j : Fin k, X j, (μ x).toReal * ((P.errorFinset f x).card : ℝ) := by
      calc (∑ r : Fin m → Bool, nofDistError μ (P.protocol r) f)
          = ∑ r : Fin m → Bool, ∑ x : ∀ j : Fin k, X j,
              if (P.protocol r).run x = f x then 0 else (μ x).toReal := by
            refine Finset.sum_congr rfl fun r _ ↦ rfl
        _ = ∑ x : ∀ j : Fin k, X j, ∑ r : Fin m → Bool,
              if (P.protocol r).run x = f x then 0 else (μ x).toReal := Finset.sum_comm
        _ = ∑ x : ∀ j : Fin k, X j, (μ x).toReal * ((P.errorFinset f x).card : ℝ) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            have hcard : ((P.errorFinset f x).card : ℝ) =
                ∑ r : Fin m → Bool, if P.run r x ≠ f x then (1 : ℝ) else 0 := by
              have h1 : (P.errorFinset f x).card =
                  ∑ r : Fin m → Bool, if r ∈ P.errorFinset f x then 1 else 0 :=
                ((Finset.sum_ite_mem Finset.univ (P.errorFinset f x) (fun _ ↦ 1)).trans
                  (by simp)).symm
              rw [h1, Nat.cast_sum]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              simp only [P.mem_errorFinset]
              split_ifs <;> simp
            rw [hcard, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            change (if P.run r x = f x then 0 else (μ x).toReal) =
              (μ x).toReal * (if P.run r x ≠ f x then (1 : ℝ) else 0)
            by_cases h : P.run r x = f x <;> simp [h]
    rw [hswap]
    have hcard_le := PublicCoinNOFProtocol.computesWithError_iff_card.mp hP
    calc ∑ x : ∀ j : Fin k, X j, (μ x).toReal * ((P.errorFinset f x).card : ℝ)
        ≤ ∑ x : ∀ j : Fin k, X j, (μ x).toReal * (ε * (2 : ℝ) ^ m) :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hcard_le x) ENNReal.toReal_nonneg
      _ = (2 : ℝ) ^ m * ε := by
          rw [← Finset.sum_mul, pmf_sum_toReal_eq_one μ, one_mul, mul_comm]
  by_contra hno
  push Not at hno
  have hgt : (2 : ℝ) ^ m * ε < ∑ r : Fin m → Bool, nofDistError μ (P.protocol r) f := by
    have hcard : ((Finset.univ : Finset (Fin m → Bool)).card : ℝ) = (2 : ℝ) ^ m := by
      simp [Finset.card_univ, Fintype.card_bool]
    have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun r _ ↦ hno r
    simpa [Finset.sum_const, hcard, nsmul_eq_mul] using hlt
  linarith

/-- Any $c$-bit public-coin randomized NOF protocol computing `f` with error at most `ε` satisfies
`1 - 2 * ε ≤ (2 : ℝ) ^ c * boolNofDiscrepancy μ f`. -/
theorem two_pow_mul_boolNofDiscrepancy_ge_of_hasRandomizedNOFComplexityWith
    [Fintype (∀ j : Fin k, X j)] (μ : PMF (∀ j : Fin k, X j))
    {f : (∀ j : Fin k, X j) → Bool} {ε : ℝ} {c : ℕ}
    (hf : HasRandomizedNOFComplexityWith f ε c) :
    1 - 2 * ε ≤ (2 : ℝ) ^ c * boolNofDiscrepancy μ f := by
  rcases hasRandomizedNOFComplexityWith_iff.mp hf with ⟨m, P, hP⟩
  rcases P.exists_protocol_nofDistError_le μ hP with ⟨r₀, hr₀⟩
  have h1 := NOFProtocol.one_sub_two_mul_nofDistError_le μ (P.protocol r₀) f
  linarith

/-- Discrepancy lower bound for any $c$-bit public-coin randomized NOF protocol computing `f` with
error at most `ε < 1 / 2`: `Real.logb 2 ((1 - 2 * ε) / boolNofDiscrepancy μ f) ≤ c`. -/
theorem logb_discrepancy_le_of_hasRandomizedNOFComplexityWith [Fintype (∀ j : Fin k, X j)]
    (μ : PMF (∀ j : Fin k, X j)) {f : (∀ j : Fin k, X j) → Bool} {ε : ℝ} {c : ℕ}
    (hε : ε < 1 / 2) (hDisc : 0 < boolNofDiscrepancy μ f)
    (hf : HasRandomizedNOFComplexityWith f ε c) :
    Real.logb 2 ((1 - 2 * ε) / boolNofDiscrepancy μ f) ≤ (c : ℝ) := by
  have hmain := two_pow_mul_boolNofDiscrepancy_ge_of_hasRandomizedNOFComplexityWith μ hf
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (div_pos (by linarith) hDisc) ((div_le_iff₀ hDisc).mpr hmain)
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog

/-- **Discrepancy Lower Bound for Public-Coin Randomized NOF Complexity** (general `k`, given
existence of some protocol):
`Real.logb 2 ((1 - 2 * ε) / boolNofDiscrepancy μ f) ≤ randomizedNOFComplexityWith f ε`. -/
theorem logb_discrepancy_le_randomizedNOFComplexityWith_of_exists [Fintype (∀ j : Fin k, X j)]
    (μ : PMF (∀ j : Fin k, X j)) (f : (∀ j : Fin k, X j) → Bool) {ε : ℝ} {c₀ : ℕ}
    (hε : ε < 1 / 2) (hDisc : 0 < boolNofDiscrepancy μ f)
    (hEx : HasRandomizedNOFComplexityWith f ε c₀) :
    Real.logb 2 ((1 - 2 * ε) / boolNofDiscrepancy μ f) ≤
      (randomizedNOFComplexityWith f ε : ℝ) := by
  let b : ℕ := Nat.ceil (Real.logb 2 ((1 - 2 * ε) / boolNofDiscrepancy μ f))
  have hb : b ≤ randomizedNOFComplexityWith f ε := by
    refine le_randomizedNOFComplexityWith_of_forall_not_computesWithError hEx fun c hc hcf ↦ ?_
    have hlog := logb_discrepancy_le_of_hasRandomizedNOFComplexityWith μ hε hDisc hcf
    have hlt : (c : ℝ) < Real.logb 2 ((1 - 2 * ε) / boolNofDiscrepancy μ f) := by
      have hcb : c < b := hc
      exact (Nat.lt_ceil.mp hcb)
    linarith
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hb)

/-- **Discrepancy Lower Bound for Public-Coin Randomized NOF Complexity (`k ≥ 2`)**: for any
`2 ≤ k`, any distribution `μ`, any Boolean function `f`, and `0 ≤ ε < 1 / 2`,
`Real.logb 2 ((1 - 2 * ε) / boolNofDiscrepancy μ f) ≤ randomizedNOFComplexityWith f ε`. -/
theorem logb_discrepancy_le_randomizedNOFComplexityWith (hk : 2 ≤ k)
    [∀ j : Fin k, Fintype (X j)] (μ : PMF (∀ j : Fin k, X j))
    (f : (∀ j : Fin k, X j) → Bool) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 2) :
    Real.logb 2 ((1 - 2 * ε) / boolNofDiscrepancy μ f) ≤
      (randomizedNOFComplexityWith f ε : ℝ) := by
  rcases exists_hasRandomizedNOFComplexityWith_of_two_le hk f hε0 with ⟨c₀, hc₀⟩
  exact logb_discrepancy_le_randomizedNOFComplexityWith_of_exists μ f hε
    (boolNofDiscrepancy_pos_of_two_le hk μ f) hc₀

/-- Standard-error (`ε = 1 / 3`) discrepancy lower bound for `2 ≤ k`:
`Real.logb 2 ((1 / 3) / boolNofDiscrepancy μ f) ≤ randomizedNOFComplexity f`. -/
theorem logb_discrepancy_le_randomizedNOFComplexity (hk : 2 ≤ k)
    [∀ j : Fin k, Fintype (X j)] (μ : PMF (∀ j : Fin k, X j))
    (f : (∀ j : Fin k, X j) → Bool) :
    Real.logb 2 ((1 / 3 : ℝ) / boolNofDiscrepancy μ f) ≤ (randomizedNOFComplexity f : ℝ) := by
  have h := logb_discrepancy_le_randomizedNOFComplexityWith hk μ f
    (ε := 1 / 3) (by norm_num) (by norm_num)
  norm_num at h ⊢
  rwa [randomizedNOFComplexity_def]

/-- Discrepancy lower bound for deterministic $k$-player NOF complexity (`k ≥ 2`):
`Real.logb 2 (1 / boolNofDiscrepancy μ f) ≤ nofComplexity f`. -/
theorem logb_discrepancy_le_nofComplexity (hk : 2 ≤ k)
    [∀ j : Fin k, Fintype (X j)] (μ : PMF (∀ j : Fin k, X j))
    (f : (∀ j : Fin k, X j) → Bool) :
    Real.logb 2 (1 / boolNofDiscrepancy μ f) ≤ (nofComplexity f : ℝ) := by
  rcases exists_hasNOFComplexity_of_two_le hk f with ⟨c₀, hc₀⟩
  have hmem : HasNOFComplexity f (nofComplexity f) :=
    Nat.sInf_mem (s := {c : ℕ | HasNOFComplexity f c}) ⟨c₀, hc₀⟩
  rcases hmem with ⟨P, hP⟩
  have hmain := NOFProtocol.one_le_two_pow_mul_boolNofDiscrepancy μ hP
  have hDisc := boolNofDiscrepancy_pos_of_two_le hk μ f
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (div_pos zero_lt_one hDisc) ((div_le_iff₀ hDisc).mpr hmain)
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog

end DiscrepancyAndLowerBounds

end PaperLib.CommunicationComplexity
