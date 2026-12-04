/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Complexity-Theoretic Asymptotic Growth Classes

This module defines standard asymptotic growth predicates on sequences `f : ℕ → ℝ`
used in computational complexity theory—`Computability.IsBigO`, `Computability.IsOmega`,
`Computability.IsTheta`, `Computability.IsLittleOOne` ($o(1)$), `Computability.IsPoly`
($\mathrm{poly}(n) = n^{O(1)}$), `Computability.IsPolylog`
($\mathrm{polylog}(n) = (\log n)^{O(1)}$), and `Computability.IsSubpoly` ($n^{o(1)}$)—together with
bridges to `Asymptotics` and `Filter.Tendsto`, algebraic closure properties, hierarchy
implications, and strict separation witnesses, all proved unconditionally under standard Lean
axioms.

## Main definitions

* `Computability.IsBigO`: sequential big-$O$ bound `f n = O(g n)` along `Filter.atTop`.
* `Computability.IsOmega`: sequential big-$\Omega$ lower bound `f n = Ω(g n)` along
  `Filter.atTop`.
* `Computability.IsTheta`: sequential tight asymptotic bound `f n = Θ(g n)` along `Filter.atTop`.
* `Computability.IsLittleOOne`: vanishing sequence predicate `f n = o(1)` along `Filter.atTop`.
* `Computability.IsPoly`: polynomially bounded sequences `|f n| ≤ C * n ^ k`.
* `Computability.IsPolylog`: polylogarithmically bounded sequences `|f n| ≤ C * (Real.log n) ^ k`.
* `Computability.IsSubpoly`: subpolynomial sequences `|f n| ≤ n ^ ε` eventually for all `ε > 0`.

## Main results

* **Filter and limit bridges**: `Computability.isBigO_iff_exists_pos`,
  `Computability.isOmega_iff_exists_pos`, `Computability.isTheta_iff_exists_pos`,
  `Computability.isLittleOOne_iff_tendsto`, `Computability.isPoly_iff_exists_isBigO`,
  `Computability.isPolylog_iff_logb_two`, `Computability.isSubpoly_iff_exists_isLittleOOne`.
* **Closure properties**: closure of `IsBigO`, `IsTheta`, `IsLittleOOne`, `IsPoly`, `IsPolylog`,
  and `IsSubpoly` under arithmetic operations, eventual absolute-value domination, and
  `IsPoly.comp_nat`.
* **Hierarchy and strict separations**: `Computability.isLittleOOne_imp_isPolylog`,
  `Computability.isPolylog_imp_isSubpoly`, `Computability.isSubpoly_imp_isPoly`,
  `Computability.isPolylog_imp_isPoly`, `Computability.IsPolylog.div_rpow_isLittleOOne`, and
  strict separation witnesses `Computability.exists_isPoly_not_isSubpoly_witness`,
  `Computability.exists_isSubpoly_not_isPolylog_witness`,
  `Computability.exists_isPolylog_not_isLittleOOne_witness`.

## References

* T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein, *Introduction to Algorithms*, 3rd ed.,
  MIT Press, 2009, ISBN 978-0-262-03384-8.
* R. L. Graham, D. E. Knuth, and O. Patashnik, *Concrete Mathematics: A Foundation for Computer
  Science*, 2nd ed., Addison-Wesley, 1994, ISBN 978-0-201-55802-9.
* S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press,
  2009, ISBN 978-0-521-42426-4.

## Tags

asymptotic notation, big-O, polynomial growth, polylogarithmic growth, subpolynomial growth
-/

public section

namespace Computability

open Filter
open scoped Topology

/-! ### Core Asymptotic Predicates -/

/-- `IsBigO f g` holds when `f n = O(g n)` as `n → ∞`. -/
@[expose] def IsBigO (f g : ℕ → ℝ) : Prop :=
  Asymptotics.IsBigO atTop f g

/-- Unfolding equation for `IsBigO`. -/
theorem isBigO_def (f g : ℕ → ℝ) :
    IsBigO f g = Asymptotics.IsBigO atTop f g :=
  rfl

/-- Characterization of `IsBigO` in terms of `Asymptotics.IsBigO`. -/
@[simp] theorem isBigO_iff {f g : ℕ → ℝ} :
    IsBigO f g ↔ Asymptotics.IsBigO atTop f g :=
  Iff.rfl

/-- `IsOmega f g` holds when `f n = Ω(g n)` as `n → ∞`, i.e., `g n = O(f n)`. -/
@[expose] def IsOmega (f g : ℕ → ℝ) : Prop :=
  Asymptotics.IsBigO atTop g f

/-- Unfolding equation for `IsOmega`. -/
theorem isOmega_def (f g : ℕ → ℝ) :
    IsOmega f g = Asymptotics.IsBigO atTop g f :=
  rfl

/-- Characterization of `IsOmega` in terms of `Asymptotics.IsBigO`. -/
@[simp] theorem isOmega_iff {f g : ℕ → ℝ} :
    IsOmega f g ↔ Asymptotics.IsBigO atTop g f :=
  Iff.rfl

/-- `IsTheta f g` holds when `f n = Θ(g n)` as `n → ∞`. -/
@[expose] def IsTheta (f g : ℕ → ℝ) : Prop :=
  Asymptotics.IsTheta atTop f g

/-- Unfolding equation for `IsTheta`. -/
theorem isTheta_def (f g : ℕ → ℝ) :
    IsTheta f g = Asymptotics.IsTheta atTop f g :=
  rfl

/-- Characterization of `IsTheta` in terms of `Asymptotics.IsTheta`. -/
@[simp] theorem isTheta_iff {f g : ℕ → ℝ} :
    IsTheta f g ↔ Asymptotics.IsTheta atTop f g :=
  Iff.rfl

/-- `IsLittleOOne f` holds when `f n = o(1)` as `n → ∞`. -/
@[expose] def IsLittleOOne (f : ℕ → ℝ) : Prop :=
  Asymptotics.IsLittleO atTop f (fun _ : ℕ ↦ (1 : ℝ))

/-- Unfolding equation for `IsLittleOOne`. -/
theorem isLittleOOne_def (f : ℕ → ℝ) :
    IsLittleOOne f = Asymptotics.IsLittleO atTop f (fun _ : ℕ ↦ (1 : ℝ)) :=
  rfl

/-- Characterization of `IsLittleOOne` in terms of `Asymptotics.IsLittleO`. -/
@[simp] theorem isLittleOOne_iff {f : ℕ → ℝ} :
    IsLittleOOne f ↔ Asymptotics.IsLittleO atTop f (fun _ : ℕ ↦ (1 : ℝ)) :=
  Iff.rfl

/-- `IsPoly f` holds when `f n = poly(n)`, i.e., `|f n| ≤ C * n ^ k` for some `C > 0`,
`k : ℕ`, and all sufficiently large `n`. -/
@[expose] def IsPoly (f : ℕ → ℝ) : Prop :=
  ∃ (C : ℝ) (k N : ℕ), 0 < C ∧ ∀ n ≥ N, |f n| ≤ C * (n : ℝ) ^ k

/-- Unfolding equation for `IsPoly`. -/
theorem isPoly_def (f : ℕ → ℝ) :
    IsPoly f = (∃ (C : ℝ) (k N : ℕ), 0 < C ∧ ∀ n ≥ N, |f n| ≤ C * (n : ℝ) ^ k) :=
  rfl

/-- Characterization of `IsPoly` via explicit polynomial bounds. -/
@[simp] theorem isPoly_iff {f : ℕ → ℝ} :
    IsPoly f ↔ ∃ (C : ℝ) (k N : ℕ), 0 < C ∧ ∀ n ≥ N, |f n| ≤ C * (n : ℝ) ^ k :=
  Iff.rfl

/-- `IsPolylog f` holds when `f n = polylog(n)`, i.e., `|f n| ≤ C * (log n) ^ k` for some
`C > 0`, `k : ℕ`, and all sufficiently large `n`. -/
@[expose] def IsPolylog (f : ℕ → ℝ) : Prop :=
  ∃ (C : ℝ) (k N : ℕ), 0 < C ∧ ∀ n ≥ N, |f n| ≤ C * (Real.log n) ^ k

/-- Unfolding equation for `IsPolylog`. -/
theorem isPolylog_def (f : ℕ → ℝ) :
    IsPolylog f = (∃ (C : ℝ) (k N : ℕ), 0 < C ∧ ∀ n ≥ N, |f n| ≤ C * (Real.log n) ^ k) :=
  rfl

/-- Characterization of `IsPolylog` via explicit polylogarithmic bounds. -/
@[simp] theorem isPolylog_iff {f : ℕ → ℝ} :
    IsPolylog f ↔ ∃ (C : ℝ) (k N : ℕ), 0 < C ∧ ∀ n ≥ N, |f n| ≤ C * (Real.log n) ^ k :=
  Iff.rfl

/-- `IsSubpoly f` holds when `f n = n ^ {o(1)}`, i.e., for every `ε > 0`, `|f n| ≤ n ^ ε`
for all sufficiently large `n`. -/
@[expose] def IsSubpoly (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, |f n| ≤ (n : ℝ) ^ ε

/-- Unfolding equation for `IsSubpoly`. -/
theorem isSubpoly_def (f : ℕ → ℝ) :
    IsSubpoly f = (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, |f n| ≤ (n : ℝ) ^ ε) :=
  rfl

/-- Characterization of `IsSubpoly` via arbitrary positive exponent bounds. -/
@[simp] theorem isSubpoly_iff {f : ℕ → ℝ} :
    IsSubpoly f ↔ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, |f n| ≤ (n : ℝ) ^ ε :=
  Iff.rfl

/-! ### Bridges to `Asymptotics` and `Filter.Tendsto` -/

/-- Explicit positive-constant characterization of `IsBigO`. -/
theorem isBigO_iff_exists_pos {f g : ℕ → ℝ} :
    IsBigO f g ↔ ∃ C > 0, ∃ N : ℕ, ∀ n ≥ N, |f n| ≤ C * |g n| := by
  rw [isBigO_iff, Asymptotics.isBigO_iff']
  simp only [eventually_atTop, Real.norm_eq_abs]

/-- `IsOmega f g` is equivalent to `IsBigO g f`. -/
theorem isOmega_iff_isBigO {f g : ℕ → ℝ} :
    IsOmega f g ↔ IsBigO g f :=
  Iff.rfl

/-- Explicit positive-constant characterization of `IsOmega`. -/
theorem isOmega_iff_exists_pos {f g : ℕ → ℝ} :
    IsOmega f g ↔ ∃ c > 0, ∃ N : ℕ, ∀ n ≥ N, c * |g n| ≤ |f n| := by
  rw [isOmega_iff_isBigO, isBigO_iff_exists_pos]
  constructor
  · rintro ⟨C, hC, N, h⟩
    refine ⟨C⁻¹, inv_pos.mpr hC, N, fun n hn ↦ ?_⟩
    rw [inv_mul_le_iff₀ hC]
    exact h n hn
  · rintro ⟨c, hc, N, h⟩
    refine ⟨c⁻¹, inv_pos.mpr hc, N, fun n hn ↦ ?_⟩
    rw [le_inv_mul_iff₀ hc]
    exact h n hn

/-- `IsTheta f g` is equivalent to `IsBigO f g ∧ IsOmega f g`. -/
theorem isTheta_iff_isBigO_and_isOmega {f g : ℕ → ℝ} :
    IsTheta f g ↔ IsBigO f g ∧ IsOmega f g :=
  Iff.rfl

/-- Explicit two-sided positive-constant characterization of `IsTheta`. -/
theorem isTheta_iff_exists_pos {f g : ℕ → ℝ} :
    IsTheta f g ↔
      ∃ c₁ > 0, ∃ c₂ > 0, ∃ N : ℕ, ∀ n ≥ N, c₁ * |g n| ≤ |f n| ∧ |f n| ≤ c₂ * |g n| := by
  rw [isTheta_iff_isBigO_and_isOmega, isBigO_iff_exists_pos, isOmega_iff_exists_pos]
  constructor
  · rintro ⟨⟨c₂, hc₂, N₂, h₂⟩, ⟨c₁, hc₁, N₁, h₁⟩⟩
    exact ⟨c₁, hc₁, c₂, hc₂, max N₁ N₂, fun n hn ↦
      ⟨h₁ n (le_of_max_le_left hn), h₂ n (le_of_max_le_right hn)⟩⟩
  · rintro ⟨c₁, hc₁, c₂, hc₂, N, h⟩
    exact ⟨⟨c₂, hc₂, N, fun n hn ↦ (h n hn).2⟩, ⟨c₁, hc₁, N, fun n hn ↦ (h n hn).1⟩⟩

/-- `IsLittleOOne f` holds iff `f =o[atTop] (fun _ ↦ 1)`. -/
theorem isLittleOOne_iff_isLittleO_one {f : ℕ → ℝ} :
    IsLittleOOne f ↔ Asymptotics.IsLittleO atTop f (fun _ : ℕ ↦ (1 : ℝ)) :=
  isLittleOOne_iff

/-- `IsLittleOOne f` holds iff `f` tends to `0` along `atTop`. -/
theorem isLittleOOne_iff_tendsto {f : ℕ → ℝ} :
    IsLittleOOne f ↔ Tendsto f atTop (𝓝 0) := by
  rw [isLittleOOne_iff, Asymptotics.isLittleO_one_iff]

/-- Epsilon-`N` characterization of `IsLittleOOne` with strict inequality. -/
theorem isLittleOOne_iff_forall_pos {f : ℕ → ℝ} :
    IsLittleOOne f ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |f n| < ε := by
  rw [isLittleOOne_iff_tendsto, Metric.tendsto_atTop]
  simp only [Real.dist_eq, sub_zero]

/-- Epsilon-`N` characterization of `IsLittleOOne` with non-strict inequality. -/
theorem isLittleOOne_iff_forall_pos_le {f : ℕ → ℝ} :
    IsLittleOOne f ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |f n| ≤ ε := by
  rw [isLittleOOne_iff_forall_pos]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun n hn ↦ (hN n hn).le⟩
  · intro h ε hε
    obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
    exact ⟨N, fun n hn ↦ lt_of_le_of_lt (hN n hn) (half_lt_self hε)⟩

/-- `IsPoly f` holds iff `f` is `O(n ^ k)` for some natural number `k`. -/
theorem isPoly_iff_exists_isBigO {f : ℕ → ℝ} :
    IsPoly f ↔ ∃ k : ℕ, IsBigO f (fun n : ℕ ↦ (n : ℝ) ^ k) := by
  simp only [isPoly_iff, isBigO_iff_exists_pos]
  constructor
  · rintro ⟨C, k, N, hC, h⟩
    refine ⟨k, C, hC, N, fun n hn ↦ ?_⟩
    have hnonneg : 0 ≤ (n : ℝ) ^ k := by positivity
    simpa [abs_of_nonneg hnonneg] using h n hn
  · rintro ⟨k, C, hC, N, h⟩
    refine ⟨C, k, N, hC, fun n hn ↦ ?_⟩
    have hnonneg : 0 ≤ (n : ℝ) ^ k := by positivity
    simpa [abs_of_nonneg hnonneg] using h n hn

/-- `IsPolylog f` holds iff `f` is `O((log n) ^ k)` for some natural number `k`. -/
theorem isPolylog_iff_exists_isBigO {f : ℕ → ℝ} :
    IsPolylog f ↔ ∃ k : ℕ, IsBigO f (fun n : ℕ ↦ (Real.log n) ^ k) := by
  simp only [isPolylog_iff, isBigO_iff_exists_pos]
  constructor
  · rintro ⟨C, k, N, hC, h⟩
    refine ⟨k, C, hC, max N 1, fun n hn ↦ ?_⟩
    have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast le_of_max_le_right hn)
    have hpow : 0 ≤ (Real.log n) ^ k := pow_nonneg hlog k
    simpa [abs_of_nonneg hpow] using h n (le_of_max_le_left hn)
  · rintro ⟨k, C, hC, N, h⟩
    refine ⟨C, k, max N 1, hC, fun n hn ↦ ?_⟩
    have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast le_of_max_le_right hn)
    have hpow : 0 ≤ (Real.log n) ^ k := pow_nonneg hlog k
    simpa [abs_of_nonneg hpow] using h n (le_of_max_le_left hn)

/-- `IsPolylog f` is equivalent to polynomial bounding in base-2 logarithm `Real.logb 2 n`. -/
theorem isPolylog_iff_logb_two {f : ℕ → ℝ} :
    IsPolylog f ↔ ∃ (C : ℝ) (k N : ℕ), 0 < C ∧ ∀ n ≥ N, |f n| ≤ C * (Real.logb 2 n) ^ k := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [isPolylog_iff]
  constructor
  · rintro ⟨C, k, N, hC, h⟩
    refine ⟨C * (Real.log 2) ^ k, k, N, by positivity, fun n hn ↦ ?_⟩
    have hmul : Real.logb 2 n * Real.log 2 = Real.log n :=
      div_mul_cancel₀ (Real.log n) hlog2.ne'
    calc |f n| ≤ C * (Real.log n) ^ k := h n hn
      _ = C * (Real.logb 2 n * Real.log 2) ^ k := by rw [hmul]
      _ = C * (Real.log 2) ^ k * (Real.logb 2 n) ^ k := by ring
  · rintro ⟨C, k, N, hC, h⟩
    refine ⟨C / (Real.log 2) ^ k, k, N, by positivity, fun n hn ↦ ?_⟩
    have hdiv : Real.logb 2 n = Real.log n / Real.log 2 := rfl
    calc |f n| ≤ C * (Real.logb 2 n) ^ k := h n hn
      _ = C * (Real.log n / Real.log 2) ^ k := by rw [hdiv]
      _ = C / (Real.log 2) ^ k * (Real.log n) ^ k := by rw [div_pow]; ring

private noncomputable def subpolyThreshold (f : ℕ → ℝ) (hf : IsSubpoly f) : ℕ → ℕ
  | 0 => max 2 (Classical.choose (hf (1 / ((0 : ℝ) + 1)) (by positivity)))
  | m + 1 =>
      max (subpolyThreshold f hf m + 1)
        (Classical.choose (hf (1 / (((m + 1 : ℕ) : ℝ) + 1)) (by positivity)))

private lemma subpolyThreshold_strictMono (f : ℕ → ℝ) (hf : IsSubpoly f) :
    StrictMono (subpolyThreshold f hf) := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  simp only [subpolyThreshold]
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

private lemma subpolyThreshold_bound (f : ℕ → ℝ) (hf : IsSubpoly f) (m n : ℕ)
    (hn : subpolyThreshold f hf m ≤ n) :
    |f n| ≤ (n : ℝ) ^ (1 / ((m : ℝ) + 1)) := by
  cases m with
  | zero =>
      have h0 : Classical.choose (hf (1 / ((0 : ℝ) + 1)) (by positivity)) ≤ n :=
        le_trans (le_max_right _ _) hn
      simpa using Classical.choose_spec (hf (1 / ((0 : ℝ) + 1)) (by positivity)) n h0
  | succ m =>
      have hm : Classical.choose (hf (1 / (((m + 1 : ℕ) : ℝ) + 1)) (by positivity)) ≤ n :=
        le_trans (le_max_right _ _) hn
      exact Classical.choose_spec (hf (1 / (((m + 1 : ℕ) : ℝ) + 1)) (by positivity)) n hm

private noncomputable def subpolyIndex (M : ℕ → ℕ) (n : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup (fun m ↦ if M m ≤ n then m else 0)

private lemma le_subpolyIndex {M : ℕ → ℕ} (hM : StrictMono M) {m n : ℕ} (hmn : M m ≤ n) :
    m ≤ subpolyIndex M n := by
  have hm_lt : m < n + 1 := Nat.lt_succ_of_le (le_trans (hM.id_le m) hmn)
  have hmem : m ∈ Finset.range (n + 1) := Finset.mem_range.mpr hm_lt
  have hle := Finset.le_sup (f := fun k ↦ if M k ≤ n then k else 0) hmem
  simpa [subpolyIndex, hmn] using hle

private lemma subpolyIndex_spec {M : ℕ → ℕ} {n : ℕ} (hn : M 0 ≤ n) :
    M (subpolyIndex M n) ≤ n := by
  by_cases hzero : subpolyIndex M n = 0
  · simpa [hzero] using hn
  · obtain ⟨m, _, hm_eq⟩ := Finset.exists_mem_eq_sup (Finset.range (n + 1))
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
      (fun k ↦ if M k ≤ n then k else 0)
    have hidx : subpolyIndex M n = (if M m ≤ n then m else 0) := hm_eq
    split_ifs at hidx with hmn
    · rw [hidx]
      exact hmn
    · exact absurd hidx hzero

/-- `IsSubpoly f` holds iff `|f n| ≤ n ^ (α n)` eventually for some `α` with `IsLittleOOne α`. -/
theorem isSubpoly_iff_exists_isLittleOOne {f : ℕ → ℝ} :
    IsSubpoly f ↔ ∃ α : ℕ → ℝ, IsLittleOOne α ∧ ∃ N : ℕ, ∀ n ≥ N, |f n| ≤ (n : ℝ) ^ (α n) := by
  constructor
  · intro hf
    let M := subpolyThreshold f hf
    have hM : StrictMono M := subpolyThreshold_strictMono f hf
    refine ⟨fun n ↦ 1 / ((subpolyIndex M n : ℝ) + 1), ?_, M 0, ?_⟩
    · rw [isLittleOOne_iff_forall_pos]
      intro ε hε
      obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
      refine ⟨M K, fun n hn ↦ ?_⟩
      have hK_le : K ≤ subpolyIndex M n := le_subpolyIndex hM hn
      have hden : 0 < (subpolyIndex M n : ℝ) + 1 := by positivity
      rw [abs_of_pos (by positivity), div_lt_iff₀ hden]
      have h1 : 1 < ε * ((K : ℝ) + 1) := by
        have hlt : 1 / ε < (K : ℝ) + 1 := lt_trans hK (lt_add_one _)
        exact (div_lt_iff₀' hε).mp hlt
      have h2 : (K : ℝ) + 1 ≤ (subpolyIndex M n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hK_le
      exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left h2 hε.le)
    · intro n hn
      exact subpolyThreshold_bound f hf (subpolyIndex M n) n (subpolyIndex_spec hn)
  · rintro ⟨α, hα, N₀, hbound⟩ ε hε
    rw [isLittleOOne_iff_forall_pos_le] at hα
    obtain ⟨N₁, hN₁⟩ := hα ε hε
    refine ⟨max (max N₀ N₁) 1, fun n hn ↦ ?_⟩
    have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) (le_of_max_le_left hn)
    have hn1 : N₁ ≤ n := le_trans (le_max_right _ _) (le_of_max_le_left hn)
    have hone : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_max_le_right hn
    have hα_le : α n ≤ ε := le_trans (le_abs_self _) (hN₁ n hn1)
    exact le_trans (hbound n hn0) (Real.rpow_le_rpow_of_exponent_le hone hα_le)

/-! ### Closure Properties -/

/-- Reflexivity of `IsBigO`. -/
theorem IsBigO.refl (f : ℕ → ℝ) : IsBigO f f :=
  Asymptotics.isBigO_refl f atTop

/-- Transitivity of `IsBigO`. -/
theorem IsBigO.trans {f g h : ℕ → ℝ} (hfg : IsBigO f g) (hgh : IsBigO g h) : IsBigO f h :=
  Asymptotics.IsBigO.trans hfg hgh

/-- `IsBigO` is closed under addition. -/
theorem IsBigO.add {f₁ f₂ g : ℕ → ℝ} (h₁ : IsBigO f₁ g) (h₂ : IsBigO f₂ g) :
    IsBigO (fun n ↦ f₁ n + f₂ n) g :=
  Asymptotics.IsBigO.add h₁ h₂

/-- `IsBigO` is closed under multiplication. -/
theorem IsBigO.mul {f₁ f₂ g₁ g₂ : ℕ → ℝ} (h₁ : IsBigO f₁ g₁) (h₂ : IsBigO f₂ g₂) :
    IsBigO (fun n ↦ f₁ n * f₂ n) (fun n ↦ g₁ n * g₂ n) :=
  Asymptotics.IsBigO.mul h₁ h₂

/-- `IsBigO` is closed under scalar multiplication on the left. -/
theorem IsBigO.const_mul (c : ℝ) {f g : ℕ → ℝ} (h : IsBigO f g) :
    IsBigO (fun n ↦ c * f n) g :=
  Asymptotics.IsBigO.const_mul_left h c

/-- `IsBigO` is closed under natural-number powers. -/
theorem IsBigO.pow {f g : ℕ → ℝ} (h : IsBigO f g) (m : ℕ) :
    IsBigO (fun n ↦ f n ^ m) (fun n ↦ g n ^ m) :=
  Asymptotics.IsBigO.pow h m

/-- `IsBigO` is preserved under taking absolute values of the left-hand function. -/
theorem IsBigO.abs {f g : ℕ → ℝ} (h : IsBigO f g) :
    IsBigO (fun n ↦ |f n|) g := by
  rw [isBigO_iff] at h ⊢
  simpa only [Real.norm_eq_abs, abs_abs] using h.norm_left

/-- `IsBigO` is downward-closed under eventual pointwise domination of absolute values. -/
theorem IsBigO.of_le {f g h : ℕ → ℝ} (hfg : ∀ᶠ n in atTop, |f n| ≤ |g n|) (hgh : IsBigO g h) :
    IsBigO f h := by
  rw [isBigO_iff] at hgh ⊢
  have hnorm : ∀ᶠ n in atTop, ‖f n‖ ≤ ‖g n‖ := by
    simpa only [Real.norm_eq_abs] using hfg
  exact (Asymptotics.IsBigO.of_bound 1 (by simpa using hnorm)).trans hgh

/-- Reflexivity of `IsTheta`. -/
theorem IsTheta.refl (f : ℕ → ℝ) : IsTheta f f :=
  Asymptotics.isTheta_refl f atTop

/-- Symmetry of `IsTheta`. -/
theorem IsTheta.symm {f g : ℕ → ℝ} (h : IsTheta f g) : IsTheta g f :=
  Asymptotics.IsTheta.symm h

/-- Transitivity of `IsTheta`. -/
theorem IsTheta.trans {f g h : ℕ → ℝ} (hfg : IsTheta f g) (hgh : IsTheta g h) : IsTheta f h :=
  Asymptotics.IsTheta.trans hfg hgh

/-- The zero sequence is `o(1)`. -/
theorem isLittleOOne_zero : IsLittleOOne (fun _ : ℕ ↦ (0 : ℝ)) := by
  rw [isLittleOOne_iff_tendsto]
  exact tendsto_const_nhds

/-- `IsLittleOOne` is closed under addition. -/
theorem IsLittleOOne.add {f g : ℕ → ℝ} (hf : IsLittleOOne f) (hg : IsLittleOOne g) :
    IsLittleOOne (fun n ↦ f n + g n) :=
  Asymptotics.IsLittleO.add hf hg

/-- `IsLittleOOne` is closed under subtraction. -/
theorem IsLittleOOne.sub {f g : ℕ → ℝ} (hf : IsLittleOOne f) (hg : IsLittleOOne g) :
    IsLittleOOne (fun n ↦ f n - g n) :=
  Asymptotics.IsLittleO.sub hf hg

/-- `IsLittleOOne` is closed under multiplication. -/
theorem IsLittleOOne.mul {f g : ℕ → ℝ} (hf : IsLittleOOne f) (hg : IsLittleOOne g) :
    IsLittleOOne (fun n ↦ f n * g n) := by
  rw [isLittleOOne_iff] at hf hg ⊢
  simpa only [one_mul] using Asymptotics.IsLittleO.mul hf hg

/-- `IsLittleOOne` is closed under constant scalar multiplication. -/
theorem IsLittleOOne.const_mul (c : ℝ) {f : ℕ → ℝ} (hf : IsLittleOOne f) :
    IsLittleOOne (fun n ↦ c * f n) :=
  Asymptotics.IsLittleO.const_mul_left hf c

/-- `IsLittleOOne` is closed under positive natural-number powers. -/
theorem IsLittleOOne.pow {f : ℕ → ℝ} (hf : IsLittleOOne f) {m : ℕ} (hm : 0 < m) :
    IsLittleOOne (fun n ↦ f n ^ m) := by
  rw [isLittleOOne_iff_tendsto] at hf ⊢
  have h0 : (0 : ℝ) ^ m = 0 := zero_pow hm.ne'
  rw [← h0]
  exact hf.pow m

/-- `IsLittleOOne` is preserved under taking absolute values. -/
theorem IsLittleOOne.abs {f : ℕ → ℝ} (hf : IsLittleOOne f) :
    IsLittleOOne (fun n ↦ |f n|) := by
  rw [isLittleOOne_iff_tendsto] at hf ⊢
  simpa using hf.abs

/-- `IsLittleOOne` is downward-closed under eventual pointwise domination of absolute values. -/
theorem IsLittleOOne.of_le {f g : ℕ → ℝ} (hfg : ∀ᶠ n in atTop, |f n| ≤ |g n|)
    (hg : IsLittleOOne g) : IsLittleOOne f := by
  rw [isLittleOOne_iff_forall_pos] at hg ⊢
  rw [eventually_atTop] at hfg
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hfg
  obtain ⟨N₂, hN₂⟩ := hg ε hε
  exact ⟨max N₁ N₂, fun n hn ↦
    lt_of_le_of_lt (hN₁ n (le_of_max_le_left hn)) (hN₂ n (le_of_max_le_right hn))⟩

/-- Any `o(1)` sequence is `O(1)`. -/
theorem IsLittleOOne.isBigO_one {f : ℕ → ℝ} (hf : IsLittleOOne f) :
    IsBigO f (fun _ : ℕ ↦ (1 : ℝ)) :=
  Asymptotics.IsLittleO.isBigO hf

/-- The zero sequence is polynomially bounded. -/
theorem isPoly_zero : IsPoly (fun _ : ℕ ↦ (0 : ℝ)) :=
  ⟨1, 0, 0, zero_lt_one, fun _ _ ↦ by simp⟩

/-- Any constant sequence is polynomially bounded. -/
theorem isPoly_const (c : ℝ) : IsPoly (fun _ : ℕ ↦ c) :=
  ⟨|c| + 1, 0, 0, by positivity, fun _ _ ↦ by simp [le_add_of_nonneg_right zero_le_one]⟩

/-- The identity sequence `n ↦ (n : ℝ)` is polynomially bounded. -/
theorem isPoly_id : IsPoly (fun n : ℕ ↦ (n : ℝ)) :=
  ⟨1, 1, 0, zero_lt_one, fun n _ ↦ by simp⟩

/-- Every monomial `n ↦ (n : ℝ) ^ k` is polynomially bounded. -/
theorem isPoly_pow (k : ℕ) : IsPoly (fun n : ℕ ↦ (n : ℝ) ^ k) :=
  ⟨1, k, 0, zero_lt_one, fun n _ ↦ by
    have hnonneg : 0 ≤ (n : ℝ) ^ k := by positivity
    simp [abs_of_nonneg hnonneg]⟩

/-- `IsPoly` is closed under addition. -/
theorem IsPoly.add {f g : ℕ → ℝ} (hf : IsPoly f) (hg : IsPoly g) :
    IsPoly (fun n ↦ f n + g n) := by
  obtain ⟨C₁, k₁, N₁, hC₁, hf'⟩ := hf
  obtain ⟨C₂, k₂, N₂, hC₂, hg'⟩ := hg
  refine ⟨C₁ + C₂, max k₁ k₂, max (max N₁ N₂) 1, add_pos hC₁ hC₂, fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) (le_of_max_le_left hn)
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) (le_of_max_le_left hn)
  have hone : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_max_le_right hn
  have hp1 : (n : ℝ) ^ k₁ ≤ (n : ℝ) ^ max k₁ k₂ := pow_le_pow_right₀ hone (le_max_left _ _)
  have hp2 : (n : ℝ) ^ k₂ ≤ (n : ℝ) ^ max k₁ k₂ := pow_le_pow_right₀ hone (le_max_right _ _)
  calc |f n + g n| ≤ |f n| + |g n| := abs_add_le _ _
    _ ≤ C₁ * (n : ℝ) ^ k₁ + C₂ * (n : ℝ) ^ k₂ := add_le_add (hf' n hn1) (hg' n hn2)
    _ ≤ C₁ * (n : ℝ) ^ max k₁ k₂ + C₂ * (n : ℝ) ^ max k₁ k₂ :=
        add_le_add (mul_le_mul_of_nonneg_left hp1 hC₁.le)
          (mul_le_mul_of_nonneg_left hp2 hC₂.le)
    _ = (C₁ + C₂) * (n : ℝ) ^ max k₁ k₂ := by ring

/-- `IsPoly` is closed under multiplication. -/
theorem IsPoly.mul {f g : ℕ → ℝ} (hf : IsPoly f) (hg : IsPoly g) :
    IsPoly (fun n ↦ f n * g n) := by
  obtain ⟨C₁, k₁, N₁, hC₁, hf'⟩ := hf
  obtain ⟨C₂, k₂, N₂, hC₂, hg'⟩ := hg
  refine ⟨C₁ * C₂, k₁ + k₂, max N₁ N₂, mul_pos hC₁ hC₂, fun n hn ↦ ?_⟩
  calc |f n * g n| = |f n| * |g n| := abs_mul _ _
    _ ≤ (C₁ * (n : ℝ) ^ k₁) * (C₂ * (n : ℝ) ^ k₂) :=
        mul_le_mul (hf' n (le_of_max_le_left hn)) (hg' n (le_of_max_le_right hn))
          (abs_nonneg _) (by positivity)
    _ = (C₁ * C₂) * (n : ℝ) ^ (k₁ + k₂) := by rw [pow_add]; ring

/-- `IsPoly` is closed under constant scalar multiplication. -/
theorem IsPoly.const_mul (c : ℝ) {f : ℕ → ℝ} (hf : IsPoly f) :
    IsPoly (fun n ↦ c * f n) := by
  simpa using (isPoly_const c).mul hf

/-- `IsPoly` is closed under natural-number powers. -/
theorem IsPoly.pow {f : ℕ → ℝ} (hf : IsPoly f) (m : ℕ) :
    IsPoly (fun n ↦ f n ^ m) := by
  induction m with
  | zero => simpa using isPoly_const 1
  | succ m ih =>
      simpa [pow_succ] using ih.mul hf

/-- `IsPoly` is preserved under taking absolute values. -/
theorem IsPoly.abs {f : ℕ → ℝ} (hf : IsPoly f) :
    IsPoly (fun n ↦ |f n|) := by
  obtain ⟨C, k, N, hC, hf'⟩ := hf
  exact ⟨C, k, N, hC, fun n hn ↦ by simpa [abs_abs] using hf' n hn⟩

/-- `IsPoly` is downward-closed under eventual pointwise domination of absolute values. -/
theorem IsPoly.of_le {f g : ℕ → ℝ} (hfg : ∀ᶠ n in atTop, |f n| ≤ |g n|) (hg : IsPoly g) :
    IsPoly f := by
  rw [eventually_atTop] at hfg
  obtain ⟨N₁, hN₁⟩ := hfg
  obtain ⟨C, k, N₂, hC, hg'⟩ := hg
  exact ⟨C, k, max N₁ N₂, hC, fun n hn ↦
    le_trans (hN₁ n (le_of_max_le_left hn)) (hg' n (le_of_max_le_right hn))⟩

/-- `IsPoly` is downward-closed under `IsBigO`. -/
theorem IsPoly.of_isBigO {f g : ℕ → ℝ} (hfg : IsBigO f g) (hg : IsPoly g) :
    IsPoly f := by
  rw [isPoly_iff_exists_isBigO] at hg ⊢
  obtain ⟨k, hgk⟩ := hg
  exact ⟨k, hfg.trans hgk⟩

/-- `IsPoly` is closed under precomposition with polynomially bounded `s : ℕ → ℕ`. -/
theorem IsPoly.comp_nat {f : ℕ → ℝ} {s : ℕ → ℕ} (hf : IsPoly f)
    (hs : IsPoly (fun n ↦ (s n : ℝ))) : IsPoly (fun n ↦ f (s n)) := by
  obtain ⟨Cf, kf, Nf, hCf, hf'⟩ := hf
  obtain ⟨Cs, ks, Ns, hCs, hs'⟩ := hs
  let MfNN : NNReal := (Finset.range Nf).sup (fun m ↦ ‖f m‖₊)
  let Mf : ℝ := (MfNN : ℝ)
  have hC_pos : 0 < Cf * (max Cs 1) ^ kf + Mf + 1 := by positivity
  refine ⟨Cf * (max Cs 1) ^ kf + Mf + 1, ks * kf, max Ns 1, hC_pos, fun n hn ↦ ?_⟩
  have hns : Ns ≤ n := le_of_max_le_left hn
  have hone : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_max_le_right hn
  have hpow_ge_one : (1 : ℝ) ≤ (n : ℝ) ^ (ks * kf) := one_le_pow₀ hone
  by_cases hge : Nf ≤ s n
  · have hsn_le : (s n : ℝ) ≤ max Cs 1 * (n : ℝ) ^ ks := by
      have h := hs' n hns
      rw [abs_of_nonneg (Nat.cast_nonneg _)] at h
      exact le_trans h (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hmain : |f (s n)| ≤ Cf * (max Cs 1) ^ kf * (n : ℝ) ^ (ks * kf) := by
      calc |f (s n)| ≤ Cf * (s n : ℝ) ^ kf := hf' (s n) hge
        _ ≤ Cf * (max Cs 1 * (n : ℝ) ^ ks) ^ kf :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Nat.cast_nonneg _) hsn_le kf) hCf.le
        _ = Cf * (max Cs 1) ^ kf * (n : ℝ) ^ (ks * kf) := by
            rw [mul_pow, ← pow_mul]; ring
    have hnonneg : 0 ≤ (Mf + 1) * (n : ℝ) ^ (ks * kf) := by positivity
    calc |f (s n)| ≤ Cf * (max Cs 1) ^ kf * (n : ℝ) ^ (ks * kf) := hmain
      _ ≤ Cf * (max Cs 1) ^ kf * (n : ℝ) ^ (ks * kf) + (Mf + 1) * (n : ℝ) ^ (ks * kf) :=
          le_add_of_nonneg_right hnonneg
      _ = (Cf * (max Cs 1) ^ kf + Mf + 1) * (n : ℝ) ^ (ks * kf) := by ring
  · push Not at hge
    have hmem : s n ∈ Finset.range Nf := Finset.mem_range.mpr hge
    have hfin : |f (s n)| ≤ Mf := by
      have hle : ‖f (s n)‖₊ ≤ MfNN := Finset.le_sup (f := fun m ↦ ‖f m‖₊) hmem
      exact_mod_cast hle
    have hMf_le : Mf ≤ (Cf * (max Cs 1) ^ kf + Mf + 1) * (n : ℝ) ^ (ks * kf) := by
      calc Mf = Mf * 1 := (mul_one Mf).symm
        _ ≤ (Cf * (max Cs 1) ^ kf + Mf + 1) * (n : ℝ) ^ (ks * kf) :=
            mul_le_mul (by linarith [show 0 ≤ Cf * (max Cs 1) ^ kf by positivity])
              hpow_ge_one zero_le_one (by positivity)
    exact le_trans hfin hMf_le

/-- The zero sequence is polylogarithmically bounded. -/
theorem isPolylog_zero : IsPolylog (fun _ : ℕ ↦ (0 : ℝ)) :=
  ⟨1, 0, 0, zero_lt_one, fun _ _ ↦ by simp⟩

/-- Any constant sequence is polylogarithmically bounded. -/
theorem isPolylog_const (c : ℝ) : IsPolylog (fun _ : ℕ ↦ c) :=
  ⟨|c| + 1, 0, 0, by positivity, fun _ _ ↦ by simp [le_add_of_nonneg_right zero_le_one]⟩

/-- The natural logarithm `n ↦ Real.log n` is polylogarithmically bounded. -/
theorem isPolylog_log : IsPolylog (fun n : ℕ ↦ Real.log n) := by
  refine ⟨1, 1, 1, zero_lt_one, fun n hn ↦ ?_⟩
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  simp [abs_of_nonneg hlog]

/-- The base-2 logarithm `n ↦ Real.logb 2 n` is polylogarithmically bounded. -/
theorem isPolylog_logb_two : IsPolylog (fun n : ℕ ↦ Real.logb 2 n) := by
  rw [isPolylog_iff_logb_two]
  refine ⟨1, 1, 1, zero_lt_one, fun n hn ↦ ?_⟩
  have hlog : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  simp [abs_of_nonneg hlog]

/-- Every polylogarithm `n ↦ (Real.log n) ^ k` is polylogarithmically bounded. -/
theorem isPolylog_log_pow (k : ℕ) : IsPolylog (fun n : ℕ ↦ (Real.log n) ^ k) := by
  refine ⟨1, k, 1, zero_lt_one, fun n hn ↦ ?_⟩
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hpow : 0 ≤ (Real.log n) ^ k := pow_nonneg hlog k
  simp [abs_of_nonneg hpow]

/-- `IsPolylog` is closed under addition. -/
theorem IsPolylog.add {f g : ℕ → ℝ} (hf : IsPolylog f) (hg : IsPolylog g) :
    IsPolylog (fun n ↦ f n + g n) := by
  obtain ⟨C₁, k₁, N₁, hC₁, hf'⟩ := hf
  obtain ⟨C₂, k₂, N₂, hC₂, hg'⟩ := hg
  let k := max k₁ k₂
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_pos : 0 < (C₁ + C₂) * (max (Real.log 2)⁻¹ 1) ^ k := by positivity
  refine ⟨(C₁ + C₂) * (max (Real.log 2)⁻¹ 1) ^ k, k, max (max N₁ N₂) 2, hC_pos, fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) (le_of_max_le_left hn)
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) (le_of_max_le_left hn)
  have hn2' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_max_le_right hn
  have hlog_ge : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2'
  have hlog_nonneg : 0 ≤ Real.log n := le_trans hlog2.le hlog_ge
  let M := max (Real.log 2)⁻¹ 1
  have hM_ge_one : 1 ≤ M := le_max_right _ _
  have hMlog_ge_one : 1 ≤ M * Real.log n := by
    calc (1 : ℝ) = (Real.log 2)⁻¹ * Real.log 2 := (inv_mul_cancel₀ hlog2.ne').symm
      _ ≤ M * Real.log n :=
          mul_le_mul (le_max_left _ _) hlog_ge hlog2.le (by positivity)
  have hp1 : (Real.log n) ^ k₁ ≤ (M * Real.log n) ^ k := by
    calc (Real.log n) ^ k₁ = 1 ^ k₁ * (Real.log n) ^ k₁ := by simp
      _ ≤ M ^ k₁ * (Real.log n) ^ k₁ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one hM_ge_one k₁)
            (pow_nonneg hlog_nonneg k₁)
      _ = (M * Real.log n) ^ k₁ := (mul_pow M (Real.log n) k₁).symm
      _ ≤ (M * Real.log n) ^ k := pow_le_pow_right₀ hMlog_ge_one (le_max_left _ _)
  have hp2 : (Real.log n) ^ k₂ ≤ (M * Real.log n) ^ k := by
    calc (Real.log n) ^ k₂ = 1 ^ k₂ * (Real.log n) ^ k₂ := by simp
      _ ≤ M ^ k₂ * (Real.log n) ^ k₂ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one hM_ge_one k₂)
            (pow_nonneg hlog_nonneg k₂)
      _ = (M * Real.log n) ^ k₂ := (mul_pow M (Real.log n) k₂).symm
      _ ≤ (M * Real.log n) ^ k := pow_le_pow_right₀ hMlog_ge_one (le_max_right _ _)
  calc |f n + g n| ≤ |f n| + |g n| := abs_add_le _ _
    _ ≤ C₁ * (Real.log n) ^ k₁ + C₂ * (Real.log n) ^ k₂ := add_le_add (hf' n hn1) (hg' n hn2)
    _ ≤ C₁ * (M * Real.log n) ^ k + C₂ * (M * Real.log n) ^ k :=
        add_le_add (mul_le_mul_of_nonneg_left hp1 hC₁.le)
          (mul_le_mul_of_nonneg_left hp2 hC₂.le)
    _ = ((C₁ + C₂) * M ^ k) * (Real.log n) ^ k := by rw [mul_pow]; ring

/-- `IsPolylog` is closed under multiplication. -/
theorem IsPolylog.mul {f g : ℕ → ℝ} (hf : IsPolylog f) (hg : IsPolylog g) :
    IsPolylog (fun n ↦ f n * g n) := by
  obtain ⟨C₁, k₁, N₁, hC₁, hf'⟩ := hf
  obtain ⟨C₂, k₂, N₂, hC₂, hg'⟩ := hg
  refine ⟨C₁ * C₂, k₁ + k₂, max (max N₁ N₂) 1, mul_pos hC₁ hC₂, fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) (le_of_max_le_left hn)
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) (le_of_max_le_left hn)
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast le_of_max_le_right hn)
  calc |f n * g n| = |f n| * |g n| := abs_mul _ _
    _ ≤ (C₁ * (Real.log n) ^ k₁) * (C₂ * (Real.log n) ^ k₂) :=
        mul_le_mul (hf' n hn1) (hg' n hn2) (abs_nonneg _) (mul_nonneg hC₁.le (pow_nonneg hlog k₁))
    _ = (C₁ * C₂) * (Real.log n) ^ (k₁ + k₂) := by rw [pow_add]; ring

/-- `IsPolylog` is closed under constant scalar multiplication. -/
theorem IsPolylog.const_mul (c : ℝ) {f : ℕ → ℝ} (hf : IsPolylog f) :
    IsPolylog (fun n ↦ c * f n) := by
  simpa using (isPolylog_const c).mul hf

/-- `IsPolylog` is closed under natural-number powers. -/
theorem IsPolylog.pow {f : ℕ → ℝ} (hf : IsPolylog f) (m : ℕ) :
    IsPolylog (fun n ↦ f n ^ m) := by
  induction m with
  | zero => simpa using isPolylog_const 1
  | succ m ih =>
      simpa [pow_succ] using ih.mul hf

/-- `IsPolylog` is preserved under taking absolute values. -/
theorem IsPolylog.abs {f : ℕ → ℝ} (hf : IsPolylog f) :
    IsPolylog (fun n ↦ |f n|) := by
  obtain ⟨C, k, N, hC, hf'⟩ := hf
  exact ⟨C, k, N, hC, fun n hn ↦ by simpa [abs_abs] using hf' n hn⟩

/-- `IsPolylog` is downward-closed under eventual pointwise domination of absolute values. -/
theorem IsPolylog.of_le {f g : ℕ → ℝ} (hfg : ∀ᶠ n in atTop, |f n| ≤ |g n|) (hg : IsPolylog g) :
    IsPolylog f := by
  rw [eventually_atTop] at hfg
  obtain ⟨N₁, hN₁⟩ := hfg
  obtain ⟨C, k, N₂, hC, hg'⟩ := hg
  exact ⟨C, k, max N₁ N₂, hC, fun n hn ↦
    le_trans (hN₁ n (le_of_max_le_left hn)) (hg' n (le_of_max_le_right hn))⟩

/-- `IsPolylog` is downward-closed under `IsBigO`. -/
theorem IsPolylog.of_isBigO {f g : ℕ → ℝ} (hfg : IsBigO f g) (hg : IsPolylog g) :
    IsPolylog f := by
  rw [isPolylog_iff_exists_isBigO] at hg ⊢
  obtain ⟨k, hgk⟩ := hg
  exact ⟨k, hfg.trans hgk⟩

/-- The zero sequence is subpolynomially bounded. -/
theorem isSubpoly_zero : IsSubpoly (fun _ : ℕ ↦ (0 : ℝ)) := fun ε _ ↦
  ⟨0, fun n _ ↦ by simp [Real.rpow_nonneg (Nat.cast_nonneg n) ε]⟩

/-- Any constant sequence is subpolynomially bounded. -/
theorem isSubpoly_const (c : ℝ) : IsSubpoly (fun _ : ℕ ↦ c) := by
  intro ε hε
  refine ⟨max 1 (Nat.ceil ((|c| + 1) ^ (1 / ε))), fun n hn ↦ ?_⟩
  have hceil : ((|c| + 1) ^ (1 / ε)) ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_of_max_le_right hn)
  have hpow : |c| + 1 ≤ (n : ℝ) ^ ε := by
    calc |c| + 1 = ((|c| + 1) ^ (1 / ε)) ^ ε := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hε.ne', Real.rpow_one]
      _ ≤ (n : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hceil hε.le
  exact le_trans (le_add_of_nonneg_right zero_le_one) hpow

/-- `IsSubpoly` is closed under addition. -/
theorem IsSubpoly.add {f g : ℕ → ℝ} (hf : IsSubpoly f) (hg : IsSubpoly g) :
    IsSubpoly (fun n ↦ f n + g n) := by
  intro ε hε
  obtain ⟨N₁, hf'⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨N₂, hg'⟩ := hg (ε / 2) (half_pos hε)
  obtain ⟨N₃, hN₃⟩ := (isSubpoly_const 2) (ε / 2) (half_pos hε)
  refine ⟨max (max N₁ N₂) (max N₃ 1), fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) (le_of_max_le_left hn)
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) (le_of_max_le_left hn)
  have hn3 : N₃ ≤ n := le_trans (le_max_left _ _) (le_of_max_le_right hn)
  have hpos : 0 < (n : ℝ) := by
    have h1 : 1 ≤ n := le_trans (le_max_right _ _) (le_of_max_le_right hn)
    exact_mod_cast Nat.pos_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one h1))
  have htwo : (2 : ℝ) ≤ (n : ℝ) ^ (ε / 2) := by
    simpa [abs_of_pos (by norm_num : (0 : ℝ) < 2)] using hN₃ n hn3
  calc |f n + g n| ≤ |f n| + |g n| := abs_add_le _ _
    _ ≤ (n : ℝ) ^ (ε / 2) + (n : ℝ) ^ (ε / 2) := add_le_add (hf' n hn1) (hg' n hn2)
    _ = 2 * (n : ℝ) ^ (ε / 2) := by ring
    _ ≤ (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) :=
        mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hpos.le _)
    _ = (n : ℝ) ^ (ε / 2 + ε / 2) := (Real.rpow_add hpos _ _).symm
    _ = (n : ℝ) ^ ε := by ring_nf

/-- `IsSubpoly` is closed under multiplication. -/
theorem IsSubpoly.mul {f g : ℕ → ℝ} (hf : IsSubpoly f) (hg : IsSubpoly g) :
    IsSubpoly (fun n ↦ f n * g n) := by
  intro ε hε
  obtain ⟨N₁, hf'⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨N₂, hg'⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨max (max N₁ N₂) 1, fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) (le_of_max_le_left hn)
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) (le_of_max_le_left hn)
  have hpos : 0 < (n : ℝ) := by
    have h1 : 1 ≤ n := le_of_max_le_right hn
    exact_mod_cast Nat.pos_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one h1))
  calc |f n * g n| = |f n| * |g n| := abs_mul _ _
    _ ≤ (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) :=
        mul_le_mul (hf' n hn1) (hg' n hn2) (abs_nonneg _) (Real.rpow_nonneg hpos.le _)
    _ = (n : ℝ) ^ (ε / 2 + ε / 2) := (Real.rpow_add hpos _ _).symm
    _ = (n : ℝ) ^ ε := by ring_nf

/-- `IsSubpoly` is closed under constant scalar multiplication. -/
theorem IsSubpoly.const_mul (c : ℝ) {f : ℕ → ℝ} (hf : IsSubpoly f) :
    IsSubpoly (fun n ↦ c * f n) := by
  simpa using (isSubpoly_const c).mul hf

/-- `IsSubpoly` is closed under natural-number powers. -/
theorem IsSubpoly.pow {f : ℕ → ℝ} (hf : IsSubpoly f) (m : ℕ) :
    IsSubpoly (fun n ↦ f n ^ m) := by
  induction m with
  | zero => simpa using isSubpoly_const 1
  | succ m ih =>
      simpa [pow_succ] using ih.mul hf

/-- `IsSubpoly` is preserved under taking absolute values. -/
theorem IsSubpoly.abs {f : ℕ → ℝ} (hf : IsSubpoly f) :
    IsSubpoly (fun n ↦ |f n|) := by
  intro ε hε
  obtain ⟨N, hN⟩ := hf ε hε
  exact ⟨N, fun n hn ↦ by simpa [abs_abs] using hN n hn⟩

/-- `IsSubpoly` is downward-closed under eventual pointwise domination of absolute values. -/
theorem IsSubpoly.of_le {f g : ℕ → ℝ} (hfg : ∀ᶠ n in atTop, |f n| ≤ |g n|) (hg : IsSubpoly g) :
    IsSubpoly f := by
  rw [eventually_atTop] at hfg
  obtain ⟨N₁, hN₁⟩ := hfg
  intro ε hε
  obtain ⟨N₂, hg'⟩ := hg ε hε
  exact ⟨max N₁ N₂, fun n hn ↦
    le_trans (hN₁ n (le_of_max_le_left hn)) (hg' n (le_of_max_le_right hn))⟩

/-- `IsSubpoly` is downward-closed under `IsBigO`. -/
theorem IsSubpoly.of_isBigO {f g : ℕ → ℝ} (hfg : IsBigO f g) (hg : IsSubpoly g) :
    IsSubpoly f := by
  rw [isBigO_iff_exists_pos] at hfg
  obtain ⟨C, hC, N₀, hbound⟩ := hfg
  have hCg : IsSubpoly (fun n ↦ C * g n) := hg.const_mul C
  refine hCg.of_le ?_
  rw [eventually_atTop]
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [abs_mul, abs_of_pos hC]
  exact hbound n hn

/-! ### Growth Hierarchy Implications -/

/-- Every `o(1)` sequence is polylogarithmically bounded. -/
theorem isLittleOOne_imp_isPolylog {f : ℕ → ℝ} (hf : IsLittleOOne f) :
    IsPolylog f := by
  rw [isLittleOOne_iff_forall_pos_le] at hf
  obtain ⟨N, hN⟩ := hf 1 zero_lt_one
  exact ⟨1, 0, N, zero_lt_one, fun n hn ↦ by simpa using hN n hn⟩

/-- Every polylogarithmic function is subpolynomial: `(log n) ^ k = n ^ {o(1)}`. -/
theorem isPolylog_imp_isSubpoly {f : ℕ → ℝ} (hf : IsPolylog f) :
    IsSubpoly f := by
  obtain ⟨C, k, N₀, hC, hbound⟩ := hf
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hC_sub : IsSubpoly (fun _ : ℕ ↦ C) := isSubpoly_const C
    refine hC_sub.of_le ?_
    rw [eventually_atTop]
    refine ⟨N₀, fun n hn ↦ ?_⟩
    rw [abs_of_pos hC]
    simpa using hbound n hn
  · intro ε hε
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hr_pos : 0 < ε / (k : ℝ) := div_pos hε hk_pos
    have hlog_o : (fun n : ℕ ↦ Real.log n) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (ε / (k : ℝ))) :=
      (isLittleO_log_rpow_atTop hr_pos).comp_tendsto tendsto_natCast_atTop_atTop
    have hc_pos : 0 < C⁻¹ ^ (1 / (k : ℝ)) := Real.rpow_pos_of_pos (inv_pos.mpr hC) _
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hlog_o.bound hc_pos)
    refine ⟨max (max N₀ N₁) 1, fun n hn ↦ ?_⟩
    have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) (le_of_max_le_left hn)
    have hn1 : N₁ ≤ n := le_trans (le_max_right _ _) (le_of_max_le_left hn)
    have hone : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_max_le_right hn
    have hpos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hone
    have hlog_nonneg : 0 ≤ Real.log n := Real.log_nonneg hone
    have hrpow_nonneg : 0 ≤ (n : ℝ) ^ (ε / (k : ℝ)) := Real.rpow_nonneg hpos.le _
    have hstep := hN₁ n hn1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog_nonneg,
      abs_of_nonneg hrpow_nonneg] at hstep
    have hpow_le : (Real.log n) ^ k ≤ C⁻¹ * (n : ℝ) ^ ε := by
      calc (Real.log n) ^ k
          ≤ (C⁻¹ ^ (1 / (k : ℝ)) * (n : ℝ) ^ (ε / (k : ℝ))) ^ k :=
            pow_le_pow_left₀ hlog_nonneg hstep k
        _ = (C⁻¹ ^ (1 / (k : ℝ))) ^ k * ((n : ℝ) ^ (ε / (k : ℝ))) ^ k := mul_pow _ _ k
        _ = C⁻¹ * (n : ℝ) ^ ε := by
            rw [← Real.rpow_natCast (C⁻¹ ^ (1 / (k : ℝ))) k,
              ← Real.rpow_mul (inv_nonneg.mpr hC.le), one_div_mul_cancel hk_pos.ne',
              Real.rpow_one, ← Real.rpow_natCast ((n : ℝ) ^ (ε / (k : ℝ))) k,
              ← Real.rpow_mul hpos.le, div_mul_cancel₀ ε hk_pos.ne']
    calc |f n| ≤ C * (Real.log n) ^ k := hbound n hn0
      _ ≤ C * (C⁻¹ * (n : ℝ) ^ ε) := mul_le_mul_of_nonneg_left hpow_le hC.le
      _ = (n : ℝ) ^ ε := by rw [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul]

/-- Every subpolynomial function is polynomially bounded: `n ^ {o(1)} ⊆ poly(n)`. -/
theorem isSubpoly_imp_isPoly {f : ℕ → ℝ} (hf : IsSubpoly f) :
    IsPoly f := by
  obtain ⟨N, hN⟩ := hf 1 zero_lt_one
  exact ⟨1, 1, N, zero_lt_one, fun n hn ↦ by simpa using hN n hn⟩

/-- Every polylogarithmic function is polynomially bounded: `polylog(n) ⊆ poly(n)`. -/
theorem isPolylog_imp_isPoly {f : ℕ → ℝ} (hf : IsPolylog f) :
    IsPoly f :=
  isSubpoly_imp_isPoly (isPolylog_imp_isSubpoly hf)

/-- Dividing any polylogarithmic sequence by `n ^ r` (`r > 0`) yields an `o(1)` sequence. -/
theorem IsPolylog.div_rpow_isLittleOOne {f : ℕ → ℝ} (hf : IsPolylog f) {r : ℝ} (hr : 0 < r) :
    IsLittleOOne (fun n ↦ f n / (n : ℝ) ^ r) := by
  rw [isLittleOOne_iff_forall_pos]
  have hsub : IsSubpoly f := isPolylog_imp_isSubpoly hf
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hsub (r / 2) (half_pos hr)
  obtain ⟨N₂, hN₂⟩ := (isSubpoly_const (2 / ε)) (r / 2) (half_pos hr)
  refine ⟨max (max N₁ N₂) 1, fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) (le_of_max_le_left hn)
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) (le_of_max_le_left hn)
  have hone : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_max_le_right hn
  have hpos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hone
  have hr_pos : 0 < (n : ℝ) ^ r := Real.rpow_pos_of_pos hpos r
  have hr2_pos : 0 < (n : ℝ) ^ (r / 2) := Real.rpow_pos_of_pos hpos (r / 2)
  have h1 : |f n| ≤ (n : ℝ) ^ (r / 2) := hN₁ n hn1
  have h2 : 2 / ε ≤ (n : ℝ) ^ (r / 2) := by
    have hstep := hN₂ n hn2
    rwa [abs_of_pos (div_pos zero_lt_two hε)] at hstep
  have hlt : (n : ℝ) ^ (r / 2) < ε * (n : ℝ) ^ r := by
    have hle : 2 ≤ ε * (n : ℝ) ^ (r / 2) := (div_le_iff₀' hε).mp h2
    have hmul : 1 < ε * (n : ℝ) ^ (r / 2) := by linarith
    calc (n : ℝ) ^ (r / 2) = 1 * (n : ℝ) ^ (r / 2) := (one_mul _).symm
      _ < (ε * (n : ℝ) ^ (r / 2)) * (n : ℝ) ^ (r / 2) :=
          mul_lt_mul_of_pos_right hmul hr2_pos
      _ = ε * ((n : ℝ) ^ (r / 2) * (n : ℝ) ^ (r / 2)) := by ring
      _ = ε * (n : ℝ) ^ r := by
          rw [← Real.rpow_add hpos, add_halves]
  rw [abs_div, abs_of_pos hr_pos, div_lt_iff₀ hr_pos]
  exact lt_of_le_of_lt h1 hlt

/-! ### Non-Vacuity and Strict Separation Witnesses -/

/-- Non-vacuity witness for `IsPoly`: `n ↦ (n : ℝ) ^ 2` is polynomially bounded. -/
theorem exists_isPoly_witness : ∃ f : ℕ → ℝ, IsPoly f :=
  ⟨fun n ↦ (n : ℝ) ^ 2, isPoly_pow 2⟩

/-- Non-vacuity witness for `IsPolylog`: `n ↦ (Real.log n) ^ 2` is polylogarithmic. -/
theorem exists_isPolylog_witness : ∃ f : ℕ → ℝ, IsPolylog f :=
  ⟨fun n ↦ (Real.log n) ^ 2, isPolylog_log_pow 2⟩

/-- Non-vacuity witness for `IsSubpoly`: `n ↦ Real.log n` is subpolynomial. -/
theorem exists_isSubpoly_witness : ∃ f : ℕ → ℝ, IsSubpoly f :=
  ⟨fun n ↦ Real.log n, isPolylog_imp_isSubpoly isPolylog_log⟩

/-- Non-vacuity witness for `IsLittleOOne`: `n ↦ 1 / ((n : ℝ) + 1)` is `o(1)`. -/
theorem exists_isLittleOOne_witness : ∃ f : ℕ → ℝ, IsLittleOOne f := by
  refine ⟨fun n ↦ 1 / ((n : ℝ) + 1), ?_⟩
  rw [isLittleOOne_iff_forall_pos]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hden : 0 < (n : ℝ) + 1 := by positivity
  rw [abs_of_pos (by positivity), div_lt_iff₀ hden]
  have h1 : 1 < ε * ((N : ℝ) + 1) := by
    have hlt : 1 / ε < (N : ℝ) + 1 := lt_trans hN (lt_add_one _)
    exact (div_lt_iff₀' hε).mp hlt
  have h2 : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
  exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left h2 hε.le)

/-- Strict separation `IsPoly \ IsSubpoly`: `n ↦ (n : ℝ)` is polynomial but not `n ^ {o(1)}`. -/
theorem exists_isPoly_not_isSubpoly_witness :
    ∃ f : ℕ → ℝ, IsPoly f ∧ ¬ IsSubpoly f := by
  refine ⟨fun n : ℕ ↦ (n : ℝ), isPoly_id, fun hsub ↦ ?_⟩
  obtain ⟨N, hN⟩ := hsub (1 / 2) (by norm_num)
  let n := max N 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hn_gt_one : (1 : ℝ) < (n : ℝ) := by exact_mod_cast show 1 < n by omega
  have hle : (n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
    simpa [abs_of_pos hn_pos] using hN n (le_max_left _ _)
  have hlt : (n : ℝ) ^ ((1 : ℝ) / 2) < (n : ℝ) ^ (1 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt hn_gt_one (by norm_num)
  rw [Real.rpow_one] at hlt
  linarith

/-- Strict separation `IsSubpoly \ IsPolylog`: `n ↦ Real.exp (Real.sqrt (Real.log (n + 1)))`
is `n ^ {o(1)}` but not `polylog(n)`. -/
theorem exists_isSubpoly_not_isPolylog_witness :
    ∃ f : ℕ → ℝ, IsSubpoly f ∧ ¬ IsPolylog f := by
  let f : ℕ → ℝ := fun n ↦ Real.exp (Real.sqrt (Real.log ((n : ℝ) + 1)))
  refine ⟨f, ?_, ?_⟩
  · -- Step 1: Show `f n = exp (sqrt (log (n + 1)))` is subpolynomial.
    intro ε hε
    refine ⟨max 3 (Nat.ceil (Real.exp (2 / ε ^ 2)) + 1), fun n hn ↦ ?_⟩
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_max_le_left hn
    have hpos : (0 : ℝ) < (n : ℝ) := by linarith
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hlog_add_le : Real.log ((n : ℝ) + 1) ≤ 2 * Real.log (n : ℝ) := by
      have hsq : (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by nlinarith
      calc Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) ^ 2) :=
            Real.log_le_log (by linarith) hsq
        _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
    have hexp_le : Real.exp (2 / ε ^ 2) ≤ (n : ℝ) := by
      have hceil : Real.exp (2 / ε ^ 2) ≤ (Nat.ceil (Real.exp (2 / ε ^ 2)) : ℝ) := Nat.le_ceil _
      have hle_n : (Nat.ceil (Real.exp (2 / ε ^ 2)) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (Nat.le_succ _) (le_of_max_le_right hn)
      exact le_trans hceil hle_n
    have h2_le : 2 / ε ^ 2 ≤ Real.log (n : ℝ) := by
      rw [← Real.log_exp (2 / ε ^ 2)]
      exact Real.log_le_log (Real.exp_pos _) hexp_le
    have hsq_bound : 2 * Real.log (n : ℝ) ≤ (ε * Real.log (n : ℝ)) ^ 2 := by
      have hmul : 2 ≤ ε ^ 2 * Real.log (n : ℝ) := (div_le_iff₀' (sq_pos_of_pos hε)).mp h2_le
      calc 2 * Real.log (n : ℝ) ≤ (ε ^ 2 * Real.log (n : ℝ)) * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_right hmul hlog_pos.le
        _ = (ε * Real.log (n : ℝ)) ^ 2 := by ring
    have hsqrt_le : Real.sqrt (Real.log ((n : ℝ) + 1)) ≤ ε * Real.log (n : ℝ) := by
      calc Real.sqrt (Real.log ((n : ℝ) + 1))
          ≤ Real.sqrt ((ε * Real.log (n : ℝ)) ^ 2) :=
            Real.sqrt_le_sqrt (le_trans hlog_add_le hsq_bound)
        _ = ε * Real.log (n : ℝ) := Real.sqrt_sq (mul_nonneg hε.le hlog_pos.le)
    rw [abs_of_pos (Real.exp_pos _), Real.rpow_def_of_pos hpos, mul_comm]
    exact Real.exp_le_exp.mpr hsqrt_le
  · -- Step 2: Refute any polylogarithmic bound `C * (log n) ^ k` using `u ^ (2k) = o(exp u)`.
    rintro ⟨C, k, N, hC, hbound⟩
    have hc_pos : 0 < (2 * C)⁻¹ := inv_pos.mpr (by positivity)
    have ho := (isLittleO_rpow_exp_atTop ((2 * k : ℕ) : ℝ)).bound hc_pos
    obtain ⟨X, hX⟩ := eventually_atTop.mp ho
    let n := max N (max 3 (Nat.ceil (Real.exp (X ^ 2)) + 1))
    have hnN : N ≤ n := le_max_left _ _
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_max_le_left (le_max_right _ _)
    have hexpX : Real.exp (X ^ 2) ≤ (n : ℝ) := by
      have hceil : Real.exp (X ^ 2) ≤ (Nat.ceil (Real.exp (X ^ 2)) : ℝ) := Nat.le_ceil _
      have hle_n : (Nat.ceil (Real.exp (X ^ 2)) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (Nat.le_succ _) (le_of_max_le_right (le_max_right _ _))
      exact le_trans hceil hle_n
    have hlog_ge_X2 : X ^ 2 ≤ Real.log (n : ℝ) := by
      rw [← Real.log_exp (X ^ 2)]
      exact Real.log_le_log (Real.exp_pos _) hexpX
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    let u := Real.sqrt (Real.log (n : ℝ))
    have hu_pos : 0 < u := Real.sqrt_pos.mpr hlog_pos
    have hu_ge_X : X ≤ u := le_trans (le_abs_self X)
      (by simpa [u, Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hlog_ge_X2)
    have hu_sq : u ^ 2 = Real.log (n : ℝ) := Real.sq_sqrt hlog_pos.le
    have hu_bound := hX u hu_ge_X
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hu_pos.le _), abs_of_pos (Real.exp_pos _)] at hu_bound
    have hpow_eq : (Real.log (n : ℝ)) ^ k = u ^ ((2 * k : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, ← hu_sq, ← pow_mul, mul_comm 2 k]
    have hupper : C * (Real.log (n : ℝ)) ^ k < Real.exp u := by
      calc C * (Real.log (n : ℝ)) ^ k
          = C * u ^ ((2 * k : ℕ) : ℝ) := by rw [hpow_eq]
        _ ≤ C * ((2 * C)⁻¹ * Real.exp u) := mul_le_mul_of_nonneg_left hu_bound hC.le
        _ = (1 / 2) * Real.exp u := by field_simp
        _ < Real.exp u := by linarith [Real.exp_pos u]
    have hlower : Real.exp u ≤ C * (Real.log (n : ℝ)) ^ k := by
      have hlog_mono : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
        Real.log_le_log (by linarith) (by linarith)
      have hu_le : u ≤ Real.sqrt (Real.log ((n : ℝ) + 1)) := Real.sqrt_le_sqrt hlog_mono
      calc Real.exp u ≤ f n := Real.exp_le_exp.mpr hu_le
        _ = |f n| := (abs_of_pos (Real.exp_pos _)).symm
        _ ≤ C * (Real.log (n : ℝ)) ^ k := hbound n hnN
    linarith

/-- Strict separation `IsPolylog \ IsLittleOOne`: the constant sequence `1` is polylogarithmic
but not `o(1)`. -/
theorem exists_isPolylog_not_isLittleOOne_witness :
    ∃ f : ℕ → ℝ, IsPolylog f ∧ ¬ IsLittleOOne f := by
  refine ⟨fun _ : ℕ ↦ (1 : ℝ), isPolylog_const 1, fun ho ↦ ?_⟩
  rw [isLittleOOne_iff_tendsto] at ho
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) ho)

end Computability

