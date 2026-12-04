/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Filter.IdealConvergence
public import PaperLib.Order.Filter.Summable
public import PaperLib.Order.IdealConvergence
public import PaperLib.SetTheory.Combinatorics.CantorIdeal.Basic
public import Mathlib.Order.Ideal
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Mazur's Summable Ideals via `Filter.summableFilter`

This module develops under standard Lean axioms the ideal-theoretic properties of Mazur's summable
ideals `(Filter.summableFilter d).toIdeal` on arbitrary index types `α` (`d : α → ℝ`), building
directly on `Filter.summableFilter` (`PaperLib.Order.Filter.Summable`), `Filter.toIdeal`
(`PaperLib.Order.IdealConvergence`), `PaperLib.SetTheory.CantorIdeal.summableIdeal`
(`PaperLib.SetTheory.Combinatorics.CantorIdeal.Basic`), and `Order.Ideal.IsPseudoInterPIdeal` /
`Order.Ideal.IsTallIdeal` (`PaperLib.Order.Filter.IdealConvergence`).

## Main declarations

* `Order.Ideal.mem_toIdeal_summableFilter_iff`,
  `Order.Ideal.mem_toIdeal_summableFilter_iff_indicator`,
  `Order.Ideal.coe_toIdeal_summableFilter_nat`: subtype and indicator membership
  characterizations for `(Filter.summableFilter d).toIdeal` and exact identification with
  `PaperLib.SetTheory.CantorIdeal.summableIdeal` on `ℕ`.
* `Order.Ideal.toIdeal_cofinite_le_summableFilter`, `Order.Ideal.toIdeal_summableFilter_eq_top_iff`,
  `Order.Ideal.isProper_toIdeal_summableFilter_iff`,
  `Order.Ideal.isFree_toFilter_toIdeal_summableFilter_iff`,
  `Order.Ideal.toIdeal_summableFilter_abs`: cofinite inclusion, properness and freeness criteria
  via `¬ Summable d`, and absolute-value invariance.
* `Order.Ideal.toIdeal_summableFilter_le_of_le`,
  `Order.Ideal.toIdeal_summableFilter_le_of_cofinite_le`,
  `Order.Ideal.toIdeal_summableFilter_eq_of_cofinite_bounds`: pointwise and cofinite weight
  domination comparisons.
* `Order.Ideal.isPIdeal_toIdeal_summableFilter`,
  `Order.Ideal.isTall_toIdeal_summableFilter_of_tendsto_cofinite`: Mazur's theorem that every
  summable ideal `(Filter.summableFilter d).toIdeal` on an arbitrary index type `α` is a P-ideal,
  and cofinite vanishing of weights implies tallness.
-/

public section

open scoped Topology
open Filter Function Set
open PaperLib.SetTheory.CantorIdeal

namespace Order.Ideal

section SummableIdeal

variable {α : Type*}

private lemma indicator_abs_nonneg (A : Set α) (d : α → ℝ) (x : α) :
    0 ≤ A.indicator (fun y ↦ |d y|) x := by
  by_cases hx : x ∈ A <;> simp [hx]

/-- A subset `A : Set α` belongs to `(Filter.summableFilter d).toIdeal` if and only if
`fun n : A ↦ d n` is summable. -/
@[grind =]
theorem mem_toIdeal_summableFilter_iff {d : α → ℝ} {A : Set α} :
    A ∈ (Filter.summableFilter d).toIdeal ↔ Summable (fun n : A ↦ d n) := by
  rw [Filter.mem_toIdeal_iff, Filter.mem_summableFilter_iff, compl_compl]

/-- Indicator characterization of membership in `(Filter.summableFilter d).toIdeal`. -/
theorem mem_toIdeal_summableFilter_iff_indicator {d : α → ℝ} {A : Set α} :
    A ∈ (Filter.summableFilter d).toIdeal ↔ Summable (A.indicator d) := by
  rw [Filter.mem_toIdeal_iff, Filter.mem_summableFilter_iff_indicator, compl_compl]

/-- On `ℕ`, the carrier of `(Filter.summableFilter d).toIdeal` coincides with
`PaperLib.SetTheory.CantorIdeal.summableIdeal d`.
-/
theorem coe_toIdeal_summableFilter_nat (d : ℕ → ℝ) :
    ((Filter.summableFilter d).toIdeal : Set (Set ℕ)) = summableIdeal d := by
  ext A
  rw [SetLike.mem_coe, mem_toIdeal_summableFilter_iff, mem_summableIdeal_iff]

/-- Every finite subset belongs to `(Filter.summableFilter d).toIdeal`. -/
theorem toIdeal_cofinite_le_summableFilter (d : α → ℝ) :
    (Filter.cofinite : Filter α).toIdeal ≤ (Filter.summableFilter d).toIdeal :=
  Filter.toIdeal_le_toIdeal_iff.mpr (Filter.summableFilter_le_cofinite d)

/-- `(Filter.summableFilter d).toIdeal` is the improper top ideal if and only if `d` is summable on
all of `α`. -/
theorem toIdeal_summableFilter_eq_top_iff {d : α → ℝ} :
    (Filter.summableFilter d).toIdeal = ⊤ ↔ Summable d := by
  rw [← Filter.toIdeal_bot, Filter.toIdeal_injective.eq_iff, Filter.summableFilter_eq_bot_iff]

/-- `(Filter.summableFilter d).toIdeal` is proper if and only if `d` is not summable on `α`. -/
theorem isProper_toIdeal_summableFilter_iff {d : α → ℝ} :
    (Filter.summableFilter d).toIdeal.IsProper ↔ ¬ Summable d := by
  rw [Filter.isProper_toIdeal_iff, Filter.neBot_summableFilter_iff]

/-- The dual filter of `(Filter.summableFilter d).toIdeal` is free (`Filter.IsFree`) if and only
if `d` is not summable on `α`. -/
theorem isFree_toFilter_toIdeal_summableFilter_iff {d : α → ℝ} :
    ((Filter.summableFilter d).toIdeal).toFilter.IsFree ↔ ¬ Summable d := by
  rw [Filter.toFilter_toIdeal, Filter.isFree_summableFilter_iff]

/-- Replacing weights by their absolute values leaves `(Filter.summableFilter d).toIdeal`
unchanged. -/
theorem toIdeal_summableFilter_abs (d : α → ℝ) :
    (Filter.summableFilter (fun n ↦ |d n|)).toIdeal = (Filter.summableFilter d).toIdeal := by
  rw [Filter.summableFilter_abs]

/-- Pointwise domination `|d₂ n| ≤ C * |d₁ n|` gives
`(Filter.summableFilter d₁).toIdeal ≤ (Filter.summableFilter d₂).toIdeal`. -/
theorem toIdeal_summableFilter_le_of_le {d₁ d₂ : α → ℝ} {C : ℝ}
    (h : ∀ n, |d₂ n| ≤ C * |d₁ n|) :
    (Filter.summableFilter d₁).toIdeal ≤ (Filter.summableFilter d₂).toIdeal := by
  rw [← toIdeal_summableFilter_abs d₁, ← toIdeal_summableFilter_abs d₂]
  intro A hA
  rw [mem_toIdeal_summableFilter_iff_indicator] at hA ⊢
  let K : ℝ := max C 0
  refine Summable.of_nonneg_of_le (indicator_abs_nonneg A d₂) (fun x ↦ ?_) (hA.mul_left K)
  by_cases hx : x ∈ A
  · simp only [Set.indicator_of_mem hx]
    exact (h x).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (abs_nonneg _))
  · simp [hx]

/-- Cofinite domination `|d₂ n| ≤ C * |d₁ n|` outside a finite set gives
`(Filter.summableFilter d₁).toIdeal ≤ (Filter.summableFilter d₂).toIdeal`. -/
theorem toIdeal_summableFilter_le_of_cofinite_le {d₁ d₂ : α → ℝ} {C : ℝ}
    (h : ∀ᶠ n in Filter.cofinite, |d₂ n| ≤ C * |d₁ n|) :
    (Filter.summableFilter d₁).toIdeal ≤ (Filter.summableFilter d₂).toIdeal := by
  intro A hA
  let E : Set α := {n : α | ¬ |d₂ n| ≤ C * |d₁ n|}
  have hEfin : E.Finite := h
  have hAE : A ∩ E ∈ (Filter.summableFilter d₂).toIdeal :=
    toIdeal_cofinite_le_summableFilter d₂
      (mem_toIdeal_cofinite_iff.mpr (hEfin.subset inter_subset_right))
  have hdiff : A \ E ∈ (Filter.summableFilter d₂).toIdeal := by
    rw [← toIdeal_summableFilter_abs d₂, mem_toIdeal_summableFilter_iff_indicator]
    have hA1 : Summable (A.indicator fun y ↦ |d₁ y|) := by
      rw [← toIdeal_summableFilter_abs d₁] at hA
      exact mem_toIdeal_summableFilter_iff_indicator.mp hA
    let K : ℝ := max C 0
    refine Summable.of_nonneg_of_le (indicator_abs_nonneg (A \ E) d₂) (fun x ↦ ?_)
      (hA1.mul_left K)
    by_cases hx : x ∈ A \ E
    · have hle : |d₂ x| ≤ C * |d₁ x| := Decidable.not_not.mp hx.2
      simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hx.1]
      exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (abs_nonneg _))
    · simp only [Set.indicator_of_notMem hx]
      exact mul_nonneg (le_max_right C 0) (indicator_abs_nonneg A d₁ x)
  have hunion : (A \ E) ∪ (A ∩ E) ∈ (Filter.summableFilter d₂).toIdeal :=
    (Filter.summableFilter d₂).toIdeal.sup_mem hdiff hAE
  rwa [Set.sdiff_union_inter] at hunion

/-- Cofinite two-sided ratio bounds yield identical summable ideals. -/
theorem toIdeal_summableFilter_eq_of_cofinite_bounds {d₁ d₂ : α → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (h₁ : ∀ᶠ n in Filter.cofinite, c₁ * |d₁ n| ≤ |d₂ n|)
    (h₂ : ∀ᶠ n in Filter.cofinite, |d₂ n| ≤ c₂ * |d₁ n|) :
    (Filter.summableFilter d₁).toIdeal = (Filter.summableFilter d₂).toIdeal := by
  refine le_antisymm (toIdeal_summableFilter_le_of_cofinite_le h₂) ?_
  refine toIdeal_summableFilter_le_of_cofinite_le (C := c₁⁻¹) ?_
  filter_upwards [h₁] with n hn
  calc
    |d₁ n| = c₁⁻¹ * (c₁ * |d₁ n|) := by rw [inv_mul_cancel_left₀ hc₁.ne']
    _ ≤ c₁⁻¹ * |d₂ n| := mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hc₁.le)

private lemma sum_geom_half_le_one (M : ℕ) :
    ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := by
  have hid : ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ (k + 1) = 1 - (1 / 2 : ℝ) ^ M := by
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rw [hid]
  linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) M]

/-- **Mazur's theorem**: for every index type `α` and every weight `d : α → ℝ`, the summable ideal
`(Filter.summableFilter d).toIdeal` is a P-ideal. -/
theorem isPIdeal_toIdeal_summableFilter (d : α → ℝ) :
    ((Filter.summableFilter d).toIdeal).IsPseudoInterPIdeal := by
  classical
  rw [isPseudoInterPIdeal_iff]
  intro A hA
  have htail : ∀ k : ℕ, ∃ F : Finset α, ∀ S : Finset α,
      ∑ i ∈ S, (A k \ ↑F).indicator (fun x ↦ |d x|) i ≤ (1 / 2 : ℝ) ^ (k + 1) := by
    intro k
    have hsumk : Summable ((A k).indicator fun x ↦ |d x|) := by
      have hk : A k ∈ (Filter.summableFilter (fun x ↦ |d x|)).toIdeal := by
        rw [toIdeal_summableFilter_abs]
        exact hA k
      exact mem_toIdeal_summableFilter_iff_indicator.mp hk
    obtain ⟨F, hF⟩ := summable_iff_vanishing_norm.mp hsumk ((1 / 2 : ℝ) ^ (k + 1)) (by positivity)
    refine ⟨F, fun S ↦ ?_⟩
    have hdisj : Disjoint (S \ F) F := Finset.sdiff_disjoint
    have hlt := hF (S \ F) hdisj
    have heq : ∑ i ∈ S, (A k \ ↑F).indicator (fun x ↦ |d x|) i =
        ∑ i ∈ S \ F, (A k).indicator (fun x ↦ |d x|) i := by
      rw [← Finset.sum_sdiff (Finset.inter_subset_left : S ∩ F ⊆ S)]
      have hzero : ∑ i ∈ S ∩ F, (A k \ ↑F).indicator (fun x ↦ |d x|) i = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hiF : i ∈ (F : Set α) := (Finset.mem_inter.mp hi).2
        exact Set.indicator_of_notMem (fun (h : i ∈ A k \ ↑F) ↦ h.2 hiF) _
      have hsdiff : S \ (S ∩ F) = S \ F := by ext i; simp
      rw [hzero, add_zero, hsdiff]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiF : i ∉ (F : Set α) := (Finset.mem_sdiff.mp hi).2
      by_cases hiA : i ∈ A k
      · simp [hiA, hiF]
      · simp [hiA]
    have hnonneg : 0 ≤ ∑ i ∈ S \ F, (A k).indicator (fun x ↦ |d x|) i :=
      Finset.sum_nonneg fun i _ ↦ indicator_abs_nonneg (A k) d i
    rw [Real.norm_of_nonneg hnonneg] at hlt
    exact heq.le.trans hlt.le
  choose F hF using htail
  let U : Set α := ⋃ k : ℕ, (A k \ ↑(F k))
  have hU : U ∈ (Filter.summableFilter d).toIdeal := by
    rw [← toIdeal_summableFilter_abs, mem_toIdeal_summableFilter_iff_indicator]
    refine summable_of_sum_le (indicator_abs_nonneg U d) (c := 1) fun S ↦ ?_
    let idx (i : α) : ℕ :=
      if h : ∃ k : ℕ, i ∈ A k \ ↑(F k) then h.choose else 0
    let M : ℕ := S.sup idx + 1
    have hpt : ∀ i ∈ S, U.indicator (fun x ↦ |d x|) i ≤
        ∑ k ∈ Finset.range M, (A k \ ↑(F k)).indicator (fun x ↦ |d x|) i := by
      intro i hiS
      by_cases hiU : i ∈ U
      · have hex : ∃ k : ℕ, i ∈ A k \ ↑(F k) := Set.mem_iUnion.mp hiU
        have hmem_range : hex.choose ∈ Finset.range M := by
          rw [Finset.mem_range]
          have hidx : idx i = hex.choose := by
            dsimp only [idx]
            split_ifs
            rfl
          have hle : idx i ≤ S.sup idx := Finset.le_sup hiS
          omega
        have hterm : |d i| = (A hex.choose \ ↑(F hex.choose)).indicator (fun x ↦ |d x|) i :=
          (Set.indicator_of_mem hex.choose_spec (fun x ↦ |d x|)).symm
        rw [Set.indicator_of_mem hiU, hterm]
        exact Finset.single_le_sum (fun k _ ↦ indicator_abs_nonneg (A k \ ↑(F k)) d i) hmem_range
      · rw [Set.indicator_of_notMem hiU]
        exact Finset.sum_nonneg fun k _ ↦ indicator_abs_nonneg (A k \ ↑(F k)) d i
    calc
      ∑ i ∈ S, U.indicator (fun x ↦ |d x|) i
        ≤ ∑ i ∈ S, ∑ k ∈ Finset.range M, (A k \ ↑(F k)).indicator (fun x ↦ |d x|) i :=
          Finset.sum_le_sum hpt
      _ = ∑ k ∈ Finset.range M, ∑ i ∈ S, (A k \ ↑(F k)).indicator (fun x ↦ |d x|) i :=
          Finset.sum_comm
      _ ≤ ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ (k + 1) :=
          Finset.sum_le_sum fun k _ ↦ hF k S
      _ ≤ 1 := sum_geom_half_le_one M
  refine ⟨Uᶜ, ?_, fun k ↦ ?_⟩
  · rw [mem_toFilter_iff, compl_compl]
    exact hU
  · refine (F k).finite_toSet.subset fun x ⟨hxU, hxA⟩ ↦ ?_
    by_contra hxF
    exact hxU (Set.mem_iUnion.mpr ⟨k, hxA, hxF⟩)

/-- If a weight `d : α → ℝ` converges to `0` along `Filter.cofinite`, then
`(Filter.summableFilter d).toIdeal` is tall (dense). -/
theorem isTall_toIdeal_summableFilter_of_tendsto_cofinite {d : α → ℝ}
    (hd : Filter.Tendsto d Filter.cofinite (𝓝 0)) :
    ((Filter.summableFilter d).toIdeal).IsTallIdeal := by
  classical
  rw [isTallIdeal_iff]
  intro A hA
  have hfin_bad : ∀ k : ℕ, {y : α | (1 / 2 : ℝ) ^ k ≤ |d y|}.Finite := by
    intro k
    have hev : ∀ᶠ y in Filter.cofinite, dist (d y) 0 < (1 / 2 : ℝ) ^ k :=
      Metric.tendsto_nhds.mp hd ((1 / 2 : ℝ) ^ k) (by positivity)
    refine hev.subset fun y hy ↦ ?_
    change ¬ dist (d y) 0 < (1 / 2 : ℝ) ^ k
    rw [dist_zero_right, Real.norm_eq_abs, not_lt]
    exact hy
  let step : ∀ (k : ℕ) (prev : Fin k → α),
      {x : α // x ∈ A ∧ |d x| < (1 / 2 : ℝ) ^ k ∧ ∀ j : Fin k, x ≠ prev j} := fun k prev ↦ by
    let bad : Set α :=
      {y : α | (1 / 2 : ℝ) ^ k ≤ |d y|} ∪ Set.range prev
    have hbad_fin : bad.Finite := (hfin_bad k).union (Set.finite_range prev)
    have hne : (A \ bad).Nonempty := (hA.sdiff hbad_fin).nonempty
    refine ⟨hne.some, hne.some_mem.1, ?_, ?_⟩
    · have hnot : ¬ (1 / 2 : ℝ) ^ k ≤ |d hne.some| :=
        fun hge ↦ hne.some_mem.2 (Or.inl hge)
      exact lt_of_not_ge hnot
    · intro j hxj
      exact hne.some_mem.2 (Or.inr ⟨j, hxj.symm⟩)
  let fam : ∀ k : ℕ,
      {prev : Fin k → α // Function.Injective prev ∧
        ∀ j : Fin k, prev j ∈ A ∧ |d (prev j)| < (1 / 2 : ℝ) ^ (j : ℕ)} := fun k ↦
    Nat.rec ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
      (fun n ih ↦
        let s := step n ih.1
        ⟨Fin.snoc ih.1 s.1, by
          intro i j
          refine i.lastCases ?_ (fun i' ↦ ?_)
          · refine j.lastCases (fun _ ↦ rfl) (fun j' hij ↦ ?_)
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
            exact (s.2.2.2 j' hij).elim
          · refine j.lastCases (fun hij ↦ ?_) (fun j' hij ↦ ?_)
            · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
              exact (s.2.2.2 i' hij.symm).elim
            · simp only [Fin.snoc_castSucc] at hij
              exact congrArg Fin.castSucc (ih.2.1 hij),
         fun i ↦ i.lastCases
           (by rw [Fin.snoc_last, Fin.val_last]; exact ⟨s.2.1, s.2.2.1⟩)
           (fun i' ↦ by rw [Fin.snoc_castSucc, Fin.val_castSucc]; exact ih.2.2 i')⟩) k
  have hcompat : ∀ {m n : ℕ} (hmn : m < n),
      (fam n).1 ⟨m, hmn⟩ = (fam (m + 1)).1 (Fin.last m) := by
    intro m n hmn
    induction hmn with
    | refl => rfl
    | @step n hmn ih =>
      have hsnoc : (fam (n + 1)).1 (Fin.castSucc ⟨m, hmn⟩) = (fam n).1 ⟨m, hmn⟩ :=
        @Fin.snoc_castSucc n (fun _ ↦ α) (step n (fam n).1).1 (fam n).1 ⟨m, hmn⟩
      exact hsnoc.trans ih
  let seq : ℕ → α := fun m ↦ (fam (m + 1)).1 (Fin.last m)
  have hseq_inj : Function.Injective seq := by
    have hlt : ∀ {m₁ m₂ : ℕ}, m₁ < m₂ → seq m₁ ≠ seq m₂ := by
      intro m₁ m₂ h heq
      have h1 := hcompat (Nat.lt_succ_of_lt h)
      have h2 : (fam (m₂ + 1)).1 ⟨m₂, Nat.lt_succ_self m₂⟩ = seq m₂ := rfl
      dsimp only [seq] at heq h2
      rw [← h1, ← h2] at heq
      exact (Fin.ne_of_lt h) ((fam (m₂ + 1)).2.1 heq)
    intro m₁ m₂ heq
    rcases lt_trichotomy m₁ m₂ with h | rfl | h
    · exact (hlt h heq).elim
    · rfl
    · exact (hlt h heq.symm).elim
  refine ⟨Set.range seq, Set.range_subset_iff.mpr fun m ↦ ((fam (m + 1)).2.2 (Fin.last m)).1,
    Set.infinite_range_of_injective hseq_inj, ?_⟩
  rw [mem_toIdeal_summableFilter_iff]
  have hgeom : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hseq_sum : Summable (fun m : ℕ ↦ d (seq m)) := by
    rw [← summable_abs_iff]
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun m ↦ ?_) hgeom
    exact (((fam (m + 1)).2.2 (Fin.last m)).2).le
  exact ((Equiv.ofInjective seq hseq_inj).summable_iff (f := fun x : Set.range seq ↦ d x)).mp
    hseq_sum

end SummableIdeal

end Order.Ideal
