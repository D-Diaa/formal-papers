/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Covering Polytopes and Sorting Fibers for Ordered Median Optimization

Polyhedral comparison between Boland's sorting formulation, the Marín–Labbé covering formulation,
and Labbé's staircase strengthening for ordered median optimization over a finite type `α`:
layer-cake telescoping, objective preservation, fiber inclusions and surjectivity, marginal
projections, binary equivalence, a `Fin 3` fractional counterexample, and the no-ties inverse.

## Main definitions

- `PaperLib.Optimization.posCostValues`, `PaperLib.Optimization.posCostCount`,
  `PaperLib.Optimization.posCostLevel`, `PaperLib.Optimization.posCostLevelZero`,
  `PaperLib.Optimization.posCostStep`.
- `PaperLib.Optimization.SortingFiber`, `PaperLib.Optimization.StaircaseSortingFiber`,
  `PaperLib.Optimization.CoveringFiber`, `PaperLib.Optimization.sortingLinearObj`,
  `PaperLib.Optimization.coveringLinearObj`, `PaperLib.Optimization.toCovering`,
  `PaperLib.Optimization.coveringSlotMass`, `PaperLib.Optimization.fromCovering`.
- `PaperLib.Optimization.posCostIndexEquiv`, `PaperLib.Optimization.fromCoveringNoTies`,
  `PaperLib.Optimization.labbeFromCovering`.

## Main results

- `PaperLib.Optimization.posCostStep_pos`,
  `PaperLib.Optimization.sum_posCostStep_castSucc_lt_eq`,
  `PaperLib.Optimization.sum_posCostStep_le_cost_eq`.
- `PaperLib.Optimization.coveringLinearObj_toCovering`,
  `PaperLib.Optimization.toCovering_fromCovering`,
  `PaperLib.Optimization.sortingLinearObj_fromCovering`,
  `PaperLib.Optimization.fromCovering_mem_sortingFiber`,
  `PaperLib.Optimization.fromCovering_mem_staircaseSortingFiber`,
  `PaperLib.Optimization.toCovering_mem_coveringFiber_of_mem_staircase`,
  `PaperLib.Optimization.staircaseSortingFiber_subset_sortingFiber`,
  `PaperLib.Optimization.image_toCovering_staircaseSortingFiber_eq`,
  `PaperLib.Optimization.sortingFiber_nonempty_iff`,
  `PaperLib.Optimization.staircaseSortingFiber_nonempty_iff`,
  `PaperLib.Optimization.coveringFiber_nonempty_of_sum_eq`,
  `PaperLib.Optimization.coveringFiber_nonempty_iff`,
  `PaperLib.Optimization.marginal_fibers_eq_of_subset`,
  `PaperLib.Optimization.marginal_coveringFiber_eq_sortingFiber`,
  `PaperLib.Optimization.bddBelow_sortingLinearObj_sortingFiber`,
  `PaperLib.Optimization.bddBelow_sortingLinearObj_staircaseSortingFiber`,
  `PaperLib.Optimization.bddBelow_coveringLinearObj_coveringFiber`,
  `PaperLib.Optimization.sInf_sortingLinearObj_le_sInf_staircaseSortingFiber`,
  `PaperLib.Optimization.sInf_staircaseSortingFiber_eq_sInf_coveringLinearObj`,
  `PaperLib.Optimization.toCovering_mem_coveringFiber_of_binary`,
  `PaperLib.Optimization.exists_binary_sortingFiber_of_binary_coveringFiber`,
  `PaperLib.Optimization.exists_fin3_mem_sortingFiber_toCovering_not_mem_coveringFiber`.
- `PaperLib.Optimization.posCostCount_eq_card_of_injective`,
  `PaperLib.Optimization.c_posCostIndexEquiv_apply`,
  `PaperLib.Optimization.posCostLevel_posCostIndexEquiv_symm_apply`,
  `PaperLib.Optimization.eq_posCostIndexEquiv_of_c_eq`,
  `PaperLib.Optimization.posCostLevel_le_c_posCostIndexEquiv_iff`,
  `PaperLib.Optimization.toCovering_eq_sum_ge_of_injective`,
  `PaperLib.Optimization.toCovering_fromCoveringNoTies`,
  `PaperLib.Optimization.fromCoveringNoTies_toCovering`,
  `PaperLib.Optimization.injective_toCovering_of_injective`,
  `PaperLib.Optimization.fromCovering_eq_fromCoveringNoTies`,
  `PaperLib.Optimization.fromCoveringNoTies_mem_staircaseSortingFiber`,
  `PaperLib.Optimization.bijOn_toCovering_staircaseSortingFiber`,
  `PaperLib.Optimization.labbeFromCovering_eq_fromCoveringNoTies`.

## References

- N. Boland, P. Domínguez-Marín, S. Nickel, and J. Puerto, *Exact procedures for solving the
  discrete ordered median problem*, Computers & Operations Research **33** (2006), no. 11,
  3270–3300.
- W. J. Cook, W. H. Cunningham, W. R. Pulleyblank, and A. Schrijver, *Combinatorial Optimization*,
  John Wiley & Sons, 1997, `doi:10.1002/9781118033142`.
- B. Korte and J. Vygen, *Combinatorial Optimization: Theory and Algorithms*, Springer, 2012,
  `doi:10.1007/978-3-642-24488-9`.
- M. Labbé, D. Ponce, and J. Puerto, *A comparative study of formulations and solution methods for
  the discrete ordered p-median problem*, Computers & Operations Research **78** (2017), 230–242.
- A. Marín, S. Nickel, J. Puerto, and S. Velten, *A flexible model and efficient solution
  strategies for discrete location problems*, Discrete Applied Mathematics **157** (2009), no. 5,
  1128–1145.
- J. Puerto and A. Tamir, *Locating tree-shaped facilities using the ordered median objective*,
  Mathematical Programming **102** (2005), no. 2, 313–338, `doi:10.1007/s10107-004-0547-2`.
- J. Puerto, A. B. Ramos, and A. M. Rodríguez-Chía, *A specialized branch and bound and cut for
  single-allocation ordered median hub location problems*, Discrete Applied Mathematics **161**
  (2013), no. 16–17, 2624–2646, `doi:10.1016/j.dam.2013.05.035`.
-/
public section
namespace PaperLib.Optimization
section PositiveCostLevels
section ExplicitCost
variable {α : Type*} [Fintype α] (c : α → ℝ)
/-- The finite set of strictly positive values attained by `c : α → ℝ`. -/
noncomputable def posCostValues : Finset ℝ := (Finset.univ.image c).filter (0 < ·)

/-- Definitional unfolding of `PaperLib.Optimization.posCostValues`. -/
theorem posCostValues_def : posCostValues c = (Finset.univ.image c).filter (0 < ·) := by
  unfold posCostValues; rfl

/-- The number of distinct strictly positive values attained by `c : α → ℝ`. -/
noncomputable def posCostCount : ℕ := (posCostValues c).card

/-- Definitional unfolding of `PaperLib.Optimization.posCostCount`. -/
theorem posCostCount_def : posCostCount c = (posCostValues c).card := by
  unfold posCostCount; rfl

/-- The number of distinct strictly positive cost values is at most `Fintype.card α`. -/
theorem posCostCount_le_card : posCostCount c ≤ Fintype.card α := by
  rw [posCostCount_def, posCostValues_def]
  exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans_eq Finset.card_univ)

/-- Canonical strictly increasing enumeration `Fin (posCostCount c) ↪o ℝ` of `posCostValues c`. -/
noncomputable def posCostLevel : Fin (posCostCount c) ↪o ℝ :=
  (posCostValues c).orderEmbOfFin (posCostCount_def c).symm

/-- Definitional unfolding of `PaperLib.Optimization.posCostLevel`. -/
theorem posCostLevel_def :
    posCostLevel c = (posCostValues c).orderEmbOfFin (posCostCount_def c).symm := by
  unfold posCostLevel; rfl

/-- `PaperLib.Optimization.posCostLevel c` is strictly increasing. -/
theorem posCostLevel_strictMono : StrictMono (posCostLevel c) := (posCostLevel c).strictMono

/-- Zero-augmented cost level sequence `c_{(0)} = 0 < c_{(1)} < ⋯ < c_{(|H|)}`. -/
noncomputable def posCostLevelZero (k : Fin (posCostCount c + 1)) : ℝ :=
  Fin.cases 0 (fun h ↦ posCostLevel c h) k

/-- Definitional unfolding of `PaperLib.Optimization.posCostLevelZero`. -/
theorem posCostLevelZero_def (k : Fin (posCostCount c + 1)) :
    posCostLevelZero c k = Fin.cases 0 (fun h ↦ posCostLevel c h) k := by
  unfold posCostLevelZero; rfl

/-- The baseline cost level `posCostLevelZero c 0` is `0`. -/
@[simp, grind =] theorem posCostLevelZero_zero : posCostLevelZero c 0 = 0 := Fin.cases_zero

/-- At successor index `h.succ`, `posCostLevelZero c` evaluates to `posCostLevel c h`. -/
@[simp, grind =] theorem posCostLevelZero_succ (h : Fin (posCostCount c)) :
    posCostLevelZero c h.succ = posCostLevel c h := Fin.cases_succ h

/-- Consecutive positive cost increment `c_{(h)} - c_{(h-1)}` for `h : Fin (posCostCount c)`. -/
noncomputable def posCostStep (h : Fin (posCostCount c)) : ℝ :=
  posCostLevel c h - posCostLevelZero c h.castSucc

/-- Definitional unfolding of `PaperLib.Optimization.posCostStep`. -/
theorem posCostStep_def :
    posCostStep c = fun h ↦ posCostLevel c h - posCostLevelZero c h.castSucc := by
  unfold posCostStep; rfl

/-- Entrywise evaluation of `PaperLib.Optimization.posCostStep`. -/
@[grind =] theorem posCostStep_apply (h : Fin (posCostCount c)) :
    posCostStep c h = posCostLevel c h - posCostLevelZero c h.castSucc := by
  unfold posCostStep; rfl
end ExplicitCost

variable {α : Type*} [Fintype α]

/-- Characterization of membership in `PaperLib.Optimization.posCostValues c`. -/
theorem mem_posCostValues_iff {c : α → ℝ} {r : ℝ} :
    r ∈ posCostValues c ↔ 0 < r ∧ ∃ a : α, c a = r := by
  rw [posCostValues_def, Finset.mem_filter, Finset.mem_image]; constructor
  · rintro ⟨⟨a, -, ha⟩, hp⟩; exact ⟨hp, a, ha⟩
  · rintro ⟨hp, a, ha⟩; exact ⟨⟨a, Finset.mem_univ a, ha⟩, hp⟩

/-- Every enumerated level `posCostLevel c h` is strictly positive. -/
theorem posCostLevel_pos (c : α → ℝ) (h : Fin (posCostCount c)) : 0 < posCostLevel c h :=
  (mem_posCostValues_iff.mp
    (Finset.orderEmbOfFin_mem (posCostValues c) (posCostCount_def c).symm h)).1

/-- Every enumerated level `posCostLevel c h` is attained by `c` at some element of `α`. -/
theorem exists_eq_posCostLevel (c : α → ℝ) (h : Fin (posCostCount c)) :
    ∃ a : α, c a = posCostLevel c h :=
  (mem_posCostValues_iff.mp
    (Finset.orderEmbOfFin_mem (posCostValues c) (posCostCount_def c).symm h)).2

/-- Every strictly positive cost `c a > 0` appears at a unique index of `posCostLevel c`. -/
theorem existsUnique_posCostLevel_eq_of_pos {c : α → ℝ} {a : α} (ha : 0 < c a) :
    ∃! h : Fin (posCostCount c), posCostLevel c h = c a := by
  have hrange : c a ∈ Set.range (posCostLevel c) := by
    rw [posCostLevel_def, Finset.range_orderEmbOfFin]; exact mem_posCostValues_iff.mpr ⟨ha, a, rfl⟩
  rcases hrange with ⟨h, hh⟩
  exact ⟨h, hh, fun h' hh' ↦ (posCostLevel c).injective (hh'.trans hh.symm)⟩

private lemma posCostLevelZero_nonneg (c : α → ℝ) (k : Fin (posCostCount c + 1)) :
    0 ≤ posCostLevelZero c k := by
  induction k using Fin.cases with | zero => simp | succ h => exact (posCostLevel_pos c h).le

/-- The zero-augmented cost level sequence `posCostLevelZero c` is strictly increasing. -/
theorem posCostLevelZero_strictMono (c : α → ℝ) : StrictMono (posCostLevelZero c) := by
  intro k₁ k₂ hlt; induction k₁ using Fin.cases with
  | zero =>
    induction k₂ using Fin.cases with
    | zero => exact (lt_irrefl 0 hlt).elim | succ h₂ => simpa using posCostLevel_pos c h₂
  | succ h₁ =>
    induction k₂ using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ hlt).elim
    | succ h₂ => simpa using posCostLevel_strictMono c (Fin.succ_lt_succ_iff.mp hlt)

private lemma existsUnique_posCostLevelZero_eq_of_nonneg {c : α → ℝ} {a : α} (ha : 0 ≤ c a) :
    ∃! k : Fin (posCostCount c + 1), posCostLevelZero c k = c a := by
  rcases ha.eq_or_lt with hzero | hpos
  · exact ⟨0, by simp [← hzero],
      fun k hk ↦ (posCostLevelZero_strictMono c).injective (by simp [hk, ← hzero])⟩
  · obtain ⟨h, hh, -⟩ := existsUnique_posCostLevel_eq_of_pos hpos
    exact ⟨h.succ, by simp [hh],
      fun k hk ↦ (posCostLevelZero_strictMono c).injective (by simp [hk, hh])⟩

/-- Every positive cost increment `posCostStep c h` is strictly positive. -/
theorem posCostStep_pos (c : α → ℝ) (h : Fin (posCostCount c)) : 0 < posCostStep c h := by
  rw [posCostStep_apply, ← posCostLevelZero_succ]
  exact sub_pos.mpr (posCostLevelZero_strictMono c h.castSucc_lt_succ)

/-- **Telescoping partial sum** of positive cost steps up to `k` equals `posCostLevelZero c k`. -/
theorem sum_posCostStep_castSucc_lt_eq (c : α → ℝ) (k : Fin (posCostCount c + 1)) :
    ∑ h : Fin (posCostCount c), (if h.castSucc < k then posCostStep c h else 0) =
      posCostLevelZero c k := by
  induction k using Fin.induction with
  | zero => simp
  | succ j ih =>
    have hsplit (h : Fin (posCostCount c)) : (if h.castSucc < j.succ then posCostStep c h else 0) =
        (if h.castSucc < j.castSucc then posCostStep c h else 0) +
          if h = j then posCostStep c h else 0 := by
      simp only [Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff]
      rcases lt_trichotomy h j with hlt | rfl | hgt
      · simp [hlt, hlt.le, hlt.ne]
      · simp
      · simp [not_le_of_gt hgt, not_lt_of_gt hgt, hgt.ne']
    simp_rw [hsplit]; rw [Finset.sum_add_distrib, ih, Finset.sum_ite_eq' Finset.univ j]
    simp [posCostStep_apply]

/-- **Discrete layer-cake telescoping identity** for nonnegative costs `c a ≥ 0`. -/
theorem sum_posCostStep_le_cost_eq {c : α → ℝ} {a : α} (ha : 0 ≤ c a) :
    ∑ h : Fin (posCostCount c), posCostStep c h * (if posCostLevel c h ≤ c a then 1 else 0) =
      c a := by
  rcases ha.eq_or_lt with hzero | hpos
  · rw [← hzero]; exact Finset.sum_eq_zero fun h _ ↦ by simp [not_le_of_gt (posCostLevel_pos c h)]
  · obtain ⟨h₀, hh₀, -⟩ := existsUnique_posCostLevel_eq_of_pos hpos
    have hterm (h : Fin (posCostCount c)) :
        posCostStep c h * (if posCostLevel c h ≤ c a then 1 else 0) =
          if h.castSucc < h₀.succ then posCostStep c h else 0 := by
      simp only [← hh₀, (posCostLevel c).le_iff_le, Fin.castSucc_lt_succ_iff]; split_ifs <;> ring
    simp_rw [hterm]; rw [sum_posCostStep_castSucc_lt_eq, posCostLevelZero_succ, hh₀]

end PositiveCostLevels

section FibersAndMaps

private lemma monotone_of_succ_le {m : ℕ} {β : Type*} [Preorder β] {f : Fin m → β}
    (h : ∀ i j : Fin m, (i : ℕ) + 1 = (j : ℕ) → f i ≤ f j) : Monotone f := by
  intro i j hij
  have hstep : ∀ (k : ℕ) (hk : k < m), (i : ℕ) ≤ k → f i ≤ f ⟨k, hk⟩ := fun k hk hik ↦ by
    induction k, hik using Nat.le_induction with
    | base => exact le_rfl
    | succ d _ ih =>
      exact (ih (Nat.lt_of_succ_lt hk)).trans (h ⟨d, Nat.lt_of_succ_lt hk⟩ ⟨d + 1, hk⟩ rfl)
  exact hstep j.1 j.2 hij

variable {α : Type*} [Fintype α]

/-- **Boland sorting fiber** over a marginal vector `x : α → ℝ` across `n` rank slots. -/
def SortingFiber (c : α → ℝ) (n : ℕ) (x : α → ℝ) : Set (α → Fin n → ℝ) :=
  {xSort | (∀ a ℓ, 0 ≤ xSort a ℓ ∧ xSort a ℓ ≤ 1) ∧ (∀ a, ∑ ℓ : Fin n, xSort a ℓ = x a) ∧
    (∀ ℓ, ∑ a : α, xSort a ℓ = 1) ∧ (∀ ℓ₁ ℓ₂ : Fin n, (ℓ₁ : ℕ) + 1 = (ℓ₂ : ℕ) →
      ∑ a : α, c a * xSort a ℓ₁ ≤ ∑ a : α, c a * xSort a ℓ₂)}

/-- Membership characterization for `PaperLib.Optimization.SortingFiber`. -/
theorem mem_sortingFiber_iff {c : α → ℝ} {n : ℕ} {x : α → ℝ}
    {xSort : α → Fin n → ℝ} : xSort ∈ SortingFiber c n x ↔
      (∀ a ℓ, 0 ≤ xSort a ℓ ∧ xSort a ℓ ≤ 1) ∧ (∀ a, ∑ ℓ : Fin n, xSort a ℓ = x a) ∧
      (∀ ℓ, ∑ a : α, xSort a ℓ = 1) ∧ (∀ ℓ₁ ℓ₂ : Fin n, (ℓ₁ : ℕ) + 1 = (ℓ₂ : ℕ) →
        ∑ a : α, c a * xSort a ℓ₁ ≤ ∑ a : α, c a * xSort a ℓ₂) := Iff.rfl

/-- Characterization of `SortingFiber` with full pairwise monotonicity `∀ ℓ₁ ≤ ℓ₂`. -/
theorem mem_sortingFiber_iff_forall_le {c : α → ℝ} {n : ℕ} {x : α → ℝ} {xSort : α → Fin n → ℝ} :
    xSort ∈ SortingFiber c n x ↔ (∀ a ℓ, 0 ≤ xSort a ℓ ∧ xSort a ℓ ≤ 1) ∧
      (∀ a, ∑ ℓ : Fin n, xSort a ℓ = x a) ∧ (∀ ℓ, ∑ a : α, xSort a ℓ = 1) ∧
      (∀ ℓ₁ ℓ₂ : Fin n, ℓ₁ ≤ ℓ₂ → ∑ a : α, c a * xSort a ℓ₁ ≤ ∑ a : α, c a * xSort a ℓ₂) := by
  rw [mem_sortingFiber_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ℓ₁ ℓ₂ hle ↦ monotone_of_succ_le h hle,
      fun h ℓ₁ ℓ₂ hs ↦ h ℓ₁ ℓ₂ (Fin.le_def.mpr (by omega))⟩

/-- **Labbé staircase sorting fiber** over a marginal vector `x : α → ℝ`. -/
def StaircaseSortingFiber (c : α → ℝ) (n : ℕ) (x : α → ℝ) : Set (α → Fin n → ℝ) :=
  {xSort | (∀ a ℓ, 0 ≤ xSort a ℓ ∧ xSort a ℓ ≤ 1) ∧ (∀ a, ∑ ℓ : Fin n, xSort a ℓ = x a) ∧
    (∀ ℓ, ∑ a : α, xSort a ℓ = 1) ∧
    (∀ (h : Fin (posCostCount c)) (ℓ₁ ℓ₂ : Fin n), (ℓ₁ : ℕ) + 1 = (ℓ₂ : ℕ) →
      (∑ a : α, if posCostLevel c h ≤ c a then xSort a ℓ₁ else 0) +
        (∑ a : α, if c a < posCostLevel c h then xSort a ℓ₂ else 0) ≤ 1)}

/-- Membership characterization for `PaperLib.Optimization.StaircaseSortingFiber`. -/
theorem mem_staircaseSortingFiber_iff {c : α → ℝ} {n : ℕ} {x : α → ℝ}
    {xSort : α → Fin n → ℝ} : xSort ∈ StaircaseSortingFiber c n x ↔
      (∀ a ℓ, 0 ≤ xSort a ℓ ∧ xSort a ℓ ≤ 1) ∧ (∀ a, ∑ ℓ : Fin n, xSort a ℓ = x a) ∧
      (∀ ℓ, ∑ a : α, xSort a ℓ = 1) ∧
      (∀ (h : Fin (posCostCount c)) (ℓ₁ ℓ₂ : Fin n), (ℓ₁ : ℕ) + 1 = (ℓ₂ : ℕ) →
        (∑ a : α, if posCostLevel c h ≤ c a then xSort a ℓ₁ else 0) +
          (∑ a : α, if c a < posCostLevel c h then xSort a ℓ₂ else 0) ≤ 1) := Iff.rfl

/-- **Marín–Labbé covering fiber** over a marginal vector `x : α → ℝ`. -/
def CoveringFiber (c : α → ℝ) (n : ℕ) (x : α → ℝ) : Set (Fin n → Fin (posCostCount c) → ℝ) :=
  {u | (∀ ℓ h, 0 ≤ u ℓ h ∧ u ℓ h ≤ 1) ∧
    (∀ h, ∑ ℓ : Fin n, u ℓ h = ∑ a : α, if posCostLevel c h ≤ c a then x a else 0) ∧
    (∀ (h : Fin (posCostCount c)) (ℓ₁ ℓ₂ : Fin n), (ℓ₁ : ℕ) + 1 = (ℓ₂ : ℕ) → u ℓ₁ h ≤ u ℓ₂ h) ∧
    (∀ (ℓ : Fin n) (h₁ h₂ : Fin (posCostCount c)), (h₁ : ℕ) + 1 = (h₂ : ℕ) → u ℓ h₂ ≤ u ℓ h₁)}

/-- Membership characterization for `PaperLib.Optimization.CoveringFiber`. -/
theorem mem_coveringFiber_iff {c : α → ℝ} {n : ℕ} {x : α → ℝ}
    {u : Fin n → Fin (posCostCount c) → ℝ} : u ∈ CoveringFiber c n x ↔
      (∀ ℓ h, 0 ≤ u ℓ h ∧ u ℓ h ≤ 1) ∧
      (∀ h, ∑ ℓ : Fin n, u ℓ h = ∑ a : α, if posCostLevel c h ≤ c a then x a else 0) ∧
      (∀ (h : Fin (posCostCount c)) (ℓ₁ ℓ₂ : Fin n), (ℓ₁ : ℕ) + 1 = (ℓ₂ : ℕ) → u ℓ₁ h ≤ u ℓ₂ h) ∧
      (∀ (ℓ : Fin n) (h₁ h₂ : Fin (posCostCount c)), (h₁ : ℕ) + 1 = (h₂ : ℕ) → u ℓ h₂ ≤ u ℓ h₁) :=
  Iff.rfl

/-- Every `u ∈ CoveringFiber c n x` satisfies `u ℓ₁ h ≤ u ℓ₂ h` whenever `ℓ₁ ≤ ℓ₂`. -/
theorem coveringFiber_le_of_slot_le {c : α → ℝ} {n : ℕ} {x : α → ℝ}
    {u : Fin n → Fin (posCostCount c) → ℝ} (hu : u ∈ CoveringFiber c n x)
    (h : Fin (posCostCount c)) {ℓ₁ ℓ₂ : Fin n} (hℓ : ℓ₁ ≤ ℓ₂) : u ℓ₁ h ≤ u ℓ₂ h :=
  monotone_of_succ_le (hu.2.2.1 h) hℓ

/-- Every `u ∈ CoveringFiber c n x` satisfies `u ℓ h₂ ≤ u ℓ h₁` whenever `h₁ ≤ h₂`. -/
theorem coveringFiber_le_of_level_le {c : α → ℝ} {n : ℕ} {x : α → ℝ}
    {u : Fin n → Fin (posCostCount c) → ℝ} (hu : u ∈ CoveringFiber c n x) (ℓ : Fin n)
    {h₁ h₂ : Fin (posCostCount c)} (hh : h₁ ≤ h₂) : u ℓ h₂ ≤ u ℓ h₁ :=
  monotone_of_succ_le (β := ℝᵒᵈ) (hu.2.2.2 ℓ) hh

/-- Linear ordered-median objective in sorting variables `xSort` with weights `w : Fin n → ℝ`. -/
noncomputable def sortingLinearObj {n : ℕ} (w : Fin n → ℝ) (c : α → ℝ) (xSort : α → Fin n → ℝ) :
    ℝ := ∑ ℓ : Fin n, ∑ a : α, w ℓ * c a * xSort a ℓ

/-- Definitional unfolding of `PaperLib.Optimization.sortingLinearObj`. -/
theorem sortingLinearObj_def {n : ℕ} (w : Fin n → ℝ) (c : α → ℝ) (xSort : α → Fin n → ℝ) :
    sortingLinearObj w c xSort = ∑ ℓ : Fin n, ∑ a : α, w ℓ * c a * xSort a ℓ := by
  unfold sortingLinearObj; rfl

/-- Linear ordered-median objective in covering variables `u` with weights `w : Fin n → ℝ`. -/
noncomputable def coveringLinearObj {n : ℕ} (w : Fin n → ℝ) (c : α → ℝ)
    (u : Fin n → Fin (posCostCount c) → ℝ) : ℝ :=
  ∑ ℓ : Fin n, ∑ h : Fin (posCostCount c), w ℓ * u ℓ h * posCostStep c h

/-- Definitional unfolding of `PaperLib.Optimization.coveringLinearObj`. -/
theorem coveringLinearObj_def {n : ℕ} (w : Fin n → ℝ) (c : α → ℝ)
    (u : Fin n → Fin (posCostCount c) → ℝ) : coveringLinearObj w c u =
      ∑ ℓ : Fin n, ∑ h : Fin (posCostCount c), w ℓ * u ℓ h * posCostStep c h := by
  unfold coveringLinearObj; rfl
section ExplicitMaps
variable (c : α → ℝ) {n : ℕ}
/-- Forward cumulative tail map `f` sending sorting variables `xSort` to covering variables. -/
noncomputable def toCovering (xSort : α → Fin n → ℝ) (ℓ : Fin n) (h : Fin (posCostCount c)) : ℝ :=
  ∑ a : α, if posCostLevel c h ≤ c a then xSort a ℓ else 0

/-- Definitional unfolding of `PaperLib.Optimization.toCovering`. -/
theorem toCovering_def (xSort : α → Fin n → ℝ) :
    toCovering c xSort = fun ℓ h ↦ ∑ a : α, if posCostLevel c h ≤ c a then xSort a ℓ else 0 := by
  unfold toCovering; rfl

/-- Entrywise evaluation formula for `PaperLib.Optimization.toCovering`. -/
@[grind =] theorem toCovering_apply (xSort : α → Fin n → ℝ) (ℓ : Fin n)
    (h : Fin (posCostCount c)) :
    toCovering c xSort ℓ h = ∑ a : α, if posCostLevel c h ≤ c a then xSort a ℓ else 0 := by
  unfold toCovering; rfl

/-- Extended level difference `u_{ℓ, k} - u_{ℓ, k+1}` with `u_{ℓ, 0} := 1`, `u_{ℓ, |H|+1} := 0`. -/
noncomputable def coveringSlotMass (u : Fin n → Fin (posCostCount c) → ℝ) (ℓ : Fin n)
    (k : Fin (posCostCount c + 1)) : ℝ := Fin.cases (1 : ℝ) (u ℓ) k - Fin.lastCases (0 : ℝ) (u ℓ) k

/-- Definitional unfolding of `PaperLib.Optimization.coveringSlotMass`. -/
theorem coveringSlotMass_def (u : Fin n → Fin (posCostCount c) → ℝ) (ℓ : Fin n)
    (k : Fin (posCostCount c + 1)) :
    coveringSlotMass c u ℓ k = Fin.cases (1 : ℝ) (u ℓ) k - Fin.lastCases (0 : ℝ) (u ℓ) k := by
  unfold coveringSlotMass; rfl

/-- Evaluation of `PaperLib.Optimization.coveringSlotMass` at successor level `h.succ`. -/
@[simp, grind =] theorem coveringSlotMass_succ (u : Fin n → Fin (posCostCount c) → ℝ) (ℓ : Fin n)
    (h : Fin (posCostCount c)) :
    coveringSlotMass c u ℓ h.succ = u ℓ h - Fin.lastCases (0 : ℝ) (u ℓ) h.succ := by
  unfold coveringSlotMass; rfl

/-- Proportional level-set splitting map `g` reconstructing sorting variables from `x` and `u`. -/
noncomputable def fromCovering (x : α → ℝ) (u : Fin n → Fin (posCostCount c) → ℝ) (a : α)
    (ℓ : Fin n) : ℝ :=
  let denom := ∑ b : α, if c b = c a then x b else 0
  if denom = 0 then 0 else (x a / denom) * ∑ k : Fin (posCostCount c + 1),
    if posCostLevelZero c k = c a then coveringSlotMass c u ℓ k else 0

/-- Definitional unfolding of `PaperLib.Optimization.fromCovering`. -/
theorem fromCovering_def (x : α → ℝ) (u : Fin n → Fin (posCostCount c) → ℝ) (a : α) (ℓ : Fin n) :
    fromCovering c x u a ℓ = let denom := ∑ b : α, if c b = c a then x b else 0
      if denom = 0 then 0 else (x a / denom) * ∑ k : Fin (posCostCount c + 1),
        if posCostLevelZero c k = c a then coveringSlotMass c u ℓ k else 0 := by
  unfold fromCovering; rfl
end ExplicitMaps

end FibersAndMaps

section PolyhedralComparison

private lemma ite_le_sub_ite_lt {β : Type*} [LinearOrder β] (a b : β) (v : ℝ) :
    (if a ≤ b then v else 0) - (if a < b then v else 0) = if b = a then v else 0 := by
  rcases lt_trichotomy b a with hlt | rfl | hgt
  · simp [not_le_of_gt hlt, not_lt_of_gt hlt, hlt.ne]
  · simp
  · simp [hgt.le, hgt, hgt.ne']

private lemma exists_eq_ite_of_binary_sum_eq_one {β : Type*} [Fintype β] [DecidableEq β]
    {f : β → ℝ} (hbin : ∀ b : β, f b = 0 ∨ f b = 1) (hsum : ∑ b : β, f b = 1) :
    ∃ b₀ : β, ∀ b : β, f b = if b = b₀ then 1 else 0 := by
  have hex : ∃ b : β, f b = 1 := by
    by_contra hnone; push Not at hnone
    linarith [Finset.sum_eq_zero (s := Finset.univ) fun b _ ↦ (hbin b).resolve_right (hnone b)]
  rcases hex with ⟨b₀, hb₀⟩; refine ⟨b₀, fun b ↦ ?_⟩
  by_cases hb : b = b₀; · simp [hb, hb₀]
  simp only [hb, ↓reduceIte]; refine (hbin b).resolve_right fun hb1 ↦ ?_
  have hnn (x : β) : 0 ≤ f x := by rcases hbin x with h | h <;> linarith
  have hpair : ∑ x ∈ ({b, b₀} : Finset β), f x = 2 := by rw [Finset.sum_pair hb, hb1, hb₀]; norm_num
  linarith [hpair ▸
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ ↦ hnn x]

private lemma sum_ite_eq_indicator {β : Type*} [Fintype β] [DecidableEq β]
    (p : β → Prop) [DecidablePred p] (b₀ : β) :
    (∑ b : β, if p b then (if b = b₀ then (1 : ℝ) else 0) else 0) = if p b₀ then 1 else 0 := by
  have hc (b : β) : (if p b then (if b = b₀ then (1 : ℝ) else 0) else 0) =
      if b = b₀ then (if p b₀ then 1 else 0) else 0 := by by_cases hb : b = b₀ <;> simp [hb]
  simp_rw [hc]; simp
section Ambient
variable {α : Type*} [Fintype α]
private lemma sum_coveringSlotMass_eq_one (c : α → ℝ) {n : ℕ}
    (u : Fin n → Fin (posCostCount c) → ℝ) (ℓ : Fin n) :
    ∑ k : Fin (posCostCount c + 1), coveringSlotMass c u ℓ k = 1 := by
  simp only [coveringSlotMass_def, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]; simp

private lemma sum_coveringSlotMass_ge_succ_eq (c : α → ℝ) {n : ℕ}
    (u : Fin n → Fin (posCostCount c) → ℝ) (ℓ : Fin n) (h : Fin (posCostCount c)) :
    ∑ k : Fin (posCostCount c + 1), (if h.succ ≤ k then coveringSlotMass c u ℓ k else 0) =
      u ℓ h := by
  have hsub (k : Fin (posCostCount c + 1)) : (if h.succ ≤ k then coveringSlotMass c u ℓ k else 0) =
      (if h.succ ≤ k then Fin.cases (1 : ℝ) (u ℓ) k else 0) -
        if h.succ ≤ k then Fin.lastCases (0 : ℝ) (u ℓ) k else 0 := by
    rw [coveringSlotMass_def]; split_ifs <;> ring
  simp_rw [hsub]; rw [Finset.sum_sub_distrib, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [not_le_of_gt (Fin.succ_pos h), ↓reduceIte, Fin.succ_le_succ_iff, Fin.cases_succ,
    zero_add, Fin.lastCases_castSucc, Fin.lastCases_last, ite_self, add_zero,
    Fin.succ_le_castSucc_iff, ← Finset.sum_sub_distrib]; simp_rw [ite_le_sub_ite_lt]; simp

private lemma sum_levelZero_partition {c : α → ℝ} (hc : ∀ a, 0 ≤ c a) (f : α → ℝ) :
    ∑ k : Fin (posCostCount c + 1),
        (∑ a : α, if c a = posCostLevelZero c k then f a else 0) = ∑ a : α, f a := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  obtain ⟨k₀, hk₀, huniq⟩ := existsUnique_posCostLevelZero_eq_of_nonneg (hc a)
  have hiff (k : Fin (posCostCount c + 1)) : c a = posCostLevelZero c k ↔ k = k₀ :=
    ⟨fun h ↦ huniq k h.symm, fun h ↦ h ▸ hk₀.symm⟩
  simp only [hiff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma sum_ge_add_sum_lt_eq {c : α → ℝ} (h : Fin (posCostCount c)) (f : α → ℝ) :
    (∑ a : α, if posCostLevel c h ≤ c a then f a else 0) +
        (∑ a : α, if c a < posCostLevel c h then f a else 0) = ∑ a : α, f a := by
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hle : posCostLevel c h ≤ c a; · simp [hle, not_lt_of_ge hle]
  simp [hle, lt_of_not_ge hle]

private lemma fromCovering_eq_of_levelZero {c : α → ℝ} {n : ℕ} {x : α → ℝ}
    {u : Fin n → Fin (posCostCount c) → ℝ} {a : α} {k : Fin (posCostCount c + 1)}
    (hk : c a = posCostLevelZero c k) (ℓ : Fin n) : fromCovering c x u a ℓ =
      if (∑ b : α, if c b = posCostLevelZero c k then x b else 0) = 0 then 0
      else (x a / ∑ b : α, if c b = posCostLevelZero c k then x b else 0) *
        coveringSlotMass c u ℓ k := by
  rw [fromCovering_def]
  have hdenom : (∑ b : α, if c b = c a then x b else 0) =
      ∑ b : α, if c b = posCostLevelZero c k then x b else 0 := by simp_rw [hk]
  have hiff (k' : Fin (posCostCount c + 1)) : posCostLevelZero c k' = c a ↔ k' = k :=
    ⟨fun h ↦ (posCostLevelZero_strictMono c).injective (h.trans hk), fun h ↦ h ▸ hk.symm⟩
  simp only [hdenom, hiff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Objective preservation under `toCovering`** for nonnegative costs `c ≥ 0`. -/
theorem coveringLinearObj_toCovering {n : ℕ} (w : Fin n → ℝ) {c : α → ℝ}
    (hc : ∀ a : α, 0 ≤ c a) (xSort : α → Fin n → ℝ) :
    coveringLinearObj w c (toCovering c xSort) = sortingLinearObj w c xSort := by
  rw [coveringLinearObj_def, sortingLinearObj_def]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hstep : (∑ h : Fin (posCostCount c), w ℓ * toCovering c xSort ℓ h * posCostStep c h) =
      ∑ h : Fin (posCostCount c), ∑ a : α,
        w ℓ * (posCostStep c h * (if posCostLevel c h ≤ c a then 1 else 0)) * xSort a ℓ :=
    Finset.sum_congr rfl fun h _ ↦ by
      rw [toCovering_apply, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> ring
  rw [hstep, Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  conv_rhs => rw [← sum_posCostStep_le_cost_eq (hc a)]
  rw [Finset.mul_sum, Finset.sum_mul]
end Ambient
section FiberProps
variable {α : Type*} [Fintype α] {c : α → ℝ} {n : ℕ} {x : α → ℝ}
private lemma coveringSlotMass_nonneg {u : Fin n → Fin (posCostCount c) → ℝ}
    (hu : u ∈ CoveringFiber c n x) (ℓ : Fin n) (k : Fin (posCostCount c + 1)) :
    0 ≤ coveringSlotMass c u ℓ k := by
  rw [coveringSlotMass_def]; induction k using Fin.cases with
  | zero =>
    simp only [Fin.cases_zero, sub_nonneg]
    cases (0 : Fin (posCostCount c + 1)) using Fin.lastCases with
    | last => simp | cast j => simp [(hu.1 ℓ j).2]
  | succ h =>
    simp only [Fin.cases_succ]; cases hs : h.succ using Fin.lastCases with
    | last => simp [(hu.1 ℓ h).1]
    | cast h' => simp [sub_nonneg, hu.2.2.2 ℓ h h' (congrArg Fin.val hs)]

private lemma sum_slot_lastCases_eq {u : Fin n → Fin (posCostCount c) → ℝ}
    (hu : u ∈ CoveringFiber c n x) (k : Fin (posCostCount c + 1)) :
    ∑ ℓ : Fin n, Fin.lastCases (0 : ℝ) (u ℓ) k =
      ∑ a : α, if posCostLevelZero c k < c a then x a else 0 := by
  cases k using Fin.lastCases with
  | last =>
    simp only [Fin.lastCases_last, Finset.sum_const_zero]
    exact (Finset.sum_eq_zero fun a _ ↦ by
      have hnlt : ¬ posCostLevelZero c (Fin.last (posCostCount c)) < c a := fun hlt ↦ by
        obtain ⟨j, hj, -⟩ := existsUnique_posCostLevel_eq_of_pos
          ((posCostLevelZero_nonneg c _).trans_lt hlt)
        have hle := (posCostLevelZero_strictMono c).monotone (Fin.le_last j.succ)
        rw [posCostLevelZero_succ, hj] at hle; linarith
      simp [hnlt]).symm
  | cast h =>
    simp only [Fin.lastCases_castSucc, hu.2.1 h]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hiff : posCostLevel c h ≤ c a ↔ posCostLevelZero c h.castSucc < c a :=
      ⟨fun hle ↦ (posCostLevelZero_strictMono c h.castSucc_lt_succ).trans_le
        (by simpa [posCostLevelZero_succ] using hle), fun hgt ↦ by
        obtain ⟨j, hj, -⟩ := existsUnique_posCostLevel_eq_of_pos
          ((posCostLevelZero_nonneg c _).trans_lt hgt)
        have hlt : h.castSucc < j.succ := (posCostLevelZero_strictMono c).lt_iff_lt.mp
          (by simpa [posCostLevelZero_succ, hj] using hgt)
        exact ((posCostLevel c).le_iff_le.mpr (Fin.castSucc_lt_succ_iff.mp hlt)).trans_eq hj⟩
    simp only [hiff]

private lemma sum_slot_coveringSlotMass_succ_eq {u : Fin n → Fin (posCostCount c) → ℝ}
    (hu : u ∈ CoveringFiber c n x) (h : Fin (posCostCount c)) :
    ∑ ℓ : Fin n, coveringSlotMass c u ℓ h.succ =
      ∑ a : α, if c a = posCostLevel c h then x a else 0 := by
  simp_rw [coveringSlotMass_def]
  rw [Finset.sum_sub_distrib, sum_slot_lastCases_eq hu h.succ, posCostLevelZero_succ]
  simp only [Fin.cases_succ, hu.2.1 h, ← Finset.sum_sub_distrib]; simp_rw [ite_le_sub_ite_lt]

private lemma sum_slot_coveringSlotMass_eq {u : Fin n → Fin (posCostCount c) → ℝ}
    (hc : ∀ a, 0 ≤ c a) (hsum : ∑ a : α, x a = (n : ℝ)) (hu : u ∈ CoveringFiber c n x)
    (k : Fin (posCostCount c + 1)) : ∑ ℓ : Fin n, coveringSlotMass c u ℓ k =
      ∑ a : α, if c a = posCostLevelZero c k then x a else 0 := by
  induction k using Fin.cases with
  | zero =>
    simp_rw [coveringSlotMass_def]
    rw [Finset.sum_sub_distrib, sum_slot_lastCases_eq hu 0, posCostLevelZero_zero]
    simp only [Fin.cases_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, ← hsum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rcases (hc a).eq_or_lt with hza | hpa
      · simp [← hza]
      · simp [hpa, hpa.ne']
  | succ h => simpa only [posCostLevelZero_succ] using sum_slot_coveringSlotMass_succ_eq hu h

private lemma sum_fromCovering_levelZero_eq {u : Fin n → Fin (posCostCount c) → ℝ}
    (hc : ∀ a, 0 ≤ c a) (hsum : ∑ a : α, x a = (n : ℝ)) (hu : u ∈ CoveringFiber c n x)
    (ℓ : Fin n) (k : Fin (posCostCount c + 1)) :
    ∑ a : α, (if c a = posCostLevelZero c k then fromCovering c x u a ℓ else 0) =
      coveringSlotMass c u ℓ k := by
  set denom := ∑ b : α, if c b = posCostLevelZero c k then x b else 0
  have hcongr : (∑ a : α, if c a = posCostLevelZero c k then fromCovering c x u a ℓ else 0) =
      ∑ a : α, if c a = posCostLevelZero c k then
        (if denom = 0 then 0 else (x a / denom) * coveringSlotMass c u ℓ k) else 0 :=
    Finset.sum_congr rfl fun a _ ↦ by
      by_cases ha : c a = posCostLevelZero c k
      · simp only [ha, ↓reduceIte, fromCovering_eq_of_levelZero ha ℓ]; rfl
      · simp [ha]
  rw [hcongr]; by_cases hd : denom = 0
  · simp only [hd, ↓reduceIte, ite_self, Finset.sum_const_zero]
    exact ((Finset.sum_eq_zero_iff_of_nonneg fun ℓ' _ ↦ coveringSlotMass_nonneg hu ℓ' k).mp
      ((sum_slot_coveringSlotMass_eq hc hsum hu k).trans hd) ℓ (Finset.mem_univ ℓ)).symm
  · simp only [hd, ↓reduceIte]
    have hpull : (∑ a : α, if c a = posCostLevelZero c k then
        x a / denom * coveringSlotMass c u ℓ k else 0) =
        denom * (coveringSlotMass c u ℓ k / denom) := by
      rw [show denom * (coveringSlotMass c u ℓ k / denom) =
        (∑ a : α, if c a = posCostLevelZero c k then x a else 0) *
          (coveringSlotMass c u ℓ k / denom) from rfl, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> ring
    rw [hpull, mul_div_cancel₀ _ hd]

/-- **Right-inverse property of `fromCovering`** for `c ≥ 0`, `∑ x = n`, `u ∈ CoveringFiber`. -/
theorem toCovering_fromCovering {u : Fin n → Fin (posCostCount c) → ℝ} (hc : ∀ a : α, 0 ≤ c a)
    (hsum : ∑ a : α, x a = (n : ℝ)) (hu : u ∈ CoveringFiber c n x) :
    toCovering c (fromCovering c x u) = u := by
  ext ℓ h; rw [toCovering_apply, ← sum_levelZero_partition hc]
  have hinner (k : Fin (posCostCount c + 1)) :
      (∑ a : α, if c a = posCostLevelZero c k then
          (if posCostLevel c h ≤ c a then fromCovering c x u a ℓ else 0) else 0) =
        if h.succ ≤ k then coveringSlotMass c u ℓ k else 0 := by
    have hiff : posCostLevel c h ≤ posCostLevelZero c k ↔ h.succ ≤ k := by
      rw [← posCostLevelZero_succ]; exact (posCostLevelZero_strictMono c).le_iff_le
    by_cases hhk : h.succ ≤ k
    · simp only [hhk, ↓reduceIte, ← sum_fromCovering_levelZero_eq hc hsum hu ℓ k]
      exact Finset.sum_congr rfl fun a _ ↦ by
        by_cases ha : c a = posCostLevelZero c k <;> simp [ha, hiff.mpr hhk]
    · simp only [hhk, ↓reduceIte]; refine Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases ha : c a = posCostLevelZero c k
      · simp [ha, show ¬ posCostLevel c h ≤ posCostLevelZero c k from fun hle ↦ hhk (hiff.mp hle)]
      · simp [ha]
  simp_rw [hinner]; exact sum_coveringSlotMass_ge_succ_eq c u ℓ h

/-- **Objective preservation under `fromCovering`** for `c ≥ 0`, `∑ x = n`, `u ∈ CoveringFiber`. -/
theorem sortingLinearObj_fromCovering (w : Fin n → ℝ) {u : Fin n → Fin (posCostCount c) → ℝ}
    (hc : ∀ a : α, 0 ≤ c a) (hsum : ∑ a : α, x a = (n : ℝ)) (hu : u ∈ CoveringFiber c n x) :
    sortingLinearObj w c (fromCovering c x u) = coveringLinearObj w c u := by
  rw [← coveringLinearObj_toCovering w hc, toCovering_fromCovering hc hsum hu]

/-- **Feasibility of `fromCovering` in `StaircaseSortingFiber`** for `c ≥ 0`, `x ≥ 0`, `∑ x = n`. -/
theorem fromCovering_mem_staircaseSortingFiber {u : Fin n → Fin (posCostCount c) → ℝ}
    (hc : ∀ a : α, 0 ≤ c a) (hx : ∀ a : α, 0 ≤ x a) (hsum : ∑ a : α, x a = (n : ℝ))
    (hu : u ∈ CoveringFiber c n x) : fromCovering c x u ∈ StaircaseSortingFiber c n x := by
  have hcol (ℓ : Fin n) : ∑ a : α, fromCovering c x u a ℓ = 1 := by
    rw [← sum_levelZero_partition hc]; simp_rw [sum_fromCovering_levelZero_eq hc hsum hu ℓ]
    exact sum_coveringSlotMass_eq_one c u ℓ
  have hnn (a : α) (ℓ : Fin n) : 0 ≤ fromCovering c x u a ℓ := by
    obtain ⟨k, hk, -⟩ := existsUnique_posCostLevelZero_eq_of_nonneg (hc a)
    rw [fromCovering_eq_of_levelZero hk.symm ℓ]; split_ifs; · exact le_rfl
    exact mul_nonneg (div_nonneg (hx a) (Finset.sum_nonneg fun b _ ↦ by
      split_ifs; exacts [hx b, le_rfl])) (coveringSlotMass_nonneg hu ℓ k)
  refine ⟨fun a ℓ ↦ ⟨hnn a ℓ,
    hcol ℓ ▸ Finset.single_le_sum (fun b _ ↦ hnn b ℓ) (Finset.mem_univ a)⟩,
    fun a ↦ ?_, hcol, fun h ℓ₁ ℓ₂ hsucc ↦ ?_⟩
  · obtain ⟨k, hk, -⟩ := existsUnique_posCostLevelZero_eq_of_nonneg (hc a)
    simp_rw [fromCovering_eq_of_levelZero hk.symm]
    set denom := ∑ b : α, if c b = posCostLevelZero c k then x b else 0
    by_cases hd : denom = 0
    · simp only [hd, ↓reduceIte, Finset.sum_const_zero]
      simpa [hk.symm] using ((Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ by
        split_ifs; exacts [hx b, le_rfl]).mp hd a (Finset.mem_univ a)).symm
    · simp only [hd, ↓reduceIte, ← Finset.mul_sum]
      rw [sum_slot_coveringSlotMass_eq hc hsum hu k, div_mul_cancel₀ _ hd]
  · have htof := toCovering_fromCovering hc hsum hu
    have hu₁ : (∑ a : α, if posCostLevel c h ≤ c a then fromCovering c x u a ℓ₁ else 0) = u ℓ₁ h :=
      by simpa [toCovering_apply] using congr_fun (congr_fun htof ℓ₁) h
    have hu₂ : (∑ a : α, if posCostLevel c h ≤ c a then fromCovering c x u a ℓ₂ else 0) = u ℓ₂ h :=
      by simpa [toCovering_apply] using congr_fun (congr_fun htof ℓ₂) h
    have hpart := sum_ge_add_sum_lt_eq h (fun a ↦ fromCovering c x u a ℓ₂)
    rw [hcol ℓ₂, hu₂] at hpart; linarith [hu.2.2.1 h ℓ₁ ℓ₂ hsucc]

/-- **Forward feasibility of `toCovering`** from `StaircaseSortingFiber` to `CoveringFiber`. -/
theorem toCovering_mem_coveringFiber_of_mem_staircase {xSort : α → Fin n → ℝ}
    (hxSort : xSort ∈ StaircaseSortingFiber c n x) :
    toCovering c xSort ∈ CoveringFiber c n x := by
  refine ⟨fun ℓ h ↦ ?_, fun h ↦ ?_, fun h ℓ₁ ℓ₂ hsucc ↦ ?_, fun ℓ h₁ h₂ hsucc ↦ ?_⟩
  · rw [toCovering_apply]
    refine ⟨Finset.sum_nonneg fun a _ ↦ by split_ifs; exacts [(hxSort.1 a ℓ).1, le_rfl], ?_⟩
    rw [← hxSort.2.2.1 ℓ]
    exact Finset.sum_le_sum fun a _ ↦ by split_ifs; exacts [le_rfl, (hxSort.1 a ℓ).1]
  · simp only [toCovering_apply]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ by split_ifs; exacts [hxSort.2.1 a, by simp]
  · have hpart := sum_ge_add_sum_lt_eq h (fun a ↦ xSort a ℓ₂)
    rw [hxSort.2.2.1 ℓ₂] at hpart; simp only [toCovering_apply]
    linarith [hxSort.2.2.2 h ℓ₁ ℓ₂ hsucc]
  · simp only [toCovering_apply]
    have hhle := (posCostLevel c).le_iff_le.mpr (Fin.le_def.mpr (by omega) : h₁ ≤ h₂)
    refine Finset.sum_le_sum fun a _ ↦ ?_
    by_cases h₂a : posCostLevel c h₂ ≤ c a; · simp [h₂a, hhle.trans h₂a]
    by_cases h₁a : posCostLevel c h₁ ≤ c a <;> simp [h₂a, h₁a, (hxSort.1 a ℓ).1]

/-- **Inclusion of staircase fiber in sorting fiber** for nonnegative costs `c ≥ 0`. -/
theorem staircaseSortingFiber_subset_sortingFiber (hc : ∀ a : α, 0 ≤ c a) :
    StaircaseSortingFiber c n x ⊆ SortingFiber c n x := by
  intro xSort hxSort; have hu := toCovering_mem_coveringFiber_of_mem_staircase hxSort
  refine ⟨hxSort.1, hxSort.2.1, hxSort.2.2.1, fun ℓ₁ ℓ₂ hsucc ↦ ?_⟩
  have hslot (ℓ : Fin n) : ∑ a : α, c a * xSort a ℓ =
      ∑ h : Fin (posCostCount c), posCostStep c h * toCovering c xSort ℓ h := by
    have hexp (a : α) : c a * xSort a ℓ = ∑ h : Fin (posCostCount c),
        posCostStep c h * (if posCostLevel c h ≤ c a then xSort a ℓ else 0) := by
      conv_lhs => rw [← sum_posCostStep_le_cost_eq (hc a)]
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun h _ ↦ by split_ifs <;> ring
    simp_rw [hexp]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun h _ ↦ by rw [toCovering_apply, Finset.mul_sum]
  rw [hslot ℓ₁, hslot ℓ₂]
  exact Finset.sum_le_sum fun h _ ↦
    mul_le_mul_of_nonneg_left (hu.2.2.1 h ℓ₁ ℓ₂ hsucc) (posCostStep_pos c h).le

/-- **Feasibility of `fromCovering` in `SortingFiber`** for `c ≥ 0`, `x ≥ 0`, `∑ x = n`. -/
theorem fromCovering_mem_sortingFiber {u : Fin n → Fin (posCostCount c) → ℝ}
    (hc : ∀ a : α, 0 ≤ c a) (hx : ∀ a : α, 0 ≤ x a) (hsum : ∑ a : α, x a = (n : ℝ))
    (hu : u ∈ CoveringFiber c n x) : fromCovering c x u ∈ SortingFiber c n x :=
  staircaseSortingFiber_subset_sortingFiber hc
    (fromCovering_mem_staircaseSortingFiber hc hx hsum hu)

/-- **Exact image of `StaircaseSortingFiber` under `toCovering`** for `c ≥ 0`, `x ≥ 0`, `∑ x = n`.
-/
theorem image_toCovering_staircaseSortingFiber_eq (hc : ∀ a : α, 0 ≤ c a)
    (hx : ∀ a : α, 0 ≤ x a) (hsum : ∑ a : α, x a = (n : ℝ)) :
    toCovering c '' StaircaseSortingFiber c n x = CoveringFiber c n x :=
  Set.Subset.antisymm
    (by rintro _ ⟨_, hxS, rfl⟩; exact toCovering_mem_coveringFiber_of_mem_staircase hxS)
    (fun u hu ↦ ⟨fromCovering c x u, fromCovering_mem_staircaseSortingFiber hc hx hsum hu,
      toCovering_fromCovering hc hsum hu⟩)

/-- **Nonemptiness characterization of `SortingFiber`** via `x ≥ 0` and `∑ a, x a = n`. -/
theorem sortingFiber_nonempty_iff :
    (SortingFiber c n x).Nonempty ↔ (∀ a : α, 0 ≤ x a) ∧ ∑ a : α, x a = (n : ℝ) := by
  constructor
  · rintro ⟨xSort, hxS⟩; refine ⟨fun a ↦ hxS.2.1 a ▸ Finset.sum_nonneg fun ℓ _ ↦ (hxS.1 a ℓ).1, ?_⟩
    simp_rw [← hxS.2.1]; rw [Finset.sum_comm]; simp [hxS.2.2.1]
  · rintro ⟨hx, hsum⟩; rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨fun _ ℓ ↦ ℓ.elim0, fun _ ℓ ↦ ℓ.elim0, fun a ↦ ?_, fun ℓ ↦ ℓ.elim0, fun ℓ₁ ↦ ℓ₁.elim0⟩
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hx b).mp (by simpa using hsum)
      simp [h0 a (Finset.mem_univ a)]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      refine ⟨fun a _ ↦ x a / (n : ℝ), fun a _ ↦ ⟨div_nonneg (hx a) hn_pos.le,
        (div_le_one hn_pos).mpr (hsum ▸ Finset.single_le_sum (fun b _ ↦ hx b) (Finset.mem_univ a))⟩,
        fun a ↦ ?_, fun _ ↦ ?_, fun _ _ _ ↦ le_rfl⟩
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_div_cancel₀ _ hn_pos.ne'
      · simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hsum, mul_inv_cancel₀ hn_pos.ne']

/-- **Nonemptiness characterization of `StaircaseSortingFiber`** via `x ≥ 0` and `∑ a, x a = n`. -/
theorem staircaseSortingFiber_nonempty_iff :
    (StaircaseSortingFiber c n x).Nonempty ↔ (∀ a : α, 0 ≤ x a) ∧ ∑ a : α, x a = (n : ℝ) := by
  constructor
  · rintro ⟨xSort, hxS⟩; refine ⟨fun a ↦ hxS.2.1 a ▸ Finset.sum_nonneg fun ℓ _ ↦ (hxS.1 a ℓ).1, ?_⟩
    simp_rw [← hxS.2.1]; rw [Finset.sum_comm]; simp [hxS.2.2.1]
  · rintro ⟨hx, hsum⟩; rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨fun _ ℓ ↦ ℓ.elim0, fun _ ℓ ↦ ℓ.elim0, fun a ↦ ?_, fun ℓ ↦ ℓ.elim0,
        fun _ ℓ₁ ↦ ℓ₁.elim0⟩
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hx b).mp (by simpa using hsum)
      simp [h0 a (Finset.mem_univ a)]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      refine ⟨fun a _ ↦ x a / (n : ℝ), fun a _ ↦ ⟨div_nonneg (hx a) hn_pos.le,
        (div_le_one hn_pos).mpr (hsum ▸ Finset.single_le_sum (fun b _ ↦ hx b) (Finset.mem_univ a))⟩,
        fun a ↦ ?_, fun _ ↦ ?_, fun h _ _ _ ↦ ?_⟩
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_div_cancel₀ _ hn_pos.ne'
      · simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hsum, mul_inv_cancel₀ hn_pos.ne']
      · rw [sum_ge_add_sum_lt_eq h (fun a ↦ x a / (n : ℝ))]
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hsum, mul_inv_cancel₀ hn_pos.ne']; exact le_rfl

/-- **Nonemptiness characterization of `CoveringFiber` for `0 < n`.** -/
theorem coveringFiber_nonempty_iff (hn : 0 < n) :
    (CoveringFiber c n x).Nonempty ↔
      (∀ h : Fin (posCostCount c), 0 ≤ (∑ a : α, if posCostLevel c h ≤ c a then x a else 0) ∧
        (∑ a : α, if posCostLevel c h ≤ c a then x a else 0) ≤ (n : ℝ)) ∧
      Antitone (fun h : Fin (posCostCount c) ↦
        ∑ a : α, if posCostLevel c h ≤ c a then x a else 0) := by
  let S (h : Fin (posCostCount c)) : ℝ := ∑ a : α, if posCostLevel c h ≤ c a then x a else 0
  constructor
  · rintro ⟨u, hu⟩; refine ⟨fun h ↦ ?_, fun h₁ h₂ hh ↦ ?_⟩
    · rw [← hu.2.1 h]; exact ⟨Finset.sum_nonneg fun ℓ _ ↦ (hu.1 ℓ h).1,
        (Finset.sum_le_sum fun ℓ _ ↦ (hu.1 ℓ h).2).trans (by simp)⟩
    · dsimp only; rw [← hu.2.1 h₂, ← hu.2.1 h₁]
      exact Finset.sum_le_sum fun ℓ _ ↦ coveringFiber_le_of_level_le hu ℓ hh
  · rintro ⟨hS, hanti⟩; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    refine ⟨fun _ h ↦ S h / (n : ℝ),
      fun _ h ↦ ⟨div_nonneg (hS h).1 hn_pos.le, (div_le_one hn_pos).mpr (hS h).2⟩,
      fun h ↦ ?_, fun _ _ _ _ ↦ le_rfl, fun _ h₁ h₂ _ ↦ ?_⟩
    · simp only [S, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_div_cancel₀ _ hn_pos.ne'
    · exact div_le_div_of_nonneg_right (hanti (Fin.le_def.mpr (by omega))) hn_pos.le

/-- Any nonnegative marginal vector `x : α → ℝ` summing to `n` has a nonempty covering fiber. -/
theorem coveringFiber_nonempty_of_sum_eq (hx : ∀ a : α, 0 ≤ x a) (hsum : ∑ a : α, x a = (n : ℝ)) :
    (CoveringFiber c n x).Nonempty := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun ℓ _ ↦ ℓ.elim0, fun ℓ ↦ ℓ.elim0, fun h ↦ ?_, fun _ ℓ₁ ↦ ℓ₁.elim0, fun ℓ ↦ ℓ.elim0⟩
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hx b).mp (by simpa using hsum)
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact (Finset.sum_eq_zero fun a _ ↦ by simp [h0 a (Finset.mem_univ a)]).symm
  · refine (coveringFiber_nonempty_iff hn).mpr ⟨fun h ↦ ⟨Finset.sum_nonneg fun a _ ↦ ?_, ?_⟩,
      fun h₁ h₂ hh ↦ Finset.sum_le_sum fun a _ ↦ ?_⟩
    · split_ifs; exacts [hx a, le_rfl]
    · rw [← hsum]; exact Finset.sum_le_sum fun a _ ↦ by split_ifs; exacts [le_rfl, hx a]
    · have hhle := (posCostLevel c).le_iff_le.mpr hh
      by_cases h₂a : posCostLevel c h₂ ≤ c a; · simp [h₂a, hhle.trans h₂a]
      by_cases h₁a : posCostLevel c h₁ ≤ c a <;> simp [h₂a, h₁a, hx a]

/-- **Lower boundedness of the sorting objective** over `SortingFiber c n x`. -/
theorem bddBelow_sortingLinearObj_sortingFiber (w : Fin n → ℝ) :
    BddBelow (sortingLinearObj w c '' SortingFiber c n x) := by
  refine ⟨-∑ ℓ : Fin n, ∑ a : α, |w ℓ * c a|, ?_⟩
  rintro _ ⟨xSort, hxS, rfl⟩
  rw [sortingLinearObj_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have hmul : -(w ℓ * c a * xSort a ℓ) ≤ |w ℓ * c a| := by
    have hle : |w ℓ * c a * xSort a ℓ| ≤ |w ℓ * c a| := by
      rw [abs_mul, abs_of_nonneg (hxS.1 a ℓ).1]
      exact mul_le_of_le_one_right (abs_nonneg _) (hxS.1 a ℓ).2
    exact (neg_le_abs _).trans hle
  linarith

/-- **Lower boundedness of the sorting objective** over `StaircaseSortingFiber c n x`. -/
theorem bddBelow_sortingLinearObj_staircaseSortingFiber (w : Fin n → ℝ) :
    BddBelow (sortingLinearObj w c '' StaircaseSortingFiber c n x) := by
  refine ⟨-∑ ℓ : Fin n, ∑ a : α, |w ℓ * c a|, ?_⟩
  rintro _ ⟨xSort, hxS, rfl⟩
  rw [sortingLinearObj_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have hmul : -(w ℓ * c a * xSort a ℓ) ≤ |w ℓ * c a| := by
    have hle : |w ℓ * c a * xSort a ℓ| ≤ |w ℓ * c a| := by
      rw [abs_mul, abs_of_nonneg (hxS.1 a ℓ).1]
      exact mul_le_of_le_one_right (abs_nonneg _) (hxS.1 a ℓ).2
    exact (neg_le_abs _).trans hle
  linarith

/-- **Lower boundedness of the covering objective** over `CoveringFiber c n x`. -/
theorem bddBelow_coveringLinearObj_coveringFiber (w : Fin n → ℝ) :
    BddBelow (coveringLinearObj w c '' CoveringFiber c n x) := by
  refine ⟨-∑ ℓ : Fin n, ∑ h : Fin (posCostCount c), |w ℓ * posCostStep c h|, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  rw [coveringLinearObj_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun h _ ↦ ?_
  have hmul : -(w ℓ * u ℓ h * posCostStep c h) ≤ |w ℓ * posCostStep c h| := by
    have hle : |w ℓ * posCostStep c h * u ℓ h| ≤ |w ℓ * posCostStep c h| := by
      rw [abs_mul, abs_of_nonneg (hu.1 ℓ h).1]
      exact mul_le_of_le_one_right (abs_nonneg _) (hu.1 ℓ h).2
    have heq : w ℓ * u ℓ h * posCostStep c h = w ℓ * posCostStep c h * u ℓ h := by ring
    exact heq ▸ (neg_le_abs _).trans hle
  linarith

/-- **LP relaxation dominance** between `SortingFiber` and `StaircaseSortingFiber`. -/
theorem sInf_sortingLinearObj_le_sInf_staircaseSortingFiber (w : Fin n → ℝ)
    (hc : ∀ a : α, 0 ≤ c a) (hx : ∀ a : α, 0 ≤ x a) (hsum : ∑ a : α, x a = (n : ℝ)) :
    sInf (sortingLinearObj w c '' SortingFiber c n x) ≤
      sInf (sortingLinearObj w c '' StaircaseSortingFiber c n x) :=
  csInf_le_csInf (bddBelow_sortingLinearObj_sortingFiber w)
    ((staircaseSortingFiber_nonempty_iff.mpr ⟨hx, hsum⟩).image _)
    (Set.image_mono (staircaseSortingFiber_subset_sortingFiber hc))

/-- **LP relaxation equality** between `StaircaseSortingFiber` and `CoveringFiber`. -/
theorem sInf_staircaseSortingFiber_eq_sInf_coveringLinearObj (w : Fin n → ℝ)
    (hc : ∀ a : α, 0 ≤ c a) (hx : ∀ a : α, 0 ≤ x a) (hsum : ∑ a : α, x a = (n : ℝ)) :
    sInf (sortingLinearObj w c '' StaircaseSortingFiber c n x) =
      sInf (coveringLinearObj w c '' CoveringFiber c n x) := by
  have himg : sortingLinearObj w c '' StaircaseSortingFiber c n x =
      coveringLinearObj w c '' CoveringFiber c n x := by
    rw [← image_toCovering_staircaseSortingFiber_eq hc hx hsum, Set.image_image]
    exact Set.image_congr fun xSort _ ↦ (coveringLinearObj_toCovering w hc xSort).symm
  rw [himg]

/-- **Binary sorting points map to binary covering points.** -/
theorem toCovering_mem_coveringFiber_of_binary {xSort : α → Fin n → ℝ}
    (hxSort : xSort ∈ SortingFiber c n x) (hbin : ∀ a ℓ, xSort a ℓ = 0 ∨ xSort a ℓ = 1) :
    toCovering c xSort ∈ CoveringFiber c n x ∧
      ∀ ℓ h, toCovering c xSort ℓ h = 0 ∨ toCovering c xSort ℓ h = 1 := by
  classical
  have hex (ℓ : Fin n) := exists_eq_ite_of_binary_sum_eq_one (fun a ↦ hbin a ℓ) (hxSort.2.2.1 ℓ)
  let pick (ℓ : Fin n) : α := (hex ℓ).choose
  have hpick (a : α) (ℓ : Fin n) : xSort a ℓ = if a = pick ℓ then 1 else 0 := (hex ℓ).choose_spec a
  have hcost (ℓ : Fin n) : ∑ a : α, c a * xSort a ℓ = c (pick ℓ) := by
    simp_rw [hpick _ ℓ, mul_ite, mul_one, mul_zero]; simp
  have hcov (ℓ : Fin n) (h : Fin (posCostCount c)) :
      toCovering c xSort ℓ h = if posCostLevel c h ≤ c (pick ℓ) then 1 else 0 := by
    rw [toCovering_apply]; simp_rw [hpick _ ℓ]; exact sum_ite_eq_indicator _ _
  refine ⟨⟨fun ℓ h ↦ by rw [hcov]; split_ifs <;> norm_num, ?_, ?_, ?_⟩,
    fun ℓ h ↦ by rw [hcov]; split_ifs <;> simp⟩
  · intro h; simp only [toCovering_apply]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ by split_ifs; exacts [hxSort.2.1 a, by simp]
  · intro h ℓ₁ ℓ₂ hsucc; rw [hcov ℓ₁ h, hcov ℓ₂ h]
    have hcle : c (pick ℓ₁) ≤ c (pick ℓ₂) := by
      have hle := hxSort.2.2.2 ℓ₁ ℓ₂ hsucc; rwa [hcost ℓ₁, hcost ℓ₂] at hle
    by_cases h₁ : posCostLevel c h ≤ c (pick ℓ₁); · simp [h₁, h₁.trans hcle]
    split_ifs <;> norm_num
  · intro ℓ h₁ h₂ hsucc; rw [hcov ℓ h₂, hcov ℓ h₁]
    have hhle := (posCostLevel c).le_iff_le.mpr (Fin.le_def.mpr (by omega) : h₁ ≤ h₂)
    by_cases h₂p : posCostLevel c h₂ ≤ c (pick ℓ); · simp [h₂p, hhle.trans h₂p]
    split_ifs <;> norm_num

/-- **Integral binary reconstruction** for `c ≥ 0` and `{0, 1}`-valued `x` and `u`. -/
theorem exists_binary_sortingFiber_of_binary_coveringFiber
    {u : Fin n → Fin (posCostCount c) → ℝ} (hc : ∀ a : α, 0 ≤ c a)
    (hx_bin : ∀ a : α, x a = 0 ∨ x a = 1) (hsum : ∑ a : α, x a = (n : ℝ))
    (hu : u ∈ CoveringFiber c n x) (hu_bin : ∀ ℓ h, u ℓ h = 0 ∨ u ℓ h = 1) :
    ∃ xSort : α → Fin n → ℝ, xSort ∈ SortingFiber c n x ∧
      (∀ a ℓ, xSort a ℓ = 0 ∨ xSort a ℓ = 1) ∧ toCovering c xSort = u ∧
      ∀ w : Fin n → ℝ, sortingLinearObj w c xSort = coveringLinearObj w c u := by
  classical
  have hmass_bin (ℓ : Fin n) (k : Fin (posCostCount c + 1)) :
      coveringSlotMass c u ℓ k = 0 ∨ coveringSlotMass c u ℓ k = 1 := by
    have hnn := coveringSlotMass_nonneg hu ℓ k
    have hA : Fin.cases (1 : ℝ) (u ℓ) k = (0 : ℝ) ∨ Fin.cases (1 : ℝ) (u ℓ) k = (1 : ℝ) := by
      cases k using Fin.cases <;> simp [hu_bin ℓ]
    have hB : Fin.lastCases (0 : ℝ) (u ℓ) k = (0 : ℝ) ∨
        Fin.lastCases (0 : ℝ) (u ℓ) k = (1 : ℝ) := by
      cases k using Fin.lastCases <;> simp [hu_bin ℓ]
    rw [coveringSlotMass_def] at hnn ⊢
    rcases hA with _ | _ <;> rcases hB with _ | _ <;> first | (left; linarith) | (right; linarith)
  have hslot_ex (ℓ : Fin n) :=
    exists_eq_ite_of_binary_sum_eq_one (hmass_bin ℓ) (sum_coveringSlotMass_eq_one c u ℓ)
  let slotLevel (ℓ : Fin n) : Fin (posCostCount c + 1) := (hslot_ex ℓ).choose
  have hmass_eq (ℓ : Fin n) (k : Fin (posCostCount c + 1)) :
      coveringSlotMass c u ℓ k = if k = slotLevel ℓ then 1 else 0 := (hslot_ex ℓ).choose_spec k
  have hu_eq (ℓ : Fin n) (h : Fin (posCostCount c)) :
      u ℓ h = if h.succ ≤ slotLevel ℓ then 1 else 0 := by
    rw [← sum_coveringSlotMass_ge_succ_eq c u ℓ h]; simp_rw [hmass_eq ℓ]
    exact sum_ite_eq_indicator _ _
  have hslot_mono : Monotone slotLevel := fun ℓ₁ ℓ₂ hle ↦ by
    by_contra hnot; have hlt := lt_of_not_ge hnot
    cases hs₁ : slotLevel ℓ₁ using Fin.cases with
    | zero => exact Fin.not_lt_zero _ (hs₁ ▸ hlt)
    | succ h =>
      have hle_u := coveringFiber_le_of_slot_le hu h hle
      simp only [hu_eq ℓ₁ h, hu_eq ℓ₂ h, hs₁, le_rfl, not_le_of_gt (hs₁ ▸ hlt), ↓reduceIte] at hle_u
      linarith
  let itemLevel (a : {a : α // x a = 1}) : Fin (posCostCount c + 1) :=
    (existsUnique_posCostLevelZero_eq_of_nonneg (hc a.1)).choose
  have hitem_eq (a : {a : α // x a = 1}) : posCostLevelZero c (itemLevel a) = c a.1 :=
    (existsUnique_posCostLevelZero_eq_of_nonneg (hc a.1)).choose_spec.1
  have hcard_eq (k₀ : Fin (posCostCount c + 1)) : Fintype.card {ℓ : Fin n // slotLevel ℓ = k₀} =
      Fintype.card {a : {a : α // x a = 1} // itemLevel a = k₀} := by
    apply Nat.cast_injective (R := ℝ)
    have hL : (Fintype.card {ℓ : Fin n // slotLevel ℓ = k₀} : ℝ) =
        ∑ ℓ : Fin n, coveringSlotMass c u ℓ k₀ := by
      rw [Fintype.card_subtype]; simp_rw [hmass_eq _ k₀, @eq_comm _ k₀]; simp [Finset.sum_boole]
    let eSub : {a : {a : α // x a = 1} // itemLevel a = k₀} ≃
        {a : α // x a = 1 ∧ c a = posCostLevelZero c k₀} :=
      { toFun := fun z ↦ ⟨z.1.1, z.1.2, (z.2 ▸ hitem_eq z.1).symm⟩
        invFun := fun z ↦ ⟨⟨z.1, z.2.1⟩,
          (posCostLevelZero_strictMono c).injective ((hitem_eq ⟨z.1, z.2.1⟩).trans z.2.2)⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have hR : (Fintype.card {a : {a : α // x a = 1} // itemLevel a = k₀} : ℝ) =
        ∑ a : α, if c a = posCostLevelZero c k₀ then x a else 0 := by
      rw [Fintype.card_congr eSub, Fintype.card_subtype, ← Finset.sum_boole]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rcases hx_bin a with h | h <;> by_cases hc0 : c a = posCostLevelZero c k₀ <;> simp [h, hc0]
    rw [hL, hR, sum_slot_coveringSlotMass_eq hc hsum hu k₀]
  let fiberEquiv := fun k₀ ↦ Fintype.equivOfCardEq (hcard_eq k₀)
  let σ : Fin n ≃ {a : α // x a = 1} := (Equiv.sigmaFiberEquiv slotLevel).symm.trans
    ((Equiv.sigmaCongrRight fiberEquiv).trans (Equiv.sigmaFiberEquiv itemLevel))
  have hσ_cost (ℓ : Fin n) : c (σ ℓ).1 = posCostLevelZero c (slotLevel ℓ) :=
    (hitem_eq (σ ℓ)).symm.trans
      (congrArg (posCostLevelZero c) (fiberEquiv (slotLevel ℓ) ⟨ℓ, rfl⟩).2)
  let xSort : α → Fin n → ℝ := fun a ℓ ↦ if a = (σ ℓ).1 then 1 else 0
  have htoCov : toCovering c xSort = u := by
    ext ℓ h; rw [toCovering_apply, hu_eq ℓ h]; dsimp [xSort]; rw [sum_ite_eq_indicator]
    simp only [hσ_cost ℓ, ← posCostLevelZero_succ, (posCostLevelZero_strictMono c).le_iff_le]
  refine ⟨xSort, ⟨fun a ℓ ↦ by dsimp [xSort]; split_ifs <;> norm_num, ?_,
    fun ℓ ↦ by dsimp [xSort]; simp, ?_⟩,
    fun a ℓ ↦ by dsimp [xSort]; split_ifs <;> simp, htoCov, fun w ↦ ?_⟩
  · intro a; rcases hx_bin a with h0 | h1
    · rw [h0]; exact Finset.sum_eq_zero fun ℓ _ ↦ by
        simp [xSort, show a ≠ (σ ℓ).1 from fun h ↦ by linarith [(σ ℓ).2, h ▸ h0]]
    · rw [h1]; have hiff (ℓ : Fin n) : a = (σ ℓ).1 ↔ ℓ = σ.symm ⟨a, h1⟩ :=
        ⟨fun h ↦ σ.eq_symm_apply.mpr (Subtype.ext h.symm),
          fun h ↦ (congrArg Subtype.val (σ.eq_symm_apply.mp h)).symm⟩
      dsimp [xSort]; simp only [hiff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · intro ℓ₁ ℓ₂ hsucc
    have hslot_c (ℓ : Fin n) : ∑ a : α, c a * xSort a ℓ = c (σ ℓ).1 := by
      dsimp [xSort]; simp_rw [mul_ite, mul_one, mul_zero]; simp
    rw [hslot_c ℓ₁, hslot_c ℓ₂, hσ_cost ℓ₁, hσ_cost ℓ₂]
    exact (posCostLevelZero_strictMono c).monotone (hslot_mono (Fin.le_def.mpr (by omega)))
  · rw [← coveringLinearObj_toCovering w hc, htoCov]
end FiberProps

/-- **Marginal projection equality** over any ambient `X ⊆ {x ≥ 0 | ∑ x = n}`. -/
theorem marginal_fibers_eq_of_subset {α : Type*} [Fintype α] (c : α → ℝ) (n : ℕ)
    {X : Set (α → ℝ)} (hX : X ⊆ {x : α → ℝ | (∀ a, 0 ≤ x a) ∧ ∑ a, x a = (n : ℝ)}) :
    {x ∈ X | (SortingFiber c n x).Nonempty} = X ∧
      {x ∈ X | (StaircaseSortingFiber c n x).Nonempty} = X ∧
      {x ∈ X | (CoveringFiber c n x).Nonempty} = X := by
  refine ⟨Set.Subset.antisymm (fun _ h ↦ h.1)
      fun x hx ↦ ⟨hx, sortingFiber_nonempty_iff.mpr (hX hx)⟩,
    Set.Subset.antisymm (fun _ h ↦ h.1)
      fun x hx ↦ ⟨hx, staircaseSortingFiber_nonempty_iff.mpr (hX hx)⟩,
    Set.Subset.antisymm (fun _ h ↦ h.1)
      fun x hx ↦ ⟨hx, coveringFiber_nonempty_of_sum_eq (hX hx).1 (hX hx).2⟩⟩

/-- **Marginal projection equality** across `CoveringFiber`, `StaircaseSortingFiber`, and
`SortingFiber` over `{x ≥ 0 | ∑ x = n}`. -/
theorem marginal_coveringFiber_eq_sortingFiber {α : Type*} [Fintype α] (c : α → ℝ) (n : ℕ) :
    {x : α → ℝ | (∀ a, 0 ≤ x a) ∧ ∑ a, x a = (n : ℝ) ∧ (CoveringFiber c n x).Nonempty} =
      {x : α → ℝ | (∀ a, 0 ≤ x a) ∧ ∑ a, x a = (n : ℝ) ∧ (SortingFiber c n x).Nonempty} := by
  ext x; simp only [Set.mem_ofPred_eq, sortingFiber_nonempty_iff]; constructor
  · rintro ⟨hx, hsum, -⟩; exact ⟨hx, hsum, hx, hsum⟩
  · rintro ⟨hx, hsum, -⟩; exact ⟨hx, hsum, coveringFiber_nonempty_of_sum_eq hx hsum⟩

/-- **Explicit `Fin 3` (`n = 2`) fractional counterexample** separating `toCovering c ''
SortingFiber c 2 x` from `CoveringFiber c 2 x` and `StaircaseSortingFiber`. -/
theorem exists_fin3_mem_sortingFiber_toCovering_not_mem_coveringFiber :
    ∃ (c : Fin 3 → ℝ) (x : Fin 3 → ℝ) (xSort : Fin 3 → Fin 2 → ℝ),
      (∀ a, 0 ≤ c a) ∧ xSort ∈ SortingFiber c 2 x ∧ toCovering c xSort ∉ CoveringFiber c 2 x ∧
        xSort ∉ StaircaseSortingFiber c 2 x := by
  let c : Fin 3 → ℝ := ![1, 2, 3]; let x : Fin 3 → ℝ := ![1 / 2, 1, 1 / 2]
  let xSort : Fin 3 → Fin 2 → ℝ := ![![1 / 2, 0], ![0, 1], ![1 / 2, 0]]
  refine ⟨c, x, xSort, ?_, ?_, ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]; norm_num [c]
  · simp only [mem_sortingFiber_iff, Fin.forall_fin_succ, Fin.forall_fin_zero, Fin.sum_univ_two,
      Fin.sum_univ_three]
    norm_num [c, x, xSort]
  · intro hu; obtain ⟨h₃, hh₃, -⟩ :=
      existsUnique_posCostLevel_eq_of_pos (c := c) (a := (2 : Fin 3)) (by norm_num [c])
    have hu0 : toCovering c xSort 0 h₃ = 1 / 2 := by
      rw [toCovering_apply, hh₃, Fin.sum_univ_three]; norm_num [c, xSort]
    have hu1 : toCovering c xSort 1 h₃ = 0 := by
      rw [toCovering_apply, hh₃, Fin.sum_univ_three]; norm_num [c, xSort]
    linarith [hu.2.2.1 h₃ 0 1 rfl]
  · intro hstair; obtain ⟨h₃, hh₃, -⟩ :=
      existsUnique_posCostLevel_eq_of_pos (c := c) (a := (2 : Fin 3)) (by norm_num [c])
    have hineq := hstair.2.2.2 h₃ 0 1 rfl
    simp only [hh₃, Fin.sum_univ_three] at hineq
    norm_num [c, xSort] at hineq
end PolyhedralComparison
section NoTies
section ExplicitCost
variable {α : Type*} [Fintype α] (c : α → ℝ) (hc_pos : ∀ a : α, 0 < c a)
  (hc_inj : Function.Injective c)
/-- Canonical bijection `Fin (posCostCount c) ≃ α` under strictly positive injective costs. -/
noncomputable def posCostIndexEquiv : Fin (posCostCount c) ≃ α where
  toFun h := (exists_eq_posCostLevel c h).choose
  invFun a := (existsUnique_posCostLevel_eq_of_pos (hc_pos a)).choose
  left_inv h := (posCostLevel c).injective ((existsUnique_posCostLevel_eq_of_pos
    (hc_pos (exists_eq_posCostLevel c h).choose)).choose_spec.1.trans
    (exists_eq_posCostLevel c h).choose_spec)
  right_inv a := hc_inj ((exists_eq_posCostLevel c
    (existsUnique_posCostLevel_eq_of_pos (hc_pos a)).choose).choose_spec.trans
    (existsUnique_posCostLevel_eq_of_pos (hc_pos a)).choose_spec.1)

/-- Evaluating `c` at `posCostIndexEquiv c hc_pos hc_inj h` yields `posCostLevel c h`. -/
theorem c_posCostIndexEquiv_apply (h : Fin (posCostCount c)) :
    c (posCostIndexEquiv c hc_pos hc_inj h) = posCostLevel c h :=
  (exists_eq_posCostLevel c h).choose_spec

/-- Evaluating `posCostLevel c` at `(posCostIndexEquiv c hc_pos hc_inj).symm a` yields `c a`. -/
@[simp, grind =] theorem posCostLevel_posCostIndexEquiv_symm_apply (a : α) :
    posCostLevel c ((posCostIndexEquiv c hc_pos hc_inj).symm a) = c a :=
  (existsUnique_posCostLevel_eq_of_pos (hc_pos a)).choose_spec.1

/-- Uniqueness of the ordering equivalence `Fin (posCostCount c) ≃ α` satisfying
`∀ h, c (e h) = posCostLevel c h` when `c` is injective. -/
theorem eq_posCostIndexEquiv_of_c_eq {e : Fin (posCostCount c) ≃ α}
    (he : ∀ h : Fin (posCostCount c), c (e h) = posCostLevel c h) :
    e = posCostIndexEquiv c hc_pos hc_inj := by
  ext h; exact hc_inj ((he h).trans (c_posCostIndexEquiv_apply c hc_pos hc_inj h).symm)

/-- Under strictly positive injective `c`, `posCostLevel c h ≤ c (posCostIndexEquiv ... r) ↔ h ≤ r`.
-/
theorem posCostLevel_le_c_posCostIndexEquiv_iff (h r : Fin (posCostCount c)) :
    posCostLevel c h ≤ c (posCostIndexEquiv c hc_pos hc_inj r) ↔ h ≤ r := by
  rw [c_posCostIndexEquiv_apply c hc_pos hc_inj r]; exact (posCostLevel c).le_iff_le

/-- Upper-triangular summation formula for `toCovering c xSort` under strictly positive injective
costs `c`. -/
theorem toCovering_eq_sum_ge_of_injective {n : ℕ} (xSort : α → Fin n → ℝ) (ℓ : Fin n)
    (h : Fin (posCostCount c)) :
    toCovering c xSort ℓ h = ∑ r : Fin (posCostCount c),
      if h ≤ r then xSort (posCostIndexEquiv c hc_pos hc_inj r) ℓ else 0 := by
  rw [toCovering_apply, ← Equiv.sum_comp (posCostIndexEquiv c hc_pos hc_inj)]
  simp only [posCostLevel_le_c_posCostIndexEquiv_iff]

/-- Explicit bidiagonal difference inverse `f⁻¹` for strictly positive injective costs. -/
noncomputable def fromCoveringNoTies {n : ℕ} (u : Fin n → Fin (posCostCount c) → ℝ)
    (a : α) (ℓ : Fin n) : ℝ :=
  coveringSlotMass c u ℓ ((posCostIndexEquiv c hc_pos hc_inj).symm a).succ

/-- Definitional unfolding of `PaperLib.Optimization.fromCoveringNoTies`. -/
theorem fromCoveringNoTies_def {n : ℕ} (u : Fin n → Fin (posCostCount c) → ℝ) (a : α) (ℓ : Fin n) :
    fromCoveringNoTies c hc_pos hc_inj u a ℓ =
      coveringSlotMass c u ℓ ((posCostIndexEquiv c hc_pos hc_inj).symm a).succ := by
  unfold fromCoveringNoTies; rfl

/-- Evaluating `fromCoveringNoTies` at `posCostIndexEquiv c hc_pos hc_inj h` yields the bidiagonal
difference `u ℓ h - u ℓ (h + 1)`. -/
@[simp, grind =] theorem fromCoveringNoTies_posCostIndexEquiv {n : ℕ}
    (u : Fin n → Fin (posCostCount c) → ℝ) (h : Fin (posCostCount c)) (ℓ : Fin n) :
    fromCoveringNoTies c hc_pos hc_inj u (posCostIndexEquiv c hc_pos hc_inj h) ℓ =
      u ℓ h - Fin.lastCases (0 : ℝ) (u ℓ) h.succ := by simp [fromCoveringNoTies_def]

/-- **Right inverse on the entire ambient space** for strictly positive injective costs `c`. -/
@[simp] theorem toCovering_fromCoveringNoTies {n : ℕ} (u : Fin n → Fin (posCostCount c) → ℝ) :
    toCovering c (fromCoveringNoTies c hc_pos hc_inj u) = u := by
  ext ℓ h; rw [toCovering_eq_sum_ge_of_injective c hc_pos hc_inj]
  have htail := sum_coveringSlotMass_ge_succ_eq c u ℓ h; rw [Fin.sum_univ_succ] at htail
  simp only [not_le_of_gt (Fin.succ_pos h), ↓reduceIte, Fin.succ_le_succ_iff,
    coveringSlotMass_succ, zero_add] at htail
  simpa only [fromCoveringNoTies_posCostIndexEquiv] using htail

/-- **Left inverse on the entire ambient space** for strictly positive injective costs `c`. -/
@[simp] theorem fromCoveringNoTies_toCovering {n : ℕ} (xSort : α → Fin n → ℝ) :
    fromCoveringNoTies c hc_pos hc_inj (toCovering c xSort) = xSort := by
  ext a ℓ; set e := posCostIndexEquiv c hc_pos hc_inj; set h := e.symm a
  rw [← e.apply_symm_apply a, fromCoveringNoTies_posCostIndexEquiv]
  have hu₁ : toCovering c xSort ℓ h =
      ∑ j : Fin (posCostCount c), if h ≤ j then xSort (e j) ℓ else 0 :=
    toCovering_eq_sum_ge_of_injective c hc_pos hc_inj xSort ℓ h
  have hu₂ : Fin.lastCases (0 : ℝ) (toCovering c xSort ℓ) h.succ =
      ∑ j : Fin (posCostCount c), if h < j then xSort (e j) ℓ else 0 := by
    cases hs : h.succ using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last]; symm; refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hval : (h : ℕ) + 1 = posCostCount c := congrArg Fin.val hs
      simp [show ¬ h < j from fun hlt ↦ by have := j.isLt; have : (h : ℕ) < j := hlt; omega]
    | cast h' =>
      simp only [Fin.lastCases_castSucc, toCovering_eq_sum_ge_of_injective c hc_pos hc_inj]
      have hval : (h : ℕ) + 1 = (h' : ℕ) := congrArg Fin.val hs
      exact Finset.sum_congr rfl fun j _ ↦ by
        change (if h' ≤ j then xSort (e j) ℓ else 0) = if h < j then xSort (e j) ℓ else 0
        simp [show (h' ≤ j ↔ h < j) by simp only [Fin.le_def, Fin.lt_def]; omega]
  rw [hu₁, hu₂, ← Finset.sum_sub_distrib]; simp_rw [ite_le_sub_ite_lt]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, h, e.apply_symm_apply a]

/-- **Labbé's recursive piecewise-minimum reconstruction formula** under no ties. -/
noncomputable def labbeFromCovering {n : ℕ} (x : α → ℝ)
    (u : Fin n → Fin (posCostCount c) → ℝ) (a : α) (ℓ : Fin n) : ℝ :=
  let h := (posCostIndexEquiv c hc_pos hc_inj).symm a
  if x a = 0 ∨ ∀ ℓ' : Fin n, ℓ' ≤ ℓ → coveringSlotMass c u ℓ' h.succ ≤ 0 then 0
  else min (x a - (Finset.univ.filter (· < ℓ)).attach.sum fun k ↦
    labbeFromCovering x u a k.1) (coveringSlotMass c u ℓ h.succ)
termination_by (ℓ : ℕ)
decreasing_by exact (Finset.mem_filter.mp k.2).2

/-- Unfolding equation for `PaperLib.Optimization.labbeFromCovering` in terms of
`∑ k : Fin n, if k < ℓ`. -/
theorem labbeFromCovering_def {n : ℕ} (x : α → ℝ) (u : Fin n → Fin (posCostCount c) → ℝ)
    (a : α) (ℓ : Fin n) : labbeFromCovering c hc_pos hc_inj x u a ℓ =
      if x a = 0 ∨ ∀ ℓ' : Fin n, ℓ' ≤ ℓ →
          coveringSlotMass c u ℓ' ((posCostIndexEquiv c hc_pos hc_inj).symm a).succ ≤ 0 then 0
      else min (x a - ∑ k : Fin n, if k < ℓ then labbeFromCovering c hc_pos hc_inj x u a k else 0)
        (coveringSlotMass c u ℓ ((posCostIndexEquiv c hc_pos hc_inj).symm a).succ) := by
  conv_lhs => rw [labbeFromCovering]
  rw [Finset.sum_attach (Finset.univ.filter (· < ℓ))
    (fun k ↦ labbeFromCovering c hc_pos hc_inj x u a k), Finset.sum_filter]
end ExplicitCost
section ImplicitCost
variable {α : Type*} [Fintype α] {c : α → ℝ} (hc_pos : ∀ a : α, 0 < c a)
  (hc_inj : Function.Injective c)
include hc_pos hc_inj in
/-- When `c : α → ℝ` is strictly positive and injective, `posCostCount c = Fintype.card α`. -/
theorem posCostCount_eq_card_of_injective : posCostCount c = Fintype.card α := by
  rw [posCostCount_def, posCostValues_def, Finset.filter_eq_self.mpr fun r hr ↦ by
    rcases Finset.mem_image.mp hr with ⟨a, -, rfl⟩; exact hc_pos a]
  rw [Finset.card_image_of_injective _ hc_inj, Finset.card_univ]

include hc_pos hc_inj in
/-- **Injectivity of `toCovering`** under strictly positive injective costs `c`. -/
theorem injective_toCovering_of_injective {n : ℕ} : Function.Injective (toCovering c (n := n)) :=
  Function.LeftInverse.injective (fromCoveringNoTies_toCovering c hc_pos hc_inj)

private lemma sum_slot_coveringSlotMass_noTies {n : ℕ} {x : α → ℝ}
    {u : Fin n → Fin (posCostCount c) → ℝ} (hu : u ∈ CoveringFiber c n x) (a : α) :
    ∑ k : Fin n, coveringSlotMass c u k ((posCostIndexEquiv c hc_pos hc_inj).symm a).succ =
      x a := by
  classical
  rw [sum_slot_coveringSlotMass_succ_eq hu]
  have hiff (b : α) : c b = posCostLevel c ((posCostIndexEquiv c hc_pos hc_inj).symm a) ↔ b = a :=
    ⟨fun hb ↦ hc_inj (hb.trans (posCostLevel_posCostIndexEquiv_symm_apply c hc_pos hc_inj a)),
      fun hb ↦ hb ▸ (posCostLevel_posCostIndexEquiv_symm_apply c hc_pos hc_inj a).symm⟩
  simp only [hiff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Coincidence of `fromCovering` and `fromCoveringNoTies`** on `CoveringFiber c n x`. -/
theorem fromCovering_eq_fromCoveringNoTies {n : ℕ} {x : α → ℝ}
    {u : Fin n → Fin (posCostCount c) → ℝ} (hu : u ∈ CoveringFiber c n x) :
    fromCovering c x u = fromCoveringNoTies c hc_pos hc_inj u := by
  classical
  ext a ℓ; set h := (posCostIndexEquiv c hc_pos hc_inj).symm a
  have hk : c a = posCostLevelZero c h.succ := by simp [h]
  rw [fromCovering_eq_of_levelZero hk ℓ, fromCoveringNoTies_def]
  have hdenom : (∑ b : α, if c b = posCostLevelZero c h.succ then x b else 0) = x a := by
    have hiff (b : α) : c b = posCostLevelZero c h.succ ↔ b = a :=
      ⟨fun hb ↦ hc_inj (hb.trans hk.symm), fun hb ↦ hb ▸ hk⟩
    simp only [hiff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [hdenom]; by_cases hxa : x a = 0
  · simp only [hxa, ↓reduceIte]
    exact ((Finset.sum_eq_zero_iff_of_nonneg fun ℓ' _ ↦ coveringSlotMass_nonneg hu ℓ' h.succ).mp
      ((sum_slot_coveringSlotMass_noTies hc_pos hc_inj hu a).trans hxa) ℓ (Finset.mem_univ ℓ)).symm
  · simp only [hxa, ↓reduceIte, div_self hxa, one_mul]; rfl

/-- **Feasibility of `fromCoveringNoTies`** in `StaircaseSortingFiber c n x` for
`u ∈ CoveringFiber c n x` when `c` is strictly positive and injective, `x ≥ 0`, and `∑ x = n`. -/
theorem fromCoveringNoTies_mem_staircaseSortingFiber {n : ℕ} {x : α → ℝ}
    {u : Fin n → Fin (posCostCount c) → ℝ} (hx : ∀ a : α, 0 ≤ x a)
    (hsum : ∑ a : α, x a = (n : ℝ)) (hu : u ∈ CoveringFiber c n x) :
    fromCoveringNoTies c hc_pos hc_inj u ∈ StaircaseSortingFiber c n x := by
  rw [← fromCovering_eq_fromCoveringNoTies hc_pos hc_inj hu]
  exact fromCovering_mem_staircaseSortingFiber (fun a ↦ (hc_pos a).le) hx hsum hu

include hc_pos hc_inj in
/-- **Restricted bijection `StaircaseSortingFiber c n x ≃ CoveringFiber c n x`** induced by
`toCovering c` under strictly positive injective costs `c`, `x ≥ 0`, and `∑ x = n`. -/
theorem bijOn_toCovering_staircaseSortingFiber {n : ℕ} {x : α → ℝ} (hx : ∀ a : α, 0 ≤ x a)
    (hsum : ∑ a : α, x a = (n : ℝ)) :
    Set.BijOn (toCovering c (n := n)) (StaircaseSortingFiber c n x) (CoveringFiber c n x) := by
  refine ⟨fun _ hxS ↦ toCovering_mem_coveringFiber_of_mem_staircase hxS,
    (injective_toCovering_of_injective hc_pos hc_inj).injOn, fun u hu ↦ ?_⟩
  exact ⟨fromCoveringNoTies c hc_pos hc_inj u,
    fromCoveringNoTies_mem_staircaseSortingFiber hc_pos hc_inj hx hsum hu,
    toCovering_fromCoveringNoTies c hc_pos hc_inj u⟩

/-- **Coincidence of Labbé's piecewise-minimum formula with `fromCoveringNoTies`**. -/
theorem labbeFromCovering_eq_fromCoveringNoTies {n : ℕ} {x : α → ℝ}
    {u : Fin n → Fin (posCostCount c) → ℝ} (hu : u ∈ CoveringFiber c n x) :
    labbeFromCovering c hc_pos hc_inj x u = fromCoveringNoTies c hc_pos hc_inj u := by
  ext a ℓ; set h := (posCostIndexEquiv c hc_pos hc_inj).symm a
  have hsum_xa : ∑ k : Fin n, coveringSlotMass c u k h.succ = x a :=
    sum_slot_coveringSlotMass_noTies hc_pos hc_inj hu a
  induction ℓ using WellFoundedLT.induction with
  | ind ℓ ih =>
    rw [labbeFromCovering_def, fromCoveringNoTies_def]
    change (if x a = 0 ∨ ∀ ℓ' : Fin n, ℓ' ≤ ℓ → coveringSlotMass c u ℓ' h.succ ≤ 0 then 0
      else min (x a - ∑ k : Fin n, if k < ℓ then labbeFromCovering c hc_pos hc_inj x u a k else 0)
        (coveringSlotMass c u ℓ h.succ)) = coveringSlotMass c u ℓ h.succ
    by_cases hcond : x a = 0 ∨ ∀ ℓ' : Fin n, ℓ' ≤ ℓ → coveringSlotMass c u ℓ' h.succ ≤ 0
    · simp only [hcond, ↓reduceIte]; rcases hcond with hxa | hall
      · exact ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ coveringSlotMass_nonneg hu k h.succ).mp
          (hsum_xa.trans hxa) ℓ (Finset.mem_univ ℓ)).symm
      · exact le_antisymm (coveringSlotMass_nonneg hu ℓ h.succ) (hall ℓ le_rfl)
    · simp only [hcond, ↓reduceIte]
      have hpre : (∑ k : Fin n, if k < ℓ then labbeFromCovering c hc_pos hc_inj x u a k else 0) =
          ∑ k : Fin n, if k < ℓ then coveringSlotMass c u k h.succ else 0 :=
        Finset.sum_congr rfl fun k _ ↦ by
          by_cases hk : k < ℓ; · simp only [hk, ↓reduceIte, ih k hk, fromCoveringNoTies_def]; rfl
          simp [hk]
      rw [hpre]; refine min_eq_right ?_
      have hsplit : x a - (∑ k : Fin n, if k < ℓ then coveringSlotMass c u k h.succ else 0) =
          ∑ k : Fin n, if ℓ ≤ k then coveringSlotMass c u k h.succ else 0 := by
        rw [← hsum_xa, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by
          by_cases hk : k < ℓ <;> simp [hk, not_le_of_gt, le_of_not_gt]
      rw [hsplit]; simpa using Finset.single_le_sum
        (f := fun k : Fin n ↦ if ℓ ≤ k then coveringSlotMass c u k h.succ else 0)
        (fun k _ ↦ by split_ifs; exacts [coveringSlotMass_nonneg hu k h.succ, le_rfl])
        (Finset.mem_univ ℓ)
end ImplicitCost
end NoTies
end PaperLib.Optimization
