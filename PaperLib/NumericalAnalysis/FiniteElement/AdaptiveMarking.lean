module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive Finite Element Marking, Cancellation, and Subdomain Splitting

Domain-agnostic combinatorial and order-theoretic foundations for adaptive finite element methods
(AFEM) on finite meshes `T : Finset α`: oscillating-sign error cancellation in linearly ordered
abelian groups, the four-stage AFEM loop and conforming refinement steps, global maximum-threshold
and Dörfler bulk marking, signed threshold sets, two-subdomain starvation vs. split-domain marking,
geometric DOF growth sequences with telescoping linear-work bounds, and `[Nontrivial]` witnesses.

## Main declarations

* **Cancellation (`Finset` & `FiniteElement`)**: `Finset.abs_sum_add_two_nsmul_min_le_sum_abs`,
  `Finset.abs_sum_lt_sum_abs_of_exists_pos_neg`, `Finset.abs_sum_eq_sum_abs_iff`,
  `Finset.abs_sum_lt_sum_abs_iff`, `positiveThresholdElements`, `negativeThresholdElements`,
  `abs_sum_lt_sum_abs_of_threshold_nonempty`.
* **AFEM & refinement**: `AFEMStage`, `afemNextStage`, `afemNextStage_iterate_four`,
  `IsConformingRefinementStep`, `isConformingRefinementStep_of_subdivision`,
  `isConformingRefinementStep_of_bisection`, `monotone_card_of_isConformingRefinementStep`,
  `strictMono_card_of_isConformingRefinementStep`.
* **Threshold & Dörfler**: `maxIndicator`, `IsWithinTolerance`, `globalThresholdMark`,
  `globalThresholdMark_anti`, `globalThresholdMark_eq_empty_of_one_le`,
  `globalThresholdMark_nonempty`, `IsDorflerMarked`, `exists_minimal_card_isDorflerMarked`,
  `isDorflerMarked_globalThresholdMark`, `isDorflerMarked_globalThresholdMark_inv_card`.
* **Split marking**: `splitThresholdMark`, `globalThresholdMark_union_subset_splitThresholdMark`,
  `splitThresholdMark_inter_left`, `splitThresholdMark_inter_right`,
  `globalThresholdMark_union_inter_right_eq_empty`,
  `globalThresholdMark_union_eq_left_of_dominated`, `splitThresholdMark_nonempty_both`.
* **Geometric growth & witnesses**: `geometricDofSeq`, `sum_geometricDofSeq_mul_sub_one`,
  `le_mul_pow_of_step_ratio_le`, `mul_pow_le_of_step_ratio_ge`,
  `sum_range_mul_sub_one_le_of_step_ratio_ge`, and concrete separation witnesses.
-/

@[expose] public section

/-! ### 1. Oscillating-Sign Error Cancellation (`Finset`) -/
namespace Finset
section SignCancellation
variable {α G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

private lemma abs_add_add_two_nsmul_min_le {a b : G} (ha : 0 ≤ a) (hb : b ≤ 0) :
    |a + b| + 2 • min a (-b) ≤ |a| + |b| := by
  rw [abs_of_nonneg ha, abs_of_nonpos hb, two_nsmul]
  rcases le_total 0 (a + b) with h | h
  · rw [abs_of_nonneg h]; have hmb : min a (-b) ≤ -b := min_le_right _ _
    have h1 : b + min a (-b) ≤ 0 := by rw [← add_neg_cancel b]; exact add_le_add le_rfl hmb
    calc a + b + (min a (-b) + min a (-b)) = a + (b + min a (-b)) + min a (-b) := by abel
      _ ≤ a + 0 + -b := add_le_add (add_le_add le_rfl h1) hmb
      _ = a + -b := by simp
  · rw [abs_of_nonpos h]; have hma : min a (-b) ≤ a := min_le_left _ _
    have h1 : -a + min a (-b) ≤ 0 := by rw [← neg_add_cancel a]; exact add_le_add le_rfl hma
    calc -(a + b) + (min a (-b) + min a (-b)) = (-a + min a (-b)) + min a (-b) + -b := by abel
      _ ≤ 0 + a + -b := add_le_add (add_le_add h1 hma) le_rfl
      _ = a + -b := by simp

/-- Quantitative cancellation gap: for distinct `kPos, kNeg ∈ T` with `0 ≤ e kPos` and `e kNeg ≤ 0`,
`|∑ K ∈ T, e K| + 2 • min (e kPos) (-e kNeg) ≤ ∑ K ∈ T, |e K|`. -/
theorem abs_sum_add_two_nsmul_min_le_sum_abs {T : Finset α} {e : α → G} {kPos kNeg : α}
    (hPos : kPos ∈ T) (hNeg : kNeg ∈ T) (hne : kPos ≠ kNeg)
    (hepos : 0 ≤ e kPos) (heneg : e kNeg ≤ 0) :
    |∑ K ∈ T, e K| + 2 • min (e kPos) (-e kNeg) ≤ ∑ K ∈ T, |e K| := by
  classical
  have hmem : kNeg ∈ T.erase kPos := mem_erase.mpr ⟨hne.symm, hNeg⟩
  let R := (T.erase kPos).erase kNeg
  have hsum : ∑ K ∈ T, e K = (e kPos + e kNeg) + ∑ K ∈ R, e K := by
    rw [← add_sum_erase _ _ hPos, ← add_sum_erase _ _ hmem, add_assoc]
  have habs : ∑ K ∈ T, |e K| = (|e kPos| + |e kNeg|) + ∑ K ∈ R, |e K| := by
    rw [← add_sum_erase _ _ hPos, ← add_sum_erase _ _ hmem, add_assoc]
  calc |∑ K ∈ T, e K| + 2 • min (e kPos) (-e kNeg)
      = |(e kPos + e kNeg) + ∑ K ∈ R, e K| + 2 • min (e kPos) (-e kNeg) := by rw [hsum]
    _ ≤ (|e kPos + e kNeg| + |∑ K ∈ R, e K|) + 2 • min (e kPos) (-e kNeg) :=
        add_le_add (abs_add_le _ _) le_rfl
    _ = (|e kPos + e kNeg| + 2 • min (e kPos) (-e kNeg)) + |∑ K ∈ R, e K| := by rw [add_right_comm]
    _ ≤ (|e kPos| + |e kNeg|) + ∑ K ∈ R, |e K| :=
        add_le_add (abs_add_add_two_nsmul_min_le hepos heneg) (abs_sum_le_sum_abs _ _)
    _ = ∑ K ∈ T, |e K| := habs.symm

/-- Strict triangle inequality under sign oscillation: opposite signs imply `|∑ e| < ∑ |e|`. -/
theorem abs_sum_lt_sum_abs_of_exists_pos_neg {T : Finset α} {e : α → G}
    (hpos : ∃ kPos ∈ T, 0 < e kPos) (hneg : ∃ kNeg ∈ T, e kNeg < 0) :
    |∑ K ∈ T, e K| < ∑ K ∈ T, |e K| := by
  obtain ⟨kPos, hPos, hepos⟩ := hpos; obtain ⟨kNeg, hNeg, heneg⟩ := hneg
  have hmin : 0 < min (e kPos) (-e kNeg) := lt_min hepos (neg_pos.mpr heneg)
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (by rw [two_nsmul]; exact add_pos hmin hmin))
    (abs_sum_add_two_nsmul_min_le_sum_abs hPos hNeg (fun h ↦ lt_asymm (h ▸ hepos) heneg)
      hepos.le heneg.le)

/-- Equality holds in `|∑ K ∈ T, e K| ≤ ∑ K ∈ T, |e K|` iff all terms share a weak sign. -/
theorem abs_sum_eq_sum_abs_iff {T : Finset α} {e : α → G} :
    |∑ K ∈ T, e K| = ∑ K ∈ T, |e K| ↔ (∀ K ∈ T, 0 ≤ e K) ∨ (∀ K ∈ T, e K ≤ 0) := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h.elim (fun hp ↦ ?_) (fun hn ↦ ?_)⟩
  · by_contra hnot; push Not at hnot
    obtain ⟨⟨kNeg, hNeg, heneg⟩, ⟨kPos, hPos, hepos⟩⟩ := hnot
    exact (abs_sum_lt_sum_abs_of_exists_pos_neg ⟨kPos, hPos, hepos⟩ ⟨kNeg, hNeg, heneg⟩).ne heq
  · rw [abs_of_nonneg (sum_nonneg hp)]
    exact sum_congr rfl fun K hK ↦ (abs_of_nonneg (hp K hK)).symm
  · rw [abs_of_nonpos (sum_nonpos hn), ← sum_neg_distrib]
    exact sum_congr rfl fun K hK ↦ (abs_of_nonpos (hn K hK)).symm

/-- Strict inequality `|∑ K ∈ T, e K| < ∑ K ∈ T, |e K|` holds iff `e` changes sign on `T`. -/
theorem abs_sum_lt_sum_abs_iff {T : Finset α} {e : α → G} :
    |∑ K ∈ T, e K| < ∑ K ∈ T, |e K| ↔ (∃ kPos ∈ T, 0 < e kPos) ∧ (∃ kNeg ∈ T, e kNeg < 0) :=
  ⟨fun hlt ↦ by
    have hnot : ¬ ((∀ K ∈ T, 0 ≤ e K) ∨ (∀ K ∈ T, e K ≤ 0)) :=
      fun h ↦ hlt.ne (abs_sum_eq_sum_abs_iff.mpr h)
    push Not at hnot; exact ⟨hnot.2, hnot.1⟩,
    fun ⟨hp, hn⟩ ↦ abs_sum_lt_sum_abs_of_exists_pos_neg hp hn⟩
end SignCancellation
end Finset

namespace FiniteElement

/-! ### 2. Four-Stage AFEM Loop and Conforming Refinement Steps -/
section AFEMLoop

/-- The four canonical stages of the AFEM loop: `solve → estimate → mark → refine → solve`. -/
inductive AFEMStage
  /-- Solve the discrete finite element problem on the current mesh. -/
  | solve
  /-- Compute elementwise a posteriori error indicators. -/
  | estimate
  /-- Select a subset of mesh elements for refinement. -/
  | mark
  /-- Subdivide marked elements and restore mesh conformity. -/
  | refine
  deriving DecidableEq, Repr

/-- `AFEMStage` has at least two distinct stages (`solve ≠ estimate`). -/
instance instNontrivialAFEMStage : Nontrivial AFEMStage := ⟨⟨.solve, .estimate, nofun⟩⟩

/-- Advance one step in the cyclic four-stage AFEM loop. -/
def afemNextStage : AFEMStage → AFEMStage
  | .solve => .estimate | .estimate => .mark | .mark => .refine | .refine => .solve

@[simp, grind =] theorem afemNextStage_solve : afemNextStage .solve = .estimate := rfl

@[simp, grind =] theorem afemNextStage_estimate : afemNextStage .estimate = .mark := rfl

@[simp, grind =] theorem afemNextStage_mark : afemNextStage .mark = .refine := rfl

@[simp, grind =] theorem afemNextStage_refine : afemNextStage .refine = .solve := rfl

/-- Four consecutive AFEM transitions return to the starting stage. -/
@[simp] theorem afemNextStage_iterate_four (s : AFEMStage) : afemNextStage^[4] s = s := by
  cases s <;> rfl

/-- No AFEM stage is fixed by a single transition. -/
theorem afemNextStage_ne_self (s : AFEMStage) : afemNextStage s ≠ s := by cases s <;> decide

/-- The single-step AFEM transition is a bijection on `AFEMStage` (inverse `afemNextStage^[3]`). -/
theorem afemNextStage_bijective : Function.Bijective afemNextStage :=
  Function.bijective_iff_has_inverse.mpr
    ⟨afemNextStage^[3], fun s ↦ by cases s <;> rfl, fun s ↦ by cases s <;> rfl⟩

/-- Mixin characterizing a conforming mesh refinement step from `coarse` to `fine` given `marked`:
marked elements lie in `coarse` and are replaced (`Disjoint marked fine`), cardinality is
nondecreasing, and cardinality strictly increases whenever `marked` is nonempty. -/
class IsConformingRefinementStep {α : Type*} (coarse fine marked : Finset α) : Prop where
  /-- Every marked element belongs to the coarse mesh. -/
  marked_subset : marked ⊆ coarse
  /-- Marked elements are replaced by finer children and do not remain in `fine`. -/
  disjoint_marked_fine : Disjoint marked fine
  /-- Refinement never decreases element count. -/
  card_le : coarse.card ≤ fine.card
  /-- Any nonempty marking strictly increases element count. -/
  card_lt_of_nonempty : marked.Nonempty → coarse.card < fine.card

variable {α : Type*}
@[grind =] theorem isConformingRefinementStep_iff {coarse fine marked : Finset α} :
    IsConformingRefinementStep coarse fine marked ↔
      marked ⊆ coarse ∧ Disjoint marked fine ∧ coarse.card ≤ fine.card ∧
        (marked.Nonempty → coarse.card < fine.card) :=
  ⟨fun h ↦ ⟨h.marked_subset, h.disjoint_marked_fine, h.card_le, h.card_lt_of_nonempty⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- Leaving a mesh unchanged with empty marked set is a conforming refinement step. -/
theorem isConformingRefinementStep_refl (coarse : Finset α) :
    IsConformingRefinementStep coarse coarse ∅ :=
  ⟨Finset.empty_subset _, Finset.disjoint_empty_left _, le_rfl,
    fun h ↦ (Finset.not_nonempty_empty h).elim⟩

/-- Every marked element is absent from the refined mesh `fine`. -/
theorem IsConformingRefinementStep.notMem_fine_of_mem_marked {coarse fine marked : Finset α}
    (h : IsConformingRefinementStep coarse fine marked) {K : α} (hK : K ∈ marked) : K ∉ fine :=
  Finset.disjoint_left.mp h.disjoint_marked_fine hK

/-- Every marked element lies in the closure set `coarse \ fine` of refined elements. -/
theorem IsConformingRefinementStep.marked_subset_sdiff [DecidableEq α]
    {coarse fine marked : Finset α} (h : IsConformingRefinementStep coarse fine marked) :
    marked ⊆ coarse \ fine := Finset.subset_sdiff.mpr ⟨h.marked_subset, h.disjoint_marked_fine⟩

/-- Subdivision constructor: replacing `closure ⊆ coarse` (containing `marked`) by a disjoint fresh
set `newElems` of at least as many elements (strictly more if `marked.Nonempty`) is conforming. -/
theorem isConformingRefinementStep_of_subdivision [DecidableEq α]
    {coarse fine marked closure newElems : Finset α}
    (hm : marked ⊆ closure) (hc : closure ⊆ coarse) (hd : Disjoint coarse newElems)
    (hfine : fine = (coarse \ closure) ∪ newElems) (hcard : closure.card ≤ newElems.card)
    (hstrict : marked.Nonempty → closure.card < newElems.card) :
    IsConformingRefinementStep coarse fine marked := by
  have hcf : fine.card = coarse.card - closure.card + newElems.card := by
    rw [hfine, Finset.card_union_of_disjoint (hd.mono_left Finset.sdiff_subset),
      Finset.card_sdiff_of_subset hc]
  have hcle : closure.card ≤ coarse.card := Finset.card_le_card hc
  refine ⟨hm.trans hc, ?_, by omega, fun hne ↦ by have := hstrict hne; omega⟩
  rw [hfine, Finset.disjoint_union_right]
  exact ⟨Finset.disjoint_left.mpr fun _ hK hKf ↦ (Finset.mem_sdiff.mp hKf).2 (hm hK),
    hd.mono_left (hm.trans hc)⟩

/-- Bisection constructor: replacing `closure` by at least two children per element is
conforming. -/
theorem isConformingRefinementStep_of_bisection [DecidableEq α]
    {coarse fine marked closure newElems : Finset α}
    (hm : marked ⊆ closure) (hc : closure ⊆ coarse) (hd : Disjoint coarse newElems)
    (hfine : fine = (coarse \ closure) ∪ newElems) (hbisect : 2 * closure.card ≤ newElems.card) :
    IsConformingRefinementStep coarse fine marked :=
  isConformingRefinementStep_of_subdivision hm hc hd hfine (by omega) fun hne ↦ by
    have := Finset.card_pos.mpr (hne.mono hm); omega

/-- Conforming refinement produces monotonically nondecreasing mesh cardinalities. -/
theorem monotone_card_of_isConformingRefinementStep {T M : ℕ → Finset α}
    (h : ∀ k, IsConformingRefinementStep (T k) (T (k + 1)) (M k)) :
    Monotone (fun k ↦ (T k).card) := monotone_nat_of_le_succ fun k ↦ (h k).card_le

/-- Under nonempty marking at every step, mesh cardinality is strictly increasing. -/
theorem strictMono_card_of_isConformingRefinementStep {T M : ℕ → Finset α}
    (h : ∀ k, IsConformingRefinementStep (T k) (T (k + 1)) (M k))
    (hne : ∀ k, (M k).Nonempty) : StrictMono (fun k ↦ (T k).card) :=
  strictMono_nat_of_lt_succ fun k ↦ (h k).card_lt_of_nonempty (hne k)

end AFEMLoop

/-! ### 3. Global Threshold Marking and Stopping Criteria -/
section ThresholdMarking
variable {α : Type*}

/-- Maximum elementwise error indicator on `T`, defaulting to `0` on `∅`. -/
noncomputable def maxIndicator (T : Finset α) (η : α → ℝ) : ℝ :=
  if h : T.Nonempty then T.sup' h η else 0

theorem maxIndicator_def (T : Finset α) (η : α → ℝ) :
    maxIndicator T η = if h : T.Nonempty then T.sup' h η else 0 := rfl

@[simp] theorem maxIndicator_empty (η : α → ℝ) : maxIndicator (∅ : Finset α) η = 0 :=
  dite_eq_right (fun h ↦ (Finset.not_nonempty_empty h).elim)

/-- On a nonempty mesh `T`, `maxIndicator T η` agrees with `Finset.sup'`. -/
theorem maxIndicator_eq_sup' {T : Finset α} (h : T.Nonempty) (η : α → ℝ) :
    maxIndicator T η = T.sup' h η := by simp [maxIndicator, h]

@[simp] theorem maxIndicator_singleton (K : α) (η : α → ℝ) : maxIndicator {K} η = η K := by
  simp [maxIndicator]

/-- Every element in `T` has indicator value bounded above by `maxIndicator T η`. -/
theorem le_maxIndicator {T : Finset α} {η : α → ℝ} {K : α} (hK : K ∈ T) :
    η K ≤ maxIndicator T η := by rw [maxIndicator_eq_sup' ⟨K, hK⟩]; exact Finset.le_sup' η hK

/-- Characterization of upper bounds on `maxIndicator T η` for nonempty `T`. -/
theorem maxIndicator_le_iff {T : Finset α} {η : α → ℝ} (hT : T.Nonempty) {c : ℝ} :
    maxIndicator T η ≤ c ↔ ∀ K ∈ T, η K ≤ c := by rw [maxIndicator_eq_sup' hT, Finset.sup'_le_iff]

/-- Nonnegative element indicators yield `0 ≤ maxIndicator T η`. -/
theorem maxIndicator_nonneg {T : Finset α} {η : α → ℝ} (hη : ∀ K ∈ T, 0 ≤ η K) :
    0 ≤ maxIndicator T η := by
  by_cases hT : T.Nonempty
  · obtain ⟨K, hK⟩ := hT; exact (hη K hK).trans (le_maxIndicator hK)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT, maxIndicator_empty]

/-- Strictly positive `maxIndicator T η` implies that `T` is nonempty. -/
theorem nonempty_of_maxIndicator_pos {T : Finset α} {η : α → ℝ} (h : 0 < maxIndicator T η) :
    T.Nonempty := by
  by_contra he; rw [Finset.not_nonempty_iff_eq_empty.mp he, maxIndicator_empty] at h
  exact lt_irrefl 0 h

/-- On any nonempty finite mesh `T`, some element attains `maxIndicator T η`. -/
theorem exists_mem_eq_maxIndicator {T : Finset α} {η : α → ℝ} (hT : T.Nonempty) :
    ∃ K ∈ T, η K = maxIndicator T η := by
  rw [maxIndicator_eq_sup' hT]
  obtain ⟨K, hK, heq⟩ := Finset.exists_mem_eq_sup' hT η; exact ⟨K, hK, heq.symm⟩

/-- Monotonicity of `maxIndicator` under nonempty subset inclusion. -/
theorem maxIndicator_mono {S T : Finset α} {η : α → ℝ} (hST : S ⊆ T) (hS : S.Nonempty) :
    maxIndicator S η ≤ maxIndicator T η :=
  (maxIndicator_le_iff hS).mpr fun _ hK ↦ le_maxIndicator (hST hK)

/-- Monotonicity of `maxIndicator` under subset inclusion for nonnegative indicators. -/
theorem maxIndicator_mono_of_nonneg {S T : Finset α} {η : α → ℝ}
    (hST : S ⊆ T) (hη : ∀ K ∈ T, 0 ≤ η K) : maxIndicator S η ≤ maxIndicator T η := by
  by_cases hS : S.Nonempty
  · exact maxIndicator_mono hST hS
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, maxIndicator_empty]; exact maxIndicator_nonneg hη

/-- Exact union formula for `maxIndicator` under nonnegativity (handling empty subdomains). -/
theorem maxIndicator_union_of_nonneg [DecidableEq α] {T₁ T₂ : Finset α} {η : α → ℝ}
    (h₁ : ∀ K ∈ T₁, 0 ≤ η K) (h₂ : ∀ K ∈ T₂, 0 ≤ η K) :
    maxIndicator (T₁ ∪ T₂) η = max (maxIndicator T₁ η) (maxIndicator T₂ η) := by
  by_cases hn₁ : T₁.Nonempty
  · by_cases hn₂ : T₂.Nonempty
    · rw [maxIndicator_eq_sup' (hn₁.mono Finset.subset_union_left),
        maxIndicator_eq_sup' hn₁, maxIndicator_eq_sup' hn₂, Finset.sup'_union]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn₂, Finset.union_empty, maxIndicator_empty,
        max_eq_left (maxIndicator_nonneg h₁)]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn₁, Finset.empty_union, maxIndicator_empty,
      max_eq_right (maxIndicator_nonneg h₂)]

/-- Generic AFEM stopping predicate: the maximum indicator does not exceed `tol`. -/
def IsWithinTolerance (T : Finset α) (η : α → ℝ) (tol : ℝ) : Prop := maxIndicator T η ≤ tol

theorem isWithinTolerance_def (T : Finset α) (η : α → ℝ) (tol : ℝ) :
    IsWithinTolerance T η tol = (maxIndicator T η ≤ tol) := rfl

@[grind =] theorem isWithinTolerance_iff {T : Finset α} {η : α → ℝ} {tol : ℝ} :
    IsWithinTolerance T η tol ↔ maxIndicator T η ≤ tol := Iff.rfl

/-- Exceeding a nonnegative tolerance implies `0 < maxIndicator T η`. -/
theorem maxIndicator_pos_of_not_isWithinTolerance {T : Finset α} {η : α → ℝ} {tol : ℝ}
    (htol : 0 ≤ tol) (hnot : ¬ IsWithinTolerance T η tol) : 0 < maxIndicator T η :=
  lt_of_le_of_lt htol (lt_of_not_ge hnot)

/-- Global maximum-threshold marking rule: select `K ∈ T` with `γ * maxIndicator T η < η K`. -/
noncomputable def globalThresholdMark (T : Finset α) (η : α → ℝ) (γ : ℝ) : Finset α :=
  T.filter fun K ↦ γ * maxIndicator T η < η K

theorem globalThresholdMark_def (T : Finset α) (η : α → ℝ) (γ : ℝ) :
    globalThresholdMark T η γ = T.filter (fun K ↦ γ * maxIndicator T η < η K) := rfl

@[simp, grind =] theorem mem_globalThresholdMark {T : Finset α} {η : α → ℝ} {γ : ℝ} {K : α} :
    K ∈ globalThresholdMark T η γ ↔ K ∈ T ∧ γ * maxIndicator T η < η K := by
  simp [globalThresholdMark]

@[simp] theorem globalThresholdMark_empty (η : α → ℝ) (γ : ℝ) :
    globalThresholdMark (∅ : Finset α) η γ = ∅ := by simp [globalThresholdMark]

/-- Every globally threshold-marked element belongs to the mesh `T`. -/
theorem globalThresholdMark_subset (T : Finset α) (η : α → ℝ) (γ : ℝ) :
    globalThresholdMark T η γ ⊆ T := Finset.filter_subset _ _

/-- Global threshold marking is antitone in `γ` whenever `0 ≤ maxIndicator T η`. -/
theorem globalThresholdMark_anti {T : Finset α} {η : α → ℝ} (hη : 0 ≤ maxIndicator T η)
    {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) : globalThresholdMark T η γ₂ ⊆ globalThresholdMark T η γ₁ :=
  fun _ hK ↦ by
    rw [mem_globalThresholdMark] at hK ⊢
    exact ⟨hK.1, lt_of_le_of_lt (mul_le_mul_of_nonneg_right hγ hη) hK.2⟩

/-- At `γ ≥ 1` with `0 ≤ maxIndicator T η`, no elements are marked. -/
theorem globalThresholdMark_eq_empty_of_one_le {T : Finset α} {η : α → ℝ}
    (hη : 0 ≤ maxIndicator T η) {γ : ℝ} (hγ : 1 ≤ γ) : globalThresholdMark T η γ = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ hK ↦ by
    rw [mem_globalThresholdMark] at hK
    exact (le_maxIndicator hK.1).not_gt (lt_of_le_of_lt
      (by simpa using mul_le_mul_of_nonneg_right hγ hη) hK.2)

/-- At `γ = 0`, global threshold marking selects precisely elements with `0 < η K`. -/
@[simp] theorem globalThresholdMark_zero (T : Finset α) (η : α → ℝ) :
    globalThresholdMark T η 0 = T.filter (fun K ↦ 0 < η K) := by ext K; simp

/-- At `γ = 0`, strictly positive indicators yield uniform refinement. -/
theorem globalThresholdMark_zero_eq_self {T : Finset α} {η : α → ℝ}
    (hη : ∀ K ∈ T, 0 < η K) : globalThresholdMark T η 0 = T := by
  rw [globalThresholdMark_zero, Finset.filter_true_of_mem]; exact hη

/-- Whenever `0 < maxIndicator T η` and `γ < 1`, some marked element attains `maxIndicator`. -/
theorem exists_mem_globalThresholdMark_eq_maxIndicator {T : Finset α} {η : α → ℝ} {γ : ℝ}
    (hmax : 0 < maxIndicator T η) (hγ : γ < 1) :
    ∃ K ∈ globalThresholdMark T η γ, η K = maxIndicator T η := by
  obtain ⟨K, hK, heq⟩ := exists_mem_eq_maxIndicator (nonempty_of_maxIndicator_pos hmax)
  exact ⟨K, by rw [mem_globalThresholdMark, heq]; exact ⟨hK, by nlinarith⟩, heq⟩

/-- Whenever `0 < maxIndicator T η` and `γ < 1`, the globally marked set is nonempty. -/
theorem globalThresholdMark_nonempty {T : Finset α} {η : α → ℝ} {γ : ℝ}
    (hmax : 0 < maxIndicator T η) (hγ : γ < 1) : (globalThresholdMark T η γ).Nonempty :=
  let ⟨K, hK, _⟩ := exists_mem_globalThresholdMark_eq_maxIndicator hmax hγ; ⟨K, hK⟩

/-- Failing `IsWithinTolerance T η tol` (for `0 ≤ tol`, `γ < 1`) yields a nonempty marked set. -/
theorem globalThresholdMark_nonempty_of_not_isWithinTolerance {T : Finset α} {η : α → ℝ}
    {tol γ : ℝ} (htol : 0 ≤ tol) (hnot : ¬ IsWithinTolerance T η tol) (hγ : γ < 1) :
    (globalThresholdMark T η γ).Nonempty :=
  globalThresholdMark_nonempty (maxIndicator_pos_of_not_isWithinTolerance htol hnot) hγ
end ThresholdMarking

/-! ### 4. Dörfler (Bulk) Marking -/
section DorflerMarking
variable {α : Type*}

/-- Dörfler (bulk) marking criterion with parameter `θ`: `M ⊆ T` captures at least a fraction `θ`
of the squared indicator sum `∑ K ∈ T, (η K) ^ 2`. -/
def IsDorflerMarked (T M : Finset α) (η : α → ℝ) (θ : ℝ) : Prop :=
  M ⊆ T ∧ θ * (∑ K ∈ T, (η K) ^ 2) ≤ ∑ K ∈ M, (η K) ^ 2

theorem isDorflerMarked_def (T M : Finset α) (η : α → ℝ) (θ : ℝ) :
    IsDorflerMarked T M η θ = (M ⊆ T ∧ θ * (∑ K ∈ T, (η K) ^ 2) ≤ ∑ K ∈ M, (η K) ^ 2) := rfl

@[grind =] theorem isDorflerMarked_iff {T M : Finset α} {η : α → ℝ} {θ : ℝ} :
    IsDorflerMarked T M η θ ↔ M ⊆ T ∧ θ * (∑ K ∈ T, (η K) ^ 2) ≤ ∑ K ∈ M, (η K) ^ 2 := Iff.rfl

/-- The whole mesh `T` trivially satisfies Dörfler marking for every `θ ≤ 1`. -/
theorem isDorflerMarked_self {T : Finset α} {η : α → ℝ} {θ : ℝ} (hθ : θ ≤ 1) :
    IsDorflerMarked T T η θ := ⟨Finset.Subset.refl _, by
  simpa using mul_le_mul_of_nonneg_right hθ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg (η _))⟩

/-- Enlarging a Dörfler-marked subset inside `T` preserves the Dörfler property. -/
theorem IsDorflerMarked.mono_marked {T M₁ M₂ : Finset α} {η : α → ℝ} {θ : ℝ}
    (hM : IsDorflerMarked T M₁ η θ) (hsub : M₁ ⊆ M₂) (hM₂ : M₂ ⊆ T) :
    IsDorflerMarked T M₂ η θ :=
  ⟨hM₂, hM.2.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _)⟩

/-- Decreasing the bulk parameter `θ` preserves the Dörfler property. -/
theorem IsDorflerMarked.anti_theta {T M : Finset α} {η : α → ℝ} {θ₁ θ₂ : ℝ}
    (hM : IsDorflerMarked T M η θ₂) (hθ : θ₁ ≤ θ₂) : IsDorflerMarked T M η θ₁ :=
  ⟨hM.1, (mul_le_mul_of_nonneg_right hθ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans hM.2⟩

/-- For `0 < θ` and strictly positive total squared error, any Dörfler-marked set is nonempty. -/
theorem IsDorflerMarked.nonempty_of_pos_sum {T M : Finset α} {η : α → ℝ} {θ : ℝ}
    (hM : IsDorflerMarked T M η θ) (hθ : 0 < θ) (hsum : 0 < ∑ K ∈ T, (η K) ^ 2) : M.Nonempty := by
  by_contra hemp; have hle := hM.2
  rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hle
  linarith [mul_pos hθ hsum]

/-- For every `θ ≤ 1`, there exists a Dörfler-marked subset of `T` of minimum cardinality. -/
theorem exists_minimal_card_isDorflerMarked {T : Finset α} {η : α → ℝ} {θ : ℝ} (hθ : θ ≤ 1) :
    ∃ M, IsDorflerMarked T M η θ ∧ ∀ M', IsDorflerMarked T M' η θ → M.card ≤ M'.card := by
  classical
  have hex : ∃ n : ℕ, ∃ M : Finset α, IsDorflerMarked T M η θ ∧ M.card = n :=
    ⟨T.card, T, isDorflerMarked_self hθ, rfl⟩
  obtain ⟨M, hM, hcard⟩ := Nat.find_spec hex
  exact ⟨M, hM, fun M' hM' ↦ hcard ▸ Nat.find_min' hex ⟨M', hM', rfl⟩⟩

/-- Division-free bridge from threshold marking to bulk marking for nonnegative `η` and `γ < 1`. -/
theorem sum_sq_le_one_add_card_sub_one_mul_sq_globalThresholdMark {T : Finset α} {η : α → ℝ}
    {γ : ℝ} (hη : ∀ K ∈ T, 0 ≤ η K) (hγ1 : γ < 1) :
    ∑ K ∈ T, (η K) ^ 2 ≤
      (1 + ((T.card - 1 : ℕ) : ℝ) * γ ^ 2) * ∑ K ∈ globalThresholdMark T η γ, (η K) ^ 2 := by
  classical
  set M := globalThresholdMark T η γ
  by_cases hpos : 0 < maxIndicator T η
  · obtain ⟨K₀, hK₀M, hK₀eq⟩ := exists_mem_globalThresholdMark_eq_maxIndicator hpos hγ1
    have hMsub : M ⊆ T := globalThresholdMark_subset T η γ
    have hMsum : (maxIndicator T η) ^ 2 ≤ ∑ K ∈ M, (η K) ^ 2 :=
      hK₀eq ▸ Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) hK₀M
    have hcard : ((T \ M).card : ℝ) ≤ ((T.card - 1 : ℕ) : ℝ) := by
      rw [Finset.card_sdiff_of_subset hMsub]
      exact Nat.cast_le.mpr (Nat.sub_le_sub_left (Finset.card_pos.mpr ⟨K₀, hK₀M⟩) T.card)
    have hsdiff : ∑ K ∈ T \ M, (η K) ^ 2 ≤ ((T \ M).card : ℝ) * (γ * maxIndicator T η) ^ 2 :=
      (Finset.sum_le_sum (g := fun _ ↦ (γ * maxIndicator T η) ^ 2) fun K hK ↦ by
        rw [Finset.mem_sdiff, mem_globalThresholdMark] at hK
        exact pow_le_pow_left₀ (hη K hK.1) (le_of_not_gt fun h ↦ hK.2 ⟨hK.1, h⟩) 2).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])
    have hsplit : ∑ K ∈ T, (η K) ^ 2 = ∑ K ∈ M, (η K) ^ 2 + ∑ K ∈ T \ M, (η K) ^ 2 := by
      rw [← Finset.sum_sdiff hMsub, add_comm]
    have h1 := mul_le_mul_of_nonneg_right hcard (sq_nonneg (γ * maxIndicator T η))
    have h2 : ((T.card - 1 : ℕ) : ℝ) * (γ * maxIndicator T η) ^ 2 ≤
        ((T.card - 1 : ℕ) : ℝ) * γ ^ 2 * ∑ K ∈ M, (η K) ^ 2 := by
      rw [mul_pow, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hMsum (by positivity)
    linarith
  · have hz : ∀ K ∈ T, η K = 0 := fun K hK ↦
      le_antisymm ((le_maxIndicator hK).trans (le_of_not_gt hpos)) (hη K hK)
    rw [Finset.sum_eq_zero fun K hK ↦ by simp [hz K hK],
      Finset.sum_eq_zero fun K hK ↦ by simp [hz K (globalThresholdMark_subset T η γ hK)], mul_zero]

/-- Sharp threshold-to-Dörfler theorem: `globalThresholdMark T η γ` is Dörfler-marked with
parameter `1 / (1 + (T.card - 1) * γ ^ 2)`. -/
theorem isDorflerMarked_globalThresholdMark {T : Finset α} {η : α → ℝ} {γ : ℝ}
    (hη : ∀ K ∈ T, 0 ≤ η K) (hγ1 : γ < 1) :
    IsDorflerMarked T (globalThresholdMark T η γ) η
      (1 / (1 + ((T.card - 1 : ℕ) : ℝ) * γ ^ 2)) :=
  ⟨globalThresholdMark_subset T η γ, by
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    exact sum_sq_le_one_add_card_sub_one_mul_sq_globalThresholdMark hη hγ1⟩

/-- Cardinality-based Dörfler corollary: on nonempty `T` with nonnegative `η` and `0 ≤ γ < 1`,
`globalThresholdMark T η γ` is Dörfler-marked with parameter `1 / T.card`. -/
theorem isDorflerMarked_globalThresholdMark_inv_card {T : Finset α} {η : α → ℝ} {γ : ℝ}
    (hT : T.Nonempty) (hη : ∀ K ∈ T, 0 ≤ η K) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    IsDorflerMarked T (globalThresholdMark T η γ) η (1 / (T.card : ℝ)) := by
  refine (isDorflerMarked_globalThresholdMark hη hγ1).anti_theta ?_
  have hge : 1 ≤ T.card := Finset.card_pos.mpr hT
  have h1 : (1 : ℝ) ≤ T.card := Nat.one_le_cast.mpr hge
  have hγsq : γ ^ 2 ≤ 1 := by nlinarith
  exact one_div_le_one_div_of_le (by positivity) (by rw [Nat.cast_sub hge, Nat.cast_one]; nlinarith)
end DorflerMarking

/-! ### 5. Signed Threshold Sets and Threshold-Triggered Cancellation -/
section PositiveThreshold
variable {α G : Type*} [LinearOrder G]
/-- Elements of `T` whose signed error contribution strictly exceeds `δ`. -/
def positiveThresholdElements (T : Finset α) (e : α → G) (δ : G) : Finset α :=
  T.filter fun K ↦ δ < e K

theorem positiveThresholdElements_def (T : Finset α) (e : α → G) (δ : G) :
    positiveThresholdElements T e δ = T.filter (fun K ↦ δ < e K) := rfl

@[simp, grind =] theorem mem_positiveThresholdElements {T : Finset α} {e : α → G} {δ : G} {K : α} :
    K ∈ positiveThresholdElements T e δ ↔ K ∈ T ∧ δ < e K := by simp [positiveThresholdElements]

/-- Every positive-threshold element belongs to `T`. -/
theorem positiveThresholdElements_subset (T : Finset α) (e : α → G) (δ : G) :
    positiveThresholdElements T e δ ⊆ T := Finset.filter_subset _ _
end PositiveThreshold

section NegativeThreshold
variable {α G : Type*} [AddCommGroup G] [LinearOrder G]
/-- Elements of `T` whose signed error contribution lies strictly below `-δ`. -/
def negativeThresholdElements (T : Finset α) (e : α → G) (δ : G) : Finset α :=
  T.filter fun K ↦ e K < -δ

theorem negativeThresholdElements_def (T : Finset α) (e : α → G) (δ : G) :
    negativeThresholdElements T e δ = T.filter (fun K ↦ e K < -δ) := rfl

@[simp, grind =] theorem mem_negativeThresholdElements {T : Finset α} {e : α → G} {δ : G} {K : α} :
    K ∈ negativeThresholdElements T e δ ↔ K ∈ T ∧ e K < -δ := by simp [negativeThresholdElements]

/-- Every negative-threshold element belongs to `T`. -/
theorem negativeThresholdElements_subset (T : Finset α) (e : α → G) (δ : G) :
    negativeThresholdElements T e δ ⊆ T := Finset.filter_subset _ _
end NegativeThreshold

section SignedThresholdCancellation
variable {α G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
/-- For `0 ≤ δ`, the positive and negative threshold element sets are disjoint. -/
theorem disjoint_positiveThresholdElements_negativeThresholdElements
    {T : Finset α} {e : α → G} {δ : G} (hδ : 0 ≤ δ) :
    Disjoint (positiveThresholdElements T e δ) (negativeThresholdElements T e δ) :=
  Finset.disjoint_left.mpr fun _ hp hn ↦ by
    rw [mem_positiveThresholdElements] at hp; rw [mem_negativeThresholdElements] at hn
    exact lt_asymm hp.2 (hn.2.trans_le ((neg_nonpos.mpr hδ).trans hδ))

/-- Quantitative threshold cancellation gap: `|∑ K ∈ T, e K| + 2 • δ < ∑ K ∈ T, |e K|`. -/
theorem abs_sum_add_two_nsmul_lt_sum_abs_of_threshold_nonempty {T : Finset α} {e : α → G} {δ : G}
    (hδ : 0 ≤ δ) (hpos : (positiveThresholdElements T e δ).Nonempty)
    (hneg : (negativeThresholdElements T e δ).Nonempty) :
    |∑ K ∈ T, e K| + 2 • δ < ∑ K ∈ T, |e K| := by
  obtain ⟨kPos, hPos⟩ := hpos; obtain ⟨kNeg, hNeg⟩ := hneg
  rw [mem_positiveThresholdElements] at hPos; rw [mem_negativeThresholdElements] at hNeg
  have hepos : 0 < e kPos := lt_of_le_of_lt hδ hPos.2
  have heneg : e kNeg < 0 := lt_of_lt_of_le hNeg.2 (neg_nonpos.mpr hδ)
  have hmin : δ < min (e kPos) (-e kNeg) := lt_min hPos.2 (lt_neg_of_lt_neg hNeg.2)
  exact lt_of_lt_of_le (add_lt_add_right (by rw [two_nsmul, two_nsmul]; exact add_lt_add hmin hmin)
    _) (Finset.abs_sum_add_two_nsmul_min_le_sum_abs hPos.1 hNeg.1
    (fun h ↦ lt_asymm (h ▸ hepos) heneg) hepos.le heneg.le)

/-- Threshold-triggered strict cancellation under nonempty `δ`-threshold sets (`0 ≤ δ`). -/
theorem abs_sum_lt_sum_abs_of_threshold_nonempty {T : Finset α} {e : α → G} {δ : G} (hδ : 0 ≤ δ)
    (hpos : (positiveThresholdElements T e δ).Nonempty)
    (hneg : (negativeThresholdElements T e δ).Nonempty) : |∑ K ∈ T, e K| < ∑ K ∈ T, |e K| :=
  lt_of_le_of_lt (le_add_of_nonneg_right (nsmul_nonneg hδ 2))
    (abs_sum_add_two_nsmul_lt_sum_abs_of_threshold_nonempty hδ hpos hneg)
end SignedThresholdCancellation

/-! ### 6. Two-Subdomain Starvation and Split-Domain Marking -/
section SplitDomainMarking
variable {α : Type*} [DecidableEq α]
/-- Two-subdomain split threshold marking: mark `T₁` and `T₂` independently and take the union. -/
noncomputable def splitThresholdMark (T₁ T₂ : Finset α) (η : α → ℝ) (γ : ℝ) : Finset α :=
  globalThresholdMark T₁ η γ ∪ globalThresholdMark T₂ η γ

theorem splitThresholdMark_def (T₁ T₂ : Finset α) (η : α → ℝ) (γ : ℝ) :
    splitThresholdMark T₁ T₂ η γ = globalThresholdMark T₁ η γ ∪ globalThresholdMark T₂ η γ := rfl

@[simp, grind =] theorem mem_splitThresholdMark {T₁ T₂ : Finset α} {η : α → ℝ} {γ : ℝ} {K : α} :
    K ∈ splitThresholdMark T₁ T₂ η γ ↔
      (K ∈ T₁ ∧ γ * maxIndicator T₁ η < η K) ∨ (K ∈ T₂ ∧ γ * maxIndicator T₂ η < η K) := by
  simp [splitThresholdMark]

/-- Every split-marked element belongs to the combined mesh `T₁ ∪ T₂`. -/
theorem splitThresholdMark_subset_union (T₁ T₂ : Finset α) (η : α → ℝ) (γ : ℝ) :
    splitThresholdMark T₁ T₂ η γ ⊆ T₁ ∪ T₂ :=
  Finset.union_subset_union (globalThresholdMark_subset _ _ _) (globalThresholdMark_subset _ _ _)

/-- Split threshold marking is symmetric in the two subdomains `T₁` and `T₂`. -/
theorem splitThresholdMark_comm (T₁ T₂ : Finset α) (η : α → ℝ) (γ : ℝ) :
    splitThresholdMark T₁ T₂ η γ = splitThresholdMark T₂ T₁ η γ := Finset.union_comm _ _

/-- Split threshold marking is antitone in `γ` when both subdomain maxima are nonnegative. -/
theorem splitThresholdMark_anti {T₁ T₂ : Finset α} {η : α → ℝ}
    (h₁ : 0 ≤ maxIndicator T₁ η) (h₂ : 0 ≤ maxIndicator T₂ η) {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) :
    splitThresholdMark T₁ T₂ η γ₂ ⊆ splitThresholdMark T₁ T₂ η γ₁ :=
  Finset.union_subset_union (globalThresholdMark_anti h₁ hγ) (globalThresholdMark_anti h₂ hγ)

/-- At `γ ≥ 1` with nonnegative subdomain maxima, split marking selects no elements. -/
theorem splitThresholdMark_eq_empty_of_one_le {T₁ T₂ : Finset α} {η : α → ℝ}
    (h₁ : 0 ≤ maxIndicator T₁ η) (h₂ : 0 ≤ maxIndicator T₂ η) {γ : ℝ} (hγ : 1 ≤ γ) :
    splitThresholdMark T₁ T₂ η γ = ∅ := by
  simp [splitThresholdMark, globalThresholdMark_eq_empty_of_one_le h₁ hγ,
    globalThresholdMark_eq_empty_of_one_le h₂ hγ]

/-- At `γ = 0`, split marking selects all elements when indicators are strictly positive. -/
theorem splitThresholdMark_zero_eq_union {T₁ T₂ : Finset α} {η : α → ℝ}
    (hη : ∀ K ∈ T₁ ∪ T₂, 0 < η K) : splitThresholdMark T₁ T₂ η 0 = T₁ ∪ T₂ := by
  rw [splitThresholdMark,
    globalThresholdMark_zero_eq_self (fun K hK ↦ hη K (Finset.mem_union_left T₂ hK)),
    globalThresholdMark_zero_eq_self (fun K hK ↦ hη K (Finset.mem_union_right T₁ hK))]

/-- For `0 ≤ γ`, split marking always contains global threshold marking on `T₁ ∪ T₂`. -/
theorem globalThresholdMark_union_subset_splitThresholdMark (T₁ T₂ : Finset α) (η : α → ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) : globalThresholdMark (T₁ ∪ T₂) η γ ⊆ splitThresholdMark T₁ T₂ η γ := by
  intro K hK; rw [mem_globalThresholdMark, Finset.mem_union] at hK; rw [mem_splitThresholdMark]
  rcases hK.1 with hK₁ | hK₂
  · exact Or.inl ⟨hK₁, lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (maxIndicator_mono Finset.subset_union_left ⟨K, hK₁⟩) hγ) hK.2⟩
  · exact Or.inr ⟨hK₂, lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (maxIndicator_mono Finset.subset_union_right ⟨K, hK₂⟩) hγ) hK.2⟩

/-- For disjoint `T₁, T₂`, restricting split marking to `T₁` recovers `globalThresholdMark T₁`. -/
theorem splitThresholdMark_inter_left {T₁ T₂ : Finset α} (hd : Disjoint T₁ T₂) (η : α → ℝ)
    (γ : ℝ) : splitThresholdMark T₁ T₂ η γ ∩ T₁ = globalThresholdMark T₁ η γ := by
  ext K; rw [Finset.mem_inter, mem_splitThresholdMark, mem_globalThresholdMark]
  exact ⟨fun ⟨h, hKT₁⟩ ↦ h.elim id (fun h₂ ↦ (Finset.disjoint_left.mp hd hKT₁ h₂.1).elim),
    fun h ↦ ⟨Or.inl h, h.1⟩⟩

/-- For disjoint `T₁, T₂`, restricting split marking to `T₂` recovers `globalThresholdMark T₂`. -/
theorem splitThresholdMark_inter_right {T₁ T₂ : Finset α} (hd : Disjoint T₁ T₂) (η : α → ℝ)
    (γ : ℝ) : splitThresholdMark T₁ T₂ η γ ∩ T₂ = globalThresholdMark T₂ η γ := by
  rw [splitThresholdMark_comm]; exact splitThresholdMark_inter_left hd.symm η γ

/-- **Global Marking Starvation Theorem**: if `0 ≤ γ`, indicators are nonnegative on `T₁, T₂`,
and `maxIndicator T₂ η ≤ γ * maxIndicator T₁ η`, then global marking on `T₁ ∪ T₂` starves `T₂`. -/
theorem globalThresholdMark_union_inter_right_eq_empty {T₁ T₂ : Finset α} {η : α → ℝ} {γ : ℝ}
    (hγ : 0 ≤ γ) (h₁ : ∀ K ∈ T₁, 0 ≤ η K) (h₂ : ∀ K ∈ T₂, 0 ≤ η K)
    (hdom : maxIndicator T₂ η ≤ γ * maxIndicator T₁ η) :
    globalThresholdMark (T₁ ∪ T₂) η γ ∩ T₂ = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ hK ↦ by
    rw [Finset.mem_inter, mem_globalThresholdMark] at hK
    have hmax : maxIndicator T₁ η ≤ maxIndicator (T₁ ∪ T₂) η :=
      maxIndicator_mono_of_nonneg Finset.subset_union_left fun J hJ ↦
        (Finset.mem_union.mp hJ).elim (h₁ J) (h₂ J)
    exact ((le_maxIndicator hK.2).trans (hdom.trans (mul_le_mul_of_nonneg_left hmax hγ))).not_gt
      hK.1.2

/-- Symmetric starvation theorem starving `T₁` when `maxIndicator T₁ η ≤ γ * maxIndicator T₂ η`. -/
theorem globalThresholdMark_union_inter_left_eq_empty {T₁ T₂ : Finset α} {η : α → ℝ} {γ : ℝ}
    (hγ : 0 ≤ γ) (h₁ : ∀ K ∈ T₁, 0 ≤ η K) (h₂ : ∀ K ∈ T₂, 0 ≤ η K)
    (hdom : maxIndicator T₁ η ≤ γ * maxIndicator T₂ η) :
    globalThresholdMark (T₁ ∪ T₂) η γ ∩ T₁ = ∅ := by
  rw [Finset.union_comm]; exact globalThresholdMark_union_inter_right_eq_empty hγ h₂ h₁ hdom

/-- When `T₁` dominates `T₂` under `0 ≤ γ ≤ 1`, global marking on `T₁ ∪ T₂` equals global marking
on `T₁` alone. -/
theorem globalThresholdMark_union_eq_left_of_dominated {T₁ T₂ : Finset α} {η : α → ℝ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (h₁ : ∀ K ∈ T₁, 0 ≤ η K) (h₂ : ∀ K ∈ T₂, 0 ≤ η K)
    (hdom : maxIndicator T₂ η ≤ γ * maxIndicator T₁ η) :
    globalThresholdMark (T₁ ∪ T₂) η γ = globalThresholdMark T₁ η γ := by
  have hmax_le : maxIndicator T₂ η ≤ maxIndicator T₁ η :=
    hdom.trans (by simpa using mul_le_mul_of_nonneg_right hγ1 (maxIndicator_nonneg h₁))
  have hmax_eq : maxIndicator (T₁ ∪ T₂) η = maxIndicator T₁ η := by
    rw [maxIndicator_union_of_nonneg h₁ h₂, max_eq_left hmax_le]
  have hstarve := globalThresholdMark_union_inter_right_eq_empty hγ0 h₁ h₂ hdom
  ext K; rw [mem_globalThresholdMark, mem_globalThresholdMark, hmax_eq]
  refine ⟨fun h ↦ (Finset.mem_union.mp h.1).elim (fun hK₁ ↦ ⟨hK₁, h.2⟩) fun hK₂ ↦ ?_,
    fun h ↦ ⟨Finset.mem_union_left T₂ h.1, h.2⟩⟩
  exact (Finset.notMem_empty K (hstarve ▸ Finset.mem_inter.mpr
    ⟨by rw [mem_globalThresholdMark, hmax_eq]; exact h, hK₂⟩)).elim

/-- **Split Marking Non-Starvation Theorem**: for disjoint `T₁, T₂` with strictly positive local
indicator maxima and `γ < 1`, split marking marks elements in both `T₁` and `T₂`. -/
theorem splitThresholdMark_nonempty_both {T₁ T₂ : Finset α} (hd : Disjoint T₁ T₂) {η : α → ℝ}
    {γ : ℝ} (hγ : γ < 1) (h₁ : 0 < maxIndicator T₁ η) (h₂ : 0 < maxIndicator T₂ η) :
    (splitThresholdMark T₁ T₂ η γ ∩ T₁).Nonempty ∧
      (splitThresholdMark T₁ T₂ η γ ∩ T₂).Nonempty := by
  rw [splitThresholdMark_inter_left hd, splitThresholdMark_inter_right hd]
  exact ⟨globalThresholdMark_nonempty h₁ hγ, globalThresholdMark_nonempty h₂ hγ⟩
end SplitDomainMarking

/-! ### 7. Geometric Degree-of-Freedom Growth Sequences -/
section GeometricGrowth
/-- Exact geometric degree-of-freedom sequence `N₀ * r ^ j` at refinement level `j`. -/
def geometricDofSeq (N₀ r : ℝ) (j : ℕ) : ℝ := N₀ * r ^ j

theorem geometricDofSeq_def (N₀ r : ℝ) (j : ℕ) : geometricDofSeq N₀ r j = N₀ * r ^ j := rfl

@[simp] theorem geometricDofSeq_zero (N₀ r : ℝ) : geometricDofSeq N₀ r 0 = N₀ := by
  simp [geometricDofSeq]

@[simp] theorem geometricDofSeq_succ (N₀ r : ℝ) (j : ℕ) :
    geometricDofSeq N₀ r (j + 1) = r * geometricDofSeq N₀ r j := by
  rw [geometricDofSeq, geometricDofSeq, pow_succ]; ring

/-- Positivity of a geometric DOF sequence with positive base and growth factor. -/
theorem geometricDofSeq_pos {N₀ r : ℝ} (hN₀ : 0 < N₀) (hr : 0 < r) (j : ℕ) :
    0 < geometricDofSeq N₀ r j := by rw [geometricDofSeq]; positivity

/-- Consecutive level ratio of a geometric DOF sequence equals `r`. -/
theorem geometricDofSeq_ratio {N₀ r : ℝ} (hN₀ : N₀ ≠ 0) (hr : r ≠ 0) (j : ℕ) :
    geometricDofSeq N₀ r (j + 1) / geometricDofSeq N₀ r j = r := by
  rw [geometricDofSeq_succ, mul_div_cancel_right₀ r
    (by rw [geometricDofSeq]; exact mul_ne_zero hN₀ (pow_ne_zero j hr))]

/-- For `0 ≤ N₀` and `1 ≤ r`, `geometricDofSeq N₀ r` is monotone in refinement level. -/
theorem monotone_geometricDofSeq {N₀ r : ℝ} (hN₀ : 0 ≤ N₀) (hr : 1 ≤ r) :
    Monotone (geometricDofSeq N₀ r) := monotone_nat_of_le_succ fun j ↦ by
  rw [geometricDofSeq_succ, geometricDofSeq]
  simpa using mul_le_mul_of_nonneg_right hr (mul_nonneg hN₀ (pow_nonneg (by linarith) j))

/-- For `0 < N₀` and `1 < r`, `geometricDofSeq N₀ r` is strictly increasing. -/
theorem strictMono_geometricDofSeq {N₀ r : ℝ} (hN₀ : 0 < N₀) (hr : 1 < r) :
    StrictMono (geometricDofSeq N₀ r) := strictMono_nat_of_lt_succ fun j ↦ by
  rw [geometricDofSeq_succ]; have := geometricDofSeq_pos hN₀ (by linarith) j; nlinarith

/-- Exact telescoping identity `(r - 1) * ∑_{k = 0}^{J} N₀ r ^ k = r * (N₀ r ^ J) - N₀`. -/
theorem sum_geometricDofSeq_mul_sub_one (N₀ r : ℝ) (J : ℕ) :
    (r - 1) * ∑ k ∈ Finset.range (J + 1), geometricDofSeq N₀ r k =
      r * geometricDofSeq N₀ r J - N₀ := by
  induction J with
  | zero => rw [Finset.sum_range_one, geometricDofSeq_zero]; ring
  | succ J ih => rw [Finset.sum_range_succ, mul_add, ih, geometricDofSeq_succ]; ring

/-- Upper geometric envelope from per-level ratio bounds `N (k + 1) ≤ r * N k`. -/
theorem le_mul_pow_of_step_ratio_le {N : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hstep : ∀ k, N (k + 1) ≤ r * N k) (j : ℕ) : N j ≤ N 0 * r ^ j := by
  induction j with
  | zero => simp
  | succ j ih => have := (hstep j).trans (mul_le_mul_of_nonneg_left ih hr); rw [pow_succ]; linarith

/-- Lower geometric envelope from per-level ratio bounds `r * N k ≤ N (k + 1)`. -/
theorem mul_pow_le_of_step_ratio_ge {N : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hstep : ∀ k, r * N k ≤ N (k + 1)) (j : ℕ) : N 0 * r ^ j ≤ N j := by
  induction j with
  | zero => simp
  | succ j ih => have := (mul_le_mul_of_nonneg_left ih hr).trans (hstep j); rw [pow_succ]; linarith

/-- Linear cumulative work bound: `(r - 1) * ∑_{k = 0}^{J} N k ≤ r * N J - N 0`. -/
theorem sum_range_mul_sub_one_le_of_step_ratio_ge {N : ℕ → ℝ} {r : ℝ}
    (hstep : ∀ k, r * N k ≤ N (k + 1)) (J : ℕ) :
    (r - 1) * ∑ k ∈ Finset.range (J + 1), N k ≤ r * N J - N 0 := by
  induction J with
  | zero => rw [Finset.sum_range_one]; linarith
  | succ J ih => rw [Finset.sum_range_succ, mul_add]; linarith [hstep J]
end GeometricGrowth

/-! ### 8. Concrete `[Nontrivial]` Positive, Negative, and Sharpness Witnesses -/
section Witnesses
private lemma maxIndicator_pair {α : Type*} [DecidableEq α] (a b : α) (η : α → ℝ)
    (hab : η b ≤ η a) : maxIndicator {a, b} η = η a :=
  le_antisymm ((maxIndicator_le_iff ⟨a, by simp⟩).mpr fun x hx ↦
    (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (Finset.mem_singleton.mp h) ▸ hab)
    (le_maxIndicator (by simp))

/-- Positive and negative witnesses for `IsConformingRefinementStep`: bisecting `0` in `{0, 1}`
into `{2, 3}` succeeds, while retaining `0` or failing to increase cardinality both fail. -/
theorem exists_isConformingRefinementStep_witnesses :
    (∃ (c f m : Finset ℕ), m.Nonempty ∧ IsConformingRefinementStep c f m) ∧
    (∃ (c f m : Finset ℕ), m ⊆ c ∧ c.card < f.card ∧ ¬ IsConformingRefinementStep c f m) ∧
    (∃ (c f m : Finset ℕ), m ⊆ c ∧ Disjoint m f ∧ c.card ≤ f.card ∧
      ¬ IsConformingRefinementStep c f m) := by
  refine ⟨⟨{0, 1}, {1, 2, 3}, {0}, ⟨0, by simp⟩, isConformingRefinementStep_of_bisection
    (closure := {0}) (newElems := {2, 3}) (Finset.Subset.refl _) (by decide) (by decide)
    (by decide) (by decide)⟩, ⟨{0, 1}, {0, 1, 2}, {0}, by decide, by decide,
    fun h ↦ h.notMem_fine_of_mem_marked (K := 0) (by simp) (by simp)⟩,
    ⟨{0, 1}, {1, 2}, {0}, by decide, by decide, by decide, fun h ↦ ?_⟩⟩
  have hlt := h.card_lt_of_nonempty ⟨0, by simp⟩
  have heq : ({0, 1} : Finset ℕ).card = 2 ∧ ({1, 2} : Finset ℕ).card = 2 := by decide
  omega

/-- Positive/negative witnesses for `IsWithinTolerance` and sharpness of `0 ≤ maxIndicator` at
`γ = 2 ≥ 1` on `Fin 2`. -/
theorem exists_threshold_and_tolerance_witnesses :
    (∃ (T : Finset (Fin 2)) (η : Fin 2 → ℝ), IsWithinTolerance T η 3 ∧ ¬ IsWithinTolerance T η 2 ∧
      (globalThresholdMark T η (1 / 2)).Nonempty) ∧
    (∃ (T : Finset (Fin 2)) (η : Fin 2 → ℝ), (globalThresholdMark T η 2).Nonempty) := by
  let T : Finset (Fin 2) := {1, 0}; let η₁ : Fin 2 → ℝ := ![1, 3]; let η₂ : Fin 2 → ℝ := ![-2, -1]
  have h1 : maxIndicator T η₁ = 3 := by
    simpa [T, η₁] using maxIndicator_pair (1 : Fin 2) 0 η₁ (by norm_num [η₁])
  have h2 : maxIndicator T η₂ = -1 := by
    simpa [T, η₂] using maxIndicator_pair (1 : Fin 2) 0 η₂ (by norm_num [η₂])
  refine ⟨⟨T, η₁, by rw [isWithinTolerance_iff, h1], by rw [isWithinTolerance_iff, h1]; norm_num,
    globalThresholdMark_nonempty_of_not_isWithinTolerance (by norm_num : (0 : ℝ) ≤ 2)
      (by rw [isWithinTolerance_iff, h1]; norm_num) (by norm_num)⟩, ⟨T, η₂, ⟨1, ?_⟩⟩⟩
  rw [mem_globalThresholdMark, h2]; exact ⟨by simp [T], by norm_num [η₂]⟩

/-- Positive and negative witnesses for `IsDorflerMarked` on `Fin 2` (`η = ![3, 4]`). -/
theorem exists_isDorflerMarked_separation_witness :
    ∃ (T M₁ M₂ : Finset (Fin 2)) (η : Fin 2 → ℝ),
      IsDorflerMarked T M₁ η (1 / 2) ∧ ¬ IsDorflerMarked T M₂ η (1 / 2) := by
  let T : Finset (Fin 2) := Finset.univ; let η : Fin 2 → ℝ := ![3, 4]
  refine ⟨T, {1}, {0}, η, ⟨Finset.subset_univ _, by
    rw [Fin.sum_univ_two, Finset.sum_singleton]; norm_num [η]⟩, fun h ↦ ?_⟩
  have hle := h.2; rw [Fin.sum_univ_two, Finset.sum_singleton] at hle; norm_num [η] at hle

/-- Oscillating-sign strict cancellation (`![2, -1]`) vs. same-sign equality (`![2, 1]`). -/
theorem exists_sign_cancellation_and_equality_witness :
    ∃ (T : Finset (Fin 2)) (e₁ e₂ : Fin 2 → ℝ),
      (positiveThresholdElements T e₁ (1 / 2)).Nonempty ∧
      (negativeThresholdElements T e₁ (1 / 2)).Nonempty ∧
      |∑ K ∈ T, e₁ K| < ∑ K ∈ T, |e₁ K| ∧ |∑ K ∈ T, e₂ K| = ∑ K ∈ T, |e₂ K| := by
  let T : Finset (Fin 2) := Finset.univ
  let e₁ : Fin 2 → ℝ := ![2, -1]; let e₂ : Fin 2 → ℝ := ![2, 1]
  have hp : (positiveThresholdElements T e₁ (1 / 2)).Nonempty :=
    ⟨0, by rw [mem_positiveThresholdElements]; exact ⟨Finset.mem_univ 0, by norm_num [e₁]⟩⟩
  have hn : (negativeThresholdElements T e₁ (1 / 2)).Nonempty :=
    ⟨1, by rw [mem_negativeThresholdElements]; exact ⟨Finset.mem_univ 1, by norm_num [e₁]⟩⟩
  exact ⟨T, e₁, e₂, hp, hn, abs_sum_lt_sum_abs_of_threshold_nonempty (by norm_num) hp hn,
    Finset.abs_sum_eq_sum_abs_iff.mpr (Or.inl fun i _ ↦ by fin_cases i <;> norm_num [e₂])⟩

/-- Four-element separation witness contrasting global-marking starvation (`∩ T₂ = ∅`) with
split-domain marking (nonempty in both `T₁` and `T₂`) for `η = ![100, 10, 2, 1]`, `γ = 1 / 2`. -/
theorem exists_starvation_vs_split_marking_witness :
    ∃ (T₁ T₂ : Finset (Fin 4)) (η : Fin 4 → ℝ),
      Disjoint T₁ T₂ ∧ globalThresholdMark (T₁ ∪ T₂) η (1 / 2) ∩ T₂ = ∅ ∧
      (splitThresholdMark T₁ T₂ η (1 / 2) ∩ T₁).Nonempty ∧
      (splitThresholdMark T₁ T₂ η (1 / 2) ∩ T₂).Nonempty := by
  let T₁ : Finset (Fin 4) := {0, 1}; let T₂ : Finset (Fin 4) := {2, 3}
  let η : Fin 4 → ℝ := ![100, 10, 2, 1]
  have hd : Disjoint T₁ T₂ := by decide
  have hmax₁ : maxIndicator T₁ η = 100 := by
    simpa [T₁, η] using maxIndicator_pair (0 : Fin 4) 1 η (by norm_num [η])
  have hmax₂ : maxIndicator T₂ η = 2 := by
    simpa [T₂, η] using maxIndicator_pair (2 : Fin 4) 3 η (by norm_num [η])
  have hnn : ∀ K : Fin 4, 0 ≤ η K := fun K ↦ by fin_cases K <;> norm_num [η]
  have hstarve := globalThresholdMark_union_inter_right_eq_empty (T₁ := T₁) (T₂ := T₂)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (fun K _ ↦ hnn K) (fun K _ ↦ hnn K)
    (by rw [hmax₁, hmax₂]; norm_num)
  have hboth := splitThresholdMark_nonempty_both hd (η := η) (γ := 1 / 2)
    (by norm_num) (by rw [hmax₁]; norm_num) (by rw [hmax₂]; norm_num)
  exact ⟨T₁, T₂, η, hd, hstarve, hboth.1, hboth.2⟩
end Witnesses
end FiniteElement
