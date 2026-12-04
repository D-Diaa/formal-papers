module

public import PaperLib.Probability.SublinearExpectation.Capacity

/-!
# Sub-Possibility and Normal Possibility Contours, Capacities, and Walley Coherence

This module develops sub-possibility contours, normal possibility contours, maxitive upper
possibility and dual necessity capacities, and Walley's finite-sum coherence inequality within
`ProbabilityTheory`:

1. **Sub-possibility and normal possibility contours**: `IsSubPossibilityContour` and
   `IsNormalPossibilityContour`, boundedness and supremum characterizations, sufficient point
   attainment `isNormalPossibilityContour_of_eq_one`, and the sub-normal supremum dichotomy
   `not_isNormalPossibilityContour_iff_sSup_lt_one`.
2. **Upper and lower possibility capacities**: `possUpperProb` and `possLowerProb`, empty/singleton/
   universal evaluations, arbitrary indexed union maxitivity `possUpperProb_iUnion`, dual
   intersection minitivity `possLowerProb_iInter`, and Walley's finite-sum avoiding-sure-loss
   inequality `zero_le_iSup_sum_possUpperProb_sub_indicator`.

## Main declarations

- `ProbabilityTheory.IsSubPossibilityContour`, `ProbabilityTheory.IsNormalPossibilityContour`,
  `ProbabilityTheory.isNormalPossibilityContour_of_eq_one`,
  `ProbabilityTheory.not_isNormalPossibilityContour_iff_sSup_lt_one`.
- `ProbabilityTheory.possUpperProb`, `ProbabilityTheory.possLowerProb`,
  `ProbabilityTheory.possUpperProb_union`, `ProbabilityTheory.possUpperProb_iUnion`,
  `ProbabilityTheory.possLowerProb_inter`, `ProbabilityTheory.possLowerProb_iInter`,
  `ProbabilityTheory.max_possUpperProb_compl_eq_one`,
  `ProbabilityTheory.possLowerProb_le_possUpperProb`,
  `ProbabilityTheory.exists_sum_possUpperProb_add_sub_indicator_nonneg`,
  `ProbabilityTheory.zero_le_iSup_sum_possUpperProb_sub_indicator`,
  `ProbabilityTheory.exists_isSubPossibilityContour_not_isNormalPossibilityContour`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Sub-possibility and possibility contours and capacities -/

section PossibilityContoursAndCapacities

variable {Θ : Type*}

/-- A **sub-possibility contour** on `Θ` is a function `q : Θ → ℝ` taking values in `[0, 1]`. -/
def IsSubPossibilityContour (q : Θ → ℝ) : Prop :=
  ∀ θ, 0 ≤ q θ ∧ q θ ≤ 1

/-- Definitional unfolding of `ProbabilityTheory.IsSubPossibilityContour`. -/
theorem isSubPossibilityContour_def (q : Θ → ℝ) :
    IsSubPossibilityContour q = ∀ θ, 0 ≤ q θ ∧ q θ ≤ 1 := rfl

/-- Pointwise characterization of `ProbabilityTheory.IsSubPossibilityContour`. -/
@[simp, grind =] theorem isSubPossibilityContour_iff {q : Θ → ℝ} :
    IsSubPossibilityContour q ↔ ∀ θ, 0 ≤ q θ ∧ q θ ≤ 1 := Iff.rfl

/-- Pointwise nonnegativity of a sub-possibility contour. -/
theorem IsSubPossibilityContour.nonneg {q : Θ → ℝ} (hq : IsSubPossibilityContour q) (θ : Θ) :
    0 ≤ q θ := (hq θ).1

/-- Pointwise unit upper bound of a sub-possibility contour. -/
theorem IsSubPossibilityContour.le_one {q : Θ → ℝ} (hq : IsSubPossibilityContour q) (θ : Θ) :
    q θ ≤ 1 := (hq θ).2

/-- Under `IsSubPossibilityContour q`, every image `q '' H` is bounded above by `1`. -/
theorem IsSubPossibilityContour.bddAbove_image {q : Θ → ℝ} (hq : IsSubPossibilityContour q)
    (H : Set Θ) : BddAbove (q '' H) :=
  ⟨1, by rintro _ ⟨θ, _, rfl⟩; exact hq.le_one θ⟩

/-- Under `IsSubPossibilityContour q`, `Set.range q` is bounded above by `1`. -/
theorem IsSubPossibilityContour.bddAbove_range {q : Θ → ℝ} (hq : IsSubPossibilityContour q) :
    BddAbove (range q) :=
  ⟨1, by rintro _ ⟨θ, rfl⟩; exact hq.le_one θ⟩

/-- Under `IsSubPossibilityContour q`, `sSup (Set.range q) ≤ 1`. -/
theorem IsSubPossibilityContour.sSup_range_le_one {q : Θ → ℝ} (hq : IsSubPossibilityContour q) :
    sSup (range q) ≤ 1 := by
  rcases isEmpty_or_nonempty Θ with hΘ | hΘ
  · rw [range_eq_empty, Real.sSup_empty]; norm_num
  · exact csSup_le (range_nonempty q) (by rintro _ ⟨θ, rfl⟩; exact hq.le_one θ)

/-- A **possibility contour** on `Θ` is a normalized sub-possibility contour on a nonempty carrier
satisfying `sSup (Set.range q) = 1`. -/
def IsNormalPossibilityContour (q : Θ → ℝ) : Prop :=
  IsSubPossibilityContour q ∧ Nonempty Θ ∧ sSup (range q) = 1

/-- Definitional unfolding of `ProbabilityTheory.IsNormalPossibilityContour`. -/
theorem isNormalPossibilityContour_def (q : Θ → ℝ) :
    IsNormalPossibilityContour q =
      (IsSubPossibilityContour q ∧ Nonempty Θ ∧ sSup (range q) = 1) := rfl

/-- Characterization of `ProbabilityTheory.IsNormalPossibilityContour`. -/
@[simp, grind =] theorem isNormalPossibilityContour_iff {q : Θ → ℝ} :
    IsNormalPossibilityContour q ↔ IsSubPossibilityContour q ∧ Nonempty Θ ∧ sSup (range q) = 1 :=
  Iff.rfl

/-- Every possibility contour is a sub-possibility contour. -/
theorem IsNormalPossibilityContour.isSubPossibilityContour {q : Θ → ℝ}
    (hq : IsNormalPossibilityContour q) :
    IsSubPossibilityContour q := hq.1

/-- The domain of a possibility contour is nonempty. -/
theorem IsNormalPossibilityContour.nonempty {q : Θ → ℝ} (hq : IsNormalPossibilityContour q) :
    Nonempty Θ := hq.2.1

/-- Normalization `sSup (Set.range q) = 1` of a possibility contour. -/
theorem IsNormalPossibilityContour.sSup_range_eq_one {q : Θ → ℝ}
    (hq : IsNormalPossibilityContour q) :
    sSup (range q) = 1 := hq.2.2

/-- Pointwise nonnegativity of a possibility contour. -/
theorem IsNormalPossibilityContour.nonneg {q : Θ → ℝ} (hq : IsNormalPossibilityContour q) (θ : Θ) :
    0 ≤ q θ := hq.1.nonneg θ

/-- Pointwise unit upper bound of a possibility contour. -/
theorem IsNormalPossibilityContour.le_one {q : Θ → ℝ} (hq : IsNormalPossibilityContour q) (θ : Θ) :
    q θ ≤ 1 := hq.1.le_one θ

/-- For any `r < 1`, a possibility contour `q` exceeds `r` at some `θ : Θ`. -/
theorem IsNormalPossibilityContour.exists_gt {q : Θ → ℝ} (hq : IsNormalPossibilityContour q) {r : ℝ}
    (hr : r < 1) : ∃ θ, r < q θ := by
  have := hq.nonempty
  rw [← hq.sSup_range_eq_one, lt_csSup_iff hq.1.bddAbove_range (range_nonempty q)] at hr
  obtain ⟨_, ⟨θ, rfl⟩, hθ⟩ := hr; exact ⟨θ, hθ⟩

/-- A sub-possibility contour attaining `1` at some point `θ₀` is a possibility contour. -/
theorem isNormalPossibilityContour_of_eq_one {q : Θ → ℝ} (hq : IsSubPossibilityContour q) {θ₀ : Θ}
    (hθ₀ : q θ₀ = 1) : IsNormalPossibilityContour q :=
  ⟨hq, ⟨θ₀⟩, le_antisymm hq.sSup_range_le_one
    (hθ₀ ▸ le_csSup hq.bddAbove_range (mem_range_self θ₀))⟩

/-- **Sub-normal contour characterization**: on a nonempty space `Θ`, a sub-possibility contour `q`
fails to be a possibility contour if and only if `sSup (Set.range q) < 1`. -/
theorem not_isNormalPossibilityContour_iff_sSup_lt_one [Nonempty Θ] {q : Θ → ℝ}
    (hq : IsSubPossibilityContour q) :
    ¬ IsNormalPossibilityContour q ↔ sSup (range q) < 1 := by
  rw [isNormalPossibilityContour_iff]
  exact ⟨fun h ↦ lt_of_le_of_ne hq.sSup_range_le_one fun heq ↦ h ⟨hq, ‹Nonempty Θ›, heq⟩,
    fun h ⟨_, _, heq⟩ ↦ h.ne heq⟩

/-- **Possibility upper probability** (possibility measure) $\overline{\Pi}_q(H) = \sup_{\theta \in
H} q(\theta)$ for nonempty `H`, and `0` on `∅`. -/
noncomputable def possUpperProb (q : Θ → ℝ) (H : Set Θ) : ℝ := by
  classical exact if H.Nonempty then sSup (q '' H) else 0

/-- Function-level unfolding of `ProbabilityTheory.possUpperProb`. -/
theorem possUpperProb_def (q : Θ → ℝ) :
    possUpperProb q = fun H ↦ by
      classical exact if H.Nonempty then sSup (q '' H) else 0 := rfl

/-- Evaluation of `possUpperProb q H` on a nonempty assertion `H`. -/
theorem possUpperProb_of_nonempty (q : Θ → ℝ) {H : Set Θ} (hH : H.Nonempty) :
    possUpperProb q H = sSup (q '' H) := by classical simp [possUpperProb_def, hH]

/-- The possibility upper probability of `∅` is `0`. -/
@[simp, grind =] theorem possUpperProb_empty (q : Θ → ℝ) :
    possUpperProb q ∅ = 0 := by classical simp [possUpperProb_def]

/-- The possibility upper probability of `{θ}` equals the contour value `q θ`. -/
@[simp, grind =] theorem possUpperProb_singleton (q : Θ → ℝ) (θ : Θ) :
    possUpperProb q {θ} = q θ := by
  rw [possUpperProb_of_nonempty q (singleton_nonempty θ), image_singleton, csSup_singleton]

/-- On a nonempty domain, `possUpperProb q Set.univ = sSup (Set.range q)`. -/
theorem possUpperProb_univ [Nonempty Θ] (q : Θ → ℝ) :
    possUpperProb q univ = sSup (range q) := by
  rw [possUpperProb_of_nonempty q univ_nonempty, image_univ]

/-- For a possibility contour `q`, `possUpperProb q Set.univ = 1`. -/
theorem possUpperProb_univ_of_isNormalPossibilityContour {q : Θ → ℝ}
    (hq : IsNormalPossibilityContour q) :
    possUpperProb q univ = 1 := by
  have := hq.nonempty; rw [possUpperProb_univ, hq.sSup_range_eq_one]

/-- Every member `θ ∈ H` satisfies `q θ ≤ possUpperProb q H` under `IsSubPossibilityContour q`. -/
theorem le_possUpperProb_of_mem {q : Θ → ℝ} (hq : IsSubPossibilityContour q) {H : Set Θ} {θ : Θ}
    (hθ : θ ∈ H) : q θ ≤ possUpperProb q H := by
  rw [possUpperProb_of_nonempty q ⟨θ, hθ⟩]
  exact le_csSup (hq.bddAbove_image H) (mem_image_of_mem q hθ)

/-- Nonnegativity of `possUpperProb q H` under `IsSubPossibilityContour q`. -/
theorem possUpperProb_nonneg {q : Θ → ℝ} (hq : IsSubPossibilityContour q) (H : Set Θ) :
    0 ≤ possUpperProb q H := by
  rcases H.eq_empty_or_nonempty with rfl | ⟨θ, hθ⟩
  · simp
  · exact (hq.nonneg θ).trans (le_possUpperProb_of_mem hq hθ)

/-- Upper bound `possUpperProb q H ≤ 1` under `IsSubPossibilityContour q`. -/
theorem possUpperProb_le_one {q : Θ → ℝ} (hq : IsSubPossibilityContour q) (H : Set Θ) :
    possUpperProb q H ≤ 1 := by
  rcases H.eq_empty_or_nonempty with rfl | hH
  · simp
  · rw [possUpperProb_of_nonempty q hH]
    exact csSup_le (hH.image q) (by rintro _ ⟨θ, _, rfl⟩; exact hq.le_one θ)

/-- Upper-bound characterization `possUpperProb q H ≤ c ↔ ∀ θ ∈ H, q θ ≤ c` for `0 ≤ c` under
`IsSubPossibilityContour q`. -/
theorem possUpperProb_le_iff {q : Θ → ℝ} (hq : IsSubPossibilityContour q) {H : Set Θ} {c : ℝ}
    (hc : 0 ≤ c) : possUpperProb q H ≤ c ↔ ∀ θ ∈ H, q θ ≤ c := by
  rcases H.eq_empty_or_nonempty with rfl | hH
  · simp [hc]
  · rw [possUpperProb_of_nonempty q hH, csSup_le_iff (hq.bddAbove_image H) (hH.image q),
      forall_mem_image]

/-- Strict lower-bound characterization `r < possUpperProb q H ↔ ∃ θ ∈ H, r < q θ` for `0 ≤ r`
under `IsSubPossibilityContour q`. -/
theorem lt_possUpperProb_iff {q : Θ → ℝ} (hq : IsSubPossibilityContour q) {H : Set Θ} {r : ℝ}
    (hr : 0 ≤ r) : r < possUpperProb q H ↔ ∃ θ ∈ H, r < q θ := by
  rw [← not_iff_not, not_lt, not_exists]; simp_rw [not_and, not_lt]
  exact possUpperProb_le_iff hq hr

/-- **Set monotonicity of `possUpperProb`** under `IsSubPossibilityContour q`. -/
theorem possUpperProb_mono {q : Θ → ℝ} (hq : IsSubPossibilityContour q) {H₁ H₂ : Set Θ}
    (hsub : H₁ ⊆ H₂) : possUpperProb q H₁ ≤ possUpperProb q H₂ :=
  (possUpperProb_le_iff hq (possUpperProb_nonneg hq H₂)).mpr fun _ hθ ↦
    le_possUpperProb_of_mem hq (hsub hθ)

/-- **Binary maxitivity of `possUpperProb`** under `IsSubPossibilityContour q`. -/
theorem possUpperProb_union {q : Θ → ℝ} (hq : IsSubPossibilityContour q) (H₁ H₂ : Set Θ) :
    possUpperProb q (H₁ ∪ H₂) = max (possUpperProb q H₁) (possUpperProb q H₂) := by
  apply le_antisymm
  · rw [possUpperProb_le_iff hq (le_max_of_le_left (possUpperProb_nonneg hq H₁))]
    rintro θ (h₁ | h₂)
    · exact (le_possUpperProb_of_mem hq h₁).trans (le_max_left _ _)
    · exact (le_possUpperProb_of_mem hq h₂).trans (le_max_right _ _)
  · exact max_le (possUpperProb_mono hq subset_union_left)
      (possUpperProb_mono hq subset_union_right)

/-- **Arbitrary indexed union maxitivity of `possUpperProb`** under `IsSubPossibilityContour q`. -/
theorem possUpperProb_iUnion {ι : Type*} {q : Θ → ℝ} (hq : IsSubPossibilityContour q)
    (H : ι → Set Θ) : possUpperProb q (⋃ i, H i) = ⨆ i, possUpperProb q (H i) := by
  rcases isEmpty_or_nonempty ι with hι | hne
  · have huniv : (⋃ i, H i) = ∅ := iUnion_of_empty H
    rw [huniv, possUpperProb_empty, Real.iSup_of_isEmpty]
  · have : Nonempty ι := hne
    obtain ⟨i₀⟩ := hne
    have hbdd : BddAbove (range fun i ↦ possUpperProb q (H i)) :=
      ⟨1, by rintro _ ⟨i, rfl⟩; exact possUpperProb_le_one hq (H i)⟩
    have hnn : 0 ≤ ⨆ i, possUpperProb q (H i) :=
      (possUpperProb_nonneg hq (H i₀)).trans (le_ciSup hbdd i₀)
    apply le_antisymm
    · rw [possUpperProb_le_iff hq hnn]; intro θ hθ; obtain ⟨i, hi⟩ := mem_iUnion.mp hθ
      exact (le_possUpperProb_of_mem hq hi).trans (le_ciSup hbdd i)
    · exact ciSup_le fun i ↦ possUpperProb_mono hq (subset_iUnion H i)

/-- **Possibility lower probability** (necessity measure)
$\underline{\Pi}_q(H) = 1 - \overline{\Pi}_q(H^c)$. -/
noncomputable def possLowerProb (q : Θ → ℝ) (H : Set Θ) : ℝ := 1 - possUpperProb q Hᶜ

/-- Function-level unfolding of `ProbabilityTheory.possLowerProb`. -/
theorem possLowerProb_def (q : Θ → ℝ) :
    possLowerProb q = fun H ↦ 1 - possUpperProb q Hᶜ := rfl

/-- Pointwise evaluation of `ProbabilityTheory.possLowerProb`. -/
@[simp, grind =] theorem possLowerProb_apply (q : Θ → ℝ) (H : Set Θ) :
    possLowerProb q H = 1 - possUpperProb q Hᶜ := rfl

/-- Complement duality expressing `possLowerProb` from `possUpperProb`. -/
theorem possLowerProb_eq_one_sub_possUpperProb_compl (q : Θ → ℝ) (H : Set Θ) :
    possLowerProb q H = 1 - possUpperProb q Hᶜ := rfl

/-- Complement duality expressing `possUpperProb` from `possLowerProb`. -/
theorem possUpperProb_eq_one_sub_possLowerProb_compl (q : Θ → ℝ) (H : Set Θ) :
    possUpperProb q H = 1 - possLowerProb q Hᶜ := by
  rw [possLowerProb_eq_one_sub_possUpperProb_compl, compl_compl, sub_sub_cancel]

/-- The possibility lower probability of `Set.univ` is `1`. -/
theorem possLowerProb_univ (q : Θ → ℝ) : possLowerProb q univ = 1 := by
  rw [possLowerProb_eq_one_sub_possUpperProb_compl, compl_univ, possUpperProb_empty, sub_zero]

/-- For a possibility contour `q`, the possibility lower probability of `∅` is `0`. -/
theorem possLowerProb_empty_of_isNormalPossibilityContour {q : Θ → ℝ}
    (hq : IsNormalPossibilityContour q) :
    possLowerProb q ∅ = 0 := by
  rw [possLowerProb_eq_one_sub_possUpperProb_compl, compl_empty,
    possUpperProb_univ_of_isNormalPossibilityContour hq, sub_self]

/-- Nonnegativity of `possLowerProb q H` under `IsSubPossibilityContour q`. -/
theorem possLowerProb_nonneg {q : Θ → ℝ} (hq : IsSubPossibilityContour q) (H : Set Θ) :
    0 ≤ possLowerProb q H := sub_nonneg.mpr (possUpperProb_le_one hq Hᶜ)

/-- Upper bound `possLowerProb q H ≤ 1` under `IsSubPossibilityContour q`. -/
theorem possLowerProb_le_one {q : Θ → ℝ} (hq : IsSubPossibilityContour q) (H : Set Θ) :
    possLowerProb q H ≤ 1 := sub_le_self 1 (possUpperProb_nonneg hq Hᶜ)

/-- **Set monotonicity of `possLowerProb`** under `IsSubPossibilityContour q`. -/
theorem possLowerProb_mono {q : Θ → ℝ} (hq : IsSubPossibilityContour q) {H₁ H₂ : Set Θ}
    (hsub : H₁ ⊆ H₂) : possLowerProb q H₁ ≤ possLowerProb q H₂ :=
  sub_le_sub_left (possUpperProb_mono hq (compl_subset_compl.mpr hsub)) 1

/-- **Binary intersection minitivity of `possLowerProb`** under `IsSubPossibilityContour q`. -/
theorem possLowerProb_inter {q : Θ → ℝ} (hq : IsSubPossibilityContour q) (H₁ H₂ : Set Θ) :
    possLowerProb q (H₁ ∩ H₂) = min (possLowerProb q H₁) (possLowerProb q H₂) := by
  simp only [possLowerProb_eq_one_sub_possUpperProb_compl, compl_inter, possUpperProb_union hq]
  rcases le_total (possUpperProb q H₁ᶜ) (possUpperProb q H₂ᶜ) with h | h
  · rw [max_eq_right h, min_eq_right (sub_le_sub_left h 1)]
  · rw [max_eq_left h, min_eq_left (sub_le_sub_left h 1)]

/-- **Indexed intersection minitivity of `possLowerProb`** over a nonempty index type under
`IsSubPossibilityContour q`. -/
theorem possLowerProb_iInter {ι : Type*} [Nonempty ι] {q : Θ → ℝ} (hq : IsSubPossibilityContour q)
    (H : ι → Set Θ) : possLowerProb q (⋂ i, H i) = ⨅ i, possLowerProb q (H i) := by
  have hbdd : BddBelow (range fun i ↦ possLowerProb q (H i)) :=
    ⟨0, by rintro _ ⟨i, rfl⟩; exact possLowerProb_nonneg hq (H i)⟩
  have hbddU : BddAbove (range fun i ↦ possUpperProb q (H i)ᶜ) :=
    ⟨1, by rintro _ ⟨i, rfl⟩; exact possUpperProb_le_one hq (H i)ᶜ⟩
  rw [possLowerProb_eq_one_sub_possUpperProb_compl, compl_iInter, possUpperProb_iUnion hq]
  apply le_antisymm
  · refine le_ciInf fun i ↦ ?_
    rw [possLowerProb_eq_one_sub_possUpperProb_compl]
    exact sub_le_sub_left (le_ciSup hbddU i) 1
  · have hsup : (⨆ i, possUpperProb q (H i)ᶜ) ≤ 1 - ⨅ i, possLowerProb q (H i) := by
      refine ciSup_le fun i ↦ ?_
      have hle : (⨅ j, possLowerProb q (H j)) ≤ 1 - possUpperProb q (H i)ᶜ := ciInf_le hbdd i
      linarith
    linarith

/-- **Possibility dichotomy**: for a possibility contour `q` and any `H : Set Θ`,
`max (possUpperProb q H) (possUpperProb q Hᶜ) = 1`. -/
theorem max_possUpperProb_compl_eq_one {q : Θ → ℝ} (hq : IsNormalPossibilityContour q) (H : Set Θ) :
    max (possUpperProb q H) (possUpperProb q Hᶜ) = 1 := by
  rw [← possUpperProb_union hq.isSubPossibilityContour, union_compl_self,
    possUpperProb_univ_of_isNormalPossibilityContour hq]

/-- For a possibility contour `q` and any `H : Set Θ`, `possLowerProb q H ≤ possUpperProb q H`. -/
theorem possLowerProb_le_possUpperProb {q : Θ → ℝ} (hq : IsNormalPossibilityContour q) (H : Set Θ) :
    possLowerProb q H ≤ possUpperProb q H := by
  have h1 : 1 ≤ possUpperProb q H + possUpperProb q Hᶜ := by
    rw [← max_possUpperProb_compl_eq_one hq H]
    exact max_le (le_add_of_nonneg_right (possUpperProb_nonneg hq.1 Hᶜ))
      (le_add_of_nonneg_left (possUpperProb_nonneg hq.1 H))
  rw [possLowerProb_eq_one_sub_possUpperProb_compl]; linarith

/-- **Walley Strict Finite-Sum Avoiding-Sure-Loss Witness**: for any possibility contour `q`,
finite index set `s : Finset ι`, events `H : ι → Set Θ`, and margin `δ > 0`, there exists `θ : Θ`
such that `0 ≤ ∑ k ∈ s, (possUpperProb q (H k) + δ - (H k).indicator 1 θ)`. -/
theorem exists_sum_possUpperProb_add_sub_indicator_nonneg {ι : Type*} {q : Θ → ℝ}
    (hq : IsNormalPossibilityContour q) (s : Finset ι) (H : ι → Set Θ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ, 0 ≤ ∑ k ∈ s, (possUpperProb q (H k) + δ - (H k).indicator 1 θ) := by
  obtain ⟨θ, hθ⟩ := hq.exists_gt
    (show 1 - min (1 / 2) δ < 1 by linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 2) hδ])
  refine ⟨θ, Finset.sum_nonneg fun k _ ↦ ?_⟩
  by_cases hk : θ ∈ H k
  · rw [indicator_of_mem hk, Pi.one_apply]
    linarith [le_possUpperProb_of_mem hq.1 hk, min_le_right (1 / 2 : ℝ) δ]
  · rw [indicator_of_notMem hk]; linarith [possUpperProb_nonneg hq.1 (H k)]

/-- **Walley Finite-Sum Avoiding-Sure-Loss Inequality**: for any possibility contour `q`,
`s : Finset ι`, and `H : ι → Set Θ`,
`0 ≤ ⨆ θ, ∑ k ∈ s, (possUpperProb q (H k) - (H k).indicator 1 θ)`. -/
theorem zero_le_iSup_sum_possUpperProb_sub_indicator {ι : Type*} {q : Θ → ℝ}
    (hq : IsNormalPossibilityContour q) (s : Finset ι) (H : ι → Set Θ) :
    0 ≤ ⨆ θ, ∑ k ∈ s, (possUpperProb q (H k) - (H k).indicator 1 θ) := by
  have := hq.nonempty
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [ciSup_const]
  · have hbdd :
        BddAbove (range fun θ ↦ ∑ k ∈ s, (possUpperProb q (H k) - (H k).indicator 1 θ)) := by
      refine ⟨s.card, ?_⟩; rintro _ ⟨θ, rfl⟩
      calc ∑ k ∈ s, (possUpperProb q (H k) - (H k).indicator 1 θ) ≤ ∑ _k ∈ s, (1 : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ by
              have h1 := possUpperProb_le_one hq.1 (H k)
              have h2 : (0 : ℝ) ≤ (H k).indicator 1 θ :=
                indicator_nonneg (fun _ _ ↦ zero_le_one) θ
              linarith
        _ = s.card := by simp
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
    obtain ⟨θ, hθ⟩ := exists_sum_possUpperProb_add_sub_indicator_nonneg hq s H
      (div_pos hε (by positivity : 0 < 2 * (s.card : ℝ)))
    have hsum_split :
        ∑ k ∈ s, (possUpperProb q (H k) + ε / (2 * s.card) - (H k).indicator 1 θ) =
          (∑ k ∈ s, (possUpperProb q (H k) - (H k).indicator 1 θ)) + ε / 2 := by
      rw [show (∑ k ∈ s, (possUpperProb q (H k) + ε / (2 * s.card) - (H k).indicator 1 θ)) =
          (∑ k ∈ s, (possUpperProb q (H k) - (H k).indicator 1 θ)) +
            ∑ _k ∈ s, (ε / (2 * s.card)) from by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hcard_pos.ne']
    linarith [hθ, hsum_split, le_ciSup hbdd θ]

end PossibilityContoursAndCapacities


/-! ### 2. Concrete separating witnesses on `Bool` -/

section SeparatingWitnesses

private noncomputable def boolSubPossContour (b : Bool) : ℝ :=
  if b then 1 / 2 else 1 / 4

/-- Non-vacuity and separation witness for `IsSubPossibilityContour` vs
`IsNormalPossibilityContour` on `Bool`. -/
theorem exists_isSubPossibilityContour_not_isNormalPossibilityContour :
    (∃ q₁ : Bool → ℝ, q₁ true ≠ q₁ false ∧ IsNormalPossibilityContour q₁) ∧
      (∃ q₂ : Bool → ℝ, IsSubPossibilityContour q₂ ∧ ¬ IsNormalPossibilityContour q₂) := by
  refine ⟨⟨fun b ↦ if b then 1 else 1 / 2, by norm_num,
    isNormalPossibilityContour_of_eq_one (fun b ↦ by cases b <;> norm_num) (θ₀ := true)
      (by norm_num)⟩, boolSubPossContour, fun b ↦ by cases b <;> norm_num [boolSubPossContour], ?_⟩
  have hsub : IsSubPossibilityContour boolSubPossContour :=
    fun b ↦ by cases b <;> norm_num [boolSubPossContour]
  rw [not_isNormalPossibilityContour_iff_sSup_lt_one hsub]
  have hle : sSup (range boolSubPossContour) ≤ 1 / 2 :=
    csSup_le (range_nonempty _) (by rintro _ ⟨b, rfl⟩; cases b <;> norm_num [boolSubPossContour])
  linarith

end SeparatingWitnesses

end ProbabilityTheory
