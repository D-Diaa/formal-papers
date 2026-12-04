module

public import PaperLib.Statistics.InferentialModel.Calibration

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Real

/-!
# Possibility and Necessity Measures, Plausibility Cuts, and IM Contour Bridges

This module develops the measure-free and capacity-theoretic core of possibility theory in the
sense of Zadeh and Dubois–Prade, together with its bridge to Inferential Models
(`PredictiveRandomSet`, `sublevelPRS`, `plausibility`, and `plausibilityRegion` in
`PaperLib.Statistics.InferentialModel`):

1. **Possibility and necessity measures (`PaperLib.ProbabilityTheory.possibilityMeasure`,
   `PaperLib.ProbabilityTheory.necessityMeasure`)**: for a real contour
   $\pi : \Theta \to \mathbb{R}$, the supremum capacity
   $\overline{\Pi}(A) = \sup_{\theta \in A} \pi(\theta)$ and its conjugate necessity
   $\underline{\Pi}(A) = 1 - \overline{\Pi}(A^c)$, establishing maxitivity on binary unions,
   finite subadditivity, minitivity of necessity, and the sandwich
   $\underline{\Pi}(A) \le \overline{\Pi}(A)$ when $\pi$ maps into $[0, 1]$ with $\sup \pi = 1$.
2. **Plausibility cuts (`PaperLib.ProbabilityTheory.plausibilityCut`,
   `PaperLib.ProbabilityTheory.closedPlausibilityCut`)**: strict and closed superlevel sets
   $C_\alpha = \{\theta \mid \alpha < \pi(\theta)\}$ and
   $\overline{C}_\alpha = \{\theta \mid \alpha \le \pi(\theta)\}$, measurability, antitonicity,
   and complement possibility bounds $\overline{\Pi}(C_\alpha^c) \le \alpha$.
3. **Inferential Model bridge (`PaperLib.ProbabilityTheory.possibilityContour`,
   `PaperLib.ProbabilityTheory.sublevelPRS_plausibility_eq_possibilityMeasure`)**: connecting
   predictive random set plausibility contours
   $\pi_x(\theta) = \mathrm{pl}_x(\{\theta\}; \mathcal{S})$ to possibility measures, proving that
   canonical sublevel predictive random sets `sublevelPRS (-f)` reproduce both the
   likelihood-ratio contour $\pi_x(\theta) = P_U(\{u \mid f(u) \le f(u_x(\theta))\})$ and its
   maxitive extension when $f(U)$ is bounded and atomless, and establishing positive and negative
   finite witnesses.

## Main declarations

- `PaperLib.ProbabilityTheory.possibilityMeasure`,
  `PaperLib.ProbabilityTheory.necessityMeasure`: possibility and conjugate necessity set
  functions induced by a real contour.
- `PaperLib.ProbabilityTheory.possibilityMeasure_union`,
  `PaperLib.ProbabilityTheory.necessityMeasure_inter`,
  `PaperLib.ProbabilityTheory.necessityMeasure_le_possibilityMeasure`: maxitivity, minitivity,
  and the necessity–possibility ordering.
- `PaperLib.ProbabilityTheory.plausibilityCut`,
  `PaperLib.ProbabilityTheory.closedPlausibilityCut`: strict and closed superlevel sets of a
  contour.
- `PaperLib.ProbabilityTheory.possibilityContour`,
  `PaperLib.ProbabilityTheory.sublevelPRS_plausibility_eq_possibilityMeasure`: IM contour and
  sublevel possibility representation.
- `PaperLib.ProbabilityTheory.exists_possibility_normalized_fin2`,
  `PaperLib.ProbabilityTheory.exists_superadditive_necessity_gt_possibility_fin2`: finite
  normalization and superadditivity-failure witnesses on `Fin 2`.
-/

public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Possibility and necessity measures -/

section PossibilityAndNecessity

variable {Θ : Type*}

/-- **Possibility measure** $\overline{\Pi}(A) = \sup_{\theta \in A} \pi(\theta)$ induced by a
real contour function $\pi : \Theta \to \mathbb{R}$, using `sSup (π '' A)` (so
$\overline{\Pi}(\emptyset) = 0$). -/
noncomputable def possibilityMeasure (π : Θ → ℝ) (A : Set Θ) : ℝ := sSup (π '' A)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.possibilityMeasure`. -/
lemma possibilityMeasure_def (π : Θ → ℝ) : possibilityMeasure π = fun A ↦ sSup (π '' A) := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.possibilityMeasure`. -/
@[simp, grind =] lemma possibilityMeasure_apply (π : Θ → ℝ) (A : Set Θ) :
    possibilityMeasure π A = sSup (π '' A) := by rfl

/-- **Necessity measure** $\underline{\Pi}(A) = 1 - \overline{\Pi}(A^c)$ conjugate to the
possibility measure induced by $\pi : \Theta \to \mathbb{R}$. -/
noncomputable def necessityMeasure (π : Θ → ℝ) (A : Set Θ) : ℝ :=
  1 - possibilityMeasure π Aᶜ

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.necessityMeasure`. -/
lemma necessityMeasure_def (π : Θ → ℝ) :
    necessityMeasure π = fun A ↦ 1 - possibilityMeasure π Aᶜ := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.necessityMeasure`. -/
@[simp, grind =] lemma necessityMeasure_apply (π : Θ → ℝ) (A : Set Θ) :
    necessityMeasure π A = 1 - possibilityMeasure π Aᶜ := by rfl

/-- The possibility of the empty set is `0`. -/
lemma possibilityMeasure_empty (π : Θ → ℝ) :
    possibilityMeasure π ∅ = 0 := by simp

/-- The possibility of a singleton `{θ}` equals `π θ`. -/
lemma possibilityMeasure_singleton (π : Θ → ℝ) (θ : Θ) :
    possibilityMeasure π {θ} = π θ := by simp

/-- The possibility of `Set.univ` equals `sSup (Set.range π)`. -/
lemma possibilityMeasure_univ (π : Θ → ℝ) :
    possibilityMeasure π univ = sSup (range π) := by simp

/-- The necessity of `Set.univ` equals `1`. -/
lemma necessityMeasure_univ (π : Θ → ℝ) :
    necessityMeasure π univ = 1 := by simp

/-- Every contour value in `A` bounds `possibilityMeasure π A` below when `π '' A` is bounded
above. -/
lemma le_possibilityMeasure_of_mem {π : Θ → ℝ} {A : Set Θ} (hbdd : BddAbove (π '' A))
    {θ : Θ} (hθ : θ ∈ A) : π θ ≤ possibilityMeasure π A :=
  le_csSup hbdd (mem_image_of_mem π hθ)

/-- When `π` takes values in `[0, ∞)`, `possibilityMeasure π A` is nonnegative for every `A`. -/
lemma possibilityMeasure_nonneg {π : Θ → ℝ} (hπ : ∀ θ, 0 ≤ π θ) (A : Set Θ) :
    0 ≤ possibilityMeasure π A := by
  rw [possibilityMeasure_apply]
  exact Real.sSup_nonneg (fun y hy ↦ by obtain ⟨θ, _, rfl⟩ := hy; exact hπ θ)

/-- If `π` is bounded above by `1`, then `possibilityMeasure π A ≤ 1` for every `A`. -/
lemma possibilityMeasure_le_one {π : Θ → ℝ} (hπ : ∀ θ, π θ ≤ 1) (A : Set Θ) :
    possibilityMeasure π A ≤ 1 := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  · rw [possibilityMeasure_apply]
    exact csSup_le (hne.image π) (fun _ ⟨θ, _, hθ⟩ ↦ hθ ▸ hπ θ)

/-- A contour taking values in `[0, 1]` yields `BddAbove (π '' A)` for every `A : Set Θ`. -/
lemma bddAbove_image_of_le_one {π : Θ → ℝ} (hπ : ∀ θ, π θ ≤ 1) (A : Set Θ) :
    BddAbove (π '' A) :=
  ⟨1, fun _ ⟨θ, _, hθ⟩ ↦ hθ ▸ hπ θ⟩

/-- Strict lower-bound characterization for `possibilityMeasure π A` when `0 ≤ π ≤ 1` and `0 ≤ α`.
-/
lemma lt_possibilityMeasure_iff {π : Θ → ℝ} (hπ : ∀ θ, π θ ∈ Icc (0 : ℝ) 1)
    {A : Set Θ} {α : ℝ} (hα : 0 ≤ α) :
    α < possibilityMeasure π A ↔ ∃ θ ∈ A, α < π θ := by
  constructor
  · intro hlt
    rcases A.eq_empty_or_nonempty with rfl | hne
    · rw [possibilityMeasure_empty] at hlt
      exact absurd hlt (not_lt_of_ge hα)
    · obtain ⟨_, ⟨θ, hθA, rfl⟩, hθ⟩ :=
        (lt_csSup_iff (bddAbove_image_of_le_one (fun x ↦ (hπ x).2) A) (hne.image π)).mp hlt
      exact ⟨θ, hθA, hθ⟩
  · rintro ⟨θ, hθA, hlt⟩
    exact hlt.trans_le
      (le_possibilityMeasure_of_mem (bddAbove_image_of_le_one (fun x ↦ (hπ x).2) A) hθA)

/-- Monotonicity of `possibilityMeasure` for `[0, 1]`-valued contours. -/
lemma possibilityMeasure_mono {π : Θ → ℝ} (hπ : ∀ θ, π θ ∈ Icc (0 : ℝ) 1)
    {A B : Set Θ} (hAB : A ⊆ B) : possibilityMeasure π A ≤ possibilityMeasure π B := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simpa using possibilityMeasure_nonneg (fun θ ↦ (hπ θ).1) B
  · rw [possibilityMeasure_apply, possibilityMeasure_apply]
    exact csSup_le_csSup (bddAbove_image_of_le_one (fun θ ↦ (hπ θ).2) B) (hne.image π)
      (image_mono hAB)

/-- **Maxitivity of possibility**: for any `[0, 1]`-valued contour, the possibility of a binary
union equals the maximum of the two possibilities. -/
theorem possibilityMeasure_union {π : Θ → ℝ} (hπ : ∀ θ, π θ ∈ Icc (0 : ℝ) 1)
    (A B : Set Θ) :
    possibilityMeasure π (A ∪ B) = max (possibilityMeasure π A) (possibilityMeasure π B) := by
  apply le_antisymm
  · rcases (A ∪ B).eq_empty_or_nonempty with hEmp | hne
    · rw [hEmp, possibilityMeasure_empty]
      exact le_max_of_le_left (possibilityMeasure_nonneg (fun θ ↦ (hπ θ).1) A)
    · rw [possibilityMeasure_apply]
      refine csSup_le (hne.image π) ?_
      rintro _ ⟨θ, hθ | hθ, rfl⟩
      · exact le_max_of_le_left
          (le_possibilityMeasure_of_mem (bddAbove_image_of_le_one (fun x ↦ (hπ x).2) A) hθ)
      · exact le_max_of_le_right
          (le_possibilityMeasure_of_mem (bddAbove_image_of_le_one (fun x ↦ (hπ x).2) B) hθ)
  · exact max_le (possibilityMeasure_mono hπ subset_union_left)
      (possibilityMeasure_mono hπ subset_union_right)

/-- Subadditivity of `possibilityMeasure` on binary unions for `[0, 1]`-valued contours. -/
theorem possibilityMeasure_union_le {π : Θ → ℝ} (hπ : ∀ θ, π θ ∈ Icc (0 : ℝ) 1)
    (A B : Set Θ) :
    possibilityMeasure π (A ∪ B) ≤ possibilityMeasure π A + possibilityMeasure π B := by
  rw [possibilityMeasure_union hπ]
  exact max_le
    (le_add_of_nonneg_right (possibilityMeasure_nonneg (fun θ ↦ (hπ θ).1) B))
    (le_add_of_nonneg_left (possibilityMeasure_nonneg (fun θ ↦ (hπ θ).1) A))

/-- When `sSup (range π) = 1` (normalization), the necessity of `∅` is `0`. -/
lemma necessityMeasure_empty {π : Θ → ℝ} (hsup : sSup (range π) = 1) :
    necessityMeasure π ∅ = 0 := by
  simp [hsup]

/-- Nonnegativity of `necessityMeasure` when `π ≤ 1`. -/
lemma necessityMeasure_nonneg {π : Θ → ℝ} (hπ : ∀ θ, π θ ≤ 1) (A : Set Θ) :
    0 ≤ necessityMeasure π A :=
  sub_nonneg.mpr (possibilityMeasure_le_one hπ Aᶜ)

/-- Upper bound `necessityMeasure π A ≤ 1` when `0 ≤ π`. -/
lemma necessityMeasure_le_one {π : Θ → ℝ} (hπ : ∀ θ, 0 ≤ π θ) (A : Set Θ) :
    necessityMeasure π A ≤ 1 := by
  rw [necessityMeasure_apply]
  linarith [possibilityMeasure_nonneg hπ Aᶜ]

/-- Monotonicity of `necessityMeasure` for `[0, 1]`-valued contours. -/
lemma necessityMeasure_mono {π : Θ → ℝ} (hπ : ∀ θ, π θ ∈ Icc (0 : ℝ) 1)
    {A B : Set Θ} (hAB : A ⊆ B) : necessityMeasure π A ≤ necessityMeasure π B := by
  simp only [necessityMeasure_apply]
  exact sub_le_sub_left (possibilityMeasure_mono hπ (compl_subset_compl.mpr hAB)) 1

/-- **Minitivity of necessity**: for a `[0, 1]`-valued contour,
$\underline{\Pi}(A \cap B) = \min(\underline{\Pi}(A), \underline{\Pi}(B))$. -/
theorem necessityMeasure_inter {π : Θ → ℝ} (hπ : ∀ θ, π θ ∈ Icc (0 : ℝ) 1)
    (A B : Set Θ) :
    necessityMeasure π (A ∩ B) = min (necessityMeasure π A) (necessityMeasure π B) := by
  simp only [necessityMeasure_apply, compl_inter, possibilityMeasure_union hπ]
  rcases le_total (possibilityMeasure π Aᶜ) (possibilityMeasure π Bᶜ) with h | h
  · rw [max_eq_right h, min_eq_right (sub_le_sub_left h 1)]
  · rw [max_eq_left h, min_eq_left (sub_le_sub_left h 1)]

/-- Complement duality for `necessityMeasure`:
$\underline{\Pi}(A^c) = 1 - \overline{\Pi}(A)$. -/
lemma necessityMeasure_compl (π : Θ → ℝ) (A : Set Θ) :
    necessityMeasure π Aᶜ = 1 - possibilityMeasure π A := by simp

/-- Complement duality for `possibilityMeasure`:
$\overline{\Pi}(A^c) = 1 - \underline{\Pi}(A)$. -/
lemma possibilityMeasure_compl (π : Θ → ℝ) (A : Set Θ) :
    possibilityMeasure π Aᶜ = 1 - necessityMeasure π A := by simp

/-- **Necessity–possibility ordering**: for any normalized `[0, 1]`-valued contour
(`sSup (range π) = 1`), $\underline{\Pi}(A) \le \overline{\Pi}(A)$ for every $A \subseteq \Theta$.
-/
theorem necessityMeasure_le_possibilityMeasure {π : Θ → ℝ} (hπ : ∀ θ, π θ ∈ Icc (0 : ℝ) 1)
    (hsup : sSup (range π) = 1) (A : Set Θ) :
    necessityMeasure π A ≤ possibilityMeasure π A := by
  have hle := possibilityMeasure_union_le hπ A Aᶜ
  rw [union_compl_self, possibilityMeasure_univ, hsup] at hle
  rw [necessityMeasure_apply]
  linarith

/-! ### 2. Plausibility cuts -/

/-- Strict superlevel cut $C_\alpha(\pi) = \{\theta \in \Theta \mid \alpha < \pi(\theta)\}$ of a
contour $\pi : \Theta \to \mathbb{R}$. -/
def plausibilityCut (π : Θ → ℝ) (α : ℝ) : Set Θ := {θ : Θ | α < π θ}

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.plausibilityCut`. -/
lemma plausibilityCut_def (π : Θ → ℝ) (α : ℝ) :
    plausibilityCut π α = {θ : Θ | α < π θ} := by rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.plausibilityCut`. -/
@[simp, grind =] lemma mem_plausibilityCut_iff {π : Θ → ℝ} {α : ℝ} {θ : Θ} :
    θ ∈ plausibilityCut π α ↔ α < π θ := by rfl

/-- Antitonicity of strict plausibility cuts in the threshold $\alpha$. -/
lemma plausibilityCut_anti (π : Θ → ℝ) : Antitone (plausibilityCut π) :=
  fun _ _ hα _ hθ ↦ hα.trans_lt hθ

/-- For `∀ θ, π θ ≤ 1` and `1 ≤ α`, `plausibilityCut π α = ∅`. -/
@[simp] lemma plausibilityCut_eq_empty_of_one_le {π : Θ → ℝ} (hπ : ∀ θ, π θ ≤ 1)
    {α : ℝ} (hα : 1 ≤ α) : plausibilityCut π α = ∅ :=
  eq_empty_of_forall_notMem fun θ hθ ↦ not_lt_of_ge ((hπ θ).trans hα) hθ

/-- Measurability of strict plausibility cuts when `π` is measurable. -/
lemma measurableSet_plausibilityCut [MeasurableSpace Θ] {π : Θ → ℝ} (hπ : Measurable π)
    (α : ℝ) : MeasurableSet (plausibilityCut π α) :=
  measurableSet_lt measurable_const hπ

/-- Closed superlevel cut $\overline{C}_\alpha(\pi) = \{\theta \in \Theta \mid \alpha \le
\pi(\theta)\}$ of a contour $\pi : \Theta \to \mathbb{R}$. -/
def closedPlausibilityCut (π : Θ → ℝ) (α : ℝ) : Set Θ := {θ : Θ | α ≤ π θ}

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.closedPlausibilityCut`. -/
lemma closedPlausibilityCut_def (π : Θ → ℝ) (α : ℝ) :
    closedPlausibilityCut π α = {θ : Θ | α ≤ π θ} := by rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.closedPlausibilityCut`. -/
@[simp, grind =] lemma mem_closedPlausibilityCut_iff {π : Θ → ℝ} {α : ℝ} {θ : Θ} :
    θ ∈ closedPlausibilityCut π α ↔ α ≤ π θ := by rfl

/-- Antitonicity of closed plausibility cuts in the threshold $\alpha$. -/
lemma closedPlausibilityCut_anti (π : Θ → ℝ) : Antitone (closedPlausibilityCut π) :=
  fun _ _ hα _ hθ ↦ hα.trans hθ

/-- Strict cuts are contained in closed cuts at the same threshold. -/
lemma plausibilityCut_subset_closedPlausibilityCut (π : Θ → ℝ) (α : ℝ) :
    plausibilityCut π α ⊆ closedPlausibilityCut π α :=
  fun _ hθ ↦ le_of_lt (mem_plausibilityCut_iff.mp hθ)

/-- Measurability of closed plausibility cuts when `π` is measurable. -/
lemma measurableSet_closedPlausibilityCut [MeasurableSpace Θ] {π : Θ → ℝ} (hπ : Measurable π)
    (α : ℝ) : MeasurableSet (closedPlausibilityCut π α) :=
  measurableSet_le measurable_const hπ

/-- On the complement $(C_\alpha(\pi))^c = \{\theta \mid \pi(\theta) \le \alpha\}$, the possibility
is always at most $\alpha$ whenever $\alpha \ge 0$. -/
theorem possibilityMeasure_plausibilityCut_compl_le {π : Θ → ℝ} {α : ℝ} (hα : 0 ≤ α) :
    possibilityMeasure π (plausibilityCut π α)ᶜ ≤ α := by
  rcases (plausibilityCut π α)ᶜ.eq_empty_or_nonempty with hEmp | hne
  · rw [hEmp, possibilityMeasure_empty]; exact hα
  · rw [possibilityMeasure_apply]
    refine csSup_le (hne.image π) ?_
    rintro _ ⟨θ, hθ, rfl⟩
    exact not_lt.mp hθ

/-- Exact value $\overline{\Pi}(C_\alpha(\pi)^c) = \alpha$ whenever every $\beta < \alpha$ is
exceeded by some contour value at most $\alpha$ (e.g. $\pi(\Theta) \supseteq [0, \alpha]$ or is
dense below $\alpha$). -/
theorem possibilityMeasure_plausibilityCut_compl_eq {π : Θ → ℝ} {α : ℝ} (hα : 0 ≤ α)
    (hdense : ∀ β < α, ∃ θ, β < π θ ∧ π θ ≤ α) :
    possibilityMeasure π (plausibilityCut π α)ᶜ = α := by
  apply le_antisymm (possibilityMeasure_plausibilityCut_compl_le hα)
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨θ, hβ, hθle⟩ := hdense (α - ε) (sub_lt_self α hε)
  have hθmem : θ ∈ (plausibilityCut π α)ᶜ := not_lt.mpr hθle
  have hbdd : BddAbove (π '' (plausibilityCut π α)ᶜ) :=
    ⟨α, by rintro _ ⟨x, hx, rfl⟩; exact not_lt.mp hx⟩
  linarith [le_possibilityMeasure_of_mem hbdd hθmem]

end PossibilityAndNecessity

/-! ### 3. Inferential model contour bridge -/

section IMContourBridge

/-- The singleton possibility contour $\pi_x(\theta) = \mathrm{pl}_x(\{\theta\}; \mathcal{S})$
determined by an Inferential Model `(P_Ω, Θ, S)` at sample `x`. -/
noncomputable def possibilityContour {Ω Sample Param Aux : Type*} [MeasurableSpace Ω]
    (P_Ω : Measure Ω) (Θ : Sample → Aux → Set Param) (S : PredictiveRandomSet Ω Aux)
    (x : Sample) (θ : Param) : ℝ :=
  plausibility P_Ω Θ S {θ} x

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.possibilityContour`. -/
lemma possibilityContour_def {Ω Sample Param Aux : Type*} [MeasurableSpace Ω]
    (P_Ω : Measure Ω) (Θ : Sample → Aux → Set Param) (S : PredictiveRandomSet Ω Aux) :
    possibilityContour P_Ω Θ S = fun x θ ↦ plausibility P_Ω Θ S {θ} x := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.possibilityContour`. -/
@[simp, grind =] lemma possibilityContour_apply {Ω Sample Param Aux : Type*} [MeasurableSpace Ω]
    (P_Ω : Measure Ω) (Θ : Sample → Aux → Set Param) (S : PredictiveRandomSet Ω Aux)
    (x : Sample) (θ : Param) :
    possibilityContour P_Ω Θ S x θ = plausibility P_Ω Θ S {θ} x := by rfl

/-- Values of `possibilityContour` lie in `[0, 1]` under a probability measure `P_Ω`. -/
lemma possibilityContour_mem_Icc {Ω Sample Param Aux : Type*} [MeasurableSpace Ω]
    (P_Ω : Measure Ω) [IsProbabilityMeasure P_Ω] (Θ : Sample → Aux → Set Param)
    (S : PredictiveRandomSet Ω Aux) (x : Sample) (θ : Param) :
    possibilityContour P_Ω Θ S x θ ∈ Icc (0 : ℝ) 1 :=
  ⟨plausibility_nonneg P_Ω Θ S {θ} x, plausibility_le_one P_Ω Θ S {θ} x⟩

/-- The strict plausibility cut of `possibilityContour` equals `plausibilityRegion`. -/
theorem plausibilityCut_possibilityContour_eq_plausibilityRegion {Ω Sample Param Aux : Type*}
    [MeasurableSpace Ω] (P_Ω : Measure Ω) (Θ : Sample → Aux → Set Param)
    (S : PredictiveRandomSet Ω Aux) (α : ℝ) (x : Sample) :
    plausibilityCut (possibilityContour P_Ω Θ S x) α = plausibilityRegion P_Ω Θ S α x := by rfl

/-- The possibility measure generated by the singleton contour `possibilityContour` is bounded
above by the Inferential Model plausibility `plausibility P_Ω Θ S A x`. -/
theorem possibilityMeasure_possibilityContour_le_plausibility {Ω Sample Param Aux : Type*}
    [MeasurableSpace Ω] (P_Ω : Measure Ω) [IsProbabilityMeasure P_Ω]
    (Θ : Sample → Aux → Set Param) (S : PredictiveRandomSet Ω Aux) (A : Set Param)
    (x : Sample) :
    possibilityMeasure (possibilityContour P_Ω Θ S x) A ≤ plausibility P_Ω Θ S A x := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  · rw [possibilityMeasure_apply]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨θ, hθA, rfl⟩
    exact plausibility_mono P_Ω Θ S (singleton_subset_iff.mpr hθA) x

/-- For a singleton focal map $\Theta_x(u) = \{\mathrm{piv}_x(u)\}$ and the canonical sublevel
predictive random set `sublevelPRS (-f)`, the singleton plausibility equals
$P_U^{\mathrm{r}}(\{u \mid f(u) \le f(u_0)\})$ whenever $\mathrm{piv}_x(u) = \theta \iff u = u_0$.
-/
theorem plausibility_sublevelPRS_singleton_eq_measureReal {Sample Param Aux : Type*}
    [MeasurableSpace Aux] (P_U : Measure Aux) [IsProbabilityMeasure P_U]
    (piv : Sample → Aux → Param) (f : Aux → ℝ) (x : Sample) (θ : Param) (u₀ : Aux)
    (hu₀ : ∀ u, piv x u = θ ↔ u = u₀)
    (hm : MeasurableSet {u : Aux | f u ≤ f u₀}) :
    plausibility P_U (pivotalFocalSet piv) (sublevelPRS (-f)) {θ} x =
      P_U.real {u : Aux | f u ≤ f u₀} := by
  have haev : aEvent (pivotalFocalSet piv) ({θ}ᶜ) x = ({u₀}ᶜ : Set Aux) := by
    ext u
    simp [aEvent_pivotalFocalSet, hu₀ u]
  have hsub : {u : Aux | (sublevelPRS (-f)).carrier u ⊆ ({u₀}ᶜ : Set Aux)} =
      {u : Aux | f u ≤ f u₀}ᶜ := by
    ext u
    simp only [mem_ofPred_eq, sublevelPRS_carrier, mem_sublevelSet_iff, Pi.neg_apply,
      neg_le_neg_iff, subset_compl_singleton_iff, mem_compl_iff, not_le]
  rw [plausibility_apply, haev, hsub, probReal_compl_eq_one_sub hm]
  ring

private lemma measureReal_lt_eq_le_of_atomless {Aux : Type*} [MeasurableSpace Aux]
    (P_U : Measure Aux) [IsFiniteMeasure P_U] {f : Aux → ℝ}
    (hatom : ∀ z : ℝ, P_U {u : Aux | f u = z} = 0) (z : ℝ) :
    P_U.real {u : Aux | f u < z} = P_U.real {u : Aux | f u ≤ z} := by
  have hunion : {u : Aux | f u ≤ z} = {u : Aux | f u = z} ∪ {u : Aux | f u < z} := by
    ext u; simp [le_iff_eq_or_lt]
  have hnull : P_U.real {u : Aux | f u = z} = 0 := by simp [measureReal_def, hatom z]
  refine le_antisymm (measureReal_mono fun _ hu ↦ le_of_lt (mem_ofPred_eq.mp hu)) ?_
  rw [hunion]
  exact (measureReal_union_le _ _).trans (by rw [hnull, zero_add])

/-- **Sublevel IM Maxitivity Theorem**: under a pivotal bijection $u_x : \mathrm{Param} \simeq
\mathrm{Aux}$ inverting $\mathrm{piv}_x$, when $f : \mathrm{Aux} \to \mathbb{R}$ is measurable,
bounded above, and atomless under $P_U$, the plausibility assigned by `sublevelPRS (-f)` equals
the possibility measure generated by its contour $\pi_x(\theta) = P_U^{\mathrm{r}}(\{u \mid
f(u) \le f(u_x(\theta))\})$ on every parameter assertion $A \subseteq \mathrm{Param}$. -/
theorem sublevelPRS_plausibility_eq_possibilityMeasure {Sample Param Aux : Type*}
    [MeasurableSpace Aux] (P_U : Measure Aux) [IsProbabilityMeasure P_U]
    (piv : Sample → Aux → Param) (f : Aux → ℝ) (hf : Measurable f)
    (hbdd : BddAbove (range f)) (hatom : ∀ z : ℝ, P_U {u : Aux | f u = z} = 0)
    (x : Sample) (ux : Param ≃ Aux) (hpiv : ∀ u θ, piv x u = θ ↔ u = ux θ)
    (A : Set Param) :
    plausibility P_U (pivotalFocalSet piv) (sublevelPRS (-f)) A x =
      possibilityMeasure (possibilityContour P_U (pivotalFocalSet piv) (sublevelPRS (-f)) x) A := by
  have hc : ∀ θ : Param,
      possibilityContour P_U (pivotalFocalSet piv) (sublevelPRS (-f)) x θ =
        P_U.real {u : Aux | f u ≤ f (ux θ)} := fun θ ↦ by
    rw [possibilityContour_apply]
    exact plausibility_sublevelPRS_singleton_eq_measureReal P_U piv f x θ (ux θ)
      (fun u ↦ hpiv u θ) (hf measurableSet_Iic)
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  · let S : Set ℝ := (fun θ ↦ f (ux θ)) '' A
    have hSne : S.Nonempty := hne.image _
    have hSbdd : BddAbove S := hbdd.mono (by rintro _ ⟨θ, _, rfl⟩; exact mem_range_self _)
    let s := sSup S
    have hcont_sub : {u : Aux | (sublevelPRS (-f)).carrier u ⊆ aEvent (pivotalFocalSet piv) Aᶜ x} ⊆
        {u : Aux | s ≤ f u} := by
      intro u hu
      have hall : ∀ θ ∈ A, f (ux θ) < f u := by
        intro θ hθA
        have hnot : ux θ ∉ (sublevelPRS (-f)).carrier u := by
          intro hmem
          have hsub := hu hmem
          rw [mem_aEvent_iff, pivotalFocalSet_subset_iff, mem_compl_iff] at hsub
          rw [← (hpiv (ux θ) θ).mpr rfl] at hθA
          exact hsub hθA
        simpa [sublevelPRS_carrier, mem_sublevelSet_iff, Pi.neg_apply] using hnot
      exact csSup_le hSne fun z ⟨θ, hθA, hz⟩ ↦ hz ▸ (hall θ hθA).le
    have hsup_sub : {u : Aux | s < f u} ⊆
        {u : Aux | (sublevelPRS (-f)).carrier u ⊆ aEvent (pivotalFocalSet piv) Aᶜ x} := by
      intro u hu u' hu'
      simp only [sublevelPRS_carrier, mem_sublevelSet_iff, Pi.neg_apply, neg_le_neg_iff] at hu'
      rw [mem_aEvent_iff, pivotalFocalSet_subset_iff, mem_compl_iff]
      intro hmem
      have hus : f u' ≤ s :=
        le_csSup hSbdd ⟨piv x u', hmem, congrArg f ((hpiv u' (piv x u')).mp rfl).symm⟩
      exact not_lt_of_ge (hus.trans' hu') hu
    have hmlt : MeasurableSet {u : Aux | f u < s} := hf measurableSet_Iio
    have hmle : MeasurableSet {u : Aux | f u ≤ s} := hf measurableSet_Iic
    have hbel_eq : belief P_U (pivotalFocalSet piv) (sublevelPRS (-f)) Aᶜ x =
        P_U.real {u : Aux | s < f u} := by
      have hsame : P_U.real {u : Aux | s ≤ f u} = P_U.real {u : Aux | s < f u} := by
        have hc1 : {u : Aux | s ≤ f u} = {u : Aux | f u < s}ᶜ := by ext u; simp
        have hc2 : {u : Aux | s < f u} = {u : Aux | f u ≤ s}ᶜ := by ext u; simp
        rw [hc1, hc2, probReal_compl_eq_one_sub hmlt, probReal_compl_eq_one_sub hmle,
          measureReal_lt_eq_le_of_atomless P_U hatom s]
      rw [belief_apply]
      exact le_antisymm ((measureReal_mono hcont_sub).trans hsame.le) (measureReal_mono hsup_sub)
    have hpl_eq : plausibility P_U (pivotalFocalSet piv) (sublevelPRS (-f)) A x =
        P_U.real {u : Aux | f u ≤ s} := by
      have hcompl : {u : Aux | s < f u} = {u : Aux | f u ≤ s}ᶜ := by ext u; simp
      rw [belief_apply] at hbel_eq
      rw [plausibility_apply, hbel_eq, hcompl, probReal_compl_eq_one_sub hmle]
      ring
    rw [hpl_eq, possibilityMeasure_apply]
    apply le_antisymm
    · rw [← measureReal_lt_eq_le_of_atomless P_U hatom s]
      have hbdd_img :
          BddAbove ((possibilityContour P_U (pivotalFocalSet piv) (sublevelPRS (-f)) x) '' A) :=
        ⟨1, fun _ ⟨θ, _, hθ⟩ ↦ hθ ▸ (possibilityContour_mem_Icc P_U _ _ x θ).2⟩
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      have hUnion : {u : Aux | f u < s} = ⋃ n : ℕ, {u : Aux | f u ≤ s - 1 / ((n : ℝ) + 1)} := by
        ext u; simp only [mem_ofPred_eq, mem_iUnion]
        refine ⟨fun hu ↦ ?_, fun ⟨n, hn⟩ ↦ lt_of_le_of_lt hn (sub_lt_self s (by positivity))⟩
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / (s - f u))
        have hn1 : 1 / ((n : ℝ) + 1) < s - f u :=
          (one_div_lt (by positivity) (sub_pos.mpr hu)).mpr (hn.trans (lt_add_one (n : ℝ)))
        exact ⟨n, by linarith⟩
      have hmono : Monotone (fun n : ℕ ↦ {u : Aux | f u ≤ s - 1 / ((n : ℝ) + 1)}) :=
        fun _ _ hmn _ hu ↦ le_trans hu
          (sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by gcongr)) s)
      have htend : Tendsto (fun n : ℕ ↦ P_U.real {u : Aux | f u ≤ s - 1 / ((n : ℝ) + 1)})
          atTop (𝓝 (P_U.real {u : Aux | f u < s})) := by
        rw [hUnion]; simp only [measureReal_def]
        exact (ENNReal.tendsto_toReal (measure_ne_top P_U _)).comp
          (tendsto_measure_iUnion_atTop hmono)
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (htend.eventually (Ioo_mem_nhds (sub_lt_self _ hε) (lt_add_of_pos_right _ hε)))
      obtain ⟨z, ⟨θ, hθA, rfl⟩, hzgt⟩ := (lt_csSup_iff hSbdd hSne).mp
        (sub_lt_self s (one_div_pos.mpr (by positivity : (0 : ℝ) < N + 1)))
      have hsub_n : {u : Aux | f u ≤ s - 1 / ((N : ℝ) + 1)} ⊆ {u : Aux | f u ≤ f (ux θ)} :=
        fun _ hu ↦ le_trans hu hzgt.le
      have hle_n :
          P_U.real {u : Aux | f u ≤ s - 1 / ((N : ℝ) + 1)} ≤
            P_U.real {u : Aux | f u ≤ f (ux θ)} :=
        measureReal_mono hsub_n
      have hle_sup : P_U.real {u : Aux | f u ≤ f (ux θ)} ≤
          sSup ((possibilityContour P_U (pivotalFocalSet piv) (sublevelPRS (-f)) x) '' A) := by
        rw [← hc θ]
        exact le_csSup hbdd_img ⟨θ, hθA, rfl⟩
      linarith [(hN N le_rfl).1, hle_n, hle_sup]
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨θ, hθA, rfl⟩
      rw [hc θ]
      exact measureReal_mono fun _ hu ↦ le_trans hu (le_csSup hSbdd ⟨θ, hθA, rfl⟩)

/-! ### 4. Positive and negative finite witnesses -/

/-- Positive witness: on `Fin 2`, there exists a normalized `[0, 1]`-valued contour inducing
a subadditive possibility measure satisfying `necessity ≤ possibility` and strict necessity gap
on singletons. -/
theorem exists_possibility_normalized_fin2 :
    ∃ π : Fin 2 → ℝ, (∀ θ, π θ ∈ Icc (0 : ℝ) 1) ∧ sSup (range π) = 1 ∧
      (∀ A B, possibilityMeasure π (A ∪ B) ≤ possibilityMeasure π A + possibilityMeasure π B) ∧
      necessityMeasure π {0} < possibilityMeasure π {0} := by
  refine ⟨fun i ↦ if i = 0 then 1 / 2 else 1, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp; norm_num
  · apply le_antisymm
    · refine csSup_le (range_nonempty _) ?_
      rintro _ ⟨i, rfl⟩; fin_cases i <;> norm_num
    · exact le_csSup ⟨1, by rintro _ ⟨i, rfl⟩; fin_cases i <;> norm_num⟩ ⟨1, by simp⟩
  · intro A B
    exact possibilityMeasure_union_le (fun i ↦ by fin_cases i <;> simp; norm_num) A B
  · have hcompl : ({0} : Set (Fin 2))ᶜ = {1} := by ext i; fin_cases i <;> simp
    rw [necessityMeasure_apply, hcompl, possibilityMeasure_singleton, possibilityMeasure_singleton]
    norm_num

/-- Negative witness: a normalized super-additive capacity on `Fin 2` need not satisfy
`1 - γ(A^c) ≤ γ(A)` (specifically, `γ({0}) = γ({1}) = 1/3` gives `1 - γ({1}) = 2/3 > 1/3 = γ({0})`).
-/
theorem exists_superadditive_necessity_gt_possibility_fin2 :
    ∃ γ : Set (Fin 2) → ℝ, γ ∅ = 0 ∧ γ univ = 1 ∧ Monotone γ ∧
      (∀ A B, Disjoint A B → γ A + γ B ≤ γ (A ∪ B)) ∧
      ∃ A, γ A < 1 - γ Aᶜ := by
  let γ : Set (Fin 2) → ℝ := fun A ↦
    if A = ∅ then 0 else if A = univ then 1 else 1 / 3
  refine ⟨γ, by simp [γ], by simp [γ], ?_, ?_, {0}, ?_⟩
  · intro A B hAB
    by_cases hA : A = ∅
    · subst hA; simp only [γ, ite_true]; split_ifs <;> norm_num
    · by_cases hB : B = univ
      · subst hB
        simp only [γ, ite_true, ite_eq_right (show univ ≠ (∅ : Set (Fin 2)) by simp)]
        split_ifs <;> norm_num
      · by_cases hAu : A = univ
        · subst hAu; exact absurd (univ_subset_iff.mp hAB) hB
        · simp only [γ, ite_eq_right hA, ite_eq_right hAu]
          have hBe : B ≠ ∅ := fun h ↦ hA (eq_empty_of_subset hAB h)
          simp only [ite_eq_right hBe, ite_eq_right hB]; norm_num
  · intro A B hdisj
    by_cases hA : A = ∅
    · subst hA; simp [γ]
    · by_cases hB : B = ∅
      · subst hB; simp [γ]
      · have hAu : A ≠ univ := fun h ↦ hB (by simpa [h] using hdisj)
        have hBu : B ≠ univ := fun h ↦ hA (by simpa [h] using hdisj)
        have hABe : A ∪ B ≠ ∅ := fun h ↦ hA (eq_empty_of_subset subset_union_left h)
        have hsub0 : ∀ S : Set (Fin 2), S ≠ ∅ → S ≠ univ → S = {0} ∨ S = {1} := by
          intro S hSe hSu
          by_cases h0 : (0 : Fin 2) ∈ S
          · refine Or.inl (Subset.antisymm ?_ (singleton_subset_iff.mpr h0))
            intro x hx; fin_cases x
            · simp
            · exfalso; apply hSu
              dsimp at hx
              ext i; fin_cases i
              · simp [h0]
              · simp [hx]
          · refine Or.inr (Subset.antisymm ?_ (singleton_subset_iff.mpr ?_))
            · intro x hx; fin_cases x
              · exact absurd hx h0
              · simp
            · rcases (show S.Nonempty from nonempty_iff_ne_empty.mpr hSe) with ⟨x, hx⟩
              fin_cases x
              · exact absurd hx h0
              · exact hx
        have hABu : A ∪ B = univ := by
          rcases hsub0 A hA hAu with rfl | rfl <;> rcases hsub0 B hB hBu with rfl | rfl
          · exact absurd (disjoint_self.mp hdisj) (singleton_ne_empty 0)
          · ext i; fin_cases i <;> simp
          · ext i; fin_cases i <;> simp
          · exact absurd (disjoint_self.mp hdisj) (singleton_ne_empty 1)
        simp only [γ, ite_eq_right hA, ite_eq_right hAu, ite_eq_right hB, ite_eq_right hBu,
          ite_eq_right hABe, ite_eq_left hABu]
        norm_num
  · have hcompl : ({0} : Set (Fin 2))ᶜ = {1} := by ext i; fin_cases i <;> simp
    have h0e : ({0} : Set (Fin 2)) ≠ ∅ := by simp
    have h0u : ({0} : Set (Fin 2)) ≠ univ := by simp [Set.ext_iff]
    have h1e : ({1} : Set (Fin 2)) ≠ ∅ := by simp
    have h1u : ({1} : Set (Fin 2)) ≠ univ := by simp [Set.ext_iff]
    rw [hcompl]
    simp only [γ, ite_eq_right h0e, ite_eq_right h0u, ite_eq_right h1e, ite_eq_right h1u]
    norm_num

end IMContourBridge

end PaperLib.ProbabilityTheory
