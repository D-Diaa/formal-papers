/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.LargeDeviations.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import TauCeti.Probability.LargeDeviations.Contraction

import TauCeti.Data.EReal.Operations
import TauCeti.Probability.LargeDeviations.Dirac

/-!
# Projective Limits and the Dawson–Gärtner Theorem

This module develops countable projective limits of topological spaces and establishes the
Dawson–Gärtner projective-limit large deviation theorem on top of
`TauCeti.Probability.LargeDeviations.Basic`, `TauCeti.Probability.LargeDeviations.Contraction`,
and `PaperLib.Probability.LargeDeviations.Basic`:

1. **Countable projective limits (`ProjectiveLimit`)**: the subspace of coherent sequences
   `y : ∀ j, Y j` satisfying `p hij (y j) = y i` for all `i ≤ j`, equipped with coordinate
   projections `ProjectiveLimit.proj`, continuity (`ProjectiveLimit.continuous_proj`), Borel
   measurability (`ProjectiveLimit.measurable_proj`), Hausdorff inheritance, and closedness of the
   embedding into `∀ j, Y j` (`isClosed_range_projectiveLimit_val`).
2. **Projective-limit rate functions (`projectiveLimitRate`)**: the supremum
   `y ↦ ⨆ l, I l (ProjectiveLimit.proj l y)`, which is a good rate function whenever each `I l` is
   a good rate function on a Hausdorff space `Y l` and all transition maps `p hij` are continuous
   (`isGoodRateFunction_projectiveLimit`).
3. **Rate uniqueness for good rate functions and the Dawson–Gärtner theorem**: uniqueness of good
   rate functions on general Hausdorff spaces (`rate_unique_of_isGoodRateFunction`) and the full
   Dawson–Gärtner large deviation principle (`hasLDP_projectiveLimit`) for measures on
   `ProjectiveLimit Y p` whose coordinate pushforwards satisfy `HasLDP` with good rate functions.
4. **Homeomorphism transfer and sequence/matrix projective limits**: transfer along homeomorphisms
   (`hasLDP_of_homeomorph_projectiveLimit`, `isGoodRateFunction_comp_homeomorph`), canonical
   projective-limit homeomorphisms for `ℕ → E` (`piNatProjectiveLimitHomeomorph`),
   `Fin m → ℕ → ℝ` (`matrixColsProjectiveLimitHomeomorph`), and `ℕ → ℕ → ℝ`
   (`matrixRowsProjectiveLimitHomeomorph`), goodness of infinite-series quadratic rate functionals
   (`isGoodRateFunction_tsum_sq_piNat`, `isGoodRateFunction_tsum_sq_matrixCols`,
   `isGoodRateFunction_tsum_sq_matrixRows`), and a Dirac-trajectory witness
   (`hasLDP_dirac_zero_piNat`).

## Main declarations

- `ProjectiveLimit`, `ProjectiveLimit.ext`, `ProjectiveLimit.proj`, `ProjectiveLimit.proj_def`,
  `ProjectiveLimit.proj_apply`, `ProjectiveLimit.proj_transition`,
  `ProjectiveLimit.continuous_proj`, `ProjectiveLimit.measurable_proj`,
  `isClosed_range_projectiveLimit_val`
- `projectiveLimitRate`, `projectiveLimitRate_def`, `projectiveLimitRate_apply`,
  `isGoodRateFunction_projectiveLimit`
- `rate_unique_of_isGoodRateFunction`, `hasLDP_projectiveLimit`
- `isGoodRateFunction_comp_homeomorph`, `hasLDP_of_homeomorph_projectiveLimit`,
  `piNatProjectiveLimitHomeomorph`, `piNatProjectiveLimitHomeomorph_apply`,
  `piNatProjectiveLimitHomeomorph_symm_apply`, `hasLDP_piNat`,
  `matrixColsProjectiveLimitHomeomorph`, `matrixColsProjectiveLimitHomeomorph_apply`,
  `matrixColsProjectiveLimitHomeomorph_symm_apply`, `hasLDP_matrixCols`,
  `matrixRowsProjectiveLimitHomeomorph`, `matrixRowsProjectiveLimitHomeomorph_apply`,
  `matrixRowsProjectiveLimitHomeomorph_symm_apply`, `hasLDP_matrixRows`,
  `iSup_ennreal_sum_range_eq_tsum`, `isGoodRateFunction_tsum_sq_piNat`,
  `isGoodRateFunction_tsum_sq_matrixCols`, `isGoodRateFunction_tsum_sq_matrixRows`,
  `hasLDP_dirac_zero_piNat`
-/

public section

open Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti.Probability

/-! ### Countable Projective Systems and Projective Limits -/

section ProjectiveLimit

/-- The projective limit of a countable projective system `(Y, p)` indexed by `ℕ`, consisting of
coherent sequences `y : ∀ j, Y j` satisfying `p hij (y j) = y i` for all `i ≤ j`. -/
@[expose]
def ProjectiveLimit (Y : ℕ → Type*) (p : ∀ {i j : ℕ}, i ≤ j → Y j → Y i) : Type _ :=
  { y : ∀ j : ℕ, Y j // ∀ {i j : ℕ} (hij : i ≤ j), p hij (y j) = y i }

instance instTopologicalSpaceProjectiveLimit {Y : ℕ → Type*}
    {p : ∀ {i j : ℕ}, i ≤ j → Y j → Y i} [∀ j, TopologicalSpace (Y j)] :
    TopologicalSpace (ProjectiveLimit Y p) :=
  TopologicalSpace.induced Subtype.val inferInstance

instance instT2SpaceProjectiveLimit {Y : ℕ → Type*}
    {p : ∀ {i j : ℕ}, i ≤ j → Y j → Y i} [∀ j, TopologicalSpace (Y j)] [∀ j, T2Space (Y j)] :
    T2Space (ProjectiveLimit Y p) :=
  ({ eq_induced := rfl, injective := Subtype.val_injective } :
    IsEmbedding (Subtype.val : ProjectiveLimit Y p → ∀ j, Y j)).t2Space

/-- The `l`-th coordinate projection from `ProjectiveLimit Y p` to `Y l`. -/
@[expose]
def ProjectiveLimit.proj {Y : ℕ → Type*} {p : ∀ {i j : ℕ}, i ≤ j → Y j → Y i}
    (l : ℕ) (y : ProjectiveLimit Y p) : Y l :=
  y.1 l

/-- Definitional expansion of `ProjectiveLimit.proj`. -/
theorem ProjectiveLimit.proj_def {Y : ℕ → Type*} {p : ∀ {i j : ℕ}, i ≤ j → Y j → Y i}
    (l : ℕ) (y : ProjectiveLimit Y p) :
    ProjectiveLimit.proj l y = y.1 l :=
  rfl

@[simp, grind =]
theorem ProjectiveLimit.proj_apply {Y : ℕ → Type*} {p : ∀ {i j : ℕ}, i ≤ j → Y j → Y i}
    (l : ℕ) (y : ∀ j : ℕ, Y j) (hy : ∀ {i j : ℕ} (hij : i ≤ j), p hij (y j) = y i) :
    ProjectiveLimit.proj l ⟨y, hy⟩ = y l :=
  rfl

/-- Transition compatibility along coordinate projections of `ProjectiveLimit Y p`. -/
theorem ProjectiveLimit.proj_transition {Y : ℕ → Type*} {p : ∀ {i j : ℕ}, i ≤ j → Y j → Y i}
    {i j : ℕ} (hij : i ≤ j) (y : ProjectiveLimit Y p) :
    p hij (ProjectiveLimit.proj j y) = ProjectiveLimit.proj i y :=
  y.2 hij

/-- Extensionality for `ProjectiveLimit Y p`: two elements are equal iff all coordinate
projections agree. -/
@[ext]
theorem ProjectiveLimit.ext {Y : ℕ → Type*} {p : ∀ {i j : ℕ}, i ≤ j → Y j → Y i}
    {x y : ProjectiveLimit Y p}
    (h : ∀ j : ℕ, ProjectiveLimit.proj j x = ProjectiveLimit.proj j y) :
    x = y :=
  Subtype.ext (funext h)

/-- Every coordinate projection `ProjectiveLimit.proj l` is continuous for the subspace product
topology. -/
@[fun_prop]
theorem ProjectiveLimit.continuous_proj {Y : ℕ → Type*} {p : ∀ {i j : ℕ}, i ≤ j → Y j → Y i}
    [∀ j, TopologicalSpace (Y j)] (l : ℕ) :
    Continuous (ProjectiveLimit.proj l : ProjectiveLimit Y p → Y l) :=
  (continuous_apply l).comp continuous_induced_dom

/-- Every coordinate projection `ProjectiveLimit.proj l` is measurable when `ProjectiveLimit Y p`
carries an `OpensMeasurableSpace` (in particular, `BorelSpace`) and `Y l` is a `BorelSpace`. -/
@[fun_prop]
theorem ProjectiveLimit.measurable_proj {Y : ℕ → Type*} {p : ∀ {i j : ℕ}, i ≤ j → Y j → Y i}
    (l : ℕ) [∀ j, TopologicalSpace (Y j)] [MeasurableSpace (ProjectiveLimit Y p)]
    [OpensMeasurableSpace (ProjectiveLimit Y p)] [MeasurableSpace (Y l)] [BorelSpace (Y l)] :
    Measurable (ProjectiveLimit.proj l : ProjectiveLimit Y p → Y l) :=
  (ProjectiveLimit.continuous_proj l).measurable

/-- When each `Y j` is Hausdorff and every transition map `p hij` is continuous, the image of
`Subtype.val : ProjectiveLimit Y p → ∀ j, Y j` is closed in `∀ j, Y j`. -/
theorem isClosed_range_projectiveLimit_val {Y : ℕ → Type*}
    {p : ∀ {i j : ℕ}, i ≤ j → Y j → Y i} [∀ j, TopologicalSpace (Y j)] [∀ j, T2Space (Y j)]
    (hp_cont : ∀ {i j : ℕ} (hij : i ≤ j), Continuous (p hij)) :
    IsClosed (Set.range (Subtype.val : ProjectiveLimit Y p → ∀ j, Y j)) := by
  have hEq : Set.range (Subtype.val : ProjectiveLimit Y p → ∀ j, Y j) =
      ⋂ (i : ℕ) (j : ℕ) (hij : i ≤ j), { y : ∀ k, Y k | p hij (y j) = y i } := by
    ext y
    simp only [Set.mem_range, Subtype.exists, exists_prop, exists_eq_right, Set.mem_iInter,
      Set.mem_ofPred_eq]
  rw [hEq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun hij ↦
    isClosed_eq ((hp_cont hij).comp (continuous_apply j)) (continuous_apply i)

end ProjectiveLimit

/-! ### Projective-Limit Rate Functions and Goodness -/

section ProjectiveLimitRate

/-- The projective-limit rate function `y ↦ ⨆ l, I l (ProjectiveLimit.proj l y)` associated with
coordinate rate functions `I : ∀ l, Y l → ℝ≥0∞`. -/
@[expose]
noncomputable def projectiveLimitRate {Y : ℕ → Type*} {p : ∀ {i j : ℕ}, i ≤ j → Y j → Y i}
    (I : ∀ l : ℕ, Y l → ℝ≥0∞) (y : ProjectiveLimit Y p) : ℝ≥0∞ :=
  ⨆ l : ℕ, I l (ProjectiveLimit.proj l y)

/-- Definitional expansion of `projectiveLimitRate`. -/
theorem projectiveLimitRate_def {Y : ℕ → Type*} {p : ∀ {i j : ℕ}, i ≤ j → Y j → Y i}
    (I : ∀ l : ℕ, Y l → ℝ≥0∞) :
    projectiveLimitRate (p := p) I = fun y ↦ ⨆ l : ℕ, I l (ProjectiveLimit.proj l y) :=
  rfl

@[simp, grind =]
theorem projectiveLimitRate_apply {Y : ℕ → Type*} {p : ∀ {i j : ℕ}, i ≤ j → Y j → Y i}
    (I : ∀ l : ℕ, Y l → ℝ≥0∞) (y : ProjectiveLimit Y p) :
    projectiveLimitRate I y = ⨆ l : ℕ, I l (ProjectiveLimit.proj l y) :=
  rfl

/-- If each coordinate rate function `I l` is a good rate function on a Hausdorff space `Y l` and
all transition maps `p hij` are continuous, then `projectiveLimitRate I` is a good rate
function on `ProjectiveLimit Y p`. -/
theorem isGoodRateFunction_projectiveLimit {Y : ℕ → Type*}
    {p : ∀ {i j : ℕ}, i ≤ j → Y j → Y i} [∀ j, TopologicalSpace (Y j)] [∀ j, T2Space (Y j)]
    (hp_cont : ∀ {i j : ℕ} (hij : i ≤ j), Continuous (p hij))
    {I : ∀ l : ℕ, Y l → ℝ≥0∞} (hI : ∀ l : ℕ, IsGoodRateFunction (I l)) :
    IsGoodRateFunction (projectiveLimitRate (p := p) I) where
  lowerSemicontinuous := by
    rw [projectiveLimitRate_def]
    exact lowerSemicontinuous_iSup fun l ↦
      (hI l).lowerSemicontinuous.comp (ProjectiveLimit.continuous_proj l)
  isCompact_sublevel α hα := by
    have himg : (Subtype.val : ProjectiveLimit Y p → ∀ j, Y j) ''
        { y : ProjectiveLimit Y p | projectiveLimitRate I y ≤ α } =
        (Set.univ.pi fun l ↦ { w : Y l | I l w ≤ α }) ∩
          Set.range (Subtype.val : ProjectiveLimit Y p → ∀ j, Y j) := by
      ext z
      simp only [Set.mem_image, Set.mem_ofPred_eq, projectiveLimitRate_apply, iSup_le_iff,
        Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_range]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨hy, y, rfl⟩
      · rintro ⟨hz, y, rfl⟩
        exact ⟨y, hz, rfl⟩
    have hcomp : IsCompact ((Set.univ.pi fun l ↦ { w : Y l | I l w ≤ α }) ∩
        Set.range (Subtype.val : ProjectiveLimit Y p → ∀ j, Y j)) :=
      (isCompact_univ_pi fun l ↦ (hI l).isCompact_sublevel α hα).inter_right
        (isClosed_range_projectiveLimit_val hp_cont)
    rw [← himg] at hcomp
    exact ({ eq_induced := rfl } :
      IsInducing (Subtype.val : ProjectiveLimit Y p → ∀ j, Y j)).isCompact_iff.2 hcomp

end ProjectiveLimitRate

/-! ### Rate Uniqueness and the Dawson–Gärtner Theorem -/

section DawsonGartner

/-- On any Hausdorff measurable space along a nontrivial filter `f`, a family of measures admits
at most one good rate function for `HasLDP`. -/
theorem rate_unique_of_isGoodRateFunction {ι X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] {f : Filter ι} [f.NeBot] {ε : ι → ℝ≥0} {μ : ι → Measure X}
    {J₁ J₂ : X → ℝ≥0∞} (h₁ : HasLDP f ε μ J₁) (h₂ : HasLDP f ε μ J₂)
    (hJ₁ : IsGoodRateFunction J₁) (hJ₂ : IsGoodRateFunction J₂) :
    J₁ = J₂ := by
  have hle : ∀ {A B : X → ℝ≥0∞}, HasLDP f ε μ A → HasLDP f ε μ B →
      IsGoodRateFunction A → ∀ x, A x ≤ B x := by
    intro A B hA hB hGA x
    by_contra! hlt
    obtain ⟨β, hβ₁, hβ₂⟩ := exists_between hlt
    have hβ_top : β ≠ ∞ := ne_top_of_lt hβ₂
    have hxK : x ∉ { y : X | A y ≤ β } := by simpa using hβ₂
    obtain ⟨U, V, hU, hV, hKU, hxV, hUV⟩ :=
      (hGA.isCompact_sublevel β hβ_top).separation_of_notMem hxK
    have hVU : V ⊆ Uᶜ := hUV.symm.subset_compl_right
    have hinfA : β ≤ ⨅ y ∈ Uᶜ, A y :=
      le_iInf₂ fun y hy ↦ le_of_lt (not_le.1 fun hyK ↦ hy (hKU hyK))
    have hlow : -(β : EReal) <
        liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i V)) f :=
      lt_of_lt_of_le (EReal.neg_lt_neg_iff.2 (EReal.coe_ennreal_lt_coe_ennreal_iff.2 hβ₁))
        ((EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2
          (biInf_le _ hxV))).trans (hB.lower_bound V hV))
    have hup : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i Uᶜ)) f ≤ -(β : EReal) :=
      (hA.upper_bound Uᶜ hU.isClosed_compl).trans
        (EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 hinfA))
    have hlim : liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i V)) f ≤
        limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i V)) f :=
      liminf_le_limsup
    have hmono : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i V)) f ≤
        limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i Uᶜ)) f :=
      limsup_le_limsup (Eventually.of_forall fun i ↦
        mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hVU))
          (EReal.coe_nonneg.2 (ε i).2))
    exact lt_irrefl _ ((hlow.trans_le (hlim.trans hmono)).trans_le hup)
  exact funext fun x ↦ le_antisymm (hle h₁ h₂ hJ₁ x) (hle h₂ h₁ hJ₂ x)

private lemma contractedRate_eq_of_projectiveLimit {Y : ℕ → Type*}
    [∀ j, TopologicalSpace (Y j)] [∀ j, T2Space (Y j)] [∀ j, MeasurableSpace (Y j)]
    [∀ j, BorelSpace (Y j)] {p : ∀ {i j : ℕ}, i ≤ j → Y j → Y i}
    (hp_cont : ∀ {i j : ℕ} (hij : i ≤ j), Continuous (p hij))
    [MeasurableSpace (ProjectiveLimit Y p)] [BorelSpace (ProjectiveLimit Y p)]
    {ι : Type*} {f : Filter ι} [f.NeBot] {ε : ι → ℝ≥0} {μ : ι → Measure (ProjectiveLimit Y p)}
    {I : ∀ l : ℕ, Y l → ℝ≥0∞} (hI : ∀ l : ℕ, IsGoodRateFunction (I l))
    (hLDP : ∀ l : ℕ, HasLDP f ε (fun n ↦ (μ n).map (ProjectiveLimit.proj l)) (I l))
    {i j : ℕ} (hij : i ≤ j) :
    I i = contractedRate (p hij) (I j) := by
  have hmap : HasLDP f ε (fun n ↦ ((μ n).map (ProjectiveLimit.proj j)).map (p hij))
      (contractedRate (p hij) (I j)) :=
    (hLDP j).map (hI j) (hp_cont hij)
  have hmeas_eq : (fun n ↦ ((μ n).map (ProjectiveLimit.proj j)).map (p hij)) =
      fun n ↦ (μ n).map (ProjectiveLimit.proj i) := by
    ext n s hs
    rw [Measure.map_map (hp_cont hij).measurable (ProjectiveLimit.measurable_proj j)]
    have hcomp : p hij ∘ ProjectiveLimit.proj j = ProjectiveLimit.proj i :=
      funext fun y ↦ ProjectiveLimit.proj_transition hij y
    rw [hcomp]
  rw [hmeas_eq] at hmap
  exact rate_unique_of_isGoodRateFunction (hLDP i) hmap (hI i)
    ((hI j).contractedRate (hp_cont hij))

private lemma exists_projectiveLimit_proj_eq_and_rate_le {Y : ℕ → Type*}
    [∀ j, TopologicalSpace (Y j)] [∀ j, T2Space (Y j)]
    {p : ∀ {i j : ℕ}, i ≤ j → Y j → Y i}
    (hp_cont : ∀ {i j : ℕ} (hij : i ≤ j), Continuous (p hij))
    (hp_id : ∀ j y, p (le_refl j) y = y)
    (hp_comp : ∀ {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) y, p hij (p hjk y) = p (hij.trans hjk) y)
    {I : ∀ l : ℕ, Y l → ℝ≥0∞} (hI : ∀ l : ℕ, IsGoodRateFunction (I l))
    (hcompat : ∀ {i j : ℕ} (hij : i ≤ j), I i = contractedRate (p hij) (I j))
    {m : ℕ} {z : Y m} {α : ℝ≥0∞} (hα : α ≠ ∞) (hz : I m z ≤ α) :
    ∃ y : ProjectiveLimit Y p, ProjectiveLimit.proj m y = z ∧ projectiveLimitRate I y ≤ α := by
  classical
  let S : ∀ k : ℕ, Set (Y (m + k)) :=
    fun k ↦ { w : Y (m + k) | I (m + k) w ≤ α ∧ p (Nat.le_add_right m k) w = z }
  have hS_comp : ∀ k : ℕ, IsCompact (S k) := fun k ↦
    ((hI (m + k)).isCompact_sublevel α hα).inter_right
      (isClosed_singleton.preimage (hp_cont (Nat.le_add_right m k)))
  have hS_ne : ∀ k : ℕ, (S k).Nonempty := fun k ↦ by
    have hcr : contractedRate (p (Nat.le_add_right m k)) (I (m + k)) z = I m z :=
      congr_fun (hcompat (Nat.le_add_right m k)).symm z
    obtain ⟨w, hw_proj, hw_rate⟩ := (hI (m + k)).exists_eq_contractedRate
      (hp_cont (Nat.le_add_right m k)) (ne_top_of_le_ne_top hα (hcr ▸ hz))
    exact ⟨w, hw_rate.le.trans (hcr.le.trans hz), hw_proj⟩
  let C₀ : Set (∀ k : ℕ, Y (m + k)) := Set.univ.pi S
  have hC₀_comp : IsCompact C₀ := isCompact_univ_pi hS_comp
  let C : ℕ → Set (∀ k : ℕ, Y (m + k)) := fun N ↦
    C₀ ∩ ⋂ (a : ℕ) (b : ℕ) (hab : a ≤ b) (_ : b ≤ N),
      { x | p (Nat.add_le_add_left hab m) (x b) = x a }
  have hC_anti : ∀ N : ℕ, C (N + 1) ⊆ C N := by
    intro N x ⟨hx₀, hx_coh⟩
    refine ⟨hx₀, ?_⟩
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hx_coh ⊢
    intro a b hab hbN
    exact hx_coh a b hab (hbN.trans (Nat.le_succ N))
  have hC_comp : ∀ N : ℕ, IsCompact (C N) := fun N ↦
    hC₀_comp.inter_right (isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
      isClosed_iInter fun hab ↦ isClosed_iInter fun _ ↦
        isClosed_eq ((hp_cont (Nat.add_le_add_left hab m)).comp (continuous_apply b))
          (continuous_apply a))
  have hC_closed : ∀ N : ℕ, IsClosed (C N) := fun N ↦ (hC_comp N).isClosed
  have hC_ne : ∀ N : ℕ, (C N).Nonempty := fun N ↦ by
    obtain ⟨wN, hwN_rate, hwN_proj⟩ := hS_ne N
    let x : ∀ k : ℕ, Y (m + k) := fun k ↦
      if hk : k ≤ N then p (Nat.add_le_add_left hk m) wN else (hS_ne k).some
    have hxN : x N = wN := by
      dsimp only [x]
      split_ifs with h
      · exact hp_id (m + N) wN
      · exact absurd le_rfl h
    refine ⟨x, ?_, ?_⟩
    · intro k _
      dsimp only [x]
      split_ifs with hk
      · refine ⟨?_, ?_⟩
        · rw [hcompat (Nat.add_le_add_left hk m)]
          exact contractedRate_le.trans hwN_rate
        · rw [hp_comp (Nat.le_add_right m k) (Nat.add_le_add_left hk m) wN]
          exact hwN_proj
      · exact (hS_ne k).some_mem
    · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      intro a b hab hbN
      have haN : a ≤ N := hab.trans hbN
      dsimp only [x]
      split_ifs
      exact hp_comp (Nat.add_le_add_left hab m) (Nat.add_le_add_left hbN m) wN
  obtain ⟨x, hx_inter⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    C hC_anti hC_ne (hC_comp 0) hC_closed
  have hx₀ : x ∈ C₀ := (Set.mem_iInter.1 hx_inter 0).1
  have hx_coh : ∀ {a b : ℕ} (hab : a ≤ b), p (Nat.add_le_add_left hab m) (x b) = x a := by
    intro a b hab
    have hmem := (Set.mem_iInter.1 hx_inter b).2
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hmem
    exact hmem a b hab le_rfl
  let y_seq : ∀ j : ℕ, Y j := fun j ↦ p (Nat.le_add_left j m) (x j)
  have hy_coh : ∀ {i j : ℕ} (hij : i ≤ j), p hij (y_seq j) = y_seq i := by
    intro i j hij
    dsimp only [y_seq]
    rw [hp_comp hij (Nat.le_add_left j m) (x j), ← hx_coh hij,
      hp_comp (Nat.le_add_left i m) (Nat.add_le_add_left hij m) (x j)]
  refine ⟨⟨y_seq, hy_coh⟩, ?_, ?_⟩
  · exact (hx₀ m (Set.mem_univ m)).2
  · refine iSup_le fun l ↦ ?_
    rw [ProjectiveLimit.proj_apply]
    dsimp only [y_seq]
    rw [hcompat (Nat.le_add_left l m)]
    exact contractedRate_le.trans (hx₀ l (Set.mem_univ l)).1

private lemma exists_cylinder_nhds_of_isOpen {Y : ℕ → Type*} [∀ j, TopologicalSpace (Y j)]
    {p : ∀ {i j : ℕ}, i ≤ j → Y j → Y i}
    (hp_cont : ∀ {i j : ℕ} (hij : i ≤ j), Continuous (p hij))
    {U : Set (ProjectiveLimit Y p)} (hU : IsOpen U) {y : ProjectiveLimit Y p} (hy : y ∈ U) :
    ∃ (m : ℕ) (V : Set (Y m)),
      IsOpen V ∧ ProjectiveLimit.proj m y ∈ V ∧ ProjectiveLimit.proj m ⁻¹' V ⊆ U := by
  obtain ⟨W, hW_open, rfl⟩ :=
    ({ eq_induced := rfl } : IsInducing (Subtype.val : ProjectiveLimit Y p → ∀ j, Y j)).isOpen_iff.1
      hU
  obtain ⟨s, u, hu, hsW⟩ := isOpen_pi_iff.1 hW_open y.1 hy
  let m : ℕ := s.sup id
  let V : Set (Y m) := ⋂ j : s, (p (Finset.le_sup (f := id) j.2)) ⁻¹' (u j.1)
  refine ⟨m, V, ?_, ?_, ?_⟩
  · exact isOpen_iInter_of_finite fun j ↦ (hu j.1 j.2).1.preimage (hp_cont _)
  · simp only [V, Set.mem_iInter, Set.mem_preimage, ProjectiveLimit.proj_transition]
    exact fun j ↦ (hu j.1 j.2).2
  · intro y' hy'
    simp only [V, Set.mem_preimage, Set.mem_iInter, ProjectiveLimit.proj_transition] at hy'
    exact hsW fun j hj ↦ hy' ⟨j, hj⟩

private lemma iInter_preimage_closure_proj_image_eq {Y : ℕ → Type*} [∀ j, TopologicalSpace (Y j)]
    {p : ∀ {i j : ℕ}, i ≤ j → Y j → Y i}
    (hp_cont : ∀ {i j : ℕ} (hij : i ≤ j), Continuous (p hij))
    {F : Set (ProjectiveLimit Y p)} (hF : IsClosed F) :
    (⋂ m : ℕ, ProjectiveLimit.proj m ⁻¹' closure (ProjectiveLimit.proj m '' F)) = F := by
  refine Set.Subset.antisymm (fun y hy ↦ ?_) (fun y hyF ↦ ?_)
  · by_contra hyF
    obtain ⟨m, V, hV_open, hymV, hVF⟩ :=
      exists_cylinder_nhds_of_isOpen hp_cont hF.isOpen_compl hyF
    have hdisj : Disjoint V (ProjectiveLimit.proj m '' F) := by
      rw [Set.disjoint_left]
      rintro z hzV ⟨y', hy'F, rfl⟩
      exact hVF hzV hy'F
    have hnot : ProjectiveLimit.proj m y ∉ closure (ProjectiveLimit.proj m '' F) :=
      Set.disjoint_left.1 (hdisj.closure_right hV_open) hymV
    exact hnot (Set.mem_iInter.1 hy m)
  · simp only [Set.mem_iInter, Set.mem_preimage]
    intro m
    exact subset_closure (Set.mem_image_of_mem _ hyF)

private lemma neg_coe_biInf_le_iff {X : Type*} {I : X → ℝ≥0∞} {S : Set X} {a : EReal} :
    -((⨅ x ∈ S, I x : ℝ≥0∞) : EReal) ≤ a ↔ ∀ x ∈ S, -(I x : EReal) ≤ a := by
  rw [EReal.neg_le, EReal.coe_ennreal_iInf]
  simp_rw [EReal.coe_ennreal_iInf, le_iInf_iff, EReal.neg_le]

private lemma ofReal_neg_lt_of_neg_lt_proj {r : ℝ} (hr0 : 0 ≤ -r) {b : ℝ≥0∞}
    (h : -(b : EReal) < (r : EReal)) : ENNReal.ofReal (-r) < b := by
  rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hr0,
    EReal.coe_neg]
  simpa using EReal.neg_lt_neg_iff.2 h

/-- **The Dawson–Gärtner projective-limit large deviation theorem.** Let `(Y, p)` be a countable
projective system of Hausdorff Borel spaces with continuous compatible transition maps, and let
`μ n` be measures on `ProjectiveLimit Y p` (equipped with a Borel measurable structure) whose
coordinate pushforwards `(μ n).map (ProjectiveLimit.proj l)` satisfy `HasLDP` along a nontrivial
filter `f` at speed `ε` with good rate functions `I l`. Then `μ` satisfies `HasLDP` along `f` at
speed `ε` with the good rate function `projectiveLimitRate I`. -/
theorem hasLDP_projectiveLimit {Y : ℕ → Type*} [∀ j, TopologicalSpace (Y j)]
    [∀ j, T2Space (Y j)] [∀ j, MeasurableSpace (Y j)] [∀ j, BorelSpace (Y j)]
    {p : ∀ {i j : ℕ}, i ≤ j → Y j → Y i}
    (hp_cont : ∀ {i j : ℕ} (hij : i ≤ j), Continuous (p hij))
    (hp_id : ∀ j y, p (le_refl j) y = y)
    (hp_comp : ∀ {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) y, p hij (p hjk y) = p (hij.trans hjk) y)
    [MeasurableSpace (ProjectiveLimit Y p)] [BorelSpace (ProjectiveLimit Y p)]
    {ι : Type*} {f : Filter ι} [f.NeBot] {ε : ι → ℝ≥0} {μ : ι → Measure (ProjectiveLimit Y p)}
    {I : ∀ l : ℕ, Y l → ℝ≥0∞} (hI : ∀ l : ℕ, IsGoodRateFunction (I l))
    (hLDP : ∀ l : ℕ, HasLDP f ε (fun n ↦ (μ n).map (ProjectiveLimit.proj l)) (I l)) :
    HasLDP f ε μ (projectiveLimitRate (p := p) I) := by
  have hgood := isGoodRateFunction_projectiveLimit hp_cont hI
  have hcompat : ∀ {i j : ℕ} (hij : i ≤ j), I i = contractedRate (p hij) (I j) :=
    fun hij ↦ contractedRate_eq_of_projectiveLimit hp_cont hI hLDP hij
  refine ⟨hgood.lowerSemicontinuous, fun G hG ↦ ?_, fun F hF ↦ ?_⟩
  · rw [neg_coe_biInf_le_iff]
    intro y hyG
    obtain ⟨m, V, hV_open, hymV, hVG⟩ := exists_cylinder_nhds_of_isOpen hp_cont hG hyG
    have h1 : -(projectiveLimitRate I y : EReal) ≤
        -((⨅ z ∈ V, I m z : ℝ≥0∞) : EReal) :=
      EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2
        ((biInf_le (I m) hymV).trans (le_iSup (fun l ↦ I l (ProjectiveLimit.proj l y)) m)))
    have h2 : liminf (fun n ↦ ((ε n : ℝ) : EReal) *
          ENNReal.log (((μ n).map (ProjectiveLimit.proj m)) V)) f ≤
        liminf (fun n ↦ ((ε n : ℝ) : EReal) * ENNReal.log (μ n G)) f := by
      refine liminf_le_liminf (Eventually.of_forall fun n ↦
        mul_le_mul_of_nonneg_left (ENNReal.log_monotone ?_) (EReal.coe_nonneg.2 (ε n).2))
      rw [Measure.map_apply (ProjectiveLimit.measurable_proj m) hV_open.measurableSet]
      exact measure_mono hVG
    exact (h1.trans ((hLDP m).lower_bound V hV_open)).trans h2
  · rcases F.eq_empty_or_nonempty with rfl | _
    · have h0 := (hLDP 0).upper_bound ∅ isClosed_empty
      have hmap0 : ∀ n, ((μ n).map (ProjectiveLimit.proj 0)) ∅ = μ n ∅ := fun n ↦ by simp
      simp_rw [hmap0] at h0
      simpa using h0
    · have huniv : limsup (fun n ↦ ((ε n : ℝ) : EReal) * ENNReal.log (μ n F)) f ≤ 0 := by
        have hle_univ : ∀ n, μ n F ≤ ((μ n).map (ProjectiveLimit.proj 0)) Set.univ := fun n ↦ by
          rw [Measure.map_apply (ProjectiveLimit.measurable_proj 0) MeasurableSet.univ,
            Set.preimage_univ]
          exact measure_mono (Set.subset_univ F)
        have hup0 := (hLDP 0).upper_bound Set.univ isClosed_univ
        have hnonpos : -((⨅ x ∈ (Set.univ : Set (Y 0)), I 0 x : ℝ≥0∞) : EReal) ≤ 0 := by
          simp [EReal.coe_ennreal_nonneg]
        refine (limsup_le_limsup (Eventually.of_forall fun n ↦
          mul_le_mul_of_nonneg_left (ENNReal.log_monotone (hle_univ n))
            (EReal.coe_nonneg.2 (ε n).2))).trans (hup0.trans hnonpos)
      refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
      rcases le_or_gt 0 z with hz0 | hzn
      · exact huniv.trans (EReal.coe_nonneg.2 hz0)
      · have hz_pos : 0 < -z := neg_pos.2 hzn
        set α : ℝ≥0∞ := ENNReal.ofReal (-z)
        have hα_inf : α < ⨅ y ∈ F, projectiveLimitRate I y :=
          ofReal_neg_lt_of_neg_lt_proj hz_pos.le hz
        set Kα : Set (ProjectiveLimit Y p) := { y | projectiveLimitRate I y ≤ α }
        have hKα_comp : IsCompact Kα := hgood.isCompact_sublevel α ENNReal.ofReal_ne_top
        have hdisj : Disjoint Kα F := Set.disjoint_left.2 fun y hyK hyF ↦
          not_lt_of_ge ((biInf_le (projectiveLimitRate I) hyF).trans hyK) hα_inf
        let T : ℕ → Set (ProjectiveLimit Y p) :=
          fun m ↦ ProjectiveLimit.proj m ⁻¹' closure (ProjectiveLimit.proj m '' F)
        have hT_closed : ∀ m : ℕ, IsClosed (T m) := fun m ↦
          isClosed_closure.preimage (ProjectiveLimit.continuous_proj m)
        rw [← iInter_preimage_closure_proj_image_eq hp_cont hF] at hdisj
        obtain ⟨u, hu⟩ := hKα_comp.elim_finite_subfamily_closed T hT_closed hdisj
        let M : ℕ := u.sup id
        have hdisjM : Disjoint Kα (T M) := by
          refine hu.mono_right fun y hyM ↦ ?_
          simp only [Set.mem_iInter]
          intro m hm
          have hmM : m ≤ M := Finset.le_sup (f := id) hm
          have himg : p hmM '' (ProjectiveLimit.proj M '' F) = ProjectiveLimit.proj m '' F := by
            ext w
            simp only [Set.mem_image, exists_exists_and_eq_and, ProjectiveLimit.proj_transition]
          have hcl : p hmM (ProjectiveLimit.proj M y) ∈ closure (ProjectiveLimit.proj m '' F) := by
            rw [← himg]
            exact image_closure_subset_closure_image (hp_cont hmM)
              (Set.mem_image_of_mem _ hyM)
          simpa [T, ProjectiveLimit.proj_transition] using hcl
        set FM : Set (Y M) := closure (ProjectiveLimit.proj M '' F)
        have hα_FM : α ≤ ⨅ w ∈ FM, I M w := by
          refine le_iInf₂ fun w hwFM ↦ le_of_not_gt fun hw_lt ↦ ?_
          obtain ⟨y, hym, hy_rate⟩ := exists_projectiveLimit_proj_eq_and_rate_le
            hp_cont hp_id hp_comp hI hcompat ENNReal.ofReal_ne_top hw_lt.le
          have hyT : y ∈ T M := by simpa [T, FM, hym] using hwFM
          exact Set.disjoint_left.1 hdisjM hy_rate hyT
        have hmeasM : ∀ n, μ n F ≤ ((μ n).map (ProjectiveLimit.proj M)) FM := fun n ↦ by
          rw [Measure.map_apply (ProjectiveLimit.measurable_proj M) isClosed_closure.measurableSet]
          exact measure_mono fun y hyF ↦ subset_closure (Set.mem_image_of_mem _ hyF)
        have hupM := (hLDP M).upper_bound FM isClosed_closure
        have hneg_le : -((⨅ w ∈ FM, I M w : ℝ≥0∞) : EReal) ≤ (z : EReal) := by
          have hz_eq : (z : EReal) = -(α : EReal) := by
            simp [α, EReal.coe_ennreal_ofReal, hz_pos.le]
          rw [hz_eq]
          exact EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 hα_FM)
        exact (limsup_le_limsup (Eventually.of_forall fun n ↦
          mul_le_mul_of_nonneg_left (ENNReal.log_monotone (hmeasM n))
            (EReal.coe_nonneg.2 (ε n).2))).trans (hupM.trans hneg_le)

end DawsonGartner

/-! ### Homeomorphism Transfer and Sequence/Matrix Projective Limits -/

section SequenceSpaces

/-- Pulling back a good rate function along a homeomorphism yields a good rate function. -/
theorem isGoodRateFunction_comp_homeomorph {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (e : X ≃ₜ Z) {J : Z → ℝ≥0∞} (hJ : IsGoodRateFunction J) :
    IsGoodRateFunction (fun x ↦ J (e x)) where
  lowerSemicontinuous := hJ.lowerSemicontinuous.comp e.continuous
  isCompact_sublevel α hα := by
    have hpre : { x : X | J (e x) ≤ α } = e.symm '' { z : Z | J z ≤ α } := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      exact ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩,
        fun ⟨z, hz, hzx⟩ ↦ by simpa [← hzx] using hz⟩
    rw [hpre]
    exact (hJ.isCompact_sublevel α hα).image e.symm.continuous

/-- Transfer `HasLDP` to a space `X` homeomorphic to a countable projective limit
`ProjectiveLimit Y p` by pulling back along `e.symm` via the contraction principle `HasLDP.map`. -/
theorem hasLDP_of_homeomorph_projectiveLimit {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {Y : ℕ → Type*} [∀ j, TopologicalSpace (Y j)]
    [∀ j, T2Space (Y j)] [∀ j, MeasurableSpace (Y j)] [∀ j, BorelSpace (Y j)]
    {p : ∀ {i j : ℕ}, i ≤ j → Y j → Y i}
    (hp_cont : ∀ {i j : ℕ} (hij : i ≤ j), Continuous (p hij))
    (hp_id : ∀ j y, p (le_refl j) y = y)
    (hp_comp : ∀ {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) y, p hij (p hjk y) = p (hij.trans hjk) y)
    (e : X ≃ₜ ProjectiveLimit Y p)
    {ι : Type*} {f : Filter ι} [f.NeBot] {ε : ι → ℝ≥0} {μ : ι → Measure X}
    {I : ∀ l : ℕ, Y l → ℝ≥0∞} (hI : ∀ l : ℕ, IsGoodRateFunction (I l))
    (hLDP : ∀ l : ℕ,
      HasLDP f ε (fun n ↦ (μ n).map (fun x ↦ ProjectiveLimit.proj l (e x))) (I l)) :
    HasLDP f ε μ (fun x ↦ projectiveLimitRate (p := p) I (e x)) := by
  let mP : MeasurableSpace (ProjectiveLimit Y p) := borel (ProjectiveLimit Y p)
  have hBP : @BorelSpace (ProjectiveLimit Y p) _ mP := ⟨rfl⟩
  have hOP : @OpensMeasurableSpace (ProjectiveLimit Y p) _ mP :=
    @BorelSpace.opensMeasurable _ _ mP hBP
  have hT2X : T2Space X := e.isEmbedding.t2Space
  have he_meas : @Measurable X (ProjectiveLimit Y p) _ mP e :=
    @Continuous.measurable X (ProjectiveLimit Y p) _ _ _ _ mP hBP e e.continuous
  have he_symm_meas : @Measurable (ProjectiveLimit Y p) X mP _ e.symm :=
    @Continuous.measurable (ProjectiveLimit Y p) X _ mP hOP _ _ _ e.symm e.symm.continuous
  let ν : ι → @Measure (ProjectiveLimit Y p) mP :=
    fun n ↦ @Measure.map X (ProjectiveLimit Y p) _ mP e (μ n)
  have hLDP_lim : @HasLDP ι (ProjectiveLimit Y p) _ mP f ε ν (projectiveLimitRate (p := p) I) := by
    refine @hasLDP_projectiveLimit Y _ _ _ _ p hp_cont hp_id hp_comp mP hBP ι f _ ε ν I hI ?_
    intro l
    have hmap_eq : (fun n ↦ @Measure.map (ProjectiveLimit Y p) (Y l) mP _
        (ProjectiveLimit.proj l) (ν n)) =
        fun n ↦ (μ n).map (fun x ↦ ProjectiveLimit.proj l (e x)) := by
      ext n s hs
      have hproj_meas : @Measurable (ProjectiveLimit Y p) (Y l) mP _ (ProjectiveLimit.proj l) :=
        @ProjectiveLimit.measurable_proj Y p l _ mP hOP _ _
      rw [Measure.map_map hproj_meas he_meas]
      rfl
    rw [hmap_eq]
    exact hLDP l
  have hmap_back : HasLDP f ε (fun n ↦ @Measure.map (ProjectiveLimit Y p) X mP _ e.symm (ν n))
      (contractedRate e.symm (projectiveLimitRate (p := p) I)) :=
    @HasLDP.map ι (ProjectiveLimit Y p) X _ _ mP _ hOP _ hT2X f ε ν
      (projectiveLimitRate (p := p) I) e.symm hLDP_lim
      (isGoodRateFunction_projectiveLimit hp_cont hI) e.symm.continuous
  have hmeas_back : (fun n ↦ @Measure.map (ProjectiveLimit Y p) X mP _ e.symm (ν n)) = μ := by
    ext n s hs
    rw [Measure.map_map he_symm_meas he_meas]
    simp
  have hrate_back : contractedRate e.symm (projectiveLimitRate (p := p) I) =
      fun x ↦ projectiveLimitRate (p := p) I (e x) := by
    ext x
    rw [contractedRate_apply]
    have hpre : (e.symm ⁻¹' {x} : Set (ProjectiveLimit Y p)) = {e x} := by
      ext y
      simp [e.symm_apply_eq]
    simp [hpre]
  rwa [hmeas_back, hrate_back] at hmap_back

/-- Canonical homeomorphism identifying `ℕ → E` with the projective limit of finite prefixes
`Fin k → E` under restriction `Fin.castLE hij`. -/
@[expose]
def piNatProjectiveLimitHomeomorph (E : Type*) [TopologicalSpace E] :
    (ℕ → E) ≃ₜ
      ProjectiveLimit (fun k ↦ Fin k → E) (fun hij v i ↦ v (Fin.castLE hij i)) where
  toFun x := ⟨fun k i ↦ x i, fun hij ↦ by ext i; simp⟩
  invFun y n := ProjectiveLimit.proj (n + 1) y ⟨n, Nat.lt_succ_self n⟩
  left_inv x := rfl
  right_inv y := by
    refine Subtype.ext (funext fun k ↦ funext fun i ↦ ?_)
    have hik : i.1 + 1 ≤ k := i.2
    have htrans := congr_fun (ProjectiveLimit.proj_transition hik y)
      (⟨i.1, Nat.lt_succ_self i.1⟩ : Fin (i.1 + 1))
    have hfin : Fin.castLE hik (⟨i.1, Nat.lt_succ_self i.1⟩ : Fin (i.1 + 1)) = i := Fin.ext rfl
    rw [hfin] at htrans
    exact htrans.symm
  continuous_toFun := continuous_induced_rng.2
    (continuous_pi fun _ ↦ continuous_pi fun i ↦ continuous_apply i.1)
  continuous_invFun := continuous_pi fun n ↦
    (continuous_apply (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1))).comp
      (ProjectiveLimit.continuous_proj (n + 1))

@[simp]
theorem piNatProjectiveLimitHomeomorph_apply (E : Type*) [TopologicalSpace E]
    (x : ℕ → E) (k : ℕ) :
    ProjectiveLimit.proj k (piNatProjectiveLimitHomeomorph E x) = fun i : Fin k ↦ x i :=
  rfl

@[simp]
theorem piNatProjectiveLimitHomeomorph_symm_apply (E : Type*) [TopologicalSpace E]
    (y : ProjectiveLimit (fun k ↦ Fin k → E) (fun hij v i ↦ v (Fin.castLE hij i))) (n : ℕ) :
    (piNatProjectiveLimitHomeomorph E).symm y n =
      ProjectiveLimit.proj (n + 1) y ⟨n, Nat.lt_succ_self n⟩ :=
  rfl

/-- **Dawson–Gärtner theorem on sequence spaces `ℕ → E`.** A family of measures `μ` on `ℕ → E`
(where `E` is a second-countable Hausdorff Borel space) satisfies `HasLDP` with rate
`x ↦ ⨆ k, I k (fun i : Fin k ↦ x i)` whenever all finite-prefix pushforwards satisfy `HasLDP` with
good rate functions `I k`. -/
theorem hasLDP_piNat {E : Type*} [TopologicalSpace E] [T2Space E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} {f : Filter ι} [f.NeBot] {ε : ι → ℝ≥0} {μ : ι → Measure (ℕ → E)}
    {I : ∀ k : ℕ, (Fin k → E) → ℝ≥0∞} (hI : ∀ k : ℕ, IsGoodRateFunction (I k))
    (hLDP : ∀ k : ℕ, HasLDP f ε (fun n ↦ (μ n).map (fun x (i : Fin k) ↦ x i)) (I k)) :
    HasLDP f ε μ (fun x ↦ ⨆ k : ℕ, I k (fun i : Fin k ↦ x i)) := by
  have hLDP' : ∀ k : ℕ, HasLDP f ε
      (fun n ↦ (μ n).map (fun x ↦ ProjectiveLimit.proj k (piNatProjectiveLimitHomeomorph E x)))
      (I k) := fun k ↦ by
    simpa only [piNatProjectiveLimitHomeomorph_apply] using hLDP k
  have hmain := hasLDP_of_homeomorph_projectiveLimit
    (p := fun {i j : ℕ} (hij : i ≤ j) (v : Fin j → E) i ↦ v (Fin.castLE hij i))
    (fun hij ↦ continuous_pi fun i ↦ continuous_apply (Fin.castLE hij i))
    (fun j v ↦ by ext i; simp)
    (fun hij hjk v ↦ by ext i; simp)
    (piNatProjectiveLimitHomeomorph E) hI hLDP'
  have hRate : (fun x : ℕ → E ↦
      projectiveLimitRate I (piNatProjectiveLimitHomeomorph E x)) =
      fun x ↦ ⨆ k : ℕ, I k (fun i : Fin k ↦ x i) := by
    ext x
    simp
  rwa [hRate] at hmain

/-- Canonical homeomorphism identifying `Fin m → ℕ → ℝ` with the projective limit of
`m × k` real matrices `Matrix (Fin m) (Fin k) ℝ` under column truncation. -/
@[expose]
def matrixColsProjectiveLimitHomeomorph (m : ℕ) :
    (Fin m → ℕ → ℝ) ≃ₜ
      ProjectiveLimit (fun k ↦ Matrix (Fin m) (Fin k) ℝ)
        (fun hij V ↦ Matrix.of fun r c ↦ V r (Fin.castLE hij c)) where
  toFun X := ⟨fun k ↦ Matrix.of fun r c ↦ X r c.1, fun hij ↦ by ext r c; simp⟩
  invFun y r n := ProjectiveLimit.proj (n + 1) y r ⟨n, Nat.lt_succ_self n⟩
  left_inv X := rfl
  right_inv y := by
    refine Subtype.ext (funext fun k ↦ Matrix.ext fun r c ↦ ?_)
    have hck : c.1 + 1 ≤ k := c.2
    have htrans := congr_fun (congr_fun (ProjectiveLimit.proj_transition hck y) r)
      (⟨c.1, Nat.lt_succ_self c.1⟩ : Fin (c.1 + 1))
    have hfin : Fin.castLE hck (⟨c.1, Nat.lt_succ_self c.1⟩ : Fin (c.1 + 1)) = c := Fin.ext rfl
    rw [Matrix.of_apply, hfin] at htrans
    exact htrans.symm
  continuous_toFun := continuous_induced_rng.2
    (continuous_pi fun _ ↦ continuous_matrix fun r c ↦
      (continuous_apply c.1).comp (continuous_apply r))
  continuous_invFun := continuous_pi fun r ↦ continuous_pi fun n ↦
    (continuous_apply (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1))).comp
      ((continuous_apply r).comp (ProjectiveLimit.continuous_proj (n + 1)))

@[simp]
theorem matrixColsProjectiveLimitHomeomorph_apply (m : ℕ) (X : Fin m → ℕ → ℝ) (k : ℕ) :
    ProjectiveLimit.proj k (matrixColsProjectiveLimitHomeomorph m X) =
      Matrix.of fun r (c : Fin k) ↦ X r c.1 :=
  rfl

@[simp]
theorem matrixColsProjectiveLimitHomeomorph_symm_apply (m : ℕ)
    (y : ProjectiveLimit (fun k ↦ Matrix (Fin m) (Fin k) ℝ)
      (fun hij V ↦ Matrix.of fun r c ↦ V r (Fin.castLE hij c)))
    (r : Fin m) (n : ℕ) :
    (matrixColsProjectiveLimitHomeomorph m).symm y r n =
      ProjectiveLimit.proj (n + 1) y r ⟨n, Nat.lt_succ_self n⟩ :=
  rfl

/-- **Dawson–Gärtner theorem on finite-row infinite matrices `Fin m → ℕ → ℝ`.** -/
theorem hasLDP_matrixCols (m : ℕ)
    {ι : Type*} {f : Filter ι} [f.NeBot] {ε : ι → ℝ≥0} {μ : ι → Measure (Fin m → ℕ → ℝ)}
    {I : ∀ k : ℕ, Matrix (Fin m) (Fin k) ℝ → ℝ≥0∞} (hI : ∀ k : ℕ, IsGoodRateFunction (I k))
    (hLDP : ∀ k : ℕ, HasLDP f ε
      (fun n ↦ (μ n).map (fun X ↦ Matrix.of fun r (c : Fin k) ↦ X r c.1)) (I k)) :
    HasLDP f ε μ (fun X ↦ ⨆ k : ℕ, I k (Matrix.of fun r (c : Fin k) ↦ X r c.1)) := by
  have hLDP' : ∀ k : ℕ, HasLDP f ε
      (fun n ↦ (μ n).map (fun X ↦ ProjectiveLimit.proj k (matrixColsProjectiveLimitHomeomorph m X)))
      (I k) := fun k ↦ by
    simpa only [matrixColsProjectiveLimitHomeomorph_apply] using hLDP k
  have hmain := hasLDP_of_homeomorph_projectiveLimit
    (p := fun {i j : ℕ} (hij : i ≤ j) (V : Matrix (Fin m) (Fin j) ℝ) ↦
      Matrix.of fun r c ↦ V r (Fin.castLE hij c))
    (fun hij ↦ continuous_matrix fun r c ↦
      (continuous_apply (Fin.castLE hij c)).comp (continuous_apply r))
    (fun j V ↦ by ext r c; simp)
    (fun hij hjk V ↦ by ext r c; simp)
    (matrixColsProjectiveLimitHomeomorph m) hI hLDP'
  have hRate : (fun X : Fin m → ℕ → ℝ ↦
      projectiveLimitRate I (matrixColsProjectiveLimitHomeomorph m X)) =
      fun X ↦ ⨆ k : ℕ, I k (Matrix.of fun r (c : Fin k) ↦ X r c.1) := by
    ext X
    simp
  rwa [hRate] at hmain

/-- Canonical homeomorphism identifying `ℕ → ℕ → ℝ` with the projective limit of
`m`-row blocks `Fin m → ℕ → ℝ` under row truncation. -/
@[expose]
def matrixRowsProjectiveLimitHomeomorph :
    (ℕ → ℕ → ℝ) ≃ₜ
      ProjectiveLimit (fun m ↦ Fin m → ℕ → ℝ)
        (fun hij V r n ↦ V (Fin.castLE hij r) n) where
  toFun X := ⟨fun m r n ↦ X r.1 n, fun hij ↦ by ext r n; simp⟩
  invFun y m n := ProjectiveLimit.proj (m + 1) y ⟨m, Nat.lt_succ_self m⟩ n
  left_inv X := rfl
  right_inv y := by
    refine Subtype.ext (funext fun m ↦ funext fun r ↦ funext fun n ↦ ?_)
    have hrm : r.1 + 1 ≤ m := r.2
    have htrans := congr_fun (congr_fun (ProjectiveLimit.proj_transition hrm y)
      (⟨r.1, Nat.lt_succ_self r.1⟩ : Fin (r.1 + 1))) n
    have hfin : Fin.castLE hrm (⟨r.1, Nat.lt_succ_self r.1⟩ : Fin (r.1 + 1)) = r := Fin.ext rfl
    rw [hfin] at htrans
    exact htrans.symm
  continuous_toFun := continuous_induced_rng.2
    (continuous_pi fun _ ↦ continuous_pi fun r ↦ continuous_pi fun n ↦
      (continuous_apply n).comp (continuous_apply r.1))
  continuous_invFun := continuous_pi fun m ↦ continuous_pi fun n ↦
    (continuous_apply n).comp
      ((continuous_apply (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1))).comp
        (ProjectiveLimit.continuous_proj (m + 1)))

@[simp]
theorem matrixRowsProjectiveLimitHomeomorph_apply (X : ℕ → ℕ → ℝ) (m : ℕ) :
    ProjectiveLimit.proj m (matrixRowsProjectiveLimitHomeomorph X) =
      fun (r : Fin m) n ↦ X r.1 n :=
  rfl

@[simp]
theorem matrixRowsProjectiveLimitHomeomorph_symm_apply
    (y : ProjectiveLimit (fun m ↦ Fin m → ℕ → ℝ) (fun hij V r n ↦ V (Fin.castLE hij r) n))
    (m n : ℕ) :
    matrixRowsProjectiveLimitHomeomorph.symm y m n =
      ProjectiveLimit.proj (m + 1) y ⟨m, Nat.lt_succ_self m⟩ n :=
  rfl

/-- **Dawson–Gärtner theorem on infinite real matrices `ℕ → ℕ → ℝ`.** -/
theorem hasLDP_matrixRows
    {ι : Type*} {f : Filter ι} [f.NeBot] {ε : ι → ℝ≥0} {μ : ι → Measure (ℕ → ℕ → ℝ)}
    {I : ∀ m : ℕ, (Fin m → ℕ → ℝ) → ℝ≥0∞} (hI : ∀ m : ℕ, IsGoodRateFunction (I m))
    (hLDP : ∀ m : ℕ, HasLDP f ε
      (fun n ↦ (μ n).map (fun X (r : Fin m) k ↦ X r.1 k)) (I m)) :
    HasLDP f ε μ (fun X ↦ ⨆ m : ℕ, I m (fun (r : Fin m) k ↦ X r.1 k)) := by
  have hLDP' : ∀ m : ℕ, HasLDP f ε
      (fun n ↦ (μ n).map (fun X ↦ ProjectiveLimit.proj m (matrixRowsProjectiveLimitHomeomorph X)))
      (I m) := fun m ↦ by
    simpa only [matrixRowsProjectiveLimitHomeomorph_apply] using hLDP m
  have hmain := hasLDP_of_homeomorph_projectiveLimit
    (p := fun {i j : ℕ} (hij : i ≤ j) (V : Fin j → ℕ → ℝ) r n ↦ V (Fin.castLE hij r) n)
    (fun hij ↦ continuous_pi fun r ↦ continuous_pi fun n ↦
      (continuous_apply n).comp (continuous_apply (Fin.castLE hij r)))
    (fun j V ↦ by ext r n; simp)
    (fun hij hjk V ↦ by ext r n; simp)
    matrixRowsProjectiveLimitHomeomorph hI hLDP'
  have hRate : (fun X : ℕ → ℕ → ℝ ↦
      projectiveLimitRate I (matrixRowsProjectiveLimitHomeomorph X)) =
      fun X ↦ ⨆ m : ℕ, I m (fun (r : Fin m) k ↦ X r.1 k) := by
    ext X
    simp
  rwa [hRate] at hmain

/-- For any sequence `f : ℕ → ℝ≥0∞`, the supremum of its partial sums `∑ i ∈ Finset.range n, f i`
equals the infinite sum `∑' i : ℕ, f i`. -/
theorem iSup_ennreal_sum_range_eq_tsum (f : ℕ → ℝ≥0∞) :
    (⨆ n : ℕ, ∑ i ∈ Finset.range n, f i) = ∑' i : ℕ, f i :=
  ENNReal.tsum_eq_iSup_nat.symm

private lemma iSup_nat_finset_sum_of_monotone {ι : Type*} (s : Finset ι)
    (g : ι → ℕ → ℝ≥0∞) (hg : ∀ i ∈ s, Monotone (g i)) :
    (⨆ k : ℕ, ∑ i ∈ s, g i k) = ∑ i ∈ s, ⨆ k : ℕ, g i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    rw [← ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]
    refine le_antisymm (iSup_le fun k ↦ add_le_add (le_iSup (g a) k)
      (le_iSup (fun n ↦ ∑ i ∈ t, g i n) k)) ?_
    rw [ENNReal.iSup_add]
    refine iSup_le fun k₁ ↦ ?_
    rw [ENNReal.add_iSup]
    refine iSup_le fun k₂ ↦ ?_
    exact le_iSup_of_le (max k₁ k₂) (add_le_add
      (hg a (Finset.mem_insert_self a t) (le_max_left k₁ k₂))
      (Finset.sum_le_sum fun i hi ↦
        hg i (Finset.mem_insert_of_mem hi) (le_max_right k₁ k₂)))

private lemma continuous_finset_sum_ennreal {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ≥0∞} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isGoodRateFunction_sq_real :
    IsGoodRateFunction (fun x : ℝ ↦ ENNReal.ofReal (x ^ 2)) where
  lowerSemicontinuous := (ENNReal.continuous_ofReal.comp (continuous_pow 2)).lowerSemicontinuous
  isCompact_sublevel α hα := by
    have hsub : { x : ℝ | ENNReal.ofReal (x ^ 2) ≤ α } =
        Set.Icc (-Real.sqrt α.toReal) (Real.sqrt α.toReal) := by
      ext x
      have h1 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
      have h2 : α.toReal = (Real.sqrt α.toReal) ^ 2 := (Real.sq_sqrt ENNReal.toReal_nonneg).symm
      rw [Set.mem_ofPred_eq, ENNReal.ofReal_le_iff_le_toReal hα, Set.mem_Icc, ← abs_le]
      conv_lhs => rw [h1, h2]
      rw [sq_le_sq, abs_of_nonneg (abs_nonneg x), abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [hsub]
    exact isCompact_Icc

private lemma continuous_matrix_sq (m k : ℕ) :
    Continuous (fun V : Matrix (Fin m) (Fin k) ℝ ↦
      ∑ r : Fin m, ∑ c : Fin k, ENNReal.ofReal ((V r c) ^ 2)) :=
  continuous_finset_sum_ennreal Finset.univ fun r _ ↦
    continuous_finset_sum_ennreal Finset.univ fun c _ ↦
      ENNReal.continuous_ofReal.comp ((continuous_pow 2).comp
        ((continuous_apply c).comp (continuous_apply r)))

private lemma isGoodRateFunction_matrix_sq (m k : ℕ) :
    IsGoodRateFunction (fun V : Matrix (Fin m) (Fin k) ℝ ↦
      ∑ r : Fin m, ∑ c : Fin k, ENNReal.ofReal ((V r c) ^ 2)) where
  lowerSemicontinuous := (continuous_matrix_sq m k).lowerSemicontinuous
  isCompact_sublevel α hα := by
    have hclosed : IsClosed { V : Matrix (Fin m) (Fin k) ℝ |
        (∑ r : Fin m, ∑ c : Fin k, ENNReal.ofReal ((V r c) ^ 2)) ≤ α } :=
      isClosed_le (continuous_matrix_sq m k) continuous_const
    have hsub : { V : Matrix (Fin m) (Fin k) ℝ |
        (∑ r : Fin m, ∑ c : Fin k, ENNReal.ofReal ((V r c) ^ 2)) ≤ α } ⊆
        ({ x : ℝ | ENNReal.ofReal (x ^ 2) ≤ α }.matrix :
          Set (Matrix (Fin m) (Fin k) ℝ)) := by
      intro V hV r c
      have h1 : ENNReal.ofReal ((V r c) ^ 2) ≤
          ∑ c' : Fin k, ENNReal.ofReal ((V r c') ^ 2) :=
        Finset.single_le_sum (f := fun c' ↦ ENNReal.ofReal ((V r c') ^ 2))
          (fun _ _ ↦ bot_le) (Finset.mem_univ c)
      have h2 : (∑ c' : Fin k, ENNReal.ofReal ((V r c') ^ 2)) ≤
          ∑ r' : Fin m, ∑ c' : Fin k, ENNReal.ofReal ((V r' c') ^ 2) :=
        Finset.single_le_sum (f := fun r' ↦ ∑ c' : Fin k, ENNReal.ofReal ((V r' c') ^ 2))
          (fun _ _ ↦ bot_le) (Finset.mem_univ r)
      exact (h1.trans h2).trans hV
    exact ((isGoodRateFunction_sq_real.isCompact_sublevel α hα).matrix).of_isClosed_subset
      hclosed hsub

/-- The infinite-series quadratic rate functional on `ℕ → ℝ` is a good rate function for the
product topology. -/
theorem isGoodRateFunction_tsum_sq_piNat :
    IsGoodRateFunction (fun x : ℕ → ℝ ↦ ∑' n : ℕ, ENNReal.ofReal ((x n) ^ 2)) := by
  have hRate : (fun x : ℕ → ℝ ↦ ∑' n : ℕ, ENNReal.ofReal ((x n) ^ 2)) =
      fun x ↦ projectiveLimitRate
        (p := fun {i j : ℕ} (hij : i ≤ j) (v : Fin j → ℝ) i ↦ v (Fin.castLE hij i))
        (fun k v ↦ ∑ i : Fin k, ENNReal.ofReal ((v i) ^ 2))
        (piNatProjectiveLimitHomeomorph ℝ x) := by
    ext x
    simp only [projectiveLimitRate_apply, piNatProjectiveLimitHomeomorph_apply]
    have hsum : ∀ k : ℕ, (∑ i : Fin k, ENNReal.ofReal ((x i.1) ^ 2)) =
        ∑ n ∈ Finset.range k, ENNReal.ofReal ((x n) ^ 2) := fun k ↦
      Fin.sum_univ_eq_sum_range (fun n ↦ ENNReal.ofReal ((x n) ^ 2)) k
    simp_rw [hsum]
    exact (iSup_ennreal_sum_range_eq_tsum _).symm
  rw [hRate]
  refine isGoodRateFunction_comp_homeomorph (piNatProjectiveLimitHomeomorph ℝ)
    (isGoodRateFunction_projectiveLimit (fun hij ↦ ?_) fun k ↦ ?_)
  · exact continuous_pi fun i ↦ continuous_apply (Fin.castLE hij i)
  · have hcont : Continuous (fun v : Fin k → ℝ ↦ ∑ i : Fin k, ENNReal.ofReal ((v i) ^ 2)) :=
      continuous_finset_sum_ennreal Finset.univ fun i _ ↦
        ENNReal.continuous_ofReal.comp ((continuous_pow 2).comp (continuous_apply i))
    refine ⟨hcont.lowerSemicontinuous, fun α hα ↦ ?_⟩
    have hclosed : IsClosed { v : Fin k → ℝ |
        (∑ i : Fin k, ENNReal.ofReal ((v i) ^ 2)) ≤ α } :=
      isClosed_le hcont continuous_const
    have hsub : { v : Fin k → ℝ |
        (∑ i : Fin k, ENNReal.ofReal ((v i) ^ 2)) ≤ α } ⊆
        Set.univ.pi fun _ : Fin k ↦ { r : ℝ | ENNReal.ofReal (r ^ 2) ≤ α } := by
      intro v hv i _
      exact (Finset.single_le_sum (f := fun i' ↦ ENNReal.ofReal ((v i') ^ 2))
        (fun _ _ ↦ bot_le) (Finset.mem_univ i)).trans hv
    exact (isCompact_univ_pi fun _ ↦
      isGoodRateFunction_sq_real.isCompact_sublevel α hα).of_isClosed_subset hclosed hsub

/-- The infinite-series quadratic rate functional on `Fin m → ℕ → ℝ` is a good rate function for
the product topology. -/
theorem isGoodRateFunction_tsum_sq_matrixCols (m : ℕ) :
    IsGoodRateFunction
      (fun X : Fin m → ℕ → ℝ ↦ ∑ r : Fin m, ∑' n : ℕ, ENNReal.ofReal ((X r n) ^ 2)) := by
  have hRate : (fun X : Fin m → ℕ → ℝ ↦
      ∑ r : Fin m, ∑' n : ℕ, ENNReal.ofReal ((X r n) ^ 2)) =
      fun X ↦ projectiveLimitRate
        (p := fun {i j : ℕ} (hij : i ≤ j) (V : Matrix (Fin m) (Fin j) ℝ) ↦
          Matrix.of fun r c ↦ V r (Fin.castLE hij c))
        (fun k V ↦ ∑ r : Fin m, ∑ c : Fin k, ENNReal.ofReal ((V r c) ^ 2))
        (matrixColsProjectiveLimitHomeomorph m X) := by
    ext X
    simp only [projectiveLimitRate_apply, matrixColsProjectiveLimitHomeomorph_apply,
      Matrix.of_apply]
    have hsum : ∀ k : ℕ,
        (∑ r : Fin m, ∑ c : Fin k, ENNReal.ofReal ((X r c.1) ^ 2)) =
          ∑ r : Fin m, ∑ n ∈ Finset.range k, ENNReal.ofReal ((X r n) ^ 2) := fun k ↦
      Finset.sum_congr rfl fun r _ ↦
        Fin.sum_univ_eq_sum_range (fun n ↦ ENNReal.ofReal ((X r n) ^ 2)) k
    simp_rw [hsum]
    rw [iSup_nat_finset_sum_of_monotone Finset.univ _ fun r _ a b hab ↦
      Finset.sum_le_sum_of_subset (Finset.range_mono hab)]
    exact (Finset.sum_congr rfl fun r _ ↦ iSup_ennreal_sum_range_eq_tsum _).symm
  rw [hRate]
  refine isGoodRateFunction_comp_homeomorph (matrixColsProjectiveLimitHomeomorph m)
    (isGoodRateFunction_projectiveLimit (fun hij ↦ ?_) (fun k ↦ isGoodRateFunction_matrix_sq m k))
  exact continuous_matrix fun r c ↦ (continuous_apply (Fin.castLE hij c)).comp (continuous_apply r)

/-- The double infinite-series quadratic rate functional on `ℕ → ℕ → ℝ` is a good rate function
for the product topology. -/
theorem isGoodRateFunction_tsum_sq_matrixRows :
    IsGoodRateFunction
      (fun X : ℕ → ℕ → ℝ ↦ ∑' r : ℕ, ∑' n : ℕ, ENNReal.ofReal ((X r n) ^ 2)) := by
  have hRate : (fun X : ℕ → ℕ → ℝ ↦
      ∑' r : ℕ, ∑' n : ℕ, ENNReal.ofReal ((X r n) ^ 2)) =
      fun X ↦ projectiveLimitRate
        (p := fun {i j : ℕ} (hij : i ≤ j) (V : Fin j → ℕ → ℝ) r n ↦
          V (Fin.castLE hij r) n)
        (fun m V ↦ ∑ r : Fin m, ∑' n : ℕ, ENNReal.ofReal ((V r n) ^ 2))
        (matrixRowsProjectiveLimitHomeomorph X) := by
    ext X
    simp only [projectiveLimitRate_apply, matrixRowsProjectiveLimitHomeomorph_apply]
    have hsum : ∀ m : ℕ,
        (∑ r : Fin m, ∑' n : ℕ, ENNReal.ofReal ((X r.1 n) ^ 2)) =
          ∑ r ∈ Finset.range m, ∑' n : ℕ, ENNReal.ofReal ((X r n) ^ 2) := fun m ↦
      Fin.sum_univ_eq_sum_range (fun r ↦ ∑' n : ℕ, ENNReal.ofReal ((X r n) ^ 2)) m
    simp_rw [hsum]
    exact (iSup_ennreal_sum_range_eq_tsum _).symm
  rw [hRate]
  refine isGoodRateFunction_comp_homeomorph matrixRowsProjectiveLimitHomeomorph
    (isGoodRateFunction_projectiveLimit (fun hij ↦ ?_) isGoodRateFunction_tsum_sq_matrixCols)
  exact continuous_pi fun r ↦ continuous_pi fun n ↦
    (continuous_apply n).comp (continuous_apply (Fin.castLE hij r))

/-- Non-vacuity witness for Dawson–Gärtner on `ℕ → ℝ`: the constant Dirac mass at the zero
trajectory `0 : ℕ → ℝ` satisfies the full `HasLDP` along `atTop` at speed `((n + 1 : ℝ≥0))⁻¹`
with rate `0` at `0` and `∞` elsewhere. -/
theorem hasLDP_dirac_zero_piNat :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun _ ↦ Measure.dirac (0 : ℕ → ℝ))
      (Set.indicator ({(0 : ℕ → ℝ)}ᶜ) (fun _ ↦ ∞)) := by
  classical
  let I : ∀ k : ℕ, (Fin k → ℝ) → ℝ≥0∞ := fun _ v ↦ if v = 0 then 0 else ∞
  have hI : ∀ k : ℕ, IsGoodRateFunction (I k) := fun k ↦ {
    lowerSemicontinuous := by
      convert isClosed_singleton.isOpen_compl.lowerSemicontinuous_indicator
        (s := ({(0 : Fin k → ℝ)}ᶜ)) (y := (∞ : ℝ≥0∞)) bot_le using 1
      ext v
      simp [I, Set.indicator_apply]
    isCompact_sublevel := fun α hα ↦ by
      have hset : { v : Fin k → ℝ | I k v ≤ α } = {0} := by
        ext v
        by_cases hv : v = 0 <;> simp [I, hv, hα]
      rw [hset]
      exact isCompact_singleton }
  have hLDP : ∀ k : ℕ, HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun _ ↦ (Measure.dirac (0 : ℕ → ℝ)).map
        (fun x ↦ ProjectiveLimit.proj k (piNatProjectiveLimitHomeomorph ℝ x))) (I k) := by
    intro k
    have hmeas : Measurable (fun x : ℕ → ℝ ↦
        ProjectiveLimit.proj k (piNatProjectiveLimitHomeomorph ℝ x)) :=
      ((ProjectiveLimit.continuous_proj k).comp
        (piNatProjectiveLimitHomeomorph ℝ).continuous).measurable
    have hmap : (Measure.dirac (0 : ℕ → ℝ)).map
        (fun x ↦ ProjectiveLimit.proj k (piNatProjectiveLimitHomeomorph ℝ x)) =
        Measure.dirac (0 : Fin k → ℝ) := by
      ext s hs
      rw [Measure.map_apply hmeas hs, Measure.dirac_apply' _ (hmeas hs),
        Measure.dirac_apply' _ hs]
      have hfun0 : (fun _ : Fin k ↦ (0 : ℝ)) = 0 := rfl
      simp [Set.indicator_apply, hfun0]
    simp_rw [hmap]
    exact hasLDP_dirac atTop (Eventually.of_forall fun _ ↦ by positivity) (0 : Fin k → ℝ)
  have hmain := hasLDP_of_homeomorph_projectiveLimit
    (p := fun {i j : ℕ} (hij : i ≤ j) (v : Fin j → ℝ) i ↦ v (Fin.castLE hij i))
    (fun hij ↦ continuous_pi fun i ↦ continuous_apply (Fin.castLE hij i))
    (fun j v ↦ by ext i; simp)
    (fun hij hjk v ↦ by ext i; simp)
    (piNatProjectiveLimitHomeomorph ℝ) hI hLDP
  have hRate : (fun x : ℕ → ℝ ↦
      projectiveLimitRate I (piNatProjectiveLimitHomeomorph ℝ x)) =
      Set.indicator ({(0 : ℕ → ℝ)}ᶜ) (fun _ ↦ ∞) := by
    ext x
    by_cases hx : x = 0
    · subst hx
      rw [Set.indicator_of_notMem (by simp), projectiveLimitRate_apply]
      refine le_antisymm (iSup_le fun k ↦ ?_) bot_le
      have hk0 : (fun _ : Fin k ↦ (0 : ℝ)) = 0 := rfl
      simp [I, hk0]
    · rw [Set.indicator_of_mem hx]
      obtain ⟨n, hn⟩ : ∃ n : ℕ, x n ≠ 0 := by
        by_contra! h0
        exact hx (funext h0)
      refine eq_top_iff.2 (le_iSup_of_le (n + 1) ?_)
      have hv : (fun i : Fin (n + 1) ↦ x i) ≠ 0 := fun h0 ↦
        hn (congr_fun h0 ⟨n, Nat.lt_succ_self n⟩)
      simp [I, hv]
  rwa [hRate] at hmain

end SequenceSpaces

end TauCeti.Probability
