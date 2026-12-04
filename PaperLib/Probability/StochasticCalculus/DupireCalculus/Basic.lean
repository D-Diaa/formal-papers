module

public import PaperLib.Probability.StochasticCalculus.DupireCalculus.StoppedPath
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Regularity Classes and Dupire Horizontal and Vertical Derivatives

Layer 3 coordinate-free regularity hierarchy and Dupire functional derivatives for
non-anticipative functionals on `StoppedPath T E`:

1. **Continuity, boundedness-preserving, and Lipschitz classes**:
   `IsStoppedContinuous` ($C^{0,0}$), `IsContinuousAtFixedTimes`, `IsLeftStoppedContinuous`
   ($C_l^{0,0}$), `IsBoundednessPreserving`, `IsStoppedLipschitzWith`/`IsStoppedLipschitz`,
   `IsPathLipschitzWith`/`IsPathLipschitz`, `IsHorizLipschitzWith`/`IsHorizLipschitz`, the exact
   characterization `isStoppedLipschitz_iff_isPathLipschitz_and_isHorizLipschitz`, and implication
   bridges.
2. **Dupire horizontal and vertical derivatives**:
   `HasHorizDerivOn`, `horizDeriv`, `HasVertDerivAt`, `HasVertDerivOn`, `vertDeriv`, global
   derivative bounds from global Lipschitz continuity (`norm_horizDeriv_le`,
   `norm_vertDeriv_le`), Schwarz symmetry of the second vertical derivative
   (`isSymm_second_vertDeriv`), and the classes `IsDupireC01`, `IsDupireC11`, and `IsDupireC12`.

## Main declarations

* `ProbabilityTheory.IsStoppedContinuous`, `ProbabilityTheory.IsContinuousAtFixedTimes`,
  `ProbabilityTheory.IsLeftStoppedContinuous`, `ProbabilityTheory.IsBoundednessPreserving`,
  `ProbabilityTheory.IsStoppedLipschitzWith`, `ProbabilityTheory.IsStoppedLipschitz`,
  `ProbabilityTheory.IsPathLipschitzWith`, `ProbabilityTheory.IsPathLipschitz`,
  `ProbabilityTheory.IsHorizLipschitzWith`, `ProbabilityTheory.IsHorizLipschitz`,
  `ProbabilityTheory.isStoppedLipschitz_iff_isPathLipschitz_and_isHorizLipschitz`.
* `ProbabilityTheory.HasHorizDerivOn`, `ProbabilityTheory.horizDeriv`,
  `ProbabilityTheory.HasVertDerivAt`, `ProbabilityTheory.HasVertDerivOn`,
  `ProbabilityTheory.vertDeriv`, `ProbabilityTheory.IsStoppedLipschitzWith.norm_horizDeriv_le`,
  `ProbabilityTheory.IsStoppedLipschitzWith.norm_vertDeriv_le`,
  `ProbabilityTheory.isSymm_second_vertDeriv`, `ProbabilityTheory.IsDupireC01`,
  `ProbabilityTheory.IsDupireC11`, `ProbabilityTheory.IsDupireC12`.
-/

@[expose] public section

noncomputable section

open Bornology Filter Set TopologicalSpace Metric
open scoped Topology

namespace ProbabilityTheory

/-! ### 1. Continuity, Boundedness-Preserving, and Lipschitz Classes -/

section RegularityClasses

variable {E G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup G]

/-- `C^{0,0}(Λ_T)`: non-anticipative functionals continuous with respect to `d_∞`. -/
def IsStoppedContinuous (T : ℝ) (F : ℝ → (ℝ → E) → G) : Prop :=
  IsNonAnticipative T F ∧
    ∀ t ∈ Icc 0 T, ∀ x, IsCadlagIcc T x → ∀ ε > 0, ∃ δ > 0,
      ∀ t' ∈ Icc 0 T, ∀ x', IsCadlagIcc T x' →
        stoppedPathDist T t x t' x' < δ → ‖F t x - F t' x'‖ < ε

theorem isStoppedContinuous_iff (T : ℝ) (F : ℝ → (ℝ → E) → G) :
    IsStoppedContinuous T F ↔
      IsNonAnticipative T F ∧
        ∀ t ∈ Icc 0 T, ∀ x, IsCadlagIcc T x → ∀ ε > 0, ∃ δ > 0,
          ∀ t' ∈ Icc 0 T, ∀ x', IsCadlagIcc T x' →
            stoppedPathDist T t x t' x' < δ → ‖F t x - F t' x'‖ < ε := Iff.rfl

theorem IsStoppedContinuous.isNonAnticipative {T : ℝ} {F : ℝ → (ℝ → E) → G}
    (hF : IsStoppedContinuous T F) : IsNonAnticipative T F := hF.1

/-- `F` is `IsStoppedContinuous T F` iff `F` is non-anticipative and its lift to `StoppedPath T E`
is continuous. -/
theorem IsStoppedContinuous.continuous_toStoppedPath {T : ℝ} {F : ℝ → (ℝ → E) → G}
    (hF : IsStoppedContinuous T F) :
    Continuous hF.isNonAnticipative.toStoppedPath := by
  rw [continuous_iff_continuousAt]
  intro p
  induction p using StoppedPath.ind with | h t x hx =>
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := hF.2 t.1 t.2 x hx ε hε
  refine ⟨δ, hδ, fun {q} hq ↦ ?_⟩
  induction q using StoppedPath.ind with | h t' x' hx' =>
  simp only [StoppedPath.dist_mk, stoppedPathDist_comm] at hq
  simpa only [IsNonAnticipative.toStoppedPath_mk, dist_eq_norm, norm_sub_rev] using
    hball t'.1 t'.2 x' hx' hq

theorem isStoppedContinuous_of_continuous_toStoppedPath {T : ℝ} {F : ℝ → (ℝ → E) → G}
    (hF : IsNonAnticipative T F) (hc : Continuous hF.toStoppedPath) :
    IsStoppedContinuous T F := by
  refine ⟨hF, fun t ht x hx ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
    (hc.continuousAt (x := StoppedPath.mk ⟨t, ht⟩ x hx)) ε hε
  refine ⟨δ, hδ, fun t' ht' x' hx' hdist ↦ ?_⟩
  have hq : dist (StoppedPath.mk ⟨t', ht'⟩ x' hx') (StoppedPath.mk ⟨t, ht⟩ x hx) < δ := by
    simpa [StoppedPath.dist_mk, stoppedPathDist_comm] using hdist
  simpa [dist_eq_norm, norm_sub_rev] using hball hq

/-- Continuity at fixed times: for every `t ∈ [0, T]`, `x ↦ F t x` is continuous in
`‖x_t - x'_t‖_∞`. -/
def IsContinuousAtFixedTimes (T : ℝ) (F : ℝ → (ℝ → E) → G) : Prop :=
  IsNonAnticipative T F ∧
    ∀ t ∈ Icc 0 T, ∀ x, IsCadlagIcc T x → ∀ ε > 0, ∃ δ > 0,
      ∀ x', IsCadlagIcc T x' →
        supDistIcc T (stopPath t x) (stopPath t x') < δ → ‖F t x - F t x'‖ < ε

theorem isContinuousAtFixedTimes_iff (T : ℝ) (F : ℝ → (ℝ → E) → G) :
    IsContinuousAtFixedTimes T F ↔
      IsNonAnticipative T F ∧
        ∀ t ∈ Icc 0 T, ∀ x, IsCadlagIcc T x → ∀ ε > 0, ∃ δ > 0,
          ∀ x', IsCadlagIcc T x' →
            supDistIcc T (stopPath t x) (stopPath t x') < δ → ‖F t x - F t x'‖ < ε := Iff.rfl

/-- `C_l^{0,0}(Λ_T)`: non-anticipative functionals left-continuous with respect to `d_∞`. -/
def IsLeftStoppedContinuous (T : ℝ) (F : ℝ → (ℝ → E) → G) : Prop :=
  IsNonAnticipative T F ∧
    ∀ t ∈ Icc 0 T, ∀ x, IsCadlagIcc T x → ∀ ε > 0, ∃ δ > 0,
      ∀ t' ∈ Icc 0 T, ∀ x', IsCadlagIcc T x' →
        t' < t → stoppedPathDist T t x t' x' < δ → ‖F t x - F t' x'‖ < ε

theorem isLeftStoppedContinuous_iff (T : ℝ) (F : ℝ → (ℝ → E) → G) :
    IsLeftStoppedContinuous T F ↔
      IsNonAnticipative T F ∧
        ∀ t ∈ Icc 0 T, ∀ x, IsCadlagIcc T x → ∀ ε > 0, ∃ δ > 0,
          ∀ t' ∈ Icc 0 T, ∀ x', IsCadlagIcc T x' →
            t' < t → stoppedPathDist T t x t' x' < δ → ‖F t x - F t' x'‖ < ε := Iff.rfl

theorem IsStoppedContinuous.isContinuousAtFixedTimes {T : ℝ} {F : ℝ → (ℝ → E) → G}
    (hF : IsStoppedContinuous T F) : IsContinuousAtFixedTimes T F := by
  refine ⟨hF.1, fun t ht x hx ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := hF.2 t ht x hx ε hε
  refine ⟨δ, hδ, fun x' hx' hsup ↦ hball t ht x' hx' (by simpa using hsup)⟩

theorem IsStoppedContinuous.isLeftStoppedContinuous {T : ℝ} {F : ℝ → (ℝ → E) → G}
    (hF : IsStoppedContinuous T F) : IsLeftStoppedContinuous T F := by
  refine ⟨hF.1, fun t ht x hx ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := hF.2 t ht x hx ε hε
  exact ⟨δ, hδ, fun t' ht' x' hx' _ hdist ↦ hball t' ht' x' hx' hdist⟩

/-- Boundedness-preserving non-anticipative functionals: bounded on `{x([0, t]) ⊆ K}` for every
compact `K` and horizon `t₀ ∈ [0, T]`. -/
def IsBoundednessPreserving (T : ℝ) (F : ℝ → (ℝ → E) → G) : Prop :=
  IsNonAnticipative T F ∧
    ∀ K : Set E, IsCompact K → ∀ t₀ ∈ Icc 0 T, ∃ C > 0,
      ∀ t ∈ Icc 0 t₀, ∀ x, IsCadlagIcc T x → (∀ s ∈ Icc 0 t, x s ∈ K) → ‖F t x‖ ≤ C

theorem isBoundednessPreserving_iff (T : ℝ) (F : ℝ → (ℝ → E) → G) :
    IsBoundednessPreserving T F ↔
      IsNonAnticipative T F ∧
        ∀ K : Set E, IsCompact K → ∀ t₀ ∈ Icc 0 T, ∃ C > 0,
          ∀ t ∈ Icc 0 t₀, ∀ x, IsCadlagIcc T x → (∀ s ∈ Icc 0 t, x s ∈ K) → ‖F t x‖ ≤ C :=
  Iff.rfl

/-- `K`-Lipschitz with respect to `d_∞`. -/
def IsStoppedLipschitzWith (T K : ℝ) (F : ℝ → (ℝ → E) → G) : Prop :=
  IsNonAnticipative T F ∧ 0 ≤ K ∧
    ∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T, ∀ x x',
      IsCadlagIcc T x → IsCadlagIcc T x' →
        ‖F t x - F t' x'‖ ≤ K * stoppedPathDist T t x t' x'

/-- Global Lipschitz continuity with respect to `d_∞` (`Lip(Λ_T, d_∞)`). -/
def IsStoppedLipschitz (T : ℝ) (F : ℝ → (ℝ → E) → G) : Prop :=
  ∃ K, IsStoppedLipschitzWith T K F

theorem isStoppedLipschitzWith_iff (T K : ℝ) (F : ℝ → (ℝ → E) → G) :
    IsStoppedLipschitzWith T K F ↔
      IsNonAnticipative T F ∧ 0 ≤ K ∧
        ∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T, ∀ x x',
          IsCadlagIcc T x → IsCadlagIcc T x' →
            ‖F t x - F t' x'‖ ≤ K * stoppedPathDist T t x t' x' := Iff.rfl

theorem isStoppedLipschitz_iff (T : ℝ) (F : ℝ → (ℝ → E) → G) :
    IsStoppedLipschitz T F ↔ ∃ K, IsStoppedLipschitzWith T K F := Iff.rfl

/-- `K`-Lipschitz in the path argument at fixed times (`Lip(Λ_T, ‖·‖_∞)`). -/
def IsPathLipschitzWith (T K : ℝ) (F : ℝ → (ℝ → E) → G) : Prop :=
  IsNonAnticipative T F ∧ 0 ≤ K ∧
    ∀ t ∈ Icc 0 T, ∀ x x', IsCadlagIcc T x → IsCadlagIcc T x' →
      ‖F t x - F t x'‖ ≤ K * supDistIcc T (stopPath t x) (stopPath t x')

/-- Uniform Lipschitz continuity in the path argument (`Lip(Λ_T, ‖·‖_∞)`). -/
def IsPathLipschitz (T : ℝ) (F : ℝ → (ℝ → E) → G) : Prop :=
  ∃ K, IsPathLipschitzWith T K F

theorem isPathLipschitzWith_iff (T K : ℝ) (F : ℝ → (ℝ → E) → G) :
    IsPathLipschitzWith T K F ↔
      IsNonAnticipative T F ∧ 0 ≤ K ∧
        ∀ t ∈ Icc 0 T, ∀ x x', IsCadlagIcc T x → IsCadlagIcc T x' →
          ‖F t x - F t x'‖ ≤ K * supDistIcc T (stopPath t x) (stopPath t x') := Iff.rfl

theorem isPathLipschitz_iff (T : ℝ) (F : ℝ → (ℝ → E) → G) :
    IsPathLipschitz T F ↔ ∃ K, IsPathLipschitzWith T K F := Iff.rfl

/-- Horizontal `K`-Lipschitz continuity (`hLip(Λ_T)`). -/
def IsHorizLipschitzWith (T K : ℝ) (F : ℝ → (ℝ → E) → G) : Prop :=
  IsNonAnticipative T F ∧ 0 ≤ K ∧
    ∀ t' t, 0 ≤ t' → t' ≤ t → t ≤ T → ∀ x, IsCadlagIcc T x →
      ‖F t (stopPath t' x) - F t' (stopPath t' x)‖ ≤ K * |t - t'|

/-- Horizontal Lipschitz continuity (`hLip(Λ_T)`). -/
def IsHorizLipschitz (T : ℝ) (F : ℝ → (ℝ → E) → G) : Prop :=
  ∃ K, IsHorizLipschitzWith T K F

theorem isHorizLipschitzWith_iff (T K : ℝ) (F : ℝ → (ℝ → E) → G) :
    IsHorizLipschitzWith T K F ↔
      IsNonAnticipative T F ∧ 0 ≤ K ∧
        ∀ t' t, 0 ≤ t' → t' ≤ t → t ≤ T → ∀ x, IsCadlagIcc T x →
          ‖F t (stopPath t' x) - F t' (stopPath t' x)‖ ≤ K * |t - t'| := Iff.rfl

theorem isHorizLipschitz_iff (T : ℝ) (F : ℝ → (ℝ → E) → G) :
    IsHorizLipschitz T F ↔ ∃ K, IsHorizLipschitzWith T K F := Iff.rfl

theorem IsStoppedLipschitzWith.isPathLipschitzWith {T K : ℝ} {F : ℝ → (ℝ → E) → G}
    (hF : IsStoppedLipschitzWith T K F) : IsPathLipschitzWith T K F := by
  refine ⟨hF.1, hF.2.1, fun t ht x x' hx hx' ↦ ?_⟩
  simpa using hF.2.2 t ht t ht x x' hx hx'

theorem IsStoppedLipschitzWith.isHorizLipschitzWith {T K : ℝ} {F : ℝ → (ℝ → E) → G}
    (hF : IsStoppedLipschitzWith T K F) : IsHorizLipschitzWith T K F := by
  refine ⟨hF.1, hF.2.1, fun t' t ht' ht't htT x hx ↦ ?_⟩
  have h1 : t ∈ Icc 0 T := ⟨ht'.trans ht't, htT⟩
  have h2 : t' ∈ Icc 0 T := ⟨ht', ht't.trans htT⟩
  have hle := hF.2.2 t h1 t' h2 (stopPath t' x) (stopPath t' x) (hx.stopPath t') (hx.stopPath t')
  have hstop : stopPath t (stopPath t' x) = stopPath t' (stopPath t' x) := by
    rw [stopPath_stopPath, stopPath_stopPath, min_eq_right ht't, min_self]
  simpa [stoppedPathDist_def, hstop] using hle

theorem IsPathLipschitzWith.isStoppedLipschitzWith {T K₁ K₂ : ℝ} {F : ℝ → (ℝ → E) → G}
    (hp : IsPathLipschitzWith T K₁ F) (hh : IsHorizLipschitzWith T K₂ F) :
    IsStoppedLipschitzWith T (max K₁ K₂) F := by
  refine ⟨hp.1, le_max_of_le_left hp.2.1, fun t ht t' ht' x x' hx hx' ↦ ?_⟩
  have haux : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, b ≤ a →
      ∀ y z, IsCadlagIcc T y → IsCadlagIcc T z →
        ‖F a y - F b z‖ ≤ max K₁ K₂ * stoppedPathDist T a y b z := by
    intro a ha b hb hba y z hy hz
    have hstop : stopPath a (stopPath b z) = stopPath b z := by
      rw [stopPath_stopPath, min_eq_right hba]
    have h1 : ‖F a y - F a (stopPath b z)‖ ≤ K₁ * supDistIcc T (stopPath a y) (stopPath b z) := by
      simpa only [hstop] using hp.2.2 a ha y (stopPath b z) hy (hz.stopPath b)
    have h2 : ‖F a (stopPath b z) - F b (stopPath b z)‖ ≤ K₂ * |a - b| :=
      hh.2.2 b a hb.1 hba ha.2 z hz
    have h3 : F b (stopPath b z) = F b z := (hp.1.eq_stopPath hb hz).symm
    calc ‖F a y - F b z‖
        ≤ ‖F a y - F a (stopPath b z)‖ + ‖F a (stopPath b z) - F b (stopPath b z)‖ := by
          rw [h3]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ K₁ * supDistIcc T (stopPath a y) (stopPath b z) + K₂ * |a - b| := add_le_add h1 h2
      _ ≤ max K₁ K₂ * supDistIcc T (stopPath a y) (stopPath b z) + max K₁ K₂ * |a - b| :=
          add_le_add
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (supDistIcc_nonneg _ _ _))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
      _ = max K₁ K₂ * stoppedPathDist T a y b z := by
          rw [stoppedPathDist_def, mul_add]
  rcases le_total t' t with ht't | htt'
  · exact haux t ht t' ht' ht't x x' hx hx'
  · rw [norm_sub_rev, stoppedPathDist_comm]
    exact haux t' ht' t ht htt' x' x hx' hx

/-- Equivalence `Lip(Λ_T, d_∞) = Lip(Λ_T, ‖·‖_∞) ∩ hLip(Λ_T)`. -/
theorem isStoppedLipschitz_iff_isPathLipschitz_and_isHorizLipschitz (T : ℝ)
    (F : ℝ → (ℝ → E) → G) :
    IsStoppedLipschitz T F ↔ IsPathLipschitz T F ∧ IsHorizLipschitz T F := by
  constructor
  · rintro ⟨K, hK⟩
    exact ⟨⟨K, hK.isPathLipschitzWith⟩, ⟨K, hK.isHorizLipschitzWith⟩⟩
  · rintro ⟨⟨K₁, h₁⟩, ⟨K₂, h₂⟩⟩
    exact ⟨max K₁ K₂, h₁.isStoppedLipschitzWith h₂⟩

theorem IsStoppedLipschitzWith.isStoppedContinuous {T K : ℝ} {F : ℝ → (ℝ → E) → G}
    (hF : IsStoppedLipschitzWith T K F) : IsStoppedContinuous T F := by
  refine ⟨hF.1, fun t ht x hx ε hε ↦ ?_⟩
  refine ⟨ε / (K + 1), div_pos hε (by linarith [hF.2.1]), fun t' ht' x' hx' hdist ↦ ?_⟩
  have h1 := hF.2.2 t ht t' ht' x x' hx hx'
  have h2 : K * stoppedPathDist T t x t' x' ≤ (K + 1) * stoppedPathDist T t x t' x' := by
    gcongr
    · exact stoppedPathDist_nonneg _ _ _ _ _
    · linarith
  have h3 : (K + 1) * stoppedPathDist T t x t' x' < (K + 1) * (ε / (K + 1)) :=
    mul_lt_mul_of_pos_left hdist (by linarith [hF.2.1])
  rw [mul_div_cancel₀ _ (by linarith [hF.2.1])] at h3
  exact (h1.trans h2).trans_lt h3

theorem IsStoppedLipschitz.isStoppedContinuous {T : ℝ} {F : ℝ → (ℝ → E) → G}
    (hF : IsStoppedLipschitz T F) : IsStoppedContinuous T F :=
  let ⟨_, hK⟩ := hF
  hK.isStoppedContinuous

theorem IsStoppedLipschitzWith.isBoundednessPreserving {T K : ℝ} {F : ℝ → (ℝ → E) → G}
    (hF : IsStoppedLipschitzWith T K F) : IsBoundednessPreserving T F := by
  refine ⟨hF.1, fun K₀ hK₀ t₀ ht₀ ↦ ?_⟩
  rcases K₀.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
  · refine ⟨1, one_pos, fun t ht x _ hmem ↦ ?_⟩
    exact False.elim (hmem 0 ⟨le_rfl, ht.1⟩)
  · obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hK₀.isBounded
    have hR0 : 0 ≤ R := (norm_nonneg e₀).trans (hR e₀ he₀)
    let x₀ : ℝ → E := fun _ ↦ e₀
    have hx₀ : IsCadlagIcc T x₀ := IsCadlagIcc.const T e₀
    have hT : 0 ≤ T := ht₀.1.trans ht₀.2
    have hK0 : 0 ≤ K := hF.2.1
    have ht0 : 0 ≤ t₀ := ht₀.1
    refine ⟨‖F 0 x₀‖ + K * (2 * R + t₀) + 1, by positivity, fun t ht x hx hmem ↦ ?_⟩
    have htT : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans ht₀.2⟩
    have h0T : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT
    have hsup : supDistIcc T (stopPath t x) (stopPath 0 x₀) ≤ 2 * R := by
      refine (supDistIcc_le_iff hT (hx.stopPath t) (hx₀.stopPath 0)).mpr fun u hu ↦ ?_
      have hu_mem : min u t ∈ Icc 0 t := ⟨le_min hu.1 ht.1, min_le_right u t⟩
      have hxu : ‖x (min u t)‖ ≤ R := hR _ (hmem _ hu_mem)
      simp only [stopPath_apply, x₀]
      calc ‖x (min u t) - e₀‖
          ≤ ‖x (min u t)‖ + ‖e₀‖ := norm_sub_le _ _
        _ ≤ R + R := add_le_add hxu (hR e₀ he₀)
        _ = 2 * R := by ring
    have hdist : stoppedPathDist T t x 0 x₀ ≤ 2 * R + t₀ := by
      rw [stoppedPathDist_def, sub_zero, abs_of_nonneg ht.1]
      exact add_le_add hsup ht.2
    have hlip := hF.2.2 t htT 0 h0T x x₀ hx hx₀
    have hle1 : ‖F t x‖ ≤ ‖F 0 x₀‖ + ‖F t x - F 0 x₀‖ := norm_le_insert' _ _
    have hle2 : K * stoppedPathDist T t x 0 x₀ ≤ K * (2 * R + t₀) :=
      mul_le_mul_of_nonneg_left hdist hK0
    linarith

theorem IsStoppedLipschitz.isBoundednessPreserving {T : ℝ} {F : ℝ → (ℝ → E) → G}
    (hF : IsStoppedLipschitz T F) : IsBoundednessPreserving T F :=
  let ⟨_, hK⟩ := hF
  hK.isBoundednessPreserving

end RegularityClasses

/-! ### 2. Dupire Horizontal and Vertical Derivatives -/

section HorizDeriv

variable {E G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Canonical Dupire horizontal derivative
`DF(t, x) = lim_{h ↓ 0} (F(t + h, x_t) - F(t, x_t)) / h`. -/
def horizDeriv (_T : ℝ) (F : ℝ → (ℝ → E) → G) (t : ℝ) (x : ℝ → E) : G :=
  derivWithin (fun u ↦ F u (stopPath t x)) (Ioi t) t

theorem horizDeriv_def (T : ℝ) (F : ℝ → (ℝ → E) → G) (t : ℝ) (x : ℝ → E) :
    horizDeriv T F t x = derivWithin (fun u ↦ F u (stopPath t x)) (Ioi t) t := rfl

section
variable [TopologicalSpace E]

/-- Horizontal right-differentiability of `F` on `[0, T)` with derivative `DF`: `DF` is
non-anticipative on `[0, T]` and for every `t ∈ [0, T)` and càdlàg `x`,
`u ↦ F u (stopPath t x)` has right derivative `DF t x` at `t`. -/
def HasHorizDerivOn (T : ℝ) (F DF : ℝ → (ℝ → E) → G) : Prop :=
  IsNonAnticipative T DF ∧
    ∀ t ∈ Ico 0 T, ∀ x, IsCadlagIcc T x →
      HasDerivWithinAt (fun u ↦ F u (stopPath t x)) (DF t x) (Ioi t) t

theorem hasHorizDerivOn_iff (T : ℝ) (F DF : ℝ → (ℝ → E) → G) :
    HasHorizDerivOn T F DF ↔
      IsNonAnticipative T DF ∧
        ∀ t ∈ Ico 0 T, ∀ x, IsCadlagIcc T x →
          HasDerivWithinAt (fun u ↦ F u (stopPath t x)) (DF t x) (Ioi t) t := Iff.rfl

theorem HasHorizDerivOn.horizDeriv_eq {T : ℝ} {F DF : ℝ → (ℝ → E) → G}
    (h : HasHorizDerivOn T F DF) {t : ℝ} (ht : t ∈ Ico 0 T) {x : ℝ → E}
    (hx : IsCadlagIcc T x) :
    horizDeriv T F t x = DF t x :=
  (h.2 t ht x hx).derivWithin (uniqueDiffWithinAt_Ioi t)

@[simp]
theorem hasHorizDerivOn_const (T : ℝ) (c : G) :
    HasHorizDerivOn T (fun _ _ ↦ c : ℝ → (ℝ → E) → G) (fun _ _ ↦ 0) :=
  ⟨IsNonAnticipative.const T 0, fun t _ _ _ ↦ hasDerivWithinAt_const t (Ioi t) c⟩

end

end HorizDeriv

section DupireDerivatives

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Vertical Fréchet differentiability of `F` at `(t, x)` with derivative `L : E →L[ℝ] G`:
`e ↦ F t (vertPerturb t e x)` has Fréchet derivative `L` at `0`. -/
def HasVertDerivAt (F : ℝ → (ℝ → E) → G) (L : E →L[ℝ] G) (t : ℝ) (x : ℝ → E) : Prop :=
  HasFDerivAt (fun e : E ↦ F t (vertPerturb t e x)) L 0

theorem hasVertDerivAt_iff (F : ℝ → (ℝ → E) → G) (L : E →L[ℝ] G) (t : ℝ) (x : ℝ → E) :
    HasVertDerivAt F L t x ↔ HasFDerivAt (fun e : E ↦ F t (vertPerturb t e x)) L 0 := Iff.rfl

/-- Vertical Fréchet differentiability of `F` on `[0, T]` with derivative `VF`. -/
def HasVertDerivOn (T : ℝ) (F : ℝ → (ℝ → E) → G) (VF : ℝ → (ℝ → E) → E →L[ℝ] G) : Prop :=
  IsNonAnticipative T VF ∧
    ∀ t ∈ Icc 0 T, ∀ x, IsCadlagIcc T x → HasVertDerivAt F (VF t x) t x

theorem hasVertDerivOn_iff (T : ℝ) (F : ℝ → (ℝ → E) → G) (VF : ℝ → (ℝ → E) → E →L[ℝ] G) :
    HasVertDerivOn T F VF ↔
      IsNonAnticipative T VF ∧
        ∀ t ∈ Icc 0 T, ∀ x, IsCadlagIcc T x → HasVertDerivAt F (VF t x) t x := Iff.rfl

/-- Canonical Dupire vertical derivative `∇_x F(t, x) : E →L[ℝ] G`. -/
def vertDeriv (F : ℝ → (ℝ → E) → G) (t : ℝ) (x : ℝ → E) : E →L[ℝ] G :=
  fderiv ℝ (fun e : E ↦ F t (vertPerturb t e x)) 0

theorem vertDeriv_def (F : ℝ → (ℝ → E) → G) (t : ℝ) (x : ℝ → E) :
    vertDeriv F t x = fderiv ℝ (fun e : E ↦ F t (vertPerturb t e x)) 0 := rfl

theorem HasVertDerivAt.vertDeriv_eq {F : ℝ → (ℝ → E) → G} {L : E →L[ℝ] G} {t : ℝ} {x : ℝ → E}
    (h : HasVertDerivAt F L t x) : vertDeriv F t x = L :=
  h.fderiv

theorem HasVertDerivOn.vertDeriv_eq {T : ℝ} {F : ℝ → (ℝ → E) → G}
    {VF : ℝ → (ℝ → E) → E →L[ℝ] G} (h : HasVertDerivOn T F VF)
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : ℝ → E} (hx : IsCadlagIcc T x) :
    vertDeriv F t x = VF t x :=
  (h.2 t ht x hx).vertDeriv_eq

/-- Under `HasVertDerivOn T F VF`, `e ↦ F t (vertPerturb t e x)` is Fréchet differentiable at
every `e₀ : E` with derivative `VF t (vertPerturb t e₀ x)`. -/
theorem HasVertDerivOn.hasFDerivAt_vertPerturb {T : ℝ} {F : ℝ → (ℝ → E) → G}
    {VF : ℝ → (ℝ → E) → E →L[ℝ] G} (h : HasVertDerivOn T F VF)
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : ℝ → E} (hx : IsCadlagIcc T x) (e₀ : E) :
    HasFDerivAt (fun e : E ↦ F t (vertPerturb t e x)) (VF t (vertPerturb t e₀ x)) e₀ := by
  have hv : HasFDerivAt (fun e : E ↦ F t (vertPerturb t e (vertPerturb t e₀ x)))
      (VF t (vertPerturb t e₀ x)) 0 :=
    h.2 t ht (vertPerturb t e₀ x) (hx.vertPerturb t e₀)
  have htr : HasFDerivAt (fun e : E ↦ e - e₀) (ContinuousLinearMap.id ℝ E) e₀ :=
    (hasFDerivAt_id e₀).sub_const e₀
  have hcomp := (by simpa only [sub_self] using hv :
      HasFDerivAt (fun e : E ↦ F t (vertPerturb t e (vertPerturb t e₀ x)))
        (VF t (vertPerturb t e₀ x)) ((fun e : E ↦ e - e₀) e₀)).comp
      e₀ (f := fun e : E ↦ e - e₀) htr
  have heq : ((fun e : E ↦ F t (vertPerturb t e (vertPerturb t e₀ x))) ∘ fun e : E ↦ e - e₀) =
      fun e : E ↦ F t (vertPerturb t e x) := by
    ext e
    change F t (vertPerturb t (e - e₀) (vertPerturb t e₀ x)) = F t (vertPerturb t e x)
    rw [vertPerturb_add, add_sub_cancel]
  simpa only [heq, ContinuousLinearMap.comp_id] using hcomp

/-- A `K`-Lipschitz non-anticipative functional with respect to `d_∞` has vertical derivative
bounded in operator norm by `K`. -/
theorem IsStoppedLipschitzWith.norm_vertDeriv_le {T K : ℝ} {F : ℝ → (ℝ → E) → G}
    (hF : IsStoppedLipschitzWith T K F) {L : E →L[ℝ] G} {t : ℝ} (ht : t ∈ Icc 0 T)
    {x : ℝ → E} (hx : IsCadlagIcc T x) (hL : HasVertDerivAt F L t x) :
    ‖L‖ ≤ K := by
  refine L.opNorm_le_bound hF.2.1 fun v ↦ ?_
  have hline : HasDerivAt (fun r : ℝ ↦ r • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hLf : HasFDerivAt (fun e : E ↦ F t (vertPerturb t e x)) L 0 := hL
  have hd : HasDerivAt (fun r : ℝ ↦ F t (vertPerturb t (r • v) x)) (L v) 0 :=
    hLf.comp_hasDerivAt_of_eq 0 hline (zero_smul ℝ v).symm
  have hsl : Tendsto (slope (fun r : ℝ ↦ F t (vertPerturb t (r • v) x)) 0) (𝓝[>] 0) (𝓝 (L v)) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono 0 (fun _ h ↦ ne_of_gt h))
  have hle : ∀ r ∈ Ioi (0 : ℝ), ‖slope (fun r : ℝ ↦ F t (vertPerturb t (r • v) x)) 0 r‖ ≤
      K * ‖v‖ := by
    intro r hr
    have hr0 : 0 < r := hr
    rw [slope_def_module, zero_smul, vertPerturb_zero, ← hF.1.eq_stopPath ht hx, sub_zero,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le)]
    have hlip := hF.2.2 t ht t ht (vertPerturb t (r • v) x) x (hx.vertPerturb t (r • v)) hx
    have hdist : stoppedPathDist T t (vertPerturb t (r • v) x) t x ≤ r * ‖v‖ := by
      have := stoppedPathDist_vertPerturb_le (ht.1.trans ht.2) t (r • v) hx
      rwa [norm_smul, Real.norm_of_nonneg hr0.le] at this
    calc r⁻¹ * ‖F t (vertPerturb t (r • v) x) - F t x‖
        ≤ r⁻¹ * (K * stoppedPathDist T t (vertPerturb t (r • v) x) t x) := by
          gcongr
      _ ≤ r⁻¹ * (K * (r * ‖v‖)) := by
          gcongr; exact hF.2.1
      _ = K * ‖v‖ := by field_simp [hr0.ne']
  exact le_of_tendsto hsl.norm (eventually_nhdsWithin_of_forall hle)

omit [NormedSpace ℝ E] in
/-- A `K`-Lipschitz non-anticipative functional with respect to `d_∞` has horizontal derivative
bounded in norm by `K` at every `t ∈ [0, T)`. -/
theorem IsStoppedLipschitzWith.norm_horizDeriv_le_of_lt {T K : ℝ} {F DF : ℝ → (ℝ → E) → G}
    (hF : IsStoppedLipschitzWith T K F) (hDF : HasHorizDerivOn T F DF)
    {t : ℝ} (ht : t ∈ Ico 0 T) {x : ℝ → E} (hx : IsCadlagIcc T x) :
    ‖DF t x‖ ≤ K := by
  have hd := hDF.2 t ht x hx
  have hsl : Tendsto (slope (fun u ↦ F u (stopPath t x)) t) (𝓝[>] t) (𝓝 (DF t x)) := by
    simpa [sdiff_singleton_eq_self (notMem_Ioi.mpr le_rfl)] using
      hasDerivWithinAt_iff_tendsto_slope.mp hd
  have hmem : Ioo t T ∈ 𝓝[>] t := Ioo_mem_nhdsGT ht.2
  have hle : ∀ᶠ u in 𝓝[>] t, ‖slope (fun u ↦ F u (stopPath t x)) t u‖ ≤ K := by
    filter_upwards [hmem] with u hu
    have htu : t < u := hu.1
    have huT : u ∈ Icc 0 T := ⟨ht.1.trans htu.le, hu.2.le⟩
    have htT : t ∈ Icc 0 T := ⟨ht.1, ht.2.le⟩
    rw [slope_def_module, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sub_pos.mpr htu).le)]
    have hstop : stopPath u (stopPath t x) = stopPath t (stopPath t x) := by
      rw [stopPath_stopPath, stopPath_stopPath, min_eq_right htu.le, min_self]
    have hdist : stoppedPathDist T u (stopPath t x) t (stopPath t x) = u - t := by
      rw [stoppedPathDist_def, hstop, supDistIcc_self, zero_add, abs_of_pos (sub_pos.mpr htu)]
    have hlip := hF.2.2 u huT t htT (stopPath t x) (stopPath t x) (hx.stopPath t) (hx.stopPath t)
    rw [hdist] at hlip
    calc (u - t)⁻¹ * ‖F u (stopPath t x) - F t (stopPath t x)‖
        ≤ (u - t)⁻¹ * (K * (u - t)) := by gcongr
      _ = K := by field_simp [(sub_pos.mpr htu).ne']
  exact le_of_tendsto hsl.norm hle

omit [NormedSpace ℝ E] in
/-- If `0 < T` and `DF` is left-continuous in `d_∞`, then a `K`-Lipschitz functional in `d_∞`
satisfies `‖DF t x‖ ≤ K` for all `t ∈ [0, T]` where `t < T` or `x` is left-continuous at `T`. -/
theorem IsStoppedLipschitzWith.norm_horizDeriv_le {T K : ℝ} (hT : 0 < T)
    {F DF : ℝ → (ℝ → E) → G} (hF : IsStoppedLipschitzWith T K F) (hDF : HasHorizDerivOn T F DF)
    (hDFc : IsLeftStoppedContinuous T DF) {t : ℝ} (ht : t ∈ Icc 0 T) {x : ℝ → E}
    (hx : IsCadlagIcc T x) (hxc : t < T ∨ ContinuousWithinAt x (Iic T) T) :
    ‖DF t x‖ ≤ K := by
  rcases eq_or_lt_of_le ht.2 with rfl | htT
  · have hxT : ContinuousWithinAt x (Iic t) t := hxc.resolve_left (lt_irrefl t)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hball⟩ := hDFc.2 t ht x hx ε hε
    obtain ⟨δ₁, hδ₁, hcont⟩ := Metric.continuousWithinAt_iff.mp hxT (δ / 4) (by positivity)
    let t' : ℝ := max 0 (t - min (δ / 4) (δ₁ / 2))
    have ht'_lt : t' < t := by
      simp only [t']
      exact max_lt hT (sub_lt_self t (lt_min (by positivity) (by positivity)))
    have ht'_mem : t' ∈ Ico 0 t := ⟨le_max_left _ _, ht'_lt⟩
    have hdiff_t : t - t' ≤ min (δ / 4) (δ₁ / 2) := by
      simp only [t']; linarith [le_max_right (0 : ℝ) (t - min (δ / 4) (δ₁ / 2))]
    have hxt' : ‖x t' - x t‖ < δ / 4 := by
      have h1 : t' ∈ Iic t := ht'_lt.le
      have h2 : dist t' t < δ₁ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht'_lt), neg_sub]
        exact hdiff_t.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₁))
      simpa [dist_eq_norm] using hcont h1 h2
    have hsup : supDistIcc t (stopPath t x) (stopPath t' x) ≤ δ / 2 := by
      refine (supDistIcc_le_iff hT.le (hx.stopPath t) (hx.stopPath t')).mpr fun u hu ↦ ?_
      rcases le_or_gt u t' with hut' | ht'u
      · rw [stopPath_eq_of_ge (hut'.trans ht'_lt.le), stopPath_eq_of_ge hut', sub_self, norm_zero]
        exact div_nonneg hδ.le (by norm_num)
      · have hxu : ‖x u - x t‖ < δ / 4 := by
          have h2 : dist u t < δ₁ := by
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu.2), neg_sub]
            have : t - u < t - t' := sub_lt_sub_left ht'u t
            exact this.trans_le (hdiff_t.trans ((min_le_right _ _).trans (half_le_self hδ₁.le)))
          simpa [dist_eq_norm] using hcont hu.2 h2
        rw [stopPath_eq_of_ge hu.2, stopPath_eq_of_le ht'u.le]
        calc ‖x u - x t'‖
            ≤ ‖x u - x t‖ + ‖x t - x t'‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ δ / 4 + δ / 4 := by rw [norm_sub_rev (x t)]; linarith
          _ = δ / 2 := by ring
    have hdist : stoppedPathDist t t x t' x < δ := by
      rw [stoppedPathDist_def, abs_of_pos (sub_pos.mpr ht'_lt)]
      have hdt : t - t' ≤ δ / 4 := hdiff_t.trans (min_le_left _ _)
      linarith
    have hDF_near : ‖DF t x - DF t' x‖ < ε :=
      hball t' ⟨ht'_mem.1, ht'_lt.le⟩ x hx ht'_lt hdist
    have hDF_t' : ‖DF t' x‖ ≤ K := hF.norm_horizDeriv_le_of_lt hDF ht'_mem hx
    calc ‖DF t x‖
        ≤ ‖DF t' x‖ + ‖DF t x - DF t' x‖ := norm_le_insert' _ _
      _ ≤ K + ε := add_le_add hDF_t' hDF_near.le
  · exact hF.norm_horizDeriv_le_of_lt hDF ⟨ht.1, htT⟩ hx

/-- Schwarz symmetry of the second vertical Dupire derivative `∇_x^2 F(t, x)[u, v]`. -/
theorem isSymm_second_vertDeriv {T : ℝ} {F : ℝ → (ℝ → E) → G}
    {VF : ℝ → (ℝ → E) → E →L[ℝ] G} {V2F : ℝ → (ℝ → E) → E →L[ℝ] E →L[ℝ] G}
    (h1 : HasVertDerivOn T F VF) (h2 : HasVertDerivOn T VF V2F)
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : ℝ → E} (hx : IsCadlagIcc T x) (u v : E) :
    V2F t x u v = V2F t x v u := by
  have hf : ∀ e : E, HasFDerivAt (fun z : E ↦ F t (vertPerturb t z x))
      (VF t (vertPerturb t e x)) e :=
    fun e ↦ h1.hasFDerivAt_vertPerturb ht hx e
  have hf' : HasFDerivAt (fun e : E ↦ VF t (vertPerturb t e x)) (V2F t x) 0 :=
    h2.2 t ht x hx
  exact second_derivative_symmetric hf hf' u v

/-- `C_b^{0,1}(Λ_T)`: continuous in `d_∞`, once vertically differentiable with left-continuous
vertical derivative, and both `F` and `∇_x F` boundedness-preserving. -/
def IsDupireC01 (T : ℝ) (F : ℝ → (ℝ → E) → G) (VF : ℝ → (ℝ → E) → E →L[ℝ] G) : Prop :=
  IsStoppedContinuous T F ∧ HasVertDerivOn T F VF ∧ IsLeftStoppedContinuous T VF ∧
    IsBoundednessPreserving T F ∧ IsBoundednessPreserving T VF

theorem isDupireC01_iff (T : ℝ) (F : ℝ → (ℝ → E) → G) (VF : ℝ → (ℝ → E) → E →L[ℝ] G) :
    IsDupireC01 T F VF ↔
      IsStoppedContinuous T F ∧ HasVertDerivOn T F VF ∧ IsLeftStoppedContinuous T VF ∧
        IsBoundednessPreserving T F ∧ IsBoundednessPreserving T VF := Iff.rfl

/-- `C_b^{1,1}(Λ_T)`: horizontally differentiable with `DF` continuous at fixed times,
left-continuous `F`, vertically differentiable with left-continuous `VF`, and `DF, VF`
boundedness-preserving. -/
def IsDupireC11 (T : ℝ) (F DF : ℝ → (ℝ → E) → G) (VF : ℝ → (ℝ → E) → E →L[ℝ] G) : Prop :=
  IsNonAnticipative T F ∧ HasHorizDerivOn T F DF ∧ IsContinuousAtFixedTimes T DF ∧
    IsLeftStoppedContinuous T F ∧ HasVertDerivOn T F VF ∧ IsLeftStoppedContinuous T VF ∧
    IsBoundednessPreserving T DF ∧ IsBoundednessPreserving T VF

theorem isDupireC11_iff (T : ℝ) (F DF : ℝ → (ℝ → E) → G) (VF : ℝ → (ℝ → E) → E →L[ℝ] G) :
    IsDupireC11 T F DF VF ↔
      IsNonAnticipative T F ∧ HasHorizDerivOn T F DF ∧ IsContinuousAtFixedTimes T DF ∧
        IsLeftStoppedContinuous T F ∧ HasVertDerivOn T F VF ∧ IsLeftStoppedContinuous T VF ∧
        IsBoundednessPreserving T DF ∧ IsBoundednessPreserving T VF := Iff.rfl

/-- `C_b^{1,2}(Λ_T)`: `C_b^{1,1}(Λ_T)` together with a second vertical derivative `V2F` that is
left-continuous in `d_∞` and boundedness-preserving. -/
def IsDupireC12 (T : ℝ) (F DF : ℝ → (ℝ → E) → G) (VF : ℝ → (ℝ → E) → E →L[ℝ] G)
    (V2F : ℝ → (ℝ → E) → E →L[ℝ] E →L[ℝ] G) : Prop :=
  IsDupireC11 T F DF VF ∧ HasVertDerivOn T VF V2F ∧ IsLeftStoppedContinuous T V2F ∧
    IsBoundednessPreserving T V2F

theorem isDupireC12_iff (T : ℝ) (F DF : ℝ → (ℝ → E) → G) (VF : ℝ → (ℝ → E) → E →L[ℝ] G)
    (V2F : ℝ → (ℝ → E) → E →L[ℝ] E →L[ℝ] G) :
    IsDupireC12 T F DF VF V2F ↔
      IsDupireC11 T F DF VF ∧ HasVertDerivOn T VF V2F ∧ IsLeftStoppedContinuous T V2F ∧
        IsBoundednessPreserving T V2F := Iff.rfl

theorem IsDupireC12.isDupireC11 {T : ℝ} {F DF : ℝ → (ℝ → E) → G}
    {VF : ℝ → (ℝ → E) → E →L[ℝ] G} {V2F : ℝ → (ℝ → E) → E →L[ℝ] E →L[ℝ] G}
    (h : IsDupireC12 T F DF VF V2F) : IsDupireC11 T F DF VF := h.1

theorem IsDupireC12.isSymm_second_vertDeriv {T : ℝ} {F DF : ℝ → (ℝ → E) → G}
    {VF : ℝ → (ℝ → E) → E →L[ℝ] G} {V2F : ℝ → (ℝ → E) → E →L[ℝ] E →L[ℝ] G}
    (h : IsDupireC12 T F DF VF V2F) {t : ℝ} (ht : t ∈ Icc 0 T) {x : ℝ → E}
    (hx : IsCadlagIcc T x) (u v : E) :
    V2F t x u v = V2F t x v u :=
  ProbabilityTheory.isSymm_second_vertDeriv h.1.2.2.2.2.1 h.2.1 ht hx u v

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp]
theorem horizDeriv_const (T : ℝ) (c : G) (t : ℝ) (x : ℝ → E) :
    horizDeriv T (fun _ _ ↦ c : ℝ → (ℝ → E) → G) t x = 0 := by
  simp [horizDeriv]

@[simp]
theorem vertDeriv_const (c : G) (t : ℝ) (x : ℝ → E) :
    vertDeriv (fun _ _ ↦ c : ℝ → (ℝ → E) → G) t x = 0 := by
  simp [vertDeriv]

omit [NormedSpace ℝ E] [NormedSpace ℝ G] in
@[simp]
theorem isStoppedContinuous_const (T : ℝ) (c : G) :
    IsStoppedContinuous T (fun _ _ ↦ c : ℝ → (ℝ → E) → G) :=
  ⟨IsNonAnticipative.const T c, fun _ _ _ _ ε hε ↦ ⟨1, one_pos, fun _ _ _ _ _ ↦ by simpa⟩⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ G] in
@[simp]
theorem isLeftStoppedContinuous_const (T : ℝ) (c : G) :
    IsLeftStoppedContinuous T (fun _ _ ↦ c : ℝ → (ℝ → E) → G) :=
  (isStoppedContinuous_const T c).isLeftStoppedContinuous

omit [NormedSpace ℝ E] [NormedSpace ℝ G] in
@[simp]
theorem isContinuousAtFixedTimes_const (T : ℝ) (c : G) :
    IsContinuousAtFixedTimes T (fun _ _ ↦ c : ℝ → (ℝ → E) → G) :=
  (isStoppedContinuous_const T c).isContinuousAtFixedTimes

omit [NormedSpace ℝ E] [NormedSpace ℝ G] in
@[simp]
theorem isStoppedLipschitzWith_const (T : ℝ) (c : G) :
    IsStoppedLipschitzWith T 0 (fun _ _ ↦ c : ℝ → (ℝ → E) → G) :=
  ⟨IsNonAnticipative.const T c, le_rfl, fun _ _ _ _ _ _ _ _ ↦ by simp⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ G] in
@[simp]
theorem isBoundednessPreserving_const (T : ℝ) (c : G) :
    IsBoundednessPreserving T (fun _ _ ↦ c : ℝ → (ℝ → E) → G) :=
  (isStoppedLipschitzWith_const T c).isBoundednessPreserving

@[simp]
theorem hasVertDerivOn_const (T : ℝ) (c : G) :
    HasVertDerivOn T (fun _ _ ↦ c : ℝ → (ℝ → E) → G) (fun _ _ ↦ 0) :=
  ⟨IsNonAnticipative.const T 0, fun _ _ _ _ ↦ hasFDerivAt_const c 0⟩

@[simp]
theorem isDupireC01_const (T : ℝ) (c : G) :
    IsDupireC01 T (fun _ _ ↦ c : ℝ → (ℝ → E) → G) (fun _ _ ↦ 0) :=
  ⟨isStoppedContinuous_const T c, hasVertDerivOn_const T c, isLeftStoppedContinuous_const T 0,
    isBoundednessPreserving_const T c, isBoundednessPreserving_const T 0⟩

@[simp]
theorem isDupireC11_const (T : ℝ) (c : G) :
    IsDupireC11 T (fun _ _ ↦ c : ℝ → (ℝ → E) → G) (fun _ _ ↦ 0) (fun _ _ ↦ 0) :=
  ⟨IsNonAnticipative.const T c, hasHorizDerivOn_const T c, isContinuousAtFixedTimes_const T 0,
    isLeftStoppedContinuous_const T c, hasVertDerivOn_const T c, isLeftStoppedContinuous_const T 0,
    isBoundednessPreserving_const T 0, isBoundednessPreserving_const T 0⟩

@[simp]
theorem isDupireC12_const (T : ℝ) (c : G) :
    IsDupireC12 T (fun _ _ ↦ c : ℝ → (ℝ → E) → G) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) :=
  ⟨isDupireC11_const T c, hasVertDerivOn_const T 0, isLeftStoppedContinuous_const T 0,
    isBoundednessPreserving_const T 0⟩

end DupireDerivatives

end ProbabilityTheory
