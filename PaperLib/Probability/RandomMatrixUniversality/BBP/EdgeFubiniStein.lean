module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.EdgeCumulantExpansion
public import PaperLib.Probability.RandomMatrixUniversality.BBP.EdgeCutoffSqueeze
public import PaperLib.Probability.RandomMatrixUniversality.BBP.WishartGaussian

import PaperLib.Probability.RandomMatrixUniversality.BBP.CovarianceBootstrapStep
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

/-!
# Entry Independence, Local-Law Stability, and Fubini Two-Scale Stein Lifts

This module provides the probability-theoretic building blocks for the Green-function comparison
and first-order Stein cancellation at the Marchenko--Pastur upper edge:

* Single-entry matrix decompositions (`Matrix.zeroEntry`, `Matrix.zeroEntryRe`,
  `Matrix.zeroEntryIm`) and entry/component independence transfer lemmas.
* Woodbury stability of the simultaneous local-law event `Matrix.ResolventLocalGood` and the
  uniform upper-half-plane invertibility bound `‖(1 + γ m(w))⁻¹‖ ≤ 1 + √γ`.
* Fubini two-scale lifts of `abs_integral_mul_sub_firstOrder_twoScale_le` and
  `abs_integral_trig_mul_sub_cumulant_twoScale_le` to independent pairs `R ⊥ S` and `R ⊥ (U, V)`.
-/

public section

noncomputable section

open Complex Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped ComplexConjugate ENNReal Matrix NNReal

namespace Matrix

/-! ### Single-entry matrix decompositions -/

section EntryDecomposition

variable {p n : ℕ}

/-- Matrix `M` with entry `(j₀, μ₀)` zeroed out. -/
def zeroEntry (M : Matrix (Fin p) (Fin n) ℂ) (j₀ : Fin p) (μ₀ : Fin n) :
    Matrix (Fin p) (Fin n) ℂ :=
  fun j μ ↦ if j = j₀ ∧ μ = μ₀ then 0 else M j μ

/-- Definitional expansion of `Matrix.zeroEntry`. -/
theorem zeroEntry_def (M : Matrix (Fin p) (Fin n) ℂ) (j₀ : Fin p) (μ₀ : Fin n) :
    zeroEntry M j₀ μ₀ = fun j μ ↦ if j = j₀ ∧ μ = μ₀ then 0 else M j μ := (rfl)

/-- Matrix `M` with the real part of entry `(j₀, μ₀)` zeroed out. -/
def zeroEntryRe (M : Matrix (Fin p) (Fin n) ℂ) (j₀ : Fin p) (μ₀ : Fin n) :
    Matrix (Fin p) (Fin n) ℂ :=
  fun j μ ↦ if j = j₀ ∧ μ = μ₀ then ((M j₀ μ₀).im : ℂ) * I else M j μ

/-- Definitional expansion of `Matrix.zeroEntryRe`. -/
theorem zeroEntryRe_def (M : Matrix (Fin p) (Fin n) ℂ) (j₀ : Fin p) (μ₀ : Fin n) :
    zeroEntryRe M j₀ μ₀ =
      fun j μ ↦ if j = j₀ ∧ μ = μ₀ then ((M j₀ μ₀).im : ℂ) * I else M j μ := (rfl)

/-- Matrix `M` with the imaginary part of entry `(j₀, μ₀)` zeroed out. -/
def zeroEntryIm (M : Matrix (Fin p) (Fin n) ℂ) (j₀ : Fin p) (μ₀ : Fin n) :
    Matrix (Fin p) (Fin n) ℂ :=
  fun j μ ↦ if j = j₀ ∧ μ = μ₀ then ((M j₀ μ₀).re : ℂ) else M j μ

/-- Definitional expansion of `Matrix.zeroEntryIm`. -/
theorem zeroEntryIm_def (M : Matrix (Fin p) (Fin n) ℂ) (j₀ : Fin p) (μ₀ : Fin n) :
    zeroEntryIm M j₀ μ₀ =
      fun j μ ↦ if j = j₀ ∧ μ = μ₀ then ((M j₀ μ₀).re : ℂ) else M j μ := (rfl)

/-- `zeroEntryRe` agrees with `zeroEntry` when `(M j₀ μ₀).im = 0`. -/
theorem zeroEntryRe_eq_zeroEntry_of_im_eq_zero (M : Matrix (Fin p) (Fin n) ℂ)
    (j₀ : Fin p) (μ₀ : Fin n) (him : (M j₀ μ₀).im = 0) :
    zeroEntryRe M j₀ μ₀ = zeroEntry M j₀ μ₀ := by
  ext j μ
  simp only [zeroEntryRe_def, zeroEntry_def, him, Complex.ofReal_zero, zero_mul]

/-- Reconstructing `M` from `zeroEntryRe M j₀ μ₀` and `(M j₀ μ₀).re` via `singleEntryUpdate`. -/
@[simp]
theorem singleEntryUpdate_zeroEntryRe (M : Matrix (Fin p) (Fin n) ℂ)
    (j₀ : Fin p) (μ₀ : Fin n) :
    singleEntryUpdate (zeroEntryRe M j₀ μ₀) j₀ μ₀ 1 (M j₀ μ₀).re = M := by
  ext j μ
  rw [singleEntryUpdate_def, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.single_apply, zeroEntryRe_def]
  simp only [smul_eq_mul, one_mul]
  by_cases h : j = j₀ ∧ μ = μ₀
  · rcases h with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, mul_one]
    linear_combination Complex.re_add_im (M j μ)
  · have h' : ¬(j₀ = j ∧ μ₀ = μ) := fun ⟨h1, h2⟩ ↦ h ⟨h1.symm, h2.symm⟩
    simp [h, h']

/-- Reconstructing `M` from `zeroEntryIm M j₀ μ₀` and `(M j₀ μ₀).im` via `singleEntryUpdate`. -/
@[simp]
theorem singleEntryUpdate_zeroEntryIm (M : Matrix (Fin p) (Fin n) ℂ)
    (j₀ : Fin p) (μ₀ : Fin n) :
    singleEntryUpdate (zeroEntryIm M j₀ μ₀) j₀ μ₀ I (M j₀ μ₀).im = M := by
  ext j μ
  rw [singleEntryUpdate_def, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.single_apply, zeroEntryIm_def]
  simp only [smul_eq_mul]
  by_cases h : j = j₀ ∧ μ = μ₀
  · rcases h with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, mul_one]
    exact Complex.re_add_im (M j μ)
  · have h' : ¬(j₀ = j ∧ μ₀ = μ) := fun ⟨h1, h2⟩ ↦ h ⟨h1.symm, h2.symm⟩
    simp [h, h']

/-- Reversing `zeroEntryRe` as a `singleEntryUpdate` shift by `-(M j₀ μ₀).re`. -/
theorem zeroEntryRe_eq_singleEntryUpdate_neg (M : Matrix (Fin p) (Fin n) ℂ)
    (j₀ : Fin p) (μ₀ : Fin n) :
    zeroEntryRe M j₀ μ₀ = singleEntryUpdate M j₀ μ₀ 1 (-(M j₀ μ₀).re) := by
  conv_lhs => rw [← singleEntryUpdate_zero (zeroEntryRe M j₀ μ₀) j₀ μ₀ 1]
  conv_rhs => rw [← singleEntryUpdate_zeroEntryRe M j₀ μ₀, singleEntryUpdate_add]
  simp

/-- Reversing `zeroEntryIm` as a `singleEntryUpdate` shift by `-(M j₀ μ₀).im`. -/
theorem zeroEntryIm_eq_singleEntryUpdate_neg (M : Matrix (Fin p) (Fin n) ℂ)
    (j₀ : Fin p) (μ₀ : Fin n) :
    zeroEntryIm M j₀ μ₀ = singleEntryUpdate M j₀ μ₀ I (-(M j₀ μ₀).im) := by
  conv_lhs => rw [← singleEntryUpdate_zero (zeroEntryIm M j₀ μ₀) j₀ μ₀ I]
  conv_rhs => rw [← singleEntryUpdate_zeroEntryIm M j₀ μ₀, singleEntryUpdate_add]
  simp

end EntryDecomposition

/-! ### Simultaneous local-law event and Woodbury shift stability -/

section ResolventGoodEvent

variable {p n : ℕ}

/-- Simultaneous entrywise local-law event at two spectral parameters `w₁, w₂` with diagonal
targets `(m₁, m₁c)` and `(m₂, m₂c)` and error scale `Ψ`. -/
def ResolventLocalGood (M : Matrix (Fin p) (Fin n) ℂ) (w₁ w₂ m₁ m₂ m₁c m₂c : ℂ) (Ψ : ℝ) :
    Prop :=
  (∀ i : Fin p,
      ‖linearizedResolvent M w₁ (Sum.inl i) (Sum.inl i) - m₁‖ ≤ Ψ ∧
      ‖linearizedResolvent M w₂ (Sum.inl i) (Sum.inl i) - m₂‖ ≤ Ψ) ∧
  (∀ μ : Fin n,
      ‖linearizedResolvent M w₁ (Sum.inr μ) (Sum.inr μ) - m₁c‖ ≤ Ψ ∧
      ‖linearizedResolvent M w₂ (Sum.inr μ) (Sum.inr μ) - m₂c‖ ≤ Ψ) ∧
  (∀ a b : Fin p ⊕ Fin n, a ≠ b →
      ‖linearizedResolvent M w₁ a b‖ ≤ Ψ ∧ ‖linearizedResolvent M w₂ a b‖ ≤ Ψ)

/-- Definitional expansion of `Matrix.ResolventLocalGood`. -/
theorem resolventLocalGood_def (M : Matrix (Fin p) (Fin n) ℂ) (w₁ w₂ m₁ m₂ m₁c m₂c : ℂ) (Ψ : ℝ) :
    ResolventLocalGood M w₁ w₂ m₁ m₂ m₁c m₂c Ψ ↔
      (∀ i : Fin p,
          ‖linearizedResolvent M w₁ (Sum.inl i) (Sum.inl i) - m₁‖ ≤ Ψ ∧
          ‖linearizedResolvent M w₂ (Sum.inl i) (Sum.inl i) - m₂‖ ≤ Ψ) ∧
      (∀ μ : Fin n,
          ‖linearizedResolvent M w₁ (Sum.inr μ) (Sum.inr μ) - m₁c‖ ≤ Ψ ∧
          ‖linearizedResolvent M w₂ (Sum.inr μ) (Sum.inr μ) - m₂c‖ ≤ Ψ) ∧
      (∀ a b : Fin p ⊕ Fin n, a ≠ b →
          ‖linearizedResolvent M w₁ a b‖ ≤ Ψ ∧ ‖linearizedResolvent M w₂ a b‖ ≤ Ψ) :=
  Iff.rfl

/-- Entrywise continuity of `M ↦ linearizedResolvent M w a b` on `Matrix (Fin p) (Fin n) ℂ`. -/
theorem continuous_linearizedResolvent_matrix {w : ℂ} (hw : w.im ≠ 0) (a b : Fin p ⊕ Fin n) :
    Continuous fun M : Matrix (Fin p) (Fin n) ℂ ↦ linearizedResolvent M w a b := by
  have hrew : (fun M : Matrix (Fin p) (Fin n) ℂ ↦ linearizedResolvent M w a b) =
      fun M : Fin p → Fin n → ℂ ↦ linearizedResolvent (zeroRows (Matrix.of M) ∅) w a b := by
    ext M; rw [zeroRows_empty]; rfl
  rw [hrew]
  exact ProbabilityTheory.continuous_linearizedResolvent_entry hw ∅ a b

/-- Measurability of the simultaneous local-law event `{M | ResolventLocalGood M ...}`. -/
theorem measurableSet_resolventLocalGood {w₁ w₂ : ℂ} (hw₁ : w₁.im ≠ 0) (hw₂ : w₂.im ≠ 0)
    (m₁ m₂ m₁c m₂c : ℂ) (Ψ : ℝ) :
    MeasurableSet {M : Matrix (Fin p) (Fin n) ℂ |
      ResolventLocalGood M w₁ w₂ m₁ m₂ m₁c m₂c Ψ} := by
  have h1 : MeasurableSet {M : Matrix (Fin p) (Fin n) ℂ | ∀ i : Fin p,
      ‖linearizedResolvent M w₁ (Sum.inl i) (Sum.inl i) - m₁‖ ≤ Ψ ∧
      ‖linearizedResolvent M w₂ (Sum.inl i) (Sum.inl i) - m₂‖ ≤ Ψ} := by
    have heq : {M : Matrix (Fin p) (Fin n) ℂ | ∀ i : Fin p,
        ‖linearizedResolvent M w₁ (Sum.inl i) (Sum.inl i) - m₁‖ ≤ Ψ ∧
        ‖linearizedResolvent M w₂ (Sum.inl i) (Sum.inl i) - m₂‖ ≤ Ψ} =
        ⋂ i : Fin p,
          ({M | ‖linearizedResolvent M w₁ (Sum.inl i) (Sum.inl i) - m₁‖ ≤ Ψ} ∩
           {M | ‖linearizedResolvent M w₂ (Sum.inl i) (Sum.inl i) - m₂‖ ≤ Ψ}) := by
      ext M; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      (isClosed_le ((continuous_linearizedResolvent_matrix hw₁ _ _).sub continuous_const).norm
        continuous_const).measurableSet.inter
      (isClosed_le ((continuous_linearizedResolvent_matrix hw₂ _ _).sub continuous_const).norm
        continuous_const).measurableSet
  have h2 : MeasurableSet {M : Matrix (Fin p) (Fin n) ℂ | ∀ μ : Fin n,
      ‖linearizedResolvent M w₁ (Sum.inr μ) (Sum.inr μ) - m₁c‖ ≤ Ψ ∧
      ‖linearizedResolvent M w₂ (Sum.inr μ) (Sum.inr μ) - m₂c‖ ≤ Ψ} := by
    have heq : {M : Matrix (Fin p) (Fin n) ℂ | ∀ μ : Fin n,
        ‖linearizedResolvent M w₁ (Sum.inr μ) (Sum.inr μ) - m₁c‖ ≤ Ψ ∧
        ‖linearizedResolvent M w₂ (Sum.inr μ) (Sum.inr μ) - m₂c‖ ≤ Ψ} =
        ⋂ μ : Fin n,
          ({M | ‖linearizedResolvent M w₁ (Sum.inr μ) (Sum.inr μ) - m₁c‖ ≤ Ψ} ∩
           {M | ‖linearizedResolvent M w₂ (Sum.inr μ) (Sum.inr μ) - m₂c‖ ≤ Ψ}) := by
      ext M; simp
    rw [heq]
    exact MeasurableSet.iInter fun μ ↦
      (isClosed_le ((continuous_linearizedResolvent_matrix hw₁ _ _).sub continuous_const).norm
        continuous_const).measurableSet.inter
      (isClosed_le ((continuous_linearizedResolvent_matrix hw₂ _ _).sub continuous_const).norm
        continuous_const).measurableSet
  have h3 : MeasurableSet {M : Matrix (Fin p) (Fin n) ℂ | ∀ a b : Fin p ⊕ Fin n, a ≠ b →
      ‖linearizedResolvent M w₁ a b‖ ≤ Ψ ∧ ‖linearizedResolvent M w₂ a b‖ ≤ Ψ} := by
    have heq : {M : Matrix (Fin p) (Fin n) ℂ | ∀ a b : Fin p ⊕ Fin n, a ≠ b →
        ‖linearizedResolvent M w₁ a b‖ ≤ Ψ ∧ ‖linearizedResolvent M w₂ a b‖ ≤ Ψ} =
        ⋂ a : Fin p ⊕ Fin n, ⋂ b : Fin p ⊕ Fin n, ⋂ (_ : a ≠ b),
          ({M | ‖linearizedResolvent M w₁ a b‖ ≤ Ψ} ∩
           {M | ‖linearizedResolvent M w₂ a b‖ ≤ Ψ}) := by
      ext M; simp
    rw [heq]
    exact MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦
      MeasurableSet.iInter fun _ ↦
        (isClosed_le (continuous_linearizedResolvent_matrix hw₁ a b).norm
          continuous_const).measurableSet.inter
        (isClosed_le (continuous_linearizedResolvent_matrix hw₂ a b).norm
          continuous_const).measurableSet
  exact h1.inter (h2.inter h3)

/-- Entry norm bound `‖G(M, w_k)_{a b}‖ ≤ 2 C₀` on `ResolventLocalGood M ... Ψ` when
`‖m_k‖, ‖m_kc‖ ≤ C₀` and `Ψ ≤ C₀`. -/
theorem norm_linearizedResolvent_le_of_resolventLocalGood {M : Matrix (Fin p) (Fin n) ℂ}
    {w₁ w₂ m₁ m₂ m₁c m₂c : ℂ} {C₀ Ψ : ℝ}
    (hG : ResolventLocalGood M w₁ w₂ m₁ m₂ m₁c m₂c Ψ)
    (hm : ‖m₁‖ ≤ C₀ ∧ ‖m₂‖ ≤ C₀ ∧ ‖m₁c‖ ≤ C₀ ∧ ‖m₂c‖ ≤ C₀) (hΨC : Ψ ≤ C₀)
    (a b : Fin p ⊕ Fin n) :
    ‖linearizedResolvent M w₁ a b‖ ≤ 2 * C₀ ∧ ‖linearizedResolvent M w₂ a b‖ ≤ 2 * C₀ := by
  have hC0 : 0 ≤ C₀ := (norm_nonneg m₁).trans hm.1
  by_cases hab : a = b
  · subst hab
    rcases a with i | μ
    · have h1 := (hG.1 i).1; have h2 := (hG.1 i).2
      constructor
      · calc ‖linearizedResolvent M w₁ (Sum.inl i) (Sum.inl i)‖
            ≤ ‖linearizedResolvent M w₁ (Sum.inl i) (Sum.inl i) - m₁‖ + ‖m₁‖ :=
              norm_le_norm_sub_add _ _
          _ ≤ Ψ + C₀ := add_le_add h1 hm.1
          _ ≤ 2 * C₀ := by linarith
      · calc ‖linearizedResolvent M w₂ (Sum.inl i) (Sum.inl i)‖
            ≤ ‖linearizedResolvent M w₂ (Sum.inl i) (Sum.inl i) - m₂‖ + ‖m₂‖ :=
              norm_le_norm_sub_add _ _
          _ ≤ Ψ + C₀ := add_le_add h2 hm.2.1
          _ ≤ 2 * C₀ := by linarith
    · have h1 := (hG.2.1 μ).1; have h2 := (hG.2.1 μ).2
      constructor
      · calc ‖linearizedResolvent M w₁ (Sum.inr μ) (Sum.inr μ)‖
            ≤ ‖linearizedResolvent M w₁ (Sum.inr μ) (Sum.inr μ) - m₁c‖ + ‖m₁c‖ :=
              norm_le_norm_sub_add _ _
          _ ≤ Ψ + C₀ := add_le_add h1 hm.2.2.1
          _ ≤ 2 * C₀ := by linarith
      · calc ‖linearizedResolvent M w₂ (Sum.inr μ) (Sum.inr μ)‖
            ≤ ‖linearizedResolvent M w₂ (Sum.inr μ) (Sum.inr μ) - m₂c‖ + ‖m₂c‖ :=
              norm_le_norm_sub_add _ _
          _ ≤ Ψ + C₀ := add_le_add h2 hm.2.2.2
          _ ≤ 2 * C₀ := by linarith
  · have ⟨h1, h2⟩ := hG.2.2 a b hab
    exact ⟨by linarith, by linarith⟩

private lemma norm_sub_triangle (a b c : ℂ) : ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
  simpa only [sub_add_sub_cancel] using norm_add_le (a - b) (b - c)

/-- Woodbury stability of `ResolventLocalGood` under a single-entry perturbation `s` with
`|s| ≤ (8 C₀)⁻¹`: the entrywise error grows by at most `16 C₀² |s|`. -/
theorem resolventLocalGood_singleEntryUpdate {M : Matrix (Fin p) (Fin n) ℂ}
    (j₀ : Fin p) (μ₀ : Fin n) {u w₁ w₂ m₁ m₂ m₁c m₂c : ℂ}
    (hu : ‖u‖ = 1) (hw₁ : w₁.im ≠ 0) (hw₂ : w₂.im ≠ 0) {C₀ Ψ s : ℝ}
    (hC₀ : 0 < C₀) (hΨC : Ψ ≤ C₀) (hs : |s| ≤ (8 * C₀)⁻¹)
    (hm : ‖m₁‖ ≤ C₀ ∧ ‖m₂‖ ≤ C₀ ∧ ‖m₁c‖ ≤ C₀ ∧ ‖m₂c‖ ≤ C₀)
    (hG : ResolventLocalGood M w₁ w₂ m₁ m₂ m₁c m₂c Ψ) :
    ResolventLocalGood (singleEntryUpdate M j₀ μ₀ u s) w₁ w₂ m₁ m₂ m₁c m₂c
      (Ψ + 16 * C₀ ^ 2 * |s|) := by
  have h2C : 0 < 2 * C₀ := by linarith
  have hs' : |s| ≤ (4 * (2 * C₀))⁻¹ := by
    have : 4 * (2 * C₀) = 8 * C₀ := by ring
    rwa [this]
  have hall := fun a b ↦ norm_linearizedResolvent_le_of_resolventLocalGood hG hm hΨC a b
  have hB1 : ∀ a b : Fin 2, ‖resolventBlock2x2 M j₀ μ₀ w₁ a b‖ ≤ 2 * C₀ := fun a b ↦ by
    rw [resolventBlock2x2_def]
    fin_cases a <;> fin_cases b <;> simp [(hall _ _).1]
  have hB2 : ∀ a b : Fin 2, ‖resolventBlock2x2 M j₀ μ₀ w₂ a b‖ ≤ 2 * C₀ := fun a b ↦ by
    rw [resolventBlock2x2_def]
    fin_cases a <;> fin_cases b <;> simp [(hall _ _).2]
  have hdiff1 : ∀ a b : Fin p ⊕ Fin n,
      ‖linearizedResolvent (singleEntryUpdate M j₀ μ₀ u s) w₁ a b -
        linearizedResolvent M w₁ a b‖ ≤ 16 * C₀ ^ 2 * |s| := fun a b ↦ by
    have hb := norm_linearizedResolvent_singleEntryUpdate_sub_le M j₀ μ₀ hu hw₁ h2C hs' hB1 a b
    have hr : max ‖linearizedResolvent M w₁ a (Sum.inl j₀)‖
        ‖linearizedResolvent M w₁ a (Sum.inr μ₀)‖ ≤ 2 * C₀ :=
      max_le (hall _ _).1 (hall _ _).1
    have hc : max ‖linearizedResolvent M w₁ (Sum.inl j₀) b‖
        ‖linearizedResolvent M w₁ (Sum.inr μ₀) b‖ ≤ 2 * C₀ :=
      max_le (hall _ _).1 (hall _ _).1
    have h1 := mul_le_mul hr hc (le_trans (norm_nonneg _) (le_max_left _ _)) (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * |s| by positivity)
    linarith [show 4 * |s| * (2 * C₀ * (2 * C₀)) = 16 * C₀ ^ 2 * |s| by ring]
  have hdiff2 : ∀ a b : Fin p ⊕ Fin n,
      ‖linearizedResolvent (singleEntryUpdate M j₀ μ₀ u s) w₂ a b -
        linearizedResolvent M w₂ a b‖ ≤ 16 * C₀ ^ 2 * |s| := fun a b ↦ by
    have hb := norm_linearizedResolvent_singleEntryUpdate_sub_le M j₀ μ₀ hu hw₂ h2C hs' hB2 a b
    have hr : max ‖linearizedResolvent M w₂ a (Sum.inl j₀)‖
        ‖linearizedResolvent M w₂ a (Sum.inr μ₀)‖ ≤ 2 * C₀ :=
      max_le (hall _ _).2 (hall _ _).2
    have hc : max ‖linearizedResolvent M w₂ (Sum.inl j₀) b‖
        ‖linearizedResolvent M w₂ (Sum.inr μ₀) b‖ ≤ 2 * C₀ :=
      max_le (hall _ _).2 (hall _ _).2
    have h1 := mul_le_mul hr hc (le_trans (norm_nonneg _) (le_max_left _ _)) (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * |s| by positivity)
    linarith [show 4 * |s| * (2 * C₀ * (2 * C₀)) = 16 * C₀ ^ 2 * |s| by ring]
  have hdiag : ∀ (a : Fin p ⊕ Fin n) (w m : ℂ),
      ‖linearizedResolvent (singleEntryUpdate M j₀ μ₀ u s) w a a -
        linearizedResolvent M w a a‖ ≤ 16 * C₀ ^ 2 * |s| →
      ‖linearizedResolvent M w a a - m‖ ≤ Ψ →
      ‖linearizedResolvent (singleEntryUpdate M j₀ μ₀ u s) w a a - m‖ ≤
        Ψ + 16 * C₀ ^ 2 * |s| := fun a w m hd h0 ↦ by
    have htri := norm_sub_triangle
      (linearizedResolvent (singleEntryUpdate M j₀ μ₀ u s) w a a)
      (linearizedResolvent M w a a) m
    linarith
  have hoff : ∀ (a b : Fin p ⊕ Fin n) (w : ℂ),
      ‖linearizedResolvent (singleEntryUpdate M j₀ μ₀ u s) w a b -
        linearizedResolvent M w a b‖ ≤ 16 * C₀ ^ 2 * |s| →
      ‖linearizedResolvent M w a b‖ ≤ Ψ →
      ‖linearizedResolvent (singleEntryUpdate M j₀ μ₀ u s) w a b‖ ≤
        Ψ + 16 * C₀ ^ 2 * |s| := fun a b w hd h0 ↦ by
    have htri := norm_le_norm_sub_add
      (linearizedResolvent (singleEntryUpdate M j₀ μ₀ u s) w a b)
      (linearizedResolvent M w a b)
    linarith
  exact ⟨fun i ↦ ⟨hdiag _ _ _ (hdiff1 _ _) (hG.1 i).1, hdiag _ _ _ (hdiff2 _ _) (hG.1 i).2⟩,
    fun μ ↦ ⟨hdiag _ _ _ (hdiff1 _ _) (hG.2.1 μ).1, hdiag _ _ _ (hdiff2 _ _) (hG.2.1 μ).2⟩,
    fun a b hab ↦ ⟨hoff _ _ _ (hdiff1 a b) (hG.2.2 a b hab).1,
      hoff _ _ _ (hdiff2 a b) (hG.2.2 a b hab).2⟩⟩

private lemma continuous_sum_aux {X α β : Type*} [TopologicalSpace X] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset α) (f : α → X → β)
    (hf : ∀ a ∈ s, Continuous (f a)) : Continuous fun x ↦ ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : X ↦ (0 : β))
  | insert a s ha ih =>
    have hrew : (fun x ↦ ∑ b ∈ insert a s, f b x) = fun x ↦ f a x + ∑ b ∈ s, f b x := by
      ext x; exact Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Continuity of `M ↦ resolventEdgeIntegral M E₁ E₂ η` on `Matrix (Fin p) (Fin n) ℂ`. -/
theorem continuous_resolventEdgeIntegral_matrix {E₁ E₂ η : ℝ} (hη : 0 < η) :
    Continuous fun M : Matrix (Fin p) (Fin n) ℂ ↦ resolventEdgeIntegral M E₁ E₂ η := by
  have hcont_mat : Continuous fun M : Matrix (Fin p) (Fin n) ℂ ↦
      (⟨M * Mᴴ, Matrix.isHermitian_mul_conjTranspose_self M⟩ :
        {A : Matrix (Fin p) (Fin p) ℂ // A.IsHermitian}) := by
    have hentry : ∀ (r : Fin p) (c : Fin n),
        Continuous fun M : Matrix (Fin p) (Fin n) ℂ ↦ M r c := fun r c ↦
      (continuous_apply c).comp
        (continuous_apply r : Continuous fun M : Fin p → Fin n → ℂ ↦ M r)
    refine Continuous.subtype_mk (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_) _
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine continuous_sum_aux Finset.univ _ fun k _ ↦
      (hentry i k).mul (continuous_star.comp (hentry j k))
  have hrew : (fun M : Matrix (Fin p) (Fin n) ℂ ↦ resolventEdgeIntegral M E₁ E₂ η) =
      fun M ↦ (1 / Real.pi) * ∑ j : Fin (Fintype.card (Fin p)),
        (Real.arctan ((E₂ - (Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues₀ j) / η) -
          Real.arctan
            ((E₁ - (Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues₀ j) / η)) := by
    ext M
    rw [resolventEdgeIntegral_eq_sum_arctan M hη]
    congr 1
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
    refine Fintype.sum_equiv e.symm _ _ fun k ↦ ?_
    have hk : (Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues k =
        (Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues₀ (e.symm k) := by
      rw [← (Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues_apply_equivOfCardEq
        (e.symm k), e.apply_symm_apply]
    rw [hk]
  rw [hrew]
  refine continuous_const.mul (continuous_sum_aux Finset.univ _ fun j _ ↦ ?_)
  have hj := ((continuous_apply j).comp Matrix.continuous_eigenvalues₀).comp hcont_mat
  exact (Real.continuous_arctan.comp ((continuous_const.sub hj).div_const η)).sub
    (Real.continuous_arctan.comp ((continuous_const.sub hj).div_const η))

end ResolventGoodEvent

end Matrix

namespace ProbabilityTheory

/-! ### Independence transfer lemmas -/

section EntryIndependence

private lemma isProbabilityMeasure_map_of_aemeasurable {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → α}
    (hf : AEMeasurable f P) : IsProbabilityMeasure (P.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma map_prodAssoc_symm {δ₁ δ₂ δ₃ : Type*} [MeasurableSpace δ₁] [MeasurableSpace δ₂]
    [MeasurableSpace δ₃] (ν₁ : Measure δ₁) (ν₂ : Measure δ₂) (ν₃ : Measure δ₃)
    [SFinite ν₁] [SFinite ν₂] [SFinite ν₃] :
    (ν₁.prod (ν₂.prod ν₃)).map MeasurableEquiv.prodAssoc.symm = (ν₁.prod ν₂).prod ν₃ := by
  rw [← Measure.prodAssoc_prod, Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
    MeasurableEquiv.prodAssoc.measurable]
  simp

private def finiteSpanningSetsIn_prod {δ₁ δ₂ : Type*} [MeasurableSpace δ₁] [MeasurableSpace δ₂]
    (μ₁ : Measure δ₁) (μ₂ : Measure δ₂) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    (μ₁.prod μ₂).FiniteSpanningSetsIn
      (Set.image2 (· ×ˢ ·) {s | MeasurableSet s} {t | MeasurableSet t}) :=
  ⟨fun _ ↦ Set.univ ×ˢ Set.univ,
   fun _ ↦ ⟨Set.univ, MeasurableSet.univ, Set.univ, MeasurableSet.univ, rfl⟩,
   fun _ ↦ by rw [Measure.prod_prod]; simp,
   by simp [Set.iUnion_const]⟩

private lemma nonempty_of_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] : Nonempty Ω := by
  by_contra h
  have hempty : (Set.univ : Set Ω) = ∅ := by ext x; exact False.elim (h ⟨x⟩)
  have h1 : P Set.univ = 1 := measure_univ
  rw [hempty, measure_empty] at h1
  exact zero_ne_one h1

/-- Uniform invertibility of `1 + γ m_{1, γ}(w)` on the upper half-plane:
`‖(1 + γ m_{1, γ}(w))⁻¹‖ ≤ 1 + √γ`. -/
theorem norm_inv_one_add_mul_mpStieltjesScaled_le {γ : ℝ} (hγ : 0 < γ) {w : ℂ} (hw : 0 < w.im) :
    1 + (γ : ℂ) * mpStieltjesScaled 1 γ w ≠ 0 ∧
    ‖(1 + (γ : ℂ) * mpStieltjesScaled 1 γ w)⁻¹‖ ≤ 1 + Real.sqrt γ := by
  have heq := neg_inv_mul_mpCompanionScaled_eq (σ := 1) zero_lt_one hγ.le hw
  have h1 : ((1 ^ 2 * γ : ℝ) : ℂ) = (γ : ℂ) := by norm_num
  rw [h1] at heq
  have hinv : (1 + (γ : ℂ) * mpStieltjesScaled 1 γ w)⁻¹ = -(w * mpCompanionScaled 1 γ w) := by
    rw [← heq, inv_neg, inv_inv]
  have hne : 1 + (γ : ℂ) * mpStieltjesScaled 1 γ w ≠ 0 := by
    rw [← heq]
    intro h0
    have h0' : (w * mpCompanionScaled 1 γ w)⁻¹ = 0 := by simpa using h0
    have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
    have hmc := mpStieltjesScaled_quad_eq (σ := 1) zero_lt_one hγ.le hw
    have hprod : (w * mpCompanionScaled 1 γ w) *
        (1 + (γ : ℂ) * mpStieltjesScaled 1 γ w) = -1 := by
      rw [mul_mpCompanionScaled_eq hw0]; push_cast at hmc ⊢; linear_combination (γ : ℂ) * hmc
    rw [inv_eq_zero] at h0'
    rw [h0', zero_mul] at hprod
    norm_num at hprod
  refine ⟨hne, ?_⟩
  rw [hinv, norm_neg]
  exact norm_mul_mpCompanionScaled_le zero_lt_one hγ hw

/-- For an entrywise independent matrix `X`, `zeroEntry X j₀ μ₀` is independent of `X j₀ μ₀`. -/
theorem indepFun_zeroEntry_entry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p n : ℕ} {X : Ω → Matrix (Fin p) (Fin n) ℂ}
    (hmeas : ∀ i j, AEMeasurable (fun ω ↦ X ω i j) P)
    (hind : iIndepFun (fun idx : Fin p × Fin n ↦ fun ω ↦ X ω idx.1 idx.2) P)
    (j₀ : Fin p) (μ₀ : Fin n) :
    IndepFun (fun ω ↦ Matrix.zeroEntry (X ω) j₀ μ₀) (fun ω ↦ X ω j₀ μ₀) P := by
  let S : Finset (Fin p × Fin n) := Finset.univ.erase (j₀, μ₀)
  let T : Finset (Fin p × Fin n) := {(j₀, μ₀)}
  have hdisj : Disjoint S T := by simp [S, T]
  have hfin := hind.indepFun_finset₀ S T hdisj (fun idx ↦ hmeas idx.1 idx.2)
  let g₁ : (S → ℂ) → Matrix (Fin p) (Fin n) ℂ := fun v j μ ↦
    if h : (j, μ) ∈ S then v ⟨(j, μ), h⟩ else 0
  let g₂ : (T → ℂ) → ℂ := fun v ↦ v ⟨(j₀, μ₀), Finset.mem_singleton_self _⟩
  have hg₁ : Measurable g₁ := by
    refine measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun μ ↦ ?_
    by_cases h : (j, μ) ∈ S
    · simp only [g₁, h, ↓reduceDIte]; exact measurable_pi_apply (⟨(j, μ), h⟩ : S)
    · simp only [g₁, h, ↓reduceDIte]; exact measurable_const
  have hg₂ : Measurable g₂ := measurable_pi_apply (⟨(j₀, μ₀), Finset.mem_singleton_self _⟩ : T)
  have hcomp := hfin.comp hg₁ hg₂
  have hleft : (g₁ ∘ fun ω (i : S) ↦ X ω i.1.1 i.1.2) = fun ω ↦ Matrix.zeroEntry (X ω) j₀ μ₀ := by
    ext ω j μ
    change g₁ (fun (i : S) ↦ X ω i.1.1 i.1.2) j μ = Matrix.zeroEntry (X ω) j₀ μ₀ j μ
    dsimp only [g₁]
    rw [Matrix.zeroEntry_def]
    dsimp only
    by_cases h : j = j₀ ∧ μ = μ₀
    · have hnot : (j, μ) ∉ S := by simp [S, h]
      simp only [hnot, ↓reduceDIte]; simp only [h, and_self, ↓reduceIte]
    · have hmem : (j, μ) ∈ S := by simp [S, h]
      simp only [hmem, ↓reduceDIte]; simp only [h, ↓reduceIte]
  have hright : (g₂ ∘ fun ω (i : T) ↦ X ω i.1.1 i.1.2) = fun ω ↦ X ω j₀ μ₀ := rfl
  rwa [hleft, hright] at hcomp

/-- Three-variable independence rearrangement: if `A ⊥ (B, C)` and `B ⊥ C`, then `(A, C) ⊥ B`
and `(A, B) ⊥ C`. -/
theorem indepFun_pair_of_indepFun_prod {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Ω → α} {B : Ω → β} {C : Ω → γ}
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) (hC : AEMeasurable C P)
    (hABC : IndepFun A (fun ω ↦ (B ω, C ω)) P) (hBC : IndepFun B C P) :
    IndepFun (fun ω ↦ (A ω, C ω)) B P ∧ IndepFun (fun ω ↦ (A ω, B ω)) C P := by
  have hmapABC : P.map (fun ω ↦ (A ω, (B ω, C ω))) =
      (P.map A).prod ((P.map B).prod (P.map C)) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hA (hB.prodMk hC)).mp hABC,
      (indepFun_iff_map_prod_eq_prod_map_map hB hC).mp hBC]
  have : IsProbabilityMeasure (P.map A) := isProbabilityMeasure_map_of_aemeasurable hA
  have : IsProbabilityMeasure (P.map B) := isProbabilityMeasure_map_of_aemeasurable hB
  have : IsProbabilityMeasure (P.map C) := isProbabilityMeasure_map_of_aemeasurable hC
  have h1 : IndepFun (fun ω ↦ (A ω, B ω)) C P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (hA.prodMk hB) hC]
    have hLHS : P.map (fun ω ↦ ((A ω, B ω), C ω)) =
        (P.map (fun ω ↦ (A ω, (B ω, C ω)))).map MeasurableEquiv.prodAssoc.symm := by
      rw [AEMeasurable.map_map_of_aemeasurable
        MeasurableEquiv.prodAssoc.symm.measurable.aemeasurable
        (hA.prodMk (hB.prodMk hC))]
      rfl
    have hAB : P.map (fun ω ↦ (A ω, B ω)) = (P.map A).prod (P.map B) := by
      have hproj : (fun ω ↦ (A ω, B ω)) = Prod.fst ∘ (fun ω ↦ ((A ω, B ω), C ω)) := rfl
      rw [hproj, ← AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
        ((hA.prodMk hB).prodMk hC), hLHS, hmapABC, map_prodAssoc_symm, Measure.map_fst_prod]
      simp
    rw [hLHS, hmapABC, map_prodAssoc_symm, hAB]
  have h2 : IndepFun (fun ω ↦ (A ω, C ω)) B P := by
    have hACB : IndepFun A (fun ω ↦ (C ω, B ω)) P :=
      hABC.comp measurable_id measurable_swap
    rw [indepFun_iff_map_prod_eq_prod_map_map (hA.prodMk hC) hB]
    have hmapACB : P.map (fun ω ↦ (A ω, (C ω, B ω))) =
        (P.map A).prod ((P.map C).prod (P.map B)) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hA (hC.prodMk hB)).mp hACB,
        (indepFun_iff_map_prod_eq_prod_map_map hC hB).mp hBC.symm]
    have hLHS : P.map (fun ω ↦ ((A ω, C ω), B ω)) =
        (P.map (fun ω ↦ (A ω, (C ω, B ω)))).map MeasurableEquiv.prodAssoc.symm := by
      rw [AEMeasurable.map_map_of_aemeasurable
        MeasurableEquiv.prodAssoc.symm.measurable.aemeasurable
        (hA.prodMk (hC.prodMk hB))]
      rfl
    have hAC : P.map (fun ω ↦ (A ω, C ω)) = (P.map A).prod (P.map C) := by
      have hproj : (fun ω ↦ (A ω, C ω)) = Prod.fst ∘ (fun ω ↦ ((A ω, C ω), B ω)) := rfl
      rw [hproj, ← AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
        ((hA.prodMk hC).prodMk hB), hLHS, hmapACB, map_prodAssoc_symm, Measure.map_fst_prod]
      simp
    rw [hLHS, hmapACB, map_prodAssoc_symm, hAC]
  exact ⟨h2, h1⟩

/-- If `X` has independent entries and `(X j₀ μ₀).re ⊥ (X j₀ μ₀).im`, then
`zeroEntryRe X j₀ μ₀ ⊥ (X j₀ μ₀).re` and `zeroEntryIm X j₀ μ₀ ⊥ (X j₀ μ₀).im`. -/
theorem indepFun_zeroEntryRe_re_and_zeroEntryIm_im {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ} {X : Ω → Matrix (Fin p) (Fin n) ℂ}
    (hmeas : ∀ i j, AEMeasurable (fun ω ↦ X ω i j) P)
    (hind : iIndepFun (fun idx : Fin p × Fin n ↦ fun ω ↦ X ω idx.1 idx.2) P)
    (j₀ : Fin p) (μ₀ : Fin n)
    (hre_im : IndepFun (fun ω ↦ (X ω j₀ μ₀).re) (fun ω ↦ (X ω j₀ μ₀).im) P) :
    IndepFun (fun ω ↦ Matrix.zeroEntryRe (X ω) j₀ μ₀) (fun ω ↦ (X ω j₀ μ₀).re) P ∧
    IndepFun (fun ω ↦ Matrix.zeroEntryIm (X ω) j₀ μ₀) (fun ω ↦ (X ω j₀ μ₀).im) P := by
  have hZE := indepFun_zeroEntry_entry hmeas hind j₀ μ₀
  have hZ_meas : AEMeasurable (fun ω ↦ Matrix.zeroEntry (X ω) j₀ μ₀) P := by
    refine aemeasurable_pi_iff.mpr fun j ↦ aemeasurable_pi_iff.mpr fun μ ↦ ?_
    simp only [Matrix.zeroEntry_def]
    split_ifs
    · exact aemeasurable_const
    · exact hmeas j μ
  have hre_meas : AEMeasurable (fun ω ↦ (X ω j₀ μ₀).re) P :=
    Complex.continuous_re.measurable.comp_aemeasurable (hmeas j₀ μ₀)
  have him_meas : AEMeasurable (fun ω ↦ (X ω j₀ μ₀).im) P :=
    Complex.continuous_im.measurable.comp_aemeasurable (hmeas j₀ μ₀)
  have hZ_pair : IndepFun (fun ω ↦ Matrix.zeroEntry (X ω) j₀ μ₀)
      (fun ω ↦ ((X ω j₀ μ₀).re, (X ω j₀ μ₀).im)) P :=
    hZE.comp measurable_id
      (Complex.continuous_re.measurable.prodMk Complex.continuous_im.measurable)
  have ⟨hAC_B, hAB_C⟩ := indepFun_pair_of_indepFun_prod hZ_meas hre_meas him_meas hZ_pair hre_im
  let fRe : Matrix (Fin p) (Fin n) ℂ × ℝ → Matrix (Fin p) (Fin n) ℂ := fun q j μ ↦
    if j = j₀ ∧ μ = μ₀ then (q.2 : ℂ) * I else q.1 j μ
  let fIm : Matrix (Fin p) (Fin n) ℂ × ℝ → Matrix (Fin p) (Fin n) ℂ := fun q j μ ↦
    if j = j₀ ∧ μ = μ₀ then (q.2 : ℂ) else q.1 j μ
  have hfRe : Measurable fRe := by
    refine measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun μ ↦ ?_
    by_cases h : j = j₀ ∧ μ = μ₀
    · simp only [fRe, h, and_self, ↓reduceIte]
      exact (Complex.continuous_ofReal.measurable.comp measurable_snd).mul measurable_const
    · simp only [fRe, h, ↓reduceIte]
      exact (measurable_pi_apply μ).comp ((measurable_pi_apply j).comp measurable_fst)
  have hfIm : Measurable fIm := by
    refine measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun μ ↦ ?_
    by_cases h : j = j₀ ∧ μ = μ₀
    · simp only [fIm, h, and_self, ↓reduceIte]
      exact Complex.continuous_ofReal.measurable.comp measurable_snd
    · simp only [fIm, h, ↓reduceIte]
      exact (measurable_pi_apply μ).comp ((measurable_pi_apply j).comp measurable_fst)
  constructor
  · have h1 := hAC_B.comp hfRe measurable_id
    have heq : (fRe ∘ fun ω ↦ (Matrix.zeroEntry (X ω) j₀ μ₀, (X ω j₀ μ₀).im)) =
        fun ω ↦ Matrix.zeroEntryRe (X ω) j₀ μ₀ := by
      ext ω j μ
      change fRe (Matrix.zeroEntry (X ω) j₀ μ₀, (X ω j₀ μ₀).im) j μ =
        Matrix.zeroEntryRe (X ω) j₀ μ₀ j μ
      dsimp only [fRe]
      rw [Matrix.zeroEntryRe_def, Matrix.zeroEntry_def]
      dsimp only
      split_ifs <;> rfl
    rwa [heq] at h1
  · have h2 := hAB_C.comp hfIm measurable_id
    have heq : (fIm ∘ fun ω ↦ (Matrix.zeroEntry (X ω) j₀ μ₀, (X ω j₀ μ₀).re)) =
        fun ω ↦ Matrix.zeroEntryIm (X ω) j₀ μ₀ := by
      ext ω j μ
      change fIm (Matrix.zeroEntry (X ω) j₀ μ₀, (X ω j₀ μ₀).re) j μ =
        Matrix.zeroEntryIm (X ω) j₀ μ₀ j μ
      dsimp only [fIm]
      rw [Matrix.zeroEntryIm_def, Matrix.zeroEntry_def]
      dsimp only
      split_ifs <;> rfl
    rwa [heq] at h2

/-- Product-space pairing of two independent pairs: if `A₁ ⊥ B₁` under `P₁` and `A₂ ⊥ B₂` under
`P₂`, then `(A₁, A₂) ⊥ (B₁, B₂)` under `P₁.prod P₂`. -/
theorem indepFun_prod_of_indepFun {Ω₁ Ω₂ α₁ β₁ α₂ β₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace α₁] [MeasurableSpace β₁] [MeasurableSpace α₂] [MeasurableSpace β₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {A₁ : Ω₁ → α₁} {B₁ : Ω₁ → β₁} {A₂ : Ω₂ → α₂} {B₂ : Ω₂ → β₂}
    (hA₁ : AEMeasurable A₁ P₁) (hB₁ : AEMeasurable B₁ P₁)
    (hA₂ : AEMeasurable A₂ P₂) (hB₂ : AEMeasurable B₂ P₂)
    (h1 : IndepFun A₁ B₁ P₁) (h2 : IndepFun A₂ B₂ P₂) :
    IndepFun (fun p : Ω₁ × Ω₂ ↦ (A₁ p.1, A₂ p.2))
      (fun p : Ω₁ × Ω₂ ↦ (B₁ p.1, B₂ p.2)) (P₁.prod P₂) := by
  have hfst := (MeasureTheory.measurePreserving_fst (μ := P₁) (ν := P₂)).quasiMeasurePreserving
  have hsnd := (MeasureTheory.measurePreserving_snd (μ := P₁) (ν := P₂)).quasiMeasurePreserving
  have hA : AEMeasurable (fun p : Ω₁ × Ω₂ ↦ (A₁ p.1, A₂ p.2)) (P₁.prod P₂) :=
    (hA₁.comp_quasiMeasurePreserving hfst).prodMk (hA₂.comp_quasiMeasurePreserving hsnd)
  have hB : AEMeasurable (fun p : Ω₁ × Ω₂ ↦ (B₁ p.1, B₂ p.2)) (P₁.prod P₂) :=
    (hB₁.comp_quasiMeasurePreserving hfst).prodMk (hB₂.comp_quasiMeasurePreserving hsnd)
  rw [indepFun_iff_map_prod_eq_prod_map_map hA hB]
  have hmapA : (P₁.prod P₂).map (fun p : Ω₁ × Ω₂ ↦ (A₁ p.1, A₂ p.2)) =
      (P₁.map A₁).prod (P₂.map A₂) :=
    (Measure.map_prod_map_of_aemeasurable P₁ P₂ hA₁ hA₂).symm
  have hmapB : (P₁.prod P₂).map (fun p : Ω₁ × Ω₂ ↦ (B₁ p.1, B₂ p.2)) =
      (P₁.map B₁).prod (P₂.map B₂) :=
    (Measure.map_prod_map_of_aemeasurable P₁ P₂ hB₁ hB₂).symm
  rw [hmapA, hmapB]
  let swapMid : (α₁ × β₁) × (α₂ × β₂) → (α₁ × α₂) × (β₁ × β₂) :=
    fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))
  have hsm : Measurable swapMid := by fun_prop
  have hpair1 : P₁.map (fun ω ↦ (A₁ ω, B₁ ω)) = (P₁.map A₁).prod (P₁.map B₁) :=
    (indepFun_iff_map_prod_eq_prod_map_map hA₁ hB₁).mp h1
  have hpair2 : P₂.map (fun ω ↦ (A₂ ω, B₂ ω)) = (P₂.map A₂).prod (P₂.map B₂) :=
    (indepFun_iff_map_prod_eq_prod_map_map hA₂ hB₂).mp h2
  have hLHS : (P₁.prod P₂).map (fun p : Ω₁ × Ω₂ ↦ ((A₁ p.1, A₂ p.2), (B₁ p.1, B₂ p.2))) =
      (((P₁.map A₁).prod (P₁.map B₁)).prod ((P₂.map A₂).prod (P₂.map B₂))).map swapMid := by
    have hcomp : (fun p : Ω₁ × Ω₂ ↦ ((A₁ p.1, A₂ p.2), (B₁ p.1, B₂ p.2))) =
        swapMid ∘ Prod.map (fun ω ↦ (A₁ ω, B₁ ω)) (fun ω ↦ (A₂ ω, B₂ ω)) := rfl
    have hmp : AEMeasurable (Prod.map (fun ω ↦ (A₁ ω, B₁ ω)) (fun ω ↦ (A₂ ω, B₂ ω)))
        (P₁.prod P₂) :=
      ((hA₁.prodMk hB₁).comp_quasiMeasurePreserving hfst).prodMk
        ((hA₂.prodMk hB₂).comp_quasiMeasurePreserving hsnd)
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hsm.aemeasurable hmp,
      ← Measure.map_prod_map_of_aemeasurable P₁ P₂ (hA₁.prodMk hB₁) (hA₂.prodMk hB₂),
      hpair1, hpair2]
  rw [hLHS]
  set ν₁ := P₁.map A₁; set ν₂ := P₁.map B₁; set ν₃ := P₂.map A₂; set ν₄ := P₂.map B₂
  have : IsProbabilityMeasure ν₁ := isProbabilityMeasure_map_of_aemeasurable hA₁
  have : IsProbabilityMeasure ν₂ := isProbabilityMeasure_map_of_aemeasurable hB₁
  have : IsProbabilityMeasure ν₃ := isProbabilityMeasure_map_of_aemeasurable hA₂
  have : IsProbabilityMeasure ν₄ := isProbabilityMeasure_map_of_aemeasurable hB₂
  refine (Measure.prod_eq_generateFrom generateFrom_prod generateFrom_prod
    isPiSystem_prod isPiSystem_prod (finiteSpanningSetsIn_prod ν₁ ν₃)
    (finiteSpanningSetsIn_prod ν₂ ν₄) ?_).symm
  rintro _ ⟨s₁, hs₁, s₃, hs₃, rfl⟩ _ ⟨s₂, hs₂, s₄, hs₄, rfl⟩
  rw [mem_ofPred_eq] at hs₁ hs₂ hs₃ hs₄
  rw [Measure.map_apply hsm ((hs₁.prod hs₃).prod (hs₂.prod hs₄))]
  have hpre : swapMid ⁻¹' ((s₁ ×ˢ s₃) ×ˢ (s₂ ×ˢ s₄)) = (s₁ ×ˢ s₂) ×ˢ (s₃ ×ˢ s₄) := by
    ext ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩; simp [swapMid, and_assoc, and_left_comm]
  rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    Measure.prod_prod]
  ring

end EntryIndependence

/-! ### Fubini two-scale lifts of 1D Stein and trigonometric cumulant bounds -/

section FubiniTwoScale

private lemma integrable_abs_of_integrable_abs_pow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Ω → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hS : AEMeasurable S P) (hint : Integrable (fun ω ↦ |S ω| ^ m) P) :
    Integrable (fun ω ↦ |S ω|) P :=
  ((integrable_const (1 : ℝ)).add hint).mono' hS.aestronglyMeasurable.norm
    (Eventually.of_forall fun ω ↦ by
      change ‖|S ω|‖ ≤ 1 + |S ω| ^ m
      rw [Real.norm_eq_abs, abs_abs]
      by_cases h1 : |S ω| ≤ 1
      · linarith [pow_nonneg (abs_nonneg (S ω)) m]
      · have hle : |S ω| ≤ |S ω| ^ m := by
          simpa only [pow_one] using pow_le_pow_right₀ (le_of_not_ge h1) hm
        linarith)

/-- Fubini lift of `abs_integral_mul_sub_firstOrder_twoScale_le` to independent random variables
`R ⊥ S`: for a jointly measurable `F : α → ℝ → ℝ` with `C²` slices `F r`, bounded `F` and `F'`,
and two-scale `|F''|` bounds `(Mloc, Mglob)` on `Good × [-τ, τ]` and globally, the Stein error
is bounded by the 1D good-event bound plus `P.real (R ⁻¹' Goodᶜ)` times the global excess. -/
theorem abs_integral_indep_mul_sub_firstOrder_twoScale_le
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {R : Ω → α} {S : Ω → ℝ} (hR : AEMeasurable R P) (hS : AEMeasurable S P)
    (hind : IndepFun R S P) (hS0 : ∫ ω, S ω ∂P = 0)
    {F : α → ℝ → ℝ} (hF_meas : Measurable (Function.uncurry F))
    (hF'_meas : Measurable fun p : α × ℝ ↦ deriv (F p.1) p.2)
    (hF_cd : ∀ r : α, ContDiff ℝ 2 (F r))
    {B₀ B₁ : ℝ} (hB₀ : ∀ r t, |F r t| ≤ B₀) (hB₁ : ∀ r t, |deriv (F r) t| ≤ B₁)
    {Good : Set α} (hGood : MeasurableSet Good)
    {q : ℕ} {τ Mloc Mglob : ℝ} (hτ : 0 < τ) (hMloc : 0 ≤ Mloc) (hMglob : 0 ≤ Mglob)
    (hloc : ∀ r ∈ Good, ∀ t, |t| ≤ τ → |iteratedDeriv 2 (F r) t| ≤ Mloc)
    (hglob : ∀ r t, |iteratedDeriv 2 (F r) t| ≤ Mglob)
    (hint : Integrable (fun ω ↦ |S ω| ^ (3 + q)) P) :
    |∫ ω, S ω * F (R ω) (S ω) ∂P - secondCumulant S P * ∫ ω, deriv (F (R ω)) (S ω) ∂P| ≤
      (Mloc / 2 * ∫ ω, |S ω| ^ 3 ∂P + Mglob / (2 * τ ^ q) * ∫ ω, |S ω| ^ (3 + q) ∂P +
        secondCumulant S P *
          (Mloc * ∫ ω, |S ω| ∂P + Mglob / τ ^ q * ∫ ω, |S ω| ^ (1 + q) ∂P)) +
      P.real (R ⁻¹' Goodᶜ) *
        (Mglob / 2 * ∫ ω, |S ω| ^ 3 ∂P + secondCumulant S P * Mglob * ∫ ω, |S ω| ∂P) := by
  set μR := P.map R
  set μS := P.map S
  have : IsProbabilityMeasure μR := isProbabilityMeasure_map_of_aemeasurable hR
  have : IsProbabilityMeasure μS := isProbabilityMeasure_map_of_aemeasurable hS
  have hmap : P.map (fun ω ↦ (R ω, S ω)) = μR.prod μS :=
    (indepFun_iff_map_prod_eq_prod_map_map hR hS).mp hind
  have hRS_aem : AEMeasurable (fun ω ↦ (R ω, S ω)) P := hR.prodMk hS
  have hS1_int : Integrable (fun ω ↦ |S ω|) P :=
    integrable_abs_of_integrable_abs_pow (by omega) hS hint
  have hS1_map : ∫ t : ℝ, |t| ∂μS = ∫ ω, |S ω| ∂P :=
    integral_map hS continuous_abs.measurable.aestronglyMeasurable
  have hS_pow_map : ∀ k : ℕ, ∫ t : ℝ, |t| ^ k ∂μS = ∫ ω, |S ω| ^ k ∂P := fun k ↦
    integral_map hS (continuous_abs.measurable.pow_const k).aestronglyMeasurable
  have hS0_map : ∫ t : ℝ, t ∂μS = 0 := by
    change ∫ t : ℝ, id t ∂μS = 0
    rw [integral_map hS measurable_id.aestronglyMeasurable]; exact hS0
  have hκ2_eq : secondCumulant (fun t : ℝ ↦ t) μS = secondCumulant S P := by
    rw [secondCumulant_of_integral_eq_zero hS0_map, secondCumulant_of_integral_eq_zero hS0]
    exact integral_map hS (measurable_id.pow_const 2).aestronglyMeasurable
  have hint_map : Integrable (fun t : ℝ ↦ |t| ^ (3 + q)) μS :=
    (integrable_map_measure (continuous_abs.measurable.pow_const (3 + q)).aestronglyMeasurable
      hS).mpr hint
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have hB₀_nn : 0 ≤ B₀ := (abs_nonneg (F (R ω₀) 0)).trans (hB₀ _ _)
  have hSF_meas : Measurable fun p : α × ℝ ↦ p.2 * F p.1 p.2 := measurable_snd.mul hF_meas
  have hSF_int : Integrable (fun p : α × ℝ ↦ p.2 * F p.1 p.2) (μR.prod μS) := by
    have hdom : Integrable (fun p : α × ℝ ↦ B₀ * |p.2|) (μR.prod μS) := by
      have h1 : Integrable (fun t : ℝ ↦ |t|) μS :=
        (integrable_map_measure continuous_abs.measurable.aestronglyMeasurable hS).mpr hS1_int
      exact (h1.comp_snd μR).const_mul B₀
    refine hdom.mono' hSF_meas.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm B₀]
    exact mul_le_mul_of_nonneg_left (hB₀ p.1 p.2) (abs_nonneg p.2)
  have hF'_int : Integrable (fun p : α × ℝ ↦ deriv (F p.1) p.2) (μR.prod μS) :=
    Integrable.of_bound hF'_meas.aestronglyMeasurable B₁ (Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs]; exact hB₁ p.1 p.2)
  have hI1 : ∫ ω, S ω * F (R ω) (S ω) ∂P = ∫ r, (∫ t, t * F r t ∂μS) ∂μR := by
    have h1 := integral_map hRS_aem (f := fun p : α × ℝ ↦ p.2 * F p.1 p.2)
      (by rw [hmap]; exact hSF_meas.aestronglyMeasurable)
    rw [hmap] at h1
    rw [← h1, integral_prod _ hSF_int]
  have hI2 : ∫ ω, deriv (F (R ω)) (S ω) ∂P = ∫ r, (∫ t, deriv (F r) t ∂μS) ∂μR := by
    have h1 := integral_map hRS_aem (f := fun p : α × ℝ ↦ deriv (F p.1) p.2)
      (by rw [hmap]; exact hF'_meas.aestronglyMeasurable)
    rw [hmap] at h1
    rw [← h1, integral_prod _ hF'_int]
  rw [hI1, hI2]
  have hInt1 : Integrable (fun r : α ↦ ∫ t, t * F r t ∂μS) μR := hSF_int.integral_prod_left
  have hInt2 : Integrable (fun r : α ↦ ∫ t, deriv (F r) t ∂μS) μR := hF'_int.integral_prod_left
  rw [← integral_const_mul (secondCumulant S P), ← integral_sub hInt1 (hInt2.const_mul _)]
  set Egood : ℝ := Mloc / 2 * ∫ ω, |S ω| ^ 3 ∂P + Mglob / (2 * τ ^ q) * ∫ ω, |S ω| ^ (3 + q) ∂P +
    secondCumulant S P * (Mloc * ∫ ω, |S ω| ∂P + Mglob / τ ^ q * ∫ ω, |S ω| ^ (1 + q) ∂P)
  set Eextra : ℝ := Mglob / 2 * ∫ ω, |S ω| ^ 3 ∂P + secondCumulant S P * Mglob * ∫ ω, |S ω| ∂P
  have hκ2_nn : 0 ≤ secondCumulant S P := secondCumulant_nonneg_of_integral_eq_zero hS0
  have hpt : ∀ r : α,
      ‖(∫ t, t * F r t ∂μS) - secondCumulant S P * ∫ t, deriv (F r) t ∂μS‖ ≤
        Egood + Goodᶜ.indicator (fun _ ↦ Eextra) r := fun r ↦ by
    rw [Real.norm_eq_abs]
    by_cases hr : r ∈ Good
    · have hb := abs_integral_mul_sub_firstOrder_twoScale_le (μ := μS) (X := fun t : ℝ ↦ t)
        measurable_id.aestronglyMeasurable hS0_map hτ hMloc hMglob (hF_cd r) (hloc r hr)
        (hglob r) hint_map
      rw [hκ2_eq, hS_pow_map 3, hS_pow_map (3 + q), hS1_map, hS_pow_map (1 + q)] at hb
      have hnot : r ∉ Goodᶜ := fun hc ↦ hc hr
      rw [Set.indicator_of_notMem hnot, add_zero]
      exact hb
    · have hb := abs_integral_mul_sub_firstOrder_twoScale_le (μ := μS) (X := fun t : ℝ ↦ t)
        measurable_id.aestronglyMeasurable hS0_map hτ hMglob hMglob (hF_cd r)
        (fun t _ ↦ hglob r t) (hglob r) hint_map
      rw [hκ2_eq, hS_pow_map 3, hS_pow_map (3 + q), hS1_map, hS_pow_map (1 + q)] at hb
      have hmem : r ∈ Goodᶜ := hr
      rw [Set.indicator_of_mem hmem]
      have hnn1 : 0 ≤ ∫ ω, |S ω| ^ 3 ∂P := integral_nonneg fun ω ↦ by positivity
      have hnn2 : 0 ≤ ∫ ω, |S ω| ∂P := integral_nonneg fun ω ↦ abs_nonneg _
      have h1 : 0 ≤ Mloc / 2 * ∫ ω, |S ω| ^ 3 ∂P := by positivity
      have h2 : 0 ≤ secondCumulant S P * (Mloc * ∫ ω, |S ω| ∂P) := by positivity
      dsimp only [Egood, Eextra]
      linarith
  have hdom : Integrable (fun r : α ↦ Egood + Goodᶜ.indicator (fun _ ↦ Eextra) r) μR :=
    (integrable_const Egood).add ((integrable_const Eextra).indicator hGood.compl)
  have hbound := norm_integral_le_of_norm_le hdom (Eventually.of_forall hpt)
  rw [Real.norm_eq_abs, integral_add (integrable_const Egood)
      ((integrable_const Eextra).indicator hGood.compl),
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_indicator_const _ hGood.compl, smul_eq_mul] at hbound
  have hprob : μR.real Goodᶜ = P.real (R ⁻¹' Goodᶜ) := by
    rw [Measure.real, Measure.real, Measure.map_apply_of_aemeasurable hR hGood.compl]
  rw [hprob] at hbound
  exact hbound

/-- Complex-valued Fubini two-scale first-order Stein bound obtained by applying
`abs_integral_indep_mul_sub_firstOrder_twoScale_le` to real and imaginary parts. -/
theorem norm_integral_indep_mul_sub_firstOrder_complex_le
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {R : Ω → α} {S : Ω → ℝ} (hR : AEMeasurable R P) (hS : AEMeasurable S P)
    (hind : IndepFun R S P) (hS0 : ∫ ω, S ω ∂P = 0)
    {F : α → ℝ → ℂ} {F' : α → ℝ → ℂ}
    (hF_meas : Measurable (Function.uncurry F))
    (hF'_meas : Measurable (Function.uncurry F'))
    (hF_cd : ∀ r : α, ContDiff ℝ 2 (fun t ↦ (F r t).re) ∧ ContDiff ℝ 2 (fun t ↦ (F r t).im))
    (hF_deriv : ∀ r t,
      deriv (fun s ↦ (F r s).re) t = (F' r t).re ∧ deriv (fun s ↦ (F r s).im) t = (F' r t).im)
    {B₀ B₁ : ℝ} (hB₀ : ∀ r t, ‖F r t‖ ≤ B₀) (hB₁ : ∀ r t, ‖F' r t‖ ≤ B₁)
    {Good : Set α} (hGood : MeasurableSet Good)
    {q : ℕ} {τ Mloc Mglob : ℝ} (hτ : 0 < τ) (hMloc : 0 ≤ Mloc) (hMglob : 0 ≤ Mglob)
    (hloc : ∀ r ∈ Good, ∀ t, |t| ≤ τ →
      |iteratedDeriv 2 (fun s ↦ (F r s).re) t| ≤ Mloc ∧
      |iteratedDeriv 2 (fun s ↦ (F r s).im) t| ≤ Mloc)
    (hglob : ∀ r t,
      |iteratedDeriv 2 (fun s ↦ (F r s).re) t| ≤ Mglob ∧
      |iteratedDeriv 2 (fun s ↦ (F r s).im) t| ≤ Mglob)
    (hint : Integrable (fun ω ↦ |S ω| ^ (3 + q)) P) :
    ‖∫ ω, (S ω : ℂ) * F (R ω) (S ω) ∂P -
        (secondCumulant S P : ℂ) * ∫ ω, F' (R ω) (S ω) ∂P‖ ≤
      2 * ((Mloc / 2 * ∫ ω, |S ω| ^ 3 ∂P + Mglob / (2 * τ ^ q) * ∫ ω, |S ω| ^ (3 + q) ∂P +
          secondCumulant S P *
            (Mloc * ∫ ω, |S ω| ∂P + Mglob / τ ^ q * ∫ ω, |S ω| ^ (1 + q) ∂P)) +
        P.real (R ⁻¹' Goodᶜ) *
          (Mglob / 2 * ∫ ω, |S ω| ^ 3 ∂P + secondCumulant S P * Mglob * ∫ ω, |S ω| ∂P)) := by
  have hS1_int : Integrable (fun ω ↦ |S ω|) P :=
    integrable_abs_of_integrable_abs_pow (by omega) hS hint
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have hB₀_nn : 0 ≤ B₀ := (norm_nonneg (F (R ω₀) 0)).trans (hB₀ _ _)
  have hSF_int : Integrable (fun ω ↦ (S ω : ℂ) * F (R ω) (S ω)) P := by
    have haes : AEStronglyMeasurable (fun ω ↦ (S ω : ℂ) * F (R ω) (S ω)) P :=
      (Complex.continuous_ofReal.measurable.comp_aemeasurable hS).aestronglyMeasurable.mul
        (hF_meas.comp_aemeasurable (hR.prodMk hS)).aestronglyMeasurable
    refine (hS1_int.const_mul B₀).mono' haes (Eventually.of_forall fun ω ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm B₀]
    exact mul_le_mul_of_nonneg_left (hB₀ (R ω) (S ω)) (abs_nonneg _)
  have hF'_int : Integrable (fun ω ↦ F' (R ω) (S ω)) P :=
    Integrable.of_bound (hF'_meas.comp_aemeasurable (hR.prodMk hS)).aestronglyMeasurable B₁
      (Eventually.of_forall fun ω ↦ hB₁ (R ω) (S ω))
  have hre_deriv_meas : Measurable fun p : α × ℝ ↦ deriv (fun s ↦ (F p.1 s).re) p.2 := by
    have heq : (fun p : α × ℝ ↦ deriv (fun s ↦ (F p.1 s).re) p.2) =
        fun p : α × ℝ ↦ (F' p.1 p.2).re := funext fun p ↦ (hF_deriv p.1 p.2).1
    rw [heq]; exact Complex.continuous_re.measurable.comp hF'_meas
  have him_deriv_meas : Measurable fun p : α × ℝ ↦ deriv (fun s ↦ (F p.1 s).im) p.2 := by
    have heq : (fun p : α × ℝ ↦ deriv (fun s ↦ (F p.1 s).im) p.2) =
        fun p : α × ℝ ↦ (F' p.1 p.2).im := funext fun p ↦ (hF_deriv p.1 p.2).2
    rw [heq]; exact Complex.continuous_im.measurable.comp hF'_meas
  have hre := abs_integral_indep_mul_sub_firstOrder_twoScale_le hR hS hind hS0
    (F := fun r t ↦ (F r t).re) (Complex.continuous_re.measurable.comp hF_meas)
    hre_deriv_meas (fun r ↦ (hF_cd r).1)
    (fun r t ↦ (Complex.abs_re_le_norm _).trans (hB₀ r t))
    (fun r t ↦ by rw [(hF_deriv r t).1]; exact (Complex.abs_re_le_norm _).trans (hB₁ r t))
    hGood hτ hMloc hMglob (fun r hr t ht ↦ (hloc r hr t ht).1) (fun r t ↦ (hglob r t).1) hint
  have him := abs_integral_indep_mul_sub_firstOrder_twoScale_le hR hS hind hS0
    (F := fun r t ↦ (F r t).im) (Complex.continuous_im.measurable.comp hF_meas)
    him_deriv_meas (fun r ↦ (hF_cd r).2)
    (fun r t ↦ (Complex.abs_im_le_norm _).trans (hB₀ r t))
    (fun r t ↦ by rw [(hF_deriv r t).2]; exact (Complex.abs_im_le_norm _).trans (hB₁ r t))
    hGood hτ hMloc hMglob (fun r hr t ht ↦ (hloc r hr t ht).2) (fun r t ↦ (hglob r t).2) hint
  have hre_eq : (∫ ω, (S ω : ℂ) * F (R ω) (S ω) ∂P -
      (secondCumulant S P : ℂ) * ∫ ω, F' (R ω) (S ω) ∂P).re =
      ∫ ω, S ω * (F (R ω) (S ω)).re ∂P -
        secondCumulant S P * ∫ ω, deriv (fun s ↦ (F (R ω) s).re) (S ω) ∂P := by
    rw [Complex.sub_re, Complex.re_ofReal_mul, ← Complex.reCLM_apply, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm hSF_int, ← Complex.reCLM.integral_comp_comm hF'_int]
    simp only [Complex.reCLM_apply, Complex.re_ofReal_mul]
    have h2 : (∫ ω, (F' (R ω) (S ω)).re ∂P) =
        ∫ ω, deriv (fun s ↦ (F (R ω) s).re) (S ω) ∂P :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ ((hF_deriv (R ω) (S ω)).1).symm)
    rw [h2]
  have him_eq : (∫ ω, (S ω : ℂ) * F (R ω) (S ω) ∂P -
      (secondCumulant S P : ℂ) * ∫ ω, F' (R ω) (S ω) ∂P).im =
      ∫ ω, S ω * (F (R ω) (S ω)).im ∂P -
        secondCumulant S P * ∫ ω, deriv (fun s ↦ (F (R ω) s).im) (S ω) ∂P := by
    rw [Complex.sub_im, Complex.im_ofReal_mul, ← Complex.imCLM_apply, ← Complex.imCLM_apply,
      ← Complex.imCLM.integral_comp_comm hSF_int, ← Complex.imCLM.integral_comp_comm hF'_int]
    simp only [Complex.imCLM_apply, Complex.im_ofReal_mul]
    have h2 : (∫ ω, (F' (R ω) (S ω)).im ∂P) =
        ∫ ω, deriv (fun s ↦ (F (R ω) s).im) (S ω) ∂P :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ ((hF_deriv (R ω) (S ω)).2).symm)
    rw [h2]
  have hnorm_le : ∀ z : ℂ, ‖z‖ ≤ |z.re| + |z.im| := fun z ↦ by
    have h1 := Complex.norm_le_abs_re_add_abs_im z
    simpa only [Real.norm_eq_abs] using h1
  refine (hnorm_le _).trans ?_
  rw [hre_eq, him_eq]
  linarith

private lemma trig_slice_bound_aux {α : Type*} {μUV : Measure (ℝ × ℝ)} [IsProbabilityMeasure μUV]
    (hindUV : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) μUV)
    (hU0 : ∫ x : ℝ × ℝ, x.1 ∂μUV = 0) (hV0 : ∫ x : ℝ × ℝ, x.2 ∂μUV = 0)
    {σsq : ℝ} (hU2 : ∫ x : ℝ × ℝ, x.1 ^ 2 ∂μUV = σsq) (hV2 : ∫ x : ℝ × ℝ, x.2 ^ 2 ∂μUV = σsq)
    (hV3 : ∫ x : ℝ × ℝ, x.2 ^ 3 ∂μUV = 0) (hV4 : ∫ x : ℝ × ℝ, x.2 ^ 4 ∂μUV = 3 * σsq ^ 2)
    (c s : ℝ) {F : α → ℝ → ℝ} (hF_cd : ∀ r : α, ContDiff ℝ 4 (F r))
    {Good : Set α} {q : ℕ} {τ Mloc Mglob : ℝ} (hτ : 0 < τ) (hMloc : 0 ≤ Mloc) (hMglob : 0 ≤ Mglob)
    (hloc : ∀ r ∈ Good, ∀ t, |t| ≤ τ → |iteratedDeriv 4 (F r) t| ≤ Mloc)
    (hglob : ∀ r t, |iteratedDeriv 4 (F r) t| ≤ Mglob)
    (hintU : Integrable (fun x : ℝ × ℝ ↦ |x.1| ^ (5 + q)) μUV)
    (hintV : Integrable (fun x : ℝ × ℝ ↦ |x.2| ^ (5 + q)) μUV)
    (r : α) :
    let κ₃ := thirdCumulant (Prod.fst : ℝ × ℝ → ℝ) μUV
    let κ₄ := fourthCumulant (Prod.fst : ℝ × ℝ → ℝ) μUV
    let Zp : ℝ × ℝ → ℝ := fun x ↦ c * x.1 + s * x.2
    let Wp : ℝ × ℝ → ℝ := fun x ↦ -s * x.1 + c * x.2
    let Egood : ℝ :=
      Mloc / 24 * ∫ x, |Wp x| * |Zp x| ^ 4 ∂μUV +
        Mglob / (24 * τ ^ q) * ∫ x, |Wp x| * |Zp x| ^ (4 + q) ∂μUV +
      |s * c ^ 2 / 2 * κ₃| *
        (Mloc / 2 * ∫ x, |Zp x| ^ 2 ∂μUV + Mglob / (2 * τ ^ q) * ∫ x, |Zp x| ^ (2 + q) ∂μUV) +
      |s * c ^ 3 / 6 * κ₄| *
        (Mloc * ∫ x, |Zp x| ∂μUV + Mglob / τ ^ q * ∫ x, |Zp x| ^ (1 + q) ∂μUV)
    let Eextra : ℝ :=
      Mglob / 24 * ∫ x, |Wp x| * |Zp x| ^ 4 ∂μUV +
        |s * c ^ 2 / 2 * κ₃| * (Mglob / 2 * ∫ x, |Zp x| ^ 2 ∂μUV) +
        |s * c ^ 3 / 6 * κ₄| * (Mglob * ∫ x, |Zp x| ∂μUV)
    ‖(∫ x, Wp x * F r (Zp x) ∂μUV) +
        (s * c ^ 2 / 2) * κ₃ * (∫ x, iteratedDeriv 2 (F r) (Zp x) ∂μUV) +
        (s * c ^ 3 / 6) * κ₄ * (∫ x, iteratedDeriv 3 (F r) (Zp x) ∂μUV)‖ ≤
      Egood + Goodᶜ.indicator (fun _ ↦ Eextra) r := by
  intro κ₃ κ₄ Zp Wp Egood Eextra
  rw [Real.norm_eq_abs]
  by_cases hr : r ∈ Good
  · have hb := abs_integral_trig_mul_sub_cumulant_twoScale_le (μ := μUV)
      measurable_fst.aestronglyMeasurable measurable_snd.aestronglyMeasurable hindUV
      hU0 hV0 hU2 hV2 hV3 hV4 c s hτ hMloc hMglob (hF_cd r) (hloc r hr) (hglob r) hintU hintV
    have hnot : r ∉ Goodᶜ := fun hc ↦ hc hr
    rw [Set.indicator_of_notMem hnot, add_zero]
    exact hb
  · have hb := abs_integral_trig_mul_sub_cumulant_twoScale_le (μ := μUV)
      measurable_fst.aestronglyMeasurable measurable_snd.aestronglyMeasurable hindUV
      hU0 hV0 hU2 hV2 hV3 hV4 c s hτ hMglob hMglob (hF_cd r) (fun t _ ↦ hglob r t) (hglob r)
      hintU hintV
    have hmem : r ∈ Goodᶜ := hr
    rw [Set.indicator_of_mem hmem]
    have hnn1 : 0 ≤ ∫ x, |Wp x| * |Zp x| ^ 4 ∂μUV := integral_nonneg fun _ ↦ by positivity
    have hnn2 : 0 ≤ ∫ x, |Zp x| ^ 2 ∂μUV := integral_nonneg fun _ ↦ by positivity
    have hnn3 : 0 ≤ ∫ x, |Zp x| ∂μUV := integral_nonneg fun _ ↦ abs_nonneg _
    have ha1 : 0 ≤ Mloc / 24 * ∫ x, |Wp x| * |Zp x| ^ 4 ∂μUV := by positivity
    have ha2 : 0 ≤ |s * c ^ 2 / 2 * κ₃| * (Mloc / 2 * ∫ x, |Zp x| ^ 2 ∂μUV) := by positivity
    have ha3 : 0 ≤ |s * c ^ 3 / 6 * κ₄| * (Mloc * ∫ x, |Zp x| ∂μUV) := by positivity
    dsimp only [Egood, Eextra] at *
    linarith

private lemma abs_integral_le_add_prob_mul {α : Type*} [MeasurableSpace α]
    {μR : Measure α} [IsProbabilityMeasure μR] {f : α → ℝ} {Good : Set α}
    (hGood : MeasurableSet Good) {E₁ E₂ : ℝ}
    (h : ∀ r, ‖f r‖ ≤ E₁ + Goodᶜ.indicator (fun _ ↦ E₂) r) :
    |∫ r, f r ∂μR| ≤ E₁ + μR.real Goodᶜ * E₂ := by
  have hdom : Integrable (fun r : α ↦ E₁ + Goodᶜ.indicator (fun _ ↦ E₂) r) μR :=
    (integrable_const E₁).add ((integrable_const E₂).indicator hGood.compl)
  have hb := norm_integral_le_of_norm_le hdom (Eventually.of_forall h)
  rw [Real.norm_eq_abs, integral_add (integrable_const E₁)
      ((integrable_const E₂).indicator hGood.compl),
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_indicator_const _ hGood.compl, smul_eq_mul] at hb
  exact hb

private lemma trig_fubini_bound_aux {α : Type*} [MeasurableSpace α]
    {μR : Measure α} {μUV : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure μR] [IsProbabilityMeasure μUV]
    (hindUV : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) μUV)
    (hU0 : ∫ x : ℝ × ℝ, x.1 ∂μUV = 0) (hV0 : ∫ x : ℝ × ℝ, x.2 ∂μUV = 0)
    {σsq : ℝ} (hU2 : ∫ x : ℝ × ℝ, x.1 ^ 2 ∂μUV = σsq) (hV2 : ∫ x : ℝ × ℝ, x.2 ^ 2 ∂μUV = σsq)
    (hV3 : ∫ x : ℝ × ℝ, x.2 ^ 3 ∂μUV = 0) (hV4 : ∫ x : ℝ × ℝ, x.2 ^ 4 ∂μUV = 3 * σsq ^ 2)
    (c s : ℝ) {F : α → ℝ → ℝ} (hF_cd : ∀ r : α, ContDiff ℝ 4 (F r))
    {Good : Set α} (hGood : MeasurableSet Good)
    {q : ℕ} {τ Mloc Mglob : ℝ} (hτ : 0 < τ) (hMloc : 0 ≤ Mloc) (hMglob : 0 ≤ Mglob)
    (hloc : ∀ r ∈ Good, ∀ t, |t| ≤ τ → |iteratedDeriv 4 (F r) t| ≤ Mloc)
    (hglob : ∀ r t, |iteratedDeriv 4 (F r) t| ≤ Mglob)
    (hintU : Integrable (fun x : ℝ × ℝ ↦ |x.1| ^ (5 + q)) μUV)
    (hintV : Integrable (fun x : ℝ × ℝ ↦ |x.2| ^ (5 + q)) μUV)
    (hInt0 : Integrable (fun r ↦ ∫ x, (-s * x.1 + c * x.2) * F r (c * x.1 + s * x.2) ∂μUV) μR)
    (hInt2 : Integrable
      (fun r ↦ ∫ x, iteratedDeriv 2 (F r) (c * x.1 + s * x.2) ∂μUV) μR)
    (hInt3 : Integrable
      (fun r ↦ ∫ x, iteratedDeriv 3 (F r) (c * x.1 + s * x.2) ∂μUV) μR) :
    |(∫ r, (∫ x, (-s * x.1 + c * x.2) * F r (c * x.1 + s * x.2) ∂μUV) ∂μR) +
        (s * c ^ 2 / 2) * thirdCumulant (Prod.fst : ℝ × ℝ → ℝ) μUV *
          (∫ r, (∫ x, iteratedDeriv 2 (F r) (c * x.1 + s * x.2) ∂μUV) ∂μR) +
        (s * c ^ 3 / 6) * fourthCumulant (Prod.fst : ℝ × ℝ → ℝ) μUV *
          (∫ r, (∫ x, iteratedDeriv 3 (F r) (c * x.1 + s * x.2) ∂μUV) ∂μR)| ≤
      (Mloc / 24 * ∫ x, |-s * x.1 + c * x.2| * |c * x.1 + s * x.2| ^ 4 ∂μUV +
        Mglob / (24 * τ ^ q) * ∫ x, |-s * x.1 + c * x.2| * |c * x.1 + s * x.2| ^ (4 + q) ∂μUV +
      |s * c ^ 2 / 2 * thirdCumulant (Prod.fst : ℝ × ℝ → ℝ) μUV| *
        (Mloc / 2 * ∫ x, |c * x.1 + s * x.2| ^ 2 ∂μUV +
          Mglob / (2 * τ ^ q) * ∫ x, |c * x.1 + s * x.2| ^ (2 + q) ∂μUV) +
      |s * c ^ 3 / 6 * fourthCumulant (Prod.fst : ℝ × ℝ → ℝ) μUV| *
        (Mloc * ∫ x, |c * x.1 + s * x.2| ∂μUV +
          Mglob / τ ^ q * ∫ x, |c * x.1 + s * x.2| ^ (1 + q) ∂μUV)) +
      μR.real Goodᶜ *
        (Mglob / 24 * ∫ x, |-s * x.1 + c * x.2| * |c * x.1 + s * x.2| ^ 4 ∂μUV +
          |s * c ^ 2 / 2 * thirdCumulant (Prod.fst : ℝ × ℝ → ℝ) μUV| *
            (Mglob / 2 * ∫ x, |c * x.1 + s * x.2| ^ 2 ∂μUV) +
          |s * c ^ 3 / 6 * fourthCumulant (Prod.fst : ℝ × ℝ → ℝ) μUV| *
            (Mglob * ∫ x, |c * x.1 + s * x.2| ∂μUV)) := by
  set k3 := (s * c ^ 2 / 2) * thirdCumulant (Prod.fst : ℝ × ℝ → ℝ) μUV
  set k4 := (s * c ^ 3 / 6) * fourthCumulant (Prod.fst : ℝ × ℝ → ℝ) μUV
  have hI2' : Integrable
      (fun r ↦ k3 * ∫ x, iteratedDeriv 2 (F r) (c * x.1 + s * x.2) ∂μUV) μR :=
    hInt2.const_mul k3
  have hI3' : Integrable
      (fun r ↦ k4 * ∫ x, iteratedDeriv 3 (F r) (c * x.1 + s * x.2) ∂μUV) μR :=
    hInt3.const_mul k4
  have hI02 : Integrable
      (fun r ↦ (∫ x, (-s * x.1 + c * x.2) * F r (c * x.1 + s * x.2) ∂μUV) +
        k3 * ∫ x, iteratedDeriv 2 (F r) (c * x.1 + s * x.2) ∂μUV) μR :=
    hInt0.add hI2'
  rw [← integral_const_mul k3, ← integral_const_mul k4,
    ← integral_add hInt0 hI2', ← integral_add hI02 hI3']
  exact abs_integral_le_add_prob_mul hGood fun r ↦
    trig_slice_bound_aux hindUV hU0 hV0 hU2 hV2 hV3 hV4 c s hF_cd hτ hMloc hMglob
      hloc hglob hintU hintV r

private lemma map_pair_setup_aux {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U V : Ω → ℝ}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hindUV : IndepFun U V P)
    (hU0 : ∫ ω, U ω ∂P = 0) (hV0 : ∫ ω, V ω ∂P = 0)
    {σsq : ℝ} (hU2 : ∫ ω, U ω ^ 2 ∂P = σsq) (hV2 : ∫ ω, V ω ^ 2 ∂P = σsq)
    (hV3 : ∫ ω, V ω ^ 3 ∂P = 0) (hV4 : ∫ ω, V ω ^ 4 ∂P = 3 * σsq ^ 2)
    (c s : ℝ) {q : ℕ}
    (hintU : Integrable (fun ω ↦ |U ω| ^ (5 + q)) P)
    (hintV : Integrable (fun ω ↦ |V ω| ^ (5 + q)) P) :
    let μUV := P.map (fun ω ↦ (U ω, V ω))
    IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) μUV ∧
    (∫ x : ℝ × ℝ, x.1 ∂μUV = 0) ∧ (∫ x : ℝ × ℝ, x.2 ∂μUV = 0) ∧
    (∫ x : ℝ × ℝ, x.1 ^ 2 ∂μUV = σsq) ∧ (∫ x : ℝ × ℝ, x.2 ^ 2 ∂μUV = σsq) ∧
    (∫ x : ℝ × ℝ, x.2 ^ 3 ∂μUV = 0) ∧ (∫ x : ℝ × ℝ, x.2 ^ 4 ∂μUV = 3 * σsq ^ 2) ∧
    (thirdCumulant (Prod.fst : ℝ × ℝ → ℝ) μUV = thirdCumulant U P) ∧
    (fourthCumulant (Prod.fst : ℝ × ℝ → ℝ) μUV = fourthCumulant U P) ∧
    Integrable (fun x : ℝ × ℝ ↦ |x.1| ^ (5 + q)) μUV ∧
    Integrable (fun x : ℝ × ℝ ↦ |x.2| ^ (5 + q)) μUV ∧
    (∀ k : ℕ, ∫ x, |-s * x.1 + c * x.2| * |c * x.1 + s * x.2| ^ k ∂μUV =
      ∫ ω, |-s * U ω + c * V ω| * |c * U ω + s * V ω| ^ k ∂P) ∧
    (∀ k : ℕ, ∫ x, |c * x.1 + s * x.2| ^ k ∂μUV = ∫ ω, |c * U ω + s * V ω| ^ k ∂P) ∧
    (∫ x, |c * x.1 + s * x.2| ∂μUV = ∫ ω, |c * U ω + s * V ω| ∂P) := by
  intro μUV
  have hUV_aem : AEMeasurable (fun ω ↦ (U ω, V ω)) P := hU.prodMk hV
  have hU0_m : ∫ x : ℝ × ℝ, x.1 ∂μUV = 0 := by
    rw [integral_map hUV_aem measurable_fst.aestronglyMeasurable, hU0]
  have hZp_m : Measurable (fun x : ℝ × ℝ ↦ c * x.1 + s * x.2) :=
    (measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)
  have hWp_m : Measurable (fun x : ℝ × ℝ ↦ -s * x.1 + c * x.2) :=
    (measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)
  refine ⟨?_, hU0_m, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    have hf : μUV.map Prod.fst = P.map U := by
      rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hUV_aem]; rfl
    have hs' : μUV.map Prod.snd = P.map V := by
      rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hUV_aem]; rfl
    have hid : (fun x : ℝ × ℝ ↦ (x.1, x.2)) = id := rfl
    rw [hf, hs', hid, Measure.map_id, ← (indepFun_iff_map_prod_eq_prod_map_map hU hV).mp hindUV]
  · rw [integral_map hUV_aem measurable_snd.aestronglyMeasurable, hV0]
  · rw [integral_map hUV_aem (measurable_fst.pow_const 2).aestronglyMeasurable, hU2]
  · rw [integral_map hUV_aem (measurable_snd.pow_const 2).aestronglyMeasurable, hV2]
  · rw [integral_map hUV_aem (measurable_snd.pow_const 3).aestronglyMeasurable, hV3]
  · rw [integral_map hUV_aem (measurable_snd.pow_const 4).aestronglyMeasurable, hV4]
  · rw [thirdCumulant_of_integral_eq_zero hU0_m, thirdCumulant_of_integral_eq_zero hU0,
      integral_map hUV_aem (measurable_fst.pow_const 3).aestronglyMeasurable]
  · rw [fourthCumulant_of_integral_eq_zero hU0_m, fourthCumulant_of_integral_eq_zero hU0,
      integral_map hUV_aem (measurable_fst.pow_const 4).aestronglyMeasurable,
      integral_map hUV_aem (measurable_fst.pow_const 2).aestronglyMeasurable]
  · exact (integrable_map_measure
      (continuous_abs.measurable.comp measurable_fst |>.pow_const (5 + q)).aestronglyMeasurable
      hUV_aem).mpr hintU
  · exact (integrable_map_measure
      (continuous_abs.measurable.comp measurable_snd |>.pow_const (5 + q)).aestronglyMeasurable
      hUV_aem).mpr hintV
  · exact fun k ↦ integral_map hUV_aem
      ((continuous_abs.measurable.comp hWp_m).mul
        ((continuous_abs.measurable.comp hZp_m).pow_const k)).aestronglyMeasurable
  · exact fun k ↦ integral_map hUV_aem
      ((continuous_abs.measurable.comp hZp_m).pow_const k).aestronglyMeasurable
  · exact integral_map hUV_aem (continuous_abs.measurable.comp hZp_m).aestronglyMeasurable

private lemma indep_prod_integral_aux {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {R : Ω → α} {Y : Ω → β} (hR : AEMeasurable R P) (hY : AEMeasurable Y P)
    (hind : IndepFun R Y P) {g : α × β → ℝ} (hg_m : Measurable g)
    (hg_int : Integrable g ((P.map R).prod (P.map Y))) :
    (∫ ω, g (R ω, Y ω) ∂P = ∫ r, (∫ y, g (r, y) ∂(P.map Y)) ∂(P.map R)) ∧
    Integrable (fun r ↦ ∫ y, g (r, y) ∂(P.map Y)) (P.map R) := by
  have : IsProbabilityMeasure (P.map R) := isProbabilityMeasure_map_of_aemeasurable hR
  have : IsProbabilityMeasure (P.map Y) := isProbabilityMeasure_map_of_aemeasurable hY
  have hmap : P.map (fun ω ↦ (R ω, Y ω)) = (P.map R).prod (P.map Y) :=
    (indepFun_iff_map_prod_eq_prod_map_map hR hY).mp hind
  have h1 := integral_map (hR.prodMk hY) (f := g) (by rw [hmap]; exact hg_m.aestronglyMeasurable)
  rw [hmap] at h1
  exact ⟨by rw [← h1, integral_prod _ hg_int], hg_int.integral_prod_left⟩

private lemma indep_prod_bounded_aux {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {R : Ω → α} {U V : Ω → ℝ}
    (hR : AEMeasurable R P) (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hindR : IndepFun R (fun ω ↦ (U ω, V ω)) P) (c s : ℝ) {G : α → ℝ → ℝ}
    (hG_meas : Measurable fun p : α × ℝ ↦ G p.1 p.2)
    {B : ℝ} (hB : ∀ r t, |G r t| ≤ B) :
    let μR := P.map R
    let μUV := P.map (fun ω ↦ (U ω, V ω))
    (∫ ω, G (R ω) (c * U ω + s * V ω) ∂P =
      ∫ r, (∫ x, G r (c * x.1 + s * x.2) ∂μUV) ∂μR) ∧
    Integrable (fun r ↦ ∫ x, G r (c * x.1 + s * x.2) ∂μUV) μR := by
  intro μR μUV
  have hUV_aem : AEMeasurable (fun ω ↦ (U ω, V ω)) P := hU.prodMk hV
  have : IsProbabilityMeasure μR := isProbabilityMeasure_map_of_aemeasurable hR
  have : IsProbabilityMeasure μUV := isProbabilityMeasure_map_of_aemeasurable hUV_aem
  have hZp_m : Measurable (fun x : ℝ × ℝ ↦ c * x.1 + s * x.2) :=
    (measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)
  have hG_m' : Measurable fun p : α × (ℝ × ℝ) ↦ G p.1 (c * p.2.1 + s * p.2.2) :=
    hG_meas.comp (measurable_fst.prodMk (hZp_m.comp measurable_snd))
  have hG_int : Integrable (fun p : α × (ℝ × ℝ) ↦ G p.1 (c * p.2.1 + s * p.2.2)) (μR.prod μUV) :=
    Integrable.of_bound hG_m'.aestronglyMeasurable B (Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs]; exact hB p.1 _)
  exact indep_prod_integral_aux hR hUV_aem hindR hG_m' hG_int

private lemma trig_fubini_integrals_aux {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {R : Ω → α} {U V : Ω → ℝ}
    (hR : AEMeasurable R P) (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hindR : IndepFun R (fun ω ↦ (U ω, V ω)) P) (c s : ℝ) {F : α → ℝ → ℝ}
    (hF_meas : Measurable (Function.uncurry F))
    (hF2_meas : Measurable fun p : α × ℝ ↦ iteratedDeriv 2 (F p.1) p.2)
    (hF3_meas : Measurable fun p : α × ℝ ↦ iteratedDeriv 3 (F p.1) p.2)
    {B₀ B₂ B₃ : ℝ} (hB₀ : ∀ r t, |F r t| ≤ B₀)
    (hB₂ : ∀ r t, |iteratedDeriv 2 (F r) t| ≤ B₂)
    (hB₃ : ∀ r t, |iteratedDeriv 3 (F r) t| ≤ B₃)
    {q : ℕ} (hintU : Integrable (fun ω ↦ |U ω| ^ (5 + q)) P)
    (hintV : Integrable (fun ω ↦ |V ω| ^ (5 + q)) P) :
    let μR := P.map R
    let μUV := P.map (fun ω ↦ (U ω, V ω))
    (∫ ω, (-s * U ω + c * V ω) * F (R ω) (c * U ω + s * V ω) ∂P =
      ∫ r, (∫ x, (-s * x.1 + c * x.2) * F r (c * x.1 + s * x.2) ∂μUV) ∂μR) ∧
    (∫ ω, iteratedDeriv 2 (F (R ω)) (c * U ω + s * V ω) ∂P =
      ∫ r, (∫ x, iteratedDeriv 2 (F r) (c * x.1 + s * x.2) ∂μUV) ∂μR) ∧
    (∫ ω, iteratedDeriv 3 (F (R ω)) (c * U ω + s * V ω) ∂P =
      ∫ r, (∫ x, iteratedDeriv 3 (F r) (c * x.1 + s * x.2) ∂μUV) ∂μR) ∧
    Integrable (fun r ↦ ∫ x, (-s * x.1 + c * x.2) * F r (c * x.1 + s * x.2) ∂μUV) μR ∧
    Integrable (fun r ↦ ∫ x, iteratedDeriv 2 (F r) (c * x.1 + s * x.2) ∂μUV) μR ∧
    Integrable (fun r ↦ ∫ x, iteratedDeriv 3 (F r) (c * x.1 + s * x.2) ∂μUV) μR := by
  intro μR μUV
  have hUV_aem : AEMeasurable (fun ω ↦ (U ω, V ω)) P := hU.prodMk hV
  have : IsProbabilityMeasure μR := isProbabilityMeasure_map_of_aemeasurable hR
  have : IsProbabilityMeasure μUV := isProbabilityMeasure_map_of_aemeasurable hUV_aem
  have hZp_m : Measurable (fun x : ℝ × ℝ ↦ c * x.1 + s * x.2) :=
    (measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)
  have hWp_m : Measurable (fun x : ℝ × ℝ ↦ -s * x.1 + c * x.2) :=
    (measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)
  have hW_int1 : Integrable (fun ω ↦ |-s * U ω + c * V ω|) P := by
    have hU1 := integrable_abs_of_integrable_abs_pow (by omega) hU hintU
    have hV1 := integrable_abs_of_integrable_abs_pow (by omega) hV hintV
    have hsum : Integrable (fun ω ↦ |-s| * |U ω| + |c| * |V ω|) P :=
      (hU1.const_mul |-s|).add (hV1.const_mul |c|)
    refine hsum.mono'
      (continuous_abs.comp_aestronglyMeasurable
        ((hU.const_mul (-s)).add (hV.const_mul c)).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    calc ‖|-s * U ω + c * V ω|‖
        = |-s * U ω + c * V ω| := by rw [Real.norm_eq_abs, abs_abs]
      _ ≤ |-s * U ω| + |c * V ω| := abs_add_le _ _
      _ = |-s| * |U ω| + |c| * |V ω| := by rw [abs_mul, abs_mul]
  have hWF_meas : Measurable
      fun p : α × (ℝ × ℝ) ↦ (-s * p.2.1 + c * p.2.2) * F p.1 (c * p.2.1 + s * p.2.2) :=
    (hWp_m.comp measurable_snd).mul
      (hF_meas.comp (measurable_fst.prodMk (hZp_m.comp measurable_snd)))
  have hWF_int : Integrable
      (fun p : α × (ℝ × ℝ) ↦ (-s * p.2.1 + c * p.2.2) * F p.1 (c * p.2.1 + s * p.2.2))
      (μR.prod μUV) := by
    have h1 : Integrable (fun x : ℝ × ℝ ↦ |-s * x.1 + c * x.2|) μUV :=
      (integrable_map_measure (continuous_abs.measurable.comp hWp_m).aestronglyMeasurable
        hUV_aem).mpr hW_int1
    have hdom : Integrable (fun p : α × (ℝ × ℝ) ↦ B₀ * |-s * p.2.1 + c * p.2.2|) (μR.prod μUV) :=
      (h1.comp_snd μR).const_mul B₀
    refine hdom.mono' hWF_meas.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm B₀]
    exact mul_le_mul_of_nonneg_left (hB₀ p.1 _) (abs_nonneg _)
  have h0 := indep_prod_integral_aux hR hUV_aem hindR hWF_meas hWF_int
  have h2 := indep_prod_bounded_aux hR hU hV hindR c s
    (G := fun r t ↦ iteratedDeriv 2 (F r) t) hF2_meas hB₂
  have h3 := indep_prod_bounded_aux hR hU hV hindR c s
    (G := fun r t ↦ iteratedDeriv 3 (F r) t) hF3_meas hB₃
  exact ⟨h0.1, h2.1, h3.1, h0.2, h2.2, h3.2⟩

/-- Fubini lift of `abs_integral_trig_mul_sub_cumulant_twoScale_le` to `R ⊥ (U, V)` with
`U ⊥ V`: used in the trigonometric Green-function comparison to expand `d/dθ E[bbpECutoff(Y)]`
through order 4 with two-scale local/global remainders and bad-event probability `P(R ∉ Good)`. -/
theorem abs_integral_indep_trig_mul_sub_cumulant_twoScale_le
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {R : Ω → α} {U V : Ω → ℝ}
    (hR : AEMeasurable R P) (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hindR : IndepFun R (fun ω ↦ (U ω, V ω)) P) (hindUV : IndepFun U V P)
    (hU0 : ∫ ω, U ω ∂P = 0) (hV0 : ∫ ω, V ω ∂P = 0)
    {σsq : ℝ} (hU2 : ∫ ω, U ω ^ 2 ∂P = σsq) (hV2 : ∫ ω, V ω ^ 2 ∂P = σsq)
    (hV3 : ∫ ω, V ω ^ 3 ∂P = 0) (hV4 : ∫ ω, V ω ^ 4 ∂P = 3 * σsq ^ 2)
    (c s : ℝ) {F : α → ℝ → ℝ}
    (hF_meas : Measurable (Function.uncurry F))
    (hF2_meas : Measurable fun p : α × ℝ ↦ iteratedDeriv 2 (F p.1) p.2)
    (hF3_meas : Measurable fun p : α × ℝ ↦ iteratedDeriv 3 (F p.1) p.2)
    (hF_cd : ∀ r : α, ContDiff ℝ 4 (F r))
    {B₀ B₂ B₃ : ℝ} (hB₀ : ∀ r t, |F r t| ≤ B₀)
    (hB₂ : ∀ r t, |iteratedDeriv 2 (F r) t| ≤ B₂)
    (hB₃ : ∀ r t, |iteratedDeriv 3 (F r) t| ≤ B₃)
    {Good : Set α} (hGood : MeasurableSet Good)
    {q : ℕ} {τ Mloc Mglob : ℝ} (hτ : 0 < τ) (hMloc : 0 ≤ Mloc) (hMglob : 0 ≤ Mglob)
    (hloc : ∀ r ∈ Good, ∀ t, |t| ≤ τ → |iteratedDeriv 4 (F r) t| ≤ Mloc)
    (hglob : ∀ r t, |iteratedDeriv 4 (F r) t| ≤ Mglob)
    (hintU : Integrable (fun ω ↦ |U ω| ^ (5 + q)) P)
    (hintV : Integrable (fun ω ↦ |V ω| ^ (5 + q)) P) :
    let Z : Ω → ℝ := fun ω ↦ c * U ω + s * V ω
    let W : Ω → ℝ := fun ω ↦ -s * U ω + c * V ω
    |∫ ω, W ω * F (R ω) (Z ω) ∂P +
        (s * c ^ 2 / 2) * thirdCumulant U P * ∫ ω, iteratedDeriv 2 (F (R ω)) (Z ω) ∂P +
        (s * c ^ 3 / 6) * fourthCumulant U P * ∫ ω, iteratedDeriv 3 (F (R ω)) (Z ω) ∂P| ≤
      (Mloc / 24 * ∫ ω, |W ω| * |Z ω| ^ 4 ∂P +
        Mglob / (24 * τ ^ q) * ∫ ω, |W ω| * |Z ω| ^ (4 + q) ∂P +
      |s * c ^ 2 / 2 * thirdCumulant U P| *
        (Mloc / 2 * ∫ ω, |Z ω| ^ 2 ∂P + Mglob / (2 * τ ^ q) * ∫ ω, |Z ω| ^ (2 + q) ∂P) +
      |s * c ^ 3 / 6 * fourthCumulant U P| *
        (Mloc * ∫ ω, |Z ω| ∂P + Mglob / τ ^ q * ∫ ω, |Z ω| ^ (1 + q) ∂P)) +
      P.real (R ⁻¹' Goodᶜ) *
        (Mglob / 24 * ∫ ω, |W ω| * |Z ω| ^ 4 ∂P +
          |s * c ^ 2 / 2 * thirdCumulant U P| * (Mglob / 2 * ∫ ω, |Z ω| ^ 2 ∂P) +
          |s * c ^ 3 / 6 * fourthCumulant U P| * (Mglob * ∫ ω, |Z ω| ∂P)) := by
  intro Z W
  have : IsProbabilityMeasure (P.map R) := isProbabilityMeasure_map_of_aemeasurable hR
  have : IsProbabilityMeasure (P.map (fun ω ↦ (U ω, V ω))) :=
    isProbabilityMeasure_map_of_aemeasurable (hU.prodMk hV)
  obtain ⟨hindUV_m, hU0_m, hV0_m, hU2_m, hV2_m, hV3_m, hV4_m, hκ3_eq, hκ4_eq,
    hintU_m, hintV_m, hWZ_map, hZ_map, hZ1_map⟩ :=
    map_pair_setup_aux hU hV hindUV hU0 hV0 hU2 hV2 hV3 hV4 c s hintU hintV
  obtain ⟨hI0, hI2, hI3, hInt0, hInt2, hInt3⟩ :=
    trig_fubini_integrals_aux hR hU hV hindR c s hF_meas hF2_meas hF3_meas hB₀ hB₂ hB₃ hintU hintV
  have hbound := trig_fubini_bound_aux hindUV_m hU0_m hV0_m hU2_m hV2_m hV3_m hV4_m c s
    hF_cd hGood hτ hMloc hMglob hloc hglob hintU_m hintV_m hInt0 hInt2 hInt3
  have hprob : (P.map R).real Goodᶜ = P.real (R ⁻¹' Goodᶜ) := by
    rw [Measure.real, Measure.real, Measure.map_apply_of_aemeasurable hR hGood.compl]
  rw [← hI0, ← hI2, ← hI3, hprob, hκ3_eq, hκ4_eq, hWZ_map 4, hWZ_map (4 + q),
    hZ_map 2, hZ_map (2 + q), hZ1_map, hZ_map (1 + q)] at hbound
  exact hbound

/-- Joint continuity of `(M, t) ↦ Matrix.singleEntryUpdate M j₀ μ₀ u t`. -/
theorem continuous_singleEntryUpdate_prod {p n : ℕ} (j₀ : Fin p) (μ₀ : Fin n) (u : ℂ) :
    Continuous fun q : Matrix (Fin p) (Fin n) ℂ × ℝ ↦
      Matrix.singleEntryUpdate q.1 j₀ μ₀ u q.2 := by
  refine continuous_pi fun j ↦ continuous_pi fun μ ↦ ?_
  simp only [Matrix.singleEntryUpdate_def, Matrix.add_apply, Matrix.smul_apply, Matrix.single,
    Matrix.of_apply, smul_eq_mul]
  have h1 : Continuous fun q : Matrix (Fin p) (Fin n) ℂ × ℝ ↦ q.1 j μ :=
    ((continuous_apply μ).comp
      (continuous_apply j : Continuous fun M : Fin p → Fin n → ℂ ↦ M j)).comp continuous_fst
  by_cases h : j₀ = j ∧ μ₀ = μ
  · simp only [h, and_self, ↓reduceIte]
    exact h1.add ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  · simp only [h, ↓reduceIte, mul_zero, add_zero]
    exact h1

/-- Continuity of the first derivative `deriv bbpECutoff`. -/
theorem continuous_deriv_edgeCutoff : Continuous (deriv bbpECutoff) := by
  have h : ContDiff ℝ (2 : ℕ) bbpECutoff := bbp_cd_eCut
  rw [show ((2 : ℕ) : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv] at h
  exact h.2.2.continuous

/-- Continuity of the second derivative `iteratedDeriv 2 bbpECutoff`. -/
theorem continuous_iteratedDeriv_two_edgeCutoff :
    Continuous (iteratedDeriv 2 bbpECutoff) := by
  have h : ContDiff ℝ (3 : ℕ) bbpECutoff := bbp_cd_eCut
  rw [show ((3 : ℕ) : WithTop ℕ∞) = 2 + 1 by norm_num, contDiff_succ_iff_deriv] at h
  have h1 := h.2.2
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv] at h1
  have heq : iteratedDeriv 2 bbpECutoff = deriv (deriv bbpECutoff) := by
    ext x; simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  rw [heq]; exact h1.2.2.continuous

/-- Entrywise bound on `Matrix.resolventBlock2x2` inherited from an entrywise bound on
`Matrix.linearizedResolvent`. -/
theorem norm_resolventBlock2x2_le {p n : ℕ} {A : Matrix (Fin p) (Fin n) ℂ}
    {j₀ : Fin p} {μ₀ : Fin n} {w : ℂ} {B : ℝ}
    (h : ∀ x y : Fin p ⊕ Fin n, ‖Matrix.linearizedResolvent A w x y‖ ≤ B) :
    ∀ x y : Fin 2, ‖Matrix.resolventBlock2x2 A j₀ μ₀ w x y‖ ≤ B := fun x y ↦ by
  rw [Matrix.resolventBlock2x2_def]
  fin_cases x <;> fin_cases y <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    exact h _ _

/-- Continuity of the single-entry first derivative of `Matrix.resolventEdgeIntegral` as a function
of the base matrix `A`. -/
theorem continuous_iteratedDeriv_one_resolventEdgeIntegral {p n : ℕ}
    (j₀ : Fin p) (μ₀ : Fin n) (u : ℂ) {E₁ E₂ η : ℝ} (hη : 0 < η) :
    Continuous fun A : Matrix (Fin p) (Fin n) ℂ ↦
      iteratedDeriv 1 (fun t ↦ Matrix.resolventEdgeIntegral
        (Matrix.singleEntryUpdate A j₀ μ₀ u t) E₁ E₂ η) 0 := by
  set w₁ : ℂ := (E₁ : ℂ) + (η : ℂ) * I
  set w₂ : ℂ := (E₂ : ℂ) + (η : ℂ) * I
  have heq : (fun A : Matrix (Fin p) (Fin n) ℂ ↦
      iteratedDeriv 1 (fun t ↦ Matrix.resolventEdgeIntegral
        (Matrix.singleEntryUpdate A j₀ μ₀ u t) E₁ E₂ η) 0) =
      fun A ↦ (-1 / Real.pi) *
        (((Matrix.entryPerturbProd A j₀ μ₀ u w₂).trace -
          (Matrix.entryPerturbProd A j₀ μ₀ u w₁).trace).im) := by
    ext A
    rw [Matrix.iteratedDeriv_resolventEdgeIntegral A j₀ μ₀ u hη 1 (by omega) 0,
      Matrix.singleEntryUpdate_zero]
    simp [w₁, w₂]
  rw [heq]
  have htr_c : ∀ {z : ℂ}, z.im ≠ 0 → Continuous fun A : Matrix (Fin p) (Fin n) ℂ ↦
      (Matrix.entryPerturbProd A j₀ μ₀ u z).trace := fun {z} hz ↦ by
    simp_rw [Matrix.trace_entryPerturbProd_one]
    exact (continuous_const.mul (Matrix.continuous_linearizedResolvent_matrix hz _ _)).add
      (continuous_const.mul (Matrix.continuous_linearizedResolvent_matrix hz _ _))
  exact continuous_const.mul (Complex.continuous_im.comp
    ((htr_c (by simp [w₂, hη.ne'])).sub (htr_c (by simp [w₁, hη.ne']))))

/-- Mean-zero and second-cumulant formulas for the real and imaginary parts of a standardized
ensemble entry `Z` with `E[Z] = 0` and `E[‖Z‖²] = n⁻¹`. -/
theorem secondCumulant_re_im_of_ensemble {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) {Z : Ω → ℂ}
    (hZ_aem : AEMeasurable Z P) (hmean : ∫ ω, Z ω ∂P = 0)
    (hvar : ∫ ω, ‖Z ω‖ ^ 2 ∂P = (n : ℝ)⁻¹)
    (hmem2 : MemLp (fun ω ↦ ((Real.sqrt (n : ℝ) : ℝ) : ℂ) * Z ω) 2 P) :
    (∫ ω, (Z ω).re ∂P = 0) ∧ (∫ ω, (Z ω).im ∂P = 0) ∧
    ((∀ ω, (Z ω).im = 0) → secondCumulant (fun ω ↦ (Z ω).re) P = (n : ℝ)⁻¹) ∧
    ((∫ ω, (Z ω).re ^ 2 ∂P = ∫ ω, (Z ω).im ^ 2 ∂P) →
      secondCumulant (fun ω ↦ (Z ω).re) P = (2 * (n : ℝ))⁻¹ ∧
      secondCumulant (fun ω ↦ (Z ω).im) P = (2 * (n : ℝ))⁻¹) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
  have hmem2_Z : MemLp Z 2 P := by
    have h := hmem2.const_mul (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ)
    refine h.ae_eq (Eventually.of_forall fun ω ↦ ?_)
    rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hsqn.ne', Complex.ofReal_one, one_mul]
  have hint_Z : Integrable Z P := hmem2_Z.integrable one_le_two
  have hre0 : ∫ ω, (Z ω).re ∂P = 0 := by
    have h := Complex.reCLM.integral_comp_comm hint_Z; simpa [hmean] using h
  have him0 : ∫ ω, (Z ω).im ∂P = 0 := by
    have h := Complex.imCLM.integral_comp_comm hint_Z; simpa [hmean] using h
  have hint_norm2 : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) P :=
    hmem2_Z.integrable_norm_pow (by norm_num)
  have hint_re2 : Integrable (fun ω ↦ (Z ω).re ^ 2) P :=
    hint_norm2.mono' ((Complex.continuous_re.measurable.pow_const 2).comp_aemeasurable
      hZ_aem).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        nlinarith)
  have hint_im2 : Integrable (fun ω ↦ (Z ω).im ^ 2) P :=
    hint_norm2.mono' ((Complex.continuous_im.measurable.pow_const 2).comp_aemeasurable
      hZ_aem).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        nlinarith)
  have hsum_sq : ∫ ω, (Z ω).re ^ 2 ∂P + ∫ ω, (Z ω).im ^ 2 ∂P = (n : ℝ)⁻¹ := by
    rw [← integral_add hint_re2 hint_im2]
    have heq : (fun ω ↦ (Z ω).re ^ 2 + (Z ω).im ^ 2) = fun ω ↦ ‖Z ω‖ ^ 2 := by
      ext ω; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [heq, hvar]
  refine ⟨hre0, him0, ?_, ?_⟩
  · intro him
    rw [secondCumulant_of_integral_eq_zero hre0]
    have h0 : ∫ ω, (Z ω).im ^ 2 ∂P = 0 := by simp [him]
    linarith
  · intro heq
    rw [secondCumulant_of_integral_eq_zero hre0, secondCumulant_of_integral_eq_zero him0]
    have hhalf : (2 * (n : ℝ))⁻¹ = (n : ℝ)⁻¹ / 2 := by ring
    constructor <;> linarith

/-- Splitting an integral norm `‖∫ f ∂P‖` across a null-measurable good event `Good` and its
complement `Goodᶜ`. -/
theorem norm_integral_split_good_bad {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℂ} {Good : Set Ω} {Bgood Bglob pBad : ℝ}
    (hGood : NullMeasurableSet Good P)
    (hBgood : ∀ ω ∈ Good, ‖f ω‖ ≤ Bgood) (hBgood_nn : 0 ≤ Bgood)
    (hBglob : ∀ ω, ‖f ω‖ ≤ Bglob) (hBglob_nn : 0 ≤ Bglob) (hpBad : P.real Goodᶜ ≤ pBad) :
    ‖∫ ω, f ω ∂P‖ ≤ Bgood + pBad * Bglob := by
  obtain ⟨T, hTm, hST⟩ := hGood
  have hdom : Integrable (fun ω ↦ Bgood + Tᶜ.indicator (fun _ ↦ Bglob) ω) P :=
    (integrable_const Bgood).add ((integrable_const Bglob).indicator hTm.compl)
  have hiff : ∀ᵐ ω ∂P, ω ∈ Good ↔ ω ∈ T := by
    have ⟨h1, h2⟩ := ae_eq_set.mp hST
    rw [ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) (measure_union_null h1 h2)
    by_cases hG : ω ∈ Good
    · exact Or.inl ⟨hG, fun hT ↦ hω ⟨fun _ ↦ hT, fun _ ↦ hG⟩⟩
    · by_cases hT : ω ∈ T
      · exact Or.inr ⟨hT, hG⟩
      · exact absurd ⟨fun h ↦ absurd h hG, fun h ↦ absurd h hT⟩ hω
  have hpt : ∀ᵐ ω ∂P, ‖f ω‖ ≤ Bgood + Tᶜ.indicator (fun _ ↦ Bglob) ω :=
    hiff.mono fun ω hω ↦ by
      by_cases hT : ω ∈ T
      · have hnot : ω ∉ Tᶜ := fun hc ↦ hc hT
        simp only [Set.indicator_of_notMem hnot, add_zero]
        exact hBgood ω (hω.mpr hT)
      · have hmem : ω ∈ Tᶜ := hT
        simp only [Set.indicator_of_mem hmem]
        linarith [hBglob ω]
  have hb := norm_integral_le_of_norm_le hdom hpt
  rw [integral_add (integrable_const Bgood) ((integrable_const Bglob).indicator hTm.compl),
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_indicator_const _ hTm.compl, smul_eq_mul] at hb
  have hmeq : P.real Tᶜ = P.real Goodᶜ := by
    rw [Measure.real, Measure.real, measure_congr hST.compl]
  rw [hmeq] at hb
  exact hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hpBad hBglob_nn))

end FubiniTwoScale

end ProbabilityTheory
