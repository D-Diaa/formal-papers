module

public import PaperLib.Statistics.HighDimensional.MetricAssouad

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import PaperLib.Statistics.HighDimensional.EmpiricalChaining
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Information-Theoretic Minimax Lower Bounds for Nonparametric Estimation

This module develops semimetric minimax lower bounds for estimation over arbitrary parameter spaces
without requiring a measurable space structure on the parameter space. Admissible estimators are
functions `est : Z → Θ` for which every coordinate loss `z ↦ L (est z) θ` is measurable, and the
minimax risk is defined both in `ℝ≥0∞` (avoiding `⊤.toReal = 0` totalization artifacts) and in `ℝ`.

## Main results

- `Statistics.IsSemimetric`: semimetric predicate on a parameter space, with `isSemimetric_dist`.
- `Statistics.minimaxRiskENNReal` and `Statistics.minimaxRisk`: extended-real and real minimax
  risks over loss-measurable estimators.
- `Statistics.leCam_twoPoint_lowerBound_ennreal`, `Statistics.leCam_twoPoint_lowerBound`,
  `Statistics.leCam_twoPoint_kl_lowerBound_ennreal`, and `Statistics.leCam_twoPoint_kl_lowerBound`:
  Le Cam's two-point total-variation and Pinsker/Kullback–Leibler minimax lower bounds.
- `Statistics.fano_minimax_lowerBound_ennreal`, `Statistics.fano_minimax_lowerBound`,
  `Statistics.fano_minimax_sq_lowerBound_ennreal`, and `Statistics.fano_minimax_sq_lowerBound`:
  Fano's minimax lower bound for general monotone losses of a semimetric and for squared loss.
- `Statistics.assouad_hypercube_lowerBound_ennreal` and `Statistics.assouad_hypercube_lowerBound`:
  Assouad's hypercube minimax lower bound under additive Hamming loss separation.
- `Statistics.gaussianMeanFamily`, `Statistics.klDiv_gaussianMeanFamily_zero`,
  `Statistics.exists_euclidean_closedBall_packing`, and `Statistics.gaussianMean_fano_witness`:
  exact matching upper and Fano lower bounds of order `d * σ ^ 2 / n` for the `d`-dimensional
  normal-mean model, together with the Dirac sharpness witness
  `Statistics.sharpness_dirac_minimaxRisk_zero`.

All proofs use standard Lean axioms.
-/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

public section

namespace Statistics

/-! ### Semimetrics -/

/-- A function `ρ : Θ → Θ → ℝ` is a semimetric if it is nonnegative, vanishes on the diagonal,
is symmetric, and satisfies the triangle inequality. -/
def IsSemimetric {Θ : Type*} (ρ : Θ → Θ → ℝ) : Prop :=
  (∀ a b, 0 ≤ ρ a b) ∧ (∀ a, ρ a a = 0) ∧ (∀ a b, ρ a b = ρ b a) ∧
    (∀ a b c, ρ a c ≤ ρ a b + ρ b c)

/-- Unapplied definitional unfolding of `IsSemimetric`. -/
theorem isSemimetric_def {Θ : Type*} :
    (IsSemimetric : (Θ → Θ → ℝ) → Prop) =
      fun ρ ↦ (∀ a b, 0 ≤ ρ a b) ∧ (∀ a, ρ a a = 0) ∧ (∀ a b, ρ a b = ρ b a) ∧
        (∀ a b c, ρ a c ≤ ρ a b + ρ b c) := by
  rfl

/-- Characterization of `IsSemimetric`. -/
@[simp]
theorem isSemimetric_iff {Θ : Type*} {ρ : Θ → Θ → ℝ} :
    IsSemimetric ρ ↔ (∀ a b, 0 ≤ ρ a b) ∧ (∀ a, ρ a a = 0) ∧ (∀ a b, ρ a b = ρ b a) ∧
      (∀ a b c, ρ a c ≤ ρ a b + ρ b c) := by
  rfl

/-- The distance function of any pseudometric space is a semimetric. -/
theorem isSemimetric_dist {Θ : Type*} [PseudoMetricSpace Θ] :
    IsSemimetric (dist : Θ → Θ → ℝ) :=
  ⟨fun _ _ ↦ dist_nonneg, dist_self, dist_comm, dist_triangle⟩

/-! ### Extended-Real and Real Minimax Risk -/

/-- Extended-real minimax risk over all estimators `est : Z → Θ` whose loss `z ↦ L (est z) θ` is
measurable for every `θ : Θ`. -/
noncomputable def minimaxRiskENNReal {Θ Z : Type*} [MeasurableSpace Z]
    (P : Θ → Measure Z) (L : Θ → Θ → ℝ) : ℝ≥0∞ :=
  ⨅ (est : Z → Θ) (_ : ∀ θ : Θ, Measurable (fun z ↦ L (est z) θ)),
    ⨆ θ : Θ, ∫⁻ z, ENNReal.ofReal (L (est z) θ) ∂(P θ)

/-- Unapplied definitional unfolding of `minimaxRiskENNReal`. -/
theorem minimaxRiskENNReal_def {Θ Z : Type*} [MeasurableSpace Z] :
    (minimaxRiskENNReal : (Θ → Measure Z) → (Θ → Θ → ℝ) → ℝ≥0∞) =
      fun P L ↦ ⨅ (est : Z → Θ) (_ : ∀ θ : Θ, Measurable (fun z ↦ L (est z) θ)),
        ⨆ θ : Θ, ∫⁻ z, ENNReal.ofReal (L (est z) θ) ∂(P θ) := by
  rfl

/-- Applied definitional unfolding of `minimaxRiskENNReal`. -/
theorem minimaxRiskENNReal_apply {Θ Z : Type*} [MeasurableSpace Z]
    (P : Θ → Measure Z) (L : Θ → Θ → ℝ) :
    minimaxRiskENNReal P L =
      ⨅ (est : Z → Θ) (_ : ∀ θ : Θ, Measurable (fun z ↦ L (est z) θ)),
        ⨆ θ : Θ, ∫⁻ z, ENNReal.ofReal (L (est z) θ) ∂(P θ) := by
  rfl

/-- Real-valued minimax risk, obtained as the `.toReal` projection of `minimaxRiskENNReal`. -/
noncomputable def minimaxRisk {Θ Z : Type*} [MeasurableSpace Z]
    (P : Θ → Measure Z) (L : Θ → Θ → ℝ) : ℝ :=
  (minimaxRiskENNReal P L).toReal

/-- Unapplied definitional unfolding of `minimaxRisk`. -/
theorem minimaxRisk_def {Θ Z : Type*} [MeasurableSpace Z] :
    (minimaxRisk : (Θ → Measure Z) → (Θ → Θ → ℝ) → ℝ) =
      fun P L ↦ (minimaxRiskENNReal P L).toReal := by
  rfl

/-- Applied definitional unfolding of `minimaxRisk`. -/
@[simp]
theorem minimaxRisk_apply {Θ Z : Type*} [MeasurableSpace Z]
    (P : Θ → Measure Z) (L : Θ → Θ → ℝ) :
    minimaxRisk P L = (minimaxRiskENNReal P L).toReal := by
  rfl

/-- The real-valued minimax risk is always nonnegative. -/
theorem minimaxRisk_nonneg {Θ Z : Type*} [MeasurableSpace Z]
    (P : Θ → Measure Z) (L : Θ → Θ → ℝ) :
    0 ≤ minimaxRisk P L :=
  ENNReal.toReal_nonneg

/-- Any loss-measurable estimator yields an upper bound on `minimaxRiskENNReal`. -/
theorem minimaxRiskENNReal_le_of_estimator {Θ Z : Type*} [MeasurableSpace Z]
    (P : Θ → Measure Z) (L : Θ → Θ → ℝ) (est : Z → Θ)
    (hmeas : ∀ θ : Θ, Measurable (fun z ↦ L (est z) θ)) :
    minimaxRiskENNReal P L ≤ ⨆ θ : Θ, ∫⁻ z, ENNReal.ofReal (L (est z) θ) ∂(P θ) := by
  rw [minimaxRiskENNReal_apply]
  exact iInf₂_le est hmeas

/-- Any loss-measurable estimator with uniformly bounded risk certifies finiteness of
`minimaxRiskENNReal`. -/
theorem minimaxRiskENNReal_ne_top_of_estimator {Θ Z : Type*} [MeasurableSpace Z]
    (P : Θ → Measure Z) (L : Θ → Θ → ℝ) (est : Z → Θ)
    (hmeas : ∀ θ : Θ, Measurable (fun z ↦ L (est z) θ)) {B : ℝ}
    (hbound : ∀ θ : Θ, ∫⁻ z, ENNReal.ofReal (L (est z) θ) ∂(P θ) ≤ ENNReal.ofReal B) :
    minimaxRiskENNReal P L ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((minimaxRiskENNReal_le_of_estimator P L est hmeas).trans (iSup_le hbound))

/-- Any loss-measurable estimator with worst-case risk at most `B ≥ 0` bounds `minimaxRisk`
above by `B`. -/
theorem minimaxRisk_le_of_estimator {Θ Z : Type*} [MeasurableSpace Z]
    (P : Θ → Measure Z) (L : Θ → Θ → ℝ) (est : Z → Θ)
    (hmeas : ∀ θ : Θ, Measurable (fun z ↦ L (est z) θ)) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ θ : Θ, ∫⁻ z, ENNReal.ofReal (L (est z) θ) ∂(P θ) ≤ ENNReal.ofReal B) :
    minimaxRisk P L ≤ B := by
  have hle : minimaxRiskENNReal P L ≤ ENNReal.ofReal B :=
    (minimaxRiskENNReal_le_of_estimator P L est hmeas).trans (iSup_le hbound)
  rw [minimaxRisk_apply, ← ENNReal.toReal_ofReal hB]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

/-- Converting an `ℝ≥0∞` minimax lower bound to `ℝ` under finiteness of `minimaxRiskENNReal`. -/
theorem le_minimaxRisk_of_ennreal {Θ Z : Type*} [MeasurableSpace Z]
    {P : Θ → Measure Z} {L : Θ → Θ → ℝ} {c : ℝ}
    (hfin : minimaxRiskENNReal P L ≠ ⊤) (h : ENNReal.ofReal c ≤ minimaxRiskENNReal P L) :
    c ≤ minimaxRisk P L := by
  by_cases hc : 0 ≤ c
  · rw [minimaxRisk_apply, ← ENNReal.toReal_ofReal hc]
    exact ENNReal.toReal_mono hfin h
  · exact le_trans (le_of_not_ge hc) (minimaxRisk_nonneg P L)

/-! ### Private Separation Helpers -/

private lemma lt_of_Phi_lt {Θ : Type*} {ρ : Θ → Θ → ℝ} {Φ : ℝ → ℝ} {δ : ℝ}
    (hρ : IsSemimetric ρ) (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) (hδ : 0 < δ)
    {a b : Θ} (h : Φ (ρ a b) < Φ δ) : ρ a b < δ := by
  by_contra hle
  push Not at hle
  exact not_le_of_gt h (hΦ_mono hδ.le (hρ.1 a b) hle)

private lemma Phi_le_of_sublevel_sep {Θ : Type*} {ρ : Θ → Θ → ℝ} {Φ : ℝ → ℝ} {δ : ℝ}
    (hρ : IsSemimetric ρ) (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) (hδ : 0 < δ)
    {a θ₀ θ₁ : Θ} (hsep : 2 * δ ≤ ρ θ₀ θ₁) (h : Φ (ρ a θ₀) < Φ δ) :
    Φ δ ≤ Φ (ρ a θ₁) := by
  have hlt : ρ a θ₀ < δ := lt_of_Phi_lt hρ hΦ_mono hδ h
  have htri : ρ θ₀ θ₁ ≤ ρ θ₀ a + ρ a θ₁ := hρ.2.2.2 θ₀ a θ₁
  have hsymm : ρ θ₀ a = ρ a θ₀ := hρ.2.2.1 θ₀ a
  have hge : δ ≤ ρ a θ₁ := by linarith
  exact hΦ_mono hδ.le (hρ.1 a θ₁) hge

private lemma lintegral_ofReal_ge_mul_measure {Z : Type*} [MeasurableSpace Z]
    {μ : Measure Z} {f : Z → ℝ} {c : ℝ} {A : Set Z}
    (hA : MeasurableSet A) (hf : ∀ z ∈ A, c ≤ f z) :
    ENNReal.ofReal c * μ A ≤ ∫⁻ z, ENNReal.ofReal (f z) ∂μ := by
  calc ENNReal.ofReal c * μ A
      = ∫⁻ z, A.indicator (fun _ ↦ ENNReal.ofReal c) z ∂μ := by
        rw [lintegral_indicator_const hA]
    _ ≤ ∫⁻ z, ENNReal.ofReal (f z) ∂μ := by
        refine lintegral_mono fun z ↦ ?_
        by_cases hz : z ∈ A
        · rw [Set.indicator_of_mem hz]
          exact ENNReal.ofReal_le_ofReal (hf z hz)
        · rw [Set.indicator_of_notMem hz]
          exact zero_le

/-! ### Le Cam Two-Point Lower Bounds -/

/-- **Le Cam's two-point total-variation minimax lower bound (`ℝ≥0∞` form)**. -/
theorem leCam_twoPoint_lowerBound_ennreal {Θ Z : Type*} [MeasurableSpace Z]
    (P : Θ → Measure Z) [∀ θ, IsProbabilityMeasure (P θ)]
    (ρ : Θ → Θ → ℝ) (hρ : IsSemimetric ρ)
    (Φ : ℝ → ℝ) (hΦ_mono : MonotoneOn Φ (Set.Ici 0))
    {δ : ℝ} (hΦδ : 0 ≤ Φ δ) (hδ : 0 < δ)
    {θ₀ θ₁ : Θ} (hsep : 2 * δ ≤ ρ θ₀ θ₁) :
    ENNReal.ofReal ((Φ δ / 2) * (1 - probTvDist (P θ₀) (P θ₁))) ≤
      minimaxRiskENNReal P (fun a b ↦ Φ (ρ a b)) := by
  rw [minimaxRiskENNReal_apply]
  refine le_iInf fun est ↦ le_iInf fun hmeas ↦ ?_
  set M := ⨆ θ : Θ, ∫⁻ z, ENNReal.ofReal (Φ (ρ (est z) θ)) ∂(P θ)
  let A₀ : Set Z := {z : Z | Φ (ρ (est z) θ₀) < Φ δ}
  have hA₀ : MeasurableSet A₀ := hmeas θ₀ measurableSet_Iio
  have h0 : ENNReal.ofReal (Φ δ) * (P θ₀) A₀ᶜ ≤ M :=
    (lintegral_ofReal_ge_mul_measure hA₀.compl fun z hz ↦ not_lt.mp hz).trans
      (le_iSup (fun θ ↦ ∫⁻ z, ENNReal.ofReal (Φ (ρ (est z) θ)) ∂(P θ)) θ₀)
  have h1 : ENNReal.ofReal (Φ δ) * (P θ₁) A₀ ≤ M :=
    (lintegral_ofReal_ge_mul_measure hA₀ fun z hz ↦
      Phi_le_of_sublevel_sep hρ hΦ_mono hδ hsep hz).trans
      (le_iSup (fun θ ↦ ∫⁻ z, ENNReal.ofReal (Φ (ρ (est z) θ)) ∂(P θ)) θ₁)
  have htv_real :
      1 - probTvDist (P θ₀) (P θ₁) ≤ (P θ₀).real A₀ᶜ + (P θ₁).real A₀ := by
    rw [measureReal_compl hA₀, probReal_univ]
    have habs := abs_measureReal_sub_le_probTvDist (P θ₀) (P θ₁) hA₀
    linarith [le_abs_self ((P θ₀).real A₀ - (P θ₁).real A₀)]
  have hsum_le : ENNReal.ofReal (Φ δ * (1 - probTvDist (P θ₀) (P θ₁))) ≤ 2 * M := by
    calc ENNReal.ofReal (Φ δ * (1 - probTvDist (P θ₀) (P θ₁)))
        ≤ ENNReal.ofReal (Φ δ * ((P θ₀).real A₀ᶜ + (P θ₁).real A₀)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left htv_real hΦδ)
      _ = ENNReal.ofReal (Φ δ) * ((P θ₀) A₀ᶜ + (P θ₁) A₀) := by
          rw [ENNReal.ofReal_mul hΦδ,
            ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg,
            ofReal_measureReal (measure_ne_top (P θ₀) A₀ᶜ),
            ofReal_measureReal (measure_ne_top (P θ₁) A₀)]
      _ = ENNReal.ofReal (Φ δ) * (P θ₀) A₀ᶜ + ENNReal.ofReal (Φ δ) * (P θ₁) A₀ :=
          mul_add _ _ _
      _ ≤ M + M := add_le_add h0 h1
      _ = 2 * M := (two_mul M).symm
  have hmul : 2 * ENNReal.ofReal ((Φ δ / 2) * (1 - probTvDist (P θ₀) (P θ₁))) =
      ENNReal.ofReal (Φ δ * (1 - probTvDist (P θ₀) (P θ₁))) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
    congr 1; ring
  rw [← hmul] at hsum_le
  exact (ENNReal.mul_le_mul_iff_right (by positivity : (2 : ℝ≥0∞) ≠ 0)
    ENNReal.ofNat_ne_top).1 hsum_le

/-- **Le Cam's two-point total-variation minimax lower bound (`ℝ` form)**. -/
theorem leCam_twoPoint_lowerBound {Θ Z : Type*} [MeasurableSpace Z]
    (P : Θ → Measure Z) [∀ θ, IsProbabilityMeasure (P θ)]
    (ρ : Θ → Θ → ℝ) (hρ : IsSemimetric ρ)
    (Φ : ℝ → ℝ) (hΦ_mono : MonotoneOn Φ (Set.Ici 0))
    {δ : ℝ} (hΦδ : 0 ≤ Φ δ) (hδ : 0 < δ)
    {θ₀ θ₁ : Θ} (hsep : 2 * δ ≤ ρ θ₀ θ₁)
    (hfin : minimaxRiskENNReal P (fun a b ↦ Φ (ρ a b)) ≠ ⊤) :
    (Φ δ / 2) * (1 - probTvDist (P θ₀) (P θ₁)) ≤
      minimaxRisk P (fun a b ↦ Φ (ρ a b)) :=
  le_minimaxRisk_of_ennreal hfin
    (leCam_twoPoint_lowerBound_ennreal P ρ hρ Φ hΦ_mono hΦδ hδ hsep)

/-- **Le Cam's two-point Pinsker/KL minimax lower bound (`ℝ≥0∞` form)**. -/
theorem leCam_twoPoint_kl_lowerBound_ennreal {Θ Z : Type*} [MeasurableSpace Z]
    (P : Θ → Measure Z) [∀ θ, IsProbabilityMeasure (P θ)]
    (ρ : Θ → Θ → ℝ) (hρ : IsSemimetric ρ)
    (Φ : ℝ → ℝ) (hΦ_mono : MonotoneOn Φ (Set.Ici 0))
    {δ : ℝ} (hΦδ : 0 ≤ Φ δ) (hδ : 0 < δ)
    {θ₀ θ₁ : Θ} (hsep : 2 * δ ≤ ρ θ₀ θ₁)
    (hkl : klDiv (P θ₀) (P θ₁) ≠ ⊤) :
    ENNReal.ofReal ((Φ δ / 2) * (1 - Real.sqrt ((klDiv (P θ₀) (P θ₁)).toReal / 2))) ≤
      minimaxRiskENNReal P (fun a b ↦ Φ (ρ a b)) := by
  have hp : probTvDist (P θ₀) (P θ₁) ≤ Real.sqrt ((klDiv (P θ₀) (P θ₁)).toReal / 2) :=
    probTvDist_le_sqrt_half_klDiv hkl
  have hle : (Φ δ / 2) * (1 - Real.sqrt ((klDiv (P θ₀) (P θ₁)).toReal / 2)) ≤
      (Φ δ / 2) * (1 - probTvDist (P θ₀) (P θ₁)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact (ENNReal.ofReal_le_ofReal hle).trans
    (leCam_twoPoint_lowerBound_ennreal P ρ hρ Φ hΦ_mono hΦδ hδ hsep)

/-- **Le Cam's two-point Pinsker/KL minimax lower bound (`ℝ` form)**. -/
theorem leCam_twoPoint_kl_lowerBound {Θ Z : Type*} [MeasurableSpace Z]
    (P : Θ → Measure Z) [∀ θ, IsProbabilityMeasure (P θ)]
    (ρ : Θ → Θ → ℝ) (hρ : IsSemimetric ρ)
    (Φ : ℝ → ℝ) (hΦ_mono : MonotoneOn Φ (Set.Ici 0))
    {δ : ℝ} (hΦδ : 0 ≤ Φ δ) (hδ : 0 < δ)
    {θ₀ θ₁ : Θ} (hsep : 2 * δ ≤ ρ θ₀ θ₁)
    (hkl : klDiv (P θ₀) (P θ₁) ≠ ⊤)
    (hfin : minimaxRiskENNReal P (fun a b ↦ Φ (ρ a b)) ≠ ⊤) :
    (Φ δ / 2) * (1 - Real.sqrt ((klDiv (P θ₀) (P θ₁)).toReal / 2)) ≤
      minimaxRisk P (fun a b ↦ Φ (ρ a b)) :=
  le_minimaxRisk_of_ennreal hfin
    (leCam_twoPoint_kl_lowerBound_ennreal P ρ hρ Φ hΦ_mono hΦδ hδ hsep hkl)

/-! ### Fano's Minimax Lower Bounds -/

/-- **Fano's minimax lower bound (`ℝ≥0∞` form)** for a `2 * δ`-separated finite packing `S` and
reference measure `Q`. -/
theorem fano_minimax_lowerBound_ennreal {Θ Z : Type*} [MeasurableSpace Z]
    (P : Θ → Measure Z) [∀ θ, IsProbabilityMeasure (P θ)]
    (Q : Measure Z) [IsProbabilityMeasure Q]
    (ρ : Θ → Θ → ℝ) (hρ : IsSemimetric ρ)
    (Φ : ℝ → ℝ) (hΦ_mono : MonotoneOn Φ (Set.Ici 0))
    {δ : ℝ} (hΦδ : 0 ≤ Φ δ) (hδ : 0 < δ)
    (S : Finset Θ) (hM : 2 ≤ S.card)
    (hSep : (S : Set Θ).Pairwise (fun a b ↦ 2 * δ ≤ ρ a b))
    (hkl : ∀ θ ∈ S, klDiv (P θ) Q ≠ ⊤) :
    ENNReal.ofReal (Φ δ * (1 -
      ((∑ θ ∈ S, (klDiv (P θ) Q).toReal) / S.card + Real.log 2) / Real.log S.card)) ≤
      minimaxRiskENNReal P (fun a b ↦ Φ (ρ a b)) := by
  rw [minimaxRiskENNReal_apply]
  refine le_iInf fun est ↦ le_iInf fun hmeas ↦ ?_
  set M := ⨆ θ : Θ, ∫⁻ z, ENNReal.ofReal (Φ (ρ (est z) θ)) ∂(P θ)
  let A : Θ → Set Z := fun θ ↦ {z : Z | Φ (ρ (est z) θ) < Φ δ}
  have hA_meas : ∀ θ ∈ S, MeasurableSet (A θ) := fun θ _ ↦ hmeas θ measurableSet_Iio
  have hA_disj : (S : Set Θ).PairwiseDisjoint A := by
    intro θ₁ hθ₁ θ₂ hθ₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz₁ hz₂
    have hge := Phi_le_of_sublevel_sep hρ hΦ_mono hδ (hSep hθ₁ hθ₂ hne) hz₁
    exact not_lt_of_ge hge hz₂
  have hfano := one_sub_avg_klDiv_add_log_two_div_log_le hM hA_disj hA_meas
    (fun θ _ ↦ inferInstance) Q hkl
  have hcard_pos : (0 : ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
  have hmiss : 1 - (∑ θ ∈ S, (P θ).real (A θ)) / S.card =
      (∑ θ ∈ S, (P θ).real (A θ)ᶜ) / S.card := by
    have hcompl : ∀ θ ∈ S, (P θ).real (A θ)ᶜ = 1 - (P θ).real (A θ) := fun θ hθ ↦ by
      rw [measureReal_compl (hA_meas θ hθ), probReal_univ]
    rw [Finset.sum_congr rfl hcompl, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one, sub_div, div_self hcard_pos.ne']
  have havg_le : (S.card : ℝ≥0∞) *
      ENNReal.ofReal (Φ δ * ((∑ θ ∈ S, (P θ).real (A θ)ᶜ) / S.card)) ≤
      (S.card : ℝ≥0∞) * M := by
    have hmul : (S.card : ℝ≥0∞) *
        ENNReal.ofReal (Φ δ * ((∑ θ ∈ S, (P θ).real (A θ)ᶜ) / S.card)) =
        ∑ θ ∈ S, ENNReal.ofReal (Φ δ) * (P θ) (A θ)ᶜ := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg S.card)]
      have hring : (S.card : ℝ) * (Φ δ * ((∑ θ ∈ S, (P θ).real (A θ)ᶜ) / S.card)) =
          ∑ θ ∈ S, Φ δ * (P θ).real (A θ)ᶜ := by
        rw [← Finset.mul_sum]; field_simp [hcard_pos.ne']
      rw [hring, ENNReal.ofReal_sum_of_nonneg (fun θ _ ↦ mul_nonneg hΦδ measureReal_nonneg)]
      refine Finset.sum_congr rfl fun θ _ ↦ ?_
      rw [ENNReal.ofReal_mul hΦδ, ofReal_measureReal (measure_ne_top (P θ) (A θ)ᶜ)]
    rw [hmul]
    calc ∑ θ ∈ S, ENNReal.ofReal (Φ δ) * (P θ) (A θ)ᶜ
        ≤ ∑ θ ∈ S, ∫⁻ z, ENNReal.ofReal (Φ (ρ (est z) θ)) ∂(P θ) :=
          Finset.sum_le_sum fun θ hθ ↦
            lintegral_ofReal_ge_mul_measure (hA_meas θ hθ).compl fun z hz ↦ not_lt.mp hz
      _ ≤ ∑ _θ ∈ S, M :=
          Finset.sum_le_sum fun θ _ ↦
            le_iSup (fun θ' ↦ ∫⁻ z, ENNReal.ofReal (Φ (ρ (est z) θ')) ∂(P θ')) θ
      _ = (S.card : ℝ≥0∞) * M := by simp
  have hM_ge : ENNReal.ofReal (Φ δ * ((∑ θ ∈ S, (P θ).real (A θ)ᶜ) / S.card)) ≤ M :=
    (ENNReal.mul_le_mul_iff_right (by positivity : (S.card : ℝ≥0∞) ≠ 0)
      (ENNReal.natCast_ne_top _)).1 havg_le
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hmiss ▸ hfano) hΦδ)).trans hM_ge

/-- **Fano's minimax lower bound (`ℝ` form)** under finiteness of `minimaxRiskENNReal`. -/
theorem fano_minimax_lowerBound {Θ Z : Type*} [MeasurableSpace Z]
    (P : Θ → Measure Z) [∀ θ, IsProbabilityMeasure (P θ)]
    (Q : Measure Z) [IsProbabilityMeasure Q]
    (ρ : Θ → Θ → ℝ) (hρ : IsSemimetric ρ)
    (Φ : ℝ → ℝ) (hΦ_mono : MonotoneOn Φ (Set.Ici 0))
    {δ : ℝ} (hΦδ : 0 ≤ Φ δ) (hδ : 0 < δ)
    (S : Finset Θ) (hM : 2 ≤ S.card)
    (hSep : (S : Set Θ).Pairwise (fun a b ↦ 2 * δ ≤ ρ a b))
    (hkl : ∀ θ ∈ S, klDiv (P θ) Q ≠ ⊤)
    (hfin : minimaxRiskENNReal P (fun a b ↦ Φ (ρ a b)) ≠ ⊤) :
    Φ δ * (1 - ((∑ θ ∈ S, (klDiv (P θ) Q).toReal) / S.card + Real.log 2) / Real.log S.card) ≤
      minimaxRisk P (fun a b ↦ Φ (ρ a b)) :=
  le_minimaxRisk_of_ennreal hfin
    (fano_minimax_lowerBound_ennreal P Q ρ hρ Φ hΦ_mono hΦδ hδ S hM hSep hkl)

/-- **Fano's minimax lower bound for squared semimetric loss (`ℝ≥0∞` form)**. -/
theorem fano_minimax_sq_lowerBound_ennreal {Θ Z : Type*} [MeasurableSpace Z]
    (P : Θ → Measure Z) [∀ θ, IsProbabilityMeasure (P θ)]
    (Q : Measure Z) [IsProbabilityMeasure Q]
    (ρ : Θ → Θ → ℝ) (hρ : IsSemimetric ρ)
    {δ : ℝ} (hδ : 0 < δ)
    (S : Finset Θ) (hM : 2 ≤ S.card)
    (hSep : (S : Set Θ).Pairwise (fun a b ↦ 2 * δ ≤ ρ a b))
    (hkl : ∀ θ ∈ S, klDiv (P θ) Q ≠ ⊤) :
    ENNReal.ofReal (δ ^ 2 * (1 -
      ((∑ θ ∈ S, (klDiv (P θ) Q).toReal) / S.card + Real.log 2) / Real.log S.card)) ≤
      minimaxRiskENNReal P (fun a b ↦ ρ a b ^ 2) :=
  fano_minimax_lowerBound_ennreal P Q ρ hρ (fun r ↦ r ^ 2)
    (fun _ hx _ _ hxy ↦ pow_le_pow_left₀ hx hxy 2) (sq_nonneg δ) hδ S hM hSep hkl

/-- **Fano's minimax lower bound for squared semimetric loss (`ℝ` form)**. -/
theorem fano_minimax_sq_lowerBound {Θ Z : Type*} [MeasurableSpace Z]
    (P : Θ → Measure Z) [∀ θ, IsProbabilityMeasure (P θ)]
    (Q : Measure Z) [IsProbabilityMeasure Q]
    (ρ : Θ → Θ → ℝ) (hρ : IsSemimetric ρ)
    {δ : ℝ} (hδ : 0 < δ)
    (S : Finset Θ) (hM : 2 ≤ S.card)
    (hSep : (S : Set Θ).Pairwise (fun a b ↦ 2 * δ ≤ ρ a b))
    (hkl : ∀ θ ∈ S, klDiv (P θ) Q ≠ ⊤)
    (hfin : minimaxRiskENNReal P (fun a b ↦ ρ a b ^ 2) ≠ ⊤) :
    δ ^ 2 * (1 - ((∑ θ ∈ S, (klDiv (P θ) Q).toReal) / S.card + Real.log 2) / Real.log S.card) ≤
      minimaxRisk P (fun a b ↦ ρ a b ^ 2) :=
  le_minimaxRisk_of_ennreal hfin
    (fano_minimax_sq_lowerBound_ennreal P Q ρ hρ hδ S hM hSep hkl)

/-! ### Assouad's Hypercube Lower Bounds -/

private lemma exists_measurable_hamming_decoder {m : ℕ} {Θ Z : Type*} [MeasurableSpace Z]
    (θ : (Fin m → Bool) → Θ) (ψ : Θ → Fin m → Bool) (L : Θ → Θ → ℝ) (τ : ℝ)
    (hsep : ∀ (a : Θ) (v : Fin m → Bool),
      2 * τ * ∑ j : Fin m, (if ψ a j ≠ v j then (1 : ℝ) else 0) ≤ L a (θ v))
    (est : Z → Θ) (hmeas : ∀ v : Fin m → Bool, Measurable (fun z ↦ L (est z) (θ v))) :
    ∃ uHat : Z → Fin m → Bool, Measurable uHat ∧
      ∀ (z : Z) (v : Fin m → Bool),
        2 * τ * ∑ j : Fin m, (if uHat z j ≠ v j then (1 : ℝ) else 0) ≤ L (est z) (θ v) := by
  classical
  let N : ℕ := Fintype.card (Fin m → Bool)
  let e : (Fin m → Bool) ≃ Fin N := Fintype.equivFin (Fin m → Bool)
  let good : Z → ℕ → Prop := fun z k ↦
    ∃ hk : k < N, ∀ v : Fin m → Bool,
      2 * τ * ∑ j : Fin m, (if e.symm ⟨k, hk⟩ j ≠ v j then (1 : ℝ) else 0) ≤ L (est z) (θ v)
  have hex : ∀ z : Z, ∃ k : ℕ, good z k := fun z ↦ by
    refine ⟨(e (ψ (est z))).val, (e (ψ (est z))).isLt, fun v ↦ ?_⟩
    simpa [Fin.eta, e.symm_apply_apply] using hsep (est z) v
  let idx : Z → ℕ := fun z ↦ Nat.find (hex z)
  let uHat : Z → Fin m → Bool := fun z ↦ e.symm ⟨idx z, (Nat.find_spec (hex z)).1⟩
  have hgood_meas : ∀ k : ℕ, MeasurableSet {z : Z | good z k} := fun k ↦ by
    by_cases hk : k < N
    · have hset : {z : Z | good z k} =
          ⋂ v : Fin m → Bool,
            {z : Z | 2 * τ * ∑ j : Fin m, (if e.symm ⟨k, hk⟩ j ≠ v j then (1 : ℝ) else 0) ≤
              L (est z) (θ v)} := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, good]
        exact ⟨fun ⟨_, h⟩ v ↦ h v, fun h ↦ ⟨hk, h⟩⟩
      rw [hset]
      exact MeasurableSet.iInter fun v ↦ measurableSet_le measurable_const (hmeas v)
    · have hset : {z : Z | good z k} = ∅ := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, good]
        exact fun ⟨hk', _⟩ ↦ hk hk'
      rw [hset]
      exact MeasurableSet.empty
  have hidx_meas : ∀ k : ℕ, MeasurableSet {z : Z | idx z = k} := fun k ↦ by
    have hset : {z : Z | idx z = k} =
        {z : Z | good z k} ∩ ⋂ (i : ℕ) (_ : i < k), {z : Z | ¬ good z i} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, idx, Nat.find_eq_iff]
    rw [hset]
    exact (hgood_meas k).inter
      (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ (hgood_meas i).compl)
  have hu_meas : ∀ u : Fin m → Bool, MeasurableSet {z : Z | uHat z = u} := fun u ↦ by
    have hset : {z : Z | uHat z = u} = {z : Z | idx z = (e u).val} := by
      ext z
      simp only [Set.mem_ofPred_eq, uHat]
      constructor
      · intro h
        have h' := congrArg (fun w ↦ (e w).val) h
        simpa [e.apply_symm_apply] using h'
      · intro h
        have hfin : (⟨idx z, (Nat.find_spec (hex z)).1⟩ : Fin N) = e u := Fin.ext h
        rw [hfin, e.symm_apply_apply]
    rw [hset]
    exact hidx_meas (e u).val
  have huHat_meas : Measurable uHat := by
    rw [measurable_pi_iff]
    intro j s _
    have hpre : (fun z ↦ uHat z j) ⁻¹' s =
        ⋃ u ∈ Finset.univ.filter (fun u : Fin m → Bool ↦ u j ∈ s), {z : Z | uHat z = u} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq, exists_prop]
      exact ⟨fun hz ↦ ⟨uHat z, hz, rfl⟩, fun ⟨u, hus, hueq⟩ ↦ hueq ▸ hus⟩
    rw [hpre]
    exact Finset.measurableSet_biUnion _ fun u _ ↦ hu_meas u
  exact ⟨uHat, huHat_meas, fun z v ↦ (Nat.find_spec (hex z)).2 v⟩

private lemma sum_hypercube_pair_ennreal {m : ℕ} (j : Fin m) (f : (Fin m → Bool) → ℝ≥0∞) :
    (∑ v : Fin m → Bool, f v) =
      ∑ v ∈ Finset.univ.filter (fun v : Fin m → Bool ↦ v j = false),
        (f v + f (hypercubeFlip v j)) := by
  set H₀ := Finset.univ.filter (fun v : Fin m → Bool ↦ v j = false)
  set H₁ := Finset.univ.filter (fun v : Fin m → Bool ↦ ¬ v j = false)
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun v : Fin m → Bool ↦ v j = false) f).symm
  have hbij : ∑ w ∈ H₁, f w = ∑ v ∈ H₀, f (hypercubeFlip v j) := by
    refine (Finset.sum_nbij' (fun v ↦ hypercubeFlip v j) (fun w ↦ hypercubeFlip w j)
      ?_ ?_ ?_ ?_ ?_).symm
    · intro v hv
      simp only [H₀, H₁, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      simp [hv]
    · intro w hw
      simp only [H₀, H₁, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rw [Bool.not_eq_false] at hw
      simp [hw]
    · exact fun v _ ↦ hypercubeFlip_hypercubeFlip v j
    · exact fun w _ ↦ hypercubeFlip_hypercubeFlip w j
    · exact fun _ _ ↦ rfl
  rw [hsplit, hbij, Finset.sum_add_distrib]

private lemma two_mul_card_hypercube_false {m : ℕ} (j : Fin m) :
    2 * (Finset.univ.filter (fun v : Fin m → Bool ↦ v j = false)).card = 2 ^ m := by
  have h := sum_hypercube_pair_ennreal j (fun _ ↦ (1 : ℝ≥0∞))
  have hrhs :
      (∑ _v ∈ Finset.univ.filter (fun v : Fin m → Bool ↦ v j = false), ((1 : ℝ≥0∞) + 1)) =
        ((2 * (Finset.univ.filter (fun v : Fin m → Bool ↦ v j = false)).card : ℕ) : ℝ≥0∞) := by
    rw [Finset.sum_const, nsmul_eq_mul, one_add_one_eq_two, mul_comm, Nat.cast_mul, Nat.cast_ofNat]
  rw [show (∑ _v : Fin m → Bool, (1 : ℝ≥0∞)) = ((2 ^ m : ℕ) : ℝ≥0∞) by simp, hrhs] at h
  exact_mod_cast h.symm

/-- **Assouad's hypercube minimax lower bound (`ℝ≥0∞` form)**: under additive Hamming separation
`2 * τ * ∑ j, 1_{ψ a j ≠ v j} ≤ L a (θ v)`, the minimax risk is bounded below by
`m * τ * min_{v, j} (1 - probTvDist (P (θ v)) (P (θ (hypercubeFlip v j))))`. -/
theorem assouad_hypercube_lowerBound_ennreal {m : ℕ} (hm : 1 ≤ m)
    {Θ Z : Type*} [MeasurableSpace Z]
    (P : Θ → Measure Z) [∀ θ, IsProbabilityMeasure (P θ)]
    (θ : (Fin m → Bool) → Θ) (ψ : Θ → Fin m → Bool)
    (L : Θ → Θ → ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hsep : ∀ (a : Θ) (v : Fin m → Bool),
      2 * τ * ∑ j : Fin m, (if ψ a j ≠ v j then (1 : ℝ) else 0) ≤ L a (θ v)) :
    ENNReal.ofReal ((m : ℝ) * τ * assouadMinOneSubTV hm (fun v ↦ P (θ v))) ≤
      minimaxRiskENNReal P L := by
  rw [minimaxRiskENNReal_apply]
  refine le_iInf fun est ↦ le_iInf fun hmeas ↦ ?_
  set M := ⨆ a : Θ, ∫⁻ z, ENNReal.ofReal (L (est z) a) ∂(P a)
  set γ := assouadMinOneSubTV hm (fun v ↦ P (θ v))
  obtain ⟨uHat, huHat_meas, huHat_sep⟩ :=
    exists_measurable_hamming_decoder θ ψ L τ hsep est (fun v ↦ hmeas (θ v))
  let A : Fin m → Bool → Set Z := fun j b ↦ {z : Z | uHat z j ≠ b}
  have hA_meas : ∀ j b, MeasurableSet (A j b) := fun j b ↦
    ((measurable_pi_apply j).comp huHat_meas) (measurableSet_singleton b).compl
  have hA_true : ∀ j, A j true = (A j false)ᶜ := fun j ↦ by ext z; simp [A]
  have hpt : ∀ (v : Fin m → Bool) (z : Z),
      ∑ j : Fin m, (A j (v j)).indicator (fun _ ↦ ENNReal.ofReal (2 * τ)) z ≤
        ENNReal.ofReal (L (est z) (θ v)) := fun v z ↦ by
    have hsum :
        ∑ j : Fin m, (A j (v j)).indicator (fun _ ↦ ENNReal.ofReal (2 * τ)) z =
          ENNReal.ofReal (2 * τ * ∑ j : Fin m, if uHat z j ≠ v j then (1 : ℝ) else 0) := by
      have hterm : ∀ j : Fin m,
          (A j (v j)).indicator (fun _ ↦ ENNReal.ofReal (2 * τ)) z =
            ENNReal.ofReal (if uHat z j ≠ v j then 2 * τ else 0) := fun j ↦ by
        by_cases hj : z ∈ A j (v j)
        · have hj' : uHat z j ≠ v j := hj
          simp [Set.indicator_of_mem hj, hj']
        · have hj' : ¬ uHat z j ≠ v j := hj
          simp [Set.indicator_of_notMem hj, hj']
      simp_rw [hterm]
      rw [← ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
        (fun j _ ↦ by split_ifs <;> positivity), Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    rw [hsum]
    exact ENNReal.ofReal_le_ofReal (huHat_sep z v)
  have hpair : ∀ (j : Fin m) (v : Fin m → Bool), v j = false →
      ENNReal.ofReal (2 * τ * γ) ≤
        ENNReal.ofReal (2 * τ) * (P (θ v)) (A j (v j)) +
          ENNReal.ofReal (2 * τ) *
            (P (θ (hypercubeFlip v j))) (A j (hypercubeFlip v j j)) := by
    intro j v hvj
    have h2τ : 0 ≤ 2 * τ := by positivity
    rw [hvj, hypercubeFlip_self, hvj, Bool.not_false, hA_true j,
      ← ofReal_measureReal (measure_ne_top (P (θ v)) (A j false)),
      ← ofReal_measureReal (measure_ne_top (P (θ (hypercubeFlip v j))) (A j false)ᶜ),
      ← ENNReal.ofReal_mul h2τ, ← ENNReal.ofReal_mul h2τ,
      ← ENNReal.ofReal_add (mul_nonneg h2τ measureReal_nonneg)
        (mul_nonneg h2τ measureReal_nonneg),
      ← mul_add]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ h2τ)
    rw [measureReal_compl (hA_meas j false), probReal_univ]
    have hsub := abs_measureReal_sub_le_probTvDist (P (θ v)) (P (θ (hypercubeFlip v j)))
      (hA_meas j false)
    have hγ := assouadMinOneSubTV_le hm (fun w ↦ P (θ w)) j v
    linarith [neg_le_abs ((P (θ v)).real (A j false) -
      (P (θ (hypercubeFlip v j))).real (A j false))]
  have hcoord : ∀ j : Fin m,
      ((2 ^ m : ℕ) : ℝ≥0∞) * ENNReal.ofReal (τ * γ) ≤
        ∑ v : Fin m → Bool, ENNReal.ofReal (2 * τ) * (P (θ v)) (A j (v j)) := fun j ↦ by
    let H₀ := Finset.univ.filter (fun v : Fin m → Bool ↦ v j = false)
    rw [sum_hypercube_pair_ennreal j (fun v ↦ ENNReal.ofReal (2 * τ) * (P (θ v)) (A j (v j))),
      ← two_mul_card_hypercube_false j, Nat.cast_mul, Nat.cast_ofNat]
    have h2c : 2 * ENNReal.ofReal (τ * γ) = ENNReal.ofReal (2 * τ * γ) := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two, mul_assoc]
    calc (2 : ℝ≥0∞) * H₀.card * ENNReal.ofReal (τ * γ)
        = ∑ _v ∈ H₀, ENNReal.ofReal (2 * τ * γ) := by simp [← h2c]; ring
      _ ≤ ∑ v ∈ H₀, (ENNReal.ofReal (2 * τ) * (P (θ v)) (A j (v j)) +
            ENNReal.ofReal (2 * τ) *
              (P (θ (hypercubeFlip v j))) (A j (hypercubeFlip v j j))) :=
          Finset.sum_le_sum fun v hv ↦ hpair j v (Finset.mem_filter.1 hv).2
  have hsum_lhs :
      ((2 ^ m : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((m : ℝ) * τ * γ) =
        ∑ _j : Fin m, ((2 ^ m : ℕ) : ℝ≥0∞) * ENNReal.ofReal (τ * γ) := by
    rw [mul_assoc (m : ℝ) τ γ, ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  refine (ENNReal.mul_le_mul_iff_right (by positivity : ((2 ^ m : ℕ) : ℝ≥0∞) ≠ 0)
    (ENNReal.natCast_ne_top _)).1 ?_
  calc ((2 ^ m : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((m : ℝ) * τ * γ)
      = ∑ _j : Fin m, ((2 ^ m : ℕ) : ℝ≥0∞) * ENNReal.ofReal (τ * γ) := hsum_lhs
    _ ≤ ∑ j : Fin m, ∑ v : Fin m → Bool, ENNReal.ofReal (2 * τ) * (P (θ v)) (A j (v j)) :=
        Finset.sum_le_sum fun j _ ↦ hcoord j
    _ = ∑ v : Fin m → Bool, ∑ j : Fin m, ENNReal.ofReal (2 * τ) * (P (θ v)) (A j (v j)) :=
        Finset.sum_comm
    _ = ∑ v : Fin m → Bool, ∫⁻ z,
          (∑ j : Fin m, (A j (v j)).indicator (fun _ ↦ ENNReal.ofReal (2 * τ)) z) ∂(P (θ v)) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [lintegral_finsetSum _ fun j _ ↦ measurable_const.indicator (hA_meas j (v j))]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [lintegral_indicator_const (hA_meas j (v j))]
    _ ≤ ∑ v : Fin m → Bool, ∫⁻ z, ENNReal.ofReal (L (est z) (θ v)) ∂(P (θ v)) :=
        Finset.sum_le_sum fun v _ ↦ lintegral_mono (hpt v)
    _ ≤ ∑ _v : Fin m → Bool, M :=
        Finset.sum_le_sum fun v _ ↦
          le_iSup (fun a ↦ ∫⁻ z, ENNReal.ofReal (L (est z) a) ∂(P a)) (θ v)
    _ = ((2 ^ m : ℕ) : ℝ≥0∞) * M := by simp

/-- **Assouad's hypercube minimax lower bound (`ℝ` form)** under finiteness of
`minimaxRiskENNReal`. -/
theorem assouad_hypercube_lowerBound {m : ℕ} (hm : 1 ≤ m)
    {Θ Z : Type*} [MeasurableSpace Z]
    (P : Θ → Measure Z) [∀ θ, IsProbabilityMeasure (P θ)]
    (θ : (Fin m → Bool) → Θ) (ψ : Θ → Fin m → Bool)
    (L : Θ → Θ → ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hsep : ∀ (a : Θ) (v : Fin m → Bool),
      2 * τ * ∑ j : Fin m, (if ψ a j ≠ v j then (1 : ℝ) else 0) ≤ L a (θ v))
    (hfin : minimaxRiskENNReal P L ≠ ⊤) :
    (m : ℝ) * τ * assouadMinOneSubTV hm (fun v ↦ P (θ v)) ≤ minimaxRisk P L :=
  le_minimaxRisk_of_ennreal hfin
    (assouad_hypercube_lowerBound_ennreal hm P θ ψ L hτ hsep)

/-! ### Gaussian Normal-Mean Minimax Witness and Sharpness -/

/-- The `d`-dimensional normal-mean statistical model `N(θ, (σ^2 / n) I_d)` on
`EuclideanSpace ℝ (Fin d)`, realized as the pushforward of the product of coordinate Gaussians
along `WithLp.toLp 2`. -/
noncomputable def gaussianMeanFamily (d : ℕ) (σ : ℝ) (n : ℕ)
    (θ : EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi fun j : Fin d ↦ gaussianReal (θ j) (⟨σ ^ 2 / n, by positivity⟩ : ℝ≥0)).map
    (WithLp.toLp 2)

/-- Unapplied definitional unfolding of `gaussianMeanFamily`. -/
theorem gaussianMeanFamily_def (d : ℕ) (σ : ℝ) (n : ℕ) :
    gaussianMeanFamily d σ n = fun θ ↦
      (Measure.pi fun j : Fin d ↦ gaussianReal (θ j) (⟨σ ^ 2 / n, by positivity⟩ : ℝ≥0)).map
        (WithLp.toLp 2) := by
  rfl

/-- Applied definitional unfolding of `gaussianMeanFamily`. -/
theorem gaussianMeanFamily_apply (d : ℕ) (σ : ℝ) (n : ℕ) (θ : EuclideanSpace ℝ (Fin d)) :
    gaussianMeanFamily d σ n θ =
      (Measure.pi fun j : Fin d ↦ gaussianReal (θ j) (⟨σ ^ 2 / n, by positivity⟩ : ℝ≥0)).map
        (WithLp.toLp 2) := by
  rfl

/-- Each distribution in `gaussianMeanFamily` is a probability measure. -/
instance instIsProbabilityMeasureGaussianMeanFamily (d : ℕ) (σ : ℝ) (n : ℕ)
    (θ : EuclideanSpace ℝ (Fin d)) : IsProbabilityMeasure (gaussianMeanFamily d σ n θ) := by
  let v : ℝ≥0 := ⟨σ ^ 2 / n, by positivity⟩
  rw [gaussianMeanFamily_apply]
  change IsProbabilityMeasure
    ((Measure.pi fun j : Fin d ↦ gaussianReal (θ j) v).map (WithLp.toLp 2))
  exact ⟨by
    rw [Measure.map_apply (WithLp.measurable_toLp 2 (Fin d → ℝ)) MeasurableSet.univ,
      Set.preimage_univ, Measure.pi_univ]
    simp⟩

/-- Exact Kullback–Leibler divergence in the `d`-dimensional normal-mean model:
`KL(N(θ, (σ^2/n) I_d) ‖ N(0, (σ^2/n) I_d)) = n * ‖θ‖^2 / (2 * σ^2)`. -/
theorem klDiv_gaussianMeanFamily_zero {d n : ℕ} {σ : ℝ} (hσ : 0 < σ) (hn : 1 ≤ n)
    (θ : EuclideanSpace ℝ (Fin d)) :
    klDiv (gaussianMeanFamily d σ n θ) (gaussianMeanFamily d σ n 0) =
      ENNReal.ofReal ((n : ℝ) * ‖θ‖ ^ 2 / (2 * σ ^ 2)) := by
  let v : ℝ≥0 := ⟨σ ^ 2 / n, by positivity⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hv_pos : (0 : ℝ) < v := div_pos (sq_pos_of_pos hσ) hn_pos
  have hv_ne : v ≠ 0 := by exact_mod_cast hv_pos.ne'
  let μ₁ := Measure.pi fun j : Fin d ↦ gaussianReal (θ j) v
  let μ₀ := Measure.pi fun j : Fin d ↦ gaussianReal ((0 : EuclideanSpace ℝ (Fin d)) j) v
  have hmap_eq : klDiv (μ₁.map (WithLp.toLp 2)) (μ₀.map (WithLp.toLp 2)) = klDiv μ₁ μ₀ := by
    refine le_antisymm (klDiv_map_le μ₁ μ₀ (WithLp.measurable_toLp 2 (Fin d → ℝ))) ?_
    have hback := klDiv_map_le (μ₁.map (WithLp.toLp 2)) (μ₀.map (WithLp.toLp 2))
      (WithLp.measurable_ofLp 2 (Fin d → ℝ))
    rw [Measure.map_map (WithLp.measurable_ofLp 2 (Fin d → ℝ))
          (WithLp.measurable_toLp 2 (Fin d → ℝ)),
        Measure.map_map (WithLp.measurable_ofLp 2 (Fin d → ℝ))
          (WithLp.measurable_toLp 2 (Fin d → ℝ))] at hback
    simpa [Function.comp_def] using hback
  rw [gaussianMeanFamily_apply, gaussianMeanFamily_apply, hmap_eq,
    klDiv_pi_gaussianReal (fun j ↦ θ j) (fun j ↦ (0 : EuclideanSpace ℝ (Fin d)) j)
      (fun _ ↦ hv_ne) (fun _ ↦ hv_ne)]
  congr 1
  have hnorm : ‖θ‖ ^ 2 = ∑ j : Fin d, (θ j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [hnorm]
  have hterm : ∀ j : Fin d,
      Real.log ((v : ℝ) / (v : ℝ)) + ((v : ℝ) + (θ j - 0) ^ 2) / (v : ℝ) - 1 =
        (θ j) ^ 2 / (v : ℝ) := fun j ↦ by
    rw [div_self hv_pos.ne', Real.log_one, zero_add, sub_zero, add_div, div_self hv_pos.ne']
    ring
  simp_rw [PiLp.zero_apply, hterm, ← Finset.sum_div]
  change 2⁻¹ * ((∑ j : Fin d, θ j ^ 2) / (σ ^ 2 / (n : ℝ))) =
    (n : ℝ) * (∑ j : Fin d, θ j ^ 2) / (2 * σ ^ 2)
  field_simp [hσ.ne', hn_pos.ne']

/-- **Volumetric packing of a Euclidean closed ball**: for any dimension `d` and radius scale
`δ > 0`, the closed ball `Metric.closedBall 0 (4 * δ)` in `EuclideanSpace ℝ (Fin d)` contains a
`2 * δ`-separated finite set of cardinality at least `2 ^ d`. -/
theorem exists_euclidean_closedBall_packing (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
      (∀ θ ∈ S, θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (4 * δ)) ∧
      (S : Set (EuclideanSpace ℝ (Fin d))).Pairwise (fun a b ↦ 2 * δ ≤ dist a b) ∧
      2 ^ d ≤ S.card := by
  let ε : ℝ≥0 := ⟨2 * δ, by positivity⟩
  let r : ℝ≥0 := ⟨4 * δ, by positivity⟩
  have hε_pos : (0 : ℝ≥0) < ε := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * δ)
  have hpack_fin :
      Metric.packingNumber ε (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r : ℝ)) ≠ ⊤ := by
    have hle := TauCeti.packingNumber_le_of_subset_closedBall (x := (0 : EuclideanSpace ℝ (Fin d)))
      (r := r) hε_pos.ne'
      (Set.Subset.rfl : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆
        Metric.closedBall 0 r)
    have hne : (1 + 2 * (r : ℝ≥0∞) / ε) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) ≠ ⊤ :=
      ENNReal.pow_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
        ENNReal.div_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.coe_ne_top)
          (ENNReal.coe_ne_zero.mpr hε_pos.ne')⟩)
    exact ENat.toENNReal_ne_top.mp (ne_top_of_le_ne_top hne hle)
  obtain ⟨C, hC_sub, hC_fin, hC_sep, hC_card⟩ :=
    Metric.exists_set_encard_eq_packingNumber hpack_fin
  refine ⟨hC_fin.toFinset, ?_, ?_, ?_⟩
  · intro θ hθ
    exact hC_sub (hC_fin.mem_toFinset.mp hθ)
  · intro a ha b hb hab
    have hed : (ε : ℝ≥0∞) < edist a b :=
      hC_sep (hC_fin.mem_toFinset.mp ha) (hC_fin.mem_toFinset.mp hb) hab
    have hlt : (ε : ℝ) < dist a b := by
      simpa [edist_dist] using hed
    exact le_of_lt hlt
  · have hcov_le :
        Metric.coveringNumber ε (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) ≤
          Metric.packingNumber ε (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) :=
      Metric.coveringNumber_le_packingNumber ε _
    have hcov_ge :=
      coveringNumber_closedBall_euclidean_ge (0 : EuclideanSpace ℝ (Fin d)) r hε_pos
    have hratio : ((r : ℝ) / (ε : ℝ)) = 2 := by
      change (4 * δ) / (2 * δ) = 2
      field_simp [hδ.ne']
      norm_num
    rw [hratio] at hcov_ge
    have hcov_nat :
        2 ^ d ≤
          (Metric.coveringNumber ε (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)).toNat := by
      exact_mod_cast hcov_ge
    have hpack_nat :
        (Metric.coveringNumber ε (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)).toNat ≤
          (Metric.packingNumber ε (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)).toNat :=
      ENat.toNat_le_toNat hcov_le hpack_fin
    have hcard_eq : hC_fin.toFinset.card =
        (Metric.packingNumber ε (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)).toNat := by
      rw [← hC_card, ← Set.ncard_eq_toFinset_card C hC_fin, Set.ncard]
    rw [hcard_eq]
    exact hcov_nat.trans hpack_nat

private lemma lintegral_sq_sub_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    ∫⁻ t, ENNReal.ofReal ((t - μ) ^ 2) ∂(gaussianReal μ v) = ENNReal.ofReal (v : ℝ) := by
  have hmem : MemLp id 2 (gaussianReal μ v) := memLp_id_gaussianReal 2
  have hmean : ∫ t, t ∂(gaussianReal μ v) = μ := integral_id_gaussianReal
  have hvar : Var[id; gaussianReal μ v] = (v : ℝ) := variance_id_gaussianReal
  have hint : Integrable (fun t : ℝ ↦ (t - μ) ^ 2) (gaussianReal μ v) := by
    have hsub : MemLp (fun t : ℝ ↦ t - μ) 2 (gaussianReal μ v) :=
      hmem.sub (memLp_const μ)
    exact (hsub.integrable_mul hsub).congr (Filter.Eventually.of_forall fun t ↦ (sq (t - μ)).symm)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
  congr 1
  rw [← hvar, variance_eq_integral hmem.aemeasurable]
  simp [hmean]

private lemma lintegral_norm_sq_gaussianMeanFamily (d : ℕ) (σ : ℝ) (n : ℕ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ z, ENNReal.ofReal (‖z - θ‖ ^ 2) ∂(gaussianMeanFamily d σ n θ) =
      ENNReal.ofReal ((d : ℝ) * σ ^ 2 / n) := by
  let v : ℝ≥0 := ⟨σ ^ 2 / n, by positivity⟩
  rw [gaussianMeanFamily_apply]
  change ∫⁻ z, ENNReal.ofReal (‖z - θ‖ ^ 2) ∂((Measure.pi fun j : Fin d ↦ gaussianReal (θ j) v).map
    (WithLp.toLp 2)) = ENNReal.ofReal ((d : ℝ) * σ ^ 2 / n)
  rw [lintegral_map (by fun_prop) (WithLp.measurable_toLp 2 (Fin d → ℝ))]
  have hnorm_sum : ∀ x : Fin d → ℝ,
      ENNReal.ofReal (‖WithLp.toLp 2 x - θ‖ ^ 2) =
        ∑ j : Fin d, ENNReal.ofReal ((x j - θ j) ^ 2) := fun x ↦ by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ sq_nonneg _)]
    congr 1
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm_sum]
  rw [lintegral_finsetSum _ fun j _ ↦ by fun_prop]
  have hcoord : ∀ j : Fin d,
      ∫⁻ x, ENNReal.ofReal ((x j - θ j) ^ 2) ∂(Measure.pi fun k : Fin d ↦ gaussianReal (θ k) v) =
        ENNReal.ofReal (v : ℝ) := fun j ↦ by
    have hmp := measurePreserving_eval (fun k : Fin d ↦ gaussianReal (θ k) v) j
    have heq := hmp.lintegral_comp (f := fun t : ℝ ↦ ENNReal.ofReal ((t - θ j) ^ 2))
      (by fun_prop)
    rw [← lintegral_sq_sub_gaussianReal (θ j) v]
    exact heq
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
  congr 1
  change (d : ℝ) * (σ ^ 2 / (n : ℝ)) = (d : ℝ) * σ ^ 2 / (n : ℝ)
  ring

/-- **Normal-mean minimax witness**: for `d ≥ 2`, `σ > 0`, and `n ≥ 1`, the minimax squared-error
risk of estimating `θ ∈ ℝ^d` from `N(θ, (σ^2 / n) I_d)` satisfies matching lower and upper bounds
of order `d * σ ^ 2 / n`. -/
theorem gaussianMean_fano_witness {d n : ℕ} {σ : ℝ} (hd : 2 ≤ d) (hσ : 0 < σ) (hn : 1 ≤ n) :
    (Real.log 2 / 128) * ((d : ℝ) * σ ^ 2 / n) ≤
        minimaxRisk (gaussianMeanFamily d σ n) (fun a b ↦ ‖a - b‖ ^ 2) ∧
      minimaxRisk (gaussianMeanFamily d σ n) (fun a b ↦ ‖a - b‖ ^ 2) ≤
        (d : ℝ) * σ ^ 2 / n := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hB_nn : 0 ≤ (d : ℝ) * σ ^ 2 / n := by positivity
  have hid_meas : ∀ θ : EuclideanSpace ℝ (Fin d),
      Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z - θ‖ ^ 2) := fun θ ↦ by fun_prop
  have hid_bound : ∀ θ : EuclideanSpace ℝ (Fin d),
      ∫⁻ z, ENNReal.ofReal (‖z - θ‖ ^ 2) ∂(gaussianMeanFamily d σ n θ) ≤
        ENNReal.ofReal ((d : ℝ) * σ ^ 2 / n) := fun θ ↦
    (lintegral_norm_sq_gaussianMeanFamily d σ n θ).le
  have hfin : minimaxRiskENNReal (gaussianMeanFamily d σ n) (fun a b ↦ ‖a - b‖ ^ 2) ≠ ⊤ :=
    minimaxRiskENNReal_ne_top_of_estimator _ _ id hid_meas hid_bound
  have hupper : minimaxRisk (gaussianMeanFamily d σ n) (fun a b ↦ ‖a - b‖ ^ 2) ≤
      (d : ℝ) * σ ^ 2 / n :=
    minimaxRisk_le_of_estimator _ _ id hid_meas hB_nn hid_bound
  refine ⟨?_, hupper⟩
  let δ : ℝ := Real.sqrt ((Real.log 2 / 32) * ((d : ℝ) * σ ^ 2 / n))
  have hδ_sq : δ ^ 2 = (Real.log 2 / 32) * ((d : ℝ) * σ ^ 2 / n) :=
    Real.sq_sqrt (by positivity)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨S, hS_ball, hS_sep, hS_card⟩ := exists_euclidean_closedBall_packing d hδ_pos
  have hM : 2 ≤ S.card := by
    have h2 : 2 ≤ 2 ^ d := le_trans (by norm_num : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hd)
    exact h2.trans hS_card
  have hkl_fin : ∀ θ ∈ S,
      klDiv (gaussianMeanFamily d σ n θ) (gaussianMeanFamily d σ n 0) ≠ ⊤ := fun θ _ ↦ by
    rw [klDiv_gaussianMeanFamily_zero hσ hn θ]
    exact ENNReal.ofReal_ne_top
  have hfano := fano_minimax_sq_lowerBound (gaussianMeanFamily d σ n) (gaussianMeanFamily d σ n 0)
    dist isSemimetric_dist hδ_pos S hM hS_sep hkl_fin
    (by simpa [dist_eq_norm] using hfin)
  simp_rw [dist_eq_norm] at hfano
  have hS_pos : (0 : ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
  have hlogS_ge : (d : ℝ) * Real.log 2 ≤ Real.log S.card := by
    have hpow_le : ((2 : ℝ) ^ d) ≤ S.card := by exact_mod_cast hS_card
    calc (d : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ d) := (Real.log_pow 2 d).symm
      _ ≤ Real.log S.card := Real.log_le_log (by positivity) hpow_le
  have hlogS_pos : 0 < Real.log S.card := lt_of_lt_of_le (by positivity) hlogS_ge
  have hkl_le : ∀ θ ∈ S,
      (klDiv (gaussianMeanFamily d σ n θ) (gaussianMeanFamily d σ n 0)).toReal ≤
        ((d : ℝ) * Real.log 2) / 4 := fun θ hθ ↦ by
    rw [klDiv_gaussianMeanFamily_zero hσ hn θ, ENNReal.toReal_ofReal (by positivity)]
    have hnorm_le : ‖θ‖ ≤ 4 * δ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hS_ball θ hθ
    have hnorm_sq : ‖θ‖ ^ 2 ≤ 16 * δ ^ 2 := by nlinarith [norm_nonneg θ]
    calc (n : ℝ) * ‖θ‖ ^ 2 / (2 * σ ^ 2)
        ≤ (n : ℝ) * (16 * δ ^ 2) / (2 * σ ^ 2) := by
          gcongr
      _ = ((d : ℝ) * Real.log 2) / 4 := by
          rw [hδ_sq]
          field_simp [hσ.ne', hn_pos.ne']
          ring
  have havg_kl :
      (∑ θ ∈ S, (klDiv (gaussianMeanFamily d σ n θ) (gaussianMeanFamily d σ n 0)).toReal) /
          S.card ≤
        ((d : ℝ) * Real.log 2) / 4 := by
    rw [div_le_iff₀ hS_pos]
    calc ∑ θ ∈ S, (klDiv (gaussianMeanFamily d σ n θ) (gaussianMeanFamily d σ n 0)).toReal
        ≤ ∑ _θ ∈ S, ((d : ℝ) * Real.log 2) / 4 := Finset.sum_le_sum hkl_le
      _ = ((d : ℝ) * Real.log 2) / 4 * S.card := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hfrac_le :
      ((∑ θ ∈ S, (klDiv (gaussianMeanFamily d σ n θ) (gaussianMeanFamily d σ n 0)).toReal) /
            S.card + Real.log 2) / Real.log S.card ≤ 3 / 4 := by
    rw [div_le_iff₀ hlogS_pos]
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith [havg_kl, hlogS_ge, hlog2_pos]
  have hfinal : (Real.log 2 / 128) * ((d : ℝ) * σ ^ 2 / n) ≤
      δ ^ 2 * (1 - ((∑ θ ∈ S,
        (klDiv (gaussianMeanFamily d σ n θ) (gaussianMeanFamily d σ n 0)).toReal) /
          S.card + Real.log 2) / Real.log S.card) := by
    calc (Real.log 2 / 128) * ((d : ℝ) * σ ^ 2 / n)
        = δ ^ 2 * (1 / 4) := by rw [hδ_sq]; ring
      _ ≤ δ ^ 2 * (1 - ((∑ θ ∈ S,
            (klDiv (gaussianMeanFamily d σ n θ) (gaussianMeanFamily d σ n 0)).toReal) /
              S.card + Real.log 2) / Real.log S.card) :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg δ)
  exact hfinal.trans hfano

/-- **Sharpness witness for finite-KL hypotheses**: for perfectly distinguishable Dirac
distributions on `Bool` under the discrete semimetric `ρ a b = if a = b then 0 else 1`, the
parameters `false` and `true` are `2 * (1 / 2)`-separated and `klDiv = ⊤`, while the minimax risk
equals `0`. -/
theorem sharpness_dirac_minimaxRisk_zero :
    let ρ : Bool → Bool → ℝ := fun a b ↦ if a = b then 0 else 1
    IsSemimetric ρ ∧
      2 * (1 / 2 : ℝ) ≤ ρ false true ∧
      klDiv (Measure.dirac false : Measure Bool) (Measure.dirac true) = ⊤ ∧
      minimaxRisk (Measure.dirac : Bool → Measure Bool) ρ = 0 := by
  intro ρ
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun a b ↦ by dsimp [ρ]; split_ifs <;> norm_num,
      fun a ↦ by simp [ρ],
      fun a b ↦ by dsimp [ρ]; by_cases h : a = b <;> simp [h, eq_comm],
      fun a b c ↦ by cases a <;> cases b <;> cases c <;> simp [ρ]⟩
  · norm_num [ρ]
  · refine klDiv_of_not_ac fun hac ↦ ?_
    have hzero : (Measure.dirac true : Measure Bool) {false} = 0 := by simp
    have hone : (Measure.dirac false : Measure Bool) {false} = 0 := hac hzero
    simp at hone
  · refine le_antisymm ?_ (minimaxRisk_nonneg _ _)
    refine minimaxRisk_le_of_estimator _ _ id
      (fun θ ↦ measurable_of_countable _) le_rfl fun θ ↦ ?_
    rw [lintegral_dirac' _ (by fun_prop)]
    simp [ρ]

end Statistics

end
