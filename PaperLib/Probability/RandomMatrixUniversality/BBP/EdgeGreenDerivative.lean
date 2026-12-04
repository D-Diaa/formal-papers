module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.EdgeGreenCoord

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Edge Green Function Derivative and Finite-`n` Stein--Cumulant Comparison

This module combines the single-coordinate fifth-order Stein--cumulant bound (`EdgeGreenCoord`)
with the trigonometric interpolation flow (`EdgeTrigFlow`) via the mean value theorem to prove
explicit finite-`n` comparison bounds between `E[bbpECutoff (resolventEdgeIntegral X)]` and the
matching real (`β = 1`) or complex (`β = 2`) Gaussian expectation.
-/

public section

noncomputable section

open Complex Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped ComplexConjugate ENNReal InnerProductSpace Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Section 1: Explicit finite-`n` comparison bounds -/

section ComparisonBounds

/-- Explicit per-coordinate fifth-order Stein--cumulant bound for the edge Green function
comparison between a general sample covariance data ensemble and its matching Gaussian ensemble. -/
def edgeGreenCoordBound (p n q : ℕ) (μ : ℕ → ℝ) (E₁ E₂ η C₀ Ψ τ CF pBad : ℝ) : ℝ :=
  let γn : ℝ := (p : ℝ) / n
  let w₁ : ℂ := (E₁ : ℂ) + (η : ℂ) * I
  let w₂ : ℂ := (E₂ : ℂ) + (η : ℂ) * I
  let M : ℝ := max 1 (max 1 (max ‖w₁‖ ‖w₂‖) / η)
  let μt : ℕ → ℝ := trigInterpMomentBound μ gaussianMomentBound
  let Mglob3 : ℝ := 1000 * CF * M ^ 3
  let tail3 : ℝ :=
    Mglob3 / (2 * τ ^ q) * (μt (3 + q) * (n : ℝ) ^ (-((3 + q : ℕ) : ℝ) / 2)) +
    (n : ℝ)⁻¹ * (Mglob3 / τ ^ q * (μt (1 + q) * (n : ℝ) ^ (-((1 + q : ℕ) : ℝ) / 2))) +
    (pBad + μt (3 + q) * (n : ℝ) ^ (-((3 + q : ℕ) : ℝ) / 2) / τ ^ (3 + q)) *
      (Mglob3 / 2 * (μt 3 * (n : ℝ) ^ (-(3 : ℝ) / 2)) +
        (n : ℝ)⁻¹ * Mglob3 * (μt 1 * (n : ℝ) ^ (-(1 : ℝ) / 2)))
  let B_cancel : ℝ := (1 + Real.sqrt γn) * (
    4 * (p : ℝ) * (1600 * CF * C₀ ^ 2 * Ψ *
        (μt 3 * (n : ℝ) ^ (-(3 : ℝ) / 2) / 2 +
          (n : ℝ)⁻¹ * (μt 1 * (n : ℝ) ^ (-(1 : ℝ) / 2))) + tail3) +
    4 * (8000 * CF * C₀ ^ 3 *
        (μt 3 * (n : ℝ) ^ (-(3 : ℝ) / 2) / 2 +
          (n : ℝ)⁻¹ * (μt 1 * (n : ℝ) ^ (-(1 : ℝ) / 2))) + tail3) +
    γn * (10 * CF * Ψ ^ 2 + pBad * (12 * CF * (M + C₀) * M)) +
    (n : ℝ)⁻¹ * (20 * CF * C₀ * Ψ + pBad * (12 * CF * (M + C₀) * M)))
  let Mloc5 : ℝ := 32 * (10 : ℝ) ^ 6 * CF * C₀ ^ 5
  let Mglob5 : ℝ := (10 : ℝ) ^ 6 * CF * M ^ 5
  let κ3B : ℝ := μ 3 * (n : ℝ) ^ (-(3 : ℝ) / 2)
  let κ4B : ℝ := (μ 4 + 3) * (n : ℝ) ^ (-(2 : ℝ))
  let pBadR : ℝ := pBad + μt (5 + q) * (n : ℝ) ^ (-((5 + q : ℕ) : ℝ) / 2) / τ ^ (5 + q)
  κ3B * (1760 * CF * C₀ ^ 2 * Ψ ^ 2 + pBad * (110 * CF * M ^ 4 + 8 * CF * C₀ ^ 2 * M) +
      8 * C₀ ^ 2 * B_cancel) +
    κ4B * (32000 * CF * C₀ ^ 3 * Ψ + pBad * (2000 * CF * M ^ 4)) +
    (Mloc5 * (μt 5 * (n : ℝ) ^ (-(5 : ℝ) / 2)) +
      Mglob5 / τ ^ q * (μt (5 + q) * (n : ℝ) ^ (-((5 + q : ℕ) : ℝ) / 2)) +
      κ3B * (Mloc5 * (μt 2 * (n : ℝ) ^ (-(2 : ℝ) / 2)) +
        Mglob5 / τ ^ q * (μt (2 + q) * (n : ℝ) ^ (-((2 + q : ℕ) : ℝ) / 2))) +
      κ4B * (Mloc5 * (μt 1 * (n : ℝ) ^ (-(1 : ℝ) / 2)) +
        Mglob5 / τ ^ q * (μt (1 + q) * (n : ℝ) ^ (-((1 + q : ℕ) : ℝ) / 2)))) +
    pBadR * (Mglob5 * (μt 5 * (n : ℝ) ^ (-(5 : ℝ) / 2)) +
      κ3B * (Mglob5 * (μt 2 * (n : ℝ) ^ (-(2 : ℝ) / 2))) +
      κ4B * (Mglob5 * (μt 1 * (n : ℝ) ^ (-(1 : ℝ) / 2))))

/-- Definitional expansion of `edgeGreenCoordBound`. -/
theorem edgeGreenCoordBound_def (p n q : ℕ) (μ : ℕ → ℝ) (E₁ E₂ η C₀ Ψ τ CF pBad : ℝ) :
    edgeGreenCoordBound p n q μ E₁ E₂ η C₀ Ψ τ CF pBad =
      let γn : ℝ := (p : ℝ) / n
      let w₁ : ℂ := (E₁ : ℂ) + (η : ℂ) * I
      let w₂ : ℂ := (E₂ : ℂ) + (η : ℂ) * I
      let M : ℝ := max 1 (max 1 (max ‖w₁‖ ‖w₂‖) / η)
      let μt : ℕ → ℝ := trigInterpMomentBound μ gaussianMomentBound
      let Mglob3 : ℝ := 1000 * CF * M ^ 3
      let tail3 : ℝ :=
        Mglob3 / (2 * τ ^ q) * (μt (3 + q) * (n : ℝ) ^ (-((3 + q : ℕ) : ℝ) / 2)) +
        (n : ℝ)⁻¹ * (Mglob3 / τ ^ q * (μt (1 + q) * (n : ℝ) ^ (-((1 + q : ℕ) : ℝ) / 2))) +
        (pBad + μt (3 + q) * (n : ℝ) ^ (-((3 + q : ℕ) : ℝ) / 2) / τ ^ (3 + q)) *
          (Mglob3 / 2 * (μt 3 * (n : ℝ) ^ (-(3 : ℝ) / 2)) +
            (n : ℝ)⁻¹ * Mglob3 * (μt 1 * (n : ℝ) ^ (-(1 : ℝ) / 2)))
      let B_cancel : ℝ := (1 + Real.sqrt γn) * (
        4 * (p : ℝ) * (1600 * CF * C₀ ^ 2 * Ψ *
            (μt 3 * (n : ℝ) ^ (-(3 : ℝ) / 2) / 2 +
              (n : ℝ)⁻¹ * (μt 1 * (n : ℝ) ^ (-(1 : ℝ) / 2))) + tail3) +
        4 * (8000 * CF * C₀ ^ 3 *
            (μt 3 * (n : ℝ) ^ (-(3 : ℝ) / 2) / 2 +
              (n : ℝ)⁻¹ * (μt 1 * (n : ℝ) ^ (-(1 : ℝ) / 2))) + tail3) +
        γn * (10 * CF * Ψ ^ 2 + pBad * (12 * CF * (M + C₀) * M)) +
        (n : ℝ)⁻¹ * (20 * CF * C₀ * Ψ + pBad * (12 * CF * (M + C₀) * M)))
      let Mloc5 : ℝ := 32 * (10 : ℝ) ^ 6 * CF * C₀ ^ 5
      let Mglob5 : ℝ := (10 : ℝ) ^ 6 * CF * M ^ 5
      let κ3B : ℝ := μ 3 * (n : ℝ) ^ (-(3 : ℝ) / 2)
      let κ4B : ℝ := (μ 4 + 3) * (n : ℝ) ^ (-(2 : ℝ))
      let pBadR : ℝ := pBad + μt (5 + q) * (n : ℝ) ^ (-((5 + q : ℕ) : ℝ) / 2) / τ ^ (5 + q)
      κ3B * (1760 * CF * C₀ ^ 2 * Ψ ^ 2 + pBad * (110 * CF * M ^ 4 + 8 * CF * C₀ ^ 2 * M) +
          8 * C₀ ^ 2 * B_cancel) +
        κ4B * (32000 * CF * C₀ ^ 3 * Ψ + pBad * (2000 * CF * M ^ 4)) +
        (Mloc5 * (μt 5 * (n : ℝ) ^ (-(5 : ℝ) / 2)) +
          Mglob5 / τ ^ q * (μt (5 + q) * (n : ℝ) ^ (-((5 + q : ℕ) : ℝ) / 2)) +
          κ3B * (Mloc5 * (μt 2 * (n : ℝ) ^ (-(2 : ℝ) / 2)) +
            Mglob5 / τ ^ q * (μt (2 + q) * (n : ℝ) ^ (-((2 + q : ℕ) : ℝ) / 2))) +
          κ4B * (Mloc5 * (μt 1 * (n : ℝ) ^ (-(1 : ℝ) / 2)) +
            Mglob5 / τ ^ q * (μt (1 + q) * (n : ℝ) ^ (-((1 + q : ℕ) : ℝ) / 2)))) +
        pBadR * (Mglob5 * (μt 5 * (n : ℝ) ^ (-(5 : ℝ) / 2)) +
          κ3B * (Mglob5 * (μt 2 * (n : ℝ) ^ (-(2 : ℝ) / 2))) +
          κ4B * (Mglob5 * (μt 1 * (n : ℝ) ^ (-(1 : ℝ) / 2)))) := by rfl

/-- When `n = 0`, `edgeGreenCoordBound` vanishes. -/
@[simp]
theorem edgeGreenCoordBound_zero_right (p q : ℕ) (μ : ℕ → ℝ) (E₁ E₂ η C₀ Ψ τ CF pBad : ℝ) :
    edgeGreenCoordBound p 0 q μ E₁ E₂ η C₀ Ψ τ CF pBad = 0 := by
  have hz : ∀ k : ℕ, 1 ≤ k → (0 : ℝ) ^ (-((k : ℝ)) / 2) = 0 := fun k hk ↦
    Real.zero_rpow (by
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      linarith)
  rw [edgeGreenCoordBound_def]; dsimp only
  rw [Nat.cast_zero, hz (5 + q) (by omega), hz (2 + q) (by omega), hz (1 + q) (by omega),
    hz (3 + q) (by omega),
    show (0 : ℝ) ^ (-(5 : ℝ) / 2) = 0 from Real.zero_rpow (by norm_num),
    show (0 : ℝ) ^ (-(3 : ℝ) / 2) = 0 from Real.zero_rpow (by norm_num),
    show (0 : ℝ) ^ (-(2 : ℝ) / 2) = 0 from Real.zero_rpow (by norm_num),
    show (0 : ℝ) ^ (-(1 : ℝ) / 2) = 0 from Real.zero_rpow (by norm_num),
    show (0 : ℝ) ^ (-(2 : ℝ)) = 0 from Real.zero_rpow (by norm_num)]
  simp

/-- Total finite-`n` edge Green function comparison bound `4 * p * n * edgeGreenCoordBound`. -/
def edgeGreenComparisonBound (p n q : ℕ) (μ : ℕ → ℝ) (E₁ E₂ η C₀ Ψ τ CF pBad : ℝ) : ℝ :=
  4 * (p : ℝ) * (n : ℝ) * edgeGreenCoordBound p n q μ E₁ E₂ η C₀ Ψ τ CF pBad

/-- Definitional expansion of `edgeGreenComparisonBound`. -/
theorem edgeGreenComparisonBound_def (p n q : ℕ) (μ : ℕ → ℝ) (E₁ E₂ η C₀ Ψ τ CF pBad : ℝ) :
    edgeGreenComparisonBound p n q μ E₁ E₂ η C₀ Ψ τ CF pBad =
      4 * (p : ℝ) * (n : ℝ) * edgeGreenCoordBound p n q μ E₁ E₂ η C₀ Ψ τ CF pBad := by rfl

/-- When `p = 0`, `edgeGreenComparisonBound` vanishes. -/
@[simp]
theorem edgeGreenComparisonBound_zero_left (n q : ℕ) (μ : ℕ → ℝ) (E₁ E₂ η C₀ Ψ τ CF pBad : ℝ) :
    edgeGreenComparisonBound 0 n q μ E₁ E₂ η C₀ Ψ τ CF pBad = 0 := by
  simp [edgeGreenComparisonBound_def]

/-- When `n = 0`, `edgeGreenComparisonBound` vanishes. -/
@[simp]
theorem edgeGreenComparisonBound_zero_right (p q : ℕ) (μ : ℕ → ℝ) (E₁ E₂ η C₀ Ψ τ CF pBad : ℝ) :
    edgeGreenComparisonBound p 0 q μ E₁ E₂ η C₀ Ψ τ CF pBad = 0 := by
  simp [edgeGreenComparisonBound_def]

end ComparisonBounds

/-! ### Section 2: Shared product-space and coordinate helpers -/

section Helpers

private lemma edgeGreenCoordBound_nonneg {p n q : ℕ} {μ : ℕ → ℝ} (hμ : ∀ k ≥ 1, 0 < μ k)
    {E₁ E₂ η C₀ Ψ τ CF pBad : ℝ} (hC₀ : 1 ≤ C₀) (hΨ : 0 < Ψ) (hτ : 0 < τ) (hCF : 1 ≤ CF)
    (hpBad_nn : 0 ≤ pBad) :
    0 ≤ edgeGreenCoordBound p n q μ E₁ E₂ η C₀ Ψ τ CF pBad := by
  have hμ3 := hμ 3 (by omega)
  have hμ4 := hμ 4 (by omega)
  have hμt : ∀ k ≥ 1, 0 ≤ trigInterpMomentBound μ gaussianMomentBound k := fun k hk ↦ by
    rw [trigInterpMomentBound_def]
    have h1 := hμ k hk
    have h2 := gaussianMomentBound_pos k
    positivity
  have h1 := hμt 1 le_rfl
  have h2 := hμt 2 (by omega)
  have h3 := hμt 3 (by omega)
  have h5 := hμt 5 (by omega)
  have h1q := hμt (1 + q) (by omega)
  have h2q := hμt (2 + q) (by omega)
  have h3q := hμt (3 + q) (by omega)
  have h5q := hμt (5 + q) (by omega)
  rw [edgeGreenCoordBound_def]; dsimp only
  have hM_nn : 0 ≤ max 1 (max 1 (max ‖(E₁ : ℂ) + (η : ℂ) * I‖ ‖(E₂ : ℂ) + (η : ℂ) * I‖) / η) :=
    le_trans zero_le_one (le_max_left _ _)
  positivity

private lemma indepFun_prod_fst_snd {Ω₁ Ω₂ α β : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace α] [MeasurableSpace β] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] {U : Ω₁ → α} {V : Ω₂ → β}
    (hU : AEMeasurable U P₁) (hV : AEMeasurable V P₂) :
    IndepFun (fun q : Ω₁ × Ω₂ ↦ U q.1) (fun q : Ω₁ × Ω₂ ↦ V q.2) (P₁.prod P₂) := by
  have hf_mp := MeasureTheory.measurePreserving_fst (μ := P₁) (ν := P₂)
  have hs_mp := MeasureTheory.measurePreserving_snd (μ := P₁) (ν := P₂)
  have hU_aem : AEMeasurable (fun q : Ω₁ × Ω₂ ↦ U q.1) (P₁.prod P₂) :=
    hU.comp_quasiMeasurePreserving hf_mp.quasiMeasurePreserving
  have hV_aem : AEMeasurable (fun q : Ω₁ × Ω₂ ↦ V q.2) (P₁.prod P₂) :=
    hV.comp_quasiMeasurePreserving hs_mp.quasiMeasurePreserving
  have hmap : (P₁.prod P₂).map (fun q : Ω₁ × Ω₂ ↦ (U q.1, V q.2)) =
      ((P₁.prod P₂).map (fun q : Ω₁ × Ω₂ ↦ U q.1)).prod
        ((P₁.prod P₂).map (fun q : Ω₁ × Ω₂ ↦ V q.2)) := by
    have h1 : (P₁.prod P₂).map (fun q : Ω₁ × Ω₂ ↦ (U q.1, V q.2)) =
        (P₁.map U).prod (P₂.map V) :=
      (Measure.map_prod_map_of_aemeasurable P₁ P₂ hU hV).symm
    have hU_eq : (P₁.prod P₂).map (fun q : Ω₁ × Ω₂ ↦ U q.1) = P₁.map U := by
      calc (P₁.prod P₂).map (U ∘ Prod.fst)
          = ((P₁.prod P₂).map Prod.fst).map U :=
            (AEMeasurable.map_map_of_aemeasurable (hf_mp.map_eq.symm ▸ hU)
              measurable_fst.aemeasurable).symm
        _ = P₁.map U := by rw [hf_mp.map_eq]
    have hV_eq : (P₁.prod P₂).map (fun q : Ω₁ × Ω₂ ↦ V q.2) = P₂.map V := by
      calc (P₁.prod P₂).map (V ∘ Prod.snd)
          = ((P₁.prod P₂).map Prod.snd).map V :=
            (AEMeasurable.map_map_of_aemeasurable (hs_mp.map_eq.symm ▸ hV)
              measurable_snd.aemeasurable).symm
        _ = P₂.map V := by rw [hs_mp.map_eq]
    rw [h1, hU_eq, hV_eq]
  exact (indepFun_iff_map_prod_eq_prod_map_map hU_aem hV_aem).mpr hmap

private lemma aemeasurable_zeroEntryRe_of {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p n : ℕ} {M : Ω → Matrix (Fin p) (Fin n) ℂ}
    (hM : ∀ i j, AEMeasurable (fun ω ↦ M ω i j) P) (i₀ : Fin p) (μ₀ : Fin n) :
    AEMeasurable (fun ω ↦ Matrix.zeroEntryRe (M ω) i₀ μ₀) P :=
  aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ by
    by_cases h : i = i₀ ∧ j = μ₀
    · rcases h with ⟨rfl, rfl⟩
      have heq : (fun ω ↦ Matrix.zeroEntryRe (M ω) i j i j) =
          fun ω ↦ ((M ω i j).im : ℂ) * I := funext fun ω ↦ by
        simp [Matrix.zeroEntryRe_def]
      rw [heq]
      exact ((Complex.continuous_ofReal.comp Complex.continuous_im).measurable.comp_aemeasurable
        (hM i j)).mul_const I
    · have heq : (fun ω ↦ Matrix.zeroEntryRe (M ω) i₀ μ₀ i j) = fun ω ↦ M ω i j :=
        funext fun ω ↦ by simp [Matrix.zeroEntryRe_def, h]
      rw [heq]; exact hM i j

private lemma aemeasurable_zeroEntryIm_of {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p n : ℕ} {M : Ω → Matrix (Fin p) (Fin n) ℂ}
    (hM : ∀ i j, AEMeasurable (fun ω ↦ M ω i j) P) (i₀ : Fin p) (μ₀ : Fin n) :
    AEMeasurable (fun ω ↦ Matrix.zeroEntryIm (M ω) i₀ μ₀) P :=
  aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ by
    by_cases h : i = i₀ ∧ j = μ₀
    · rcases h with ⟨rfl, rfl⟩
      have heq : (fun ω ↦ Matrix.zeroEntryIm (M ω) i j i j) =
          fun ω ↦ ((M ω i j).re : ℂ) := funext fun ω ↦ by
        simp [Matrix.zeroEntryIm_def]
      rw [heq]
      exact (Complex.continuous_ofReal.comp Complex.continuous_re).measurable.comp_aemeasurable
        (hM i j)
    · have heq : (fun ω ↦ Matrix.zeroEntryIm (M ω) i₀ μ₀ i j) = fun ω ↦ M ω i j :=
        funext fun ω ↦ by simp [Matrix.zeroEntryIm_def, h]
      rw [heq]; exact hM i j

private lemma measurable_trigInterpMatrix_prod {p n : ℕ} (θ : ℝ) :
    Measurable (fun pair : Matrix (Fin p) (Fin n) ℂ × Matrix (Fin p) (Fin n) ℂ ↦
      trigInterpMatrix θ pair.1 pair.2) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ by
    simp only [trigInterpMatrix_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hm : Measurable (fun M : Matrix (Fin p) (Fin n) ℂ ↦ M i j) :=
      (measurable_pi_apply j).comp (measurable_pi_apply (a := i))
    exact ((hm.comp measurable_fst).const_mul _).add ((hm.comp measurable_snd).const_mul _)

private lemma integral_re_eq_zero_of_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℂ} (hZ_m : AEMeasurable Z P) (hZ_int : Integrable (fun ω ↦ ‖Z ω‖) P)
    (hmean : ∫ ω, Z ω ∂P = 0) : ∫ ω, (Z ω).re ∂P = 0 := by
  have hint : Integrable Z P :=
    hZ_int.mono' hZ_m.aestronglyMeasurable (Eventually.of_forall fun _ ↦ le_rfl)
  simpa [Complex.reCLM_apply, hmean] using (Complex.reCLM.integral_comp_comm hint)

private lemma integral_im_eq_zero_of_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℂ} (hZ_m : AEMeasurable Z P) (hZ_int : Integrable (fun ω ↦ ‖Z ω‖) P)
    (hmean : ∫ ω, Z ω ∂P = 0) : ∫ ω, (Z ω).im ∂P = 0 := by
  have hint : Integrable Z P :=
    hZ_int.mono' hZ_m.aestronglyMeasurable (Eventually.of_forall fun _ ↦ le_rfl)
  simpa [Complex.imCLM_apply, hmean] using (Complex.imCLM.integral_comp_comm hint)

private lemma integral_re_im_sq_eq_half_inv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 1 ≤ n) {Z : Ω → ℂ} (hZ_m : AEMeasurable Z P)
    (hvar : ∫ ω, ‖Z ω‖ ^ 2 ∂P = (n : ℝ)⁻¹)
    (hsq_eq : ∫ ω, (Z ω).re ^ 2 ∂P = ∫ ω, (Z ω).im ^ 2 ∂P)
    (hlp2 : MemLp (fun ω ↦ ((Real.sqrt (n : ℝ) : ℝ) : ℂ) * Z ω) (2 : ℕ) P) :
    ∫ ω, (Z ω).re ^ 2 ∂P = (2 * (n : ℝ))⁻¹ ∧ ∫ ω, (Z ω).im ^ 2 ∂P = (2 * (n : ℝ))⁻¹ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hint2 : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) P := by
    have h1 := hlp2.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    have heq : (fun ω ↦ ‖Z ω‖ ^ 2) =
        fun ω ↦ (n : ℝ)⁻¹ * ‖((Real.sqrt (n : ℝ) : ℝ) : ℂ) * Z ω‖ ^ 2 := funext fun ω ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt hn0.le, ← mul_assoc, inv_mul_cancel₀ hn0.ne', one_mul]
    rw [heq]; exact h1.const_mul _
  have hint_re : Integrable (fun ω ↦ (Z ω).re ^ 2) P :=
    hint2.mono' ((continuous_pow 2).measurable.comp_aemeasurable
      (Complex.continuous_re.measurable.comp_aemeasurable hZ_m)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact sq_le_sq.mpr (by rw [abs_norm]; exact Complex.abs_re_le_norm _))
  have hint_im : Integrable (fun ω ↦ (Z ω).im ^ 2) P :=
    hint2.mono' ((continuous_pow 2).measurable.comp_aemeasurable
      (Complex.continuous_im.measurable.comp_aemeasurable hZ_m)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact sq_le_sq.mpr (by rw [abs_norm]; exact Complex.abs_im_le_norm _))
  have hsum : ∫ ω, (Z ω).re ^ 2 ∂P + ∫ ω, (Z ω).im ^ 2 ∂P = (n : ℝ)⁻¹ := by
    rw [← integral_add hint_re hint_im]
    have heq : (fun ω ↦ (Z ω).re ^ 2 + (Z ω).im ^ 2) = fun ω ↦ ‖Z ω‖ ^ 2 := funext fun ω ↦ by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [heq]; exact hvar
  have hhalf : (2 * (n : ℝ))⁻¹ = (n : ℝ)⁻¹ / 2 := by rw [mul_inv, div_eq_mul_inv, mul_comm]
  rw [hhalf]; constructor <;> linarith only [hsum, hsq_eq]

private lemma real_coord_moments_from_complex {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {f : Ω' → Ω} (hf : MeasurePreserving f P' P) {n : ℕ} (hn : 1 ≤ n)
    {Z : Ω → ℂ} {S : Ω → ℝ} {μ : ℕ → ℝ}
    (hS_aem : AEMeasurable S P) (hS_le : ∀ ω, |S ω| ≤ ‖Z ω‖)
    (hmom : ∀ k ≥ 1, 0 < μ k ∧
      MemLp (fun ω ↦ ((Real.sqrt (n : ℝ) : ℝ) : ℂ) * Z ω) k P ∧
      ∫ ω, ‖((Real.sqrt (n : ℝ) : ℝ) : ℂ) * Z ω‖ ^ k ∂P ≤ μ k) :
    ∀ k ≥ 1, 0 < μ k ∧
      MemLp (fun q ↦ Real.sqrt (n : ℝ) * S (f q)) k P' ∧
      ∫ q, |Real.sqrt (n : ℝ) * S (f q)| ^ k ∂P' ≤ μ k := by
  intro k hk
  obtain ⟨hμpos, hlp, hbd⟩ := hmom k hk
  have hsq_nn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have hlpS : MemLp (fun ω ↦ Real.sqrt (n : ℝ) * S ω) k P := by
    refine hlp.norm.mono' (hS_aem.const_mul _).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hsq_nn, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hsq_nn]
    exact mul_le_mul_of_nonneg_left (hS_le ω) hsq_nn
  have hlp' : MemLp (fun q ↦ Real.sqrt (n : ℝ) * S (f q)) k P' :=
    hlpS.comp_measurePreserving hf
  have hint_Z : Integrable (fun ω ↦ ‖((Real.sqrt (n : ℝ) : ℝ) : ℂ) * Z ω‖ ^ k) P :=
    hlp.integrable_norm_pow (Nat.cast_ne_zero.mpr (by omega))
  have hint_S : Integrable (fun ω ↦ |Real.sqrt (n : ℝ) * S ω| ^ k) P := by
    simpa [Real.norm_eq_abs] using hlpS.integrable_norm_pow (Nat.cast_ne_zero.mpr (by omega))
  have hle_P : ∫ ω, |Real.sqrt (n : ℝ) * S ω| ^ k ∂P ≤ μ k := by
    refine (integral_mono hint_S hint_Z fun ω ↦ ?_).trans hbd
    rw [abs_mul, abs_of_nonneg hsq_nn, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsq_nn]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hS_le ω) hsq_nn) k
  refine ⟨hμpos, hlp', ?_⟩
  rwa [integral_comp_mp' hf hint_S.aestronglyMeasurable]

private lemma integrable_norm_of_sampleCov_entry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 1 ≤ n) {Z : Ω → ℂ} {μ : ℕ → ℝ}
    (hmom : ∀ k ≥ 1, 0 < μ k ∧
      MemLp (fun ω ↦ ((Real.sqrt (n : ℝ) : ℝ) : ℂ) * Z ω) k P ∧
      ∫ ω, ‖((Real.sqrt (n : ℝ) : ℝ) : ℂ) * Z ω‖ ^ k ∂P ≤ μ k) :
    Integrable (fun ω ↦ ‖Z ω‖) P := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
  have h1 : Integrable (fun ω ↦ ‖((Real.sqrt (n : ℝ) : ℝ) : ℂ) * Z ω‖) P := by
    simpa only [pow_one] using (hmom 1 le_rfl).2.1.integrable_norm_pow one_ne_zero
  have heq : (fun ω ↦ ‖Z ω‖) =
      fun ω ↦ (Real.sqrt (n : ℝ))⁻¹ * ‖((Real.sqrt (n : ℝ) : ℝ) : ℂ) * Z ω‖ := funext fun ω ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsq.le, ← mul_assoc,
      inv_mul_cancel₀ hsq.ne', one_mul]
  rw [heq]
  exact h1.const_mul _

private lemma abs_integral_edgeCutoff_sub_of_coord_bound
    {Ω ΩG : Type*} [MeasurableSpace Ω] [MeasurableSpace ΩG]
    {P : Measure Ω} {PG : Measure ΩG} [IsProbabilityMeasure P] [IsProbabilityMeasure PG]
    {p n : ℕ} {X : Ω → Matrix (Fin p) (Fin n) ℂ} {G : ΩG → Matrix (Fin p) (Fin n) ℂ}
    (hX_m : ∀ i j, AEMeasurable (fun ω ↦ X ω i j) P)
    (hG_m : ∀ i j, AEMeasurable (fun g ↦ G g i j) PG)
    (hX_int : ∀ i j, Integrable (fun ω ↦ ‖X ω i j‖) P)
    (hG_int : ∀ i j, Integrable (fun g ↦ ‖G g i j‖) PG)
    {E₁ E₂ η CF B_pair : ℝ} (hη : 0 < η) (hCF : 1 ≤ CF)
    (hF : ∀ k ≤ 5, ∀ x : ℝ, |iteratedDeriv k bbpECutoff x| ≤ CF) (_hBp_nn : 0 ≤ B_pair)
    (hcoord : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), ∀ (i₀ : Fin p) (μ₀ : Fin n),
      let Pprod := P.prod PG
      let A : Ω × ΩG → Matrix (Fin p) (Fin n) ℂ := fun q ↦ trigInterpMatrix θ (X q.1) (G q.2)
      let Y : Matrix (Fin p) (Fin n) ℂ → ℝ := fun M ↦ Matrix.resolventEdgeIntegral M E₁ E₂ η
      |∫ q, (-Real.sin θ * (X q.1 i₀ μ₀).re + Real.cos θ * (G q.2 i₀ μ₀).re) *
          (deriv bbpECutoff (Y (A q)) *
            iteratedDeriv 1 (fun t : ℝ ↦ Y (Matrix.singleEntryUpdate (A q) i₀ μ₀ 1 t)) 0)
          ∂Pprod| +
      |∫ q, (-Real.sin θ * (X q.1 i₀ μ₀).im + Real.cos θ * (G q.2 i₀ μ₀).im) *
          (deriv bbpECutoff (Y (A q)) *
            iteratedDeriv 1 (fun t : ℝ ↦ Y (Matrix.singleEntryUpdate (A q) i₀ μ₀ I t)) 0)
          ∂Pprod| ≤ B_pair) :
    |∫ ω, bbpECutoff (Matrix.resolventEdgeIntegral (X ω) E₁ E₂ η) ∂P -
      ∫ g, bbpECutoff (Matrix.resolventEdgeIntegral (G g) E₁ E₂ η) ∂PG| ≤
      2 * (p : ℝ) * (n : ℝ) * B_pair := by
  set Pprod := P.prod PG
  set Y : Matrix (Fin p) (Fin n) ℂ → ℝ := fun M ↦ Matrix.resolventEdgeIntegral M E₁ E₂ η
  set φ : ℝ → ℝ := fun θ ↦ ∫ q, bbpECutoff (Y (trigInterpMatrix θ (X q.1) (G q.2))) ∂Pprod
  set φ' : ℝ → ℝ := fun θ ↦ ∑ i₀ : Fin p, ∑ μ₀ : Fin n,
    ((∫ q, (-Real.sin θ * (X q.1 i₀ μ₀).re + Real.cos θ * (G q.2 i₀ μ₀).re) *
        (deriv bbpECutoff (Y (trigInterpMatrix θ (X q.1) (G q.2))) *
          iteratedDeriv 1 (fun t : ℝ ↦
            Y (Matrix.singleEntryUpdate (trigInterpMatrix θ (X q.1) (G q.2)) i₀ μ₀ 1 t)) 0)
        ∂Pprod) +
      (∫ q, (-Real.sin θ * (X q.1 i₀ μ₀).im + Real.cos θ * (G q.2 i₀ μ₀).im) *
        (deriv bbpECutoff (Y (trigInterpMatrix θ (X q.1) (G q.2))) *
          iteratedDeriv 1 (fun t : ℝ ↦
            Y (Matrix.singleEntryUpdate (trigInterpMatrix θ (X q.1) (G q.2)) i₀ μ₀ I t)) 0)
        ∂Pprod))
  have hderiv : ∀ θ : ℝ, HasDerivAt φ (φ' θ) θ := fun θ ↦
    hasDerivAt_integral_edgeCutoff_trigInterp hX_m hG_m hX_int hG_int hη hCF hF θ
  have hpi2 : (0 : ℝ) < Real.pi / 2 := half_pos Real.pi_pos
  obtain ⟨θ, hθ_mem, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hpi2
    (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt) (fun t _ ↦ hderiv t)
  have hF_cont : Continuous bbpECutoff := (bbp_cd_eCut (k := (⊤ : ℕ∞))).continuous
  have hφ0 : φ 0 = ∫ ω, bbpECutoff (Y (X ω)) ∂P := by
    have hX_aem : AEMeasurable X P :=
      aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ hX_m i j
    have hFY_m : Measurable (fun M : Matrix (Fin p) (Fin n) ℂ ↦ bbpECutoff (Y M)) :=
      (hF_cont.comp (Matrix.continuous_resolventEdgeIntegral_matrix hη)).measurable
    have hg_meas : AEStronglyMeasurable (fun ω ↦ bbpECutoff (Y (X ω))) P :=
      (hFY_m.comp_aemeasurable hX_aem).aestronglyMeasurable
    have heq : (fun q : Ω × ΩG ↦ bbpECutoff (Y (trigInterpMatrix 0 (X q.1) (G q.2)))) =
        fun q ↦ bbpECutoff (Y (X q.1)) := funext fun q ↦ by rw [trigInterpMatrix_zero]
    dsimp only [φ]
    rw [heq]
    exact integral_comp_mp' (MeasureTheory.measurePreserving_fst (μ := P) (ν := PG)) hg_meas
  have hφpi : φ (Real.pi / 2) = ∫ g, bbpECutoff (Y (G g)) ∂PG := by
    have hG_aem : AEMeasurable G PG :=
      aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ hG_m i j
    have hFY_m : Measurable (fun M : Matrix (Fin p) (Fin n) ℂ ↦ bbpECutoff (Y M)) :=
      (hF_cont.comp (Matrix.continuous_resolventEdgeIntegral_matrix hη)).measurable
    have hg_meas : AEStronglyMeasurable (fun g ↦ bbpECutoff (Y (G g))) PG :=
      (hFY_m.comp_aemeasurable hG_aem).aestronglyMeasurable
    have heq : (fun q : Ω × ΩG ↦
        bbpECutoff (Y (trigInterpMatrix (Real.pi / 2) (X q.1) (G q.2)))) =
        fun q ↦ bbpECutoff (Y (G q.2)) := funext fun q ↦ by rw [trigInterpMatrix_pi_div_two]
    dsimp only [φ]
    rw [heq]
    exact integral_comp_mp' (MeasureTheory.measurePreserving_snd (μ := P) (ν := PG)) hg_meas
  have hdiff : |φ 0 - φ (Real.pi / 2)| = (Real.pi / 2) * |φ' θ| := by
    have h1 : φ (Real.pi / 2) - φ 0 = (Real.pi / 2) * φ' θ := by
      rw [hslope, sub_zero, mul_div_cancel₀ _ hpi2.ne']
    rw [abs_sub_comm, h1, abs_mul, abs_of_pos hpi2]
  have hφ'_bd : |φ' θ| ≤ (p : ℝ) * (n : ℝ) * B_pair := by
    dsimp only [φ']
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i₀ : Fin p, |∑ μ₀ : Fin n, _|
        ≤ ∑ _i₀ : Fin p, ∑ _μ₀ : Fin n, B_pair :=
          Finset.sum_le_sum fun i₀ _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun μ₀ _ ↦ (abs_add_le _ _).trans
              (hcoord θ (Set.Ioo_subset_Icc_self hθ_mem) i₀ μ₀))
      _ = (p : ℝ) * (n : ℝ) * B_pair := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  rw [← hφ0, ← hφpi, hdiff]
  have hpi_le : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_four]
  have hm := mul_le_mul hpi_le hφ'_bd (abs_nonneg _) zero_le_two
  linarith only [hm, show 2 * ((p : ℝ) * (n : ℝ) * B_pair) = 2 * (p : ℝ) * (n : ℝ) * B_pair by ring]

end Helpers

/-! ### Section 3: Finite-`n` real (`β = 1`) and complex (`β = 2`) comparison theorems -/

section MainComparison

/-- **Finite-`n` real (`β = 1`) edge Green function comparison theorem**: compares
`E[bbpECutoff (resolventEdgeIntegral (X n) E₁ E₂ η)]` with the matching real Gaussian expectation
with explicit `θ`-independent error `edgeGreenComparisonBound`. -/
theorem abs_integral_edgeCutoff_sub_realGaussian_le
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {pDim : ℕ → ℕ} {X : ∀ n, Ω n → Matrix (Fin (pDim n)) (Fin n) ℂ} {μ : ℕ → ℝ}
    (hX : IsSampleCovarianceDataEnsemble P pDim X μ)
    (hR : IsRealDataEnsemble pDim X)
    {n : ℕ} (hn : 1 ≤ n)
    {E₁ E₂ η C₀ Ψ τ CF : ℝ} (hη : 0 < η) (hC₀ : 1 ≤ C₀) (hΨ : 0 < Ψ)
    (hΨC : 4 * Ψ ≤ C₀) (hτ : 0 < τ) (hτ1 : τ ≤ (8 * C₀)⁻¹) (hτ2 : 16 * C₀ ^ 2 * τ ≤ Ψ)
    (hCF : 1 ≤ CF) (hF : ∀ k ≤ 5, ∀ x : ℝ, |iteratedDeriv k bbpECutoff x| ≤ CF)
    {q : ℕ} {pBad : ℝ} (hpBad_nn : 0 ≤ pBad)
    (hm_norm :
      let γn : ℝ := (pDim n : ℝ) / n
      let w₁ : ℂ := (E₁ : ℂ) + (η : ℂ) * I
      let w₂ : ℂ := (E₂ : ℂ) + (η : ℂ) * I
      ‖mpStieltjesScaled 1 γn w₁‖ ≤ C₀ ∧ ‖mpStieltjesScaled 1 γn w₂‖ ≤ C₀ ∧
      ‖w₁ * mpCompanionScaled 1 γn w₁‖ ≤ C₀ ∧ ‖w₂ * mpCompanionScaled 1 γn w₂‖ ≤ C₀)
    (hm_im :
      let γn : ℝ := (pDim n : ℝ) / n
      let w₁ : ℂ := (E₁ : ℂ) + (η : ℂ) * I
      let w₂ : ℂ := (E₂ : ℂ) + (η : ℂ) * I
      |(mpStieltjesScaled 1 γn w₁).im| ≤ Ψ ∧ |(mpStieltjesScaled 1 γn w₂).im| ≤ Ψ ∧
      |(w₁ * mpCompanionScaled 1 γn w₁).im| ≤ Ψ ∧ |(w₂ * mpCompanionScaled 1 γn w₂).im| ≤ Ψ)
    (hpBad_all : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      let γn : ℝ := (pDim n : ℝ) / n
      let w₁ : ℂ := (E₁ : ℂ) + (η : ℂ) * I
      let w₂ : ℂ := (E₂ : ℂ) + (η : ℂ) * I
      ((P n).prod (stdRealMatrixMeasure (pDim n) n)).real
        {q | ¬Matrix.ResolventLocalGood
          (trigInterpMatrix θ (X n q.1) (realGaussianDataMatrix (pDim n) n q.2))
          w₁ w₂ (mpStieltjesScaled 1 γn w₁) (mpStieltjesScaled 1 γn w₂)
          (w₁ * mpCompanionScaled 1 γn w₁) (w₂ * mpCompanionScaled 1 γn w₂) Ψ} ≤ pBad) :
    |∫ ω, bbpECutoff (Matrix.resolventEdgeIntegral (X n ω) E₁ E₂ η) ∂(P n) -
      ∫ g, bbpECutoff (Matrix.resolventEdgeIntegral
        (realGaussianDataMatrix (pDim n) n g) E₁ E₂ η) ∂stdRealMatrixMeasure (pDim n) n| ≤
      edgeGreenComparisonBound (pDim n) n q μ E₁ E₂ η C₀ Ψ τ CF pBad := by
  set p := pDim n
  set PG := stdRealMatrixMeasure p n
  set G : Matrix (Fin p) (Fin n) ℝ → Matrix (Fin p) (Fin n) ℂ := realGaussianDataMatrix p n
  set Pprod := (P n).prod PG
  have hX_n := (isSampleCovarianceDataEnsemble_def P pDim X μ).mp hX n hn
  obtain ⟨hp, hX_m, hX_ind, hX_mean, hX_var, hX_mom⟩ := hX_n
  have hX_re : ∀ ω i j, (X n ω i j).im = 0 := (isRealDataEnsemble_def pDim X).mp hR n hn
  have hG_ens := isSampleCovarianceDataEnsemble_realGaussianDataMatrix (pDim := pDim)
    (fun k hk ↦ ((isSampleCovarianceDataEnsemble_def P pDim X μ).mp hX k hk).1)
  have hG_n := (isSampleCovarianceDataEnsemble_def (fun k ↦ stdRealMatrixMeasure (pDim k) k) pDim
    (fun k ↦ realGaussianDataMatrix (pDim k) k) gaussianMomentBound).mp hG_ens n hn
  obtain ⟨_, hG_m, hG_ind, hG_mean, hG_var, hG_mom⟩ := hG_n
  have hG_re : ∀ g i j, (G g i j).im = 0 :=
    (isRealDataEnsemble_def pDim (fun k ↦ realGaussianDataMatrix (pDim k) k)).mp
      (isRealDataEnsemble_realGaussianDataMatrix pDim) n hn
  have hBc_nn : 0 ≤ edgeGreenCoordBound p n q μ E₁ E₂ η C₀ Ψ τ CF pBad :=
    edgeGreenCoordBound_nonneg (fun k hk ↦ (hX_mom k hk).1) hC₀ hΨ hτ hCF hpBad_nn
  have hX_int : ∀ i j, Integrable (fun ω ↦ ‖X n ω i j‖) (P n) := fun i j ↦
    integrable_norm_of_sampleCov_entry hn fun k hk ↦ ⟨(hX_mom k hk).1, (hX_mom k hk).2 i j⟩
  have hG_int : ∀ i j, Integrable (fun g ↦ ‖G g i j‖) PG := fun i j ↦
    integrable_norm_of_sampleCov_entry hn fun k hk ↦ ⟨(hG_mom k hk).1, (hG_mom k hk).2 i j⟩
  have hmain := abs_integral_edgeCutoff_sub_of_coord_bound hX_m hG_m hX_int hG_int
    (E₁ := E₁) (E₂ := E₂) hη hCF hF
    (B_pair := 2 * edgeGreenCoordBound p n q μ E₁ E₂ η C₀ Ψ τ CF pBad) (by linarith) ?_
  · refine hmain.trans (le_of_eq ?_)
    rw [edgeGreenComparisonBound_def]; ring
  intro θ hθ i₀ μ₀
  dsimp only
  have him0 : ∫ q, (-Real.sin θ * (X n q.1 i₀ μ₀).im + Real.cos θ * (G q.2 i₀ μ₀).im) *
      (deriv bbpECutoff (Matrix.resolventEdgeIntegral
          (trigInterpMatrix θ (X n q.1) (G q.2)) E₁ E₂ η) *
        iteratedDeriv 1 (fun t : ℝ ↦ Matrix.resolventEdgeIntegral
          (Matrix.singleEntryUpdate (trigInterpMatrix θ (X n q.1) (G q.2)) i₀ μ₀ I t)
          E₁ E₂ η) 0) ∂Pprod = 0 := by
    have h0 : (fun q : Ω n × Matrix (Fin p) (Fin n) ℝ ↦
        (-Real.sin θ * (X n q.1 i₀ μ₀).im + Real.cos θ * (G q.2 i₀ μ₀).im) *
          (deriv bbpECutoff (Matrix.resolventEdgeIntegral
              (trigInterpMatrix θ (X n q.1) (G q.2)) E₁ E₂ η) *
            iteratedDeriv 1 (fun t : ℝ ↦ Matrix.resolventEdgeIntegral
              (Matrix.singleEntryUpdate (trigInterpMatrix θ (X n q.1) (G q.2)) i₀ μ₀ I t)
              E₁ E₂ η) 0)) = fun _ ↦ 0 := funext fun q ↦ by
      rw [hX_re q.1 i₀ μ₀, hG_re q.2 i₀ μ₀]; ring
    rw [h0, integral_zero]
  rw [him0, abs_zero, add_zero]
  have hA_ens := isSampleCovarianceDataEnsemble_trigInterpRealGaussian hX θ
  have hA_n := (isSampleCovarianceDataEnsemble_def
    (fun k ↦ (P k).prod (stdRealMatrixMeasure (pDim k) k)) pDim
    (fun k q ↦ trigInterpMatrix θ (X k q.1) (realGaussianDataMatrix (pDim k) k q.2))
    (trigInterpMomentBound μ gaussianMomentBound)).mp hA_ens n hn
  obtain ⟨_, hA_m, hA_ind, hA_mean, hA_var, hA_mom⟩ := hA_n
  have hA_re := (isRealDataEnsemble_def pDim
    (fun k (q : Ω k × Matrix (Fin (pDim k)) (Fin k) ℝ) ↦
      trigInterpMatrix θ (X k q.1) (realGaussianDataMatrix (pDim k) k q.2))).mp
    (isRealDataEnsemble_trigInterpRealGaussian hR θ) n hn
  have hc1 := norm_integral_deriv_edgeCutoff_mul_resolvent_offdiag_le hp hn hA_m hA_ind hA_mean
    hA_var hA_mom (Or.inl hA_re) hη hC₀ hΨ hΨC hτ hτ1 hτ2 hCF hF (Or.inl rfl) (q := q)
    hpBad_nn hm_norm hm_im (hpBad_all θ hθ) i₀ μ₀
  have hc2 := norm_integral_deriv_edgeCutoff_mul_resolvent_offdiag_le hp hn hA_m hA_ind hA_mean
    hA_var hA_mom (Or.inl hA_re) hη hC₀ hΨ hΨC hτ hτ1 hτ2 hCF hF (Or.inr rfl) (q := q)
    hpBad_nn hm_norm hm_im (hpBad_all θ hθ) i₀ μ₀
  have hf_mp := MeasureTheory.measurePreserving_fst (μ := P n) (ν := PG)
  have hs_mp := MeasureTheory.measurePreserving_snd (μ := P n) (ν := PG)
  set A : Ω n × Matrix (Fin p) (Fin n) ℝ → Matrix (Fin p) (Fin n) ℂ :=
    fun q ↦ trigInterpMatrix θ (X n q.1) (G q.2)
  set R : Ω n × Matrix (Fin p) (Fin n) ℝ → Matrix (Fin p) (Fin n) ℂ :=
    fun q ↦ Matrix.zeroEntryRe (A q) i₀ μ₀
  set U : Ω n × Matrix (Fin p) (Fin n) ℝ → ℝ := fun q ↦ (X n q.1 i₀ μ₀).re
  set V : Ω n × Matrix (Fin p) (Fin n) ℝ → ℝ := fun q ↦ (G q.2 i₀ μ₀).re
  have hA_aem : AEMeasurable A Pprod :=
    aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ hA_m i j
  have hR_aem : AEMeasurable R Pprod := aemeasurable_zeroEntryRe_of hA_m i₀ μ₀
  have hU_P : AEMeasurable (fun ω ↦ (X n ω i₀ μ₀).re) (P n) :=
    Complex.continuous_re.measurable.comp_aemeasurable (hX_m i₀ μ₀)
  have hV_PG : AEMeasurable (fun g ↦ (G g i₀ μ₀).re) PG :=
    Complex.continuous_re.measurable.comp_aemeasurable (hG_m i₀ μ₀)
  have hU_aem : AEMeasurable U Pprod :=
    hU_P.comp_quasiMeasurePreserving hf_mp.quasiMeasurePreserving
  have hV_aem : AEMeasurable V Pprod :=
    hV_PG.comp_quasiMeasurePreserving hs_mp.quasiMeasurePreserving
  have hX_zero_ind : IndepFun (fun ω ↦ Matrix.zeroEntryRe (X n ω) i₀ μ₀)
      (fun ω ↦ (X n ω i₀ μ₀).re) (P n) := by
    have heq : (fun ω ↦ Matrix.zeroEntryRe (X n ω) i₀ μ₀) =
        fun ω ↦ Matrix.zeroEntry (X n ω) i₀ μ₀ := funext fun ω ↦
      Matrix.zeroEntryRe_eq_zeroEntry_of_im_eq_zero _ i₀ μ₀ (hX_re ω i₀ μ₀)
    rw [heq]
    exact (indepFun_zeroEntry_entry hX_m hX_ind i₀ μ₀).comp measurable_id
      Complex.continuous_re.measurable
  have hG_zero_ind : IndepFun (fun g ↦ Matrix.zeroEntryRe (G g) i₀ μ₀)
      (fun g ↦ (G g i₀ μ₀).re) PG := by
    have heq : (fun g ↦ Matrix.zeroEntryRe (G g) i₀ μ₀) =
        fun g ↦ Matrix.zeroEntry (G g) i₀ μ₀ := funext fun g ↦
      Matrix.zeroEntryRe_eq_zeroEntry_of_im_eq_zero _ i₀ μ₀ (hG_re g i₀ μ₀)
    rw [heq]
    exact (indepFun_zeroEntry_entry hG_m hG_ind i₀ μ₀).comp measurable_id
      Complex.continuous_re.measurable
  have hindR : IndepFun R (fun q ↦ (U q, V q)) Pprod := by
    have h4 := indepFun_prod_pair_two (aemeasurable_zeroEntryRe_of hX_m i₀ μ₀) hU_P
      (aemeasurable_zeroEntryRe_of hG_m i₀ μ₀) hV_PG hX_zero_ind hG_zero_ind
    have hReq : R = (fun pair ↦ trigInterpMatrix θ pair.1 pair.2) ∘
        fun q ↦ (Matrix.zeroEntryRe (X n q.1) i₀ μ₀, Matrix.zeroEntryRe (G q.2) i₀ μ₀) :=
      funext fun q ↦ zeroEntryRe_trigInterpMatrix θ (X n q.1) (G q.2) i₀ μ₀
    rw [hReq]
    exact h4.comp (measurable_trigInterpMatrix_prod θ) measurable_id
  have hindUV : IndepFun U V Pprod := indepFun_prod_fst_snd hU_P hV_PG
  have hU0 : ∫ q, U q ∂Pprod = 0 := by
    rw [integral_comp_mp' hf_mp hU_P.aestronglyMeasurable]
    exact integral_re_eq_zero_of_mean (hX_m i₀ μ₀) (hX_int i₀ μ₀) (hX_mean i₀ μ₀)
  have hV0 : ∫ q, V q ∂Pprod = 0 := by
    rw [integral_comp_mp' hs_mp hV_PG.aestronglyMeasurable]
    exact integral_re_eq_zero_of_mean (hG_m i₀ μ₀) (hG_int i₀ μ₀) (hG_mean i₀ μ₀)
  have hU2 : ∫ q, U q ^ 2 ∂Pprod = (n : ℝ)⁻¹ := by
    have h1 := integral_comp_mp' hf_mp (g := fun ω ↦ (X n ω i₀ μ₀).re ^ 2)
      ((continuous_pow 2).measurable.comp_aemeasurable hU_P).aestronglyMeasurable
    have heq : (fun ω ↦ (X n ω i₀ μ₀).re ^ 2) = fun ω ↦ ‖X n ω i₀ μ₀‖ ^ 2 := funext fun ω ↦ by
      rw [Complex.sq_norm, Complex.normSq_apply, hX_re ω i₀ μ₀]; ring
    exact h1.trans (by rw [heq]; exact hX_var i₀ μ₀)
  have hV2 : ∫ q, V q ^ 2 ∂Pprod = (n : ℝ)⁻¹ := by
    have h1 := integral_comp_mp' hs_mp (g := fun g ↦ (G g i₀ μ₀).re ^ 2)
      ((continuous_pow 2).measurable.comp_aemeasurable hV_PG).aestronglyMeasurable
    have heq : (fun g ↦ (G g i₀ μ₀).re ^ 2) = fun g ↦ ‖G g i₀ μ₀‖ ^ 2 := funext fun g ↦ by
      rw [Complex.sq_norm, Complex.normSq_apply, hG_re g i₀ μ₀]; ring
    exact h1.trans (by rw [heq]; exact hG_var i₀ μ₀)
  have hV34 := realGaussianDataMatrix_entry_moments34 (p := p) hn i₀ μ₀
  have hV3 : ∫ q, V q ^ 3 ∂Pprod = 0 :=
    (integral_comp_mp' hs_mp (g := fun g ↦ (G g i₀ μ₀).re ^ 3)
      ((continuous_pow 3).measurable.comp_aemeasurable hV_PG).aestronglyMeasurable).trans hV34.1
  have hV4 : ∫ q, V q ^ 4 ∂Pprod = 3 * ((n : ℝ)⁻¹) ^ 2 :=
    (integral_comp_mp' hs_mp (g := fun g ↦ (G g i₀ μ₀).re ^ 4)
      ((continuous_pow 4).measurable.comp_aemeasurable hV_PG).aestronglyMeasurable).trans hV34.2
  have hrecon : ∀ q, Matrix.singleEntryUpdate (R q) i₀ μ₀ 1
      (Real.cos θ * U q + Real.sin θ * V q) = A q := by
    intro q
    have hz : (A q i₀ μ₀).re = Real.cos θ * U q + Real.sin θ * V q := by
      simp [A, U, V, trigInterpMatrix_def, -Complex.ofReal_cos, -Complex.ofReal_sin]
    rw [← hz]; exact Matrix.singleEntryUpdate_zeroEntryRe (A q) i₀ μ₀
  have hrev : ∀ q, R q = Matrix.singleEntryUpdate (A q) i₀ μ₀ 1
      (-(Real.cos θ * U q + Real.sin θ * V q)) := by
    intro q
    have hz : (A q i₀ μ₀).re = Real.cos θ * U q + Real.sin θ * V q := by
      simp [A, U, V, trigInterpMatrix_def, -Complex.ofReal_cos, -Complex.ofReal_sin]
    rw [← hz]; exact Matrix.zeroEntryRe_eq_singleEntryUpdate_neg (A q) i₀ μ₀
  have hU_mom := real_coord_moments_from_complex hf_mp hn hU_P
    (fun ω ↦ Complex.abs_re_le_norm _) (fun k hk ↦ ⟨(hX_mom k hk).1, (hX_mom k hk).2 i₀ μ₀⟩)
  have hV_mom := real_coord_moments_from_complex hs_mp hn hV_PG
    (fun g ↦ Complex.abs_re_le_norm _) (fun k hk ↦ ⟨(hG_mom k hk).1, (hG_mom k hk).2 i₀ μ₀⟩)
  have hBcancel_nn := (norm_nonneg _).trans hc1.1
  have hbd : |∫ q, (-Real.sin θ * (X n q.1 i₀ μ₀).re + Real.cos θ * (G q.2 i₀ μ₀).re) *
      (deriv bbpECutoff (Matrix.resolventEdgeIntegral (A q) E₁ E₂ η) *
        iteratedDeriv 1 (fun t : ℝ ↦ Matrix.resolventEdgeIntegral
          (Matrix.singleEntryUpdate (A q) i₀ μ₀ 1 t) E₁ E₂ η) 0) ∂Pprod| ≤
      edgeGreenCoordBound p n q μ E₁ E₂ η C₀ Ψ τ CF pBad :=
    abs_integral_trig_coord_bound hp hn θ i₀ μ₀ norm_one (by simp)
      hR_aem hU_aem hV_aem hindR hindUV hU0 hV0 le_rfl (by positivity) hU2 hV2 hV3 hV4
      hrecon hrev hU_mom hV_mom hη hC₀ hΨ hΨC hτ hτ1 hτ2 hCF hF (q := q) hpBad_nn hBcancel_nn
      hm_norm hm_im (hpBad_all θ hθ) hA_aem ⟨hc1, hc2⟩
  linarith only [hbd, hBc_nn]

/-- **Finite-`n` complex (`β = 2`) edge Green function comparison theorem**: compares
`E[bbpECutoff (resolventEdgeIntegral (X n) E₁ E₂ η)]` with the matching complex Gaussian
expectation with explicit `θ`-independent error `edgeGreenComparisonBound`. -/
theorem abs_integral_edgeCutoff_sub_complexGaussian_le
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {pDim : ℕ → ℕ} {X : ∀ n, Ω n → Matrix (Fin (pDim n)) (Fin n) ℂ} {μ : ℕ → ℝ}
    (hX : IsSampleCovarianceDataEnsemble P pDim X μ)
    (hC : IsComplexDataEnsemble P pDim X)
    {n : ℕ} (hn : 1 ≤ n)
    {E₁ E₂ η C₀ Ψ τ CF : ℝ} (hη : 0 < η) (hC₀ : 1 ≤ C₀) (hΨ : 0 < Ψ)
    (hΨC : 4 * Ψ ≤ C₀) (hτ : 0 < τ) (hτ1 : τ ≤ (8 * C₀)⁻¹) (hτ2 : 16 * C₀ ^ 2 * τ ≤ Ψ)
    (hCF : 1 ≤ CF) (hF : ∀ k ≤ 5, ∀ x : ℝ, |iteratedDeriv k bbpECutoff x| ≤ CF)
    {q : ℕ} {pBad : ℝ} (hpBad_nn : 0 ≤ pBad)
    (hm_norm :
      let γn : ℝ := (pDim n : ℝ) / n
      let w₁ : ℂ := (E₁ : ℂ) + (η : ℂ) * I
      let w₂ : ℂ := (E₂ : ℂ) + (η : ℂ) * I
      ‖mpStieltjesScaled 1 γn w₁‖ ≤ C₀ ∧ ‖mpStieltjesScaled 1 γn w₂‖ ≤ C₀ ∧
      ‖w₁ * mpCompanionScaled 1 γn w₁‖ ≤ C₀ ∧ ‖w₂ * mpCompanionScaled 1 γn w₂‖ ≤ C₀)
    (hm_im :
      let γn : ℝ := (pDim n : ℝ) / n
      let w₁ : ℂ := (E₁ : ℂ) + (η : ℂ) * I
      let w₂ : ℂ := (E₂ : ℂ) + (η : ℂ) * I
      |(mpStieltjesScaled 1 γn w₁).im| ≤ Ψ ∧ |(mpStieltjesScaled 1 γn w₂).im| ≤ Ψ ∧
      |(w₁ * mpCompanionScaled 1 γn w₁).im| ≤ Ψ ∧ |(w₂ * mpCompanionScaled 1 γn w₂).im| ≤ Ψ)
    (hpBad_all : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      let γn : ℝ := (pDim n : ℝ) / n
      let w₁ : ℂ := (E₁ : ℂ) + (η : ℂ) * I
      let w₂ : ℂ := (E₂ : ℂ) + (η : ℂ) * I
      ((P n).prod (stdComplexMatrixMeasure (pDim n) n)).real
        {q | ¬Matrix.ResolventLocalGood
          (trigInterpMatrix θ (X n q.1) (complexGaussianDataMatrix (pDim n) n q.2))
          w₁ w₂ (mpStieltjesScaled 1 γn w₁) (mpStieltjesScaled 1 γn w₂)
          (w₁ * mpCompanionScaled 1 γn w₁) (w₂ * mpCompanionScaled 1 γn w₂) Ψ} ≤ pBad) :
    |∫ ω, bbpECutoff (Matrix.resolventEdgeIntegral (X n ω) E₁ E₂ η) ∂(P n) -
      ∫ g, bbpECutoff (Matrix.resolventEdgeIntegral
        (complexGaussianDataMatrix (pDim n) n g) E₁ E₂ η) ∂stdComplexMatrixMeasure (pDim n) n| ≤
      edgeGreenComparisonBound (pDim n) n q μ E₁ E₂ η C₀ Ψ τ CF pBad := by
  set p := pDim n
  set PG := stdComplexMatrixMeasure p n
  set G : Matrix (Fin p) (Fin n) ℂ → Matrix (Fin p) (Fin n) ℂ := complexGaussianDataMatrix p n
  set Pprod := (P n).prod PG
  have hX_n := (isSampleCovarianceDataEnsemble_def P pDim X μ).mp hX n hn
  obtain ⟨hp, hX_m, hX_ind, hX_mean, hX_var, hX_mom⟩ := hX_n
  have hX_cplx := (isComplexDataEnsemble_def P pDim X).mp hC n hn
  have hG_ens := isSampleCovarianceDataEnsemble_complexGaussianDataMatrix (pDim := pDim)
    (fun k hk ↦ ((isSampleCovarianceDataEnsemble_def P pDim X μ).mp hX k hk).1)
  have hG_n := (isSampleCovarianceDataEnsemble_def (fun k ↦ stdComplexMatrixMeasure (pDim k) k) pDim
    (fun k ↦ complexGaussianDataMatrix (pDim k) k) gaussianMomentBound).mp hG_ens n hn
  obtain ⟨_, hG_m, hG_ind, hG_mean, hG_var, hG_mom⟩ := hG_n
  have hG_cplx := (isComplexDataEnsemble_def (fun k ↦ stdComplexMatrixMeasure (pDim k) k) pDim
    (fun k ↦ complexGaussianDataMatrix (pDim k) k)).mp
    (isComplexDataEnsemble_complexGaussianDataMatrix pDim) n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hX_int : ∀ i j, Integrable (fun ω ↦ ‖X n ω i j‖) (P n) := fun i j ↦
    integrable_norm_of_sampleCov_entry hn fun k hk ↦ ⟨(hX_mom k hk).1, (hX_mom k hk).2 i j⟩
  have hG_int : ∀ i j, Integrable (fun g ↦ ‖G g i j‖) PG := fun i j ↦
    integrable_norm_of_sampleCov_entry hn fun k hk ↦ ⟨(hG_mom k hk).1, (hG_mom k hk).2 i j⟩
  have hBc_nn : 0 ≤ edgeGreenCoordBound p n q μ E₁ E₂ η C₀ Ψ τ CF pBad :=
    edgeGreenCoordBound_nonneg (fun k hk ↦ (hX_mom k hk).1) hC₀ hΨ hτ hCF hpBad_nn
  have hmain := abs_integral_edgeCutoff_sub_of_coord_bound hX_m hG_m hX_int hG_int
    (E₁ := E₁) (E₂ := E₂) hη hCF hF
    (B_pair := 2 * edgeGreenCoordBound p n q μ E₁ E₂ η C₀ Ψ τ CF pBad) (by linarith) ?_
  · refine hmain.trans (le_of_eq ?_)
    rw [edgeGreenComparisonBound_def]; ring
  intro θ hθ i₀ μ₀
  dsimp only
  have hA_ens := isSampleCovarianceDataEnsemble_trigInterpComplexGaussian hX θ
  have hA_n := (isSampleCovarianceDataEnsemble_def
    (fun k ↦ (P k).prod (stdComplexMatrixMeasure (pDim k) k)) pDim
    (fun k q ↦ trigInterpMatrix θ (X k q.1) (complexGaussianDataMatrix (pDim k) k q.2))
    (trigInterpMomentBound μ gaussianMomentBound)).mp hA_ens n hn
  obtain ⟨_, hA_m, hA_ind, hA_mean, hA_var, hA_mom⟩ := hA_n
  have hA_cplx := (isComplexDataEnsemble_def
    (fun k ↦ (P k).prod (stdComplexMatrixMeasure (pDim k) k)) pDim
    (fun k q ↦ trigInterpMatrix θ (X k q.1) (complexGaussianDataMatrix (pDim k) k q.2))).mp
    (isComplexDataEnsemble_trigInterpComplexGaussian hX hC θ) n hn
  have hc1 := norm_integral_deriv_edgeCutoff_mul_resolvent_offdiag_le hp hn hA_m hA_ind hA_mean
    hA_var hA_mom (Or.inr hA_cplx) hη hC₀ hΨ hΨC hτ hτ1 hτ2 hCF hF (Or.inl rfl) (q := q)
    hpBad_nn hm_norm hm_im (hpBad_all θ hθ) i₀ μ₀
  have hc2 := norm_integral_deriv_edgeCutoff_mul_resolvent_offdiag_le hp hn hA_m hA_ind hA_mean
    hA_var hA_mom (Or.inr hA_cplx) hη hC₀ hΨ hΨC hτ hτ1 hτ2 hCF hF (Or.inr rfl) (q := q)
    hpBad_nn hm_norm hm_im (hpBad_all θ hθ) i₀ μ₀
  have hBcancel_nn := (norm_nonneg _).trans hc1.1
  have hf_mp := MeasureTheory.measurePreserving_fst (μ := P n) (ν := PG)
  have hs_mp := MeasureTheory.measurePreserving_snd (μ := P n) (ν := PG)
  set A : Ω n × Matrix (Fin p) (Fin n) ℂ → Matrix (Fin p) (Fin n) ℂ :=
    fun q ↦ trigInterpMatrix θ (X n q.1) (G q.2)
  have hA_aem : AEMeasurable A Pprod :=
    aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ hA_m i j
  have hX_split := indepFun_zeroEntryRe_re_and_zeroEntryIm_im hX_m hX_ind i₀ μ₀ (hX_cplx i₀ μ₀).1
  have hG_split := indepFun_zeroEntryRe_re_and_zeroEntryIm_im hG_m hG_ind i₀ μ₀ (hG_cplx i₀ μ₀).1
  have hσle : (2 * (n : ℝ))⁻¹ ≤ (n : ℝ)⁻¹ := inv_anti₀ hn0 (by linarith only [hn0])
  have hV34 := complexGaussianDataMatrix_entry_moments34 (p := p) hn i₀ μ₀
  have hX_sq := integral_re_im_sq_eq_half_inv hn (hX_m i₀ μ₀) (hX_var i₀ μ₀)
    (hX_cplx i₀ μ₀).2 ((hX_mom 2 (by omega)).2 i₀ μ₀).1
  have hG_sq := integral_re_im_sq_eq_half_inv hn (hG_m i₀ μ₀) (hG_var i₀ μ₀)
    (hG_cplx i₀ μ₀).2 ((hG_mom 2 (by omega)).2 i₀ μ₀).1
  have hre_bd : |∫ q, (-Real.sin θ * (X n q.1 i₀ μ₀).re + Real.cos θ * (G q.2 i₀ μ₀).re) *
      (deriv bbpECutoff (Matrix.resolventEdgeIntegral (A q) E₁ E₂ η) *
        iteratedDeriv 1 (fun t : ℝ ↦ Matrix.resolventEdgeIntegral
          (Matrix.singleEntryUpdate (A q) i₀ μ₀ 1 t) E₁ E₂ η) 0) ∂Pprod| ≤
      edgeGreenCoordBound p n q μ E₁ E₂ η C₀ Ψ τ CF pBad := by
    set R := fun q : Ω n × Matrix (Fin p) (Fin n) ℂ ↦ Matrix.zeroEntryRe (A q) i₀ μ₀
    set U := fun q : Ω n × Matrix (Fin p) (Fin n) ℂ ↦ (X n q.1 i₀ μ₀).re
    set V := fun q : Ω n × Matrix (Fin p) (Fin n) ℂ ↦ (G q.2 i₀ μ₀).re
    have hU_P : AEMeasurable (fun ω ↦ (X n ω i₀ μ₀).re) (P n) :=
      Complex.continuous_re.measurable.comp_aemeasurable (hX_m i₀ μ₀)
    have hV_PG : AEMeasurable (fun g ↦ (G g i₀ μ₀).re) PG :=
      Complex.continuous_re.measurable.comp_aemeasurable (hG_m i₀ μ₀)
    have hU_aem : AEMeasurable U Pprod :=
      hU_P.comp_quasiMeasurePreserving hf_mp.quasiMeasurePreserving
    have hV_aem : AEMeasurable V Pprod :=
      hV_PG.comp_quasiMeasurePreserving hs_mp.quasiMeasurePreserving
    have hindR : IndepFun R (fun q ↦ (U q, V q)) Pprod := by
      have h4 := indepFun_prod_pair_two (aemeasurable_zeroEntryRe_of hX_m i₀ μ₀) hU_P
        (aemeasurable_zeroEntryRe_of hG_m i₀ μ₀) hV_PG hX_split.1 hG_split.1
      have hReq : R = (fun pair ↦ trigInterpMatrix θ pair.1 pair.2) ∘
          fun q ↦ (Matrix.zeroEntryRe (X n q.1) i₀ μ₀, Matrix.zeroEntryRe (G q.2) i₀ μ₀) :=
        funext fun q ↦ zeroEntryRe_trigInterpMatrix θ (X n q.1) (G q.2) i₀ μ₀
      rw [hReq]; exact h4.comp (measurable_trigInterpMatrix_prod θ) measurable_id
    have hU0 : ∫ q, U q ∂Pprod = 0 := by
      rw [integral_comp_mp' hf_mp hU_P.aestronglyMeasurable]
      exact integral_re_eq_zero_of_mean (hX_m i₀ μ₀) (hX_int i₀ μ₀) (hX_mean i₀ μ₀)
    have hV0 : ∫ q, V q ∂Pprod = 0 := by
      rw [integral_comp_mp' hs_mp hV_PG.aestronglyMeasurable]
      exact integral_re_eq_zero_of_mean (hG_m i₀ μ₀) (hG_int i₀ μ₀) (hG_mean i₀ μ₀)
    have hU2 : ∫ q, U q ^ 2 ∂Pprod = (2 * (n : ℝ))⁻¹ :=
      (integral_comp_mp' hf_mp (g := fun ω ↦ (X n ω i₀ μ₀).re ^ 2)
        ((continuous_pow 2).measurable.comp_aemeasurable hU_P).aestronglyMeasurable).trans hX_sq.1
    have hV2 : ∫ q, V q ^ 2 ∂Pprod = (2 * (n : ℝ))⁻¹ :=
      (integral_comp_mp' hs_mp (g := fun g ↦ (G g i₀ μ₀).re ^ 2)
        ((continuous_pow 2).measurable.comp_aemeasurable hV_PG).aestronglyMeasurable).trans hG_sq.1
    have hV3 : ∫ q, V q ^ 3 ∂Pprod = 0 :=
      (integral_comp_mp' hs_mp (g := fun g ↦ (G g i₀ μ₀).re ^ 3)
        ((continuous_pow 3).measurable.comp_aemeasurable hV_PG).aestronglyMeasurable).trans hV34.1
    have hV4 : ∫ q, V q ^ 4 ∂Pprod = 3 * ((2 * (n : ℝ))⁻¹) ^ 2 :=
      (integral_comp_mp' hs_mp (g := fun g ↦ (G g i₀ μ₀).re ^ 4)
        ((continuous_pow 4).measurable.comp_aemeasurable hV_PG).aestronglyMeasurable).trans
        hV34.2.1
    have hrecon : ∀ q, Matrix.singleEntryUpdate (R q) i₀ μ₀ 1
        (Real.cos θ * U q + Real.sin θ * V q) = A q := by
      intro q
      have hz : (A q i₀ μ₀).re = Real.cos θ * U q + Real.sin θ * V q := by
        simp [A, U, V, trigInterpMatrix_def, -Complex.ofReal_cos, -Complex.ofReal_sin]
      rw [← hz]; exact Matrix.singleEntryUpdate_zeroEntryRe (A q) i₀ μ₀
    have hrev : ∀ q, R q = Matrix.singleEntryUpdate (A q) i₀ μ₀ 1
        (-(Real.cos θ * U q + Real.sin θ * V q)) := by
      intro q
      have hz : (A q i₀ μ₀).re = Real.cos θ * U q + Real.sin θ * V q := by
        simp [A, U, V, trigInterpMatrix_def, -Complex.ofReal_cos, -Complex.ofReal_sin]
      rw [← hz]; exact Matrix.zeroEntryRe_eq_singleEntryUpdate_neg (A q) i₀ μ₀
    exact abs_integral_trig_coord_bound hp hn θ i₀ μ₀ norm_one (by simp)
      (aemeasurable_zeroEntryRe_of hA_m i₀ μ₀) hU_aem hV_aem hindR
      (indepFun_prod_fst_snd hU_P hV_PG) hU0 hV0 hσle (by positivity) hU2 hV2 hV3 hV4
      hrecon hrev
      (real_coord_moments_from_complex hf_mp hn hU_P (fun ω ↦ Complex.abs_re_le_norm _)
        fun k hk ↦ ⟨(hX_mom k hk).1, (hX_mom k hk).2 i₀ μ₀⟩)
      (real_coord_moments_from_complex hs_mp hn hV_PG (fun g ↦ Complex.abs_re_le_norm _)
        fun k hk ↦ ⟨(hG_mom k hk).1, (hG_mom k hk).2 i₀ μ₀⟩)
      hη hC₀ hΨ hΨC hτ hτ1 hτ2 hCF hF (q := q) hpBad_nn hBcancel_nn
      hm_norm hm_im (hpBad_all θ hθ) hA_aem ⟨hc1, hc2⟩
  have him_bd : |∫ q, (-Real.sin θ * (X n q.1 i₀ μ₀).im + Real.cos θ * (G q.2 i₀ μ₀).im) *
      (deriv bbpECutoff (Matrix.resolventEdgeIntegral (A q) E₁ E₂ η) *
        iteratedDeriv 1 (fun t : ℝ ↦ Matrix.resolventEdgeIntegral
          (Matrix.singleEntryUpdate (A q) i₀ μ₀ I t) E₁ E₂ η) 0) ∂Pprod| ≤
      edgeGreenCoordBound p n q μ E₁ E₂ η C₀ Ψ τ CF pBad := by
    set R := fun q : Ω n × Matrix (Fin p) (Fin n) ℂ ↦ Matrix.zeroEntryIm (A q) i₀ μ₀
    set U := fun q : Ω n × Matrix (Fin p) (Fin n) ℂ ↦ (X n q.1 i₀ μ₀).im
    set V := fun q : Ω n × Matrix (Fin p) (Fin n) ℂ ↦ (G q.2 i₀ μ₀).im
    have hU_P : AEMeasurable (fun ω ↦ (X n ω i₀ μ₀).im) (P n) :=
      Complex.continuous_im.measurable.comp_aemeasurable (hX_m i₀ μ₀)
    have hV_PG : AEMeasurable (fun g ↦ (G g i₀ μ₀).im) PG :=
      Complex.continuous_im.measurable.comp_aemeasurable (hG_m i₀ μ₀)
    have hU_aem : AEMeasurable U Pprod :=
      hU_P.comp_quasiMeasurePreserving hf_mp.quasiMeasurePreserving
    have hV_aem : AEMeasurable V Pprod :=
      hV_PG.comp_quasiMeasurePreserving hs_mp.quasiMeasurePreserving
    have hindR : IndepFun R (fun q ↦ (U q, V q)) Pprod := by
      have h4 := indepFun_prod_pair_two (aemeasurable_zeroEntryIm_of hX_m i₀ μ₀) hU_P
        (aemeasurable_zeroEntryIm_of hG_m i₀ μ₀) hV_PG hX_split.2 hG_split.2
      have hReq : R = (fun pair ↦ trigInterpMatrix θ pair.1 pair.2) ∘
          fun q ↦ (Matrix.zeroEntryIm (X n q.1) i₀ μ₀, Matrix.zeroEntryIm (G q.2) i₀ μ₀) :=
        funext fun q ↦ zeroEntryIm_trigInterpMatrix θ (X n q.1) (G q.2) i₀ μ₀
      rw [hReq]; exact h4.comp (measurable_trigInterpMatrix_prod θ) measurable_id
    have hU0 : ∫ q, U q ∂Pprod = 0 := by
      rw [integral_comp_mp' hf_mp hU_P.aestronglyMeasurable]
      exact integral_im_eq_zero_of_mean (hX_m i₀ μ₀) (hX_int i₀ μ₀) (hX_mean i₀ μ₀)
    have hV0 : ∫ q, V q ∂Pprod = 0 := by
      rw [integral_comp_mp' hs_mp hV_PG.aestronglyMeasurable]
      exact integral_im_eq_zero_of_mean (hG_m i₀ μ₀) (hG_int i₀ μ₀) (hG_mean i₀ μ₀)
    have hU2 : ∫ q, U q ^ 2 ∂Pprod = (2 * (n : ℝ))⁻¹ :=
      (integral_comp_mp' hf_mp (g := fun ω ↦ (X n ω i₀ μ₀).im ^ 2)
        ((continuous_pow 2).measurable.comp_aemeasurable hU_P).aestronglyMeasurable).trans hX_sq.2
    have hV2 : ∫ q, V q ^ 2 ∂Pprod = (2 * (n : ℝ))⁻¹ :=
      (integral_comp_mp' hs_mp (g := fun g ↦ (G g i₀ μ₀).im ^ 2)
        ((continuous_pow 2).measurable.comp_aemeasurable hV_PG).aestronglyMeasurable).trans hG_sq.2
    have hV3 : ∫ q, V q ^ 3 ∂Pprod = 0 :=
      (integral_comp_mp' hs_mp (g := fun g ↦ (G g i₀ μ₀).im ^ 3)
        ((continuous_pow 3).measurable.comp_aemeasurable hV_PG).aestronglyMeasurable).trans
        hV34.2.2.1
    have hV4 : ∫ q, V q ^ 4 ∂Pprod = 3 * ((2 * (n : ℝ))⁻¹) ^ 2 :=
      (integral_comp_mp' hs_mp (g := fun g ↦ (G g i₀ μ₀).im ^ 4)
        ((continuous_pow 4).measurable.comp_aemeasurable hV_PG).aestronglyMeasurable).trans
        hV34.2.2.2
    have hrecon : ∀ q, Matrix.singleEntryUpdate (R q) i₀ μ₀ I
        (Real.cos θ * U q + Real.sin θ * V q) = A q := by
      intro q
      have hz : (A q i₀ μ₀).im = Real.cos θ * U q + Real.sin θ * V q := by
        simp [A, U, V, trigInterpMatrix_def, -Complex.ofReal_cos, -Complex.ofReal_sin]
      rw [← hz]; exact Matrix.singleEntryUpdate_zeroEntryIm (A q) i₀ μ₀
    have hrev : ∀ q, R q = Matrix.singleEntryUpdate (A q) i₀ μ₀ I
        (-(Real.cos θ * U q + Real.sin θ * V q)) := by
      intro q
      have hz : (A q i₀ μ₀).im = Real.cos θ * U q + Real.sin θ * V q := by
        simp [A, U, V, trigInterpMatrix_def, -Complex.ofReal_cos, -Complex.ofReal_sin]
      rw [← hz]; exact Matrix.zeroEntryIm_eq_singleEntryUpdate_neg (A q) i₀ μ₀
    exact abs_integral_trig_coord_bound hp hn θ i₀ μ₀ Complex.norm_I (by simp)
      (aemeasurable_zeroEntryIm_of hA_m i₀ μ₀) hU_aem hV_aem hindR
      (indepFun_prod_fst_snd hU_P hV_PG) hU0 hV0 hσle (by positivity) hU2 hV2 hV3 hV4
      hrecon hrev
      (real_coord_moments_from_complex hf_mp hn hU_P (fun ω ↦ Complex.abs_im_le_norm _)
        fun k hk ↦ ⟨(hX_mom k hk).1, (hX_mom k hk).2 i₀ μ₀⟩)
      (real_coord_moments_from_complex hs_mp hn hV_PG (fun g ↦ Complex.abs_im_le_norm _)
        fun k hk ↦ ⟨(hG_mom k hk).1, (hG_mom k hk).2 i₀ μ₀⟩)
      hη hC₀ hΨ hΨC hτ hτ1 hτ2 hCF hF (q := q) hpBad_nn hBcancel_nn
      hm_norm hm_im (hpBad_all θ hθ) hA_aem ⟨hc1, hc2⟩
  linarith only [hre_bd, him_bd]

end MainComparison

end ProbabilityTheory
