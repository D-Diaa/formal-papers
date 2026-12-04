/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import PaperLib.Optimization.Stochastic.KernelDRO.Basic
public import Mathlib.MeasureTheory.Measure.Prokhorov
import PaperLib.Optimization.Convex.FenchelRockafellar
import PaperLib.Analysis.Variational.InfimalConvolution
import PaperLib.Optimization.Minimax.SionMinimax
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact
import TauCeti.Topology.Semicontinuity.Approximation

/-!
# Strong Duality, Representer Equivalence, and Stochastic Minimax for Kernel MMD-DRO

Fenchel--Rockafellar strong duality, primal attainment, orthogonal-projection representer
equivalence, hypothesis sharpness witnesses, and Sion minimax interchange for distributionally
robust optimization over RKHS maximum mean discrepancy (MMD) ambiguity balls.

## Main declarations

* `PaperLib.Optimization.mmdDROPrimalVal`, `mmdDRODualObj`, `mmdDRODualVal`,
  `mmdDROPrimalVal_le_mmdDRODualVal`, `rkhsFeatureComb`,
  `exists_rkhs_sampled_dual_iff_exists_gram_representer`: weak duality and Gram representer.
* `PaperLib.Optimization.continuousMapOfRKHS`, `isCompact_probabilityMeasure_mmdAmbiguityBall`,
  `mmdDROPrimalVal_eq_mmdDRODualVal_of_continuous`, `exists_isMaxOn_mmdAmbiguityBall_of_continuous`
  (and `_of_upperSemicontinuous`): weak compactness, strong duality, and primal attainment.
* `PaperLib.Optimization.mmdDRO_duality_gap_indicator_Ioc`,
  `mmdDRO_dual_not_attained_indicator_Ici`, `sup_inf_cvar_obj_eq_inf_sup_of_continuous`
  (`_of_upperSemicontinuous`), `sup_cvar_obj_nonpos_iff_forall_pos_exists_rkhs`: sharpness & CVaR.

## References

* M. Staib & S. Jegelka, *Distributionally Robust Optimization and Generalization in Kernel
  Methods* (2019), `arXiv:1905.10943`.
* J.-J. Zhu et al., *Kernel Distributionally Robust Optimization* (2021), `arXiv:2006.06981`.
* K. Muandet et al., *Kernel Mean Embedding of Distributions* (2017), DOI: `10.1561/2200000060`.
* H. H. Bauschke & P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces* (2017), DOI: `10.1007/978-3-319-48311-5`.
-/

public section

open MeasureTheory Set Filter ContinuousLinearMap PaperLib.Matrix.PosSemidef
open scoped InnerProductSpace NNReal ENNReal Topology BoundedContinuousFunction

namespace PaperLib.Optimization
/-! ### 1. Primal & Dual MMD-DRO Objectives and Unconditional Weak Duality -/
section WeakDuality
variable {Ξ : Type*} {k : Ξ → Ξ → ℝ}

/-- The **primal MMD-DRO worst-case expectation** `sup_{P ∈ B_k(μ₀, ε)} ∫ ξ, ℓ ξ ∂P`. -/
noncomputable def mmdDROPrimalVal [MeasurableSpace Ξ] (hk : Matrix.PosSemidef k)
    (μ₀ : Measure Ξ) (ε : ℝ) (ℓ : Ξ → ℝ) : ℝ :=
  sSup ((fun P : Measure Ξ ↦ ∫ ξ, ℓ ξ ∂P) '' mmdAmbiguityBall hk μ₀ ε)
/-- Definitional unfolding of `PaperLib.Optimization.mmdDROPrimalVal`. -/
theorem mmdDROPrimalVal_def [MeasurableSpace Ξ] (hk : Matrix.PosSemidef k)
    (μ₀ : Measure Ξ) (ε : ℝ) (ℓ : Ξ → ℝ) :
    mmdDROPrimalVal hk μ₀ ε ℓ =
      sSup ((fun P : Measure Ξ ↦ ∫ ξ, ℓ ξ ∂P) '' mmdAmbiguityBall hk μ₀ ε) := by rfl
/-- The **dual MMD-DRO objective** `g₀ + ⟪g, m₀⟫_ℝ + ε * ‖g‖` at `m₀ : hk.KolmogorovSpace`. -/
noncomputable def mmdDRODualObj (hk : Matrix.PosSemidef k) (m₀ : hk.KolmogorovSpace)
    (ε g₀ : ℝ) (g : hk.KolmogorovSpace) : ℝ := g₀ + ⟪g, m₀⟫_ℝ + ε * ‖g‖
/-- Definitional unfolding of `PaperLib.Optimization.mmdDRODualObj`. -/
theorem mmdDRODualObj_def (hk : Matrix.PosSemidef k) (m₀ : hk.KolmogorovSpace)
    (ε g₀ : ℝ) (g : hk.KolmogorovSpace) :
    mmdDRODualObj hk m₀ ε g₀ g = g₀ + ⟪g, m₀⟫_ℝ + ε * ‖g‖ := by rfl
/-- The **dual MMD-DRO optimal value** `inf {g₀ + ⟪g, m₀⟫_ℝ + ε * ‖g‖ | ∀ ξ, ℓ ξ ≤ g₀ + g ξ}`. -/
noncomputable def mmdDRODualVal (hk : Matrix.PosSemidef k) (m₀ : hk.KolmogorovSpace)
    (ε : ℝ) (ℓ : Ξ → ℝ) : ℝ := sInf {v : ℝ | ∃ (g₀ : ℝ) (g : hk.KolmogorovSpace),
    (let : RKHS ℝ hk.KolmogorovSpace Ξ ℝ := hk.rkhs; ∀ ξ, ℓ ξ ≤ g₀ + g ξ) ∧
      mmdDRODualObj hk m₀ ε g₀ g = v}
/-- Definitional unfolding of `PaperLib.Optimization.mmdDRODualVal`. -/
theorem mmdDRODualVal_def (hk : Matrix.PosSemidef k) (m₀ : hk.KolmogorovSpace) (ε : ℝ) (ℓ : Ξ → ℝ) :
    mmdDRODualVal hk m₀ ε ℓ = sInf {v : ℝ | ∃ (g₀ : ℝ) (g : hk.KolmogorovSpace),
        (let : RKHS ℝ hk.KolmogorovSpace Ξ ℝ := hk.rkhs; ∀ ξ, ℓ ξ ≤ g₀ + g ξ) ∧
          mmdDRODualObj hk m₀ ε g₀ g = v} := by rfl
/-- Monotonicity of `mmdDRODualObj` with respect to the ambiguity radius `ε₁ ≤ ε₂`. -/
theorem mmdDRODualObj_mono_eps (hk : Matrix.PosSemidef k) (m₀ : hk.KolmogorovSpace)
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (g₀ : ℝ) (g : hk.KolmogorovSpace) :
    mmdDRODualObj hk m₀ ε₁ g₀ g ≤ mmdDRODualObj hk m₀ ε₂ g₀ g := by
  rw [mmdDRODualObj_def, mmdDRODualObj_def]; gcongr
/-- For `0 ≤ ε`, the linear term `g₀ + ⟪g, m₀⟫_ℝ` is bounded above by `mmdDRODualObj`. -/
theorem mmdDRODualObj_nonneg_eps (hk : Matrix.PosSemidef k) (m₀ : hk.KolmogorovSpace)
    {ε : ℝ} (hε : 0 ≤ ε) (g₀ : ℝ) (g : hk.KolmogorovSpace) :
    g₀ + ⟪g, m₀⟫_ℝ ≤ mmdDRODualObj hk m₀ ε g₀ g := by
  have h0 : mmdDRODualObj hk m₀ 0 g₀ g = g₀ + ⟪g, m₀⟫_ℝ := by simp [mmdDRODualObj_def]
  exact h0 ▸ mmdDRODualObj_mono_eps hk m₀ hε g₀ g

/-- **Pointwise majorization bound**: for any probability measure `P` with `mmd hk P μ₀ ≤ ε`
integrating `hk.kolmogorovFeature` and `ℓ`, and any `(g₀, g)` satisfying `∀ ξ, ℓ ξ ≤ g₀ + g ξ`, `∫
ξ, ℓ ξ ∂P ≤ mmdDRODualObj hk (hk.kernelMeanEmbedding μ₀) ε g₀ g`. -/
theorem integral_le_mmdDRODualObj [MeasurableSpace Ξ] (hk : Matrix.PosSemidef k)
    {μ₀ P : Measure Ξ} [IsProbabilityMeasure P] {ε : ℝ} (hmmd : mmd hk P μ₀ ≤ ε)
    (hΦ : Integrable hk.kolmogorovFeature P) {ℓ : Ξ → ℝ} (hℓ : Integrable ℓ P)
    {g₀ : ℝ} {g : hk.KolmogorovSpace}
    (hdom : let : RKHS ℝ hk.KolmogorovSpace Ξ ℝ := hk.rkhs; ∀ ξ, ℓ ξ ≤ g₀ + g ξ) :
    ∫ ξ, ℓ ξ ∂P ≤ mmdDRODualObj hk (hk.kernelMeanEmbedding μ₀) ε g₀ g := by
  let : RKHS ℝ hk.KolmogorovSpace Ξ ℝ := hk.rkhs
  have hint_le : ∫ ξ, ℓ ξ ∂P ≤ g₀ + ⟪g, hk.kernelMeanEmbedding P⟫_ℝ :=
    (integral_mono hℓ ((integrable_const g₀).add (integrable_rkhs_apply hk hΦ g)) hdom).trans_eq
      (by
        dsimp only [Pi.add_apply]
        rw [integral_add (integrable_const g₀) (integrable_rkhs_apply hk hΦ g), integral_const,
          probReal_univ, one_smul, integral_rkhs_apply_eq_inner hk hΦ g])
  have hcs : ⟪g, hk.kernelMeanEmbedding P - hk.kernelMeanEmbedding μ₀⟫_ℝ ≤ ε * ‖g‖ :=
    (real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (mmd_def hk P μ₀ ▸ hmmd) (norm_nonneg g)).trans_eq (mul_comm _ _))
  rw [mmdDRODualObj_def]; rw [inner_sub_right] at hcs; linarith

/-- **Unconditional MMD-DRO weak duality**: whenever the ambiguity ball is nonempty, every ball
member integrates `hk.kolmogorovFeature` and `ℓ`, and `ℓ` admits at least one RKHS majorant `g₀ +
g`, `mmdDROPrimalVal hk μ₀ ε ℓ ≤ mmdDRODualVal hk (hk.kernelMeanEmbedding μ₀) ε ℓ`. -/
theorem mmdDROPrimalVal_le_mmdDRODualVal [MeasurableSpace Ξ] (hk : Matrix.PosSemidef k)
    {μ₀ : Measure Ξ} {ε : ℝ} (hne : (mmdAmbiguityBall hk μ₀ ε).Nonempty)
    (hΦ : ∀ P ∈ mmdAmbiguityBall hk μ₀ ε, Integrable hk.kolmogorovFeature P)
    {ℓ : Ξ → ℝ} (hℓ : ∀ P ∈ mmdAmbiguityBall hk μ₀ ε, Integrable ℓ P)
    (hdual : ∃ (g₀ : ℝ) (g : hk.KolmogorovSpace),
      let : RKHS ℝ hk.KolmogorovSpace Ξ ℝ := hk.rkhs; ∀ ξ, ℓ ξ ≤ g₀ + g ξ) :
    mmdDROPrimalVal hk μ₀ ε ℓ ≤ mmdDRODualVal hk (hk.kernelMeanEmbedding μ₀) ε ℓ := by
  let : RKHS ℝ hk.KolmogorovSpace Ξ ℝ := hk.rkhs; obtain ⟨g₀', g', hdom'⟩ := hdual
  rw [mmdDROPrimalVal_def, mmdDRODualVal_def]
  refine le_csInf ⟨mmdDRODualObj hk (hk.kernelMeanEmbedding μ₀) ε g₀' g', g₀', g', hdom', rfl⟩ ?_
  rintro _ ⟨g₀, g, hdom, rfl⟩; refine csSup_le (hne.image _) fun _ ⟨P, hP, hp⟩ ↦ hp ▸ ?_
  have := (mem_mmdAmbiguityBall_iff.mp hP).1
  exact integral_le_mmdDRODualObj hk (mem_mmdAmbiguityBall_iff.mp hP).2 (hΦ P hP) (hℓ P hP) hdom
private lemma mmdDRODualVal_mono_loss (hk : Matrix.PosSemidef k) (m₀ : hk.KolmogorovSpace)
    {ε : ℝ} {ℓ₁ ℓ₂ : Ξ → ℝ} (hle : ∀ ξ, ℓ₁ ξ ≤ ℓ₂ ξ)
    (hbdd : BddBelow {v : ℝ | ∃ (g₀ : ℝ) (g : hk.KolmogorovSpace),
      (let : RKHS ℝ hk.KolmogorovSpace Ξ ℝ := hk.rkhs; ∀ ξ, ℓ₁ ξ ≤ g₀ + g ξ) ∧
        mmdDRODualObj hk m₀ ε g₀ g = v})
    (hfeas : ∃ (g₀ : ℝ) (g : hk.KolmogorovSpace),
      let : RKHS ℝ hk.KolmogorovSpace Ξ ℝ := hk.rkhs; ∀ ξ, ℓ₂ ξ ≤ g₀ + g ξ) :
    mmdDRODualVal hk m₀ ε ℓ₁ ≤ mmdDRODualVal hk m₀ ε ℓ₂ := by
  let : RKHS ℝ hk.KolmogorovSpace Ξ ℝ := hk.rkhs; obtain ⟨g₀', g', hdom'⟩ := hfeas
  rw [mmdDRODualVal_def, mmdDRODualVal_def]
  exact le_csInf ⟨mmdDRODualObj hk m₀ ε g₀' g', g₀', g', hdom', rfl⟩
    fun _ ⟨g₀, g, hdom, hv⟩ ↦ hv ▸ csInf_le hbdd ⟨g₀, g, fun ξ ↦ (hle ξ).trans (hdom ξ), rfl⟩
private lemma bddAbove_image_integral_of_le [MeasurableSpace Ξ] (hk : Matrix.PosSemidef k)
    (μ₀ : Measure Ξ) (ε : ℝ) {f : Ξ → ℝ}
    (hf : ∀ P ∈ mmdAmbiguityBall hk μ₀ ε, Integrable f P) {B : ℝ} (hB : ∀ ξ, f ξ ≤ B) :
    BddAbove ((fun P : Measure Ξ ↦ ∫ ξ, f ξ ∂P) '' mmdAmbiguityBall hk μ₀ ε) :=
  ⟨B, fun _ ⟨P, hP, hp⟩ ↦ hp ▸ by
    have := (mem_mmdAmbiguityBall_iff.mp hP).1
    exact (integral_mono (hf P hP) (integrable_const B) hB).trans_eq (by simp)⟩
private lemma convex_epigraph_mmdDRODualObj (hk : Matrix.PosSemidef k)
    (m₀ : hk.KolmogorovSpace) {ε : ℝ} (hε : 0 ≤ ε) :
    Convex ℝ {p : (ℝ × hk.KolmogorovSpace) × ℝ |
      ((mmdDRODualObj hk m₀ ε p.1.1 p.1.2 : ℝ) : EReal) ≤ (p.2 : EReal)} := by
  rintro ⟨⟨g₀₁, g₁⟩, r₁⟩ h₁ ⟨⟨g₀₂, g₂⟩, r₂⟩ h₂ a b ha hb _hab
  simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff, mmdDRODualObj_def, Prod.smul_fst,
    Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at h₁ h₂ ⊢
  have hnorm : ‖a • g₁ + b • g₂‖ ≤ a * ‖g₁‖ + b * ‖g₂‖ := (norm_add_le _ _).trans
    (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  nlinarith [mul_le_mul_of_nonneg_left hnorm hε]

end WeakDuality
/-! ### 2. Robust Representer Equivalence via Orthogonal Projection -/
section Representer
variable {Ξ : Type*} {k : Ξ → Ξ → ℝ}
/-- A finite linear combination `∑ j, γ j • hk.kolmogorovFeature (ξ j)` in `hk.KolmogorovSpace`. -/
noncomputable def rkhsFeatureComb (hk : Matrix.PosSemidef k) {N : ℕ}
    (ξ : Fin N → Ξ) (γ : Fin N → ℝ) : hk.KolmogorovSpace :=
  ∑ j : Fin N, γ j • hk.kolmogorovFeature (ξ j)
/-- Definitional unfolding of `PaperLib.Optimization.rkhsFeatureComb`. -/
theorem rkhsFeatureComb_def (hk : Matrix.PosSemidef k) {N : ℕ} (ξ : Fin N → Ξ) (γ : Fin N → ℝ) :
    rkhsFeatureComb hk ξ γ = ∑ j : Fin N, γ j • hk.kolmogorovFeature (ξ j) := by rfl
/-- Pointwise evaluation of `rkhsFeatureComb hk ξ γ` in the canonical RKHS. -/
theorem rkhsFeatureComb_apply (hk : Matrix.PosSemidef k) {N : ℕ}
    (ξ : Fin N → Ξ) (γ : Fin N → ℝ) (x : Ξ) :
    let : RKHS ℝ hk.KolmogorovSpace Ξ ℝ := hk.rkhs
    (rkhsFeatureComb hk ξ γ) x = ∑ j : Fin N, γ j * k (ξ j) x := by
  intro; rw [rkhsFeatureComb_def, hk.rkhs_apply, inner_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [real_inner_smul_right, real_inner_comm, hk.inner_kolmogorovFeature]
/-- Squared Hilbert norm of `rkhsFeatureComb hk ξ γ` as a Gram quadratic form. -/
theorem norm_rkhsFeatureComb_sq (hk : Matrix.PosSemidef k) {N : ℕ} (ξ : Fin N → Ξ) (γ : Fin N → ℝ) :
    ‖rkhsFeatureComb hk ξ γ‖ ^ 2 = ∑ i : Fin N, ∑ j : Fin N, γ i * γ j * k (ξ i) (ξ j) := by
  rw [rkhsFeatureComb_def, ← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [inner_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [real_inner_smul_left, real_inner_smul_right, hk.inner_kolmogorovFeature]; ring
/-- Hilbert norm of `rkhsFeatureComb hk ξ γ` as the square root of the Gram quadratic form. -/
theorem norm_rkhsFeatureComb_eq_sqrt (hk : Matrix.PosSemidef k) {N : ℕ}
    (ξ : Fin N → Ξ) (γ : Fin N → ℝ) :
    ‖rkhsFeatureComb hk ξ γ‖ = Real.sqrt (∑ i : Fin N, ∑ j : Fin N, γ i * γ j * k (ξ i) (ξ j)) := by
  rw [← norm_rkhsFeatureComb_sq hk ξ γ, Real.sqrt_sq (norm_nonneg _)]

/-- Every vector in `Submodule.span ℝ (Set.range fun j ↦ hk.kolmogorovFeature (ξ j))` has the form
`rkhsFeatureComb hk ξ γ`. -/
theorem exists_rkhsFeatureComb_of_mem_span (hk : Matrix.PosSemidef k) {N : ℕ}
    (ξ : Fin N → Ξ) {g : hk.KolmogorovSpace}
    (hg : g ∈ Submodule.span ℝ (Set.range fun j : Fin N ↦ hk.kolmogorovFeature (ξ j))) :
    ∃ γ : Fin N → ℝ, rkhsFeatureComb hk ξ γ = g := by classical
  induction hg using Submodule.span_induction with
  | mem _ hx => obtain ⟨j, rfl⟩ := hx; exact ⟨Pi.single j 1, by simp [rkhsFeatureComb_def]⟩
  | zero => exact ⟨0, by simp [rkhsFeatureComb_def]⟩
  | add _ _ _ _ ihx ihy =>
    obtain ⟨γ₁, rfl⟩ := ihx; obtain ⟨γ₂, rfl⟩ := ihy
    exact ⟨γ₁ + γ₂, by simp [rkhsFeatureComb_def, add_smul, Finset.sum_add_distrib]⟩
  | smul c _ _ ihx =>
    obtain ⟨γ, rfl⟩ := ihx; exact ⟨c • γ, by simp [rkhsFeatureComb_def, mul_smul, Finset.smul_sum]⟩

/-- **Robust representer equivalence via orthogonal projection**: for any finite sample `ξ : Fin N →
Ξ`, radius `0 ≤ ε`, sample lower bounds `f : Fin N → ℝ`, and threshold `v : ℝ`, finite-sample RKHS
dual feasibility is equivalent to Gram-matrix quadratic feasibility. -/
theorem exists_rkhs_sampled_dual_iff_exists_gram_representer (hk : Matrix.PosSemidef k) {N : ℕ}
    (ξ : Fin N → Ξ) {ε : ℝ} (hε : 0 ≤ ε) (f : Fin N → ℝ) (v : ℝ) :
    (∃ (g₀ : ℝ) (g : hk.KolmogorovSpace),
      (let : RKHS ℝ hk.KolmogorovSpace Ξ ℝ := hk.rkhs; ∀ i : Fin N, f i ≤ g₀ + g (ξ i)) ∧
        mmdDRODualObj hk (empiricalFeatureMean hk ξ) ε g₀ g ≤ v) ↔ ∃ (g₀ : ℝ) (γ : Fin N → ℝ),
        (∀ i : Fin N, f i ≤ g₀ + ∑ j : Fin N, γ j * k (ξ j) (ξ i)) ∧
          g₀ + (N : ℝ)⁻¹ * (∑ i : Fin N, ∑ j : Fin N, γ j * k (ξ j) (ξ i)) +
            ε * Real.sqrt (∑ i : Fin N, ∑ j : Fin N, γ i * γ j * k (ξ i) (ξ j)) ≤ v := by
  let : RKHS ℝ hk.KolmogorovSpace Ξ ℝ := hk.rkhs; let V : Submodule ℝ hk.KolmogorovSpace :=
    Submodule.span ℝ (Set.range fun j : Fin N ↦ hk.kolmogorovFeature (ξ j))
  have hV_fin : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hinner_comb : ∀ γ : Fin N → ℝ, ⟪rkhsFeatureComb hk ξ γ, empiricalFeatureMean hk ξ⟫_ℝ =
        (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, γ j * k (ξ j) (ξ i) := fun γ ↦ by
    rw [empiricalFeatureMean_def, inner_smul_right, inner_sum]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [real_inner_comm, ← hk.rkhs_apply, rkhsFeatureComb_apply]
  constructor
  · rintro ⟨g₀, g, hdom, hobj⟩; set gProj : hk.KolmogorovSpace := V.starProjection g
    have horth_inner : ∀ x ∈ V, ⟪gProj, x⟫_ℝ = ⟪g, x⟫_ℝ := fun x hx ↦ by
      have h0 := (Submodule.mem_orthogonal' V _).mp (V.sub_starProjection_mem_orthogonal g) x hx
      rw [inner_sub_left, sub_eq_zero] at h0; exact h0.symm
    have hfeat_mem : ∀ i : Fin N, hk.kolmogorovFeature (ξ i) ∈ V := fun i ↦
      Submodule.subset_span ⟨i, rfl⟩
    have hmean_mem : empiricalFeatureMean hk ξ ∈ V := by
      rw [empiricalFeatureMean_def]; exact V.smul_mem _ (V.sum_mem fun i _ ↦ hfeat_mem i)
    obtain ⟨γ, hγ⟩ := exists_rkhsFeatureComb_of_mem_span hk ξ (V.starProjection_apply_mem g)
    refine ⟨g₀, γ, fun i ↦ ?_, ?_⟩
    · have hi := hdom i; rw [hk.rkhs_apply, real_inner_comm, ← horth_inner _ (hfeat_mem i),
        real_inner_comm, ← hk.rkhs_apply, show gProj = rkhsFeatureComb hk ξ γ from hγ.symm,
        rkhsFeatureComb_apply] at hi; exact hi
    · rw [← hinner_comb γ, ← norm_rkhsFeatureComb_eq_sqrt hk ξ γ, hγ]
      have hnorm_le : ‖gProj‖ ≤ ‖g‖ := V.norm_starProjection_apply_le g
      exact (by rw [mmdDRODualObj_def, mmdDRODualObj_def, horth_inner _ hmean_mem]; gcongr :
        mmdDRODualObj hk (empiricalFeatureMean hk ξ) ε g₀ gProj ≤
          mmdDRODualObj hk (empiricalFeatureMean hk ξ) ε g₀ g).trans hobj
  · rintro ⟨g₀, γ, hdom, hobj⟩; refine ⟨g₀, rkhsFeatureComb hk ξ γ, fun i ↦ ?_, ?_⟩
    · rw [rkhsFeatureComb_apply]; exact hdom i
    · rw [mmdDRODualObj_def, hinner_comb γ, norm_rkhsFeatureComb_eq_sqrt hk ξ γ]; exact hobj

end Representer
/-! ### 3. Weak Compactness, Strong MMD-DRO Duality, Sharpness, and Stochastic Minimax -/
section StrongDuality
variable {Ξ : Type*} [TopologicalSpace Ξ] [CompactSpace Ξ] {k : Ξ → Ξ → ℝ}
private lemma exists_diag_nonneg_bound (hkc : Continuous (Function.uncurry k)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : Ξ, k ξ ξ ≤ C := by
  obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image
    (hkc.comp (continuous_id.prodMk continuous_id)).continuousOn
  exact ⟨max B 0, le_max_right B 0, fun ξ ↦ (hB ⟨ξ, Set.mem_univ ξ, rfl⟩).trans (le_max_left B 0)⟩

/-- The canonical continuous linear embedding `hk.KolmogorovSpace →L[ℝ] C(Ξ, ℝ)` sending `g` to `ξ ↦
g ξ` on a compact space `Ξ` for a jointly continuous positive-semidefinite kernel `k`. -/
noncomputable def continuousMapOfRKHS (hk : Matrix.PosSemidef k)
    (hkc : Continuous (Function.uncurry k)) : hk.KolmogorovSpace →L[ℝ] C(Ξ, ℝ) :=
  let : RKHS ℝ hk.KolmogorovSpace Ξ ℝ := hk.rkhs; let C : ℝ := (exists_diag_nonneg_bound hkc).choose
  have hC : 0 ≤ C ∧ ∀ ξ : Ξ, k ξ ξ ≤ C := (exists_diag_nonneg_bound hkc).choose_spec
  LinearMap.mkContinuous
    { toFun := fun g ↦
        ⟨fun ξ ↦ g ξ, (continuous_const.inner (hk.continuous_kolmogorovFeature hkc)).congr
          fun ξ ↦ by rw [hk.rkhs_apply, real_inner_comm]⟩
      map_add' := fun g₁ g₂ ↦ by ext ξ; simp [hk.rkhs_apply, inner_add_right]
      map_smul' := fun c g ↦ by ext ξ; simp [hk.rkhs_apply, inner_smul_right] }
    (Real.sqrt C)
    fun g ↦ by
      rw [ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg g))]
      intro ξ; exact abs_rkhs_apply_le_sqrt_mul_norm_of_le hk g (hC.2 ξ)

/-- Pointwise evaluation of `continuousMapOfRKHS`. -/
@[simp]
theorem continuousMapOfRKHS_apply (hk : Matrix.PosSemidef k)
    (hkc : Continuous (Function.uncurry k)) (g : hk.KolmogorovSpace) (ξ : Ξ) :
    let : RKHS ℝ hk.KolmogorovSpace Ξ ℝ := hk.rkhs
    continuousMapOfRKHS hk hkc g ξ = g ξ := by intro; simp [continuousMapOfRKHS, hk.rkhs_apply]
private noncomputable def droDualOperator (hk : Matrix.PosSemidef k)
    (hkc : Continuous (Function.uncurry k)) : (ℝ × hk.KolmogorovSpace) →L[ℝ] C(Ξ, ℝ) :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight (1 : C(Ξ, ℝ))).comp
      (ContinuousLinearMap.fst ℝ ℝ hk.KolmogorovSpace) +
    (continuousMapOfRKHS hk hkc).comp (ContinuousLinearMap.snd ℝ ℝ hk.KolmogorovSpace)
private lemma droDualOperator_apply (hk : Matrix.PosSemidef k)
    (hkc : Continuous (Function.uncurry k)) (g₀ : ℝ) (g : hk.KolmogorovSpace) (ξ : Ξ) :
    droDualOperator hk hkc (g₀, g) ξ = g₀ + continuousMapOfRKHS hk hkc g ξ := by
  change g₀ * (1 : ℝ) + continuousMapOfRKHS hk hkc g ξ = _
  rw [mul_one]

section CompactBorel
variable [MeasurableSpace Ξ] [T2Space Ξ] [BorelSpace Ξ]
omit [T2Space Ξ] in
private lemma integrable_continuousMap (f : C(Ξ, ℝ)) (μ : Measure Ξ) [IsFiniteMeasure μ] :
    Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
omit [T2Space Ξ] in
private lemma integral_continuousMap_le_norm (f : C(Ξ, ℝ)) (P : Measure Ξ)
    [IsProbabilityMeasure P] : ∫ ξ, f ξ ∂P ≤ ‖f‖ :=
  (integral_mono (integrable_continuousMap f P) (integrable_const _)
    fun ξ ↦ (le_abs_self _).trans (ContinuousMap.norm_coe_le_norm f ξ)).trans_eq (by simp)
omit [T2Space Ξ] in
private lemma bddAbove_image_integral_continuousMap (hk : Matrix.PosSemidef k)
    (μ₀ : Measure Ξ) (ε : ℝ) (f : C(Ξ, ℝ)) :
    BddAbove ((fun P : Measure Ξ ↦ ∫ ξ, f ξ ∂P) '' mmdAmbiguityBall hk μ₀ ε) :=
  bddAbove_image_integral_of_le hk μ₀ ε
    (fun P hP ↦ by have := (mem_mmdAmbiguityBall_iff.mp hP).1; exact integrable_continuousMap f P)
    fun ξ ↦ (le_abs_self _).trans (ContinuousMap.norm_coe_le_norm f ξ)
omit [T2Space Ξ] in
private lemma integral_continuousMapOfRKHS (hk : Matrix.PosSemidef k)
    (hkc : Continuous (Function.uncurry k)) (μ : Measure Ξ) [IsFiniteMeasure μ]
    (g : hk.KolmogorovSpace) :
    ∫ ξ, continuousMapOfRKHS hk hkc g ξ ∂μ = ⟪g, hk.kernelMeanEmbedding μ⟫_ℝ :=
  integral_rkhs_apply_eq_inner hk (hk.integrable_kolmogorovFeature hkc μ) g
omit [T2Space Ξ] in
private lemma mmd_le_iff_forall_norm_le_one (hk : Matrix.PosSemidef k)
    (hkc : Continuous (Function.uncurry k)) (μ : ProbabilityMeasure Ξ) (μ₀ : Measure Ξ) (ε : ℝ) :
    mmd hk (μ : Measure Ξ) μ₀ ≤ ε ↔ 0 ≤ ε ∧ ∀ g : hk.KolmogorovSpace, ‖g‖ ≤ 1 →
        (∫ ξ, continuousMapOfRKHS hk hkc g ξ ∂(μ : Measure Ξ)) -
          ⟪g, hk.kernelMeanEmbedding μ₀⟫_ℝ ≤ ε := by
  set v : hk.KolmogorovSpace := hk.kernelMeanEmbedding (μ : Measure Ξ) - hk.kernelMeanEmbedding μ₀
  have hv_inner : ∀ g : hk.KolmogorovSpace, (∫ ξ, continuousMapOfRKHS hk hkc g ξ ∂(μ : Measure Ξ)) -
        ⟪g, hk.kernelMeanEmbedding μ₀⟫_ℝ = ⟪g, v⟫_ℝ := fun g ↦ by
    rw [integral_continuousMapOfRKHS hk hkc (μ : Measure Ξ) g, ← inner_sub_right]
  rw [mmd_def]; simp_rw [hv_inner]; constructor
  · intro hv; exact ⟨(norm_nonneg v).trans hv, fun g hg ↦ (real_inner_le_norm g v).trans
      ((mul_le_mul hg hv (norm_nonneg v) zero_le_one).trans_eq (one_mul ε))⟩
  · rintro ⟨hε, hall⟩; by_cases hv0 : v = 0
    · have hv_eq : hk.kernelMeanEmbedding (μ : Measure Ξ) - hk.kernelMeanEmbedding μ₀ = 0 := hv0
      rw [hv_eq, norm_zero]; exact hε
    · have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have h1 := hall (‖v‖⁻¹ • v) (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
          inv_mul_cancel₀ hnorm_pos.ne'])
      rwa [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hnorm_pos.ne', one_mul] at h1
/-- **Weak compactness of the MMD ambiguity ball**: on a compact Hausdorff Borel space `Ξ` with a
jointly continuous positive-semidefinite kernel `k`, `{μ : ProbabilityMeasure Ξ | mmd hk μ μ₀ ≤ ε}`
is compact in the topology of weak convergence of probability measures. -/
theorem isCompact_probabilityMeasure_mmdAmbiguityBall
    (hk : Matrix.PosSemidef k) (hkc : Continuous (Function.uncurry k)) (μ₀ : Measure Ξ) (ε : ℝ) :
    IsCompact {μ : ProbabilityMeasure Ξ | mmd hk (μ : Measure Ξ) μ₀ ≤ ε} := by
  have heq : {μ : ProbabilityMeasure Ξ | mmd hk (μ : Measure Ξ) μ₀ ≤ ε} =
      {_μ : ProbabilityMeasure Ξ | 0 ≤ ε} ∩
        ⋂ (g : hk.KolmogorovSpace) (_ : ‖g‖ ≤ 1), {μ : ProbabilityMeasure Ξ |
            (∫ ξ, continuousMapOfRKHS hk hkc g ξ ∂(μ : Measure Ξ)) -
              ⟪g, hk.kernelMeanEmbedding μ₀⟫_ℝ ≤ ε} := by
    ext μ; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      mmd_le_iff_forall_norm_le_one hk hkc μ μ₀ ε]
  rw [heq]; exact IsClosed.isCompact (IsClosed.inter (isClosed_le continuous_const continuous_const)
    (isClosed_iInter fun g ↦ isClosed_iInter fun _ ↦ isClosed_le
      ((ProbabilityMeasure.continuous_integral_continuousMap (continuousMapOfRKHS hk hkc g)).sub
        continuous_const) continuous_const))
private lemma le_zero_of_forall_pos_div_le {x c : ℝ} (h : ∀ t : ℝ, 0 < t → x ≤ c / t) : x ≤ 0 :=
  le_of_forall_pos_le_add fun δ hδ ↦ by
    set t : ℝ := |c| / δ + 1; have hnonneg : 0 ≤ |c| / δ := by positivity
    have ht : 0 < t := by linarith
    have hdiv : c / t ≤ δ := (div_le_iff₀ ht).mpr
      ((le_abs_self c).trans (((div_le_iff₀ hδ).mp (by linarith : |c| / δ ≤ t)).trans_eq
        (mul_comm t δ)))
    linarith [h t ht]
private lemma exists_fenchel_continuous_attainment (hk : Matrix.PosSemidef k)
    (hkc : Continuous (Function.uncurry k)) (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀]
    {ε : ℝ} (hε : 0 ≤ ε) (ℓ : C(Ξ, ℝ)) :
    ∃ P ∈ mmdAmbiguityBall hk μ₀ ε,
      mmdDRODualVal hk (hk.kernelMeanEmbedding μ₀) ε ℓ ≤ ∫ ξ, ℓ ξ ∂P := by
  let : RKHS ℝ hk.KolmogorovSpace Ξ ℝ := hk.rkhs
  set m₀ : hk.KolmogorovSpace := hk.kernelMeanEmbedding μ₀; set A := droDualOperator hk hkc
  let f : (ℝ × hk.KolmogorovSpace) → EReal := fun x ↦ ((mmdDRODualObj hk m₀ ε x.1 x.2 : ℝ) : EReal)
  let Kdom : Set C(Ξ, ℝ) := {h : C(Ξ, ℝ) | ∀ ξ : Ξ, ℓ ξ ≤ h ξ}
  let ψ : C(Ξ, ℝ) → EReal := TauCeti.erealIndicator Kdom
  have hmem_iff : ∀ (g₀ : ℝ) (g : hk.KolmogorovSpace), A (g₀, g) ∈ Kdom ↔ ∀ ξ : Ξ, ℓ ξ ≤ g₀ + g ξ :=
    fun g₀ g ↦ forall_congr' fun ξ ↦ by
      simp only [A, droDualOperator_apply, continuousMapOfRKHS_apply]
  have hψ_epi : Convex ℝ {p : C(Ξ, ℝ) × ℝ | ψ p.1 ≤ p.2} :=
    TauCeti.convex_epigraph_erealIndicator_iff.mpr fun h₁ hh₁ h₂ hh₂ a b ha hb hab ξ ↦ by
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
      have hlin : ℓ ξ = a * ℓ ξ + b * ℓ ξ := by rw [← add_mul, hab, one_mul]
      linarith [mul_le_mul_of_nonneg_left (hh₁ ξ) ha, mul_le_mul_of_nonneg_left (hh₂ ξ) hb]
  let x₀ : ℝ × hk.KolmogorovSpace := (‖ℓ‖ + 1, 0)
  have hx₀_dom : A x₀ ∈ Kdom := fun ξ ↦ by
    have hℓξ := (le_abs_self (ℓ ξ)).trans (ContinuousMap.norm_coe_le_norm ℓ ξ)
    simp only [A, x₀, droDualOperator_apply, continuousMapOfRKHS_apply, hk.rkhs_apply,
      inner_zero_right, add_zero]; linarith
  have hq : TauCeti.HasFenchelQualification f ψ A := by
    rw [TauCeti.hasFenchelQualification_iff]
    refine ⟨fun _ ↦ EReal.coe_ne_bot _, fun _ ↦ TauCeti.erealIndicator_ne_bot _ _,
      x₀, Metric.ball (A x₀) 1, 0, Metric.ball_mem_nhds (A x₀) zero_lt_one,
      EReal.coe_ne_top _, fun y hy ↦ ?_⟩
    have hyK : y ∈ Kdom := fun ξ ↦ by
      have hpt : |y ξ - (A x₀) ξ| < 1 :=
        (ContinuousMap.norm_coe_le_norm (y - A x₀) ξ).trans_lt (by simpa [dist_eq_norm] using hy)
      have hAx₀ : (A x₀) ξ = ‖ℓ‖ + 1 := by simp [A, x₀, droDualOperator_apply]
      have hℓξ := (le_abs_self (ℓ ξ)).trans (ContinuousMap.norm_coe_le_norm ℓ ξ)
      linarith [(abs_lt.mp hpt).1]
    dsimp only [ψ]; rw [TauCeti.erealIndicator_of_mem hyK, EReal.coe_zero]
  set d : ℝ := mmdDRODualVal hk m₀ ε ℓ
  have hfp_ge : (d : EReal) ≤ TauCeti.fenchelPrimalVal f ψ A := by
    rw [TauCeti.le_fenchelPrimalVal_iff]; rintro ⟨g₀, g⟩; by_cases hg : A (g₀, g) ∈ Kdom
    · simp only [f, ψ, TauCeti.erealIndicator_of_mem hg, add_zero, EReal.coe_le_coe_iff]
      refine csInf_le ⟨∫ ξ, ℓ ξ ∂μ₀, fun w ⟨b₀, b, hb, hw⟩ ↦ hw ▸ integral_le_mmdDRODualObj hk
        (by simp [hε]) (hk.integrable_kolmogorovFeature hkc μ₀) (integrable_continuousMap ℓ μ₀) hb⟩
        ⟨g₀, g, (hmem_iff g₀ g).mp hg, rfl⟩
    · dsimp only [ψ]; rw [TauCeti.erealIndicator_of_notMem hg]; exact le_top
  have hfp_ne_bot : TauCeti.fenchelPrimalVal f ψ A ≠ ⊥ :=
    (lt_of_lt_of_le (EReal.bot_lt_coe d) hfp_ge).ne'
  have hfp_eq : TauCeti.fenchelPrimalVal f ψ A = (d : EReal) := by
    refine le_antisymm ?_ hfp_ge
    rw [← EReal.coe_toReal (TauCeti.fenchelPrimalVal_lt_top hq).ne hfp_ne_bot, EReal.coe_le_coe_iff]
    refine le_csInf ⟨mmdDRODualObj hk m₀ ε (‖ℓ‖ + 1) 0, ‖ℓ‖ + 1, 0,
      (hmem_iff (‖ℓ‖ + 1) 0).mp hx₀_dom, rfl⟩ fun v ⟨g₀, g, hdom, hv⟩ ↦ hv ▸ ?_
    have hle := TauCeti.fenchelPrimalVal_le f ψ A (g₀, g)
    simp only [f, ψ, TauCeti.erealIndicator_of_mem ((hmem_iff g₀ g).mpr hdom), add_zero] at hle
    rwa [← EReal.coe_toReal (TauCeti.fenchelPrimalVal_lt_top hq).ne hfp_ne_bot,
      EReal.coe_le_coe_iff] at hle
  obtain ⟨yStar, _, hyStar⟩ := TauCeti.exists_fenchelDual_attainment
    (convex_epigraph_mmdDRODualObj hk m₀ hε) hψ_epi hq hfp_ne_bot
  rw [hfp_eq] at hyStar
  have hc₁_ne_top : TauCeti.fenchelConjugate TauCeti.strongDualPairing f (-yStar.comp A) ≠ ⊤ := by
    intro htop; rw [htop, EReal.top_add_of_ne_bot (TauCeti.IsProper.fenchelConjugate_ne_bot _
      (TauCeti.isProper_erealIndicator_iff.mpr ⟨A x₀, hx₀_dom⟩) yStar)] at hyStar; simp at hyStar
  have hc₂_ne_top : TauCeti.fenchelConjugate TauCeti.strongDualPairing ψ yStar ≠ ⊤ := by
    intro htop; rw [htop, EReal.add_top_of_ne_bot (TauCeti.IsProper.fenchelConjugate_ne_bot _
      (TauCeti.isProper_coe _) (-yStar.comp A))] at hyStar; simp at hyStar
  set C₁ : ℝ := (TauCeti.fenchelConjugate TauCeti.strongDualPairing f (-yStar.comp A)).toReal
  have hC₁_eq : TauCeti.fenchelConjugate TauCeti.strongDualPairing f (-yStar.comp A) =
      (C₁ : EReal) := (EReal.coe_toReal hc₁_ne_top
    (TauCeti.IsProper.fenchelConjugate_ne_bot _ (TauCeti.isProper_coe _) _)).symm
  have hC₁_bound : ∀ (g₀ : ℝ) (g : hk.KolmogorovSpace),
      -yStar (A (g₀, g)) - mmdDRODualObj hk m₀ ε g₀ g ≤ C₁ := fun g₀ g ↦ by
    have hle := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing f (g₀, g) (-yStar.comp A)
    rwa [hC₁_eq, TauCeti.strongDualPairing_apply, neg_apply, ContinuousLinearMap.comp_apply,
      ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
  have hA_lin : ∀ (g₀ : ℝ) (g : hk.KolmogorovSpace),
      A (g₀, g) = g₀ • (1 : C(Ξ, ℝ)) + continuousMapOfRKHS hk hkc g := fun g₀ g ↦
    DFunLike.ext _ _ fun _ ↦ by simp [A, droDualOperator_apply]
  have hyStar_one : yStar 1 = -1 := by
    have hsmul : ∀ t : ℝ, (-yStar 1 - 1) * t ≤ C₁ := fun t ↦ by
      have h1 := hC₁_bound t 0
      rw [hA_lin, map_zero, add_zero, map_smul, smul_eq_mul, mmdDRODualObj_def] at h1
      simp only [inner_zero_left, norm_zero, mul_zero, add_zero] at h1; linarith
    have hle0 := le_zero_of_forall_pos_div_le (x := -yStar 1 - 1) (c := C₁) fun t ht ↦
      (le_div_iff₀ ht).mpr (hsmul t)
    have hge0 := le_zero_of_forall_pos_div_le (x := -(-yStar 1 - 1)) (c := C₁) fun t ht ↦
      (le_div_iff₀ ht).mpr (by linarith [hsmul (-t)])
    linarith
  have hyStar_rkhs : ∀ g : hk.KolmogorovSpace,
      (-yStar) (continuousMapOfRKHS hk hkc g) - ⟪g, m₀⟫_ℝ ≤ ε * ‖g‖ := fun g ↦ by
    refine sub_nonpos.mp (le_zero_of_forall_pos_div_le (c := C₁) fun t ht ↦ ?_)
    have h1 := hC₁_bound 0 (t • g)
    rw [hA_lin, zero_smul, zero_add, map_smul, map_smul, smul_eq_mul, mmdDRODualObj_def] at h1
    simp only [zero_add, real_inner_smul_left, norm_smul, Real.norm_of_nonneg ht.le, neg_apply]
      at h1 ⊢; rw [le_div_iff₀ ht]; nlinarith
  have hc₁_zero : TauCeti.fenchelConjugate TauCeti.strongDualPairing f (-yStar.comp A) = 0 := by
    refine le_antisymm (TauCeti.fenchelConjugate_le _ fun ⟨g₀, g⟩ ↦ ?_) ?_
    · rw [TauCeti.strongDualPairing_apply, neg_apply, ContinuousLinearMap.comp_apply,
        ← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff, hA_lin,
        map_add, map_smul, smul_eq_mul, hyStar_one, mmdDRODualObj_def]
      have hg := hyStar_rkhs g; simp only [neg_apply] at hg; linarith
    · have h0 := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing f (0, 0) (-yStar.comp A)
      have hA0 : A (0, 0) = 0 := map_zero A
      rw [TauCeti.strongDualPairing_apply, neg_apply, ContinuousLinearMap.comp_apply,
        hA0, map_zero, neg_zero] at h0; simpa [f, mmdDRODualObj_def] using h0
  set C₂ : ℝ := (TauCeti.fenchelConjugate TauCeti.strongDualPairing ψ yStar).toReal
  have hC₂_eq : TauCeti.fenchelConjugate TauCeti.strongDualPairing ψ yStar = (C₂ : EReal) :=
    (EReal.coe_toReal hc₂_ne_top (TauCeti.IsProper.fenchelConjugate_ne_bot _
      (TauCeti.isProper_erealIndicator_iff.mpr ⟨A x₀, hx₀_dom⟩) yStar)).symm
  have hL_nonneg : ∀ w : C(Ξ, ℝ), 0 ≤ w → 0 ≤ (-yStar) w := fun w hw ↦ by
    have hyw : yStar w ≤ 0 := le_zero_of_forall_pos_div_le (c := C₂ - yStar ℓ) fun t ht ↦ by
      have hmem : ℓ + t • w ∈ Kdom := fun ξ ↦ by
        have hwξ : 0 ≤ w ξ := hw ξ
        simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]; nlinarith
      have hle := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing ψ (ℓ + t • w) yStar
      dsimp only [ψ] at hle
      rw [hC₂_eq, TauCeti.strongDualPairing_apply, TauCeti.erealIndicator_of_mem hmem,
        sub_zero, EReal.coe_le_coe_iff, map_add, map_smul, smul_eq_mul] at hle
      rw [le_div_iff₀ ht]; linarith
    simp only [neg_apply]; linarith
  have hc₂_eq : TauCeti.fenchelConjugate TauCeti.strongDualPairing ψ yStar = (yStar ℓ : EReal) := by
    refine le_antisymm (TauCeti.fenchelConjugate_le _ fun h ↦ ?_) ?_
    · by_cases hh : h ∈ Kdom
      · dsimp only [ψ]; rw [TauCeti.strongDualPairing_apply, TauCeti.erealIndicator_of_mem hh,
          sub_zero, EReal.coe_le_coe_iff]; have hnn := hL_nonneg (h - ℓ) fun ξ ↦ sub_nonneg.mpr
            (hh ξ); simp only [neg_apply, map_sub] at hnn; linarith
      · dsimp only [ψ]; simp [TauCeti.erealIndicator_of_notMem hh]
    · have hle := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing ψ ℓ yStar
      rw [TauCeti.strongDualPairing_apply] at hle; change (yStar ℓ : EReal) -
        TauCeti.erealIndicator Kdom ℓ ≤ _ at hle
      rw [TauCeti.erealIndicator_of_mem (fun _ ↦ le_rfl), sub_zero] at hle; exact hle
  rw [hc₁_zero, hc₂_eq, zero_add, ← EReal.coe_neg, EReal.coe_eq_coe_iff] at hyStar
  let L : C(Ξ, ℝ) →ₗ[ℝ] ℝ := (-yStar).toLinearMap; have hL1 : L 1 = 1 := by simp [L, hyStar_one]
  obtain ⟨P, hprob, _, hPint⟩ := LinearMap.exists_isProbabilityMeasure_integral_eq_div
    L (by rw [hL1]; exact zero_lt_one) hL_nonneg
  have hPint' : ∀ h : C(Ξ, ℝ), ∫ ξ, h ξ ∂P = (-yStar) h := fun h ↦ by
    rw [hPint h, hL1, div_one]; rfl
  exact ⟨P, mem_mmdAmbiguityBall_iff.mpr ⟨hprob, (mmd_le_iff_forall_norm_le_one
    hk hkc ⟨P, hprob⟩ μ₀ ε).mpr ⟨hε, fun g hg ↦ by
      rw [ProbabilityMeasure.coe_mk, hPint' (continuousMapOfRKHS hk hkc g)]
      exact (hyStar_rkhs g).trans (mul_le_of_le_one_right hε hg)⟩⟩,
    (hyStar.trans (hPint' ℓ).symm).le⟩
/-- **Strong MMD-DRO duality for continuous losses**: on a compact Hausdorff Borel space `Ξ` with a
jointly continuous positive-semidefinite kernel `k`, probability reference measure `μ₀`, and radius
`0 ≤ ε`, `mmdDROPrimalVal hk μ₀ ε ℓ = mmdDRODualVal hk (hk.kernelMeanEmbedding μ₀) ε ℓ` for every
continuous loss `ℓ : C(Ξ, ℝ)`. -/
theorem mmdDROPrimalVal_eq_mmdDRODualVal_of_continuous
    (hk : Matrix.PosSemidef k) (hkc : Continuous (Function.uncurry k)) (μ₀ : Measure Ξ)
    [IsProbabilityMeasure μ₀] {ε : ℝ} (hε : 0 ≤ ε) (ℓ : C(Ξ, ℝ)) :
    mmdDROPrimalVal hk μ₀ ε ℓ = mmdDRODualVal hk (hk.kernelMeanEmbedding μ₀) ε ℓ := by
  obtain ⟨P, hP, hle⟩ := exists_fenchel_continuous_attainment hk hkc μ₀ hε ℓ
  have hweak := mmdDROPrimalVal_le_mmdDRODualVal hk ⟨μ₀, self_mem_mmdAmbiguityBall hk μ₀ hε⟩
    (fun Q hQ ↦ by
      have := (mem_mmdAmbiguityBall_iff.mp hQ).1; exact hk.integrable_kolmogorovFeature hkc Q)
    (fun Q hQ ↦ by
      have := (mem_mmdAmbiguityBall_iff.mp hQ).1; exact integrable_continuousMap ℓ Q)
    ⟨‖ℓ‖ + 1, 0, fun ξ ↦ by
      have hℓξ := (le_abs_self (ℓ ξ)).trans (ContinuousMap.norm_coe_le_norm ℓ ξ)
      simp only [hk.rkhs_apply, inner_zero_right, add_zero]; linarith⟩
  exact le_antisymm hweak
    (hle.trans (le_csSup (bddAbove_image_integral_continuousMap hk μ₀ ε ℓ) ⟨P, hP, rfl⟩))
/-- **Primal attainment for continuous losses**: under the hypotheses of
`mmdDROPrimalVal_eq_mmdDRODualVal_of_continuous`, there exists `P ∈ mmdAmbiguityBall hk μ₀ ε`
maximizing `Q ↦ ∫ ξ, ℓ ξ ∂Q` over `mmdAmbiguityBall hk μ₀ ε`. -/
theorem exists_isMaxOn_mmdAmbiguityBall_of_continuous
    (hk : Matrix.PosSemidef k) (hkc : Continuous (Function.uncurry k)) (μ₀ : Measure Ξ)
    [IsProbabilityMeasure μ₀] {ε : ℝ} (hε : 0 ≤ ε) (ℓ : C(Ξ, ℝ)) :
    ∃ P ∈ mmdAmbiguityBall hk μ₀ ε,
      IsMaxOn (fun Q : Measure Ξ ↦ ∫ ξ, ℓ ξ ∂Q) (mmdAmbiguityBall hk μ₀ ε) P := by
  obtain ⟨P, hP, hle⟩ := exists_fenchel_continuous_attainment hk hkc μ₀ hε ℓ
  exact ⟨P, hP, fun Q hQ ↦
    (le_csSup (bddAbove_image_integral_continuousMap hk μ₀ ε ℓ) ⟨Q, hQ, rfl⟩).trans
      ((mmdDROPrimalVal_eq_mmdDRODualVal_of_continuous hk hkc μ₀ hε ℓ).trans_le hle)⟩
end CompactBorel
end StrongDuality
section MetricUSC
variable {Ξ : Type*} [MetricSpace Ξ] [CompactSpace Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ]
  {k : Ξ → Ξ → ℝ}
private lemma integrable_of_usc_bdd {ℓ : Ξ → ℝ} (hℓ_usc : UpperSemicontinuous ℓ)
    (hℓ_bdd : BddBelow (Set.range ℓ)) (Q : Measure Ξ) [IsProbabilityMeasure Q] :
    Integrable ℓ Q := by
  obtain ⟨A, hA⟩ := hℓ_bdd
  obtain ⟨B, hB⟩ := (hℓ_usc.upperSemicontinuousOn Set.univ).bddAbove_of_isCompact isCompact_univ
  refine ⟨hℓ_usc.measurable.aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (C := max |A| |B|) (ae_of_all Q fun ξ ↦ ?_)⟩
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hA ⟨ξ, rfl⟩, neg_abs_le A, le_max_left |A| |B|],
    (hB ⟨ξ, Set.mem_univ ξ, rfl⟩).trans ((le_abs_self B).trans (le_max_right |A| |B|))⟩
omit [MeasurableSpace Ξ] [BorelSpace Ξ] in
private lemma exists_antitone_continuous_approx_of_usc
    {ℓ : Ξ → ℝ} (hℓ_usc : UpperSemicontinuous ℓ) (hℓ_bdd : BddBelow (Set.range ℓ)) :
    ∃ (u : ℕ → C(Ξ, ℝ)) (A B : ℝ),
      (∀ n ξ, A ≤ u n ξ ∧ u n ξ ≤ B) ∧ (∀ m n, m ≤ n → ∀ ξ, u n ξ ≤ u m ξ) ∧
      (∀ n ξ, ℓ ξ ≤ u n ξ) ∧ (∀ ξ, Tendsto (fun n ↦ u n ξ) atTop (𝓝 (ℓ ξ))) := by
  obtain ⟨A, hA⟩ := hℓ_bdd
  obtain ⟨B, hB⟩ := (hℓ_usc.upperSemicontinuousOn Set.univ).bddAbove_of_isCompact isCompact_univ
  have hAB : ∀ ξ : Ξ, A ≤ ℓ ξ ∧ ℓ ξ ≤ B := fun ξ ↦ ⟨hA ⟨ξ, rfl⟩, hB ⟨ξ, Set.mem_univ ξ, rfl⟩⟩
  let f : Ξ → ℝ≥0∞ := fun ξ ↦ ENNReal.ofReal (B + -ℓ ξ)
  have hf_lsc : LowerSemicontinuous f := ENNReal.continuous_ofReal.comp_lowerSemicontinuous
      (lowerSemicontinuous_const.add hℓ_usc.neg) fun _ _ h ↦ ENNReal.ofReal_le_ofReal h
  obtain ⟨g, hg_mono, hg_sup⟩ := hf_lsc.exists_boundedContinuous_monotone_iSup_eq
  let u : ℕ → C(Ξ, ℝ) := fun n ↦
    ContinuousMap.const Ξ B - ⟨fun ξ ↦ (g n ξ : ℝ), NNReal.continuous_coe.comp (g n).continuous⟩
  have hg_mono' : ∀ {m n : ℕ}, m ≤ n → ∀ ξ : Ξ, (g m ξ : ℝ) ≤ (g n ξ : ℝ) :=
    fun {m n} hmn ξ ↦ by simpa using hg_mono hmn ξ
  have hg_le : ∀ n ξ, (g n ξ : ℝ) ≤ B - ℓ ξ := fun n ξ ↦ by
    have hle : ((g n ξ : ℝ≥0) : ℝ≥0∞) ≤ f ξ :=
      (hg_sup ξ) ▸ le_iSup (fun m ↦ ((g m ξ : ℝ≥0) : ℝ≥0∞)) n
    dsimp only [f] at hle; rw [← sub_eq_add_neg, ← ENNReal.ofReal_coe_nnreal] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr (hAB ξ).2)).mp hle
  refine ⟨u, A, B, fun n ξ ↦ ⟨by dsimp [u]; linarith [(hAB ξ).1, hg_le n ξ],
    by dsimp [u]; linarith [NNReal.coe_nonneg (g n ξ)]⟩,
    fun m n hmn ξ ↦ by dsimp [u]; linarith [hg_mono' hmn ξ],
    fun n ξ ↦ by dsimp [u]; linarith [hg_le n ξ], fun ξ ↦ ?_⟩
  have hsup_eq : (⨆ m, ((g m ξ : ℝ≥0) : ℝ≥0∞)) = ENNReal.ofReal (B - ℓ ξ) := by
    simpa [f, sub_eq_add_neg] using hg_sup ξ
  have htend_enn : Tendsto (fun n ↦ ((g n ξ : ℝ≥0) : ℝ≥0∞)) atTop
      (𝓝 (ENNReal.ofReal (B - ℓ ξ))) := by
    rw [← hsup_eq]; exact tendsto_atTop_iSup fun m n hmn ↦
      ENNReal.ofReal_coe_nnreal ▸ ENNReal.ofReal_coe_nnreal ▸ ENNReal.ofReal_le_ofReal (hg_mono'
        hmn ξ)
  have htend_real : Tendsto (fun n ↦ (g n ξ : ℝ)) atTop (𝓝 (B - ℓ ξ)) := by
    simpa [Function.comp_def, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (hAB ξ).2)] using
      (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp htend_enn
  simpa [u, sub_sub_cancel] using (tendsto_const_nhds (x := B)).sub htend_real
private lemma bddAbove_image_integral_of_usc (hk : Matrix.PosSemidef k) (μ₀ : Measure Ξ) (ε : ℝ)
    {ℓ : Ξ → ℝ} (hℓ_usc : UpperSemicontinuous ℓ) (hℓ_bdd : BddBelow (Set.range ℓ)) :
    BddAbove ((fun P : Measure Ξ ↦ ∫ ξ, ℓ ξ ∂P) '' mmdAmbiguityBall hk μ₀ ε) := by
  obtain ⟨B, hB⟩ := (hℓ_usc.upperSemicontinuousOn Set.univ).bddAbove_of_isCompact isCompact_univ
  exact bddAbove_image_integral_of_le hk μ₀ ε (fun Q hQ ↦ by
      have := (mem_mmdAmbiguityBall_iff.mp hQ).1; exact integrable_of_usc_bdd hℓ_usc hℓ_bdd Q)
    fun ξ ↦ hB ⟨ξ, Set.mem_univ ξ, rfl⟩
private lemma exists_usc_attainment (hk : Matrix.PosSemidef k)
    (hkc : Continuous (Function.uncurry k)) (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀]
    {ε : ℝ} (hε : 0 ≤ ε) {ℓ : Ξ → ℝ} (hℓ_usc : UpperSemicontinuous ℓ)
    (hℓ_bdd : BddBelow (Set.range ℓ)) :
    ∃ P ∈ mmdAmbiguityBall hk μ₀ ε,
      mmdDRODualVal hk (hk.kernelMeanEmbedding μ₀) ε ℓ ≤ ∫ ξ, ℓ ξ ∂P := by
  let : RKHS ℝ hk.KolmogorovSpace Ξ ℝ := hk.rkhs
  obtain ⟨u, A, B, hu_bnd, hu_anti, hu_ge, hu_lim⟩ :=
    exists_antitone_continuous_approx_of_usc hℓ_usc hℓ_bdd
  have hstep : ∀ n : ℕ, ∃ μ : ProbabilityMeasure Ξ, mmd hk (μ : Measure Ξ) μ₀ ≤ ε ∧
      mmdDRODualVal hk (hk.kernelMeanEmbedding μ₀) ε (u n) ≤
        ∫ ξ, u n ξ ∂(μ : Measure Ξ) := fun n ↦ by
    obtain ⟨P, hP, hle⟩ := exists_fenchel_continuous_attainment hk hkc μ₀ hε (u n)
    obtain ⟨hprob, hmmd⟩ := mem_mmdAmbiguityBall_iff.mp hP; exact ⟨⟨P, hprob⟩, hmmd, hle⟩
  choose μ hμ_ball hμ_val using hstep
  have hmap_le : Filter.map μ atTop ≤
      Filter.principal {ν : ProbabilityMeasure Ξ | mmd hk (ν : Measure Ξ) μ₀ ≤ ε} :=
    Filter.le_principal_iff.mpr (Filter.Eventually.of_forall
      (p := fun n ↦ mmd hk (μ n : Measure Ξ) μ₀ ≤ ε) hμ_ball)
  obtain ⟨μStar, hμStarK, hcl⟩ :=
    (isCompact_probabilityMeasure_mmdAmbiguityBall hk hkc μ₀ ε).exists_clusterPt hmap_le
  have hm_bound : ∀ m : ℕ, mmdDRODualVal hk (hk.kernelMeanEmbedding μ₀) ε ℓ ≤
        ∫ ξ, u m ξ ∂(μStar : Measure Ξ) := fun m ↦ by
    let F : ProbabilityMeasure Ξ → ℝ := fun ν ↦ ∫ ξ, u m ξ ∂(ν : Measure Ξ)
    have hclF : ClusterPt (F μStar) (Filter.map (F ∘ μ) atTop) := by
      rw [← Filter.map_map]
      exact hcl.map (ProbabilityMeasure.continuous_integral_continuousMap (u m)).continuousAt
        tendsto_map
    have hev : ∀ᶠ n in atTop, mmdDRODualVal hk (hk.kernelMeanEmbedding μ₀) ε ℓ ≤ (F ∘ μ) n := by
      refine Filter.eventually_atTop.mpr ⟨m, fun n hmn ↦ ?_⟩
      exact (mmdDRODualVal_mono_loss hk (hk.kernelMeanEmbedding μ₀) (hu_ge n)
        ⟨∫ ξ, ℓ ξ ∂μ₀, fun w ⟨b₀, b, hb, hw⟩ ↦ hw ▸ integral_le_mmdDRODualObj hk (ε := ε)
          (by simp [hε]) (hk.integrable_kolmogorovFeature hkc μ₀) (integrable_of_usc_bdd hℓ_usc
          hℓ_bdd μ₀) hb⟩ ⟨‖u n‖ + 1, 0, fun ξ ↦ by
            have hle := (le_abs_self _).trans (ContinuousMap.norm_coe_le_norm (u n) ξ)
            simp only [hk.rkhs_apply, inner_zero_right, add_zero]; linarith⟩).trans
        ((hμ_val n).trans (integral_mono
          (integrable_continuousMap (u n) _) (integrable_continuousMap (u m) _) (hu_anti m n hmn)))
    have hmem_cl : F μStar ∈ closure (Set.Ici (mmdDRODualVal hk (hk.kernelMeanEmbedding μ₀) ε ℓ)) :=
      mem_closure_iff_clusterPt.mpr (hclF.mono (Filter.le_principal_iff.mpr hev))
    rwa [isClosed_Ici.closure_eq] at hmem_cl
  exact ⟨(μStar : Measure Ξ), mem_mmdAmbiguityBall_iff.mpr ⟨μStar.2, hμStarK⟩,
    ge_of_tendsto' (f := fun m ↦ ∫ ξ, u m ξ ∂(μStar : Measure Ξ))
      (tendsto_integral_of_dominated_convergence (fun _ ↦ max |A| |B|)
        (fun m ↦ (u m).continuous.aestronglyMeasurable) (integrable_const (max |A| |B|))
        (fun m ↦ ae_of_all (μStar : Measure Ξ) fun ξ ↦ by
          rw [Real.norm_eq_abs, abs_le]
          have hlow : -max |A| |B| ≤ -|A| := neg_le_neg (le_max_left |A| |B|)
          exact ⟨by linarith [(hu_bnd m ξ).1, neg_abs_le A, hlow],
            (hu_bnd m ξ).2.trans ((le_abs_self B).trans (le_max_right |A| |B|))⟩)
        (ae_of_all (μStar : Measure Ξ) hu_lim)) hm_bound⟩
/-- **Strong MMD-DRO duality for bounded upper semicontinuous losses**: on a compact metric Borel
space `Ξ` with a jointly continuous positive-semidefinite kernel `k`, probability reference measure
`μ₀`, and radius `0 ≤ ε`, `mmdDROPrimalVal hk μ₀ ε ℓ = mmdDRODualVal hk (hk.kernelMeanEmbedding μ₀)
ε ℓ` for every bounded upper semicontinuous loss `ℓ : Ξ → ℝ`. -/
theorem mmdDROPrimalVal_eq_mmdDRODualVal_of_upperSemicontinuous (hk : Matrix.PosSemidef k)
    (hkc : Continuous (Function.uncurry k)) (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀]
    {ε : ℝ} (hε : 0 ≤ ε) {ℓ : Ξ → ℝ} (hℓ_usc : UpperSemicontinuous ℓ)
    (hℓ_bdd : BddBelow (Set.range ℓ)) :
    mmdDROPrimalVal hk μ₀ ε ℓ = mmdDRODualVal hk (hk.kernelMeanEmbedding μ₀) ε ℓ := by
  obtain ⟨P, hP, hle⟩ := exists_usc_attainment hk hkc μ₀ hε hℓ_usc hℓ_bdd
  obtain ⟨B, hB⟩ := (hℓ_usc.upperSemicontinuousOn Set.univ).bddAbove_of_isCompact isCompact_univ
  have hweak := mmdDROPrimalVal_le_mmdDRODualVal hk ⟨μ₀, self_mem_mmdAmbiguityBall hk μ₀ hε⟩
    (fun Q hQ ↦ by
      have := (mem_mmdAmbiguityBall_iff.mp hQ).1
      exact hk.integrable_kolmogorovFeature hkc Q)
    (fun Q hQ ↦ by
      have := (mem_mmdAmbiguityBall_iff.mp hQ).1
      exact integrable_of_usc_bdd hℓ_usc hℓ_bdd Q)
    ⟨max B 0 + 1, 0, fun ξ ↦ by
      simp only [hk.rkhs_apply, inner_zero_right, add_zero]
      linarith [hB ⟨ξ, Set.mem_univ ξ, rfl⟩, le_max_left B 0]⟩
  exact le_antisymm hweak
    (hle.trans (le_csSup (bddAbove_image_integral_of_usc hk μ₀ ε hℓ_usc hℓ_bdd) ⟨P, hP, rfl⟩))
/-- **Primal attainment for bounded upper semicontinuous losses**: under the hypotheses of
`mmdDROPrimalVal_eq_mmdDRODualVal_of_upperSemicontinuous`, there exists `P ∈ mmdAmbiguityBall hk μ₀
ε` maximizing `Q ↦ ∫ ξ, ℓ ξ ∂Q` over `mmdAmbiguityBall hk μ₀ ε`. -/
theorem exists_isMaxOn_mmdAmbiguityBall_of_upperSemicontinuous (hk : Matrix.PosSemidef k)
    (hkc : Continuous (Function.uncurry k)) (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀]
    {ε : ℝ} (hε : 0 ≤ ε) {ℓ : Ξ → ℝ} (hℓ_usc : UpperSemicontinuous ℓ)
    (hℓ_bdd : BddBelow (Set.range ℓ)) :
    ∃ P ∈ mmdAmbiguityBall hk μ₀ ε,
      IsMaxOn (fun Q : Measure Ξ ↦ ∫ ξ, ℓ ξ ∂Q) (mmdAmbiguityBall hk μ₀ ε) P := by
  obtain ⟨P, hP, hle⟩ := exists_usc_attainment hk hkc μ₀ hε hℓ_usc hℓ_bdd; exact ⟨P, hP, fun Q hQ ↦
    (le_csSup (bddAbove_image_integral_of_usc hk μ₀ ε hℓ_usc hℓ_bdd) ⟨Q, hQ, rfl⟩).trans
      ((mmdDROPrimalVal_eq_mmdDRODualVal_of_upperSemicontinuous hk hkc μ₀ hε hℓ_usc hℓ_bdd).trans_le
        hle)⟩
end MetricUSC
/-! ### 4. Sharpness Counterexamples on `[0, 1]` under the Gaussian RBF Kernel -/
section SharpnessWitnesses
private lemma norm_integral_le_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℂ} (hf : ∀ a, ‖f a‖ ≤ 1) : ‖∫ a, f a ∂μ‖ ≤ 1 :=
  (norm_integral_le_of_norm_le_const (ae_of_all μ hf)).trans_eq (by simp)
private lemma continuous_charFun_real (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Continuous (charFun ν) := by
  have heq : charFun ν = fun t : ℝ ↦ ∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂ν :=
    funext fun t ↦ MeasureTheory.charFun_apply_real t
  rw [heq]; refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
    (fun _ ↦ by fun_prop) (fun t ↦ ae_of_all ν fun x ↦ ?_) (integrable_const 1)
    (ae_of_all ν fun _ ↦ by fun_prop)
  have h1 : Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) =
      Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) := by push_cast; rfl
  rw [h1, Complex.norm_exp_ofReal_mul_I]
private noncomputable def gaussianCharFun (ν : Measure ℝ) (t : ℝ) : ℂ :=
  charFun ν (Real.sqrt 2 * t)
private lemma integrable_gaussian_charFun_prod (ν₁ ν₂ : Measure ℝ) [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] :
    Integrable (fun t : ℝ ↦ gaussianCharFun ν₁ t * star (gaussianCharFun ν₂ t))
      (ProbabilityTheory.gaussianReal 0 1) := by
  refine ⟨(((continuous_charFun_real ν₁).comp (continuous_const.mul continuous_id)).mul
    (continuous_star.comp ((continuous_charFun_real ν₂).comp
      (continuous_const.mul continuous_id)))).aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (C := 1) (ae_of_all _ fun t ↦ ?_)⟩
  rw [norm_mul, norm_star]
  exact (mul_le_mul (norm_charFun_le_one _) (norm_charFun_le_one _) (norm_nonneg _)
    zero_le_one).trans_eq (one_mul 1)
private lemma integral_re_eq_re_integral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f : α → ℂ} (hf : Integrable f μ) : ∫ a, (f a).re ∂μ = (∫ a, f a ∂μ).re :=
  Complex.reCLM.integral_comp_comm hf
private lemma gaussian_rbf_charFun_integral (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    ∫ y, ∫ x, Real.exp (-((x - y) ^ 2)) ∂μ ∂ν =
      ∫ t : ℝ, (gaussianCharFun μ t * star (gaussianCharFun ν t)).re
        ∂(ProbabilityTheory.gaussianReal 0 1) := by
  let γ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  have hker : ∀ x y : ℝ, Real.exp (-((x - y) ^ 2)) =
      (∫ t : ℝ, Complex.exp ((Real.sqrt 2 * t) * x * Complex.I) *
        star (Complex.exp ((Real.sqrt 2 * t) * y * Complex.I)) ∂γ).re := fun x y ↦ by
    have hcf := ProbabilityTheory.charFun_gaussianReal (μ := 0) (v := 1) (Real.sqrt 2 * (x - y))
    have harg : (↑(Real.sqrt 2 * (x - y)) : ℂ) * (↑(0 : ℝ) : ℂ) * Complex.I -
        (1 : ℝ≥0) * (↑(Real.sqrt 2 * (x - y)) : ℂ) ^ 2 / 2 = ((-((x - y) ^ 2) : ℝ) : ℂ) := by
      push_cast; have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
      ring_nf; rw [hsq]; ring
    rw [harg, ← Complex.ofReal_exp] at hcf
    rw [show Real.exp (-((x - y) ^ 2)) = (charFun γ (Real.sqrt 2 * (x - y))).re by
      rw [hcf, Complex.ofReal_re], MeasureTheory.charFun_apply_real]
    congr 1; refine integral_congr_ae (ae_of_all γ fun t ↦ ?_); dsimp only
    have hc : (starRingEnd ℂ) ((Real.sqrt 2 : ℂ) * (t : ℂ) * (y : ℂ) * Complex.I) =
        -(Real.sqrt 2 : ℂ) * (t : ℂ) * (y : ℂ) * Complex.I := by
      simp [Complex.conj_ofReal, Complex.conj_I]
    rw [Complex.star_def, ← Complex.exp_conj, hc, ← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hker]
  let G : (ℝ × ℝ) × ℝ → ℂ := fun p ↦ Complex.exp ((Real.sqrt 2 * p.2) * p.1.1 * Complex.I) *
      star (Complex.exp ((Real.sqrt 2 * p.2) * p.1.2 * Complex.I))
  have hG_meas : Measurable G := by fun_prop
  have hG_bnd : ∀ p : (ℝ × ℝ) × ℝ, ‖G p‖ ≤ 1 := fun p ↦ by
    have hn : ∀ a b : ℝ, ‖Complex.exp ((Real.sqrt 2 : ℂ) * (a : ℂ) * (b : ℂ) * Complex.I)‖ = 1 :=
      fun a b ↦ by
        rw [show (Real.sqrt 2 : ℂ) * (a : ℂ) * (b : ℂ) * Complex.I =
          (((Real.sqrt 2 * a * b : ℝ) : ℂ) * Complex.I) by push_cast; rfl,
          Complex.norm_exp_ofReal_mul_I]
    simp only [G, norm_mul, norm_star, hn, mul_one, le_rfl]
  have hG_int : Integrable G ((μ.prod ν).prod γ) :=
    ⟨hG_meas.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1) (ae_of_all _ hG_bnd)⟩
  have hfub : (∫ y, ∫ x, ∫ t, G ((x, y), t) ∂γ ∂μ ∂ν) =
      ∫ t, gaussianCharFun μ t * star (gaussianCharFun ν t) ∂γ := by
    have hswap_xy : (∫ y, ∫ x, ∫ t, G ((x, y), t) ∂γ ∂μ ∂ν) =
        ∫ x, ∫ y, ∫ t, G ((x, y), t) ∂γ ∂ν ∂μ := integral_integral_swap
        ⟨(StronglyMeasurable.integral_prod_right'
            (f := fun q : (ℝ × ℝ) × ℝ ↦ G ((q.1.2, q.1.1), q.2))
            (by fun_prop)).aestronglyMeasurable,
          HasFiniteIntegral.of_bounded (C := 1) (ae_of_all _ fun p ↦
            norm_integral_le_one γ fun t ↦ hG_bnd ((p.2, p.1), t))⟩
    rw [hswap_xy, ← integral_prod (fun p : ℝ × ℝ ↦ ∫ t : ℝ, G (p, t) ∂γ) hG_int.integral_prod_left,
      ← integral_prod G hG_int, ← integral_prod_swap G,
      integral_prod (fun z : ℝ × (ℝ × ℝ) ↦ G z.swap)
        ⟨(hG_meas.comp measurable_swap).aestronglyMeasurable,
          HasFiniteIntegral.of_bounded (C := 1) (ae_of_all _ fun z ↦ hG_bnd z.swap)⟩]
    refine integral_congr_ae (ae_of_all γ fun t ↦ ?_); dsimp only [Prod.swap]
    have hexp_eq : ∀ a : ℝ, Complex.exp ((Real.sqrt 2 : ℂ) * (t : ℂ) * (a : ℂ) * Complex.I) =
        Complex.exp (((Real.sqrt 2 * t : ℝ) : ℂ) * (a : ℂ) * Complex.I) :=
      fun a ↦ by congr 1; push_cast; ring
    rw [integral_prod (fun p : ℝ × ℝ ↦ G (p, t))
      ⟨(hG_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (C := 1) (ae_of_all _ fun p ↦ hG_bnd (p, t))⟩]
    simp only [G, gaussianCharFun, integral_const_mul, integral_mul_const, hexp_eq,
      Complex.star_def, integral_conj, MeasureTheory.charFun_apply_real]
  rw [integral_congr_ae (ae_of_all ν fun y ↦ integral_re_eq_re_integral μ
      ⟨(StronglyMeasurable.integral_prod_right' (f := fun p : ℝ × ℝ ↦ G ((p.1, y), p.2))
        (by fun_prop)).aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1)
        (ae_of_all μ fun x ↦ norm_integral_le_one γ fun t ↦ hG_bnd ((x, y), t))⟩),
    integral_re_eq_re_integral ν ⟨(StronglyMeasurable.integral_prod_right'
        (f := fun p : ℝ × ℝ ↦ ∫ t, G ((p.2, p.1), t) ∂γ)
        (StronglyMeasurable.integral_prod_right'
          (f := fun q : (ℝ × ℝ) × ℝ ↦ G ((q.1.2, q.1.1), q.2)) (by fun_prop))).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (C := 1) (ae_of_all ν fun y ↦
        norm_integral_le_one μ fun x ↦ norm_integral_le_one γ fun t ↦ hG_bnd ((x, y), t))⟩,
    hfub, ← integral_re_eq_re_integral γ (integrable_gaussian_charFun_prod μ ν)]
private lemma eq_of_gaussian_rbf_mmd_le_zero {kI : ↥(Set.Icc (0 : ℝ) 1) → ↥(Set.Icc (0 : ℝ) 1) → ℝ}
    (hk : Matrix.PosSemidef kI) (hkc : Continuous (Function.uncurry kI))
    (hk_eq : ∀ x y, kI x y = Real.exp (-((x : ℝ) - (y : ℝ)) ^ 2))
    {P μ₀ : Measure ↥(Set.Icc (0 : ℝ) 1)} [IsProbabilityMeasure P] [IsProbabilityMeasure μ₀]
    (hmmd : mmd hk P μ₀ ≤ 0) : P = μ₀ := by
  rw [mmd_def] at hmmd; have hsq0 : (∫ y, ∫ x, kI x y ∂P ∂P) - 2 * (∫ y, ∫ x, kI x y ∂P ∂μ₀) +
      ∫ y, ∫ x, kI x y ∂μ₀ ∂μ₀ = 0 := by
    rw [← mmd_sq_eq_integral hk (hk.integrable_kolmogorovFeature hkc P)
      (hk.integrable_kolmogorovFeature hkc μ₀), mmd_def,
      sub_eq_zero.mp (norm_le_zero_iff.mp hmmd), sub_self, norm_zero, sq, mul_zero]
  set Pℝ : Measure ℝ := P.map Subtype.val; set μ₀ℝ : Measure ℝ := μ₀.map Subtype.val
  have hmap_prob : ∀ (μ : Measure ↥(Set.Icc (0 : ℝ) 1)) [IsProbabilityMeasure μ],
      IsProbabilityMeasure (μ.map Subtype.val) := fun μ _ ↦ ⟨by
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hPℝ_prob : IsProbabilityMeasure Pℝ := hmap_prob P
  have hμ₀ℝ_prob : IsProbabilityMeasure μ₀ℝ := hmap_prob μ₀
  have hmap_dbl : ∀ (μ₁ μ₂ : Measure ↥(Set.Icc (0 : ℝ) 1)) [IsProbabilityMeasure μ₁]
      [IsProbabilityMeasure μ₂], ∫ y, ∫ x, kI x y ∂μ₁ ∂μ₂ =
        ∫ y, ∫ x, Real.exp (-((x - y) ^ 2)) ∂(μ₁.map Subtype.val) ∂(μ₂.map Subtype.val) := by
    intro μ₁ μ₂ _ _
    rw [integral_map measurable_subtype_coe.aemeasurable
      (StronglyMeasurable.integral_prod_right'
        (f := fun p : ℝ × ℝ ↦ Real.exp (-((p.2 - p.1) ^ 2))) (by fun_prop)).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all μ₂ fun y ↦ ?_); dsimp only
    rw [integral_map measurable_subtype_coe.aemeasurable
      (by fun_prop : Continuous fun x : ℝ ↦
        Real.exp (-((x - (y : ℝ)) ^ 2))).aestronglyMeasurable]
    simp_rw [hk_eq]
  rw [hmap_dbl P P, hmap_dbl P μ₀, hmap_dbl μ₀ μ₀,
    gaussian_rbf_charFun_integral Pℝ Pℝ, gaussian_rbf_charFun_integral Pℝ μ₀ℝ,
    gaussian_rbf_charFun_integral μ₀ℝ μ₀ℝ] at hsq0
  let γ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  have hint_cf : ∀ (ν₁ ν₂ : Measure ℝ) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂],
      Integrable (fun t : ℝ ↦ (gaussianCharFun ν₁ t * star (gaussianCharFun ν₂ t)).re) γ :=
    fun ν₁ ν₂ _ _ ↦ Complex.reCLM.integrable_comp (integrable_gaussian_charFun_prod ν₁ ν₂)
  have h12 : Integrable (fun t : ℝ ↦ (gaussianCharFun Pℝ t * star (gaussianCharFun Pℝ t)).re -
      2 * (gaussianCharFun Pℝ t * star (gaussianCharFun μ₀ℝ t)).re) γ :=
    (hint_cf Pℝ Pℝ).sub ((hint_cf Pℝ μ₀ℝ).const_mul 2)
  have hpt : (fun t : ℝ ↦ ‖gaussianCharFun Pℝ t - gaussianCharFun μ₀ℝ t‖ ^ 2) =
      fun t : ℝ ↦ ((gaussianCharFun Pℝ t * star (gaussianCharFun Pℝ t)).re -
          2 * (gaussianCharFun Pℝ t * star (gaussianCharFun μ₀ℝ t)).re) +
          (gaussianCharFun μ₀ℝ t * star (gaussianCharFun μ₀ℝ t)).re := by
    ext t; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.normSq_apply]; ring
  have hsq_norm : ∫ t : ℝ, ‖gaussianCharFun Pℝ t - gaussianCharFun μ₀ℝ t‖ ^ 2 ∂γ = 0 := by
    simp_rw [hpt]; rw [integral_add h12 (hint_cf μ₀ℝ μ₀ℝ),
      integral_sub (hint_cf Pℝ Pℝ) ((hint_cf Pℝ μ₀ℝ).const_mul 2), integral_const_mul]; exact hsq0
  have hae_vol : (fun t : ℝ ↦ ‖gaussianCharFun Pℝ t - gaussianCharFun μ₀ℝ t‖ ^ 2) =ᵐ[volume] 0 :=
    (ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_eq
      ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
        (hpt ▸ h12.add (hint_cf μ₀ℝ μ₀ℝ))).mp hsq_norm)
  have hall_t : ∀ t : ℝ, gaussianCharFun Pℝ t = gaussianCharFun μ₀ℝ t := by
    have hcont_norm : Continuous fun t : ℝ ↦ ‖gaussianCharFun Pℝ t - gaussianCharFun μ₀ℝ t‖ ^ 2 :=
      (((continuous_charFun_real Pℝ).comp (continuous_const.mul continuous_id)).sub
        ((continuous_charFun_real μ₀ℝ).comp (continuous_const.mul continuous_id))).norm.pow 2
    have heq_all := (hcont_norm.ae_eq_iff_eq (μ := volume) continuous_const).mp hae_vol
    intro t; exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (congrFun heq_all t)))
  exact (MeasurableEmbedding.subtype_coe measurableSet_Icc).map_injective
    (Measure.ext_of_charFun (funext fun ω ↦ by
      have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      simpa [gaussianCharFun, mul_inv_cancel_left₀ hsq2] using hall_t ((Real.sqrt 2)⁻¹ * ω)))
private lemma continuous_const_add_rkhs_unit {kI : ↥(Set.Icc (0 : ℝ) 1) → ↥(Set.Icc (0 : ℝ) 1) → ℝ}
    (hk : Matrix.PosSemidef kI) (hkc : Continuous (Function.uncurry kI))
    (g₀ : ℝ) (g : hk.KolmogorovSpace) :
    let : RKHS ℝ hk.KolmogorovSpace ↥(Set.Icc (0 : ℝ) 1) ℝ := hk.rkhs
    Continuous fun x : ↥(Set.Icc (0 : ℝ) 1) ↦ g₀ + g x := by
  intro; rw [show (fun x ↦ g₀ + g x) = fun x ↦ g₀ + continuousMapOfRKHS hk hkc g x from
    funext fun x ↦ by simp [continuousMapOfRKHS_apply]]
  exact continuous_const.add (continuousMapOfRKHS hk hkc g).continuous

/-- **Strict duality gap for a lower semicontinuous indicator loss**: on `[0, 1]` under the Gaussian
RBF kernel `k(x, y) = exp(-(x - y)^2)`, centered at `δ₀` with radius `ε = 0`, the lower
semicontinuous indicator `1_{(0, 1]}` has primal value `0` and dual value `1`. -/
theorem mmdDRO_duality_gap_indicator_Ioc : let I := Set.Icc (0 : ℝ) 1
    let kI : ↥I → ↥I → ℝ := fun x y ↦ Real.exp (-((x : ℝ) - (y : ℝ)) ^ 2)
    let hk : Matrix.PosSemidef kI := by
      convert Matrix.posSemidef_rexp_neg_mul_sq_norm_comp (Subtype.val : ↥I → ℝ) zero_le_one
        using 2 with x y
      simp [kI, Real.norm_eq_abs, sq_abs]
    let x₀ : ↥I := ⟨0, ⟨le_rfl, zero_le_one⟩⟩; let μ₀ : Measure ↥I := Measure.dirac x₀
    let ℓ : ↥I → ℝ := Set.indicator {x : ↥I | (0 : ℝ) < x.1} (fun _ ↦ (1 : ℝ))
    mmdDROPrimalVal hk μ₀ 0 ℓ = 0 ∧ mmdDRODualVal hk (hk.kernelMeanEmbedding μ₀) 0 ℓ = 1 ∧
      mmdDROPrimalVal hk μ₀ 0 ℓ < mmdDRODualVal hk (hk.kernelMeanEmbedding μ₀) 0 ℓ := by
  intro I kI hk x₀ μ₀ ℓ; let : RKHS ℝ hk.KolmogorovSpace ↥I ℝ := hk.rkhs
  have hkc : Continuous (Function.uncurry kI) := by fun_prop
  have hℓ_le1 : ∀ x : ↥I, ℓ x ≤ 1 := fun _ ↦
    Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
  have hℓ_int : ∀ P : Measure ↥I, IsProbabilityMeasure P → Integrable ℓ P := fun P _ ↦
    Integrable.indicator (integrable_const 1)
      (isOpen_lt continuous_const continuous_subtype_val).measurableSet
  have hμ₀_ball : μ₀ ∈ mmdAmbiguityBall hk μ₀ 0 := self_mem_mmdAmbiguityBall hk μ₀ le_rfl
  have h0_int : ∫ x, ℓ x ∂μ₀ = 0 := by
    rw [integral_dirac]; dsimp only [ℓ, x₀]
    exact Set.indicator_of_notMem (by change ¬ ((0 : ℝ) < (0 : ℝ)); norm_num) _
  have hprim : mmdDROPrimalVal hk μ₀ 0 ℓ = 0 := by
    refine le_antisymm (csSup_le ⟨0, μ₀, hμ₀_ball, h0_int⟩ ?_) ?_
    · rintro _ ⟨P, hP, rfl⟩; dsimp only; obtain ⟨_, hmmd⟩ := mem_mmdAmbiguityBall_iff.mp hP
      rw [eq_of_gaussian_rbf_mmd_le_zero hk hkc (fun _ _ ↦ rfl) hmmd, h0_int]
    · have h0_le : ∫ x, ℓ x ∂μ₀ ≤ mmdDROPrimalVal hk μ₀ 0 ℓ := le_csSup
        (bddAbove_image_integral_of_le hk μ₀ 0
          (fun P hP ↦ hℓ_int P (mem_mmdAmbiguityBall_iff.mp hP).1) hℓ_le1) ⟨μ₀, hμ₀_ball, rfl⟩
      rwa [h0_int] at h0_le
  have hfeas1 : ∀ x : ↥I, ℓ x ≤ (1 : ℝ) + (0 : hk.KolmogorovSpace) x := fun x ↦ by
    simpa [hk.rkhs_apply] using hℓ_le1 x
  have hdual : mmdDRODualVal hk (hk.kernelMeanEmbedding μ₀) 0 ℓ = 1 := by
    rw [mmdDRODualVal_def]; refine le_antisymm ?_ ?_
    · refine csInf_le ⟨0, fun v ⟨g₀, g, hdom, hv⟩ ↦ hv ▸ ?_⟩
        ⟨1, 0, hfeas1, by simp [mmdDRODualObj_def]⟩
      have h0_le := integral_le_mmdDRODualObj hk (by rw [mmd_def, sub_self, norm_zero])
        (hk.integrable_kolmogorovFeature hkc μ₀) (hℓ_int μ₀ inferInstance) hdom
      rwa [h0_int] at h0_le
    · refine le_csInf ⟨mmdDRODualObj hk (hk.kernelMeanEmbedding μ₀) 0 1 0, 1, 0, hfeas1, rfl⟩ ?_
      rintro v ⟨g₀, g, hdom, rfl⟩; let xn : ℕ → ↥I := fun n ↦ ⟨1 / ((n : ℝ) + 1), ⟨by positivity,
        (div_le_one (by positivity)).mpr (by linarith)⟩⟩
      have hlim : Tendsto (fun n ↦ g₀ + g (xn n)) atTop (𝓝 (g₀ + g x₀)) :=
        ((continuous_const_add_rkhs_unit hk hkc g₀ g).tendsto x₀).comp (tendsto_subtype_rng.mpr
          (by simpa [x₀] using tendsto_one_div_add_atTop_nhds_zero_nat))
      have h1_le : 1 ≤ g₀ + g x₀ := ge_of_tendsto' hlim fun n ↦ by
        have hpos : (0 : ℝ) < (xn n).1 := by dsimp only [xn]; positivity
        have hdom_n := hdom (xn n); dsimp only [ℓ] at hdom_n
        rwa [Set.indicator_of_mem hpos] at hdom_n
      rw [mmdDRODualObj_def, hk.kernelMeanEmbedding_dirac, zero_mul, add_zero, real_inner_comm,
        ← hk.rkhs_apply]; exact h1_le
  exact ⟨hprim, hdual, by rw [hprim, hdual]; exact zero_lt_one⟩
/-- **Dual non-attainment despite zero duality gap**: on `[0, 1]` under the Gaussian RBF kernel and
normalized Lebesgue measure `μ₀` at radius `ε = 0`, the upper semicontinuous indicator `1_{[1/2,
1]}` satisfies strong duality `1/2 = 1/2`, yet no RKHS dual pair `(g₀, g)` attains `1/2`. -/
theorem mmdDRO_dual_not_attained_indicator_Ici : let I := Set.Icc (0 : ℝ) 1
    let kI : ↥I → ↥I → ℝ := fun x y ↦ Real.exp (-((x : ℝ) - (y : ℝ)) ^ 2)
    let hk : Matrix.PosSemidef kI := by
      convert Matrix.posSemidef_rexp_neg_mul_sq_norm_comp (Subtype.val : ↥I → ℝ) zero_le_one
        using 2 with x y
      simp [kI, Real.norm_eq_abs, sq_abs]
    let μ₀ : Measure ↥I := Measure.comap Subtype.val volume
    let ℓ : ↥I → ℝ := Set.indicator {x : ↥I | (1 / 2 : ℝ) ≤ x.1} (fun _ ↦ (1 : ℝ))
    mmdDROPrimalVal hk μ₀ 0 ℓ = 1 / 2 ∧ mmdDRODualVal hk (hk.kernelMeanEmbedding μ₀) 0 ℓ = 1 / 2 ∧
      ¬ ∃ (g₀ : ℝ) (g : hk.KolmogorovSpace),
        (let : RKHS ℝ hk.KolmogorovSpace ↥I ℝ := hk.rkhs; ∀ x, ℓ x ≤ g₀ + g x) ∧
          mmdDRODualObj hk (hk.kernelMeanEmbedding μ₀) 0 g₀ g = 1 / 2 := by
  intro I kI hk μ₀ ℓ; let : RKHS ℝ hk.KolmogorovSpace ↥I ℝ := hk.rkhs
  have hkc : Continuous (Function.uncurry kI) := by fun_prop
  have hvol_img : ∀ {s : Set ↥I}, MeasurableSet s → μ₀ s = volume (Subtype.val '' s) := fun hs ↦
    Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ ht ↦ (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image' ht)
      volume hs
  have hprob_μ₀ : IsProbabilityMeasure μ₀ := ⟨by
    rw [hvol_img MeasurableSet.univ, Set.image_univ, Subtype.range_val, Real.volume_Icc]; norm_num⟩
  have hℓ_usc : UpperSemicontinuous ℓ := by
    rw [upperSemicontinuous_iff_isClosed_preimage]; intro a; by_cases ha1 : 1 < a
    · suffices ℓ ⁻¹' Set.Ici a = ∅ by rw [this]; exact isClosed_empty
      ext x; simp only [ℓ, Set.mem_preimage, Set.mem_Ici, Set.mem_empty_iff_false, iff_false,
        Set.indicator_apply]; split_ifs <;> linarith
    · by_cases ha0 : 0 < a
      · suffices ℓ ⁻¹' Set.Ici a = {x : ↥I | (1 / 2 : ℝ) ≤ x.1} by
          rw [this]; exact isClosed_le continuous_const continuous_subtype_val
        ext x; simp only [ℓ, Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, Set.indicator_apply]
        split_ifs with hx <;> constructor <;> intro h <;>
          first | exact hx | exact not_lt.mp ha1 | linarith
      · suffices ℓ ⁻¹' Set.Ici a = Set.univ by rw [this]; exact isClosed_univ
        ext x; simp only [ℓ, Set.mem_preimage, Set.mem_Ici, Set.mem_univ, iff_true,
          Set.indicator_apply]; split_ifs <;> linarith
  have hℓ_meas : MeasurableSet {x : ↥I | (1 / 2 : ℝ) ≤ x.1} :=
    (isClosed_le continuous_const continuous_subtype_val).measurableSet
  have hℓ_int_μ₀ : ∫ x, ℓ x ∂μ₀ = 1 / 2 := by
    rw [integral_indicator hℓ_meas, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
      hvol_img hℓ_meas, show Subtype.val '' {x : ↥I | (1 / 2 : ℝ) ≤ x.1} = Set.Icc (1 / 2 : ℝ) 1
        from Set.ext fun y ↦ ⟨fun ⟨x, hx, hy⟩ ↦ hy ▸ ⟨hx, x.2.2⟩,
          fun ⟨hy0, hy1⟩ ↦ ⟨⟨y, ⟨by linarith, hy1⟩⟩, hy0, rfl⟩⟩,
      Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hprim : mmdDROPrimalVal hk μ₀ 0 ℓ = 1 / 2 := by
    refine le_antisymm (csSup_le ⟨1 / 2, μ₀, self_mem_mmdAmbiguityBall hk μ₀ le_rfl, hℓ_int_μ₀⟩ ?_)
      (hℓ_int_μ₀ ▸ le_csSup (bddAbove_image_integral_of_le hk μ₀ 0 (fun P hP ↦ by
          have := (mem_mmdAmbiguityBall_iff.mp hP).1; exact (integrable_const 1).indicator
            hℓ_meas) fun _ ↦ Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one))
        ⟨μ₀, self_mem_mmdAmbiguityBall hk μ₀ le_rfl, rfl⟩)
    rintro _ ⟨P, hP, rfl⟩; dsimp only; obtain ⟨_, hmmd⟩ := mem_mmdAmbiguityBall_iff.mp hP
    rw [eq_of_gaussian_rbf_mmd_le_zero hk hkc (fun _ _ ↦ rfl) hmmd, hℓ_int_μ₀]
  have hdual : mmdDRODualVal hk (hk.kernelMeanEmbedding μ₀) 0 ℓ = 1 / 2 :=
    (mmdDROPrimalVal_eq_mmdDRODualVal_of_upperSemicontinuous hk hkc μ₀ le_rfl hℓ_usc
      ⟨0, fun _ ⟨x, hx⟩ ↦ hx ▸ Set.indicator_apply_nonneg fun _ ↦ zero_le_one⟩).symm.trans hprim
  refine ⟨hprim, hdual, ?_⟩; rintro ⟨g₀, g, hdom, hobj⟩
  have hfeat := hk.integrable_kolmogorovFeature hkc μ₀
  have hsum_int : Integrable (fun x : ↥I ↦ g₀ + g x) μ₀ :=
    (integrable_const g₀).add (integrable_rkhs_apply hk hfeat g)
  have hℓ_int : Integrable ℓ μ₀ := (integrable_const 1).indicator hℓ_meas
  have hint_eq : ∫ x, (g₀ + g x) ∂μ₀ = 1 / 2 := by
    rw [integral_add (integrable_const g₀) (integrable_rkhs_apply hk hfeat g), integral_const,
      probReal_univ, one_smul, integral_rkhs_apply_eq_inner hk hfeat g]
    simpa [mmdDRODualObj_def] using hobj
  have hae : (fun x : ↥I ↦ (g₀ + g x) - ℓ x) =ᵐ[μ₀] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ sub_nonneg.mpr (hdom x))
      (hsum_int.sub hℓ_int)).mp (by rw [integral_sub hsum_int hℓ_int, hint_eq, hℓ_int_μ₀, sub_self])
  have hcont_rhs := continuous_const_add_rkhs_unit hk hkc g₀ g
  have h_ae_eq_zero : ∀ {x : ↥I}, x.1 ≠ 1 / 2 → g₀ + g x = ℓ x := fun {x} hx_ne ↦ by
    by_contra hne; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
      ((isOpen_ne_fun continuous_subtype_val continuous_const).inter
        (isOpen_ne_fun hcont_rhs continuous_const)) x ⟨hx_ne, hne⟩
    set r' : ℝ := min r |x.1 - 1 / 2|
    have hr' : 0 < r' := lt_min hr (abs_pos.mpr (sub_ne_zero.mpr hx_ne))
    set a : ℝ := max 0 (x.1 - r' / 2); set b : ℝ := min 1 (x.1 + r' / 2)
    have hx0 : 0 ≤ x.1 := x.2.1; have hx1 : x.1 ≤ 1 := x.2.2; have hab : a < b := by
      simp only [a, b, max_lt_iff, lt_min_iff]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith,
        by linarith⟩⟩
    have hsub : {z : ↥I | a < z.1 ∧ z.1 < b} ⊆ {z : ↥I | (g₀ + g z) - ℓ z ≠ 0} := fun z hz ↦ by
      have hzb : dist z x < r' := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
        exact ⟨by linarith [(le_max_right _ _).trans_lt hz.1],
          by linarith [hz.2.trans_le (min_le_right _ _)]⟩
      have hℓ_eq : ℓ z = ℓ x := by
        have hlt : |z.1 - x.1| < |x.1 - 1 / 2| := by
          simpa [Subtype.dist_eq, Real.dist_eq] using hzb.trans_le (min_le_right _ _)
        dsimp only [ℓ]; rcases lt_or_gt_of_ne hx_ne with hlt_half | hgt_half
        · rw [abs_of_neg (sub_neg.mpr hlt_half)] at hlt
          rw [Set.indicator_of_notMem (not_le.mpr (by linarith [(abs_lt.mp hlt).2] : z.1 < 1 / 2)),
            Set.indicator_of_notMem (not_le.mpr hlt_half)]
        · rw [abs_of_pos (sub_pos.mpr hgt_half)] at hlt
          rw [Set.indicator_of_mem (by linarith [(abs_lt.mp hlt).1] : (1 / 2 : ℝ) ≤ z.1),
            Set.indicator_of_mem hgt_half.le]
      change (g₀ + g z) - ℓ z ≠ 0; rw [hℓ_eq, sub_ne_zero]
      exact (hball (hzb.trans_le (min_le_left _ _))).2
    have hopen_ab : IsOpen {z : ↥I | a < z.1 ∧ z.1 < b} :=
      (isOpen_lt continuous_const continuous_subtype_val).inter
        (isOpen_lt continuous_subtype_val continuous_const)
    have hvol_pos : 0 < μ₀ {z : ↥I | a < z.1 ∧ z.1 < b} := by
      have himg : Subtype.val '' {z : ↥I | a < z.1 ∧ z.1 < b} = Set.Ioo a b := Set.ext fun y ↦
        ⟨fun ⟨_z, hz, hy⟩ ↦ hy ▸ hz, fun ⟨hya, hyb⟩ ↦ ⟨⟨y,
          ⟨(le_max_left 0 (x.1 - r' / 2)).trans hya.le,
            hyb.le.trans (min_le_left 1 (x.1 + r' / 2))⟩⟩, ⟨hya, hyb⟩, rfl⟩⟩
      rw [hvol_img hopen_ab.measurableSet, himg, Real.volume_Ioo, ENNReal.ofReal_pos]; linarith
    exact (lt_of_lt_of_le hvol_pos ((measure_mono hsub).trans_eq (hae : μ₀ _ = 0))).false
  have hstep_pos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 3) ∧ 1 / ((n : ℝ) + 3) ≤ 1 / 3 := fun n ↦
    ⟨one_div_pos.mpr (by positivity), one_div_le_one_div_of_le (by norm_num) (by linarith)⟩
  let xHalf : ↥I := ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩
  let xnL : ℕ → ↥I := fun n ↦
    ⟨1 / 2 - 1 / ((n : ℝ) + 3), ⟨by linarith [(hstep_pos n).2], by linarith [(hstep_pos n).1]⟩⟩
  let xnR : ℕ → ↥I := fun n ↦
    ⟨1 / 2 + 1 / ((n : ℝ) + 3), ⟨by linarith [(hstep_pos n).1], by linarith [(hstep_pos n).2]⟩⟩
  have h0_seq : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 3)) atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)).congr
      fun n ↦ by dsimp only [Function.comp_def]; push_cast; ring_nf
  have hxnL : Tendsto xnL atTop (𝓝 xHalf) := tendsto_subtype_rng.mpr
    (by simpa [xHalf, xnL] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub h0_seq)
  have hxnR : Tendsto xnR atTop (𝓝 xHalf) := tendsto_subtype_rng.mpr
    (by simpa [xHalf, xnR] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add h0_seq)
  have hzero : g₀ + g xHalf = 0 := tendsto_nhds_unique ((hcont_rhs.tendsto xHalf).comp hxnL)
    ((tendsto_const_nhds (x := (0 : ℝ))).congr fun n ↦ by
      have hlt : (xnL n).1 < 1 / 2 := by dsimp only [xnL]; linarith [(hstep_pos n).1]
      dsimp only [Function.comp_def]; rw [h_ae_eq_zero hlt.ne]
      exact (Set.indicator_of_notMem (not_le.mpr hlt) (fun _ ↦ (1 : ℝ))).symm)
  have hone : g₀ + g xHalf = 1 := tendsto_nhds_unique ((hcont_rhs.tendsto xHalf).comp hxnR)
    ((tendsto_const_nhds (x := (1 : ℝ))).congr fun n ↦ by
      have hgt : 1 / 2 < (xnR n).1 := by dsimp only [xnR]; linarith [(hstep_pos n).1]
      dsimp only [Function.comp_def]; rw [h_ae_eq_zero hgt.ne']
      exact (Set.indicator_of_mem hgt.le (fun _ ↦ (1 : ℝ))).symm)
  linarith
end SharpnessWitnesses
/-! ### 5. Stochastic Minimax Interchange and DR-CVaR Semi-Infinite Equivalence -/
section MinimaxCVaR
private noncomputable def cvarObj {Ξ : Type*} [MeasurableSpace Ξ] (ζ : Ξ → ℝ) (α : ℝ)
    (P : Measure Ξ) (t : ℝ) : ℝ := (∫ ξ, max (ζ ξ + t) 0 ∂P) - t * α
private lemma ereal_coe_sSup_image {α : Type*} {s : Set α} {g : α → ℝ}
    (hs : s.Nonempty) (hbdd : BddAbove (g '' s)) :
    ((sSup (g '' s) : ℝ) : EReal) = ⨆ x ∈ s, (g x : EReal) := by
  apply le_antisymm
  · obtain ⟨x₀, hx₀⟩ := hs; have hbot : (⨆ x ∈ s, (g x : EReal)) ≠ ⊥ :=
      (lt_of_lt_of_le (EReal.bot_lt_coe _) (le_iSup₂_of_le x₀ hx₀ le_rfl)).ne'
    obtain ⟨B, hB⟩ := hbdd; have htop : (⨆ x ∈ s, (g x : EReal)) ≠ ⊤ :=
      (lt_of_le_of_lt (iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.mpr (hB ⟨x, hx, rfl⟩))
        (EReal.coe_lt_top B)).ne
    rw [← EReal.coe_toReal htop hbot]
    refine EReal.coe_le_coe_iff.mpr (csSup_le ⟨g x₀, ⟨x₀, hx₀, rfl⟩⟩ ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mp
      ((le_iSup₂_of_le x hx le_rfl).trans_eq (EReal.coe_toReal htop hbot).symm)
  · exact iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨x, hx, rfl⟩)
private lemma ereal_coe_sInf_range {α : Type*} [Nonempty α] {g : α → ℝ}
    (hbdd : BddBelow (Set.range g)) :
    ((sInf (Set.range g) : ℝ) : EReal) = ⨅ x : α, (g x : EReal) := by
  refine le_antisymm (le_iInf fun x ↦ EReal.coe_le_coe_iff.mpr (csInf_le hbdd ⟨x, rfl⟩)) ?_
  obtain ⟨x₀⟩ := ‹Nonempty α›; obtain ⟨b, hb⟩ := hbdd
  have htop : (⨅ x : α, (g x : EReal)) ≠ ⊤ :=
    (lt_of_le_of_lt (iInf_le (fun z ↦ (g z : EReal)) x₀) (EReal.coe_lt_top _)).ne
  have hbot : (⨅ x : α, (g x : EReal)) ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe b)
    (le_iInf fun x ↦ EReal.coe_le_coe_iff.mpr (hb ⟨x, rfl⟩))).ne'
  rw [← EReal.coe_toReal htop hbot]
  refine EReal.coe_le_coe_iff.mpr (le_csInf (Set.range_nonempty g) ?_)
  rintro _ ⟨x, rfl⟩
  exact EReal.coe_le_coe_iff.mp
    ((EReal.coe_toReal htop hbot).trans_le (iInf_le (fun z ↦ (g z : EReal)) x))
private lemma min_zero_integral_le_cvar_obj {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ)
    [IsProbabilityMeasure P] {ζ : Ξ → ℝ} (hζ : Integrable ζ P) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    min 0 (∫ ξ, ζ ξ ∂P) ≤ cvarObj ζ α P t := by
  dsimp only [cvarObj]; by_cases ht : t ≤ 0
  · exact (min_le_left _ _).trans (by
      have hint0 : (0 : ℝ) ≤ ∫ ξ, max (ζ ξ + t) 0 ∂P :=
        integral_nonneg (μ := P) (f := fun ξ ↦ max (ζ ξ + t) 0) fun _ ↦ le_max_right _ _
      linarith [mul_nonpos_of_nonpos_of_nonneg ht hα.1])
  · push Not at ht; have hle : ∫ ξ, ζ ξ ∂P + t ≤ ∫ ξ, max (ζ ξ + t) 0 ∂P := by
      have hm := integral_mono (hζ.add (integrable_const t))
        ((hζ.add (integrable_const t)).sup (integrable_const 0)) fun _ ↦ le_max_left _ _
      simp only [Pi.add_apply, Pi.sup_apply] at hm
      rwa [integral_add hζ (integrable_const t), integral_const, probReal_univ, one_smul] at hm
    exact (min_le_right _ _).trans (by linarith [mul_le_of_le_one_right ht.le hα.2])
private lemma bddBelow_range_cvar_obj {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ)
    [IsProbabilityMeasure P] {ζ : Ξ → ℝ} (hζ : Integrable ζ P) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) : BddBelow (Set.range (cvarObj ζ α P)) :=
  ⟨min 0 (∫ ξ, ζ ξ ∂P), fun _ ⟨t, ht⟩ ↦ ht ▸ min_zero_integral_le_cvar_obj P hζ hα t⟩
/-- **Semi-infinite RKHS sufficiency for distributionally robust CVaR**: if there exist `t, g₀ : ℝ`
and `g : hk.KolmogorovSpace` dominating `max (ζ ξ + t) 0 ≤ g₀ + g ξ` on `Ξ` with `mmdDRODualObj hk
(hk.kernelMeanEmbedding μ₀) ε g₀ g - t * α ≤ 0`, then the worst-case CVaR objective over
`mmdAmbiguityBall hk μ₀ ε` is nonpositive. -/
theorem sup_cvar_obj_nonpos_of_exists_rkhs {Ξ : Type*} [MeasurableSpace Ξ] {k : Ξ → Ξ → ℝ}
    (hk : Matrix.PosSemidef k) {μ₀ : Measure Ξ} {ε : ℝ}
    (hΦ : ∀ P ∈ mmdAmbiguityBall hk μ₀ ε, Integrable hk.kolmogorovFeature P)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {ζ : Ξ → ℝ}
    (hζ : ∀ P ∈ mmdAmbiguityBall hk μ₀ ε, Integrable ζ P) {t g₀ : ℝ} {g : hk.KolmogorovSpace}
    (hdom : let : RKHS ℝ hk.KolmogorovSpace Ξ ℝ := hk.rkhs; ∀ ξ, max (ζ ξ + t) 0 ≤ g₀ + g ξ)
    (hobj : mmdDRODualObj hk (hk.kernelMeanEmbedding μ₀) ε g₀ g - t * α ≤ 0) :
    ∀ P ∈ mmdAmbiguityBall hk μ₀ ε,
      sInf (Set.range fun s : ℝ ↦ (∫ ξ, max (ζ ξ + s) 0 ∂P) - s * α) ≤ 0 := by
  intro P hP; obtain ⟨_, hmmd⟩ := mem_mmdAmbiguityBall_iff.mp hP
  have hle_dual := integral_le_mmdDRODualObj hk hmmd (hΦ P hP)
    (((hζ P hP).add (integrable_const t)).sup (integrable_const 0)) hdom
  change ∫ ξ, max (ζ ξ + t) 0 ∂P ≤ _ at hle_dual
  have hstep := csInf_le (bddBelow_range_cvar_obj P (hζ P hP) hα) ⟨t, rfl⟩
  dsimp only [cvarObj] at hstep; exact hstep.trans (by linarith)
section CompactMinimax
variable {Ξ : Type*} [TopologicalSpace Ξ] [CompactSpace Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ]
  {k : Ξ → Ξ → ℝ}
private noncomputable def probToWeakDual
    (μ : ProbabilityMeasure Ξ) : WeakDual ℝ C(Ξ, ℝ) :=
  StrongDual.toWeakDual (LinearMap.mkContinuous
    { toFun := fun f : C(Ξ, ℝ) ↦ ∫ ξ, f ξ ∂(μ : Measure Ξ)
      map_add' := fun f₁ f₂ ↦
        integral_add (integrable_continuousMap f₁ _) (integrable_continuousMap f₂ _)
      map_smul' := fun c f ↦ by simp [integral_const_mul] } 1 fun f ↦ by
      rw [one_mul, Real.norm_eq_abs]; exact abs_integral_le_integral_abs.trans
        ((integral_mono (integrable_continuousMap f _).abs (integrable_const _)
          fun ξ ↦ ContinuousMap.norm_coe_le_norm f ξ).trans_eq (by simp)))
private lemma probToWeakDual_apply
    (μ : ProbabilityMeasure Ξ) (f : C(Ξ, ℝ)) :
    probToWeakDual μ f = ∫ ξ, f ξ ∂(μ : Measure Ξ) := rfl
private lemma continuous_probToWeakDual :
    Continuous (probToWeakDual (Ξ := Ξ)) :=
  WeakDual.continuous_of_continuous_eval fun f ↦
    ProbabilityMeasure.continuous_integral_continuousMap f
omit [CompactSpace Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ] in
private def cvarContinuousMap (ζ : C(Ξ, ℝ)) (t : ℝ) : C(Ξ, ℝ) :=
  ⟨fun ξ ↦ max (ζ ξ + t) 0, (ζ.continuous.add continuous_const).max continuous_const⟩
omit [CompactSpace Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ] in
private lemma cvarContinuousMap_apply (ζ : C(Ξ, ℝ)) (t : ℝ) (ξ : Ξ) :
    cvarContinuousMap ζ t ξ = max (ζ ξ + t) 0 := rfl
private lemma bddAbove_image_cvar_continuous
    (hk : Matrix.PosSemidef k) (μ₀ : Measure Ξ) (ε : ℝ) (ζ : C(Ξ, ℝ)) (α t : ℝ) :
    BddAbove ((fun P ↦ cvarObj ζ α P t) '' mmdAmbiguityBall hk μ₀ ε) := by
  refine ⟨‖cvarContinuousMap ζ t‖ - t * α, ?_⟩; rintro _ ⟨P, hP, rfl⟩; dsimp only [cvarObj]
  have := (mem_mmdAmbiguityBall_iff.mp hP).1
  have h := integral_continuousMap_le_norm (cvarContinuousMap ζ t) P
  change ∫ ξ, max (ζ ξ + t) 0 ∂P ≤ ‖cvarContinuousMap ζ t‖ at h; linarith
private lemma bddAbove_image_sup_inf_cvar_continuous
    (hk : Matrix.PosSemidef k) (μ₀ : Measure Ξ) (ε : ℝ) (ζ : C(Ξ, ℝ))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    BddAbove ((fun P ↦ sInf (Set.range (cvarObj ζ α P))) '' mmdAmbiguityBall hk μ₀ ε) := by
  refine ⟨‖cvarContinuousMap ζ 0‖, ?_⟩; rintro _ ⟨P, hP, rfl⟩; dsimp only
  have := (mem_mmdAmbiguityBall_iff.mp hP).1
  have hle0 := csInf_le (bddBelow_range_cvar_obj P (integrable_continuousMap ζ P) hα) ⟨0, rfl⟩
  have h := integral_continuousMap_le_norm (cvarContinuousMap ζ 0) P
  change ∫ ξ, max (ζ ξ + 0) 0 ∂P ≤ ‖cvarContinuousMap ζ 0‖ at h; dsimp only [cvarObj] at hle0
  linarith
/-- **Stochastic minimax interchange for continuous CVaR losses**: on a compact Hausdorff Borel
space `Ξ` with a jointly continuous positive-semidefinite kernel `k`, probability reference measure
`μ₀`, radius `0 ≤ ε`, and quantile level `α ∈ (0, 1)`, `sSup` over `mmdAmbiguityBall hk μ₀ ε` and
`sInf` over `t : ℝ` commute for `(∫ ξ, max (ζ ξ + t) 0 ∂P) - t * α`. -/
theorem sup_inf_cvar_obj_eq_inf_sup_of_continuous [T2Space Ξ]
    (hk : Matrix.PosSemidef k) (hkc : Continuous (Function.uncurry k)) (μ₀ : Measure Ξ)
    [IsProbabilityMeasure μ₀] {ε : ℝ} (hε : 0 ≤ ε) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (ζ : C(Ξ, ℝ)) :
    sSup ((fun P : Measure Ξ ↦ sInf (Set.range fun t : ℝ ↦ (∫ ξ, max (ζ ξ + t) 0 ∂P) - t * α)) ''
      mmdAmbiguityBall hk μ₀ ε) = sInf (Set.range fun t : ℝ ↦
      sSup ((fun P : Measure Ξ ↦ (∫ ξ, max (ζ ξ + t) 0 ∂P) - t * α) ''
        mmdAmbiguityBall hk μ₀ ε)) := by
  change sSup ((fun P ↦ sInf (Set.range (cvarObj ζ α P))) '' mmdAmbiguityBall hk μ₀ ε) =
    sInf (Set.range fun t ↦ sSup ((fun P ↦ cvarObj ζ α P t) '' mmdAmbiguityBall hk μ₀ ε))
  have hball_ne : (mmdAmbiguityBall hk μ₀ ε).Nonempty := ⟨μ₀, self_mem_mmdAmbiguityBall hk μ₀ hε⟩
  let K : Set (ProbabilityMeasure Ξ) := {μ : ProbabilityMeasure Ξ | mmd hk (μ : Measure Ξ) μ₀ ≤ ε}
  let Y : Set (WeakDual ℝ C(Ξ, ℝ)) := probToWeakDual '' K
  have hY_ne : Y.Nonempty := ⟨probToWeakDual μ₀.toProbabilityMeasure,
    μ₀.toProbabilityMeasure, by
      change mmd hk (μ₀.toProbabilityMeasure : Measure Ξ) μ₀ ≤ ε
      rw [Measure.coe_toProbabilityMeasure, mmd_def, sub_self, norm_zero]
      exact hε, rfl⟩
  have hY_comp : IsCompact Y :=
    (isCompact_probabilityMeasure_mmdAmbiguityBall hk hkc μ₀ ε).image continuous_probToWeakDual
  have hY_conv : Convex ℝ Y := by
    rintro _ ⟨μ₁, hμ₁, rfl⟩ _ ⟨μ₂, hμ₂, rfl⟩ a b ha hb hab; have := μ₁.2; have := μ₂.2
    have hP_mem := mem_mmdAmbiguityBall_convex_comb (a := a.toNNReal) (b := b.toNNReal)
      (mem_mmdAmbiguityBall_iff.mpr ⟨μ₁.2, hμ₁⟩) (mem_mmdAmbiguityBall_iff.mpr ⟨μ₂.2, hμ₂⟩)
      (hk.integrable_kolmogorovFeature hkc _) (hk.integrable_kolmogorovFeature hkc _)
      (by ext; simp [Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb, hab])
    refine ⟨⟨_, (mem_mmdAmbiguityBall_iff.mp hP_mem).1⟩,
      (mem_mmdAmbiguityBall_iff.mp hP_mem).2, DFunLike.ext _ _ fun f ↦ ?_⟩
    change ∫ ξ, f ξ ∂((a.toNNReal : ℝ≥0∞) • (μ₁ : Measure Ξ) +
      (b.toNNReal : ℝ≥0∞) • (μ₂ : Measure Ξ)) =
      a * ∫ ξ, f ξ ∂(μ₁ : Measure Ξ) + b * ∫ ξ, f ξ ∂(μ₂ : Measure Ξ)
    rw [integral_add_measure ((integrable_continuousMap f _).smul_measure ENNReal.coe_ne_top)
      ((integrable_continuousMap f _).smul_measure ENNReal.coe_ne_top), integral_smul_measure,
      integral_smul_measure, ENNReal.coe_toReal, ENNReal.coe_toReal, Real.coe_toNNReal _ ha,
      Real.coe_toNNReal _ hb]; ring
  let L : ℝ → WeakDual ℝ C(Ξ, ℝ) → ℝ := fun t yStar ↦ yStar (cvarContinuousMap ζ t) - t * α
  have hL_conv : ∀ yStar ∈ Y, ConvexOn ℝ Set.univ (fun t ↦ L t yStar) := by
    rintro _ ⟨μ, _, rfl⟩; refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
    simp only [L, probToWeakDual_apply, cvarContinuousMap_apply, smul_eq_mul]
    have hpt : ∀ ξ : Ξ, max (ζ ξ + (a * t₁ + b * t₂)) 0 ≤
        a * max (ζ ξ + t₁) 0 + b * max (ζ ξ + t₂) 0 := fun ξ ↦ by
      refine max_le ?_
        (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
      have h1 : ζ ξ + (a * t₁ + b * t₂) = (a + b) * ζ ξ + (a * t₁ + b * t₂) := by rw [hab, one_mul]
      linarith [mul_le_mul_of_nonneg_left (le_max_left (ζ ξ + t₁) 0) ha,
        mul_le_mul_of_nonneg_left (le_max_left (ζ ξ + t₂) 0) hb]
    have hf₁ := integrable_continuousMap (cvarContinuousMap ζ t₁) (μ : Measure Ξ)
    have hf₂ := integrable_continuousMap (cvarContinuousMap ζ t₂) (μ : Measure Ξ)
    have hint := integral_mono (integrable_continuousMap (cvarContinuousMap ζ (a * t₁ + b * t₂)) _)
      ((hf₁.const_mul a).add (hf₂.const_mul b)) hpt
    simp only [Pi.add_apply] at hint
    rw [integral_add (hf₁.const_mul a) (hf₂.const_mul b), integral_const_mul, integral_const_mul]
      at hint; dsimp only [cvarContinuousMap_apply] at hint; nlinarith
  have hL_lsc : ∀ yStar ∈ Y, LowerSemicontinuousOn (fun t ↦ L t yStar) Set.univ := by
    rintro _ ⟨μ, _, rfl⟩
    suffices Continuous fun t : ℝ ↦ L t (probToWeakDual μ) from
      this.lowerSemicontinuous.lowerSemicontinuousOn Set.univ
    rw [Metric.continuous_iff]; intro t δ hδ
    refine ⟨δ / (1 + |α|), div_pos hδ (by positivity), fun s hs ↦ ?_⟩
    simp only [L, probToWeakDual_apply, cvarContinuousMap_apply, Real.dist_eq] at hs ⊢
    have hf_s := integrable_continuousMap (cvarContinuousMap ζ s) (μ : Measure Ξ)
    have hf_t := integrable_continuousMap (cvarContinuousMap ζ t) (μ : Measure Ξ)
    have hdiff_int : |∫ ξ, max (ζ ξ + s) 0 ∂(μ : Measure Ξ) -
        ∫ ξ, max (ζ ξ + t) 0 ∂(μ : Measure Ξ)| ≤ |s - t| := by
      change |∫ ξ, cvarContinuousMap ζ s ξ ∂(μ : Measure Ξ) -
        ∫ ξ, cvarContinuousMap ζ t ξ ∂(μ : Measure Ξ)| ≤ |s - t|
      rw [← integral_sub hf_s hf_t]; refine abs_integral_le_integral_abs.trans
        ((integral_mono (hf_s.sub hf_t).abs (integrable_const |s - t|) fun ξ ↦ ?_).trans_eq
          (by simp))
      change |max (ζ ξ + s) 0 - max (ζ ξ + t) 0| ≤ |s - t|
      have hts : t - s ≤ |s - t| := by rw [← neg_sub]; exact neg_le_abs (s - t)
      have hst : s - t ≤ |s - t| := le_abs_self (s - t)
      rcases le_total (ζ ξ + s) 0 with hs0 | hs0 <;> rcases le_total (ζ ξ + t) 0 with ht0 | ht0
      · simp [hs0, ht0, abs_nonneg]
      · simp only [max_eq_right hs0, max_eq_left ht0, zero_sub, abs_neg, abs_le]
        exact ⟨by linarith, by linarith⟩
      · simp only [max_eq_left hs0, max_eq_right ht0, sub_zero, abs_le]
        exact ⟨by linarith, by linarith⟩
      · simp only [max_eq_left hs0, max_eq_left ht0, abs_le]
        exact ⟨by linarith, by linarith⟩
    have h1 : |(∫ ξ, max (ζ ξ + s) 0 ∂(μ : Measure Ξ)) - s * α -
        ((∫ ξ, max (ζ ξ + t) 0 ∂(μ : Measure Ξ)) - t * α)| ≤ (1 + |α|) * |s - t| := by
      rw [show (∫ ξ, max (ζ ξ + s) 0 ∂(μ : Measure Ξ)) - s * α -
          ((∫ ξ, max (ζ ξ + t) 0 ∂(μ : Measure Ξ)) - t * α) =
          ((∫ ξ, max (ζ ξ + s) 0 ∂(μ : Measure Ξ)) -
            (∫ ξ, max (ζ ξ + t) 0 ∂(μ : Measure Ξ))) - (s - t) * α by ring]
      exact (abs_sub _ _).trans ((add_le_add hdiff_int (by rw [abs_mul])).trans_eq (by ring))
    exact h1.trans_lt ((mul_lt_mul_of_pos_left hs (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity)))
  have hL_usc : ∀ t ∈ (Set.univ : Set ℝ), UpperSemicontinuousOn (fun yStar ↦ L t yStar) Y :=
    fun t _ ↦ ((WeakDual.eval_continuous (cvarContinuousMap ζ t)).sub
      continuous_const).continuousOn.upperSemicontinuousOn
  have hL_qconc : ∀ t ∈ (Set.univ : Set ℝ), QuasiconcaveOn ℝ Y (fun yStar ↦ L t yStar) :=
    fun t _ ↦ ConcaveOn.quasiconcaveOn ⟨hY_conv, fun y₁ _ y₂ _ a b _ _ hab ↦ by
      have heval : (a • y₁ + b • y₂) (cvarContinuousMap ζ t) =
          a * y₁ (cvarContinuousMap ζ t) + b * y₂ (cvarContinuousMap ζ t) := rfl
      simp only [L, smul_eq_mul, heval]; nlinarith [show a * (t * α) + b * (t * α) = t * α by
        rw [← add_mul, hab, one_mul]]⟩
  have hsion := _root_.Optimization.iSup_iInf_eq_iInf_iSup_of_quasiconvexOn_quasiconcaveOn
    hY_ne hY_conv hY_comp hL_lsc (fun y hy ↦ (hL_conv y hy).quasiconvexOn) hL_usc hL_qconc
  have hinner_bdd_below : ∀ P ∈ mmdAmbiguityBall hk μ₀ ε, BddBelow (Set.range (cvarObj ζ α P)) :=
    fun P hP ↦ by
      have := (mem_mmdAmbiguityBall_iff.mp hP).1
      exact bddBelow_range_cvar_obj P (integrable_continuousMap ζ P) ⟨hα.1.le, hα.2.le⟩
  have hlhs_coe : ((sSup ((fun P ↦ sInf (Set.range (cvarObj ζ α P))) ''
      mmdAmbiguityBall hk μ₀ ε) : ℝ) : EReal) =
      ⨆ yStar ∈ Y, ⨅ t ∈ (Set.univ : Set ℝ), (L t yStar : EReal) := by
    rw [ereal_coe_sSup_image hball_ne
      (bddAbove_image_sup_inf_cvar_continuous hk μ₀ ε ζ ⟨hα.1.le, hα.2.le⟩)]
    refine le_antisymm (iSup₂_le fun P hP ↦ ?_) (iSup₂_le fun yStar hyStar ↦ ?_)
    · obtain ⟨hprob, hmmd⟩ := mem_mmdAmbiguityBall_iff.mp hP
      refine le_iSup₂_of_le (probToWeakDual ⟨P, hprob⟩) ⟨⟨P, hprob⟩, hmmd, rfl⟩ ?_
      rw [ereal_coe_sInf_range (hinner_bdd_below P hP)]
      exact le_iInf fun t ↦ le_iInf fun _ ↦
        iInf_le (fun u ↦ (L u (probToWeakDual ⟨P, hprob⟩) : EReal)) t
    · rcases hyStar with ⟨μ, hμ, rfl⟩
      have hμ_ball : (μ : Measure Ξ) ∈ mmdAmbiguityBall hk μ₀ ε :=
        mem_mmdAmbiguityBall_iff.mpr ⟨μ.2, hμ⟩
      refine le_iSup₂_of_le (μ : Measure Ξ) hμ_ball ?_
      rw [ereal_coe_sInf_range (g := cvarObj ζ α (μ : Measure Ξ))
        (hinner_bdd_below (μ : Measure Ξ) hμ_ball)]
      exact le_iInf fun t ↦ iInf₂_le_of_le t (Set.mem_univ t) le_rfl
  have hrhs_coe : ((sInf (Set.range fun t ↦ sSup ((fun P ↦ cvarObj ζ α P t) ''
      mmdAmbiguityBall hk μ₀ ε)) : ℝ) : EReal) =
      ⨅ t ∈ (Set.univ : Set ℝ), ⨆ yStar ∈ Y, (L t yStar : EReal) := by
    rw [ereal_coe_sInf_range ⟨min 0 (∫ ξ, ζ ξ ∂μ₀), fun _ ⟨t, ht⟩ ↦ ht ▸
      (min_zero_integral_le_cvar_obj μ₀ (integrable_continuousMap ζ μ₀)
        ⟨hα.1.le, hα.2.le⟩ t).trans (le_csSup (bddAbove_image_cvar_continuous hk μ₀ ε ζ α t)
        ⟨μ₀, self_mem_mmdAmbiguityBall hk μ₀ hε, rfl⟩)⟩]
    refine le_antisymm (le_iInf₂ fun t _ ↦ (iInf_le _ t).trans ?_)
      (le_iInf fun t ↦ (iInf₂_le t (Set.mem_univ t)).trans ?_)
    · rw [ereal_coe_sSup_image hball_ne (bddAbove_image_cvar_continuous hk μ₀ ε ζ α t)]
      refine iSup₂_le fun P hP ↦ ?_; obtain ⟨hprob, hmmd⟩ := mem_mmdAmbiguityBall_iff.mp hP
      exact le_iSup₂_of_le (probToWeakDual ⟨P, hprob⟩) ⟨⟨P, hprob⟩, hmmd, rfl⟩ le_rfl
    · rw [ereal_coe_sSup_image hball_ne (bddAbove_image_cvar_continuous hk μ₀ ε ζ α t)]
      refine iSup₂_le fun yStar hyStar ↦ ?_; rcases hyStar with ⟨μ, hμ, rfl⟩
      exact le_iSup₂_of_le (μ : Measure Ξ) (mem_mmdAmbiguityBall_iff.mpr ⟨μ.2, hμ⟩) le_rfl
  exact EReal.coe_eq_coe_iff.mp (hlhs_coe.trans (hsion.trans hrhs_coe.symm))
/-- **Semi-infinite RKHS characterization of distributionally robust CVaR**: for continuous `ζ`, `0
≤ ε`, and `α ∈ (0, 1)`, the worst-case CVaR objective is `≤ 0` across `mmdAmbiguityBall hk μ₀ ε` if
and only if for every `δ > 0` there exist `t, g₀ : ℝ` and `g : hk.KolmogorovSpace` dominating `max
(ζ ξ + t) 0 ≤ g₀ + g ξ` with `mmdDRODualObj hk (hk.kernelMeanEmbedding μ₀) ε g₀ g - t * α < δ`. -/
theorem sup_cvar_obj_nonpos_iff_forall_pos_exists_rkhs [T2Space Ξ]
    (hk : Matrix.PosSemidef k) (hkc : Continuous (Function.uncurry k)) (μ₀ : Measure Ξ)
    [IsProbabilityMeasure μ₀] {ε : ℝ} (hε : 0 ≤ ε) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (ζ : C(Ξ, ℝ)) :
    (∀ P ∈ mmdAmbiguityBall hk μ₀ ε,
      sInf (Set.range fun t : ℝ ↦ (∫ ξ, max (ζ ξ + t) 0 ∂P) - t * α) ≤ 0) ↔
    ∀ δ : ℝ, 0 < δ → ∃ (t g₀ : ℝ) (g : hk.KolmogorovSpace),
      (let : RKHS ℝ hk.KolmogorovSpace Ξ ℝ := hk.rkhs; ∀ ξ, max (ζ ξ + t) 0 ≤ g₀ + g ξ) ∧
      mmdDRODualObj hk (hk.kernelMeanEmbedding μ₀) ε g₀ g - t * α < δ := by
  let : RKHS ℝ hk.KolmogorovSpace Ξ ℝ := hk.rkhs
  have hball_ne : (mmdAmbiguityBall hk μ₀ ε).Nonempty := ⟨μ₀, self_mem_mmdAmbiguityBall hk μ₀ hε⟩
  have hsup_iff : (∀ P ∈ mmdAmbiguityBall hk μ₀ ε, sInf (Set.range (cvarObj ζ α P)) ≤ 0) ↔
      sSup ((fun P ↦ sInf (Set.range (cvarObj ζ α P))) '' mmdAmbiguityBall hk μ₀ ε) ≤ 0 :=
    ⟨fun hall ↦ csSup_le (hball_ne.image _) (by rintro _ ⟨P, hP, rfl⟩; exact hall P hP),
      fun hsup P hP ↦ (le_csSup (bddAbove_image_sup_inf_cvar_continuous hk μ₀ ε ζ
        ⟨hα.1.le, hα.2.le⟩) ⟨P, hP, rfl⟩).trans hsup⟩
  change (∀ P ∈ mmdAmbiguityBall hk μ₀ ε, sInf (Set.range (cvarObj ζ α P)) ≤ 0) ↔ _
  rw [hsup_iff, show sSup ((fun P ↦ sInf (Set.range (cvarObj ζ α P))) '' mmdAmbiguityBall hk μ₀ ε) =
    sInf (Set.range fun t ↦ sSup ((fun P ↦ cvarObj ζ α P t) '' mmdAmbiguityBall hk μ₀ ε)) from
    sup_inf_cvar_obj_eq_inf_sup_of_continuous hk hkc μ₀ hε hα ζ]
  have hinner_eq : ∀ t : ℝ, sSup ((fun P ↦ cvarObj ζ α P t) '' mmdAmbiguityBall hk μ₀ ε) =
      mmdDRODualVal hk (hk.kernelMeanEmbedding μ₀) ε (cvarContinuousMap ζ t) - t * α := fun t ↦ by
    rw [← mmdDROPrimalVal_eq_mmdDRODualVal_of_continuous hk hkc μ₀ hε (cvarContinuousMap ζ t),
      mmdDROPrimalVal_def]
    refine le_antisymm (csSup_le (hball_ne.image _) fun _ ⟨P, hP, hp⟩ ↦ hp ▸ sub_le_sub_right
        (le_csSup (bddAbove_image_integral_continuousMap hk μ₀ ε (cvarContinuousMap ζ t))
          ⟨P, hP, rfl⟩) _)
      (sub_le_iff_le_add.mpr (csSup_le (hball_ne.image _) fun _ ⟨P, hP, hp⟩ ↦ hp ▸ by
        have hle := le_csSup (bddAbove_image_cvar_continuous hk μ₀ ε ζ α t) ⟨P, hP, rfl⟩
        dsimp only [cvarObj, cvarContinuousMap_apply] at hle ⊢; linarith))
  simp_rw [hinner_eq]; have hbdd_inf : BddBelow (Set.range fun t : ℝ ↦
      mmdDRODualVal hk (hk.kernelMeanEmbedding μ₀) ε (cvarContinuousMap ζ t) - t * α) :=
    ⟨min 0 (∫ ξ, ζ ξ ∂μ₀), fun _ ⟨t, ht⟩ ↦ ht ▸ by
      dsimp only
      rw [← mmdDROPrimalVal_eq_mmdDRODualVal_of_continuous hk hkc μ₀ hε (cvarContinuousMap ζ t)]
      exact (min_zero_integral_le_cvar_obj μ₀ (integrable_continuousMap ζ μ₀)
        ⟨hα.1.le, hα.2.le⟩ t).trans (sub_le_sub_right
        (le_csSup (bddAbove_image_integral_continuousMap hk μ₀ ε (cvarContinuousMap ζ t))
          ⟨μ₀, self_mem_mmdAmbiguityBall hk μ₀ hε, rfl⟩) _)⟩
  constructor
  · intro hinf δ hδ
    obtain ⟨_, ⟨t, rfl⟩, ht_lt⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) (hinf.trans_lt hδ)
    dsimp only at ht_lt; rw [sub_lt_iff_lt_add, mmdDRODualVal_def] at ht_lt
    obtain ⟨_, ⟨g₀, g, hdom, rfl⟩, hv_lt⟩ := exists_lt_of_csInf_lt
      (⟨mmdDRODualObj hk (hk.kernelMeanEmbedding μ₀) ε (‖cvarContinuousMap ζ t‖ + 1) 0,
        ‖cvarContinuousMap ζ t‖ + 1, 0, fun ξ ↦ by
          have hle := (le_abs_self _).trans
            (ContinuousMap.norm_coe_le_norm (cvarContinuousMap ζ t) ξ)
          simp only [hk.rkhs_apply, inner_zero_right, add_zero]; linarith, rfl⟩ :
        {v : ℝ | ∃ (g₀ : ℝ) (g : hk.KolmogorovSpace),
          (let : RKHS ℝ hk.KolmogorovSpace Ξ ℝ := hk.rkhs;
            ∀ ξ, cvarContinuousMap ζ t ξ ≤ g₀ + g ξ) ∧
            mmdDRODualObj hk (hk.kernelMeanEmbedding μ₀) ε g₀ g = v}.Nonempty) ht_lt
    exact ⟨t, g₀, g, hdom, by linarith⟩
  · intro hall; refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨t, g₀, g, hdom, hlt⟩ := hall δ hδ
    have hdual_le : mmdDRODualVal hk (hk.kernelMeanEmbedding μ₀) ε (cvarContinuousMap ζ t) ≤
        mmdDRODualObj hk (hk.kernelMeanEmbedding μ₀) ε g₀ g := by
      rw [mmdDRODualVal_def]
      refine csInf_le ⟨∫ ξ, max (ζ ξ + t) 0 ∂μ₀, fun w ⟨b₀, b, hb, hw⟩ ↦ hw ▸
        integral_le_mmdDRODualObj hk (by simp [hε]) (hk.integrable_kolmogorovFeature hkc μ₀)
          (integrable_continuousMap (cvarContinuousMap ζ t) μ₀) hb⟩ ⟨g₀, g, hdom, rfl⟩
    have hstep := csInf_le hbdd_inf ⟨t, rfl⟩; dsimp only at hstep; linarith
end CompactMinimax
section MetricMinimaxUSC
variable {Ξ : Type*} [MetricSpace Ξ] [CompactSpace Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ]
  {k : Ξ → Ξ → ℝ}
omit [MetricSpace Ξ] [CompactSpace Ξ] [BorelSpace Ξ] in
private lemma integral_cvar_le_max_add (P : Measure Ξ) [IsProbabilityMeasure P]
    {ζ : Ξ → ℝ} (hζ : Integrable ζ P) {B : ℝ} (hB : ∀ ξ, ζ ξ ≤ B) (t : ℝ) :
    ∫ ξ, max (ζ ξ + t) 0 ∂P ≤ max (B + t) 0 :=
  (integral_mono ((hζ.add (integrable_const t)).sup (integrable_const 0))
    (integrable_const _) fun ξ ↦ by
      change max (ζ ξ + t) 0 ≤ max (B + t) 0; gcongr; exact hB ξ).trans_eq (by simp)

/-- **Stochastic minimax interchange for bounded upper semicontinuous CVaR losses**: on a compact
metric Borel space `Ξ` with a jointly continuous positive-semidefinite kernel `k`, probability
reference measure `μ₀`, radius `0 ≤ ε`, and quantile level `α ∈ (0, 1)`, `sSup` over
`mmdAmbiguityBall hk μ₀ ε` and `sInf` over `t : ℝ` commute for `(∫ ξ, max (ζ ξ + t) 0 ∂P) - t * α`.
-/
theorem sup_inf_cvar_obj_eq_inf_sup_of_upperSemicontinuous (hk : Matrix.PosSemidef k)
    (hkc : Continuous (Function.uncurry k)) (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀]
    {ε : ℝ} (hε : 0 ≤ ε) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {ζ : Ξ → ℝ}
    (hζ_usc : UpperSemicontinuous ζ) (hζ_bdd : BddBelow (Set.range ζ)) :
    sSup ((fun P : Measure Ξ ↦ sInf (Set.range fun t : ℝ ↦ (∫ ξ, max (ζ ξ + t) 0 ∂P) - t * α)) ''
      mmdAmbiguityBall hk μ₀ ε) = sInf (Set.range fun t : ℝ ↦
      sSup ((fun P : Measure Ξ ↦ (∫ ξ, max (ζ ξ + t) 0 ∂P) - t * α) ''
        mmdAmbiguityBall hk μ₀ ε)) := by
  let : RKHS ℝ hk.KolmogorovSpace Ξ ℝ := hk.rkhs; let ball := mmdAmbiguityBall hk μ₀ ε
  let rhs := sInf (Set.range fun t ↦ sSup ((fun P ↦ cvarObj ζ α P t) '' ball))
  change sSup ((fun P ↦ sInf (Set.range (cvarObj ζ α P))) '' ball) = rhs
  have hμ₀_ball : μ₀ ∈ ball := self_mem_mmdAmbiguityBall hk μ₀ hε
  have hball_ne : ball.Nonempty := ⟨μ₀, hμ₀_ball⟩
  obtain ⟨u, A, B, hu_bnd, hu_anti, hu_ge, hu_lim⟩ :=
    exists_antitone_continuous_approx_of_usc hζ_usc hζ_bdd
  obtain ⟨B₀, hB₀⟩ := (hζ_usc.upperSemicontinuousOn Set.univ).bddAbove_of_isCompact isCompact_univ
  have hB₀' : ∀ ξ : Ξ, ζ ξ ≤ B₀ := fun ξ ↦ hB₀ ⟨ξ, Set.mem_univ ξ, rfl⟩
  have hζ_int : ∀ P ∈ ball, Integrable ζ P := fun P hP ↦ by
    have := (mem_mmdAmbiguityBall_iff.mp hP).1; exact integrable_of_usc_bdd hζ_usc hζ_bdd P
  have hinner_bdd_below : ∀ P ∈ ball, BddBelow (Set.range (cvarObj ζ α P)) := fun P hP ↦ by
    have := (mem_mmdAmbiguityBall_iff.mp hP).1
    exact bddBelow_range_cvar_obj P (hζ_int P hP) ⟨hα.1.le, hα.2.le⟩
  have hinner_bdd_above : ∀ t : ℝ, BddAbove ((fun P ↦ cvarObj ζ α P t) '' ball) := fun t ↦ by
    refine ⟨max (B₀ + t) 0 - t * α, ?_⟩; rintro _ ⟨P, hP, rfl⟩; dsimp only [cvarObj]
    have := (mem_mmdAmbiguityBall_iff.mp hP).1
    linarith [integral_cvar_le_max_add P (hζ_int P hP) hB₀' t]
  have hweak : sSup ((fun P ↦ sInf (Set.range (cvarObj ζ α P))) '' ball) ≤ rhs :=
    le_csInf (Set.range_nonempty _) fun _ ⟨t, ht⟩ ↦ ht ▸ csSup_le (hball_ne.image _)
      fun _ ⟨P, hP, hp⟩ ↦ hp ▸ (csInf_le (hinner_bdd_below P hP) ⟨t, rfl⟩).trans
        (le_csSup (hinner_bdd_above t) ⟨P, hP, rfl⟩)
  have hbdd_sup : BddBelow (Set.range fun s ↦ sSup ((fun P ↦ cvarObj ζ α P s) '' ball)) :=
    ⟨min 0 (∫ ξ, ζ ξ ∂μ₀), fun _ ⟨s, hs⟩ ↦ hs ▸
      (min_zero_integral_le_cvar_obj μ₀ (hζ_int μ₀ hμ₀_ball) ⟨hα.1.le, hα.2.le⟩ s).trans
        (le_csSup (hinner_bdd_above s) ⟨μ₀, hμ₀_ball, rfl⟩)⟩
  have hstep_n : ∀ n : ℕ,
      rhs ≤ sSup ((fun P ↦ sInf (Set.range (cvarObj (u n) α P))) '' ball) := fun n ↦ by
    change rhs ≤ sSup ((fun P : Measure Ξ ↦
      sInf (Set.range fun t : ℝ ↦ (∫ ξ, max (u n ξ + t) 0 ∂P) - t * α)) ''
      mmdAmbiguityBall hk μ₀ ε)
    rw [sup_inf_cvar_obj_eq_inf_sup_of_continuous hk hkc μ₀ hε hα (u n)]
    refine le_csInf (Set.range_nonempty _) fun _ ⟨t, ht⟩ ↦ ht ▸ ?_; dsimp only [cvarObj]
    refine (csInf_le hbdd_sup ⟨t, rfl⟩).trans (csSup_le (hball_ne.image _)
      fun _ ⟨P, hP, hp⟩ ↦ hp ▸ ?_)
    have := (mem_mmdAmbiguityBall_iff.mp hP).1
    exact (sub_le_sub_right (integral_mono
      (((hζ_int P hP).add (integrable_const t)).sup (integrable_const 0))
      (integrable_continuousMap (cvarContinuousMap (u n) t) P)
      fun ξ ↦ by change max (ζ ξ + t) 0 ≤ max (u n ξ + t) 0; gcongr; exact hu_ge n ξ) _).trans
      (le_csSup (bddAbove_image_cvar_continuous hk μ₀ ε (u n) α t) ⟨P, hP, rfl⟩)
  have happrox_prob : ∀ n : ℕ, ∃ μ : ProbabilityMeasure Ξ, mmd hk (μ : Measure Ξ) μ₀ ≤ ε ∧
      rhs - 1 / ((n : ℝ) + 1) ≤ sInf (Set.range (cvarObj (u n) α (μ : Measure Ξ))) := fun n ↦ by
    obtain ⟨_, ⟨P, hP, rfl⟩, hP_gt⟩ := exists_lt_of_lt_csSup
      (hball_ne.image fun P : Measure Ξ ↦ sInf (Set.range (cvarObj (u n) α P)))
      (sub_lt_self _ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
    obtain ⟨hprob, hmmd⟩ := mem_mmdAmbiguityBall_iff.mp hP; refine ⟨⟨P, hprob⟩, hmmd, ?_⟩
    simp only [ProbabilityMeasure.coe_mk] at hP_gt ⊢; linarith [hstep_n n]
  choose μ hμ_ball hμ_val using happrox_prob
  have hmap_le : Filter.map μ atTop ≤
      Filter.principal {ν : ProbabilityMeasure Ξ | mmd hk (ν : Measure Ξ) μ₀ ≤ ε} :=
    Filter.le_principal_iff.mpr (Filter.Eventually.of_forall
      (p := fun n ↦ mmd hk (μ n : Measure Ξ) μ₀ ≤ ε) hμ_ball)
  obtain ⟨μStar, hμStarK, hcl⟩ :=
    (isCompact_probabilityMeasure_mmdAmbiguityBall hk hkc μ₀ ε).exists_clusterPt hmap_le
  have ht_bound : ∀ t : ℝ, rhs ≤ cvarObj ζ α (μStar : Measure Ξ) t := fun t ↦ by
    have hm_bound : ∀ m : ℕ, rhs ≤ cvarObj (u m) α (μStar : Measure Ξ) t := fun m ↦ by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      let F : ProbabilityMeasure Ξ → ℝ := fun ν ↦ cvarObj (u m) α (ν : Measure Ξ) t
      have hcontF : Continuous F :=
        (ProbabilityMeasure.continuous_integral_continuousMap (cvarContinuousMap (u m) t)).sub
          continuous_const
      have hclF : ClusterPt (F μStar) (Filter.map (F ∘ μ) atTop) := by
        rw [← Filter.map_map]; exact hcl.map hcontF.continuousAt tendsto_map
      obtain ⟨N, hN⟩ := ((tendsto_order.mp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).2 δ hδ).exists
      have hev : ∀ᶠ n in atTop, rhs ≤ (F ∘ μ) n + δ := by
        refine Filter.eventually_atTop.mpr ⟨max m N, fun n hn ↦ ?_⟩
        have h1 : 1 / ((n : ℝ) + 1) ≤ δ := (one_div_le_one_div_of_le (by positivity) (by
            have : (N : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_right m N).trans hn); linarith)).trans
          hN.le
        have h2 := (hμ_val n).trans (csInf_le (bddBelow_range_cvar_obj (μ n : Measure Ξ)
          (integrable_continuousMap (u n) _) ⟨hα.1.le, hα.2.le⟩) ⟨t, rfl⟩)
        have h3 : ∫ ξ, max (u n ξ + t) 0 ∂(μ n : Measure Ξ) ≤
            ∫ ξ, max (u m ξ + t) 0 ∂(μ n : Measure Ξ) := integral_mono
            (integrable_continuousMap (cvarContinuousMap (u n) t) _)
            (integrable_continuousMap (cvarContinuousMap (u m) t) _) fun ξ ↦ by
              change max (u n ξ + t) 0 ≤ max (u m ξ + t) 0; gcongr
              exact hu_anti m n ((le_max_left m N).trans hn) ξ
        dsimp only [Function.comp_def, F, cvarObj] at h2 ⊢; linarith
      have hmem_cl : F μStar + δ ∈ closure (Set.Ici rhs) := mem_closure_iff_clusterPt.mpr
        ((hclF.map (continuous_id.add continuous_const).continuousAt tendsto_map).mono
          (Filter.le_principal_iff.mpr hev))
      rwa [isClosed_Ici.closure_eq] at hmem_cl
    exact ge_of_tendsto' (f := fun m ↦ cvarObj (u m) α (μStar : Measure Ξ) t)
      ((tendsto_integral_of_dominated_convergence (fun _ ↦ max |A| |B| + |t|)
        (fun m ↦ (cvarContinuousMap (u m) t).continuous.aestronglyMeasurable)
        (integrable_const (max |A| |B| + |t|))
        (fun m ↦ ae_of_all (μStar : Measure Ξ) fun ξ ↦ by
          change ‖max ((u m) ξ + t) 0‖ ≤ max |A| |B| + |t|
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), max_le_iff]
          exact ⟨by linarith [(hu_bnd m ξ).2, le_abs_self B, le_max_right |A| |B|, le_abs_self t],
            by positivity⟩) (ae_of_all (μStar : Measure Ξ) fun ξ ↦ ((continuous_id.add
              continuous_const).max continuous_const).continuousAt.tendsto.comp
              (hu_lim ξ))).sub tendsto_const_nhds) hm_bound
  refine le_antisymm hweak ((le_csInf (Set.range_nonempty _) fun _ ⟨t, ht⟩ ↦ ht ▸ ht_bound t).trans
    (le_csSup ⟨max (B₀ + 0) 0, fun _ ⟨Q, hQ, hq⟩ ↦ hq ▸ by
      have := (mem_mmdAmbiguityBall_iff.mp hQ).1; have hle0 := csInf_le (hinner_bdd_below Q hQ)
        ⟨0, rfl⟩; dsimp only [cvarObj] at hle0
      linarith [integral_cvar_le_max_add Q (hζ_int Q hQ) hB₀' 0]⟩
      ⟨(μStar : Measure Ξ), mem_mmdAmbiguityBall_iff.mpr ⟨μStar.2, hμStarK⟩, rfl⟩))

end MetricMinimaxUSC
end MinimaxCVaR
end PaperLib.Optimization
end
