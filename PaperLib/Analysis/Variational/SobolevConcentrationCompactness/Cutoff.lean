module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.Analysis.Sobolev.D1p0.Basic
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Zero-Extension and Cutoff Estimates in `D^{1,p}_0`

This module provides zero-extension linear isometries and localized cutoff Sobolev estimates in
`D^{1,p}_0` for `PaperLib.Analysis.Variational.SobolevConcentrationCompactness`, under standard
Lean axioms:

* `Variational.d1p0ExtendByZeroSubₗᵢ`, `Variational.d1p0ExtendByZeroₗᵢ`,
  `Variational.sobolevEmbeddingL_d1p0ExtendByZeroSubₗᵢ`, and
  `Variational.sobolevEmbeddingL_d1p0ExtendByZeroₗᵢ`: zero-extension linear isometries
  `D^{1,p}_0(Ω) →ₗᵢ[ℝ] D^{1,p}_0(Ω')` and `D^{1,p}_0(Ω) →ₗᵢ[ℝ] D^{1,p}_0(E)` together with their
  Sobolev-embedding intertwining laws.
* `Variational.sobolev_exp_props` and `Variational.memLp_smul_gradient_of_hasCompactSupport`:
  algebraic Sobolev exponent properties and `L^p` bounds for `u · ∇φ`.
* `Variational.d1p0_exists_contDiff_mul_of_hasCompactSupport`: smooth cutoff multiplication in
  `D^{1,p}_0(E)`.
* `Variational.d1p0_cutoff_sobolev_eLpNorm_le` and `Variational.d1p0_cutoff_sobolev_integral_le`:
  localized Sobolev estimates for `φ * u` with smooth compactly supported cutoffs `φ`.
-/

open Filter InnerProductSpace MeasureTheory Metric Module Set TopologicalSpace
open scoped CompactlySupported ContDiff Distributions ENNReal Gradient NNReal Topology

public section

noncomputable section

namespace Variational

/-! ### 1. Zero-extension of `D^{1,p}_0(Ω)` -/

section ExtendByZero

section WithFiniteOnCompacts

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
  {Ω Ω' : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma coe_monoCLM (hsub : Ω ≤ Ω') (φ : 𝓓(Ω, ℝ)) :
    ((TestFunction.monoCLM ℝ φ : 𝓓(Ω', ℝ)) : E → ℝ) = (φ : E → ℝ) := by
  ext x
  rw [TestFunction.monoCLM_apply]
  simp [hsub]

private lemma extendByZeroLpₗᵢ_gradientTestFunctionLp (hsub : Ω ≤ Ω') (φ : 𝓓(Ω, ℝ)) :
    TauCeti.extendByZeroLpₗᵢ ℝ μ Ω.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr hsub)
        (TauCeti.gradientTestFunctionLp p φ) =
      TauCeti.gradientTestFunctionLp (mu := μ) (Omega := Ω') p (TestFunction.monoCLM ℝ φ) :=
  TauCeti.extendByZeroLpₗᵢ_eq_of_ae_eq ℝ Ω.isOpen.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr hsub) (TauCeti.support_gradient_testFunction_subset φ)
    (TauCeti.gradientTestFunctionLp_apply_ae (mu := μ) p φ) <| by
      filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := μ) (Omega := Ω') p
        (TestFunction.monoCLM ℝ φ)] with x hx
      rw [hx, coe_monoCLM hsub φ]

private lemma extendByZeroLpₗᵢ_mem_d1p0Submodule (hsub : Ω ≤ Ω')
    (u : TauCeti.D1p0 μ Ω p) :
    TauCeti.extendByZeroLpₗᵢ ℝ μ Ω.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr hsub)
        (u : Lp E p (μ.restrict Ω)) ∈
      TauCeti.d1p0Submodule μ Ω' p := by
  have hmaps : MapsTo
      (TauCeti.extendByZeroLpₗᵢ ℝ μ Ω.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr hsub))
      (TauCeti.d1p0Submodule μ Ω p : Set (Lp E p (μ.restrict Ω)))
      (TauCeti.d1p0Submodule μ Ω' p : Set (Lp E p (μ.restrict Ω'))) := by
    rw [TauCeti.coe_d1p0Submodule, TauCeti.coe_d1p0Submodule]
    refine MapsTo.closure ?_ (TauCeti.extendByZeroLpₗᵢ ℝ μ _ _).continuous
    rintro _ ⟨φ, rfl⟩
    refine ⟨TestFunction.monoCLM ℝ φ, ?_⟩
    exact (extendByZeroLpₗᵢ_gradientTestFunctionLp hsub φ).symm
  exact hmaps u.property

/-- **Zero-extension between open domains in `D^{1,p}_0`**: linear isometry extending any element
of `TauCeti.D1p0 μ Ω p` by zero to `TauCeti.D1p0 μ Ω' p` for `Ω ≤ Ω'`. -/
def d1p0ExtendByZeroSubₗᵢ (hsub : Ω ≤ Ω') :
    TauCeti.D1p0 μ Ω p →ₗᵢ[ℝ] TauCeti.D1p0 μ Ω' p where
  toFun u := ⟨TauCeti.extendByZeroLpₗᵢ ℝ μ Ω.isOpen.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr hsub) (u : Lp E p (μ.restrict Ω)),
    extendByZeroLpₗᵢ_mem_d1p0Submodule hsub u⟩
  map_add' u v := Subtype.ext (map_add _ (u : Lp E p (μ.restrict Ω)) v)
  map_smul' c u := Subtype.ext (map_smul _ c (u : Lp E p (μ.restrict Ω)))
  norm_map' u := (TauCeti.extendByZeroLpₗᵢ ℝ μ Ω.isOpen.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr hsub)).norm_map (u : Lp E p (μ.restrict Ω))

/-- Underlying `Lp` formula for `d1p0ExtendByZeroSubₗᵢ`. -/
@[simp]
theorem coe_d1p0ExtendByZeroSubₗᵢ (hsub : Ω ≤ Ω') (u : TauCeti.D1p0 μ Ω p) :
    (d1p0ExtendByZeroSubₗᵢ hsub u : Lp E p (μ.restrict Ω')) =
      TauCeti.extendByZeroLpₗᵢ ℝ μ Ω.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr hsub)
        (u : Lp E p (μ.restrict Ω)) := by
  dsimp [d1p0ExtendByZeroSubₗᵢ]
  rfl

/-- Action of `d1p0ExtendByZeroSubₗᵢ` on test functions. -/
@[simp]
theorem d1p0ExtendByZeroSubₗᵢ_ofTestFunctionₗ (hsub : Ω ≤ Ω') (φ : 𝓓(Ω, ℝ)) :
    d1p0ExtendByZeroSubₗᵢ hsub (TauCeti.D1p0.ofTestFunctionₗ μ Ω p φ) =
      TauCeti.D1p0.ofTestFunctionₗ μ Ω' p (TestFunction.monoCLM ℝ φ) := by
  apply Subtype.ext
  rw [coe_d1p0ExtendByZeroSubₗᵢ, TauCeti.D1p0.coe_ofTestFunctionₗ,
    TauCeti.D1p0.coe_ofTestFunctionₗ, extendByZeroLpₗᵢ_gradientTestFunctionLp hsub φ]

/-- **Whole-space zero-extension of `D^{1,p}_0(Ω)`**: linear isometry extending any element of
`TauCeti.D1p0 μ Ω p` by zero to `TauCeti.D1p0 μ ⊤ p`. -/
def d1p0ExtendByZeroₗᵢ :
    TauCeti.D1p0 μ Ω p →ₗᵢ[ℝ] TauCeti.D1p0 μ ⊤ p :=
  d1p0ExtendByZeroSubₗᵢ le_top

/-- Underlying `Lp` formula for `d1p0ExtendByZeroₗᵢ`. -/
theorem coe_d1p0ExtendByZeroₗᵢ (u : TauCeti.D1p0 μ Ω p) :
    (d1p0ExtendByZeroₗᵢ u : Lp E p (μ.restrict (⊤ : Opens E))) =
      TauCeti.extendByZeroLpₗᵢ ℝ μ Ω.isOpen.nullMeasurableSet (Set.subset_univ _)
        (u : Lp E p (μ.restrict Ω)) := by
  dsimp [d1p0ExtendByZeroₗᵢ]
  exact coe_d1p0ExtendByZeroSubₗᵢ le_top u

/-- Action of `d1p0ExtendByZeroₗᵢ` on test functions. -/
theorem d1p0ExtendByZeroₗᵢ_ofTestFunctionₗ (φ : 𝓓(Ω, ℝ)) :
    d1p0ExtendByZeroₗᵢ (TauCeti.D1p0.ofTestFunctionₗ μ Ω p φ) =
      TauCeti.D1p0.ofTestFunctionₗ μ ⊤ p (TestFunction.monoCLM ℝ φ) :=
  d1p0ExtendByZeroSubₗᵢ_ofTestFunctionₗ le_top φ

/-- Norm preservation for the whole-space zero-extension `d1p0ExtendByZeroₗᵢ`. -/
theorem norm_d1p0ExtendByZeroₗᵢ (u : TauCeti.D1p0 μ Ω p) :
    ‖d1p0ExtendByZeroₗᵢ u‖ = ‖u‖ :=
  d1p0ExtendByZeroₗᵢ.norm_map u

/-- Almost-everywhere indicator representation of the gradient of `d1p0ExtendByZeroₗᵢ u`. -/
theorem coe_d1p0ExtendByZeroₗᵢ_ae (u : TauCeti.D1p0 μ Ω p) :
    (d1p0ExtendByZeroₗᵢ u : Lp E p (μ.restrict (⊤ : Opens E))) =ᵐ[μ]
      (Ω : Set E).indicator (u : Lp E p (μ.restrict Ω)) := by
  have h := TauCeti.coeFn_extendByZeroLpₗᵢ ℝ (μ := μ) Ω.isOpen.nullMeasurableSet
    (Set.subset_univ (Ω : Set E)) (u : Lp E p (μ.restrict Ω))
  rw [coe_d1p0ExtendByZeroₗᵢ]
  simpa only [Opens.coe_top, Measure.restrict_univ] using h

end WithFiniteOnCompacts

section WithHaar

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω Ω' : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Intertwining of the Sobolev embedding with subdomain zero-extension `d1p0ExtendByZeroSubₗᵢ`. -/
@[simp]
theorem sobolevEmbeddingL_d1p0ExtendByZeroSubₗᵢ {pstar : ℝ≥0∞}
    (hpstar : pstar ≠ ⊤) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    (hsub : Ω ≤ Ω') (u : TauCeti.D1p0 μ Ω p) :
    let _ := Fact.mk (TauCeti.one_le_of_inv_add_eq_inv hexp)
    TauCeti.D1p0.sobolevEmbeddingL hexp (d1p0ExtendByZeroSubₗᵢ hsub u) =
      TauCeti.extendByZeroLpₗᵢ ℝ μ Ω.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr hsub)
        (TauCeti.D1p0.sobolevEmbeddingL hexp u) := by
  let _ := Fact.mk (TauCeti.one_le_of_inv_add_eq_inv hexp)
  have hcont1 : Continuous fun v : TauCeti.D1p0 μ Ω p ↦
      TauCeti.D1p0.sobolevEmbeddingL hexp (d1p0ExtendByZeroSubₗᵢ hsub v) :=
    (TauCeti.D1p0.sobolevEmbeddingL hexp).continuous.comp
      (d1p0ExtendByZeroSubₗᵢ hsub).continuous
  have hcont2 : Continuous fun v : TauCeti.D1p0 μ Ω p ↦
      TauCeti.extendByZeroLpₗᵢ ℝ μ Ω.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr hsub)
        (TauCeti.D1p0.sobolevEmbeddingL hexp v) :=
    (TauCeti.extendByZeroLpₗᵢ ℝ μ _ _).continuous.comp
      (TauCeti.D1p0.sobolevEmbeddingL hexp).continuous
  refine (TauCeti.D1p0.denseRange_ofTestFunctionₗ (mu := μ) (Omega := Ω) (p := p)).induction_on
    u (isClosed_eq hcont1 hcont2) fun φ ↦ ?_
  rw [d1p0ExtendByZeroSubₗᵢ_ofTestFunctionₗ,
    TauCeti.D1p0.sobolevEmbeddingL_ofTestFunctionₗ hpstar hexp,
    TauCeti.D1p0.sobolevEmbeddingL_ofTestFunctionₗ hpstar hexp]
  refine (TauCeti.extendByZeroLpₗᵢ_eq_of_ae_eq ℝ Ω.isOpen.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr hsub) ((subset_tsupport _).trans φ.tsupport_subset)
    (TauCeti.testFunctionLp_apply_ae (mu := μ) pstar φ) ?_).symm
  filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := μ) (Omega := Ω') pstar
    (TestFunction.monoCLM ℝ φ)] with x hx
  rw [hx, coe_monoCLM hsub φ]

/-- Intertwining of the Sobolev embedding with whole-space zero-extension `d1p0ExtendByZeroₗᵢ`. -/
theorem sobolevEmbeddingL_d1p0ExtendByZeroₗᵢ {pstar : ℝ≥0∞}
    (hpstar : pstar ≠ ⊤) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    (u : TauCeti.D1p0 μ Ω p) :
    let _ := Fact.mk (TauCeti.one_le_of_inv_add_eq_inv hexp)
    TauCeti.D1p0.sobolevEmbeddingL hexp (d1p0ExtendByZeroₗᵢ u) =
      TauCeti.extendByZeroLpₗᵢ ℝ μ Ω.isOpen.nullMeasurableSet (Set.subset_univ _)
        (TauCeti.D1p0.sobolevEmbeddingL hexp u) :=
  sobolevEmbeddingL_d1p0ExtendByZeroSubₗᵢ hpstar hexp le_top u

/-- Almost-everywhere indicator formula for the Sobolev embedding of `d1p0ExtendByZeroₗᵢ u`. -/
theorem sobolevEmbeddingL_d1p0ExtendByZeroₗᵢ_ae {pstar : ℝ≥0∞}
    (hpstar : pstar ≠ ⊤) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    (u : TauCeti.D1p0 μ Ω p) :
    (TauCeti.D1p0.sobolevEmbeddingL hexp (d1p0ExtendByZeroₗᵢ u) : E → ℝ) =ᵐ[μ]
      (Ω : Set E).indicator (TauCeti.D1p0.sobolevEmbeddingL hexp u) := by
  let _ := Fact.mk (TauCeti.one_le_of_inv_add_eq_inv hexp)
  rw [sobolevEmbeddingL_d1p0ExtendByZeroₗᵢ hpstar hexp u]
  have h := TauCeti.coeFn_extendByZeroLpₗᵢ ℝ (μ := μ) Ω.isOpen.nullMeasurableSet
    (Set.subset_univ (Ω : Set E)) (TauCeti.D1p0.sobolevEmbeddingL hexp u)
  simpa only [Opens.coe_top, Measure.restrict_univ] using h

/-- Almost-everywhere vanishing outside `Ω` for the Sobolev embedding of `d1p0ExtendByZeroₗᵢ u`. -/
theorem sobolevEmbeddingL_d1p0ExtendByZeroₗᵢ_ae_zero_compl {pstar : ℝ≥0∞}
    (hpstar : pstar ≠ ⊤) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    (u : TauCeti.D1p0 μ Ω p) :
    ∀ᵐ x ∂μ, x ∉ (Ω : Set E) →
      (TauCeti.D1p0.sobolevEmbeddingL hexp (d1p0ExtendByZeroₗᵢ u) : E → ℝ) x = 0 := by
  filter_upwards [sobolevEmbeddingL_d1p0ExtendByZeroₗᵢ_ae hpstar hexp u] with x hx hxΩ
  rw [hx, indicator_of_notMem hxΩ]

end WithHaar

end ExtendByZero

/-! ### 2. Exponent algebra and localized cutoff Sobolev inequality -/

section CutoffSobolev

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E}

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Algebraic exponent consequences of `pstar⁻¹ + (finrank ℝ E)⁻¹ = p⁻¹` for `1 ≤ p` and
`pstar ≠ ⊤`. -/
theorem sobolev_exp_props {p pstar : ℝ≥0∞} [Fact (1 ≤ p)] (hpstar : pstar ≠ ⊤)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) :
    p ≠ 0 ∧ p ≠ ⊤ ∧ pstar ≠ 0 ∧ p < pstar ∧ 2 ≤ finrank ℝ E ∧
      1 ≤ p.toReal ∧ p.toReal < pstar.toReal ∧
      (pstar.toReal)⁻¹ + (finrank ℝ E : ℝ)⁻¹ = (p.toReal)⁻¹ := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hp_top : p ≠ ⊤ := TauCeti.ne_top_of_inv_add_inv_eq_inv hexp
  have hn_two : 2 ≤ finrank ℝ E := TauCeti.two_le_of_inv_add_inv_eq_inv hpstar hexp
  have hp_inv_lt_top : p⁻¹ < ⊤ := ENNReal.inv_lt_top.mpr (zero_lt_one.trans_le hp1)
  have hpstar_inv_lt_top : pstar⁻¹ < ⊤ := lt_of_le_of_lt (hexp ▸ le_self_add) hp_inv_lt_top
  have hpstar0 : pstar ≠ 0 := by rwa [ENNReal.inv_lt_top, pos_iff_ne_zero] at hpstar_inv_lt_top
  have hn_inv_pos : 0 < (finrank ℝ E : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  have hpstar_inv_lt : pstar⁻¹ < p⁻¹ := by
    rw [← hexp]
    exact ENNReal.lt_add_right hpstar_inv_lt_top.ne hn_inv_pos.ne'
  have hp_lt_pstar : p < pstar := ENNReal.inv_lt_inv.mp hpstar_inv_lt
  have hp_real : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp1
  have hp_lt_pstar_real : p.toReal < pstar.toReal :=
    ENNReal.toReal_strict_mono hpstar hp_lt_pstar
  have hexp_real : (pstar.toReal)⁻¹ + (finrank ℝ E : ℝ)⁻¹ = (p.toReal)⁻¹ :=
    TauCeti.toReal_inv_add_inv_eq_inv hp0 hexp
  exact ⟨hp0, hp_top, hpstar0, hp_lt_pstar, hn_two, hp_real, hp_lt_pstar_real, hexp_real⟩

private lemma eLpNorm_smul_gradient_restrict_le {p : ℝ≥0∞} {f : E → ℝ} {φ : E → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hfK : AEStronglyMeasurable f (μ.restrict (tsupport φ)))
    {M : ℝ} (hM0 : 0 ≤ M) (hgM : ∀ x, ‖∇ φ x‖ ≤ M) :
    eLpNorm (fun x ↦ f x • ∇ φ x) p (μ.restrict (tsupport φ)) ≤
      ENNReal.ofReal M * eLpNorm f p (μ.restrict (tsupport φ)) := by
  have haesm : AEStronglyMeasurable (fun x ↦ f x • ∇ φ x) (μ.restrict (tsupport φ)) :=
    hfK.smul (hφ.continuous_gradient (by simp)).aestronglyMeasurable
  calc eLpNorm (fun x ↦ f x • ∇ φ x) p (μ.restrict (tsupport φ))
      ≤ eLpNorm (M • fun x ↦ ‖f x‖) p (μ.restrict (tsupport φ)) :=
        eLpNorm_mono_ae haesm (Eventually.of_forall fun x ↦ by
          rw [norm_smul, Pi.smul_apply, smul_eq_mul,
            Real.norm_of_nonneg (mul_nonneg hM0 (norm_nonneg _)), mul_comm]
          exact mul_le_mul_of_nonneg_right (hgM x) (norm_nonneg _))
    _ = ENNReal.ofReal M * eLpNorm f p (μ.restrict (tsupport φ)) := by
        rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hM0]
        exact congrArg _ (eLpNorm_norm f hfK)

/-- Multiplying an `L^{p⋆}` function by the gradient of a smooth compactly supported cutoff
belongs to `L^p` whenever `p ≤ p⋆`. -/
theorem memLp_smul_gradient_of_hasCompactSupport [IsFiniteMeasureOnCompacts μ]
    {p pstar : ℝ≥0∞} (hp_le : p ≤ pstar) {f : E → ℝ} (hf : MemLp f pstar μ)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ_cpt : HasCompactSupport φ) :
    MemLp (fun x ↦ f x • ∇ φ x) p μ := by
  obtain ⟨M, hM0, -, hgM⟩ := (hφ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hφ_cpt
  set K : Set E := tsupport φ
  have hK_meas : MeasurableSet K := (isClosed_tsupport φ).measurableSet
  have hK_cpt : IsCompact K := hφ_cpt
  have : IsFiniteMeasure (μ.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK_cpt.measure_lt_top⟩
  have hfK : MemLp f p (μ.restrict K) :=
    (hf.mono_measure Measure.restrict_le_self).mono_exponent hp_le
  rw [memLp_iff]
  have h1 : eLpNorm (fun x ↦ f x • ∇ φ x) p μ =
      eLpNorm (K.indicator fun x ↦ f x • ∇ φ x) p μ := by
    refine eLpNorm_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ K
    · simp [hx]
    · have h0 : ∇ φ x = 0 := by rw [_root_.gradient, fderiv_of_notMem_tsupport ℝ hx, map_zero]
      simp [hx, h0]
  rw [h1, eLpNorm_indicator_eq_eLpNorm_restrict hK_meas.nullMeasurableSet]
  exact (eLpNorm_smul_gradient_restrict_le hφ hfK.aestronglyMeasurable hM0 hgM).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfK.eLpNorm_lt_top)

/-- **Smooth compactly supported cutoff multiplication in `D^{1,p}_0(E)`**:
if `φ : E → ℝ` is smooth with compact support and `u ∈ D^{1,p}_0(E)`, then `φ * u` is
represented by an element `v ∈ D^{1,p}_0(E)` with gradient `φ • ∇u + u • ∇φ`. -/
theorem d1p0_exists_contDiff_mul_of_hasCompactSupport [μ.IsAddHaarMeasure]
    {p pstar : ℝ≥0∞} [Fact (1 ≤ p)] (hpstar : pstar ≠ ⊤)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ_cpt : HasCompactSupport φ)
    (u : TauCeti.D1p0 μ ⊤ p) :
    ∃ v : TauCeti.D1p0 μ ⊤ p,
      (TauCeti.D1p0.sobolevEmbeddingL hexp v : E → ℝ) =ᵐ[μ]
        (fun x ↦ φ x * TauCeti.D1p0.sobolevEmbeddingL hexp u x) ∧
      (v : Lp E p (μ.restrict (⊤ : Opens E))) =ᵐ[μ]
        (fun x ↦ φ x • (u : Lp E p (μ.restrict (⊤ : Opens E))) x +
          TauCeti.D1p0.sobolevEmbeddingL hexp u x • ∇ φ x) := by
  let _ := Fact.mk (TauCeti.one_le_of_inv_add_eq_inv hexp)
  obtain ⟨-, -, -, hp_lt_pstar, -, hp_real, hp_lt_pstar_real, -⟩ :=
    sobolev_exp_props (E := E) hpstar hexp
  obtain ⟨M, hM0, hφM, hgM⟩ := (hφ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hφ_cpt
  set K : Set E := tsupport φ
  have hK_cpt : IsCompact K := hφ_cpt
  have hK_meas : MeasurableSet K := (isClosed_tsupport φ).measurableSet
  have hK_fin : μ K ≠ ⊤ := hK_cpt.measure_lt_top.ne
  have happrox : ∀ k : ℕ, ∃ ψ : 𝓓((⊤ : Opens E), ℝ),
      ‖TauCeti.D1p0.ofTestFunctionₗ μ ⊤ p ψ - u‖ < (1 : ℝ) / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨ψ, hdist⟩ := Metric.denseRange_iff.mp
      (TauCeti.D1p0.denseRange_ofTestFunctionₗ (mu := μ) (Omega := ⊤) (p := p))
      u (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨ψ, by rwa [dist_comm, dist_eq_norm] at hdist⟩
  choose ψ hψ_dist using happrox
  have hψ_tend : Tendsto (fun k ↦ TauCeti.D1p0.ofTestFunctionₗ μ ⊤ p (ψ k)) atTop (𝓝 u) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    exact eventually_atTop.mpr ⟨N, fun k hk ↦ by
      rw [dist_eq_norm]
      exact (hψ_dist k).trans_le ((one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hk 1)).trans hN.le)⟩
  let Φ : ℕ → 𝓓((⊤ : Opens E), ℝ) := fun k ↦
    ⟨φ * (ψ k : E → ℝ), hφ.mul (ψ k).contDiff, (ψ k).hasCompactSupport.mul_left, by simp⟩
  have hΦ (k : ℕ) : (Φ k : E → ℝ) = fun x ↦ φ x * (ψ k : E → ℝ) x := rfl
  set f : E → ℝ := ⇑(TauCeti.D1p0.sobolevEmbeddingL hexp u)
  set g : E → E := ⇑(u : Lp E p (μ.restrict (⊤ : Opens E)))
  have hf_mem : MemLp f pstar (μ.restrict (⊤ : Opens E)) := Lp.memLp _
  have hg_mem : MemLp g p (μ.restrict (⊤ : Opens E)) := Lp.memLp _
  have hφf_mem : MemLp (fun x ↦ φ x * f x) pstar (μ.restrict (⊤ : Opens E)) :=
    (hf_mem.norm.const_mul M).mono'
      (hφ.continuous.aestronglyMeasurable.mul hf_mem.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        simp only [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hφM x) (abs_nonneg _))
  have hφg_mem : MemLp (fun x ↦ φ x • g x) p (μ.restrict (⊤ : Opens E)) :=
    (hg_mem.norm.const_mul M).mono'
      (hφ.continuous.aestronglyMeasurable.smul hg_mem.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hφM x) (norm_nonneg _))
  have hgradφ_zero : ∀ x, x ∉ K → ∇ φ x = 0 := fun x hx ↦ by
    rw [_root_.gradient, fderiv_of_notMem_tsupport ℝ hx, map_zero]
  have hfgφ_mem : MemLp (fun x ↦ f x • ∇ φ x) p (μ.restrict (⊤ : Opens E)) := by
    have hf_μ : MemLp f pstar μ := by
      have h := hf_mem; rwa [Opens.coe_top, Measure.restrict_univ] at h
    have h := memLp_smul_gradient_of_hasCompactSupport hp_lt_pstar.le hf_μ hφ hφ_cpt
    rwa [Opens.coe_top, Measure.restrict_univ]
  have hψ_emb_tend :
      Tendsto (fun k ↦ TauCeti.D1p0.sobolevEmbeddingL hexp
        (TauCeti.D1p0.ofTestFunctionₗ μ ⊤ p (ψ k)))
        atTop (𝓝 (TauCeti.D1p0.sobolevEmbeddingL hexp u)) :=
    ((TauCeti.D1p0.sobolevEmbeddingL hexp).continuous.tendsto u).comp hψ_tend
  have hψ_pstar : Tendsto (fun k ↦ eLpNorm ((ψ k : E → ℝ) - f) pstar
      (μ.restrict (⊤ : Opens E))) atTop (𝓝 0) := by
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hψ_emb_tend
    refine h.congr fun k ↦ eLpNorm_congr_ae ?_
    rw [TauCeti.D1p0.sobolevEmbeddingL_ofTestFunctionₗ hpstar hexp]
    filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := μ) pstar (ψ k)] with x hx
    simp [f, hx]
  have hΦ_fun : Tendsto (fun k ↦ eLpNorm ((Φ k : E → ℝ) - fun x ↦ φ x * f x)
      pstar (μ.restrict (⊤ : Opens E))) atTop (𝓝 0) := by
    have hmul : Tendsto (fun k ↦ ENNReal.ofReal M * eLpNorm ((ψ k : E → ℝ) - f) pstar
        (μ.restrict (⊤ : Opens E))) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hψ_pstar (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul (fun _ ↦ zero_le)
      fun k ↦ ?_
    have haesm_k : AEStronglyMeasurable ((Φ k : E → ℝ) - fun x ↦ φ x * f x)
        (μ.restrict (⊤ : Opens E)) :=
      (Φ k).contDiff.continuous.aestronglyMeasurable.sub hφf_mem.aestronglyMeasurable
    calc eLpNorm ((Φ k : E → ℝ) - fun x ↦ φ x * f x) pstar (μ.restrict (⊤ : Opens E))
        ≤ eLpNorm (M • ((ψ k : E → ℝ) - f)) pstar (μ.restrict (⊤ : Opens E)) :=
          eLpNorm_mono_ae haesm_k (Eventually.of_forall fun x ↦ by
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hΦ k, ← mul_sub,
              Real.norm_eq_abs, abs_mul, abs_of_nonneg hM0]
            exact mul_le_mul_of_nonneg_right (hφM x) (abs_nonneg _))
      _ = ENNReal.ofReal M * eLpNorm ((ψ k : E → ℝ) - f) pstar (μ.restrict (⊤ : Opens E)) := by
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hM0]
  have hψ_grad : Tendsto (fun k ↦ eLpNorm (∇ (ψ k : E → ℝ) - g) p
      (μ.restrict (⊤ : Opens E))) atTop (𝓝 0) := by
    have hsub : Tendsto (fun k ↦ (TauCeti.D1p0.ofTestFunctionₗ μ ⊤ p (ψ k) :
        Lp E p (μ.restrict (⊤ : Opens E)))) atTop (𝓝 (u : Lp E p (μ.restrict (⊤ : Opens E)))) :=
      (continuous_subtype_val.tendsto u).comp hψ_tend
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hsub
    refine h.congr fun k ↦ eLpNorm_congr_ae ?_
    rw [TauCeti.D1p0.coe_ofTestFunctionₗ]
    filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := μ) p (ψ k)] with x hx
    simp [g, hx]
  have hgradΦ_eq (k : ℕ) (x : E) :
      ∇ (Φ k : E → ℝ) x = φ x • ∇ (ψ k : E → ℝ) x + (ψ k : E → ℝ) x • ∇ φ x := by
    rw [hΦ k]
    have hd1 : DifferentiableAt ℝ φ x := (hφ.differentiable (by simp)) x
    have hd2 : DifferentiableAt ℝ (ψ k : E → ℝ) x :=
      ((ψ k).contDiff.differentiable (by simp)) x
    have hprod : HasFDerivAt (fun y ↦ φ y * (ψ k : E → ℝ) y)
        (toDual ℝ E (φ x • ∇ (ψ k : E → ℝ) x + (ψ k : E → ℝ) x • ∇ φ x)) x := by
      have h0 := hd1.hasGradientAt.hasFDerivAt.mul hd2.hasGradientAt.hasFDerivAt
      convert h0 using 1
      ext w
      simp [map_add, map_smul, smul_eq_mul]
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hprod.hasGradientAt.gradient
  have hterm1 : Tendsto (fun k ↦ eLpNorm (fun x ↦ φ x • (∇ (ψ k : E → ℝ) x - g x))
      p (μ.restrict (⊤ : Opens E))) atTop (𝓝 0) := by
    have hmul : Tendsto (fun k ↦ ENNReal.ofReal M * eLpNorm (∇ (ψ k : E → ℝ) - g) p
        (μ.restrict (⊤ : Opens E))) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hψ_grad (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul (fun _ ↦ zero_le)
      fun k ↦ ?_
    have haesm1 : AEStronglyMeasurable (fun x ↦ φ x • (∇ (ψ k : E → ℝ) x - g x))
        (μ.restrict (⊤ : Opens E)) :=
      hφ.continuous.aestronglyMeasurable.smul
        (((ψ k).contDiff.continuous_gradient (by simp)).aestronglyMeasurable.sub
          hg_mem.aestronglyMeasurable)
    calc eLpNorm (fun x ↦ φ x • (∇ (ψ k : E → ℝ) x - g x)) p (μ.restrict (⊤ : Opens E))
        ≤ eLpNorm (M • (∇ (ψ k : E → ℝ) - g)) p (μ.restrict (⊤ : Opens E)) :=
          eLpNorm_mono_ae haesm1 (Eventually.of_forall fun x ↦ by
            simp only [Pi.smul_apply, Pi.sub_apply, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg hM0]
            exact mul_le_mul_of_nonneg_right (hφM x) (norm_nonneg _))
      _ = ENNReal.ofReal M * eLpNorm (∇ (ψ k : E → ℝ) - g) p (μ.restrict (⊤ : Opens E)) := by
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hM0]
  have hterm2 : Tendsto (fun k ↦ eLpNorm (fun x ↦ ((ψ k : E → ℝ) x - f x) • ∇ φ x)
      p (μ.restrict (⊤ : Opens E))) atTop (𝓝 0) := by
    set C_K : ℝ≥0∞ := ENNReal.ofReal M * (μ K) ^ (1 / p.toReal - 1 / pstar.toReal)
    have hCK_top : C_K ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le
          (zero_lt_one.trans_le hp_real) hp_lt_pstar_real.le)) hK_fin)
    have hmul : Tendsto (fun k ↦ C_K * eLpNorm ((ψ k : E → ℝ) - f) pstar
        (μ.restrict (⊤ : Opens E))) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hψ_pstar (Or.inr hCK_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul (fun _ ↦ zero_le)
      fun k ↦ ?_
    rw [Opens.coe_top, Measure.restrict_univ]
    have h1 : eLpNorm (fun x ↦ ((ψ k : E → ℝ) x - f x) • ∇ φ x) p μ =
        eLpNorm (K.indicator (fun x ↦ ((ψ k : E → ℝ) x - f x) • ∇ φ x)) p μ := by
      refine eLpNorm_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ K
      · simp [hx]
      · simp [hx, hgradφ_zero x hx]
    rw [h1, eLpNorm_indicator_eq_eLpNorm_restrict hK_meas.nullMeasurableSet]
    have haesm_diff : AEStronglyMeasurable ((ψ k : E → ℝ) - f) (μ.restrict K) :=
      ((ψ k).contDiff.continuous.aestronglyMeasurable.sub
        hf_mem.aestronglyMeasurable).mono_measure
        (by rw [Opens.coe_top, Measure.restrict_univ]; exact Measure.restrict_le_self)
    calc eLpNorm (fun x ↦ ((ψ k : E → ℝ) x - f x) • ∇ φ x) p (μ.restrict K)
        ≤ ENNReal.ofReal M * eLpNorm ((ψ k : E → ℝ) - f) p (μ.restrict K) :=
          eLpNorm_smul_gradient_restrict_le hφ haesm_diff hM0 hgM
      _ ≤ ENNReal.ofReal M * (eLpNorm ((ψ k : E → ℝ) - f) pstar (μ.restrict K) *
            (μ.restrict K univ) ^ (1 / p.toReal - 1 / pstar.toReal)) := by
          gcongr
          exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp_lt_pstar.le haesm_diff
      _ ≤ C_K * eLpNorm ((ψ k : E → ℝ) - f) pstar μ := by
          rw [Measure.restrict_apply_univ]
          dsimp only [C_K]
          rw [mul_left_comm, mul_comm (eLpNorm _ _ (μ.restrict K))]
          gcongr
          exact Measure.restrict_le_self
  have hΦ_grad : Tendsto (fun k ↦ eLpNorm (∇ (Φ k : E → ℝ) - fun x ↦ φ x • g x + f x • ∇ φ x)
      p (μ.restrict (⊤ : Opens E))) atTop (𝓝 0) := by
    have hsum : Tendsto (fun k ↦
        eLpNorm (fun x ↦ φ x • (∇ (ψ k : E → ℝ) x - g x)) p (μ.restrict (⊤ : Opens E)) +
        eLpNorm (fun x ↦ ((ψ k : E → ℝ) x - f x) • ∇ φ x) p (μ.restrict (⊤ : Opens E)))
        atTop (𝓝 0) := by
      simpa using hterm1.add hterm2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
      fun k ↦ ?_
    have hsplit : (∇ (Φ k : E → ℝ) - fun x ↦ φ x • g x + f x • ∇ φ x) =
        (fun x ↦ φ x • (∇ (ψ k : E → ℝ) x - g x)) +
        (fun x ↦ ((ψ k : E → ℝ) x - f x) • ∇ φ x) := by
      funext x
      simp only [Pi.sub_apply, Pi.add_apply, hgradΦ_eq k x, smul_sub, sub_smul]
      abel
    rw [hsplit]
    exact eLpNorm_add_le Fact.out
  obtain ⟨v, hv_val, hv_grad⟩ := TauCeti.D1p0.exists_sobolevEmbeddingL_ae_eq_of_tendsto
    hpstar hexp hφf_mem (hφg_mem.add hfgφ_mem) Φ hΦ_fun hΦ_grad
  refine ⟨v, ?_, ?_⟩
  · simpa only [Opens.coe_top, Measure.restrict_univ] using hv_val
  · have hv_grad' : (v : Lp E p (μ.restrict (⊤ : Opens E))) =ᵐ[μ.restrict (⊤ : Opens E)]
        fun x ↦ φ x • g x + f x • ∇ φ x :=
      hv_grad.mono fun x hx ↦ by simpa only [Pi.add_apply] using hx
    exact hv_grad'.filter_mono (ae_mono (le_of_eq (by rw [Opens.coe_top, Measure.restrict_univ])))

/-- **Localized cutoff Sobolev estimate (`eLpNorm` form)**: for any smooth compactly supported
cutoff `φ : E → ℝ` and `u ∈ D^{1,p}_0(E)`, if `‖sobolevEmbeddingL hexp u'‖ ≤ C * ‖u'‖` for all
`u' ∈ D^{1,p}_0(E)`, then `‖φ u‖_{p*} ≤ C (‖φ ∇u‖_p + ‖u ∇φ‖_p)`. -/
theorem d1p0_cutoff_sobolev_eLpNorm_le [μ.IsAddHaarMeasure]
    {p pstar : ℝ≥0∞} [Fact (1 ≤ p)] (hpstar : pstar ≠ ⊤)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    {C : ℝ} (hC : 0 ≤ C)
    (hSob : ∀ u' : TauCeti.D1p0 μ ⊤ p, ‖TauCeti.D1p0.sobolevEmbeddingL hexp u'‖ ≤ C * ‖u'‖)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ_cpt : HasCompactSupport φ)
    (u : TauCeti.D1p0 μ ⊤ p) :
    (eLpNorm (fun x ↦ φ x * (TauCeti.D1p0.sobolevEmbeddingL hexp u : E → ℝ) x) pstar μ).toReal ≤
      C * ((eLpNorm (fun x ↦ φ x • (u : Lp E p (μ.restrict (⊤ : Opens E))) x) p μ).toReal +
        (eLpNorm (fun x ↦
          (TauCeti.D1p0.sobolevEmbeddingL hexp u : E → ℝ) x • ∇ φ x) p μ).toReal) := by
  let _ := Fact.mk (TauCeti.one_le_of_inv_add_eq_inv hexp)
  obtain ⟨-, -, -, hp_lt_pstar, -, -, -, -⟩ := sobolev_exp_props (E := E) hpstar hexp
  obtain ⟨M, -, hφM, -⟩ := (hφ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hφ_cpt
  obtain ⟨w, hw_val, hw_grad⟩ :=
    d1p0_exists_contDiff_mul_of_hasCompactSupport hpstar hexp hφ hφ_cpt u
  let f : E → ℝ := ⇑(TauCeti.D1p0.sobolevEmbeddingL hexp u)
  let g : E → E := ⇑(u : Lp E p (μ.restrict (⊤ : Opens E)))
  let g₁ : E → E := fun x ↦ φ x • g x
  let g₂ : E → E := fun x ↦ f x • ∇ φ x
  have hLHS : ‖TauCeti.D1p0.sobolevEmbeddingL hexp w‖ =
      (eLpNorm (fun x ↦ φ x * f x) pstar μ).toReal := by
    rw [Lp.norm_def]
    have hw_val' : (TauCeti.D1p0.sobolevEmbeddingL hexp w : E → ℝ) =ᵐ[μ.restrict (⊤ : Opens E)]
        fun x ↦ φ x * f x :=
      hw_val.filter_mono (ae_mono Measure.restrict_le_self)
    change (eLpNorm (TauCeti.D1p0.sobolevEmbeddingL hexp w : E → ℝ) pstar
      (μ.restrict (⊤ : Opens E))).toReal = _
    rw [eLpNorm_congr_ae hw_val', Opens.coe_top, Measure.restrict_univ]
  have hg₁_mem : MemLp g₁ p μ := by
    have hm : MemLp g p μ := by
      have h : MemLp g p (μ.restrict (⊤ : Opens E)) := Lp.memLp _
      rwa [Opens.coe_top, Measure.restrict_univ] at h
    exact (hm.norm.const_mul M).mono'
      (hφ.continuous.aestronglyMeasurable.smul hm.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hφM x) (norm_nonneg _))
  have hg₂_mem : MemLp g₂ p μ := by
    have hf_μ : MemLp f pstar μ := by
      have h : MemLp f pstar (μ.restrict (⊤ : Opens E)) := Lp.memLp _
      rwa [Opens.coe_top, Measure.restrict_univ] at h
    exact memLp_smul_gradient_of_hasCompactSupport hp_lt_pstar.le hf_μ hφ hφ_cpt
  have hRHS : ‖w‖ ≤ (eLpNorm g₁ p μ).toReal + (eLpNorm g₂ p μ).toReal := by
    rw [← Submodule.norm_coe, Lp.norm_def]
    have hw_grad' : (w : Lp E p (μ.restrict (⊤ : Opens E))) =ᵐ[μ.restrict (⊤ : Opens E)]
        fun x ↦ φ x • g x + f x • ∇ φ x :=
      hw_grad.filter_mono (ae_mono Measure.restrict_le_self)
    change (eLpNorm (w : Lp E p (μ.restrict (⊤ : Opens E))) p
      (μ.restrict (⊤ : Opens E))).toReal ≤ _
    rw [eLpNorm_congr_ae hw_grad', Opens.coe_top, Measure.restrict_univ]
    have htri := eLpNorm_add_le (f := g₁) (g := g₂) (μ := μ) (Fact.out : 1 ≤ p)
    have htoReal := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hg₁_mem.eLpNorm_ne_top, hg₂_mem.eLpNorm_ne_top⟩) htri
    rwa [ENNReal.toReal_add hg₁_mem.eLpNorm_ne_top hg₂_mem.eLpNorm_ne_top] at htoReal
  rw [← hLHS]
  exact (hSob w).trans (mul_le_mul_of_nonneg_left hRHS hC)

/-- **Localized cutoff Sobolev estimate (integral form)**: for any smooth compactly supported
cutoff `φ : E → ℝ` and `u ∈ D^{1,p}_0(E)`,
`(∫ |φ|^{p*} |u|^{p*})^{1/p*} ≤ C ((∫ |φ|^p ‖∇u‖^p)^{1/p} + ‖u ∇φ‖_p)`. -/
theorem d1p0_cutoff_sobolev_integral_le [μ.IsAddHaarMeasure]
    {p pstar : ℝ≥0∞} [Fact (1 ≤ p)] (hpstar : pstar ≠ ⊤)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    {C : ℝ} (hC : 0 ≤ C)
    (hSob : ∀ u' : TauCeti.D1p0 μ ⊤ p, ‖TauCeti.D1p0.sobolevEmbeddingL hexp u'‖ ≤ C * ‖u'‖)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ_cpt : HasCompactSupport φ)
    (u : TauCeti.D1p0 μ ⊤ p) :
    (∫ x, |φ x| ^ pstar.toReal *
      |(TauCeti.D1p0.sobolevEmbeddingL hexp u : E → ℝ) x| ^ pstar.toReal ∂μ) ^ (1 / pstar.toReal) ≤
      C * ((∫ x, |φ x| ^ p.toReal *
          ‖(u : Lp E p (μ.restrict (⊤ : Opens E))) x‖ ^ p.toReal ∂μ) ^ (1 / p.toReal) +
        (eLpNorm (fun x ↦
          (TauCeti.D1p0.sobolevEmbeddingL hexp u : E → ℝ) x • ∇ φ x) p μ).toReal) := by
  let _ := Fact.mk (TauCeti.one_le_of_inv_add_eq_inv hexp)
  obtain ⟨hp0, hp_top, hpstar0, -, -, hp_real, hp_lt_pstar_real, -⟩ :=
    sobolev_exp_props (E := E) hpstar hexp
  have hp₀_pos : 0 < p.toReal := zero_lt_one.trans_le hp_real
  have hq₀_pos : 0 < pstar.toReal := hp₀_pos.trans hp_lt_pstar_real
  obtain ⟨M, -, hφM, -⟩ := (hφ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hφ_cpt
  let f : E → ℝ := ⇑(TauCeti.D1p0.sobolevEmbeddingL hexp u)
  let g : E → E := ⇑(u : Lp E p (μ.restrict (⊤ : Opens E)))
  have hf_mem : MemLp (fun x ↦ φ x * f x) pstar μ := by
    have hm : MemLp f pstar μ := by
      have h : MemLp f pstar (μ.restrict (⊤ : Opens E)) := Lp.memLp _
      rwa [Opens.coe_top, Measure.restrict_univ] at h
    exact (hm.norm.const_mul M).mono'
      (hφ.continuous.aestronglyMeasurable.mul hm.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        simp only [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hφM x) (abs_nonneg _))
  have hg_mem : MemLp (fun x ↦ φ x • g x) p μ := by
    have hm : MemLp g p μ := by
      have h : MemLp g p (μ.restrict (⊤ : Opens E)) := Lp.memLp _
      rwa [Opens.coe_top, Measure.restrict_univ] at h
    exact (hm.norm.const_mul M).mono'
      (hφ.continuous.aestronglyMeasurable.smul hm.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hφM x) (norm_nonneg _))
  have hLHS_eq : (eLpNorm (fun x ↦ φ x * f x) pstar μ).toReal =
      (∫ x, |φ x| ^ pstar.toReal * |f x| ^ pstar.toReal ∂μ) ^ (1 / pstar.toReal) := by
    rw [← Lp.norm_toLp _ hf_mem]
    have h1 := Lp.integral_norm_rpow_eq_norm_rpow hpstar0 hpstar (hf_mem.toLp _)
    have h2 : ∫ x, ‖(hf_mem.toLp _) x‖ ^ pstar.toReal ∂μ =
        ∫ x, |φ x| ^ pstar.toReal * |f x| ^ pstar.toReal ∂μ :=
      integral_congr_ae (hf_mem.coeFn_toLp.mono fun x hx ↦ by
        dsimp only
        rw [hx, Real.norm_eq_abs, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)])
    have h3 : (‖hf_mem.toLp _‖ ^ pstar.toReal) ^ (1 / pstar.toReal) =
        (∫ x, |φ x| ^ pstar.toReal * |f x| ^ pstar.toReal ∂μ) ^ (1 / pstar.toReal) :=
      congrArg (· ^ (1 / pstar.toReal)) (h1.symm.trans h2)
    rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq₀_pos.ne', Real.rpow_one] at h3
  have hRHS_eq : (eLpNorm (fun x ↦ φ x • g x) p μ).toReal =
      (∫ x, |φ x| ^ p.toReal * ‖g x‖ ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
    rw [← Lp.norm_toLp _ hg_mem]
    have h1 := Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (hg_mem.toLp _)
    have h2 : ∫ x, ‖(hg_mem.toLp _) x‖ ^ p.toReal ∂μ =
        ∫ x, |φ x| ^ p.toReal * ‖g x‖ ^ p.toReal ∂μ :=
      integral_congr_ae (hg_mem.coeFn_toLp.mono fun x hx ↦ by
        dsimp only
        rw [hx, norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg _) (norm_nonneg _)])
    have h3 : (‖hg_mem.toLp _‖ ^ p.toReal) ^ (1 / p.toReal) =
        (∫ x, |φ x| ^ p.toReal * ‖g x‖ ^ p.toReal ∂μ) ^ (1 / p.toReal) :=
      congrArg (· ^ (1 / p.toReal)) (h1.symm.trans h2)
    rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp₀_pos.ne', Real.rpow_one] at h3
  rw [← hLHS_eq, ← hRHS_eq]
  exact d1p0_cutoff_sobolev_eLpNorm_le hpstar hexp hC hSob hφ hφ_cpt u

/-- Localized cutoff Sobolev estimate with Mathlib's Gagliardo–Nirenberg–Sobolev constant. -/
theorem d1p0_cutoff_sobolev_eLpNorm_le_default [μ.IsAddHaarMeasure]
    {p pstar : ℝ≥0∞} [Fact (1 ≤ p)] (hpstar : pstar ≠ ⊤)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ_cpt : HasCompactSupport φ)
    (u : TauCeti.D1p0 μ ⊤ p) :
    (eLpNorm (fun x ↦ φ x * (TauCeti.D1p0.sobolevEmbeddingL hexp u : E → ℝ) x) pstar μ).toReal ≤
      SNormLESNormFDerivOfEqConst ℝ μ p.toReal *
        ((eLpNorm (fun x ↦ φ x • (u : Lp E p (μ.restrict (⊤ : Opens E))) x) p μ).toReal +
          (eLpNorm (fun x ↦
            (TauCeti.D1p0.sobolevEmbeddingL hexp u : E → ℝ) x • ∇ φ x) p μ).toReal) :=
  d1p0_cutoff_sobolev_eLpNorm_le hpstar hexp (by positivity)
    (TauCeti.D1p0.norm_sobolevEmbeddingL_le hpstar hexp) hφ hφ_cpt u

end CutoffSobolev

end Variational
