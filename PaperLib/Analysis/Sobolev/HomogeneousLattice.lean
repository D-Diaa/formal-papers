module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Sobolev.D1p0.Basic
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import PaperLib.Analysis.Sobolev.Compactness
import PaperLib.Analysis.Sobolev.Stampacchia.Lattice
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Sobolev.W1p.LevelSet
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Sobolev.W1p.Restriction

/-!
# Zero Extension, Isometric Actions, Lattice Calculus, and Local Compactness on `D^{1,p}_0`

This module develops core structural operations on the homogeneous Dirichlet Sobolev space
`TauCeti.D1p0 mu Omega p` (`D^{1,p}_0(Ω, μ)`), under standard Lean axioms:

1. **Zero-extension linear isometry** (`TauCeti.D1p0.extendByZeroₗᵢ`): embeds `D1p0 mu Omega₁ p`
   isometrically into `D1p0 mu Omega₂ p` for `Ω₁ ≤ Ω₂`, preserves the Dirichlet inner product at
   `p = 2`, and intertwines `TauCeti.D1p0.sobolevEmbeddingL` with zero extension.
2. **Linear-isometry action** (`TauCeti.D1p0.compLinearIsometryEquiv`): acts isometrically and
   covariantly on `D1p0 mu Omega p` via `u ↦ u ∘ Q⁻¹` for `Q`-invariant `Ω`.
3. **Hilbert-lattice truncation on `D^{1,2}_0(Ω, μ)`** (`TauCeti.D1p0.posPart`,
   `TauCeti.D1p0.negPart`, `TauCeti.D1p0.abs`): norm-continuous lattice operators in the regime
   `p⋆⁻¹ + (finrank ℝ E)⁻¹ = 2⁻¹`, `p⋆ ≠ ∞`, satisfying `u = u⁺ - u⁻`, `⟪u⁺, u⁻⟫_ℝ = 0`,
   `‖u‖² = ‖u⁺‖² + ‖u⁻‖²`, and `‖|u|‖ = ‖u‖`.
4. **Local subcritical Rellich--Kondrachov compactness on `D^{1,2}_0(E, μ)`**
   (`TauCeti.D1p0.localSubcriticalEmbeddingL`): compact embedding into `L^q(B_R(x₀), μ)` for
   `1 ≤ q < p⋆` and `R > 0`, yielding full-sequence strong local `L^q` convergence and global
   `μ`-a.e. subsequential convergence for weakly convergent sequences.

## Main declarations

* `TauCeti.D1p0.extendByZeroₗᵢ`, `TauCeti.D1p0.coe_extendByZeroₗᵢ`,
  `TauCeti.D1p0.extendByZeroₗᵢ_ofTestFunctionₗ`, `TauCeti.D1p0.coe_extendByZeroₗᵢ_ae`,
  `TauCeti.D1p0.extendByZeroₗᵢ_refl`, `TauCeti.D1p0.extendByZeroₗᵢ_trans`,
  `TauCeti.D1p0.inner_extendByZeroₗᵢ`, `TauCeti.D1p0.sobolevEmbeddingL_extendByZeroₗᵢ_ae`.
* `TauCeti.D1p0.compLinearIsometryEquiv`, `TauCeti.D1p0.coe_compLinearIsometryEquiv_ae`,
  `TauCeti.D1p0.compLinearIsometryEquiv_refl`, `TauCeti.D1p0.compLinearIsometryEquiv_symm`,
  `TauCeti.D1p0.compLinearIsometryEquiv_trans`,
  `TauCeti.D1p0.sobolevEmbeddingL_compLinearIsometryEquiv_ae`.
* `TauCeti.D1p0.posPart`, `TauCeti.D1p0.negPart`, `TauCeti.D1p0.abs`,
  `TauCeti.D1p0.coe_posPart_ae`, `TauCeti.D1p0.coe_negPart_ae`,
  `TauCeti.D1p0.sobolevEmbeddingL_posPart_ae`, `TauCeti.D1p0.sobolevEmbeddingL_negPart_ae`,
  `TauCeti.D1p0.sobolevEmbeddingL_abs_ae`, `TauCeti.D1p0.posPart_sub_negPart`,
  `TauCeti.D1p0.inner_posPart_negPart`,
  `TauCeti.D1p0.norm_sq_eq_norm_posPart_sq_add_norm_negPart_sq`, `TauCeti.D1p0.norm_abs`,
  `TauCeti.D1p0.continuous_posPart`, `TauCeti.D1p0.continuous_negPart`,
  `TauCeti.D1p0.continuous_abs`, `TauCeti.D1p0.extendByZeroₗᵢ_posPart`,
  `TauCeti.D1p0.compLinearIsometryEquiv_posPart`.
* `TauCeti.D1p0.localSubcriticalEmbeddingL`, `TauCeti.D1p0.coeFn_localSubcriticalEmbeddingL_ae`,
  `TauCeti.D1p0.isCompactOperator_localSubcriticalEmbeddingL`,
  `TauCeti.D1p0.tendsto_localSubcriticalEmbeddingL_of_weak`,
  `TauCeti.D1p0.exists_subseq_ae_tendsto_sobolevEmbeddingL_of_weak`,
  `TauCeti.D1p0.exists_sign_changing_posPart_negPart_fin_three`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.D1p0

/-! ### 1. Zero-extension linear isometry -/

section ExtendByZero

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E}
  {Omega Omega₁ Omega₂ Omega₃ : Opens E} {p pstar : ENNReal} [Fact (1 ≤ p)]

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem coe_monoCLM_of_le (hsub : Omega₁ ≤ Omega₂) (phi : 𝓓(Omega₁, ℝ)) :
    ((TestFunction.monoCLM ℝ phi : 𝓓(Omega₂, ℝ)) : E → ℝ) = (phi : E → ℝ) := by
  rw [TestFunction.monoCLM_apply]; simp [hsub]

section FiniteOnCompacts

variable [IsFiniteMeasureOnCompacts mu]

omit [FiniteDimensional ℝ E] in
private theorem extendByZeroLpₗᵢ_testFunctionLp {q : ENNReal} [Fact (1 ≤ q)]
    (hsub : Omega₁ ≤ Omega₂) (phi : 𝓓(Omega₁, ℝ)) :
    extendByZeroLpₗᵢ ℝ mu Omega₁.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr hsub) (testFunctionLp q phi) =
      testFunctionLp (mu := mu) (Omega := Omega₂) q (TestFunction.monoCLM ℝ phi) :=
  extendByZeroLpₗᵢ_eq_of_ae_eq ℝ Omega₁.isOpen.measurableSet.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr hsub) ((subset_tsupport _).trans phi.tsupport_subset)
    (testFunctionLp_apply_ae (mu := mu) q phi) <| by
      filter_upwards [testFunctionLp_apply_ae (mu := mu) (Omega := Omega₂) q
        (TestFunction.monoCLM ℝ phi)] with x hx
      exact hx.trans (congrFun (coe_monoCLM_of_le hsub phi) x)

private theorem extendByZeroLpₗᵢ_gradientTestFunctionLp (hsub : Omega₁ ≤ Omega₂)
    (phi : 𝓓(Omega₁, ℝ)) :
    extendByZeroLpₗᵢ ℝ mu Omega₁.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr hsub) (gradientTestFunctionLp p phi) =
      gradientTestFunctionLp (mu := mu) (Omega := Omega₂) p (TestFunction.monoCLM ℝ phi) :=
  extendByZeroLpₗᵢ_eq_of_ae_eq ℝ Omega₁.isOpen.measurableSet.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr hsub) (support_gradient_testFunction_subset phi)
    (gradientTestFunctionLp_apply_ae (mu := mu) p phi) <| by
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) (Omega := Omega₂) p
        (TestFunction.monoCLM ℝ phi)] with x hx
      exact hx.trans (congrFun (congrArg (∇ ·) (coe_monoCLM_of_le hsub phi)) x)

private theorem extendByZeroLpₗᵢ_mem_d1p0Submodule (hsub : Omega₁ ≤ Omega₂)
    {u : Lp E p (mu.restrict Omega₁)} (hu : u ∈ (d1p0Submodule mu Omega₁ p : Set _)) :
    extendByZeroLpₗᵢ ℝ mu Omega₁.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr hsub) u ∈
      (d1p0Submodule mu Omega₂ p : Set _) := by
  rw [coe_d1p0Submodule] at hu ⊢
  refine MapsTo.closure ?_
    (extendByZeroLpₗᵢ ℝ mu Omega₁.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr hsub)).continuous hu
  rintro _ ⟨phi, rfl⟩
  exact ⟨TestFunction.monoCLM ℝ phi, (extendByZeroLpₗᵢ_gradientTestFunctionLp hsub phi).symm⟩

/-- Zero-extension linear isometry `D^{1,p}_0(Ω₁, μ) →ₗᵢ[ℝ] D^{1,p}_0(Ω₂, μ)` for `Ω₁ ≤ Ω₂`. -/
def extendByZeroₗᵢ (hsub : Omega₁ ≤ Omega₂) : D1p0 mu Omega₁ p →ₗᵢ[ℝ] D1p0 mu Omega₂ p where
  toFun u :=
    ⟨extendByZeroLpₗᵢ ℝ mu Omega₁.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr hsub) u,
      extendByZeroLpₗᵢ_mem_d1p0Submodule hsub u.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  norm_map' u :=
    (extendByZeroLpₗᵢ ℝ mu Omega₁.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr hsub)).norm_map (u : Lp E p (mu.restrict Omega₁))

/-- Recorded gradient of `TauCeti.D1p0.extendByZeroₗᵢ`. -/
@[simp]
theorem coe_extendByZeroₗᵢ (hsub : Omega₁ ≤ Omega₂) (u : D1p0 mu Omega₁ p) :
    (extendByZeroₗᵢ hsub u : Lp E p (mu.restrict Omega₂)) =
      extendByZeroLpₗᵢ ℝ mu Omega₁.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr hsub) u :=
  (rfl)

/-- Extending a test function in `D^{1,p}_0(Ω₁, μ)` by zero pushes it forward along `Ω₁ ≤ Ω₂`. -/
@[simp]
theorem extendByZeroₗᵢ_ofTestFunctionₗ (hsub : Omega₁ ≤ Omega₂) (phi : 𝓓(Omega₁, ℝ)) :
    extendByZeroₗᵢ hsub (ofTestFunctionₗ mu Omega₁ p phi) =
      ofTestFunctionₗ mu Omega₂ p (TestFunction.monoCLM ℝ phi) := by
  apply Subtype.ext
  rw [coe_extendByZeroₗᵢ, coe_ofTestFunctionₗ, coe_ofTestFunctionₗ,
    extendByZeroLpₗᵢ_gradientTestFunctionLp hsub]

/-- Almost-everywhere formula for the recorded gradient of `TauCeti.D1p0.extendByZeroₗᵢ`. -/
theorem coe_extendByZeroₗᵢ_ae (hsub : Omega₁ ≤ Omega₂) (u : D1p0 mu Omega₁ p) :
    ((extendByZeroₗᵢ hsub u : Lp E p (mu.restrict Omega₂)) : E → E) =ᵐ[mu.restrict Omega₂]
      (Omega₁ : Set E).indicator (u : Lp E p (mu.restrict Omega₁)) := by
  rw [coe_extendByZeroₗᵢ]
  exact coeFn_extendByZeroLpₗᵢ ℝ Omega₁.isOpen.measurableSet.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr hsub) _

/-- Zero extension along `le_refl Ω` is the identity on `D^{1,p}_0(Ω, μ)`. -/
@[simp]
theorem extendByZeroₗᵢ_refl (u : D1p0 mu Omega p) :
    extendByZeroₗᵢ (le_refl Omega) u = u := by
  apply Subtype.ext; rw [coe_extendByZeroₗᵢ]
  exact extendByZeroLpₗᵢ_self ℝ Omega.isOpen.measurableSet.nullMeasurableSet _

/-- Functoriality of zero extension along `Ω₁ ≤ Ω₂ ≤ Ω₃`. -/
theorem extendByZeroₗᵢ_trans (hsub₁ : Omega₁ ≤ Omega₂) (hsub₂ : Omega₂ ≤ Omega₃)
    (u : D1p0 mu Omega₁ p) :
    extendByZeroₗᵢ hsub₂ (extendByZeroₗᵢ hsub₁ u) = extendByZeroₗᵢ (hsub₁.trans hsub₂) u := by
  apply Subtype.ext; rw [coe_extendByZeroₗᵢ, coe_extendByZeroₗᵢ, coe_extendByZeroₗᵢ]
  exact extendByZeroLpₗᵢ_extendByZeroLpₗᵢ ℝ Omega₁.isOpen.measurableSet.nullMeasurableSet
    Omega₂.isOpen.measurableSet.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr hsub₁) (SetLike.coe_subset_coe.mpr hsub₂) _

/-- Zero extension preserves the Dirichlet inner product on `D^{1,2}_0`. -/
theorem inner_extendByZeroₗᵢ (hsub : Omega₁ ≤ Omega₂) (u v : D1p0 mu Omega₁ 2) :
    ⟪extendByZeroₗᵢ hsub u, extendByZeroₗᵢ hsub v⟫_ℝ = ⟪u, v⟫_ℝ :=
  (extendByZeroₗᵢ hsub).inner_map_map u v

end FiniteOnCompacts

/-- `TauCeti.D1p0.sobolevEmbeddingL` intertwines `TauCeti.D1p0.extendByZeroₗᵢ` with zero extension
of the represented function almost everywhere on `Ω₂`. -/
theorem sobolevEmbeddingL_extendByZeroₗᵢ_ae [mu.IsAddHaarMeasure] (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (hsub : Omega₁ ≤ Omega₂)
    (u : D1p0 mu Omega₁ p) :
    (sobolevEmbeddingL hexp (extendByZeroₗᵢ hsub u) : E → ℝ) =ᵐ[mu.restrict Omega₂]
      (Omega₁ : Set E).indicator (sobolevEmbeddingL hexp u : E → ℝ) := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  have heq : sobolevEmbeddingL hexp (extendByZeroₗᵢ hsub u) =
      extendByZeroLpₗᵢ ℝ mu Omega₁.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr hsub) (sobolevEmbeddingL hexp u) := by
    refine (denseRange_ofTestFunctionₗ (mu := mu) (Omega := Omega₁) (p := p)).induction_on u
      (isClosed_eq ((sobolevEmbeddingL hexp).continuous.comp (extendByZeroₗᵢ hsub).continuous)
        ((extendByZeroLpₗᵢ ℝ mu Omega₁.isOpen.measurableSet.nullMeasurableSet
          (SetLike.coe_subset_coe.mpr hsub)).continuous.comp
            (sobolevEmbeddingL hexp).continuous)) fun phi ↦ ?_
    rw [extendByZeroₗᵢ_ofTestFunctionₗ, sobolevEmbeddingL_ofTestFunctionₗ hpstar hexp,
      sobolevEmbeddingL_ofTestFunctionₗ hpstar hexp, extendByZeroLpₗᵢ_testFunctionLp hsub]
  rw [heq]
  exact coeFn_extendByZeroLpₗᵢ ℝ Omega₁.isOpen.measurableSet.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr hsub) _

end ExtendByZero

/-! ### 2. Orthogonal / linear-isometry action -/

section LinearIsometryAction

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p pstar : ENNReal} [Fact (1 ≤ p)]

private theorem measurePreserving_haar_lie (Q : E ≃ₗᵢ[ℝ] E) : MeasurePreserving Q mu mu := by
  rw [Measure.isAddLeftInvariant_eq_smul mu (volume : Measure E)]
  exact Q.measurePreserving.smul_measure _

private theorem measurePreserving_restrict_lie (Q : E ≃ₗᵢ[ℝ] E)
    (hQ : MapsTo Q Omega Omega) (hQ' : MapsTo Q.symm Omega Omega) :
    MeasurePreserving Q.symm (mu.restrict Omega) (mu.restrict Omega) := by
  have hpre : (Omega : Set E) = Q.symm ⁻¹' (Omega : Set E) :=
    Set.ext fun x ↦ ⟨fun hx ↦ hQ' hx, fun hx ↦ by simpa using hQ hx⟩
  simpa [← hpre] using
    (measurePreserving_haar_lie (mu := mu) Q.symm).restrict_preimage Omega.isOpen.measurableSet

private def compLieLpₗᵢ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {q : ENNReal} [Fact (1 ≤ q)] (L : F ≃ₗᵢ[ℝ] F) (Q : E ≃ₗᵢ[ℝ] E)
    (hQ : MapsTo Q Omega Omega) (hQ' : MapsTo Q.symm Omega Omega) :
    Lp F q (mu.restrict Omega) →ₗᵢ[ℝ] Lp F q (mu.restrict Omega) where
  toFun g := L.toLinearIsometry.toContinuousLinearMap.compLpL q (mu.restrict Omega)
    (Lp.compMeasurePreservingₗᵢ ℝ Q.symm (measurePreserving_restrict_lie Q hQ hQ') g)
  map_add' _ _ := by rw [map_add, map_add]
  map_smul' _ _ := by simp only [map_smul, RingHom.id_apply]
  norm_map' g := by
    let h := Lp.compMeasurePreservingₗᵢ ℝ Q.symm (measurePreserving_restrict_lie Q hQ hQ') g
    have hnorm : ‖L.toLinearIsometry.toContinuousLinearMap.compLp h‖ = ‖h‖ := by
      rw [Lp.norm_def, Lp.norm_def]; congr 1
      refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
      filter_upwards [L.toLinearIsometry.toContinuousLinearMap.coeFn_compLp h] with x hx
      simpa using congrArg norm hx
    exact hnorm.trans (LinearIsometry.norm_map _ g)

private theorem coeFn_compLieLpₗᵢ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {q : ENNReal} [Fact (1 ≤ q)] (L : F ≃ₗᵢ[ℝ] F) (Q : E ≃ₗᵢ[ℝ] E)
    (hQ : MapsTo Q Omega Omega) (hQ' : MapsTo Q.symm Omega Omega)
    (g : Lp F q (mu.restrict Omega)) :
    (compLieLpₗᵢ L Q hQ hQ' g : E → F) =ᵐ[mu.restrict Omega] fun x ↦ L (g (Q.symm x)) := by
  let h := Lp.compMeasurePreservingₗᵢ ℝ Q.symm (measurePreserving_restrict_lie Q hQ hQ') g
  filter_upwards [L.toLinearIsometry.toContinuousLinearMap.coeFn_compLp h,
    Lp.coeFn_compMeasurePreserving g (measurePreserving_restrict_lie Q hQ hQ')] with x hx hy
  exact Eq.trans hx (congrArg L hy)

private def compLieLpEquiv (Q : E ≃ₗᵢ[ℝ] E)
    (hQ : MapsTo Q Omega Omega) (hQ' : MapsTo Q.symm Omega Omega) :
    Lp E p (mu.restrict Omega) ≃ₗᵢ[ℝ] Lp E p (mu.restrict Omega) :=
  LinearIsometryEquiv.ofLinearIsometry
    (compLieLpₗᵢ (mu := mu) (q := p) Q Q hQ hQ')
    (compLieLpₗᵢ (mu := mu) (q := p) Q.symm Q.symm hQ' hQ).toLinearMap
    (LinearMap.ext fun g ↦ Lp.ext <| by
      filter_upwards [coeFn_compLieLpₗᵢ Q Q hQ hQ' (compLieLpₗᵢ Q.symm Q.symm hQ' hQ g),
        (measurePreserving_restrict_lie Q hQ hQ').quasiMeasurePreserving.ae_eq_comp
          (coeFn_compLieLpₗᵢ Q.symm Q.symm hQ' hQ g)] with x hx hy
      simp only [Function.comp_apply] at hy
      change (compLieLpₗᵢ Q Q hQ hQ' (compLieLpₗᵢ Q.symm Q.symm hQ' hQ g) : E → E) x = g x
      rw [hx, hy, Q.apply_symm_apply, Q.symm_symm, Q.apply_symm_apply])
    (LinearMap.ext fun g ↦ Lp.ext <| by
      filter_upwards [coeFn_compLieLpₗᵢ Q.symm Q.symm hQ' hQ (compLieLpₗᵢ Q Q hQ hQ' g),
        (measurePreserving_restrict_lie Q.symm hQ' hQ).quasiMeasurePreserving.ae_eq_comp
          (coeFn_compLieLpₗᵢ Q Q hQ hQ' g)] with x hx hy
      simp only [Function.comp_apply] at hy
      change (compLieLpₗᵢ Q.symm Q.symm hQ' hQ (compLieLpₗᵢ Q Q hQ hQ' g) : E → E) x = g x
      rw [hx, hy, Q.symm_apply_apply, Q.symm_symm, Q.symm_apply_apply])

private def compLieTestFunction (Q : E ≃ₗᵢ[ℝ] E) (hQ : MapsTo Q Omega Omega)
    (phi : 𝓓(Omega, ℝ)) : 𝓓(Omega, ℝ) :=
  TestFunction.mk (fun x ↦ phi (Q.symm x)) (phi.contDiff.comp Q.symm.contDiff)
    (phi.hasCompactSupport.comp_homeomorph Q.symm.toHomeomorph) <| by
      intro x hx
      change x ∈ tsupport ((phi : E → ℝ) ∘ Q.symm.toHomeomorph) at hx
      rw [tsupport_comp_eq_preimage (phi : E → ℝ) Q.symm.toHomeomorph] at hx
      simpa using hQ (phi.tsupport_subset hx)

private theorem compLieLpEquiv_gradientTestFunctionLp (Q : E ≃ₗᵢ[ℝ] E)
    (hQ : MapsTo Q Omega Omega) (hQ' : MapsTo Q.symm Omega Omega) (phi : 𝓓(Omega, ℝ)) :
    compLieLpEquiv (mu := mu) (p := p) Q hQ hQ' (gradientTestFunctionLp (mu := mu) p phi) =
      gradientTestFunctionLp (mu := mu) p (compLieTestFunction Q hQ phi) := by
  apply Lp.ext
  filter_upwards [coeFn_compLieLpₗᵢ Q Q hQ hQ' (gradientTestFunctionLp (mu := mu) p phi),
    (measurePreserving_restrict_lie Q hQ hQ').quasiMeasurePreserving.ae_eq_comp
      (gradientTestFunctionLp_apply_ae (mu := mu) p phi),
    gradientTestFunctionLp_apply_ae (mu := mu) p (compLieTestFunction Q hQ phi)] with x hx hy hz
  simp only [Function.comp_apply] at hy
  change (compLieLpₗᵢ Q Q hQ hQ' (gradientTestFunctionLp (mu := mu) p phi) : E → E) x = _
  rw [hx, hy, hz]
  have hd : DifferentiableAt ℝ (phi : E → ℝ) (Q.symm x) :=
    (phi.contDiff.differentiable (by simp)) (Q.symm x)
  apply ext_inner_right ℝ; intro v
  rw [inner_gradient_left]
  change ⟪Q (∇ (phi : E → ℝ) (Q.symm x)), v⟫_ℝ = fderiv ℝ ((phi : E → ℝ) ∘ Q.symm) x v
  rw [(hd.hasFDerivAt.comp x Q.symm.toLinearIsometry.toContinuousLinearMap.hasFDerivAt).fderiv]
  change ⟪Q (∇ (phi : E → ℝ) (Q.symm x)), v⟫_ℝ = fderiv ℝ (phi : E → ℝ) (Q.symm x) (Q.symm v)
  rw [← inner_gradient_left, ← Q.inner_map_map (∇ (phi : E → ℝ) (Q.symm x)) (Q.symm v),
    Q.apply_symm_apply]

private theorem mapsTo_compLieLpEquiv (Q : E ≃ₗᵢ[ℝ] E)
    (hQ : MapsTo Q Omega Omega) (hQ' : MapsTo Q.symm Omega Omega) :
    MapsTo (compLieLpEquiv (mu := mu) (p := p) Q hQ hQ')
      (d1p0Submodule mu Omega p : Set _) (d1p0Submodule mu Omega p : Set _) :=
  mapsTo_d1p0Submodule (compLieLpEquiv Q hQ hQ').continuous
    (fun phi ↦ ⟨compLieTestFunction Q hQ phi, compLieLpEquiv_gradientTestFunctionLp Q hQ hQ' phi⟩)

/-- Linear isometric action of `Q : E ≃ₗᵢ[ℝ] E` on `D^{1,p}_0(Ω, μ)` for `Q`-invariant `Ω`,
representing `x ↦ u(Q⁻¹ x)` with recorded gradient `x ↦ Q(∇u(Q⁻¹ x))`. -/
def compLinearIsometryEquiv (Q : E ≃ₗᵢ[ℝ] E)
    (hQ : MapsTo Q Omega Omega) (hQ' : MapsTo Q.symm Omega Omega) :
    D1p0 mu Omega p ≃ₗᵢ[ℝ] D1p0 mu Omega p :=
  ofLpEquiv (compLieLpEquiv (mu := mu) (p := p) Q hQ hQ')
    (mapsTo_compLieLpEquiv Q hQ hQ') (mapsTo_compLieLpEquiv Q.symm hQ' hQ)

private theorem coe_compLinearIsometryEquiv (Q : E ≃ₗᵢ[ℝ] E)
    (hQ : MapsTo Q Omega Omega) (hQ' : MapsTo Q.symm Omega Omega) (u : D1p0 mu Omega p) :
    (compLinearIsometryEquiv Q hQ hQ' u : Lp E p (mu.restrict Omega)) =
      compLieLpEquiv (mu := mu) (p := p) Q hQ hQ' u :=
  coe_ofLpEquiv _ _ _ u

/-- Almost-everywhere formula for the recorded gradient of `compLinearIsometryEquiv`. -/
theorem coe_compLinearIsometryEquiv_ae (Q : E ≃ₗᵢ[ℝ] E)
    (hQ : MapsTo Q Omega Omega) (hQ' : MapsTo Q.symm Omega Omega) (u : D1p0 mu Omega p) :
    ((compLinearIsometryEquiv Q hQ hQ' u : Lp E p (mu.restrict Omega)) : E → E)
      =ᵐ[mu.restrict Omega] fun x ↦ Q ((u : Lp E p (mu.restrict Omega)) (Q.symm x)) := by
  rw [coe_compLinearIsometryEquiv]; exact coeFn_compLieLpₗᵢ Q Q hQ hQ' _

private theorem compLinearIsometryEquiv_ofTestFunctionₗ (Q : E ≃ₗᵢ[ℝ] E)
    (hQ : MapsTo Q Omega Omega) (hQ' : MapsTo Q.symm Omega Omega) (phi : 𝓓(Omega, ℝ)) :
    compLinearIsometryEquiv Q hQ hQ' (ofTestFunctionₗ mu Omega p phi) =
      ofTestFunctionₗ mu Omega p (compLieTestFunction Q hQ phi) := by
  apply Subtype.ext
  rw [coe_compLinearIsometryEquiv, coe_ofTestFunctionₗ, coe_ofTestFunctionₗ,
    compLieLpEquiv_gradientTestFunctionLp]

/-- The identity linear isometry acts as the identity on `D^{1,p}_0(Ω, μ)`. -/
@[simp]
theorem compLinearIsometryEquiv_refl :
    compLinearIsometryEquiv (mu := mu) (Omega := Omega) (p := p)
        (LinearIsometryEquiv.refl ℝ E) (mapsTo_id _) (mapsTo_id _) =
      LinearIsometryEquiv.refl ℝ (D1p0 mu Omega p) := by
  apply LinearIsometryEquiv.ext; intro u; apply Subtype.ext; apply Lp.ext
  filter_upwards [coe_compLinearIsometryEquiv_ae (LinearIsometryEquiv.refl ℝ E)
    (mapsTo_id _) (mapsTo_id _) u] with x hx
  exact hx

/-- Symmetry law `(compLinearIsometryEquiv Q).symm = compLinearIsometryEquiv Q.symm`. -/
@[simp]
theorem compLinearIsometryEquiv_symm (Q : E ≃ₗᵢ[ℝ] E)
    (hQ : MapsTo Q Omega Omega) (hQ' : MapsTo Q.symm Omega Omega) :
    (compLinearIsometryEquiv (mu := mu) (Omega := Omega) (p := p) Q hQ hQ').symm =
      compLinearIsometryEquiv (mu := mu) (Omega := Omega) (p := p) Q.symm hQ' hQ := by
  apply LinearIsometryEquiv.ext; intro u; apply Subtype.ext
  exact (coe_ofLpEquiv_symm _ _ _ u).trans (coe_compLinearIsometryEquiv Q.symm hQ' hQ u).symm

/-- Covariant composition law for `TauCeti.D1p0.compLinearIsometryEquiv` under `Q₁.trans Q₂`. -/
theorem compLinearIsometryEquiv_trans (Q₁ Q₂ : E ≃ₗᵢ[ℝ] E)
    (hQ₁ : MapsTo Q₁ Omega Omega) (hQ₁' : MapsTo Q₁.symm Omega Omega)
    (hQ₂ : MapsTo Q₂ Omega Omega) (hQ₂' : MapsTo Q₂.symm Omega Omega) :
    compLinearIsometryEquiv (mu := mu) (Omega := Omega) (p := p)
        (Q₁.trans Q₂) (hQ₂.comp hQ₁) (hQ₁'.comp hQ₂') =
      (compLinearIsometryEquiv (mu := mu) (Omega := Omega) (p := p) Q₁ hQ₁ hQ₁').trans
        (compLinearIsometryEquiv (mu := mu) (Omega := Omega) (p := p) Q₂ hQ₂ hQ₂') := by
  apply LinearIsometryEquiv.ext; intro u; apply Subtype.ext; apply Lp.ext
  filter_upwards [coe_compLinearIsometryEquiv_ae (Q₁.trans Q₂) (hQ₂.comp hQ₁) (hQ₁'.comp hQ₂') u,
    coe_compLinearIsometryEquiv_ae Q₂ hQ₂ hQ₂' (compLinearIsometryEquiv Q₁ hQ₁ hQ₁' u),
    (measurePreserving_restrict_lie Q₂ hQ₂ hQ₂').quasiMeasurePreserving.ae_eq_comp
      (coe_compLinearIsometryEquiv_ae Q₁ hQ₁ hQ₁' u)] with x h12 h2 h1
  simp only [Function.comp_apply] at h1
  simp only [LinearIsometryEquiv.trans_apply] at h12 ⊢
  exact h12.trans ((congrArg Q₂ h1.symm).trans h2.symm)

/-- `TauCeti.D1p0.sobolevEmbeddingL` intertwines `TauCeti.D1p0.compLinearIsometryEquiv` with
precomposition by `Q.symm` almost everywhere on `Ω`. -/
theorem sobolevEmbeddingL_compLinearIsometryEquiv_ae (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    (Q : E ≃ₗᵢ[ℝ] E) (hQ : MapsTo Q Omega Omega) (hQ' : MapsTo Q.symm Omega Omega)
    (u : D1p0 mu Omega p) :
    (sobolevEmbeddingL hexp (compLinearIsometryEquiv Q hQ hQ' u) : E → ℝ) =ᵐ[mu.restrict Omega]
      fun x ↦ sobolevEmbeddingL hexp u (Q.symm x) := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  have heq : sobolevEmbeddingL hexp (compLinearIsometryEquiv Q hQ hQ' u) =
      compLieLpₗᵢ (LinearIsometryEquiv.refl ℝ ℝ) Q hQ hQ' (sobolevEmbeddingL hexp u) := by
    refine (denseRange_ofTestFunctionₗ (mu := mu) (Omega := Omega) (p := p)).induction_on u
      (isClosed_eq ((sobolevEmbeddingL hexp).continuous.comp
        (compLinearIsometryEquiv Q hQ hQ').continuous)
        ((compLieLpₗᵢ (LinearIsometryEquiv.refl ℝ ℝ) Q hQ hQ').continuous.comp
          (sobolevEmbeddingL hexp).continuous)) fun phi ↦ ?_
    rw [compLinearIsometryEquiv_ofTestFunctionₗ, sobolevEmbeddingL_ofTestFunctionₗ hpstar hexp,
      sobolevEmbeddingL_ofTestFunctionₗ hpstar hexp]
    apply Lp.ext
    filter_upwards [testFunctionLp_apply_ae (mu := mu) pstar (compLieTestFunction Q hQ phi),
      coeFn_compLieLpₗᵢ (LinearIsometryEquiv.refl ℝ ℝ) Q hQ hQ'
        (testFunctionLp (mu := mu) pstar phi),
      (measurePreserving_restrict_lie Q hQ hQ').quasiMeasurePreserving.ae_eq_comp
        (testFunctionLp_apply_ae (mu := mu) pstar phi)] with x h1 h2 h3
    simp only [Function.comp_apply] at h3
    exact h1.trans (h3.symm.trans h2.symm)
  rw [heq]; exact coeFn_compLieLpₗᵢ (LinearIsometryEquiv.refl ℝ ℝ) Q hQ hQ' _

end LinearIsometryAction

/-! ### 3. Banach-lattice operations on `D^{1,2}_0(Ω, μ)` -/

section LatticeD120

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega Omega₁ Omega₂ : Opens E} {pstar : ENNReal}

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem nontrivial_of_hexp2
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹) : Nontrivial E :=
  Module.nontrivial_of_finrank_pos
    (Nat.pos_of_ne_zero (ne_zero_of_inv_add_inv_eq_inv (by norm_num) hexp))

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem two_lt_pstar_of_hexp2
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹) : (2 : ℝ≥0∞) < pstar := by
  have hn0 : (finrank ℝ E : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  have hp0 : pstar⁻¹ ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.inv_ne_top.2 two_ne_zero) (le_self_add.trans_eq hexp)
  exact ENNReal.inv_lt_inv.1 (hexp ▸ ENNReal.lt_add_right hp0 hn0)

private def toW1pOfBounded (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹)
    {V : Opens E} (hV : V ≤ Omega) (hVb : IsBounded (V : Set E))
    (u : D1p0 mu Omega 2) : W1p mu V 2 :=
  let _ : Fact (1 ≤ pstar) := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  let _ : IsFiniteMeasure (mu.restrict V) := isFiniteMeasure_restrict.2 hVb.measure_lt_top.ne
  have hmeas : mu.restrict V ≤ (1 : ENNReal) • mu.restrict Omega := by
    simpa only [one_smul] using Measure.restrict_mono_set mu (SetLike.coe_subset_coe.mpr hV)
  let fV : Lp ℝ pstar (mu.restrict V) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) hmeas (sobolevEmbeddingL hexp u)
  let valV : Lp ℝ 2 (mu.restrict V) := ⟨fV.1, Lp.antitone (two_lt_pstar_of_hexp2 hexp).le fV.2⟩
  let gradV : Lp E 2 (mu.restrict V) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) hmeas (u : Lp E 2 (mu.restrict Omega))
  W1p.mk valV gradV <| by
    have hv : (valV : E → ℝ) =ᵐ[mu.restrict V] (sobolevEmbeddingL hexp u : E → ℝ) :=
      Lp.coeFn_LpToLpOfMeasureLeSMul (by simp) hmeas (sobolevEmbeddingL hexp u)
    have hg : (gradV : E → E) =ᵐ[mu.restrict V] (u : Lp E 2 (mu.restrict Omega)) :=
      Lp.coeFn_LpToLpOfMeasureLeSMul (by simp) hmeas (u : Lp E 2 (mu.restrict Omega))
    refine (((hasWeakFDerivOn_sobolevEmbeddingL hpstar hexp u).mono hV).congr_ae
      hv.symm).congr_ae_deriv ?_
    filter_upwards [hg] with x hx; rw [hx]

private theorem value_toW1pOfBounded_ae (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹)
    {V : Opens E} (hV : V ≤ Omega) (hVb : IsBounded (V : Set E)) (u : D1p0 mu Omega 2) :
    (W1p.value (toW1pOfBounded hpstar hexp hV hVb u) : E → ℝ) =ᵐ[mu.restrict V]
      (sobolevEmbeddingL hexp u : E → ℝ) := by
  let _ : Fact (1 ≤ pstar) := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  have hmeas : mu.restrict V ≤ (1 : ENNReal) • mu.restrict Omega := by
    simpa only [one_smul] using Measure.restrict_mono_set mu (SetLike.coe_subset_coe.mpr hV)
  rw [toW1pOfBounded, W1p.value_mk]
  exact Lp.coeFn_LpToLpOfMeasureLeSMul (by simp) hmeas (sobolevEmbeddingL hexp u)

private theorem gradient_toW1pOfBounded_ae (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹)
    {V : Opens E} (hV : V ≤ Omega) (hVb : IsBounded (V : Set E)) (u : D1p0 mu Omega 2) :
    (W1p.gradient (toW1pOfBounded hpstar hexp hV hVb u) : E → E) =ᵐ[mu.restrict V]
      (u : Lp E 2 (mu.restrict Omega)) := by
  have hmeas : mu.restrict V ≤ (1 : ENNReal) • mu.restrict Omega := by
    simpa only [one_smul] using Measure.restrict_mono_set mu (SetLike.coe_subset_coe.mpr hV)
  rw [toW1pOfBounded, W1p.gradient_mk]
  exact Lp.coeFn_LpToLpOfMeasureLeSMul (by simp) hmeas (u : Lp E 2 (mu.restrict Omega))

private theorem gradient_ae_eq_zero_on_zero_set (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹) (u : D1p0 mu Omega 2) :
    ∀ᵐ x ∂mu.restrict Omega,
      sobolevEmbeddingL hexp u x = 0 → (u : Lp E 2 (mu.restrict Omega)) x = 0 := by
  let V : ℕ → Opens E := fun n ↦ Omega ⊓ ⟨ball 0 ((n : ℝ) + 1), isOpen_ball⟩
  have hcov : (⋃ n : ℕ, (V n : Set E)) = (Omega : Set E) := by
    ext x; simp only [mem_iUnion, Opens.coe_inf, mem_inter_iff, V]
    refine ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    exact ⟨n, hx, by simpa [mem_ball, dist_zero_right] using hn.trans (by linarith)⟩
  suffices ∀ᵐ x ∂mu.restrict (⋃ n : ℕ, (V n : Set E)),
      sobolevEmbeddingL hexp u x = 0 → (u : Lp E 2 (mu.restrict Omega)) x = 0 by
    rwa [hcov] at this
  rw [ae_restrict_iUnion_iff]; intro n
  have hVn : V n ≤ Omega := inf_le_left
  have hVb : IsBounded (V n : Set E) := isBounded_ball.subset inter_subset_right
  filter_upwards [W1p.gradient_ae_eq_zero_on_level_set (by simp)
      (toW1pOfBounded hpstar hexp hVn hVb u) 0,
    value_toW1pOfBounded_ae hpstar hexp hVn hVb u,
    gradient_toW1pOfBounded_ae hpstar hexp hVn hVb u] with x h0 hv hg hx
  rw [← hg]; exact h0 (hv.trans hx)

private def w1p0ToD1p0L : W1p0 mu Omega 2 →L[ℝ] D1p0 mu Omega 2 :=
  ContinuousLinearMap.codRestrict
    (W1p.gradientL.comp (w1p0Submodule mu Omega 2).toSubmodule.subtypeL)
    (d1p0Submodule mu Omega 2).toSubmodule fun w ↦ by
      refine w1p0Submodule_subset_of_isClosed
        ((d1p0Submodule mu Omega 2).isClosed.preimage W1p.gradientL.continuous)
        (fun phi ↦ ?_) ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 w.2)
      rw [Set.mem_preimage, W1p.gradientL_apply, W1p.gradient_ofTestFunctionₗ,
        ← coe_ofTestFunctionₗ]
      exact (ofTestFunctionₗ mu Omega 2 phi).2

private theorem coe_w1p0ToD1p0L (w : W1p0 mu Omega 2) :
    (w1p0ToD1p0L w : Lp E 2 (mu.restrict Omega)) = W1p.gradient (w : W1p mu Omega 2) :=
  W1p.gradientL_apply (w : W1p mu Omega 2)

private theorem sobolevEmbeddingL_w1p0ToD1p0L (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹) (w : W1p0 mu Omega 2) :
    sobolevEmbeddingL hexp (w1p0ToD1p0L w) = W1p0.sobolevEmbeddingL hpstar hexp w := by
  let _ : Fact (1 ≤ pstar) := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  have hd : DenseRange (fun phi : 𝓓(Omega, ℝ) ↦
      (⟨W1p.ofTestFunctionₗ mu Omega 2 phi,
        W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩ : W1p0 mu Omega 2)) := by
    intro u
    have hu : (u : W1p mu Omega 2) ∈ (w1p0Submodule mu Omega 2 : Set _) :=
      (ClosedSubmodule.mem_toSubmodule_iff _ _).1 u.2
    rw [coe_w1p0Submodule] at hu
    rwa [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage,
      ← Set.range_comp]
  refine hd.induction_on w
    (isClosed_eq ((sobolevEmbeddingL hexp).continuous.comp w1p0ToD1p0L.continuous)
      (W1p0.sobolevEmbeddingL hpstar hexp).continuous) fun phi ↦ ?_
  have hwphi : w1p0ToD1p0L ⟨W1p.ofTestFunctionₗ mu Omega 2 phi,
      W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩ = ofTestFunctionₗ mu Omega 2 phi := by
    apply Subtype.ext; rw [coe_w1p0ToD1p0L, W1p.gradient_ofTestFunctionₗ, coe_ofTestFunctionₗ]
  rw [hwphi, sobolevEmbeddingL_ofTestFunctionₗ hpstar hexp]; apply Lp.ext
  filter_upwards [testFunctionLp_apply_ae (mu := mu) pstar phi,
    W1p0.coeFn_sobolevEmbeddingL hpstar hexp
      ⟨W1p.ofTestFunctionₗ mu Omega 2 phi, W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩,
    testFunctionLp_apply_ae (mu := mu) 2 phi] with x h1 h2 h3
  rw [h1, h2, W1p.value_ofTestFunctionₗ, h3]

private theorem memLp_posPartGrad (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹)
    (u : D1p0 mu Omega 2) :
    MemLp ({y | 0 < sobolevEmbeddingL hexp u y}.indicator
      (u : Lp E 2 (mu.restrict Omega))) 2 (mu.restrict Omega) := by
  let _ : Fact (1 ≤ pstar) := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  exact MemLp.indicator
    (nullMeasurableSet_lt aemeasurable_const (Lp.aestronglyMeasurable _).aemeasurable)
    (Lp.memLp (u : Lp E 2 (mu.restrict Omega)))

private def posPartGradLp (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹)
    (u : D1p0 mu Omega 2) : Lp E 2 (mu.restrict Omega) :=
  (memLp_posPartGrad hexp u).toLp _

private theorem coeFn_posPartGradLp (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹)
    (u : D1p0 mu Omega 2) :
    (posPartGradLp hexp u : E → E) =ᵐ[mu.restrict Omega]
      {y | 0 < sobolevEmbeddingL hexp u y}.indicator (u : Lp E 2 (mu.restrict Omega)) :=
  (memLp_posPartGrad hexp u).coeFn_toLp

private theorem continuous_posPartGradLp (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹) :
    Continuous (posPartGradLp (mu := mu) (Omega := Omega) hexp) := by
  let _ : Fact (1 ≤ pstar) := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  rw [continuous_iff_seqContinuous]; intro a u ha
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hgrad : Tendsto (fun n ↦ (a (ns n) : Lp E 2 (mu.restrict Omega))) atTop
      (𝓝 (u : Lp E 2 (mu.restrict Omega))) := (tendsto_subtype_rng.mp ha).comp hns
  have hval : Tendsto (fun n ↦ sobolevEmbeddingL hexp (a (ns n))) atTop
      (𝓝 (sobolevEmbeddingL hexp u)) :=
    ((sobolevEmbeddingL hexp).continuous.tendsto u).comp (ha.comp hns)
  obtain ⟨ms₁, hms₁, hae_grad⟩ := (tendstoInMeasure_of_tendsto_Lp hgrad).exists_seq_tendsto_ae
  obtain ⟨ms₂, hms₂, hae_val⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hval.comp hms₁.tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨ms₁ ∘ ms₂, ?_⟩
  let f : ℕ → Lp E 2 (mu.restrict Omega) := fun n ↦ a (ns (ms₁ (ms₂ n)))
  let g : ℕ → Lp E 2 (mu.restrict Omega) := fun n ↦ posPartGradLp hexp (a (ns (ms₁ (ms₂ n))))
  have hf : Tendsto f atTop (𝓝 (u : Lp E 2 (mu.restrict Omega))) :=
    hgrad.comp (hms₁.comp hms₂).tendsto_atTop
  have hvitali := (tendstoInMeasure_iff_tendsto_Lp (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by simp)
    (fun n ↦ Lp.memLp (f n)) (Lp.memLp (u : Lp E 2 (mu.restrict Omega)))).mpr
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hf)
  have hdom (n : ℕ) : ∀ᵐ x ∂mu.restrict Omega, ‖g n x‖ ≤ ‖f n x‖ := by
    filter_upwards [coeFn_posPartGradLp hexp (a (ns (ms₁ (ms₂ n))))] with x hx
    dsimp only [g, f]; rw [hx]; exact norm_indicator_le_norm_self _ _
  have hui : UnifIntegrable (fun n x ↦ g n x) 2 (mu.restrict Omega) :=
    hvitali.2.1.ae_mono (fun n ↦ (Lp.memLp (g n)).aestronglyMeasurable) fun n ↦
      (hdom n).mono fun _ hx ↦ by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hx
  have hut : UnifTight (fun n x ↦ g n x) 2 (mu.restrict Omega) :=
    hvitali.2.2.ae_mono (fun n ↦ (Lp.memLp (g n)).aestronglyMeasurable) fun n ↦
      (hdom n).mono fun _ hx ↦ by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hx
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
  apply tendsto_Lp_of_tendsto_ae (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by simp)
    (fun n ↦ (Lp.memLp (g n)).aestronglyMeasurable) (Lp.memLp (posPartGradLp hexp u)) hui hut
  filter_upwards [hae_grad, hae_val, gradient_ae_eq_zero_on_zero_set hpstar hexp u,
    ae_all_iff.mpr (fun n ↦ coeFn_posPartGradLp hexp (a (ns (ms₁ (ms₂ n))))),
    coeFn_posPartGradLp hexp u] with x hxg hxv hz hgn hgu
  have hxg' : Tendsto (fun n ↦ f n x) atTop (𝓝 ((u : Lp E 2 (mu.restrict Omega)) x)) :=
    hxg.comp hms₂.tendsto_atTop
  rw [hgu]; refine Tendsto.congr' (Eventually.of_forall fun n ↦ (hgn n).symm) ?_
  rcases lt_trichotomy 0 (sobolevEmbeddingL hexp u x) with hpos | heq | hneg
  · have hev : ∀ᶠ n in atTop, 0 < sobolevEmbeddingL hexp (a (ns (ms₁ (ms₂ n)))) x :=
      hxv.eventually (eventually_gt_nhds hpos)
    rw [indicator_of_mem hpos]
    exact hxg'.congr' (hev.mono fun n hn ↦ (indicator_of_mem hn _).symm)
  · have hux : (u : Lp E 2 (mu.restrict Omega)) x = 0 := hz heq.symm
    have hfn0 : Tendsto (fun n ↦ ‖f n x‖) atTop (𝓝 0) := by
      simpa only [hux, norm_zero] using hxg'.norm
    rw [indicator_of_notMem
      (show ¬ 0 < sobolevEmbeddingL hexp u x by rw [← heq]; exact lt_irrefl 0)]
    exact squeeze_zero_norm (fun _ ↦ norm_indicator_le_norm_self _ _) hfn0
  · have hev : ∀ᶠ n in atTop, sobolevEmbeddingL hexp (a (ns (ms₁ (ms₂ n)))) x < 0 :=
      hxv.eventually (eventually_lt_nhds hneg)
    rw [indicator_of_notMem (not_lt.mpr hneg.le)]
    exact tendsto_const_nhds.congr'
      (hev.mono fun n hn ↦ (indicator_of_notMem (not_lt.mpr hn.le) _).symm)

private theorem posPartGradLp_ofTestFunctionₗ (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹) (phi : 𝓓(Omega, ℝ)) :
    posPartGradLp hexp (ofTestFunctionₗ mu Omega 2 phi) =
      (w1p0ToD1p0L ⟨W1p.posPart (by simp) (W1p.ofTestFunctionₗ mu Omega 2 phi),
        W1p.posPart_mem_w1p0Submodule (by simp) (W1p.ofTestFunctionₗ_mem_w1p0Submodule phi)⟩ :
          Lp E 2 (mu.restrict Omega)) := by
  let _ : Fact (1 ≤ pstar) := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  rw [coe_w1p0ToD1p0L]; apply Lp.ext
  filter_upwards [coeFn_posPartGradLp hexp (ofTestFunctionₗ mu Omega 2 phi),
    W1p.gradient_posPart_ae (by simp) (W1p.ofTestFunctionₗ mu Omega 2 phi),
    testFunctionLp_apply_ae (mu := mu) pstar phi,
    testFunctionLp_apply_ae (mu := mu) 2 phi] with x h1 h2 h3 h4
  rw [h1, h2, sobolevEmbeddingL_ofTestFunctionₗ hpstar hexp, coe_ofTestFunctionₗ,
    W1p.value_ofTestFunctionₗ, W1p.gradient_ofTestFunctionₗ]
  by_cases hx : 0 < (phi : E → ℝ) x
  · rw [indicator_of_mem (show 0 < testFunctionLp pstar phi x by rwa [h3]),
      indicator_of_mem (show 0 < testFunctionLp 2 phi x by rwa [h4])]
  · rw [indicator_of_notMem (show ¬ 0 < testFunctionLp pstar phi x by rwa [h3]),
      indicator_of_notMem (show ¬ 0 < testFunctionLp 2 phi x by rwa [h4])]

private theorem posPartGradLp_mem_d1p0Submodule (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹) (u : D1p0 mu Omega 2) :
    posPartGradLp hexp u ∈ (d1p0Submodule mu Omega 2 : Set _) :=
  (denseRange_ofTestFunctionₗ (mu := mu) (Omega := Omega) (p := 2)).induction_on u
    ((d1p0Submodule mu Omega 2).isClosed.preimage (continuous_posPartGradLp hpstar hexp))
    fun phi ↦ Set.mem_preimage.2 <|
      (posPartGradLp_ofTestFunctionₗ (mu := mu) hpstar hexp phi).symm ▸
        (w1p0ToD1p0L (mu := mu) (Omega := Omega) _).2

/-- Positive-part operator `u⁺` on `D^{1,2}_0(Ω, μ)` for `p⋆ ≠ ∞` and
`p⋆⁻¹ + (finrank ℝ E)⁻¹ = 2⁻¹`. -/
def posPart (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹)
    (u : D1p0 mu Omega 2) : D1p0 mu Omega 2 :=
  ⟨posPartGradLp hexp u, posPartGradLp_mem_d1p0Submodule hpstar hexp u⟩

/-- Negative-part operator `u⁻ = (-u)⁺` on `D^{1,2}_0(Ω, μ)`. -/
def negPart (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹)
    (u : D1p0 mu Omega 2) : D1p0 mu Omega 2 :=
  posPart hpstar hexp (-u)

/-- Definitional formula for `TauCeti.D1p0.negPart`. -/
theorem negPart_def (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹) (u : D1p0 mu Omega 2) :
    negPart hpstar hexp u = posPart hpstar hexp (-u) := (rfl)

/-- Modulus operator `|u| = u⁺ + u⁻` on `D^{1,2}_0(Ω, μ)`. -/
def abs (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹)
    (u : D1p0 mu Omega 2) : D1p0 mu Omega 2 :=
  posPart hpstar hexp u + negPart hpstar hexp u

/-- Definitional formula for `TauCeti.D1p0.abs`. -/
theorem abs_def (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹) (u : D1p0 mu Omega 2) :
    abs hpstar hexp u = posPart hpstar hexp u + negPart hpstar hexp u := (rfl)

/-- Norm continuity of `TauCeti.D1p0.posPart` on `D^{1,2}_0(Ω, μ)`. -/
theorem continuous_posPart (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹) :
    Continuous (posPart (mu := mu) (Omega := Omega) hpstar hexp) :=
  continuous_induced_rng.2 (continuous_posPartGradLp hpstar hexp)

/-- Norm continuity of `TauCeti.D1p0.negPart` on `D^{1,2}_0(Ω, μ)`. -/
theorem continuous_negPart (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹) :
    Continuous (negPart (mu := mu) (Omega := Omega) hpstar hexp) :=
  ((continuous_posPart hpstar hexp).comp continuous_neg).congr
    fun u ↦ (negPart_def hpstar hexp u).symm

/-- Norm continuity of `TauCeti.D1p0.abs` on `D^{1,2}_0(Ω, μ)`. -/
theorem continuous_abs (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹) :
    Continuous (abs (mu := mu) (Omega := Omega) hpstar hexp) :=
  ((continuous_posPart hpstar hexp).add (continuous_negPart hpstar hexp)).congr
    fun u ↦ (abs_def hpstar hexp u).symm

/-- Recorded gradient of `posPart` almost everywhere on `Ω`. -/
theorem coe_posPart_ae (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹) (u : D1p0 mu Omega 2) :
    ((posPart hpstar hexp u : Lp E 2 (mu.restrict Omega)) : E → E) =ᵐ[mu.restrict Omega]
      {y | 0 < sobolevEmbeddingL hexp u y}.indicator (u : Lp E 2 (mu.restrict Omega)) :=
  coeFn_posPartGradLp hexp u

/-- Recorded gradient of `negPart` almost everywhere on `Ω`. -/
theorem coe_negPart_ae (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹) (u : D1p0 mu Omega 2) :
    ((negPart hpstar hexp u : Lp E 2 (mu.restrict Omega)) : E → E) =ᵐ[mu.restrict Omega]
      fun x ↦ -({y | sobolevEmbeddingL hexp u y < 0}.indicator
        (u : Lp E 2 (mu.restrict Omega)) x) := by
  let _ : Fact (1 ≤ pstar) := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  rw [negPart_def]
  have hfneg : (sobolevEmbeddingL hexp (-u) : E → ℝ) =ᵐ[mu.restrict Omega]
      fun x ↦ -sobolevEmbeddingL hexp u x :=
    map_neg (sobolevEmbeddingL hexp) u ▸ Lp.coeFn_neg (sobolevEmbeddingL hexp u)
  filter_upwards [coe_posPart_ae hpstar hexp (-u), hfneg,
    Lp.coeFn_neg (u : Lp E 2 (mu.restrict Omega))] with x hx hfx hgx
  rw [hx]
  by_cases hlt : sobolevEmbeddingL hexp u x < 0
  · rw [indicator_of_mem (show 0 < sobolevEmbeddingL hexp (-u) x by linarith [hfx]),
      indicator_of_mem hlt, Submodule.coe_neg, hgx, Pi.neg_apply]
  · rw [indicator_of_notMem (show ¬ 0 < sobolevEmbeddingL hexp (-u) x by linarith [hfx]),
      indicator_of_notMem hlt, neg_zero]

private theorem sobolevEmbeddingL_posPart_eq_lpPosPart [Fact (1 ≤ pstar)] (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹) (u : D1p0 mu Omega 2) :
    sobolevEmbeddingL hexp (posPart hpstar hexp u) = Lp.posPart (sobolevEmbeddingL hexp u) := by
  refine (denseRange_ofTestFunctionₗ (mu := mu) (Omega := Omega) (p := 2)).induction_on u
    (isClosed_eq ((sobolevEmbeddingL hexp).continuous.comp (continuous_posPart hpstar hexp))
      (Lp.continuous_posPart.comp (sobolevEmbeddingL hexp).continuous)) fun phi ↦ ?_
  have hphi : posPart hpstar hexp (ofTestFunctionₗ mu Omega 2 phi) =
      w1p0ToD1p0L ⟨W1p.posPart (by simp) (W1p.ofTestFunctionₗ mu Omega 2 phi),
        W1p.posPart_mem_w1p0Submodule (by simp) (W1p.ofTestFunctionₗ_mem_w1p0Submodule phi)⟩ :=
    Subtype.ext (posPartGradLp_ofTestFunctionₗ hpstar hexp phi)
  rw [hphi, sobolevEmbeddingL_w1p0ToD1p0L hpstar hexp,
    sobolevEmbeddingL_ofTestFunctionₗ hpstar hexp]; apply Lp.ext
  filter_upwards [W1p0.coeFn_sobolevEmbeddingL hpstar hexp
      ⟨W1p.posPart (by simp) (W1p.ofTestFunctionₗ mu Omega 2 phi),
        W1p.posPart_mem_w1p0Submodule (by simp) (W1p.ofTestFunctionₗ_mem_w1p0Submodule phi)⟩,
    Lp.coeFn_posPart (W1p.value (W1p.ofTestFunctionₗ mu Omega 2 phi)),
    Lp.coeFn_posPart (testFunctionLp (mu := mu) pstar phi),
    testFunctionLp_apply_ae (mu := mu) 2 phi,
    testFunctionLp_apply_ae (mu := mu) pstar phi] with x h1 h2 h3 h4 h5
  rw [h1, W1p.value_posPart, h2, h3, W1p.value_ofTestFunctionₗ, h4, h5]

/-- Pointwise a.e. value of `sobolevEmbeddingL` on `posPart`. -/
theorem sobolevEmbeddingL_posPart_ae (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹) (u : D1p0 mu Omega 2) :
    (sobolevEmbeddingL hexp (posPart hpstar hexp u) : E → ℝ) =ᵐ[mu.restrict Omega]
      fun x ↦ max (sobolevEmbeddingL hexp u x) 0 := by
  let _ : Fact (1 ≤ pstar) := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  rw [sobolevEmbeddingL_posPart_eq_lpPosPart hpstar hexp u]; exact Lp.coeFn_posPart _

/-- Pointwise a.e. value of `sobolevEmbeddingL` on `negPart`. -/
theorem sobolevEmbeddingL_negPart_ae (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹) (u : D1p0 mu Omega 2) :
    (sobolevEmbeddingL hexp (negPart hpstar hexp u) : E → ℝ) =ᵐ[mu.restrict Omega]
      fun x ↦ max (-sobolevEmbeddingL hexp u x) 0 := by
  let _ : Fact (1 ≤ pstar) := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  rw [negPart_def]
  filter_upwards [sobolevEmbeddingL_posPart_ae hpstar hexp (-u),
    map_neg (sobolevEmbeddingL hexp) u ▸ Lp.coeFn_neg (sobolevEmbeddingL hexp u)] with x hx hfx
  rw [hx, hfx, Pi.neg_apply]

/-- Pointwise a.e. value of `sobolevEmbeddingL` on `abs`. -/
theorem sobolevEmbeddingL_abs_ae (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹) (u : D1p0 mu Omega 2) :
    (sobolevEmbeddingL hexp (abs hpstar hexp u) : E → ℝ) =ᵐ[mu.restrict Omega]
      fun x ↦ |sobolevEmbeddingL hexp u x| := by
  let _ : Fact (1 ≤ pstar) := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  rw [abs_def, map_add]
  filter_upwards [Lp.coeFn_add (sobolevEmbeddingL hexp (posPart hpstar hexp u))
      (sobolevEmbeddingL hexp (negPart hpstar hexp u)),
    sobolevEmbeddingL_posPart_ae hpstar hexp u,
    sobolevEmbeddingL_negPart_ae hpstar hexp u] with x hadd hp hn
  rw [hadd, Pi.add_apply, hp, hn]
  rcases le_total (sobolevEmbeddingL hexp u x) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), zero_add, abs_of_nonpos h]
  · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), add_zero, abs_of_nonneg h]

/-- Positive part of `0` in `D^{1,2}_0(Ω, μ)`. -/
@[simp]
theorem posPart_zero (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹) :
    posPart hpstar hexp (0 : D1p0 mu Omega 2) = 0 := by
  let _ : Fact (1 ≤ pstar) := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  apply sobolevEmbeddingL_injective hpstar hexp; rw [map_zero]; apply Lp.ext
  filter_upwards [sobolevEmbeddingL_posPart_ae hpstar hexp (0 : D1p0 mu Omega 2),
    Lp.coeFn_zero ℝ pstar (mu.restrict Omega)] with x hx h0
  rw [hx, map_zero, h0, Pi.zero_apply, max_self]

/-- Negative part of `0` in `D^{1,2}_0(Ω, μ)`. -/
@[simp]
theorem negPart_zero (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹) :
    negPart hpstar hexp (0 : D1p0 mu Omega 2) = 0 := by
  rw [negPart_def, neg_zero, posPart_zero]

/-- Modulus of `0` in `D^{1,2}_0(Ω, μ)`. -/
@[simp]
theorem abs_zero (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹) :
    abs hpstar hexp (0 : D1p0 mu Omega 2) = 0 := by
  rw [abs_def, posPart_zero, negPart_zero, add_zero]

/-- Positive part of `-u` equals `negPart u`. -/
theorem posPart_neg (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹) (u : D1p0 mu Omega 2) :
    posPart hpstar hexp (-u) = negPart hpstar hexp u := (negPart_def hpstar hexp u).symm

/-- Negative part of `-u` equals `posPart u`. -/
theorem negPart_neg (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹) (u : D1p0 mu Omega 2) :
    negPart hpstar hexp (-u) = posPart hpstar hexp u := by rw [negPart_def, neg_neg]

/-- Evenness `|-u| = |u|` in `D^{1,2}_0(Ω, μ)`. -/
@[simp]
theorem abs_neg (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹) (u : D1p0 mu Omega 2) :
    abs hpstar hexp (-u) = abs hpstar hexp u := by
  rw [abs_def, posPart_neg, negPart_neg, add_comm, ← abs_def]

/-- Jordan decomposition `u⁺ - u⁻ = u` in `D^{1,2}_0(Ω, μ)`. -/
@[simp]
theorem posPart_sub_negPart (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹) (u : D1p0 mu Omega 2) :
    posPart hpstar hexp u - negPart hpstar hexp u = u := by
  let _ : Fact (1 ≤ pstar) := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  apply sobolevEmbeddingL_injective hpstar hexp; rw [map_sub]; apply Lp.ext
  filter_upwards [Lp.coeFn_sub (sobolevEmbeddingL hexp (posPart hpstar hexp u))
      (sobolevEmbeddingL hexp (negPart hpstar hexp u)),
    sobolevEmbeddingL_posPart_ae hpstar hexp u,
    sobolevEmbeddingL_negPart_ae hpstar hexp u] with x hsub hp hn
  rw [hsub, Pi.sub_apply, hp, hn]
  rcases le_total (sobolevEmbeddingL hexp u x) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring

/-- Dirichlet orthogonality `⟪u⁺, u⁻⟫_ℝ = 0` in `D^{1,2}_0(Ω, μ)`. -/
theorem inner_posPart_negPart (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹) (u : D1p0 mu Omega 2) :
    ⟪posPart hpstar hexp u, negPart hpstar hexp u⟫_ℝ = 0 := by
  rw [inner_def]; refine (integral_congr_ae ?_).trans (integral_zero _ _)
  filter_upwards [coe_posPart_ae hpstar hexp u, coe_negPart_ae hpstar hexp u] with x hp hn
  rw [hp, hn]
  by_cases hpos : 0 < sobolevEmbeddingL hexp u x
  · rw [indicator_of_notMem
        (show x ∉ {y | sobolevEmbeddingL hexp u y < 0} from not_lt.mpr hpos.le),
      neg_zero, inner_zero_right]
  · rw [indicator_of_notMem hpos, inner_zero_left]

@[simp]
theorem inner_coe_posPart_negPart (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹) (u : D1p0 mu Omega 2) :
    ⟪(posPart hpstar hexp u : Lp E 2 (mu.restrict Omega)),
      (negPart hpstar hexp u : Lp E 2 (mu.restrict Omega))⟫_ℝ = 0 :=
  inner_posPart_negPart hpstar hexp u

/-- Orthogonal Dirichlet energy decomposition `‖u‖² = ‖u⁺‖² + ‖u⁻‖²` in `D^{1,2}_0(Ω, μ)`. -/
theorem norm_sq_eq_norm_posPart_sq_add_norm_negPart_sq (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹) (u : D1p0 mu Omega 2) :
    ‖u‖ ^ 2 = ‖posPart hpstar hexp u‖ ^ 2 + ‖negPart hpstar hexp u‖ ^ 2 := by
  conv_lhs => rw [← posPart_sub_negPart hpstar hexp u]
  rw [norm_sub_sq_real, inner_posPart_negPart, mul_zero, sub_zero]

/-- Modulus isometry `‖|u|‖ = ‖u‖` in `D^{1,2}_0(Ω, μ)`. -/
theorem norm_abs (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹) (u : D1p0 mu Omega 2) :
    ‖abs hpstar hexp u‖ = ‖u‖ := by
  have hsq : ‖abs hpstar hexp u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [abs_def, norm_add_sq_real, inner_posPart_negPart, mul_zero, add_zero,
      ← norm_sq_eq_norm_posPart_sq_add_norm_negPart_sq]
  nlinarith [norm_nonneg (abs hpstar hexp u), norm_nonneg u]

@[simp]
theorem norm_coe_abs (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹) (u : D1p0 mu Omega 2) :
    ‖(abs hpstar hexp u : Lp E 2 (mu.restrict Omega))‖ =
      ‖(u : Lp E 2 (mu.restrict Omega))‖ :=
  norm_abs hpstar hexp u

/-- Zero extension commutes with `posPart`. -/
theorem extendByZeroₗᵢ_posPart (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹)
    (hsub : Omega₁ ≤ Omega₂) (u : D1p0 mu Omega₁ 2) :
    extendByZeroₗᵢ hsub (posPart hpstar hexp u) =
      posPart hpstar hexp (extendByZeroₗᵢ hsub u) := by
  let _ : Fact (1 ≤ pstar) := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  apply sobolevEmbeddingL_injective hpstar hexp; apply Lp.ext
  filter_upwards [sobolevEmbeddingL_extendByZeroₗᵢ_ae hpstar hexp hsub (posPart hpstar hexp u),
    ae_restrict_of_ae ((ae_eq_restrict_iff_indicator_ae_eq Omega₁.isOpen.measurableSet).1
      (sobolevEmbeddingL_posPart_ae hpstar hexp u)),
    sobolevEmbeddingL_posPart_ae hpstar hexp (extendByZeroₗᵢ hsub u),
    sobolevEmbeddingL_extendByZeroₗᵢ_ae hpstar hexp hsub u] with x h1 h2 h3 h4
  rw [h1, h3, h4]
  by_cases hx : x ∈ (Omega₁ : Set E)
  · rw [indicator_of_mem hx, indicator_of_mem hx] at h2 ⊢; rw [h2]
  · simp [indicator_of_notMem hx]

/-- Linear-isometry action commutes with `posPart`. -/
theorem compLinearIsometryEquiv_posPart (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹)
    (Q : E ≃ₗᵢ[ℝ] E) (hQ : MapsTo Q Omega Omega) (hQ' : MapsTo Q.symm Omega Omega)
    (u : D1p0 mu Omega 2) :
    compLinearIsometryEquiv Q hQ hQ' (posPart hpstar hexp u) =
      posPart hpstar hexp (compLinearIsometryEquiv Q hQ hQ' u) := by
  let _ : Fact (1 ≤ pstar) := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  apply sobolevEmbeddingL_injective hpstar hexp; apply Lp.ext
  filter_upwards [sobolevEmbeddingL_compLinearIsometryEquiv_ae hpstar hexp Q hQ hQ'
      (posPart hpstar hexp u),
    (measurePreserving_restrict_lie Q hQ hQ').quasiMeasurePreserving.ae_eq_comp
      (sobolevEmbeddingL_posPart_ae hpstar hexp u),
    sobolevEmbeddingL_posPart_ae hpstar hexp (compLinearIsometryEquiv Q hQ hQ' u),
    sobolevEmbeddingL_compLinearIsometryEquiv_ae hpstar hexp Q hQ hQ' u] with x h1 h2 h3 h4
  simp only [Function.comp_apply] at h2; rw [h1, h2, h3, h4]

end LatticeD120

/-! ### 4. Local subcritical Rellich--Kondrachov compactness on `D^{1,2}_0(E, μ)` -/

section LocalCompactness

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {pstar : ENNReal}

private theorem norm_toW1pOfBounded_le (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹)
    {V : Opens E} (hV : V ≤ ⊤) (hVb : IsBounded (V : Set E)) (u : D1p0 mu ⊤ 2) :
    ‖toW1pOfBounded hpstar hexp hV hVb u‖ ≤
      ((mu.restrict V univ ^ (1 / (2 : ℝ≥0∞).toReal - 1 / pstar.toReal)).toReal *
        SNormLESNormFDerivOfEqConst ℝ mu (2 : ℝ≥0∞).toReal + 1) * ‖u‖ := by
  let _ : Fact (1 ≤ pstar) := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  let _ : IsFiniteMeasure (mu.restrict V) := isFiniteMeasure_restrict.2 hVb.measure_lt_top.ne
  have hr : (2 : ℝ≥0∞) ≤ pstar := (two_lt_pstar_of_hexp2 hexp).le
  have hβ : 0 ≤ 1 / (2 : ℝ≥0∞).toReal - 1 / pstar.toReal := by
    have h := one_sub_two_div_toReal_nonneg hr
    rw [div_eq_mul_inv] at h
    simp only [ENNReal.toReal_ofNat, one_div]
    linarith
  have hmeas : mu.restrict V ≤ (1 : ENNReal) • mu.restrict (⊤ : Opens E) := by
    simpa only [one_smul] using Measure.restrict_mono_set mu (SetLike.coe_subset_coe.mpr hV)
  let fV : Lp ℝ pstar (mu.restrict V) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) hmeas (sobolevEmbeddingL hexp u)
  have hfV : ‖fV‖ ≤ ‖sobolevEmbeddingL hexp u‖ := by
    have hop : ‖Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := pstar)
        (μ := mu.restrict V) (ν := mu.restrict (⊤ : Opens E)) (c := 1) (by simp) hmeas‖ ≤ 1 := by
      simpa only [ENNReal.toReal_one, Real.one_rpow] using
        Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℝ) (p := pstar) (c := 1) (by simp) hmeas
    simpa only [one_mul] using (Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) hmeas).le_of_opNorm_le
      hop (sobolevEmbeddingL hexp u)
  have hval : ‖W1p.value (toW1pOfBounded hpstar hexp hV hVb u)‖ ≤
      (mu.restrict V univ ^ (1 / (2 : ℝ≥0∞).toReal - 1 / pstar.toReal)).toReal *
        SNormLESNormFDerivOfEqConst ℝ mu (2 : ℝ≥0∞).toReal * ‖u‖ := by
    rw [toW1pOfBounded, W1p.value_mk, Lp.norm_def]
    have hle : eLpNorm fV 2 (mu.restrict V) ≤
        eLpNorm fV pstar (mu.restrict V) *
          mu.restrict V univ ^ (1 / (2 : ℝ≥0∞).toReal - 1 / pstar.toReal) :=
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ hr (Lp.aestronglyMeasurable fV)
    have hfin : eLpNorm fV pstar (mu.restrict V) *
        mu.restrict V univ ^ (1 / (2 : ℝ≥0∞).toReal - 1 / pstar.toReal) ≠ ∞ :=
      ENNReal.mul_ne_top (Lp.eLpNorm_lt_top fV).ne
        (ENNReal.rpow_ne_top_of_nonneg hβ (measure_ne_top _ _))
    have h1 : (eLpNorm fV 2 (mu.restrict V)).toReal ≤
        (mu.restrict V univ ^ (1 / (2 : ℝ≥0∞).toReal - 1 / pstar.toReal)).toReal * ‖fV‖ := by
      rw [Lp.norm_def, mul_comm]
      simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono hfin hle
    exact h1.trans <| (mul_le_mul_of_nonneg_left
      (hfV.trans (norm_sobolevEmbeddingL_le hpstar hexp u)) ENNReal.toReal_nonneg).trans_eq
        (mul_assoc _ _ _).symm
  have hgrad : ‖W1p.gradient (toW1pOfBounded hpstar hexp hV hVb u)‖ ≤ ‖u‖ := by
    rw [toW1pOfBounded, W1p.gradient_mk]
    have hop : ‖Lp.LpToLpOfMeasureLeSMul (E := E) (p := 2)
        (μ := mu.restrict V) (ν := mu.restrict (⊤ : Opens E)) (c := 1) (by simp) hmeas‖ ≤ 1 := by
      simpa only [ENNReal.toReal_one, Real.one_rpow] using
        Lp.norm_LpToLpOfMeasureLeSMul_le (E := E) (p := 2) (c := 1) (by simp) hmeas
    simpa only [one_mul, Submodule.norm_coe] using
      (Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) hmeas).le_of_opNorm_le
        hop (u : Lp E 2 (mu.restrict (⊤ : Opens E)))
  calc ‖toW1pOfBounded hpstar hexp hV hVb u‖
      ≤ ‖W1p.value (toW1pOfBounded hpstar hexp hV hVb u)‖ +
          ‖W1p.gradient (toW1pOfBounded hpstar hexp hV hVb u)‖ :=
        W1p.norm_le_norm_value_add_norm_gradient _
    _ ≤ _ := by linarith

private def cutoffToW1p0BallL (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹)
    (x₀ : E) {R : ℝ} (hR : 0 < R) :
    D1p0 mu ⊤ 2 →L[ℝ] W1p0 mu ⟨ball x₀ (2 * R), isOpen_ball⟩ 2 := by
  let B₂ : Opens E := ⟨ball x₀ (2 * R), isOpen_ball⟩
  have hsub : closedBall x₀ R ⊆ (B₂ : Set E) := closedBall_subset_ball (by linarith)
  have hc := (isCompact_closedBall x₀ R).exists_contDiff_cutoff_with_bounds isOpen_ball hsub
  have hspec := hc.choose_spec.choose_spec
  set ψ : E → ℝ := hc.choose
  set M : ℝ := hc.choose_spec.choose
  obtain ⟨hψ, -, -, hψc, hψB, hM, hψM, hgM⟩ := hspec
  let C₀ : ℝ := (mu.restrict B₂ univ ^ (1 / (2 : ℝ≥0∞).toReal - 1 / pstar.toReal)).toReal *
    SNormLESNormFDerivOfEqConst ℝ mu (2 : ℝ≥0∞).toReal + 1
  have hmem (u : D1p0 mu ⊤ 2) :
      W1p.contDiffSMul ψ hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x)
        (toW1pOfBounded hpstar hexp (le_top : B₂ ≤ ⊤) isBounded_ball u) ∈
        w1p0Submodule mu B₂ 2 := by
    apply W1p.mem_w1p0Submodule_of_isCompact (by simp) hψc hψB
    filter_upwards [W1p.value_contDiffSMul_ae hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x)
      (toW1pOfBounded hpstar hexp (le_top : B₂ ≤ ⊤) isBounded_ball u)] with x hx hxs
    rw [hx, image_eq_zero_of_notMem_tsupport hxs, zero_smul]
  have hadd (u v : D1p0 mu ⊤ 2) :
      toW1pOfBounded hpstar hexp (le_top : B₂ ≤ ⊤) isBounded_ball (u + v) =
        toW1pOfBounded hpstar hexp (le_top : B₂ ≤ ⊤) isBounded_ball u +
          toW1pOfBounded hpstar hexp (le_top : B₂ ≤ ⊤) isBounded_ball v := by
    let _ : Fact (1 ≤ pstar) := Fact.mk (one_le_of_inv_add_eq_inv hexp)
    apply W1p.ext_value; apply Lp.ext
    filter_upwards [value_toW1pOfBounded_ae hpstar hexp (le_top : B₂ ≤ ⊤) isBounded_ball (u + v),
      W1p.value_add_ae (toW1pOfBounded hpstar hexp (le_top : B₂ ≤ ⊤) isBounded_ball u)
        (toW1pOfBounded hpstar hexp (le_top : B₂ ≤ ⊤) isBounded_ball v),
      value_toW1pOfBounded_ae hpstar hexp (le_top : B₂ ≤ ⊤) isBounded_ball u,
      value_toW1pOfBounded_ae hpstar hexp (le_top : B₂ ≤ ⊤) isBounded_ball v,
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr (le_top : B₂ ≤ ⊤))
        (map_add (sobolevEmbeddingL hexp) u v ▸
          Lp.coeFn_add (sobolevEmbeddingL hexp u) (sobolevEmbeddingL hexp v))]
      with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
  have hsmul_lin (c : ℝ) (u : D1p0 mu ⊤ 2) :
      toW1pOfBounded hpstar hexp (le_top : B₂ ≤ ⊤) isBounded_ball (c • u) =
        c • toW1pOfBounded hpstar hexp (le_top : B₂ ≤ ⊤) isBounded_ball u := by
    let _ : Fact (1 ≤ pstar) := Fact.mk (one_le_of_inv_add_eq_inv hexp)
    apply W1p.ext_value; apply Lp.ext
    filter_upwards [value_toW1pOfBounded_ae hpstar hexp (le_top : B₂ ≤ ⊤) isBounded_ball (c • u),
      W1p.value_smul_ae c (toW1pOfBounded hpstar hexp (le_top : B₂ ≤ ⊤) isBounded_ball u),
      value_toW1pOfBounded_ae hpstar hexp (le_top : B₂ ≤ ⊤) isBounded_ball u,
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr (le_top : B₂ ≤ ⊤))
        (map_smul (sobolevEmbeddingL hexp) c u ▸
          Lp.coeFn_smul c (sobolevEmbeddingL hexp u))]
      with x h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply]
  exact LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨_, hmem u⟩
      map_add' := fun u v ↦ Subtype.ext <| by
        change W1p.contDiffSMul ψ hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x)
            (toW1pOfBounded hpstar hexp (le_top : B₂ ≤ ⊤) isBounded_ball (u + v)) =
          W1p.contDiffSMul ψ hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x)
            (toW1pOfBounded hpstar hexp (le_top : B₂ ≤ ⊤) isBounded_ball u) +
          W1p.contDiffSMul ψ hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x)
            (toW1pOfBounded hpstar hexp (le_top : B₂ ≤ ⊤) isBounded_ball v)
        rw [hadd u v, ← W1p.contDiffSMulL_apply, map_add, W1p.contDiffSMulL_apply,
          W1p.contDiffSMulL_apply]
      map_smul' := fun c u ↦ Subtype.ext <| by
        change W1p.contDiffSMul ψ hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x)
            (toW1pOfBounded hpstar hexp (le_top : B₂ ≤ ⊤) isBounded_ball (c • u)) =
          c • W1p.contDiffSMul ψ hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x)
            (toW1pOfBounded hpstar hexp (le_top : B₂ ≤ ⊤) isBounded_ball u)
        rw [hsmul_lin c u, ← W1p.contDiffSMulL_apply, map_smul, W1p.contDiffSMulL_apply] }
    (2 * M * C₀) fun u ↦ by
      refine (W1p.norm_contDiffSMul_le hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x)
        (toW1pOfBounded hpstar hexp (le_top : B₂ ≤ ⊤) isBounded_ball u)).trans ?_
      exact (mul_le_mul_of_nonneg_left
        (norm_toW1pOfBounded_le hpstar hexp (le_top : B₂ ≤ ⊤) isBounded_ball u)
        (mul_nonneg zero_le_two hM)).trans_eq (by ring)

private theorem value_cutoffToW1p0BallL_ae (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹)
    (x₀ : E) {R : ℝ} (hR : 0 < R) (u : D1p0 mu ⊤ 2) :
    (W1p.value (cutoffToW1p0BallL hpstar hexp x₀ hR u :
      W1p mu ⟨ball x₀ (2 * R), isOpen_ball⟩ 2) : E → ℝ) =ᵐ[mu.restrict (ball x₀ R)]
      (sobolevEmbeddingL hexp u : E → ℝ) := by
  let B₂ : Opens E := ⟨ball x₀ (2 * R), isOpen_ball⟩
  have hsub : closedBall x₀ R ⊆ (B₂ : Set E) := closedBall_subset_ball (by linarith)
  have hc := (isCompact_closedBall x₀ R).exists_contDiff_cutoff_with_bounds isOpen_ball hsub
  obtain ⟨hψ, -, hψ1, -, -, hM, hψM, hgM⟩ := hc.choose_spec.choose_spec
  have hB₁B₂ : ball x₀ R ⊆ (B₂ : Set E) := ball_subset_closedBall.trans hsub
  have hsmul := ae_restrict_of_ae_restrict_of_subset hB₁B₂
    (W1p.value_contDiffSMul_ae hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x)
      (toW1pOfBounded hpstar hexp (le_top : B₂ ≤ ⊤) isBounded_ball u))
  have hval := ae_restrict_of_ae_restrict_of_subset hB₁B₂
    (value_toW1pOfBounded_ae hpstar hexp (le_top : B₂ ≤ ⊤) isBounded_ball u)
  filter_upwards [hsmul, hval, ae_restrict_mem isOpen_ball.measurableSet] with x hx1 hx2 hxB
  have hψx : hc.choose x = 1 := interior_subset (hψ1 (ball_subset_closedBall hxB))
  change W1p.value (W1p.contDiffSMul hc.choose hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x)
    (toW1pOfBounded hpstar hexp (le_top : B₂ ≤ ⊤) isBounded_ball u)) x = _
  rw [hx1, hψx, one_smul, hx2]

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem subcritical_inv_lt (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹)
    {q : ℝ≥0∞} (hq : q < pstar) :
    (2 : ℝ≥0∞)⁻¹ < q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ := by
  rw [← hexp]
  exact ENNReal.add_lt_add_right
    (ENNReal.inv_ne_top.2 <| Nat.cast_ne_zero.2 <|
      ne_zero_of_inv_add_inv_eq_inv (by norm_num) hexp)
    (ENNReal.inv_lt_inv.2 hq)

/-- Local subcritical Sobolev embedding `D^{1,2}_0(E, μ) →L[ℝ] L^q(B_R(x₀), μ)` for `1 ≤ q < p⋆`
and `R > 0`, agreeing `μ`-almost everywhere on `B_R(x₀)` with `sobolevEmbeddingL`. -/
def localSubcriticalEmbeddingL (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q < pstar) (x₀ : E) {R : ℝ} (hR : 0 < R) :
    D1p0 mu ⊤ 2 →L[ℝ] Lp ℝ q (mu.restrict (ball x₀ R)) :=
  let _ : Nontrivial E := nontrivial_of_hexp2 hexp
  let B₂ : Opens E := ⟨ball x₀ (2 * R), isOpen_ball⟩
  have hsub : ball x₀ R ⊆ (B₂ : Set E) := ball_subset_ball (by linarith)
  have hmeas : mu.restrict (ball x₀ R) ≤ (1 : ENNReal) • mu.restrict (B₂ : Set E) := by
    simpa only [one_smul] using Measure.restrict_mono_set mu hsub
  (Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) hmeas).comp
    ((W1p0.subcriticalEmbeddingL (Omega := B₂) (by simp) hq.ne_top
      (subcritical_inv_lt hexp hq) isBounded_ball).comp
        (cutoffToW1p0BallL hpstar hexp x₀ hR))

/-- `TauCeti.D1p0.localSubcriticalEmbeddingL` agrees `μ`-almost everywhere on `B_R(x₀)` with
`TauCeti.D1p0.sobolevEmbeddingL`. -/
theorem coeFn_localSubcriticalEmbeddingL_ae (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q < pstar) (x₀ : E) {R : ℝ} (hR : 0 < R)
    (u : D1p0 mu ⊤ 2) :
    (localSubcriticalEmbeddingL hpstar hexp hq x₀ hR u : E → ℝ) =ᵐ[mu.restrict (ball x₀ R)]
      (sobolevEmbeddingL hexp u : E → ℝ) := by
  let _ : Nontrivial E := nontrivial_of_hexp2 hexp
  let B₂ : Opens E := ⟨ball x₀ (2 * R), isOpen_ball⟩
  have hsub : ball x₀ R ⊆ (B₂ : Set E) := ball_subset_ball (by linarith)
  have hmeas : mu.restrict (ball x₀ R) ≤ (1 : ENNReal) • mu.restrict (B₂ : Set E) := by
    simpa only [one_smul] using Measure.restrict_mono_set mu hsub
  rw [localSubcriticalEmbeddingL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  exact EventuallyEq.trans (Lp.coeFn_LpToLpOfMeasureLeSMul (by simp) hmeas _) <|
    EventuallyEq.trans
      (ae_restrict_of_ae_restrict_of_subset hsub
        (W1p0.coeFn_subcriticalEmbeddingL (Omega := B₂) (by simp) hq.ne_top
          (subcritical_inv_lt hexp hq) isBounded_ball _))
      (value_cutoffToW1p0BallL_ae hpstar hexp x₀ hR u)

/-- **Local subcritical Rellich--Kondrachov compactness on `D^{1,2}_0(E, μ)`**: for `1 ≤ q < p⋆`
and `R > 0`, `TauCeti.D1p0.localSubcriticalEmbeddingL` is a compact operator. -/
theorem isCompactOperator_localSubcriticalEmbeddingL (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q < pstar) (x₀ : E) {R : ℝ} (hR : 0 < R) :
    IsCompactOperator (localSubcriticalEmbeddingL (mu := mu) hpstar hexp hq x₀ hR) := by
  let _ : Nontrivial E := nontrivial_of_hexp2 hexp
  let B₂ : Opens E := ⟨ball x₀ (2 * R), isOpen_ball⟩
  rw [localSubcriticalEmbeddingL]
  exact ((W1p0.isCompactOperator_subcriticalEmbeddingL (mu := mu) (Omega := B₂)
    (by simp) hq.ne_top (subcritical_inv_lt hexp hq) isBounded_ball).comp_clm _).clm_comp _

private theorem tendsto_of_isCompactOperator_of_weak {H Y : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {T : H →L[ℝ] Y} (hT : IsCompactOperator T)
    {u : ℕ → H} {u₀ : H} (hw : ∀ v : H, Tendsto (fun k ↦ ⟪u k, v⟫_ℝ) atTop (𝓝 ⟪u₀, v⟫_ℝ)) :
    Tendsto (fun k ↦ T (u k)) atTop (𝓝 (T u₀)) := by
  have hbdd_pt : ∀ v : H, ∃ C : ℝ, ∀ k : ℕ, ‖innerSL ℝ (u k) v‖ ≤ C := fun v ↦
    let ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ (hw v)).exists_norm_le
    ⟨C, fun k ↦ hC _ ⟨k, rfl⟩⟩
  obtain ⟨M, hM⟩ := banach_steinhaus hbdd_pt
  have huM : ∀ k : ℕ, ‖u k‖ ≤ M := fun k ↦ by simpa [innerSL_apply_norm] using hM k
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨y, ψ, hψ, hy⟩ := hT.exists_subseq_tendsto (u := fun k ↦ u (ns k)) fun k ↦ huM (ns k)
  refine ⟨ψ, ?_⟩
  suffices hyeq : y = T u₀ from hyeq ▸ hy
  by_contra hne
  obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector'' ℝ (y - T u₀)
  rw [RCLike.ofReal_real_eq_id, id_eq] at hℓ
  let vℓ : H := (InnerProductSpace.toDual ℝ H).symm (ℓ.comp T)
  have hvℓ (w : H) : ⟪w, vℓ⟫_ℝ = ℓ (T w) := by
    rw [real_inner_comm]
    exact DFunLike.congr_fun ((InnerProductSpace.toDual ℝ H).apply_symm_apply (ℓ.comp T)) w
  have hy' : Tendsto (fun k ↦ ℓ (T (u (ns (ψ k))))) atTop (𝓝 (ℓ y)) :=
    ((ℓ.continuous.tendsto y).comp hy).congr fun _ ↦ rfl
  have heq : ℓ y = ℓ (T u₀) := tendsto_nhds_unique hy'
    (by simpa only [Function.comp_def, hvℓ] using (hw vℓ).comp (hns.comp hψ.tendsto_atTop))
  have hnorm0 : ‖y - T u₀‖ = 0 := by rw [← hℓ, map_sub, heq, sub_self]
  exact hne (sub_eq_zero.mp (norm_eq_zero.mp hnorm0))

/-- Weakly convergent sequences in the Hilbert space `D^{1,2}_0(E, μ)` converge strongly in
`L^q(B_R(x₀), μ)` along the full sequence for every `x₀ ∈ E`, `R > 0`, and `1 ≤ q < p⋆`. -/
theorem tendsto_localSubcriticalEmbeddingL_of_weak (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q < pstar) (x₀ : E) {R : ℝ} (hR : 0 < R)
    {u : ℕ → D1p0 mu ⊤ 2} {u₀ : D1p0 mu ⊤ 2}
    (hw : ∀ v : D1p0 mu ⊤ 2, Tendsto (fun k ↦ ⟪u k, v⟫_ℝ) atTop (𝓝 ⟪u₀, v⟫_ℝ)) :
    Tendsto (fun k ↦ localSubcriticalEmbeddingL hpstar hexp hq x₀ hR (u k)) atTop
      (𝓝 (localSubcriticalEmbeddingL hpstar hexp hq x₀ hR u₀)) :=
  tendsto_of_isCompactOperator_of_weak
    (isCompactOperator_localSubcriticalEmbeddingL hpstar hexp hq x₀ hR) hw

/-- Every weakly convergent sequence in `D^{1,2}_0(E, μ)` admits a strictly monotone subsequence
whose `sobolevEmbeddingL` images converge pointwise `μ`-almost everywhere on all of `E`. -/
theorem exists_subseq_ae_tendsto_sobolevEmbeddingL_of_weak (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹)
    {u : ℕ → D1p0 mu ⊤ 2} {u₀ : D1p0 mu ⊤ 2}
    (hw : ∀ v : D1p0 mu ⊤ 2, Tendsto (fun k ↦ ⟪u k, v⟫_ℝ) atTop (𝓝 ⟪u₀, v⟫_ℝ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ x ∂mu, Tendsto (fun k ↦ sobolevEmbeddingL hexp (u (φ k)) x) atTop
        (𝓝 (sobolevEmbeddingL hexp u₀ x)) := by
  let _ : Fact (1 ≤ pstar) := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  have h1p : (1 : ℝ≥0∞) < pstar :=
    (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans_lt (two_lt_pstar_of_hexp2 hexp)
  have hex_step : ∀ (n N : ℕ), ∃ m > N,
      ‖localSubcriticalEmbeddingL hpstar hexp h1p 0 (Nat.cast_add_one_pos n) (u m) -
        localSubcriticalEmbeddingL hpstar hexp h1p 0 (Nat.cast_add_one_pos n) u₀‖ <
        (1 / 2 : ℝ) ^ n := fun n N ↦ by
    have ht := tendsto_localSubcriticalEmbeddingL_of_weak hpstar hexp h1p (0 : E)
      (Nat.cast_add_one_pos n) hw
    exact (((tendsto_iff_norm_sub_tendsto_zero.1 ht).eventually
      (gt_mem_nhds (by positivity))).and (eventually_gt_atTop N)).exists.imp
        fun m hm ↦ ⟨hm.2, hm.1⟩
  let φ : ℕ → ℕ := fun k ↦ Nat.recOn k (hex_step 0 0).choose
    (fun j prev ↦ (hex_step (j + 1) prev).choose)
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun j ↦
    (hex_step (j + 1) (φ j)).choose_spec.1
  have hφ_bound (k : ℕ) :
      ‖localSubcriticalEmbeddingL hpstar hexp h1p 0 (Nat.cast_add_one_pos k) (u (φ k)) -
        localSubcriticalEmbeddingL hpstar hexp h1p 0 (Nat.cast_add_one_pos k) u₀‖ ≤
        (1 / 2 : ℝ) ^ k := by
    cases k with
    | zero => exact (hex_step 0 0).choose_spec.2.le
    | succ j => exact (hex_step (j + 1) (φ j)).choose_spec.2.le
  refine ⟨φ, hφ_mono, ?_⟩
  have hcov : (⋃ N : ℕ, ball (0 : E) ((N : ℝ) + 1)) = univ := by
    ext x; simp only [mem_iUnion, mem_ball, dist_zero_right, mem_univ, iff_true]
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖; exact ⟨N, hN.trans (by linarith)⟩
  suffices ∀ᵐ x ∂mu.restrict (⋃ N : ℕ, ball (0 : E) ((N : ℝ) + 1)),
      Tendsto (fun k ↦ sobolevEmbeddingL hexp (u (φ k)) x) atTop
        (𝓝 (sobolevEmbeddingL hexp u₀ x)) by
    rwa [hcov, Measure.restrict_univ] at this
  rw [ae_restrict_iUnion_iff]; intro N
  let ν := mu.restrict (ball (0 : E) ((N : ℝ) + 1))
  have hν_le : ν ≤ mu.restrict (⊤ : Opens E) :=
    Measure.restrict_le_self.trans_eq (by simp [Opens.coe_top])
  have hg_smeas (k : ℕ) : AEStronglyMeasurable
      (fun x ↦ sobolevEmbeddingL hexp (u (φ k)) x - sobolevEmbeddingL hexp u₀ x) ν :=
    ((Lp.aestronglyMeasurable (sobolevEmbeddingL hexp (u (φ k)))).sub
      (Lp.aestronglyMeasurable (sobolevEmbeddingL hexp u₀))).mono_measure hν_le
  let g : ℕ → E → ℝ≥0∞ := fun k x ↦
    ‖sobolevEmbeddingL hexp (u (φ k)) x - sobolevEmbeddingL hexp u₀ x‖ₑ
  have hg_meas (k : ℕ) : AEMeasurable (g k) ν := (hg_smeas k).eNorm
  have hlint_le (k : ℕ) (hk : N ≤ k) : ∫⁻ x, g k x ∂ν ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
    have hsub : ball (0 : E) ((N : ℝ) + 1) ⊆ ball (0 : E) ((k : ℝ) + 1) :=
      ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hk 1)
    let Tk := localSubcriticalEmbeddingL (mu := mu) hpstar hexp h1p (0 : E)
      (Nat.cast_add_one_pos k)
    have hae : (fun x ↦ sobolevEmbeddingL hexp (u (φ k)) x - sobolevEmbeddingL hexp u₀ x)
        =ᵐ[mu.restrict (ball (0 : E) ((k : ℝ) + 1))]
          ((Tk (u (φ k)) - Tk u₀ : Lp ℝ 1 _) : E → ℝ) := by
      filter_upwards [coeFn_localSubcriticalEmbeddingL_ae hpstar hexp h1p (0 : E)
          (Nat.cast_add_one_pos k) (u (φ k)),
        coeFn_localSubcriticalEmbeddingL_ae hpstar hexp h1p (0 : E)
          (Nat.cast_add_one_pos k) u₀,
        Lp.coeFn_sub (Tk (u (φ k))) (Tk u₀)] with x h1 h2 h3
      rw [h3, Pi.sub_apply, h1, h2]
    calc ∫⁻ x, g k x ∂ν
        = eLpNorm (fun x ↦ sobolevEmbeddingL hexp (u (φ k)) x -
            sobolevEmbeddingL hexp u₀ x) 1 ν :=
          (eLpNorm_one_eq_lintegral_eNorm (hg_smeas k)).symm
      _ ≤ eLpNorm (fun x ↦ sobolevEmbeddingL hexp (u (φ k)) x - sobolevEmbeddingL hexp u₀ x) 1
            (mu.restrict (ball 0 ((k : ℝ) + 1))) :=
          eLpNorm_mono_measure _ (Measure.restrict_mono_set mu hsub)
      _ = eLpNorm (Tk (u (φ k)) - Tk u₀) 1 (mu.restrict (ball 0 ((k : ℝ) + 1))) :=
          eLpNorm_congr_ae hae
      _ = ENNReal.ofReal ‖Tk (u (φ k)) - Tk u₀‖ := by
          rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := ENNReal.ofReal_le_ofReal (hφ_bound k)
  have htsum_lt : (∫⁻ x, ∑' m : ℕ, g (m + N) x ∂ν) < ∞ := by
    rw [lintegral_tsum fun m ↦ hg_meas (m + N)]
    refine (tsum_le_tsum fun m ↦ hlint_le (m + N) (Nat.le_add_left N m)).trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      ((summable_geometric_two.comp_injective (add_left_injective N)).congr
        fun _ ↦ by simp [one_div])]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum fun m ↦ hg_meas (m + N))
    htsum_lt.ne] with x hx
  have htn : Tendsto (fun k ↦ g k x) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat N).1 (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [g, Function.comp_def, toReal_eNorm, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htn

end LocalCompactness

/-! ### 5. Non-vacuity witness on `ℝ³` -/

section Witness

/-- Non-vacuity witness in `D^{1,2}_0(ℝ³)`: there exists an element whose positive and negative
parts are both nonzero. -/
theorem exists_sign_changing_posPart_negPart_fin_three :
    ∃ (hexp : (6 : ℝ≥0∞)⁻¹ +
        (finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹)
      (u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin 3))) (⊤ : Opens _) 2),
      posPart ENNReal.ofNat_ne_top hexp u ≠ 0 ∧ negPart ENNReal.ofNat_ne_top hexp u ≠ 0 := by
  have hexp : (6 : ℝ≥0∞)⁻¹ + (finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
    calc (6 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹
        = (6 : ℝ≥0∞)⁻¹ + 2 * (6 : ℝ≥0∞)⁻¹ := by
          congr 1
          rw [show (6 : ℝ≥0∞) = 2 * 3 by norm_num, ENNReal.mul_inv (Or.inl two_ne_zero)
            (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
            ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
      _ = 3 * (6 : ℝ≥0∞)⁻¹ := by ring
      _ = (2 : ℝ≥0∞)⁻¹ := by
          rw [show (6 : ℝ≥0∞) = 3 * 2 by norm_num, ENNReal.mul_inv (Or.inl (by norm_num))
            (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
            ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top, one_mul]
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let l₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let ψ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ l₀ x * b x
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ := l₀.contDiff.mul b.contDiff
  let phi : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ) :=
    TestFunction.mk ψ hψ_smooth b.hasCompactSupport.mul_left (fun _ _ ↦ Opens.mem_top _)
  let u := ofTestFunctionₗ (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤ 2 phi
  let _ : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 / 2 : ℝ)
  have he₀_norm : ‖e₀‖ ≤ 1 := by simp [e₀, PiLp.norm_single]; norm_num
  have hb_pos : b e₀ = 1 := b.one_of_mem_closedBall (by simpa [b] using he₀_norm)
  have hb_neg : b (-e₀) = 1 := b.one_of_mem_closedBall (by simpa [b] using he₀_norm)
  have hψ_pos : ψ e₀ = 1 / 2 := by dsimp [ψ]; rw [hb_pos, mul_one]; simp [l₀, e₀]
  have hψ_neg : ψ (-e₀) = -(1 / 2) := by dsimp [ψ]; rw [hb_neg, mul_one]; simp [l₀, e₀]
  refine ⟨hexp, u, fun hp0 ↦ ?_, fun hn0 ↦ ?_⟩
  · have hae : (fun x ↦ max (ψ x) 0) =ᵐ[volume] (0 : EuclideanSpace ℝ (Fin 3) → ℝ) := by
      have h1 := sobolevEmbeddingL_posPart_ae ENNReal.ofNat_ne_top hexp u
      rw [hp0, map_zero] at h1
      have h2 := testFunctionLp_apply_ae (mu := (volume : Measure (EuclideanSpace ℝ (Fin 3))))
        (Omega := ⊤) 6 phi
      let topSet : Set (EuclideanSpace ℝ (Fin 3)) := (⊤ : Opens (EuclideanSpace ℝ (Fin 3)))
      have h0 := Lp.coeFn_zero ℝ 6 ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict topSet)
      have hae' : (fun x ↦ max (ψ x) 0) =ᵐ[(volume : Measure _).restrict topSet]
          (0 : EuclideanSpace ℝ (Fin 3) → ℝ) := by
        filter_upwards [h1, h2, h0] with x hx1 hx2 hx0
        rw [sobolevEmbeddingL_ofTestFunctionₗ ENNReal.ofNat_ne_top hexp, hx2] at hx1
        exact hx1.symm.trans hx0
      simpa only [topSet, Opens.coe_top, Measure.restrict_univ] using hae'
    have hfun : (fun x ↦ max (ψ x) 0) = 0 :=
      ((hψ_smooth.continuous.max continuous_const).ae_eq_iff_eq
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) continuous_const).1 hae
    have hval := congrFun hfun e₀
    simp [hψ_pos] at hval
  · have hae : (fun x ↦ max (-ψ x) 0) =ᵐ[volume] (0 : EuclideanSpace ℝ (Fin 3) → ℝ) := by
      have h1 := sobolevEmbeddingL_negPart_ae ENNReal.ofNat_ne_top hexp u
      rw [hn0, map_zero] at h1
      have h2 := testFunctionLp_apply_ae (mu := (volume : Measure (EuclideanSpace ℝ (Fin 3))))
        (Omega := ⊤) 6 phi
      let topSet : Set (EuclideanSpace ℝ (Fin 3)) := (⊤ : Opens (EuclideanSpace ℝ (Fin 3)))
      have h0 := Lp.coeFn_zero ℝ 6 ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict topSet)
      have hae' : (fun x ↦ max (-ψ x) 0) =ᵐ[(volume : Measure _).restrict topSet]
          (0 : EuclideanSpace ℝ (Fin 3) → ℝ) := by
        filter_upwards [h1, h2, h0] with x hx1 hx2 hx0
        rw [sobolevEmbeddingL_ofTestFunctionₗ ENNReal.ofNat_ne_top hexp, hx2] at hx1
        exact hx1.symm.trans hx0
      simpa only [topSet, Opens.coe_top, Measure.restrict_univ] using hae'
    have hfun : (fun x ↦ max (-ψ x) 0) = 0 :=
      ((hψ_smooth.continuous.neg.max continuous_const).ae_eq_iff_eq
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) continuous_const).1 hae
    have hval := congrFun hfun (-e₀)
    simp [hψ_neg] at hval

end Witness

end TauCeti.D1p0
