/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Distribution.SchwartzSpace.Nuclear
public import PaperLib.Analysis.LocallyConvex.HomomorphismDuality
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_2_2.ExpSchwartz
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_2_2.Periodization
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_2_2.SmoothPeriodic
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_2_2.TestFunctionEmbedding

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Fixed-Support Embeddings, Quotient Interior Covers, Sections, and Isomorphisms

For a compact subset `K ⊆ (0, ∞)` and `γ > 1`, this module establishes:

1. **Fixed-support embeddings, Fréchet structure, and nuclearity**:
   `ofSupportedInExpSchwartzCLM : 𝓓_{K}(ℝ, ℂ) →L[ℂ] ExpSchwartzPosReal` is a closed topological
   embedding (`isClosedEmbedding_ofSupportedInExpSchwartzCLM`); `𝓓_{K}(ℝ, ℂ)` is complete
   (`completeSpace_supportedIn`), Fréchet (`isFrechetSpace_supportedIn`), nuclear
   (`isNuclearSpace_supportedIn`), and nontrivial whenever `interior K` is nonempty
   (`nontrivial_supportedIn_of_interior_nonempty`); and `ExpSchwartzPosReal` is nontrivial
   (`nontrivial_expSchwartzPosReal`).
2. **Quotient interior cover condition and sharpness boundary**:
   `IsQuotientInteriorCover K γ` requires every `t > 0` to enter `interior K` under `γ^k`.
   Mere surjectivity `(0, ∞) → ℝ_{>0}/γ^ℤ` on `K` itself fails for `K = [1, γ]`
   (`not_surjective_periodizeSupportedInCLM_Icc_one`), whereas `K = b • [1/a, a]` with
   `2 log a > log γ` (`isQuotientInteriorCover_smul_Icc_inv`) and shifted covers
   `γ^N • [1 - ε, γ + ε] ⊆ K` (`isQuotientInteriorCover_zpow_smul_Icc`) satisfy
   `IsQuotientInteriorCover K γ`.
3. **Continuous linear sections and quotient isomorphism**:
   Smooth partition-of-unity unit `exists_supportedIn_periodize_eq_one` yielding the continuous
   linear right inverse `sectionSupportedInCLM` to `periodizeSupportedInCLM`, unconditional right
   inverses `sectionExpSchwartzCLM` and `sectionSchwartzCLM`, and the topological linear
   isomorphism `periodizeSupportedInQuotCLE` onto `SmoothPosRealQuot γ hγ` (together with Fréchet
   and nuclear permanence on the quotient).

## Main declarations

- `PeriodicSchauder.Sec4_2_2.ofSupportedInExpSchwartzCLM`,
  `PeriodicSchauder.Sec4_2_2.isClosedEmbedding_ofSupportedInExpSchwartzCLM`,
  `PeriodicSchauder.Sec4_2_2.completeSpace_supportedIn`,
  `PeriodicSchauder.Sec4_2_2.isFrechetSpace_supportedIn`,
  `PeriodicSchauder.Sec4_2_2.isNuclearSpace_schwartz_real`,
  `PeriodicSchauder.Sec4_2_2.isNuclearSpace_supportedIn`,
  `PeriodicSchauder.Sec4_2_2.nontrivial_supportedIn_of_interior_nonempty`,
  `PeriodicSchauder.Sec4_2_2.nontrivial_expSchwartzPosReal`,
  `PeriodicSchauder.Sec4_2_2.periodizeSupportedInCLM`
- `PeriodicSchauder.Sec4_2_2.IsQuotientInteriorCover`,
  `PeriodicSchauder.Sec4_2_2.isQuotientInteriorCover_iff_log`,
  `PeriodicSchauder.Sec4_2_2.isQuotientInteriorCover_of_Icc_subset`,
  `PeriodicSchauder.Sec4_2_2.isQuotientInteriorCover_smul_Icc_inv`,
  `PeriodicSchauder.Sec4_2_2.isQuotientInteriorCover_zpow_smul_Icc`,
  `PeriodicSchauder.Sec4_2_2.not_surjective_periodizeSupportedInCLM_Icc_one`
- `PeriodicSchauder.Sec4_2_2.exists_supportedIn_periodize_eq_one`,
  `PeriodicSchauder.Sec4_2_2.sectionOfUnitSupportedInCLM`,
  `PeriodicSchauder.Sec4_2_2.sectionSupportedInCLM`,
  `PeriodicSchauder.Sec4_2_2.sectionExpSchwartzCLM`,
  `PeriodicSchauder.Sec4_2_2.sectionSchwartzCLM`,
  `PeriodicSchauder.Sec4_2_2.sectionTestFunctionCLM`,
  `PeriodicSchauder.Sec4_2_2.quotientEquivOfRightInverse`,
  `PeriodicSchauder.Sec4_2_2.periodizeSupportedInQuotCLE`,
  `PeriodicSchauder.Sec4_2_2.isFrechetSpace_supportedIn_quot`,
  `PeriodicSchauder.Sec4_2_2.isNuclearSpace_supportedIn_quot`
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace Topology UniformSpace
open scoped BigOperators BoundedContinuousFunction ContDiff Distributions ENNReal NNReal
  SchwartzMap

namespace PeriodicSchauder.Sec4_2_2

/-! ### 1. Fixed-support embeddings, Fréchet structure, nuclearity, and non-vacuity -/

section SupportedInEmbedding

/-- Canonical `ℂ`-linear continuous embedding `𝓓_{K}(ℝ, ℂ) →L[ℂ] ExpSchwartzPosReal` for any
compact subset `K ⊆ (0, ∞)`. -/
@[nolint defsWithUnderscore]
noncomputable def ofSupportedInExpSchwartzCLM (K : Compacts ℝ) (hK : (K : Set ℝ) ⊆ Set.Ioi 0) :
    𝓓_{K}(ℝ, ℂ) →L[ℂ] ExpSchwartzPosReal :=
  (ExpSchwartzPosReal.ofLogSupportedInCLM (logCompacts K hK)).comp
    (logPullbackCLE K hK).toContinuousLinearMap

@[simp]
theorem logFun_ofSupportedInExpSchwartzCLM (K : Compacts ℝ) (hK : (K : Set ℝ) ⊆ Set.Ioi 0)
    (φ : 𝓓_{K}(ℝ, ℂ)) (u : ℝ) :
    (ofSupportedInExpSchwartzCLM K hK φ).logFun u = φ (Real.exp u) :=
  rfl

@[simp]
theorem evalPos_ofSupportedInExpSchwartzCLM (K : Compacts ℝ) (hK : (K : Set ℝ) ⊆ Set.Ioi 0)
    (φ : 𝓓_{K}(ℝ, ℂ)) (t : ℝ) :
    (ofSupportedInExpSchwartzCLM K hK φ).evalPos t = φ t := by
  by_cases ht : 0 < t
  · simp [ExpSchwartzPosReal.evalPos_of_pos _ ht, Real.exp_log ht]
  · have htK : t ∉ (K : Set ℝ) := fun hmem ↦ ht (hK hmem)
    exact (ite_eq_right_iff.2 fun h ↦ False.elim (ht h)).trans (φ.zero_on_compl htK).symm

/-- Compatibility of `ofSupportedInExpSchwartzCLM` with the inclusion into `𝓢(ℝ, ℂ)`. -/
theorem toSchwartzLogCLM_ofSupportedInExpSchwartzCLM (K : Compacts ℝ)
    (hK : (K : Set ℝ) ⊆ Set.Ioi 0) (φ : 𝓓_{K}(ℝ, ℂ)) :
    ExpSchwartzPosReal.toSchwartzLogCLM (ofSupportedInExpSchwartzCLM K hK φ) =
      supportedInToSchwartzCLM (logCompacts K hK) (logPullbackCLE K hK φ) := by
  ext u
  rfl

/-- `ofSupportedInExpSchwartzCLM K hK` is a closed topological embedding into
`ExpSchwartzPosReal`. -/
theorem isClosedEmbedding_ofSupportedInExpSchwartzCLM (K : Compacts ℝ)
    (hK : (K : Set ℝ) ⊆ Set.Ioi 0) :
    Topology.IsClosedEmbedding (ofSupportedInExpSchwartzCLM K hK) :=
  (ExpSchwartzPosReal.isClosedEmbedding_ofLogSupportedInCLM (logCompacts K hK)).comp
    (logPullbackCLE K hK).toHomeomorph.isClosedEmbedding

/-- Every fixed-support smooth test-function space `𝓓_{K}(ℝ, ℂ)` is complete. -/
theorem completeSpace_supportedIn (K : Compacts ℝ) : CompleteSpace 𝓓_{K}(ℝ, ℂ) := by
  let ι := supportedInToSchwartzCLM K
  have hcl := isClosedEmbedding_supportedInToSchwartzCLM K
  have hu : IsUniformInducing ι :=
    AddMonoidHom.isUniformInducing_of_isInducing (f := ι.toAddMonoidHom) hcl.isEmbedding.isInducing
  exact (completeSpace_iff_isComplete_range hu).2 hcl.isClosed_range.isComplete

/-- Every fixed-support smooth test-function space `𝓓_{K}(ℝ, ℂ)` is a `ℂ`-Fréchet space. -/
theorem isFrechetSpace_supportedIn (K : Compacts ℝ) : IsFrechetSpace ℂ 𝓓_{K}(ℝ, ℂ) :=
  have _ : CompleteSpace 𝓓_{K}(ℝ, ℂ) := completeSpace_supportedIn K
  IsFrechetSpace.of_withSeminorms (ContDiffMapSupportedIn.withSeminorms ℂ ℝ ℂ ⊤ K)

private noncomputable def euclidOneCLE : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
  (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toContinuousLinearEquiv.trans
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)

private noncomputable def schwartzRealEquivEuclideanOne :
    𝓢(ℝ, ℂ) ≃L[ℂ] 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) where
  toLinearMap := (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ euclidOneCLE).toLinearMap
  invFun := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ euclidOneCLE.symm
  left_inv f := by ext x; simp [SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  right_inv g := by ext y; simp [SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  continuous_toFun := (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ euclidOneCLE).continuous
  continuous_invFun :=
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ euclidOneCLE.symm).continuous

/-- `𝓢(ℝ, ℂ)` is a nuclear locally convex space over `ℂ`. -/
theorem isNuclearSpace_schwartz_real : IsNuclearSpace ℂ 𝓢(ℝ, ℂ) := by
  have _ : IsNuclearSpace ℂ 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) := SchwartzMap.isNuclearSpace 1
  exact IsNuclearSpace.of_continuousLinearEquiv schwartzRealEquivEuclideanOne

/-- Any continuous linear topological embedding into a nuclear polynormable space pulls back
nuclearity to the domain. -/
theorem isNuclearSpace_of_isEmbedding {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    (u : E →L[𝕜] F) [PolynormableSpace 𝕜 F] [IsNuclearSpace 𝕜 F]
    (hu : Topology.IsEmbedding u) :
    IsNuclearSpace 𝕜 E := by
  let R : Submodule 𝕜 F := LinearMap.range u.toLinearMap
  let uR : E ≃ₗ[𝕜] R := LinearEquiv.ofInjective u.toLinearMap hu.injective
  have huR_cont : Continuous uR :=
    u.continuous.subtype_mk fun x ↦ LinearMap.mem_range_self u.toLinearMap x
  have huR_emb : Topology.IsEmbedding uR := by
    have hcomp : (u : E → F) = Subtype.val ∘ uR := rfl
    exact Topology.IsEmbedding.of_comp huR_cont continuous_subtype_val (hcomp ▸ hu)
  have huR_symm_cont : Continuous uR.symm := by
    have hsymm : (uR.symm : R → E) = (huR_emb.toHomeomorphOfSurjective uR.surjective).symm := by
      funext y
      apply huR_emb.injective
      change uR (uR.symm y) = (huR_emb.toHomeomorphOfSurjective uR.surjective)
        ((huR_emb.toHomeomorphOfSurjective uR.surjective).symm y)
      rw [uR.apply_symm_apply, Homeomorph.apply_symm_apply]
    rw [hsymm]
    exact (huR_emb.toHomeomorphOfSurjective uR.surjective).symm.continuous
  let eR : E ≃L[𝕜] R :=
    { toLinearEquiv := uR
      continuous_toFun := huR_cont
      continuous_invFun := huR_symm_cont }
  have _ : IsNuclearSpace 𝕜 R := IsNuclearSpace.submodule R
  exact IsNuclearSpace.of_continuousLinearEquiv eR

/-- Every fixed-support smooth test-function space `𝓓_{K}(ℝ, ℂ)` is nuclear over `ℂ`. -/
theorem isNuclearSpace_supportedIn (K : Compacts ℝ) : IsNuclearSpace ℂ 𝓓_{K}(ℝ, ℂ) := by
  have _ : PolynormableSpace ℂ 𝓢(ℝ, ℂ) := (schwartz_withSeminorms ℂ ℝ ℂ).toPolynormableSpace
  have _ : IsNuclearSpace ℂ 𝓢(ℝ, ℂ) := isNuclearSpace_schwartz_real
  exact isNuclearSpace_of_isEmbedding (supportedInToSchwartzCLM K)
    (isClosedEmbedding_supportedInToSchwartzCLM K).isEmbedding

/-- `𝓓_{K}(ℝ, ℂ)` is nontrivial whenever `K` has nonempty interior. -/
theorem nontrivial_supportedIn_of_interior_nonempty {K : Compacts ℝ}
    (hK : (interior (K : Set ℝ)).Nonempty) :
    Nontrivial 𝓓_{K}(ℝ, ℂ) := by
  obtain ⟨x, hx⟩ := hK
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  let b : ContDiffBump x := ⟨r / 2, r, half_pos hr_pos, half_lt_self hr_pos⟩
  let φ : 𝓓_{K}(ℝ, ℂ) :=
    ⟨fun t ↦ Complex.ofRealCLM (b t), Complex.ofRealCLM.contDiff.comp b.contDiff, fun t ht ↦ by
      have hnot : t ∉ Metric.ball x r := fun hb ↦ ht (interior_subset (hr_sub hb))
      have hb0 : b t = 0 := by rwa [← Function.notMem_support, b.support_eq]
      simp [hb0]⟩
  have hx1 : φ x = 1 := by
    have hb1 : b x = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
    change Complex.ofRealCLM (b x) = 1
    simp [hb1]
  refine ⟨⟨φ, 0, fun h0 ↦ ?_⟩⟩
  have h1 : (1 : ℂ) = 0 := by
    simpa [hx1] using congrArg (fun f : 𝓓_{K}(ℝ, ℂ) ↦ f x) h0
  exact one_ne_zero h1

/-- `ExpSchwartzPosReal` is nontrivial. -/
theorem nontrivial_expSchwartzPosReal : Nontrivial ExpSchwartzPosReal := by
  let K : Compacts ℝ := ⟨Icc (1 / 2 : ℝ) 2, isCompact_Icc⟩
  have hK : (K : Set ℝ) ⊆ Set.Ioi 0 := fun _ hx ↦ lt_of_lt_of_le (by norm_num) hx.1
  obtain ⟨φ, hφ1, _⟩ := exists_nonzero_supportedIn_Icc_posReal
  refine ⟨⟨ofSupportedInExpSchwartzCLM K hK φ, 0, fun h0 ↦ ?_⟩⟩
  have hval := congrArg (fun f : ExpSchwartzPosReal ↦ f.logFun 0) h0
  rw [logFun_ofSupportedInExpSchwartzCLM, Real.exp_zero, hφ1,
    ExpSchwartzPosReal.logFun_zero, Pi.zero_apply] at hval
  exact one_ne_zero hval

/-- Monogenic periodization restricted to `𝓓_{K}(ℝ, ℂ)` for compact `K ⊆ (0, ∞)`. -/
@[nolint defsWithUnderscore]
noncomputable def periodizeSupportedInCLM (K : Compacts ℝ) (hK : (K : Set ℝ) ⊆ Set.Ioi 0)
    (γ : ℝ) (hγ : 1 < γ) :
    𝓓_{K}(ℝ, ℂ) →L[ℂ] SmoothPosRealQuot γ hγ :=
  (periodizeCLM γ hγ).comp (ofSupportedInExpSchwartzCLM K hK)

@[simp]
theorem logFun_periodizeSupportedInCLM (K : Compacts ℝ) (hK : (K : Set ℝ) ⊆ Set.Ioi 0)
    (γ : ℝ) (hγ : 1 < γ) (φ : 𝓓_{K}(ℝ, ℂ)) (u : ℝ) :
    (periodizeSupportedInCLM K hK γ hγ φ).logFun u =
      ∑' k : ℤ, φ (Real.exp (u + (k : ℝ) * Real.log γ)) :=
  rfl

/-- Compatibility of `periodizeSupportedInCLM` with compact-support inclusion `K₁ ≤ K₂`. -/
theorem periodizeSupportedInCLM_monoCLM {K₁ K₂ : Compacts ℝ}
    (hK₁ : (K₁ : Set ℝ) ⊆ Set.Ioi 0) (hK₂ : (K₂ : Set ℝ) ⊆ Set.Ioi 0)
    (hsub : K₁ ≤ K₂) (γ : ℝ) (hγ : 1 < γ) (φ : 𝓓_{K₁}(ℝ, ℂ)) :
    periodizeSupportedInCLM K₂ hK₂ γ hγ (ContDiffMapSupportedIn.monoCLM ℂ φ) =
      periodizeSupportedInCLM K₁ hK₁ γ hγ φ := by
  ext u
  simp [hsub]

end SupportedInEmbedding

/-! ### 2. Quotient interior cover condition and sharpness boundary -/

section InteriorCover

/-- Exact quotient interior cover condition for `K ⊆ ℝ` and `γ : ℝ`: every `t > 0` has a
`γ`-orbit representative `γ ^ k * t` in `interior K`. -/
@[nolint defsWithUnderscore]
def IsQuotientInteriorCover (K : Set ℝ) (γ : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ k : ℤ, γ ^ k * t ∈ interior K

/-- Equivalence between `IsQuotientInteriorCover K γ` and logarithmic shift-covering of
`interior (logCompacts K hK)`. -/
theorem isQuotientInteriorCover_iff_log (K : Compacts ℝ) (hK : (K : Set ℝ) ⊆ Set.Ioi 0)
    {γ : ℝ} (hγ : 1 < γ) :
    IsQuotientInteriorCover (K : Set ℝ) γ ↔
      ∀ u : ℝ, ∃ k : ℤ, u + (k : ℝ) * Real.log γ ∈ interior (logCompacts K hK : Set ℝ) := by
  have hγpos : 0 < γ := zero_lt_one.trans hγ
  have hint : ∀ u : ℝ,
      u ∈ interior (logCompacts K hK : Set ℝ) ↔ Real.exp u ∈ interior (K : Set ℝ) := fun u ↦ by
    constructor
    · intro hu
      have hopen : IsOpen (Real.exp '' interior (logCompacts K hK : Set ℝ)) :=
        Real.isOpenEmbedding_exp.isOpenMap _ isOpen_interior
      have hsub : Real.exp '' interior (logCompacts K hK : Set ℝ) ⊆ (K : Set ℝ) := by
        rintro _ ⟨v, hv, rfl⟩
        exact (mem_logCompacts_iff K hK).1 (interior_subset hv)
      exact hopen.subset_interior_iff.2 hsub ⟨u, hu, rfl⟩
    · intro hu
      have hopen : IsOpen (Real.exp ⁻¹' interior (K : Set ℝ)) :=
        isOpen_interior.preimage Real.continuous_exp
      have hsub : Real.exp ⁻¹' interior (K : Set ℝ) ⊆ (logCompacts K hK : Set ℝ) := fun v hv ↦
        (mem_logCompacts_iff K hK).2 (interior_subset hv)
      exact hopen.subset_interior_iff.2 hsub hu
  have hpow : ∀ (k : ℤ) (u : ℝ),
      Real.exp (u + (k : ℝ) * Real.log γ) = γ ^ k * Real.exp u := fun k u ↦ by
    rw [Real.exp_add, mul_comm (Real.exp u), ← Real.rpow_intCast γ k,
      Real.rpow_def_of_pos hγpos, mul_comm (Real.log γ)]
  constructor
  · intro hcov u
    obtain ⟨k, hk⟩ := hcov (Real.exp u) (Real.exp_pos u)
    exact ⟨k, (hint _).2 (by simpa only [hpow k u] using hk)⟩
  · intro hlog t ht
    obtain ⟨k, hk⟩ := hlog (Real.log t)
    refine ⟨k, ?_⟩
    have hexp := (hint _).1 hk
    rwa [hpow k (Real.log t), Real.exp_log ht] at hexp

/-- Sufficient interval condition for `IsQuotientInteriorCover`: `Icc c d ⊆ K` with
`0 < c` and `γ * c < d`. -/
theorem isQuotientInteriorCover_of_Icc_subset {K : Set ℝ} {c d γ : ℝ} (hc : 0 < c)
    (hγ : 1 < γ) (hcd : γ * c < d) (hsub : Icc c d ⊆ K) :
    IsQuotientInteriorCover K γ := by
  have hT : 0 < Real.log γ := Real.log_pos hγ
  have hγpos : 0 < γ := zero_lt_one.trans hγ
  have hd : 0 < d := lt_trans (mul_pos hγpos hc) hcd
  have hlog_lt : Real.log γ + Real.log c < Real.log d := by
    rw [← Real.log_mul hγpos.ne' hc.ne']
    exact Real.log_lt_log (mul_pos hγpos hc) hcd
  have hint : Ioo c d ⊆ interior K :=
    isOpen_Ioo.subset_interior_iff.2 (Ioo_subset_Icc_self.trans hsub)
  intro t ht
  let k : ℤ := ⌈(Real.log d - Real.log t) / Real.log γ⌉ - 1
  have hk_lt : (k : ℝ) < (Real.log d - Real.log t) / Real.log γ := by
    dsimp only [k]; push_cast
    linarith [Int.ceil_lt_add_one ((Real.log d - Real.log t) / Real.log γ)]
  have hk_le : (Real.log d - Real.log t) / Real.log γ - 1 ≤ (k : ℝ) := by
    dsimp only [k]; push_cast
    linarith [Int.le_ceil ((Real.log d - Real.log t) / Real.log γ)]
  have hhi : Real.log t + (k : ℝ) * Real.log γ < Real.log d := by
    linarith [(lt_div_iff₀ hT).1 hk_lt]
  have hlo : Real.log c < Real.log t + (k : ℝ) * Real.log γ := by
    have h1 : Real.log d - Real.log γ ≤ Real.log t + (k : ℝ) * Real.log γ := by
      have hmul := mul_le_mul_of_nonneg_right hk_le hT.le
      rw [sub_mul, div_mul_cancel₀ _ hT.ne', one_mul] at hmul
      linarith
    linarith
  have hmem : Real.exp (Real.log t + (k : ℝ) * Real.log γ) ∈ Ioo c d :=
    ⟨by rw [← Real.exp_log hc]; exact Real.exp_lt_exp.2 hlo,
     by rw [← Real.exp_log hd]; exact Real.exp_lt_exp.2 hhi⟩
  have hpow : Real.exp (Real.log t + (k : ℝ) * Real.log γ) = γ ^ k * t := by
    rw [Real.exp_add, Real.exp_log ht, mul_comm t, ← Real.rpow_intCast γ k,
      Real.rpow_def_of_pos hγpos, mul_comm (Real.log γ)]
  exact ⟨k, hint (hpow ▸ hmem)⟩

/-- For `a > 1`, `b > 0`, and `2 * log a > log γ`, the scaled symmetric multiplicative interval
`b • [a⁻¹, a]` satisfies `IsQuotientInteriorCover`. -/
theorem isQuotientInteriorCover_smul_Icc_inv {a b γ : ℝ} (ha : 1 < a) (hb : 0 < b)
    (hγ : 1 < γ) (hlog : Real.log γ < 2 * Real.log a) :
    IsQuotientInteriorCover ((fun t : ℝ ↦ b * t) '' Icc a⁻¹ a) γ := by
  have hapos : 0 < a := zero_lt_one.trans ha
  have hc : 0 < b * a⁻¹ := mul_pos hb (inv_pos.2 hapos)
  have hγc : γ * (b * a⁻¹) < b * a := by
    have hpow : Real.log γ < Real.log (a ^ 2) := by
      simpa only [Real.log_pow, Nat.cast_ofNat] using hlog
    have hlt : γ < a ^ 2 :=
      (Real.log_lt_log_iff (zero_lt_one.trans hγ) (sq_pos_of_pos hapos)).1 hpow
    calc γ * (b * a⁻¹) = b * (γ * a⁻¹) := by ring
      _ < b * (a ^ 2 * a⁻¹) := by gcongr
      _ = b * a := by field_simp [hapos.ne']
  refine isQuotientInteriorCover_of_Icc_subset hc hγ hγc ?_
  intro y hy
  refine ⟨b⁻¹ * y, ⟨?_, ?_⟩, mul_inv_cancel_left₀ hb.ne' y⟩
  · have h1 := mul_le_mul_of_nonneg_left hy.1 (inv_nonneg.2 hb.le)
    simpa [← mul_assoc, hb.ne'] using h1
  · have h2 := mul_le_mul_of_nonneg_left hy.2 (inv_nonneg.2 hb.le)
    simpa [← mul_assoc, hb.ne'] using h2

/-- Any compact set containing `γ ^ N • [1 - ε, γ + ε]` (`N : ℤ`, `0 < ε < 1`)
satisfies `IsQuotientInteriorCover K γ`. -/
theorem isQuotientInteriorCover_zpow_smul_Icc {K : Set ℝ} {γ ε : ℝ} {N : ℤ} (hγ : 1 < γ)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hsub : (fun t : ℝ ↦ γ ^ N * t) '' Icc (1 - ε) (γ + ε) ⊆ K) :
    IsQuotientInteriorCover K γ := by
  have hγpos : 0 < γ := zero_lt_one.trans hγ
  have hpow : 0 < γ ^ N := zpow_pos hγpos N
  have hc : 0 < γ ^ N * (1 - ε) := mul_pos hpow (sub_pos.2 hε1)
  have hγc : γ * (γ ^ N * (1 - ε)) < γ ^ N * (γ + ε) := by
    have h1 : γ * (1 - ε) < γ + ε := by nlinarith
    calc γ * (γ ^ N * (1 - ε)) = γ ^ N * (γ * (1 - ε)) := by ring
      _ < γ ^ N * (γ + ε) := by gcongr
  refine isQuotientInteriorCover_of_Icc_subset hc hγ hγc fun y hy ↦ hsub ?_
  refine ⟨(γ ^ N)⁻¹ * y, ⟨?_, ?_⟩, mul_inv_cancel_left₀ hpow.ne' y⟩
  · have h1 := mul_le_mul_of_nonneg_left hy.1 (inv_nonneg.2 hpow.le)
    simpa [← mul_assoc, hpow.ne'] using h1
  · have h2 := mul_le_mul_of_nonneg_left hy.2 (inv_nonneg.2 hpow.le)
    simpa [← mul_assoc, hpow.ne'] using h2

/-- **Sharpness of `IsQuotientInteriorCover`**: for `K = [1, γ]` (`γ > 1`), `K` has
nonempty interior and maps surjectively onto `ℝ_{>0}/γ^ℤ`, yet every `φ ∈ 𝓓_{K}(ℝ, ℂ)` has
`(Φ_γ φ)(1) = 0`, so `periodizeSupportedInCLM` is not surjective onto `SmoothPosRealQuot γ hγ`. -/
theorem not_surjective_periodizeSupportedInCLM_Icc_one (γ : ℝ) (hγ : 1 < γ) :
    let K : Compacts ℝ := ⟨Icc 1 γ, isCompact_Icc⟩
    let hK : (K : Set ℝ) ⊆ Set.Ioi 0 := fun _ hx ↦ zero_lt_one.trans_le hx.1
    (interior (K : Set ℝ)).Nonempty ∧
      (∀ t : ℝ, 0 < t → ∃ k : ℤ, γ ^ k * t ∈ (K : Set ℝ)) ∧
      (∀ φ : 𝓓_{K}(ℝ, ℂ), (periodizeSupportedInCLM K hK γ hγ φ).logFun 0 = 0) ∧
      ¬ Function.Surjective (periodizeSupportedInCLM K hK γ hγ) := by
  intro K hK
  have hγpos : 0 < γ := zero_lt_one.trans hγ
  have hT : 0 < Real.log γ := Real.log_pos hγ
  have hint : (interior (K : Set ℝ)).Nonempty := by
    refine ⟨(1 + γ) / 2, isOpen_Ioo.subset_interior_iff.2 Ioo_subset_Icc_self ?_⟩
    exact ⟨by linarith, by linarith⟩
  have hsurj_quot : ∀ t : ℝ, 0 < t → ∃ k : ℤ, γ ^ k * t ∈ (K : Set ℝ) := fun t ht ↦ by
    let k : ℤ := ⌈-Real.log t / Real.log γ⌉
    have hpow : Real.exp (Real.log t + (k : ℝ) * Real.log γ) = γ ^ k * t := by
      rw [Real.exp_add, Real.exp_log ht, mul_comm t, ← Real.rpow_intCast γ k,
        Real.rpow_def_of_pos hγpos, mul_comm (Real.log γ)]
    refine ⟨k, ?_, ?_⟩
    · have hk : -Real.log t / Real.log γ ≤ (k : ℝ) := Int.le_ceil _
      have hlog0 : 0 ≤ Real.log t + (k : ℝ) * Real.log γ := by
        linarith [(div_le_iff₀ hT).1 hk]
      have hexp : 1 ≤ Real.exp (Real.log t + (k : ℝ) * Real.log γ) := Real.one_le_exp hlog0
      rwa [hpow] at hexp
    · have hk : (k : ℝ) < -Real.log t / Real.log γ + 1 := Int.ceil_lt_add_one _
      have hlog_le : Real.log t + (k : ℝ) * Real.log γ ≤ Real.log γ := by
        have hlt := (lt_div_iff₀ hT).1 (by linarith : (k : ℝ) - 1 < -Real.log t / Real.log γ)
        linarith
      have hexp : Real.exp (Real.log t + (k : ℝ) * Real.log γ) ≤ γ := by
        calc Real.exp (Real.log t + (k : ℝ) * Real.log γ) ≤ Real.exp (Real.log γ) :=
              Real.exp_le_exp.2 hlog_le
          _ = γ := Real.exp_log hγpos
      rwa [hpow] at hexp
  have hzero_at_one : ∀ φ : 𝓓_{K}(ℝ, ℂ),
      (periodizeSupportedInCLM K hK γ hγ φ).logFun 0 = 0 := fun φ ↦ by
    have hcont : Continuous (φ : ℝ → ℂ) := φ.contDiff.continuous
    have hφ1 : φ 1 = 0 := by
      have htend : Tendsto (fun n : ℕ ↦ φ (1 - (n + 1 : ℝ)⁻¹)) atTop (𝓝 (φ 1)) := by
        refine hcont.continuousAt.tendsto.comp ?_
        have hinv : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
        simpa using tendsto_const_nhds.sub hinv
      have hev : (fun n : ℕ ↦ φ (1 - (n + 1 : ℝ)⁻¹)) = fun _ ↦ 0 := by
        ext n
        exact φ.zero_on_compl fun hm ↦ by
          have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
          linarith [hm.1]
      rw [hev] at htend
      exact tendsto_nhds_unique htend tendsto_const_nhds
    have hφγ : φ γ = 0 := by
      have htend : Tendsto (fun n : ℕ ↦ φ (γ + (n + 1 : ℝ)⁻¹)) atTop (𝓝 (φ γ)) := by
        refine hcont.continuousAt.tendsto.comp ?_
        have hinv : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
        simpa using tendsto_const_nhds.add hinv
      have hev : (fun n : ℕ ↦ φ (γ + (n + 1 : ℝ)⁻¹)) = fun _ ↦ 0 := by
        ext n
        exact φ.zero_on_compl fun hm ↦ by
          have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
          linarith [hm.2]
      rw [hev] at htend
      exact tendsto_nhds_unique htend tendsto_const_nhds
    have hterm : ∀ k : ℤ, φ (Real.exp ((k : ℝ) * Real.log γ)) = 0 := fun k ↦ by
      rw [mul_comm (k : ℝ), ← Real.rpow_def_of_pos hγpos, Real.rpow_intCast]
      rcases lt_trichotomy k 0 with hk | rfl | hk
      · exact φ.zero_on_compl fun hm ↦ by
          have hlt : γ ^ k < 1 := by
            obtain ⟨m, hm1, hm_eq⟩ : ∃ m : ℕ, 0 < m ∧ k = -(m : ℤ) :=
              ⟨(-k).toNat, by omega, by omega⟩
            rw [hm_eq, zpow_neg, zpow_natCast]
            exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hγ hm1.ne')
          linarith [hm.1]
      · simpa using hφ1
      · rcases eq_or_lt_of_le (Int.add_one_le_iff.2 hk : 1 ≤ k) with rfl | hk1
        · simpa using hφγ
        · exact φ.zero_on_compl fun hm ↦ by
            obtain ⟨m, hm2, hm_eq⟩ : ∃ m : ℕ, 2 ≤ m ∧ k = (m : ℤ) :=
              ⟨k.toNat, by omega, by omega⟩
            rw [hm_eq, zpow_natCast] at hm
            have hpow_gt : γ < γ ^ m := by
              calc γ = γ ^ 1 := (pow_one γ).symm
                _ < γ ^ m := pow_lt_pow_right₀ hγ (by omega)
            linarith [hm.2]
    rw [logFun_periodizeSupportedInCLM]
    simp only [zero_add]
    simp [hterm]
  refine ⟨hint, hsurj_quot, hzero_at_one, fun hsurj ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := hsurj (SmoothPosRealQuot.expBasis γ hγ 0)
  have h1 := congrArg (fun ψ : SmoothPosRealQuot γ hγ ↦ ψ.logFun 0) hφ
  rw [hzero_at_one φ, SmoothPosRealQuot.logFun_expBasis, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero] at h1
  exact zero_ne_one h1

end InteriorCover

/-! ### 3. Smooth right inverses, sections, and quotient topological isomorphism -/

section SectionsAndQuotient

/-- Existence of a smooth compactly supported function `u₁ ∈ 𝓓_{K}(ℝ, ℂ)` with `Φ_γ u₁ = 1`
under `IsQuotientInteriorCover (K : Set ℝ) γ`. -/
theorem exists_supportedIn_periodize_eq_one (K : Compacts ℝ) (hK : (K : Set ℝ) ⊆ Set.Ioi 0)
    (γ : ℝ) (hγ : 1 < γ) (hcov : IsQuotientInteriorCover (K : Set ℝ) γ) :
    ∃ u₁ : 𝓓_{K}(ℝ, ℂ), (periodizeSupportedInCLM K hK γ hγ u₁).logFun = fun _ ↦ 1 := by
  let L : Compacts ℝ := logCompacts K hK
  have hT : 0 < Real.log γ := Real.log_pos hγ
  have hlog := (isQuotientInteriorCover_iff_log K hK hγ).1 hcov
  have hball : ∀ u : ℝ, ∃ (k : ℤ) (r : ℝ), 0 < r ∧
      Metric.closedBall (u + (k : ℝ) * Real.log γ) r ⊆ interior (L : Set ℝ) := fun u ↦ by
    obtain ⟨k, hk⟩ := hlog u
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.1 isOpen_interior _ hk
    exact ⟨k, ε / 2, half_pos hε_pos,
      (Metric.closedBall_subset_ball (half_lt_self hε_pos)).trans hε_sub⟩
  choose k r hr_pos hr_sub using hball
  obtain ⟨s, hs_sub⟩ := isCompact_Icc.elim_finite_subcover
    (fun u : ℝ ↦ Metric.ball u (r u / 2)) (fun _ ↦ Metric.isOpen_ball)
    fun u _ ↦ Set.mem_iUnion.2 ⟨u, Metric.mem_ball_self (half_pos (hr_pos u))⟩
  let b : ∀ u : ℝ, ContDiffBump (u + (k u : ℝ) * Real.log γ) := fun u ↦
    ⟨r u / 2, r u, half_pos (hr_pos u), half_lt_self (hr_pos u)⟩
  let v₁ : ℝ → ℝ := fun x ↦ ∑ u ∈ s, b u x
  have hv₁_smooth : ContDiff ℝ (⊤ : ℕ∞) v₁ :=
    ContDiff.sum fun u _ ↦ (b u).contDiff
  have hv₁_nonneg : ∀ x : ℝ, 0 ≤ v₁ x := fun x ↦
    Finset.sum_nonneg fun u _ ↦ (b u).nonneg
  have hv₁_zero : Set.EqOn v₁ 0 (L : Set ℝ)ᶜ := fun x hx ↦ by
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have hnot : x ∉ Metric.ball (u + (k u : ℝ) * Real.log γ) (r u) := fun hmem ↦
      hx (interior_subset (hr_sub u (Metric.ball_subset_closedBall hmem)))
    rwa [← Function.notMem_support, (b u).support_eq]
  have hv₁_ge_one : ∀ x : ℝ, ∃ k₀ : ℤ, 1 ≤ v₁ (x + (k₀ : ℝ) * Real.log γ) := fun x ↦ by
    let m : ℤ := ⌊x / Real.log γ⌋
    let x₀ : ℝ := x - (m : ℝ) * Real.log γ
    have hx₀ : x₀ ∈ Icc (0 : ℝ) (Real.log γ) :=
      ⟨by linarith [(le_div_iff₀ hT).1 (Int.floor_le (x / Real.log γ))],
       by linarith [(div_lt_iff₀ hT).1 (Int.lt_floor_add_one (x / Real.log γ))]⟩
    obtain ⟨u, hus, hux₀⟩ := Set.mem_iUnion₂.1 (hs_sub hx₀)
    refine ⟨k u - m, ?_⟩
    have harg : x + ((k u - m : ℤ) : ℝ) * Real.log γ = x₀ + (k u : ℝ) * Real.log γ := by
      dsimp only [x₀]; push_cast; ring
    rw [harg]
    have hdist : x₀ + (k u : ℝ) * Real.log γ ∈
        Metric.closedBall (u + (k u : ℝ) * Real.log γ) (b u).rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq,
        show x₀ + (k u : ℝ) * Real.log γ - (u + (k u : ℝ) * Real.log γ) = x₀ - u by ring]
      rw [Metric.mem_ball, Real.dist_eq] at hux₀
      exact hux₀.le
    have hb1 : (b u) (x₀ + (k u : ℝ) * Real.log γ) = 1 := (b u).one_of_mem_closedBall hdist
    calc (1 : ℝ) = b u (x₀ + (k u : ℝ) * Real.log γ) := hb1.symm
      _ ≤ ∑ w ∈ s, b w (x₀ + (k u : ℝ) * Real.log γ) :=
          Finset.single_le_sum (fun w _ ↦ (b w).nonneg) hus
  let v₁C : 𝓓_{L}(ℝ, ℂ) :=
    ⟨fun x ↦ Complex.ofRealCLM (v₁ x), Complex.ofRealCLM.contDiff.comp hv₁_smooth, fun x hx ↦ by
      dsimp only; rw [hv₁_zero hx]; simp⟩
  let P_C : SmoothPosRealQuot γ hγ :=
    periodizeCLM γ hγ (ExpSchwartzPosReal.ofLogSupportedInCLM L v₁C)
  let P : ℝ → ℝ := fun x ↦ (P_C.logFun x).re
  have hP_smooth : ContDiff ℝ (⊤ : ℕ∞) P := Complex.reCLM.contDiff.comp P_C.smooth'
  have hP_per : Function.Periodic P (Real.log γ) := fun x ↦ by
    dsimp only [P]; rw [P_C.periodic' x]
  have hP_sum : ∀ x : ℝ, Summable fun j : ℤ ↦ ((v₁ (x + (j : ℝ) * Real.log γ) : ℝ) : ℂ) :=
    fun x ↦ Summable.of_norm_bounded (summable_inv_one_add_sq_int.mul_left _) fun j ↦ by
      have hle := schwartz_shift_bound γ hγ 0
        (ExpSchwartzPosReal.toSchwartzLogCLM (ExpSchwartzPosReal.ofLogSupportedInCLM L v₁C))
        (abs_nonneg x) j le_rfl
      simp only [iteratedDeriv_zero, ExpSchwartzPosReal.toSchwartzLogCLM_apply,
        ExpSchwartzPosReal.logFun_ofLogSupportedInCLM] at hle
      exact hle
  have hP_real : ∀ x : ℝ, (P x : ℂ) = P_C.logFun x := fun x ↦ by
    have hre : P_C.logFun x = ((P_C.logFun x).re : ℂ) := by
      rw [logFun_periodizeCLM]
      have hts := Complex.imCLM.map_tsum (hP_sum x)
      have him : (∑' j : ℤ, ((v₁ (x + (j : ℝ) * Real.log γ) : ℝ) : ℂ)).im = 0 := by
        change Complex.imCLM (∑' j : ℤ, ((v₁ (x + (j : ℝ) * Real.log γ) : ℝ) : ℂ)) = 0
        rw [hts]
        simp
      exact Complex.ext rfl him
    exact hre.symm
  have hP_sum_real : ∀ x : ℝ, Summable fun j : ℤ ↦ v₁ (x + (j : ℝ) * Real.log γ) := fun x ↦ by
    have hs := hP_sum x
    exact (Complex.reCLM.summable hs).congr fun j ↦ by simp
  have hP_eq_tsum : ∀ x : ℝ, P x = ∑' j : ℤ, v₁ (x + (j : ℝ) * Real.log γ) := fun x ↦ by
    change (∑' j : ℤ, ((v₁ (x + (j : ℝ) * Real.log γ) : ℝ) : ℂ)).re = _
    change Complex.reCLM (∑' j : ℤ, ((v₁ (x + (j : ℝ) * Real.log γ) : ℝ) : ℂ)) = _
    rw [Complex.reCLM.map_tsum (hP_sum x)]
    simp
  have hP_ge_one : ∀ x : ℝ, 1 ≤ P x := fun x ↦ by
    obtain ⟨k₀, hk₀⟩ := hv₁_ge_one x
    rw [hP_eq_tsum x]
    exact hk₀.trans ((hP_sum_real x).le_tsum k₀ fun j _ ↦ hv₁_nonneg _)
  let w₁C : 𝓓_{L}(ℝ, ℂ) :=
    ⟨fun x ↦ Complex.ofRealCLM (v₁ x / P x),
      Complex.ofRealCLM.contDiff.comp
        (hv₁_smooth.div hP_smooth fun x ↦ by linarith [hP_ge_one x]),
      fun x hx ↦ by dsimp only; rw [hv₁_zero hx]; simp⟩
  refine ⟨(logPullbackCLE K hK).symm w₁C, funext fun x ↦ ?_⟩
  rw [logFun_periodizeSupportedInCLM]
  have hlogFun : ∀ u : ℝ,
      ((logPullbackCLE K hK).symm w₁C) (Real.exp u) = (v₁ u / P u : ℂ) := fun u ↦ by
    rw [logPullbackCLE_symm_apply_of_pos K hK w₁C (Real.exp_pos u), Real.log_exp]
    change Complex.ofRealCLM (v₁ u / P u) = _
    simp
  simp_rw [hlogFun, div_eq_mul_inv]
  have hper_inv : ∀ j : ℤ, (P (x + (j : ℝ) * Real.log γ) : ℂ)⁻¹ = (P x : ℂ)⁻¹ := fun j ↦ by
    have hpx := hP_per.zsmul j x
    rw [zsmul_eq_mul] at hpx
    rw [hpx]
  simp_rw [hper_inv]
  have hts_eq : (∑' j : ℤ, (v₁ (x + (j : ℝ) * Real.log γ) : ℂ)) = (P x : ℂ) := by
    rw [hP_real x, logFun_periodizeCLM]
    rfl
  rw [tsum_mul_right, hts_eq]
  have hPne : (P x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith [hP_ge_one x])
  exact mul_inv_cancel₀ hPne

/-- Continuous `ℂ`-linear right inverse `SmoothPosRealQuot γ hγ →L[ℂ] 𝓓_{K}(ℝ, ℂ)` associated
to any smooth unit `u₁ : 𝓓_{K}(ℝ, ℂ)` satisfying
`(periodizeSupportedInCLM K hK γ hγ u₁).logFun = 1`. -/
@[nolint defsWithUnderscore]
noncomputable def sectionOfUnitSupportedInCLM (K : Compacts ℝ) (hK : (K : Set ℝ) ⊆ Set.Ioi 0)
    (γ : ℝ) (hγ : 1 < γ) (u₁ : 𝓓_{K}(ℝ, ℂ))
    (_hu₁ : (periodizeSupportedInCLM K hK γ hγ u₁).logFun = fun _ ↦ 1) :
    SmoothPosRealQuot γ hγ →L[ℂ] 𝓓_{K}(ℝ, ℂ) :=
  let L : Compacts ℝ := logCompacts K hK
  let v₁ : 𝓓_{L}(ℝ, ℂ) := logPullbackCLE K hK u₁
  let toLogLM : SmoothPosRealQuot γ hγ →ₗ[ℂ] 𝓓_{L}(ℝ, ℂ) :=
    { toFun ψ := ⟨fun u ↦ v₁ u * ψ.logFun u, v₁.contDiff.mul ψ.smooth', fun u hu ↦ by
        simp [v₁.zero_on_compl hu]⟩
      map_add' ψ₁ ψ₂ := ContDiffMapSupportedIn.ext fun u ↦ by
        change v₁ u * (ψ₁.logFun u + ψ₂.logFun u) = v₁ u * ψ₁.logFun u + v₁ u * ψ₂.logFun u
        ring
      map_smul' c ψ := ContDiffMapSupportedIn.ext fun u ↦ by
        change v₁ u * (c * ψ.logFun u) = c * (v₁ u * ψ.logFun u)
        ring }
  let toLogCLM : SmoothPosRealQuot γ hγ →L[ℂ] 𝓓_{L}(ℝ, ℂ) :=
    { toLinearMap := toLogLM
      cont := WithSeminorms.continuous_of_isBounded SmoothPosRealQuot.withSeminorms
        (ContDiffMapSupportedIn.withSeminorms ℂ ℝ ℂ ⊤ L) toLogLM fun i ↦ by
          let C : ℝ := ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * N[ℂ]_{L, j} v₁
          have hC : 0 ≤ C :=
            Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)
          refine ⟨Finset.range (i + 1), ⟨C, hC⟩, fun ψ ↦ ?_⟩
          refine (ContDiffMapSupportedIn.seminorm_top_le_iff ℂ
            (mul_nonneg hC (apply_nonneg _ _)) i (toLogLM ψ)).2 fun u _ ↦ ?_
          have hmul := norm_iteratedFDeriv_mul_le v₁.contDiff ψ.smooth' u (n := i) (mod_cast le_top)
          refine hmul.trans ?_
          have hterm : ∀ j ∈ Finset.range (i + 1),
              (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j (v₁ : ℝ → ℂ) u‖ *
                ‖iteratedFDeriv ℝ (i - j) ψ.logFun u‖ ≤
              (i.choose j : ℝ) * N[ℂ]_{L, j} v₁ *
                ((Finset.range (i + 1)).sup SmoothPosRealQuot.seminorm) ψ := fun j hj ↦ by
            have hj_le : i - j ∈ Finset.range (i + 1) := by
              rw [Finset.mem_range] at hj ⊢; omega
            have hv : ‖iteratedFDeriv ℝ j (v₁ : ℝ → ℂ) u‖ ≤ N[ℂ]_{L, j} v₁ :=
              ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℂ
            have hψ : ‖iteratedFDeriv ℝ (i - j) ψ.logFun u‖ ≤
                ((Finset.range (i + 1)).sup SmoothPosRealQuot.seminorm) ψ := by
              rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
              exact (SmoothPosRealQuot.le_seminorm (i - j) ψ u).trans
                (Seminorm.le_finset_sup_apply hj_le)
            gcongr
          calc ∑ j ∈ Finset.range (i + 1),
                  (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j (v₁ : ℝ → ℂ) u‖ *
                    ‖iteratedFDeriv ℝ (i - j) ψ.logFun u‖
              ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * N[ℂ]_{L, j} v₁ *
                  ((Finset.range (i + 1)).sup SmoothPosRealQuot.seminorm) ψ :=
                Finset.sum_le_sum hterm
            _ = C * ((Finset.range (i + 1)).sup SmoothPosRealQuot.seminorm) ψ := by
                rw [← Finset.sum_mul] }
  (logPullbackCLE K hK).symm.toContinuousLinearMap.comp toLogCLM

@[simp]
theorem sectionOfUnitSupportedInCLM_apply_of_pos (K : Compacts ℝ) (hK : (K : Set ℝ) ⊆ Set.Ioi 0)
    (γ : ℝ) (hγ : 1 < γ) (u₁ : 𝓓_{K}(ℝ, ℂ))
    (hu₁ : (periodizeSupportedInCLM K hK γ hγ u₁).logFun = fun _ ↦ 1)
    (ψ : SmoothPosRealQuot γ hγ) {t : ℝ} (ht : 0 < t) :
    sectionOfUnitSupportedInCLM K hK γ hγ u₁ hu₁ ψ t = u₁ t * ψ.logFun (Real.log t) := by
  change (logPullbackCLE K hK).symm _ t = _
  rw [logPullbackCLE_symm_apply_of_pos K hK _ ht]
  change (logPullbackCLE K hK u₁) (Real.log t) * ψ.logFun (Real.log t) = _
  rw [logPullbackCLE_apply, Real.exp_log ht]

/-- `sectionOfUnitSupportedInCLM` is a right inverse to `periodizeSupportedInCLM`. -/
theorem periodizeSupportedInCLM_comp_sectionOfUnitSupportedInCLM (K : Compacts ℝ)
    (hK : (K : Set ℝ) ⊆ Set.Ioi 0) (γ : ℝ) (hγ : 1 < γ) (u₁ : 𝓓_{K}(ℝ, ℂ))
    (hu₁ : (periodizeSupportedInCLM K hK γ hγ u₁).logFun = fun _ ↦ 1) :
    (periodizeSupportedInCLM K hK γ hγ).comp
        (sectionOfUnitSupportedInCLM K hK γ hγ u₁ hu₁) =
      ContinuousLinearMap.id ℂ (SmoothPosRealQuot γ hγ) := by
  ext ψ u
  rw [ContinuousLinearMap.comp_apply, logFun_periodizeSupportedInCLM,
    ContinuousLinearMap.id_apply]
  have hterm : ∀ k : ℤ,
      sectionOfUnitSupportedInCLM K hK γ hγ u₁ hu₁ ψ (Real.exp (u + (k : ℝ) * Real.log γ)) =
        u₁ (Real.exp (u + (k : ℝ) * Real.log γ)) * ψ.logFun u := fun k ↦ by
    rw [sectionOfUnitSupportedInCLM_apply_of_pos K hK γ hγ u₁ hu₁ ψ (Real.exp_pos _),
      Real.log_exp]
    have hps := ψ.periodic'.zsmul k u
    rw [zsmul_eq_mul] at hps
    rw [hps]
  simp_rw [hterm, tsum_mul_right]
  have hu₁_u := congrFun hu₁ u
  rw [logFun_periodizeSupportedInCLM] at hu₁_u
  rw [hu₁_u, one_mul]

/-- Canonical continuous `ℂ`-linear right inverse
`η : SmoothPosRealQuot γ hγ →L[ℂ] 𝓓_{K}(ℝ, ℂ)` to `periodizeSupportedInCLM K hK γ hγ`
under `IsQuotientInteriorCover (K : Set ℝ) γ`. -/
@[nolint defsWithUnderscore]
noncomputable def sectionSupportedInCLM (K : Compacts ℝ) (hK : (K : Set ℝ) ⊆ Set.Ioi 0)
    (γ : ℝ) (hγ : 1 < γ) (hcov : IsQuotientInteriorCover (K : Set ℝ) γ) :
    SmoothPosRealQuot γ hγ →L[ℂ] 𝓓_{K}(ℝ, ℂ) :=
  let hu₁ := exists_supportedIn_periodize_eq_one K hK γ hγ hcov
  sectionOfUnitSupportedInCLM K hK γ hγ hu₁.choose hu₁.choose_spec

/-- `sectionSupportedInCLM` is a right inverse to `periodizeSupportedInCLM`. -/
theorem periodizeSupportedInCLM_comp_sectionSupportedInCLM (K : Compacts ℝ)
    (hK : (K : Set ℝ) ⊆ Set.Ioi 0) (γ : ℝ) (hγ : 1 < γ)
    (hcov : IsQuotientInteriorCover (K : Set ℝ) γ) :
    (periodizeSupportedInCLM K hK γ hγ).comp (sectionSupportedInCLM K hK γ hγ hcov) =
      ContinuousLinearMap.id ℂ (SmoothPosRealQuot γ hγ) :=
  periodizeSupportedInCLM_comp_sectionOfUnitSupportedInCLM K hK γ hγ
    (exists_supportedIn_periodize_eq_one K hK γ hγ hcov).choose
    (exists_supportedIn_periodize_eq_one K hK γ hγ hcov).choose_spec

/-- `periodizeSupportedInCLM K hK γ hγ` is surjective under `IsQuotientInteriorCover`. -/
theorem surjective_periodizeSupportedInCLM (K : Compacts ℝ) (hK : (K : Set ℝ) ⊆ Set.Ioi 0)
    (γ : ℝ) (hγ : 1 < γ) (hcov : IsQuotientInteriorCover (K : Set ℝ) γ) :
    Function.Surjective (periodizeSupportedInCLM K hK γ hγ) := fun ψ ↦
  ⟨sectionSupportedInCLM K hK γ hγ hcov ψ, by
    simpa using DFunLike.congr_fun
      (periodizeSupportedInCLM_comp_sectionSupportedInCLM K hK γ hγ hcov) ψ⟩

/-- Canonical compact covering interval `[1/2, 2γ]` inside `(0, ∞)` for `γ > 1`. -/
@[nolint defsWithUnderscore]
noncomputable def canonicalCoverCompacts (γ : ℝ) : Compacts ℝ :=
  ⟨Icc (1 / 2) (2 * γ), isCompact_Icc⟩

/-- `canonicalCoverCompacts γ` lies in `(0, ∞)`. -/
theorem canonicalCoverCompacts_subset_Ioi (γ : ℝ) :
    (canonicalCoverCompacts γ : Set ℝ) ⊆ Set.Ioi 0 := fun _ hx ↦
  lt_of_lt_of_le (by norm_num) hx.1

/-- For `γ > 1`, `canonicalCoverCompacts γ` satisfies `IsQuotientInteriorCover`. -/
theorem isQuotientInteriorCover_canonical (γ : ℝ) (hγ : 1 < γ) :
    IsQuotientInteriorCover (canonicalCoverCompacts γ : Set ℝ) γ :=
  isQuotientInteriorCover_of_Icc_subset (c := 1 / 2) (d := 2 * γ)
    (by norm_num) hγ (by linarith) Subset.rfl

/-- Continuous `ℂ`-linear right inverse `SmoothPosRealQuot γ hγ →L[ℂ] ExpSchwartzPosReal` to
`periodizeCLM γ hγ`. -/
@[nolint defsWithUnderscore]
noncomputable def sectionExpSchwartzCLM (γ : ℝ) (hγ : 1 < γ) :
    SmoothPosRealQuot γ hγ →L[ℂ] ExpSchwartzPosReal :=
  (ofSupportedInExpSchwartzCLM (canonicalCoverCompacts γ)
      (canonicalCoverCompacts_subset_Ioi γ)).comp
    (sectionSupportedInCLM (canonicalCoverCompacts γ)
      (canonicalCoverCompacts_subset_Ioi γ) γ hγ (isQuotientInteriorCover_canonical γ hγ))

/-- `sectionExpSchwartzCLM γ hγ` is a right inverse to `periodizeCLM γ hγ`. -/
theorem periodizeCLM_comp_sectionExpSchwartzCLM (γ : ℝ) (hγ : 1 < γ) :
    (periodizeCLM γ hγ).comp (sectionExpSchwartzCLM γ hγ) =
      ContinuousLinearMap.id ℂ (SmoothPosRealQuot γ hγ) := by
  simpa [sectionExpSchwartzCLM, periodizeSupportedInCLM, ContinuousLinearMap.comp_assoc] using
    periodizeSupportedInCLM_comp_sectionSupportedInCLM (canonicalCoverCompacts γ)
      (canonicalCoverCompacts_subset_Ioi γ) γ hγ (isQuotientInteriorCover_canonical γ hγ)

/-- `periodizeCLM γ hγ` is surjective onto `SmoothPosRealQuot γ hγ`. -/
theorem surjective_periodizeCLM (γ : ℝ) (hγ : 1 < γ) :
    Function.Surjective (periodizeCLM γ hγ) := fun ψ ↦
  ⟨sectionExpSchwartzCLM γ hγ ψ, by
    simpa using DFunLike.congr_fun (periodizeCLM_comp_sectionExpSchwartzCLM γ hγ) ψ⟩

/-- Continuous `ℂ`-linear right inverse `SmoothPosRealQuot γ hγ →L[ℂ] 𝓢(ℝ, ℂ)` to
`periodizeSchwartzCLM γ hγ`. -/
@[nolint defsWithUnderscore]
noncomputable def sectionSchwartzCLM (γ : ℝ) (hγ : 1 < γ) :
    SmoothPosRealQuot γ hγ →L[ℂ] 𝓢(ℝ, ℂ) :=
  ExpSchwartzPosReal.toSchwartzLogCLM.comp (sectionExpSchwartzCLM γ hγ)

/-- `sectionSchwartzCLM γ hγ` is a right inverse to `periodizeSchwartzCLM γ hγ`. -/
theorem periodizeSchwartzCLM_comp_sectionSchwartzCLM (γ : ℝ) (hγ : 1 < γ) :
    (periodizeSchwartzCLM γ hγ).comp (sectionSchwartzCLM γ hγ) =
      ContinuousLinearMap.id ℂ (SmoothPosRealQuot γ hγ) :=
  periodizeCLM_comp_sectionExpSchwartzCLM γ hγ

/-- `periodizeSchwartzCLM γ hγ` is surjective onto `SmoothPosRealQuot γ hγ`. -/
theorem surjective_periodizeSchwartzCLM (γ : ℝ) (hγ : 1 < γ) :
    Function.Surjective (periodizeSchwartzCLM γ hγ) := fun ψ ↦
  ⟨sectionSchwartzCLM γ hγ ψ, by
    simpa using DFunLike.congr_fun (periodizeSchwartzCLM_comp_sectionSchwartzCLM γ hγ) ψ⟩

/-- Continuous `ℂ`-linear right section into `𝓓(posRealOpens, ℂ)` landing in functions supported
in `[1/2, 2γ]`. -/
@[nolint defsWithUnderscore]
noncomputable def sectionTestFunctionCLM (γ : ℝ) (hγ : 1 < γ) :
    SmoothPosRealQuot γ hγ →L[ℂ] 𝓓(posRealOpens, ℂ) :=
  (TestFunction.ofSupportedInCLM ℂ (Ω := posRealOpens)
      (canonicalCoverCompacts_subset_Ioi γ)).comp
    (sectionSupportedInCLM (canonicalCoverCompacts γ)
      (canonicalCoverCompacts_subset_Ioi γ) γ hγ (isQuotientInteriorCover_canonical γ hγ))

/-- Any continuous linear map `Φ : E →L[𝕜] F` admitting a continuous linear right inverse
`η : F →L[𝕜] E` induces a topological linear isomorphism `(E ⧸ ker Φ) ≃L[𝕜] F`. -/
@[nolint defsWithUnderscore]
def quotientEquivOfRightInverse {𝕜 E F : Type*} [Ring 𝕜]
    [TopologicalSpace E] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace F] [AddCommGroup F] [Module 𝕜 F]
    (Φ : E →L[𝕜] F) (η : F →L[𝕜] E) (hΦη : Φ.comp η = ContinuousLinearMap.id 𝕜 F) :
    (E ⧸ LinearMap.ker Φ.toLinearMap) ≃L[𝕜] F :=
  let N : Submodule 𝕜 E := LinearMap.ker Φ.toLinearMap
  let toLM : (E ⧸ N) →ₗ[𝕜] F := N.liftQ Φ.toLinearMap le_rfl
  let invLM : F →ₗ[𝕜] (E ⧸ N) := N.mkQ.comp η.toLinearMap
  { toLinearEquiv := LinearEquiv.ofLinearMap toLM invLM
      (LinearMap.ext fun y ↦ by
        change Φ (η y) = y
        exact DFunLike.congr_fun hΦη y)
      (LinearMap.ext fun q ↦ by
        obtain ⟨x, rfl⟩ := N.mkQ_surjective q
        change N.mkQ (η (Φ x)) = N.mkQ x
        rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        change Φ (η (Φ x) - x) = 0
        have hcomp := DFunLike.congr_fun hΦη (Φ x)
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hcomp
        rw [map_sub, hcomp, sub_self])
    continuous_toFun := N.isQuotientMap_mkQ.continuous_iff.mpr Φ.continuous
    continuous_invFun := N.continuous_mkQ.comp η.continuous }

@[simp]
theorem quotientEquivOfRightInverse_mk {𝕜 E F : Type*} [Ring 𝕜]
    [TopologicalSpace E] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace F] [AddCommGroup F] [Module 𝕜 F]
    (Φ : E →L[𝕜] F) (η : F →L[𝕜] E) (hΦη : Φ.comp η = ContinuousLinearMap.id 𝕜 F) (x : E) :
    quotientEquivOfRightInverse Φ η hΦη
        (Submodule.Quotient.mk (p := LinearMap.ker Φ.toLinearMap) x) = Φ x :=
  rfl

@[simp]
theorem quotientEquivOfRightInverse_symm_apply {𝕜 E F : Type*} [Ring 𝕜]
    [TopologicalSpace E] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace F] [AddCommGroup F] [Module 𝕜 F]
    (Φ : E →L[𝕜] F) (η : F →L[𝕜] E) (hΦη : Φ.comp η = ContinuousLinearMap.id 𝕜 F) (y : F) :
    (quotientEquivOfRightInverse Φ η hΦη).symm y =
      Submodule.Quotient.mk (p := LinearMap.ker Φ.toLinearMap) (η y) :=
  rfl

/-- For `γ > 1` and compact `K ⊆ (0, ∞)` satisfying `IsQuotientInteriorCover (K : Set ℝ) γ`,
`periodizeSupportedInCLM K hK γ hγ` induces a topological `ℂ`-linear isomorphism
`𝓓_{K}(ℝ, ℂ) ⧸ ker Φ_γ ≃L[ℂ] SmoothPosRealQuot γ hγ`. -/
@[nolint defsWithUnderscore]
noncomputable def periodizeSupportedInQuotCLE (K : Compacts ℝ) (hK : (K : Set ℝ) ⊆ Set.Ioi 0)
    (γ : ℝ) (hγ : 1 < γ) (hcov : IsQuotientInteriorCover (K : Set ℝ) γ) :
    (𝓓_{K}(ℝ, ℂ) ⧸ LinearMap.ker (periodizeSupportedInCLM K hK γ hγ).toLinearMap) ≃L[ℂ]
      SmoothPosRealQuot γ hγ :=
  quotientEquivOfRightInverse (periodizeSupportedInCLM K hK γ hγ)
    (sectionSupportedInCLM K hK γ hγ hcov)
    (periodizeSupportedInCLM_comp_sectionSupportedInCLM K hK γ hγ hcov)

@[simp]
theorem periodizeSupportedInQuotCLE_mk (K : Compacts ℝ) (hK : (K : Set ℝ) ⊆ Set.Ioi 0)
    (γ : ℝ) (hγ : 1 < γ) (hcov : IsQuotientInteriorCover (K : Set ℝ) γ) (φ : 𝓓_{K}(ℝ, ℂ)) :
    periodizeSupportedInQuotCLE K hK γ hγ hcov
        (Submodule.Quotient.mk
          (p := LinearMap.ker (periodizeSupportedInCLM K hK γ hγ).toLinearMap) φ) =
      periodizeSupportedInCLM K hK γ hγ φ :=
  rfl

@[simp]
theorem periodizeSupportedInQuotCLE_symm_apply (K : Compacts ℝ) (hK : (K : Set ℝ) ⊆ Set.Ioi 0)
    (γ : ℝ) (hγ : 1 < γ) (hcov : IsQuotientInteriorCover (K : Set ℝ) γ)
    (ψ : SmoothPosRealQuot γ hγ) :
    (periodizeSupportedInQuotCLE K hK γ hγ hcov).symm ψ =
      Submodule.Quotient.mk
        (p := LinearMap.ker (periodizeSupportedInCLM K hK γ hγ).toLinearMap)
        (sectionSupportedInCLM K hK γ hγ hcov ψ) :=
  rfl

/-- The quotient `𝓓_{K}(ℝ, ℂ) ⧸ ker (periodizeSupportedInCLM K hK γ hγ)` is a `ℂ`-Fréchet space. -/
theorem isFrechetSpace_supportedIn_quot (K : Compacts ℝ) (hK : (K : Set ℝ) ⊆ Set.Ioi 0)
    (γ : ℝ) (hγ : 1 < γ) :
    @IsFrechetSpace ℂ
      (𝓓_{K}(ℝ, ℂ) ⧸ LinearMap.ker (periodizeSupportedInCLM K hK γ hγ).toLinearMap) _ _ _
      (IsTopologicalAddGroup.rightUniformSpace _) := by
  have _ : IsFrechetSpace ℂ 𝓓_{K}(ℝ, ℂ) := isFrechetSpace_supportedIn K
  have hclosed : IsClosed
      (LinearMap.ker (periodizeSupportedInCLM K hK γ hγ).toLinearMap : Set 𝓓_{K}(ℝ, ℂ)) :=
    isClosed_singleton.preimage (periodizeSupportedInCLM K hK γ hγ).continuous
  exact IsFrechetSpace.quotient _ hclosed

/-- The quotient `𝓓_{K}(ℝ, ℂ) ⧸ ker (periodizeSupportedInCLM K hK γ hγ)` is a nuclear space. -/
theorem isNuclearSpace_supportedIn_quot (K : Compacts ℝ) (hK : (K : Set ℝ) ⊆ Set.Ioi 0)
    (γ : ℝ) (hγ : 1 < γ) :
    IsNuclearSpace ℂ
      (𝓓_{K}(ℝ, ℂ) ⧸ LinearMap.ker (periodizeSupportedInCLM K hK γ hγ).toLinearMap) := by
  have _ : PolynormableSpace ℂ 𝓓_{K}(ℝ, ℂ) :=
    (ContDiffMapSupportedIn.withSeminorms ℂ ℝ ℂ ⊤ K).toPolynormableSpace
  have _ : IsNuclearSpace ℂ 𝓓_{K}(ℝ, ℂ) := isNuclearSpace_supportedIn K
  exact IsNuclearSpace.quotient _

end SectionsAndQuotient

end PeriodicSchauder.Sec4_2_2
