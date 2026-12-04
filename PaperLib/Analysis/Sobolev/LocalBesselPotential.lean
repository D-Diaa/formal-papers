module

public import PaperLib.Analysis.Distribution.OneDimDistribution
public import TauCeti.Analysis.Distribution.Restriction
public import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz

import Mathlib.Analysis.Complex.OperatorNorm
import TauCeti.Analysis.Distribution.Order
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Sobolev.BesselPotential.Duality
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Lp
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Local Bessel-Potential Sobolev Spaces $H^s_{\mathrm{loc}}(\Omega, \mathbb{C})$

This module develops the general theory of local Bessel-potential Sobolev spaces
$H^s_{\mathrm{loc}}(\Omega, \mathbb{C})$ on open subsets $\Omega$ of a finite-dimensional real
inner product space $E$ (specializing directly to `EuclideanSpace ℝ (Fin n)`).

## Main declarations

* `TestFunction.toSchwartzOnCLM`: continuous extension by zero `𝓓(Ω, F) →L[ℝ] 𝓢(E, F)`.
* `TestFunction.exists_cutoff_chain`: nested smooth cutoff chains on an open set `Ω`.
* `TemperedDistribution.toDistributionOnLM`: restriction `𝓢'(E, F) →ₗ[ℂ] 𝓓'(Ω, F)` intertwining
  directional derivatives and temperate smooth multipliers.
* `Distribution.cutoffRealSchwartzCLM`, `Distribution.cutoffToTemperedCLM`,
  `Distribution.cutoffComplexToTemperedCLM`: smooth compactly supported cutoff extension
  `𝓓'(Ω, ℂ) →ₗ[ℂ] 𝓢'(E, ℂ)` with support, Leibniz, and product compatibility identities.
* `TemperedDistribution.HasFourierSobolevRep`,
  `TemperedDistribution.memSobolev_iff_hasFourierSobolevRep`,
  `TemperedDistribution.hasFourierSobolevRep_iff_exists_fun`,
  `TemperedDistribution.fourierSobolevNorm`: Fourier-side characterization and norm bridge for
  `H^s(E, F)`.
* `TemperedDistribution.memSobolev_neg_of_norm_apply_le`: negative-order duality criterion via
  `BesselPotentialSpace.dualEquiv`.
* `TemperedDistribution.norm_iteratedFDeriv_le_schwartzToBesselCLM`: Sobolev embedding derivative
  bound for Schwartz functions.
* `TemperedDistribution.exists_memSobolev_of_isCompact_dsupport`: compactly supported tempered
  distributions belong to `H^s` for some real `s`.
* `Distribution.MemLocalSobolev`: local Bessel-potential Sobolev regularity `H^s_{\mathrm{loc}}(Ω)`
  with vector-space, monotonicity, derivative, smooth-multiplier, partition-of-unity localization,
  global-to-local, and `H^\infty_{\mathrm{loc}} \Rightarrow C^\infty` APIs.
* `Distribution.complexDelta`, `Distribution.memLocalSobolev_delta`,
  `Distribution.not_memLocalSobolev_delta`: sharp Sobolev threshold and non-vacuity witnesses for
  the complex Dirac distribution.
-/

@[expose] public section

noncomputable section

open Complex Filter FourierTransform LineDeriv MeasureTheory Module Set TopologicalSpace
open scoped BesselPotentialSpace ContDiff Distributions ENNReal NNReal Real SchwartzMap Topology

/-! ### Section 1: Open-domain test/distribution maps and cutoff-to-tempered extension -/

namespace TestFunction

section ToSchwartzOn

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Continuous `ℝ`-linear inclusion `𝓓(Ω, F) →L[ℝ] 𝓢(E, F)` extending test functions on an open
set `Ω` by zero outside `Ω`. -/
def toSchwartzOnCLM (Ω : Opens E) : 𝓓(Ω, F) →L[ℝ] 𝓢(E, F) :=
  TestFunction.toSchwartzMapCLMOneDimDistribution.comp (TestFunction.monoCLM ℝ)

/-- Definitional unfolding of `TestFunction.toSchwartzOnCLM`. -/
theorem toSchwartzOnCLM_def (Ω : Opens E) :
    (toSchwartzOnCLM Ω : 𝓓(Ω, F) →L[ℝ] 𝓢(E, F)) =
      TestFunction.toSchwartzMapCLMOneDimDistribution.comp (TestFunction.monoCLM ℝ) :=
  rfl

@[simp, grind =]
theorem toSchwartzOnCLM_apply (Ω : Opens E) (φ : 𝓓(Ω, F)) (x : E) :
    toSchwartzOnCLM Ω φ x = φ x := by
  simp [toSchwartzOnCLM, TestFunction.monoCLM_apply, le_top]

/-- `TestFunction.toSchwartzOnCLM` commutes with directional differentiation. -/
theorem toSchwartzOnCLM_lineDerivOp (Ω : Opens E) (v : E) (φ : 𝓓(Ω, F)) :
    toSchwartzOnCLM Ω (∂_{v} φ) = ∂_{v} (toSchwartzOnCLM Ω φ) := by
  ext x
  rw [toSchwartzOnCLM_apply, TestFunction.lineDerivOp_apply_eq_fderiv,
    SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hcoe : (toSchwartzOnCLM Ω φ : E → F) = (φ : E → F) := funext (toSchwartzOnCLM_apply Ω φ)
  rw [hcoe]

/-- `TestFunction.toSchwartzOnCLM` intertwines real temperate multiplication. -/
theorem toSchwartzOnCLM_smulLeftCLM (Ω : Opens E) {g : E → ℝ} (hg : g.HasTemperateGrowth)
    (φ : 𝓓(Ω, ℝ)) :
    (toSchwartzOnCLM Ω (TestFunction.smulLeftCLM (hg.1.of_le (by simp)) φ)).postcompCLM
        Complex.ofRealCLM =
      SchwartzMap.smulLeftCLM ℂ (fun x ↦ (g x : ℂ))
        ((toSchwartzOnCLM Ω φ).postcompCLM Complex.ofRealCLM) := by
  have hgC : (fun x ↦ (g x : ℂ)).HasTemperateGrowth := Complex.hasTemperateGrowth_ofReal.comp hg
  ext x
  simp [SchwartzMap.smulLeftCLM_apply_apply hgC]

end ToSchwartzOn

section CutoffChain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Nested smooth cutoff chains.** For every compact subset `K ⊆ Ω` and length `m : ℕ`, there is
a chain `χ 0, …, χ m ∈ 𝓓(Ω, ℝ)` taking values in `[0, 1]` such that `χ 0 = 1` near `K` and each
`χ (i + 1)` equals `1` on a neighborhood of `tsupport (χ i)`. -/
theorem exists_cutoff_chain {Ω : Opens E} {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) (m : ℕ) :
    ∃ χ : Fin (m + 1) → 𝓓(Ω, ℝ),
      (∀ i x, χ i x ∈ Icc 0 1) ∧
      (∀ᶠ x in 𝓝ˢ K, χ 0 x = 1) ∧
      (∀ i : Fin m, ∀ᶠ x in 𝓝ˢ (tsupport (χ i.castSucc)), χ i.succ x = 1) := by
  induction m with
  | zero =>
    obtain ⟨χ₀, hχ₀1, hχ₀01⟩ := TestFunction.exists_eventually_eq_one (n := ⊤) hK hKΩ
    exact ⟨fun _ ↦ χ₀, fun _ ↦ hχ₀01, hχ₀1, fun i ↦ i.elim0⟩
  | succ m ih =>
    obtain ⟨χ, h01, h0, hstep⟩ := ih
    let last : 𝓓(Ω, ℝ) := χ (Fin.last m)
    obtain ⟨χ_next, hnext1, hnext01⟩ :=
      TestFunction.exists_eventually_eq_one (n := ⊤) last.hasCompactSupport last.tsupport_subset
    refine ⟨Fin.snoc χ χ_next, fun i x ↦ ?_, ?_, fun i ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa using hnext01 x
      · simpa using h01 j x
    · simpa [Fin.snoc_castSucc] using h0
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa [last, Fin.snoc_castSucc, Fin.snoc_last] using hnext1
      · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
        exact hstep j

end CutoffChain

end TestFunction

namespace TemperedDistribution

section ToDistributionOn

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup F] [Module ℝ F] [Module ℂ F] [IsScalarTower ℝ ℂ F]
  [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [ContinuousConstSMul ℂ F]

/-- Canonical `ℂ`-linear restriction map `𝓢'(E, F) →ₗ[ℂ] 𝓓'(Ω, F)` to an open subset `Ω ⊆ E`. -/
def toDistributionOnLM (Ω : Opens E) : 𝓢'(E, F) →ₗ[ℂ] 𝓓'(Ω, F) where
  toFun u := Distribution.restrictCLM (toDistributionLM u)
  map_add' _ _ := by ext φ; simp
  map_smul' _ _ := by ext φ; simp

/-- Definitional unfolding of `TemperedDistribution.toDistributionOnLM`. -/
theorem toDistributionOnLM_def (Ω : Opens E) (u : 𝓢'(E, F)) :
    toDistributionOnLM Ω u = Distribution.restrictCLM (toDistributionLM u) :=
  rfl

@[simp, grind =]
theorem toDistributionOnLM_apply (Ω : Opens E) (u : 𝓢'(E, F)) (φ : 𝓓(Ω, ℝ)) :
    toDistributionOnLM Ω u φ =
      u ((TestFunction.toSchwartzOnCLM Ω φ).postcompCLM Complex.ofRealCLM) := by
  rw [toDistributionOnLM_def, Distribution.restrictCLM_apply]
  rfl

/-- Restricting to `⊤ : Opens E` recovers `TemperedDistribution.toDistributionLM`. -/
@[simp]
theorem toDistributionOnLM_top (u : 𝓢'(E, F)) :
    toDistributionOnLM (⊤ : Opens E) u = toDistributionLM u := by
  ext φ
  simp [toDistributionOnLM_def]

/-- `TemperedDistribution.toDistributionOnLM` commutes with directional differentiation. -/
theorem toDistributionOnLM_lineDerivOp (Ω : Opens E) (v : E) (u : 𝓢'(E, F)) :
    toDistributionOnLM Ω (∂_{v} u) = ∂_{v} (toDistributionOnLM Ω u) := by
  have hderiv (φ : 𝓓(Ω, ℝ)) :
      (TestFunction.toSchwartzOnCLM Ω (∂_{v} φ)).postcompCLM Complex.ofRealCLM =
        ∂_{v} ((TestFunction.toSchwartzOnCLM Ω φ).postcompCLM Complex.ofRealCLM) := by
    ext x
    rw [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
      TestFunction.toSchwartzOnCLM_apply, TestFunction.lineDerivOp_apply_eq_fderiv,
      SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have hcoe : ((TestFunction.toSchwartzOnCLM Ω φ).postcompCLM Complex.ofRealCLM : E → ℂ) =
        Complex.ofRealCLM ∘ (φ : E → ℝ) := funext fun y ↦ by simp
    rw [hcoe, (Complex.ofRealCLM.hasFDerivAt.comp x
      (φ.contDiff.differentiable (by simp) x).hasFDerivAt).fderiv]
    rfl
  ext φ
  rw [toDistributionOnLM_apply, lineDerivOp_apply_apply, Distribution.lineDerivOp_apply_apply,
    toDistributionOnLM_apply, map_neg, map_neg, map_neg, map_neg, hderiv]

/-- `TemperedDistribution.toDistributionOnLM` intertwines real temperate multiplication. -/
theorem toDistributionOnLM_smulLeftCLM (Ω : Opens E) {g : E → ℝ} (hg : g.HasTemperateGrowth)
    (u : 𝓢'(E, F)) :
    toDistributionOnLM Ω (TemperedDistribution.smulLeftCLM F (fun x ↦ (g x : ℂ)) u) =
      Distribution.smulLeftCLM (hg.1.of_le (by simp)) (toDistributionOnLM Ω u) := by
  rw [toDistributionOnLM_def, toDistributionOnLM_def, toDistributionLM_smulLeftCLM_ofReal hg,
    Distribution.restrictCLM_smulLeftCLM]

/-- The classical distributional support of `toDistributionOnLM Ω u` lies in `dsupport u`. -/
theorem dsupport_toDistributionOnLM_subset (Ω : Opens E) (u : 𝓢'(E, F)) :
    Distribution.dsupport (toDistributionOnLM Ω u) ⊆ Distribution.dsupport u := by
  refine compl_subset_compl.1 fun x hx ↦ ?_
  obtain ⟨U, hvan, hU, hxU⟩ := (Distribution.notMem_dsupport_iff x).1 hx
  refine (Distribution.notMem_dsupport_iff x).2 ⟨U, fun φ hφ ↦ ?_, hU, hxU⟩
  rw [toDistributionOnLM_apply]
  refine hvan _ ?_
  have hcoe : ((TestFunction.toSchwartzOnCLM Ω φ).postcompCLM Complex.ofRealCLM : E → ℂ) =
      Complex.ofRealCLM ∘ (φ : E → ℝ) := funext fun _ ↦ by simp
  rw [hcoe]
  exact (tsupport_comp_subset Complex.ofReal_zero φ).trans hφ

/-- The classical distributional support of `toDistributionLM u` is contained in `dsupport u`. -/
theorem dsupport_toDistributionLM_subset (u : 𝓢'(E, F)) :
    Distribution.dsupport (toDistributionLM u) ⊆ Distribution.dsupport u := by
  rw [← toDistributionOnLM_top]
  exact dsupport_toDistributionOnLM_subset (⊤ : Opens E) u

end ToDistributionOn

end TemperedDistribution

namespace Distribution

section CutoffToTempered

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}

/-- Every iterated derivative of a test function is globally bounded. -/
private lemma exists_bound_iteratedFDeriv (φ : 𝓓(Ω, ℝ)) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : E, ‖iteratedFDeriv ℝ j (φ : E → ℝ) x‖ ≤ B := by
  obtain ⟨B, hB⟩ := ((φ.contDiff.continuous_iteratedFDeriv
    (mod_cast le_top)).norm).bddAbove_range_of_hasCompactSupport
    ((φ.hasCompactSupport.iteratedFDeriv j).comp_left norm_zero)
  exact ⟨max 0 B, le_max_left _ _, fun x ↦ (hB (mem_range_self x)).trans (le_max_right _ _)⟩

/-- Continuous `ℝ`-linear cutoff multiplication `ψ ↦ φ * ψ` from `𝓢(E, ℝ)` to `𝓓(Ω, ℝ)` for a
real test function `φ ∈ 𝓓(Ω, ℝ)`. -/
def cutoffRealSchwartzCLM (φ : 𝓓(Ω, ℝ)) : 𝓢(E, ℝ) →L[ℝ] 𝓓(Ω, ℝ) :=
  let K : Compacts E := ⟨tsupport (φ : E → ℝ), φ.hasCompactSupport⟩
  let P : 𝓢(E, ℝ) →ₗ[ℝ] 𝓓^{⊤}_{K}(E, ℝ) :=
    { toFun ψ :=
        ⟨fun x ↦ φ x * ψ x, φ.contDiff.mul (ψ.smooth ⊤),
          fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]⟩
      map_add' ψ₁ ψ₂ := ContDiffMapSupportedIn.ext fun x ↦ by
        change φ x * (ψ₁ x + ψ₂ x) = φ x * ψ₁ x + φ x * ψ₂ x; ring
      map_smul' c ψ := ContDiffMapSupportedIn.ext fun x ↦ by
        change φ x * (c * ψ x) = c * (φ x * ψ x); ring }
  let L : 𝓢(E, ℝ) →L[ℝ] 𝓓^{⊤}_{K}(E, ℝ) :=
    { toLinearMap := P
      cont := by
        refine WithSeminorms.continuous_of_isBounded (schwartz_withSeminorms ℝ E ℝ)
          (ContDiffMapSupportedIn.withSeminorms ℝ E ℝ ⊤ K) P (.of_real fun i ↦ ?_)
        choose B hB_nonneg hB using exists_bound_iteratedFDeriv φ
        let C : ℝ := ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * B j
        have hC_nonneg : 0 ≤ C :=
          Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hB_nonneg j)
        let s : Finset (ℕ × ℕ) := (Finset.range (i + 1)).image (fun j ↦ (0, j))
        refine ⟨s, C, fun ψ ↦ ((P ψ).seminorm_le_iff ℝ (by positivity) i).2 fun _ x _ ↦ ?_⟩
        have hfun : (P ψ : E → ℝ) = fun y ↦ φ y • ψ y := funext fun _ ↦ rfl
        rw [hfun]
        have hφi : ContDiff ℝ (i : WithTop ℕ∞) (φ : E → ℝ) :=
          φ.contDiff.of_le (by exact_mod_cast le_top)
        have hψi : ContDiff ℝ (i : WithTop ℕ∞) (ψ : E → ℝ) :=
          (ψ.smooth ⊤).of_le (by exact_mod_cast le_top)
        refine (norm_iteratedFDeriv_smul_le (n := i) hφi hψi x le_rfl).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjle : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hij_mem : (0, i - j) ∈ s :=
          Finset.mem_image.mpr ⟨i - j, Finset.mem_range.mpr (by omega), rfl⟩
        have hψ_le : ‖iteratedFDeriv ℝ (i - j) (ψ : E → ℝ) x‖ ≤
            (s.sup (schwartzSeminormFamily ℝ E ℝ)) ψ :=
          (by simpa using ψ.le_seminorm ℝ 0 (i - j) x :
            ‖iteratedFDeriv ℝ (i - j) (ψ : E → ℝ) x‖ ≤
              schwartzSeminormFamily ℝ E ℝ (0, i - j) ψ).trans
            (Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℝ E ℝ) hij_mem) ψ)
        calc (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j (φ : E → ℝ) x‖ *
                ‖iteratedFDeriv ℝ (i - j) (ψ : E → ℝ) x‖
            ≤ (i.choose j : ℝ) * B j * (s.sup (schwartzSeminormFamily ℝ E ℝ)) ψ := by
              gcongr
              · exact mul_nonneg (Nat.cast_nonneg _) (hB_nonneg j)
              · exact hB j x }
  (TestFunction.ofSupportedInCLM ℝ (K := K) φ.tsupport_subset).comp L

@[simp, grind =]
theorem cutoffRealSchwartzCLM_apply (φ : 𝓓(Ω, ℝ)) (ψ : 𝓢(E, ℝ)) (x : E) :
    cutoffRealSchwartzCLM φ ψ x = φ x * ψ x :=
  rfl

/-- The support of `cutoffRealSchwartzCLM φ ψ` lies in `tsupport φ ∩ tsupport ψ`. -/
theorem tsupport_cutoffRealSchwartzCLM_subset (φ : 𝓓(Ω, ℝ)) (ψ : 𝓢(E, ℝ)) :
    tsupport (cutoffRealSchwartzCLM φ ψ : E → ℝ) ⊆ tsupport φ ∩ tsupport ψ :=
  subset_inter tsupport_mul_subset_left tsupport_mul_subset_right

/-- Product rule for `cutoffRealSchwartzCLM` and directional derivatives. -/
theorem cutoffRealSchwartzCLM_lineDerivOp (φ : 𝓓(Ω, ℝ)) (v : E) (ψ : 𝓢(E, ℝ)) :
    ∂_{v} (cutoffRealSchwartzCLM φ ψ) =
      cutoffRealSchwartzCLM (∂_{v} φ) ψ + cutoffRealSchwartzCLM φ (∂_{v} ψ) := by
  ext x
  rw [TestFunction.lineDerivOp_apply_eq_fderiv, add_apply,
    cutoffRealSchwartzCLM_apply, cutoffRealSchwartzCLM_apply,
    TestFunction.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hfun : (cutoffRealSchwartzCLM φ ψ : E → ℝ) = (φ : E → ℝ) * (ψ : E → ℝ) := rfl
  rw [hfun,
    ((φ.contDiff.differentiable (by simp) x).hasFDerivAt.mul
      ((ψ.smooth ⊤).differentiable (by simp) x).hasFDerivAt).fderiv]
  simp [mul_comm, add_comm]

/-- Multiplying a complex distribution `u ∈ 𝓓'(Ω, ℂ)` by a real test function `φ ∈ 𝓓(Ω, ℝ)` and
extending by zero to a tempered distribution `𝓢'(E, ℂ)`, via real/imaginary splitting of complex
Schwartz test functions. -/
def cutoffToTemperedCLM (φ : 𝓓(Ω, ℝ)) : 𝓓'(Ω, ℂ) →ₗ[ℂ] 𝓢'(E, ℂ) where
  toFun u :=
    ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _
      { toFun η :=
          u (cutoffRealSchwartzCLM φ (η.postcompCLM Complex.reCLM)) +
            Complex.I * u (cutoffRealSchwartzCLM φ (η.postcompCLM Complex.imCLM))
        map_add' η₁ η₂ := by simp only [map_add]; ring
        map_smul' c η := by
          have hre : (c • η).postcompCLM Complex.reCLM =
              c.re • η.postcompCLM Complex.reCLM - c.im • η.postcompCLM Complex.imCLM := by
            ext x; simp
          have him : (c • η).postcompCLM Complex.imCLM =
              c.re • η.postcompCLM Complex.imCLM + c.im • η.postcompCLM Complex.reCLM := by
            ext x; simp
          simp only [hre, him, map_sub, map_add, map_smul, RingHom.id_apply, Complex.real_smul]
          conv_rhs => rw [← Complex.re_add_im c]
          ring_nf
          rw [Complex.I_sq]
          ring
        cont := by fun_prop }
  map_add' u₁ u₂ := by
    ext η
    change (u₁ + u₂) _ + Complex.I * (u₁ + u₂) _ =
      (u₁ _ + Complex.I * u₁ _) + (u₂ _ + Complex.I * u₂ _)
    simp only [add_apply]
    ring
  map_smul' c u := by
    ext η
    change (c • u) _ + Complex.I * (c • u) _ = c * (u _ + Complex.I * u _)
    simp only [smul_apply, smul_eq_mul]
    ring

/-- Evaluation formula for `Distribution.cutoffToTemperedCLM`. -/
@[grind =]
theorem cutoffToTemperedCLM_apply (φ : 𝓓(Ω, ℝ)) (u : 𝓓'(Ω, ℂ)) (η : 𝓢(E, ℂ)) :
    cutoffToTemperedCLM φ u η =
      u (cutoffRealSchwartzCLM φ (η.postcompCLM Complex.reCLM)) +
        Complex.I * u (cutoffRealSchwartzCLM φ (η.postcompCLM Complex.imCLM)) :=
  rfl

/-- On real Schwartz functions embedded into `𝓢(E, ℂ)`, `cutoffToTemperedCLM φ u` evaluates `u` on
`cutoffRealSchwartzCLM φ ψ`. -/
@[simp]
theorem cutoffToTemperedCLM_apply_ofReal (φ : 𝓓(Ω, ℝ)) (u : 𝓓'(Ω, ℂ)) (ψ : 𝓢(E, ℝ)) :
    cutoffToTemperedCLM φ u (ψ.postcompCLM Complex.ofRealCLM) = u (cutoffRealSchwartzCLM φ ψ) := by
  have hre : (ψ.postcompCLM Complex.ofRealCLM).postcompCLM Complex.reCLM = ψ := by ext x; simp
  have him : (ψ.postcompCLM Complex.ofRealCLM).postcompCLM Complex.imCLM = 0 := by ext x; simp
  simp [cutoffToTemperedCLM_apply, hre, him]

@[simp]
theorem cutoffToTemperedCLM_zero_left (u : 𝓓'(Ω, ℂ)) :
    cutoffToTemperedCLM (0 : 𝓓(Ω, ℝ)) u = 0 := by
  ext η
  have h0 (ψ : 𝓢(E, ℝ)) : cutoffRealSchwartzCLM (0 : 𝓓(Ω, ℝ)) ψ = 0 := by ext x; simp
  simp [cutoffToTemperedCLM_apply, h0]

theorem cutoffToTemperedCLM_add_left (φ₁ φ₂ : 𝓓(Ω, ℝ)) (u : 𝓓'(Ω, ℂ)) :
    cutoffToTemperedCLM (φ₁ + φ₂) u = cutoffToTemperedCLM φ₁ u + cutoffToTemperedCLM φ₂ u := by
  ext η
  have hadd (ψ : 𝓢(E, ℝ)) :
      cutoffRealSchwartzCLM (φ₁ + φ₂) ψ =
        cutoffRealSchwartzCLM φ₁ ψ + cutoffRealSchwartzCLM φ₂ ψ := by
    ext x; simp [add_mul]
  simp only [cutoffToTemperedCLM_apply, hadd, map_add, add_apply]
  ring

theorem cutoffToTemperedCLM_smul_left (c : ℝ) (φ : 𝓓(Ω, ℝ)) (u : 𝓓'(Ω, ℂ)) :
    cutoffToTemperedCLM (c • φ) u = (c : ℂ) • cutoffToTemperedCLM φ u := by
  ext η
  have hsmul (ψ : 𝓢(E, ℝ)) :
      cutoffRealSchwartzCLM (c • φ) ψ = c • cutoffRealSchwartzCLM φ ψ := by
    ext x; simp [mul_assoc]
  simp only [cutoffToTemperedCLM_apply, hsmul, map_smul, smul_apply, Complex.real_smul,
    smul_eq_mul]
  ring

theorem cutoffToTemperedCLM_sum_left {ι : Type*} (s : Finset ι) (φ : ι → 𝓓(Ω, ℝ))
    (u : 𝓓'(Ω, ℂ)) :
    cutoffToTemperedCLM (∑ i ∈ s, φ i) u = ∑ i ∈ s, cutoffToTemperedCLM (φ i) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, cutoffToTemperedCLM_add_left, ih]

/-- Restricting `cutoffToTemperedCLM φ u` back to `𝓓'(Ω, ℂ)` recovers `φ • u`. -/
@[simp]
theorem toDistributionOnLM_cutoffToTemperedCLM (φ : 𝓓(Ω, ℝ)) (u : 𝓓'(Ω, ℂ)) :
    TemperedDistribution.toDistributionOnLM Ω (cutoffToTemperedCLM φ u) =
      Distribution.smulLeftCLM φ.contDiff u := by
  ext ψ
  rw [TemperedDistribution.toDistributionOnLM_apply, cutoffToTemperedCLM_apply_ofReal,
    Distribution.smulLeftCLM_apply]
  congr 1
  ext x
  simp

/-- Cutting off the restriction of a tempered distribution `u ∈ 𝓢'(E, ℂ)` to `Ω` agrees with
temperate multiplication `TemperedDistribution.smulLeftCLM ℂ (fun x ↦ (φ x : ℂ)) u`. -/
theorem cutoffToTemperedCLM_toDistributionOnLM (φ : 𝓓(Ω, ℝ)) (u : 𝓢'(E, ℂ)) :
    cutoffToTemperedCLM φ (TemperedDistribution.toDistributionOnLM Ω u) =
      TemperedDistribution.smulLeftCLM ℂ (fun x ↦ (φ x : ℂ)) u := by
  have hφ : (fun x ↦ (φ x : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp (φ.hasCompactSupport.hasTemperateGrowth φ.contDiff)
  ext η
  rw [cutoffToTemperedCLM_apply, TemperedDistribution.toDistributionOnLM_apply,
    TemperedDistribution.toDistributionOnLM_apply, TemperedDistribution.smulLeftCLM_apply_apply,
    ← smul_eq_mul, ← map_smul, ← map_add]
  congr 1
  ext x
  simp only [add_apply, smul_apply, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
    TestFunction.toSchwartzOnCLM_apply, cutoffRealSchwartzCLM_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, smul_eq_mul, SchwartzMap.smulLeftCLM_apply_apply hφ, Complex.ofReal_mul]
  conv_rhs => rw [← Complex.re_add_im (η x)]
  ring

/-- The tempered distributional support of `cutoffToTemperedCLM φ u` is contained in `tsupport φ`
(hence is compact). -/
theorem dsupport_cutoffToTemperedCLM_subset (φ : 𝓓(Ω, ℝ)) (u : 𝓓'(Ω, ℂ)) :
    dsupport (cutoffToTemperedCLM φ u) ⊆ tsupport φ := by
  have hvan : IsVanishingOn (cutoffToTemperedCLM φ u) (tsupport φ)ᶜ := by
    intro η hη
    have hzero (L : ℂ →L[ℝ] ℝ) : cutoffRealSchwartzCLM φ (η.postcompCLM L) = 0 := by
      ext x
      by_cases hx : x ∈ tsupport φ
      · have hxη : x ∉ tsupport η := fun h ↦ hη h hx
        simp [image_eq_zero_of_notMem_tsupport hxη]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    simp [cutoffToTemperedCLM_apply, hzero]
  have h := (hvan.disjoint_dsupport (isClosed_tsupport (φ : E → ℝ)).isOpen_compl).subset_compl_left
  rwa [compl_compl] at h

/-- Leibniz rule for `cutoffToTemperedCLM φ (∂_{v} u)`:
`φ • (∂_{v} u) = ∂_{v} (φ • u) - (∂_{v} φ) • u` as tempered distributions. -/
theorem cutoffToTemperedCLM_lineDerivOp (φ : 𝓓(Ω, ℝ)) (v : E) (u : 𝓓'(Ω, ℂ)) :
    cutoffToTemperedCLM φ (∂_{v} u) =
      ∂_{v} (cutoffToTemperedCLM φ u) - cutoffToTemperedCLM (∂_{v} φ) u := by
  have hpart (L : ℂ →L[ℝ] ℝ) (η : 𝓢(E, ℂ)) :
      (∂_{v} η).postcompCLM L = ∂_{v} (η.postcompCLM L) := by
    ext x
    rw [SchwartzMap.postcompCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
      SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have hcoe : (η.postcompCLM L : E → ℝ) = L ∘ (η : E → ℂ) := funext fun _ ↦ rfl
    rw [hcoe, (L.hasFDerivAt.comp x ((η.smooth ⊤).differentiable (by simp) x).hasFDerivAt).fderiv]
    rfl
  have hreal (ψ : 𝓢(E, ℝ)) :
      (∂_{v} u) (cutoffRealSchwartzCLM φ ψ) =
        -u (cutoffRealSchwartzCLM φ (∂_{v} ψ)) - u (cutoffRealSchwartzCLM (∂_{v} φ) ψ) := by
    rw [Distribution.lineDerivOp_apply_apply, cutoffRealSchwartzCLM_lineDerivOp, map_neg, map_add]
    ring
  ext η
  rw [sub_apply, TemperedDistribution.lineDerivOp_apply_apply, cutoffToTemperedCLM_apply,
    cutoffToTemperedCLM_apply, cutoffToTemperedCLM_apply, map_neg, map_neg, map_neg, map_neg,
    map_neg, map_neg, hpart Complex.reCLM, hpart Complex.imCLM, hreal, hreal]
  ring

/-- Product compatibility: `cutoffToTemperedCLM (φ₁ * φ₂) u` equals temperate multiplication of
`cutoffToTemperedCLM φ₂ u` by `φ₁`. -/
theorem cutoffToTemperedCLM_mul (φ₁ φ₂ : 𝓓(Ω, ℝ)) (u : 𝓓'(Ω, ℂ)) :
    cutoffToTemperedCLM (TestFunction.smulLeftCLM φ₁.contDiff φ₂) u =
      TemperedDistribution.smulLeftCLM ℂ (fun x ↦ (φ₁ x : ℂ)) (cutoffToTemperedCLM φ₂ u) := by
  have hφ₁ : (fun x ↦ (φ₁ x : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp (φ₁.hasCompactSupport.hasTemperateGrowth φ₁.contDiff)
  have hpart (L : ℂ →L[ℝ] ℝ) (η : 𝓢(E, ℂ)) :
      cutoffRealSchwartzCLM (TestFunction.smulLeftCLM φ₁.contDiff φ₂) (η.postcompCLM L) =
        cutoffRealSchwartzCLM φ₂
          ((SchwartzMap.smulLeftCLM ℂ (fun x ↦ (φ₁ x : ℂ)) η).postcompCLM L) := by
    ext x
    simp only [cutoffRealSchwartzCLM_apply, TestFunction.smulLeftCLM_apply, smul_eq_mul,
      SchwartzMap.postcompCLM_apply, SchwartzMap.smulLeftCLM_apply_apply hφ₁]
    rw [← Complex.real_smul, map_smul, smul_eq_mul]
    ring
  ext η
  rw [cutoffToTemperedCLM_apply, TemperedDistribution.smulLeftCLM_apply_apply,
    cutoffToTemperedCLM_apply, hpart Complex.reCLM, hpart Complex.imCLM]

/-- Smooth multiplication compatibility: cutting off `g • u` by `φ` is cutting off `u` by
`g • φ`. -/
theorem cutoffToTemperedCLM_smulLeftCLM {g : E → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (φ : 𝓓(Ω, ℝ))
    (u : 𝓓'(Ω, ℂ)) :
    cutoffToTemperedCLM φ (Distribution.smulLeftCLM hg u) =
      cutoffToTemperedCLM (TestFunction.smulLeftCLM hg φ) u := by
  ext η
  have hpart (ψ : 𝓢(E, ℝ)) :
      TestFunction.smulLeftCLM hg (cutoffRealSchwartzCLM φ ψ) =
        cutoffRealSchwartzCLM (TestFunction.smulLeftCLM hg φ) ψ := by
    ext x; simp [mul_assoc]
  simp only [cutoffToTemperedCLM_apply, Distribution.smulLeftCLM_apply, hpart]

/-- Complex-cutoff extension `𝓓'(Ω, ℂ) →ₗ[ℂ] 𝓢'(E, ℂ)` for a complex test function `φ ∈ 𝓓(Ω, ℂ)`,
defined by `re φ • u + i (im φ • u)`. -/
def cutoffComplexToTemperedCLM (φ : 𝓓(Ω, ℂ)) : 𝓓'(Ω, ℂ) →ₗ[ℂ] 𝓢'(E, ℂ) :=
  cutoffToTemperedCLM (TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM φ) +
    Complex.I • cutoffToTemperedCLM (TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM φ)

/-- Definitional unfolding of `Distribution.cutoffComplexToTemperedCLM`. -/
theorem cutoffComplexToTemperedCLM_def (φ : 𝓓(Ω, ℂ)) (u : 𝓓'(Ω, ℂ)) :
    cutoffComplexToTemperedCLM φ u =
      cutoffToTemperedCLM (TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM φ) u +
        Complex.I • cutoffToTemperedCLM (TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM φ) u :=
  rfl

@[grind =]
theorem cutoffComplexToTemperedCLM_apply (φ : 𝓓(Ω, ℂ)) (u : 𝓓'(Ω, ℂ)) (η : 𝓢(E, ℂ)) :
    cutoffComplexToTemperedCLM φ u η =
      cutoffToTemperedCLM (TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM φ) u η +
        Complex.I * cutoffToTemperedCLM (TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM φ) u η :=
  rfl

/-- On real test functions embedded into `𝓓(Ω, ℂ)`, `cutoffComplexToTemperedCLM` agrees with
`cutoffToTemperedCLM`. -/
@[simp]
theorem cutoffComplexToTemperedCLM_postcompCLM_ofRealCLM (φ : 𝓓(Ω, ℝ)) (u : 𝓓'(Ω, ℂ)) :
    cutoffComplexToTemperedCLM (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ) u =
      cutoffToTemperedCLM φ u := by
  have hre : TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM
      (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ) = φ := by ext x; simp
  have him : TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM
      (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ) = 0 := by ext x; simp
  rw [cutoffComplexToTemperedCLM_def, hre, him, cutoffToTemperedCLM_zero_left, smul_zero, add_zero]

/-- The complex-valued Dirac distribution at `x` on an open set `Ω ⊆ E`. -/
def complexDelta (Ω : Opens E) (x : E) : 𝓓'(Ω, ℂ) :=
  Distribution.mapCLM Complex.ofRealCLM (Distribution.delta x : 𝓓'(Ω, ℝ))

/-- Definitional unfolding of `Distribution.complexDelta`. -/
theorem complexDelta_def (Ω : Opens E) (x : E) :
    complexDelta Ω x = Distribution.mapCLM Complex.ofRealCLM (Distribution.delta x : 𝓓'(Ω, ℝ)) :=
  rfl

@[simp, grind =]
theorem complexDelta_apply (Ω : Opens E) (x : E) (φ : 𝓓(Ω, ℝ)) :
    complexDelta Ω x φ = (φ x : ℂ) :=
  rfl

/-- Cutting off `complexDelta Ω x` by `φ ∈ 𝓓(Ω, ℝ)` produces `(φ x : ℂ) • δ_x` in `𝓢'(E, ℂ)`. -/
@[simp]
theorem cutoffToTemperedCLM_complexDelta (φ : 𝓓(Ω, ℝ)) (x : E) :
    cutoffToTemperedCLM φ (complexDelta Ω x) = (φ x : ℂ) • TemperedDistribution.delta x := by
  ext η
  simp only [cutoffToTemperedCLM_apply, complexDelta_apply, cutoffRealSchwartzCLM_apply,
    SchwartzMap.postcompCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_apply,
    TemperedDistribution.delta_apply, smul_eq_mul, Complex.ofReal_mul]
  conv_rhs => rw [← Complex.re_add_im (η x)]
  ring

end CutoffToTempered

end Distribution

/-! ### Section 2: Fourier-side $H^s$ characterization, duality, and Sobolev embedding bounds -/

namespace TemperedDistribution

section FourierSobolev

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- Fourier-side characterization of `H^s(E, F)`: there exists `G ∈ L²(E, F)` representing
`(1 + ‖ξ‖ ^ 2) ^ (s / 2) • 𝓕 u`. -/
def HasFourierSobolevRep (s : ℝ) (u : 𝓢'(E, F)) : Prop :=
  ∃ G : Lp F 2 (volume : Measure E),
    smulLeftCLM F (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (𝓕 u) = G

/-- Definitional unfolding of `TemperedDistribution.HasFourierSobolevRep`. -/
theorem hasFourierSobolevRep_def (s : ℝ) (u : 𝓢'(E, F)) :
    HasFourierSobolevRep s u ↔
      ∃ G : Lp F 2 (volume : Measure E),
        smulLeftCLM F (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (𝓕 u) = G :=
  Iff.rfl

/-- `MemSobolev s 2` is equivalent to `HasFourierSobolevRep s`. -/
@[grind =]
theorem memSobolev_iff_hasFourierSobolevRep {s : ℝ} {u : 𝓢'(E, F)} :
    u.MemSobolev s 2 ↔ HasFourierSobolevRep s u :=
  memSobolev_iff_exists_smulLeftCLM_fourier

/-- Pointwise-function characterization of `HasFourierSobolevRep`: `𝓕 u` is represented against
Schwartz functions by a locally `L²` function `g : E → F` whose weighted product
`ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • g ξ` belongs to `L²(E, F)`. -/
theorem hasFourierSobolevRep_iff_exists_fun {s : ℝ} {u : 𝓢'(E, F)} :
    HasFourierSobolevRep s u ↔
      ∃ g : E → F,
        (∀ K : Set E, IsCompact K → MemLp g 2 (volume.restrict K)) ∧
        (∀ φ : 𝓢(E, ℂ), (𝓕 u) φ = ∫ ξ, φ ξ • g ξ) ∧
        MemLp (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • g ξ) 2 volume := by
  have hw_pos : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  have hw_neg : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  constructor
  · rintro ⟨G, hG⟩
    refine ⟨fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (-s / 2) • G ξ, ?_, ?_, ?_⟩
    · intro K hK
      have hwc : Continuous fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (-s / 2) :=
        (continuous_const.add (continuous_norm.pow 2)).rpow_const fun ξ ↦
          Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖ξ‖)).ne'
      obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hwc.continuousOn
      have hG_K : MemLp (G : E → F) 2 (volume.restrict K) := (Lp.memLp G).restrict K
      refine hG_K.of_le_mul (c := max 0 M)
        (hwc.aestronglyMeasurable.smul (Lp.aestronglyMeasurable G).restrict)
        ((ae_restrict_iff' hK.measurableSet).2 (.of_forall fun ξ hξ ↦ ?_))
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right ((hM ξ hξ).trans (le_max_right _ _)) (norm_nonneg _)
    · intro φ
      have hmul : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) *
          (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) = fun _ ↦ (1 : ℂ) := by
        ext ξ
        rw [Pi.mul_apply, ← Complex.ofReal_mul, ← Real.rpow_add (by positivity)]
        simp [neg_div]
      have hFu : 𝓕 u = smulLeftCLM F (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) G := by
        rw [← hG, smulLeftCLM_smulLeftCLM_apply hw_pos hw_neg, hmul, smulLeftCLM_const, one_smul]
      rw [hFu, Lp.smulLeftCLM_toTemperedDistribution_apply hw_neg]
      simp only [Complex.coe_smul]
    · refine (Lp.memLp G).ae_eq (.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [smul_smul, ← Real.rpow_add (by positivity)]
      simp [neg_div]
  · rintro ⟨g, -, hrep, hmem⟩
    refine ⟨hmem.toLp _, ?_⟩
    ext φ
    rw [smulLeftCLM_apply_apply, hrep, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (hmem.coeFn_toLp.mono fun ξ hξ ↦ ?_)
    dsimp only
    rw [hξ, SchwartzMap.smulLeftCLM_apply_apply hw_pos, smul_eq_mul, mul_comm, mul_smul,
      Complex.coe_smul]

/-- The Fourier-side `H^s` norm of a tempered distribution `u`: equals `‖G‖_{L²}` when
`(1 + ‖ξ‖ ^ 2) ^ (s / 2) • 𝓕 u = G ∈ L²`, and `0` outside `H^s`. -/
def fourierSobolevNorm (s : ℝ) (u : 𝓢'(E, F)) : ℝ := by
  classical
  exact if h : HasFourierSobolevRep s u then ‖h.choose‖ else 0

/-- Definitional unfolding of `TemperedDistribution.fourierSobolevNorm`. -/
theorem fourierSobolevNorm_def (s : ℝ) (u : 𝓢'(E, F)) :
    fourierSobolevNorm s u =
      @dite ℝ (HasFourierSobolevRep s u) (Classical.propDecidable _)
        (fun h ↦ ‖h.choose‖) (fun _ ↦ 0) :=
  rfl

/-- `fourierSobolevNorm` is always nonnegative. -/
theorem fourierSobolevNorm_nonneg (s : ℝ) (u : 𝓢'(E, F)) : 0 ≤ fourierSobolevNorm s u := by
  classical
  unfold fourierSobolevNorm
  split_ifs
  · exact norm_nonneg _
  · exact le_rfl

/-- Outside `H^s`, the totalized `fourierSobolevNorm` takes the default value `0`. -/
theorem fourierSobolevNorm_of_not_hasFourierSobolevRep {s : ℝ} {u : 𝓢'(E, F)}
    (hu : ¬ HasFourierSobolevRep s u) : fourierSobolevNorm s u = 0 := by
  classical
  simp [fourierSobolevNorm, hu]

/-- If `(1 + ‖ξ‖ ^ 2) ^ (s / 2) • 𝓕 u = G ∈ L²`, then `fourierSobolevNorm s u = ‖G‖`. -/
theorem fourierSobolevNorm_eq_norm_of_smulLeftCLM_fourier_eq {s : ℝ} {u : 𝓢'(E, F)}
    {G : Lp F 2 (volume : Measure E)}
    (hG : smulLeftCLM F (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (𝓕 u) = G) :
    fourierSobolevNorm s u = ‖G‖ := by
  classical
  have h : HasFourierSobolevRep s u := ⟨G, hG⟩
  rw [fourierSobolevNorm, dite_eq_left h]
  congr 1
  exact LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := F)
    (μ := (volume : Measure E)) (p := 2)) (by
      simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
      rw [← h.choose_spec, hG])

/-- Bridge between `fourierSobolevNorm` and Mathlib's bundled `BesselPotentialSpace` norm. -/
theorem fourierSobolevNorm_eq_norm_toBesselPotentialSpace {s : ℝ} {u : 𝓢'(E, F)}
    (hu : u.MemSobolev s 2) :
    fourierSobolevNorm s u = ‖hu.toBesselPotentialSpace‖ := by
  obtain ⟨G, hG⟩ := memSobolev_iff_hasFourierSobolevRep.mp hu
  rw [fourierSobolevNorm_eq_norm_of_smulLeftCLM_fourier_eq hG]
  exact (BesselPotentialSpace.norm_eq_of_smulLeftCLM_fourier_eq
    (u := hu.toBesselPotentialSpace) (by simpa only [MemSobolev.toBesselPotentialSpace_toDistr]
      using hG)).symm

/-- If `g` represents `𝓕 u` and `(1 + ‖ξ‖ ^ 2) ^ (s / 2) • g ∈ L²`, then `fourierSobolevNorm s u`
equals the `L²` norm of `(1 + ‖ξ‖ ^ 2) ^ (s / 2) • g`. -/
theorem fourierSobolevNorm_eq_eLpNorm_of_fourier_eq {s : ℝ} {u : 𝓢'(E, F)} {g : E → F}
    (hrep : ∀ φ : 𝓢(E, ℂ), (𝓕 u) φ = ∫ ξ, φ ξ • g ξ)
    (hmem : MemLp (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • g ξ) 2 volume) :
    fourierSobolevNorm s u =
      (eLpNorm (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • g ξ) 2 volume).toReal := by
  have hw_pos : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  have hG : smulLeftCLM F (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (𝓕 u) =
      hmem.toLp _ := by
    ext φ
    rw [smulLeftCLM_apply_apply, hrep, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (hmem.coeFn_toLp.mono fun ξ hξ ↦ ?_)
    dsimp only
    rw [hξ, SchwartzMap.smulLeftCLM_apply_apply hw_pos, smul_eq_mul, mul_comm, mul_smul,
      Complex.coe_smul]
  rw [fourierSobolevNorm_eq_norm_of_smulLeftCLM_fourier_eq hG, Lp.norm_def,
    eLpNorm_congr_ae hmem.coeFn_toLp]

/-! #### Negative-order duality criterion and Sobolev embedding bound -/

/-- **Negative-order duality criterion for `H^{-s}`.** If a complex tempered distribution `u`
satisfies `‖u η‖ ≤ C ‖η‖_{H^s}` for all Schwartz functions `η`, then `u ∈ H^{-s}(E, ℂ)`. -/
theorem memSobolev_neg_of_norm_apply_le {s C : ℝ} {u : 𝓢'(E, ℂ)}
    (hu : ∀ η : 𝓢(E, ℂ), ‖u η‖ ≤ C * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 η‖) :
    u.MemSobolev (-s) 2 := by
  let e : 𝓢(E, ℂ) →ₗ[ℂ] H^{s}(E, ℂ) := (SchwartzMap.toBesselPotentialSpaceCLM s 2).toLinearMap
  have he : DenseRange e :=
    SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := E) (F := ℂ) s ENNReal.ofNat_ne_top
  let Λ : StrongDual ℂ H^{s}(E, ℂ) := u.toLinearMap.extendOfNorm e
  have hΛ : ∀ η : 𝓢(E, ℂ), Λ (SchwartzMap.toBesselPotentialSpaceCLM s 2 η) = u η := fun η ↦
    LinearMap.extendOfNorm_eq he ⟨C, hu⟩ η
  let w : H^{-s}(E, StrongDual ℂ ℂ) := (BesselPotentialSpace.dualEquiv (E := E) (F := ℂ) s).symm Λ
  let ev1 : StrongDual ℂ ℂ →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)
  let v : Lp ℂ 2 (volume : Measure E) := ev1.compLp w.toLp
  let u' : H^{-s}(E, ℂ) := BesselPotentialSpace.ofLp (-s) v
  have hu_eq : u = u'.toDistr := by
    ext η
    rw [← hΛ η, ← (BesselPotentialSpace.dualEquiv (E := E) (F := ℂ) s).apply_symm_apply Λ]
    change BesselPotentialSpace.dualEquiv s w (SchwartzMap.toBesselPotentialSpaceCLM s 2 η) =
      u'.toDistr η
    rw [BesselPotentialSpace.dualEquiv_apply_eq_integral,
      BesselPotentialSpace.toDistr_apply_eq_besselPotentialPairing (q := 2),
      ContinuousLinearMap.besselPotentialPairing_apply]
    have hη_eq : (SchwartzMap.toBesselPotentialSpaceCLM (-(-s)) 2 η).toLp =
        (SchwartzMap.toBesselPotentialSpaceCLM s 2 η).toLp := by rw [neg_neg]
    rw [hη_eq]
    refine integral_congr_ae ((ev1.coeFn_compLp w.toLp).mono fun x hx ↦ ?_)
    have hux : u'.toLp x = w.toLp x 1 := by
      simpa [u', v, ev1, BesselPotentialSpace.toLp_ofLp] using hx
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul, hux]
    calc w.toLp x ((SchwartzMap.toBesselPotentialSpaceCLM s 2 η).toLp x)
        = w.toLp x ((SchwartzMap.toBesselPotentialSpaceCLM s 2 η).toLp x • (1 : ℂ)) := by simp
      _ = (SchwartzMap.toBesselPotentialSpaceCLM s 2 η).toLp x * w.toLp x 1 := by
          rw [map_smul, smul_eq_mul]
  rw [hu_eq]
  exact u'.memSobolev_toDistr

/-- **Quantitative Sobolev embedding bound on Schwartz functions.** For `finrank ℝ E < 2 * (s - k)`,
there is a constant `C ≥ 0` independent of `η` and `x` such that
`‖D^k η(x)‖ ≤ C ‖η‖_{H^s}` for every Schwartz function `η` and every `x ∈ E`. -/
theorem norm_iteratedFDeriv_le_schwartzToBesselCLM {s : ℝ} {k : ℕ}
    (hs : (finrank ℝ E : ℝ) < 2 * (s - k)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (η : 𝓢(E, F)) (x : E),
      ‖iteratedFDeriv ℝ k (η : E → F) x‖ ≤ C * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 η‖ := by
  let w : E → ℝ := fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (-(s - k) / 2)
  have hw_mem : MemLp w 2 (volume : Measure E) :=
    TauCeti.memLp_rpow_neg_one_add_norm_sq volume (s := s - k) hs
  let K : ℝ := (eLpNorm w 2 volume).toReal
  have hK_nonneg : 0 ≤ K := ENNReal.toReal_nonneg
  refine ⟨(2 * π) ^ k * (k + 1 : ℝ) * K, by positivity, fun η x ↦ ?_⟩
  let g : 𝓢(E, F) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ : E ≃L[ℝ] E) (𝓕 η)
  have hg_fourier : 𝓕 (g : E → F) = (η : E → F) := by
    have h1 : (g : E → F) = fun ξ ↦ 𝓕 (η : E → F) (-ξ) := funext fun ξ ↦ by
      simp [g, SchwartzMap.fourier_coe]
    rw [h1, ← Real.fourierInv_eq_fourier_comp_neg, ← SchwartzMap.fourier_coe,
      ← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]
  have hbound := Real.pow_mul_norm_iteratedFDeriv_fourier_le (f := (g : E → F))
    (K := (k : ℕ∞)) (N := (0 : ℕ∞)) (g.smooth 0)
    (fun k' n' _ hn' ↦ by
      have hn0 : n' = 0 := by exact_mod_cast le_antisymm hn' bot_le
      subst hn0
      simpa only [norm_iteratedFDeriv_zero] using g.integrable_pow_mul volume k')
    le_rfl le_rfl x
  rw [hg_fourier] at hbound
  simp only [pow_zero, one_mul, mul_one, zero_add, Finset.range_one, Finset.sum_product_right,
    Finset.sum_singleton, norm_iteratedFDeriv_zero] at hbound
  have hsum_le : ∑ j ∈ Finset.range (k + 1), ∫ ξ, ‖ξ‖ ^ j * ‖g ξ‖ ≤
      (k + 1 : ℝ) * (K * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 η‖) := by
    have hterm (j : ℕ) (hj : j ∈ Finset.range (k + 1)) :
        ∫ ξ, ‖ξ‖ ^ j * ‖g ξ‖ ≤ K * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 η‖ := by
      have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hneg_eq : ∫ ξ, ‖ξ‖ ^ j * ‖g ξ‖ = ∫ ξ, ‖ξ‖ ^ j * ‖𝓕 η ξ‖ := by
        simpa [g] using integral_neg_eq_self (fun ξ : E ↦ ‖ξ‖ ^ j * ‖𝓕 η ξ‖) volume
      rw [hneg_eq]
      let h_wt : E → F := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • 𝓕 η ξ
      have hh_mem : MemLp h_wt 2 volume :=
        SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier s η 2
      have hprod_int : Integrable (fun ξ ↦ w ξ * ‖h_wt ξ‖) volume :=
        memLp_one_iff_integrable.1 (hw_mem.mul hh_mem.norm)
      have hpt : ∀ ξ : E, ‖ξ‖ ^ j * ‖𝓕 η ξ‖ ≤ w ξ * ‖h_wt ξ‖ := fun ξ ↦ by
        have h1 : 1 ≤ √(1 + ‖ξ‖ ^ 2) := Real.one_le_sqrt.2 (by nlinarith [norm_nonneg ξ])
        have hξ : ‖ξ‖ ≤ √(1 + ‖ξ‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
        have hpow : ‖ξ‖ ^ j ≤ w ξ * (1 + ‖ξ‖ ^ 2) ^ (s / 2) := by
          dsimp only [w]
          rw [← Real.rpow_add (by positivity),
            show -(s - k) / 2 + s / 2 = 1 / 2 * (k : ℝ) by ring,
            Real.rpow_mul (by positivity), Real.rpow_natCast, ← Real.sqrt_eq_rpow]
          exact (pow_le_pow_left₀ (norm_nonneg ξ) hξ j).trans (pow_le_pow_right₀ h1 hjle)
        have hnorm_hwt : ‖h_wt ξ‖ = (1 + ‖ξ‖ ^ 2) ^ (s / 2) * ‖𝓕 η ξ‖ := by
          simp only [h_wt, norm_smul, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖ξ‖ ^ 2) _)]
        rw [hnorm_hwt, ← mul_assoc]
        gcongr
      calc ∫ ξ, ‖ξ‖ ^ j * ‖𝓕 η ξ‖
          ≤ ∫ ξ, w ξ * ‖h_wt ξ‖ :=
            integral_mono ((𝓕 η).integrable_pow_mul volume j) hprod_int hpt
        _ = (eLpNorm (fun ξ ↦ w ξ * ‖h_wt ξ‖) 1 volume).toReal := by
            rw [eLpNorm_one_eq_lintegral_eNorm hprod_int.aestronglyMeasurable,
              ← integral_norm_eq_lintegral_eNorm hprod_int.aestronglyMeasurable]
            refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
            exact (Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))).symm
        _ ≤ (eLpNorm w 2 volume * eLpNorm (fun ξ ↦ ‖h_wt ξ‖) 2 volume).toReal := by
            refine ENNReal.toReal_mono (ENNReal.mul_ne_top hw_mem.eLpNorm_ne_top
              hh_mem.norm.eLpNorm_ne_top) ?_
            simpa only [ENNReal.coe_one, one_mul] using
              eLpNorm_le_eLpNorm_mul_eLpNorm (μ := (volume : Measure E)) (p := 2) (q := 2) (r := 1)
                (· * ·) 1 continuous_mul hw_mem.aestronglyMeasurable
                hh_mem.norm.aestronglyMeasurable (.of_forall fun ξ ↦ by simp [nnNorm_mul])
        _ = K * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 η‖ := by
            rw [ENNReal.toReal_mul, eLpNorm_norm, SchwartzMap.norm_toBesselPotentialSpaceCLM]
            exact hh_mem.aestronglyMeasurable
    calc ∑ j ∈ Finset.range (k + 1), ∫ ξ, ‖ξ‖ ^ j * ‖g ξ‖
        ≤ ∑ _j ∈ Finset.range (k + 1), (K * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 η‖) :=
          Finset.sum_le_sum hterm
      _ = (k + 1 : ℝ) * (K * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 η‖) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  calc ‖iteratedFDeriv ℝ k (η : E → F) x‖
      ≤ (2 * π) ^ k * ∑ j ∈ Finset.range (k + 1), ∫ ξ, ‖ξ‖ ^ j * ‖g ξ‖ := hbound
    _ ≤ (2 * π) ^ k * ((k + 1 : ℝ) * (K * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 η‖)) := by
        gcongr
    _ = (2 * π) ^ k * (k + 1 : ℝ) * K * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 η‖ := by ring

end FourierSobolev

section CompactSupportAndSmooth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every compactly supported cutoff `cutoffToTemperedCLM φ u` of a distribution on `Ω` belongs to
some Sobolev space `H^s(E, ℂ)`. -/
theorem _root_.Distribution.exists_memSobolev_cutoffToTemperedCLM {Ω : Opens E} (φ : 𝓓(Ω, ℝ))
    (u : 𝓓'(Ω, ℂ)) :
    ∃ s : ℝ, (Distribution.cutoffToTemperedCLM φ u).MemSobolev s 2 := by
  let K : Compacts E := ⟨tsupport (φ : E → ℝ), φ.hasCompactSupport⟩
  obtain ⟨N, C₁, hC₁, horder⟩ := u.exists_norm_apply_le (K := K) φ.tsupport_subset
  let t : ℝ := (N : ℝ) + (finrank ℝ E : ℝ) / 2 + 1
  have hD : ∀ j : ℕ, j ≤ N → ∃ D : ℝ, 0 ≤ D ∧ ∀ (η : 𝓢(E, ℂ)) (x : E),
      ‖iteratedFDeriv ℝ j (η : E → ℂ) x‖ ≤ D * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 η‖ :=
    fun j hj ↦ norm_iteratedFDeriv_le_schwartzToBesselCLM (s := t) (k := j) (by
      have hj' : (j : ℝ) ≤ N := by exact_mod_cast hj
      dsimp only [t]
      linarith)
  choose D hD_nonneg hD_bound using fun j : Fin (N + 1) ↦ hD j (Nat.lt_succ_iff.mp j.2)
  let Dmax : ℝ := ∑ j : Fin (N + 1), D j
  have hDmax_nonneg : 0 ≤ Dmax := Finset.sum_nonneg fun j _ ↦ hD_nonneg j
  have hD_le (j : ℕ) (hj : j ≤ N) (η : 𝓢(E, ℂ)) (x : E) :
      ‖iteratedFDeriv ℝ j (η : E → ℂ) x‖ ≤
        Dmax * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 η‖ := by
    have hj' : j < N + 1 := Nat.lt_succ_of_le hj
    refine (hD_bound (⟨j, hj'⟩ : Fin (N + 1)) η x).trans ?_
    gcongr
    exact Finset.single_le_sum (f := D) (fun i _ ↦ hD_nonneg i)
      (Finset.mem_univ (⟨j, hj'⟩ : Fin (N + 1)))
  choose B hB_nonneg hB using Distribution.exists_bound_iteratedFDeriv φ
  let Cφ : ℝ := ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * B j
  have hCφ_nonneg : 0 ≤ Cφ := Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hB_nonneg j)
  refine ⟨-t, memSobolev_neg_of_norm_apply_le (C := 2 * C₁ * (Cφ * Dmax)) fun η ↦ ?_⟩
  have hpart (L : ℂ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) :
      ‖u (Distribution.cutoffRealSchwartzCLM φ (η.postcompCLM L))‖ ≤
        C₁ * (Cφ * Dmax * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 η‖) := by
    refine horder _
      ((Distribution.tsupport_cutoffRealSchwartzCLM_subset φ _).trans inter_subset_left)
      (Cφ * Dmax * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 η‖) (by positivity) fun i hi x ↦ ?_
    have hfun : (Distribution.cutoffRealSchwartzCLM φ (η.postcompCLM L) : E → ℝ) =
        fun y ↦ φ y • (η.postcompCLM L : E → ℝ) y := funext fun _ ↦ rfl
    rw [hfun]
    have hφi : ContDiff ℝ (i : WithTop ℕ∞) (φ : E → ℝ) :=
      φ.contDiff.of_le (by exact_mod_cast le_top)
    have hηi : ContDiff ℝ (i : WithTop ℕ∞) (η.postcompCLM L : E → ℝ) :=
      ((η.postcompCLM L).smooth ⊤).of_le (by exact_mod_cast le_top)
    refine (norm_iteratedFDeriv_smul_le (n := i) hφi hηi x le_rfl).trans ?_
    have hinner : ∑ j ∈ Finset.range (i + 1),
        (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j (φ : E → ℝ) x‖ *
          ‖iteratedFDeriv ℝ (i - j) (η.postcompCLM L : E → ℝ) x‖ ≤
        (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * B j) *
          (Dmax * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 η‖) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjle : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hLcomp : ‖iteratedFDeriv ℝ (i - j) (η.postcompCLM L : E → ℝ) x‖ ≤
          ‖iteratedFDeriv ℝ (i - j) (η : E → ℂ) x‖ := by
        have hcoe : (η.postcompCLM L : E → ℝ) = L ∘ (η : E → ℂ) := funext fun _ ↦ rfl
        rw [hcoe]
        calc ‖iteratedFDeriv ℝ (i - j) (L ∘ (η : E → ℂ)) x‖
            ≤ ‖L‖ * ‖iteratedFDeriv ℝ (i - j) (η : E → ℂ) x‖ :=
              L.norm_iteratedFDeriv_comp_left ((η.smooth ⊤).contDiffAt) (by simp)
          _ ≤ 1 * ‖iteratedFDeriv ℝ (i - j) (η : E → ℂ) x‖ := by gcongr
          _ = ‖iteratedFDeriv ℝ (i - j) (η : E → ℂ) x‖ := one_mul _
      gcongr
      · exact mul_nonneg (Nat.cast_nonneg _) (hB_nonneg j)
      · exact hB j x
      · exact hLcomp.trans (hD_le (i - j) (by omega) η x)
    refine hinner.trans ?_
    rw [mul_assoc]
    gcongr
    exact Finset.single_le_sum (f := fun i' ↦ ∑ j ∈ Finset.range (i' + 1), (i'.choose j : ℝ) * B j)
      (fun i' _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hB_nonneg j))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  rw [Distribution.cutoffToTemperedCLM_apply]
  calc ‖u (Distribution.cutoffRealSchwartzCLM φ (η.postcompCLM Complex.reCLM)) +
          Complex.I * u (Distribution.cutoffRealSchwartzCLM φ (η.postcompCLM Complex.imCLM))‖
      ≤ ‖u (Distribution.cutoffRealSchwartzCLM φ (η.postcompCLM Complex.reCLM))‖ +
          ‖Complex.I * u (Distribution.cutoffRealSchwartzCLM φ (η.postcompCLM Complex.imCLM))‖ :=
        norm_add_le _ _
    _ ≤ C₁ * (Cφ * Dmax * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 η‖) +
          C₁ * (Cφ * Dmax * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 η‖) := by
        rw [norm_mul, Complex.norm_I, one_mul]
        exact add_le_add (hpart Complex.reCLM Complex.reCLM_norm.le)
          (hpart Complex.imCLM Complex.imCLM_norm.le)
    _ = 2 * C₁ * (Cφ * Dmax) * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 η‖ := by ring

/-- **Compactly supported tempered distributions have finite Sobolev order.** Every `u ∈ 𝓢'(E, ℂ)`
with compact `dsupport u` belongs to `H^s(E, ℂ)` for some `s : ℝ`. -/
theorem exists_memSobolev_of_isCompact_dsupport {u : 𝓢'(E, ℂ)}
    (hu : IsCompact (Distribution.dsupport u)) :
    ∃ s : ℝ, u.MemSobolev s 2 := by
  have hK : IsCompact (Distribution.dsupport (toDistributionLM u)) :=
    hu.of_isClosed_subset Distribution.isClosed_dsupport (dsupport_toDistributionLM_subset u)
  obtain ⟨χ, hχ1, -⟩ :=
    TestFunction.exists_eventually_eq_one (Ω := (⊤ : Opens E)) (n := ⊤) hK (subset_univ _)
  have hu_eq : u = Distribution.cutoffToTemperedCLM χ (toDistributionOnLM (⊤ : Opens E) u) := by
    apply toDistributionLM_injective
    rw [Distribution.cutoffToTemperedCLM_toDistributionOnLM,
      toDistributionLM_smulLeftCLM_ofReal (χ.hasCompactSupport.hasTemperateGrowth χ.contDiff)]
    ext φ
    rw [Distribution.smulLeftCLM_apply]
    refine Distribution.map_eq_map_of_eventuallyEq (toDistributionLM u) ?_
    filter_upwards [hχ1] with x hx
    simp [hx]
  rw [hu_eq]
  exact Distribution.exists_memSobolev_cutoffToTemperedCLM χ (toDistributionOnLM (⊤ : Opens E) u)

/-- **Global Sobolev regularity `H^∞ ⊆ C^∞`.** A tempered distribution lying in `H^s(E, ℂ)` for
every `s : ℝ` is represented by a globally smooth function `g : E → ℂ`. -/
theorem exists_contDiff_of_forall_memSobolev {u : 𝓢'(E, ℂ)} (hu : ∀ s : ℝ, u.MemSobolev s 2) :
    ∃ g : E → ℂ, ContDiff ℝ (⊤ : ℕ∞) g ∧ ∀ η : 𝓢(E, ℂ), u η = ∫ x, η x * g x := by
  obtain ⟨w, hw⟩ := memSobolev_zero_iff.mp (hu 0)
  have hk : ∀ k : ℕ, ∃ g : E → ℂ, ContDiff ℝ k g ∧ w =ᵐ[volume] g := fun k ↦
    (hw ▸ hu ((finrank ℝ E : ℝ) / 2 + k + 1)).exists_contDiff_ae_eq (k := k) (by linarith)
  obtain ⟨g, hg0, hwg⟩ := hk 0
  refine ⟨g, contDiff_infty.2 fun k ↦ ?_, fun η ↦ ?_⟩
  · obtain ⟨gk, hgk, hwgk⟩ := hk k
    have heq : g = gk :=
      (hg0.continuous.ae_eq_iff_eq volume hgk.continuous).1 (hwg.symm.trans hwgk)
    exact heq ▸ hgk
  · rw [hw, Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (hwg.mono fun x hx ↦ by simp [hx])

/-- Fourier representation of the tempered Dirac distribution `delta x`. -/
private lemma fourier_delta_apply (x : E) (η : 𝓢(E, ℂ)) :
    𝓕 (delta x) η = ∫ ξ, η ξ * Complex.exp ((↑(-2 * π * inner ℝ ξ x) : ℂ) * Complex.I) := by
  rw [fourier_apply, delta_apply, SchwartzMap.fourier_coe, Real.fourier_eq']
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]

/-- `delta x ∈ H^s(E, ℂ)` whenever `2 * s < -dim E`. -/
theorem memSobolev_delta {s : ℝ} (hs : 2 * s < -(finrank ℝ E : ℝ)) (x : E) :
    (delta x : 𝓢'(E, ℂ)).MemSobolev s 2 := by
  let g : E → ℂ := fun ξ ↦ Complex.exp ((↑(-2 * π * inner ℝ ξ x) : ℂ) * Complex.I)
  have hg_cont : Continuous g := by fun_prop
  have hwt_cont : Continuous fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • g ξ :=
    ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun ξ ↦
      Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖ξ‖)).ne').smul hg_cont
  rw [memSobolev_iff_hasFourierSobolevRep, hasFourierSobolevRep_iff_exists_fun]
  refine ⟨g, fun K hK ↦ ?_, fun η ↦ by simpa only [smul_eq_mul] using fourier_delta_apply x η, ?_⟩
  · have : IsFiniteMeasure (volume.restrict K) := ⟨by simp [hK.measure_lt_top]⟩
    exact (memLp_top_of_bound hg_cont.aestronglyMeasurable 1 (.of_forall fun ξ ↦ by
      dsimp only [g]
      rw [Complex.norm_exp_ofReal_mul_I])).mono_exponent le_top
  · rw [memLp_two_iff_integrable_sq_norm hwt_cont.aestronglyMeasurable]
    have hint := integrable_rpow_neg_one_add_norm_sq (E := E) (μ := volume) (r := -2 * s)
      (by linarith)
    refine hint.congr (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      Real.rpow_div_two_sq (by positivity : (0 : ℝ) ≤ 1 + ‖ξ‖ ^ 2)]
    congr 1
    ring

/-- **Dirac delta Sobolev threshold.** On a nontrivial finite-dimensional real inner product space
`E`, `delta x ∈ H^s(E, ℂ)` if and only if `2 * s < -dim E`. -/
theorem memSobolev_delta_iff [Nontrivial E] (s : ℝ) (x : E) :
    (delta x : 𝓢'(E, ℂ)).MemSobolev s 2 ↔ 2 * s < -(finrank ℝ E : ℝ) := by
  refine ⟨fun hmem ↦ ?_, fun hs ↦ memSobolev_delta hs x⟩
  by_contra hnot
  push Not at hnot
  let g : E → ℂ := fun ξ ↦ Complex.exp ((↑(-2 * π * inner ℝ ξ x) : ℂ) * Complex.I)
  have hg_cont : Continuous g := by fun_prop
  have hwt_cont : Continuous fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • g ξ :=
    ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun ξ ↦
      Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖ξ‖)).ne').smul hg_cont
  obtain ⟨G, hG⟩ := memSobolev_iff_hasFourierSobolevRep.mp hmem
  have hw_pos : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  have hae : (G : E → ℂ) =ᵐ[volume] fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • g ξ := by
    refine Lp.ae_eq_of_toTemperedDistribution_apply_eq G hwt_cont.locallyIntegrable fun η ↦ ?_
    rw [← hG, smulLeftCLM_apply_apply, fourier_delta_apply]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [SchwartzMap.smulLeftCLM_apply_apply hw_pos, smul_eq_mul, smul_eq_mul, Complex.real_smul]
    ring
  have hL2 : MemLp (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • g ξ) 2 volume :=
    (Lp.memLp G).ae_eq hae
  have hint : Integrable (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (-(-2 * s) / 2)) volume := by
    refine ((memLp_two_iff_integrable_sq_norm hwt_cont.aestronglyMeasurable).1 hL2).congr
      (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      Real.rpow_div_two_sq (by positivity : (0 : ℝ) ≤ 1 + ‖ξ‖ ^ 2)]
    congr 1
    ring
  obtain ⟨ξ₀, hξ₀⟩ := exists_ne (0 : E)
  exact TauCeti.not_integrableOn_rpow_neg_one_add_norm_sq (V := E) volume
    (r := -2 * s) (by linarith) isOpen_univ (fun _ _ _ _ ↦ mem_univ _) (mem_univ ξ₀) hξ₀
    (integrableOn_univ.mpr hint)

end CompactSupportAndSmooth

end TemperedDistribution

/-! ### Section 3: Local Bessel-potential Sobolev spaces `Distribution.MemLocalSobolev` -/

namespace Distribution

section LocalSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A complex distribution `u ∈ 𝓓'(Ω, ℂ)` belongs to the **local Bessel-potential Sobolev space**
`H^s_{\mathrm{loc}}(Ω, ℂ)` if `φ • u`, extended by zero to a tempered distribution, belongs to
`H^s(E, ℂ)` for every smooth compactly supported cutoff `φ ∈ 𝓓(Ω, ℝ)`. -/
def MemLocalSobolev (Ω : Opens E) (s : ℝ) (u : 𝓓'(Ω, ℂ)) : Prop :=
  ∀ φ : 𝓓(Ω, ℝ), (cutoffToTemperedCLM φ u).MemSobolev s 2

/-- Unfolding characterization of `Distribution.MemLocalSobolev`. -/
@[grind =]
theorem memLocalSobolev_iff {Ω : Opens E} {s : ℝ} {u : 𝓓'(Ω, ℂ)} :
    MemLocalSobolev Ω s u ↔ ∀ φ : 𝓓(Ω, ℝ), (cutoffToTemperedCLM φ u).MemSobolev s 2 :=
  Iff.rfl

/-- `MemLocalSobolev Ω s u` holds if and only if `φ • u ∈ H^s(E, ℂ)` for every complex test
function `φ ∈ 𝓓(Ω, ℂ)`. -/
theorem memLocalSobolev_iff_forall_complex {Ω : Opens E} {s : ℝ} {u : 𝓓'(Ω, ℂ)} :
    MemLocalSobolev Ω s u ↔ ∀ φ : 𝓓(Ω, ℂ), (cutoffComplexToTemperedCLM φ u).MemSobolev s 2 := by
  constructor
  · intro hu φ
    rw [cutoffComplexToTemperedCLM_def]
    exact (hu _).add ((hu _).smul Complex.I)
  · intro hu φ
    simpa only [cutoffComplexToTemperedCLM_postcompCLM_ofRealCLM] using
      hu (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ)

variable {Ω : Opens E}

/-- The zero distribution lies in `H^s_{\mathrm{loc}}(Ω, ℂ)` for every `s`. -/
@[simp]
theorem MemLocalSobolev.zero (Ω : Opens E) (s : ℝ) : MemLocalSobolev Ω s (0 : 𝓓'(Ω, ℂ)) :=
  fun φ ↦ by simpa only [map_zero] using TemperedDistribution.memSobolev_fun_zero E ℂ s 2

/-- `H^s_{\mathrm{loc}}(Ω, ℂ)` is closed under addition. -/
theorem MemLocalSobolev.add {s : ℝ} {u v : 𝓓'(Ω, ℂ)} (hu : MemLocalSobolev Ω s u)
    (hv : MemLocalSobolev Ω s v) : MemLocalSobolev Ω s (u + v) :=
  fun φ ↦ by simpa only [map_add] using (hu φ).add (hv φ)

/-- `H^s_{\mathrm{loc}}(Ω, ℂ)` is closed under subtraction. -/
theorem MemLocalSobolev.sub {s : ℝ} {u v : 𝓓'(Ω, ℂ)} (hu : MemLocalSobolev Ω s u)
    (hv : MemLocalSobolev Ω s v) : MemLocalSobolev Ω s (u - v) :=
  fun φ ↦ by simpa only [map_sub] using (hu φ).sub (hv φ)

/-- `H^s_{\mathrm{loc}}(Ω, ℂ)` is closed under negation. -/
theorem MemLocalSobolev.neg {s : ℝ} {u : 𝓓'(Ω, ℂ)} (hu : MemLocalSobolev Ω s u) :
    MemLocalSobolev Ω s (-u) :=
  fun φ ↦ by simpa only [map_neg] using (hu φ).neg

/-- `H^s_{\mathrm{loc}}(Ω, ℂ)` is closed under complex scalar multiplication. -/
theorem MemLocalSobolev.smul {s : ℝ} (c : ℂ) {u : 𝓓'(Ω, ℂ)} (hu : MemLocalSobolev Ω s u) :
    MemLocalSobolev Ω s (c • u) :=
  fun φ ↦ by simpa only [map_smul] using (hu φ).smul c

/-- `H^s_{\mathrm{loc}}(Ω, ℂ)` is closed under finite sums. -/
theorem MemLocalSobolev.sum {ι : Type*} {t : Finset ι} {s : ℝ} {u : ι → 𝓓'(Ω, ℂ)}
    (hu : ∀ i ∈ t, MemLocalSobolev Ω s (u i)) : MemLocalSobolev Ω s (∑ i ∈ t, u i) :=
  fun φ ↦ by
    simpa only [map_sum] using TemperedDistribution.MemSobolev.sum fun i hi ↦ hu i hi φ

/-- Monotonicity in the Sobolev order: `H^s_{\mathrm{loc}}(Ω) ⊆ H^{s'}_{\mathrm{loc}}(Ω)` for
`s' ≤ s`. -/
theorem MemLocalSobolev.mono {s s' : ℝ} (h : s' ≤ s) {u : 𝓓'(Ω, ℂ)} (hu : MemLocalSobolev Ω s u) :
    MemLocalSobolev Ω s' u :=
  fun φ ↦ (hu φ).mono h

/-- Directional differentiation maps `H^s_{\mathrm{loc}}(Ω)` to `H^{s - 1}_{\mathrm{loc}}(Ω)`. -/
theorem MemLocalSobolev.lineDerivOp {s : ℝ} {u : 𝓓'(Ω, ℂ)} (hu : MemLocalSobolev Ω s u) (v : E) :
    MemLocalSobolev Ω (s - 1) (∂_{v} u) := fun φ ↦ by
  rw [cutoffToTemperedCLM_lineDerivOp]
  exact (hu φ).lineDerivOp.sub ((hu (∂_{v} φ)).mono (by linarith))

/-- Multiplication by a globally smooth real function preserves `H^s_{\mathrm{loc}}(Ω)`. -/
theorem MemLocalSobolev.smulLeftCLM {s : ℝ} {g : E → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    {u : 𝓓'(Ω, ℂ)} (hu : MemLocalSobolev Ω s u) :
    MemLocalSobolev Ω s (Distribution.smulLeftCLM hg u) := fun φ ↦ by
  rw [cutoffToTemperedCLM_smulLeftCLM]
  exact hu (TestFunction.smulLeftCLM hg φ)

/-- Every function smooth on `Ω` defines a distribution in `H^s_{\mathrm{loc}}(Ω)` for all `s`. -/
theorem MemLocalSobolev.ofFun_of_contDiffOn {f : E → ℂ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f Ω)
    (s : ℝ) : MemLocalSobolev Ω s (Distribution.ofFun Ω f volume ⊤) := fun φ ↦ by
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) fun x ↦ (φ x : ℂ) * f x := by
    refine contDiff_of_contDiffOn_union_of_isOpen
      ((Complex.ofRealCLM.contDiff.comp φ.contDiff).contDiffOn.mul hf)
      ((contDiffOn_const (c := (0 : ℂ))).congr fun x hx ↦ ?_) ?_ Ω.isOpen
      (isClosed_tsupport (φ : E → ℝ)).isOpen_compl
    · simp [image_eq_zero_of_notMem_tsupport hx]
    · exact eq_univ_of_forall fun x ↦ (em (x ∈ tsupport φ)).imp (φ.tsupport_subset ·) id
  have hcomp : HasCompactSupport fun x ↦ (φ x : ℂ) * f x :=
    (φ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
  let g : 𝓢(E, ℂ) := hcomp.toSchwartzMap hsmooth
  have heq : cutoffToTemperedCLM φ (Distribution.ofFun Ω f volume ⊤) = (g : 𝓢'(E, ℂ)) := by
    have hloc : LocallyIntegrableOn f Ω volume :=
      hf.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet
    ext η
    rw [cutoffToTemperedCLM_apply, Distribution.ofFun_apply hloc, Distribution.ofFun_apply hloc,
      SchwartzMap.coe_apply]
    have hre_int : Integrable (fun x ↦
        cutoffRealSchwartzCLM φ (η.postcompCLM Complex.reCLM) x • f x) volume :=
      TestFunction.integrable_smul _ hloc
    have him_int : Integrable (fun x ↦
        cutoffRealSchwartzCLM φ (η.postcompCLM Complex.imCLM) x • f x) volume :=
      TestFunction.integrable_smul _ hloc
    rw [← integral_const_mul, ← integral_add hre_int (him_int.const_mul Complex.I)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [g, HasCompactSupport.toSchwartzMap_toFun, cutoffRealSchwartzCLM_apply,
      SchwartzMap.postcompCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      Complex.real_smul, smul_eq_mul, Complex.ofReal_mul]
    conv_rhs => rw [← Complex.re_add_im (η x)]
    ring
  rw [heq]
  exact g.memSobolev

/-- Every globally smooth function defines a distribution in `H^s_{\mathrm{loc}}(Ω)` for all `s`. -/
theorem MemLocalSobolev.ofFun_of_contDiff {f : E → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (s : ℝ) :
    MemLocalSobolev Ω s (Distribution.ofFun Ω f volume ⊤) :=
  MemLocalSobolev.ofFun_of_contDiffOn hf.contDiffOn s

/-- Global Sobolev membership implies local Sobolev membership on every open set `Ω`. -/
theorem _root_.TemperedDistribution.MemSobolev.memLocalSobolev_toDistributionOnLM {s : ℝ}
    {u : 𝓢'(E, ℂ)} (hu : u.MemSobolev s 2) (Ω : Opens E) :
    MemLocalSobolev Ω s (TemperedDistribution.toDistributionOnLM Ω u) := fun φ ↦ by
  rw [cutoffToTemperedCLM_toDistributionOnLM]
  let ψ : 𝓢(E, ℂ) := (TestFunction.toSchwartzOnCLM Ω φ).postcompCLM Complex.ofRealCLM
  have hψ : (ψ : E → ℂ) = fun x ↦ (φ x : ℂ) := funext fun _ ↦ by simp [ψ]
  simpa only [hψ] using hu.smulLeftCLM ψ

/-- **Partition-of-unity localization criterion for `H^s_{\mathrm{loc}}(Ω)`.** If every point
`x ∈ Ω` admits a real cutoff `ψ ∈ 𝓓(Ω, ℝ)` with `ψ x ≠ 0` and `ψ • u ∈ H^s(E, ℂ)`, then
`u ∈ H^s_{\mathrm{loc}}(Ω, ℂ)`. -/
theorem memLocalSobolev_of_forall_mem_exists_cutoff {s : ℝ} {u : 𝓓'(Ω, ℂ)}
    (h : ∀ x ∈ Ω, ∃ ψ : 𝓓(Ω, ℝ), ψ x ≠ 0 ∧ (cutoffToTemperedCLM ψ u).MemSobolev s 2) :
    MemLocalSobolev Ω s u := by
  classical
  choose ψ hψ_ne hψ_mem using fun x : Ω ↦ h x x.2
  intro φ
  let U : Ω → Set E := fun x ↦ {y : E | ψ x y ≠ 0}
  have hU_open : ∀ x : Ω, IsOpen (U x) := fun x ↦ isOpen_ne_fun (ψ x).continuous continuous_const
  have hcover : tsupport (φ : E → ℝ) ⊆ ⋃ x : Ω, U x := fun y hy ↦
    mem_iUnion.mpr ⟨⟨y, φ.tsupport_subset hy⟩, hψ_ne ⟨y, φ.tsupport_subset hy⟩⟩
  obtain ⟨S, η, hη_supp, hη_sum, -⟩ := φ.exists_sum_subordinate U hU_open hcover
  rw [← hη_sum, cutoffToTemperedCLM_sum_left]
  refine TemperedDistribution.MemSobolev.sum fun i _ ↦ ?_
  have hq_smooth : ContDiff ℝ (⊤ : ℕ∞) fun y ↦ η i y / ψ i y := by
    refine contDiff_of_contDiffOn_union_of_isOpen
      ((η i).contDiff.contDiffOn.div (ψ i).contDiff.contDiffOn fun y hy ↦ hy)
      ((contDiffOn_const (c := (0 : ℝ))).congr fun y hy ↦ ?_) ?_ (hU_open i)
      (isClosed_tsupport (η i : E → ℝ)).isOpen_compl
    · simp [image_eq_zero_of_notMem_tsupport hy]
    · exact eq_univ_of_forall fun y ↦ (em (y ∈ tsupport (η i))).imp (hη_supp i ·) id
  have hq_supp : Function.support (fun y ↦ η i y / ψ i y) ⊆ Function.support (η i) := fun y hy ↦
    fun h0 ↦ hy (by simp [h0])
  let q : 𝓓(Ω, ℝ) :=
    ⟨fun y ↦ η i y / ψ i y, hq_smooth, (η i).hasCompactSupport.mono hq_supp,
      (closure_mono hq_supp).trans (η i).tsupport_subset⟩
  have hη_eq : η i = TestFunction.smulLeftCLM q.contDiff (ψ i) := by
    ext y
    simp only [TestFunction.smulLeftCLM_apply, smul_eq_mul, q]
    by_cases hy : ψ i y = 0
    · have hyn : y ∉ tsupport (η i) := fun hmem ↦ hη_supp i hmem hy
      simp [hy, image_eq_zero_of_notMem_tsupport hyn]
    · exact (div_mul_cancel₀ _ hy).symm
  rw [hη_eq, cutoffToTemperedCLM_mul]
  let qS : 𝓢(E, ℂ) := (TestFunction.toSchwartzOnCLM Ω q).postcompCLM Complex.ofRealCLM
  have hqS : (qS : E → ℂ) = fun y ↦ (q y : ℂ) := funext fun _ ↦ by simp [qS]
  simpa only [hqS] using (hψ_mem i).smulLeftCLM qS

/-- **Local Sobolev embedding `H^∞_{\mathrm{loc}}(Ω) ⊆ C^∞(Ω)`.** Every distribution lying in
`H^s_{\mathrm{loc}}(Ω, ℂ)` for all `s : ℝ` is represented by a function smooth on `Ω`. -/
theorem exists_contDiffOn_of_forall_memLocalSobolev {u : 𝓓'(Ω, ℂ)}
    (hu : ∀ s : ℝ, MemLocalSobolev Ω s u) :
    ∃ f : E → ℂ, ContDiffOn ℝ (⊤ : ℕ∞) f Ω ∧ u = Distribution.ofFun Ω f volume ⊤ := by
  classical
  have hrep : ∀ φ : 𝓓(Ω, ℝ), ∃ g : E → ℂ, ContDiff ℝ (⊤ : ℕ∞) g ∧
      ∀ η : 𝓢(E, ℂ), cutoffToTemperedCLM φ u η = ∫ x, η x * g x :=
    fun φ ↦ TemperedDistribution.exists_contDiff_of_forall_memSobolev fun s ↦ hu s φ
  choose g hg_smooth hg_eq using hrep
  have hoverlap : ∀ (φ₁ φ₂ : 𝓓(Ω, ℝ)) {U : Set E}, IsOpen U → U ⊆ Ω →
      (∀ x ∈ U, φ₁ x = 1) → (∀ x ∈ U, φ₂ x = 1) → EqOn (g φ₁) (g φ₂) U := by
    intro φ₁ φ₂ U hU hUΩ h1 h2
    have hdiff_ae : ∀ᵐ x ∂volume, x ∈ U → g φ₁ x - g φ₂ x = 0 := by
      refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (((hg_smooth φ₁).continuous.sub
          (hg_smooth φ₂).continuous).locallyIntegrable.locallyIntegrableOn U)
        fun ψ hψ hψc hψU ↦ ?_
      let ψD : 𝓓(Ω, ℝ) := ⟨ψ, hψ, hψc, hψU.trans hUΩ⟩
      have heval (φ : 𝓓(Ω, ℝ)) (hφ : ∀ x ∈ U, φ x = 1) : u ψD = ∫ x, ψ x • g φ x := by
        have hmul : TestFunction.smulLeftCLM φ.contDiff ψD = ψD := by
          ext x
          by_cases hx : x ∈ tsupport ψ
          · simp [ψD, hφ x (hψU hx)]
          · simp [ψD, image_eq_zero_of_notMem_tsupport hx]
        have h1' : u ψD = u (TestFunction.smulLeftCLM φ.contDiff ψD) := by rw [hmul]
        rw [h1', ← Distribution.smulLeftCLM_apply, ← toDistributionOnLM_cutoffToTemperedCLM,
          TemperedDistribution.toDistributionOnLM_apply, hg_eq φ]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        simp [ψD, Complex.real_smul]
      have hint (φ : 𝓓(Ω, ℝ)) : Integrable (fun x ↦ ψ x • g φ x) volume :=
        (hψ.continuous.smul (hg_smooth φ).continuous).integrable_of_hasCompactSupport hψc.smul_right
      have hsub : ∫ x, ψ x • (g φ₁ x - g φ₂ x) = (∫ x, ψ x • g φ₁ x) - ∫ x, ψ x • g φ₂ x := by
        simpa only [smul_sub] using integral_sub (hint φ₁) (hint φ₂)
      rw [hsub, ← heval φ₁ h1, ← heval φ₂ h2, sub_self]
    intro x hx
    by_contra hne
    let V : Set E := U ∩ {y : E | g φ₁ y - g φ₂ y ≠ 0}
    have hV_open : IsOpen V :=
      hU.inter (isOpen_ne_fun ((hg_smooth φ₁).continuous.sub (hg_smooth φ₂).continuous)
        continuous_const)
    have hV_zero : volume V = 0 := by
      refine measure_mono_null (fun y hy ↦ ?_) hdiff_ae
      simp only [mem_compl_iff, mem_ofPred_eq, not_forall]
      exact ⟨hy.1, hy.2⟩
    exact (hV_open.measure_pos volume ⟨x, hx, sub_ne_zero.mpr hne⟩).ne' hV_zero
  have hex_chi : ∀ x : Ω, ∃ χ : 𝓓(Ω, ℝ), ∃ U : Set E,
      IsOpen U ∧ x.1 ∈ U ∧ U ⊆ Ω ∧ ∀ y ∈ U, χ y = 1 := fun x ↦ by
    obtain ⟨χ, hχ1, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤) isCompact_singleton
      (singleton_subset_iff.2 x.2)
    obtain ⟨U, hU, hxU, hUχ⟩ := mem_nhdsSet_iff_exists.mp hχ1
    exact ⟨χ, U ∩ Ω, hU.inter Ω.isOpen, ⟨hxU rfl, x.2⟩, inter_subset_right, fun y hy ↦ hUχ hy.1⟩
  choose χ U hU_open hxU hUΩ hχU using hex_chi
  let f : E → ℂ := fun x ↦ if hx : x ∈ Ω then g (χ ⟨x, hx⟩) x else 0
  have hf_agree : ∀ (φ : 𝓓(Ω, ℝ)) {W : Set E}, IsOpen W → W ⊆ Ω →
      (∀ y ∈ W, φ y = 1) → EqOn f (g φ) W := by
    intro φ W hW hWΩ hφW y hy
    have hyΩ : y ∈ Ω := hWΩ hy
    have heq := hoverlap (χ ⟨y, hyΩ⟩) φ ((hU_open ⟨y, hyΩ⟩).inter hW)
      (inter_subset_right.trans hWΩ) (fun z hz ↦ hχU ⟨y, hyΩ⟩ z hz.1) (fun z hz ↦ hφW z hz.2)
    simpa only [f, dite_eq_left hyΩ] using heq ⟨hxU ⟨y, hyΩ⟩, hy⟩
  have hf_smooth : ContDiffOn ℝ (⊤ : ℕ∞) f Ω := fun x hx ↦
    ((hg_smooth (χ ⟨x, hx⟩)).contDiffAt.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem ((hU_open ⟨x, hx⟩).mem_nhds (hxU ⟨x, hx⟩))
        (hf_agree (χ ⟨x, hx⟩) (hU_open ⟨x, hx⟩) (hUΩ ⟨x, hx⟩) (hχU ⟨x, hx⟩)))).contDiffWithinAt
  refine ⟨f, hf_smooth, ?_⟩
  ext ψ
  obtain ⟨χψ, hχψ1, -⟩ :=
    TestFunction.exists_eventually_eq_one (n := ⊤) ψ.hasCompactSupport ψ.tsupport_subset
  obtain ⟨W, hW, hsuppW, hW1⟩ := mem_nhdsSet_iff_exists.mp hχψ1
  have hf_on_W : EqOn f (g χψ) (W ∩ Ω) :=
    hf_agree χψ (hW.inter Ω.isOpen) inter_subset_right fun y hy ↦ hW1 hy.1
  have hmul : TestFunction.smulLeftCLM χψ.contDiff ψ = ψ := by
    ext x
    by_cases hx : x ∈ tsupport ψ
    · have h1 : χψ x = 1 := hW1 (hsuppW hx)
      simp [h1]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hloc : LocallyIntegrableOn f Ω volume :=
    hf_smooth.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet
  rw [Distribution.ofFun_apply hloc]
  calc u ψ = u (TestFunction.smulLeftCLM χψ.contDiff ψ) := by rw [hmul]
    _ = TemperedDistribution.toDistributionOnLM Ω (cutoffToTemperedCLM χψ u) ψ := by
        rw [toDistributionOnLM_cutoffToTemperedCLM, Distribution.smulLeftCLM_apply]
    _ = ∫ x, ((TestFunction.toSchwartzOnCLM Ω ψ).postcompCLM Complex.ofRealCLM) x * g χψ x := by
        rw [TemperedDistribution.toDistributionOnLM_apply, hg_eq χψ]
    _ = ∫ x, ψ x • f x := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ tsupport ψ
        · have hxW : x ∈ W ∩ Ω := ⟨hsuppW hx, ψ.tsupport_subset hx⟩
          simp [hf_on_W hxW, Complex.real_smul]
        · simp [image_eq_zero_of_notMem_tsupport hx]

/-- **Dirac delta local Sobolev membership.** For `2 * s < -dim E`, `complexDelta Ω x` lies in
`H^s_{\mathrm{loc}}(Ω, ℂ)`. -/
theorem memLocalSobolev_delta {s : ℝ} (hs : 2 * s < -(finrank ℝ E : ℝ)) (x : E) :
    MemLocalSobolev Ω s (complexDelta Ω x) := fun φ ↦ by
  rw [cutoffToTemperedCLM_complexDelta]
  exact (TemperedDistribution.memSobolev_delta hs x).smul (φ x : ℂ)

/-- **Dirac delta local Sobolev non-membership.** On a nontrivial finite-dimensional real inner
product space `E`, for `x ∈ Ω` and `-(dim E) ≤ 2 * s` (in particular for `2 * s > -dim E`),
`complexDelta Ω x` does not belong to `H^s_{\mathrm{loc}}(Ω, ℂ)`. -/
theorem not_memLocalSobolev_delta [Nontrivial E] {s : ℝ} (hs : -(finrank ℝ E : ℝ) ≤ 2 * s)
    {x : E} (hx : x ∈ Ω) : ¬ MemLocalSobolev Ω s (complexDelta Ω x) := by
  intro hmem
  obtain ⟨φ, -, hφx⟩ :=
    TestFunction.exists_tsupport_subset_apply_eq (n := ⊤) (Ω.isOpen.mem_nhds hx) subset_rfl (1 : ℝ)
  have hδ : (TemperedDistribution.delta x : 𝓢'(E, ℂ)).MemSobolev s 2 := by
    simpa only [cutoffToTemperedCLM_complexDelta, hφx, Complex.ofReal_one, one_smul] using hmem φ
  exact not_lt.mpr hs ((TemperedDistribution.memSobolev_delta_iff s x).mp hδ)

/-- Sharp characterization of local Sobolev regularity of `complexDelta Ω x` for `x ∈ Ω`. -/
theorem memLocalSobolev_delta_iff [Nontrivial E] {x : E} (hx : x ∈ Ω) (s : ℝ) :
    MemLocalSobolev Ω s (complexDelta Ω x) ↔ 2 * s < -(finrank ℝ E : ℝ) :=
  ⟨fun h ↦ lt_of_not_ge fun hge ↦ not_memLocalSobolev_delta hge hx h,
    fun h ↦ memLocalSobolev_delta h x⟩

end LocalSobolev

end Distribution
