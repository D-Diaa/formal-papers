module

public import PaperLib.Analysis.Sobolev.LocalBesselPotential
public import TauCeti.Analysis.Fourier.L2Multiplier
public import TauCeti.Analysis.Sobolev.BesselPotential.Besov

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Calculus.IteratedFDeriv.Homogeneous
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.MihlinHormander
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.LpSeminorm.Support

/-!
# Open-Domain Restriction and Hörmander–Mikhlin Symbol Classes and Multipliers

This module develops distributional open-domain restriction, Hörmander–Mikhlin symbol algebras,
and `L^p` / Bessel-potential Hörmander–Mikhlin multiplier operators on a finite-dimensional real
inner product space `E` under standard Lean axioms:

1. **Open-domain restriction continuity and vanishing kernel**: pointwise, weak-star/pointwise
   convergence, and strong-dual continuity of `TemperedDistribution.toDistributionOnLM`, together
   with the characterization of `ker (toDistributionOnLM Ω)` by distributional vanishing on `Ω`
   and support containment in `Ωᶜ`, and closedness in `𝓢'(E, F)`.
2. **Homogeneous and inhomogeneous Hörmander–Mikhlin symbol classes**: predicates
   `HarmonicAnalysis.IsMihlinSymbol` and `HarmonicAnalysis.IsInhomMihlinSymbol`, inclusion,
   temperate growth of smooth inhomogeneous symbols of all orders, full algebraic permanence
   (`+`, `-`, `•`, `star`, `*` with constant `2 ^ N * A₁ * A₂`), and degree-`0` positively
   homogeneous symbols.
3. **Hörmander–Mikhlin boundedness on `L^p` and Bessel-potential spaces**: unique extension
   `HarmonicAnalysis.mihlinMultiplierLpCLM` on `L^p(E; F)` (`1 < p < ∞`, Hilbert `F`) agreeing
   almost everywhere with `MeasureTheory.Lp.fourierMultiplierCLM` on `L² ∩ L^p` with norm bound
   `C * A`, commutation with `TemperedDistribution.besselPotential`, and lifted operators
   `HarmonicAnalysis.mihlinMultiplierBesselCLM` on `H^{s, p}(E, F)`.

## Main declarations

* `TemperedDistribution.toDistributionOnEvalCLM`,
  `TemperedDistribution.toDistributionOnPointwiseCLM`,
  `TemperedDistribution.strongToDistributionOnCLM`,
  `TemperedDistribution.toDistributionOnLM_eq_zero_iff_isVanishingOn`,
  `TemperedDistribution.toDistributionOnLM_eq_zero_iff_dsupport_subset`,
  `TemperedDistribution.isClosed_ker_toDistributionOnLM`.
* `HarmonicAnalysis.IsMihlinSymbol`, `HarmonicAnalysis.IsInhomMihlinSymbol`,
  `HarmonicAnalysis.IsInhomMihlinSymbol.isMihlinSymbol`,
  `HarmonicAnalysis.hasTemperateGrowth_of_forall_isInhomMihlinSymbol`,
  `HarmonicAnalysis.exists_isMihlinSymbol_of_smul_eq`.
* `HarmonicAnalysis.mihlinMultiplierLpCLM`,
  `HarmonicAnalysis.exists_norm_mihlinMultiplierLpCLM_le`,
  `HarmonicAnalysis.mihlinMultiplierBesselCLM`,
  `HarmonicAnalysis.exists_norm_mihlinMultiplierBesselCLM_le`.
-/

public section

noncomputable section

open Complex Filter FourierTransform LineDeriv MeasureTheory Metric Module Set TopologicalSpace
open scoped BesselPotentialSpace CompactConvergenceCLM ContDiff Distributions ENNReal NNReal
  Real RealInnerProductSpace SchwartzMap Topology

/-! ### 1. Open-Domain Restriction Continuity and Vanishing Kernel -/

namespace TemperedDistribution

section OpenDomainRestriction

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup F] [Module ℝ F] [Module ℂ F] [IsScalarTower ℝ ℂ F]
  [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [ContinuousConstSMul ℂ F]

/-- Continuous `ℂ`-linear evaluation `u ↦ toDistributionOnLM Ω u ψ` at `ψ ∈ 𝓓(Ω, ℝ)` on
`𝓢'(E, F)`. -/
def toDistributionOnEvalCLM (Ω : Opens E) (ψ : 𝓓(Ω, ℝ)) : 𝓢'(E, F) →L[ℂ] F where
  toFun u := toDistributionOnLM Ω u ψ
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  cont := by
    rw [funext fun u ↦ toDistributionOnLM_apply Ω u ψ]
    exact continuous_eval_const _

theorem toDistributionOnEvalCLM_def (Ω : Opens E) (ψ : 𝓓(Ω, ℝ)) (u : 𝓢'(E, F)) :
    toDistributionOnEvalCLM Ω ψ u = toDistributionOnLM Ω u ψ := by rfl

@[simp, grind =]
theorem toDistributionOnEvalCLM_apply (Ω : Opens E) (ψ : 𝓓(Ω, ℝ)) (u : 𝓢'(E, F)) :
    toDistributionOnEvalCLM Ω ψ u =
      u ((TestFunction.toSchwartzOnCLM Ω ψ).postcompCLM Complex.ofRealCLM) :=
  toDistributionOnLM_apply Ω u ψ

/-- Continuous `ℂ`-linear open-domain restriction `𝓢'(E, F) →L[ℂ] (𝓓(Ω, ℝ) →Lₚₜ[ℝ] F)` between
pointwise convergence topologies. -/
def toDistributionOnPointwiseCLM (Ω : Opens E) : 𝓢'(E, F) →L[ℂ] (𝓓(Ω, ℝ) →Lₚₜ[ℝ] F) where
  toFun u := ContinuousLinearMap.toPointwiseConvergenceCLM ℝ (RingHom.id ℝ) 𝓓(Ω, ℝ) F
    (toDistributionOnLM Ω u : 𝓓(Ω, ℝ) →L[ℝ] F)
  map_add' u v := by ext ψ; exact map_add (toDistributionOnEvalCLM Ω ψ) u v
  map_smul' c u := by ext ψ; exact map_smul (toDistributionOnEvalCLM Ω ψ) c u
  cont := PointwiseConvergenceCLM.continuous_of_continuous_eval fun ψ ↦
    (toDistributionOnEvalCLM Ω ψ).continuous

theorem toDistributionOnPointwiseCLM_def (Ω : Opens E) (u : 𝓢'(E, F)) (ψ : 𝓓(Ω, ℝ)) :
    toDistributionOnPointwiseCLM Ω u ψ = toDistributionOnLM Ω u ψ := by rfl

@[simp, grind =]
theorem toDistributionOnPointwiseCLM_apply (Ω : Opens E) (u : 𝓢'(E, F)) (ψ : 𝓓(Ω, ℝ)) :
    toDistributionOnPointwiseCLM Ω u ψ =
      u ((TestFunction.toSchwartzOnCLM Ω ψ).postcompCLM Complex.ofRealCLM) :=
  toDistributionOnLM_apply Ω u ψ

/-- Continuous `ℂ`-linear open-domain restriction `(𝓢(E, ℂ) →L[ℂ] F) →L[ℂ] 𝓓'(Ω, F)` from the
strong dual of Schwartz space into `𝓓'(Ω, F)`. -/
def strongToDistributionOnCLM (Ω : Opens E) : (𝓢(E, ℂ) →L[ℂ] F) →L[ℂ] 𝓓'(Ω, F) where
  toFun u := toDistributionOnLM Ω
    (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(E, ℂ) F u)
  map_add' u v := by
    have h : ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(E, ℂ) F (u + v) =
        ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(E, ℂ) F u +
          ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(E, ℂ) F v := by
      ext φ; rfl
    rw [h, map_add]
  map_smul' c u := by
    have h : ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(E, ℂ) F (c • u) =
        c • ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(E, ℂ) F u := by
      ext φ; rfl
    rw [h, map_smul, RingHom.id_apply]
  cont := by
    let ι : 𝓓(Ω, ℝ) →L[ℝ] 𝓢(E, ℂ) :=
      (SchwartzMap.postcompCLM Complex.ofRealCLM).comp (TestFunction.toSchwartzOnCLM Ω)
    let resR : (𝓢(E, ℂ) →L_c[ℂ] F) →+ (𝓢(E, ℂ) →L_c[ℝ] F) :=
      { toFun T := (T : 𝓢(E, ℂ) →L[ℂ] F).restrictScalars ℝ, map_zero' := rfl, map_add' _ _ := rfl }
    have hres : Continuous resR := continuous_of_continuousAt_zero resR <|
      (CompactConvergenceCLM.hasBasis_nhds_zero.tendsto_iff
        CompactConvergenceCLM.hasBasis_nhds_zero).2 fun SV hSV ↦ ⟨SV, hSV, fun _ hT _ hφ ↦ hT _ hφ⟩
    have hfn : (fun u : 𝓢(E, ℂ) →L[ℂ] F ↦ toDistributionOnLM Ω
        (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(E, ℂ) F u)) =
        fun u ↦ ι.precompCompactConvergenceCLM F (resR
          (ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id ℂ) F
            {S : Set 𝓢(E, ℂ) | IsCompact S} u)) := by
      ext u ψ; rw [toDistributionOnLM_apply]; rfl
    rw [hfn]
    exact ((ι.precompCompactConvergenceCLM F).continuous.comp hres).comp
      (ContinuousLinearMap.toUniformConvergenceCLM_continuous (RingHom.id ℂ) F
        {S : Set 𝓢(E, ℂ) | IsCompact S} fun _ hS ↦ hS.isVonNBounded ℂ)

theorem strongToDistributionOnCLM_def (Ω : Opens E) (u : 𝓢(E, ℂ) →L[ℂ] F) (ψ : 𝓓(Ω, ℝ)) :
    strongToDistributionOnCLM Ω u ψ =
      toDistributionOnLM Ω
        (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(E, ℂ) F u) ψ := by rfl

@[simp, grind =]
theorem strongToDistributionOnCLM_apply (Ω : Opens E) (u : 𝓢(E, ℂ) →L[ℂ] F) (ψ : 𝓓(Ω, ℝ)) :
    strongToDistributionOnCLM Ω u ψ =
      u ((TestFunction.toSchwartzOnCLM Ω ψ).postcompCLM Complex.ofRealCLM) :=
  toDistributionOnLM_apply Ω _ ψ

/-- `toDistributionOnLM Ω u = 0` holds iff `toDistributionLM u` vanishes on `Ω`. -/
theorem toDistributionOnLM_eq_zero_iff_isVanishingOn (Ω : Opens E) (u : 𝓢'(E, F)) :
    toDistributionOnLM Ω u = 0 ↔ Distribution.IsVanishingOn (toDistributionLM u) Ω := by
  constructor
  · intro h φ hφ
    let ψ : 𝓓(Ω, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
    have hmono : (TestFunction.monoCLM ℝ ψ : 𝓓((⊤ : Opens E), ℝ)) = φ := by ext x; simp [ψ, le_top]
    have hval := congrArg (fun T : 𝓓'(Ω, F) ↦ T ψ) h
    rwa [toDistributionOnLM_def, Distribution.restrictCLM_apply, hmono] at hval
  · intro h; ext ψ
    rw [toDistributionOnLM_def, Distribution.restrictCLM_apply]
    change toDistributionLM u (TestFunction.monoCLM ℝ ψ) = 0
    refine h _ ?_
    have hcoe : ((TestFunction.monoCLM ℝ ψ : 𝓓((⊤ : Opens E), ℝ)) : E → ℝ) = (ψ : E → ℝ) := by
      ext x; simp [le_top]
    exact hcoe ▸ ψ.tsupport_subset

/-- On finite-dimensional `E`, `toDistributionOnLM Ω u = 0` holds iff
`dsupport (toDistributionLM u) ⊆ (Ω : Set E)ᶜ`. -/
theorem toDistributionOnLM_eq_zero_iff_dsupport_subset [FiniteDimensional ℝ E] (Ω : Opens E)
    (u : 𝓢'(E, F)) :
    toDistributionOnLM Ω u = 0 ↔
      Distribution.dsupport (toDistributionLM u) ⊆ (Ω : Set E)ᶜ := by
  rw [toDistributionOnLM_eq_zero_iff_isVanishingOn,
    Distribution.isVanishingOn_iff_disjoint_dsupport (toDistributionLM u) Ω.isOpen,
    Set.subset_compl_iff_disjoint_left]

/-- For a `T₁` target `F`, `ker (toDistributionOnLM Ω)` is closed in `𝓢'(E, F)`. -/
theorem isClosed_ker_toDistributionOnLM [T1Space F] (Ω : Opens E) :
    IsClosed (LinearMap.ker (toDistributionOnLM (E := E) (F := F) Ω) : Set 𝓢'(E, F)) := by
  have hker : (LinearMap.ker (toDistributionOnLM (E := E) (F := F) Ω) : Set 𝓢'(E, F)) =
      ⋂ ψ : 𝓓(Ω, ℝ), (toDistributionOnEvalCLM Ω ψ) ⁻¹' {(0 : F)} := by
    ext u; simp [LinearMap.mem_ker, DFunLike.ext_iff]
  exact hker ▸ isClosed_iInter fun ψ ↦
    isClosed_singleton.preimage (toDistributionOnEvalCLM Ω ψ).continuous

end OpenDomainRestriction

end TemperedDistribution

/-! ### 2. Homogeneous and Inhomogeneous Hörmander–Mikhlin Symbol Classes -/

namespace HarmonicAnalysis

open TauCeti

section MihlinSymbols

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Homogeneous Hörmander–Mikhlin symbol predicate of order `N` and constant `A`. -/
@[expose] def IsMihlinSymbol (N : ℕ) (A : ℝ) (m : E → ℂ) : Prop :=
  0 ≤ A ∧ ContDiffOn ℝ ∞ m {0}ᶜ ∧
    ∀ k ≤ N, ∀ ξ : E, ξ ≠ 0 → ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k

theorem isMihlinSymbol_def (N : ℕ) (A : ℝ) (m : E → ℂ) :
    IsMihlinSymbol N A m = (0 ≤ A ∧ ContDiffOn ℝ ∞ m {0}ᶜ ∧
      ∀ k ≤ N, ∀ ξ : E, ξ ≠ 0 → ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k) := by rfl

@[simp, grind =]
theorem isMihlinSymbol_iff {N : ℕ} {A : ℝ} {m : E → ℂ} :
    IsMihlinSymbol N A m ↔ 0 ≤ A ∧ ContDiffOn ℝ ∞ m {0}ᶜ ∧
      ∀ k ≤ N, ∀ ξ : E, ξ ≠ 0 → ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k := by rfl

/-- Inhomogeneous Hörmander–Mikhlin symbol predicate of order `N` and constant `A`. -/
@[expose] def IsInhomMihlinSymbol (N : ℕ) (A : ℝ) (m : E → ℂ) : Prop :=
  0 ≤ A ∧ ContDiff ℝ ∞ m ∧
    ∀ k ≤ N, ∀ ξ : E, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / (1 + ‖ξ‖) ^ k

theorem isInhomMihlinSymbol_def (N : ℕ) (A : ℝ) (m : E → ℂ) :
    IsInhomMihlinSymbol N A m = (0 ≤ A ∧ ContDiff ℝ ∞ m ∧
      ∀ k ≤ N, ∀ ξ : E, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / (1 + ‖ξ‖) ^ k) := by rfl

@[simp, grind =]
theorem isInhomMihlinSymbol_iff {N : ℕ} {A : ℝ} {m : E → ℂ} :
    IsInhomMihlinSymbol N A m ↔ 0 ≤ A ∧ ContDiff ℝ ∞ m ∧
      ∀ k ≤ N, ∀ ξ : E, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / (1 + ‖ξ‖) ^ k := by rfl

/-- Monotonicity of `IsMihlinSymbol` in order `N` and constant `A`. -/
theorem IsMihlinSymbol.mono {N N' : ℕ} {A A' : ℝ} {m : E → ℂ} (hm : IsMihlinSymbol N A m)
    (hN : N' ≤ N) (hA : A ≤ A') : IsMihlinSymbol N' A' m :=
  ⟨hm.1.trans hA, hm.2.1, fun k hk ξ hξ ↦
    (hm.2.2 k (hk.trans hN) ξ hξ).trans (div_le_div_of_nonneg_right hA (by positivity))⟩

/-- Monotonicity of `IsInhomMihlinSymbol` in order `N` and constant `A`. -/
theorem IsInhomMihlinSymbol.mono {N N' : ℕ} {A A' : ℝ} {m : E → ℂ}
    (hm : IsInhomMihlinSymbol N A m) (hN : N' ≤ N) (hA : A ≤ A') :
    IsInhomMihlinSymbol N' A' m :=
  ⟨hm.1.trans hA, hm.2.1, fun k hk ξ ↦
    (hm.2.2 k (hk.trans hN) ξ).trans (div_le_div_of_nonneg_right hA (by positivity))⟩

/-- Every inhomogeneous Mikhlin symbol is a homogeneous Mikhlin symbol with the same parameters. -/
theorem IsInhomMihlinSymbol.isMihlinSymbol {N : ℕ} {A : ℝ} {m : E → ℂ}
    (hm : IsInhomMihlinSymbol N A m) : IsMihlinSymbol N A m :=
  ⟨hm.1, hm.2.1.contDiffOn, fun k hk ξ hξ ↦ (hm.2.2 k hk ξ).trans <|
    div_le_div_of_nonneg_left hm.1 (pow_pos (norm_pos_iff.2 hξ) k)
      (pow_le_pow_left₀ (norm_nonneg ξ) (by linarith) k)⟩

/-- Smooth symbols satisfying `IsInhomMihlinSymbol` of every order have temperate growth. -/
theorem hasTemperateGrowth_of_forall_isInhomMihlinSymbol {m : E → ℂ}
    (hm : ∀ N : ℕ, ∃ A : ℝ, IsInhomMihlinSymbol N A m) : m.HasTemperateGrowth :=
  ⟨(hm 0).choose_spec.2.1, fun k ↦ ⟨0, (hm k).choose, fun ξ ↦ by
    have hA := (hm k).choose_spec
    simpa using (hA.2.2 k le_rfl ξ).trans
      (div_le_self hA.1 (one_le_pow₀ (by linarith [norm_nonneg ξ])))⟩⟩

/-- Constant functions are homogeneous Mikhlin symbols of any order `N`. -/
theorem isMihlinSymbol_const (N : ℕ) (c : ℂ) : IsMihlinSymbol N ‖c‖ (Function.const E c) := by
  refine ⟨norm_nonneg c, contDiffOn_const, fun k _ ξ _ ↦ ?_⟩
  rcases k with _ | k
  · simp
  · change ‖iteratedFDeriv ℝ (k + 1) (fun _ : E ↦ c) ξ‖ ≤ _
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) c, Pi.zero_apply, norm_zero]
    positivity

/-- Constant functions are inhomogeneous Mikhlin symbols of any order `N`. -/
theorem isInhomMihlinSymbol_const (N : ℕ) (c : ℂ) :
    IsInhomMihlinSymbol N ‖c‖ (Function.const E c) := by
  refine ⟨norm_nonneg c, contDiff_const, fun k _ ξ ↦ ?_⟩
  rcases k with _ | k
  · simp
  · change ‖iteratedFDeriv ℝ (k + 1) (fun _ : E ↦ c) ξ‖ ≤ _
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) c, Pi.zero_apply, norm_zero]
    positivity

/-- Pointwise sum of homogeneous Mikhlin symbols. -/
theorem IsMihlinSymbol.add {N : ℕ} {A₁ A₂ : ℝ} {m₁ m₂ : E → ℂ} (hm₁ : IsMihlinSymbol N A₁ m₁)
    (hm₂ : IsMihlinSymbol N A₂ m₂) : IsMihlinSymbol N (A₁ + A₂) (m₁ + m₂) := by
  refine ⟨add_nonneg hm₁.1 hm₂.1, hm₁.2.1.add hm₂.2.1, fun k hk ξ hξ ↦ ?_⟩
  have hmem := isOpen_compl_singleton.mem_nhds hξ
  rw [iteratedFDeriv_add_apply ((hm₁.2.1.contDiffAt hmem).of_le (mod_cast le_top))
    ((hm₂.2.1.contDiffAt hmem).of_le (mod_cast le_top))]
  exact (norm_add_le _ _).trans
    ((add_le_add (hm₁.2.2 k hk ξ hξ) (hm₂.2.2 k hk ξ hξ)).trans_eq (add_div _ _ _).symm)

/-- Pointwise sum of inhomogeneous Mikhlin symbols. -/
theorem IsInhomMihlinSymbol.add {N : ℕ} {A₁ A₂ : ℝ} {m₁ m₂ : E → ℂ}
    (hm₁ : IsInhomMihlinSymbol N A₁ m₁) (hm₂ : IsInhomMihlinSymbol N A₂ m₂) :
    IsInhomMihlinSymbol N (A₁ + A₂) (m₁ + m₂) := by
  refine ⟨add_nonneg hm₁.1 hm₂.1, hm₁.2.1.add hm₂.2.1, fun k hk ξ ↦ ?_⟩
  rw [iteratedFDeriv_add_apply (hm₁.2.1.contDiffAt.of_le (mod_cast le_top))
    (hm₂.2.1.contDiffAt.of_le (mod_cast le_top))]
  exact (norm_add_le _ _).trans
    ((add_le_add (hm₁.2.2 k hk ξ) (hm₂.2.2 k hk ξ)).trans_eq (add_div _ _ _).symm)

/-- Complex scalar multiple of a homogeneous Mikhlin symbol. -/
theorem IsMihlinSymbol.const_smul {N : ℕ} {A : ℝ} {m : E → ℂ} (c : ℂ)
    (hm : IsMihlinSymbol N A m) : IsMihlinSymbol N (‖c‖ * A) (c • m) := by
  refine ⟨mul_nonneg (norm_nonneg c) hm.1, hm.2.1.const_smul c, fun k hk ξ hξ ↦ ?_⟩
  have hc : ContDiffAt ℝ k m ξ :=
    (hm.2.1.contDiffAt (isOpen_compl_singleton.mem_nhds hξ)).of_le (mod_cast le_top)
  change ‖iteratedFDeriv ℝ k (fun y ↦ c • m y) ξ‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' hc, norm_smul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hm.2.2 k hk ξ hξ) (norm_nonneg c)

/-- Complex scalar multiple of an inhomogeneous Mikhlin symbol. -/
theorem IsInhomMihlinSymbol.const_smul {N : ℕ} {A : ℝ} {m : E → ℂ} (c : ℂ)
    (hm : IsInhomMihlinSymbol N A m) : IsInhomMihlinSymbol N (‖c‖ * A) (c • m) := by
  refine ⟨mul_nonneg (norm_nonneg c) hm.1, hm.2.1.const_smul c, fun k hk ξ ↦ ?_⟩
  have hc : ContDiffAt ℝ k m ξ := hm.2.1.contDiffAt.of_le (mod_cast le_top)
  change ‖iteratedFDeriv ℝ k (fun y ↦ c • m y) ξ‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' hc, norm_smul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hm.2.2 k hk ξ) (norm_nonneg c)

/-- Negation of a homogeneous Mikhlin symbol. -/
theorem IsMihlinSymbol.neg {N : ℕ} {A : ℝ} {m : E → ℂ} (hm : IsMihlinSymbol N A m) :
    IsMihlinSymbol N A (-m) := by simpa using hm.const_smul (-1 : ℂ)

/-- Negation of an inhomogeneous Mikhlin symbol. -/
theorem IsInhomMihlinSymbol.neg {N : ℕ} {A : ℝ} {m : E → ℂ} (hm : IsInhomMihlinSymbol N A m) :
    IsInhomMihlinSymbol N A (-m) := by simpa using hm.const_smul (-1 : ℂ)

/-- Pointwise difference of homogeneous Mikhlin symbols. -/
theorem IsMihlinSymbol.sub {N : ℕ} {A₁ A₂ : ℝ} {m₁ m₂ : E → ℂ} (hm₁ : IsMihlinSymbol N A₁ m₁)
    (hm₂ : IsMihlinSymbol N A₂ m₂) : IsMihlinSymbol N (A₁ + A₂) (m₁ - m₂) := by
  simpa [sub_eq_add_neg] using hm₁.add hm₂.neg

/-- Pointwise difference of inhomogeneous Mikhlin symbols. -/
theorem IsInhomMihlinSymbol.sub {N : ℕ} {A₁ A₂ : ℝ} {m₁ m₂ : E → ℂ}
    (hm₁ : IsInhomMihlinSymbol N A₁ m₁) (hm₂ : IsInhomMihlinSymbol N A₂ m₂) :
    IsInhomMihlinSymbol N (A₁ + A₂) (m₁ - m₂) := by
  simpa [sub_eq_add_neg] using hm₁.add hm₂.neg

/-- Complex conjugation of a homogeneous Mikhlin symbol. -/
theorem IsMihlinSymbol.star {N : ℕ} {A : ℝ} {m : E → ℂ} (hm : IsMihlinSymbol N A m) :
    IsMihlinSymbol N A (Star.star m) :=
  ⟨hm.1, Complex.conjCLE.contDiff.comp_contDiffOn hm.2.1, fun k hk ξ hξ ↦ by
    have heq : Star.star m = ⇑Complex.conjLIE ∘ m := rfl
    rw [heq, Complex.conjLIE.norm_iteratedFDeriv_comp_left m ξ k]
    exact hm.2.2 k hk ξ hξ⟩

/-- Complex conjugation of an inhomogeneous Mikhlin symbol. -/
theorem IsInhomMihlinSymbol.star {N : ℕ} {A : ℝ} {m : E → ℂ} (hm : IsInhomMihlinSymbol N A m) :
    IsInhomMihlinSymbol N A (Star.star m) :=
  ⟨hm.1, Complex.conjCLE.contDiff.comp hm.2.1, fun k hk ξ ↦ by
    have heq : Star.star m = ⇑Complex.conjLIE ∘ m := rfl
    rw [heq, Complex.conjLIE.norm_iteratedFDeriv_comp_left m ξ k]
    exact hm.2.2 k hk ξ⟩

private lemma leibniz_weight_sum_le {N k : ℕ} (hk : k ≤ N) {A₁ A₂ w : ℝ} (hA₁ : 0 ≤ A₁)
    (hA₂ : 0 ≤ A₂) (hw : 0 < w) {d₁ d₂ : ℕ → ℝ}
    (hd₁ : ∀ j ≤ N, d₁ j ≤ A₁ / w ^ j) (hd₂ : ∀ j ≤ N, d₂ j ≤ A₂ / w ^ j)
    (hd₂_nn : ∀ j, 0 ≤ d₂ j) :
    ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * d₁ j * d₂ (k - j) ≤
      2 ^ N * A₁ * A₂ / w ^ k := by
  calc ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * d₁ j * d₂ (k - j)
      ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (A₁ * A₂ / w ^ k) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        calc (k.choose j : ℝ) * d₁ j * d₂ (k - j)
            ≤ (k.choose j : ℝ) * (A₁ / w ^ j) * (A₂ / w ^ (k - j)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hd₁ j (hjk.trans hk)) (Nat.cast_nonneg _))
                (hd₂ (k - j) ((Nat.sub_le k j).trans hk)) (hd₂_nn _) (by positivity)
          _ = (k.choose j : ℝ) * (A₁ * A₂ / w ^ k) := by
              rw [mul_assoc, div_mul_div_comm, ← pow_add, Nat.add_sub_of_le hjk]
    _ = 2 ^ k * A₁ * A₂ / w ^ k := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
        ring
    _ ≤ 2 ^ N * A₁ * A₂ / w ^ k := div_le_div_of_nonneg_right
        (by nlinarith [pow_le_pow_right₀ (one_le_two (α := ℝ)) hk, mul_nonneg hA₁ hA₂])
        (by positivity)

/-- Pointwise multiplication of homogeneous Mikhlin symbols (`2 ^ N * A₁ * A₂`). -/
theorem IsMihlinSymbol.mul {N : ℕ} {A₁ A₂ : ℝ} {m₁ m₂ : E → ℂ} (hm₁ : IsMihlinSymbol N A₁ m₁)
    (hm₂ : IsMihlinSymbol N A₂ m₂) : IsMihlinSymbol N (2 ^ N * A₁ * A₂) (m₁ * m₂) := by
  have hA₁ := hm₁.1; have hA₂ := hm₂.1
  refine ⟨by positivity, hm₁.2.1.mul hm₂.2.1, fun k hk ξ hξ ↦ ?_⟩
  have hU : IsOpen ({0}ᶜ : Set E) := isOpen_compl_singleton
  have hleib := norm_iteratedFDerivWithin_smul_le (𝕜 := ℝ) hm₁.2.1 hm₂.2.1 hU.uniqueDiffOn hξ
    (n := k) (mod_cast le_top)
  simp only [iteratedFDerivWithin_of_isOpen _ hU hξ] at hleib
  exact hleib.trans (leibniz_weight_sum_le hk hA₁ hA₂ (norm_pos_iff.2 hξ)
    (fun j hj ↦ hm₁.2.2 j hj ξ hξ) (fun j hj ↦ hm₂.2.2 j hj ξ hξ) fun _ ↦ norm_nonneg _)

/-- Pointwise multiplication of inhomogeneous Mikhlin symbols (`2 ^ N * A₁ * A₂`). -/
theorem IsInhomMihlinSymbol.mul {N : ℕ} {A₁ A₂ : ℝ} {m₁ m₂ : E → ℂ}
    (hm₁ : IsInhomMihlinSymbol N A₁ m₁) (hm₂ : IsInhomMihlinSymbol N A₂ m₂) :
    IsInhomMihlinSymbol N (2 ^ N * A₁ * A₂) (m₁ * m₂) := by
  have hA₁ := hm₁.1; have hA₂ := hm₂.1
  refine ⟨by positivity, hm₁.2.1.mul hm₂.2.1, fun k hk ξ ↦ ?_⟩
  exact (norm_iteratedFDeriv_smul_le (𝕜 := ℝ) hm₁.2.1 hm₂.2.1 ξ (n := k) (mod_cast le_top)).trans
    (leibniz_weight_sum_le hk hA₁ hA₂ (by positivity) (fun j hj ↦ hm₁.2.2 j hj ξ)
      (fun j hj ↦ hm₂.2.2 j hj ξ) fun _ ↦ norm_nonneg _)

/-- Every `m ∈ C^∞(E \ {0}; ℂ)` on a proper space that is positively homogeneous of degree `0` is
a homogeneous Mikhlin symbol of all orders `N`. -/
theorem exists_isMihlinSymbol_of_smul_eq [ProperSpace E] {m : E → ℂ}
    (hm : ContDiffOn ℝ ∞ m {0}ᶜ) (hhom : ∀ t : ℝ, 0 < t → ∀ ξ : E, ξ ≠ 0 → m (t • ξ) = m ξ)
    (N : ℕ) : ∃ A : ℝ, IsMihlinSymbol N A m := by
  obtain ⟨A, hA⟩ := exists_norm_iteratedFDeriv_le_div_pow_of_smul_eq (N := N)
    (hm.of_le (mod_cast le_top)) fun t ht ξ ↦ by
      rcases eq_or_ne ξ 0 with rfl | hξ
      · simp
      · exact hhom t ht ξ hξ
  exact ⟨A, A.coe_nonneg, hm, hA⟩

end MihlinSymbols

/-! ### 3. Mihlin–Hörmander Boundedness on $L^p$ and Bessel-Potential Spaces -/

section MihlinBoundedness

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]

/-- Every homogeneous Mikhlin symbol on a nontrivial finite-dimensional space lies in `L^∞`. -/
theorem IsMihlinSymbol.memLp_top [Nontrivial E] {N : ℕ} {A : ℝ} {m : E → ℂ}
    (hm : IsMihlinSymbol N A m) : MemLp m ⊤ (volume : Measure E) := by
  have hmeas : AEStronglyMeasurable m ((volume : Measure E).restrict {0}ᶜ) :=
    hm.2.1.continuousOn.aestronglyMeasurable (MeasurableSet.singleton (0 : E)).compl
  rw [Measure.restrict_eq_self_of_ae_mem (Measure.ae_ne volume 0)] at hmeas
  refine memLp_top_of_bound hmeas A ?_
  filter_upwards [Measure.ae_ne volume 0] with ξ hξ
  simpa using hm.2.2 0 (Nat.zero_le _) ξ hξ

section HilbertLp

variable [InnerProductSpace ℂ F]

private lemma denseRange_toLpCLM_complex {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) :
    DenseRange (SchwartzMap.toLpCLM ℂ F p (volume : Measure E)) := by
  simpa only [DenseRange, Set.range, SchwartzMap.toLpCLM_apply] using
    SchwartzMap.denseRange_toLpCLM (E := E) (F := F) (p := p) (μ := volume) hp_top

variable [CompleteSpace F]

private lemma memLp_fourierMultiplier_of_mihlin [Nontrivial E] {N : ℕ}
    (hN : finrank ℝ E < 2 * N) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) {A : ℝ} {m : E → ℂ}
    (hm : IsMihlinSymbol N A m) (g : Lp F 2 (volume : Measure E))
    (hg : MemLp g p (volume : Measure E)) :
    MemLp (Lp.fourierMultiplierCLM F (hm.memLp_top.toLp m) g) p (volume : Measure E) := by
  obtain ⟨C, hC⟩ :=
    exists_eLpNorm_fourierMultiplierCLM_le_of_norm_iteratedFDeriv_le (V := E) (F := F) hN hp hp_top
  set A' : ℝ≥0 := ⟨A, hm.1⟩
  have hle := hC hm.2.1 (A := A') hm.2.2 (hm.memLp_top.toLp m) hm.memLp_top.coeFn_toLp g
  exact hle.trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top) hg.eLpNorm_lt_top)

/-- Pre-extension `ℂ`-linear Mikhlin multiplier `𝓢(E, F) →ₗ[ℂ] Lp F p volume`. -/
def mihlinSchwartzLM [Nontrivial E] {N : ℕ} (hN : finrank ℝ E < 2 * N) {p : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ ⊤) {A : ℝ} {m : E → ℂ}
    (hm : IsMihlinSymbol N A m) : 𝓢(E, F) →ₗ[ℂ] Lp F p (volume : Measure E) where
  toFun φ := (memLp_fourierMultiplier_of_mihlin hN hp hp_top hm (φ.toLp 2 volume)
    ((φ.memLp p volume).ae_eq (φ.coeFn_toLp 2 volume).symm)).toLp _
  map_add' φ₁ φ₂ := Lp.ext <| by
    have hc (ψ : 𝓢(E, F)) := (memLp_fourierMultiplier_of_mihlin hN hp hp_top hm (ψ.toLp 2 volume)
      ((ψ.memLp p volume).ae_eq (ψ.coeFn_toLp 2 volume).symm)).coeFn_toLp
    let T₁ := (memLp_fourierMultiplier_of_mihlin hN hp hp_top hm (φ₁.toLp 2 volume)
      ((φ₁.memLp p volume).ae_eq (φ₁.coeFn_toLp 2 volume).symm)).toLp _
    let T₂ := (memLp_fourierMultiplier_of_mihlin hN hp hp_top hm (φ₂.toLp 2 volume)
      ((φ₂.memLp p volume).ae_eq (φ₂.coeFn_toLp 2 volume).symm)).toLp _
    have hadd : (φ₁ + φ₂).toLp 2 (volume : Measure E) = φ₁.toLp 2 volume + φ₂.toLp 2 volume :=
      map_add (SchwartzMap.toLpCLM ℂ F 2 volume) φ₁ φ₂
    filter_upwards [hc (φ₁ + φ₂), hc φ₁, hc φ₂, Lp.coeFn_add T₁ T₂,
      Lp.coeFn_add (Lp.fourierMultiplierCLM F (hm.memLp_top.toLp m) (φ₁.toLp 2 volume))
        (Lp.fourierMultiplierCLM F (hm.memLp_top.toLp m) (φ₂.toLp 2 volume))]
      with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, hadd, map_add, h₅, h₄, Pi.add_apply, Pi.add_apply, h₂, h₃]
  map_smul' c φ := Lp.ext <| by
    have hc (ψ : 𝓢(E, F)) := (memLp_fourierMultiplier_of_mihlin hN hp hp_top hm (ψ.toLp 2 volume)
      ((ψ.memLp p volume).ae_eq (ψ.coeFn_toLp 2 volume).symm)).coeFn_toLp
    let Tφ := (memLp_fourierMultiplier_of_mihlin hN hp hp_top hm (φ.toLp 2 volume)
      ((φ.memLp p volume).ae_eq (φ.coeFn_toLp 2 volume).symm)).toLp _
    have hsm : (c • φ).toLp 2 (volume : Measure E) = c • φ.toLp 2 volume :=
      map_smul (SchwartzMap.toLpCLM ℂ F 2 volume) c φ
    filter_upwards [hc (c • φ), hc φ, Lp.coeFn_smul c Tφ,
      Lp.coeFn_smul c (Lp.fourierMultiplierCLM F (hm.memLp_top.toLp m) (φ.toLp 2 volume))]
      with x h₁ h₂ h₃ h₄
    rw [RingHom.id_apply, h₁, hsm, map_smul, h₄, h₃, Pi.smul_apply, Pi.smul_apply, h₂]

private lemma exists_norm_mihlinSchwartzLM_le [Nontrivial E] {N : ℕ} (hN : finrank ℝ E < 2 * N)
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : ℝ} {m : E → ℂ} (hm : IsMihlinSymbol N A m) (φ : 𝓢(E, F)),
      ‖mihlinSchwartzLM hN hp hp_top hm φ‖ ≤ C * A * ‖φ.toLp p (volume : Measure E)‖ := by
  obtain ⟨C₀, hC₀⟩ :=
    exists_eLpNorm_fourierMultiplierCLM_le_of_norm_iteratedFDeriv_le (V := E) (F := F) hN hp hp_top
  refine ⟨(C₀ : ℝ) + 1, by positivity, fun {A m} hm φ ↦ ?_⟩
  set A' : ℝ≥0 := ⟨A, hm.1⟩
  have h := hC₀ hm.2.1 (A := A') hm.2.2 (hm.memLp_top.toLp m) hm.memLp_top.coeFn_toLp
    (φ.toLp 2 volume)
  rw [eLpNorm_congr_ae (φ.coeFn_toLp 2 volume)] at h
  change ‖(memLp_fourierMultiplier_of_mihlin hN hp hp_top hm (φ.toLp 2 volume)
    ((φ.memLp p volume).ae_eq (φ.coeFn_toLp 2 volume).symm)).toLp _‖ ≤ _
  rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_congr_ae (φ.coeFn_toLp p volume)]
  have hfin : eLpNorm (φ : E → F) p volume ≠ ⊤ := (φ.memLp p volume).eLpNorm_ne_top
  have hA' : (A' : ℝ) = A := rfl
  calc (eLpNorm (Lp.fourierMultiplierCLM F (hm.memLp_top.toLp m) (φ.toLp 2 volume))
        p volume).toReal
      ≤ ((C₀ : ℝ≥0∞) * A' * eLpNorm (φ : E → F) p volume).toReal :=
        ENNReal.toReal_mono (by finiteness) h
    _ = (C₀ : ℝ) * A * (eLpNorm (φ : E → F) p volume).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal, hA']
    _ ≤ ((C₀ : ℝ) + 1) * A * (eLpNorm (φ : E → F) p volume).toReal := by
        have := hm.1; gcongr; linarith

/-- **Hörmander–Mikhlin `L^p` multiplier operator** (`2N > dim E`, `1 < p < ∞`). -/
def mihlinMultiplierLpCLM [Nontrivial E] {N : ℕ} (hN : finrank ℝ E < 2 * N) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) {A : ℝ} {m : E → ℂ}
    (hm : IsMihlinSymbol N A m) :
    Lp F p (volume : Measure E) →L[ℂ] Lp F p (volume : Measure E) :=
  (mihlinSchwartzLM hN hp hp_top hm).extendOfNorm (SchwartzMap.toLpCLM ℂ F p volume).toLinearMap

theorem mihlinMultiplierLpCLM_def [Nontrivial E] {N : ℕ} (hN : finrank ℝ E < 2 * N) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) {A : ℝ} {m : E → ℂ}
    (hm : IsMihlinSymbol N A m) :
    mihlinMultiplierLpCLM (F := F) hN hp hp_top hm =
      (mihlinSchwartzLM hN hp hp_top hm).extendOfNorm
        (SchwartzMap.toLpCLM ℂ F p volume).toLinearMap := by rfl

/-- On Schwartz functions `φ ∈ 𝓢(E, F)`, `mihlinMultiplierLpCLM` agrees a.e. with
`MeasureTheory.Lp.fourierMultiplierCLM`. -/
theorem coeFn_mihlinMultiplierLpCLM_toLp [Nontrivial E] {N : ℕ} (hN : finrank ℝ E < 2 * N)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) {A : ℝ} {m : E → ℂ}
    (hm : IsMihlinSymbol N A m) (φ : 𝓢(E, F)) :
    (mihlinMultiplierLpCLM hN hp hp_top hm (φ.toLp p volume) : E → F) =ᵐ[volume]
      Lp.fourierMultiplierCLM F (hm.memLp_top.toLp m) (φ.toLp 2 volume) := by
  obtain ⟨C, -, hC⟩ := exists_norm_mihlinSchwartzLM_le (E := E) (F := F) hN hp hp_top
  have hext : mihlinMultiplierLpCLM hN hp hp_top hm (φ.toLp p volume) =
      mihlinSchwartzLM hN hp hp_top hm φ := by
    rw [mihlinMultiplierLpCLM_def]
    exact LinearMap.extendOfNorm_eq (denseRange_toLpCLM_complex hp_top)
      ⟨C * A, fun ψ ↦ by
        change ‖mihlinSchwartzLM hN hp hp_top hm ψ‖ ≤ C * A * ‖ψ.toLp p volume‖
        exact hC hm ψ⟩ φ
  rw [hext]
  exact (memLp_fourierMultiplier_of_mihlin hN hp hp_top hm (φ.toLp 2 volume)
    ((φ.memLp p volume).ae_eq (φ.coeFn_toLp 2 volume).symm)).coeFn_toLp

/-- On `L²(E; F) ∩ L^p(E; F)`, `mihlinMultiplierLpCLM` agrees a.e. with
`MeasureTheory.Lp.fourierMultiplierCLM`. -/
theorem coeFn_mihlinMultiplierLpCLM_of_ae_eq [Nontrivial E] {N : ℕ} (hN : finrank ℝ E < 2 * N)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) {A : ℝ} {m : E → ℂ}
    (hm : IsMihlinSymbol N A m) (f₂ : Lp F 2 (volume : Measure E))
    (fₚ : Lp F p (volume : Measure E)) (hfp : (f₂ : E → F) =ᵐ[volume] fₚ) :
    (mihlinMultiplierLpCLM hN hp hp_top hm fₚ : E → F) =ᵐ[volume]
      Lp.fourierMultiplierCLM F (hm.memLp_top.toLp m) f₂ := by
  have hbnd : ∀ (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M) (g : E → F),
      StronglyMeasurable g → (∀ x ∉ ball (0 : E) R, g x = 0) → (∀ x, ‖g x‖ ≤ M) →
      ∀ (hg₂ : MemLp g 2 volume) (hgₚ : MemLp g p volume),
        (mihlinMultiplierLpCLM hN hp hp_top hm (hgₚ.toLp g) : E → F) =ᵐ[volume]
          Lp.fourierMultiplierCLM F (hm.memLp_top.toLp m) (hg₂.toLp g) := by
    intro R M hR _ g hg_sm hg_out hg_bd hg₂ hgₚ
    set q : ℝ≥0∞ := max 2 p
    have hq_top : q ≠ ⊤ := (max_lt ENNReal.ofNat_lt_top hp_top.lt_top).ne
    have _ : Fact (1 ≤ q) := ⟨one_le_two.trans (le_max_left 2 p)⟩
    have hg_supp : Function.support g ⊆ ball (0 : E) R :=
      fun x hx ↦ by_contra fun h ↦ hx (hg_out x h)
    have hg_q : MemLp g q volume :=
      (eLpNorm_le_of_ae_bound_of_support_subset hg_sm.aestronglyMeasurable hg_supp
        (.of_forall hg_bd)).trans_lt (ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) measure_ball_lt_top.ne)
          ENNReal.ofReal_lt_top)
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.1 <|
      (denseRange_toLpCLM_complex (E := E) (F := F) (p := q) hq_top).closure_range
        ▸ mem_univ (hg_q.toLp g)
    choose ψ hψ using hu_mem
    have hψ_lim : Tendsto (fun n ↦ (ψ n).toLp q volume) atTop (𝓝 (hg_q.toLp g)) :=
      hu_lim.congr fun n ↦ (hψ n).symm
    let χ : ContDiffBump (0 : E) := ⟨R, R + 1, hR, by linarith⟩
    let φ : ℕ → 𝓢(E, F) := fun n ↦
      (χ.hasCompactSupport.smul_right).toSchwartzMap (χ.contDiff.smul ((ψ n).smooth ⊤))
    have hφ_r : ∀ (r : ℝ≥0∞) [Fact (1 ≤ r)] (hrq : r ≤ q) (hgr : MemLp g r volume),
        Tendsto (fun n ↦ (φ n).toLp r volume) atTop (𝓝 (hgr.toLp g)) := by
      intro r _ hrq hgr
      rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
      have hvolB : volume (closedBall (0 : E) (R + 1)) ≠ ⊤ :=
        (isCompact_closedBall (0 : E) (R + 1)).measure_lt_top.ne
      have hexp : 0 ≤ 1 / r.toReal - 1 / q.toReal := by
        rw [sub_nonneg, one_div, one_div]
        exact inv_anti₀ (ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne'
          (lt_of_le_of_lt hrq hq_top.lt_top).ne) (ENNReal.toReal_mono hq_top hrq)
      have hC_fin : (volume (closedBall (0 : E) (R + 1))) ^ (1 / r.toReal - 1 / q.toReal) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg hexp hvolB
      have hq0 := ENNReal.Tendsto.mul_const
        ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun n ↦ (ψ n).toLp q volume) (hg_q.toLp g)).1
          hψ_lim) (Or.inr hC_fin)
      rw [zero_mul] at hq0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hq0 (fun _ ↦ zero_le)
        fun n ↦ ?_
      have hφ_coe : ∀ x, φ n x = χ x • ψ n x :=
        HasCompactSupport.toSchwartzMap_toFun χ.hasCompactSupport.smul_right _
      have hsub_supp : Function.support (⇑(φ n) - g) ⊆ closedBall (0 : E) (R + 1) := fun x hx ↦ by
        by_contra hxB
        have hχ0 : χ x = 0 := χ.zero_of_le_dist <| by
          rw [dist_zero_right]
          exact (not_le.1 (mt mem_closedBall_zero_iff.2 hxB)).le
        have hg0 : g x = 0 := hg_out x fun hxR ↦
          hxB (ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hxR))
        exact hx (by simp [hφ_coe, hχ0, hg0])
      have hpt : ∀ x, ‖(⇑(φ n) - g) x‖ₑ ≤ ‖(⇑(ψ n) - g) x‖ₑ := fun x ↦ by
        have hgx : g x = χ x • g x := by
          by_cases hxR : x ∈ ball (0 : E) R
          · rw [χ.one_of_mem_closedBall (ball_subset_closedBall hxR), one_smul]
          · simp [hg_out x hxR]
        simp only [Pi.sub_apply, hφ_coe]
        conv_lhs => rw [hgx, ← smul_sub]
        rw [eNorm_smul]
        exact mul_le_of_le_one_left zero_le (by
          rw [Real.eNorm_eq_ofReal χ.nonneg]
          exact ENNReal.ofReal_le_one.2 χ.le_one)
      have hm_fg : AEStronglyMeasurable (⇑(φ n) - g) volume :=
        (φ n).continuous.aestronglyMeasurable.sub hg_sm.aestronglyMeasurable
      rw [eLpNorm_congr_ae (((φ n).coeFn_toLp r volume).sub hgr.coeFn_toLp),
        ← eLpNorm_restrict_eq_of_support_subset hm_fg hsub_supp]
      refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hrq hm_fg.restrict).trans ?_
      rw [Measure.restrict_apply_univ,
        eLpNorm_congr_ae (((ψ n).coeFn_toLp q volume).sub hg_q.coeFn_toLp)]
      gcongr
      exact (eLpNorm_mono_eNorm hm_fg.restrict hpt).trans
        (eLpNorm_mono_measure _ Measure.restrict_le_self)
    have hlimₚ := (tendstoInMeasure_of_tendsto_Lp
      (((mihlinMultiplierLpCLM hN hp hp_top hm).continuous.tendsto _).comp
        (hφ_r p (le_max_right 2 p) hgₚ))).congr_left fun n ↦
      coeFn_mihlinMultiplierLpCLM_toLp hN hp hp_top hm (φ n)
    have hlim₂ := tendstoInMeasure_of_tendsto_Lp
      (((Lp.fourierMultiplierCLM F (hm.memLp_top.toLp m)).continuous.tendsto _).comp
        (hφ_r 2 (le_max_left 2 p) hg₂))
    exact tendstoInMeasure_ae_unique hlimₚ hlim₂
  set u : E → F := (Lp.aestronglyMeasurable f₂).mk f₂
  have hu_sm : StronglyMeasurable u := (Lp.aestronglyMeasurable f₂).stronglyMeasurable_mk
  have hu₂ : u =ᵐ[volume] f₂ := (Lp.aestronglyMeasurable f₂).ae_eq_mk.symm
  have huₚ : u =ᵐ[volume] fₚ := hu₂.trans hfp
  set S : ℕ → Set E := fun k ↦ ball (0 : E) (k + 1) ∩ {x | ‖u x‖ ≤ k + 1}
  have hSm : ∀ k, MeasurableSet (S k) := fun k ↦
    measurableSet_ball.inter (hu_sm.norm.measurable measurableSet_Iic)
  have hgk_mem : ∀ (r : ℝ≥0∞) (k : ℕ), MemLp ((S k).indicator u) r volume := fun r k ↦
    (eLpNorm_le_of_ae_bound_of_support_subset (hu_sm.aestronglyMeasurable.indicator (hSm k))
      (fun x hx ↦ by
        by_contra h
        exact hx (indicator_of_notMem (fun hxS : x ∈ S k ↦ h hxS.1) u))
      (.of_forall fun x ↦ by
        by_cases hx : x ∈ S k
        · simpa [hx] using hx.2
        · rw [indicator_of_notMem hx, norm_zero]; positivity)).trans_lt (ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) measure_ball_lt_top.ne)
          ENNReal.ofReal_lt_top)
  have hgk_lim : ∀ (r : ℝ≥0∞) [Fact (1 ≤ r)] (hr_top : r ≠ ⊤) (fr : Lp F r volume),
      u =ᵐ[volume] fr → Tendsto (fun k ↦ (hgk_mem r k).toLp _) atTop (𝓝 fr) := by
    intro r _ hr_top fr hfr
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine (tendsto_eLpNorm_sub_of_ae_tendsto (m := (volume : Measure E)) (q := r) (g := u)
      (C := 1) hr_top
      (.of_forall fun k ↦ hu_sm.aestronglyMeasurable.indicator (hSm k))
      ((Lp.memLp fr).ae_eq hfr.symm)
      (.of_forall fun k ↦ .of_forall fun x ↦ by
        by_cases hx : x ∈ S k <;> simp [hx])
      (.of_forall fun x ↦ ?_)).congr fun k ↦
        eLpNorm_congr_ae ((hgk_mem r k).coeFn_toLp.symm.sub hfr)
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt (max ‖x‖ ‖u x‖)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop k₀] with k hk
    have hkR : (k₀ : ℝ) ≤ k := Nat.cast_le.2 hk
    have hxS : x ∈ S k :=
      ⟨mem_ball_zero_iff.2 (lt_of_le_of_lt (le_max_left ‖x‖ ‖u x‖) (hk₀.trans_le (by linarith))),
        (le_max_right ‖x‖ ‖u x‖).trans (hk₀.le.trans (by linarith))⟩
    exact (indicator_of_mem hxS u).symm
  have hk_eq : ∀ k, (mihlinMultiplierLpCLM hN hp hp_top hm ((hgk_mem p k).toLp _) : E → F)
      =ᵐ[volume] Lp.fourierMultiplierCLM F (hm.memLp_top.toLp m) ((hgk_mem 2 k).toLp _) := fun k ↦
    hbnd (k + 1) (k + 1) (by positivity) (by positivity) _ (hu_sm.indicator (hSm k))
      (fun x hx ↦ indicator_of_notMem (fun h : x ∈ S k ↦ hx h.1) u)
      (fun x ↦ by
        by_cases hx : x ∈ S k
        · simpa [hx] using hx.2
        · rw [indicator_of_notMem hx, norm_zero]; positivity)
      (hgk_mem 2 k) (hgk_mem p k)
  exact tendstoInMeasure_ae_unique
    ((tendstoInMeasure_of_tendsto_Lp (((mihlinMultiplierLpCLM hN hp hp_top hm).continuous.tendsto
      fₚ).comp (hgk_lim p hp_top fₚ huₚ))).congr_left hk_eq)
    (tendstoInMeasure_of_tendsto_Lp
      (((Lp.fourierMultiplierCLM F (hm.memLp_top.toLp m)).continuous.tendsto f₂).comp
        (hgk_lim 2 ENNReal.ofNat_ne_top f₂ hu₂)))

/-- Uniqueness of `mihlinMultiplierLpCLM` from its values on Schwartz functions. -/
theorem eq_mihlinMultiplierLpCLM_of_coeFn_toLp [Nontrivial E] {N : ℕ} (hN : finrank ℝ E < 2 * N)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) {A : ℝ} {m : E → ℂ}
    (hm : IsMihlinSymbol N A m) (T : Lp F p (volume : Measure E) →L[ℂ] Lp F p (volume : Measure E))
    (hT : ∀ φ : 𝓢(E, F), (T (φ.toLp p volume) : E → F) =ᵐ[volume]
      Lp.fourierMultiplierCLM F (hm.memLp_top.toLp m) (φ.toLp 2 volume)) :
    T = mihlinMultiplierLpCLM hN hp hp_top hm :=
  ContinuousLinearMap.ext fun f ↦ congrFun
    ((denseRange_toLpCLM_complex (E := E) (F := F) (p := p) hp_top).equalizer
      T.continuous (mihlinMultiplierLpCLM hN hp hp_top hm).continuous
      (funext fun φ ↦ Lp.ext <| (hT φ).trans
        (coeFn_mihlinMultiplierLpCLM_toLp hN hp hp_top hm φ).symm)) f

/-- **Uniform Hörmander–Mikhlin operator norm bound on `L^p(E; F)`.** -/
theorem exists_norm_mihlinMultiplierLpCLM_le [Nontrivial E] {N : ℕ} (hN : finrank ℝ E < 2 * N)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : ℝ} {m : E → ℂ} (hm : IsMihlinSymbol N A m),
      ‖mihlinMultiplierLpCLM (E := E) (F := F) hN hp hp_top hm‖ ≤ C * A := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_mihlinSchwartzLM_le (E := E) (F := F) hN hp hp_top
  refine ⟨C, hC_pos, fun {A m} hm ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC_pos.le hm.1) fun f ↦ ?_
  rw [mihlinMultiplierLpCLM_def]
  exact LinearMap.norm_extendOfNorm_apply_le (denseRange_toLpCLM_complex hp_top) _
    (fun φ ↦ by
      change ‖mihlinSchwartzLM hN hp hp_top hm φ‖ ≤ C * A * ‖φ.toLp p volume‖
      exact hC hm φ) f

/-- When `m` has temperate growth, `mihlinMultiplierLpCLM` agrees with
`TemperedDistribution.fourierMultiplierCLM F m`. -/
theorem toTemperedDistribution_mihlinMultiplierLpCLM [Nontrivial E] {N : ℕ}
    (hN : finrank ℝ E < 2 * N) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) {A : ℝ}
    {m : E → ℂ} (hm_temp : m.HasTemperateGrowth) (hm : IsMihlinSymbol N A m)
    (f : Lp F p (volume : Measure E)) :
    (mihlinMultiplierLpCLM hN hp hp_top hm f : 𝓢'(E, F)) =
      TemperedDistribution.fourierMultiplierCLM F m (f : 𝓢'(E, F)) := by
  refine congrFun ((denseRange_toLpCLM_complex (E := E) (F := F) (p := p) hp_top).equalizer
    ((Lp.toTemperedDistributionCLM F volume p).continuous.comp
      (mihlinMultiplierLpCLM hN hp hp_top hm).continuous)
    ((TemperedDistribution.fourierMultiplierCLM F m).continuous.comp
      (Lp.toTemperedDistributionCLM F volume p).continuous) (funext fun φ ↦ ?_)) f
  simp only [Function.comp_apply, SchwartzMap.toLpCLM_apply, Lp.toTemperedDistributionCLM_apply]
  have hφ : mihlinMultiplierLpCLM hN hp hp_top hm (φ.toLp p volume) =
      (SchwartzMap.fourierMultiplierCLM F m φ).toLp p volume := Lp.ext <| by
    have h₁ := coeFn_mihlinMultiplierLpCLM_toLp hN hp hp_top hm φ
    rw [SchwartzMap.toLp_fourierMultiplierCLM_eq hm_temp hm.memLp_top φ] at h₁
    exact h₁.trans (((SchwartzMap.fourierMultiplierCLM F m φ).coeFn_toLp 2 volume).trans
      ((SchwartzMap.fourierMultiplierCLM F m φ).coeFn_toLp p volume).symm)
  rw [hφ, Lp.toTemperedDistribution_toLp_eq, Lp.toTemperedDistribution_toLp_eq,
    TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq hm_temp]

end HilbertLp

end MihlinBoundedness

end HarmonicAnalysis

namespace TemperedDistribution

/-- Every Fourier multiplier with symbol of temperate growth commutes with `besselPotential`. -/
theorem besselPotential_fourierMultiplierCLM_comm {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {m : E → ℂ} (hm : m.HasTemperateGrowth) (s : ℝ)
    (u : 𝓢'(E, F)) :
    besselPotential E F s (fourierMultiplierCLM F m u) =
      fourierMultiplierCLM F m (besselPotential E F s u) := by
  simp only [besselPotential]
  rw [fourierMultiplierCLM_fourierMultiplierCLM_apply hm (by fun_prop),
    fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) hm, mul_comm]

end TemperedDistribution

namespace HarmonicAnalysis

open TauCeti

section MihlinBessel

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- **Hörmander–Mikhlin multiplier on `H^{s, p}(E, F)`.** -/
def mihlinMultiplierBesselCLM {N : ℕ} (hN : finrank ℝ E < 2 * N) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) (s : ℝ) {A : ℝ} {m : E → ℂ}
    (hm : IsMihlinSymbol N A m) : H^{s, p}(E, F) →L[ℂ] H^{s, p}(E, F) :=
  (BesselPotentialSpace.toLpₗᵢ E F s p).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    mihlinMultiplierLpCLM hN hp hp_top hm ∘L
      (BesselPotentialSpace.toLpₗᵢ E F s p).toContinuousLinearEquiv.toContinuousLinearMap

theorem mihlinMultiplierBesselCLM_def {N : ℕ} (hN : finrank ℝ E < 2 * N) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) (s : ℝ) {A : ℝ} {m : E → ℂ}
    (hm : IsMihlinSymbol N A m) :
    mihlinMultiplierBesselCLM (E := E) (F := F) hN hp hp_top s hm =
      (BesselPotentialSpace.toLpₗᵢ E F s p).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        mihlinMultiplierLpCLM hN hp hp_top hm ∘L
          (BesselPotentialSpace.toLpₗᵢ E F s p).toContinuousLinearEquiv.toContinuousLinearMap := by
  rfl

@[simp, grind =]
theorem toLp_mihlinMultiplierBesselCLM {N : ℕ} (hN : finrank ℝ E < 2 * N) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) (s : ℝ) {A : ℝ} {m : E → ℂ}
    (hm : IsMihlinSymbol N A m) (u : H^{s, p}(E, F)) :
    (mihlinMultiplierBesselCLM hN hp hp_top s hm u).toLp =
      mihlinMultiplierLpCLM hN hp hp_top hm u.toLp := by
  rw [← BesselPotentialSpace.toLpₗᵢ_apply, mihlinMultiplierBesselCLM_def]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, BesselPotentialSpace.toLpₗᵢ_apply,
    LinearIsometryEquiv.apply_symm_apply]

/-- When `m` has temperate growth, `mihlinMultiplierBesselCLM` agrees on distributions with
`TemperedDistribution.fourierMultiplierCLM F m`. -/
@[simp, grind =]
theorem toDistr_mihlinMultiplierBesselCLM {N : ℕ} (hN : finrank ℝ E < 2 * N) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (s : ℝ) {A : ℝ} {m : E → ℂ}
    (hm_temp : m.HasTemperateGrowth) (hm : IsMihlinSymbol N A m) (u : H^{s, p}(E, F)) :
    (mihlinMultiplierBesselCLM hN hp hp_top s hm u).toDistr =
      TemperedDistribution.fourierMultiplierCLM F m u.toDistr := by
  rw [mihlinMultiplierBesselCLM_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    BesselPotentialSpace.toLpₗᵢ_apply, BesselPotentialSpace.toLpₗᵢ_symm_apply,
    toTemperedDistribution_mihlinMultiplierLpCLM hN hp hp_top hm_temp hm,
    ← u.bessel_toDistr_eq_toLp]
  rw [TemperedDistribution.besselPotential_fourierMultiplierCLM_comm hm_temp (-s),
    TemperedDistribution.besselPotential_besselPotential_apply, add_neg_cancel,
    TemperedDistribution.besselPotential_zero, ContinuousLinearMap.id_apply]

/-- **Uniform Hörmander–Mikhlin operator norm bound on `H^{s, p}(E, F)`.** -/
theorem exists_norm_mihlinMultiplierBesselCLM_le {N : ℕ} (hN : finrank ℝ E < 2 * N) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℝ) {A : ℝ} {m : E → ℂ} (hm : IsMihlinSymbol N A m),
      ‖mihlinMultiplierBesselCLM (E := E) (F := F) hN hp hp_top s hm‖ ≤ C * A := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_mihlinMultiplierLpCLM_le (E := E) (F := F) hN hp hp_top
  refine ⟨C, hC_pos, fun s {A m} hm ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC_pos.le hm.1) fun u ↦ ?_
  rw [← BesselPotentialSpace.norm_toLp_eq, toLp_mihlinMultiplierBesselCLM,
    ← BesselPotentialSpace.norm_toLp_eq u]
  exact ((mihlinMultiplierLpCLM hN hp hp_top hm).le_opNorm u.toLp).trans
    (mul_le_mul_of_nonneg_right (hC hm) (norm_nonneg _))

end MihlinBessel

end HarmonicAnalysis
