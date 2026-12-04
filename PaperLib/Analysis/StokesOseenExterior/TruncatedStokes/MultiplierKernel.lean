module

public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.DomainBridge
public import PaperLib.Analysis.StokesOseenExterior.SpatialOperators
public import TauCeti.Analysis.Fourier.MihlinHormander

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.Calculus.IteratedFDeriv.Homogeneous
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Mihlin–Hörmander $L^q$ Multipliers, Hardy–Hilbert Schur Test, and Uniform Stokes Symbols

Harmonic-analytic infrastructure for the truncated exterior Stokes resolvent:
1. Bounded $\mathbb{C}$-linear $L^p$ Mihlin–Hörmander CLM extension (`mihlinMultiplierCLM`) with
   uniform norm bound, uniqueness, composition, linearity, and Schwartz duality.
2. Scalar and Banach-valued 1D Hardy–Hilbert Schur test on $(0, \infty)$ for $(x + y)^{-1}$.
3. Uniform-in-$\lambda$ ($\mathrm{Re}\,\lambda > 0$) 3D and 2D order-$2$ Mihlin bounds for Stokes
   resolvent/Riesz/exponential/difference-quotient symbols (`stokesMu`, `stokesDiffQuot`).
-/
public section
noncomputable section
namespace TauCeti.PDE
open _root_.MeasureTheory Metric Set Filter TopologicalSpace ContinuousLinearMap
open scoped ContDiff ENNReal NNReal Topology InnerProductSpace SchwartzMap FourierTransform

/-! ### Section 1: Mihlin–Hörmander $L^p$ CLM Extension -/

section MihlinExtension

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Any symbol smooth and bounded away from the origin belongs to $L^\infty(V; \mathbb{C})$. -/
theorem memLp_top_of_contDiffOn_compl_zero [Nontrivial V] {m : V → ℂ}
    (hm : ContDiffOn ℝ ∞ m {0}ᶜ) {A : ℝ} (hm0 : ∀ ξ ≠ 0, ‖m ξ‖ ≤ A) :
    MemLp m (∞ : ℝ≥0∞) (volume : Measure V) := by
  have hmeas : AEStronglyMeasurable m (volume : Measure V) := by
    rw [← Measure.restrict_eq_self_of_ae_mem (s := ({0}ᶜ : Set V))
      (Measure.ae_ne (volume : Measure V) 0)]
    exact hm.continuousOn.aestronglyMeasurable isOpen_compl_singleton.measurableSet
  exact memLp_top_of_bound hmeas A ((Measure.ae_ne (volume : Measure V) 0).mono fun ξ hξ ↦ hm0 ξ hξ)

private theorem schwartz_toLp_eq_memLp_toLp {p : ℝ≥0∞} (φ : 𝓢(V, F)) :
    φ.toLp p (volume : Measure V) = ((φ.memLp p volume).ae_eq (φ.coeFn_toLp 2 volume).symm).toLp
      (φ.toLp 2 (volume : Measure V)) := Lp.ext <| by
  filter_upwards [φ.coeFn_toLp p volume, ((φ.memLp p volume).ae_eq
    (φ.coeFn_toLp 2 volume).symm).coeFn_toLp, φ.coeFn_toLp 2 volume] with _ h1 h2 h3
  rw [h1, h2, h3]

variable [CompleteSpace F]

private def complexStrongTypeExtension {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ (∞ : ℝ≥0∞))
    (T : Lp F 2 (volume : Measure V) →L[ℂ] Lp F 2 (volume : Measure V)) (C : ℝ≥0)
    (hT : ∀ f : Lp F 2 (volume : Measure V), MemLp f p volume →
      eLpNorm (T f) p volume ≤ C * eLpNorm f p volume) :
    Lp F p (volume : Measure V) →L[ℂ] Lp F p (volume : Measure V) := by
  let S := strongTypeExtension (T.restrictScalars ℝ) C hT hp_top
  refine ⟨⟨⟨S, S.map_add⟩, fun c g ↦ congrFun ((denseRange_subtype_val.2 (dense_lpTwoSubmodule
    (E := F) (μ := (volume : Measure V)) hp_top)).equalizer
    (S.continuous.comp (continuous_const_smul c)) ((continuous_const_smul c).comp S.continuous)
    (funext fun ⟨f, hf2⟩ ↦ ?_)) g⟩, S.cont⟩
  change S (c • f) = c • S f
  have hcf2 : c • f ∈ lpTwoSubmodule (E := F) (p := p) (μ := (volume : Measure V)) :=
    (mem_lpTwoSubmodule _).mpr
      ((((mem_lpTwoSubmodule _).mp hf2).const_smul c).ae_eq (Lp.coeFn_smul c f).symm)
  have hl2 : lpTwoSubmodule.toL2 (⟨c • f, hcf2⟩ :
      lpTwoSubmodule (E := F) (p := p) (μ := (volume : Measure V))) =
      c • lpTwoSubmodule.toL2 ⟨f, hf2⟩ := Lp.ext <| by
    filter_upwards [lpTwoSubmodule.toL2_ae ⟨c • f, hcf2⟩, Lp.coeFn_smul c f,
      Lp.coeFn_smul c (lpTwoSubmodule.toL2 ⟨f, hf2⟩), lpTwoSubmodule.toL2_ae ⟨f, hf2⟩]
      with _ h1 h2 h3 h4; rw [h1, h2, Pi.smul_apply, h3, Pi.smul_apply, h4]
  have hTm : (T.restrictScalars ℝ) (lpTwoSubmodule.toL2 ⟨c • f, hcf2⟩) =
      c • T (lpTwoSubmodule.toL2 ⟨f, hf2⟩) := by
    change T (lpTwoSubmodule.toL2 ⟨c • f, hcf2⟩) = _; rw [hl2, map_smul]
  apply Lp.ext
  filter_upwards [(strongTypeExtension_apply (T.restrictScalars ℝ) C hT hp_top ⟨c • f, hcf2⟩) ▸
      (strongTypeOnIntersection_ae (T.restrictScalars ℝ) C hT ⟨c • f, hcf2⟩),
    Lp.coeFn_smul c (S f),
    (strongTypeExtension_apply (T.restrictScalars ℝ) C hT hp_top ⟨f, hf2⟩) ▸
      (strongTypeOnIntersection_ae (T.restrictScalars ℝ) C hT ⟨f, hf2⟩),
    Lp.coeFn_smul c (T (lpTwoSubmodule.toL2 ⟨f, hf2⟩))] with _ h1 h2 h3 h4
  rw [hTm] at h1; rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply]; rfl

/-- Uniqueness of a bounded $L^p$ operator agreeing almost everywhere with `Lp.fourierMultiplierCLM`
on Schwartz functions. -/
theorem lpMultiplierCLM_eq_of_schwartz_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ (∞ : ℝ≥0∞))
    (m' : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure V))
    {T₁ T₂ : Lp F p (volume : Measure V) →L[ℂ] Lp F p (volume : Measure V)}
    (h₁ : ∀ φ : 𝓢(V, F),
      T₁ (φ.toLp p volume) =ᵐ[volume] Lp.fourierMultiplierCLM F m' (φ.toLp 2 volume))
    (h₂ : ∀ φ : 𝓢(V, F),
      T₂ (φ.toLp p volume) =ᵐ[volume] Lp.fourierMultiplierCLM F m' (φ.toLp 2 volume)) :
    T₁ = T₂ := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℂ F p (volume : Measure V)) :=
    SchwartzMap.denseRange_toLpCLM hp_top
  exact DFunLike.coe_injective (hd.equalizer T₁.continuous T₂.continuous
    (funext fun φ ↦ Lp.ext ((h₁ φ).trans (h₂ φ).symm)))

section MihlinCLM
variable [Nontrivial V] {N : ℕ} (hN : Module.finrank ℝ V < 2 * N) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) {m : V → ℂ} (hm : ContDiffOn ℝ ∞ m {0}ᶜ) {A : ℝ≥0}
  (hmA : ∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k)
  (m' : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure V)) (hm' : m' =ᵐ[volume] m)

/-- Bounded $\mathbb{C}$-linear $L^p$ Fourier multiplier for an order-$N$ Mihlin symbol. -/
def mihlinMultiplierCLM : Lp F p (volume : Measure V) →L[ℂ] Lp F p (volume : Measure V) :=
  let hC := TauCeti.exists_eLpNorm_fourierMultiplierCLM_le_of_norm_iteratedFDeriv_le
    (V := V) (F := F) hN hp hp_top
  complexStrongTypeExtension hp_top (Lp.fourierMultiplierCLM F m') (hC.choose * A)
    (fun f _ ↦ by simpa only [ENNReal.coe_mul] using hC.choose_spec hm hmA m' hm' f)

/-- `mihlinMultiplierCLM` agrees a.e. with `Lp.fourierMultiplierCLM` on $L^2 \cap L^p$. -/
theorem mihlinMultiplierCLM_apply_of_memLp (f : Lp F 2 (volume : Measure V))
    (hf : MemLp f p volume) :
    mihlinMultiplierCLM (F := F) hN hp hp_top hm hmA m' hm' (hf.toLp f) =ᵐ[volume]
      Lp.fourierMultiplierCLM F m' f := strongTypeExtension_apply_of_memLp _ _ _ hp_top f hf

/-- `mihlinMultiplierCLM` agrees a.e. with `Lp.fourierMultiplierCLM` on $\mathcal{S}(V, F)$. -/
theorem mihlinMultiplierCLM_apply_schwartz (φ : 𝓢(V, F)) :
    mihlinMultiplierCLM (F := F) hN hp hp_top hm hmA m' hm' (φ.toLp p volume) =ᵐ[volume]
      Lp.fourierMultiplierCLM F m' (φ.toLp 2 volume) := by
  rw [schwartz_toLp_eq_memLp_toLp]
  exact mihlinMultiplierCLM_apply_of_memLp hN hp hp_top hm hmA m' hm' _ _
end MihlinCLM

/-- **Uniform Mihlin–Hörmander $L^p$ CLM bound** ($2N > \dim V$, $1 < p < \infty$). -/
theorem exists_mihlinMultiplierCLM_norm_le [Nontrivial V] {N : ℕ}
    (hN : Module.finrank ℝ V < 2 * N) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, ∀ {m : V → ℂ}, ContDiffOn ℝ ∞ m {0}ᶜ → ∀ {A : ℝ≥0},
      (∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k) →
      ∀ (m' : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure V)), m' =ᵐ[volume] m →
      ∃! T : Lp F p (volume : Measure V) →L[ℂ] Lp F p (volume : Measure V), ‖T‖ ≤ C * A ∧
        (∀ (f : Lp F 2 (volume : Measure V)) (hf : MemLp f p volume),
          T (hf.toLp f) =ᵐ[volume] Lp.fourierMultiplierCLM F m' f) ∧
        (∀ φ : 𝓢(V, F),
          T (φ.toLp p volume) =ᵐ[volume] Lp.fourierMultiplierCLM F m' (φ.toLp 2 volume)) := by
  let hC := TauCeti.exists_eLpNorm_fourierMultiplierCLM_le_of_norm_iteratedFDeriv_le
    (V := V) (F := F) hN hp hp_top
  refine ⟨hC.choose, fun {m} hm {A} hmA m' hm' ↦
    ⟨mihlinMultiplierCLM hN hp hp_top hm hmA m' hm', ⟨?_,
      mihlinMultiplierCLM_apply_of_memLp hN hp hp_top hm hmA m' hm',
      mihlinMultiplierCLM_apply_schwartz hN hp hp_top hm hmA m' hm'⟩,
      fun T' hT' ↦ lpMultiplierCLM_eq_of_schwartz_ae hp_top m' hT'.2.2
        (mihlinMultiplierCLM_apply_schwartz hN hp hp_top hm hmA m' hm')⟩⟩
  refine opNorm_le_bound _ (by positivity) fun g ↦ (le_opNorm (strongTypeExtension
    ((Lp.fourierMultiplierCLM F m').restrictScalars ℝ) (hC.choose * A) _ hp_top) g).trans ?_
  simpa only [NNReal.coe_mul] using mul_le_mul_of_nonneg_right (norm_strongTypeExtension_le
    ((Lp.fourierMultiplierCLM F m').restrictScalars ℝ) (hC.choose * A) _ hp_top) (norm_nonneg g)

/-- Composition law for $L^p$ Fourier multipliers: $T_{m_1} \circ T_{m_2} = T_{m_1 m_2}$. -/
theorem lpMultiplierCLM_comp_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ (∞ : ℝ≥0∞))
    (m₁' m₂' : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure V))
    {T₁ T₂ T₁₂ : Lp F p (volume : Measure V) →L[ℂ] Lp F p (volume : Measure V)}
    (h₁ : ∀ (f : Lp F 2 (volume : Measure V)) (hf : MemLp f p volume),
      T₁ (hf.toLp f) =ᵐ[volume] Lp.fourierMultiplierCLM F m₁' f)
    (h₂ : ∀ φ : 𝓢(V, F),
      T₂ (φ.toLp p volume) =ᵐ[volume] Lp.fourierMultiplierCLM F m₂' (φ.toLp 2 volume))
    (h₁₂ : ∀ φ : 𝓢(V, F), T₁₂ (φ.toLp p volume) =ᵐ[volume]
      Lp.fourierMultiplierCLM F (m₁' • m₂' : Lp ℂ (∞ : ℝ≥0∞) volume) (φ.toLp 2 volume)) :
    T₁ ∘L T₂ = T₁₂ :=
  lpMultiplierCLM_eq_of_schwartz_ae hp_top (m₁' • m₂' : Lp ℂ (∞ : ℝ≥0∞) volume) (fun φ ↦ by
    set g := Lp.fourierMultiplierCLM F m₂' (φ.toLp 2 volume)
    have hg : MemLp g p volume := (Lp.memLp (T₂ (φ.toLp p volume))).ae_eq (h₂ φ)
    rw [comp_apply, show T₂ (φ.toLp p volume) = hg.toLp g from
      Lp.ext ((h₂ φ).trans hg.coeFn_toLp.symm)]
    exact (h₁ g hg).trans (by rw [Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply])) h₁₂

/-- Additivity of $L^p$ Fourier multipliers in the symbol. -/
theorem lpMultiplierCLM_add_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ (∞ : ℝ≥0∞))
    (m₁' m₂' : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure V))
    {T₁ T₂ T₁₂ : Lp F p (volume : Measure V) →L[ℂ] Lp F p (volume : Measure V)}
    (h₁ : ∀ φ : 𝓢(V, F),
      T₁ (φ.toLp p volume) =ᵐ[volume] Lp.fourierMultiplierCLM F m₁' (φ.toLp 2 volume))
    (h₂ : ∀ φ : 𝓢(V, F),
      T₂ (φ.toLp p volume) =ᵐ[volume] Lp.fourierMultiplierCLM F m₂' (φ.toLp 2 volume))
    (h₁₂ : ∀ φ : 𝓢(V, F),
      T₁₂ (φ.toLp p volume) =ᵐ[volume] Lp.fourierMultiplierCLM F (m₁' + m₂') (φ.toLp 2 volume)) :
    T₁ + T₂ = T₁₂ :=
  lpMultiplierCLM_eq_of_schwartz_ae hp_top (m₁' + m₂') (fun φ ↦ by
    rw [add_apply, Lp.fourierMultiplierCLM_add, add_apply]
    filter_upwards [Lp.coeFn_add (T₁ (φ.toLp p volume)) (T₂ (φ.toLp p volume)), h₁ φ, h₂ φ,
      Lp.coeFn_add (Lp.fourierMultiplierCLM F m₁' (φ.toLp 2 volume))
        (Lp.fourierMultiplierCLM F m₂' (φ.toLp 2 volume))] with _ h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, h3, h4, Pi.add_apply]) h₁₂

/-- Scalar homogeneity of $L^p$ Fourier multipliers in the symbol. -/
theorem lpMultiplierCLM_smul_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ (∞ : ℝ≥0∞))
    (c : ℂ) (m' : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure V))
    {T T_c : Lp F p (volume : Measure V) →L[ℂ] Lp F p (volume : Measure V)}
    (hT : ∀ φ : 𝓢(V, F),
      T (φ.toLp p volume) =ᵐ[volume] Lp.fourierMultiplierCLM F m' (φ.toLp 2 volume))
    (hTc : ∀ φ : 𝓢(V, F),
      T_c (φ.toLp p volume) =ᵐ[volume] Lp.fourierMultiplierCLM F (c • m') (φ.toLp 2 volume)) :
    c • T = T_c :=
  lpMultiplierCLM_eq_of_schwartz_ae hp_top (c • m') (fun φ ↦ by
    rw [smul_apply, Lp.fourierMultiplierCLM_smul, smul_apply]
    filter_upwards [Lp.coeFn_smul c (T (φ.toLp p volume)), hT φ,
      Lp.coeFn_smul c (Lp.fourierMultiplierCLM F m' (φ.toLp 2 volume))] with _ h1 h2 h3
    rw [h1, Pi.smul_apply, h2, h3, Pi.smul_apply]) hTc

/-- A constant symbol $c$ induces scalar multiplication $c \cdot \mathrm{id}$ on $L^p$. -/
theorem lpMultiplierCLM_const_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ (∞ : ℝ≥0∞))
    (c : ℂ) (m' : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure V)) (hm' : m' =ᵐ[volume] fun _ ↦ c)
    {T : Lp F p (volume : Measure V) →L[ℂ] Lp F p (volume : Measure V)}
    (hT : ∀ φ : 𝓢(V, F),
      T (φ.toLp p volume) =ᵐ[volume] Lp.fourierMultiplierCLM F m' (φ.toLp 2 volume)) :
    T = c • ContinuousLinearMap.id ℂ (Lp F p (volume : Measure V)) :=
  lpMultiplierCLM_eq_of_schwartz_ae hp_top m' hT fun φ ↦ by
    rw [smul_apply, id_apply, Lp.fourierMultiplierCLM_of_ae_eq_const hm', smul_apply, id_apply]
    filter_upwards [Lp.coeFn_smul c (φ.toLp p volume), φ.coeFn_toLp p volume,
      Lp.coeFn_smul c (φ.toLp 2 volume), φ.coeFn_toLp 2 volume] with _ h1 h2 h3 h4
    rw [h1, Pi.smul_apply, h2, h3, Pi.smul_apply, h4]

/-- Sesquilinear duality identity on Schwartz functions for an $L^p$ Fourier multiplier and its
conjugate-symbol partner on $L^{p'}$. -/
theorem integral_inner_lpMultiplierCLM_schwartz {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')]
    (m' : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure V))
    {T : Lp F p (volume : Measure V) →L[ℂ] Lp F p (volume : Measure V)}
    {T_conj : Lp F p' (volume : Measure V) →L[ℂ] Lp F p' (volume : Measure V)}
    (hT : ∀ φ : 𝓢(V, F),
      T (φ.toLp p volume) =ᵐ[volume] Lp.fourierMultiplierCLM F m' (φ.toLp 2 volume))
    (hTconj : ∀ ψ : 𝓢(V, F),
      T_conj (ψ.toLp p' volume) =ᵐ[volume] Lp.fourierMultiplierCLM F (star m') (ψ.toLp 2 volume))
    (φ ψ : 𝓢(V, F)) :
    ∫ x, ⟪T (φ.toLp p volume) x, ψ x⟫_ℂ = ∫ x, ⟪φ x, T_conj (ψ.toLp p' volume) x⟫_ℂ := by
  calc ∫ x, ⟪T (φ.toLp p volume) x, ψ x⟫_ℂ
      = ⟪Lp.fourierMultiplierCLM F m' (φ.toLp 2 volume), ψ.toLp 2 volume⟫_ℂ := by
        rw [L2.inner_def]; exact integral_congr_ae <| by
          filter_upwards [hT φ, ψ.coeFn_toLp 2 volume] with _ h1 h2; rw [h1, h2]
    _ = ⟪φ.toLp 2 volume, Lp.fourierMultiplierCLM F (star m') (ψ.toLp 2 volume)⟫_ℂ := by
        rw [← Lp.adjoint_fourierMultiplierCLM, adjoint_inner_right]
    _ = _ := by
        rw [L2.inner_def]; exact integral_congr_ae <| by
          filter_upwards [φ.coeFn_toLp 2 volume, hTconj ψ] with _ h1 h2; rw [h1, h2]

end MihlinExtension

/-! ### Section 2: 1D Hardy–Hilbert Schur Test on $(0, \infty)$ and Bochner Bound -/

section HardySchurTest

/-- Integrability of $t^{-\alpha} / (1 + t)$ on $(0, \infty)$ for $0 < \alpha < 1$. -/
theorem integrableOn_rpow_neg_div_one_add_Ioi {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-α) / (1 + t)) (Ioi 0) volume := by
  rw [(Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (-α) / (1 + t)) (Ioi 0) :=
    (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (ne_of_gt ht)).div
      (continuousOn_const.add continuousOn_id) fun _ ht ↦ by linarith [mem_Ioi.mp ht]
  refine IntegrableOn.union
    ((intervalIntegral.intervalIntegrable_rpow' (r := -α) (a := (0 : ℝ)) (b := 1)
      (by linarith)).1.mono' ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable
      measurableSet_Ioc) ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ by
        rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg ht.1.le _) (by linarith [ht.1]))]
        exact div_le_self (Real.rpow_nonneg ht.1.le _) (by linarith [ht.1])))
    ((integrableOn_Ioi_rpow_of_lt (a := -α - 1) (by linarith) zero_lt_one).mono'
      ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
        have ht0 : 0 < t := zero_lt_one.trans ht
        rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg ht0.le _) (by linarith)),
          show t ^ (-α - 1) = t ^ (-α) / t by rw [Real.rpow_sub ht0, Real.rpow_one]]
        exact div_le_div_of_nonneg_left (Real.rpow_nonneg ht0.le _) ht0 (by linarith)))

/-- Elementary scalar bound $\int_0^\infty t^{-\alpha} / (1 + t)\,dt \le (1-\alpha)^{-1} +
\alpha^{-1}$ for $0 < \alpha < 1$. -/
theorem setIntegral_rpow_neg_div_one_add_Ioi_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∫ t in Ioi (0 : ℝ), t ^ (-α) / (1 + t) ≤ 1 / (1 - α) + 1 / α := by
  have hint := integrableOn_rpow_neg_div_one_add_Ioi hα0 hα1
  rw [(Ioc_union_Ioi_eq_Ioi zero_le_one).symm, setIntegral_union Ioc_disjoint_Ioi_same
    measurableSet_Ioi (hint.mono_set Ioc_subset_Ioi_self)
    (hint.mono_set (Ioi_subset_Ioi zero_le_one))]
  refine add_le_add ?_ ?_
  · rw [show (1 / (1 - α) : ℝ) = ∫ t in Ioc (0 : ℝ) 1, t ^ (-α) by
      rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith)),
        Real.one_rpow, Real.zero_rpow (by linarith : -α + 1 ≠ 0)]; ring]
    exact setIntegral_mono_on (hint.mono_set Ioc_subset_Ioi_self)
      (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1) (by linarith)).1
      measurableSet_Ioc fun t ht ↦ div_le_self (Real.rpow_nonneg ht.1.le _) (by linarith [ht.1])
  · rw [show (1 / α : ℝ) = ∫ t in Ioi (1 : ℝ), t ^ (-α - 1) by
      rw [integral_Ioi_rpow_of_lt (by linarith : -α - 1 < -1) zero_lt_one, Real.one_rpow]
      field_simp [hα0.ne']; ring]
    exact setIntegral_mono_on (hint.mono_set (Ioi_subset_Ioi zero_le_one))
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one) measurableSet_Ioi fun t ht ↦ by
        have ht0 : 0 < t := zero_lt_one.trans ht
        rw [show t ^ (-α - 1) = t ^ (-α) / t by rw [Real.rpow_sub ht0, Real.rpow_one]]
        exact div_le_div_of_nonneg_left (Real.rpow_nonneg ht0.le _) ht0 (by linarith)

private lemma setLIntegral_comp_mul_left_Ioi {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ y in Ioi (0 : ℝ), f y = ENNReal.ofReal a * ∫⁻ t in Ioi (0 : ℝ), f (a * t) := by
  have hind : (fun t : ℝ ↦ (Ioi (0 : ℝ)).indicator f (a * t)) =
      (Ioi (0 : ℝ)).indicator (fun t ↦ f (a * t)) := funext fun t ↦ by
    by_cases ht : 0 < t
    · simp [ht, mul_pos ha ht]
    · simp [ht, show ¬ (0 < a * t) from fun h ↦ ht (pos_of_mul_pos_right h ha.le)]
  have hmap : ∫⁻ t in Ioi (0 : ℝ), f (a * t) = ENNReal.ofReal a⁻¹ * ∫⁻ y in Ioi (0 : ℝ), f y := by
    rw [← lintegral_indicator measurableSet_Ioi, ← hind,
      ← lintegral_map (hf.indicator measurableSet_Ioi) (measurable_const_mul a),
      Real.map_volume_mul_left ha.ne', abs_of_pos (inv_pos.mpr ha), lintegral_smul_measure,
      smul_eq_mul, lintegral_indicator measurableSet_Ioi]
  rw [hmap, ← mul_assoc, ← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne', ENNReal.ofReal_one,
    one_mul]
private lemma setLIntegral_hardy_weight_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (∀ x > 0, ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal ((y / x) ^ (-α) / (x + y)) ≤
      ENNReal.ofReal (1 / (1 - α) + 1 / α)) ∧
    (∀ y > 0, ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((y / x) ^ α / (x + y)) ≤
      ENNReal.ofReal (1 / (1 - α) + 1 / α)) := by
  have hbase : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-α) / (1 + t)) ≤
      ENNReal.ofReal (1 / (1 - α) + 1 / α) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_rpow_neg_div_one_add_Ioi hα0 hα1)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
        div_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (by linarith [mem_Ioi.mp ht]))]
    exact ENNReal.ofReal_le_ofReal (setIntegral_rpow_neg_div_one_add_Ioi_le hα0 hα1)
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · rw [setLIntegral_comp_mul_left_Ioi hx (by fun_prop),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [← ENNReal.ofReal_mul hx.le, mul_div_cancel_left₀ t hx.ne']; congr 1
      field_simp [hx.ne', (show (0 : ℝ) < 1 + t by linarith [mem_Ioi.mp ht]).ne']).trans_le hbase
  · rw [setLIntegral_comp_mul_left_Ioi hy (by fun_prop),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
      have hs0 : 0 < s := mem_Ioi.mp hs
      rw [← ENNReal.ofReal_mul hy.le, div_mul_cancel_left₀ hy.ne' s, Real.inv_rpow hs0.le,
        ← Real.rpow_neg hs0.le]; congr 1
      field_simp [hy.ne', (show (0 : ℝ) < 1 + s by linarith).ne']; ring).trans_le hbase
private lemma lintegral_hardyKernel_rpow_le {q : ℝ} (hq : 1 < q) {f : ℝ → ℝ}
    (hf : Measurable f) (hf0 : ∀ y, 0 ≤ f y) :
    ∫⁻ x in Ioi (0 : ℝ), (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (f y / (x + y))) ^ q ≤
      ENNReal.ofReal (q ^ 2 / (q - 1)) ^ q * ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (f y) ^ q := by
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Ioi 0)
  have hq0 : 0 < q := zero_lt_one.trans hq; have hqm1 : 0 < q - 1 := sub_pos.mpr hq
  let p : ℝ := q / (q - 1); let C : ℝ := q ^ 2 / (q - 1); let θ : ℝ := (q - 1) / q ^ 2
  have hpq : q.HolderConjugate p := Real.holderConjugate_iff.mpr ⟨hq, by
    dsimp only [p]; field_simp [hq0.ne', hqm1.ne']; ring⟩
  have hp0 : 0 < p := hpq.symm.pos
  have hBC1 : 1 / (1 - 1 / q) + 1 / (1 / q) = C := by
    dsimp only [C]; field_simp [hq0.ne', hqm1.ne']; ring
  have hBC2 : 1 / (1 - (q - 1) / q) + 1 / ((q - 1) / q) = C := by
    dsimp only [C]; field_simp [hq0.ne', hqm1.ne']; ring
  have hpoint : ∀ x ∈ Ioi (0 : ℝ), (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (f y / (x + y))) ^ q ≤
      ENNReal.ofReal C ^ (q / p) * ∫⁻ y in Ioi (0 : ℝ),
        ENNReal.ofReal (f y) ^ q * ENNReal.ofReal ((y / x) ^ ((q - 1) / q) / (x + y)) := by
    intro x hx; have hx0 : 0 < x := mem_Ioi.mp hx
    let F : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (f y * (y / x) ^ θ / (x + y) ^ (1 / q))
    let G : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal ((y / x) ^ (-θ) / (x + y) ^ (1 / p))
    have hFG : ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (f y / (x + y)) =
        ∫⁻ y in Ioi (0 : ℝ), F y * G y := setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
      have hy0 : 0 < y := mem_Ioi.mp hy; have hxy := add_pos hx0 hy0
      have hyx := div_pos hy0 hx0; have hfy := hf0 y
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
      have hsum : 1 / q + 1 / p = 1 := by simp only [one_div]; exact hpq.inv_add_inv_eq_one
      rw [div_mul_div_comm, ← Real.rpow_add hxy, hsum, Real.rpow_one, mul_assoc,
        ← Real.rpow_add hyx, add_neg_cancel, Real.rpow_zero, mul_one]
    have hFpow : ∫⁻ y in Ioi (0 : ℝ), F y ^ q = ∫⁻ y in Ioi (0 : ℝ),
        ENNReal.ofReal (f y) ^ q * ENNReal.ofReal ((y / x) ^ ((q - 1) / q) / (x + y)) :=
      setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
        have hy0 : 0 < y := mem_Ioi.mp hy; have hxy := add_pos hx0 hy0
        have hyx := div_nonneg hy0.le hx0.le; have hfy := hf0 y; dsimp only [F]
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le,
          ENNReal.ofReal_rpow_of_nonneg hfy hq0.le, ← ENNReal.ofReal_mul (by positivity)]; congr 1
        rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow hfy (by positivity),
          ← Real.rpow_mul hyx, ← Real.rpow_mul hxy.le, one_div_mul_cancel hq0.ne', Real.rpow_one,
          mul_div_assoc]; congr 2; dsimp only [θ]; field_simp [hq0.ne']
    have hGpow : ∫⁻ y in Ioi (0 : ℝ), G y ^ p ≤ ENNReal.ofReal C := by
      rw [setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ show G y ^ p =
          ENNReal.ofReal ((y / x) ^ (-(1 / q)) / (x + y)) by
        have hy0 : 0 < y := mem_Ioi.mp hy; have hxy := add_pos hx0 hy0
        have hyx := div_nonneg hy0.le hx0.le; dsimp only [G]
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le, Real.div_rpow (by positivity)
          (by positivity), ← Real.rpow_mul hyx, ← Real.rpow_mul hxy.le,
          one_div_mul_cancel hp0.ne', Real.rpow_one]
        congr 2; dsimp only [θ, p]; field_simp [hq0.ne', hqm1.ne'], ← hBC1]
      exact (setLIntegral_hardy_weight_le (div_pos zero_lt_one hq0)
        ((div_lt_one hq0).mpr hq)).1 x hx0
    rw [hFG]
    calc _ ≤ ((∫⁻ y in Ioi (0 : ℝ), F y ^ q) ^ (1 / q) *
            (∫⁻ y in Ioi (0 : ℝ), G y ^ p) ^ (1 / p)) ^ q := ENNReal.rpow_le_rpow
          (ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq (by fun_prop) (by fun_prop)) hq0.le
      _ = (∫⁻ y in Ioi (0 : ℝ), F y ^ q) * (∫⁻ y in Ioi (0 : ℝ), G y ^ p) ^ (q / p) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            one_div_mul_cancel hq0.ne', ENNReal.rpow_one, one_div_mul_eq_div]
      _ ≤ (∫⁻ y in Ioi (0 : ℝ), F y ^ q) * ENNReal.ofReal C ^ (q / p) := by gcongr
      _ = _ := by rw [mul_comm, hFpow]
  have hton : AEMeasurable (Function.uncurry fun x y : ℝ ↦
      ENNReal.ofReal (f y) ^ q * ENNReal.ofReal ((y / x) ^ ((q - 1) / q) / (x + y))) (μ.prod μ) :=
    (show Measurable fun z : ℝ × ℝ ↦ ENNReal.ofReal (f z.2) ^ q *
      ENNReal.ofReal ((z.2 / z.1) ^ ((q - 1) / q) / (z.1 + z.2)) by fun_prop).aemeasurable
  calc _ ≤ ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal C ^ (q / p) * ∫⁻ y in Ioi (0 : ℝ),
          ENNReal.ofReal (f y) ^ q * ENNReal.ofReal ((y / x) ^ ((q - 1) / q) / (x + y)) :=
        setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall hpoint)
    _ = ENNReal.ofReal C ^ (q / p) * ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (f y) ^ q *
          ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((y / x) ^ ((q - 1) / q) / (x + y)) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by positivity)
          ENNReal.ofReal_ne_top), lintegral_lintegral_swap hton]
        exact congrArg (ENNReal.ofReal C ^ (q / p) * ·) (lintegral_congr fun _ ↦
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top))
    _ ≤ ENNReal.ofReal C ^ (q / p) *
          ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (f y) ^ q * ENNReal.ofReal C :=
        mul_le_mul_of_nonneg_left (setLIntegral_mono_ae' measurableSet_Ioi
          (Eventually.of_forall fun y hy ↦ mul_le_mul_of_nonneg_left (hBC2 ▸
            (setLIntegral_hardy_weight_le (div_pos hqm1 hq0) ((div_lt_one hq0).mpr (by linarith))).2
            y (mem_Ioi.mp hy)) zero_le)) zero_le
    _ = _ := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          mul_comm (ENNReal.ofReal C ^ (q / p)), mul_assoc, mul_comm]
        congr 1; conv_lhs => rhs; rw [← ENNReal.rpow_one (ENNReal.ofReal C)]
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) zero_le_one]; congr 1
        dsimp only [p]; field_simp [hq0.ne', hqm1.ne']; ring

/-- **Scalar 1D Hardy–Hilbert Schur test** on $(0, \infty)$ ($1 < q$). -/
theorem hardyKernel_scalar_memLp_and_lpNorm_le {q : ℝ} (hq : 1 < q) {g : ℝ → ℝ}
    (hg : MemLp g (ENNReal.ofReal q) (volume.restrict (Ioi 0))) :
    (∀ᵐ x ∂volume.restrict (Ioi 0), IntegrableOn (fun y ↦ |g y| / (x + y)) (Ioi 0) volume) ∧
    MemLp (fun x ↦ ∫ y in Ioi (0 : ℝ), |g y| / (x + y))
      (ENNReal.ofReal q) (volume.restrict (Ioi 0)) ∧
    lpNorm (fun x ↦ ∫ y in Ioi (0 : ℝ), |g y| / (x + y))
      (ENNReal.ofReal q) (volume.restrict (Ioi 0)) ≤
      (q ^ 2 / (q - 1)) * lpNorm g (ENNReal.ofReal q) (volume.restrict (Ioi 0)) := by
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Ioi 0)
  have hq0 : 0 < q := zero_lt_one.trans hq; have hq_ne0 : ENNReal.ofReal q ≠ 0 := by simp [hq0]
  let g₀ := hg.aestronglyMeasurable.mk g; let f : ℝ → ℝ := fun y ↦ |g₀ y|
  have hg₀_ae : g =ᵐ[μ] g₀ := hg.aestronglyMeasurable.ae_eq_mk
  have hf_meas : Measurable f :=
    continuous_abs.measurable.comp hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hH_eq : (fun x ↦ ∫ y in Ioi (0 : ℝ), |g y| / (x + y)) =
      fun x ↦ ∫ y in Ioi (0 : ℝ), f y / (x + y) :=
    funext fun _ ↦ integral_congr_ae (hg₀_ae.mono fun y hy ↦ by simp [f, hy])
  have hH_meas : AEStronglyMeasurable (fun x ↦ ∫ y in Ioi (0 : ℝ), |g y| / (x + y)) μ :=
    hH_eq ▸ (show Measurable fun z : ℝ × ℝ ↦ f z.2 / (z.1 + z.2) by fun_prop
      ).stronglyMeasurable.integral_prod_right.aestronglyMeasurable
  have hg_lint : ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (f y) ^ q =
      eLpNorm g (ENNReal.ofReal q) μ ^ q := by
    rw [eLpNorm_congr_ae hg₀_ae, show eLpNorm g₀ (ENNReal.ofReal q) μ = eLpNorm f (ENNReal.ofReal q)
        μ by simpa [f] using (eLpNorm_norm g₀
          hg.aestronglyMeasurable.stronglyMeasurable_mk.aestronglyMeasurable).symm,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 ENNReal.ofReal_ne_top
        hf_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
    exact lintegral_congr fun _ ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (abs_nonneg _)]
  have hschur := hg_lint ▸ lintegral_hardyKernel_rpow_le hq hf_meas (fun _ ↦ abs_nonneg _)
  have hf_int_ae : ∀ᵐ x ∂μ, Integrable (fun y ↦ f y / (x + y)) μ := by
    have hlhs_lt := hschur.trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hq0.le ENNReal.ofReal_ne_top)
      (ENNReal.rpow_lt_top_of_nonneg hq0.le hg.eLpNorm_lt_top.ne))
    have hmi := (show Measurable fun z : ℝ × ℝ ↦ ENNReal.ofReal (f z.2 / (z.1 + z.2)) by
      fun_prop).lintegral_prod_right' (ν := μ)
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_lt_top (hmi.pow_const q) hlhs_lt.ne]
      with x hx hfin
    refine ⟨(by fun_prop : Measurable fun y ↦ f y / (x + y)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦
      div_nonneg (abs_nonneg _) (add_pos (mem_Ioi.mp hx) (mem_Ioi.mp hy)).le)]
    by_contra htop; rw [top_unique (not_lt.mp htop), ENNReal.top_rpow_of_pos hq0] at hfin
    exact lt_irrefl _ hfin
  have heLp_le : eLpNorm (fun x ↦ ∫ y in Ioi (0 : ℝ), |g y| / (x + y)) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (q ^ 2 / (q - 1)) * eLpNorm g (ENNReal.ofReal q) μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 ENNReal.ofReal_ne_top hH_meas,
      ENNReal.toReal_ofReal hq0.le, show ∫⁻ x, ‖∫ y in Ioi (0 : ℝ), |g y| / (x + y)‖ₑ ^ q ∂μ =
          ∫⁻ x in Ioi (0 : ℝ), (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (f y / (x + y))) ^ q from
        lintegral_congr_ae <| by
          filter_upwards [ae_restrict_mem measurableSet_Ioi, hf_int_ae] with x hx hf_int
          have hnn : ∀ᵐ y ∂μ, 0 ≤ f y / (x + y) := (ae_restrict_mem measurableSet_Ioi).mono
            fun y hy ↦ div_nonneg (abs_nonneg _) (add_pos (mem_Ioi.mp hx) (mem_Ioi.mp hy)).le
          rw [congrFun hH_eq x, ← ofReal_norm, Real.norm_of_nonneg (integral_nonneg_of_ae hnn),
            ofReal_integral_eq_lintegral_ofReal hf_int hnn]]
    exact (ENNReal.rpow_le_rpow hschur (by positivity)).trans_eq (by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        mul_one_div_cancel hq0.ne', ENNReal.rpow_one, ENNReal.rpow_one])
  refine ⟨hf_int_ae.mono fun _ hx ↦ hx.congr (hg₀_ae.mono fun y hy ↦ by simp [f, hy]),
    heLp_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLpNorm_lt_top), ?_⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.eLpNorm_ne_top)
    heLp_le).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (div_nonneg (sq_nonneg q) (sub_pos.mpr hq).le)])

/-- **Banach-valued Bochner Hardy–Hilbert Schur test** on $(0, \infty)$ ($1 < q$). -/
theorem lpNorm_bochner_hardyKernel_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {q M : ℝ} (hq : 1 < q) (hM : 0 ≤ M)
    {K : ℝ → ℝ → E →L[ℂ] E} {g : ℝ → E} (hK : ∀ x > 0, ∀ y > 0, ‖K x y‖ ≤ M / (x + y))
    (hg : MemLp g (ENNReal.ofReal q) (volume.restrict (Ioi 0)))
    (hmeas_y : ∀ᵐ x ∂volume.restrict (Ioi 0),
      AEStronglyMeasurable (fun y ↦ K x y (g y)) (volume.restrict (Ioi 0)))
    (hmeas_x : AEStronglyMeasurable (fun x ↦ ∫ y in Ioi (0 : ℝ), K x y (g y))
      (volume.restrict (Ioi 0))) :
    MemLp (fun x ↦ ∫ y in Ioi (0 : ℝ), K x y (g y)) (ENNReal.ofReal q) (volume.restrict (Ioi 0)) ∧
    lpNorm (fun x ↦ ∫ y in Ioi (0 : ℝ), K x y (g y))
      (ENNReal.ofReal q) (volume.restrict (Ioi 0)) ≤
      M * (q ^ 2 / (q - 1)) * lpNorm g (ENNReal.ofReal q) (volume.restrict (Ioi 0)) := by
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Ioi 0)
  obtain ⟨hae_int, hH_mem, hH_le⟩ := hardyKernel_scalar_memLp_and_lpNorm_le hq hg.norm
  have hae_le : ∀ᵐ x ∂μ,
      ‖∫ y in Ioi (0 : ℝ), K x y (g y)‖ ≤ M * ∫ y in Ioi (0 : ℝ), |‖g y‖| / (x + y) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_int, hmeas_y] with x hx hint hmy
    have hbd : ∀ᵐ y ∂μ, ‖K x y (g y)‖ ≤ M * (|‖g y‖| / (x + y)) :=
      (ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ by
        rw [abs_of_nonneg (norm_nonneg (g y)), mul_div_assoc']
        exact (le_opNorm (K x y) (g y)).trans ((mul_le_mul_of_nonneg_right
          (hK x (mem_Ioi.mp hx) y (mem_Ioi.mp hy)) (norm_nonneg _)).trans_eq
          (div_mul_eq_mul_div M (x + y) ‖g y‖))
    exact (norm_integral_le_integral_norm _).trans ((integral_mono_ae
      ((hint.const_mul M).mono' hmy hbd).norm (hint.const_mul M) hbd).trans_eq
      (integral_const_mul _ _))
  refine ⟨(hH_mem.const_mul M).mono' hmeas_x hae_le, ?_⟩
  have he := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (p := ENNReal.ofReal q) (μ := μ)
    (f := fun x ↦ ∫ y in Ioi (0 : ℝ), K x y (g y))
    (g := fun x ↦ ∫ y in Ioi (0 : ℝ), |‖g y‖| / (x + y)) (c := M) hmeas_x
    (hae_le.mono fun _ hx ↦ hx.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hM))
  calc _ ≤ M * lpNorm (fun x ↦ ∫ y in Ioi (0 : ℝ), |‖g y‖| / (x + y)) (ENNReal.ofReal q) μ := by
        rw [← toReal_eLpNorm, ← toReal_eLpNorm]
        exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hH_mem.eLpNorm_ne_top)
          he).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM])
    _ ≤ M * ((q ^ 2 / (q - 1)) * lpNorm (fun y ↦ ‖g y‖) (ENNReal.ofReal q) μ) :=
        mul_le_mul_of_nonneg_left hH_le hM
    _ = _ := by rw [lpNorm_norm hg.aestronglyMeasurable, mul_assoc]
end HardySchurTest

/-! ### Section 3: Uniform-in-$\lambda$ ($\mathrm{Re}\,\lambda > 0$) Stokes Symbol Bounds -/

section RadialAndLeibnizHelpers

private lemma contDiff_cexp : ContDiff ℝ ∞ Complex.exp :=
  (Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ
private lemma contDiff_cdiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : V → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hne : ∀ x, g x ≠ 0) :
    ContDiff ℝ ∞ (fun y ↦ f y / g y) := contDiff_iff_contDiffAt.mpr fun x ↦
  ((contDiffAt_fst.div contDiffAt_snd (hne x)).restrict_scalars ℝ).comp x
    (hf.contDiffAt.prodMk hg.contDiffAt)
private lemma contDiffOn_cdiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : V → ℂ} {s : Set V} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s)
    (hne : ∀ x ∈ s, g x ≠ 0) : ContDiffOn ℝ ∞ (fun y ↦ f y / g y) s := fun x hx ↦
  (((contDiffAt_fst.div contDiffAt_snd (hne x hx)).restrict_scalars ℝ).comp x
    ((hf.contDiffAt (hs.mem_nhds hx)).prodMk (hg.contDiffAt (hs.mem_nhds hx)))).contDiffWithinAt
private lemma contDiffOn_norm_complex {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    ContDiffOn ℝ ∞ (fun x : V ↦ (‖x‖ : ℂ)) {0}ᶜ := fun x hx ↦
  (Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_norm ℝ hx)).contDiffWithinAt
private lemma contDiff_coord_complex {d : ℕ} (i : Fin d) :
    ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (ξ i : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff
private lemma hasFDerivAt_norm_inner {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ξ : V) (hξ : ξ ≠ 0) : HasFDerivAt (fun x : V ↦ ‖x‖) (‖ξ‖⁻¹ • innerSL ℝ ξ) ξ := by
  have h := (Real.hasDerivAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ))).comp_hasFDerivAt ξ
    (hasStrictFDerivAt_norm_sq ξ).hasFDerivAt
  change HasFDerivAt (fun x : V ↦ Real.sqrt (‖x‖ ^ 2)) _ ξ at h
  rw [show (fun x : V ↦ Real.sqrt (‖x‖ ^ 2)) = fun x : V ↦ ‖x‖ from
      funext fun x ↦ Real.sqrt_sq (norm_nonneg x), Real.sqrt_sq (norm_nonneg ξ)] at h
  convert h using 1; ext v
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp [norm_ne_zero_iff.mpr hξ]
private lemma norm_iteratedFDeriv_comp_norm_holo_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {F F₁ : ℂ → ℂ} {F₂ : ℂ} {ξ : V} (hξ : ξ ≠ 0)
    (hF₁ : ∀ᶠ z in 𝓝 (‖ξ‖ : ℂ), HasDerivAt F (F₁ z) z) (hF₂ : HasDerivAt F₁ F₂ (‖ξ‖ : ℂ)) :
    ‖iteratedFDeriv ℝ 0 (fun x ↦ F (‖x‖ : ℂ)) ξ‖ = ‖F (‖ξ‖ : ℂ)‖ ∧
    ‖iteratedFDeriv ℝ 1 (fun x ↦ F (‖x‖ : ℂ)) ξ‖ ≤ ‖F₁ (‖ξ‖ : ℂ)‖ ∧
    ‖iteratedFDeriv ℝ 2 (fun x ↦ F (‖x‖ : ℂ)) ξ‖ ≤ ‖F₂‖ + 2 * ‖F₁ (‖ξ‖ : ℂ)‖ / ‖ξ‖ := by
  have hr : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let Iclm : V →L[ℝ] (V →L[ℝ] ℂ) := (Complex.ofRealCLM.compL ℝ V ℝ ℂ).comp (innerSL ℝ (E := V))
  have hI : ∀ y : V, ‖Iclm y‖ ≤ ‖y‖ := fun y ↦ opNorm_le_bound _ (norm_nonneg y) fun v ↦ by
    change ‖(⟪y, v⟫_ℝ : ℂ)‖ ≤ _; rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_real_inner_le_norm y v
  have hfderiv_eq : fderiv ℝ (fun x ↦ F (‖x‖ : ℂ)) =ᶠ[𝓝 ξ]
      fun y ↦ (F₁ (‖y‖ : ℂ) / (‖y‖ : ℂ)) • Iclm y := by
    have hg₁ := (Complex.continuous_ofReal.continuousAt.eventually hF₁).mono
      fun _ ht ↦ ht.comp_ofReal
    filter_upwards [isOpen_compl_singleton.mem_nhds hξ,
      continuous_norm.continuousAt.eventually hg₁] with y hy hgy
    have hcomp := hgy.hasFDerivAt.comp y (hasFDerivAt_norm_inner y hy)
    change HasFDerivAt (fun x : V ↦ F (‖x‖ : ℂ)) _ y at hcomp; rw [hcomp.fderiv]; ext v
    change (‖y‖⁻¹ * ⟪y, v⟫_ℝ) • F₁ (‖y‖ : ℂ) = (F₁ (‖y‖ : ℂ) / (‖y‖ : ℂ)) * (⟪y, v⟫_ℝ : ℂ)
    rw [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv]; ring
  refine ⟨by rw [norm_iteratedFDeriv_zero], ?_, ?_⟩
  · rw [norm_iteratedFDeriv_one, hfderiv_eq.self_of_nhds, norm_smul, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
    exact (mul_le_mul_of_nonneg_left (hI ξ) (by positivity)).trans_eq (div_mul_cancel₀ _ hr.ne')
  · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, hfderiv_eq.fderiv_eq]
    have hh' := (hF₂.fun_div (hasDerivAt_id' (‖ξ‖ : ℂ)) (by exact_mod_cast hr.ne')
      ).comp_ofReal.hasFDerivAt.comp ξ (hasFDerivAt_norm_inner ξ hξ)
    have hsmul := ((ContinuousLinearMap.lsmul ℝ ℂ :
        ℂ →L[ℝ] (V →L[ℝ] ℂ) →L[ℝ] (V →L[ℝ] ℂ)).hasFDerivAt.comp ξ hh').clm_apply
        (Iclm.hasFDerivAt (x := ξ))
    change HasFDerivAt (fun y : V ↦ (F₁ (‖y‖ : ℂ) / (‖y‖ : ℂ)) • Iclm y) _ ξ at hsmul
    rw [hsmul.fderiv]; refine opNorm_le_bound _ (by positivity) fun v ↦ ?_
    change ‖(F₁ (‖ξ‖ : ℂ) / (‖ξ‖ : ℂ)) • Iclm v +
      ((‖ξ‖⁻¹ * ⟪ξ, v⟫_ℝ) • ((F₂ * (‖ξ‖ : ℂ) - F₁ (‖ξ‖ : ℂ) * 1) / (‖ξ‖ : ℂ) ^ 2)) • Iclm ξ‖ ≤ _
    have hv_in : ‖‖ξ‖⁻¹ * ⟪ξ, v⟫_ℝ‖ ≤ ‖v‖ := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr hr.le)]
      exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ξ v) (inv_nonneg.mpr hr.le)).trans_eq
        (inv_mul_cancel_left₀ hr.ne' ‖v‖)
    have hnum : ‖(F₂ * (‖ξ‖ : ℂ) - F₁ (‖ξ‖ : ℂ) * 1) / (‖ξ‖ : ℂ) ^ 2‖ ≤
        ‖F₂‖ / ‖ξ‖ + ‖F₁ (‖ξ‖ : ℂ)‖ / ‖ξ‖ ^ 2 := by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_one]
      calc _ ≤ (‖F₂‖ * ‖ξ‖ + ‖F₁ (‖ξ‖ : ℂ)‖) / ‖ξ‖ ^ 2 := by
            gcongr; exact (norm_sub_le _ _).trans_eq (by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le])
        _ = _ := by field_simp [hr.ne']
    rw [add_comm]
    calc _ ≤ (‖‖ξ‖⁻¹ * ⟪ξ, v⟫_ℝ‖ * ‖(F₂ * (‖ξ‖ : ℂ) - F₁ (‖ξ‖ : ℂ) * 1) / (‖ξ‖ : ℂ) ^ 2‖) *
            ‖Iclm ξ‖ + (‖F₁ (‖ξ‖ : ℂ)‖ / ‖ξ‖) * ‖Iclm v‖ := by
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_smul, norm_smul, norm_smul, norm_div (F₁ _), Complex.norm_real,
            Real.norm_of_nonneg hr.le]
      _ ≤ (‖v‖ * (‖F₂‖ / ‖ξ‖ + ‖F₁ (‖ξ‖ : ℂ)‖ / ‖ξ‖ ^ 2)) * ‖ξ‖ +
            (‖F₁ (‖ξ‖ : ℂ)‖ / ‖ξ‖) * ‖v‖ := by gcongr; exacts [hI ξ, hI v]
      _ = _ := by field_simp [hr.ne']; ring
private lemma mihlin_two_of_radial_holo {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {F F₁ : ℂ → ℂ} {F₂ : ℂ} {ξ : V} (hξ : ξ ≠ 0) {B₀ B₁ B₂ B : ℝ} {k : ℕ} (hk : k ≤ 2)
    (hF₁ : ∀ᶠ z in 𝓝 (‖ξ‖ : ℂ), HasDerivAt F (F₁ z) z) (hF₂ : HasDerivAt F₁ F₂ (‖ξ‖ : ℂ))
    (h0 : ‖F (‖ξ‖ : ℂ)‖ ≤ B₀) (h1 : ‖F₁ (‖ξ‖ : ℂ)‖ ≤ B₁ / ‖ξ‖) (h2 : ‖F₂‖ ≤ B₂ / ‖ξ‖ ^ 2)
    (hB₀ : B₀ ≤ B) (hB₁ : B₁ ≤ B) (hB₂ : B₂ + 2 * B₁ ≤ B) :
    ‖iteratedFDeriv ℝ k (fun x ↦ F (‖x‖ : ℂ)) ξ‖ ≤ B / ‖ξ‖ ^ k := by
  have hr : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  obtain ⟨hd0, hd1, hd2⟩ := norm_iteratedFDeriv_comp_norm_holo_le hξ hF₁ hF₂
  interval_cases k
  · rw [pow_zero, div_one, hd0]; exact h0.trans hB₀
  · rw [pow_one]; exact hd1.trans (h1.trans (by gcongr))
  · exact hd2.trans (by
      calc _ ≤ B₂ / ‖ξ‖ ^ 2 + 2 * (B₁ / ‖ξ‖) / ‖ξ‖ := by gcongr
        _ = (B₂ + 2 * B₁) / ‖ξ‖ ^ 2 := by field_simp [hr.ne']
        _ ≤ _ := by gcongr)
private lemma norm_iteratedFDeriv_comp_radial_holo_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {H H₁ w w₁ : ℂ → ℂ} {H₂ w₂ : ℂ} {ξ : V} (hξ : ξ ≠ 0)
    {A₁ A₂ : ℝ} (hA₁ : ‖w₁ (‖ξ‖ : ℂ)‖ ≤ A₁) (hA₂ : ‖w₂‖ ≤ A₂)
    (hw₁ : ∀ᶠ z in 𝓝 (‖ξ‖ : ℂ), HasDerivAt w (w₁ z) z) (hw₂ : HasDerivAt w₁ w₂ (‖ξ‖ : ℂ))
    (hH₁ : ∀ᶠ z in 𝓝 (w (‖ξ‖ : ℂ)), HasDerivAt H (H₁ z) z)
    (hH₂ : HasDerivAt H₁ H₂ (w (‖ξ‖ : ℂ))) :
    ‖iteratedFDeriv ℝ 0 (fun y ↦ H (w (‖y‖ : ℂ))) ξ‖ = ‖H (w (‖ξ‖ : ℂ))‖ ∧
    ‖iteratedFDeriv ℝ 1 (fun y ↦ H (w (‖y‖ : ℂ))) ξ‖ ≤ ‖H₁ (w (‖ξ‖ : ℂ))‖ * A₁ ∧
    ‖iteratedFDeriv ℝ 2 (fun y ↦ H (w (‖y‖ : ℂ))) ξ‖ ≤
      ‖H₂‖ * A₁ ^ 2 + ‖H₁ (w (‖ξ‖ : ℂ))‖ * (A₂ + 2 * A₁ / ‖ξ‖) := by
  have hr : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ; have hA₁_nn : 0 ≤ A₁ := (norm_nonneg _).trans hA₁
  have hF₁ : ∀ᶠ z in 𝓝 (‖ξ‖ : ℂ), HasDerivAt (fun t ↦ H (w t)) (H₁ (w z) * w₁ z) z :=
    (hw₁.and (hw₁.self_of_nhds.continuousAt.eventually hH₁)).mono fun z ⟨hwz, hHz⟩ ↦ hHz.comp z hwz
  have hF₂ : HasDerivAt (fun t ↦ H₁ (w t) * w₁ t)
      (H₂ * w₁ (‖ξ‖ : ℂ) ^ 2 + H₁ (w (‖ξ‖ : ℂ)) * w₂) (‖ξ‖ : ℂ) :=
    ((hH₂.comp (‖ξ‖ : ℂ) hw₁.self_of_nhds).mul hw₂).congr_deriv (by dsimp; ring)
  obtain ⟨hd0, hd1, hd2⟩ := norm_iteratedFDeriv_comp_norm_holo_le hξ hF₁ hF₂
  have h1 : ‖H₁ (w (‖ξ‖ : ℂ)) * w₁ (‖ξ‖ : ℂ)‖ ≤ ‖H₁ (w (‖ξ‖ : ℂ))‖ * A₁ := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left hA₁ (norm_nonneg _)
  have h2 : ‖H₂ * w₁ (‖ξ‖ : ℂ) ^ 2 + H₁ (w (‖ξ‖ : ℂ)) * w₂‖ ≤
      ‖H₂‖ * A₁ ^ 2 + ‖H₁ (w (‖ξ‖ : ℂ))‖ * A₂ := (norm_add_le _ _).trans <|
    add_le_add (by rw [norm_mul, norm_pow]; gcongr) (by rw [norm_mul]; gcongr)
  refine ⟨hd0, hd1.trans h1, hd2.trans ?_⟩
  calc _ ≤ (‖H₂‖ * A₁ ^ 2 + ‖H₁ (w (‖ξ‖ : ℂ))‖ * A₂) + 2 * (‖H₁ (w (‖ξ‖ : ℂ))‖ * A₁) / ‖ξ‖ := by
        gcongr
    _ = _ := by ring
private lemma norm_iteratedFDeriv_mul_le_compl_zero {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f g : V → ℂ} {ξ : V} (hξ : ξ ≠ 0)
    (hf : ContDiffOn ℝ ∞ f {0}ᶜ) (hg : ContDiffOn ℝ ∞ g {0}ᶜ) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun x ↦ f x * g x) ξ‖ ≤ ∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f ξ‖ * ‖iteratedFDeriv ℝ (k - i) g ξ‖ := by
  have h := norm_iteratedFDerivWithin_mul_le hf hg isOpen_compl_singleton.uniqueDiffOn
    (Set.mem_compl_singleton_iff.mpr hξ) (n := k) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen k isOpen_compl_singleton hξ] at h
  exact h.trans_eq (Finset.sum_congr rfl fun i _ ↦ by
    rw [iteratedFDerivWithin_of_isOpen i isOpen_compl_singleton hξ,
      iteratedFDerivWithin_of_isOpen (k - i) isOpen_compl_singleton hξ])
private lemma sum_choose_le_four {k : ℕ} (hk : k ≤ 2) {c : ℝ} (hc : 0 ≤ c) :
    ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * c ≤ 4 * c := by
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
  have h2k : ((2 ^ k : ℕ) : ℝ) ≤ 4 := by interval_cases k <;> norm_num
  exact mul_le_mul_of_nonneg_right h2k hc
private lemma mihlin_two_mul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : V → ℂ} {ξ : V} (hξ : ξ ≠ 0) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ContDiffOn ℝ ∞ f {0}ᶜ) (hg : ContDiffOn ℝ ∞ g {0}ᶜ)
    (hfA : ∀ k ≤ 2, ‖iteratedFDeriv ℝ k f ξ‖ ≤ A / ‖ξ‖ ^ k)
    (hgB : ∀ k ≤ 2, ‖iteratedFDeriv ℝ k g ξ‖ ≤ B / ‖ξ‖ ^ k) :
    ∀ k ≤ 2, ‖iteratedFDeriv ℝ k (fun x ↦ f x * g x) ξ‖ ≤ (4 * A * B) / ‖ξ‖ ^ k := fun k hk ↦ by
  refine (norm_iteratedFDeriv_mul_le_compl_zero hξ hf hg k).trans <|
    (Finset.sum_le_sum (g := fun i ↦ (k.choose i : ℝ) * (A * B / ‖ξ‖ ^ k)) fun i hi ↦ ?_).trans
      ((sum_choose_le_four hk (by positivity)).trans_eq (by ring))
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc _ ≤ (k.choose i : ℝ) * (A / ‖ξ‖ ^ i) * (B / ‖ξ‖ ^ (k - i)) := by
        gcongr; exacts [hfA i (hik.trans hk), hgB (k - i) ((Nat.sub_le k i).trans hk)]
    _ = _ := by rw [mul_assoc, div_mul_div_comm, ← pow_add, Nat.add_sub_of_le hik]
private lemma pow_mul_exp_neg_le (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    u ^ m * Real.exp (-u) ≤ (m.factorial : ℝ) := by
  have h1 := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp
    (Real.pow_div_factorial_le_exp u hu m)
  calc _ ≤ (Real.exp u * m.factorial) * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = m.factorial * (Real.exp u * Real.exp (-u)) := by ring
    _ = _ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
private lemma exists_mihlin_coord_div_norm (d : ℕ) : ∃ A : ℝ≥0, ∀ i : Fin d,
      ContDiffOn ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (ξ i : ℂ) / (‖ξ‖ : ℂ)) {0}ᶜ ∧
      ∀ k ≤ 2, ∀ ξ : EuclideanSpace ℝ (Fin d), ξ ≠ 0 →
        ‖iteratedFDeriv ℝ k (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (ξ i : ℂ) / (‖ξ‖ : ℂ)) ξ‖ ≤
          A / ‖ξ‖ ^ k := by
  have hsingle : ∀ i : Fin d, ∃ A : ℝ≥0,
      ContDiffOn ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (ξ i : ℂ) / (‖ξ‖ : ℂ)) {0}ᶜ ∧
      ∀ k ≤ 2, ∀ ξ : EuclideanSpace ℝ (Fin d), ξ ≠ 0 →
        ‖iteratedFDeriv ℝ k (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (ξ i : ℂ) / (‖ξ‖ : ℂ)) ξ‖ ≤
          A / ‖ξ‖ ^ k := fun i ↦ by
    have hsm : ContDiffOn ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (ξ i : ℂ) / (‖ξ‖ : ℂ)) {0}ᶜ :=
      contDiffOn_cdiv isOpen_compl_singleton (contDiff_coord_complex i).contDiffOn
        contDiffOn_norm_complex fun ξ hξ ↦ by exact_mod_cast norm_ne_zero_iff.mpr hξ
    obtain ⟨A, hA⟩ := TauCeti.exists_norm_iteratedFDeriv_le_div_pow_of_smul_eq (N := 2)
      (hsm.of_le (by simp)) fun t ht ξ ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, norm_smul, Real.norm_eq_abs,
          abs_of_pos ht]
        have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
        field_simp [ht0]
    exact ⟨A, hsm, hA⟩
  choose A₀ hA₀ using hsingle
  exact ⟨Finset.univ.sup A₀, fun i ↦ ⟨(hA₀ i).1, fun k hk ξ hξ ↦
    ((hA₀ i).2 k hk ξ hξ).trans (div_le_div_of_nonneg_right
      (by exact_mod_cast Finset.le_sup (f := A₀) (Finset.mem_univ i)) (by positivity))⟩⟩

end RadialAndLeibnizHelpers

section StokesMuAndSymbols

private def complexSqrt (z : ℂ) : ℂ := Complex.exp (Complex.log z / 2)
private lemma complexSqrt_sq {z : ℂ} (hz : 0 < z.re) : complexSqrt z ^ 2 = z := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  rw [complexSqrt, ← Complex.exp_nat_mul,
    show ((2 : ℕ) : ℂ) * (Complex.log z / 2) = Complex.log z by push_cast; ring,
    Complex.exp_log hz0]
private lemma re_complexSqrt_pos_and_sector {z : ℂ} (hz : 0 < z.re) :
    0 < (complexSqrt z).re ∧ ‖complexSqrt z‖ ≤ Real.sqrt 2 * (complexSqrt z).re := by
  have harg : |z.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have hcos : Real.sqrt 2 / 2 ≤ Real.cos (z.arg / 2) := by
    rw [← Real.cos_pi_div_four, ← Real.cos_abs (z.arg / 2)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
      (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
  have hre : (complexSqrt z).re = ‖complexSqrt z‖ * Real.cos (z.arg / 2) := by
    rw [complexSqrt, Complex.exp_re, Complex.norm_exp]; simp [Complex.log_im]
  have hn : 0 < ‖complexSqrt z‖ := by rw [complexSqrt, Complex.norm_exp]; exact Real.exp_pos _
  refine ⟨by rw [hre]; exact mul_pos hn (lt_of_lt_of_le (by positivity) hcos), ?_⟩
  rw [hre]; have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left hcos hn.le, Real.sqrt_nonneg 2]
private lemma hasDerivAt_complexSqrt {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt complexSqrt (1 / (2 * complexSqrt z)) z := by
  have h1 := ((Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl hz))).div_const 2).cexp
  have hμ0 : complexSqrt z ≠ 0 := by rw [complexSqrt]; exact Complex.exp_ne_zero _
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  change HasDerivAt (fun w ↦ Complex.exp (Complex.log w / 2)) _ z; convert h1 using 1
  change 1 / (2 * complexSqrt z) = complexSqrt z * (z⁻¹ / 2)
  field_simp [hμ0, hz0]; rw [complexSqrt_sq hz]
private lemma contDiffAt_complexSqrt {z : ℂ} (hz : 0 < z.re) : ContDiffAt ℝ ∞ complexSqrt z :=
  ((Complex.contDiff_exp.contDiffAt.comp _ ((Complex.contDiffAt_log
    (Complex.mem_slitPlane_iff.mpr (Or.inl hz))).div_const 2))).restrict_scalars ℝ
private lemma re_ofReal_sq_add_pos (t : ℝ) {lam : ℂ} (hlam : 0 < lam.re) :
    0 < ((t : ℂ) ^ 2 + lam).re := by
  rw [← Complex.ofReal_pow, Complex.add_re, Complex.ofReal_re]; linarith [sq_nonneg t]
private def muC (lam z : ℂ) : ℂ := complexSqrt (z ^ 2 + lam)
private lemma eventually_re_sq_add_pos (t : ℝ) {lam : ℂ} (hlam : 0 < lam.re) :
    ∀ᶠ z : ℂ in 𝓝 (t : ℂ), 0 < (z ^ 2 + lam).re :=
  (isOpen_lt continuous_const (Complex.continuous_re.comp
    ((continuous_pow 2).add continuous_const))).mem_nhds (re_ofReal_sq_add_pos t hlam)
private lemma muC_ne_zero (lam z : ℂ) : muC lam z ≠ 0 := by
  rw [muC, complexSqrt]; exact Complex.exp_ne_zero _
private lemma hasDerivAt_muC {lam z : ℂ} (hz : 0 < (z ^ 2 + lam).re) :
    HasDerivAt (muC lam) (z / muC lam z) z := by
  have h1 : HasDerivAt (fun w : ℂ ↦ w ^ 2 + lam) (2 * z) z := by
    simpa [pow_one] using (hasDerivAt_pow 2 z).add_const lam
  have h2 := (hasDerivAt_complexSqrt hz).comp z h1
  change HasDerivAt (muC lam) (1 / (2 * muC lam z) * (2 * z)) z at h2
  convert h2 using 1; field_simp [muC_ne_zero lam z]
private lemma hasDerivAt_div_muC {lam z : ℂ} (hz : 0 < (z ^ 2 + lam).re) :
    HasDerivAt (fun w : ℂ ↦ w / muC lam w) (lam / muC lam z ^ 3) z := by
  convert (hasDerivAt_id' z).fun_div (hasDerivAt_muC hz) (muC_ne_zero lam z) using 1
  have hsq : muC lam z ^ 2 = z ^ 2 + lam := complexSqrt_sq hz
  field_simp [muC_ne_zero lam z]; linear_combination -hsq
private lemma muC_sq {lam : ℂ} (hlam : 0 < lam.re) (t : ℝ) :
    muC lam (t : ℂ) ^ 2 = ((t ^ 2 : ℝ) : ℂ) + lam := by
  rw [Complex.ofReal_pow]; exact complexSqrt_sq (re_ofReal_sq_add_pos t hlam)
private lemma muC_real_bounds {lam : ℂ} (hlam : 0 < lam.re) (t : ℝ) :
    t < (muC lam (t : ℂ)).re ∧ |t| ≤ ‖muC lam (t : ℂ)‖ ∧ ‖lam‖ ≤ ‖muC lam (t : ℂ)‖ ^ 2 ∧
      ‖muC lam (t : ℂ)‖ ≤ Real.sqrt 2 * (muC lam (t : ℂ)).re := by
  have hsec := re_complexSqrt_pos_and_sector (re_ofReal_sq_add_pos t hlam)
  change 0 < (muC lam (t : ℂ)).re ∧ ‖muC lam (t : ℂ)‖ ≤ Real.sqrt 2 * (muC lam (t : ℂ)).re at hsec
  have hsq := muC_sq hlam t
  have hre_sq := congrArg Complex.re hsq
  simp only [sq, Complex.mul_re, Complex.add_re, Complex.ofReal_re] at hre_sq
  have hnsq : (t ^ 2) ^ 2 + ‖lam‖ ^ 2 ≤ (‖muC lam (t : ℂ)‖ ^ 2) ^ 2 := by
    rw [← norm_pow (muC lam (t : ℂ)) 2, hsq, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, zero_add]
    nlinarith [sq_nonneg t]
  have ht2 : t ^ 2 ≤ ‖muC lam (t : ℂ)‖ ^ 2 := by
    nlinarith [sq_nonneg t, sq_nonneg ‖muC lam (t : ℂ)‖, sq_nonneg ‖lam‖]
  refine ⟨by nlinarith [sq_nonneg (muC lam (t : ℂ)).im, hsec.1],
    by nlinarith [sq_abs t, abs_nonneg t, norm_nonneg (muC lam (t : ℂ))],
    by nlinarith [norm_nonneg lam, sq_nonneg ‖muC lam (t : ℂ)‖], hsec.2⟩
private lemma muC_deriv_bounds {lam : ℂ} (hlam : 0 < lam.re) {r : ℝ} (hr : 0 < r) :
    ‖(r : ℂ) / muC lam (r : ℂ)‖ ≤ 1 ∧ ‖lam / muC lam (r : ℂ) ^ 3‖ ≤ 1 / r ∧
    ‖(-3 * lam * (r : ℂ)) / muC lam (r : ℂ) ^ 5‖ ≤ 3 / r ^ 2 := by
  obtain ⟨_, habs, hlam_le, _⟩ := muC_real_bounds hlam r
  have hr_le : r ≤ ‖muC lam (r : ℂ)‖ := by rwa [abs_of_pos hr] at habs
  have hμ_pos : 0 < ‖muC lam (r : ℂ)‖ := hr.trans_le hr_le
  refine ⟨by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
             exact (div_le_one hμ_pos).mpr hr_le, ?_, ?_⟩
  · rw [norm_div, norm_pow, div_le_div_iff₀ (pow_pos hμ_pos 3) hr, one_mul]
    calc _ ≤ ‖muC lam (r : ℂ)‖ ^ 2 * ‖muC lam (r : ℂ)‖ := by gcongr
      _ = _ := by ring
  · rw [norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hr.le, norm_pow, div_le_div_iff₀ (pow_pos hμ_pos 5) (sq_pos_of_pos hr)]
    calc _ ≤ 3 * ‖muC lam (r : ℂ)‖ ^ 2 * ‖muC lam (r : ℂ)‖ * ‖muC lam (r : ℂ)‖ ^ 2 := by gcongr
      _ = _ := by ring
private lemma hasDerivAt_div_muC_deriv {lam : ℂ} (hlam : 0 < lam.re) (r : ℝ) :
    HasDerivAt (fun w : ℂ ↦ lam / muC lam w ^ 3)
      ((-3 * lam * (r : ℂ)) / muC lam (r : ℂ) ^ 5) (r : ℂ) := by
  have hμ0 := muC_ne_zero lam (r : ℂ)
  convert (hasDerivAt_const (r : ℂ) lam).fun_div
    ((hasDerivAt_muC (re_ofReal_sq_add_pos r hlam)).fun_pow 3) (pow_ne_zero 3 hμ0) using 1
  field_simp [hμ0]; ring

/-- Branch-cut-free Stokes square root $\mu(\lambda, \xi') = \sqrt{|\xi'|^2 + \lambda}$. -/
def stokesMu (lam : ℂ) (ξ' : Euc2) : ℂ := muC lam (‖ξ'‖ : ℂ)
@[simp] theorem stokesMu_sq {lam : ℂ} (hlam : 0 < lam.re) (ξ' : Euc2) :
    stokesMu lam ξ' ^ 2 = ((‖ξ'‖ ^ 2 : ℝ) : ℂ) + lam := muC_sq hlam ‖ξ'‖
theorem re_stokesMu_pos {lam : ℂ} (hlam : 0 < lam.re) (ξ' : Euc2) : 0 < (stokesMu lam ξ').re :=
  (re_complexSqrt_pos_and_sector (re_ofReal_sq_add_pos ‖ξ'‖ hlam)).1
theorem norm_stokesMu_le_sqrt_two_mul_re {lam : ℂ} (hlam : 0 < lam.re) (ξ' : Euc2) :
    ‖stokesMu lam ξ'‖ ≤ Real.sqrt 2 * (stokesMu lam ξ').re :=
  (re_complexSqrt_pos_and_sector (re_ofReal_sq_add_pos ‖ξ'‖ hlam)).2
theorem norm_lt_re_stokesMu {lam : ℂ} (hlam : 0 < lam.re) (ξ' : Euc2) :
    ‖ξ'‖ < (stokesMu lam ξ').re := (muC_real_bounds hlam ‖ξ'‖).1
private lemma contDiff_muC_norm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {lam : ℂ} (hlam : 0 < lam.re) : ContDiff ℝ ∞ (fun ξ : V ↦ muC lam (‖ξ‖ : ℂ)) := by
  rw [show (fun ξ : V ↦ muC lam (‖ξ‖ : ℂ)) = fun x : V ↦ complexSqrt (((‖x‖ ^ 2 : ℝ) : ℂ) + lam)
    from funext fun x ↦ by simp [muC, Complex.ofReal_pow], contDiff_iff_contDiffAt]
  exact fun ξ ↦ (contDiffAt_complexSqrt (by
    rw [Complex.ofReal_pow]; exact re_ofReal_sq_add_pos ‖ξ‖ hlam)).comp ξ
    ((Complex.ofRealCLM.contDiff.comp (contDiff_norm_sq ℝ)).add contDiff_const).contDiffAt
theorem contDiff_stokesMu {lam : ℂ} (hlam : 0 < lam.re) : ContDiff ℝ ∞ (stokesMu lam) :=
  contDiff_muC_norm hlam

private lemma contDiff_lam_add_norm_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (lam : ℂ) : ContDiff ℝ ∞ (fun ξ : V ↦ lam + ((‖ξ‖ ^ 2 : ℝ) : ℂ)) :=
  contDiff_const.add (Complex.ofRealCLM.contDiff.comp (contDiff_norm_sq ℝ))
private lemma lam_add_norm_sq_ne_zero {V : Type*} [NormedAddCommGroup V]
    {lam : ℂ} (hlam : 0 < lam.re) (ξ : V) : lam + ((‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := fun h ↦ by
  have := congrArg Complex.re h
  rw [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at this; linarith [sq_nonneg ‖ξ‖]
private lemma mihlin_norm_div_muC {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {lam : ℂ} (hlam : 0 < lam.re) :
    ContDiffOn ℝ ∞ (fun ξ : V ↦ (‖ξ‖ : ℂ) / muC lam (‖ξ‖ : ℂ)) {0}ᶜ ∧
    ∀ k ≤ 2, ∀ ξ : V, ξ ≠ 0 →
      ‖iteratedFDeriv ℝ k (fun ξ : V ↦ (‖ξ‖ : ℂ) / muC lam (‖ξ‖ : ℂ)) ξ‖ ≤ (5 : ℝ) / ‖ξ‖ ^ k := by
  refine ⟨contDiffOn_cdiv isOpen_compl_singleton contDiffOn_norm_complex
    (contDiff_muC_norm hlam).contDiffOn fun _ _ ↦ muC_ne_zero lam _, fun k hk ξ hξ ↦ ?_⟩
  obtain ⟨h0, h1, h2⟩ := muC_deriv_bounds hlam (norm_pos_iff.mpr hξ)
  exact mihlin_two_of_radial_holo (B₀ := 1) (B₁ := 1) (B₂ := 3) (B := 5) hξ hk
    ((eventually_re_sq_add_pos ‖ξ‖ hlam).mono fun _ hz ↦ hasDerivAt_div_muC hz)
    (hasDerivAt_div_muC_deriv hlam ‖ξ‖) h0 h1 h2 (by norm_num) (by norm_num) (by norm_num)
private lemma mihlin_sqrt_div_muC {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {lam : ℂ} (hlam : 0 < lam.re) :
    ContDiff ℝ ∞ (fun ξ : V ↦ complexSqrt lam / muC lam (‖ξ‖ : ℂ)) ∧
    ∀ k ≤ 2, ∀ ξ : V, ξ ≠ 0 →
      ‖iteratedFDeriv ℝ k (fun ξ : V ↦ complexSqrt lam / muC lam (‖ξ‖ : ℂ)) ξ‖ ≤
        (5 : ℝ) / ‖ξ‖ ^ k := by
  refine ⟨contDiff_cdiv contDiff_const (contDiff_muC_norm hlam) fun _ ↦ muC_ne_zero lam _,
    fun k hk ξ hξ ↦ ?_⟩
  have hr := norm_pos_iff.mpr hξ; obtain ⟨_, habs, hlam_le, _⟩ := muC_real_bounds hlam ‖ξ‖
  have hr_le : ‖ξ‖ ≤ ‖muC lam (‖ξ‖ : ℂ)‖ := by rwa [abs_of_pos hr] at habs
  have hμ_pos := hr.trans_le hr_le
  have hs_le : ‖complexSqrt lam‖ ≤ ‖muC lam (‖ξ‖ : ℂ)‖ := by
    have hsq : ‖complexSqrt lam‖ ^ 2 ≤ ‖muC lam (‖ξ‖ : ℂ)‖ ^ 2 := by
      rw [← norm_pow, complexSqrt_sq hlam]; exact hlam_le
    nlinarith [norm_nonneg (complexSqrt lam), hμ_pos]
  let s := complexSqrt lam
  have hF₁ : ∀ᶠ z : ℂ in 𝓝 (‖ξ‖ : ℂ),
      HasDerivAt (fun w : ℂ ↦ s / muC lam w) (-(s * z) / muC lam z ^ 3) z :=
    (eventually_re_sq_add_pos ‖ξ‖ hlam).mono fun z hz ↦ by
      convert (hasDerivAt_const z s).fun_div (hasDerivAt_muC hz) (muC_ne_zero lam z) using 1
      field_simp [muC_ne_zero lam z]; ring
  have hF₂ : HasDerivAt (fun w : ℂ ↦ -(s * w) / muC lam w ^ 3)
      (s * (2 * (‖ξ‖ : ℂ) ^ 2 - lam) / muC lam (‖ξ‖ : ℂ) ^ 5) (‖ξ‖ : ℂ) := by
    have hμ0 := muC_ne_zero lam (‖ξ‖ : ℂ)
    have hμ2 : muC lam (‖ξ‖ : ℂ) ^ 2 = (‖ξ‖ : ℂ) ^ 2 + lam := by
      rw [← Complex.ofReal_pow]; exact muC_sq hlam ‖ξ‖
    convert ((hasDerivAt_id' (‖ξ‖ : ℂ)).const_mul s).fun_neg.fun_div
      ((hasDerivAt_muC (re_ofReal_sq_add_pos ‖ξ‖ hlam)).fun_pow 3) (pow_ne_zero 3 hμ0) using 1
    rw [div_eq_div_iff (pow_ne_zero 5 hμ0) (pow_ne_zero 2 (pow_ne_zero 3 hμ0))]
    simp only [Nat.cast_ofNat, Nat.reduceSub, mul_one]
    have hmul : muC lam (‖ξ‖ : ℂ) ^ 2 * ((‖ξ‖ : ℂ) / muC lam (‖ξ‖ : ℂ)) =
        muC lam (‖ξ‖ : ℂ) * (‖ξ‖ : ℂ) := by field_simp [hμ0]
    rw [mul_assoc (3 : ℂ), hmul]; linear_combination s * muC lam (‖ξ‖ : ℂ) ^ 6 * hμ2
  refine mihlin_two_of_radial_holo (B₀ := 1) (B₁ := 1) (B₂ := 3) (B := 5) hξ hk hF₁ hF₂
    (by rw [norm_div]; exact (div_le_one hμ_pos).mpr hs_le) ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num)
  · rw [norm_div, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, norm_pow,
      div_le_div_iff₀ (pow_pos hμ_pos 3) hr, one_mul]
    calc _ ≤ ‖muC lam (‖ξ‖ : ℂ)‖ * ‖muC lam (‖ξ‖ : ℂ)‖ * ‖muC lam (‖ξ‖ : ℂ)‖ := by gcongr
      _ = _ := by ring
  · rw [norm_div, norm_mul, norm_pow, div_le_div_iff₀ (pow_pos hμ_pos 5) (sq_pos_of_pos hr)]
    have h2l : ‖2 * (‖ξ‖ : ℂ) ^ 2 - lam‖ ≤ 3 * ‖muC lam (‖ξ‖ : ℂ)‖ ^ 2 := (norm_sub_le _ _).trans
      (by rw [norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le]
          nlinarith [sq_nonneg (‖muC lam (‖ξ‖ : ℂ)‖ - ‖ξ‖)])
    calc _ ≤ ‖muC lam (‖ξ‖ : ℂ)‖ * (3 * ‖muC lam (‖ξ‖ : ℂ)‖ ^ 2) * ‖muC lam (‖ξ‖ : ℂ)‖ ^ 2 := by
          gcongr
      _ = _ := by ring
private lemma mihlin_coord_div_muC (d : ℕ) : ∃ A : ℝ≥0, ∀ (lam : ℂ), 0 < lam.re → ∀ i : Fin d,
    ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (ξ i : ℂ) / muC lam (‖ξ‖ : ℂ)) ∧
    ∀ k ≤ 2, ∀ ξ : EuclideanSpace ℝ (Fin d), ξ ≠ 0 →
      ‖iteratedFDeriv ℝ k (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (ξ i : ℂ) / muC lam (‖ξ‖ : ℂ)) ξ‖ ≤
        A / ‖ξ‖ ^ k := by
  obtain ⟨A₁, hA₁⟩ := exists_mihlin_coord_div_norm d
  refine ⟨4 * A₁ * 5, fun lam hlam i ↦ ⟨contDiff_cdiv (contDiff_coord_complex i)
    (contDiff_muC_norm hlam) fun _ ↦ muC_ne_zero lam _, fun k hk ξ hξ ↦ ?_⟩⟩
  have hnm := mihlin_norm_div_muC (V := EuclideanSpace ℝ (Fin d)) hlam
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i : ℂ) / muC lam (‖x‖ : ℂ)) =ᶠ[𝓝 ξ]
      fun x ↦ ((x i : ℂ) / (‖x‖ : ℂ)) * ((‖x‖ : ℂ) / muC lam (‖x‖ : ℂ)) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hξ] with x hx
    have hx0 : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hx
    field_simp [hx0, muC_ne_zero lam (‖x‖ : ℂ)]
  rw [(heq.iteratedFDeriv ℝ k).eq_of_nhds]
  exact (mihlin_two_mul hξ A₁.coe_nonneg (by norm_num : (0 : ℝ) ≤ 5) (hA₁ i).1 hnm.1
    (fun m hm ↦ (hA₁ i).2 m hm ξ hξ) (fun m hm ↦ hnm.2 m hm ξ hξ) k hk).trans_eq
    (by simp only [NNReal.coe_mul, NNReal.coe_ofNat])

/-- Order-$2$ Mihlin bound for $\xi \mapsto \lambda / (\lambda + \|\xi\|^2)$. -/
theorem exists_mihlin_resolvent_lam_div_euclid3 : ∃ A : ℝ≥0, ∀ (lam : ℂ), 0 < lam.re →
    ContDiff ℝ ∞ (fun ξ : Euclid3 ↦ lam / (lam + ((‖ξ‖ ^ 2 : ℝ) : ℂ))) ∧
    ∀ k ≤ 2, ∀ ξ : Euclid3, ξ ≠ 0 →
      ‖iteratedFDeriv ℝ k (fun ξ : Euclid3 ↦ lam / (lam + ((‖ξ‖ ^ 2 : ℝ) : ℂ))) ξ‖ ≤
        A / ‖ξ‖ ^ k := by
  refine ⟨100, fun lam hlam ↦ ⟨contDiff_cdiv contDiff_const (contDiff_lam_add_norm_sq lam)
    (lam_add_norm_sq_ne_zero hlam), fun k hk ξ hξ ↦ ?_⟩⟩
  have hs := mihlin_sqrt_div_muC (V := Euclid3) hlam
  rw [show (fun x : Euclid3 ↦ lam / (lam + ((‖x‖ ^ 2 : ℝ) : ℂ))) =
      fun x ↦ (complexSqrt lam / muC lam (‖x‖ : ℂ)) * (complexSqrt lam / muC lam (‖x‖ : ℂ)) from
    funext fun x ↦ by rw [div_mul_div_comm, ← sq, ← sq, complexSqrt_sq hlam, muC_sq hlam, add_comm]]
  exact (mihlin_two_mul hξ (by norm_num : (0 : ℝ) ≤ 5) (by norm_num : (0 : ℝ) ≤ 5)
    hs.1.contDiffOn hs.1.contDiffOn (fun m hm ↦ hs.2 m hm ξ hξ) (fun m hm ↦ hs.2 m hm ξ hξ) k
    hk).trans_eq (by norm_num)

/-- Order-$2$ Mihlin bound for the 3D Riesz–Hessian symbols $\xi_i \xi_j / \|\xi\|^2$. -/
theorem exists_mihlin_riesz_hessian_euclid3 : ∃ A : ℝ≥0, ∀ (i j : Fin 3),
    ContDiffOn ℝ ∞ (fun ξ : Euclid3 ↦ ((ξ i : ℂ) * (ξ j : ℂ)) / ((‖ξ‖ ^ 2 : ℝ) : ℂ)) {0}ᶜ ∧
    ∀ k ≤ 2, ∀ ξ : Euclid3, ξ ≠ 0 →
      ‖iteratedFDeriv ℝ k (fun ξ : Euclid3 ↦ ((ξ i : ℂ) * (ξ j : ℂ)) / ((‖ξ‖ ^ 2 : ℝ) : ℂ)) ξ‖ ≤
        A / ‖ξ‖ ^ k := by
  obtain ⟨A₀, hA₀⟩ := exists_mihlin_coord_div_norm 3
  refine ⟨4 * A₀ * A₀, fun i j ↦ ⟨contDiffOn_cdiv isOpen_compl_singleton
      ((contDiff_coord_complex i).mul (contDiff_coord_complex j)).contDiffOn
      (Complex.ofRealCLM.contDiff.comp (contDiff_norm_sq ℝ)).contDiffOn
      fun ξ hξ ↦ by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ),
    fun k hk ξ hξ ↦ ?_⟩⟩
  rw [show (fun x : Euclid3 ↦ ((x i : ℂ) * (x j : ℂ)) / ((‖x‖ ^ 2 : ℝ) : ℂ)) =
      fun x ↦ ((x i : ℂ) / (‖x‖ : ℂ)) * ((x j : ℂ) / (‖x‖ : ℂ)) from
    funext fun x ↦ by rw [Complex.ofReal_pow, sq, div_mul_div_comm]]
  exact (mihlin_two_mul hξ A₀.coe_nonneg A₀.coe_nonneg (hA₀ i).1 (hA₀ j).1
    (fun m hm ↦ (hA₀ i).2 m hm ξ hξ) (fun m hm ↦ (hA₀ j).2 m hm ξ hξ) k hk).trans_eq
    (by simp only [NNReal.coe_mul, NNReal.coe_ofNat])

/-- Uniform-in-$\lambda$ order-$2$ Mihlin bound for $\xi_i \xi_j / (\lambda + \|\xi\|^2)$. -/
theorem exists_mihlin_resolvent_hessian_euclid3 :
    ∃ A : ℝ≥0, ∀ (lam : ℂ), 0 < lam.re → ∀ (i j : Fin 3),
      ContDiff ℝ ∞ (fun ξ : Euclid3 ↦ ((ξ i : ℂ) * (ξ j : ℂ)) / (lam + ((‖ξ‖ ^ 2 : ℝ) : ℂ))) ∧
      ∀ k ≤ 2, ∀ ξ : Euclid3, ξ ≠ 0 → ‖iteratedFDeriv ℝ k
          (fun ξ : Euclid3 ↦ ((ξ i : ℂ) * (ξ j : ℂ)) / (lam + ((‖ξ‖ ^ 2 : ℝ) : ℂ))) ξ‖ ≤
        A / ‖ξ‖ ^ k := by
  obtain ⟨A₀, hA₀⟩ := mihlin_coord_div_muC 3
  refine ⟨4 * A₀ * A₀, fun lam hlam i j ↦ ⟨contDiff_cdiv
      ((contDiff_coord_complex i).mul (contDiff_coord_complex j))
      (contDiff_lam_add_norm_sq lam) (lam_add_norm_sq_ne_zero hlam), fun k hk ξ hξ ↦ ?_⟩⟩
  rw [show (fun x : Euclid3 ↦ ((x i : ℂ) * (x j : ℂ)) / (lam + ((‖x‖ ^ 2 : ℝ) : ℂ))) =
      fun x ↦ ((x i : ℂ) / muC lam (‖x‖ : ℂ)) * ((x j : ℂ) / muC lam (‖x‖ : ℂ)) from
    funext fun x ↦ by rw [div_mul_div_comm, ← sq, muC_sq hlam, add_comm]]
  exact (mihlin_two_mul hξ A₀.coe_nonneg A₀.coe_nonneg (hA₀ lam hlam i).1.contDiffOn
    (hA₀ lam hlam j).1.contDiffOn (fun m hm ↦ (hA₀ lam hlam i).2 m hm ξ hξ)
    (fun m hm ↦ (hA₀ lam hlam j).2 m hm ξ hξ) k hk).trans_eq
    (by simp only [NNReal.coe_mul, NNReal.coe_ofNat])

/-- Uniform-in-$\lambda$ order-$2$ Mihlin bound for $\xi_i / (\lambda + \|\xi\|^2)$
(scaling as $\|\lambda\|^{-1/2}$). -/
theorem exists_mihlin_resolvent_grad_euclid3 : ∃ A : ℝ≥0, ∀ (lam : ℂ), 0 < lam.re → ∀ (i : Fin 3),
    ContDiff ℝ ∞ (fun ξ : Euclid3 ↦ (ξ i : ℂ) / (lam + ((‖ξ‖ ^ 2 : ℝ) : ℂ))) ∧
    ∀ k ≤ 2, ∀ ξ : Euclid3, ξ ≠ 0 →
      ‖iteratedFDeriv ℝ k (fun ξ : Euclid3 ↦ (ξ i : ℂ) / (lam + ((‖ξ‖ ^ 2 : ℝ) : ℂ))) ξ‖ ≤
        (A / Real.sqrt ‖lam‖) / ‖ξ‖ ^ k := by
  obtain ⟨A₀, hA₀⟩ := mihlin_coord_div_muC 3
  refine ⟨4 * A₀ * 5, fun lam hlam i ↦ ⟨contDiff_cdiv (contDiff_coord_complex i)
    (contDiff_lam_add_norm_sq lam) (lam_add_norm_sq_ne_zero hlam), fun k hk ξ hξ ↦ ?_⟩⟩
  have hs := mihlin_sqrt_div_muC (V := Euclid3) hlam
  have hs0 : complexSqrt lam ≠ 0 := by rw [complexSqrt]; exact Complex.exp_ne_zero _
  have hsn : ‖complexSqrt lam‖ = Real.sqrt ‖lam‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (complexSqrt lam)), ← norm_pow, complexSqrt_sq hlam]
  let g : Euclid3 → ℂ := fun x ↦
    ((x i : ℂ) / muC lam (‖x‖ : ℂ)) * (complexSqrt lam / muC lam (‖x‖ : ℂ))
  rw [show (fun x : Euclid3 ↦ (x i : ℂ) / (lam + ((‖x‖ ^ 2 : ℝ) : ℂ))) =
      (complexSqrt lam)⁻¹ • g from funext fun x ↦ by
    dsimp only [g, Pi.smul_apply]; rw [smul_eq_mul, div_mul_div_comm, ← sq, muC_sq hlam, add_comm]
    field_simp [hs0, lam_add_norm_sq_ne_zero hlam x]]
  rw [iteratedFDeriv_const_smul_apply ((((hA₀ lam hlam i).1.mul hs.1).of_le
    (by exact_mod_cast le_top)).contDiffAt), norm_smul, norm_inv, hsn]
  exact (mul_le_mul_of_nonneg_left (mihlin_two_mul hξ A₀.coe_nonneg (by norm_num : (0 : ℝ) ≤ 5)
    (hA₀ lam hlam i).1.contDiffOn hs.1.contDiffOn (fun m hm ↦ (hA₀ lam hlam i).2 m hm ξ hξ)
    (fun m hm ↦ hs.2 m hm ξ hξ) k hk) (by positivity)).trans_eq
    (by simp only [NNReal.coe_mul, NNReal.coe_ofNat]; ring)

/-- Order-$2$ Mihlin bound for the 2D Riesz transforms $\xi' \mapsto \xi'_i / \|\xi'\|$. -/
theorem exists_mihlin_riesz_euclid2 : ∃ A : ℝ≥0, ∀ i : Fin 2,
    ContDiffOn ℝ ∞ (fun ξ' : Euc2 ↦ (ξ' i : ℂ) / (‖ξ'‖ : ℂ)) {0}ᶜ ∧
    ∀ k ≤ 2, ∀ ξ' : Euc2, ξ' ≠ 0 →
      ‖iteratedFDeriv ℝ k (fun ξ' : Euc2 ↦ (ξ' i : ℂ) / (‖ξ'‖ : ℂ)) ξ'‖ ≤ A / ‖ξ'‖ ^ k :=
  exists_mihlin_coord_div_norm 2

/-- Uniform-in-$\lambda$ order-$2$ Mihlin bound for $\|\xi'\| / \mu(\lambda, \xi')$. -/
theorem exists_mihlin_norm_div_stokesMu_euclid2 : ∃ A : ℝ≥0, ∀ (lam : ℂ), 0 < lam.re →
    ContDiffOn ℝ ∞ (fun ξ' : Euc2 ↦ (‖ξ'‖ : ℂ) / stokesMu lam ξ') {0}ᶜ ∧
    ∀ k ≤ 2, ∀ ξ' : Euc2, ξ' ≠ 0 →
      ‖iteratedFDeriv ℝ k (fun ξ' : Euc2 ↦ (‖ξ'‖ : ℂ) / stokesMu lam ξ') ξ'‖ ≤ A / ‖ξ'‖ ^ k :=
  ⟨5, fun _ hlam ↦ let h := mihlin_norm_div_muC (V := Euc2) hlam
    ⟨h.1, fun k hk ξ' hξ' ↦ by dsimp only [stokesMu]; exact h.2 k hk ξ' hξ'⟩⟩

/-- Uniform-in-$\lambda$ order-$2$ Mihlin bound for $\xi'_i / \mu(\lambda, \xi')$. -/
theorem exists_mihlin_coord_div_stokesMu_euclid2 :
    ∃ A : ℝ≥0, ∀ (lam : ℂ), 0 < lam.re → ∀ i : Fin 2,
      ContDiff ℝ ∞ (fun ξ' : Euc2 ↦ (ξ' i : ℂ) / stokesMu lam ξ') ∧
      ∀ k ≤ 2, ∀ ξ' : Euc2, ξ' ≠ 0 →
        ‖iteratedFDeriv ℝ k (fun ξ' : Euc2 ↦ (ξ' i : ℂ) / stokesMu lam ξ') ξ'‖ ≤
          A / ‖ξ'‖ ^ k := mihlin_coord_div_muC 2

/-- Uniform-in-$\lambda$ order-$2$ Mihlin bounds for $\|\xi'\|/(\mu+\|\xi'\|)$ and
$\mu/(\mu+\|\xi'\|)$. -/
theorem exists_mihlin_stokesMu_add_norm_ratios_euclid2 : ∃ A : ℝ≥0, ∀ (lam : ℂ), 0 < lam.re →
    ContDiffOn ℝ ∞ (fun ξ' : Euc2 ↦ (‖ξ'‖ : ℂ) / (stokesMu lam ξ' + (‖ξ'‖ : ℂ))) {0}ᶜ ∧
    ContDiffOn ℝ ∞ (fun ξ' : Euc2 ↦ stokesMu lam ξ' / (stokesMu lam ξ' + (‖ξ'‖ : ℂ))) {0}ᶜ ∧
    ∀ k ≤ 2, ∀ ξ' : Euc2, ξ' ≠ 0 →
      ‖iteratedFDeriv ℝ k (fun ξ' : Euc2 ↦ (‖ξ'‖ : ℂ) / (stokesMu lam ξ' + (‖ξ'‖ : ℂ))) ξ'‖ ≤
        A / ‖ξ'‖ ^ k ∧
      ‖iteratedFDeriv ℝ k
          (fun ξ' : Euc2 ↦ stokesMu lam ξ' / (stokesMu lam ξ' + (‖ξ'‖ : ℂ))) ξ'‖ ≤
        A / ‖ξ'‖ ^ k := by
  refine ⟨7, fun lam hlam ↦ ?_⟩
  have hsum_ne : ∀ ξ' : Euc2, stokesMu lam ξ' + (‖ξ'‖ : ℂ) ≠ 0 := fun ξ' h ↦ by
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at this
    linarith [re_stokesMu_pos hlam ξ', norm_nonneg ξ']
  have hden := (contDiff_stokesMu hlam).contDiffOn.add contDiffOn_norm_complex
  have hμ_sm := contDiffOn_cdiv isOpen_compl_singleton (contDiff_stokesMu hlam).contDiffOn hden
    fun x _ ↦ hsum_ne x
  refine ⟨contDiffOn_cdiv isOpen_compl_singleton contDiffOn_norm_complex hden fun x _ ↦ hsum_ne x,
    hμ_sm, fun k hk ξ' hξ' ↦ ?_⟩
  have hr : 0 < ‖ξ'‖ := norm_pos_iff.mpr hξ'
  obtain ⟨_, h1w, h2w⟩ := muC_deriv_bounds hlam hr
  let w : ℂ → ℂ := fun z ↦ z / muC lam z
  have h1re : 1 ≤ (1 + w (‖ξ'‖ : ℂ)).re := by
    dsimp only [w]; rw [Complex.add_re, Complex.one_re, Complex.div_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, zero_div, add_zero]
    have hre : 0 < (muC lam (‖ξ'‖ : ℂ)).re := re_stokesMu_pos hlam ξ'
    linarith [div_nonneg (mul_nonneg hr.le hre.le) (Complex.normSq_nonneg (muC lam (‖ξ'‖ : ℂ)))]
  have h1n : 1 ≤ ‖1 + w (‖ξ'‖ : ℂ)‖ := h1re.trans (Complex.re_le_norm _)
  have h1ev : ∀ᶠ u : ℂ in 𝓝 (w (‖ξ'‖ : ℂ)), 1 + u ≠ 0 :=
    (isOpen_ne.preimage (continuous_const.add continuous_id)).mem_nhds
      (fun h ↦ by have := congrArg Complex.re h; simp at this
                  rw [Complex.add_re, Complex.one_re] at h1re; linarith)
  have hH₁ : ∀ᶠ u : ℂ in 𝓝 (w (‖ξ'‖ : ℂ)), HasDerivAt (fun t ↦ (1 + t)⁻¹) (-(1 + u) ^ 2)⁻¹ u :=
    h1ev.mono fun u hu ↦ (((hasDerivAt_id' u).const_add 1).inv hu).congr_deriv
      (by field_simp [hu])
  have hH₂ : HasDerivAt (fun t ↦ (-(1 + t) ^ 2)⁻¹) (2 / (1 + w (‖ξ'‖ : ℂ)) ^ 3) (w (‖ξ'‖ : ℂ)) := by
    have h0 := h1ev.self_of_nhds
    have hsq : HasDerivAt (fun t : ℂ ↦ -((1 + t) ^ 2)) (-(2 * (1 + w (‖ξ'‖ : ℂ)))) (w (‖ξ'‖ : ℂ)) :=
      ((((hasDerivAt_id' (w (‖ξ'‖ : ℂ))).const_add (1 : ℂ)).fun_pow 2).fun_neg).congr_deriv
        (by simp)
    exact (hsq.inv (neg_ne_zero.mpr (pow_ne_zero 2 h0))).congr_deriv (by field_simp [h0])
  obtain ⟨hd0, hd1, hd2⟩ := norm_iteratedFDeriv_comp_radial_holo_le (w := w)
    (w₁ := fun z ↦ lam / muC lam z ^ 3) (A₁ := 1 / ‖ξ'‖) (A₂ := 3 / ‖ξ'‖ ^ 2) hξ' h1w h2w
    ((eventually_re_sq_add_pos ‖ξ'‖ hlam).mono fun _ hz ↦ hasDerivAt_div_muC hz)
    (hasDerivAt_div_muC_deriv hlam ‖ξ'‖) hH₁ hH₂
  have hμ_eq : (fun y : Euc2 ↦ stokesMu lam y / (stokesMu lam y + (‖y‖ : ℂ))) =
      fun y ↦ (1 + w (‖y‖ : ℂ))⁻¹ := funext fun y ↦ by
    dsimp only [w, stokesMu]; field_simp [muC_ne_zero lam (‖y‖ : ℂ), hsum_ne y]
  have hbd_μ : ∀ m ≤ 2, ‖iteratedFDeriv ℝ m (fun y : Euc2 ↦
      stokesMu lam y / (stokesMu lam y + (‖y‖ : ℂ))) ξ'‖ ≤ (7 : ℝ) / ‖ξ'‖ ^ m := by
    rw [hμ_eq]; intro m hm; interval_cases m
    · rw [pow_zero, div_one, hd0, norm_inv]; exact (inv_le_one_of_one_le₀ h1n).trans (by norm_num)
    · rw [pow_one]; refine hd1.trans ?_; rw [norm_inv, norm_neg, norm_pow]
      have h12 : (‖1 + w (‖ξ'‖ : ℂ)‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
      calc _ ≤ 1 * (1 / ‖ξ'‖) := by gcongr
        _ ≤ _ := by rw [one_mul]; gcongr; norm_num
    · refine hd2.trans ?_; rw [norm_div, Complex.norm_ofNat, norm_pow, norm_inv, norm_neg, norm_pow]
      have h12 : (‖1 + w (‖ξ'‖ : ℂ)‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
      have h13 : 2 / ‖1 + w (‖ξ'‖ : ℂ)‖ ^ 3 ≤ 2 :=
        (div_le_iff₀ (pow_pos (by linarith) 3)).mpr (by nlinarith [sq_nonneg ‖1 + w (‖ξ'‖ : ℂ)‖])
      calc _ ≤ 2 * (1 / ‖ξ'‖) ^ 2 + 1 * (3 / ‖ξ'‖ ^ 2 + 2 * (1 / ‖ξ'‖) / ‖ξ'‖) := by gcongr
        _ = 7 / ‖ξ'‖ ^ 2 := by field_simp [hr.ne']; ring
  refine ⟨?_, by simpa using hbd_μ k hk⟩
  rw [show (fun y : Euc2 ↦ (‖y‖ : ℂ) / (stokesMu lam y + (‖y‖ : ℂ))) =
      (fun _ ↦ (1 : ℂ)) + (-1 : ℂ) • (fun y ↦ stokesMu lam y / (stokesMu lam y + (‖y‖ : ℂ))) from
    funext fun y ↦ by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                      have hs := hsum_ne y; field_simp [hs]; ring]
  rcases k with _ | k'
  · simp only [pow_zero, div_one, norm_iteratedFDeriv_zero, NNReal.coe_ofNat, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, congrFun hμ_eq ξ']
    refine (norm_add_le _ _).trans ?_; rw [norm_one, norm_mul, norm_neg, norm_one, one_mul,
      norm_inv]; linarith [inv_le_one_of_one_le₀ h1n]
  · have hμ_at : ContDiffAt ℝ (k' + 1 : ℕ)
        (fun y ↦ stokesMu lam y / (stokesMu lam y + (‖y‖ : ℂ))) ξ' :=
      (hμ_sm.contDiffAt (isOpen_compl_singleton.mem_nhds hξ')).of_le (by exact_mod_cast le_top)
    have hsm : ContDiffAt ℝ (k' + 1 : ℕ)
        ((-1 : ℂ) • fun y ↦ stokesMu lam y / (stokesMu lam y + (‖y‖ : ℂ))) ξ' :=
      hμ_at.const_smul (-1 : ℂ)
    rw [iteratedFDeriv_add_apply contDiffAt_const hsm,
      iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k'), Pi.zero_apply, zero_add,
      iteratedFDeriv_const_smul_apply hμ_at, norm_smul, norm_neg, norm_one, one_mul]
    simpa using hbd_μ _ hk

/-- Multiplying any exponential-decay Mihlin symbol on $\mathbb{R}^2$ by $(x \|\xi'\|)^a$ yields
a uniform-in-$x$ order-$2$ Mihlin symbol. -/
theorem mihlin_pow_mul_of_exp_mihlin {x C : ℝ} (hx : 0 < x) (hC : 0 ≤ C) (a : ℕ)
    {f : Euc2 → ℂ} (hf : ContDiffOn ℝ ∞ f {0}ᶜ)
    (hf_bd : ∀ k ≤ 2, ∀ ξ' : Euc2, ξ' ≠ 0 →
      ‖iteratedFDeriv ℝ k f ξ'‖ ≤
        C * (1 + x * ‖ξ'‖) ^ (k + 1) * Real.exp (-(x * ‖ξ'‖)) / ‖ξ'‖ ^ k) :
    ContDiffOn ℝ ∞ (fun ξ' : Euc2 ↦ ((x * ‖ξ'‖ : ℝ) : ℂ) ^ a * f ξ') {0}ᶜ ∧
    ∀ k ≤ 2, ∀ ξ' : Euc2, ξ' ≠ 0 →
      ‖iteratedFDeriv ℝ k (fun ξ' : Euc2 ↦ ((x * ‖ξ'‖ : ℝ) : ℂ) ^ a * f ξ') ξ'‖ ≤
        (32 * (12 : ℝ) ^ a * (((a.factorial + (a + 3).factorial : ℕ) : ℝ)) * C) / ‖ξ'‖ ^ k := by
  have hp1_sm : ContDiffOn ℝ ∞ (fun ξ' : Euc2 ↦ ((x * ‖ξ'‖ : ℝ) : ℂ)) {0}ᶜ :=
    ((contDiffOn_const (c := (x : ℂ))).mul contDiffOn_norm_complex).congr
      fun _ _ ↦ by simp [Complex.ofReal_mul]
  have hp_sm : ∀ n : ℕ, ContDiffOn ℝ ∞ (fun ξ' : Euc2 ↦ ((x * ‖ξ'‖ : ℝ) : ℂ) ^ n) {0}ᶜ :=
    fun n ↦ hp1_sm.pow n
  refine ⟨(hp_sm a).mul hf, fun k hk ξ' hξ' ↦ ?_⟩
  have hr : 0 < ‖ξ'‖ := norm_pos_iff.mpr hξ'; set u : ℝ := x * ‖ξ'‖
  have hu : 0 < u := mul_pos hx hr
  have hp1_bd : ∀ m ≤ 2, ‖iteratedFDeriv ℝ m (fun y : Euc2 ↦ ((x * ‖y‖ : ℝ) : ℂ)) ξ'‖ ≤
      (3 * u) / ‖ξ'‖ ^ m := fun m hm ↦ by
    rw [show (fun y : Euc2 ↦ ((x * ‖y‖ : ℝ) : ℂ)) = fun y ↦ ((x : ℂ) * (‖y‖ : ℂ)) from
      funext fun y ↦ by simp [Complex.ofReal_mul]]
    exact mihlin_two_of_radial_holo (F := fun z : ℂ ↦ (x : ℂ) * z) (F₁ := fun _ ↦ (x : ℂ))
      (F₂ := 0) (B₀ := u) (B₁ := u) (B₂ := 0) (B := 3 * u) hξ' hm
      (Eventually.of_forall fun z ↦ by simpa using (hasDerivAt_id' z).const_mul (x : ℂ))
      (hasDerivAt_const _ _) (by rw [norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hx.le, Real.norm_of_nonneg hr.le])
      (by rw [Complex.norm_real, Real.norm_of_nonneg hx.le, le_div_iff₀ hr]) (by simp)
      (by linarith) (by linarith) (by linarith)
  have hp_bd : ∀ n : ℕ, ∀ m ≤ 2,
      ‖iteratedFDeriv ℝ m (fun y : Euc2 ↦ ((x * ‖y‖ : ℝ) : ℂ) ^ n) ξ'‖ ≤
        ((12 : ℝ) ^ n * u ^ n) / ‖ξ'‖ ^ m := by
    intro n; induction n with
    | zero =>
      intro m _; simp only [pow_zero, one_mul]; rcases m with _ | m'
      · simp [norm_iteratedFDeriv_zero]
      · simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m')]
    | succ n ih =>
      intro m hm
      rw [show (fun y : Euc2 ↦ ((x * ‖y‖ : ℝ) : ℂ) ^ (n + 1)) =
          fun y ↦ ((x * ‖y‖ : ℝ) : ℂ) * ((x * ‖y‖ : ℝ) : ℂ) ^ n from funext fun _ ↦ pow_succ' _ n]
      exact (mihlin_two_mul hξ' (by positivity : (0 : ℝ) ≤ 3 * u)
        (by positivity : (0 : ℝ) ≤ (12 : ℝ) ^ n * u ^ n) hp1_sm (hp_sm n) hp1_bd ih m hm).trans_eq
        (by rw [pow_succ, pow_succ]; ring)
  refine (norm_iteratedFDeriv_mul_le_compl_zero hξ' (hp_sm a) hf k).trans <|
    (Finset.sum_le_sum (g := fun i ↦ (k.choose i : ℝ) *
      (8 * (12 : ℝ) ^ a * (((a.factorial + (a + 3).factorial : ℕ) : ℝ)) * C / ‖ξ'‖ ^ k))
      fun i hi ↦ ?_).trans ((sum_choose_le_four hk (by positivity)).trans_eq (by ring))
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow3 : (1 + u) ^ (k - i + 1) ≤ (1 + u) ^ 3 := pow_le_pow_right₀ (by linarith) (by omega)
  have hu3 : u ^ a * (1 + u) ^ 3 * Real.exp (-u) ≤
      8 * (((a.factorial + (a + 3).factorial : ℕ) : ℝ)) := by
    have hcube : (1 + u) ^ 3 ≤ 8 * (1 + u ^ 3) := by
      nlinarith [show 0 ≤ (u - 1) ^ 2 * (7 * u + 7) by positivity]
    calc _ ≤ u ^ a * (8 * (1 + u ^ 3)) * Real.exp (-u) := by gcongr
      _ = 8 * (u ^ a * Real.exp (-u) + u ^ (a + 3) * Real.exp (-u)) := by rw [pow_add]; ring
      _ ≤ 8 * ((a.factorial : ℝ) + ((a + 3).factorial : ℝ)) := by
            gcongr; exacts [pow_mul_exp_neg_le a hu.le, pow_mul_exp_neg_le (a + 3) hu.le]
      _ = _ := by push_cast; ring
  calc _ ≤ (k.choose i : ℝ) * (((12 : ℝ) ^ a * u ^ a) / ‖ξ'‖ ^ i) *
          (C * (1 + u) ^ 3 * Real.exp (-u) / ‖ξ'‖ ^ (k - i)) := by
        gcongr
        · exact hp_bd a i (hik.trans hk)
        · exact (hf_bd (k - i) ((Nat.sub_le k i).trans hk) ξ' hξ').trans (by gcongr)
    _ = (k.choose i : ℝ) * (((12 : ℝ) ^ a * C *
          (u ^ a * (1 + u) ^ 3 * Real.exp (-u))) / ‖ξ'‖ ^ k) := by
        rw [mul_assoc, div_mul_div_comm, ← pow_add, Nat.add_sub_of_le hik]; ring
    _ ≤ (k.choose i : ℝ) * (((12 : ℝ) ^ a * C *
          (8 * (((a.factorial + (a + 3).factorial : ℕ) : ℝ)))) / ‖ξ'‖ ^ k) := by gcongr
    _ = _ := by ring

private lemma x_muC_deriv_data {x : ℝ} (hx : 0 < x) {lam : ℂ} (hlam : 0 < lam.re) {ξ' : Euc2}
    (hξ' : ξ' ≠ 0) :
    ‖(x : ℂ) * ((‖ξ'‖ : ℂ) / muC lam (‖ξ'‖ : ℂ))‖ ≤ x ∧
    ‖(x : ℂ) * (lam / muC lam (‖ξ'‖ : ℂ) ^ 3)‖ ≤ x / ‖ξ'‖ ∧
    (∀ᶠ z in 𝓝 (‖ξ'‖ : ℂ), HasDerivAt (fun t ↦ (x : ℂ) * muC lam t)
      ((x : ℂ) * (z / muC lam z)) z) ∧
    HasDerivAt (fun t ↦ (x : ℂ) * (t / muC lam t))
      ((x : ℂ) * (lam / muC lam (‖ξ'‖ : ℂ) ^ 3)) (‖ξ'‖ : ℂ) := by
  obtain ⟨hrm, hlm, _⟩ := muC_deriv_bounds hlam (norm_pos_iff.mpr hξ')
  exact ⟨by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le]; nlinarith,
    by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le]
       exact (mul_le_mul_of_nonneg_left hlm hx.le).trans_eq (mul_one_div x ‖ξ'‖),
    (eventually_re_sq_add_pos ‖ξ'‖ hlam).mono fun _ hz ↦ (hasDerivAt_muC hz).const_mul (x : ℂ),
    (hasDerivAt_div_muC (re_ofReal_sq_add_pos ‖ξ'‖ hlam)).const_mul (x : ℂ)⟩
private lemma exp_neg_radial_bound {x C : ℝ} (hx : 0 < x) {w w₁ : ℂ → ℂ} {w₂ : ℂ} {A₁ A₂ : ℝ}
    {ξ' : Euc2} (hξ' : ξ' ≠ 0) (hA₁ : ‖w₁ (‖ξ'‖ : ℂ)‖ ≤ A₁) (hA₂ : ‖w₂‖ ≤ A₂)
    (hw₁ : ∀ᶠ z in 𝓝 (‖ξ'‖ : ℂ), HasDerivAt w (w₁ z) z) (hw₂ : HasDerivAt w₁ w₂ (‖ξ'‖ : ℂ))
    (hEn : ‖Complex.exp (-w (‖ξ'‖ : ℂ))‖ ≤ Real.exp (-(x * ‖ξ'‖)))
    (h1 : A₁ * ‖ξ'‖ ≤ C * (1 + x * ‖ξ'‖) ^ 2)
    (h2 : (A₁ ^ 2 + (A₂ + 2 * A₁ / ‖ξ'‖)) * ‖ξ'‖ ^ 2 ≤ C * (1 + x * ‖ξ'‖) ^ 3)
    (hC1 : 1 ≤ C) {k : ℕ} (hk : k ≤ 2) :
    ‖iteratedFDeriv ℝ k (fun y : Euc2 ↦ Complex.exp (-w (‖y‖ : ℂ))) ξ'‖ ≤
      C * (1 + x * ‖ξ'‖) ^ (k + 1) * Real.exp (-(x * ‖ξ'‖)) / ‖ξ'‖ ^ k := by
  have hr := norm_pos_iff.mpr hξ'; set u := x * ‖ξ'‖; have hu := mul_pos hx hr
  have hH₁ : ∀ z : ℂ, HasDerivAt (fun t ↦ Complex.exp (-t)) (-Complex.exp (-z)) z := fun z ↦ by
    simpa using (hasDerivAt_id' z).fun_neg.cexp
  have hH₂ : HasDerivAt (fun t ↦ -Complex.exp (-t)) (Complex.exp (-w (‖ξ'‖ : ℂ))) (w (‖ξ'‖ : ℂ)) :=
    by simpa using (hH₁ (w (‖ξ'‖ : ℂ))).fun_neg
  obtain ⟨hd0, hd1, hd2⟩ := norm_iteratedFDeriv_comp_radial_holo_le hξ' hA₁ hA₂ hw₁ hw₂
    (Eventually.of_forall hH₁) hH₂
  have hA₁_nn := (norm_nonneg _).trans hA₁; have hA₂_nn := (norm_nonneg _).trans hA₂
  interval_cases k
  · simp only [pow_zero, zero_add, pow_one, div_one]; rw [hd0]
    exact hEn.trans (le_mul_of_one_le_left (Real.exp_pos (-u)).le (by nlinarith))
  · rw [pow_one]; refine hd1.trans ?_; rw [norm_neg, le_div_iff₀ hr]
    calc _ ≤ Real.exp (-u) * (A₁ * ‖ξ'‖) := by rw [mul_assoc]; gcongr
      _ ≤ Real.exp (-u) * (C * (1 + u) ^ 2) := by gcongr
      _ = _ := by ring
  · refine hd2.trans ?_; rw [norm_neg, le_div_iff₀ (sq_pos_of_pos hr)]
    calc _ ≤ (Real.exp (-u) * A₁ ^ 2 + Real.exp (-u) * (A₂ + 2 * A₁ / ‖ξ'‖)) * ‖ξ'‖ ^ 2 := by gcongr
      _ = ((A₁ ^ 2 + (A₂ + 2 * A₁ / ‖ξ'‖)) * ‖ξ'‖ ^ 2) * Real.exp (-u) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

/-- Exponential-decay order-$2$ Mihlin bound for $e^{-x \|\xi'\|}$ ($x > 0$). -/
theorem exists_mihlin_exp_neg_norm_euclid2 : ∃ C : ℝ≥0, ∀ {x : ℝ}, 0 < x →
    ContDiffOn ℝ ∞ (fun ξ' : Euc2 ↦ Complex.exp (-(x : ℂ) * (‖ξ'‖ : ℂ))) {0}ᶜ ∧
    ∀ k ≤ 2, ∀ ξ' : Euc2, ξ' ≠ 0 →
      ‖iteratedFDeriv ℝ k (fun ξ' : Euc2 ↦ Complex.exp (-(x : ℂ) * (‖ξ'‖ : ℂ))) ξ'‖ ≤
        C * (1 + x * ‖ξ'‖) ^ (k + 1) * Real.exp (-(x * ‖ξ'‖)) / ‖ξ'‖ ^ k := by
  refine ⟨3, fun {x} hx ↦ ⟨contDiff_cexp.comp_contDiffOn
    ((contDiffOn_const (c := -(x : ℂ))).mul contDiffOn_norm_complex), fun k hk ξ' hξ' ↦ ?_⟩⟩
  have hr := norm_pos_iff.mpr hξ'; set u := x * ‖ξ'‖; have hu := mul_pos hx hr
  rw [show (fun y : Euc2 ↦ Complex.exp (-(x : ℂ) * (‖y‖ : ℂ))) =
      fun y ↦ Complex.exp (-((x : ℂ) * (‖y‖ : ℂ))) from funext fun _ ↦ by ring_nf]
  refine exp_neg_radial_bound (C := (3 : ℝ)) (w := fun z ↦ (x : ℂ) * z) (w₁ := fun _ ↦ (x : ℂ))
    (w₂ := 0) (A₁ := x) (A₂ := 0) hx hξ' (by rw [Complex.norm_real, Real.norm_of_nonneg hx.le])
    (by simp) (Eventually.of_forall fun z ↦ by simpa using (hasDerivAt_id' z).const_mul (x : ℂ))
    (hasDerivAt_const _ _) (by rw [Complex.norm_exp]; simp [Complex.mul_re])
    (by change u ≤ 3 * (1 + u) ^ 2; nlinarith) ?_ (by norm_num) hk
  calc _ = u ^ 2 + 2 * u := by dsimp only [u]; field_simp [hr.ne']; ring
    _ ≤ _ := by change u ^ 2 + 2 * u ≤ 3 * (1 + u) ^ 3; nlinarith [sq_nonneg u]

/-- Exponential-decay order-$2$ Mihlin bound for $e^{-x \mu(\lambda, \xi')}$. -/
theorem exists_mihlin_exp_neg_stokesMu_euclid2 :
    ∃ C : ℝ≥0, ∀ {x : ℝ}, 0 < x → ∀ {lam : ℂ}, 0 < lam.re →
      ContDiff ℝ ∞ (fun ξ' : Euc2 ↦ Complex.exp (-(x : ℂ) * stokesMu lam ξ')) ∧
      ∀ k ≤ 2, ∀ ξ' : Euc2, ξ' ≠ 0 →
        ‖iteratedFDeriv ℝ k (fun ξ' : Euc2 ↦ Complex.exp (-(x : ℂ) * stokesMu lam ξ')) ξ'‖ ≤
          C * (1 + x * ‖ξ'‖) ^ (k + 1) * Real.exp (-(x * ‖ξ'‖)) / ‖ξ'‖ ^ k := by
  refine ⟨4, fun {x} hx {lam} hlam ↦ ⟨contDiff_cexp.comp
    ((contDiff_const (c := -(x : ℂ))).mul (contDiff_stokesMu hlam)), fun k hk ξ' hξ' ↦ ?_⟩⟩
  have hr := norm_pos_iff.mpr hξ'; set u := x * ‖ξ'‖; have hu := mul_pos hx hr
  obtain ⟨hA₁, hA₂, hw₁, hw₂⟩ := x_muC_deriv_data hx hlam hξ'
  rw [show (fun y : Euc2 ↦ Complex.exp (-(x : ℂ) * stokesMu lam y)) =
      fun y ↦ Complex.exp (-((x : ℂ) * muC lam (‖y‖ : ℂ))) from funext fun _ ↦ by
        dsimp only [stokesMu]; ring_nf]
  refine exp_neg_radial_bound (C := (4 : ℝ)) hx hξ' hA₁ hA₂ hw₁ hw₂ ?_
    (by change u ≤ 4 * (1 + u) ^ 2; nlinarith) ?_ (by norm_num) hk
  · rw [Complex.norm_exp]; simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact Real.exp_le_exp.mpr (by nlinarith [(muC_real_bounds hlam ‖ξ'‖).1])
  · calc _ = u ^ 2 + 3 * u := by dsimp only [u]; field_simp [hr.ne']; ring
      _ ≤ _ := by change u ^ 2 + 3 * u ≤ 4 * (1 + u) ^ 3; nlinarith [sq_nonneg u]

/-- Uniform-in-$(x, \lambda)$ order-$2$ Mihlin bounds for $(x\mu)e^{-x\mu}$ and
$(x\mu)^2 e^{-x\mu}$. -/
theorem exists_mihlin_stokesMu_mul_exp_neg_stokesMu_euclid2 :
    ∃ A : ℝ≥0, ∀ {x : ℝ}, 0 < x → ∀ {lam : ℂ}, 0 < lam.re → ContDiff ℝ ∞ (fun ξ' : Euc2 ↦
        ((x : ℂ) * stokesMu lam ξ') * Complex.exp (-(x : ℂ) * stokesMu lam ξ')) ∧
      ContDiff ℝ ∞ (fun ξ' : Euc2 ↦
        ((x : ℂ) * stokesMu lam ξ') ^ 2 * Complex.exp (-(x : ℂ) * stokesMu lam ξ')) ∧
      ∀ k ≤ 2, ∀ ξ' : Euc2, ξ' ≠ 0 → ‖iteratedFDeriv ℝ k (fun ξ' : Euc2 ↦
          ((x : ℂ) * stokesMu lam ξ') * Complex.exp (-(x : ℂ) * stokesMu lam ξ')) ξ'‖ ≤
          A / ‖ξ'‖ ^ k ∧ ‖iteratedFDeriv ℝ k (fun ξ' : Euc2 ↦
          ((x : ℂ) * stokesMu lam ξ') ^ 2 * Complex.exp (-(x : ℂ) * stokesMu lam ξ')) ξ'‖ ≤
          A / ‖ξ'‖ ^ k := by
  have h1 : ∀ {x : ℝ}, 0 < x → ∀ {lam : ℂ}, 0 < lam.re → ContDiff ℝ ∞ (fun ξ' : Euc2 ↦
        ((x : ℂ) * stokesMu lam ξ') * Complex.exp (-(x : ℂ) * stokesMu lam ξ')) ∧
      ∀ k ≤ 2, ∀ ξ' : Euc2, ξ' ≠ 0 → ‖iteratedFDeriv ℝ k (fun ξ' : Euc2 ↦
          ((x : ℂ) * stokesMu lam ξ') * Complex.exp (-(x : ℂ) * stokesMu lam ξ')) ξ'‖ ≤
          (94 : ℝ) / ‖ξ'‖ ^ k := fun {x} hx {lam} hlam ↦ by
    refine ⟨((contDiff_const (c := (x : ℂ))).mul (contDiff_stokesMu hlam)).mul
        (contDiff_cexp.comp ((contDiff_const (c := -(x : ℂ))).mul (contDiff_stokesMu hlam))),
      fun k hk ξ' hξ' ↦ ?_⟩
    have hr := norm_pos_iff.mpr hξ'; obtain ⟨hre_lt, habs, _, hsec⟩ := muC_real_bounds hlam ‖ξ'‖
    set v := x * (muC lam (‖ξ'‖ : ℂ)).re; have hv := mul_pos hx (hr.trans hre_lt)
    have hsq2 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    have hxμ : x * ‖muC lam (‖ξ'‖ : ℂ)‖ ≤ 2 * v := by dsimp only [v]; nlinarith [hr.trans hre_lt]
    have hxr : x * ‖ξ'‖ ≤ 2 * v := by nlinarith [hxμ, abs_of_pos hr ▸ habs]
    have hH₁ : ∀ z : ℂ, HasDerivAt (fun t ↦ t * Complex.exp (-t)) ((1 - z) * Complex.exp (-z)) z :=
      fun z ↦ by convert (hasDerivAt_id' z).fun_mul (hasDerivAt_id' z).fun_neg.cexp using 1; ring
    have hH₂ : HasDerivAt (fun t ↦ (1 - t) * Complex.exp (-t))
        (((x : ℂ) * muC lam (‖ξ'‖ : ℂ) - 2) * Complex.exp (-((x : ℂ) * muC lam (‖ξ'‖ : ℂ))))
        ((x : ℂ) * muC lam (‖ξ'‖ : ℂ)) := by
      convert ((hasDerivAt_id' _).const_sub 1).fun_mul (hasDerivAt_id' _).fun_neg.cexp using 1; ring
    obtain ⟨hA₁, hA₂, hw₁, hw₂⟩ := x_muC_deriv_data hx hlam hξ'
    obtain ⟨hd0, hd1, hd2⟩ := norm_iteratedFDeriv_comp_radial_holo_le hξ' hA₁ hA₂ hw₁ hw₂
      (Eventually.of_forall hH₁) hH₂
    have hEn : ‖Complex.exp (-((x : ℂ) * muC lam (‖ξ'‖ : ℂ)))‖ = Real.exp (-v) := by
      rw [Complex.norm_exp]; simp [v, Complex.mul_re]
    have h1x : ‖1 - (x : ℂ) * muC lam (‖ξ'‖ : ℂ)‖ ≤ 1 + 2 * v := (norm_sub_le _ _).trans (by
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le]; linarith)
    have hx2 : ‖(x : ℂ) * muC lam (‖ξ'‖ : ℂ) - 2‖ ≤ 2 + 2 * v := (norm_sub_le _ _).trans (by
      rw [Complex.norm_ofNat, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le]; linarith)
    have he1 := pow_mul_exp_neg_le 1 hv.le; have he2 := pow_mul_exp_neg_le 2 hv.le
    have he3 := pow_mul_exp_neg_le 3 hv.le; norm_num [Nat.factorial] at he1 he2 he3
    rw [show (fun y ↦ ((x : ℂ) * stokesMu lam y) * Complex.exp (-(x : ℂ) * stokesMu lam y)) =
        fun y ↦ ((x : ℂ) * muC lam (‖y‖ : ℂ)) * Complex.exp (-((x : ℂ) * muC lam (‖y‖ : ℂ))) from
      funext fun _ ↦ by dsimp only [stokesMu]; ring_nf]
    interval_cases k
    · rw [pow_zero, div_one, hd0, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le,
        hEn]; nlinarith [Real.exp_pos (-v)]
    · rw [pow_one]; refine hd1.trans ?_; rw [norm_mul, hEn, le_div_iff₀ hr]
      calc _ ≤ (1 + 2 * v) * Real.exp (-v) * (x * ‖ξ'‖) := by rw [mul_assoc]; gcongr
        _ ≤ (1 + 2 * v) * Real.exp (-v) * (2 * v) := by gcongr
        _ = 2 * (v * Real.exp (-v)) + 4 * (v ^ 2 * Real.exp (-v)) := by ring
        _ ≤ 94 := by linarith
    · refine hd2.trans ?_; rw [norm_mul, norm_mul, hEn, le_div_iff₀ (sq_pos_of_pos hr)]
      calc _ ≤ ((2 + 2 * v) * Real.exp (-v) * x ^ 2 +
              (1 + 2 * v) * Real.exp (-v) * (x / ‖ξ'‖ + 2 * x / ‖ξ'‖)) * ‖ξ'‖ ^ 2 := by gcongr
        _ = ((x * ‖ξ'‖) ^ 2 * (2 + 2 * v) + 3 * (x * ‖ξ'‖) * (1 + 2 * v)) * Real.exp (-v) := by
              field_simp [hr.ne']; ring
        _ ≤ ((2 * v) ^ 2 * (2 + 2 * v) + 3 * (2 * v) * (1 + 2 * v)) * Real.exp (-v) := by gcongr
        _ = 6 * (v * Real.exp (-v)) + 20 * (v ^ 2 * Real.exp (-v)) +
              8 * (v ^ 3 * Real.exp (-v)) := by ring
        _ ≤ 94 := by linarith
  refine ⟨141376, fun {x} hx {lam} hlam ↦ ?_⟩
  have hhalf := h1 (half_pos hx) hlam; have hfull := h1 hx hlam; let a : ℂ := ((x / 2 : ℝ) : ℂ)
  let h : Euc2 → ℂ := fun ξ' ↦ a * stokesMu lam ξ' * Complex.exp (-a * stokesMu lam ξ')
  have h2eq : (fun ξ' : Euc2 ↦
      ((x : ℂ) * stokesMu lam ξ') ^ 2 * Complex.exp (-(x : ℂ) * stokesMu lam ξ')) =
      fun ξ' ↦ ((2 : ℂ) • h) ξ' * ((2 : ℂ) • h) ξ' := funext fun ξ' ↦ by
    dsimp only [h, Pi.smul_apply]; rw [smul_eq_mul]
    have hmul2 : (2 : ℂ) * a = (x : ℂ) := by dsimp only [a]; push_cast; ring
    have hexp : Complex.exp (-a * stokesMu lam ξ') * Complex.exp (-a * stokesMu lam ξ') =
        Complex.exp (-(x : ℂ) * stokesMu lam ξ') := by
      rw [← Complex.exp_add]; congr 1; dsimp only [a]; push_cast; ring
    calc _ = ((2 : ℂ) * a * stokesMu lam ξ') ^ 2 * (Complex.exp (-a * stokesMu lam ξ') *
            Complex.exp (-a * stokesMu lam ξ')) := by rw [hmul2, hexp]
      _ = _ := by ring
  have h2h_sm : ContDiff ℝ ∞ ((2 : ℂ) • h) := contDiff_const.mul hhalf.1
  refine ⟨hfull.1, h2eq ▸ h2h_sm.mul h2h_sm, fun k hk ξ' hξ' ↦
    ⟨(hfull.2 k hk ξ' hξ').trans (by gcongr; norm_num), ?_⟩⟩
  rw [h2eq]
  have h2h_bd : ∀ m ≤ 2, ‖iteratedFDeriv ℝ m ((2 : ℂ) • h) ξ'‖ ≤ (188 : ℝ) / ‖ξ'‖ ^ m :=
    fun m hm ↦ by
      rw [iteratedFDeriv_const_smul_apply ((hhalf.1.of_le (by exact_mod_cast le_top)).contDiffAt),
        norm_smul, Complex.norm_ofNat]
      exact (mul_le_mul_of_nonneg_left (hhalf.2 m hm ξ' hξ') (by norm_num)).trans_eq (by ring)
  exact (mihlin_two_mul hξ' (by norm_num : (0 : ℝ) ≤ 188) (by norm_num : (0 : ℝ) ≤ 188)
    h2h_sm.contDiffOn h2h_sm.contDiffOn h2h_bd h2h_bd k hk).trans_eq (by norm_num)
private def phiExpDiv (w : ℂ) : ℂ := (Complex.exp w - 1) / w
private def phiExpDiv1 (w : ℂ) : ℂ := ((w - 1) * Complex.exp w + 1) / w ^ 2
private def phiExpDiv2 (w : ℂ) : ℂ := ((w ^ 2 - 2 * w + 2) * Complex.exp w - 2) / w ^ 3
private lemma norm_sub_of_hasDerivAt_pow_exp {w : ℂ} (hw : w.re < 0) (m : ℕ) {B : ℂ → ℂ}
    (hB : ∀ z : ℂ, HasDerivAt B (z ^ m * Complex.exp (z * w)) z) : ‖B 1 - B 0‖ ≤ 1 := by
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun t _ ↦ (hB (t : ℂ)).comp_ofReal) (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [← Complex.ofReal_one, ← Complex.ofReal_zero, ← hint]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun t ht ↦ ?_).trans_eq
    (by norm_num)
  rw [Set.uIoc_of_le zero_le_one] at ht
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1.le, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))
    (pow_nonneg ht.1.le m)).trans (by simpa using pow_le_one₀ ht.1.le ht.2)
private lemma phiExpDiv_derivs_and_bounds {w : ℂ} (hw : w.re < 0) :
    HasDerivAt phiExpDiv (phiExpDiv1 w) w ∧ HasDerivAt phiExpDiv1 (phiExpDiv2 w) w ∧
    ‖phiExpDiv w‖ ≤ 1 ∧ ‖phiExpDiv1 w‖ ≤ 1 ∧ ‖phiExpDiv2 w‖ ≤ 1 := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  refine ⟨(((Complex.hasDerivAt_exp w).sub_const 1).fun_div (hasDerivAt_id' w) hw0).congr_deriv
      (by dsimp only [phiExpDiv1]; field_simp [hw0]; ring),
    (((((hasDerivAt_id' w).sub_const 1).fun_mul (Complex.hasDerivAt_exp w)).add_const 1
      ).fun_div (hasDerivAt_pow 2 w) (pow_ne_zero 2 hw0)).congr_deriv
      (by dsimp only [phiExpDiv2]; simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
          field_simp [hw0]; ring), ?_, ?_, ?_⟩
  · rw [show phiExpDiv w = Complex.exp (1 * w) / w - Complex.exp (0 * w) / w by
      simp [phiExpDiv, sub_div]]
    exact norm_sub_of_hasDerivAt_pow_exp hw 0 fun z ↦ by
      convert (((hasDerivAt_id' z).mul_const w).cexp).div_const w using 1; field_simp [hw0]
  · rw [show phiExpDiv1 w = (1 * w - 1) * Complex.exp (1 * w) / w ^ 2 -
        (0 * w - 1) * Complex.exp (0 * w) / w ^ 2 by simp [phiExpDiv1]; ring]
    exact norm_sub_of_hasDerivAt_pow_exp hw 1 fun z ↦ by
      convert ((((hasDerivAt_id' z).mul_const w).sub_const 1).fun_mul
        ((hasDerivAt_id' z).mul_const w).cexp).div_const (w ^ 2) using 1; field_simp [hw0]; ring
  · rw [show phiExpDiv2 w = ((1 * w) ^ 2 - 2 * (1 * w) + 2) * Complex.exp (1 * w) / w ^ 3 -
        ((0 * w) ^ 2 - 2 * (0 * w) + 2) * Complex.exp (0 * w) / w ^ 3 by simp [phiExpDiv2, sub_div]]
    exact norm_sub_of_hasDerivAt_pow_exp hw 2 fun z ↦ by
      have hzw := (hasDerivAt_id' z).mul_const w
      convert ((((hzw.fun_pow 2).fun_sub (hzw.const_mul 2)).add_const 2).fun_mul hzw.cexp
        ).div_const (w ^ 3) using 1
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; field_simp [hw0]; ring

/-- Half-space Stokes difference-quotient symbol
$(e^{-x \mu(\lambda, \xi')} - e^{-x \|\xi'\|}) / (\mu(\lambda, \xi') - \|\xi'\|)$. -/
def stokesDiffQuot (x : ℝ) (lam : ℂ) (ξ' : Euc2) : ℂ :=
  (Complex.exp (-(x : ℂ) * stokesMu lam ξ') - Complex.exp (-(x : ℂ) * (‖ξ'‖ : ℂ))) /
    (stokesMu lam ξ' - (‖ξ'‖ : ℂ))

/-- Exponential-decay Mihlin bound for $x^{-1} \mathrm{stokesDiffQuot}(x, \lambda, \xi')$. -/
theorem exists_mihlin_stokesDiffQuot_euclid2 :
    ∃ C : ℝ≥0, ∀ {x : ℝ}, 0 < x → ∀ {lam : ℂ}, 0 < lam.re →
      ContDiffOn ℝ ∞ (fun ξ' : Euc2 ↦ (x : ℂ)⁻¹ * stokesDiffQuot x lam ξ') {0}ᶜ ∧
      ∀ k ≤ 2, ∀ ξ' : Euc2, ξ' ≠ 0 →
        ‖iteratedFDeriv ℝ k (fun ξ' : Euc2 ↦ (x : ℂ)⁻¹ * stokesDiffQuot x lam ξ') ξ'‖ ≤
          C * (1 + x * ‖ξ'‖) ^ (k + 1) * Real.exp (-(x * ‖ξ'‖)) / ‖ξ'‖ ^ k := by
  obtain ⟨Cₑ, hCₑ⟩ := exists_mihlin_exp_neg_norm_euclid2
  refine ⟨36 * Cₑ, fun {x} hx {lam} hlam ↦ ?_⟩
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hsub_ne : ∀ ξ' : Euc2, stokesMu lam ξ' - (‖ξ'‖ : ℂ) ≠ 0 := fun ξ' h ↦ by
    have := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at this
    linarith [norm_lt_re_stokesMu hlam ξ']
  have hsm_e := (hCₑ hx).1
  have hsm_w := (contDiffOn_const (c := -(x : ℂ))).mul
    ((contDiff_stokesMu hlam).contDiffOn.sub contDiffOn_norm_complex)
  have hsm_K : ContDiffOn ℝ ∞
      (fun ξ' : Euc2 ↦ phiExpDiv (-(x : ℂ) * (stokesMu lam ξ' - (‖ξ'‖ : ℂ)))) {0}ᶜ :=
    contDiffOn_cdiv isOpen_compl_singleton
      ((contDiff_cexp.comp_contDiffOn hsm_w).sub (contDiffOn_const (c := (1 : ℂ)))) hsm_w
      fun ξ' _ ↦ mul_ne_zero (neg_ne_zero.mpr hx0) (hsub_ne ξ')
  have hfac : ∀ ξ' : Euc2, (x : ℂ)⁻¹ * stokesDiffQuot x lam ξ' =
      (-(Complex.exp (-(x : ℂ) * (‖ξ'‖ : ℂ)))) *
        phiExpDiv (-(x : ℂ) * (stokesMu lam ξ' - (‖ξ'‖ : ℂ))) := fun ξ' ↦ by
    dsimp only [stokesDiffQuot, phiExpDiv]
    have hexp : Complex.exp (-(x : ℂ) * (‖ξ'‖ : ℂ)) *
        Complex.exp (-(x : ℂ) * (stokesMu lam ξ' - (‖ξ'‖ : ℂ))) =
        Complex.exp (-(x : ℂ) * stokesMu lam ξ') := by rw [← Complex.exp_add]; congr 1; ring
    have hs := hsub_ne ξ'; rw [← hexp]; field_simp [hx0, hs]
  refine ⟨(hsm_e.neg.mul hsm_K).congr fun ξ' _ ↦ hfac ξ', fun k hk ξ' hξ' ↦ ?_⟩
  have hr := norm_pos_iff.mpr hξ'; set u := x * ‖ξ'‖; have hu := mul_pos hx hr
  obtain ⟨hrm, hlm, _⟩ := muC_deriv_bounds hlam hr
  let w : ℂ → ℂ := fun z ↦ -(x : ℂ) * (muC lam z - z)
  have hwr_lt : (w (‖ξ'‖ : ℂ)).re < 0 := by
    dsimp only [w]; simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.sub_re,
      Complex.neg_im, Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
    nlinarith [(muC_real_bounds hlam ‖ξ'‖).1]
  obtain ⟨_, _, hp0, hp1, hp2⟩ := phiExpDiv_derivs_and_bounds hwr_lt
  obtain ⟨hd0, hd1, hd2⟩ := norm_iteratedFDeriv_comp_radial_holo_le (w := w)
    (w₁ := fun z ↦ -(x : ℂ) * (z / muC lam z - 1)) (w₂ := -(x : ℂ) * (lam / muC lam (‖ξ'‖ : ℂ) ^ 3))
    (A₁ := 2 * x) (A₂ := x / ‖ξ'‖) hξ'
    (by rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hx.le]
        have hsub : ‖(‖ξ'‖ : ℂ) / muC lam (‖ξ'‖ : ℂ) - 1‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
        nlinarith)
    (by rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hx.le]
        exact (mul_le_mul_of_nonneg_left hlm hx.le).trans_eq (mul_one_div x ‖ξ'‖))
    ((eventually_re_sq_add_pos ‖ξ'‖ hlam).mono fun _ hz ↦
      ((hasDerivAt_muC hz).sub (hasDerivAt_id' _)).const_mul (-(x : ℂ)))
    (((hasDerivAt_div_muC (re_ofReal_sq_add_pos ‖ξ'‖ hlam)).sub_const 1).const_mul (-(x : ℂ)))
    (Filter.Eventually.mono ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds hwr_lt)
      fun _ hz ↦ (phiExpDiv_derivs_and_bounds hz).1) (phiExpDiv_derivs_and_bounds hwr_lt).2.1
  have hK_bd : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j
      (fun y : Euc2 ↦ phiExpDiv (-(x : ℂ) * (stokesMu lam y - (‖y‖ : ℂ)))) ξ'‖ ≤
      9 * (1 + u) ^ j / ‖ξ'‖ ^ j := fun j hj ↦ by
    change ‖iteratedFDeriv ℝ j (fun y : Euc2 ↦ phiExpDiv (w (‖y‖ : ℂ))) ξ'‖ ≤ _
    interval_cases j
    · simp only [pow_zero, mul_one, div_one]; rw [hd0]; exact hp0.trans (by norm_num)
    · rw [pow_one, pow_one]; refine hd1.trans ?_; rw [le_div_iff₀ hr]
      calc _ ≤ 1 * (2 * x) * ‖ξ'‖ := by gcongr
        _ = 2 * u := by dsimp only [u]; ring
        _ ≤ _ := by nlinarith
    · refine hd2.trans ?_; rw [le_div_iff₀ (sq_pos_of_pos hr)]
      calc _ ≤ (1 * (2 * x) ^ 2 + 1 * (x / ‖ξ'‖ + 2 * (2 * x) / ‖ξ'‖)) * ‖ξ'‖ ^ 2 := by gcongr
        _ = 4 * u ^ 2 + 5 * u := by dsimp only [u]; field_simp [hr.ne']; ring
        _ ≤ _ := by nlinarith
  rw [show (fun y : Euc2 ↦ (x : ℂ)⁻¹ * stokesDiffQuot x lam y) =
      fun y ↦ (-(Complex.exp (-(x : ℂ) * (‖y‖ : ℂ)))) *
        phiExpDiv (-(x : ℂ) * (stokesMu lam y - (‖y‖ : ℂ))) from funext hfac]
  refine (norm_iteratedFDeriv_mul_le_compl_zero hξ' hsm_e.neg hsm_K k).trans <|
    (Finset.sum_le_sum (g := fun i ↦ (k.choose i : ℝ) *
      (9 * Cₑ * (1 + u) ^ (k + 1) * Real.exp (-u) / ‖ξ'‖ ^ k)) fun i hi ↦ ?_).trans
      ((sum_choose_le_four hk (by positivity)).trans_eq
        (by simp only [NNReal.coe_mul, NNReal.coe_ofNat]; ring))
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hneg : ‖iteratedFDeriv ℝ i (fun y : Euc2 ↦ -(Complex.exp (-(x : ℂ) * (‖y‖ : ℂ)))) ξ'‖ ≤
      Cₑ * (1 + u) ^ (i + 1) * Real.exp (-u) / ‖ξ'‖ ^ i := by
    rw [show (fun y : Euc2 ↦ -(Complex.exp (-(x : ℂ) * (‖y‖ : ℂ)))) =
        (-1 : ℂ) • (fun y ↦ Complex.exp (-(x : ℂ) * (‖y‖ : ℂ))) from funext fun _ ↦ by simp,
      iteratedFDeriv_const_smul_apply (((hsm_e.contDiffAt (isOpen_compl_singleton.mem_nhds hξ')
        ).of_le (by exact_mod_cast le_top))), norm_smul, norm_neg, norm_one, one_mul]
    exact (hCₑ hx).2 i (hik.trans hk) ξ' hξ'
  calc _ ≤ (k.choose i : ℝ) * (Cₑ * (1 + u) ^ (i + 1) * Real.exp (-u) / ‖ξ'‖ ^ i) *
          (9 * (1 + u) ^ (k - i) / ‖ξ'‖ ^ (k - i)) := by
        gcongr; exact hK_bd (k - i) ((Nat.sub_le k i).trans hk)
    _ = _ := by
        rw [mul_assoc, div_mul_div_comm, ← pow_add, Nat.add_sub_of_le hik]
        have hpow : (1 + u) ^ (i + 1) * (1 + u) ^ (k - i) = (1 + u) ^ (k + 1) := by
          rw [← pow_add]; congr 1; omega
        linear_combination (k.choose i : ℝ) * (9 * Cₑ * Real.exp (-u) / ‖ξ'‖ ^ k) * hpow
end StokesMuAndSymbols
end TauCeti.PDE
