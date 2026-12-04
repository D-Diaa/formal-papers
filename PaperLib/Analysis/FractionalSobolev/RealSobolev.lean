module

public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
public import TauCeti.Analysis.Distribution.Sobolev
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
public import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.LaplacianSymbol
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Real Bessel-Potential Hilbert Spaces and the $H^2 \to L^2$ Laplacian

Constructs the real-valued Bessel-potential Hilbert space
`PaperLib.BesselPotentialSpace.realSubmodule E s` as a closed real submodule of Mathlib's
`H^{s}(E) = BesselPotentialSpace E ℂ s 2`, bridges it to `Lp ℝ 2 volume`,
`TemperedDistribution.realSobolevSubmodule E s 2`, and real Schwartz functions `𝓢(E, ℝ)`,
establishes Plancherel weight identities on `H^{s}(E)` (especially `H^{2}(E)`), and constructs the
bounded Laplacian operators `PaperLib.BesselPotentialSpace.laplacianCLM : H^{2}(E) →L[ℂ]
Lp ℂ 2 volume` and `PaperLib.BesselPotentialSpace.realLaplacianCLM : realSubmodule E 2 →L[ℝ]
Lp ℝ 2 volume` via `TemperedDistribution.besselPotential_two_eq_sub_laplacian`.

## Main definitions

* `PaperLib.BesselPotentialSpace.realSubmodule`,
  `PaperLib.BesselPotentialSpace.instInnerProductSpaceRealSubmodule`,
  `PaperLib.BesselPotentialSpace.instCompleteSpaceRealSubmodule`: closed real Bessel-potential
  Hilbert subspace `H_ℝ^s(E) ⊆ H^{s}(E)`.
* `PaperLib.BesselPotentialSpace.realInclusion`, `PaperLib.BesselPotentialSpace.realToLpCLM`,
  `PaperLib.BesselPotentialSpace.realZeroEquivLp`,
  `PaperLib.BesselPotentialSpace.realSobolevEquiv`: real Sobolev inclusion, physical
  `L²(E; ℝ)` embedding, and equivalences with `Lp ℝ 2 volume` and
  `TemperedDistribution.realSobolevSubmodule E s 2`.
* `PaperLib.SchwartzMap.toRealBesselCLM`, `PaperLib.SchwartzMap.stdRealGaussian`,
  `PaperLib.BesselPotentialSpace.realGaussian`,
  `PaperLib.BesselPotentialSpace.instNontrivialRealSubmodule`: real Schwartz embedding and
  standard Gaussian inhabitant.
* `PaperLib.BesselPotentialSpace.laplacianCLM`,
  `PaperLib.BesselPotentialSpace.realLaplacianCLM`: continuous `H² → L²` Laplacian operators.

## Main results

* `PaperLib.BesselPotentialSpace.mem_realSubmodule_iff`,
  `PaperLib.BesselPotentialSpace.isClosed_realSubmodule`,
  `PaperLib.BesselPotentialSpace.inner_realSubmodule_apply`,
  `PaperLib.BesselPotentialSpace.coe_realInclusion`,
  `PaperLib.BesselPotentialSpace.norm_realInclusion_apply_le`: characterization, closedness, and
  contractive inclusion properties of `H_ℝ^s(E)`.
* `PaperLib.BesselPotentialSpace.coe_toLp_of_nonneg_realSubmodule`,
  `PaperLib.BesselPotentialSpace.ofReal_compLp_realToLpCLM`,
  `PaperLib.BesselPotentialSpace.toDistr_realToLpCLM`,
  `PaperLib.BesselPotentialSpace.realToLpCLM_injective`,
  `PaperLib.BesselPotentialSpace.norm_realToLpCLM_le`,
  `PaperLib.BesselPotentialSpace.realZeroEquivLp_apply`,
  `PaperLib.BesselPotentialSpace.coe_realSobolevEquiv`,
  `PaperLib.BesselPotentialSpace.realToLpCLM_realSobolevEquiv`,
  `PaperLib.BesselPotentialSpace.realSobolevEquiv_symm_apply`: physical `L²(E; ℝ)` representations
  and distributional Sobolev equivalence for `s ≥ 0`.
* `PaperLib.SchwartzMap.coe_toRealBesselCLM`, `PaperLib.SchwartzMap.toDistr_toRealBesselCLM`,
  `PaperLib.SchwartzMap.realToLpCLM_toRealBesselCLM`,
  `PaperLib.SchwartzMap.stdRealGaussian_apply`,
  `PaperLib.SchwartzMap.postcompCLM_ofRealCLM_stdRealGaussian`,
  `PaperLib.BesselPotentialSpace.realGaussian_ne_zero`: real Schwartz embeddings and
  nonvanishing of the real Gaussian.
* `PaperLib.BesselPotentialSpace.coeFn_fourier_toLp_of_nonneg`,
  `PaperLib.BesselPotentialSpace.norm_eq_eLpNorm_fourier_of_nonneg`,
  `PaperLib.BesselPotentialSpace.norm_two_eq_eLpNorm_fourier`: Plancherel Fourier-weight
  characterization of the `H^s` and `H^2` norms.
* `PaperLib.BesselPotentialSpace.laplacianCLM_apply`,
  `PaperLib.BesselPotentialSpace.toDistr_laplacianCLM`,
  `PaperLib.BesselPotentialSpace.coeFn_fourier_laplacianCLM`,
  `PaperLib.BesselPotentialSpace.laplacianCLM_toBesselPotentialSpaceCLM`,
  `PaperLib.BesselPotentialSpace.realLaplacianCLM_apply`,
  `PaperLib.BesselPotentialSpace.ofReal_compLp_realLaplacianCLM`,
  `PaperLib.BesselPotentialSpace.toDistr_realLaplacianCLM`,
  `PaperLib.BesselPotentialSpace.inner_realToLp_realLaplacianCLM_nonpos`: distributional and
  Fourier characterizations of `Δ : H² → L²` and its nonpositivity in `L²`.

## References

* N. Aronszajn and K. T. Smith, *Theory of Bessel potentials. I*, Ann. Inst. Fourier **11**
  (1961), 385–475, DOI `10.5802/aif.116`.
* H. Triebel, *Theory of Function Spaces*, Birkhäuser, 1983, DOI `10.1007/978-3-0346-0416-1`.
* D. R. Adams and L. I. Hedberg, *Function Spaces and Potential Theory*, Grundlehren der
  mathematischen Wissenschaften **314**, Springer, 1996, DOI `10.1007/978-3-662-03282-4`.
* L. Grafakos, *Modern Fourier Analysis*, Graduate Texts in Mathematics **250**, Springer, 2014,
  DOI `10.1007/978-1-4939-1230-8`.
-/

public section

noncomputable section

open MeasureTheory TemperedDistribution FourierTransform Laplacian
open scoped BesselPotentialSpace ComplexInnerProductSpace RealInnerProductSpace
open scoped ENNReal NNReal SchwartzMap Topology

namespace PaperLib

namespace BesselPotentialSpace

open _root_.BesselPotentialSpace

section RealSubmodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma norm_ofRealCLM_compLp (u : Lp ℝ 2 (volume : Measure E)) :
    ‖Complex.ofRealCLM.compLp u‖ = ‖u‖ := by
  have h_le : ‖Complex.ofRealCLM.compLp u‖ ≤ ‖u‖ := by
    have h1 : ‖Complex.ofRealCLM‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
        simp [Complex.ofRealCLM_apply]
    calc
      ‖Complex.ofRealCLM.compLp u‖ ≤ ‖Complex.ofRealCLM‖ * ‖u‖ :=
        ContinuousLinearMap.norm_compLp_le _ _
      _ ≤ 1 * ‖u‖ := by gcongr
      _ = ‖u‖ := one_mul _
  have h_ge : ‖u‖ ≤ ‖Complex.ofRealCLM.compLp u‖ := by
    have hre : Complex.reCLM.compLp (Complex.ofRealCLM.compLp u) = u := by
      refine Lp.ext ?_
      filter_upwards [Complex.reCLM.coeFn_compLp (Complex.ofRealCLM.compLp u),
        Complex.ofRealCLM.coeFn_compLp u] with x hx1 hx2
      simp [hx1, hx2]
    have h2 : ‖Complex.reCLM‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
        simpa [Complex.reCLM_apply] using Complex.abs_re_le_norm z
    calc
      ‖u‖ = ‖Complex.reCLM.compLp (Complex.ofRealCLM.compLp u)‖ := by rw [hre]
      _ ≤ ‖Complex.reCLM‖ * ‖Complex.ofRealCLM.compLp u‖ :=
        ContinuousLinearMap.norm_compLp_le _ _
      _ ≤ 1 * ‖Complex.ofRealCLM.compLp u‖ := by gcongr
      _ = ‖Complex.ofRealCLM.compLp u‖ := one_mul _
  exact le_antisymm h_le h_ge

private lemma imCLM_compLp_eq_zero_iff {g : Lp ℂ 2 (volume : Measure E)} :
    Complex.imCLM.compLp g = 0 ↔
      ∀ φ : 𝓢(E, ℝ),
        ((g : 𝓢'(E, ℂ)) (φ.postcompCLM Complex.ofRealCLM)).im = 0 := by
  constructor
  · intro him φ
    have hre : Complex.ofRealCLM.compLp (Complex.reCLM.compLp g) = g := by
      refine Lp.ext ?_
      have him_ae : Complex.imCLM.compLp g =ᵐ[volume] 0 := by
        rw [him]
        exact Lp.coeFn_zero ℝ 2 volume
      filter_upwards [Complex.ofRealCLM.coeFn_compLp (Complex.reCLM.compLp g),
        Complex.reCLM.coeFn_compLp g, Complex.imCLM.coeFn_compLp g, him_ae]
        with x h1 h2 h3 h4
      rw [h1, Complex.ofRealCLM_apply, h2, Complex.reCLM_apply]
      have hx_im : (g x).im = 0 := by
        simpa [Complex.imCLM_apply] using h3.symm.trans h4
      exact Complex.ext rfl (by simp [hx_im])
    rw [← hre, Lp.toTemperedDistribution_ofRealCLM_compLp_apply_postcompCLM]
    exact Complex.ofReal_im _
  · intro hsch
    have him_ae : (Complex.imCLM.compLp g : E → ℝ) =ᵐ[volume] 0 := by
      refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
        ((Lp.memLp (Complex.imCLM.compLp g)).locallyIntegrable (by norm_num))
        fun ψ hψ hc ↦ ?_
      set φ : 𝓢(E, ℝ) := hc.toSchwartzMap hψ
      have hφ : ⇑φ = ψ := funext (HasCompactSupport.toSchwartzMap_toFun hc hψ)
      have hint_re_im :
          ((g : 𝓢'(E, ℂ)) (φ.postcompCLM Complex.ofRealCLM)).im =
            ∫ x, ψ x • (Complex.imCLM.compLp g : E → ℝ) x := by
        have hmem_re : Integrable fun x ↦ ψ x * (g x).re := by
          have hg_re : MemLp (fun x ↦ (g x).re) 2 volume :=
            (Lp.memLp (Complex.reCLM.compLp g)).ae_eq
              ((Complex.reCLM.coeFn_compLp g).mono fun x hx ↦ by
                rw [hx, Complex.reCLM_apply])
          have hφ_mem : MemLp ψ 2 volume := hψ.continuous.memLp_of_hasCompactSupport hc
          exact hφ_mem.integrable_mul hg_re
        have hmem_im : Integrable fun x ↦ ψ x * (g x).im := by
          have hg_im : MemLp (fun x ↦ (g x).im) 2 volume :=
            (Lp.memLp (Complex.imCLM.compLp g)).ae_eq
              ((Complex.imCLM.coeFn_compLp g).mono fun x hx ↦ by
                rw [hx, Complex.imCLM_apply])
          have hφ_mem : MemLp ψ 2 volume := hψ.continuous.memLp_of_hasCompactSupport hc
          exact hφ_mem.integrable_mul hg_im
        have hcomplex :
            (g : 𝓢'(E, ℂ)) (φ.postcompCLM Complex.ofRealCLM) =
              ((∫ x, ψ x * (g x).re : ℝ) : ℂ) +
                Complex.I * ((∫ x, ψ x * (g x).im : ℝ) : ℂ) := by
          rw [Lp.toTemperedDistribution_apply]
          have hcongr : (fun x ↦ (φ.postcompCLM Complex.ofRealCLM) x • g x) =
              fun x ↦ ((ψ x * (g x).re : ℝ) : ℂ) +
                Complex.I * ((ψ x * (g x).im : ℝ) : ℂ) := by
            ext x
            rw [SchwartzMap.postcompCLM_apply, hφ, Complex.ofRealCLM_apply, smul_eq_mul]
            apply Complex.ext <;> simp
          have hint1 : Integrable (fun x ↦ ((ψ x * (g x).re : ℝ) : ℂ)) := by
            simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integrable_comp hmem_re
          have hint2 : Integrable (fun x ↦ Complex.I * ((ψ x * (g x).im : ℝ) : ℂ)) :=
            (by simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integrable_comp hmem_im :
              Integrable fun x ↦ ((ψ x * (g x).im : ℝ) : ℂ)).const_mul Complex.I
          rw [hcongr, integral_add hint1 hint2, integral_complex_ofReal, integral_const_mul,
            integral_complex_ofReal]
        rw [hcomplex, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        simp only [zero_mul, one_mul, zero_add]
        refine integral_congr_ae ?_
        filter_upwards [Complex.imCLM.coeFn_compLp g] with x hx
        rw [hx, Complex.imCLM_apply, smul_eq_mul]
      rw [← hint_re_im]
      exact hsch φ
    exact Lp.ext (him_ae.trans (Lp.coeFn_zero ℝ 2 volume).symm)

private lemma ofReal_exists_of_imCLM_eq_zero {g : Lp ℂ 2 (volume : Measure E)}
    (hg : Complex.imCLM.compLp g = 0) :
    Complex.ofRealCLM.compLp (Complex.reCLM.compLp g) = g := by
  refine Lp.ext ?_
  have hg_ae : (Complex.imCLM.compLp g : E → ℝ) =ᵐ[volume] 0 := by
    rw [hg]
    exact Lp.coeFn_zero ℝ 2 volume
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (Complex.reCLM.compLp g),
    Complex.reCLM.coeFn_compLp g, Complex.imCLM.coeFn_compLp g, hg_ae] with x h1 h2 h3 h4
  rw [h1, Complex.ofRealCLM_apply, h2, Complex.reCLM_apply]
  have hx_im : (g x).im = 0 := by
    simpa [Complex.imCLM_apply] using h3.symm.trans h4
  exact Complex.ext rfl (by simp [hx_im])

private lemma real_even_fourierMultiplier_schwartz (g : E → ℝ) (hg : g.HasTemperateGrowth)
    (heven : ∀ x, g (-x) = g x) (φ : 𝓢(E, ℝ)) :
    ∃ ψ : 𝓢(E, ℝ),
      𝓕 (SchwartzMap.smulLeftCLM ℂ (fun x ↦ (g x : ℂ))
        (𝓕⁻ (φ.postcompCLM Complex.ofRealCLM))) =
        ψ.postcompCLM Complex.ofRealCLM := by
  set F : 𝓢(E, ℂ) := 𝓕 (SchwartzMap.smulLeftCLM ℂ (fun x ↦ (g x : ℂ))
    (𝓕⁻ (φ.postcompCLM Complex.ofRealCLM)))
  refine ⟨F.postcompCLM Complex.reCLM, ?_⟩
  ext x
  rw [SchwartzMap.postcompCLM_apply, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
    Complex.reCLM_apply]
  suffices hconj : starRingEnd ℂ (F x) = F x by
    exact Complex.ext rfl (by simpa [Complex.conj_eq_iff_im] using hconj)
  have hgt_c : (fun ξ : E ↦ (g ξ : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp hg
  have hstar_fourierInv (ξ : E) :
      starRingEnd ℂ ((𝓕⁻ (φ.postcompCLM Complex.ofRealCLM)) ξ) =
        (𝓕⁻ (φ.postcompCLM Complex.ofRealCLM)) (-ξ) := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, Real.fourierInv_eq, ← integral_conj]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp [Circle.smul_def, Complex.ofRealCLM_apply, Complex.conj_ofReal,
      ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv]
  have hF_eq (z : E) :
      F z = ∫ ξ, 𝐞 (-⟪ξ, z⟫) • ((g ξ : ℂ) *
        (𝓕⁻ (φ.postcompCLM Complex.ofRealCLM)) ξ) := by
    change (𝓕 (SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (g ξ : ℂ))
      (𝓕⁻ (φ.postcompCLM Complex.ofRealCLM)))) z = _
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [SchwartzMap.smulLeftCLM_apply_apply hgt_c, smul_eq_mul]
  rw [hF_eq x, ← integral_conj]
  refine (integral_neg_eq_self _ volume).symm.trans (integral_congr_ae (.of_forall fun ξ ↦ ?_))
  simp only [Circle.smul_def, smul_eq_mul, map_mul, Complex.conj_ofReal, hstar_fourierInv,
    heven ξ, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, inner_neg_left, neg_neg]

variable (E) in
/-- Closed real subspace of `H^{s}(E)` consisting of tempered distributions that take real
values on all real Schwartz test functions `𝓢(E, ℝ)`. -/
def realSubmodule (s : ℝ) : Submodule ℝ H^{s}(E) where
  carrier := {f : H^{s}(E) | ∀ φ : 𝓢(E, ℝ),
    ((f.toDistr : 𝓢'(E, ℂ)) (φ.postcompCLM Complex.ofRealCLM)).im = 0}
  zero_mem' φ := by simp
  add_mem' {f g} hf hg φ := by simp [hf φ, hg φ]
  smul_mem' c {f} hf φ := by
    change ((c • f).toDistr (φ.postcompCLM Complex.ofRealCLM)).im = 0
    rw [_root_.BesselPotentialSpace.toDistr_smul, smul_apply, Complex.real_smul, Complex.mul_im]
    simp [hf φ]

/-- Membership characterization of `PaperLib.BesselPotentialSpace.realSubmodule`. -/
theorem mem_realSubmodule_iff {s : ℝ} {f : H^{s}(E)} :
    f ∈ realSubmodule E s ↔
      ∀ φ : 𝓢(E, ℝ), ((f.toDistr : 𝓢'(E, ℂ)) (φ.postcompCLM Complex.ofRealCLM)).im = 0 :=
  Iff.rfl

/-- `PaperLib.BesselPotentialSpace.realSubmodule E s` is closed in `H^{s}(E)`. -/
theorem isClosed_realSubmodule (s : ℝ) :
    IsClosed (realSubmodule E s : Set H^{s}(E)) := by
  have hset : (realSubmodule E s : Set H^{s}(E)) =
      ⋂ φ : 𝓢(E, ℝ),
        (fun f : H^{s}(E) ↦
          ((f.toDistr : 𝓢'(E, ℂ)) (φ.postcompCLM Complex.ofRealCLM)).im) ⁻¹' {0} := by
    ext f
    simp [mem_realSubmodule_iff]
  rw [hset]
  refine isClosed_iInter fun φ ↦ IsClosed.preimage ?_ isClosed_singleton
  have hcont : Continuous (fun f : H^{s}(E) ↦
      (besselPotential E ℂ (-s) ((Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2)
        (toLpₗᵢ E ℂ s 2 f))) (φ.postcompCLM Complex.ofRealCLM)) := by
    fun_prop
  refine Complex.continuous_im.comp (hcont.congr fun f ↦ ?_)
  rw [_root_.BesselPotentialSpace.toLpₗᵢ_apply, Lp.toTemperedDistributionCLM_apply,
    f.besselPotential_neg_toLp_eq]

/-- Complete real inner product space structure on
`PaperLib.BesselPotentialSpace.realSubmodule E s`, induced by restricting the complex inner
product on `H^{s}(E)`. -/
@[instance_reducible]
instance instInnerProductSpaceRealSubmodule (s : ℝ) :
    InnerProductSpace ℝ (realSubmodule E s) :=
  let _ : InnerProductSpace ℝ H^{s}(E) := InnerProductSpace.complexToReal
  Submodule.innerProductSpace (realSubmodule E s)

/-- Completeness of `PaperLib.BesselPotentialSpace.realSubmodule E s`, inherited as a closed
real subspace of `H^{s}(E)`. -/
instance instCompleteSpaceRealSubmodule (s : ℝ) :
    CompleteSpace (realSubmodule E s) :=
  (isClosed_realSubmodule s).completeSpace_coe

/-- The real inner product on `PaperLib.BesselPotentialSpace.realSubmodule E s` is the real part of
the complex inner product on `H^{s}(E)`. -/
theorem inner_realSubmodule_apply {s : ℝ} (u v : realSubmodule E s) :
    inner ℝ u v = (inner ℂ (u : H^{s}(E)) (v : H^{s}(E))).re :=
  rfl

/-- Inclusion `realSubmodule E s →L[ℝ] realSubmodule E r` for `r ≤ s`, preserving norm bound
`≤ 1`. -/
def realInclusion {r s : ℝ} (h : r ≤ s) :
    realSubmodule E s →L[ℝ] realSubmodule E r :=
  let f : realSubmodule E s →ₗ[ℝ] realSubmodule E r :=
    { toFun u := ⟨inclusion h u.1, mem_realSubmodule_iff.mpr fun φ ↦ by
        rw [toDistr_inclusion]
        exact u.2 φ⟩
      map_add' _ _ := Subtype.ext (map_add (inclusion h) _ _)
      map_smul' c u := Subtype.ext (_root_.BesselPotentialSpace.ext (by
        change ((inclusion h (c • u.1)).toDistr : 𝓢'(E, ℂ)) = (c • inclusion h u.1).toDistr
        rw [toDistr_inclusion, _root_.BesselPotentialSpace.toDistr_smul,
          _root_.BesselPotentialSpace.toDistr_smul, toDistr_inclusion])) }
  LinearMap.mkContinuous f 1 fun u ↦ by
    rw [one_mul]
    exact norm_inclusion_apply_le h u.1

@[simp]
theorem coe_realInclusion {r s : ℝ} (h : r ≤ s) (u : realSubmodule E s) :
    ((realInclusion h u : realSubmodule E r) : H^{r}(E)) = inclusion h u.1 := by
  rfl

/-- The Sobolev inclusion `realInclusion h` is contractive: `‖realInclusion h u‖ ≤ ‖u‖`. -/
theorem norm_realInclusion_apply_le {r s : ℝ} (h : r ≤ s) (u : realSubmodule E s) :
    ‖realInclusion h u‖ ≤ ‖u‖ :=
  norm_inclusion_apply_le h u.1

/-- For any `s : ℝ` and `f ∈ realSubmodule E s`, the `L²` part `f.toLp` has zero imaginary part. -/
theorem imCLM_compLp_toLp_of_mem_realSubmodule {s : ℝ} {f : H^{s}(E)}
    (hf : f ∈ realSubmodule E s) : Complex.imCLM.compLp f.toLp = 0 := by
  rw [imCLM_compLp_eq_zero_iff]
  intro φ
  have hb : (f.toLp : 𝓢'(E, ℂ)) = besselPotential E ℂ s f.toDistr :=
    f.bessel_toDistr_eq_toLp.symm
  rw [hb, besselPotential, TemperedDistribution.fourierMultiplierCLM_apply_apply]
  have hgt : (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2)).HasTemperateGrowth := by fun_prop
  have heven : ∀ ξ : E, (1 + ‖-ξ‖ ^ 2) ^ (s / 2) = (1 + ‖ξ‖ ^ 2) ^ (s / 2) := by
    intro ξ; simp
  obtain ⟨ψ, hψ⟩ := real_even_fourierMultiplier_schwartz _ hgt heven φ
  rw [hψ]
  exact hf ψ

/-- For `s ≥ 0` and `f ∈ realSubmodule E s`, the zero-order `L²` part `(inclusion hs f).toLp`
has zero imaginary part. -/
theorem imCLM_compLp_inclusion_toLp {s : ℝ} (hs : 0 ≤ s) {f : H^{s}(E)}
    (hf : f ∈ realSubmodule E s) :
    Complex.imCLM.compLp (inclusion hs f).toLp = 0 :=
  imCLM_compLp_toLp_of_mem_realSubmodule (fun φ ↦ by rw [toDistr_inclusion]; exact hf φ)

/-- Physical-space `L²(E; ℝ)` embedding `realSubmodule E s →L[ℝ] Lp ℝ 2 volume` for `s ≥ 0`. -/
def realToLpCLM {s : ℝ} (hs : 0 ≤ s) :
    realSubmodule E s →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  (Complex.reCLM.compLpL 2 (volume : Measure E)) ∘L
    ((toLpₗᵢ E ℂ 0 2).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ) ∘L
      (realSubmodule E 0).subtypeL ∘L realInclusion hs

@[simp]
theorem coe_toLp_of_nonneg_realSubmodule {s : ℝ} (hs : 0 ≤ s) (u : realSubmodule E s) :
    realToLpCLM hs u = Complex.reCLM.compLp (inclusion hs u.1).toLp := by
  rw [realToLpCLM]
  simp only [ContinuousLinearMap.comp_apply]
  change Complex.reCLM.compLp
    ((toLpₗᵢ E ℂ 0 2) ((realSubmodule E 0).subtypeL (realInclusion hs u))) = _
  rw [Submodule.subtypeL_apply, coe_realInclusion, toLpₗᵢ_apply]

/-- Complexifying `realToLpCLM hs u` recovers the complex `L²` element `(inclusion hs u.1).toLp`. -/
theorem ofReal_compLp_realToLpCLM {s : ℝ} (hs : 0 ≤ s) (u : realSubmodule E s) :
    Complex.ofRealCLM.compLp (realToLpCLM hs u) = (inclusion hs u.1).toLp := by
  rw [coe_toLp_of_nonneg_realSubmodule]
  exact ofReal_exists_of_imCLM_eq_zero (imCLM_compLp_inclusion_toLp hs u.2)

/-- The tempered distribution of `Complex.ofRealCLM.compLp (realToLpCLM hs u)` is `u.1.toDistr`. -/
theorem toDistr_realToLpCLM {s : ℝ} (hs : 0 ≤ s) (u : realSubmodule E s) :
    ((Complex.ofRealCLM.compLp (realToLpCLM hs u) : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) =
      u.1.toDistr := by
  rw [ofReal_compLp_realToLpCLM hs u]
  calc
    ((inclusion hs u.1).toLp : 𝓢'(E, ℂ))
      = besselPotential E ℂ (-0) ((inclusion hs u.1).toLp : 𝓢'(E, ℂ)) := by
        rw [neg_zero, besselPotential_zero, ContinuousLinearMap.id_apply]
    _ = (inclusion hs u.1).toDistr := (inclusion hs u.1).besselPotential_neg_toLp_eq
    _ = u.1.toDistr := toDistr_inclusion hs u.1

/-- `realToLpCLM` is injective on `realSubmodule E s` for `s ≥ 0`. -/
theorem realToLpCLM_injective {s : ℝ} (hs : 0 ≤ s) :
    Function.Injective (realToLpCLM (E := E) hs) := by
  intro u v huv
  refine Subtype.ext (_root_.BesselPotentialSpace.ext ?_)
  rw [← toDistr_realToLpCLM hs u, ← toDistr_realToLpCLM hs v, huv]

/-- Norm bound `‖realToLpCLM hs u‖ ≤ ‖u‖` for `s ≥ 0`. -/
theorem norm_realToLpCLM_le {s : ℝ} (hs : 0 ≤ s) (u : realSubmodule E s) :
    ‖realToLpCLM hs u‖ ≤ ‖u‖ := by
  have hnorm : ‖realToLpCLM hs u‖ = ‖(inclusion hs u.1).toLp‖ := by
    rw [← ofReal_compLp_realToLpCLM hs u]
    exact (norm_ofRealCLM_compLp (realToLpCLM hs u)).symm
  rw [hnorm, norm_toLp_eq]
  exact norm_realInclusion_apply_le hs u

/-- At `s = 0`, `realSubmodule E 0` is linearly isometric to `Lp ℝ 2 volume`. -/
def realZeroEquivLp : realSubmodule E 0 ≃ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure E) where
  toLinearMap := (realToLpCLM le_rfl).toLinearMap
  invFun u := ⟨(toLpₗᵢ E ℂ 0 2).symm (Complex.ofRealCLM.compLp u), fun φ ↦ by
    simp only [toDistr_toLpₗᵢ_zero_symm_apply]
    rw [Lp.toTemperedDistribution_ofRealCLM_compLp_apply_postcompCLM]
    exact Complex.ofReal_im _⟩
  left_inv u := by
    refine Subtype.ext (_root_.BesselPotentialSpace.ext ?_)
    simp only [toDistr_toLpₗᵢ_zero_symm_apply]
    exact toDistr_realToLpCLM le_rfl u
  right_inv u := by
    refine Lp.ext ?_
    let f : realSubmodule E 0 :=
      ⟨(toLpₗᵢ E ℂ 0 2).symm (Complex.ofRealCLM.compLp u), fun φ ↦ by
        simp only [toDistr_toLpₗᵢ_zero_symm_apply]
        rw [Lp.toTemperedDistribution_ofRealCLM_compLp_apply_postcompCLM]
        exact Complex.ofReal_im _⟩
    have hincl : (inclusion le_rfl f.1).toLp = Complex.ofRealCLM.compLp u := by
      apply LinearMap.ker_eq_bot.mp
        (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (μ := volume) (p := 2))
      change ((inclusion le_rfl f.1).toLp : 𝓢'(E, ℂ)) =
        ((Complex.ofRealCLM.compLp u : Lp ℂ 2 volume) : 𝓢'(E, ℂ))
      have h0 : ((inclusion le_rfl f.1).toLp : 𝓢'(E, ℂ)) = (inclusion le_rfl f.1).toDistr := by
        calc
          ((inclusion le_rfl f.1).toLp : 𝓢'(E, ℂ))
            = besselPotential E ℂ (-0) ((inclusion le_rfl f.1).toLp : 𝓢'(E, ℂ)) := by
              rw [neg_zero, besselPotential_zero, ContinuousLinearMap.id_apply]
          _ = (inclusion le_rfl f.1).toDistr := (inclusion le_rfl f.1).besselPotential_neg_toLp_eq
      rw [h0, toDistr_inclusion, toDistr_toLpₗᵢ_zero_symm_apply]
    change (realToLpCLM le_rfl f : E → ℝ) =ᵐ[volume] u
    rw [coe_toLp_of_nonneg_realSubmodule le_rfl f, hincl]
    filter_upwards [Complex.reCLM.coeFn_compLp (Complex.ofRealCLM.compLp u),
      Complex.ofRealCLM.coeFn_compLp u] with x h1 h2
    rw [h1, h2, Complex.reCLM_apply, Complex.ofRealCLM_apply, Complex.ofReal_re]
  norm_map' u := by
    change ‖realToLpCLM le_rfl u‖ = ‖u‖
    have hnorm : ‖realToLpCLM le_rfl u‖ = ‖(inclusion le_rfl u.1).toLp‖ := by
      rw [← ofReal_compLp_realToLpCLM le_rfl u]
      exact (norm_ofRealCLM_compLp (realToLpCLM le_rfl u)).symm
    rw [hnorm, norm_toLp_eq, inclusion_self]
    rfl

@[simp]
theorem realZeroEquivLp_apply (u : realSubmodule E 0) :
    realZeroEquivLp u = realToLpCLM le_rfl u := by
  rfl

/-- Canonical linear equivalence between `TemperedDistribution.realSobolevSubmodule E s 2` and
`PaperLib.BesselPotentialSpace.realSubmodule E s` for `s ≥ 0`. -/
def realSobolevEquiv {s : ℝ} (hs : 0 ≤ s) :
    TemperedDistribution.realSobolevSubmodule E s 2 ≃ₗ[ℝ] realSubmodule E s where
  toFun u := ⟨(mem_realSobolevSubmodule.mp u.2).toBesselPotentialSpace, fun φ ↦ by
    rw [MemSobolev.toBesselPotentialSpace_toDistr,
      Lp.toTemperedDistribution_ofRealCLM_compLp_apply_postcompCLM]
    exact Complex.ofReal_im _⟩
  map_add' u v := Subtype.ext (_root_.BesselPotentialSpace.ext (by
    change (mem_realSobolevSubmodule.mp (u + v).2).toBesselPotentialSpace.toDistr =
      ((mem_realSobolevSubmodule.mp u.2).toBesselPotentialSpace +
        (mem_realSobolevSubmodule.mp v.2).toBesselPotentialSpace).toDistr
    rw [MemSobolev.toBesselPotentialSpace_toDistr, _root_.BesselPotentialSpace.toDistr_add,
      MemSobolev.toBesselPotentialSpace_toDistr, MemSobolev.toBesselPotentialSpace_toDistr]
    change (((Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2).restrictScalars ℝ)
        ((Complex.ofRealCLM.compLpL 2 (volume : Measure E)) (u.1 + v.1))) =
      (((Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2).restrictScalars ℝ)
        ((Complex.ofRealCLM.compLpL 2 (volume : Measure E)) u.1)) +
      (((Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2).restrictScalars ℝ)
        ((Complex.ofRealCLM.compLpL 2 (volume : Measure E)) v.1))
    rw [map_add, map_add]))
  map_smul' c u := Subtype.ext (_root_.BesselPotentialSpace.ext (by
    change (mem_realSobolevSubmodule.mp (c • u).2).toBesselPotentialSpace.toDistr =
      (c • (mem_realSobolevSubmodule.mp u.2).toBesselPotentialSpace).toDistr
    rw [MemSobolev.toBesselPotentialSpace_toDistr, _root_.BesselPotentialSpace.toDistr_smul,
      MemSobolev.toBesselPotentialSpace_toDistr]
    change (((Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2).restrictScalars ℝ)
        ((Complex.ofRealCLM.compLpL 2 (volume : Measure E)) (c • u.1))) =
      c • (((Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2).restrictScalars ℝ)
        ((Complex.ofRealCLM.compLpL 2 (volume : Measure E)) u.1))
    rw [map_smul, map_smul]))
  invFun f := ⟨realToLpCLM hs f, by
    rw [mem_realSobolevSubmodule, toDistr_realToLpCLM hs f]
    exact f.1.memSobolev_toDistr⟩
  left_inv u := by
    refine Subtype.ext (Lp.ext ?_)
    let f : realSubmodule E s :=
      ⟨(mem_realSobolevSubmodule.mp u.2).toBesselPotentialSpace, fun φ ↦ by
        rw [MemSobolev.toBesselPotentialSpace_toDistr,
          Lp.toTemperedDistribution_ofRealCLM_compLp_apply_postcompCLM]
        exact Complex.ofReal_im _⟩
    have heq : Complex.ofRealCLM.compLp (realToLpCLM hs f) = Complex.ofRealCLM.compLp u.1 := by
      apply LinearMap.ker_eq_bot.mp
        (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (μ := volume) (p := 2))
      change ((Complex.ofRealCLM.compLp (realToLpCLM hs f) : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) =
        ((Complex.ofRealCLM.compLp u.1 : Lp ℂ 2 volume) : 𝓢'(E, ℂ))
      rw [toDistr_realToLpCLM hs f]
      exact MemSobolev.toBesselPotentialSpace_toDistr _
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (realToLpCLM hs f),
      Complex.ofRealCLM.coeFn_compLp u.1] with x h1 h2
    have hx : (Complex.ofRealCLM.compLp (realToLpCLM hs f)) x =
        (Complex.ofRealCLM.compLp u.1) x := by rw [heq]
    rw [h1, h2, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply] at hx
    exact Complex.ofReal_injective hx
  right_inv f := by
    refine Subtype.ext (_root_.BesselPotentialSpace.ext ?_)
    dsimp only
    rw [MemSobolev.toBesselPotentialSpace_toDistr]
    exact toDistr_realToLpCLM hs f

/-- Underlying complex Bessel-potential element of `realSobolevEquiv hs u`. -/
theorem coe_realSobolevEquiv {s : ℝ} (hs : 0 ≤ s)
    (u : TemperedDistribution.realSobolevSubmodule E s 2) :
    ((realSobolevEquiv hs u : realSubmodule E s) : H^{s}(E)) =
      (mem_realSobolevSubmodule.mp u.2).toBesselPotentialSpace := by
  rfl

@[simp]
theorem realSobolevEquiv_symm_apply {s : ℝ} (hs : 0 ≤ s) (f : realSubmodule E s) :
    ((realSobolevEquiv hs).symm f : Lp ℝ 2 (volume : Measure E)) = realToLpCLM hs f := by
  rfl

/-- Under `realToLpCLM`, `realSobolevEquiv` recovers the underlying `Lp` representative. -/
theorem realToLpCLM_realSobolevEquiv {s : ℝ} (hs : 0 ≤ s)
    (u : TemperedDistribution.realSobolevSubmodule E s 2) :
    realToLpCLM hs (realSobolevEquiv hs u) = u.1 := by
  rw [← realSobolevEquiv_symm_apply hs (realSobolevEquiv hs u), LinearEquiv.symm_apply_apply]

end RealSubmodule

end BesselPotentialSpace

namespace SchwartzMap

open _root_.SchwartzMap

section RealEmbedding

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Continuous real-linear embedding of real Schwartz functions `𝓢(E, ℝ)` into
`PaperLib.BesselPotentialSpace.realSubmodule E s`. -/
def toRealBesselCLM (s : ℝ) : 𝓢(E, ℝ) →L[ℝ] BesselPotentialSpace.realSubmodule E s :=
  ContinuousLinearMap.codRestrict
    (((toBesselPotentialSpaceCLM (E := E) (F := ℂ) s 2).restrictScalars ℝ) ∘L
      (postcompCLM (E := E) Complex.ofRealCLM))
    (BesselPotentialSpace.realSubmodule E s)
    fun ψ φ ↦ by
      change ((((toBesselPotentialSpaceCLM s 2 (ψ.postcompCLM Complex.ofRealCLM)).toDistr :
        𝓢'(E, ℂ)) (φ.postcompCLM Complex.ofRealCLM))).im = 0
      rw [toDistr_toBesselPotentialSpaceCLM, _root_.SchwartzMap.coe_apply]
      have hcongr : (fun x ↦ (φ.postcompCLM Complex.ofRealCLM) x •
          (ψ.postcompCLM Complex.ofRealCLM) x) = fun x ↦ ((φ x * ψ x : ℝ) : ℂ) := by
        ext x
        simp [postcompCLM_apply, Complex.ofRealCLM_apply, smul_eq_mul]
      rw [hcongr, integral_complex_ofReal]
      exact Complex.ofReal_im _

@[simp]
theorem coe_toRealBesselCLM (s : ℝ) (ψ : 𝓢(E, ℝ)) :
    (toRealBesselCLM s ψ : H^{s}(E)) =
      toBesselPotentialSpaceCLM s 2 (ψ.postcompCLM Complex.ofRealCLM) := by
  rfl

/-- As a tempered distribution, `toRealBesselCLM s ψ` is the complexified Schwartz function `ψ`. -/
theorem toDistr_toRealBesselCLM (s : ℝ) (ψ : 𝓢(E, ℝ)) :
    ((toRealBesselCLM s ψ : H^{s}(E)).toDistr : 𝓢'(E, ℂ)) =
      ((ψ.postcompCLM Complex.ofRealCLM : 𝓢(E, ℂ)) : 𝓢'(E, ℂ)) := by
  rw [coe_toRealBesselCLM, toDistr_toBesselPotentialSpaceCLM]

/-- For `s ≥ 0`, applying `realToLpCLM hs` to `toRealBesselCLM s ψ` yields `ψ.toLp 2`. -/
theorem realToLpCLM_toRealBesselCLM {s : ℝ} (hs : 0 ≤ s) (ψ : 𝓢(E, ℝ)) :
    BesselPotentialSpace.realToLpCLM hs (toRealBesselCLM s ψ) = ψ.toLp 2 := by
  have heq : Complex.ofRealCLM.compLp (BesselPotentialSpace.realToLpCLM hs (toRealBesselCLM s ψ)) =
      (ψ.postcompCLM Complex.ofRealCLM).toLp 2 := by
    apply LinearMap.ker_eq_bot.mp
      (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (μ := volume) (p := 2))
    change ((Complex.ofRealCLM.compLp (BesselPotentialSpace.realToLpCLM hs
        (toRealBesselCLM s ψ)) : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) =
      (((ψ.postcompCLM Complex.ofRealCLM).toLp 2 : Lp ℂ 2 volume) : 𝓢'(E, ℂ))
    rw [BesselPotentialSpace.toDistr_realToLpCLM hs, toDistr_toRealBesselCLM,
      Lp.toTemperedDistribution_toLp_eq]
  refine Lp.ext ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp
      (BesselPotentialSpace.realToLpCLM hs (toRealBesselCLM s ψ)),
    (ψ.postcompCLM Complex.ofRealCLM).coeFn_toLp 2, ψ.coeFn_toLp 2] with x h1 h2 h3
  have hx : (Complex.ofRealCLM.compLp
      (BesselPotentialSpace.realToLpCLM hs (toRealBesselCLM s ψ))) x =
      ((ψ.postcompCLM Complex.ofRealCLM).toLp 2) x := by rw [heq]
  rw [h1, h2, Complex.ofRealCLM_apply, postcompCLM_apply, Complex.ofRealCLM_apply, ← h3] at hx
  exact Complex.ofReal_injective hx

variable (E) in
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Standard real Schwartz Gaussian `x ↦ exp (-‖x‖²)` in `𝓢(E, ℝ)`. -/
def stdRealGaussian : 𝓢(E, ℝ) :=
  (gaussian (V := E) (b := (1 : ℂ)) one_pos).postcompCLM Complex.reCLM

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp]
theorem stdRealGaussian_apply (x : E) : stdRealGaussian E x = Real.exp (-‖x‖ ^ 2) := by
  rw [stdRealGaussian, postcompCLM_apply, Complex.reCLM_apply, gaussian_apply, neg_mul, one_mul,
    ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp]
theorem postcompCLM_ofRealCLM_stdRealGaussian :
    (stdRealGaussian E).postcompCLM Complex.ofRealCLM =
      gaussian (V := E) (b := (1 : ℂ)) one_pos := by
  ext x
  rw [postcompCLM_apply, Complex.ofRealCLM_apply, stdRealGaussian_apply, gaussian_apply, neg_mul,
    one_mul, ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_exp]

end RealEmbedding

end SchwartzMap

namespace BesselPotentialSpace

open _root_.BesselPotentialSpace

section PlancherelAndLaplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable (E) in
/-- Nonzero standard real Gaussian inhabitant `exp (-‖x‖²)` inside `realSubmodule E s`. -/
@[expose]
def realGaussian (s : ℝ) : realSubmodule E s :=
  SchwartzMap.toRealBesselCLM s (SchwartzMap.stdRealGaussian E)

/-- `PaperLib.BesselPotentialSpace.realGaussian E s` is nonzero for every Sobolev order `s`. -/
theorem realGaussian_ne_zero (s : ℝ) : realGaussian E s ≠ 0 := by
  intro h0
  have hdistr : ((realGaussian E s : H^{s}(E)).toDistr : 𝓢'(E, ℂ)) = 0 := by
    rw [h0]
    simp
  have heval := congrArg
    (fun T : 𝓢'(E, ℂ) ↦ T (_root_.SchwartzMap.gaussian (V := E) (b := (1 : ℂ)) one_pos)) hdistr
  simp only [zero_apply] at heval
  have hlhs :
      ((realGaussian E s : H^{s}(E)).toDistr : 𝓢'(E, ℂ))
        (_root_.SchwartzMap.gaussian (V := E) (b := (1 : ℂ)) one_pos) =
        ((∫ x : E, Real.exp (-2 * ‖x‖ ^ 2) : ℝ) : ℂ) := by
    rw [realGaussian, SchwartzMap.toDistr_toRealBesselCLM,
      SchwartzMap.postcompCLM_ofRealCLM_stdRealGaussian, _root_.SchwartzMap.coe_apply]
    have hcongr : (fun x : E ↦
        (_root_.SchwartzMap.gaussian (V := E) (b := (1 : ℂ)) one_pos) x •
          (_root_.SchwartzMap.gaussian (V := E) (b := (1 : ℂ)) one_pos) x) =
        fun x : E ↦ ((Real.exp (-2 * ‖x‖ ^ 2) : ℝ) : ℂ) := by
      ext x
      rw [_root_.SchwartzMap.gaussian_apply, smul_eq_mul, neg_mul, one_mul, ← Complex.exp_add,
        ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_add, ← Complex.ofReal_exp]
      congr 2
      ring
    rw [hcongr, integral_complex_ofReal]
  rw [hlhs, GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) (by norm_num : (0 : ℝ) < 2)]
    at heval
  have hpos : (0 : ℝ) < (Real.pi / 2) ^ (Module.finrank ℝ E / 2 : ℝ) := by positivity
  exact hpos.ne' (Complex.ofReal_injective heval)

/-- `PaperLib.BesselPotentialSpace.realSubmodule E s` is nontrivial for every Sobolev order `s`,
witnessed by `realGaussian E s`. -/
instance instNontrivialRealSubmodule (s : ℝ) : Nontrivial (realSubmodule E s) :=
  ⟨⟨realGaussian E s, 0, realGaussian_ne_zero (E := E) s⟩⟩

/-- For `s ≥ 0` and `u : H^{s}(E)`, the Fourier transform of `u.toLp` is almost everywhere the
weight `(1 + ‖ξ‖²) ^ (s / 2)` times the Fourier transform of the zero-order `L²` part
`(inclusion hs u).toLp`. -/
theorem coeFn_fourier_toLp_of_nonneg {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E)) :
    ((𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
      fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
        ((𝓕 (inclusion hs u).toLp : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ := by
  have hwg : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  have hwc : Continuous fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) :=
    hwg.1.continuous
  have hv_distr : ((inclusion hs u).toLp : 𝓢'(E, ℂ)) = u.toDistr := by
    calc
      ((inclusion hs u).toLp : 𝓢'(E, ℂ))
        = besselPotential E ℂ (-0) ((inclusion hs u).toLp : 𝓢'(E, ℂ)) := by
          rw [neg_zero, besselPotential_zero, ContinuousLinearMap.id_apply]
      _ = (inclusion hs u).toDistr := (inclusion hs u).besselPotential_neg_toLp_eq
      _ = u.toDistr := toDistr_inclusion hs u
  have hloc : LocallyIntegrable
      (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
        ((𝓕 (inclusion hs u).toLp : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ) volume := by
    refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
    have hint := (locallyIntegrable_iff.mp
      ((Lp.memLp (𝓕 (inclusion hs u).toLp)).locallyIntegrable (by norm_num))) K hK
    simpa [smul_eq_mul] using hint.continuousOn_smul hwc.continuousOn hK
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq (𝓕 u.toLp) hloc fun φ ↦ ?_
  rw [← Lp.fourier_toTemperedDistribution_eq u.toLp, ← u.bessel_toDistr_eq_toLp,
    fourier_besselPotential_eq_smulLeftCLM_fourier_apply, ← hv_distr,
    Lp.fourier_toTemperedDistribution_eq, Lp.smulLeftCLM_toTemperedDistribution_apply hwg]
  simp only [smul_eq_mul]

/-- Plancherel Fourier-weight formula for the `H^{s}(E)` norm when `s ≥ 0`. -/
theorem norm_eq_eLpNorm_fourier_of_nonneg {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E)) :
    ‖u‖ =
      (eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
        ((𝓕 (inclusion hs u).toLp : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ) 2 volume).toReal := by
  rw [← norm_fourier_toLp_eq, Lp.norm_def, eLpNorm_congr_ae (coeFn_fourier_toLp_of_nonneg hs u)]

/-- Plancherel Fourier-weight formula for the `H^{2}(E)` norm. -/
theorem norm_two_eq_eLpNorm_fourier (u : H^{2}(E)) :
    ‖u‖ =
      (eLpNorm (fun ξ ↦ ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) *
        ((𝓕 (inclusion (by norm_num : (0 : ℝ) ≤ 2) u).toLp :
          Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ) 2 volume).toReal := by
  simpa using norm_eq_eLpNorm_fourier_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) u

/-- Bounded Laplacian operator `Δ : H^{2}(E) →L[ℂ] Lp ℂ 2 volume`. -/
def laplacianCLM : H^{2}(E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  (-(2 * Real.pi : ℂ) ^ 2) •
    ((toLpₗᵢ E ℂ 2 2).toContinuousLinearEquiv.toContinuousLinearMap -
      ((toLpₗᵢ E ℂ 0 2).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        inclusion (by norm_num : (0 : ℝ) ≤ 2)))

@[simp]
theorem laplacianCLM_apply (u : H^{2}(E)) :
    laplacianCLM u =
      (-(2 * Real.pi : ℂ) ^ 2) •
        (u.toLp - (inclusion (by norm_num : (0 : ℝ) ≤ 2) u).toLp) := by
  simp [laplacianCLM]

/-- As a tempered distribution, `PaperLib.BesselPotentialSpace.laplacianCLM u` equals the
distributional Laplacian `Δ u.toDistr`. -/
theorem toDistr_laplacianCLM (u : H^{2}(E)) :
    (laplacianCLM u : 𝓢'(E, ℂ)) = Δ (u.toDistr : 𝓢'(E, ℂ)) := by
  have hv : ((inclusion (by norm_num : (0 : ℝ) ≤ 2) u).toLp : 𝓢'(E, ℂ)) = u.toDistr := by
    calc
      ((inclusion (by norm_num : (0 : ℝ) ≤ 2) u).toLp : 𝓢'(E, ℂ))
        = besselPotential E ℂ (-0)
            ((inclusion (by norm_num : (0 : ℝ) ≤ 2) u).toLp : 𝓢'(E, ℂ)) := by
          rw [neg_zero, besselPotential_zero, ContinuousLinearMap.id_apply]
      _ = (inclusion (by norm_num : (0 : ℝ) ≤ 2) u).toDistr :=
        (inclusion (by norm_num : (0 : ℝ) ≤ 2) u).besselPotential_neg_toLp_eq
      _ = u.toDistr := toDistr_inclusion _ u
  have hdiff : ((u.toLp - (inclusion (by norm_num : (0 : ℝ) ≤ 2) u).toLp : Lp ℂ 2 volume) :
      𝓢'(E, ℂ)) = -(((2 * Real.pi) ^ 2)⁻¹ • Δ (u.toDistr : 𝓢'(E, ℂ))) := by
    rw [Lp.toTemperedDistribution_sub, hv, ← u.bessel_toDistr_eq_toLp,
      TemperedDistribution.besselPotential_two_eq_sub_laplacian, sub_sub_cancel_left]
  have hreal_c : (-(2 * Real.pi : ℂ) ^ 2) = (((-(2 * Real.pi) ^ 2 : ℝ) : ℂ)) := by
    push_cast
    rfl
  rw [laplacianCLM_apply, Lp.toTemperedDistribution_smul, hdiff, smul_neg, hreal_c,
    show (((-(2 * Real.pi) ^ 2 : ℝ) : ℂ) •
      (((2 * Real.pi) ^ 2)⁻¹ • Δ (u.toDistr : 𝓢'(E, ℂ)))) =
      (-(2 * Real.pi) ^ 2 : ℝ) • (((2 * Real.pi) ^ 2)⁻¹ • Δ (u.toDistr : 𝓢'(E, ℂ))) from
      (RCLike.real_smul_eq_coe_smul _ _).symm,
    smul_smul, show (-(2 * Real.pi) ^ 2 : ℝ) * ((2 * Real.pi) ^ 2)⁻¹ = -1 by field_simp,
    neg_one_smul, neg_neg]

/-- On the Fourier side, `PaperLib.BesselPotentialSpace.laplacianCLM u` multiplies `𝓕 u` by
`-4π² ‖ξ‖²`. -/
theorem coeFn_fourier_laplacianCLM (u : H^{2}(E)) :
    ((𝓕 (laplacianCLM u) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
      fun ξ ↦ ((-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
        ((𝓕 (inclusion (by norm_num : (0 : ℝ) ≤ 2) u).toLp :
          Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ := by
  have h2 : ((𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
      fun ξ ↦ ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) *
        ((𝓕 (inclusion (by norm_num : (0 : ℝ) ≤ 2) u).toLp :
          Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ := by
    filter_upwards [coeFn_fourier_toLp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) u] with ξ hξ
    simpa using hξ
  have hf_sub :
      ((𝓕 (u.toLp - (inclusion (by norm_num : (0 : ℝ) ≤ 2) u).toLp) :
          Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
        ((𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) : E → ℂ) -
          ((𝓕 (inclusion (by norm_num : (0 : ℝ) ≤ 2) u).toLp :
            Lp ℂ 2 (volume : Measure E)) : E → ℂ) := by
    rw [show (𝓕 (u.toLp - (inclusion (by norm_num : (0 : ℝ) ≤ 2) u).toLp) :
          Lp ℂ 2 (volume : Measure E)) =
        𝓕 u.toLp - 𝓕 (inclusion (by norm_num : (0 : ℝ) ≤ 2) u).toLp from
      (Lp.fourierTransformₗᵢ E ℂ).map_sub _ _]
    exact Lp.coeFn_sub _ _
  have hf_smul : ((𝓕 (laplacianCLM u) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
      fun ξ ↦ (-(2 * Real.pi : ℂ) ^ 2) *
        ((𝓕 (u.toLp - (inclusion (by norm_num : (0 : ℝ) ≤ 2) u).toLp) :
          Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ := by
    rw [laplacianCLM_apply, show (𝓕 ((-(2 * Real.pi : ℂ) ^ 2) •
          (u.toLp - (inclusion (by norm_num : (0 : ℝ) ≤ 2) u).toLp)) :
          Lp ℂ 2 (volume : Measure E)) =
        (-(2 * Real.pi : ℂ) ^ 2) •
          𝓕 (u.toLp - (inclusion (by norm_num : (0 : ℝ) ≤ 2) u).toLp) from
      (Lp.fourierTransformₗᵢ E ℂ).map_smul _ _]
    filter_upwards [Lp.coeFn_smul (-(2 * Real.pi : ℂ) ^ 2)
      (𝓕 (u.toLp - (inclusion (by norm_num : (0 : ℝ) ≤ 2) u).toLp))] with ξ hξ
    simpa [smul_eq_mul] using hξ
  filter_upwards [hf_smul, hf_sub, h2] with ξ h1 h2' h3
  rw [h1, h2', Pi.sub_apply, h3]
  push_cast
  ring

/-- On complex Schwartz functions, `PaperLib.BesselPotentialSpace.laplacianCLM` coincides with the
classical Schwartz Laplacian `Δ φ` embedded in `L²`. -/
theorem laplacianCLM_toBesselPotentialSpaceCLM (φ : 𝓢(E, ℂ)) :
    laplacianCLM (_root_.SchwartzMap.toBesselPotentialSpaceCLM 2 2 φ) = (Δ φ).toLp 2 := by
  apply LinearMap.ker_eq_bot.mp
    (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (μ := volume) (p := 2))
  change ((laplacianCLM (_root_.SchwartzMap.toBesselPotentialSpaceCLM 2 2 φ) :
      Lp ℂ 2 volume) : 𝓢'(E, ℂ)) = (((Δ φ).toLp 2 : Lp ℂ 2 volume) : 𝓢'(E, ℂ))
  rw [toDistr_laplacianCLM, _root_.SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    Lp.toTemperedDistribution_toLp_eq, TemperedDistribution.laplacian_toTemperedDistributionCLM_eq]

private lemma imCLM_compLp_laplacianCLM {u : H^{2}(E)} (hu : u ∈ realSubmodule E 2) :
    Complex.imCLM.compLp (laplacianCLM u) = 0 := by
  have him_u : Complex.imCLM.compLp u.toLp = 0 := imCLM_compLp_toLp_of_mem_realSubmodule hu
  have him_v : Complex.imCLM.compLp (inclusion (by norm_num : (0 : ℝ) ≤ 2) u).toLp = 0 :=
    imCLM_compLp_inclusion_toLp (by norm_num) hu
  have hreal_smul : (-(2 * Real.pi : ℂ) ^ 2) •
      (u.toLp - (inclusion (by norm_num : (0 : ℝ) ≤ 2) u).toLp) =
      (-(2 * Real.pi) ^ 2 : ℝ) •
        (u.toLp - (inclusion (by norm_num : (0 : ℝ) ≤ 2) u).toLp) := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    congr 1
    push_cast
    rfl
  rw [laplacianCLM_apply, hreal_smul]
  change (Complex.imCLM.compLpL 2 (volume : Measure E))
    ((-(2 * Real.pi) ^ 2 : ℝ) • (u.toLp - (inclusion (by norm_num : (0 : ℝ) ≤ 2) u).toLp)) = 0
  rw [map_smul, map_sub]
  change (-(2 * Real.pi) ^ 2 : ℝ) •
    (Complex.imCLM.compLp u.toLp -
      Complex.imCLM.compLp (inclusion (by norm_num : (0 : ℝ) ≤ 2) u).toLp) = 0
  rw [him_u, him_v, sub_self, smul_zero]

/-- Bounded real Laplacian operator `Δ : realSubmodule E 2 →L[ℝ] Lp ℝ 2 volume`. -/
def realLaplacianCLM : realSubmodule E 2 →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  (Complex.reCLM.compLpL 2 (volume : Measure E)) ∘L
    (laplacianCLM.restrictScalars ℝ) ∘L
      (realSubmodule E 2).subtypeL

@[simp]
theorem realLaplacianCLM_apply (u : realSubmodule E 2) :
    realLaplacianCLM u = Complex.reCLM.compLp (laplacianCLM u.1) := by
  rfl

/-- Complexifying `realLaplacianCLM u` recovers `laplacianCLM u.1`. -/
theorem ofReal_compLp_realLaplacianCLM (u : realSubmodule E 2) :
    Complex.ofRealCLM.compLp (realLaplacianCLM u) = laplacianCLM u.1 :=
  ofReal_exists_of_imCLM_eq_zero (imCLM_compLp_laplacianCLM u.2)

/-- The tempered distribution of `Complex.ofRealCLM.compLp (realLaplacianCLM u)` is
`Δ (u.1.toDistr)`. -/
theorem toDistr_realLaplacianCLM (u : realSubmodule E 2) :
    ((Complex.ofRealCLM.compLp (realLaplacianCLM u) : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) =
      Δ (u.1.toDistr : 𝓢'(E, ℂ)) := by
  rw [ofReal_compLp_realLaplacianCLM u, toDistr_laplacianCLM]

private lemma inner_real_eq_re_inner_ofReal_compLp (f g : Lp ℝ 2 (volume : Measure E)) :
    inner ℝ f g = (inner ℂ (Complex.ofRealCLM.compLp f) (Complex.ofRealCLM.compLp g)).re := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  have hint := MeasureTheory.L2.integrable_inner (𝕜 := ℂ)
    (Complex.ofRealCLM.compLp f) (Complex.ofRealCLM.compLp g)
  change ∫ x : E, inner ℝ (f x) (g x) =
    Complex.reCLM
      (∫ x : E, inner ℂ (Complex.ofRealCLM.compLp f x) (Complex.ofRealCLM.compLp g x))
  rw [← Complex.reCLM.integral_comp_comm hint]
  refine integral_congr_ae ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp f, Complex.ofRealCLM.coeFn_compLp g] with x h1 h2
  rw [h1, h2, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply, RCLike.inner_apply,
    RCLike.inner_apply]
  simp [mul_comm]

private lemma re_neg_ofReal_mul_mul_conj (r : ℝ) (z : ℂ) :
    (((-r : ℝ) : ℂ) * z * starRingEnd ℂ z).re = -r * ‖z‖ ^ 2 := by
  rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
    Complex.ofReal_re]

/-- Integration-by-parts nonpositivity `⟪u, Δ u⟫_{L²} ≤ 0` for real `H²` functions. -/
theorem inner_realToLp_realLaplacianCLM_nonpos (u : realSubmodule E 2) :
    inner ℝ (realToLpCLM (by norm_num : (0 : ℝ) ≤ 2) u) (realLaplacianCLM u) ≤ 0 := by
  rw [inner_real_eq_re_inner_ofReal_compLp,
    ofReal_compLp_realToLpCLM (by norm_num : (0 : ℝ) ≤ 2) u,
    ofReal_compLp_realLaplacianCLM u]
  let v : Lp ℂ 2 (volume : Measure E) := (inclusion (by norm_num : (0 : ℝ) ≤ 2) u.1).toLp
  change (inner ℂ v (laplacianCLM u.1)).re ≤ 0
  rw [← Lp.inner_fourier_eq v (laplacianCLM u.1), MeasureTheory.L2.inner_def]
  have hint := MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (𝓕 v) (𝓕 (laplacianCLM u.1))
  change (Complex.reCLM (∫ ξ : E, inner ℂ ((𝓕 v : Lp ℂ 2 volume) ξ)
    ((𝓕 (laplacianCLM u.1) : Lp ℂ 2 volume) ξ))) ≤ 0
  rw [← Complex.reCLM.integral_comp_comm hint]
  refine integral_nonpos_of_ae ?_
  filter_upwards [coeFn_fourier_laplacianCLM u.1] with ξ hξ
  change (inner ℂ (((𝓕 v : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ)
    (((𝓕 (laplacianCLM u.1) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ)).re ≤ 0
  rw [hξ, RCLike.inner_apply, re_neg_ofReal_mul_mul_conj]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)

end PlancherelAndLaplacian

end BesselPotentialSpace

end PaperLib
