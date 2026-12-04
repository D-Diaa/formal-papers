module

public import PaperLib.Analysis.Sobolev.HomogeneousBiharmonic
public import PaperLib.Analysis.Sobolev.CriticalRellichSobolev
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.InnerProductSpace.Gram.Rigidity
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Potential
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Linear Isometry Transfer, Surjectivity of `Δ`, and Newtonian Potentials on `DotH2`

This module develops structural and potential-theoretic properties of the real homogeneous
second-order Sobolev space `BiharmonicSchrodinger.DotH2 E` under standard Lean axioms:

1. **Linear isometry transfer**:
   every linear isometry equivalence `e : E ≃ₗᵢ[ℝ] F` induces an isometric equivalence
   `DotH2.congr e : DotH2 E ≃ₗᵢ[ℝ] DotH2 F` intertwining `DotH2.laplacian`,
   `DotH2.toCriticalLp`, radiality `DotH2.IsRadial`, weighted Rellich–Sobolev integrals,
   and the optimal constant `rellichSobolevOptimalConst`.
2. **Surjectivity of the Laplacian on `DotH2 E`**:
   for `0 < Module.finrank ℝ E`, the closed subspace `dotH2Submodule E` equals all of
   `Lp ℝ 2 (volume : Measure E)`, yielding the isometric isomorphism
   `DotH2.ofNegLaplacian : L²(E) ≃ₗᵢ[ℝ] DotH2 E` solving `-Δu = f`.
3. **Newtonian potential representation and Newton's shell theorem**:
   on `EuclideanSpace ℝ (Fin n)` (`5 ≤ n`), the inverse negative Laplacian
   `DotH2.ofNegLaplacian` is represented in `L^{2n/(n-4)}` by convolution with
   `TauCeti.newtonianKernel n`, yielding nonnegativity, strict positivity, absolute-value
   domination, radial monotone decrease via Newton's shell theorem, and an explicit
   nonnegative antitone radial profile for radial nonnegative data.

## Main declarations

* `PaperLib.BiharmonicSchrodinger.DotH2.congr`,
  `PaperLib.BiharmonicSchrodinger.DotH2.laplacian_congr`,
  `PaperLib.BiharmonicSchrodinger.DotH2.laplacian_congr_ae`,
  `PaperLib.BiharmonicSchrodinger.DotH2.toCriticalLp_congr_ae`,
  `PaperLib.BiharmonicSchrodinger.DotH2.isRadial_congr_iff`
* `PaperLib.BiharmonicSchrodinger.integral_weightedRellichSobolev_congr`,
  `PaperLib.BiharmonicSchrodinger.rellichSobolevOptimalConst_eq_of_linearIsometryEquiv`
* `PaperLib.BiharmonicSchrodinger.dotH2Submodule_eq_top`,
  `PaperLib.BiharmonicSchrodinger.DotH2.ofNegLaplacian`,
  `PaperLib.BiharmonicSchrodinger.DotH2.laplacian_ofNegLaplacian`,
  `PaperLib.BiharmonicSchrodinger.DotH2.ofNegLaplacian_symm_apply`
* `PaperLib.BiharmonicSchrodinger.memLp_two_newtonianKernel_convolution`,
  `PaperLib.BiharmonicSchrodinger.integral_toCriticalLp_ofNegLaplacian_mul_testFunction`,
  `PaperLib.BiharmonicSchrodinger.ofReal_toCriticalLp_ofNegLaplacian_ae_eq_lintegral`,
  `PaperLib.BiharmonicSchrodinger.ofReal_abs_toCriticalLp_le_lintegral_abs_laplacian`,
  `PaperLib.BiharmonicSchrodinger.toCriticalLp_ofNegLaplacian_pos_ae`
* `PaperLib.BiharmonicSchrodinger.lintegral_newtonianKernel_radial_antitone`,
  `PaperLib.BiharmonicSchrodinger.DotH2.isRadial_ofNegLaplacian_of_radial`
-/

public section

noncomputable section

open BiharmonicSchrodinger Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped Convolution Distributions ENNReal FourierTransform InnerProductSpace Laplacian
  NNReal Real RealInnerProductSpace SchwartzMap Topology

namespace PaperLib.BiharmonicSchrodinger

/-! ### Part 1: Linear Isometry Transfer for `DotH2` -/

section LinearIsometryTransfer

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

private def testFunctionCongr (e : E ≃ₗᵢ[ℝ] F) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    𝓓((⊤ : Opens F), ℝ) where
  toFun := fun y ↦ (φ : E → ℝ) (e.symm y)
  contDiff' := φ.contDiff.comp e.symm.toContinuousLinearEquiv.contDiff
  hasCompactSupport' := φ.hasCompactSupport.comp_homeomorph e.symm.toHomeomorph
  tsupport_subset' := fun _ _ ↦ trivial

private lemma compMeasurePreserving_laplacianTestFunctionLp (e : E ≃ₗᵢ[ℝ] F)
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    Lp.compMeasurePreservingₗᵢ ℝ e.symm e.symm.measurePreserving
      (laplacianTestFunctionLp φ) =
      laplacianTestFunctionLp (testFunctionCongr e φ) := by
  refine Lp.ext ?_
  have hlap : Δ (testFunctionCongr e φ : F → ℝ) = fun y ↦ Δ (φ : E → ℝ) (e.symm y) := by
    change Δ ((φ : E → ℝ) ∘ e.symm) = _
    rw [TauCeti.laplacian_comp_linearIsometryEquiv_right e.symm (φ : E → ℝ)]
    rfl
  filter_upwards [Lp.coeFn_compMeasurePreserving (laplacianTestFunctionLp φ)
      e.symm.measurePreserving,
    e.symm.measurePreserving.quasiMeasurePreserving.ae_eq_comp
      (laplacianTestFunctionLp_apply_ae φ),
    laplacianTestFunctionLp_apply_ae (testFunctionCongr e φ)] with y hy1 hy2 hy3
  change (Lp.compMeasurePreserving e.symm e.symm.measurePreserving
      (laplacianTestFunctionLp φ) : F → ℝ) y = _
  rw [hy1, hy2, hy3, hlap]
  rfl

private lemma compMeasurePreserving_mem_dotH2Submodule (e : E ≃ₗᵢ[ℝ] F)
    {f : Lp ℝ 2 (volume : Measure E)} (hf : f ∈ (dotH2Submodule E : Set _)) :
    Lp.compMeasurePreservingₗᵢ ℝ e.symm e.symm.measurePreserving f ∈
      (dotH2Submodule F : Set _) := by
  rw [coe_dotH2Submodule] at hf ⊢
  refine MapsTo.closure (fun _ hmem ↦ ?_)
    (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ e.symm e.symm.measurePreserving).continuous hf
  rcases hmem with ⟨φ, rfl⟩
  rw [compMeasurePreserving_laplacianTestFunctionLp e φ]
  exact Set.mem_range_self _

namespace DotH2

/-- **Linear isometry transfer on `DotH2`**: a linear isometry equivalence `e : E ≃ₗᵢ[ℝ] F`
induces an isometric equivalence `DotH2 E ≃ₗᵢ[ℝ] DotH2 F` acting by pullback along `e.symm`. -/
def congr (e : E ≃ₗᵢ[ℝ] F) : DotH2 E ≃ₗᵢ[ℝ] DotH2 F where
  toFun u := ⟨Lp.compMeasurePreservingₗᵢ ℝ e.symm e.symm.measurePreserving u.toLp,
    compMeasurePreserving_mem_dotH2Submodule e u.2⟩
  invFun v := ⟨Lp.compMeasurePreservingₗᵢ ℝ e e.measurePreserving v.toLp, by
    simpa only [LinearIsometryEquiv.symm_symm, SetLike.mem_coe] using
      compMeasurePreserving_mem_dotH2Submodule e.symm v.2⟩
  left_inv u := DotH2.ext <| Lp.ext <| by
    filter_upwards [Lp.coeFn_compMeasurePreserving
        (Lp.compMeasurePreservingₗᵢ ℝ e.symm e.symm.measurePreserving u.toLp) e.measurePreserving,
      e.measurePreserving.quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving u.toLp e.symm.measurePreserving)] with x hx1 hx2
    change (Lp.compMeasurePreserving e e.measurePreserving
        (Lp.compMeasurePreservingₗᵢ ℝ e.symm e.symm.measurePreserving u.toLp) : E → ℝ) x = _
    rw [hx1]
    exact hx2.trans (by simp only [Function.comp_apply, e.symm_apply_apply])
  right_inv v := DotH2.ext <| Lp.ext <| by
    filter_upwards [Lp.coeFn_compMeasurePreserving
        (Lp.compMeasurePreservingₗᵢ ℝ e e.measurePreserving v.toLp) e.symm.measurePreserving,
      e.symm.measurePreserving.quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving v.toLp e.measurePreserving)] with y hy1 hy2
    change (Lp.compMeasurePreserving e.symm e.symm.measurePreserving
        (Lp.compMeasurePreservingₗᵢ ℝ e e.measurePreserving v.toLp) : F → ℝ) y = _
    rw [hy1]
    exact hy2.trans (by simp only [Function.comp_apply, e.apply_symm_apply])
  map_add' _ _ := DotH2.ext (map_add _ _ _)
  map_smul' _ _ := DotH2.ext (map_smul _ _ _)
  norm_map' u := (Lp.compMeasurePreservingₗᵢ ℝ e.symm e.symm.measurePreserving).norm_map u.toLp

/-- `DotH2.laplacian` intertwines `DotH2.congr e` with pullback along `e.symm`. -/
@[simp]
theorem laplacian_congr (e : E ≃ₗᵢ[ℝ] F) (u : DotH2 E) :
    DotH2.laplacian (DotH2.congr e u) =
      Lp.compMeasurePreservingₗᵢ ℝ e.symm e.symm.measurePreserving (DotH2.laplacian u) := by
  rw [DotH2.laplacian_apply, DotH2.laplacian_apply]
  rfl

/-- Almost everywhere, `DotH2.laplacian (DotH2.congr e u)` equals
`y ↦ DotH2.laplacian u (e.symm y)`. -/
theorem laplacian_congr_ae (e : E ≃ₗᵢ[ℝ] F) (u : DotH2 E) :
    (DotH2.laplacian (DotH2.congr e u) : F → ℝ) =ᵐ[volume]
      fun y ↦ DotH2.laplacian u (e.symm y) := by
  rw [DotH2.laplacian_congr]
  exact Lp.coeFn_compMeasurePreserving (DotH2.laplacian u) e.symm.measurePreserving

private lemma congr_ofTestFunctionₗ (e : E ≃ₗᵢ[ℝ] F) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    DotH2.congr e (DotH2.ofTestFunctionₗ φ) = DotH2.ofTestFunctionₗ (testFunctionCongr e φ) :=
  DotH2.ext_laplacian <| by
    rw [DotH2.laplacian_congr, DotH2.laplacian_ofTestFunctionₗ, DotH2.laplacian_ofTestFunctionₗ]
    exact compMeasurePreserving_laplacianTestFunctionLp e φ

/-- Almost everywhere, `DotH2.toCriticalLp hnF (DotH2.congr e u)` equals
`y ↦ DotH2.toCriticalLp hnE u (e.symm y)`. -/
theorem toCriticalLp_congr_ae (hnE : 5 ≤ Module.finrank ℝ E) (hnF : 5 ≤ Module.finrank ℝ F)
    (e : E ≃ₗᵢ[ℝ] F) (u : DotH2 E) :
    (DotH2.toCriticalLp hnF (DotH2.congr e u) : F → ℝ) =ᵐ[volume]
      fun y ↦ DotH2.toCriticalLp hnE u (e.symm y) := by
  have hdim : Module.finrank ℝ E = Module.finrank ℝ F := e.toLinearEquiv.finrank_eq
  let _ := Fact.mk (one_le_criticalSobolevExponent (E := E) hnE)
  let _ := Fact.mk (one_le_criticalSobolevExponent (E := F) hnF)
  let qE : ℝ≥0∞ :=
    ENNReal.ofReal (2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 4))
  let qF : ℝ≥0∞ :=
    ENNReal.ofReal (2 * (Module.finrank ℝ F : ℝ) / ((Module.finrank ℝ F : ℝ) - 4))
  have hq : qE = qF := by simp only [qE, qF, hdim]
  have hT_ex : ∃ T : Lp ℝ qE (volume : Measure E) →L[ℝ] Lp ℝ qF (volume : Measure F),
      ∀ g : Lp ℝ qE (volume : Measure E), (T g : F → ℝ) =ᵐ[volume] fun y ↦ g (e.symm y) := by
    have hgen : ∀ (p₁ p₂ : ℝ≥0∞) [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)], p₁ = p₂ →
        ∃ T : Lp ℝ p₁ (volume : Measure E) →L[ℝ] Lp ℝ p₂ (volume : Measure F),
          ∀ g : Lp ℝ p₁ (volume : Measure E), (T g : F → ℝ) =ᵐ[volume] fun y ↦ g (e.symm y) := by
      rintro p _ _ _ rfl
      exact ⟨(Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := p) ℝ e.symm
        e.symm.measurePreserving).toContinuousLinearMap,
        fun g ↦ Lp.coeFn_compMeasurePreserving g e.symm.measurePreserving⟩
    exact hgen qE qF hq
  obtain ⟨T, hT_ae⟩ := hT_ex
  have heq : DotH2.toCriticalLp hnF (DotH2.congr e u) = T (DotH2.toCriticalLp hnE u) := by
    refine (DotH2.denseRange_ofTestFunctionₗ (E := E)).induction_on u
      (isClosed_eq ((DotH2.toCriticalLp hnF).continuous.comp (DotH2.congr e).continuous)
        (T.continuous.comp (DotH2.toCriticalLp hnE).continuous)) fun φ ↦ ?_
    rw [congr_ofTestFunctionₗ e φ, DotH2.toCriticalLp_ofTestFunctionₗ hnF,
      DotH2.toCriticalLp_ofTestFunctionₗ hnE]
    refine Lp.ext ?_
    filter_upwards [TestFunction.coeFn_ambientToLp (p := qF) (ν := (volume : Measure F))
        (testFunctionCongr e φ),
      hT_ae (TestFunction.ambientToLp qE (volume : Measure E) φ),
      e.symm.measurePreserving.quasiMeasurePreserving.ae_eq_comp
        (TestFunction.coeFn_ambientToLp (p := qE) (ν := (volume : Measure E)) φ)]
      with y hy1 hy2 hy3
    rw [hy1, hy2]
    exact hy3.symm
  rw [heq]
  exact hT_ae (DotH2.toCriticalLp hnE u)

/-- `DotH2.congr e` preserves radiality `DotH2.IsRadial`. -/
theorem isRadial_congr_iff (hnE : 5 ≤ Module.finrank ℝ E) (hnF : 5 ≤ Module.finrank ℝ F)
    (e : E ≃ₗᵢ[ℝ] F) (u : DotH2 E) :
    DotH2.IsRadial hnF (DotH2.congr e u) ↔ DotH2.IsRadial hnE u := by
  rw [DotH2.isRadial_def, DotH2.isRadial_def]
  constructor
  · intro hF Q
    let QF : F ≃ₗᵢ[ℝ] F := (e.symm.trans Q).trans e
    have h1 := hF QF
    have h2 := DotH2.toCriticalLp_congr_ae hnE hnF e u
    have h3 := QF.measurePreserving.quasiMeasurePreserving.ae_eq_comp h2
    have h4 : (fun y : F ↦ DotH2.toCriticalLp hnE u (e.symm (QF y))) =ᵐ[volume]
        fun y : F ↦ DotH2.toCriticalLp hnE u (e.symm y) :=
      h3.symm.trans (h1.trans h2)
    have h5 := e.measurePreserving.quasiMeasurePreserving.ae_eq_comp h4
    filter_upwards [h5] with x hx
    simpa only [Function.comp_apply, QF, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.symm_apply_apply] using hx
  · intro hE Q
    let QE : E ≃ₗᵢ[ℝ] E := (e.trans Q).trans e.symm
    have h1 := DotH2.toCriticalLp_congr_ae hnE hnF e u
    have h2 := Q.measurePreserving.quasiMeasurePreserving.ae_eq_comp h1
    have h3 := e.symm.measurePreserving.quasiMeasurePreserving.ae_eq_comp (hE QE)
    filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
    simp only [Function.comp_apply, QE, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply] at hy2 hy3
    rw [hy2, hy3, ← hy1]

end DotH2

/-- **Linear isometry invariance of the weighted Rellich–Sobolev integral**:
for `e : E ≃ₗᵢ[ℝ] F`, the weighted Rellich–Sobolev integral of `DotH2.congr e u` equals that of
`u`. -/
theorem integral_weightedRellichSobolev_congr (hnE : 5 ≤ Module.finrank ℝ E)
    (hnF : 5 ≤ Module.finrank ℝ F) (e : E ≃ₗᵢ[ℝ] F) (b : ℝ) (u : DotH2 E) :
    ∫ y : F, ‖y‖ ^ (-b) * |DotH2.toCriticalLp hnF (DotH2.congr e u) y| ^
        rellichSobolevExp (Module.finrank ℝ F) b =
      ∫ x : E, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hnE u x| ^
        rellichSobolevExp (Module.finrank ℝ E) b := by
  have hexp : rellichSobolevExp (Module.finrank ℝ F) b =
      rellichSobolevExp (Module.finrank ℝ E) b := by
    rw [e.symm.toLinearEquiv.finrank_eq]
  rw [hexp]
  have hae : (fun y : F ↦ ‖y‖ ^ (-b) * |DotH2.toCriticalLp hnF (DotH2.congr e u) y| ^
        rellichSobolevExp (Module.finrank ℝ E) b) =ᵐ[volume]
      fun y : F ↦ ‖e.symm y‖ ^ (-b) * |DotH2.toCriticalLp hnE u (e.symm y)| ^
        rellichSobolevExp (Module.finrank ℝ E) b := by
    filter_upwards [DotH2.toCriticalLp_congr_ae hnE hnF e u] with y hy
    rw [hy, e.symm.norm_map]
  rw [integral_congr_ae hae]
  have hmp : MeasurePreserving e.symm.toHomeomorph.toMeasurableEquiv volume volume :=
    e.symm.measurePreserving
  exact hmp.integral_comp' (g := fun x : E ↦ ‖x‖ ^ (-b) * |DotH2.toCriticalLp hnE u x| ^
    rellichSobolevExp (Module.finrank ℝ E) b)

/-- **Linear isometry invariance of `rellichSobolevOptimalConst`**:
any linear isometry equivalence `e : E ≃ₗᵢ[ℝ] F` yields
`rellichSobolevOptimalConst E b = rellichSobolevOptimalConst F b`. -/
theorem rellichSobolevOptimalConst_eq_of_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F) (b : ℝ) :
    rellichSobolevOptimalConst E b = rellichSobolevOptimalConst F b := by
  have hdim : Module.finrank ℝ E = Module.finrank ℝ F := e.toLinearEquiv.finrank_eq
  have hexp : rellichSobolevExp (Module.finrank ℝ E) b =
      rellichSobolevExp (Module.finrank ℝ F) b := by rw [hdim]
  by_cases h : 5 ≤ Module.finrank ℝ E ∧ 0 ≤ b ∧ b ≤ 4
  · have hF : 5 ≤ Module.finrank ℝ F ∧ 0 ≤ b ∧ b ≤ 4 := ⟨hdim ▸ h.1, h.2.1, h.2.2⟩
    rw [rellichSobolevOptimalConst_eq_sSup h.1 h.2.1 h.2.2,
      rellichSobolevOptimalConst_eq_sSup hF.1 hF.2.1 hF.2.2]
    congr 1
    ext r
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨DotH2.congr e u, by simpa using hu, ?_⟩
      rw [integral_weightedRellichSobolev_congr h.1 hF.1 e b u, (DotH2.congr e).norm_map, hexp]
    · rintro ⟨v, hv, rfl⟩
      refine ⟨(DotH2.congr e).symm v, by simpa using hv, ?_⟩
      have hcov : DotH2.congr e ((DotH2.congr e).symm v) = v :=
        (DotH2.congr e).apply_symm_apply v
      have hint := integral_weightedRellichSobolev_congr h.1 hF.1 e b ((DotH2.congr e).symm v)
      rw [hcov] at hint
      rw [hint, (DotH2.congr e).symm.norm_map, hexp]
  · have hF : ¬(5 ≤ Module.finrank ℝ F ∧ 0 ≤ b ∧ b ≤ 4) := fun h' ↦
      h ⟨hdim.symm ▸ h'.1, h'.2.1, h'.2.2⟩
    simp only [rellichSobolevOptimalConst_def, h, hF, ↓reduceDIte]

end LinearIsometryTransfer

/-! ### Part 2: Surjectivity of `DotH2.laplacian` -/

section Surjectivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma inner_laplacian_schwartz_real_eq_zero {g : Lp ℝ 2 (volume : Measure E)}
    (hg : ∀ φ : 𝓓((⊤ : Opens E), ℝ), ⟪g, laplacianTestFunctionLp φ⟫_ℝ = 0)
    (s : 𝓢(E, ℝ)) :
    ⟪g, (Δ s).toLp 2 (volume : Measure E)⟫_ℝ = 0 := by
  let L : 𝓢(E, ℝ) →L[ℝ] ℝ :=
    (innerSL ℝ g).comp ((SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure E)).comp
      (LineDeriv.laplacianCLM ℝ E 𝓢(E, ℝ)))
  have hL_apply (u : 𝓢(E, ℝ)) : L u = ⟪g, (Δ u).toLp 2 (volume : Measure E)⟫_ℝ := by
    simp only [L, ContinuousLinearMap.comp_apply, innerSL_apply_apply]; rfl
  rw [← hL_apply s]
  refine (closure_minimal (s := {u : 𝓢(E, ℝ) | HasCompactSupport (u : E → ℝ)})
      (t := {u : 𝓢(E, ℝ) | L u = 0}) (fun u hu ↦ ?_)
      (isClosed_eq L.continuous continuous_const))
    ((SchwartzMap.dense_hasCompactSupport (E := E) (F := ℝ)) s)
  change L u = 0
  rw [hL_apply u]
  let φ : 𝓓((⊤ : Opens E), ℝ) := ⟨u, u.smooth _, hu, fun _ _ ↦ trivial⟩
  have hlp : (Δ u).toLp 2 (volume : Measure E) = laplacianTestFunctionLp φ := Lp.ext <| by
    filter_upwards [(Δ u).coeFn_toLp 2 (volume : Measure E),
      laplacianTestFunctionLp_apply_ae φ] with x hx1 hx2
    rw [hx1, hx2, SchwartzMap.laplacian_apply]; rfl
  rw [hlp]; exact hg φ

private lemma inner_laplacian_schwartz_complex_eq_zero {g : Lp ℝ 2 (volume : Measure E)}
    (hg : ∀ φ : 𝓓((⊤ : Opens E), ℝ), ⟪g, laplacianTestFunctionLp φ⟫_ℝ = 0)
    (s : 𝓢(E, ℂ)) :
    ⟪Complex.ofRealCLM.compLp g, (Δ s).toLp 2 (volume : Measure E)⟫_ℂ = 0 := by
  let sRe : 𝓢(E, ℝ) := s.postcompCLM Complex.reCLM
  let sIm : 𝓢(E, ℝ) := s.postcompCLM Complex.imCLM
  have hs_decomp (x : E) : (Δ s) x = (((Δ sRe) x : ℝ) : ℂ) + Complex.I * (((Δ sIm) x : ℝ) : ℂ) := by
    have hre : ((Δ s) x).re = (Δ sRe) x := by
      rw [show Δ sRe = (Δ s).postcompCLM Complex.reCLM from TauCeti.laplacian_postcompCLM _ s]; rfl
    have him : ((Δ s) x).im = (Δ sIm) x := by
      rw [show Δ sIm = (Δ s).postcompCLM Complex.imCLM from TauCeti.laplacian_postcompCLM _ s]; rfl
    rw [← hre, ← him, mul_comm, Complex.re_add_im]
  have hRe0 : ∫ x : E, (g : E → ℝ) x * (Δ sRe) x = 0 := by
    have h := inner_laplacian_schwartz_real_eq_zero hg sRe
    rw [L2.inner_def] at h
    refine (integral_congr_ae ?_).trans h
    filter_upwards [(Δ sRe).coeFn_toLp 2 (volume : Measure E)] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  have hIm0 : ∫ x : E, (g : E → ℝ) x * (Δ sIm) x = 0 := by
    have h := inner_laplacian_schwartz_real_eq_zero hg sIm
    rw [L2.inner_def] at h
    refine (integral_congr_ae ?_).trans h
    filter_upwards [(Δ sIm).coeFn_toLp 2 (volume : Measure E)] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  have hintRe : Integrable (fun x : E ↦ (((g : E → ℝ) x * (Δ sRe) x : ℝ) : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp ((Lp.memLp g).integrable_mul ((Δ sRe).memLp 2 volume))
  have hintIm : Integrable
      (fun x : E ↦ Complex.I * (((g : E → ℝ) x * (Δ sIm) x : ℝ) : ℂ)) volume :=
    (Complex.ofRealCLM.integrable_comp
      ((Lp.memLp g).integrable_mul ((Δ sIm).memLp 2 volume))).const_mul Complex.I
  rw [L2.inner_def]
  have hae : (fun x : E ↦ ⟪(Complex.ofRealCLM.compLp g : E → ℂ) x,
        ((Δ s).toLp 2 (volume : Measure E) : E → ℂ) x⟫_ℂ) =ᵐ[volume]
      fun x : E ↦ (((g : E → ℝ) x * (Δ sRe) x : ℝ) : ℂ) +
        Complex.I * (((g : E → ℝ) x * (Δ sIm) x : ℝ) : ℂ) := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp g,
      (Δ s).coeFn_toLp 2 (volume : Measure E)] with x hx1 hx2
    rw [hx1, hx2, Complex.ofRealCLM_apply, RCLike.inner_apply, Complex.conj_ofReal, hs_decomp x]
    push_cast; ring
  rw [integral_congr_ae hae, integral_add hintRe hintIm, integral_const_mul]
  have h1 : (∫ x : E, (((g : E → ℝ) x * (Δ sRe) x : ℝ) : ℂ)) =
      ((∫ x : E, (g : E → ℝ) x * (Δ sRe) x : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm ((Lp.memLp g).integrable_mul ((Δ sRe).memLp 2 volume))
  have h2 : (∫ x : E, (((g : E → ℝ) x * (Δ sIm) x : ℝ) : ℂ)) =
      ((∫ x : E, (g : E → ℝ) x * (Δ sIm) x : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm ((Lp.memLp g).integrable_mul ((Δ sIm).memLp 2 volume))
  rw [h1, h2, hRe0, hIm0]; simp

/-- **Density of test-function Laplacians in `L²(E)`**: for any finite-dimensional real inner
product space `E` of positive dimension, `dotH2Submodule E = ⊤`. -/
theorem dotH2Submodule_eq_top (hdim : 0 < Module.finrank ℝ E) :
    dotH2Submodule E = ⊤ := by
  have _ : Nontrivial E := Module.nontrivial_of_finrank_pos hdim
  have hbot : (dotH2Submodule E).toSubmoduleᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro g hg
    have hg_test : ∀ φ : 𝓓((⊤ : Opens E), ℝ), ⟪g, laplacianTestFunctionLp φ⟫_ℝ = 0 := by
      intro φ
      have hmem : laplacianTestFunctionLp φ ∈ (dotH2Submodule E).toSubmodule := by
        have h := (DotH2.ofTestFunctionₗ φ).mem_dotH2Submodule
        rwa [DotH2.ofTestFunctionₗ_def] at h
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).1 hg _ hmem
    let gℂ : Lp ℂ 2 (volume : Measure E) := Complex.ofRealCLM.compLp g
    have hgℂ_schwartz : ∀ s : 𝓢(E, ℂ), ⟪gℂ, (Δ s).toLp 2 (volume : Measure E)⟫_ℂ = 0 :=
      inner_laplacian_schwartz_complex_eq_zero hg_test
    have hfourier_ae : ∀ᵐ ξ ∂(volume : Measure E), ξ ∈ ({0}ᶜ : Set E) →
        ((𝓕 gℂ : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ = 0 := by
      refine (isOpen_compl_singleton (x := (0 : E))).ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (((Lp.memLp (𝓕 gℂ)).locallyIntegrable one_le_two).locallyIntegrableOn _)
        fun η hη_cd hη_cs hη_supp ↦ ?_
      let m : E → ℝ := fun ξ ↦ -(2 * π) ^ 2 * ‖ξ‖ ^ 2
      have hm_cd : ContDiff ℝ (⊤ : ℕ∞) m := contDiff_const.mul (contDiff_norm_sq ℝ)
      have hm_ne : ∀ ξ : E, ξ ≠ 0 → m ξ ≠ 0 := by
        intro ξ hξ
        have hpi : 0 < π := Real.pi_pos
        have hxi : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
        dsimp [m]; nlinarith [sq_pos_of_pos hpi, sq_pos_of_pos hxi]
      let ζ : E → ℂ := fun ξ ↦ ((m ξ)⁻¹ * η ξ : ℝ)
      have hζ_cd : ContDiff ℝ (⊤ : ℕ∞) ζ := by
        rw [contDiff_iff_contDiffAt]
        intro ξ
        by_cases hξ : ξ = 0
        · have hnotmem : ξ ∉ tsupport η := fun hmem ↦ (hη_supp hmem) hξ
          have hzero : ζ =ᶠ[𝓝 ξ] 0 := by
            filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnotmem] with y hy
            have hy0 : η y = 0 := image_eq_zero_of_notMem_tsupport hy
            simp [ζ, hy0]
          exact contDiffAt_const.congr_of_eventuallyEq hzero
        · have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : E ↦ (m y)⁻¹) ξ :=
            (hm_cd.contDiffAt).inv (hm_ne ξ hξ)
          exact Complex.ofRealCLM.contDiff.contDiffAt.comp ξ (h1.mul hη_cd.contDiffAt)
      have hζ_cs : HasCompactSupport ζ :=
        hη_cs.of_isClosed_subset (isClosed_tsupport ζ) (closure_minimal (fun ξ hξ ↦ by
          by_contra hnot
          exact hξ (by simp [ζ, image_eq_zero_of_notMem_tsupport hnot])) (isClosed_tsupport η))
      let ζS : 𝓢(E, ℂ) := hζ_cs.toSchwartzMap hζ_cd
      let ψ : 𝓢(E, ℂ) := 𝓕⁻ ζS
      have hFΔψ (ξ : E) : (𝓕 (Δ ψ)) ξ = (η ξ : ℂ) := by
        rw [SchwartzMap.fourier_laplacian_apply, FourierTransform.fourier_fourierInv_eq]
        change (m ξ) • ζ ξ = (η ξ : ℂ)
        by_cases hξ : ξ = 0
        · have h0 : η ξ = 0 := image_eq_zero_of_notMem_tsupport (fun hm ↦ (hη_supp hm) hξ)
          simp [ζ, h0]
        · rw [Complex.real_smul]; dsimp [ζ]
          rw [← Complex.ofReal_mul, ← mul_assoc, mul_inv_cancel₀ (hm_ne ξ hξ), one_mul]
      have hinner0 : ⟪𝓕 gℂ, (𝓕 (Δ ψ)).toLp 2 (volume : Measure E)⟫_ℂ = 0 := by
        rw [← SchwartzMap.toLp_fourier_eq, Lp.inner_fourier_eq]
        exact hgℂ_schwartz ψ
      rw [L2.inner_def] at hinner0
      have hint_star : ∫ ξ : E, star (((𝓕 gℂ : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ) *
          (η ξ : ℂ) = 0 := by
        refine Eq.trans ?_ hinner0
        refine integral_congr_ae ?_
        filter_upwards [(𝓕 (Δ ψ)).coeFn_toLp 2 (volume : Measure E)] with ξ hξ
        rw [hξ, hFΔψ ξ, RCLike.inner_apply, mul_comm]; rfl
      have hconj : starRingEnd ℂ
          (∫ ξ : E, η ξ • ((𝓕 gℂ : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ) = 0 := by
        rw [← integral_conj]
        refine Eq.trans ?_ hint_star
        refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
        dsimp only
        rw [Complex.real_smul, map_mul, Complex.conj_ofReal, mul_comm]; rfl
      exact (map_eq_zero (starRingEnd ℂ)).1 hconj
    have hne0 : ∀ᵐ ξ ∂(volume : Measure E), ξ ∈ ({0}ᶜ : Set E) := by
      rw [ae_iff]; simp [measure_singleton]
    have hFg0 : 𝓕 gℂ = 0 := Lp.ext <| by
      filter_upwards [hfourier_ae, hne0, Lp.coeFn_zero ℂ 2 (volume : Measure E)] with ξ hξ hne h0
      rw [h0]; exact hξ hne
    have hnorm0 : ‖g‖ = 0 := by
      have h1 : ‖gℂ‖ = ‖g‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Lp.integral_norm_sq_eq_norm_sq,
          ← Lp.integral_norm_sq_eq_norm_sq]
        refine integral_congr_ae ?_
        filter_upwards [Complex.ofRealCLM.coeFn_compLp g] with x hx
        rw [hx, Complex.ofRealCLM_apply, Complex.norm_real]
      rw [← h1, ← Lp.norm_fourier_eq, hFg0, norm_zero]
    exact norm_eq_zero.1 hnorm0
  have hsub : (dotH2Submodule E).toSubmodule = ⊤ := by
    have _ : CompleteSpace (dotH2Submodule E).toSubmodule :=
      (dotH2Submodule E).isClosed.completeSpace_coe
    rw [← (dotH2Submodule E).toSubmodule.orthogonal_orthogonal, hbot,
      Submodule.bot_orthogonal_eq_top]
  exact SetLike.coe_injective (by simpa using congrArg (SetLike.coe) hsub)

namespace DotH2

/-- **Inverse negative Laplacian isomorphism `(-Δ)⁻¹ : L²(E) ≃ₗᵢ[ℝ] DotH2 E`**:
for `0 < Module.finrank ℝ E`, every `f ∈ L²(E)` is the negative Laplacian of a unique element
`DotH2.ofNegLaplacian hdim f : DotH2 E`. -/
def ofNegLaplacian (hdim : 0 < Module.finrank ℝ E) :
    Lp ℝ 2 (volume : Measure E) ≃ₗᵢ[ℝ] DotH2 E where
  toFun f := ⟨-f, by rw [dotH2Submodule_eq_top hdim]; trivial⟩
  invFun u := -DotH2.laplacian u
  left_inv f := by simp [DotH2.laplacian_apply]
  right_inv u := DotH2.ext (by simp [DotH2.laplacian_apply])
  map_add' f g := DotH2.ext (neg_add f g)
  map_smul' c f := DotH2.ext (smul_neg c f).symm
  norm_map' f := norm_neg f

/-- `DotH2.laplacian (DotH2.ofNegLaplacian hdim f) = -f`. -/
@[simp]
theorem laplacian_ofNegLaplacian (hdim : 0 < Module.finrank ℝ E)
    (f : Lp ℝ 2 (volume : Measure E)) :
    DotH2.laplacian (DotH2.ofNegLaplacian hdim f) = -f := by
  rw [DotH2.laplacian_apply]
  rfl

/-- `(DotH2.ofNegLaplacian hdim).symm u = -DotH2.laplacian u`. -/
@[simp]
theorem ofNegLaplacian_symm_apply (hdim : 0 < Module.finrank ℝ E) (u : DotH2 E) :
    (DotH2.ofNegLaplacian hdim).symm u = -DotH2.laplacian u := by
  rw [LinearIsometryEquiv.symm_apply_eq]
  exact DotH2.ext_laplacian (by simp)

end DotH2

end Surjectivity

/-! ### Part 3: Newtonian Potential Representation and Newton's Shell Theorem -/

section NewtonianPotential

private lemma newtonianKernel_nonneg {n : ℕ} (hn : 3 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ TauCeti.newtonianKernel n x := by
  by_cases hx : x = 0
  · rw [hx, TauCeti.newtonianKernel_zero]
  · exact (TauCeti.newtonianKernel_pos n hn hx).le

private lemma measurable_newtonianKernel (n : ℕ) :
    Measurable (TauCeti.newtonianKernel n) := by
  have h : TauCeti.newtonianKernel n = fun x : EuclideanSpace ℝ (Fin n) ↦
      ((n : ℝ) * ((n : ℝ) - 2) *
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
      ‖x‖ ^ (2 - (n : ℝ)) := funext (TauCeti.newtonianKernel_def n)
  rw [h]
  fun_prop

private lemma locallyIntegrable_newtonianKernel_sub {n : ℕ}
    (y : EuclideanSpace ℝ (Fin n)) :
    LocallyIntegrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      TauCeti.newtonianKernel n (y - x)) volume := by
  intro x₀
  refine ⟨closedBall x₀ 1, closedBall_mem_nhds x₀ zero_lt_one, ?_⟩
  have hcomp : IsCompact ((Homeomorph.subLeft y) '' closedBall x₀ 1) :=
    (isCompact_closedBall x₀ 1).image (Homeomorph.subLeft y).continuous
  have hint := (TauCeti.locallyIntegrable_newtonianKernel n).integrableOn_isCompact hcomp
  have hmp : MeasurePreserving (Homeomorph.subLeft y) volume volume :=
    Measure.measurePreserving_sub_left volume y
  have hpre : (Homeomorph.subLeft y) ⁻¹' ((Homeomorph.subLeft y) '' closedBall x₀ 1) =
      closedBall x₀ 1 :=
    Set.preimage_image_eq _ (Homeomorph.subLeft y).injective
  have hback := (hmp.integrableOn_comp_preimage (Homeomorph.subLeft y).measurableEmbedding).2 hint
  rwa [hpre] at hback

private lemma integrable_newtonianKernel_sub_mul_testFunction {n : ℕ}
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) (y : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      TauCeti.newtonianKernel n (y - x) * (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x) volume := by
  simpa only [smul_eq_mul, mul_comm] using
    (locallyIntegrable_newtonianKernel_sub y).integrable_smul_left_of_hasCompactSupport
      ψ.continuous ψ.hasCompactSupport

/-- **Square-integrability of Newtonian potentials of test functions (`5 ≤ n`)**:
for `5 ≤ n` and any test function `ψ ∈ C_c^∞(ℝⁿ)`, the Newtonian potential `Gₙ ⋆ ψ` lies in
`L²(ℝⁿ)`. -/
theorem memLp_two_newtonianKernel_convolution {n : ℕ} (hn : 5 ≤ n)
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    MemLp (TauCeti.newtonianKernel n ⋆ (ψ : EuclideanSpace ℝ (Fin n) → ℝ)) 2 volume := by
  let En := EuclideanSpace ℝ (Fin n)
  have _ : Nontrivial En := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [En]; omega)
  have hcont : Continuous (TauCeti.newtonianKernel n ⋆ (ψ : En → ℝ)) :=
    (TauCeti.contDiff_newtonianKernel_convolution (k := 2) (ψ.contDiff.of_le (by simp))
      ψ.hasCompactSupport).continuous
  obtain ⟨R₀, hR₀⟩ := ψ.hasCompactSupport.isBounded.subset_closedBall (0 : En)
  set R : ℝ := max R₀ 1; have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hR_sub : Function.support (ψ : En → ℝ) ⊆ closedBall (0 : En) R :=
    (subset_tsupport _).trans (hR₀.trans (closedBall_subset_closedBall (le_max_left _ _)))
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : En) (2 * R)).exists_bound_of_continuousOn
    hcont.continuousOn
  set M : ℝ := max M₀ 0; have hM_nn : 0 ≤ M := le_max_right _ _
  have hnℝ : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set C₁ : ℝ := ((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : En) 1))⁻¹
  have hC₁_nn : 0 ≤ C₁ := inv_nonneg.2 (mul_nonneg (mul_nonneg (by linarith) (by linarith))
    (TauCeti.volume_real_unitBall_pos n).le)
  set C₂ : ℝ := C₁ * (1 / 2 : ℝ) ^ (2 - (n : ℝ)) * ∫ t : En, ‖(ψ : En → ℝ) t‖
  have hC₂_nn : 0 ≤ C₂ := mul_nonneg (mul_nonneg hC₁_nn (by positivity))
    (integral_nonneg fun _ ↦ norm_nonneg _)
  let g : ℝ → ℝ := fun r ↦ if r ≤ 2 * R then M ^ 2 else C₂ ^ 2 * r ^ (2 * (2 - (n : ℝ)))
  have hg_int : Integrable (fun x : En ↦ g ‖x‖) volume := by
    rw [MeasureTheory.integrable_fun_norm_addHaar (μ := (volume : Measure En)),
      finrank_euclideanSpace_fin, (Ioc_union_Ioi_eq_Ioi (by linarith : (0 : ℝ) ≤ 2 * R)).symm,
      integrableOn_union]
    refine ⟨(((continuous_pow (n - 1)).mul_const (M ^ 2)).continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self).congr_fun
        (fun r hr ↦ by simp only [smul_eq_mul, g, hr.2, ↓reduceIte]) measurableSet_Ioc, ?_⟩
    refine IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt (by linarith : (3 : ℝ) - n < -1)
      (by linarith : 0 < 2 * R)).const_mul (C₂ ^ 2)) (fun r hr ↦ ?_) measurableSet_Ioi
    have hr_pos : 0 < r := lt_trans (by linarith) hr
    simp only [smul_eq_mul, g, not_le.2 hr, ↓reduceIte]
    have hpow : r ^ (n - 1) * r ^ (2 * (2 - (n : ℝ))) = r ^ (3 - (n : ℝ)) := by
      rw [← Real.rpow_natCast r (n - 1), ← Real.rpow_add hr_pos,
        Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; congr 1; ring
    rw [← hpow]; ring
  refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).2 <|
    hg_int.mono' (hcont.norm.pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hx : ‖x‖ ≤ 2 * R
  · simp only [g, hx, ↓reduceIte]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((hM₀ x (by simpa [mem_closedBall_zero_iff] using hx)).trans (le_max_left _ _)) 2
  · simp only [g, hx, ↓reduceIte]; push Not at hx
    have hnorm_le := TauCeti.norm_newtonianKernel_convolution_le (by omega : 3 ≤ n) hR_sub
      (by linarith)
    have hrpow_le : (‖x‖ - R) ^ (2 - (n : ℝ)) ≤
        (1 / 2 : ℝ) ^ (2 - (n : ℝ)) * ‖x‖ ^ (2 - (n : ℝ)) :=
      (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)).trans_eq
        (Real.mul_rpow (by positivity) (norm_nonneg x))
    have hbound : ‖(TauCeti.newtonianKernel n ⋆ (ψ : En → ℝ)) x‖ ≤ C₂ * ‖x‖ ^ (2 - (n : ℝ)) := by
      calc ‖(TauCeti.newtonianKernel n ⋆ (ψ : En → ℝ)) x‖
          ≤ C₁ * (‖x‖ - R) ^ (2 - (n : ℝ)) * ∫ t : En, ‖(ψ : En → ℝ) t‖ := hnorm_le
        _ ≤ C₁ * ((1 / 2 : ℝ) ^ (2 - (n : ℝ)) * ‖x‖ ^ (2 - (n : ℝ))) *
              ∫ t : En, ‖(ψ : En → ℝ) t‖ := by gcongr
        _ = C₂ * ‖x‖ ^ (2 - (n : ℝ)) := by dsimp [C₂]; ring
    calc ‖(TauCeti.newtonianKernel n ⋆ (ψ : En → ℝ)) x‖ ^ 2
        ≤ (C₂ * ‖x‖ ^ (2 - (n : ℝ))) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbound 2
      _ = C₂ ^ 2 * (‖x‖ ^ (2 - (n : ℝ))) ^ 2 := mul_pow _ _ 2
      _ = C₂ ^ 2 * ‖x‖ ^ (2 * (2 - (n : ℝ))) := by
          rw [← Real.rpow_natCast (‖x‖ ^ (2 - (n : ℝ))) 2, ← Real.rpow_mul (norm_nonneg x)]
          congr 2; norm_num; ring

private lemma integrable_uncurry_newtonianKernel_mul_testFunctions {n : ℕ} (hn : 3 ≤ n)
    (φ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    Integrable (Function.uncurry fun y x : EuclideanSpace ℝ (Fin n) ↦
      TauCeti.newtonianKernel n (y - x) * (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x *
        Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y) (volume.prod volume) := by
  let En := EuclideanSpace ℝ (Fin n)
  have hΔφ_cont : Continuous (Δ (φ : En → ℝ)) := (φ.contDiff.of_le (by simp)).continuous_laplacian
  have hΔφ_cs : HasCompactSupport (Δ (φ : En → ℝ)) := φ.hasCompactSupport.laplacian
  obtain ⟨R₁, hR₁⟩ := ψ.hasCompactSupport.isBounded.subset_closedBall (0 : En)
  obtain ⟨R₂, hR₂⟩ := hΔφ_cs.isBounded.subset_closedBall (0 : En)
  set R : ℝ := max (max R₁ R₂) 1; have hR_pos : 0 < R :=
    lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hψ_supp : Function.support (ψ : En → ℝ) ⊆ closedBall (0 : En) R :=
    (subset_tsupport _).trans (hR₁.trans (closedBall_subset_closedBall
      ((le_max_left _ _).trans (le_max_left _ _))))
  have hΔφ_supp : Function.support (Δ (φ : En → ℝ)) ⊆ closedBall (0 : En) R :=
    (subset_tsupport _).trans (hR₂.trans (closedBall_subset_closedBall
      ((le_max_right _ _).trans (le_max_left _ _))))
  obtain ⟨Mψ₀, hMψ₀⟩ := (isCompact_closedBall (0 : En) R).exists_bound_of_continuousOn
    ψ.continuous.continuousOn
  obtain ⟨Mφ₀, hMφ₀⟩ := (isCompact_closedBall (0 : En) R).exists_bound_of_continuousOn
    hΔφ_cont.continuousOn
  set Mψ : ℝ := max Mψ₀ 0; set Mφ : ℝ := max Mφ₀ 0
  have hMψ_nn : 0 ≤ Mψ := le_max_right _ _; have hMφ_nn : 0 ≤ Mφ := le_max_right _ _
  have hG_int_ball : IntegrableOn (TauCeti.newtonianKernel n)
      (closedBall (0 : En) (2 * R)) volume :=
    (TauCeti.locallyIntegrable_newtonianKernel n).integrableOn_isCompact
      (isCompact_closedBall (0 : En) (2 * R))
  have hmeas : AEStronglyMeasurable (Function.uncurry fun y x : En ↦
      TauCeti.newtonianKernel n (y - x) * (ψ : En → ℝ) x * Δ (φ : En → ℝ) y)
      (volume.prod volume) :=
    ((((measurable_newtonianKernel n).comp (measurable_fst.sub measurable_snd)).mul
      (ψ.continuous.measurable.comp measurable_snd)).mul
      (hΔφ_cont.measurable.comp measurable_fst)).aestronglyMeasurable
  rw [integrable_prod_iff hmeas]
  refine ⟨.of_forall fun y ↦ ?_, ?_⟩
  · simpa only [Function.uncurry_apply_pair] using
      (integrable_newtonianKernel_sub_mul_testFunction ψ y).mul_const (Δ (φ : En → ℝ) y)
  let C : ℝ := Mψ * Mφ * ∫ z in closedBall (0 : En) (2 * R), TauCeti.newtonianKernel n z
  have hC_int : Integrable ((closedBall (0 : En) R).indicator (fun _ : En ↦ C)) volume :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  refine hC_int.mono' hmeas.norm.integral_prod_right' (.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  by_cases hy : y ∈ closedBall (0 : En) R
  · rw [Set.indicator_of_mem hy]
    have hbd : ∫ x : En, ‖TauCeti.newtonianKernel n (y - x) * (ψ : En → ℝ) x *
          Δ (φ : En → ℝ) y‖ ≤
        ∫ x in closedBall (0 : En) R, Mψ * Mφ * TauCeti.newtonianKernel n (y - x) := by
      rw [← integral_indicator measurableSet_closedBall]
      refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
        (IntegrableOn.integrable_indicator (((locallyIntegrable_newtonianKernel_sub y
          ).integrableOn_isCompact (isCompact_closedBall (0 : En) R)).const_mul (Mψ * Mφ))
          measurableSet_closedBall)
        (.of_forall fun x ↦ ?_)
      dsimp only
      by_cases hx : x ∈ closedBall (0 : En) R
      · rw [Set.indicator_of_mem hx, norm_mul, norm_mul,
          Real.norm_of_nonneg (newtonianKernel_nonneg hn _)]
        have h1 : ‖(ψ : En → ℝ) x‖ ≤ Mψ := (hMψ₀ x hx).trans (le_max_left _ _)
        have h2 : ‖Δ (φ : En → ℝ) y‖ ≤ Mφ := (hMφ₀ y hy).trans (le_max_left _ _)
        calc TauCeti.newtonianKernel n (y - x) * ‖(ψ : En → ℝ) x‖ * ‖Δ (φ : En → ℝ) y‖
            ≤ TauCeti.newtonianKernel n (y - x) * Mψ * Mφ :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 (newtonianKernel_nonneg hn _)) h2
                (norm_nonneg _) (mul_nonneg (newtonianKernel_nonneg hn _) hMψ_nn)
          _ = Mψ * Mφ * TauCeti.newtonianKernel n (y - x) := by ring
      · rw [Set.indicator_of_notMem hx]
        have hψ0 : (ψ : En → ℝ) x = 0 := by by_contra hne; exact hx (hψ_supp hne)
        simp [hψ0]
    refine hbd.trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hMψ_nn hMφ_nn)
    have hsub : (fun x : En ↦ y - x) '' closedBall (0 : En) R ⊆ closedBall (0 : En) (2 * R) := by
      rintro z ⟨x, hx, rfl⟩
      rw [mem_closedBall_zero_iff] at hy hx ⊢
      calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
        _ ≤ R + R := add_le_add hy hx
        _ = 2 * R := by ring
    have hmp : MeasurePreserving (Homeomorph.subLeft y).toMeasurableEquiv volume volume :=
      Measure.measurePreserving_sub_left volume y
    have hchg : ∫ x in closedBall (0 : En) R, TauCeti.newtonianKernel n (y - x) =
        ∫ z in (fun x : En ↦ y - x) '' closedBall (0 : En) R, TauCeti.newtonianKernel n z := by
      have hmim : MeasurableSet ((fun x : En ↦ y - x) '' closedBall (0 : En) R) :=
        (Homeomorph.subLeft y).measurableEmbedding.measurableSet_image.2 measurableSet_closedBall
      rw [← integral_indicator measurableSet_closedBall, ← integral_indicator hmim,
        ← hmp.integral_comp' (g := ((fun x : En ↦ y - x) '' closedBall (0 : En) R).indicator
          (TauCeti.newtonianKernel n))]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [Homeomorph.toMeasurableEquiv_coe, Homeomorph.coe_subLeft]
      by_cases hx : x ∈ closedBall (0 : En) R
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (Set.mem_image_of_mem _ hx)]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem]
        rintro ⟨x', hx', hxx'⟩; exact hx ((sub_right_inj.1 hxx') ▸ hx')
    rw [hchg]
    exact setIntegral_mono_set hG_int_ball (.of_forall fun z ↦ newtonianKernel_nonneg hn z)
      (Eventually.of_forall hsub)
  · rw [Set.indicator_of_notMem hy]
    have hΔ0 : Δ (φ : En → ℝ) y = 0 := by by_contra hne; exact hy (hΔφ_supp hne)
    simp [hΔ0]

/-- **Weak Newtonian potential identity on `DotH2 (EuclideanSpace ℝ (Fin n))` (`5 ≤ n`)**:
for every `f : L²(ℝⁿ)` and test function `ψ ∈ C_c^∞(ℝⁿ)`,
`∫ ((-Δ)⁻¹ f) · ψ = ∫ (Gₙ ⋆ ψ) · f`. -/
theorem integral_toCriticalLp_ofNegLaplacian_mul_testFunction {n : ℕ} (hn : 5 ≤ n)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    ∫ x, DotH2.toCriticalLp (by simp [hn]) (DotH2.ofNegLaplacian (by simp; omega) f) x *
        (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x =
      ∫ y, (TauCeti.newtonianKernel n ⋆ (ψ : EuclideanSpace ℝ (Fin n) → ℝ)) y * f y := by
  let En := EuclideanSpace ℝ (Fin n)
  let hn' : 5 ≤ Module.finrank ℝ En := by simp [En, hn]
  let hdim : 0 < Module.finrank ℝ En := by simp [En]; omega
  let _ := Fact.mk (one_le_criticalSobolevExponent (E := En) hn')
  let q : ℝ≥0∞ :=
    ENNReal.ofReal (2 * (Module.finrank ℝ En : ℝ) / ((Module.finrank ℝ En : ℝ) - 4))
  let q' : ℝ≥0∞ := (1 - q⁻¹)⁻¹
  have hqq' : q.HolderConjugate q' := ENNReal.HolderConjugate.inv_one_sub_inv' Fact.out
  let _ : q'.HolderConjugate q := hqq'.symm
  let _ : Fact (1 ≤ q') := ⟨hqq'.symm.one_le _ _⟩
  let GψLp : Lp ℝ 2 (volume : Measure En) := (memLp_two_newtonianKernel_convolution hn ψ).toLp _
  let L₁ : DotH2 En →L[ℝ] ℝ :=
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume : Measure En) q' q
      (TestFunction.ambientToLp q' (volume : Measure En) ψ)).comp (DotH2.toCriticalLp hn')
  let L₂ : DotH2 En →L[ℝ] ℝ := -(innerSL ℝ GψLp).comp DotH2.laplacian
  have hL₁ (u : DotH2 En) : L₁ u = ∫ x : En, DotH2.toCriticalLp hn' u x * (ψ : En → ℝ) x := by
    simp only [L₁, ContinuousLinearMap.comp_apply, ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [TestFunction.coeFn_ambientToLp (p := q') (ν := (volume : Measure En)) ψ]
      with x hx
    rw [ContinuousLinearMap.mul_apply', hx, mul_comm]
  have hL₂ (u : DotH2 En) :
      L₂ u = ∫ y : En, (TauCeti.newtonianKernel n ⋆ (ψ : En → ℝ)) y * (-DotH2.laplacian u y) := by
    simp only [L₂, neg_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, L2.inner_def]
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_two_newtonianKernel_convolution hn ψ).coeFn_toLp] with y hy
    rw [hy, RCLike.inner_apply, conj_trivial]
    ring
  have heq : ∀ u : DotH2 En, L₁ u = L₂ u := fun u ↦ by
    refine (DotH2.denseRange_ofTestFunctionₗ (E := En)).induction_on u
      (isClosed_eq L₁.continuous L₂.continuous) fun φ ↦ ?_
    rw [hL₁, hL₂]
    have h1 : ∫ x : En, DotH2.toCriticalLp hn' (DotH2.ofTestFunctionₗ φ) x * (ψ : En → ℝ) x =
        ∫ x : En, (φ : En → ℝ) x * (ψ : En → ℝ) x := by
      refine integral_congr_ae ?_
      filter_upwards [DotH2.toCriticalLp_ofTestFunctionₗ_ae hn' φ] with x hx
      rw [hx]
    have h2 : ∫ y : En, (TauCeti.newtonianKernel n ⋆ (ψ : En → ℝ)) y *
          (-DotH2.laplacian (DotH2.ofTestFunctionₗ φ) y) =
        -∫ y : En, (TauCeti.newtonianKernel n ⋆ (ψ : En → ℝ)) y * Δ (φ : En → ℝ) y := by
      rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [DotH2.laplacian_ofTestFunctionₗ_ae φ] with y hy
      rw [hy]; ring
    rw [h1, h2]
    have hconv : ∀ y : En, (TauCeti.newtonianKernel n ⋆ (ψ : En → ℝ)) y * Δ (φ : En → ℝ) y =
        ∫ x : En, TauCeti.newtonianKernel n (y - x) * (ψ : En → ℝ) x * Δ (φ : En → ℝ) y := by
      intro y
      have hmp : MeasurePreserving (Homeomorph.subLeft y).toMeasurableEquiv volume volume :=
        Measure.measurePreserving_sub_left volume y
      rw [MeasureTheory.convolution_def, ← integral_mul_const, ← hmp.integral_comp']
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [Homeomorph.toMeasurableEquiv_coe, Homeomorph.coe_subLeft,
        ContinuousLinearMap.lsmul_apply, smul_eq_mul, sub_sub_cancel]
    simp_rw [hconv]
    rw [MeasureTheory.integral_integral_swap
      (integrable_uncurry_newtonianKernel_mul_testFunctions (by omega : 3 ≤ n) φ ψ)]
    rw [← integral_neg]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have hinner : ∫ y : En,
          TauCeti.newtonianKernel n (y - x) * (ψ : En → ℝ) x * Δ (φ : En → ℝ) y =
        (ψ : En → ℝ) x * ∫ y : En, Δ (φ : En → ℝ) y * TauCeti.newtonianKernel n (y - x) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      ring
    dsimp only
    rw [hinner, TauCeti.integral_laplacian_mul_newtonianKernel_sub (by omega) (by omega)
      (φ.contDiff.of_le (by simp)) φ.hasCompactSupport x]
    ring
  have hspec := heq (DotH2.ofNegLaplacian hdim f)
  rw [hL₁, hL₂] at hspec
  refine hspec.trans (integral_congr_ae ?_)
  have hneg : ((-DotH2.laplacian (DotH2.ofNegLaplacian hdim f) : Lp ℝ 2 (volume : Measure En)) :
      En → ℝ) =ᵐ[volume] (f : En → ℝ) := by
    rw [DotH2.laplacian_ofNegLaplacian, neg_neg]
  filter_upwards [Lp.coeFn_neg (DotH2.laplacian (DotH2.ofNegLaplacian hdim f)), hneg] with y hy1 hy2
  have : -((DotH2.laplacian (DotH2.ofNegLaplacian hdim f) : En → ℝ) y) = (f : En → ℝ) y := by
    rw [← Pi.neg_apply, ← hy1, hy2]
  rw [this]

private lemma lintegral_newtonianPotential_mul_testFunction {n : ℕ} (hn : 5 ≤ n)
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hf : 0 ≤ᵐ[volume] (f : EuclideanSpace ℝ (Fin n) → ℝ))
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ))
    (hψ : ∀ x, 0 ≤ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x) :
    (∫⁻ x, (∫⁻ y, ENNReal.ofReal (TauCeti.newtonianKernel n (x - y)) * ENNReal.ofReal (f y)) *
        ENNReal.ofReal ((ψ : EuclideanSpace ℝ (Fin n) → ℝ) x)) =
      ENNReal.ofReal (∫ x,
        DotH2.toCriticalLp (by simp [hn]) (DotH2.ofNegLaplacian (by simp; omega) f) x *
          (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x) ∧
    0 ≤ ∫ x,
      DotH2.toCriticalLp (by simp [hn]) (DotH2.ofNegLaplacian (by simp; omega) f) x *
        (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x := by
  let En := EuclideanSpace ℝ (Fin n)
  let fM : En → ℝ := (Lp.aestronglyMeasurable f).mk f
  have hfM_meas : Measurable fM := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
  have hfM_ae : (f : En → ℝ) =ᵐ[volume] fM := (Lp.aestronglyMeasurable f).ae_eq_mk
  have hI_eq (x : En) :
      (∫⁻ y : En, ENNReal.ofReal (TauCeti.newtonianKernel n (x - y)) * ENNReal.ofReal (f y)) =
        ∫⁻ y : En, ENNReal.ofReal (TauCeti.newtonianKernel n (x - y)) * ENNReal.ofReal (fM y) :=
    lintegral_congr_ae (hfM_ae.mono fun y hy ↦ by dsimp only; rw [hy])
  have hGψ_nn (y : En) : 0 ≤ (TauCeti.newtonianKernel n ⋆ (ψ : En → ℝ)) y := by
    rw [MeasureTheory.convolution_def]
    refine integral_nonneg fun x ↦ ?_
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    exact mul_nonneg (newtonianKernel_nonneg (by omega) _) (hψ (y - x))
  have hGψ_ofReal (y : En) :
      ENNReal.ofReal ((TauCeti.newtonianKernel n ⋆ (ψ : En → ℝ)) y) =
        ∫⁻ x : En, ENNReal.ofReal (TauCeti.newtonianKernel n (y - x)) *
          ENNReal.ofReal ((ψ : En → ℝ) x) := by
    have hmp : MeasurePreserving (Homeomorph.subLeft y).toMeasurableEquiv volume volume :=
      Measure.measurePreserving_sub_left volume y
    rw [MeasureTheory.convolution_def, ← hmp.integral_comp']
    have hconv_eq : (fun x : En ↦ (ContinuousLinearMap.lsmul ℝ ℝ
        (TauCeti.newtonianKernel n ((Homeomorph.subLeft y).toMeasurableEquiv x)))
        ((ψ : En → ℝ) (y - (Homeomorph.subLeft y).toMeasurableEquiv x))) =
        fun x : En ↦ TauCeti.newtonianKernel n (y - x) * (ψ : En → ℝ) x := by
      ext x; simp [smul_eq_mul]
    rw [hconv_eq, ofReal_integral_eq_lintegral_ofReal
      (integrable_newtonianKernel_sub_mul_testFunction ψ y)
      (.of_forall fun x ↦ mul_nonneg (newtonianKernel_nonneg (by omega) _) (hψ x))]
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.ofReal_mul (newtonianKernel_nonneg (by omega) _)]
  have hprod_int : Integrable (fun y : En ↦
      (TauCeti.newtonianKernel n ⋆ (ψ : En → ℝ)) y * (f : En → ℝ) y) volume :=
    (memLp_two_newtonianKernel_convolution hn ψ).integrable_mul (Lp.memLp f)
  have hprod_nn : 0 ≤ᵐ[volume] fun y : En ↦
      (TauCeti.newtonianKernel n ⋆ (ψ : En → ℝ)) y * (f : En → ℝ) y :=
    hf.mono fun y hy ↦ mul_nonneg (hGψ_nn y) hy
  have hRHS_nn : 0 ≤ ∫ y : En, (TauCeti.newtonianKernel n ⋆ (ψ : En → ℝ)) y * (f : En → ℝ) y :=
    integral_nonneg_of_ae hprod_nn
  have hswap : (∫⁻ x : En,
      (∫⁻ y : En, ENNReal.ofReal (TauCeti.newtonianKernel n (x - y)) * ENNReal.ofReal (f y)) *
        ENNReal.ofReal ((ψ : En → ℝ) x)) =
      ∫⁻ y : En, ENNReal.ofReal ((TauCeti.newtonianKernel n ⋆ (ψ : En → ℝ)) y) *
        ENNReal.ofReal (fM y) := by
    calc _
        = ∫⁻ x : En, ∫⁻ y : En,
            ENNReal.ofReal (TauCeti.newtonianKernel n (x - y)) * ENNReal.ofReal (fM y) *
              ENNReal.ofReal ((ψ : En → ℝ) x) := by
          refine lintegral_congr fun x ↦ ?_
          rw [hI_eq x, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      _ = ∫⁻ y : En, ∫⁻ x : En,
            ENNReal.ofReal (TauCeti.newtonianKernel n (x - y)) * ENNReal.ofReal (fM y) *
              ENNReal.ofReal ((ψ : En → ℝ) x) := by
          refine lintegral_lintegral_swap ?_
          exact (((ENNReal.measurable_ofReal.comp ((measurable_newtonianKernel n).comp
            (measurable_fst.sub measurable_snd))).mul
            (ENNReal.measurable_ofReal.comp (hfM_meas.comp measurable_snd))).mul
            (ENNReal.measurable_ofReal.comp (ψ.continuous.measurable.comp
              measurable_fst))).aemeasurable
      _ = ∫⁻ y : En, (∫⁻ x : En, ENNReal.ofReal (TauCeti.newtonianKernel n (y - x)) *
            ENNReal.ofReal ((ψ : En → ℝ) x)) * ENNReal.ofReal (fM y) := by
          refine lintegral_congr fun y ↦ ?_
          rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun x ↦ ?_
          rw [TauCeti.newtonianKernel_sub_comm n x y]; ring
      _ = ∫⁻ y : En, ENNReal.ofReal ((TauCeti.newtonianKernel n ⋆ (ψ : En → ℝ)) y) *
            ENNReal.ofReal (fM y) := lintegral_congr fun y ↦ by rw [hGψ_ofReal y]
  have hlin : (∫⁻ y : En, ENNReal.ofReal ((TauCeti.newtonianKernel n ⋆ (ψ : En → ℝ)) y) *
        ENNReal.ofReal (fM y)) =
      ENNReal.ofReal (∫ y : En,
        (TauCeti.newtonianKernel n ⋆ (ψ : En → ℝ)) y * (f : En → ℝ) y) := by
    rw [ofReal_integral_eq_lintegral_ofReal hprod_int hprod_nn]
    refine lintegral_congr_ae (hfM_ae.mono fun y hy ↦ ?_)
    dsimp only; rw [← hy, ENNReal.ofReal_mul (hGψ_nn y)]
  have hweak := integral_toCriticalLp_ofNegLaplacian_mul_testFunction hn f ψ
  exact ⟨hswap.trans (hlin.trans (congrArg ENNReal.ofReal hweak.symm)), hweak ▸ hRHS_nn⟩

private lemma ae_eq_of_integral_mul_nonneg_testFunction_eq {n : ℕ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : LocallyIntegrable u volume) (hv : LocallyIntegrable v volume)
    (heq : ∀ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ),
      (∀ x, 0 ≤ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x) →
      ∫ x, u x * (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x =
        ∫ x, v x * (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x) :
    u =ᵐ[volume] v := by
  let En := EuclideanSpace ℝ (Fin n)
  have hdiff : ∀ᵐ x ∂(volume : Measure En), u x - v x = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (hu.sub hv) fun g hg_cd hg_cs ↦ ?_
    obtain ⟨R₀, hR₀⟩ := hg_cs.isBounded.subset_closedBall (0 : En)
    set R : ℝ := max R₀ 1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have htsupp_sub : tsupport g ⊆ closedBall (0 : En) R :=
      hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : En) R).exists_bound_of_continuousOn
      hg_cd.continuous.continuousOn
    set M : ℝ := max M₀ 0; have hM_nn : 0 ≤ M := le_max_right _ _
    let bump : ContDiffBump (0 : En) := ⟨R, R + 1, hR_pos, by linarith⟩
    let ψ : 𝓓((⊤ : Opens En), ℝ) :=
      ⟨bump, bump.contDiff, bump.hasCompactSupport, fun _ _ ↦ trivial⟩
    let ψ₁ : 𝓓((⊤ : Opens En), ℝ) :=
      ⟨fun x ↦ g x + M * (ψ : En → ℝ) x, hg_cd.add (contDiff_const.mul ψ.contDiff),
        hg_cs.add (ψ.hasCompactSupport.mul_left), fun _ _ ↦ trivial⟩
    let ψ₂ : 𝓓((⊤ : Opens En), ℝ) := M • ψ
    have hψ₁_nn : ∀ x : En, 0 ≤ (ψ₁ : En → ℝ) x := by
      intro x; change 0 ≤ g x + M * (bump x)
      by_cases hx : x ∈ closedBall (0 : En) R
      · rw [bump.one_of_mem_closedBall hx, mul_one]
        have hle : |g x| ≤ M := (hM₀ x hx).trans (le_max_left M₀ 0)
        linarith [(abs_le.1 hle).1]
      · rw [image_eq_zero_of_notMem_tsupport (fun hmem ↦ hx (htsupp_sub hmem)), zero_add]
        exact mul_nonneg hM_nn bump.nonneg
    have hψ₂_nn : ∀ x : En, 0 ≤ (ψ₂ : En → ℝ) x := fun _ ↦ mul_nonneg hM_nn bump.nonneg
    have hsplit {w : En → ℝ} (hw : LocallyIntegrable w volume) :
        Integrable (fun x : En ↦ w x * g x) volume ∧
        ∫ x : En, w x * (ψ₁ : En → ℝ) x =
          (∫ x : En, w x * g x) + ∫ x : En, w x * (ψ₂ : En → ℝ) x := by
      have hwg : Integrable (fun x : En ↦ w x * g x) volume := by
        simpa only [smul_eq_mul, mul_comm] using
          hw.integrable_smul_left_of_hasCompactSupport hg_cd.continuous hg_cs
      have hw2 : Integrable (fun x : En ↦ w x * (ψ₂ : En → ℝ) x) volume := by
        simpa only [smul_eq_mul, mul_comm] using
          hw.integrable_smul_left_of_hasCompactSupport ψ₂.continuous ψ₂.hasCompactSupport
      refine ⟨hwg, ?_⟩
      rw [← integral_add hwg hw2]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      change w x * (g x + M * bump x) = w x * g x + w x * (M * bump x); ring
    obtain ⟨hintu_g, hsplitu⟩ := hsplit hu
    obtain ⟨hintv_g, hsplitv⟩ := hsplit hv
    have hg_eq : ∫ x : En, u x * g x = ∫ x : En, v x * g x := by
      linarith [hsplitu, hsplitv, heq ψ₁ hψ₁_nn, heq ψ₂ hψ₂_nn]
    rw [show (∫ x : En, g x • (u x - v x)) = (∫ x : En, u x * g x) - ∫ x : En, v x * g x by
      rw [← integral_sub hintu_g hintv_g]
      exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [smul_eq_mul]; ring),
      hg_eq, sub_self]
  exact hdiff.mono fun _ hx ↦ sub_eq_zero.1 hx

/-- **Pointwise Newtonian potential representation for nonnegative `L²` data (`5 ≤ n`)**:
if `0 ≤ᵐ f` in `L²(ℝⁿ)`, then `u = (-Δ)⁻¹ f` is almost everywhere nonnegative and agrees almost
everywhere with the finite extended Lebesgue integral `x ↦ ∫⁻ y, Gₙ(x - y) f(y) dy`. -/
theorem ofReal_toCriticalLp_ofNegLaplacian_ae_eq_lintegral {n : ℕ} (hn : 5 ≤ n)
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hf : 0 ≤ᵐ[volume] (f : EuclideanSpace ℝ (Fin n) → ℝ)) :
    (∀ᵐ x ∂volume,
        0 ≤ DotH2.toCriticalLp (by simp [hn]) (DotH2.ofNegLaplacian (by simp; omega) f) x) ∧
    (∀ᵐ x ∂volume,
        (∫⁻ y, ENNReal.ofReal (TauCeti.newtonianKernel n (x - y)) *
          ENNReal.ofReal (f y)) ≠ ⊤) ∧
    (∀ᵐ x ∂volume,
        ENNReal.ofReal
            (DotH2.toCriticalLp (by simp [hn]) (DotH2.ofNegLaplacian (by simp; omega) f) x) =
          ∫⁻ y, ENNReal.ofReal (TauCeti.newtonianKernel n (x - y)) *
            ENNReal.ofReal (f y)) := by
  let En := EuclideanSpace ℝ (Fin n)
  let hn' : 5 ≤ Module.finrank ℝ En := by simp [En, hn]
  let hdim : 0 < Module.finrank ℝ En := by simp [En]; omega
  let _ := Fact.mk (one_le_criticalSobolevExponent (E := En) hn')
  let uVal : En → ℝ := DotH2.toCriticalLp hn' (DotH2.ofNegLaplacian hdim f)
  let fM : En → ℝ := (Lp.aestronglyMeasurable f).mk f
  have hfM_meas : Measurable fM := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
  have hfM_ae : (f : En → ℝ) =ᵐ[volume] fM := (Lp.aestronglyMeasurable f).ae_eq_mk
  let I : En → ℝ≥0∞ := fun x ↦
    ∫⁻ y : En, ENNReal.ofReal (TauCeti.newtonianKernel n (x - y)) * ENNReal.ofReal (f y)
  have hI_meas : Measurable I := by
    have hfun : I = fun x : En ↦
        ∫⁻ y : En, ENNReal.ofReal (TauCeti.newtonianKernel n (x - y)) * ENNReal.ofReal (fM y) :=
      funext fun x ↦ lintegral_congr_ae (hfM_ae.mono fun y hy ↦ by dsimp only; rw [hy])
    rw [hfun]
    exact Measurable.lintegral_prod_right'
      (((ENNReal.measurable_ofReal.comp ((measurable_newtonianKernel n).comp
        (measurable_fst.sub measurable_snd))).mul
        (ENNReal.measurable_ofReal.comp (hfM_meas.comp measurable_snd))))
  have hball_lt_top (R : ℝ) (hR : 0 < R) : ∫⁻ x in closedBall (0 : En) R, I x < ⊤ := by
    let bump : ContDiffBump (0 : En) := ⟨R, R + 1, hR, by linarith⟩
    let ψ : 𝓓((⊤ : Opens En), ℝ) :=
      ⟨bump, bump.contDiff, bump.hasCompactSupport, fun _ _ ↦ trivial⟩
    have hle : ∫⁻ x in closedBall (0 : En) R, I x ≤
        ∫⁻ x : En, I x * ENNReal.ofReal ((ψ : En → ℝ) x) := by
      rw [← lintegral_indicator measurableSet_closedBall]
      refine lintegral_mono fun x ↦ ?_
      by_cases hx : x ∈ closedBall (0 : En) R
      · rw [Set.indicator_of_mem hx]
        have h1 : (ψ : En → ℝ) x = 1 := bump.one_of_mem_closedBall hx
        rw [h1, ENNReal.ofReal_one, mul_one]
      · rw [Set.indicator_of_notMem hx]; exact bot_le
    refine lt_of_le_of_lt hle ?_
    rw [(lintegral_newtonianPotential_mul_testFunction hn hf ψ fun _ ↦ bump.nonneg).1]
    exact ENNReal.ofReal_lt_top
  have hI_ne_top : ∀ᵐ x ∂volume, I x ≠ ⊤ := by
    have hstep (k : ℕ) : ∀ᵐ x ∂volume.restrict (closedBall (0 : En) ((k : ℝ) + 1)), I x ≠ ⊤ :=
      (ae_lt_top hI_meas (hball_lt_top ((k : ℝ) + 1) (by positivity)).ne).mono fun _ hx ↦ hx.ne
    have hforall : ∀ᵐ x ∂volume, ∀ k : ℕ, x ∈ closedBall (0 : En) ((k : ℝ) + 1) → I x ≠ ⊤ :=
      ae_all_iff.2 fun k ↦ (ae_restrict_iff' measurableSet_closedBall).1 (hstep k)
    filter_upwards [hforall] with x hx
    obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
    exact hx k (by rw [mem_closedBall_zero_iff]; linarith)
  have hI_loc : LocallyIntegrable (fun x : En ↦ (I x).toReal) volume := by
    intro x₀
    let R : ℝ := ‖x₀‖ + 1
    refine ⟨closedBall (0 : En) R,
      closedBall_mem_nhds_of_mem (by rw [mem_ball_zero_iff]; linarith),
      (hI_meas.ennreal_toReal).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) (hball_lt_top R (by positivity))
    rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  have hlu : LocallyIntegrable uVal volume :=
    (Lp.memLp (DotH2.toCriticalLp hn' (DotH2.ofNegLaplacian hdim f))).locallyIntegrable Fact.out
  have hEq_ae : (fun x : En ↦ (I x).toReal) =ᵐ[volume] uVal :=
    ae_eq_of_integral_mul_nonneg_testFunction_eq hI_loc hlu fun ψ hψ ↦ by
      have hint : Integrable (fun x : En ↦ (I x).toReal * (ψ : En → ℝ) x) volume := by
        simpa only [smul_eq_mul, mul_comm] using
          hI_loc.integrable_smul_left_of_hasCompactSupport ψ.continuous ψ.hasCompactSupport
      have hnn1 : 0 ≤ ∫ x : En, (I x).toReal * (ψ : En → ℝ) x :=
        integral_nonneg fun x ↦ mul_nonneg ENNReal.toReal_nonneg (hψ x)
      have hton := lintegral_newtonianPotential_mul_testFunction hn hf ψ hψ
      have hofReal : ENNReal.ofReal (∫ x : En, (I x).toReal * (ψ : En → ℝ) x) =
          ENNReal.ofReal (∫ x : En, uVal x * (ψ : En → ℝ) x) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint
            (.of_forall fun x ↦ mul_nonneg ENNReal.toReal_nonneg (hψ x)), ← hton.1]
        refine lintegral_congr_ae (hI_ne_top.mono fun x hx ↦ ?_)
        dsimp only; rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx]
      exact (ENNReal.ofReal_eq_ofReal_iff hnn1 hton.2).1 hofReal
  refine ⟨?_, hI_ne_top, ?_⟩
  · filter_upwards [hEq_ae] with x hx
    change 0 ≤ uVal x; rw [← hx]; exact ENNReal.toReal_nonneg
  · filter_upwards [hEq_ae, hI_ne_top] with x hx hfin
    change ENNReal.ofReal (uVal x) = I x; rw [← hx, ENNReal.ofReal_toReal hfin]

/-- **Pointwise absolute-value Newtonian potential domination on `DotH2` (`5 ≤ n`)**:
for every `u : DotH2 (EuclideanSpace ℝ (Fin n))`, the Newtonian potential of `|Δu|` is almost
everywhere finite and dominates `|u|` almost everywhere. -/
theorem ofReal_abs_toCriticalLp_le_lintegral_abs_laplacian {n : ℕ} (hn : 5 ≤ n)
    (u : DotH2 (EuclideanSpace ℝ (Fin n))) :
    (∀ᵐ x ∂volume,
        (∫⁻ y, ENNReal.ofReal (TauCeti.newtonianKernel n (x - y)) *
          ENNReal.ofReal |DotH2.laplacian u y|) ≠ ⊤) ∧
    (∀ᵐ x ∂volume,
        ENNReal.ofReal |DotH2.toCriticalLp (by simp [hn]) u x| ≤
          ∫⁻ y, ENNReal.ofReal (TauCeti.newtonianKernel n (x - y)) *
            ENNReal.ofReal |DotH2.laplacian u y|) := by
  let En := EuclideanSpace ℝ (Fin n)
  let hn' : 5 ≤ Module.finrank ℝ En := by simp [En, hn]
  let hdim : 0 < Module.finrank ℝ En := by simp [En]; omega
  let _ := Fact.mk (one_le_criticalSobolevExponent (E := En) hn')
  let f : Lp ℝ 2 (volume : Measure En) := -DotH2.laplacian u
  have hu_eq : u = DotH2.ofNegLaplacian hdim f :=
    DotH2.ext_laplacian (by rw [DotH2.laplacian_ofNegLaplacian]; simp [f])
  have hf_mem := Lp.memLp f
  have hpos_mem : MemLp (fun y : En ↦ max (f y) 0) 2 (volume : Measure En) := by
    refine hf_mem.norm.mono' ((Lp.aestronglyMeasurable f).sup aestronglyMeasurable_const)
      (.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hneg_mem : MemLp (fun y : En ↦ max (-f y) 0) 2 (volume : Measure En) := by
    refine hf_mem.norm.mono' ((Lp.aestronglyMeasurable f).neg.sup aestronglyMeasurable_const)
      (.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
    exact max_le (neg_le_abs _) (abs_nonneg _)
  let fPos : Lp ℝ 2 (volume : Measure En) := hpos_mem.toLp _
  let fNeg : Lp ℝ 2 (volume : Measure En) := hneg_mem.toLp _
  have hfPos_nn : 0 ≤ᵐ[volume] (fPos : En → ℝ) :=
    hpos_mem.coeFn_toLp.mono fun y hy ↦ by rw [hy]; exact le_max_right _ _
  have hfNeg_nn : 0 ≤ᵐ[volume] (fNeg : En → ℝ) :=
    hneg_mem.coeFn_toLp.mono fun y hy ↦ by rw [hy]; exact le_max_right _ _
  have hf_sub : f = fPos - fNeg := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub fPos fNeg, hpos_mem.coeFn_toLp, hneg_mem.coeFn_toLp]
      with y hsub hp hng
    rw [hsub, Pi.sub_apply, hp, hng]
    rcases le_total (f y) 0 with hle | hge
    · rw [max_eq_right hle, max_eq_left (neg_nonneg.2 hle)]; ring
    · rw [max_eq_left hge, max_eq_right (neg_nonpos.2 hge)]; ring
  have habs_ae : (fun y : En ↦ ENNReal.ofReal |DotH2.laplacian u y|) =ᵐ[volume]
      fun y : En ↦ ENNReal.ofReal (fPos y) + ENNReal.ofReal (fNeg y) := by
    filter_upwards [Lp.coeFn_neg (DotH2.laplacian u), hpos_mem.coeFn_toLp, hneg_mem.coeFn_toLp]
      with y hneg hp hng
    have hf_y : (f : En → ℝ) y = -DotH2.laplacian u y := hneg
    rw [hp, hng, ← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
    congr 1
    rw [← abs_neg, ← hf_y]
    rcases le_total (f y) 0 with hle | hge
    · rw [abs_of_nonpos hle, max_eq_right hle, max_eq_left (neg_nonneg.2 hle), zero_add]
    · rw [abs_of_nonneg hge, max_eq_left hge, max_eq_right (neg_nonpos.2 hge), add_zero]
  obtain ⟨huPos_nn, hIPos_fin, hIPos_eq⟩ :=
    ofReal_toCriticalLp_ofNegLaplacian_ae_eq_lintegral hn hfPos_nn
  obtain ⟨huNeg_nn, hINeg_fin, hINeg_eq⟩ :=
    ofReal_toCriticalLp_ofNegLaplacian_ae_eq_lintegral hn hfNeg_nn
  have hu_decomp : (DotH2.toCriticalLp hn' u : En → ℝ) =ᵐ[volume]
      fun x : En ↦
        DotH2.toCriticalLp hn' (DotH2.ofNegLaplacian hdim fPos) x -
          DotH2.toCriticalLp hn' (DotH2.ofNegLaplacian hdim fNeg) x := by
    have hmap : DotH2.toCriticalLp hn' u =
        DotH2.toCriticalLp hn' (DotH2.ofNegLaplacian hdim fPos) -
          DotH2.toCriticalLp hn' (DotH2.ofNegLaplacian hdim fNeg) := by
      rw [hu_eq, hf_sub, map_sub, map_sub]
    rw [hmap]
    exact Lp.coeFn_sub _ _
  have hsum_eq (x : En) :
      (∫⁻ y : En, ENNReal.ofReal (TauCeti.newtonianKernel n (x - y)) *
          ENNReal.ofReal |DotH2.laplacian u y|) =
        (∫⁻ y : En, ENNReal.ofReal (TauCeti.newtonianKernel n (x - y)) * ENNReal.ofReal (fPos y)) +
        (∫⁻ y : En, ENNReal.ofReal (TauCeti.newtonianKernel n (x -
          y)) * ENNReal.ofReal (fNeg y)) := by
    have hmeasPos : AEMeasurable (fun y : En ↦
        ENNReal.ofReal (TauCeti.newtonianKernel n (x - y)) * ENNReal.ofReal (fPos y)) volume :=
      (ENNReal.measurable_ofReal.comp ((measurable_newtonianKernel n).comp
        (measurable_const.sub measurable_id))).aemeasurable.mul
        (ENNReal.measurable_ofReal.comp_aemeasurable
          (Lp.aestronglyMeasurable fPos).aemeasurable)
    rw [← lintegral_add_left' hmeasPos]
    refine lintegral_congr_ae (habs_ae.mono fun y hy ↦ ?_)
    dsimp only at hy ⊢
    rw [hy, mul_add]
  refine ⟨?_, ?_⟩
  · filter_upwards [hIPos_fin, hINeg_fin] with x hx1 hx2
    rw [hsum_eq x]
    exact ENNReal.add_ne_top.2 ⟨hx1, hx2⟩
  · filter_upwards [hu_decomp, huPos_nn, huNeg_nn, hIPos_eq, hINeg_eq]
      with x hdec hp hng hIp hIn
    rw [hsum_eq x, ← hIp, ← hIn, ← ENNReal.ofReal_add hp hng]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hdec]
    calc |DotH2.toCriticalLp hn' (DotH2.ofNegLaplacian hdim fPos) x -
            DotH2.toCriticalLp hn' (DotH2.ofNegLaplacian hdim fNeg) x|
        ≤ |DotH2.toCriticalLp hn' (DotH2.ofNegLaplacian hdim fPos) x| +
            |DotH2.toCriticalLp hn' (DotH2.ofNegLaplacian hdim fNeg) x| := abs_sub _ _
      _ = DotH2.toCriticalLp hn' (DotH2.ofNegLaplacian hdim fPos) x +
            DotH2.toCriticalLp hn' (DotH2.ofNegLaplacian hdim fNeg) x := by
          rw [abs_of_nonneg hp, abs_of_nonneg hng]

/-- **Strict positivity of the Newtonian potential for nonzero nonnegative `L²` data (`5 ≤ n`)**:
if `0 ≤ᵐ f` and `f ≠ 0`, then `(-Δ)⁻¹ f > 0` almost everywhere on `ℝⁿ`. -/
theorem toCriticalLp_ofNegLaplacian_pos_ae {n : ℕ} (hn : 5 ≤ n)
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hf : 0 ≤ᵐ[volume] (f : EuclideanSpace ℝ (Fin n) → ℝ)) (hf_ne : f ≠ 0) :
    ∀ᵐ x ∂volume,
      0 < DotH2.toCriticalLp (by simp [hn]) (DotH2.ofNegLaplacian (by simp; omega) f) x := by
  let En := EuclideanSpace ℝ (Fin n)
  have _ : Nontrivial En := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [En]; omega)
  obtain ⟨_, hfin, heq⟩ := ofReal_toCriticalLp_ofNegLaplacian_ae_eq_lintegral hn hf
  have hI_pos : ∀ x : En,
      0 < ∫⁻ y : En, ENNReal.ofReal (TauCeti.newtonianKernel n (x - y)) * ENNReal.ofReal (f y) := by
    intro x
    rw [pos_iff_ne_zero]
    intro hzero
    have hmeas : AEMeasurable (fun y : En ↦
        ENNReal.ofReal (TauCeti.newtonianKernel n (x - y)) * ENNReal.ofReal (f y)) volume :=
      (ENNReal.measurable_ofReal.comp ((measurable_newtonianKernel n).comp
        (measurable_const.sub measurable_id))).aemeasurable.mul
        (ENNReal.measurable_ofReal.comp_aemeasurable (Lp.aestronglyMeasurable f).aemeasurable)
    have hae0 := (lintegral_eq_zero_iff' hmeas).1 hzero
    have hnull : ∀ᵐ y : En ∂volume, y ≠ x := by rw [ae_iff]; simp [measure_singleton]
    have hf0 : (f : En → ℝ) =ᵐ[volume] 0 := by
      filter_upwards [hae0, hnull, hf] with y hy hne hnn
      have hGpos : 0 < ENNReal.ofReal (TauCeti.newtonianKernel n (x - y)) :=
        ENNReal.ofReal_pos.2 (TauCeti.newtonianKernel_pos n (by omega) (sub_ne_zero.2 hne.symm))
      have hfy0 : ENNReal.ofReal (f y) = 0 := (mul_eq_zero.1 hy).resolve_left hGpos.ne'
      exact le_antisymm (ENNReal.ofReal_eq_zero.1 hfy0) hnn
    exact hf_ne (Lp.ext (hf0.trans (Lp.coeFn_zero ℝ 2 volume).symm))
  filter_upwards [hfin, heq] with x _ hx
  have hpos : 0 < ENNReal.ofReal
      (DotH2.toCriticalLp (by simp [hn]) (DotH2.ofNegLaplacian (by simp; omega) f) x) := by
    rw [hx]; exact hI_pos x
  exact ENNReal.ofReal_pos.1 hpos

private lemma lintegral_toSphere_newtonianKernel_sub {n : ℕ} (hn : 3 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) (hxr : ‖x‖ ≠ r) :
    (∫⁻ ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ENNReal.ofReal (TauCeti.newtonianKernel n (r • (ω : EuclideanSpace ℝ (Fin n)) - x))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) =
      ENNReal.ofReal ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ *
        ((n : ℝ) * ((n : ℝ) - 2) *
          volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
        (max r ‖x‖) ^ (2 - (n : ℝ))) := by
  let En := EuclideanSpace ℝ (Fin n)
  let c : ℝ := ((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : En) 1))⁻¹
  have hcase_lt : ∀ (z : En) (ρ : ℝ), 0 < ρ → ρ < ‖z‖ →
      (∫⁻ ω : sphere (0 : En) 1,
          ENNReal.ofReal (TauCeti.newtonianKernel n (ρ • (ω : En) - z))
          ∂(volume : Measure En).toSphere) =
        ENNReal.ofReal ((volume : Measure En).toSphere.real univ * c * ‖z‖ ^ (2 - (n : ℝ))) := by
    intro z ρ hρ hρz
    have hsub : closedBall (0 : En) ρ ⊆ ({z}ᶜ : Set En) := by
      intro y hy hEq
      rw [mem_closedBall_zero_iff] at hy
      rw [Set.mem_singleton_iff.1 hEq] at hy
      linarith
    have hharm : InnerProductSpace.HarmonicOnNhd
        (fun y : En ↦ TauCeti.newtonianKernel n (y - z)) (closedBall (0 : En) ρ) :=
      (TauCeti.harmonicOnNhd_newtonianKernel_sub n z).mono hsub
    have hmv := hharm.integral_toSphere_eq (μ := (volume : Measure En)) hρ.le
    simp only [zero_add, zero_sub, smul_eq_mul] at hmv
    have hcont_sphere : Continuous (fun ω : sphere (0 : En) 1 ↦
        TauCeti.newtonianKernel n (ρ • (ω : En) - z)) := by
      have hcont_on : ContinuousOn (fun y : En ↦ TauCeti.newtonianKernel n (y - z))
          (closedBall (0 : En) ρ) := hharm.contDiffOn.continuousOn
      refine hcont_on.comp_continuous
        ((continuous_const_smul ρ).comp continuous_subtype_val) fun ω ↦ ?_
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hρ.le,
        norm_eq_of_mem_sphere ω, mul_one]
    have hint_sphere : Integrable (fun ω : sphere (0 : En) 1 ↦
        TauCeti.newtonianKernel n (ρ • (ω : En) - z)) (volume : Measure En).toSphere :=
      hcont_sphere.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sphere
        (.of_forall fun _ ↦ newtonianKernel_nonneg hn _), hmv]
    congr 1
    rw [TauCeti.newtonianKernel_def, norm_neg]; dsimp [c]; ring
  rcases lt_or_gt_of_ne hxr with hlt | hgt
  · rw [max_eq_left hlt.le]
    by_cases hx0 : x = 0
    · subst hx0
      have hconst : ∀ ω : sphere (0 : En) 1,
          TauCeti.newtonianKernel n (r • (ω : En) - 0) = c * r ^ (2 - (n : ℝ)) := by
        intro ω
        rw [sub_zero, TauCeti.newtonianKernel_def, norm_smul, Real.norm_of_nonneg hr.le,
          norm_eq_of_mem_sphere ω, mul_one]
      have hc_nn : 0 ≤ c := by
        have hnℝ : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        exact inv_nonneg.2 (mul_nonneg (mul_nonneg (by linarith) (by linarith))
          (TauCeti.volume_real_unitBall_pos n).le)
      simp_rw [hconst]
      rw [lintegral_const, ← MeasureTheory.ofReal_measureReal,
        ← ENNReal.ofReal_mul (mul_nonneg hc_nn (by positivity)),
        mul_comm (c * r ^ (2 - (n : ℝ))), mul_assoc]
    · set s : ℝ := ‖x‖
      have hs_pos : 0 < s := norm_pos_iff.2 hx0
      let x' : En := (r / s) • x
      have hx'_norm : ‖x'‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hs_pos.le),
          div_mul_cancel₀ r hs_pos.ne']
      have hdist_eq : ∀ ω : sphere (0 : En) 1,
          ‖r • (ω : En) - x‖ = ‖s • (ω : En) - x'‖ := by
        intro ω
        have hsq : ‖r • (ω : En) - x‖ ^ 2 = ‖s • (ω : En) - x'‖ ^ 2 := by
          rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, hx'_norm,
            Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hs_pos.le,
            norm_eq_of_mem_sphere ω, mul_one, mul_one,
            inner_smul_left, inner_smul_left, inner_smul_right]
          dsimp [x', s]
          simp only [conj_trivial]
          field_simp [hs_pos.ne']
          ring
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
      have hG_eq : ∀ ω : sphere (0 : En) 1,
          TauCeti.newtonianKernel n (r • (ω : En) - x) =
            TauCeti.newtonianKernel n (s • (ω : En) - x') := fun ω ↦ by
        rw [TauCeti.newtonianKernel_def, TauCeti.newtonianKernel_def, hdist_eq ω]
      simp_rw [hG_eq]
      rw [hcase_lt x' s hs_pos (by rw [hx'_norm]; exact hlt), hx'_norm]
  · rw [max_eq_right hgt.le]
    exact hcase_lt x r hr hgt

private lemma lintegral_newtonianKernel_radial_antitone_aux {n : ℕ} (hn : 3 ≤ n)
    {h : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hh_meas : Measurable h)
    (hh_inv : ∀ Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      (fun y ↦ h (Q y)) =ᵐ[volume] h) :
    (∀ x₁ x₂ : EuclideanSpace ℝ (Fin n), ‖x₁‖ = ‖x₂‖ →
      (∫⁻ y, ENNReal.ofReal (TauCeti.newtonianKernel n (x₁ - y)) * h y) =
        ∫⁻ y, ENNReal.ofReal (TauCeti.newtonianKernel n (x₂ - y)) * h y) ∧
    (∀ x₁ x₂ : EuclideanSpace ℝ (Fin n), 0 < ‖x₁‖ → ‖x₁‖ ≤ ‖x₂‖ →
      (∫⁻ y, ENNReal.ofReal (TauCeti.newtonianKernel n (x₂ - y)) * h y) ≤
        ∫⁻ y, ENNReal.ofReal (TauCeti.newtonianKernel n (x₁ - y)) * h y) := by
  let En := EuclideanSpace ℝ (Fin n)
  have _ : Nontrivial En := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [En]; omega)
  let I : En → ℝ≥0∞ := fun x ↦
    ∫⁻ y : En, ENNReal.ofReal (TauCeti.newtonianKernel n (x - y)) * h y
  have hI_rad : ∀ x₁ x₂ : En, ‖x₁‖ = ‖x₂‖ → I x₁ = I x₂ := by
    intro x₁ x₂ hnorm
    obtain ⟨Q, hQ⟩ := TauCeti.exists_linearIsometryEquiv_of_inner_eq
      (v := fun _ : Unit ↦ x₁) (w := fun _ : Unit ↦ x₂) fun _ _ ↦ by
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnorm]
    have hQx : Q x₁ = x₂ := hQ ()
    have hmeas_g : Measurable (fun y : En ↦
        ENNReal.ofReal (TauCeti.newtonianKernel n (x₂ - y)) * h y) :=
      (ENNReal.measurable_ofReal.comp ((measurable_newtonianKernel n).comp
        ((measurable_const (a := x₂)).sub measurable_id))).mul hh_meas
    calc I x₁
        = ∫⁻ z : En, ENNReal.ofReal (TauCeti.newtonianKernel n (x₂ - Q z)) * h (Q z) := by
          refine lintegral_congr_ae ((hh_inv Q).mono fun z hz ↦ ?_)
          dsimp only at hz ⊢
          rw [← hQx, ← map_sub Q x₁ z, TauCeti.newtonianKernel_map_linearIsometryEquiv, hz]
      _ = I x₂ := Q.measurePreserving.lintegral_comp hmeas_g
  have hformula (x : En) (hx : 0 < ‖x‖) :
      (volume : Measure En).toSphere univ * I x =
        ∫⁻ y : En, ENNReal.ofReal ((volume : Measure En).toSphere.real univ *
          ((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : En) 1))⁻¹ *
          (max ‖x‖ ‖y‖) ^ (2 - (n : ℝ))) * h y := by
    have hconst : (volume : Measure En).toSphere univ * I x =
        ∫⁻ ω : sphere (0 : En) 1, I (‖x‖ • (ω : En)) ∂(volume : Measure En).toSphere := by
      have hpt : ∀ ω : sphere (0 : En) 1, I (‖x‖ • (ω : En)) = I x := fun ω ↦
        hI_rad _ _ (by rw [norm_smul, Real.norm_of_nonneg hx.le, norm_eq_of_mem_sphere ω, mul_one])
      rw [lintegral_congr hpt, lintegral_const, mul_comm]
    rw [hconst]
    have hswap : (∫⁻ ω : sphere (0 : En) 1, I (‖x‖ • (ω : En)) ∂(volume : Measure En).toSphere) =
        ∫⁻ y : En, (∫⁻ ω : sphere (0 : En) 1,
          ENNReal.ofReal (TauCeti.newtonianKernel n (‖x‖ • (ω : En) - y))
          ∂(volume : Measure En).toSphere) * h y := by
      dsimp only [I]
      have hcont_sub : Continuous (fun p : sphere (0 : En) 1 × En ↦ ‖x‖ • (p.1 : En) - p.2) :=
        ((continuous_const_smul ‖x‖).comp (continuous_subtype_val.comp continuous_fst)).sub
          continuous_snd
      have hmeas_prod : Measurable (Function.uncurry fun (ω : sphere (0 : En) 1) (y : En) ↦
          ENNReal.ofReal (TauCeti.newtonianKernel n (‖x‖ • (ω : En) - y)) * h y) :=
        (ENNReal.measurable_ofReal.comp
          ((measurable_newtonianKernel n).comp hcont_sub.measurable)).mul
          (hh_meas.comp measurable_snd)
      rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
      refine lintegral_congr fun y ↦ ?_
      have hmeas_ω : Measurable (fun ω : sphere (0 : En) 1 ↦
          ENNReal.ofReal (TauCeti.newtonianKernel n (‖x‖ • (ω : En) - y))) :=
        ENNReal.measurable_ofReal.comp ((measurable_newtonianKernel n).comp
          (((continuous_const_smul ‖x‖).comp continuous_subtype_val).sub
            continuous_const).measurable)
      rw [lintegral_mul_const _ hmeas_ω]
    rw [hswap]
    have hnull : ∀ᵐ y : En ∂volume, ‖y‖ ≠ ‖x‖ := by
      rw [ae_iff, show {y : En | ¬‖y‖ ≠ ‖x‖} = sphere (0 : En) ‖x‖ by ext y; simp]
      exact Measure.addHaar_sphere volume (0 : En) ‖x‖
    refine lintegral_congr_ae (hnull.mono fun y hy ↦ ?_)
    dsimp only; rw [lintegral_toSphere_newtonianKernel_sub hn y hx hy]
  refine ⟨hI_rad, fun x₁ x₂ hx₁ hle ↦ ?_⟩
  have hx₂ : 0 < ‖x₂‖ := lt_of_lt_of_le hx₁ hle
  have hmul_le : (volume : Measure En).toSphere univ * I x₂ ≤
      (volume : Measure En).toSphere univ * I x₁ := by
    rw [hformula x₁ hx₁, hformula x₂ hx₂]
    refine lintegral_mono fun y ↦ ?_
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le
    have hnℝ : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hcoef_nn : 0 ≤ (volume : Measure En).toSphere.real univ *
        ((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : En) 1))⁻¹ :=
      mul_nonneg ENNReal.toReal_nonneg (inv_nonneg.2 (mul_nonneg
        (mul_nonneg (by linarith) (by linarith)) (TauCeti.volume_real_unitBall_pos n).le))
    refine mul_le_mul_of_nonneg_left ?_ hcoef_nn
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hx₁ (le_max_left _ _))
      (max_le_max_right ‖y‖ hle) (by linarith)
  have hsph_ne0 : (volume : Measure En).toSphere univ ≠ 0 := fun h0 ↦
    Measure.toSphere_ne_zero (μ := (volume : Measure En)) (Measure.measure_univ_eq_zero.1 h0)
  exact (ENNReal.mul_le_mul_iff_right hsph_ne0 (measure_ne_top _ univ)).1 hmul_le

/-- **Newton's shell theorem for radial nonnegative densities (`3 ≤ n`)**:
the Newtonian potential `x ↦ ∫⁻ y, Gₙ(x - y) h(y) dy` of a measurable radial function
`h : ℝⁿ → ℝ≥0∞` is radial and radially nonincreasing on `‖x‖ > 0`. -/
theorem lintegral_newtonianKernel_radial_antitone {n : ℕ} (hn : 3 ≤ n)
    {h : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hh_meas : Measurable h)
    (hh_rad : ∀ x y, ‖x‖ = ‖y‖ → h x = h y) :
    (∀ x₁ x₂, ‖x₁‖ = ‖x₂‖ →
      (∫⁻ y, ENNReal.ofReal (TauCeti.newtonianKernel n (x₁ - y)) * h y) =
        ∫⁻ y, ENNReal.ofReal (TauCeti.newtonianKernel n (x₂ - y)) * h y) ∧
    (∀ x₁ x₂, 0 < ‖x₁‖ → ‖x₁‖ ≤ ‖x₂‖ →
      (∫⁻ y, ENNReal.ofReal (TauCeti.newtonianKernel n (x₂ - y)) * h y) ≤
        ∫⁻ y, ENNReal.ofReal (TauCeti.newtonianKernel n (x₁ - y)) * h y) :=
  lintegral_newtonianKernel_radial_antitone_aux hn hh_meas fun Q ↦
    .of_forall fun y ↦ hh_rad (Q y) y (Q.norm_map y)

namespace DotH2

/-- **Radiality and monotone radial profile of `DotH2.ofNegLaplacian` (`5 ≤ n`)**:
if `f ∈ L²(ℝⁿ)` is almost everywhere nonnegative and orthogonally invariant, then
`u = (-Δ)⁻¹ f : DotH2 (EuclideanSpace ℝ (Fin n))` is radial (`DotH2.IsRadial`) and its critical
`L^{2n/(n-4)}` representative agrees almost everywhere with `x ↦ φ ‖x‖` for an explicit function
`φ : ℝ → ℝ` that is nonnegative and antitone on `(0, ∞)`. -/
theorem isRadial_ofNegLaplacian_of_radial {n : ℕ} (hn : 5 ≤ n)
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hf : 0 ≤ᵐ[volume] (f : EuclideanSpace ℝ (Fin n) → ℝ))
    (hf_rad : ∀ Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      (fun x ↦ f (Q x)) =ᵐ[volume] f) :
    DotH2.IsRadial (by simp [hn]) (DotH2.ofNegLaplacian (by simp; omega) f) ∧
    ∃ φ : ℝ → ℝ, AntitoneOn φ (Set.Ioi 0) ∧ (∀ r, 0 < r → 0 ≤ φ r) ∧
      (DotH2.toCriticalLp (by simp [hn]) (DotH2.ofNegLaplacian (by simp; omega) f) :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] fun x ↦ φ ‖x‖ := by
  let En := EuclideanSpace ℝ (Fin n)
  let hn' : 5 ≤ Module.finrank ℝ En := by simp [En, hn]
  let hdim : 0 < Module.finrank ℝ En := by simp [En]; omega
  have _ : Nontrivial En := Module.nontrivial_of_finrank_pos hdim
  let fM : En → ℝ := (Lp.aestronglyMeasurable f).mk f
  have hfM_meas : Measurable fM := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
  have hfM_ae : (f : En → ℝ) =ᵐ[volume] fM := (Lp.aestronglyMeasurable f).ae_eq_mk
  let h : En → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (fM y)
  have hh_meas : Measurable h := ENNReal.measurable_ofReal.comp hfM_meas
  have hh_inv : ∀ Q : En ≃ₗᵢ[ℝ] En, (fun y ↦ h (Q y)) =ᵐ[volume] h := by
    intro Q
    filter_upwards [Q.measurePreserving.quasiMeasurePreserving.ae_eq_comp hfM_ae,
      hf_rad Q, hfM_ae] with y hy1 hy2 hy3
    dsimp only [h, Function.comp_apply] at hy1 ⊢
    rw [← hy1, hy2, hy3]
  obtain ⟨hI_rad, hI_anti⟩ := lintegral_newtonianKernel_radial_antitone_aux (by omega : 3 ≤ n)
    hh_meas hh_inv
  let I : En → ℝ≥0∞ := fun x ↦
    ∫⁻ y : En, ENNReal.ofReal (TauCeti.newtonianKernel n (x - y)) * h y
  have hI_eq_f (x : En) :
      I x = ∫⁻ y : En, ENNReal.ofReal (TauCeti.newtonianKernel n (x - y)) * ENNReal.ofReal (f y) :=
    lintegral_congr_ae (hfM_ae.mono fun y hy ↦ by dsimp only [h]; rw [hy])
  obtain ⟨hu_nn, hI_fin_ae, hI_ae⟩ := ofReal_toCriticalLp_ofNegLaplacian_ae_eq_lintegral hn hf
  let e₀ : En := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 ⟨0, by omega⟩
  let φ : ℝ → ℝ := fun r ↦ (I (r • e₀)).toReal
  have hI_fin_all : ∀ r : ℝ, 0 < r → I (r • e₀) ≠ ⊤ := by
    intro r hr
    have hball_pos : 0 < volume (ball (0 : En) r \ {0}) := by
      rw [measure_sdiff_null (measure_singleton (0 : En))]
      exact measure_ball_pos volume (0 : En) hr
    have hnot_empty : ({x : En | x ∈ ball (0 : En) r \ {0} ∧ I x ≠ ⊤}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hsub : ball (0 : En) r \ {0} ⊆ {x : En | ¬I x ≠ ⊤} := fun x hx hfin ↦ by
        have hmem : x ∈ ({x : En | x ∈ ball (0 : En) r \ {0} ∧ I x ≠ ⊤}) := ⟨hx, hfin⟩
        rwa [hempty] at hmem
      have hzero : volume {x : En | ¬I x ≠ ⊤} = 0 := by
        rw [← ae_iff]; filter_upwards [hI_fin_ae] with x hx; rwa [hI_eq_f x]
      exact hball_pos.ne' (measure_mono_null hsub hzero)
    obtain ⟨x₀, ⟨hx₀_ball, hx₀_ne⟩, hx₀_fin⟩ := hnot_empty
    rw [mem_ball_zero_iff] at hx₀_ball; rw [Set.mem_singleton_iff] at hx₀_ne
    have hle : I (r • e₀) ≤ I x₀ :=
      hI_anti x₀ (r • e₀) (norm_pos_iff.2 hx₀_ne) (by
        rw [norm_smul, Real.norm_of_nonneg hr.le, he₀_norm, mul_one]; exact hx₀_ball.le)
    exact ne_top_of_le_ne_top hx₀_fin hle
  have hφ_anti : AntitoneOn φ (Set.Ioi 0) := by
    intro r₁ hr₁ r₂ hr₂ hle
    have hr₁' : 0 < r₁ := hr₁; have hr₂' : 0 < r₂ := hr₂
    have hnorm1 : ‖r₁ • e₀‖ = r₁ := by
      rw [norm_smul, Real.norm_of_nonneg hr₁'.le, he₀_norm, mul_one]
    have hnorm2 : ‖r₂ • e₀‖ = r₂ := by
      rw [norm_smul, Real.norm_of_nonneg hr₂'.le, he₀_norm, mul_one]
    exact ENNReal.toReal_mono (hI_fin_all r₁ hr₁')
      (hI_anti (r₁ • e₀) (r₂ • e₀) (by rwa [hnorm1]) (by rw [hnorm1, hnorm2]; exact hle))
  have hφ_nn : ∀ r : ℝ, 0 < r → 0 ≤ φ r := fun _ _ ↦ ENNReal.toReal_nonneg
  have hrep : (DotH2.toCriticalLp hn' (DotH2.ofNegLaplacian hdim f) : En → ℝ) =ᵐ[volume]
      fun x ↦ φ ‖x‖ := by
    have hnull : ∀ᵐ x : En ∂volume, x ≠ 0 := by rw [ae_iff]; simp [measure_singleton]
    filter_upwards [hu_nn, hI_fin_ae, hI_ae, hnull] with x hnn hfin hx hne
    have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.2 hne
    have hrad_x : I x = I (‖x‖ • e₀) :=
      hI_rad x (‖x‖ • e₀) (by rw [norm_smul, Real.norm_of_nonneg hx_norm_pos.le, he₀_norm, mul_one])
    dsimp only [φ]
    rw [← hrad_x, hI_eq_f x, ← hx, ENNReal.toReal_ofReal hnn]
  have hrad : DotH2.IsRadial hn' (DotH2.ofNegLaplacian hdim f) := by
    rw [DotH2.isRadial_def]
    intro Q
    have hrepQ := Q.measurePreserving.quasiMeasurePreserving.ae_eq_comp hrep
    filter_upwards [hrep, hrepQ] with x hx hxQ
    simp only [Function.comp_apply] at hxQ
    rw [hxQ, hx, Q.norm_map]
  exact ⟨hrad, φ, hφ_anti, hφ_nn, hrep⟩

end DotH2

end NewtonianPotential

end PaperLib.BiharmonicSchrodinger
