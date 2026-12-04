module

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import PaperLib.Optimization.Control.ControlAffineAction
public import PaperLib.Probability.BrownianMotion.EuclideanStayBall
public import PaperLib.Probability.CentralLimitTheorem.NormalStein.DependencyGraphCLT
public import PaperLib.Probability.CentralLimitTheorem.NormalStein.ZeroBiasCouplings
public import PaperLib.Probability.Distributions.ChenStein.Approximation
public import PaperLib.Probability.LargeDeviations.Cramer
public import PaperLib.Probability.LargeDeviations.GartnerEllis
public import PaperLib.Probability.LargeDeviations.IntervalGartnerEllis
public import PaperLib.Probability.LargeDeviations.InverseContraction
public import PaperLib.Probability.LargeDeviations.TransferPrinciples.ContractionExpEquiv
public import PaperLib.Probability.LargeDeviations.Varadhan
public import PaperLib.Probability.SteinMethod.BiasCoupling.DiscreteWasserstein
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Cauchy
public import TauCeti.MeasureTheory.Function.CurveAction.Basic
public import TauCeti.Probability.Distributions.PoissonBinomial.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.LargeDeviations.TransferPrinciples.BrycTiltingProjective
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import TauCeti.MeasureTheory.Function.CurveAction.Polygonal
import TauCeti.MeasureTheory.Function.MetricDerivative.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.Probability.LargeDeviations.Dirac
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Large Deviations: Gaussian Vectors, Varadhan Contraction, Schilder, and Freidlin–Wentzell

Unified formalization under standard Lean axioms bridging finite-dimensional and path-space
large deviation principles (companion Stein's method normal/Poisson bounds and witnesses live in
`PaperLib.Probability.SteinMethod.NormalPoissonStein`):

1. Cramér & Gärtner–Ellis bridge (`cramer_and_gartnerEllis_ldp_bridge`), multivariate Gaussian
   LDP (`hasLDP_pi_gaussianReal_zero`, `hasLDP_euclidean_gaussianReal_zero`), and
   Varadhan–Contraction bridge (`tendsto_varadhan_pushforward_contraction`).
2. Path-space Freidlin–Wentzell action (`fwPathRateHorizon`, `fwPathRate`), goodness
   (`isGoodRateFunction_fwPathRate_zero`, `isGoodRateFunction_fwPathRate`), deterministic ODE
   zero-action characterization (`fwPathRate_eq_zero_iff`), continuous flow (`fwFlowMap`),
   Schilder's theorem (`hasLDP_schilder_brownian`), and small-noise additive-drift LDP
   (`hasLDP_freidlinWentzell_additive`).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set TauCeti.Probability TopologicalSpace WithLp
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace ProbabilityTheory

/-! ### 1. Cramér, Gärtner–Ellis, Gaussian Vector LDP, and Varadhan–Contraction Bridge -/

section GaussianVectorAndVaradhan

/-- **Cramér and One-Dimensional Gärtner–Ellis Large Deviation Bridge**:
1. **General Cramér Empirical-Mean LDP**: for any i.i.d. real sequence `X : ℕ → Ω → ℝ` with
   `0 ∈ interior (integrableExpSet (X 0) P)`, the empirical means
   `((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k` satisfy `HasLDP` at speed
   `((n + 1 : ℝ≥0))⁻¹` with good rate function `cramerRate (X 0) P`.
2. **General 1D Gärtner–Ellis LDP**: for any family of probability measures `μ i` on `ℝ` with
   positive speeds `ε i → 0` along a nontrivial filter `l` whose scaled cumulant-generating
   functions converge pointwise to a differentiable function `Λ : ℝ → ℝ`, `μ` satisfies `HasLDP`
   with good rate function `gartnerEllisRate Λ`.
3. **Cramér–Gärtner–Ellis Rate Identification**: whenever `X : Ω → ℝ` has finite exponential
   moments of all orders `t : ℝ`, `gartnerEllisRate (cgf X P) = cramerRate X P`, identifying the
   rate functions produced by Cramér's theorem and the Gärtner–Ellis theorem. -/
theorem cramer_and_gartnerEllis_ldp_bridge :
    (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {X : ℕ → Ω → ℝ}, iIndepFun X P → (∀ k, IdentDistrib (X k) (X 0) P P) →
      0 ∈ interior (integrableExpSet (X 0) P) →
      HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
        (fun n ↦ P.map (fun ω ↦ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω))
        (cramerRate (X 0) P) ∧
      IsGoodRateFunction (cramerRate (X 0) P)) ∧
    (∀ {ι : Type*} {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0} {μ : ι → Measure ℝ}
      [∀ i, IsProbabilityMeasure (μ i)] {Λ : ℝ → ℝ},
      (∀ᶠ i in l, 0 < ε i) → Tendsto ε l (𝓝 0) → Differentiable ℝ Λ →
      (∀ t : ℝ, ∀ᶠ i in l, Integrable (fun x : ℝ ↦ Real.exp ((t / (ε i : ℝ)) * x)) (μ i)) →
      (∀ t : ℝ, Tendsto (fun i ↦ (ε i : ℝ) * cgf id (μ i) (t / (ε i : ℝ))) l (𝓝 (Λ t))) →
      HasLDP l ε μ (gartnerEllisRate Λ) ∧ IsGoodRateFunction (gartnerEllisRate Λ)) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (X : Ω → ℝ),
      (∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * X ω)) P) →
      gartnerEllisRate (cgf X P) = cramerRate X P) :=
  ⟨fun hindep hident h0 ↦
      ⟨hasLDP_empiricalMean hindep hident h0, isGoodRateFunction_cramerRate h0⟩,
    fun hε_pos hε_tendsto hΛ_diff hint hcgf ↦
      ⟨hasLDP_of_tendsto_cgf hε_pos hε_tendsto hΛ_diff hint hcgf,
        isGoodRateFunction_gartnerEllisRate _⟩,
    fun X hexp ↦ gartnerEllisRate_cgf_eq_cramerRate X hexp⟩

private lemma isExponentiallyTight_scaledGaussian {ι : Type*} {l : Filter ι} [l.NeBot]
    {ε : ι → ℝ≥0} (hε_t : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < (ε i : ℝ))
    (m : ℝ) (v : ℝ≥0) : IsExponentiallyTight l ε (fun i ↦ gaussianReal m (v * ε i)) := by
  refine isExponentiallyTight_of_tendsto_scaledCgf hε_t hε_pos
    (Λ := fun t ↦ m * t + (v : ℝ) * t ^ 2 / 2) (EReal.bot_lt_coe 0) (EReal.coe_lt_top 0)
    fun t _ _ ↦ ⟨Eventually.of_forall fun i ↦ integrable_exp_mul_gaussianReal _, ?_⟩
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [hε_pos] with i hi
  rw [cgf, mgf_id_gaussianReal, Real.log_exp]; simp only [NNReal.coe_mul]; field_simp [hi.ne']

private lemma hasLDP_and_isExponentiallyTight_pi_gaussianReal_zero (m : ℕ)
    {ι : Type*} {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0}
    (hε_tendsto : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i) :
    HasLDP l ε (fun i ↦ Measure.pi fun _ : Fin m ↦ gaussianReal 0 (ε i))
        (fun x : Fin m → ℝ ↦ ENNReal.ofReal ((1 / 2 : ℝ) * ∑ j : Fin m, (x j) ^ 2)) ∧
      IsExponentiallyTight l ε (fun i ↦ Measure.pi fun _ : Fin m ↦ gaussianReal 0 (ε i)) := by
  induction m with
  | zero =>
    have hdirac : (fun i ↦ Measure.pi fun _ : Fin 0 ↦ gaussianReal 0 (ε i)) =
        fun _ ↦ Measure.dirac 0 := by
      ext i s hs
      have : IsProbabilityMeasure (Measure.pi fun _ : Fin 0 ↦ gaussianReal 0 (ε i)) :=
        inferInstance
      rw [Measure.dirac_apply' _ hs]
      by_cases h0 : (0 : Fin 0 → ℝ) ∈ s
      · have hs1 : s = Set.univ :=
          Set.eq_univ_iff_forall.mpr fun y ↦ (Subsingleton.elim y 0).symm ▸ h0
        simp [hs1]
      · have hs0 : s = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ h0 ((Subsingleton.elim y 0).symm ▸ hy)
        simp [hs0]
    have hrate : (fun x : Fin 0 → ℝ ↦ ENNReal.ofReal ((1 / 2 : ℝ) * ∑ j : Fin 0, (x j) ^ 2)) =
        fun x ↦ if x = 0 then (0 : ℝ≥0∞) else ∞ := funext fun x ↦ by simp [Subsingleton.elim x 0]
    exact hdirac ▸ hrate ▸
      ⟨hasLDP_dirac l hε_pos (0 : Fin 0 → ℝ), isExponentiallyTight_of_compactSpace hε_pos _⟩
  | succ m ih =>
    obtain ⟨ih_ldp, ih_tight⟩ := ih
    have hεp := hε_pos.mono fun _ h ↦ NNReal.coe_pos.mpr h
    have h1_ldp : HasLDP l ε (fun i ↦ gaussianReal 0 (ε i))
        (fun x : ℝ ↦ ENNReal.ofReal (x ^ 2 / 2)) := by
      simpa using hasLDP_scaledGaussian 0 one_pos hε_tendsto hεp
    have h1_tight : IsExponentiallyTight l ε (fun i ↦ gaussianReal 0 (ε i)) := by
      simpa using isExponentiallyTight_scaledGaussian hε_tendsto hεp 0 1
    have hprod := LDPTransfer.product_ldp_sumRate hε_tendsto h1_ldp ih_ldp h1_tight ih_tight
    let f := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
    have hf : Continuous f := continuous_pi_iff.mpr <| Fin.cases
      (by simpa [f, MeasurableEquiv.piFinSuccAbove] using continuous_fst)
      fun j ↦ (continuous_apply j).comp continuous_snd
    have hmap : (fun i ↦ Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 (ε i)) =
        fun i ↦ ((gaussianReal 0 (ε i)).prod
          (Measure.pi fun _ : Fin m ↦ gaussianReal 0 (ε i))).map f :=
      funext fun i ↦ (MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) ↦ gaussianReal 0 (ε i)) 0).symm.map_eq.symm
    have hrate : LDPTransfer.contractionRate f (LDPTransfer.sumRate
        (fun x : ℝ ↦ ENNReal.ofReal (x ^ 2 / 2))
        (fun x : Fin m → ℝ ↦ ENNReal.ofReal ((1 / 2 : ℝ) * ∑ j : Fin m, (x j) ^ 2))) =
        fun x : Fin (m + 1) → ℝ ↦ ENNReal.ofReal ((1 / 2 : ℝ) * ∑ j, (x j) ^ 2) := by
      ext x; rw [LDPTransfer.contractionRate_apply]
      have hpre : f ⁻¹' {x} = {(x 0, Fin.tail x)} := by
        ext ⟨a, y⟩; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
        refine ⟨fun h ↦ ⟨by simpa [f, MeasurableEquiv.piFinSuccAbove] using congr_fun h 0,
          funext fun j ↦ congr_fun h j.succ⟩, fun ⟨ha, hy⟩ ↦ ?_⟩
        subst ha hy; exact funext <| Fin.cases rfl fun _ ↦ rfl
      rw [hpre, iInf_singleton, LDPTransfer.sumRate_apply,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; rw [Fin.sum_univ_succ]; simp [Fin.tail]; ring
    exact ⟨hmap ▸ hrate ▸ LDPTransfer.ldp_pushforward_contraction hprod.1 hprod.2 hf,
      hmap ▸ LDPTransfer.isExponentiallyTight_map_of_continuous hf
        (LDPTransfer.isExponentiallyTight_prod hε_tendsto h1_tight ih_tight)⟩

/-- **Product Gaussian Large Deviation Principle on `Fin m → ℝ`**.
The product measure `Measure.pi (fun _ : Fin m ↦ gaussianReal 0 (ε i))` satisfies `HasLDP` along
`l` at speed `ε` with good rate function
`x ↦ ENNReal.ofReal ((1 / 2 : ℝ) * ∑ j : Fin m, (x j) ^ 2)` and is exponentially tight. -/
theorem hasLDP_pi_gaussianReal_zero (m : ℕ) {ι : Type*} {l : Filter ι} [l.NeBot]
    {ε : ι → ℝ≥0} (hε_tendsto : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i) :
    HasLDP l ε (fun i ↦ Measure.pi fun _ : Fin m ↦ gaussianReal 0 (ε i))
        (fun x : Fin m → ℝ ↦ ENNReal.ofReal ((1 / 2 : ℝ) * ∑ j : Fin m, (x j) ^ 2)) ∧
      IsGoodRateFunction
        (fun x : Fin m → ℝ ↦ ENNReal.ofReal ((1 / 2 : ℝ) * ∑ j : Fin m, (x j) ^ 2)) ∧
      IsExponentiallyTight l ε (fun i ↦ Measure.pi fun _ : Fin m ↦ gaussianReal 0 (ε i)) :=
  let ⟨hldp, htight⟩ := hasLDP_and_isExponentiallyTight_pi_gaussianReal_zero m hε_tendsto hε_pos
  ⟨hldp, hldp.hasWeakLDP.isGoodRateFunction_of_isExponentiallyTight htight, htight⟩

/-- **Euclidean Gaussian Large Deviation Principle on `EuclideanSpace ℝ (Fin m)`**.
The pushforward of the product `N(0, ε i)^m` along `WithLp.toLp 2` satisfies `HasLDP` at speed `ε`
with good rate function `x ↦ ENNReal.ofReal ((1 / 2 : ℝ) * ‖x‖ ^ 2)`. -/
theorem hasLDP_euclidean_gaussianReal_zero (m : ℕ) {ι : Type*} {l : Filter ι} [l.NeBot]
    {ε : ι → ℝ≥0} (hε_tendsto : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i) :
    HasLDP l ε
        (fun i ↦ (Measure.pi fun _ : Fin m ↦ gaussianReal 0 (ε i)).map (WithLp.toLp 2))
        (fun x : EuclideanSpace ℝ (Fin m) ↦ ENNReal.ofReal ((1 / 2 : ℝ) * ‖x‖ ^ 2)) ∧
      IsGoodRateFunction
        (fun x : EuclideanSpace ℝ (Fin m) ↦ ENNReal.ofReal ((1 / 2 : ℝ) * ‖x‖ ^ 2)) := by
  obtain ⟨hpi, hpi_good, _⟩ := hasLDP_pi_gaussianReal_zero m hε_tendsto hε_pos
  have hf : Continuous (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.continuous
  have hcontr := LDPTransfer.ldp_pushforward_contraction hpi hpi_good hf
  have hgood := LDPTransfer.contractionRate_isGoodRateFunction hpi_good hf
  have hrate : LDPTransfer.contractionRate
      (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m))
      (fun x : Fin m → ℝ ↦ ENNReal.ofReal ((1 / 2 : ℝ) * ∑ j : Fin m, (x j) ^ 2)) =
      fun x : EuclideanSpace ℝ (Fin m) ↦ ENNReal.ofReal ((1 / 2 : ℝ) * ‖x‖ ^ 2) := by
    ext x; rw [LDPTransfer.contractionRate_apply]
    have hpre : (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) ⁻¹' {x} = {x.ofLp} :=
      Set.ext fun y ↦ ⟨fun hy ↦ by rw [← hy]; rfl,
        fun hy ↦ by rw [Set.mem_singleton_iff.mp hy]; rfl⟩
    rw [hpre, iInf_singleton]; congr 2; rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs]
  rw [hrate] at hcontr hgood
  exact ⟨hcontr, hgood⟩

/-- **Varadhan–Contraction Identity**: under `HasLDP l ε μ I` with a good rate function `I` on `X`,
for any continuous map `f : X → Y` into a Hausdorff Borel space `Y` and any continuous potential
`φ : Y → ℝ` bounded above, the exponential integrals against the pushforwards `(μ i).map f`
converge to `⨆ x : X, (φ (f x) : EReal) - (I x : EReal)`. -/
theorem tendsto_varadhan_pushforward_contraction {ι X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0))
    (hε_pos : ∀ᶠ i in l, 0 < ε i) {μ : ι → Measure X} {I : X → ℝ≥0∞}
    (h : HasLDP l ε μ I) (hI : IsGoodRateFunction I)
    {f : X → Y} (hf : Continuous f) {φ : Y → ℝ} (hφ : Continuous φ)
    (hbdd : BddAbove (Set.range φ)) :
    Tendsto (fun i ↦ ((ε i : ℝ) : EReal) *
        ENNReal.log (∫⁻ y, ENNReal.ofReal (Real.exp (φ y / (ε i : ℝ))) ∂((μ i).map f))) l
      (𝓝 (⨆ x : X, (φ (f x) : EReal) - (I x : EReal))) := by
  have hμ_univ : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i Set.univ)) l ≤ 0 :=
    (h.upper_bound Set.univ isClosed_univ).trans
      (by simpa only [neg_zero] using EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_nonneg _))
  have hmap_univ : limsup (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (((μ i).map f) Set.univ)) l ≤ 0 :=
    (limsup_le_limsup (Eventually.of_forall fun i ↦ by
      rw [Measure.map_apply hf.measurable MeasurableSet.univ, Set.preimage_univ])).trans hμ_univ
  have hvar := (LDPTransfer.ldp_pushforward_contraction h hI hf).tendsto_varadhan
    hε hε_pos hmap_univ hφ (hasVaradhanTailCondition_of_bddAbove hε_pos (fun i ↦ (μ i).map f) hbdd)
  have hdual : TauCeti.Probability.varadhanDual (LDPTransfer.contractionRate f I) φ =
      ⨆ x : X, (φ (f x) : EReal) - (I x : EReal) := by
    rw [TauCeti.Probability.varadhanDual_eq_sSup_range, sSup_range]
    refine le_antisymm (iSup_le fun y ↦ ?_) (iSup_le fun x ↦ (EReal.sub_le_sub (le_refl _)
      (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (LDPTransfer.contractionRate_le f I x))).trans
        (le_iSup (fun y ↦ (φ y : EReal) - (LDPTransfer.contractionRate f I y : EReal)) (f x)))
    by_cases hy : LDPTransfer.contractionRate f I y = ∞
    · rw [hy, EReal.coe_ennreal_top, EReal.sub_top]; exact bot_le
    · obtain ⟨x, hfx, hIx⟩ := LDPTransfer.exists_eq_contractionRate hI hf hy
      rw [← hIx, ← hfx]; exact le_iSup (fun z ↦ (φ (f z) : EReal) - (I z : EReal)) x
  rwa [hdual] at hvar

end GaussianVectorAndVaradhan

/-! ### 2. Freidlin–Wentzell Action, Schilder's Theorem, and Small-Noise Contraction -/

section FreidlinWentzellAction

/-- **Finite-horizon path-space Freidlin–Wentzell action functional** on `C(unitInterval, ℝ)` for
drift `b : ℝ → ℝ`, horizon `T : ℝ`, and initial condition `x₀ : ℝ`. Over `[0, 1]` via
time-rescaling `φ(t) = X(T * t)` (valid for `T > 0`), admissible controls `u` satisfy
`φ'(t) = T * b (φ t) + √T * u t` with total energy `controlEnergyL2 1 u = (1/2) ∫_0^1 u(t)^2 dt`.
When `T ≤ 0` or no admissible control produces `IccExtend zero_le_one φ`, the infimum evaluates
to `⊤`. -/
@[expose] def fwPathRateHorizon (b : ℝ → ℝ) (T x₀ : ℝ) (φ : C(unitInterval, ℝ)) : ℝ≥0∞ :=
  if 0 < T then
    ⨅ (u : ℝ → ℝ)
      (_ : Dynamics.IsAdmissibleControlTransfer (fun x ↦ T * b x) (fun _ v ↦ √T * v)
        1 x₀ (φ 1) u (Set.IccExtend zero_le_one φ)),
      ENNReal.ofReal (Dynamics.controlEnergyL2 1 u)
  else ⊤

/-- Definitional unfolding of `fwPathRateHorizon`. -/
theorem fwPathRateHorizon_def (b : ℝ → ℝ) (T x₀ : ℝ) (φ : C(unitInterval, ℝ)) :
    fwPathRateHorizon b T x₀ φ =
      if 0 < T then
        ⨅ (u : ℝ → ℝ)
          (_ : Dynamics.IsAdmissibleControlTransfer (fun x ↦ T * b x) (fun _ v ↦ √T * v)
            1 x₀ (φ 1) u (Set.IccExtend zero_le_one φ)),
          ENNReal.ofReal (Dynamics.controlEnergyL2 1 u)
      else ⊤ := rfl

/-- **Unit-horizon Freidlin–Wentzell action functional** on `C(unitInterval, ℝ)` for drift
`b : ℝ → ℝ` and initial point `x₀ : ℝ`, specialized from `fwPathRateHorizon b 1 x₀`. -/
@[expose] def fwPathRate (b : ℝ → ℝ) (x₀ : ℝ) (φ : C(unitInterval, ℝ)) : ℝ≥0∞ :=
  fwPathRateHorizon b 1 x₀ φ

/-- Definitional equality for `fwPathRate`. -/
theorem fwPathRate_def (b : ℝ → ℝ) (x₀ : ℝ) (φ : C(unitInterval, ℝ)) :
    fwPathRate b x₀ φ = fwPathRateHorizon b 1 x₀ φ := rfl

/-- Pointwise evaluation of `fwPathRate` in terms of `Dynamics.IsAdmissibleControlTransfer` and
`Dynamics.controlEnergyL2`. -/
@[simp, grind =]
theorem fwPathRate_apply (b : ℝ → ℝ) (x₀ : ℝ) (φ : C(unitInterval, ℝ)) :
    fwPathRate b x₀ φ =
      ⨅ (u : ℝ → ℝ)
        (_ : Dynamics.IsAdmissibleControlTransfer b (fun _ v ↦ v)
          1 x₀ (φ 1) u (Set.IccExtend zero_le_one φ)),
        ENNReal.ofReal (Dynamics.controlEnergyL2 1 u) := by
  simp [fwPathRate_def, fwPathRateHorizon_def]

private lemma iccExtend_zero (φ : C(unitInterval, ℝ)) : Set.IccExtend zero_le_one φ 0 = φ 0 :=
  Set.IccExtend_of_mem zero_le_one φ (left_mem_Icc.mpr zero_le_one)

private lemma ae_eq_deriv_sub_of_isAdmissible {b : ℝ → ℝ} {x₀ : ℝ} {φ : C(unitInterval, ℝ)}
    {u : ℝ → ℝ} (hu : Dynamics.IsAdmissibleControlTransfer b (fun _ v ↦ v) 1 x₀ (φ 1) u
      (Set.IccExtend zero_le_one φ)) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      u t = deriv (Set.IccExtend zero_le_one φ) t - b (Set.IccExtend zero_le_one φ t) := by
  filter_upwards [hu.ae_hasDerivAt] with t ht; rw [ht.deriv]; ring

/-- **Exact variational action formula for `fwPathRate`**: when `φ 0 = x₀`,
`IccExtend zero_le_one φ` is absolutely continuous on `[0, 1]`, and the velocity defect
`t ↦ deriv (IccExtend zero_le_one φ) t - b (IccExtend zero_le_one φ t)` is square-integrable on
`[0, 1]`, `fwPathRate b x₀ φ` equals `ENNReal.ofReal ((1 / 2) * ∫ t in 0..1,
(deriv (IccExtend zero_le_one φ) t - b (IccExtend zero_le_one φ t)) ^ 2)`. -/
theorem fwPathRate_eq_ofReal_half_integral_of_continuous {b : ℝ → ℝ} (hb : Continuous b)
    (x₀ : ℝ) (φ : C(unitInterval, ℝ))
    (h0 : φ 0 = x₀)
    (hAC : AbsolutelyContinuousOnInterval (Set.IccExtend zero_le_one φ) 0 1)
    (hL2 : IntegrableOn (fun t ↦ (deriv (Set.IccExtend zero_le_one φ) t -
      b (Set.IccExtend zero_le_one φ t)) ^ 2) (Icc 0 1)) :
    fwPathRate b x₀ φ =
      ENNReal.ofReal ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1,
        (deriv (Set.IccExtend zero_le_one φ) t - b (Set.IccExtend zero_le_one φ t)) ^ 2) := by
  rw [fwPathRate_apply]
  let γ := Set.IccExtend zero_le_one φ; let u₀ : ℝ → ℝ := fun t ↦ deriv γ t - b (γ t)
  have hderiv_int : IntegrableOn (deriv γ) (Icc 0 1) := by
    have hi := intervalIntegrable_iff.mp hAC.intervalIntegrable_deriv
    rw [uIoc_of_le zero_le_one] at hi; exact hi.congr_set_ae Ioc_ae_eq_Icc.symm
  have hγ_cont : ContinuousOn γ (Icc 0 1) := by
    simpa only [uIcc_of_le zero_le_one] using hAC.continuousOn'
  have hb_int : IntegrableOn (fun t ↦ b (γ t)) (Icc 0 1) :=
    (hb.comp_continuousOn hγ_cont).integrableOn_Icc
  have hu₀_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), HasDerivAt γ (b (γ t) + u₀ t) t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hAC.ae_differentiableAt] with t ht _
    simpa only [u₀, add_sub_cancel] using (ht (by rwa [uIcc_of_le zero_le_one])).hasDerivAt
  have hadm : Dynamics.IsAdmissibleControlTransfer b (fun _ v ↦ v) 1 x₀ (φ 1) u₀ γ :=
    ⟨zero_le_one, by simp [γ, h0], by simp [γ], hAC,
      hderiv_int.aestronglyMeasurable.sub hb_int.aestronglyMeasurable,
      by simpa only [u₀, γ, Real.norm_eq_abs, sq_abs] using hL2,
      by simpa only [u₀, add_sub_cancel] using hderiv_int, hu₀_ae⟩
  refine le_antisymm (iInf₂_le_of_le u₀ hadm (by simp [Dynamics.controlEnergyL2_def, u₀, γ]))
    (le_iInf₂ fun u hu ↦ ENNReal.ofReal_le_ofReal ?_)
  have hcongr : ∫ t in (0 : ℝ)..1, ‖u₀ t‖ ^ 2 = ∫ t in (0 : ℝ)..1, ‖u t‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    exact integral_congr_ae <| (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self
      (ae_eq_deriv_sub_of_isAdmissible hu)).mono fun t ht ↦ by dsimp only [u₀]; rw [ht]
  rw [Dynamics.controlEnergyL2_def, ← hcongr]; simp [u₀, γ, Real.norm_eq_abs, sq_abs]

/-- Whenever `fwPathRate b x₀ φ ≠ ⊤`, `φ 0 = x₀`, `IccExtend zero_le_one φ` is absolutely
continuous on `[0, 1]`, and the velocity defect is square-integrable on `[0, 1]`. -/
theorem fwPathRate_ne_top_implies {b : ℝ → ℝ} {x₀ : ℝ} {φ : C(unitInterval, ℝ)}
    (hfin : fwPathRate b x₀ φ ≠ ⊤) :
    φ 0 = x₀ ∧ AbsolutelyContinuousOnInterval (Set.IccExtend zero_le_one φ) 0 1 ∧
      IntegrableOn (fun t ↦ (deriv (Set.IccExtend zero_le_one φ) t -
        b (Set.IccExtend zero_le_one φ t)) ^ 2) (Icc 0 1) := by
  rw [fwPathRate_apply] at hfin; by_contra hnot; apply hfin; rw [iInf₂_eq_top]; intro u hu
  have hL2u : IntegrableOn (fun t ↦ (u t) ^ 2) (Icc 0 1) := by
    simpa [Real.norm_eq_abs, sq_abs] using hu.integrableOn_norm_sq
  exact (hnot ⟨by simpa [iccExtend_zero] using hu.init, hu.absolutelyContinuousOnInterval,
    hL2u.congr_fun_ae ((ae_eq_deriv_sub_of_isAdmissible hu).mono fun t ht ↦ by
      dsimp; rw [ht])⟩).elim

/-- Equivalence between finite Freidlin–Wentzell action and the `L²` velocity defect on
absolutely continuous paths starting at `x₀` (for continuous drift `b`). -/
theorem fwPathRate_lt_top_iff_of_continuous {b : ℝ → ℝ} (hb : Continuous b)
    (x₀ : ℝ) (φ : C(unitInterval, ℝ)) :
    fwPathRate b x₀ φ < ⊤ ↔
      φ 0 = x₀ ∧ AbsolutelyContinuousOnInterval (Set.IccExtend zero_le_one φ) 0 1 ∧
        IntegrableOn (fun t ↦ (deriv (Set.IccExtend zero_le_one φ) t -
          b (Set.IccExtend zero_le_one φ t)) ^ 2) (Icc 0 1) :=
  ⟨fun h ↦ fwPathRate_ne_top_implies h.ne, fun ⟨h0, hAC, hL2⟩ ↦
    (fwPathRate_eq_ofReal_half_integral_of_continuous hb x₀ φ h0 hAC hL2) ▸ ENNReal.ofReal_lt_top⟩

/-- For zero drift `b = 0` and `x₀ = 0`, `fwPathRate 0 0 φ = (1/2) * curveAction 2` whenever
`φ 0 = 0` and `IccExtend zero_le_one φ` is absolutely continuous, and `⊤` otherwise. -/
theorem fwPathRate_zero_of_ac {φ : C(unitInterval, ℝ)} (h0 : φ 0 = 0)
    (hAC : AbsolutelyContinuousOnInterval (Set.IccExtend zero_le_one φ) 0 1) :
    fwPathRate 0 0 φ =
      (1 / 2 : ℝ≥0∞) * TauCeti.curveAction 2 (Set.IccExtend zero_le_one φ) 0 1 := by
  let γ := Set.IccExtend zero_le_one φ
  have hcurve : TauCeti.curveAction 2 γ 0 1 =
      ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal ((deriv γ t) ^ 2) := by
    rw [TauCeti.curveAction_def, uIoc_of_le zero_le_one]
    refine setLIntegral_congr_fun_ae measurableSet_Ioc ?_
    filter_upwards [hAC.ae_differentiableAt] with t ht _
    rw [(ht (uIoc_subset_uIcc (by rwa [uIoc_of_le zero_le_one]))).hasDerivAt.metricDerivative_eq,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, Real.eNorm_eq_ofReal_abs,
      ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [one_div, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  by_cases hL2 : IntegrableOn (fun t ↦ (deriv γ t - 0) ^ 2) (Icc 0 1)
  · have hL2' : IntegrableOn (fun t ↦ (deriv γ t) ^ 2) (Ioc 0 1) := by
      simpa only [sub_zero] using hL2.mono_set Ioc_subset_Icc_self
    rw [fwPathRate_eq_ofReal_half_integral_of_continuous continuous_zero 0 φ h0 hAC hL2, hcurve,
      ← ofReal_integral_eq_lintegral_ofReal hL2' (ae_of_all _ fun _ ↦ sq_nonneg _),
      hhalf, ← ENNReal.ofReal_mul (by norm_num), intervalIntegral.integral_of_le zero_le_one]
    simp [γ]
  · have htop : fwPathRate 0 0 φ = ⊤ := by
      by_contra hne; exact hL2 (fwPathRate_ne_top_implies hne).2.2
    have hnot : ¬ IntegrableOn (fun t ↦ (deriv γ t) ^ 2) (Ioc 0 1) := fun hi ↦
      hL2 (by simpa only [sub_zero] using hi.congr_set_ae Ioc_ae_eq_Icc.symm)
    have hltop : ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal ((deriv γ t) ^ 2) = ⊤ := by
      by_contra hne; apply hnot
      have hm := intervalIntegrable_iff.mp hAC.intervalIntegrable_deriv
      rw [uIoc_of_le zero_le_one] at hm
      refine ⟨hm.aestronglyMeasurable.pow 2, lt_top_iff_ne_top.mpr ?_⟩
      convert hne using 1
      exact setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    rw [htop, hcurve, hltop, ENNReal.mul_top (by norm_num)]

/-- If either `φ 0 ≠ 0` or `IccExtend zero_le_one φ` is not absolutely continuous on `[0, 1]`,
then `fwPathRate 0 0 φ = ⊤`. -/
theorem fwPathRate_zero_eq_top_of_not {φ : C(unitInterval, ℝ)}
    (hnot : ¬ (φ 0 = 0 ∧ AbsolutelyContinuousOnInterval (Set.IccExtend zero_le_one φ) 0 1)) :
    fwPathRate 0 0 φ = ⊤ := by
  by_contra hne; have h := fwPathRate_ne_top_implies hne; exact hnot ⟨h.1, h.2.1⟩

private lemma isGoodRateFunction_fwPathRate_zero_aux {α : ℝ≥0∞} (hα : α ≠ ∞) :
    IsCompact {φ : C(unitInterval, ℝ) | fwPathRate 0 0 φ ≤ α} := by
  let S : Set C(unitInterval, ℝ) := {φ | fwPathRate 0 0 φ ≤ α}
  have hhalf2 : (2 : ℝ≥0∞) * (1 / 2) = 1 := by
    rw [one_div, ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top]
  have hS_eq : S = {φ : C(unitInterval, ℝ) | φ 0 = 0 ∧
      AbsolutelyContinuousOnInterval (Set.IccExtend zero_le_one φ) 0 1 ∧
      TauCeti.curveAction 2 (Set.IccExtend zero_le_one φ) 0 1 ≤ 2 * α} := by
    ext φ; simp only [S, mem_ofPred_eq]; refine ⟨fun h ↦ ?_, fun ⟨h0, hAC, hle⟩ ↦ ?_⟩
    · have hc := fwPathRate_ne_top_implies (fun ht ↦ by rw [ht, top_le_iff] at h; exact hα h)
      refine ⟨hc.1, hc.2.1, ?_⟩; rw [fwPathRate_zero_of_ac hc.1 hc.2.1] at h
      have h2 := mul_le_mul_of_nonneg_left h (zero_le (a := (2 : ℝ≥0∞)))
      rwa [← mul_assoc, hhalf2, one_mul] at h2
    · rw [fwPathRate_zero_of_ac h0 hAC]
      exact (mul_le_mul_of_nonneg_left hle (zero_le (a := (1 / 2 : ℝ≥0∞)))).trans_eq
        (by rw [← mul_assoc, mul_comm (1 / 2 : ℝ≥0∞) 2, hhalf2, one_mul])
  have hC_ne : (2 * α : ℝ≥0∞) ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hα
  have hS_closed : IsClosed S := hS_eq ▸
    (isClosed_eq (continuous_eval_const (0 : unitInterval)) continuous_const).inter
      (TauCeti.isClosed_setOfPred_absolutelyContinuousOnInterval_and_curveAction_le
        (X := ℝ) zero_le_one (by norm_num : (1 : ℝ) < 2) hC_ne)
  have hholder : ∀ φ ∈ S, ∀ s t : unitInterval,
      |φ s - φ t| ≤ Real.sqrt ((2 * α).toReal) * Real.sqrt |(s : ℝ) - (t : ℝ)| := by
    intro φ hφ s t; rw [hS_eq] at hφ; rcases hφ with ⟨_, hAC, hca⟩
    wlog hst : (s : ℝ) ≤ (t : ℝ) generalizing s t
    · rw [abs_sub_comm (φ s), abs_sub_comm (s : ℝ)]; exact this t s (le_of_not_ge hst)
    have hmono : TauCeti.curveAction 2 (Set.IccExtend zero_le_one φ) (s : ℝ) (t : ℝ) ≤
        TauCeti.curveAction 2 (Set.IccExtend zero_le_one φ) 0 1 := TauCeti.curveAction_mono _ _
      (by rw [uIoc_of_le hst, uIoc_of_le zero_le_one]; exact Ioc_subset_Ioc s.2.1 t.2.2)
    have hdist := hAC.dist_rpow_le_mul_toReal_curveAction (by norm_num : (1 : ℝ) ≤ 2)
      (by rw [uIcc_of_le zero_le_one]; exact s.2)
      (by rw [uIcc_of_le zero_le_one]; exact t.2) hst (ne_top_of_le_ne_top hC_ne (hmono.trans hca))
    have hLHS : |φ s - φ t| ^ 2 = dist (Set.IccExtend zero_le_one φ (s : ℝ))
        (Set.IccExtend zero_le_one φ (t : ℝ)) ^ (2 : ℝ) := by
      rw [Set.IccExtend_of_mem zero_le_one φ s.2, Set.IccExtend_of_mem zero_le_one φ t.2,
        Real.dist_eq, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hRHS : ((t : ℝ) - (s : ℝ)) ^ ((2 : ℝ) - 1) *
          (TauCeti.curveAction 2 (Set.IccExtend zero_le_one φ) (s : ℝ) (t : ℝ)).toReal ≤
        |(s : ℝ) - (t : ℝ)| * (2 * α).toReal := by
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr hst)]
      exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hC_ne (hmono.trans hca))
        (sub_nonneg.mpr hst)
    have hsq : |φ s - φ t| ^ 2 ≤
        (Real.sqrt ((2 * α).toReal) * Real.sqrt |(s : ℝ) - (t : ℝ)|) ^ 2 :=
      (hLHS ▸ hdist.trans hRHS).trans_eq (by
        rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt (abs_nonneg _), mul_comm])
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hequi : Equicontinuous (fun φ : S ↦ ⇑(φ : C(unitInterval, ℝ))) :=
    Metric.equicontinuous_of_continuity_modulus
      (fun r ↦ Real.sqrt ((2 * α).toReal) * Real.sqrt |r|)
      (by simpa using (by fun_prop :
        Continuous (fun r : ℝ ↦ Real.sqrt ((2 * α).toReal) * Real.sqrt |r|)).tendsto 0)
      _ fun s t ⟨φ, hφ⟩ ↦ by
        simpa only [Real.dist_eq, Subtype.dist_eq, abs_abs] using hholder φ hφ s t
  have hpt : ∀ t : unitInterval, TotallyBounded ((fun φ : C(unitInterval, ℝ) ↦ φ t) '' S) :=
    fun t ↦ (isCompact_Icc (a := -Real.sqrt ((2 * α).toReal))
      (b := Real.sqrt ((2 * α).toReal))).totallyBounded.subset (by
        rintro y ⟨φ, hφ, rfl⟩
        have hφ0 : φ 0 = 0 := by rw [hS_eq] at hφ; exact hφ.1
        have hh := hholder φ hφ t 0
        rw [hφ0, sub_zero, Set.Icc.coe_zero, sub_zero, abs_of_nonneg t.2.1] at hh
        exact abs_le.mp (hh.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _)
          (Real.sqrt_le_one.mpr t.2.2))))
  change IsCompact S; rw [← hS_closed.closure_eq]
  exact ArzelaAscoli.isCompact_closure_of_equicontinuous_of_totallyBounded
    (X := unitInterval) (Y := ℝ) dense_univ hequi fun t _ ↦ hpt t

/-- Goodness of the Schilder rate function `fwPathRate 0 0` on `C(unitInterval, ℝ)`. -/
theorem isGoodRateFunction_fwPathRate_zero : IsGoodRateFunction (fwPathRate 0 0) :=
  ⟨lowerSemicontinuous_iff_isClosed_preimage.mpr fun α ↦ by
      by_cases hα : α = ∞
      · subst hα; simp
      · exact (isGoodRateFunction_fwPathRate_zero_aux hα).isClosed,
    fun _ hα ↦ isGoodRateFunction_fwPathRate_zero_aux hα⟩

private lemma continuous_fwFlowMap_val (b : ℝ → ℝ) (x₀ : ℝ) (w : C(unitInterval, ℝ)) :
    Continuous (fun t : unitInterval ↦
      @dite _ (∃ γ : ℝ → ℝ, ContinuousOn γ (Icc 0 1) ∧ ∀ s ∈ Icc (0 : ℝ) 1,
          γ s = x₀ + ∫ r in (0 : ℝ)..s, b (γ r + Set.IccExtend zero_le_one w r))
        (Classical.propDecidable _)
        (fun _ ↦ ODE.nonautFlow (fun s y ↦ b (y + Set.IccExtend zero_le_one w s)) 0 1 0 x₀ t +
          w t)
        (fun _ ↦ x₀ + w t)) := by
  let F : ℝ → ℝ → ℝ := fun s y ↦ b (y + Set.IccExtend zero_le_one w s)
  by_cases h : ∃ γ : ℝ → ℝ, ContinuousOn γ (Icc 0 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, γ s = x₀ + ∫ r in (0 : ℝ)..s, F r (γ r)
  · have hc : (fun t : unitInterval ↦ @dite _ (∃ γ : ℝ → ℝ, ContinuousOn γ (Icc 0 1) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, γ s = x₀ + ∫ r in (0 : ℝ)..s, F r (γ r)) (Classical.propDecidable _)
        (fun _ ↦ ODE.nonautFlow F 0 1 0 x₀ t + w t) (fun _ ↦ x₀ + w t)) =
        fun t : unitInterval ↦ Classical.choose h t + w t :=
      funext fun t ↦ by rw [dite_eq_left h, ODE.nonautFlow_def, dite_eq_left h]
    exact hc ▸ ((Classical.choose_spec h).1.comp_continuous continuous_subtype_val fun t ↦ t.2).add
      w.continuous
  · have hc : (fun t : unitInterval ↦ @dite _ (∃ γ : ℝ → ℝ, ContinuousOn γ (Icc 0 1) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, γ s = x₀ + ∫ r in (0 : ℝ)..s, F r (γ r)) (Classical.propDecidable _)
        (fun _ ↦ ODE.nonautFlow F 0 1 0 x₀ t + w t) (fun _ ↦ x₀ + w t)) =
        fun t : unitInterval ↦ x₀ + w t := funext fun _ ↦ dite_eq_right h
    exact hc ▸ continuous_const.add w.continuous

/-- **Pathwise Freidlin–Wentzell solution map** `fwFlowMap b x₀ : C(unitInterval, ℝ) →
C(unitInterval, ℝ)` sending forcing `w` to `φ(t) = x₀ + ∫_0^t b (φ s) ds + w t` on `[0, 1]`. -/
def fwFlowMap (b : ℝ → ℝ) (x₀ : ℝ) (w : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  ⟨fun t ↦
      @dite _ (∃ γ : ℝ → ℝ, ContinuousOn γ (Icc 0 1) ∧ ∀ s ∈ Icc (0 : ℝ) 1,
          γ s = x₀ + ∫ r in (0 : ℝ)..s, b (γ r + Set.IccExtend zero_le_one w r))
        (Classical.propDecidable _)
        (fun _ ↦ ODE.nonautFlow (fun s y ↦ b (y + Set.IccExtend zero_le_one w s)) 0 1 0 x₀ t +
          w t)
        (fun _ ↦ x₀ + w t), continuous_fwFlowMap_val b x₀ w⟩

private lemma continuousOn_shifted_drift {b : ℝ → ℝ} {K : ℝ≥0} (hb : LipschitzWith K b)
    (w : C(unitInterval, ℝ)) :
    ContinuousOn (Function.uncurry fun s y ↦ b (y + Set.IccExtend zero_le_one w s))
      (Icc 0 1 ×ˢ univ) :=
  (hb.continuous.comp (continuous_snd.add
    ((w.continuous.comp (continuous_projIcc (h := zero_le_one))).comp continuous_fst))).continuousOn

private lemma lipschitz_shifted_drift {b : ℝ → ℝ} {K : ℝ≥0} (hb : LipschitzWith K b)
    (w : C(unitInterval, ℝ)) (s : ℝ) (_ : s ∈ Icc (0 : ℝ) 1) (x y : ℝ) :
    ‖b (x + Set.IccExtend zero_le_one w s) - b (y + Set.IccExtend zero_le_one w s)‖ ≤
      (K : ℝ) * ‖x - y‖ := by
  simpa [Real.dist_eq] using
    hb.dist_le_mul (x + Set.IccExtend zero_le_one w s) (y + Set.IccExtend zero_le_one w s)

private lemma fwFlowMap_eq_nonautFlow_add {b : ℝ → ℝ} {K : ℝ≥0} (hb : LipschitzWith K b)
    (x₀ : ℝ) (w : C(unitInterval, ℝ)) (t : unitInterval) :
    fwFlowMap b x₀ w t =
      ODE.nonautFlow (fun s y ↦ b (y + Set.IccExtend zero_le_one w s)) 0 1 0 x₀ t + w t := by
  have hex : ∃ γ : ℝ → ℝ, ContinuousOn γ (Icc 0 1) ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      γ s = x₀ + ∫ r in (0 : ℝ)..s, b (γ r + Set.IccExtend zero_le_one w r) :=
    ⟨ODE.nonautFlow _ 0 1 0 x₀,
      ODE.continuousOn_nonautFlow (left_mem_Icc.mpr zero_le_one) (continuousOn_shifted_drift hb w)
        (lipschitz_shifted_drift hb w) x₀,
      fun s hs ↦ ODE.nonautFlow_eq_integral (left_mem_Icc.mpr zero_le_one)
        (continuousOn_shifted_drift hb w) (lipschitz_shifted_drift hb w) x₀ hs⟩
  change @dite _ _ (Classical.propDecidable _) _ _ = _; rw [dite_eq_left hex]

/-- **Picard integral equation for `fwFlowMap`**: for globally Lipschitz `b`,
`φ := fwFlowMap b x₀ w` satisfies `φ t =
  (x₀ + ∫ s in 0..t, b (φ s)) + w t` for `t : unitInterval`. -/
theorem fwFlowMap_eq_integral {b : ℝ → ℝ} {K : ℝ≥0} (hb : LipschitzWith K b)
    (x₀ : ℝ) (w : C(unitInterval, ℝ)) (t : unitInterval) :
    fwFlowMap b x₀ w t =
      (x₀ + ∫ s in (0 : ℝ)..(t : ℝ), b (Set.IccExtend zero_le_one (fwFlowMap b x₀ w) s)) + w t := by
  rw [fwFlowMap_eq_nonautFlow_add hb x₀ w t,
    ODE.nonautFlow_eq_integral (left_mem_Icc.mpr zero_le_one)
      (continuousOn_shifted_drift hb w) (lipschitz_shifted_drift hb w) x₀ t.2]
  congr 2; refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hs01 : s ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one) t.2 hs
  rw [Set.IccExtend_of_mem zero_le_one (fwFlowMap b x₀ w) hs01,
    fwFlowMap_eq_nonautFlow_add hb x₀ w ⟨s, hs01⟩, Set.IccExtend_of_mem zero_le_one w hs01]

/-- At `t = 0`, `fwFlowMap b x₀ w 0 = x₀ + w 0`. -/
theorem fwFlowMap_zero {b : ℝ → ℝ} {K : ℝ≥0} (hb : LipschitzWith K b)
    (x₀ : ℝ) (w : C(unitInterval, ℝ)) : fwFlowMap b x₀ w 0 = x₀ + w 0 := by
  have hy := ODE.nonautFlow_eq_integral (left_mem_Icc.mpr zero_le_one)
    (continuousOn_shifted_drift hb w) (lipschitz_shifted_drift hb w) x₀
    (left_mem_Icc.mpr zero_le_one)
  simp only [intervalIntegral.integral_same, add_zero] at hy
  rw [fwFlowMap_eq_nonautFlow_add hb x₀ w 0, Set.Icc.coe_zero, hy]

/-- **Continuity (global Lipschitz regularity) of `fwFlowMap`**: for globally `K`-Lipschitz `b`,
`fwFlowMap b x₀ : C(unitInterval, ℝ) → C(unitInterval, ℝ)` is continuous. -/
theorem continuous_fwFlowMap {b : ℝ → ℝ} {K : ℝ≥0} (hb : LipschitzWith K b) (x₀ : ℝ) :
    Continuous (fwFlowMap b x₀) := by
  refine Metric.continuous_iff.mpr fun w ε hε ↦ ?_
  let L : ℝ := 1 + (K : ℝ) * Real.exp (K : ℝ); have hL_pos : 0 < L := by positivity
  refine ⟨ε / L, div_pos hε hL_pos, fun w' hw' ↦ ?_⟩
  rw [dist_comm] at hw'; rw [dist_comm, ContinuousMap.dist_lt_iff hε]; intro t
  have hpert : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y : ℝ,
      ‖b (y + Set.IccExtend zero_le_one w τ) - b (y + Set.IccExtend zero_le_one w' τ)‖ ≤
        (K : ℝ) * dist w w' := fun τ hτ y ↦ by
    have h1 := hb.dist_le_mul (y + Set.IccExtend zero_le_one w τ)
      (y + Set.IccExtend zero_le_one w' τ)
    rw [Real.dist_eq, ← Real.norm_eq_abs] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
    rw [dist_add_left, Set.IccExtend_of_mem zero_le_one w hτ,
      Set.IccExtend_of_mem zero_le_one w' hτ]
    exact ContinuousMap.dist_apply_le_dist (⟨τ, hτ⟩ : unitInterval)
  have hgr := ODE.dist_nonautFlow_le (left_mem_Icc.mpr zero_le_one) t.2
    (continuousOn_shifted_drift hb w) (lipschitz_shifted_drift hb w)
    (continuousOn_shifted_drift hb w') (lipschitz_shifted_drift hb w') hpert x₀ x₀
  rw [dist_self] at hgr
  have hgr' : dist (ODE.nonautFlow (fun s y ↦ b (y + Set.IccExtend zero_le_one w s)) 0 1 0 x₀ t)
      (ODE.nonautFlow (fun s y ↦ b (y + Set.IccExtend zero_le_one w' s)) 0 1 0 x₀ t) ≤
      (K : ℝ) * Real.exp (K : ℝ) * dist w w' := by
    dsimp only [gronwallBound] at hgr
    have ht_le : |(t : ℝ) - 0| ≤ 1 := by simpa [abs_of_nonneg t.2.1] using t.2.2
    by_cases hK0 : (K : ℝ) = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hK0 h] at hgr; simpa [hK0] using hgr
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hK0, zero_mul, zero_add] at hgr
      have hKpos : (0 : ℝ) < K := lt_of_le_of_ne K.coe_nonneg (Ne.symm hK0)
      have hm := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-((K : ℝ) * |(t : ℝ) - 0|)))
        (Real.exp_pos ((K : ℝ) * |(t : ℝ) - 0|)).le
      rw [mul_add, mul_neg, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hm
      have h2 : (K : ℝ) * |(t : ℝ) - 0| * Real.exp ((K : ℝ) * |(t : ℝ) - 0|) ≤
          (K : ℝ) * Real.exp (K : ℝ) := by gcongr <;> exact mul_le_of_le_one_right hKpos.le ht_le
      rw [show ((K : ℝ) * dist w w') / (K : ℝ) * (Real.exp ((K : ℝ) * |(t : ℝ) - 0|) - 1) =
          dist w w' * (Real.exp ((K : ℝ) * |(t : ℝ) - 0|) - 1) by field_simp [hKpos.ne']] at hgr
      exact hgr.trans
        ((mul_le_mul_of_nonneg_left (by linarith) dist_nonneg).trans_eq (mul_comm _ _))
  rw [fwFlowMap_eq_nonautFlow_add hb x₀ w t, fwFlowMap_eq_nonautFlow_add hb x₀ w' t]
  calc dist (_ + w t) (_ + w' t) ≤ dist _ _ + dist (w t) (w' t) := dist_add_add_le _ _ _ _
    _ ≤ (K : ℝ) * Real.exp (K : ℝ) * dist w w' + dist w w' :=
        add_le_add hgr' (ContinuousMap.dist_apply_le_dist t)
    _ = L * dist w w' := by dsimp [L]; ring
    _ < ε := (mul_lt_mul_of_pos_left hw' hL_pos).trans_eq (mul_div_cancel₀ ε hL_pos.ne')

private lemma eq_nonautFlow_of_eq_integral {b : ℝ → ℝ} {K : ℝ≥0} (hb : LipschitzWith K b)
    (x₀ : ℝ) (w : C(unitInterval, ℝ)) {y : ℝ → ℝ} (hy_cont : ContinuousOn y (Icc 0 1))
    (hy_int : ∀ s ∈ Icc (0 : ℝ) 1,
      y s = x₀ + ∫ r in (0 : ℝ)..s, b (y r + Set.IccExtend zero_le_one w r)) :
    ∀ s ∈ Icc (0 : ℝ) 1,
      y s = ODE.nonautFlow (fun r z ↦ b (z + Set.IccExtend zero_le_one w r)) 0 1 0 x₀ s := by
  let F : ℝ → ℝ → ℝ := fun r z ↦ b (z + Set.IccExtend zero_le_one w r)
  have hFc := continuousOn_shifted_drift hb w
  let fext : ℝ → ℝ := fun r ↦ F (Set.projIcc 0 1 zero_le_one r) (y (Set.projIcc 0 1 zero_le_one r))
  have hfext_cont : Continuous fext :=
    (hFc.comp (continuousOn_id.prodMk hy_cont) fun _ hs ↦ ⟨hs, mem_univ _⟩).comp_continuous
      (continuous_subtype_val.comp (continuous_projIcc (h := zero_le_one)))
      fun r ↦ (Set.projIcc 0 1 zero_le_one r).2
  refine ODE.eq_nonautFlow_of_hasDerivAt (left_mem_Icc.mpr zero_le_one) hFc
    (lipschitz_shifted_drift hb w) hy_cont (by simpa using hy_int 0 (left_mem_Icc.mpr zero_le_one))
    fun s hs ↦ ?_
  have hFs : F s (y s) = fext s := by
    simp [fext, Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hs)]
  change HasDerivAt y (F s (y s)) s; rw [hFs]
  refine ((hfext_cont.integral_hasStrictDerivAt 0 s).hasDerivAt.const_add x₀).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Icc_mem_nhds hs.1 hs.2) fun r hr ↦ ?_)
  rw [hy_int r hr]; congr 1; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  have hτ' : τ ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one) hr hτ
  change F τ (y τ) = F (↑(Set.projIcc 0 1 zero_le_one τ)) (y ↑(Set.projIcc 0 1 zero_le_one τ))
  simp [Set.projIcc_of_mem zero_le_one hτ']

private lemma fwPathRate_fwFlowMap_eq {b : ℝ → ℝ} {K : ℝ≥0} (hb : LipschitzWith K b)
    (x₀ : ℝ) (w : C(unitInterval, ℝ)) :
    fwPathRate b x₀ (fwFlowMap b x₀ w) = fwPathRate 0 0 w := by
  let φ := fwFlowMap b x₀ w; let γφ := Set.IccExtend zero_le_one φ
  let γw := Set.IccExtend zero_le_one w
  have hbφ_cont : Continuous (fun s ↦ b (γφ s)) :=
    hb.continuous.comp (φ.continuous.comp (continuous_projIcc (h := zero_le_one)))
  have hprim_AC : AbsolutelyContinuousOnInterval (fun s ↦ ∫ r in (0 : ℝ)..s, b (γφ r)) 0 1 :=
    (hbφ_cont.intervalIntegrable 0 1).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hconst_AC : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ x₀) 0 1 :=
    (contDiffOn_const : ContDiffOn ℝ 1 _ _).absolutelyContinuousOnInterval
  have hrel : ∀ s ∈ Icc (0 : ℝ) 1, γφ s = (x₀ + ∫ r in (0 : ℝ)..s, b (γφ r)) + γw s :=
    fun s hs ↦ by
      change Set.IccExtend zero_le_one φ s = _ + Set.IccExtend zero_le_one w s
      rw [Set.IccExtend_of_mem zero_le_one φ hs, Set.IccExtend_of_mem zero_le_one w hs]
      exact fwFlowMap_eq_integral hb x₀ w ⟨s, hs⟩
  have hAC_iff : (φ 0 = x₀ ∧ AbsolutelyContinuousOnInterval γφ 0 1) ↔
      (w 0 = 0 ∧ AbsolutelyContinuousOnInterval γw 0 1) := by
    refine and_congr (by simp [φ, fwFlowMap_zero hb x₀ w]) ⟨fun hAC ↦ ?_, fun hAC ↦ ?_⟩
    · refine ((hAC.sub hconst_AC).sub hprim_AC).congr fun s hs ↦ ?_
      have h := hrel s (by rwa [uIcc_of_le zero_le_one] at hs)
      change γφ s - x₀ - ∫ r in (0 : ℝ)..s, b (γφ r) = γw s; linarith
    · refine ((hconst_AC.add hprim_AC).add hAC).congr fun s hs ↦ ?_
      have h := hrel s (by rwa [uIcc_of_le zero_le_one] at hs)
      change (x₀ + ∫ r in (0 : ℝ)..s, b (γφ r)) + γw s = γφ s; linarith
  have hder_ae (hAC : AbsolutelyContinuousOnInterval γw 0 1) :
      ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1), deriv γφ s - b (γφ s) = deriv γw s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [volume.ae_ne (0 : ℝ), volume.ae_ne (1 : ℝ), hAC.ae_differentiableAt] with
      s hs0 hs1 hdw hs_mem
    have hdw' : DifferentiableAt ℝ γw s := hdw (by rwa [uIcc_of_le zero_le_one])
    have heq_nhds : (fun t ↦ (x₀ + ∫ r in (0 : ℝ)..t, b (γφ r)) + γw t) =ᶠ[𝓝 s] γφ :=
      Filter.eventually_of_mem (Icc_mem_nhds (lt_of_le_of_ne hs_mem.1 (Ne.symm hs0))
        (lt_of_le_of_ne hs_mem.2 hs1)) fun t ht ↦ (hrel t ht).symm
    have hadd_deriv : HasDerivAt (fun t ↦ (x₀ + ∫ r in (0 : ℝ)..t, b (γφ r)) + γw t)
        (b (γφ s) + deriv γw s) s :=
      ((hbφ_cont.integral_hasStrictDerivAt 0 s).hasDerivAt.const_add x₀).add hdw'.hasDerivAt
    rw [heq_nhds.deriv_eq.symm, hadd_deriv.deriv]; ring
  by_cases hcond : w 0 = 0 ∧ AbsolutelyContinuousOnInterval γw 0 1
  · have hcondφ := hAC_iff.mpr hcond; have hae := hder_ae hcond.2
    by_cases hL2w : IntegrableOn (fun s ↦ (deriv γw s - 0) ^ 2) (Icc 0 1)
    · have hL2φ : IntegrableOn (fun s ↦ (deriv γφ s - b (γφ s)) ^ 2) (Icc 0 1) :=
        hL2w.congr_fun_ae (hae.mono fun s hs ↦ by
          change (deriv γw s - 0) ^ 2 = _; rw [← hs, sub_zero])
      rw [fwPathRate_eq_ofReal_half_integral_of_continuous hb.continuous x₀ φ hcondφ.1 hcondφ.2
          hL2φ,
        fwPathRate_eq_ofReal_half_integral_of_continuous continuous_zero 0 w hcond.1 hcond.2 hL2w]
      congr 2
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
      exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hae).mono
        fun s hs ↦ by change (deriv γφ s - b (γφ s)) ^ 2 = (deriv γw s - 0) ^ 2; rw [hs, sub_zero])
    · have htop_w : fwPathRate 0 0 w = ⊤ := by
        by_contra hne; exact hL2w (fwPathRate_ne_top_implies hne).2.2
      have htop_φ : fwPathRate b x₀ φ = ⊤ := by
        by_contra hne; exact hL2w ((fwPathRate_ne_top_implies hne).2.2.congr_fun_ae (hae.mono
          fun s hs ↦ by
            change (deriv γφ s - b (γφ s)) ^ 2 = (deriv γw s - 0) ^ 2; rw [hs, sub_zero]))
      rw [htop_φ, htop_w]
  · have htop_φ : fwPathRate b x₀ φ = ⊤ := by
      by_contra hne; have h := fwPathRate_ne_top_implies hne; exact hcond (hAC_iff.mp ⟨h.1, h.2.1⟩)
    rw [htop_φ, fwPathRate_zero_eq_top_of_not hcond]

/-- **Contraction-Rate Identity for Freidlin–Wentzell Action**: for globally Lipschitz drift `b`,
`contractionRate (fwFlowMap b x₀) (fwPathRate 0 0) = fwPathRate b x₀`. -/
theorem contractionRate_fwFlowMap_eq_fwPathRate {b : ℝ → ℝ} {K : ℝ≥0} (hb : LipschitzWith K b)
    (x₀ : ℝ) :
    LDPTransfer.contractionRate (fwFlowMap b x₀) (fwPathRate 0 0) = fwPathRate b x₀ := by
  ext φ; rw [LDPTransfer.contractionRate_apply]
  refine le_antisymm ?_ (le_iInf₂ fun w hw ↦ by rw [← hw, fwPathRate_fwFlowMap_eq hb x₀ w])
  by_cases hfin : fwPathRate b x₀ φ = ⊤
  · rw [hfin]; exact le_top
  · obtain ⟨_, hAC, _⟩ := fwPathRate_ne_top_implies hfin; let γ := Set.IccExtend zero_le_one φ
    have hbγ_cont : Continuous (fun s ↦ b (γ s)) :=
      hb.continuous.comp (φ.continuous.comp (continuous_projIcc (h := zero_le_one)))
    let w : C(unitInterval, ℝ) :=
      ⟨fun t ↦ φ t - x₀ - ∫ s in (0 : ℝ)..(t : ℝ), b (γ s), (φ.continuous.sub continuous_const).sub
        ((intervalIntegral.continuous_primitive (fun a b ↦ hbγ_cont.intervalIntegrable a b) 0).comp
          continuous_subtype_val)⟩
    have hflow : fwFlowMap b x₀ w = φ := by
      ext t; let y : ℝ → ℝ := fun s ↦ γ s - Set.IccExtend zero_le_one w s
      have h1 : ContinuousOn γ (Icc 0 1) := by
        simpa only [uIcc_of_le zero_le_one] using hAC.continuousOn'
      have hy_cont : ContinuousOn y (Icc 0 1) :=
        h1.sub (w.continuous.comp (continuous_projIcc (h := zero_le_one))).continuousOn
      have hy_int : ∀ s ∈ Icc (0 : ℝ) 1,
          y s = x₀ + ∫ r in (0 : ℝ)..s, b (y r + Set.IccExtend zero_le_one w r) := fun s hs ↦ by
        have hsub : ∀ r, y r + Set.IccExtend zero_le_one w r = γ r :=
          fun r ↦ sub_add_cancel (γ r) _
        simp_rw [hsub]
        dsimp only [y]; rw [Set.IccExtend_of_mem zero_le_one w hs]
        change γ s - (φ ⟨s, hs⟩ - x₀ - ∫ r in (0 : ℝ)..s, b (γ r)) = _
        rw [show γ s = φ ⟨s, hs⟩ from Set.IccExtend_of_mem zero_le_one φ hs]; ring
      rw [fwFlowMap_eq_nonautFlow_add hb x₀ w t,
        ← eq_nonautFlow_of_eq_integral hb x₀ w hy_cont hy_int t t.2]
      simp [y, γ, Set.IccExtend_of_mem zero_le_one φ t.2]
    exact iInf₂_le_of_le w hflow (by rw [← hflow, fwPathRate_fwFlowMap_eq hb x₀ w])

/-- **Goodness of the general-drift Freidlin–Wentzell rate function** for globally Lipschitz
`b : ℝ → ℝ`. -/
theorem isGoodRateFunction_fwPathRate {b : ℝ → ℝ} {K : ℝ≥0} (hb : LipschitzWith K b)
    (x₀ : ℝ) : IsGoodRateFunction (fwPathRate b x₀) := by
  rw [← contractionRate_fwFlowMap_eq_fwPathRate hb x₀]
  exact LDPTransfer.contractionRate_isGoodRateFunction
    isGoodRateFunction_fwPathRate_zero (continuous_fwFlowMap hb x₀)

/-- **Zero-Action Deterministic ODE Characterization**: for globally Lipschitz drift `b`,
`fwPathRate b x₀ φ = 0` if and only if `φ` solves `φ t = x₀ + ∫ s in 0..t, b (φ s)`. -/
theorem fwPathRate_eq_zero_iff {b : ℝ → ℝ} {K : ℝ≥0} (hb : LipschitzWith K b)
    (x₀ : ℝ) (φ : C(unitInterval, ℝ)) :
    fwPathRate b x₀ φ = 0 ↔
      ∀ t : unitInterval,
        φ t = x₀ + ∫ s in (0 : ℝ)..(t : ℝ), b (Set.IccExtend zero_le_one φ s) := by
  constructor
  · intro h0 t
    obtain ⟨hinit, hAC, hL2⟩ := fwPathRate_ne_top_implies (by rw [h0]; exact ENNReal.zero_ne_top)
    rw [fwPathRate_eq_ofReal_half_integral_of_continuous hb.continuous x₀ φ hinit hAC hL2,
      ENNReal.ofReal_eq_zero] at h0
    have hnn : 0 ≤ (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1,
        (deriv (Set.IccExtend zero_le_one φ) s - b (Set.IccExtend zero_le_one φ s)) ^ 2 :=
      mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)
    have hint0 : ∫ s in (0 : ℝ)..1,
        (deriv (Set.IccExtend zero_le_one φ) s - b (Set.IccExtend zero_le_one φ s)) ^ 2 = 0 := by
      linarith
    rw [intervalIntegral.integral_of_le zero_le_one] at hint0
    have h0_ae := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun _ ↦ sq_nonneg _) (hL2.mono_set Ioc_subset_Icc_self)).mp hint0
    have hae : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1),
        deriv (Set.IccExtend zero_le_one φ) s = b (Set.IccExtend zero_le_one φ s) := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp h0_ae, volume.ae_ne (0 : ℝ)] with
        s hs hs0 hmem
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hs ⟨lt_of_le_of_ne hmem.1 (Ne.symm hs0), hmem.2⟩))
    have hHasD : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1),
        HasDerivAt (Set.IccExtend zero_le_one φ) (b (Set.IccExtend zero_le_one φ s)) s := by
      filter_upwards [hae, (ae_restrict_iff' measurableSet_Icc).mpr
        (hAC.ae_differentiableAt.mono fun s hs _ ↦ hs (by rwa [uIcc_of_le zero_le_one]))] with
        s hs1 hs2; simpa only [hs1] using hs2.hasDerivAt
    have hb_cont : Continuous (fun s ↦ b (Set.IccExtend zero_le_one φ s)) :=
      hb.continuous.comp (φ.continuous.comp (continuous_projIcc (h := zero_le_one)))
    have hsol := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      zero_le_one ((hb_cont.intervalIntegrable 0 1).1.congr_set_ae Ioc_ae_eq_Icc.symm)).mp
      ⟨hAC, hHasD⟩ (t : ℝ) t.2
    rwa [Set.IccExtend_of_mem zero_le_one φ t.2, iccExtend_zero, hinit] at hsol
  · intro hode
    have hw_zero : fwFlowMap b x₀ 0 = φ := by
      ext t
      have huniq := eq_nonautFlow_of_eq_integral hb x₀ 0
        (φ.continuous.comp (continuous_projIcc (h := zero_le_one))).continuousOn
        (fun s hs ↦ by
          change Set.IccExtend zero_le_one φ s = x₀ + ∫ r in (0 : ℝ)..s,
            b (Set.IccExtend zero_le_one φ r + Set.IccExtend zero_le_one (0 : C(unitInterval, ℝ)) r)
          rw [Set.IccExtend_of_mem zero_le_one φ hs, hode ⟨s, hs⟩]
          refine congrArg (x₀ + ·) (intervalIntegral.integral_congr fun r _ ↦ ?_)
          have h0 : Set.IccExtend zero_le_one (0 : C(unitInterval, ℝ)) r = 0 := by
            rw [Set.IccExtend_apply, ContinuousMap.coe_zero]; rfl
          rw [h0, add_zero]) t t.2
      rw [fwFlowMap_eq_nonautFlow_add hb x₀ 0 t, ContinuousMap.zero_apply, add_zero, ← huniq]
      exact Set.IccExtend_of_mem zero_le_one φ t.2
    rw [← hw_zero, fwPathRate_fwFlowMap_eq hb x₀ 0]
    have h0ext : Set.IccExtend zero_le_one (0 : C(unitInterval, ℝ)) = fun _ ↦ 0 := by
      ext s; rw [Set.IccExtend_apply, ContinuousMap.coe_zero]; rfl
    have h0AC : AbsolutelyContinuousOnInterval
        (Set.IccExtend zero_le_one (0 : C(unitInterval, ℝ))) 0 1 := by
      rw [h0ext]; exact (contDiffOn_const : ContDiffOn ℝ 1 _ _).absolutelyContinuousOnInterval
    rw [fwPathRate_zero_of_ac rfl h0AC, h0ext]
    have hc : TauCeti.curveAction 2 (fun _ : ℝ ↦ (0 : ℝ)) 0 1 = 0 := by
      simpa using (LipschitzWith.const 0).curveAction_le (X := ℝ) (by norm_num : (0 : ℝ) ≤ 2) 0 1
    rw [hc, mul_zero]

private noncomputable def brownianContinuousMod {Ω : Type*} [MeasurableSpace Ω]
    (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Ω → C(ℝ≥0, ℝ) :=
  let _ := Classical.propDecidable; let N₀ : Set Ω := toMeasurable P {ω | ¬ Continuous (B · ω)}
  fun ω ↦ ⟨fun t ↦ if ω ∈ N₀ then 0 else B t ω, by
    by_cases hω : ω ∈ N₀
    · simpa [hω] using (continuous_const : Continuous (fun _ : ℝ≥0 ↦ (0 : ℝ)))
    · have hc : Continuous (B · ω) := by by_contra hnc; exact hω (subset_toMeasurable P _ hnc)
      simpa [hω] using hc⟩

private lemma aemeasurable_brownianContinuousMod {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsBrownianReal B P) :
    AEMeasurable (brownianContinuousMod B P) P := by
  let _ := Classical.propDecidable
  have hN₀ : ∀ᵐ ω ∂P, ω ∉ toMeasurable P {ω | ¬ Continuous (B · ω)} :=
    compl_mem_ae_iff.mpr ((measure_toMeasurable _).trans (ae_iff.mp hB.cont))
  exact (ContinuousMap.aemeasurable_iff_eval_of_dense dense_univ).mpr fun t _ ↦
    (hB.aemeasurable t).congr (hN₀.mono fun ω hω ↦ (ite_eq_right_iff.mpr fun h ↦ absurd h hω).symm)

/-- Measurable path-valued modification `Ω → C(unitInterval, ℝ)` of a continuous Brownian motion
`B : ℝ≥0 → Ω → ℝ`, agreeing with `fun t ↦ B ⟨t.1, t.2.1⟩ ω` almost everywhere. -/
def brownianUnitPath {Ω : Type*} [MeasurableSpace Ω] (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hB : IsBrownianReal B P) : Ω → C(unitInterval, ℝ) :=
  let _ := Classical.propDecidable
  let f' := (aemeasurable_brownianContinuousMod hB).mk (brownianContinuousMod B P)
  let N₁ : Set Ω := toMeasurable P {ω | f' ω 0 ≠ 0}
  fun ω ↦ ⟨fun t ↦ if ω ∈ N₁ then 0 else f' ω ⟨t.1, t.2.1⟩, by
    by_cases hω : ω ∈ N₁
    · simp only [hω, ↓reduceIte]; exact continuous_const
    · simp only [hω, ↓reduceIte]
      exact (f' ω).continuous.comp (continuous_subtype_val.subtype_mk fun t ↦ t.2.1)⟩

private lemma brownianUnitPath_ae_eq {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ t : unitInterval, brownianUnitPath B P hB ω t = B ⟨t.1, t.2.1⟩ ω := by
  let _ := Classical.propDecidable
  have hN₀ : ∀ᵐ ω ∂P, ω ∉ toMeasurable P {ω | ¬ Continuous (B · ω)} :=
    compl_mem_ae_iff.mpr ((measure_toMeasurable _).trans (ae_iff.mp hB.cont))
  let hae := aemeasurable_brownianContinuousMod hB
  let f' := hae.mk (brownianContinuousMod B P)
  let N₁ : Set Ω := toMeasurable P {ω | f' ω 0 ≠ 0}
  have hN₁ : P N₁ = 0 := (measure_toMeasurable _).trans <| ae_iff.mp <| by
    filter_upwards [hN₀, hB.eval_zero_ae_eq_zero, hae.ae_eq_mk] with ω hω h0 hmk
    have hfw : brownianContinuousMod B P ω 0 = B 0 ω := ite_eq_right_iff.mpr fun h ↦ absurd h hω
    rw [← congrFun (congrArg DFunLike.coe hmk) 0, hfw]; exact h0
  filter_upwards [hN₀, compl_mem_ae_iff.mpr hN₁, hae.ae_eq_mk] with ω h0 h1 hmk t
  change (if ω ∈ N₁ then 0 else f' ω ⟨t.1, t.2.1⟩) = B ⟨t.1, t.2.1⟩ ω
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ← congrFun (congrArg DFunLike.coe hmk) ⟨t.1, t.2.1⟩]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h h0

private lemma measurable_brownianUnitPath {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsBrownianReal B P) :
    Measurable (brownianUnitPath B P hB) := by
  let _ := Classical.propDecidable; rw [ContinuousMap.measurable_iff_eval]; intro t
  refine Measurable.ite (measurableSet_toMeasurable P _) measurable_const ?_
  exact (ContinuousMap.measurable_eval ⟨t.1, t.2.1⟩).comp
    (aemeasurable_brownianContinuousMod hB).measurable_mk

private lemma dyadic_grid_mem {m k : ℕ} (hk : k ≤ 2 ^ m) :
    ((k : ℝ) * (2 ^ m : ℝ)⁻¹) ∈ unitInterval :=
  ⟨mul_nonneg (Nat.cast_nonneg k) (inv_nonneg.mpr (by positivity)),
    by rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact_mod_cast hk⟩

private def dyPt (m k : ℕ) (hk : k ≤ 2 ^ m) : unitInterval :=
  ⟨(k : ℝ) * (2 ^ m : ℝ)⁻¹, dyadic_grid_mem hk⟩

private lemma exists_dyadic_cell {m : ℕ} (t : unitInterval) :
    ∃ k : Fin (2 ^ m), (t : ℝ) ∈ Icc (dyPt m k k.isLt.le : ℝ) (dyPt m (k + 1) k.isLt : ℝ) := by
  by_cases ht1 : (t : ℝ) = 1
  · have h2 : 0 < 2 ^ m := pow_pos two_pos m
    refine ⟨⟨2 ^ m - 1, Nat.sub_lt h2 one_pos⟩, ?_, ?_⟩
    · rw [ht1]; change ((2 ^ m - 1 : ℕ) : ℝ) * (2 ^ m : ℝ)⁻¹ ≤ 1
      rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact_mod_cast Nat.sub_le _ 1
    · rw [ht1]; change 1 ≤ (((2 ^ m - 1 + 1 : ℕ) : ℝ)) * (2 ^ m : ℝ)⁻¹
      rw [Nat.sub_add_cancel h2, Nat.cast_pow, Nat.cast_ofNat, mul_inv_cancel₀ (by positivity)]
  · have h2 : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
    refine ⟨⟨⌊(t : ℝ) * (2 ^ m : ℝ)⌋₊, (Nat.floor_lt (mul_nonneg t.2.1 h2.le)).mpr
      (by exact_mod_cast (mul_lt_iff_lt_one_left h2).mpr (lt_of_le_of_ne t.2.2 ht1))⟩,
      (mul_inv_le_iff₀ h2).mpr (Nat.floor_le (mul_nonneg t.2.1 h2.le)), ?_⟩
    change (t : ℝ) ≤ ((((⌊(t : ℝ) * (2 ^ m : ℝ)⌋₊ + 1 : ℕ) : ℝ)) * (2 ^ m : ℝ)⁻¹)
    rw [le_mul_inv_iff₀ h2]; push_cast; exact (Nat.lt_floor_add_one _).le

private def dyadicInterp (m : ℕ) : (Fin (2 ^ m) → ℝ) → C(unitInterval, ℝ) := fun x ↦
  ⟨fun t ↦ TauCeti.polygonalInterpolation 0 ((2 ^ m : ℝ)⁻¹) (2 ^ m)
    (fun k ↦ ∑ j : Fin (2 ^ m), if (j : ℕ) < k then x j else 0) t,
    (TauCeti.continuous_polygonalInterpolation (E := ℝ) 0 ((2 ^ m : ℝ)⁻¹) (2 ^ m)).comp
      (Continuous.prodMk continuous_const continuous_subtype_val)⟩

private lemma continuous_dyadicInterp (m : ℕ) : Continuous (dyadicInterp m) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have hc_seq : Continuous fun x : Fin (2 ^ m) → ℝ ↦
      fun k : ℕ ↦ ∑ j : Fin (2 ^ m), if (j : ℕ) < k then x j else 0 := by
    rw [continuous_pi_iff]; intro k
    induction (Finset.univ : Finset (Fin (2 ^ m))) using Finset.induction with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      by_cases hj : (a : ℕ) < k
      · simp only [hj, ↓reduceIte]; exact (continuous_apply a).add ih
      · simp only [hj, ↓reduceIte]; exact continuous_const.add ih
  exact (TauCeti.continuous_polygonalInterpolation (E := ℝ) 0 ((2 ^ m : ℝ)⁻¹) (2 ^ m)).comp
    ((hc_seq.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))

private lemma dyadic_sum_succ_sub {m : ℕ} (x : Fin (2 ^ m) → ℝ) (k : Fin (2 ^ m)) :
    (∑ j : Fin (2 ^ m), if (j : ℕ) < (k : ℕ) + 1 then x j else 0) -
      (∑ j : Fin (2 ^ m), if (j : ℕ) < (k : ℕ) then x j else 0) = x k := by
  rw [← Finset.sum_sub_distrib]
  trans ∑ j : Fin (2 ^ m), if j = k then x j else 0
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjk : (j : ℕ) < k
    · have hne : j ≠ k :=
      fun h ↦ hjk.ne (congrArg Fin.val h); simp [hjk, Nat.lt_succ_of_lt hjk, hne]
    · by_cases heq : j = k
      · subst heq; simp
      · have : ¬ (j : ℕ) < (k : ℕ) + 1 := by
          have : (j : ℕ) ≠ k := fun h ↦ heq (Fin.ext h); omega
        simp [hjk, this, heq]
  · simp

private lemma sum_dyadic_increments_eq {m : ℕ} (φ : C(unitInterval, ℝ)) (h0 : φ 0 = 0)
    (c : ℝ) (k : Fin (2 ^ m)) :
    (∑ j : Fin (2 ^ m), if (j : ℕ) < k then
        c * (φ (dyPt m (j + 1) j.isLt) - φ (dyPt m j j.isLt.le)) else 0) =
      c * φ (dyPt m k k.isLt.le) := by
  let g : ℕ → ℝ := fun a ↦ c * φ (dyPt m (min a (2 ^ m)) (min_le_right _ _))
  have hsum : (∑ j : Fin (2 ^ m), if (j : ℕ) < k then
        c * (φ (dyPt m (j + 1) j.isLt) - φ (dyPt m j j.isLt.le)) else 0) =
      ∑ j ∈ Finset.range (k : ℕ), (g (j + 1) - g j) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun j _ ↦ (j : ℕ))
      (fun _ hj ↦ by simpa using (Finset.mem_filter.mp hj).2) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun a ha ↦ ⟨⟨a, (Finset.mem_range.mp ha).trans k.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩) fun j hj ↦ ?_
    dsimp only [g]; rw [← mul_sub]; congr 3
    · ext; simp [dyPt]
    · ext; simp [dyPt]
  rw [hsum, Finset.sum_range_sub g k]
  have hpt0 : dyPt m (min 0 (2 ^ m)) (min_le_right _ _) = 0 := by ext; simp [dyPt]
  have hptk : dyPt m (min (k : ℕ) (2 ^ m)) (min_le_right _ _) = dyPt m k k.isLt.le := by
    ext; simp [dyPt]
  change g k - g 0 = _; dsimp only [g]; rw [hpt0, h0, mul_zero, sub_zero, hptk]

private lemma dyadicInterp_on_cell {m : ℕ} (x : Fin (2 ^ m) → ℝ) (k : Fin (2 ^ m))
    {t : ℝ} (ht : t ∈ Icc (dyPt m k k.isLt.le : ℝ) (dyPt m (k + 1) k.isLt : ℝ)) :
    dyadicInterp m x ⟨t, ⟨(dyPt m k k.isLt.le).2.1.trans ht.1,
        ht.2.trans (dyPt m (k + 1) k.isLt).2.2⟩⟩ =
      (∑ j : Fin (2 ^ m), if (j : ℕ) < k then x j else 0) +
        ((t - (dyPt m k k.isLt.le : ℝ)) / (2 ^ m : ℝ)⁻¹) * x k := by
  have h := TauCeti.polygonalInterpolation_eq_of_mem_Icc (a := (0 : ℝ))
    (fun i ↦ ∑ j : Fin (2 ^ m), if (j : ℕ) < i then x j else 0)
    (inv_pos.mpr (by positivity : (0 : ℝ) < (2 ^ m : ℝ))) k.isLt (by simpa [dyPt] using ht)
  change TauCeti.polygonalInterpolation 0 ((2 ^ m : ℝ)⁻¹) (2 ^ m) _ t = _
  rw [zero_add, smul_eq_mul] at h; rw [h, dyadic_sum_succ_sub]; rfl

private lemma dyadicInterp_cell_dist_le {m : ℕ} (φ : C(unitInterval, ℝ)) (h0 : φ 0 = 0)
    (c : ℝ) (t : unitInterval) (k : Fin (2 ^ m))
    (hkt : (t : ℝ) ∈ Icc (dyPt m k k.isLt.le : ℝ) (dyPt m (k + 1) k.isLt : ℝ)) :
    dist (c * φ t) (dyadicInterp m (fun j ↦ c *
        (φ (dyPt m (j + 1) j.isLt) - φ (dyPt m j j.isLt.le))) t) ≤
      |c| * (|φ t - φ (dyPt m k k.isLt.le)| +
        |φ (dyPt m (k + 1) k.isLt) - φ (dyPt m k k.isLt.le)|) := by
  let x : Fin (2 ^ m) → ℝ := fun j ↦ c * (φ (dyPt m (j + 1) j.isLt) - φ (dyPt m j j.isLt.le))
  let θ := ((t : ℝ) - (dyPt m k k.isLt.le : ℝ)) / (2 ^ m : ℝ)⁻¹
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hkt.1) (by positivity)
  have hθ1 : θ ≤ 1 := (div_le_one (by positivity)).mpr
    ((sub_le_sub_right hkt.2 _).trans_eq (by simp [dyPt]; ring))
  have hval : dyadicInterp m x t = c * φ (dyPt m k k.isLt.le) + θ * x k := by
    rw [← sum_dyadic_increments_eq φ h0 c k]; exact dyadicInterp_on_cell x k hkt
  rw [Real.dist_eq, hval, show c * φ t - (c * φ (dyPt m k k.isLt.le) + θ * x k) =
    c * ((φ t - φ (dyPt m k k.isLt.le)) - θ *
      (φ (dyPt m (k + 1) k.isLt) - φ (dyPt m k k.isLt.le))) by dsimp only [x]; ring, abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add le_rfl ?_)) (abs_nonneg _)
  rw [abs_mul, abs_of_nonneg hθ0]; exact mul_le_of_le_one_left (abs_nonneg _) hθ1

private lemma fwPathRate_zero_dyadicInterp (m : ℕ) (x : Fin (2 ^ m) → ℝ) :
    fwPathRate 0 0 (dyadicInterp m x) =
      ENNReal.ofReal (((2 ^ m : ℝ) / 2) * ∑ j : Fin (2 ^ m), (x j) ^ 2) := by
  let S : ℕ → ℝ := fun k ↦ ∑ j : Fin (2 ^ m), if (j : ℕ) < k then x j else 0
  have h0 : dyadicInterp m x 0 = 0 := by
    change TauCeti.polygonalInterpolation 0 ((2 ^ m : ℝ)⁻¹) (2 ^ m) S (0 : unitInterval) = 0
    simpa [S] using TauCeti.polygonalInterpolation_apply_grid (a := (0 : ℝ)) S
      (inv_pos.mpr (by positivity : (0 : ℝ) < (2 ^ m : ℝ))) (Nat.zero_le (2 ^ m))
  have hNh : (0 : ℝ) + ((2 ^ m : ℕ) : ℝ) * (2 ^ m : ℝ)⁻¹ = 1 := by
    rw [zero_add, Nat.cast_pow, Nat.cast_ofNat, mul_inv_cancel₀ (by positivity)]
  have heqOn : EqOn (Set.IccExtend zero_le_one (dyadicInterp m x))
      (TauCeti.polygonalInterpolation 0 ((2 ^ m : ℝ)⁻¹) (2 ^ m) S)
      (Icc 0 ((0 : ℝ) + ((2 ^ m : ℕ) : ℝ) * (2 ^ m : ℝ)⁻¹)) := by
    rw [hNh]; exact fun s hs ↦ by rw [Set.IccExtend_of_mem zero_le_one _ hs]; rfl
  have hAC : AbsolutelyContinuousOnInterval (Set.IccExtend zero_le_one (dyadicInterp m x)) 0 1 := by
    have hp := TauCeti.isPolygonalOnInterval_of_eqOn_polygonalInterpolation (by positivity)
      (inv_pos.mpr (by positivity : (0 : ℝ) < (2 ^ m : ℝ))) heqOn
    rw [hNh] at hp; exact hp.absolutelyContinuousOnInterval
  have hca := TauCeti.curveAction_eq_sum_edist_rpow_mul_rpow_one_sub_of_eqOn_polygonalInterpolation
    (p := (2 : ℝ)) (inv_pos.mpr (by positivity : (0 : ℝ) < (2 ^ m : ℝ))) heqOn
  rw [hNh] at hca; rw [fwPathRate_zero_of_ac h0 hAC, hca]
  have hsum : ∑ k ∈ Finset.range (2 ^ m),
      edist (S k) (S (k + 1)) ^ (2 : ℝ) * ENNReal.ofReal ((2 ^ m : ℝ)⁻¹) ^ (1 - (2 : ℝ)) =
      ENNReal.ofReal ((2 ^ m : ℝ) * ∑ j : Fin (2 ^ m), (x j) ^ 2) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _,
      Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [edist_comm, edist_dist, Real.dist_eq, dyadic_sum_succ_sub x j,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, show (1 : ℝ) - ((2 : ℕ) : ℝ) = -1 by norm_num,
      ENNReal.rpow_neg_one, ENNReal.ofReal_inv_of_pos (by positivity), inv_inv, mul_comm]
  rw [hsum, show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) by
      rw [one_div, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat],
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

private lemma fwPathRate_zero_le_dyadicRate (m : ℕ) (φ : C(unitInterval, ℝ)) :
    fwPathRate 0 0 φ ≤ LDPTransfer.contractionRate (dyadicInterp m)
        (fun x : Fin (2 ^ m) → ℝ ↦
          ENNReal.ofReal (((2 ^ m : ℝ) / 2) * ∑ j : Fin (2 ^ m), (x j) ^ 2)) φ := by
  rw [LDPTransfer.contractionRate_apply]
  exact le_iInf₂ fun x hx ↦ by rw [← hx, fwPathRate_zero_dyadicInterp]

private lemma expGoodApproxRate_dyadic_eq_fwPathRate_zero :
    expGoodApproxRate (fun m : ℕ ↦ LDPTransfer.contractionRate (dyadicInterp m)
        (fun x : Fin (2 ^ m) → ℝ ↦
          ENNReal.ofReal (((2 ^ m : ℝ) / 2) * ∑ j : Fin (2 ^ m), (x j) ^ 2))) =
      fwPathRate 0 0 := by
  let I : ℕ → C(unitInterval, ℝ) → ℝ≥0∞ := fun m ↦ LDPTransfer.contractionRate (dyadicInterp m)
      (fun x : Fin (2 ^ m) → ℝ ↦ ENNReal.ofReal (((2 ^ m : ℝ) / 2) * ∑ j : Fin (2 ^ m), (x j) ^ 2))
  change expGoodApproxRate I = fwPathRate 0 0; ext φ; rw [expGoodApproxRate_apply]
  refine le_antisymm ?_ ?_
  · by_cases hφ : fwPathRate 0 0 φ = ⊤
    · rw [hφ]; exact le_top
    · obtain ⟨h0, hAC, _⟩ := fwPathRate_ne_top_implies hφ
      let Δ : (m : ℕ) → Fin (2 ^ m) → ℝ := fun m k ↦
        φ (dyPt m (k + 1) k.isLt) - φ (dyPt m k k.isLt.le)
      have hrate_le (m : ℕ) : I m (dyadicInterp m (Δ m)) ≤ fwPathRate 0 0 φ := by
        refine (LDPTransfer.contractionRate_le (dyadicInterp m) _ (Δ m)).trans ?_
        have hNh : (0 : ℝ) + ((2 ^ m : ℕ) : ℝ) * (2 ^ m : ℝ)⁻¹ = 1 := by
          rw [zero_add, Nat.cast_pow, Nat.cast_ofNat, mul_inv_cancel₀ (by positivity)]
        have hsum := TauCeti.sum_edist_rpow_mul_rpow_one_sub_le_curveAction (p := (2 : ℝ))
          (inv_pos.mpr (by positivity : (0 : ℝ) < (2 ^ m : ℝ))) (by norm_num)
          (show AbsolutelyContinuousOnInterval (Set.IccExtend zero_le_one φ)
            0 ((0 : ℝ) + ((2 ^ m : ℕ) : ℝ) * (2 ^ m : ℝ)⁻¹) by rwa [hNh])
        rw [hNh] at hsum
        rw [← fwPathRate_zero_dyadicInterp m (Δ m), fwPathRate_zero_dyadicInterp,
          fwPathRate_zero_of_ac h0 hAC,
          show ((2 ^ m : ℝ) / 2) * ∑ j : Fin (2 ^ m), (Δ m j) ^ 2 =
            (1 / 2 : ℝ) * ((2 ^ m : ℝ) * ∑ j : Fin (2 ^ m), (Δ m j) ^ 2) by ring,
          ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) by
            rw [one_div, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]]
        refine mul_le_mul_of_nonneg_left (le_trans ?_ hsum) (zero_le (a := (1 / 2 : ℝ≥0∞)))
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _,
          Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hdiff : Set.IccExtend zero_le_one φ ((0 : ℝ) + ((k : ℝ) + 1) * (2 ^ m : ℝ)⁻¹) -
            Set.IccExtend zero_le_one φ ((0 : ℝ) + (k : ℝ) * (2 ^ m : ℝ)⁻¹) = Δ m k := by
          rw [Set.IccExtend_of_mem zero_le_one φ (by simpa [dyPt] using (dyPt m (k + 1) k.isLt).2),
            Set.IccExtend_of_mem zero_le_one φ (by simpa [dyPt] using (dyPt m k k.isLt.le).2)]
          dsimp only [Δ, dyPt]; congr 2 <;> ext <;> simp
        rw [edist_comm, edist_dist, Real.dist_eq, hdiff,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
          ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs,
          show (1 : ℝ) - ((2 : ℕ) : ℝ) = -1 by norm_num, ENNReal.rpow_neg_one,
          ENNReal.ofReal_inv_of_pos (by positivity), inv_inv, mul_comm]
      refine iSup₂_le fun δ hδ ↦ ?_
      obtain ⟨η, hη, hη_uc⟩ := Metric.uniformContinuous_iff.mp
        (CompactSpace.uniformContinuous_of_continuous φ.continuous) (δ / 2) (half_pos hδ)
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hη (by norm_num : (1 / 2 : ℝ) < 1)
      refine Filter.liminf_le_of_frequently_le (Eventually.frequently
        (Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ (iInf₂_le (dyadicInterp m (Δ m)) ?_).trans
          (hrate_le m)⟩))
      have hpow_le : (2 ^ m : ℝ)⁻¹ < η :=
        ((show (2 ^ m : ℝ)⁻¹ = (1 / 2 : ℝ) ^ m by rw [one_div, inv_pow]) ▸
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hm).trans_lt hN
      rw [Metric.mem_ball, ContinuousMap.dist_lt_iff hδ]; intro t
      obtain ⟨k, hkt⟩ := exists_dyadic_cell t
      have hdist := by simpa only [one_mul, abs_one] using dyadicInterp_cell_dist_le φ h0 1 t k hkt
      have hd1 : |φ t - φ (dyPt m k k.isLt.le)| < δ / 2 := hη_uc
        (by rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hkt.1)]
            exact ((sub_le_sub_right hkt.2 _).trans_eq (by simp [dyPt]; ring)).trans_lt hpow_le)
      have hd2 : |φ (dyPt m (k + 1) k.isLt) - φ (dyPt m k k.isLt.le)| < δ / 2 := hη_uc
        (by rw [Subtype.dist_eq, Real.dist_eq,
              show (dyPt m (k + 1) k.isLt : ℝ) - dyPt m k k.isLt.le = (2 ^ m : ℝ)⁻¹ by
                simp [dyPt]; ring,
              abs_of_pos (by positivity)]; exact hpow_le)
      rw [dist_comm]; exact hdist.trans_lt (by linarith)
  · refine le_of_forall_lt fun α hα ↦ ?_
    obtain ⟨β, hαβ, hβφ⟩ := exists_between hα
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
      (isGoodRateFunction_fwPathRate_zero.lowerSemicontinuous.isOpen_preimage β) φ hβφ
    refine lt_of_lt_of_le hαβ (le_trans ?_ (le_iSup₂ δ hδ))
    exact Filter.le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun m ↦
      le_iInf₂ fun y hy ↦ (hball hy).le.trans (fwPathRate_zero_le_dyadicRate m y))

private lemma hasLDP_speed_const_mul {ι X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {l : Filter ι} {ε : ι → ℝ≥0} (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {μ : ι → Measure X} {I : X → ℝ≥0∞} {c : ℝ≥0} (hc : 0 < c)
    (h : HasLDP l (fun i ↦ c * ε i) μ I) :
    HasLDP l ε μ (fun x ↦ (c : ℝ≥0∞)⁻¹ * I x) := by
  have hcr : (0 : ℝ) < c := hc; have hcir : (0 : ℝ) < (c : ℝ)⁻¹ := inv_pos.mpr hcr
  have hci : (c : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (ENNReal.coe_ne_zero.mpr hc.ne')
  have hcoi : (c : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top
  have hcie : (0 : EReal) < ((c : ℝ) : EReal)⁻¹ := by
    rw [← EReal.coe_inv]; exact EReal.coe_pos.mpr hcir
  have hce : (0 : EReal) < ((c : ℝ) : EReal) := EReal.coe_pos.mpr hcr
  let e : EReal ≃o EReal :=
    { toFun := fun x ↦ ((c : ℝ) : EReal)⁻¹ * x
      invFun := fun y ↦ ((c : ℝ) : EReal) * y
      left_inv := EReal.rec (by simp [EReal.mul_bot_of_pos hcie, EReal.mul_bot_of_pos hce])
        (fun a ↦ by dsimp only; rw [← EReal.coe_inv, ← EReal.coe_mul, ← EReal.coe_mul,
          mul_inv_cancel_left₀ hcr.ne'])
        (by simp [EReal.mul_top_of_pos hcie, EReal.mul_top_of_pos hce])
      right_inv := EReal.rec (by simp [EReal.mul_bot_of_pos hce, EReal.mul_bot_of_pos hcie])
        (fun a ↦ by dsimp only; rw [← EReal.coe_inv, ← EReal.coe_mul, ← EReal.coe_mul,
          inv_mul_cancel_left₀ hcr.ne'])
        (by simp [EReal.mul_top_of_pos hce, EReal.mul_top_of_pos hcie])
      map_rel_iff' := fun {x y} ↦ EReal.coe_mul_le_coe_mul_iff hcir x y }
  rw [hasLDP_iff_sInf_image] at h ⊢; obtain ⟨hlsc, hopen, hclosed⟩ := h
  have hInf (S : Set X) :
      sInf ((fun x ↦ (c : ℝ≥0∞)⁻¹ * I x) '' S) = (c : ℝ≥0∞)⁻¹ * sInf (I '' S) := by
    rw [sInf_image', sInf_image']
    by_cases hS : S.Nonempty
    · have : Nonempty S := hS.to_subtype; exact (ENNReal.mul_iInf (fun htop ↦ absurd htop hci)).symm
    · rw [Set.not_nonempty_iff_eq_empty.mp hS]; simp [ENNReal.mul_top hcoi]
  have he_neg (a : ℝ≥0∞) :
      -(((c : ℝ≥0∞)⁻¹ * a : ℝ≥0∞) : EReal) = ((c : ℝ) : EReal)⁻¹ * -(a : EReal) := by
    refine ENNReal.recTopCoe (by simp [EReal.mul_bot_of_pos hcie, ENNReal.mul_top hcoi])
      (fun a₀ ↦ ?_) a
    have hmn : (c : ℝ≥0∞)⁻¹ * (a₀ : ℝ≥0∞) ≠ ⊤ := ENNReal.mul_ne_top hci ENNReal.coe_ne_top
    rw [← EReal.coe_ennreal_toReal hmn, ← EReal.coe_ennreal_toReal ENNReal.coe_ne_top,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.coe_toReal, ← EReal.coe_neg, ← EReal.coe_neg,
      ← EReal.coe_inv, ← EReal.coe_mul]
    congr 1; ring
  have hfun (S : Set X) : (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i S)) =ᶠ[l]
      fun i ↦ e ((((c * ε i : ℝ≥0) : ℝ) : EReal) * ENNReal.log (μ i S)) := by
    filter_upwards [hε_pos] with i hiε
    change ((ε i : ℝ) : EReal) * ENNReal.log (μ i S) =
      ((c : ℝ) : EReal)⁻¹ * ((((c * ε i : ℝ≥0) : ℝ) : EReal) * ENNReal.log (μ i S))
    have hcε : (0 : ℝ) < (c : ℝ) * (ε i : ℝ) := mul_pos hcr (NNReal.coe_pos.mpr hiε)
    rw [NNReal.coe_mul]
    rcases eq_or_ne (μ i S) 0 with h0 | h0
    · rw [h0, ENNReal.log_zero, EReal.coe_mul_bot_of_pos (NNReal.coe_pos.mpr hiε),
        EReal.coe_mul_bot_of_pos hcε, EReal.mul_bot_of_pos hcie]
    · rcases eq_or_ne (μ i S) ⊤ with htop | htop
      · rw [htop, ENNReal.log_top, EReal.coe_mul_top_of_pos (NNReal.coe_pos.mpr hiε),
          EReal.coe_mul_top_of_pos hcε, EReal.mul_top_of_pos hcie]
      · rw [← ENNReal.ofReal_toReal htop, ENNReal.log_ofReal_of_pos (ENNReal.toReal_pos h0 htop),
          ← EReal.coe_inv, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul]
        congr 1; field_simp [hcr.ne']
  refine ⟨lowerSemicontinuous_iff_isClosed_preimage.mpr fun α ↦ by
      have hpre : (fun x ↦ (c : ℝ≥0∞)⁻¹ * I x) ⁻¹' Iic α = I ⁻¹' Iic ((c : ℝ≥0∞) * α) := by
        ext x; simp only [Set.mem_preimage, Set.mem_Iic]
        rw [ENNReal.mul_le_iff_le_inv hcoi hci, inv_inv]
      exact hpre ▸ hlsc.isClosed_preimage _,
    fun G hG ↦ by rw [hInf G, he_neg, Filter.liminf_congr (hfun G), ← OrderIso.liminf_apply e]
                  exact e.monotone (hopen G hG),
    fun F hF ↦ by rw [hInf F, he_neg, Filter.limsup_congr (hfun F), ← OrderIso.limsup_apply e]
                  exact e.monotone (hclosed F hF)⟩

/-- **Schilder's Theorem** for continuous Brownian motion: for `B : ℝ≥0 → Ω → ℝ` satisfying
`IsBrownianReal B P` on `(Ω, P)`, and speed `ε → 0⁺` along `l`, the rescaled continuous paths
`ω ↦ √(ε i) • brownianUnitPath B P hB ω` in `C(unitInterval, ℝ)` satisfy `HasLDP` with good
rate function `fwPathRate 0 0`. -/
theorem hasLDP_schilder_brownian {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0))
    (hε_pos : ∀ᶠ i in l, 0 < ε i) :
    HasLDP l ε (fun i ↦ P.map (fun ω ↦ Real.sqrt (ε i : ℝ) • brownianUnitPath B P hB ω))
      (fwPathRate 0 0) := by
  let W := brownianUnitPath B P hB
  let Y : ∀ _ : ι, Ω → C(unitInterval, ℝ) := fun i ω ↦ Real.sqrt (ε i : ℝ) • W ω
  let Z : ℕ → ∀ _ : ι, Ω → C(unitInterval, ℝ) := fun m i ω ↦
    dyadicInterp m (fun k : Fin (2 ^ m) ↦ Real.sqrt (ε i : ℝ) *
      (W ω (dyPt m (k + 1) k.isLt) - W ω (dyPt m k k.isLt.le)))
  let I : ℕ → C(unitInterval, ℝ) → ℝ≥0∞ := fun m ↦ LDPTransfer.contractionRate (dyadicInterp m)
      (fun x : Fin (2 ^ m) → ℝ ↦ ENNReal.ofReal (((2 ^ m : ℝ) / 2) * ∑ j : Fin (2 ^ m), (x j) ^ 2))
  have hW_meas := measurable_brownianUnitPath hB
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦
    ((continuous_const_smul (Real.sqrt (ε i : ℝ))).measurable).comp hW_meas
  have hZ_meas : ∀ m i, Measurable (Z m i) := fun m i ↦ (continuous_dyadicInterp m).measurable.comp
    (measurable_pi_iff.mpr fun k ↦ Measurable.const_mul
      (((ContinuousMap.measurable_eval _).comp hW_meas).sub
        ((ContinuousMap.measurable_eval _).comp hW_meas)) _)
  have hW_ae := brownianUnitPath_ae_eq hB
  have hLDP_m (m : ℕ) : HasLDP l ε (fun i ↦ P.map (Z m i)) (I m) := by
    let c : ℝ≥0 := ⟨(2 ^ m : ℝ)⁻¹, by positivity⟩
    have hc : 0 < c := by change (0 : ℝ) < (2 ^ m : ℝ)⁻¹; positivity
    obtain ⟨hpi_ldp, hpi_good, _⟩ := hasLDP_pi_gaussianReal_zero (2 ^ m)
      (by simpa using tendsto_const_nhds.mul hε) (hε_pos.mono fun _ hi ↦ mul_pos hc hi)
    have hpi_scaled := hasLDP_speed_const_mul hε_pos hc hpi_ldp
    have hrate_eq : (fun x : Fin (2 ^ m) → ℝ ↦
        (c : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((1 / 2 : ℝ) * ∑ j : Fin (2 ^ m), (x j) ^ 2)) =
        fun x : Fin (2 ^ m) → ℝ ↦
          ENNReal.ofReal (((2 ^ m : ℝ) / 2) * ∑ j : Fin (2 ^ m), (x j) ^ 2) := funext fun x ↦ by
      have hc_inv : (c : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2 ^ m : ℝ) := by
        rw [← ENNReal.coe_inv hc.ne', ENNReal.coe_nnreal_eq, NNReal.coe_inv]
        change ENNReal.ofReal (((2 ^ m : ℝ)⁻¹)⁻¹) = _; rw [inv_inv]
      rw [hc_inv, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    have hgood_scaled : IsGoodRateFunction (fun x : Fin (2 ^ m) → ℝ ↦
        ENNReal.ofReal (((2 ^ m : ℝ) / 2) * ∑ j : Fin (2 ^ m), (x j) ^ 2)) :=
      hrate_eq ▸ ⟨hpi_scaled.lowerSemicontinuous, fun α hα ↦ by
        have hsub : {x : Fin (2 ^ m) → ℝ |
              (c : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((1 / 2 : ℝ) * ∑ j, (x j) ^ 2) ≤ α} =
            {x : Fin (2 ^ m) → ℝ |
              ENNReal.ofReal ((1 / 2 : ℝ) * ∑ j, (x j) ^ 2) ≤ (c : ℝ≥0∞) * α} := by
          ext x; simp only [mem_ofPred_eq]
          exact (ENNReal.mul_le_iff_le_inv (ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top)
            (ENNReal.inv_ne_top.mpr (ENNReal.coe_ne_zero.mpr hc.ne'))).trans (by rw [inv_inv])
        rw [hsub]; exact hpi_good.isCompact_sublevel _ (ENNReal.mul_ne_top ENNReal.coe_ne_top hα)⟩
    have hcontr := LDPTransfer.ldp_pushforward_contraction (hrate_eq ▸ hpi_scaled) hgood_scaled
      (continuous_dyadicInterp m)
    have hmap_eq (i : ι) :
        (Measure.pi fun _ : Fin (2 ^ m) ↦ gaussianReal 0 (c * ε i)).map (dyadicInterp m) =
          P.map (Z m i) := by
      let t_node : ℕ → ℝ≥0 := fun k ↦ ⟨(k : ℝ) * (2 ^ m : ℝ)⁻¹, by positivity⟩
      have hindep : iIndepFun (fun k : Fin (2 ^ m) ↦
          fun ω ↦ Real.sqrt (ε i : ℝ) * (B (t_node (k + 1)) ω - B (t_node k) ω)) P :=
        ((hB.toIsPreBrownianReal.hasIndepIncrements.nat fun a b hab ↦
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) (by positivity)).precomp
            Fin.val_injective).comp (fun _ x ↦ Real.sqrt (ε i : ℝ) * x) fun _ ↦
              measurable_const_mul _
      have hlaw (k : Fin (2 ^ m)) : HasLaw
          (fun ω ↦ Real.sqrt (ε i : ℝ) * (B (t_node (k + 1)) ω - B (t_node k) ω))
          (gaussianReal 0 (c * ε i)) P := by
        refine (HasLaw.comp ⟨(measurable_const_mul _).aemeasurable, ?_⟩
          (hB.toIsPreBrownianReal.hasLaw_sub (t_node (k + 1)) (t_node k)))
        rw [gaussianReal_map_const_mul, mul_zero]; refine congrArg (gaussianReal 0) (NNReal.eq ?_)
        rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_mk, Real.sq_sqrt (NNReal.coe_nonneg _),
          coe_nndist, Real.dist_eq]
        change (ε i : ℝ) * |(((k : ℕ) + 1 : ℕ) : ℝ) * (2 ^ m : ℝ)⁻¹ - (k : ℝ) * (2 ^ m : ℝ)⁻¹| =
          (2 ^ m : ℝ)⁻¹ * (ε i : ℝ)
        rw [show (((k : ℕ) + 1 : ℕ) : ℝ) * (2 ^ m : ℝ)⁻¹ - (k : ℝ) * (2 ^ m : ℝ)⁻¹ =
            (2 ^ m : ℝ)⁻¹ by push_cast; ring, abs_of_pos (by positivity), mul_comm]
      let g' : Ω → Fin (2 ^ m) → ℝ := fun ω k ↦ Real.sqrt (ε i : ℝ) *
        (W ω (dyPt m (k + 1) k.isLt) - W ω (dyPt m k k.isLt.le))
      have hae_eq : g' =ᵐ[P] fun ω k ↦
          Real.sqrt (ε i : ℝ) * (B (t_node (k + 1)) ω - B (t_node k) ω) :=
        hW_ae.mono fun ω hω ↦ funext fun k ↦ by dsimp only [g']; rw [hω _, hω _]; rfl
      have hg'_meas : Measurable g' := measurable_pi_iff.mpr fun k ↦ Measurable.const_mul
        (((ContinuousMap.measurable_eval _).comp hW_meas).sub
          ((ContinuousMap.measurable_eval _).comp hW_meas)) _
      have hpi_eq := (Measure.map_congr hae_eq).trans (hindep.hasLaw_pi hlaw).map_eq
      rw [← hpi_eq, Measure.map_map (continuous_dyadicInterp m).measurable hg'_meas]; rfl
    simpa only [hmap_eq] using hcontr
  have hgood : IsExpGoodApprox l ε (fun _ ↦ P) Y Z := by
    rw [isExpGoodApprox_def]; intro δ hδ
    have hsup_bound (m : ℕ) : limsup (fun i ↦ ((ε i : ℝ) : EReal) *
        ENNReal.log (P {ω | δ < dist (Y i ω) (Z m i ω)})) l ≤
        ((-(δ ^ 2 * (2 ^ m : ℝ) / 8) : ℝ) : EReal) := by
      let r : ℝ := -(δ ^ 2 * (2 ^ m : ℝ) / 8)
      have h_event (i : ι) (hiε : 0 < ε i) : P {ω | δ < dist (Y i ω) (Z m i ω)} ≤
          ((2 ^ m : ℕ) : ℝ≥0∞) * ENNReal.ofReal (4 * Real.exp (r / (ε i : ℝ))) := by
        let h_step : ℝ≥0 := ⟨(2 ^ m : ℝ)⁻¹, by positivity⟩
        have hh_pos : 0 < h_step := by change (0 : ℝ) < (2 ^ m : ℝ)⁻¹; positivity
        let t_base : Fin (2 ^ m) → ℝ≥0 := fun k ↦ ⟨(k : ℝ) * (2 ^ m : ℝ)⁻¹, by positivity⟩
        let A : Fin (2 ^ m) → Set Ω := fun k ↦
          {ω | ∃ s : ℝ≥0, s ≤ h_step ∧ δ / (2 * Real.sqrt (ε i : ℝ)) <
            |B (t_base k + s) ω - B (t_base k) ω|}
        let N : Set Ω := {ω | ¬ ∀ t : unitInterval, W ω t = B ⟨t.1, t.2.1⟩ ω} ∪ {ω | B 0 ω ≠ 0}
        have hN_zero : P N = 0 := le_antisymm ((measure_union_le _ _).trans
          (by rw [ae_iff.mp hW_ae, ae_iff.mp hB.eval_zero_ae_eq_zero, zero_add])) bot_le
        have hsub : {ω | δ < dist (Y i ω) (Z m i ω)} ⊆ (⋃ k : Fin (2 ^ m), A k) ∪ N := by
          intro ω hω
          by_cases hωW : (∀ t : unitInterval, W ω t = B ⟨t.1, t.2.1⟩ ω) ∧ B 0 ω = 0
          · rcases hωW with ⟨hωW, hB0⟩; left
            rw [mem_ofPred_eq, ← not_le, ContinuousMap.dist_le hδ.le] at hω; push Not at hω
            obtain ⟨t, ht⟩ := hω; obtain ⟨k, hkt⟩ := exists_dyadic_cell t
            refine Set.mem_iUnion.mpr ⟨k, ?_⟩
            let s : ℝ≥0 := ⟨(t : ℝ) - (k : ℝ) * (2 ^ m : ℝ)⁻¹, sub_nonneg.mpr hkt.1⟩
            have hs_eq : t_base k + s = ⟨(t : ℝ), t.2.1⟩ := NNReal.eq (by
              change (k : ℝ) * (2 ^ m : ℝ)⁻¹ + ((t : ℝ) - (k : ℝ) * (2 ^ m : ℝ)⁻¹) = t; ring)
            have hstep_eq : t_base k + h_step =
                (⟨(((k : ℕ) + 1 : ℕ) : ℝ) * (2 ^ m : ℝ)⁻¹, by positivity⟩ : ℝ≥0) :=
              NNReal.eq (by simp [h_step, t_base, add_mul]; rfl)
            have hdist := dyadicInterp_cell_dist_le (W ω) (by rw [hωW 0]; exact hB0)
              (Real.sqrt (ε i : ℝ)) t k hkt
            change dist (Y i ω t) (Z m i ω t) ≤ _ at hdist
            rw [abs_of_nonneg (Real.sqrt_nonneg _), hωW t, hωW (dyPt m k k.isLt.le),
              hωW (dyPt m (k + 1) k.isLt)] at hdist
            have hdiv_lt : δ / Real.sqrt (ε i : ℝ) <
                |B ⟨(t : ℝ), t.2.1⟩ ω - B (t_base k) ω| +
                  |B ⟨(((k : ℕ) + 1 : ℕ) : ℝ) * (2 ^ m : ℝ)⁻¹, by positivity⟩ ω -
                    B (t_base k) ω| :=
              (div_lt_iff₀' (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hiε))).mpr (ht.trans_le hdist)
            by_cases hA1 : δ / (2 * Real.sqrt (ε i : ℝ)) < |B (t_base k + s) ω - B (t_base k) ω|
            · exact ⟨s, (sub_le_sub_right hkt.2 _).trans_eq
                (by simp only [dyPt, h_step]; push_cast; ring), hA1⟩
            · refine ⟨h_step, le_rfl, ?_⟩
              rw [hstep_eq]; rw [hs_eq] at hA1; have hA1' := not_lt.mp hA1
              have hhalf : δ / Real.sqrt (ε i : ℝ) =
                  δ / (2 * Real.sqrt (ε i : ℝ)) + δ / (2 * Real.sqrt (ε i : ℝ)) := by ring
              linarith
          · exact Or.inr (not_and_or.mp hωW)
        have hAk_le (k : Fin (2 ^ m)) : P (A k) ≤
          ENNReal.ofReal (4 * Real.exp (r / (ε i : ℝ))) := by
          have hex := (hB.shift (t_base k)).probReal_exit_Icc_le_four_mul_exp
            (a := δ / (2 * Real.sqrt (ε i : ℝ)))
            (div_pos hδ (mul_pos two_pos (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hiε)))) hh_pos
          rw [← ofReal_measureReal]; refine ENNReal.ofReal_le_ofReal (hex.trans_eq (by
            congr 2
            change -(δ / (2 * Real.sqrt (ε i : ℝ))) ^ 2 / (2 * (2 ^ m : ℝ)⁻¹) = r / (ε i : ℝ)
            rw [div_pow, mul_pow, Real.sq_sqrt (NNReal.coe_pos.mpr hiε).le]
            dsimp only [r]; field_simp; ring))
        refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
        rw [hN_zero, add_zero]
        exact (measure_iUnion_le A).trans (by
          rw [tsum_fintype]; exact (Finset.sum_le_sum fun k _ ↦ hAk_le k).trans_eq
            (by simp [Finset.sum_const, nsmul_eq_mul]))
      have hlog_bd : limsup (fun i ↦ ((ε i : ℝ) : EReal) *
            ENNReal.log (P {ω | δ < dist (Y i ω) (Z m i ω)})) l ≤
          limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal
            (((2 ^ m : ℕ) : ℝ) * 4 * Real.exp (r / (ε i : ℝ))))) l := by
        refine limsup_le_limsup (hε_pos.mono fun i hiε ↦ ?_)
        have heq_rhs : ((2 ^ m : ℕ) : ℝ≥0∞) * ENNReal.ofReal (4 * Real.exp (r / (ε i : ℝ))) =
            ENNReal.ofReal (((2 ^ m : ℕ) : ℝ) * 4 * Real.exp (r / (ε i : ℝ))) := by
          rw [← ENNReal.ofReal_natCast (2 ^ m), ← ENNReal.ofReal_mul (by positivity), mul_assoc]
        exact (EReal.coe_mul_le_coe_mul_iff (NNReal.coe_pos.mpr hiε) _ _).mpr
          (ENNReal.log_monotone ((h_event i hiε).trans_eq heq_rhs))
      have heq_f : (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal
            (((2 ^ m : ℕ) : ℝ) * 4 * Real.exp (r / (ε i : ℝ))))) =ᶠ[l]
          fun i ↦ ((((ε i : ℝ) * Real.log (((2 ^ m : ℕ) : ℝ) * 4) + r) : ℝ) : EReal) := by
        filter_upwards [hε_pos] with i hiε
        have hi_pos : (0 : ℝ) < ε i := NNReal.coe_pos.mpr hiε
        rw [ENNReal.log_ofReal_of_pos (by positivity), ← EReal.coe_mul,
          Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
        congr 1; field_simp [hi_pos.ne']
      refine hlog_bd.trans_eq (Filter.limsup_congr heq_f ▸ ?_)
      exact (((EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto).comp
        (by simpa using (((NNReal.continuous_coe.tendsto 0).comp hε).mul
          tendsto_const_nhds).add tendsto_const_nhds :
          Tendsto (fun i ↦ (ε i : ℝ) * Real.log (((2 ^ m : ℕ) : ℝ) * 4) + r) l (𝓝 r))).limsup_eq
    rw [tendsto_order]
    refine ⟨fun _ ha ↦ absurd ha not_lt_bot,
      fun b hb ↦ EReal.rec (fun hlt ↦ absurd hlt (lt_irrefl _))
      (fun b₀ _ ↦ ?_) (fun _ ↦ Eventually.of_forall fun m ↦ (hsup_bound m).trans_lt
        (EReal.coe_lt_top _)) b hb⟩
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ((-8 * b₀) / δ ^ 2) (by norm_num : (1 : ℝ) < 2)
    rw [div_lt_iff₀ (sq_pos_of_pos hδ)] at hm
    exact Filter.eventually_atTop.mpr ⟨m, fun k hk ↦ (hsup_bound k).trans_lt
      (EReal.coe_lt_coe_iff.mpr (by have : (2 ^ m : ℝ) ≤ 2 ^ k := pow_le_pow_right₀ one_le_two hk
                                    nlinarith [sq_nonneg δ]))⟩
  have hres := hasLDP_of_isExpGoodApprox_of_isGoodRateFunction hε hε_pos hY_meas hZ_meas hgood
    hLDP_m (expGoodApproxRate_dyadic_eq_fwPathRate_zero ▸ isGoodRateFunction_fwPathRate_zero)
    fun F _ ↦ expGoodApproxRate_dyadic_eq_fwPathRate_zero.symm ▸
      le_limsup_of_frequently_le (Eventually.frequently (Eventually.of_forall fun m ↦
        iInf₂_mono fun φ _ ↦ fwPathRate_zero_le_dyadicRate m φ))
  rwa [expGoodApproxRate_dyadic_eq_fwPathRate_zero] at hres

/-- **Freidlin–Wentzell Small-Noise LDP for Additive-Noise Diffusions**: for any globally
Lipschitz drift `b : ℝ → ℝ`, initial point `x₀ : ℝ`, and Brownian motion `B` satisfying
`IsBrownianReal B P`, the continuous diffusion paths `fwFlowMap b x₀ (√(ε i) • B)` satisfy
`HasLDP` on `C(unitInterval, ℝ)` with good rate function `fwPathRate b x₀`. -/
theorem hasLDP_freidlinWentzell_additive {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {b : ℝ → ℝ} {K : ℝ≥0} (hb : LipschitzWith K b) (x₀ : ℝ)
    {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0))
    (hε_pos : ∀ᶠ i in l, 0 < ε i) :
    HasLDP l ε (fun i ↦ P.map (fun ω ↦
        fwFlowMap b x₀ (Real.sqrt (ε i : ℝ) • brownianUnitPath B P hB ω)))
      (fwPathRate b x₀) := by
  have hpush := LDPTransfer.ldp_pushforward_contraction (hasLDP_schilder_brownian hB hε hε_pos)
    isGoodRateFunction_fwPathRate_zero (continuous_fwFlowMap hb x₀)
  have hmap : (fun i ↦ (P.map (fun ω ↦ Real.sqrt (ε i : ℝ) • brownianUnitPath B P hB ω)).map
        (fwFlowMap b x₀)) =
      fun i ↦ P.map (fun ω ↦ fwFlowMap b x₀ (Real.sqrt (ε i : ℝ) • brownianUnitPath B P hB ω)) :=
    funext fun i ↦ Measure.map_map (continuous_fwFlowMap hb x₀).measurable
      (((continuous_const_smul (Real.sqrt (ε i : ℝ))).measurable).comp
        (measurable_brownianUnitPath hB))
  rwa [hmap, contractionRate_fwFlowMap_eq_fwPathRate hb x₀] at hpush

end FreidlinWentzellAction

end ProbabilityTheory
