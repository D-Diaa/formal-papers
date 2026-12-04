/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Moments, Local Lipschitz Moduli, and Solutions of the Non-Local Continuity Equation

Textbook foundations for $p$-Wasserstein moments, local Lipschitz functionals on
$\mathcal{P}_p(E)$, and distributional and Kantorovich solutions of the non-local continuity
equation $\partial_t m_t + \mathrm{div}(f(x, m_t) m_t) = 0$:

1. **Moments, Pushforwards, and Local Lipschitz Moduli on $\mathcal{P}_p(E)$**:
   - The $p$-th moment root $\varsigma_p(\mu) = (\int \|x\|^p \, d\mu)^{1/p}$ on
     `TauCeti.WassersteinSpace (ENNReal.ofReal p) E` (`momentRoot`) and its identification with
     `dist μ (diracWasserstein p 0)` (`momentRoot_eq_dist_dirac_zero`).
   - Moment growth under perturbation pushforwards $(\mathrm{Id} + \Phi)_\# m$
     (`momentRoot_mapAddWasserstein_le`) and Wasserstein perturbation bound
     (`dist_mapAddWasserstein_self_le`).
   - Locally Lipschitz functionals on $\mathcal{P}_p(E)$ (`IsLocallyLipschitzOnWasserstein`) and
     construction of a canonical monotone, non-negative, right-continuous Lipschitz modulus
     $K_\alpha$ (`localLipModulus`, `continuousWithinAt_Ioi_localLipModulus`).
2. **Non-Local Vector Fields and Solution Concepts**:
   - Global Lipschitz continuity of the non-local vector field $f : E \times \mathcal{P}_p(E) \to E$
     (`IsLipschitzVectorField`) and its sublinear growth bound
     (`IsLipschitzVectorField.exists_sublinear_bound`).
   - Distributional solutions (`IsNLCESolution`), Kantorovich path-law solutions
     (`IsKantorovichNLCESolution`), and the implication
     `IsKantorovichNLCESolution.toIsNLCESolution` (`Proposition 8.2.1` of Ambrosio–Gigli–Savaré).

## Main declarations

* `NonlocalContinuity.diracWasserstein`, `NonlocalContinuity.momentRoot`,
  `NonlocalContinuity.momentRoot_eq_dist_dirac_zero`,
  `NonlocalContinuity.momentRoot_mapAddWasserstein_le`,
  `NonlocalContinuity.dist_mapAddWasserstein_self_le`.
* `NonlocalContinuity.IsLocallyLipschitzOnWasserstein`, `NonlocalContinuity.localLipModulus`,
  `NonlocalContinuity.continuousWithinAt_Ioi_localLipModulus`,
  `NonlocalContinuity.IsLocallyLipschitzOnWasserstein.continuous`,
  `NonlocalContinuity.isLocallyLipschitzOnWasserstein_momentRoot`.
* `NonlocalContinuity.IsLipschitzVectorField`,
  `NonlocalContinuity.IsLipschitzVectorField.exists_sublinear_bound`,
  `NonlocalContinuity.IsNLCESolution`, `NonlocalContinuity.IsKantorovichNLCESolution`,
  `NonlocalContinuity.IsKantorovichNLCESolution.toIsNLCESolution`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace NonlocalContinuity

section Moments

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- The Dirac measure at `x : E` viewed as an element of
`TauCeti.WassersteinSpace (ENNReal.ofReal p) E`. -/
def diracWasserstein [OpensMeasurableSpace E] (p : ℝ) (x : E) :
    TauCeti.WassersteinSpace (ENNReal.ofReal p) E :=
  TauCeti.WassersteinSpace.mk ⟨Measure.dirac x, inferInstance⟩
    (TauCeti.hasFiniteMoment_dirac (ENNReal.ofReal p) x)

/-- Underlying measure of `diracWasserstein p x`. -/
@[simp]
theorem coe_diracWasserstein [OpensMeasurableSpace E] (p : ℝ) (x : E) :
    ((diracWasserstein p x : ProbabilityMeasure E) : Measure E) = Measure.dirac x :=
  congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)

/-- The $p$-th moment root $\varsigma_p(\mu) = (\int_E \|x\|^p \, d\mu(x))^{1/p}$ on
$\mathcal{P}_p(E)$ (`1 < p`). -/
def momentRoot (p : ℝ) (μ : TauCeti.WassersteinSpace (ENNReal.ofReal p) E) : ℝ :=
  (∫ x, ‖x‖ ^ p ∂((μ : ProbabilityMeasure E) : Measure E)) ^ (1 / p)

/-- Definitional unfolding of `momentRoot`. -/
theorem momentRoot_def (p : ℝ) (μ : TauCeti.WassersteinSpace (ENNReal.ofReal p) E) :
    momentRoot p μ =
      (∫ x, ‖x‖ ^ p ∂((μ : ProbabilityMeasure E) : Measure E)) ^ (1 / p) := by
  unfold momentRoot
  rfl

/-- `momentRoot p μ` is non-negative. -/
theorem momentRoot_nonneg (p : ℝ) (μ : TauCeti.WassersteinSpace (ENNReal.ofReal p) E) :
    0 ≤ momentRoot p μ := by
  rw [momentRoot_def]
  exact Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) (1 / p)

/-- `momentRoot p μ` equals the real value of `eLpNorm id (ENNReal.ofReal p) μ`. -/
theorem momentRoot_eq_eLpNorm_id [BorelSpace E] [SecondCountableTopology E] {p : ℝ} (hp : 1 < p)
    (μ : TauCeti.WassersteinSpace (ENNReal.ofReal p) E) :
    momentRoot p μ =
      (eLpNorm (id : E → E) (ENNReal.ofReal p)
        ((μ : ProbabilityMeasure E) : Measure E)).toReal := by
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp
  have hpne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hptop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hmem : MemLp (id : E → E) (ENNReal.ofReal p) ((μ : ProbabilityMeasure E) : Measure E) :=
    μ.hasFiniteMoment.memLp_id
  have hint : 0 ≤ (∫ x, ‖x‖ ^ p ∂((μ : ProbabilityMeasure E) : Measure E)) ^ (1 / p) :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
  rw [momentRoot_def, hmem.eLpNorm_eq_integral_rpow_norm hpne hptop,
    ENNReal.toReal_ofReal (by simpa [ENNReal.toReal_ofReal hp0.le] using hint)]
  simp [ENNReal.toReal_ofReal hp0.le]

/-- Identification of the $p$-th moment root with the Wasserstein distance to the Dirac mass at
zero: $\varsigma_p(\mu) = W_p(\mu, \delta_0)$ for all $\mu \in \mathcal{P}_p(E)$. -/
theorem momentRoot_eq_dist_dirac_zero [StandardBorelSpace E] [BorelSpace E]
    [SecondCountableTopology E] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (μ : TauCeti.WassersteinSpace (ENNReal.ofReal p) E) :
    momentRoot p μ = dist μ (diracWasserstein p (0 : E)) := by
  rw [momentRoot_eq_eLpNorm_id hp, TauCeti.WassersteinSpace.dist_def,
    coe_diracWasserstein, TauCeti.wassersteinEDist_dirac_right continuous_edist.measurable]
  congr 1
  refine eLpNorm_congr_eNorm_ae (by fun_prop) (by fun_prop) (ae_of_all _ fun x : E ↦ ?_)
  simp [edist_dist, dist_eq_norm, ofReal_norm]

/-- At $p = 2$, `momentRoot 2 μ ^ 2` equals the second moment $\int_E \|x\|^2 \, d\mu(x)$. -/
theorem momentRoot_two_sq (μ : TauCeti.WassersteinSpace (ENNReal.ofReal 2) E) :
    momentRoot 2 μ ^ 2 = ∫ x, ‖x‖ ^ (2 : ℕ) ∂((μ : ProbabilityMeasure E) : Measure E) := by
  rw [momentRoot_def]
  have hint : 0 ≤ ∫ x, ‖x‖ ^ (2 : ℝ) ∂((μ : ProbabilityMeasure E) : Measure E) :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) 2
  rw [← Real.rpow_natCast, ← Real.rpow_mul hint]
  norm_num

/-- Pushforward of `m ∈ P_p(E)` along `x ↦ x + Φ x` for `Φ ∈ L^p(m; E)`. -/
def mapAddWasserstein [BorelSpace E] [SecondCountableTopology E] {p : ℝ}
    (m : TauCeti.WassersteinSpace (ENNReal.ofReal p) E) {Φ : E → E}
    (hΦ : MemLp Φ (ENNReal.ofReal p) ((m : ProbabilityMeasure E) : Measure E)) :
    TauCeti.WassersteinSpace (ENNReal.ofReal p) E :=
  let μ₀ := ((m : ProbabilityMeasure E) : Measure E)
  have hsum : MemLp (fun x ↦ x + Φ x) (ENNReal.ofReal p) μ₀ :=
    m.hasFiniteMoment.memLp_id.add hΦ
  TauCeti.WassersteinSpace.mk
    ⟨μ₀.map (fun x ↦ x + Φ x),
      ⟨by rw [Measure.map_apply_of_aemeasurable hsum.aemeasurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩⟩
    (TauCeti.hasFiniteMoment_def.2 ⟨(0 : E), by
      have hid_mem : MemLp (id : E → E) (ENNReal.ofReal p) (μ₀.map fun x ↦ x + Φ x) := by
        rw [memLp_map_measure_iff aestronglyMeasurable_id hsum.aemeasurable]
        exact hsum
      have h1 :
          eLpNorm (fun y : E ↦ edist (0 : E) y) (ENNReal.ofReal p) (μ₀.map fun x ↦ x + Φ x) =
            eLpNorm (id : E → E) (ENNReal.ofReal p) (μ₀.map fun x ↦ x + Φ x) :=
        eLpNorm_congr_eNorm_ae (by fun_prop) aestronglyMeasurable_id
          (ae_of_all _ fun y ↦ by simp [edist_dist, dist_eq_norm, ofReal_norm])
      have hlt : eLpNorm (fun y : E ↦ edist (0 : E) y) (ENNReal.ofReal p)
          (μ₀.map fun x ↦ x + Φ x) < ∞ := by
        rw [h1]
        exact hid_mem.eLpNorm_lt_top
      exact hlt⟩)

/-- Underlying measure of `mapAddWasserstein m hΦ`. -/
@[simp]
theorem coe_mapAddWasserstein [BorelSpace E] [SecondCountableTopology E] {p : ℝ}
    (m : TauCeti.WassersteinSpace (ENNReal.ofReal p) E) {Φ : E → E}
    (hΦ : MemLp Φ (ENNReal.ofReal p) ((m : ProbabilityMeasure E) : Measure E)) :
    ((mapAddWasserstein m hΦ : ProbabilityMeasure E) : Measure E) =
      ((m : ProbabilityMeasure E) : Measure E).map (fun x ↦ x + Φ x) := by
  unfold mapAddWasserstein
  exact congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)

/-- Moment bound for perturbation pushforwards: for $m \in \mathcal{P}_p(E)$ and
$\Phi \in L^p(E, m; E)$, $\varsigma_p((\mathrm{Id} + \Phi)_\# m) \leq \varsigma_p(m) +
\|\Phi\|_{L^p(m)}$. -/
theorem momentRoot_mapAddWasserstein_le [BorelSpace E] [SecondCountableTopology E]
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (m : TauCeti.WassersteinSpace (ENNReal.ofReal p) E) {Φ : E → E}
    (hΦ : MemLp Φ (ENNReal.ofReal p) ((m : ProbabilityMeasure E) : Measure E)) :
    momentRoot p (mapAddWasserstein m hΦ) ≤
      momentRoot p m +
        (eLpNorm Φ (ENNReal.ofReal p) ((m : ProbabilityMeasure E) : Measure E)).toReal := by
  let μ₀ := ((m : ProbabilityMeasure E) : Measure E)
  have hp1 : 1 ≤ ENNReal.ofReal p := Fact.out
  have hsum : MemLp (fun x ↦ x + Φ x) (ENNReal.ofReal p) μ₀ :=
    m.hasFiniteMoment.memLp_id.add hΦ
  rw [momentRoot_eq_eLpNorm_id hp, momentRoot_eq_eLpNorm_id hp, coe_mapAddWasserstein]
  have heq : eLpNorm (id : E → E) (ENNReal.ofReal p) (μ₀.map (fun x ↦ x + Φ x)) =
      eLpNorm (fun x ↦ x + Φ x) (ENNReal.ofReal p) μ₀ :=
    eLpNorm_map_measure aestronglyMeasurable_id hsum.aemeasurable
  rw [heq]
  have htri : eLpNorm (fun x ↦ x + Φ x) (ENNReal.ofReal p) μ₀ ≤
      eLpNorm (id : E → E) (ENNReal.ofReal p) μ₀ + eLpNorm Φ (ENNReal.ofReal p) μ₀ :=
    eLpNorm_add_le hp1
  have hne1 : eLpNorm (id : E → E) (ENNReal.ofReal p) μ₀ ≠ ∞ :=
    m.hasFiniteMoment.memLp_id.eLpNorm_ne_top
  have hne2 : eLpNorm Φ (ENNReal.ofReal p) μ₀ ≠ ∞ := hΦ.eLpNorm_ne_top
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hne1, hne2⟩) htri).trans_eq
    (ENNReal.toReal_add hne1 hne2)

/-- Wasserstein perturbation bound: $W_p((\mathrm{Id} + \Phi)_\# m, m) \leq \|\Phi\|_{L^p(m)}$. -/
theorem dist_mapAddWasserstein_self_le [StandardBorelSpace E] [BorelSpace E]
    [SecondCountableTopology E] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (m : TauCeti.WassersteinSpace (ENNReal.ofReal p) E) {Φ : E → E}
    (hΦ : MemLp Φ (ENNReal.ofReal p) ((m : ProbabilityMeasure E) : Measure E)) :
    dist (mapAddWasserstein m hΦ) m ≤
      (eLpNorm Φ (ENNReal.ofReal p) ((m : ProbabilityMeasure E) : Measure E)).toReal := by
  let μ₀ := ((m : ProbabilityMeasure E) : Measure E)
  let Φ' : E → E := hΦ.aestronglyMeasurable.mk Φ
  have hΦ'_meas : Measurable Φ' := hΦ.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hΦ_ae : Φ =ᵐ[μ₀] Φ' := hΦ.aestronglyMeasurable.ae_eq_mk
  have hsum : MemLp (fun x ↦ x + Φ x) (ENNReal.ofReal p) μ₀ :=
    m.hasFiniteMoment.memLp_id.add hΦ
  rw [TauCeti.WassersteinSpace.dist_def, coe_mapAddWasserstein]
  have hcoup : TauCeti.IsCoupling (TauCeti.graphPlan id μ₀) μ₀ μ₀ :=
    (TauCeti.isCoupling_graphPlan_iff aemeasurable_id).2 ⟨aemeasurable_id, Measure.map_id⟩
  have hw := TauCeti.wassersteinEDist_map_le_eLpNorm (p := ENNReal.ofReal p)
    hcoup hsum.aestronglyMeasurable (aestronglyMeasurable_id (μ := μ₀))
  rw [Measure.map_id] at hw
  have hcongr1 : eLpNorm (fun q : E × E ↦ edist (q.1 + Φ q.1) (id q.2)) (ENNReal.ofReal p)
      (TauCeti.graphPlan id μ₀) =
      eLpNorm (fun q : E × E ↦ edist (q.1 + Φ' q.1) (id q.2)) (ENNReal.ofReal p)
        (TauCeti.graphPlan id μ₀) := by
    refine eLpNorm_congr_ae ?_
    have hae_fst : ∀ᵐ q ∂(TauCeti.graphPlan id μ₀), Φ q.1 = Φ' q.1 :=
      hcoup.measurePreserving_fst.quasiMeasurePreserving.ae hΦ_ae
    exact hae_fst.mono fun q hq ↦ by simp [hq]
  have hcongr2 : eLpNorm (fun q : E × E ↦ edist (q.1 + Φ' q.1) (id q.2)) (ENNReal.ofReal p)
      (TauCeti.graphPlan id μ₀) =
      eLpNorm (Prod.fst + Φ' ∘ Prod.fst - Prod.snd) (ENNReal.ofReal p)
        (TauCeti.graphPlan id μ₀) :=
    eLpNorm_congr_eNorm_ae (by fun_prop)
      ((measurable_fst.add (hΦ'_meas.comp measurable_fst)).sub measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun q ↦ by simp [edist_dist, dist_eq_norm, ofReal_norm])
  have hcongr3 : eLpNorm (Prod.fst + Φ' ∘ Prod.fst - Prod.snd) (ENNReal.ofReal p)
      (TauCeti.graphPlan id μ₀) = eLpNorm Φ (ENNReal.ofReal p) μ₀ := by
    rw [TauCeti.graphPlan_def]
    have hpair_meas : Measurable (fun x : E ↦ (x, id x)) := measurable_id.prodMk measurable_id
    rw [eLpNorm_map_measure
      ((measurable_fst.add (hΦ'_meas.comp measurable_fst)).sub measurable_snd).aestronglyMeasurable
      hpair_meas.aemeasurable]
    refine eLpNorm_congr_ae (hΦ_ae.mono fun x hx ↦ ?_)
    simp [Function.comp_apply, hx]
  rw [hcongr1, hcongr2, hcongr3] at hw
  exact ENNReal.toReal_mono hΦ.eLpNorm_ne_top hw

end Moments

section LocalLipschitz

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [StandardBorelSpace E]
  [BorelSpace E] [SecondCountableTopology E]

/-- A functional $\phi : \mathcal{P}_p(E) \to \mathbb{R}$ is *locally Lipschitz continuous* if on
every moment ball $\{\mu : \varsigma_p(\mu) \leq \alpha\}$ ($\alpha > 0$) it is Lipschitz with some
constant $K > 0$. -/
@[expose] def IsLocallyLipschitzOnWasserstein (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (φ : TauCeti.WassersteinSpace (ENNReal.ofReal p) E → ℝ) : Prop :=
  ∀ α > 0, ∃ K > 0, ∀ m₁ m₂ : TauCeti.WassersteinSpace (ENNReal.ofReal p) E,
    momentRoot p m₁ ≤ α → momentRoot p m₂ ≤ α → |φ m₁ - φ m₂| ≤ K * dist m₁ m₂

/-- Characterization of `IsLocallyLipschitzOnWasserstein`. -/
theorem isLocallyLipschitzOnWasserstein_iff (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (φ : TauCeti.WassersteinSpace (ENNReal.ofReal p) E → ℝ) :
    IsLocallyLipschitzOnWasserstein p φ ↔
      ∀ α > 0, ∃ K > 0, ∀ m₁ m₂ : TauCeti.WassersteinSpace (ENNReal.ofReal p) E,
        momentRoot p m₁ ≤ α → momentRoot p m₂ ≤ α → |φ m₁ - φ m₂| ≤ K * dist m₁ m₂ :=
  Iff.rfl

/-- Infimum of Lipschitz constants of $\phi$ on the moment ball
$\{\mu \in \mathcal{P}_p(E) : \varsigma_p(\mu) \leq \beta\}$. -/
def rawLipConst (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (φ : TauCeti.WassersteinSpace (ENNReal.ofReal p) E → ℝ) (β : ℝ) : ℝ :=
  sInf {K : ℝ | 0 ≤ K ∧ ∀ m₁ m₂ : TauCeti.WassersteinSpace (ENNReal.ofReal p) E,
    momentRoot p m₁ ≤ β → momentRoot p m₂ ≤ β → |φ m₁ - φ m₂| ≤ K * dist m₁ m₂}

/-- Defining formula for `rawLipConst`. -/
theorem rawLipConst_def (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (φ : TauCeti.WassersteinSpace (ENNReal.ofReal p) E → ℝ) (β : ℝ) :
    rawLipConst p φ β =
      sInf {K : ℝ | 0 ≤ K ∧ ∀ m₁ m₂ : TauCeti.WassersteinSpace (ENNReal.ofReal p) E,
        momentRoot p m₁ ≤ β → momentRoot p m₂ ≤ β → |φ m₁ - φ m₂| ≤ K * dist m₁ m₂} := by
  unfold rawLipConst
  rfl

private lemma rawLipConst_nonneg {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (φ : TauCeti.WassersteinSpace (ENNReal.ofReal p) E → ℝ) (β : ℝ) :
    0 ≤ rawLipConst p φ β := by
  rw [rawLipConst_def]
  exact Real.sInf_nonneg fun _ hK ↦ hK.1

private lemma rawLipConst_spec {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {φ : TauCeti.WassersteinSpace (ENNReal.ofReal p) E → ℝ}
    (hφ : IsLocallyLipschitzOnWasserstein p φ) {β : ℝ} (hβ : 0 < β)
    {m₁ m₂ : TauCeti.WassersteinSpace (ENNReal.ofReal p) E}
    (hm₁ : momentRoot p m₁ ≤ β) (hm₂ : momentRoot p m₂ ≤ β) :
    |φ m₁ - φ m₂| ≤ rawLipConst p φ β * dist m₁ m₂ := by
  obtain ⟨K₀, hK₀_pos, hK₀⟩ := hφ β hβ
  have hne : {K : ℝ | 0 ≤ K ∧ ∀ x y : TauCeti.WassersteinSpace (ENNReal.ofReal p) E,
      momentRoot p x ≤ β → momentRoot p y ≤ β → |φ x - φ y| ≤ K * dist x y}.Nonempty :=
    ⟨K₀, hK₀_pos.le, hK₀⟩
  rcases eq_or_lt_of_le (dist_nonneg (x := m₁) (y := m₂)) with hd0 | hdpos
  · have hsub : φ m₁ - φ m₂ = 0 := by
      rw [← abs_eq_zero]
      have h0 : |φ m₁ - φ m₂| ≤ K₀ * dist m₁ m₂ := hK₀ m₁ m₂ hm₁ hm₂
      rw [← hd0, mul_zero] at h0
      exact le_antisymm h0 (abs_nonneg _)
    rw [hsub, abs_zero, ← hd0, mul_zero]
  · rw [rawLipConst_def, ← div_le_iff₀ hdpos]
    refine le_csInf hne fun K hK ↦ ?_
    rw [div_le_iff₀ hdpos]
    exact hK.2 m₁ m₂ hm₁ hm₂

/-- Canonical right-regularized local Lipschitz modulus $K_\alpha$ on moment balls
$\{\varsigma_p(\mu) \leq \alpha\}$. -/
def localLipModulus (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (φ : TauCeti.WassersteinSpace (ENNReal.ofReal p) E → ℝ) (α : ℝ) : ℝ :=
  sInf (rawLipConst p φ '' Set.Ioi α)

/-- Defining formula for `localLipModulus`. -/
theorem localLipModulus_def (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (φ : TauCeti.WassersteinSpace (ENNReal.ofReal p) E → ℝ) (α : ℝ) :
    localLipModulus p φ α = sInf (rawLipConst p φ '' Set.Ioi α) := by
  unfold localLipModulus
  rfl

/-- `localLipModulus p φ α` is non-negative. -/
theorem localLipModulus_nonneg {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (φ : TauCeti.WassersteinSpace (ENNReal.ofReal p) E → ℝ) (α : ℝ) :
    0 ≤ localLipModulus p φ α := by
  rw [localLipModulus_def]
  exact Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ rawLipConst_nonneg φ _

/-- `localLipModulus p φ` is monotone non-decreasing on `(0, ∞)`. -/
theorem localLipModulus_mono {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {α₁ α₂ : ℝ} (h12 : α₁ ≤ α₂) (φ : TauCeti.WassersteinSpace (ENNReal.ofReal p) E → ℝ) :
    localLipModulus p φ α₁ ≤ localLipModulus p φ α₂ := by
  rw [localLipModulus_def, localLipModulus_def]
  refine csInf_le_csInf ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ rawLipConst_nonneg φ _⟩ ?_ ?_
  · exact ⟨rawLipConst p φ (α₂ + 1), α₂ + 1, by simp, rfl⟩
  · rintro _ ⟨β, hβ : α₂ < β, rfl⟩
    exact ⟨β, h12.trans_lt hβ, rfl⟩

/-- Lipschitz bound on $\{\varsigma_p(\mu) \leq \alpha\}$ with constant `localLipModulus p φ α`. -/
theorem localLipModulus_spec {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {φ : TauCeti.WassersteinSpace (ENNReal.ofReal p) E → ℝ}
    (hφ : IsLocallyLipschitzOnWasserstein p φ) {α : ℝ} (hα : 0 < α)
    {m₁ m₂ : TauCeti.WassersteinSpace (ENNReal.ofReal p) E}
    (hm₁ : momentRoot p m₁ ≤ α) (hm₂ : momentRoot p m₂ ≤ α) :
    |φ m₁ - φ m₂| ≤ localLipModulus p φ α * dist m₁ m₂ := by
  rcases eq_or_lt_of_le (dist_nonneg (x := m₁) (y := m₂)) with hd0 | hdpos
  · obtain ⟨K₀, _, hK₀⟩ := hφ α hα
    have h0 : |φ m₁ - φ m₂| ≤ K₀ * dist m₁ m₂ := hK₀ m₁ m₂ hm₁ hm₂
    rw [← hd0, mul_zero] at h0
    have hsub : φ m₁ - φ m₂ = 0 := abs_eq_zero.1 (le_antisymm h0 (abs_nonneg _))
    rw [hsub, abs_zero, ← hd0, mul_zero]
  · rw [localLipModulus_def, ← div_le_iff₀ hdpos]
    refine le_csInf ⟨rawLipConst p φ (α + 1), α + 1, by simp, rfl⟩ ?_
    rintro _ ⟨β, hβ : α < β, rfl⟩
    rw [div_le_iff₀ hdpos]
    exact rawLipConst_spec hφ (hα.trans hβ) (hm₁.trans hβ.le) (hm₂.trans hβ.le)

/-- `localLipModulus p φ` is right-continuous at every $\alpha > 0$. -/
theorem continuousWithinAt_Ioi_localLipModulus {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (φ : TauCeti.WassersteinSpace (ENNReal.ofReal p) E → ℝ) (α : ℝ) :
    ContinuousWithinAt (localLipModulus p φ) (Set.Ioi α) α := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hne : (rawLipConst p φ '' Set.Ioi α).Nonempty :=
    ⟨rawLipConst p φ (α + 1), α + 1, by simp, rfl⟩
  obtain ⟨_, ⟨β, hβ : α < β, rfl⟩, hlt⟩ := Real.lt_sInf_add_pos hne hε
  refine ⟨β - α, sub_pos.2 hβ, fun x hx hdist ↦ ?_⟩
  have hαx : α < x := hx
  have hxβ : x < β := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.2 hαx)] at hdist
    linarith
  have hle1 : localLipModulus p φ α ≤ localLipModulus p φ x :=
    localLipModulus_mono hαx.le φ
  have hle2 : localLipModulus p φ x ≤ rawLipConst p φ β := by
    rw [localLipModulus_def]
    exact csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ rawLipConst_nonneg φ _⟩ ⟨β, hxβ, rfl⟩
  have hsub : localLipModulus p φ x - localLipModulus p φ α < ε := by
    have hlt' : rawLipConst p φ β < localLipModulus p φ α + ε := by
      rw [localLipModulus_def]
      exact hlt
    linarith
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hle1)]
  exact hsub

/-- Every locally Lipschitz functional on $\mathcal{P}_p(E)$ is continuous. -/
theorem IsLocallyLipschitzOnWasserstein.continuous {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) {φ : TauCeti.WassersteinSpace (ENNReal.ofReal p) E → ℝ}
    (hφ : IsLocallyLipschitzOnWasserstein p φ) : Continuous φ := by
  rw [Metric.continuous_iff]
  intro m₀ ε hε
  let α : ℝ := momentRoot p m₀ + 1
  have hα : 0 < α := add_pos_of_nonneg_of_pos (momentRoot_nonneg p m₀) zero_lt_one
  let K : ℝ := localLipModulus p φ α + 1
  have hK : 0 < K := add_pos_of_nonneg_of_pos (localLipModulus_nonneg φ α) zero_lt_one
  refine ⟨min 1 (ε / K), lt_min zero_lt_one (div_pos hε hK), fun m hm ↦ ?_⟩
  have hm1 : dist m m₀ < 1 := lt_of_lt_of_le hm (min_le_left _ _)
  have hm2 : dist m m₀ < ε / K := lt_of_lt_of_le hm (min_le_right _ _)
  have hmom_m : momentRoot p m ≤ α := by
    dsimp only [α]
    rw [momentRoot_eq_dist_dirac_zero hp, momentRoot_eq_dist_dirac_zero hp]
    calc dist m (diracWasserstein p 0) ≤ dist m m₀ + dist m₀ (diracWasserstein p 0) :=
          dist_triangle _ _ _
      _ ≤ 1 + dist m₀ (diracWasserstein p 0) := add_le_add hm1.le le_rfl
      _ = dist m₀ (diracWasserstein p 0) + 1 := add_comm _ _
  have hmom_m₀ : momentRoot p m₀ ≤ α := by simp [α]
  calc dist (φ m) (φ m₀) = |φ m - φ m₀| := Real.dist_eq _ _
    _ ≤ localLipModulus p φ α * dist m m₀ := localLipModulus_spec hφ hα hmom_m hmom_m₀
    _ ≤ K * dist m m₀ := mul_le_mul_of_nonneg_right (by simp [K]) dist_nonneg
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hm2 hK
    _ = ε := mul_div_cancel₀ ε hK.ne'

/-- For `1 < p`, `momentRoot p` is locally Lipschitz on $\mathcal{P}_p(E)$ (in fact globally
$1$-Lipschitz). -/
theorem isLocallyLipschitzOnWasserstein_momentRoot {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) : IsLocallyLipschitzOnWasserstein p (momentRoot (E := E) p) := by
  intro _ _
  refine ⟨1, zero_lt_one, fun m₁ m₂ _ _ ↦ ?_⟩
  rw [momentRoot_eq_dist_dirac_zero hp, momentRoot_eq_dist_dirac_zero hp, one_mul]
  exact abs_dist_sub_le m₁ m₂ (diracWasserstein p (0 : E))

end LocalLipschitz

section NLCE

/-- Global Lipschitz continuity of a non-local vector field $f : E \times \mathcal{P}_p(E) \to E$
with respect to $\|x - y\| + W_p(\mu, \nu)$. -/
@[expose] def IsLipschitzVectorField {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [StandardBorelSpace E] [BorelSpace E] [SecondCountableTopology E]
    (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (f : E → TauCeti.WassersteinSpace (ENNReal.ofReal p) E → E) : Prop :=
  ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ x y : E, ∀ μ ν : TauCeti.WassersteinSpace (ENNReal.ofReal p) E,
    ‖f x μ - f y ν‖ ≤ C₀ * (‖x - y‖ + dist μ ν)

/-- Characterization of `IsLipschitzVectorField`. -/
theorem isLipschitzVectorField_iff {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [StandardBorelSpace E] [BorelSpace E] [SecondCountableTopology E]
    (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (f : E → TauCeti.WassersteinSpace (ENNReal.ofReal p) E → E) :
    IsLipschitzVectorField p f ↔
      ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ x y : E, ∀ μ ν : TauCeti.WassersteinSpace (ENNReal.ofReal p) E,
        ‖f x μ - f y ν‖ ≤ C₀ * (‖x - y‖ + dist μ ν) :=
  Iff.rfl

/-- A globally Lipschitz vector field has sublinear growth
$\|f(x, \mu)\| \leq C_1 (1 + \|x\| + \varsigma_p(\mu))$ with $C_1 > 0$. -/
theorem IsLipschitzVectorField.exists_sublinear_bound {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [StandardBorelSpace E] [BorelSpace E] [SecondCountableTopology E]
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) {f : E → TauCeti.WassersteinSpace (ENNReal.ofReal p) E → E}
    (hf : IsLipschitzVectorField p f) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ x : E, ∀ μ : TauCeti.WassersteinSpace (ENNReal.ofReal p) E,
      ‖f x μ‖ ≤ C₁ * (1 + ‖x‖ + momentRoot p μ) := by
  obtain ⟨C₀, hC₀, hlip⟩ := hf
  refine ⟨max 1 (max C₀ ‖f 0 (diracWasserstein p 0)‖), by positivity, fun x μ ↦ ?_⟩
  let C₁ : ℝ := max 1 (max C₀ ‖f 0 (diracWasserstein p 0)‖)
  have h1 : ‖f x μ - f 0 (diracWasserstein p 0)‖ ≤
      C₀ * (‖x‖ + momentRoot p μ) := by
    have h0 := hlip x 0 μ (diracWasserstein p 0)
    rw [sub_zero, ← momentRoot_eq_dist_dirac_zero hp] at h0
    exact h0
  have htri : ‖f x μ‖ ≤ ‖f 0 (diracWasserstein p 0)‖ + C₀ * (‖x‖ + momentRoot p μ) := by
    calc ‖f x μ‖ = ‖f 0 (diracWasserstein p 0) + (f x μ - f 0 (diracWasserstein p 0))‖ := by
          simp
      _ ≤ ‖f 0 (diracWasserstein p 0)‖ + ‖f x μ - f 0 (diracWasserstein p 0)‖ := norm_add_le _ _
      _ ≤ ‖f 0 (diracWasserstein p 0)‖ + C₀ * (‖x‖ + momentRoot p μ) := add_le_add le_rfl h1
  have hC₀_le : C₀ ≤ C₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hf0_le : ‖f 0 (diracWasserstein p 0)‖ ≤ C₁ := (le_max_right _ _).trans (le_max_right _ _)
  have hmom_nn : 0 ≤ ‖x‖ + momentRoot p μ := add_nonneg (norm_nonneg x) (momentRoot_nonneg p μ)
  calc ‖f x μ‖ ≤ C₁ * 1 + C₁ * (‖x‖ + momentRoot p μ) := by nlinarith
    _ = C₁ * (1 + ‖x‖ + momentRoot p μ) := by ring

/-- Distributional solution of the non-local continuity equation
$\partial_t m_t + \mathrm{div}(f(x, m_t) m_t) = 0$ on $[0, T]$: $T > 0$, $m_\cdot$ is continuous on
$[0, T]$, and `TauCeti.IsContinuityEquation` holds on $(0, T)$ with velocity
$(t, x) \mapsto f(x, m_t)$. -/
structure IsNLCESolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (f : E → TauCeti.WassersteinSpace (ENNReal.ofReal p) E → E)
    (m : ℝ → TauCeti.WassersteinSpace (ENNReal.ofReal p) E) (T : ℝ) : Prop where
  /-- Positive time horizon $T > 0$. -/
  hT : 0 < T
  /-- Continuity of the measure curve $t \mapsto m_t$ on $[0, T]$. -/
  continuousOn : ContinuousOn m (Set.Icc 0 T)
  /-- Distributional continuity equation on $(0, T)$. -/
  isContinuityEquation :
    TauCeti.IsContinuityEquation (fun t ↦ ((m t : ProbabilityMeasure E) : Measure E))
      (fun t x ↦ f x (m t)) 0 T

/-- Kantorovich path-law solution of the non-local continuity equation on $[0, T]$: there exists a
probability measure $\eta$ on $C([0, T], E)$ such that $m_t = (e_{\mathrm{clamp}(t)})_\# \eta$ and
$\eta$-a.e. path $\gamma$ solves $\dot{\gamma}(t) = f(\gamma(t), m_t)$ on $(0, T)$ with finite
expected action. -/
structure IsKantorovichNLCESolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [StandardBorelSpace E] [BorelSpace E] [SecondCountableTopology E]
    (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (f : E → TauCeti.WassersteinSpace (ENNReal.ofReal p) E → E)
    (m : ℝ → TauCeti.WassersteinSpace (ENNReal.ofReal p) E) (T : ℝ) : Prop where
  /-- Positive time horizon $T > 0$. -/
  hT : 0 < T
  /-- Continuity of the measure curve $t \mapsto m_t$ on $[0, T]$. -/
  continuousOn : ContinuousOn m (Set.Icc 0 T)
  /-- Path law $\eta \in \mathcal{P}(C([0, T], E))$ concentrated on characteristic ODE curves. -/
  exists_pathLaw :
    ∃ η : ProbabilityMeasure C(Set.Icc 0 T, E),
      (∀ t : ℝ,
        ((m t : ProbabilityMeasure E) : Measure E) =
          (η : Measure C(Set.Icc 0 T, E)).map fun γ : C(Set.Icc 0 T, E) ↦
            γ ⟨max 0 (min T t), ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩⟩) ∧
      (∀ᵐ γ : C(Set.Icc 0 T, E) ∂(η : Measure C(Set.Icc 0 T, E)),
        ∀ t : ℝ, ∀ ht : t ∈ Set.Ioo 0 T,
          HasDerivAt
            (fun s : ℝ ↦ γ ⟨max 0 (min T s),
              ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩⟩)
            (f (γ ⟨t, Ioo_subset_Icc_self ht⟩) (m t)) t) ∧
      (∫⁻ γ : C(Set.Icc 0 T, E), (∫⁻ t in Set.Ioo 0 T,
        ‖f (γ ⟨max 0 (min T t),
          ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩⟩) (m t)‖ₑ)
          ∂(η : Measure C(Set.Icc 0 T, E))) < ∞

/-- Clamped non-local velocity field `(t, x) ↦ f x (m (max 0 (min T t)))`. -/
def clampedField {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {p : ℝ}
    (f : E → TauCeti.WassersteinSpace (ENNReal.ofReal p) E → E)
    (m : ℝ → TauCeti.WassersteinSpace (ENNReal.ofReal p) E) (T : ℝ) (t : ℝ) (x : E) : E :=
  f x (m (max 0 (min T t)))

/-- Evaluation formula for `clampedField`. -/
@[simp]
theorem clampedField_apply {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {p : ℝ}
    (f : E → TauCeti.WassersteinSpace (ENNReal.ofReal p) E → E)
    (m : ℝ → TauCeti.WassersteinSpace (ENNReal.ofReal p) E) (T t : ℝ) (x : E) :
    clampedField f m T t x = f x (m (max 0 (min T t))) := by
  unfold clampedField
  rfl

/-- Joint continuity of `Function.uncurry (clampedField f m T)` when `f` is Lipschitz and `m` is
continuous on `[0, T]`. -/
theorem continuous_clampedField {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [StandardBorelSpace E] [BorelSpace E] [SecondCountableTopology E]
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {f : E → TauCeti.WassersteinSpace (ENNReal.ofReal p) E → E}
    (hf : IsLipschitzVectorField p f)
    {m : ℝ → TauCeti.WassersteinSpace (ENNReal.ofReal p) E} {T : ℝ}
    (hT : 0 < T) (hcont : ContinuousOn m (Set.Icc 0 T)) :
    Continuous (Function.uncurry (clampedField f m T)) := by
  obtain ⟨C₀, _, hlip⟩ := hf
  let clampT : ℝ → ℝ := fun s ↦ max 0 (min T s)
  have hclamp_mem (s : ℝ) : clampT s ∈ Set.Icc 0 T :=
    ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩
  have hcont_m : Continuous (fun s ↦ m (clampT s)) :=
    hcont.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hclamp_mem
  refine continuous_iff_continuousAt.2 fun q₀ ↦ Metric.continuousAt_iff.2 fun ε hε ↦ ?_
  let C' : ℝ := max 1 C₀
  have hC' : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hpos' : 0 < ε / (2 * C') := div_pos hε (mul_pos two_pos hC')
  obtain ⟨δ, hδ, hd⟩ :=
    Metric.continuousAt_iff.1 (hcont_m.continuousAt (x := q₀.1)) (ε / (2 * C')) hpos'
  refine ⟨min δ (ε / (2 * C')), lt_min hδ hpos', fun q hq ↦ ?_⟩
  rw [Prod.dist_eq] at hq
  have h1 : dist q.2 q₀.2 < ε / (2 * C') :=
    (le_max_right _ _ |>.trans_lt hq).trans_le (min_le_right _ _)
  have h2 : dist q.1 q₀.1 < δ := (le_max_left _ _ |>.trans_lt hq).trans_le (min_le_left _ _)
  change dist (f q.2 (m (clampT q.1))) (f q₀.2 (m (clampT q₀.1))) < ε
  calc dist (f q.2 (m (clampT q.1))) (f q₀.2 (m (clampT q₀.1)))
      = ‖f q.2 (m (clampT q.1)) - f q₀.2 (m (clampT q₀.1))‖ := dist_eq_norm _ _
    _ ≤ C₀ * (‖q.2 - q₀.2‖ + dist (m (clampT q.1)) (m (clampT q₀.1))) := hlip _ _ _ _
    _ ≤ C' * (dist q.2 q₀.2 + dist (m (clampT q.1)) (m (clampT q₀.1))) := by
        rw [dist_eq_norm]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg (norm_nonneg _) dist_nonneg)
    _ < C' * (ε / (2 * C') + ε / (2 * C')) := mul_lt_mul_of_pos_left (add_lt_add h1 (hd h2)) hC'
    _ = ε := by field_simp; ring

/-- Spatial Lipschitz bound for `clampedField f m T t`. -/
theorem IsLipschitzVectorField.exists_lipschitzWith_clampedField {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [StandardBorelSpace E] [BorelSpace E]
    [SecondCountableTopology E] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {f : E → TauCeti.WassersteinSpace (ENNReal.ofReal p) E → E}
    (hf : IsLipschitzVectorField p f)
    (m : ℝ → TauCeti.WassersteinSpace (ENNReal.ofReal p) E) (T : ℝ) :
    ∃ K : ℝ≥0, ∀ t : ℝ, LipschitzWith K (clampedField f m T t) := by
  obtain ⟨C₀, hC₀, hlip⟩ := hf
  refine ⟨⟨C₀, hC₀⟩, fun t ↦ LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, clampedField_apply, clampedField_apply]
  have h := hlip x y (m (max 0 (min T t))) (m (max 0 (min T t)))
  rw [dist_self, add_zero] at h
  exact h

/-- Every Kantorovich solution of the non-local continuity equation is a distributional solution
(Ambrosio–Gigli–Savaré, Proposition 8.2.1). -/
theorem IsKantorovichNLCESolution.toIsNLCESolution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {f : E → TauCeti.WassersteinSpace (ENNReal.ofReal p) E → E}
    (hf : IsLipschitzVectorField p f)
    {m : ℝ → TauCeti.WassersteinSpace (ENNReal.ofReal p) E} {T : ℝ}
    (hm : IsKantorovichNLCESolution p f m T) : IsNLCESolution p f m T := by
  obtain ⟨hT, hcont, η, hmarg, hae_ode, hact⟩ := hm
  refine ⟨hT, hcont, ?_⟩
  let clampT : ℝ → Set.Icc 0 T := fun s ↦
    ⟨max 0 (min T s), ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩⟩
  let γext : C(Set.Icc 0 T, E) → ℝ → E := fun γ s ↦ γ (clampT s)
  have hclamp_cont : Continuous clampT :=
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  have hγext_meas : Measurable (Function.uncurry γext) :=
    (continuous_eval.comp (continuous_fst.prodMk (hclamp_cont.comp continuous_snd))).measurable
  have hγext_ac : ∀ᵐ γ ∂(η : Measure C(Set.Icc 0 T, E)),
      AbsolutelyContinuousOnInterval (γext γ) 0 T := by
    refine hae_ode.mono fun γ hγ ↦ ?_
    have hcont_γ : ContinuousOn (γext γ) (uIcc 0 T) :=
      ((map_continuous γ).comp hclamp_cont).continuousOn
    have hderiv_γ : ∀ t ∈ Set.Ioo (min 0 T) (max 0 T) \ (∅ : Set ℝ),
        HasDerivAt (γext γ) (f (γext γ t) (m t)) t := by
      intro t ht
      have ht' : t ∈ Set.Ioo 0 T := by simpa [min_eq_left hT.le, max_eq_right hT.le] using ht.1
      have hct : clampT t = ⟨t, Ioo_subset_Icc_self ht'⟩ := by
        ext; dsimp [clampT]; rw [min_eq_right ht'.2.le, max_eq_right ht'.1.le]
      simpa only [γext, hct] using hγ t ht'
    have hv_cont : Continuous (fun t ↦ f (γext γ t) (m (clampT t : ℝ))) :=
      (continuous_clampedField hf hT hcont).comp
        (continuous_id.prodMk ((map_continuous γ).comp hclamp_cont))
    have hint_v : IntervalIntegrable (fun t ↦ f (γext γ t) (m t)) volume 0 T := by
      rw [intervalIntegrable_iff, uIoc_of_le hT.le]
      unfold IntegrableOn
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      refine (hv_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun (fun t ht ↦ ?_)
        measurableSet_Ioo
      have hct : (clampT t : ℝ) = t := by
        dsimp [clampT]; rw [min_eq_right ht.2.le, max_eq_right ht.1.le]
      dsimp only; rw [hct]
    exact hcont_γ.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      countable_empty hderiv_γ hint_v
  have hv_meas : Measurable (Function.uncurry fun t x ↦ f x (m t)) := by
    have hcont_clamped := continuous_clampedField hf hT hcont
    have hm_eq : m = fun t ↦ m (clampT t : ℝ) := by
      funext t
      apply TauCeti.WassersteinSpace.ext
      apply ProbabilityMeasure.toMeasure_injective
      rw [hmarg t, hmarg (clampT t : ℝ)]
      congr 1; funext γ; congr 1
      ext
      dsimp [clampT]
      rw [min_eq_right (max_le hT.le (min_le_left T t)),
        max_eq_right (le_max_left (0 : ℝ) (min T t))]
    rw [hm_eq]
    exact hcont_clamped.measurable
  have hce_map := TauCeti.isContinuityEquation_map (P := (η : Measure C(Set.Icc 0 T, E)))
    hγext_meas hv_meas hγext_ac
    (hae_ode.mono fun γ hγ ↦ ae_of_all _ fun t ht ↦ by
      have hct : clampT t = ⟨t, Ioo_subset_Icc_self ht⟩ := by
        ext; dsimp [clampT]; rw [min_eq_right ht.2.le, max_eq_right ht.1.le]
      simpa only [γext, hct] using hγ t ht)
    (lt_of_le_of_lt (lintegral_mono fun γ ↦
      setLIntegral_mono' measurableSet_Ioo fun _ _ ↦ le_rfl) hact)
  convert hce_map using 2
  exact hmarg _

/-- The zero vector field is globally Lipschitz. -/
theorem isLipschitzVectorField_zero {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [StandardBorelSpace E] [BorelSpace E] [SecondCountableTopology E]
    (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] :
    IsLipschitzVectorField p
      (fun (_ : E) (_ : TauCeti.WassersteinSpace (ENNReal.ofReal p) E) ↦ (0 : E)) :=
  ⟨0, le_rfl, fun _ _ _ _ ↦ by simp⟩

/-- A constant measure curve `fun _ ↦ μ` solves the non-local continuity equation for the zero
vector field on `(0, T)` for any `T > 0`. -/
theorem isNLCESolution_const_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (μ : TauCeti.WassersteinSpace (ENNReal.ofReal p) E) {T : ℝ} (hT : 0 < T) :
    IsNLCESolution p (fun _ _ ↦ (0 : E)) (fun _ ↦ μ) T where
  hT := hT
  continuousOn := continuousOn_const
  isContinuityEquation :=
    TauCeti.isContinuityEquation_const ((μ : ProbabilityMeasure E) : Measure E) 0 T

/-- A constant Dirac curve `fun _ ↦ diracWasserstein p x` is a Kantorovich solution of the
non-local continuity equation for the zero vector field on `(0, T)` for any `T > 0`. -/
theorem isKantorovichNLCESolution_const_dirac {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [StandardBorelSpace E] [BorelSpace E]
    [SecondCountableTopology E] (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (x : E) {T : ℝ}
    (hT : 0 < T) :
    IsKantorovichNLCESolution p (fun _ _ ↦ (0 : E)) (fun _ ↦ diracWasserstein p x) T where
  hT := hT
  continuousOn := continuousOn_const
  exists_pathLaw := by
    let γ₀ : C(Set.Icc 0 T, E) := ContinuousMap.const (Set.Icc 0 T) x
    refine ⟨⟨Measure.dirac γ₀, inferInstance⟩, fun t ↦ ?_, ?_, ?_⟩
    · rw [coe_diracWasserstein]
      simp only [ProbabilityMeasure.coe_mk]
      have heval : Measurable (fun γ : C(Set.Icc 0 T, E) ↦ γ ⟨max 0 (min T t),
          ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩⟩) :=
        (continuous_eval.comp (continuous_id.prodMk continuous_const)).measurable
      rw [Measure.map_dirac' heval]
      rfl
    · have hsing : ∀ᵐ γ : C(Set.Icc 0 T, E) ∂Measure.dirac γ₀, γ = γ₀ :=
        ae_iff.2 (by simp)
      refine hsing.mono fun γ hγ t _ ↦ ?_
      subst hγ
      simpa [γ₀] using hasDerivAt_const t x
    · simp

end NLCE

end NonlocalContinuity

end
