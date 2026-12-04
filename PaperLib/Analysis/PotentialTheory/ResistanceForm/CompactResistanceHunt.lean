module

public import PaperLib.Geometry.Metric.GromovHausdorff.SpatialProkhorov
public import PaperLib.Probability.RandomWalk.ElectricalNetwork.CutSetLaws
public import PaperLib.Probability.SkorokhodSpace.Convergence

import PaperLib.Geometry.Metric.GromovHausdorff.AmbientGlue
import PaperLib.Analysis.PotentialTheory.ResistanceForm.CompactResolvent
import PaperLib.Analysis.PotentialTheory.ResistanceForm.FiniteNetworkTrace
import PaperLib.Analysis.PotentialTheory.ResistanceForm.ResolventConvergence
import PaperLib.Probability.MarkovProcess.CompactFellerMarkov
import PaperLib.Probability.MarkovProcess.FellerPathConvergence
import PaperLib.Probability.FunctionalLimit.SkorokhodSpace.CylindricalBorel
import PaperLib.Probability.SkorokhodSpace.Eval
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Compact Resistance Metrics, VSRW Hunt Processes, and Spatial Scaling Limits

This module develops Kigami resistance metrics on compact spaces, their supremum resistance forms,
their Laplace-resolvent Hunt process characterization and uniqueness, the finite-graph
variable-speed random walk (VSRW) generator equivalence, Skorokhod-to-compact-uniform transfer at
continuous limits, and the Kigami and Croydon scaling-limit pillars.

## Main declarations

- `PaperLib.Analysis.IsZeroDiagConductance`, `PaperLib.Analysis.IsKigamiResistanceMetric`,
  `PaperLib.Analysis.traceConductanceWeight`, `PaperLib.Analysis.kigamiResistanceENNReal`,
  `PaperLib.Analysis.kigamiPolarizedEnergy`, `PaperLib.Analysis.huntResolvent`,
  `PaperLib.Analysis.skorokhodShift`, `PaperLib.Analysis.skorokhodFiltration`,
  `PaperLib.Analysis.IsSkorokhodStoppingTime`, `PaperLib.Analysis.IsStoppedPreEvent`,
  `PaperLib.Analysis.IsResistanceHuntFamily`,
  `PaperLib.Analysis.IsResistanceHuntFamily.markov_shift_eq`,
  `PaperLib.Analysis.IsResistanceHuntFamily.chapman_kolmogorov`,
  `PaperLib.Analysis.isResistanceHuntFamily_unique`.
- `PaperLib.Analysis.IsKigamiResistanceMetric.const_mul`,
  `PaperLib.Analysis.isKigamiResistanceMetric_twoPoint`,
  `PaperLib.Analysis.not_isKigamiResistanceMetric_of_nonpos_offDiag`,
  `PaperLib.Analysis.finite_graph_dirichlet_resolvent_iff_vsrw`.
- `PaperLib.Analysis.compactUniformCadlagDist`,
  `PaperLib.Analysis.isClosed_setOf_continuous_skorokhodSpace`,
  `PaperLib.Analysis.tendsto_compactUniformCadlagDist_zero_iff_skorokhod_of_continuous`,
  `PaperLib.Analysis.ae_tendstoLocallyUniformly_of_ae_skorokhod_continuous`,
  `PaperLib.Analysis.tendstoInDistribution_of_compactUniform_continuous_functional`.
- `PaperLib.Analysis.kigami_effectiveResistance_isKigamiResistanceMetric`,
  `PaperLib.Analysis.kigami_exists_resistanceHuntFamily`,
  `PaperLib.Analysis.croydon_rghpf_resistance_hunt_convergence`,
  `PaperLib.Analysis.croydon_rghpf_compactUniform_functional_convergence`.
-/

public section

noncomputable section

open Filter GromovHausdorff MeasureTheory Metric ProbabilityTheory ProbabilityTheory.SkorokhodSpace
  Set Topology
open scoped ENNReal NNReal

open PaperLib.ProbabilityTheory PaperLib.ProbabilityTheory.SkorokhodSpace

namespace PaperLib.Analysis

/-! ### Section 1: Kigami Resistance Metrics, Trace Conductances, and Resistance Forms -/

section KigamiResistanceMetric

/-- A symmetric conductance network `c : V → V → ℝ≥0` with zero self-loop weights `c x x = 0`. -/
def IsZeroDiagConductance {V : Type*} (c : V → V → ℝ≥0) : Prop :=
  IsConductanceNetwork c ∧ ∀ x : V, c x x = 0

/-- Definitional formula for `PaperLib.Analysis.IsZeroDiagConductance`. -/
lemma isZeroDiagConductance_def {V : Type*} (c : V → V → ℝ≥0) :
    IsZeroDiagConductance c = (IsConductanceNetwork c ∧ ∀ x : V, c x x = 0) := by rfl

/-- Unfolding equivalence for `PaperLib.Analysis.IsZeroDiagConductance`. -/
@[grind =]
lemma isZeroDiagConductance_iff {V : Type*} {c : V → V → ℝ≥0} :
    IsZeroDiagConductance c ↔ IsConductanceNetwork c ∧ ∀ x : V, c x x = 0 := by rfl

/-- Every `SimpleGraph` unit conductance network satisfies `IsZeroDiagConductance`. -/
lemma isZeroDiagConductance_unitConductance {V : Type*} (G : SimpleGraph V) :
    IsZeroDiagConductance G.unitConductance :=
  ⟨G.isConductanceNetwork_unitConductance, G.unitConductance_self⟩

/-- Scaling a zero-diagonal conductance network by `r : ℝ≥0` preserves `IsZeroDiagConductance`. -/
lemma IsZeroDiagConductance.smul {V : Type*} {c : V → V → ℝ≥0} (hc : IsZeroDiagConductance c)
    (r : ℝ≥0) : IsZeroDiagConductance (r • c) :=
  ⟨isConductanceNetwork_iff.mpr fun x y ↦ by simp [hc.1.symm x y], fun x ↦ by simp [hc.2 x]⟩

/-- **Kigami resistance metric** (Kigami 2001, Definition 2.3.2): a symmetric positive-definite
kernel `R : K → K → ℝ` such that every nonempty finite subset `A : Finset K` carries a unique
symmetric zero-diagonal conductance network `w : A → A → ℝ≥0` with positive pairwise effective
conductances realizing `R|_{A × A}` as `effectiveResistance w`. -/
def IsKigamiResistanceMetric {K : Type*} (R : K → K → ℝ) : Prop :=
  (∀ x : K, R x x = 0) ∧ (∀ x y : K, R x y = R y x) ∧ (∀ x y : K, x ≠ y → 0 < R x y) ∧
    ∀ A : Finset K, A.Nonempty → ∃! w : A → A → ℝ≥0, IsZeroDiagConductance w ∧
      ∀ a b : A, a ≠ b → 0 < effectiveConductance w {a} {b} ∧ R a.1 b.1 = effectiveResistance w a b

/-- Definitional formula for `PaperLib.Analysis.IsKigamiResistanceMetric`. -/
lemma isKigamiResistanceMetric_def {K : Type*} (R : K → K → ℝ) :
    IsKigamiResistanceMetric R =
      ((∀ x : K, R x x = 0) ∧ (∀ x y : K, R x y = R y x) ∧ (∀ x y : K, x ≠ y → 0 < R x y) ∧
        ∀ A : Finset K, A.Nonempty → ∃! w : A → A → ℝ≥0, IsZeroDiagConductance w ∧
          ∀ a b : A, a ≠ b →
            0 < effectiveConductance w {a} {b} ∧ R a.1 b.1 = effectiveResistance w a b) := by rfl

/-- Unique trace conductance weight `w_A : A → A → ℝ≥0` associated to `R|_{A × A}` when
`IsKigamiResistanceMetric R` and `A.Nonempty` (returning `0` otherwise). -/
def traceConductanceWeight {K : Type*} (R : K → K → ℝ) (A : Finset K) : A → A → ℝ≥0 :=
  @dite _ (A.Nonempty ∧ IsKigamiResistanceMetric R) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (h.2.2.2.2 A h.1).exists) (fun _ ↦ 0)

/-- Specification of `traceConductanceWeight R A` when `A.Nonempty` and
`IsKigamiResistanceMetric R`. -/
lemma traceConductanceWeight_spec {K : Type*} {R : K → K → ℝ}
    (hR : IsKigamiResistanceMetric R) {A : Finset K} (hA : A.Nonempty) :
    IsZeroDiagConductance (traceConductanceWeight R A) ∧
      ∀ a b : A, a ≠ b → 0 < effectiveConductance (traceConductanceWeight R A) {a} {b} ∧
        R a.1 b.1 = effectiveResistance (traceConductanceWeight R A) a b := by
  have heq : traceConductanceWeight R A = Classical.choose (hR.2.2.2 A hA).exists := by
    simp [traceConductanceWeight, hA, hR]
  exact heq ▸ Classical.choose_spec (hR.2.2.2 A hA).exists

/-- Uniqueness of `traceConductanceWeight R A` among zero-diagonal networks realizing `R` on `A`. -/
lemma eq_traceConductanceWeight_of_realizes {K : Type*} {R : K → K → ℝ}
    (hR : IsKigamiResistanceMetric R) {A : Finset K} (hA : A.Nonempty) {w : A → A → ℝ≥0}
    (hw_zero : IsZeroDiagConductance w)
    (hw_eff : ∀ a b : A, a ≠ b →
      0 < effectiveConductance w {a} {b} ∧ R a.1 b.1 = effectiveResistance w a b) :
    w = traceConductanceWeight R A := by
  obtain ⟨w₀, _, hw₀_uniq⟩ := hR.2.2.2 A hA
  exact (hw₀_uniq w ⟨hw_zero, hw_eff⟩).trans
    (hw₀_uniq (traceConductanceWeight R A) (traceConductanceWeight_spec hR hA)).symm

/-- Extended Kigami resistance energy `𝓔_K(f) = ⨆_{∅ ≠ A ⊆ K finite} 𝓔_{w_A}(f|_A) ∈ ℝ≥0∞`. -/
def kigamiResistanceENNReal {K : Type*} (R : K → K → ℝ) (f : K → ℝ) : ℝ≥0∞ :=
  ⨆ (A : Finset K) (_ : A.Nonempty),
    ENNReal.ofReal (networkEnergy (traceConductanceWeight R A) (fun a : A ↦ f a.1))

/-- Definitional formula for `PaperLib.Analysis.kigamiResistanceENNReal`. -/
lemma kigamiResistanceENNReal_def {K : Type*} (R : K → K → ℝ) (f : K → ℝ) :
    kigamiResistanceENNReal R f = ⨆ (A : Finset K) (_ : A.Nonempty),
      ENNReal.ofReal (networkEnergy (traceConductanceWeight R A) (fun a : A ↦ f a.1)) := by rfl

/-- Polarized bilinear Kigami resistance form
`𝓔_K(f, g) = (1 / 4) * ((𝓔_K(f + g)).toReal - (𝓔_K(f - g)).toReal)`. -/
def kigamiPolarizedEnergy {K : Type*} (R : K → K → ℝ) (f g : K → ℝ) : ℝ :=
  (1 / 4 : ℝ) * ((kigamiResistanceENNReal R (f + g)).toReal -
    (kigamiResistanceENNReal R (f - g)).toReal)

/-- Definitional formula for `PaperLib.Analysis.kigamiPolarizedEnergy`. -/
lemma kigamiPolarizedEnergy_def {K : Type*} (R : K → K → ℝ) (f g : K → ℝ) :
    kigamiPolarizedEnergy R f g = (1 / 4 : ℝ) * ((kigamiResistanceENNReal R (f + g)).toReal -
      (kigamiResistanceENNReal R (f - g)).toReal) := by rfl

/-- Laplace α-resolvent `(R_α g)(x) = ∫_{t ∈ [0, ∞)} e^{-α t} (∫ ω, g (ω t) ∂(P x))` of a path-law
family `P : K → Measure (SkorokhodSpace K)` (with Lebesgue measure on `[0, ∞)`). -/
def huntResolvent {K : Type*} [PseudoMetricSpace K]
    (P : K → Measure (SkorokhodSpace K)) (α : ℝ) (g : K → ℝ) (x : K) : ℝ :=
  ∫ t in Ici (0 : ℝ), Real.exp (-α * t) * ∫ ω : SkorokhodSpace K, g (ω (Real.toNNReal t)) ∂(P x)

/-- Definitional formula for `PaperLib.Analysis.huntResolvent`. -/
lemma huntResolvent_def {K : Type*} [PseudoMetricSpace K]
    (P : K → Measure (SkorokhodSpace K)) (α : ℝ) (g : K → ℝ) (x : K) :
    huntResolvent P α g x = ∫ t in Ici (0 : ℝ),
      Real.exp (-α * t) * ∫ ω : SkorokhodSpace K, g (ω (Real.toNNReal t)) ∂(P x) := by rfl

/-- Time-shift operator `(θ_s ω)(t) = ω(s + t)` on `SkorokhodSpace K`. -/
def skorokhodShift {K : Type*} [TopologicalSpace K] (s : ℝ≥0) (ω : SkorokhodSpace K) :
    SkorokhodSpace K :=
  ⟨fun t ↦ ω (s + t),
    isCadlag_comp_continuous_strictMono ω.isCadlag (continuous_const.add continuous_id)
      fun _ _ h ↦ by simpa [add_comm] using add_lt_add_left h s⟩

/-- Pointwise evaluation of `PaperLib.Analysis.skorokhodShift`. -/
@[simp, grind =]
lemma skorokhodShift_apply {K : Type*} [TopologicalSpace K] (s t : ℝ≥0) (ω : SkorokhodSpace K) :
    skorokhodShift s ω t = ω (s + t) := by rfl

/-- Zero shift is the identity on `SkorokhodSpace K`. -/
@[simp]
lemma skorokhodShift_zero {K : Type*} [TopologicalSpace K] (ω : SkorokhodSpace K) :
    skorokhodShift 0 ω = ω := by ext t; simp

/-- Canonical coordinate filtration `ℱ_t = σ(ω s : s ≤ t)` on `SkorokhodSpace K`. -/
@[instance_reducible]
def skorokhodFiltration {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
    (t : ℝ≥0) : MeasurableSpace (SkorokhodSpace K) :=
  ⨆ (s : ℝ≥0) (_ : s ≤ t), MeasurableSpace.comap (fun ω : SkorokhodSpace K ↦ ω s) inferInstance

/-- Definitional formula for `PaperLib.Analysis.skorokhodFiltration`. -/
lemma skorokhodFiltration_def {K : Type*} [TopologicalSpace K] [MeasurableSpace K] (t : ℝ≥0) :
    skorokhodFiltration (K := K) t = ⨆ (s : ℝ≥0) (_ : s ≤ t),
      MeasurableSpace.comap (fun ω : SkorokhodSpace K ↦ ω s) inferInstance := by rfl

/-- Monotonicity of `PaperLib.Analysis.skorokhodFiltration` (`t₁ ≤ t₂ → ℱ_{t₁} ≤ ℱ_{t₂}`). -/
lemma skorokhodFiltration_mono {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
    {t₁ t₂ : ℝ≥0} (hle : t₁ ≤ t₂) :
    skorokhodFiltration (K := K) t₁ ≤ skorokhodFiltration (K := K) t₂ :=
  iSup_mono fun _ ↦ iSup_le fun hs ↦ le_iSup_of_le (hs.trans hle) le_rfl

/-- Right-continuous stopping time `τ : SkorokhodSpace K → ℝ≥0` with respect to `ℱ_{t+}`. -/
def IsSkorokhodStoppingTime {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
    (τ : SkorokhodSpace K → ℝ≥0) : Prop :=
  ∀ (t u : ℝ≥0), t < u → @MeasurableSet (SkorokhodSpace K) (skorokhodFiltration u) {ω | τ ω ≤ t}

/-- Definitional formula for `PaperLib.Analysis.IsSkorokhodStoppingTime`. -/
lemma isSkorokhodStoppingTime_def {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
    (τ : SkorokhodSpace K → ℝ≥0) : IsSkorokhodStoppingTime τ = (∀ (t u : ℝ≥0), t < u →
      @MeasurableSet (SkorokhodSpace K) (skorokhodFiltration u) {ω | τ ω ≤ t}) := by rfl

/-- Pre-`τ` σ-algebra membership `A ∈ ℱ_{τ+}` for a stopping time `τ` on `SkorokhodSpace K`. -/
def IsStoppedPreEvent {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
    (τ : SkorokhodSpace K → ℝ≥0) (A : Set (SkorokhodSpace K)) : Prop :=
  ∀ (t u : ℝ≥0), t < u →
    @MeasurableSet (SkorokhodSpace K) (skorokhodFiltration u) (A ∩ {ω | τ ω ≤ t})

/-- Definitional formula for `PaperLib.Analysis.IsStoppedPreEvent`. -/
lemma isStoppedPreEvent_def {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
    (τ : SkorokhodSpace K → ℝ≥0) (A : Set (SkorokhodSpace K)) : IsStoppedPreEvent τ A =
      (∀ (t u : ℝ≥0), t < u →
        @MeasurableSet (SkorokhodSpace K) (skorokhodFiltration u) (A ∩ {ω | τ ω ≤ t})) := by rfl

/-- Every deterministic horizon `s : ℝ≥0` is a stopping time on `SkorokhodSpace K`. -/
lemma isSkorokhodStoppingTime_const {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
    (s : ℝ≥0) : IsSkorokhodStoppingTime (fun _ : SkorokhodSpace K ↦ s) := fun t _ _ ↦ by
  by_cases hst : s ≤ t <;> simp [hst, MeasurableSet.univ]

/-- Every `ℱ_s`-measurable event belongs to `ℱ_{s+}` for the constant stopping time `τ ≡ s`. -/
lemma isStoppedPreEvent_const_of_measurableSet {K : Type*} [TopologicalSpace K]
    [MeasurableSpace K] {s : ℝ≥0} {A : Set (SkorokhodSpace K)}
    (hA : @MeasurableSet (SkorokhodSpace K) (skorokhodFiltration s) A) :
    IsStoppedPreEvent (fun _ : SkorokhodSpace K ↦ s) A := fun t u htu ↦ by
  by_cases hst : s ≤ t
  · simpa [hst] using skorokhodFiltration_mono (hst.trans htu.le) A hA
  · simp [hst]

/-- **Associated resistance Hunt process family** for a compact metric space `(K, d)` with finite
Borel measure `μ`: `(P x)_{x ∈ K}` is a measurable Markov kernel of probability laws on
`SkorokhodSpace K` started at `x`, satisfying the time-homogeneous strong Markov property under
`skorokhodShift` at every finite `ℱ_{t+}`-stopping time (hence Chapman–Kolmogorov finite-dimensional
semigroup compatibility), and whose Laplace resolvents `u_α = huntResolvent P α g` (`α > 0`,
`g : C(K, ℝ)`) lie in the regular resistance-form domain, satisfy the weak Euler–Lagrange pairing
`𝓔_K(u_α, v) + α ∫ u_α v dμ = ∫ g v dμ`, and uniquely minimize the Fukushima–Oshima–Takeda
`α`-resolvent energy functional with quadratic coercivity defect `α ∫ (v - u_α)² dμ` over all
finite-energy `v ∈ C(K, ℝ)`. -/
def IsResistanceHuntFamily {K : Type*} [MetricSpace K] [MeasurableSpace K]
    (μ : Measure K) (P : K → Measure (SkorokhodSpace K)) : Prop :=
  (∀ x : K, IsProbabilityMeasure (P x) ∧ P x {ω : SkorokhodSpace K | ω 0 = x} = 1) ∧
    (∀ B : Set (SkorokhodSpace K), MeasurableSet B → Measurable (fun x : K ↦ P x B)) ∧
    (∀ (x : K) (τ : SkorokhodSpace K → ℝ≥0) (A B : Set (SkorokhodSpace K)),
      IsSkorokhodStoppingTime τ → IsStoppedPreEvent τ A → MeasurableSet B →
        P x (A ∩ {ω : SkorokhodSpace K | skorokhodShift (τ ω) ω ∈ B}) =
          ∫⁻ ω in A, P (ω (τ ω)) B ∂(P x)) ∧
    ∀ (α : ℝ), 0 < α → ∀ g : C(K, ℝ),
      Continuous (huntResolvent P α g) ∧
        kigamiResistanceENNReal (dist : K → K → ℝ) (huntResolvent P α g) < ⊤ ∧
        ∀ v : C(K, ℝ), kigamiResistanceENNReal (dist : K → K → ℝ) v < ⊤ →
          kigamiPolarizedEnergy (dist : K → K → ℝ) (huntResolvent P α g) v +
              α * ∫ x, huntResolvent P α g x * v x ∂μ = ∫ x, g x * v x ∂μ ∧
            (kigamiResistanceENNReal (dist : K → K → ℝ) (huntResolvent P α g)).toReal +
                α * ∫ x, (huntResolvent P α g x) ^ 2 ∂μ -
                2 * ∫ x, g x * huntResolvent P α g x ∂μ +
                α * ∫ x, (v x - huntResolvent P α g x) ^ 2 ∂μ ≤
              (kigamiResistanceENNReal (dist : K → K → ℝ) v).toReal +
                α * ∫ x, (v x) ^ 2 ∂μ - 2 * ∫ x, g x * v x ∂μ

/-- Definitional formula for `PaperLib.Analysis.IsResistanceHuntFamily`. -/
lemma isResistanceHuntFamily_def {K : Type*} [MetricSpace K] [MeasurableSpace K]
    (μ : Measure K) (P : K → Measure (SkorokhodSpace K)) :
    IsResistanceHuntFamily μ P =
      ((∀ x : K, IsProbabilityMeasure (P x) ∧ P x {ω : SkorokhodSpace K | ω 0 = x} = 1) ∧
        (∀ B : Set (SkorokhodSpace K), MeasurableSet B → Measurable (fun x : K ↦ P x B)) ∧
        (∀ (x : K) (τ : SkorokhodSpace K → ℝ≥0) (A B : Set (SkorokhodSpace K)),
          IsSkorokhodStoppingTime τ → IsStoppedPreEvent τ A → MeasurableSet B →
            P x (A ∩ {ω : SkorokhodSpace K | skorokhodShift (τ ω) ω ∈ B}) =
              ∫⁻ ω in A, P (ω (τ ω)) B ∂(P x)) ∧
        ∀ (α : ℝ), 0 < α → ∀ g : C(K, ℝ),
          Continuous (huntResolvent P α g) ∧
            kigamiResistanceENNReal (dist : K → K → ℝ) (huntResolvent P α g) < ⊤ ∧
            ∀ v : C(K, ℝ), kigamiResistanceENNReal (dist : K → K → ℝ) v < ⊤ →
              kigamiPolarizedEnergy (dist : K → K → ℝ) (huntResolvent P α g) v +
                  α * ∫ x, huntResolvent P α g x * v x ∂μ = ∫ x, g x * v x ∂μ ∧
                (kigamiResistanceENNReal (dist : K → K → ℝ) (huntResolvent P α g)).toReal +
                    α * ∫ x, (huntResolvent P α g x) ^ 2 ∂μ -
                    2 * ∫ x, g x * huntResolvent P α g x ∂μ +
                    α * ∫ x, (v x - huntResolvent P α g x) ^ 2 ∂μ ≤
                  (kigamiResistanceENNReal (dist : K → K → ℝ) v).toReal +
                    α * ∫ x, (v x) ^ 2 ∂μ - 2 * ∫ x, g x * v x ∂μ) := by
  rfl

/-- Every path law `P x` in an `IsResistanceHuntFamily` is a probability measure. -/
lemma IsResistanceHuntFamily.isProbabilityMeasure {K : Type*} [MetricSpace K] [MeasurableSpace K]
    {μ : Measure K} {P : K → Measure (SkorokhodSpace K)} (hP : IsResistanceHuntFamily μ P)
    (x : K) : IsProbabilityMeasure (P x) := (hP.1 x).1

/-- Every path law `P x` in an `IsResistanceHuntFamily` starts almost surely at `x`. -/
lemma IsResistanceHuntFamily.eval_zero_eq_one {K : Type*} [MetricSpace K] [MeasurableSpace K]
    {μ : Measure K} {P : K → Measure (SkorokhodSpace K)} (hP : IsResistanceHuntFamily μ P)
    (x : K) : P x {ω : SkorokhodSpace K | ω 0 = x} = 1 := (hP.1 x).2

/-- **Deterministic-time Markov property** deduced from strong-Markov compatibility in
`IsResistanceHuntFamily` at the constant stopping time `τ ≡ s`. -/
theorem IsResistanceHuntFamily.markov_shift_eq {K : Type*} [MetricSpace K] [MeasurableSpace K]
    {μ : Measure K} {P : K → Measure (SkorokhodSpace K)} (hP : IsResistanceHuntFamily μ P)
    (x : K) (s : ℝ≥0) {A B : Set (SkorokhodSpace K)}
    (hA : @MeasurableSet (SkorokhodSpace K) (skorokhodFiltration s) A) (hB : MeasurableSet B) :
    P x (A ∩ {ω : SkorokhodSpace K | skorokhodShift s ω ∈ B}) = ∫⁻ ω in A, P (ω s) B ∂(P x) :=
  hP.2.2.1 x (fun _ ↦ s) A B (isSkorokhodStoppingTime_const s)
    (isStoppedPreEvent_const_of_measurableSet hA) hB

/-- **Chapman–Kolmogorov transition identity** deduced from `IsResistanceHuntFamily` for any future
Borel path event `B` after horizon `s ≥ 0`. -/
theorem IsResistanceHuntFamily.chapman_kolmogorov {K : Type*} [MetricSpace K] [MeasurableSpace K]
    {μ : Measure K} {P : K → Measure (SkorokhodSpace K)} (hP : IsResistanceHuntFamily μ P)
    (x : K) (s : ℝ≥0) {B : Set (SkorokhodSpace K)} (hB : MeasurableSet B) :
    P x {ω : SkorokhodSpace K | skorokhodShift s ω ∈ B} = ∫⁻ ω, P (ω s) B ∂(P x) := by
  simpa [Measure.restrict_univ] using
    hP.markov_shift_eq x s (@MeasurableSet.univ _ (skorokhodFiltration s)) hB

private lemma eq_of_sq_integral_le_zero {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {u₁ u₂ : K → ℝ} (hu₁ : Continuous u₁) (hu₂ : Continuous u₂)
    (hle : ∫ x, (u₁ x - u₂ x) ^ 2 ∂μ ≤ 0) : u₁ = u₂ := by
  have hcont : Continuous (fun x ↦ (u₁ x - u₂ x) ^ 2) := (hu₁.sub hu₂).pow 2
  have hae : (fun x ↦ (u₁ x - u₂ x) ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp
      (le_antisymm hle (integral_nonneg fun _ ↦ sq_nonneg _))
  exact funext fun x ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp
    (congrFun ((hcont.ae_eq_iff_eq μ continuous_const).mp hae) x))

private lemma integrableOn_exp_neg_mul_Ici {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-α * t)) (Ici 0) ∧
      ∫ t in Ici (0 : ℝ), Real.exp (-α * t) = α⁻¹ := by
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ -α⁻¹ * Real.exp (-α * s)) (Real.exp (-α * t)) t := fun t _ ↦ by
    have hd := (((hasDerivAt_id t).const_mul (-α)).exp).const_mul (-α⁻¹)
    exact (show -α⁻¹ * (Real.exp (-α * t) * (-α * 1)) = Real.exp (-α * t) by
      field_simp [hα.ne']) ▸ hd
  have hlim : Tendsto (fun s : ℝ ↦ -α⁻¹ * Real.exp (-α * s)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun s : ℝ ↦ -α * s) atTop atBot := by
      simpa only [Function.comp_def, id_eq, neg_mul] using
        tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hα)
    simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul (-α⁻¹)
  have hi_Ioi : IntegrableOn (fun t : ℝ ↦ Real.exp (-α * t)) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg
      (hderiv 0 (mem_Ici.mpr le_rfl)).continuousAt.continuousWithinAt
      (fun t ht ↦ hderiv t (mem_Ici.mpr ht.le)) (fun _ _ ↦ (Real.exp_pos _).le) hlim
  refine ⟨hi_Ioi.congr_set_ae Ioi_ae_eq_Ici.symm, ?_⟩
  rw [setIntegral_congr_set Ioi_ae_eq_Ici.symm,
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hi_Ioi hlim]; simp

private lemma integrableOn_exp_mul_bdd {α M : ℝ} (hα : 0 < α) {f : ℝ → ℝ}
    (hf : Measurable f) (hb : ∀ t : ℝ, 0 ≤ t → |f t| ≤ M) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-α * t) * f t) (Ici 0) := by
  refine Integrable.mono' ((integrableOn_exp_neg_mul_Ici hα).1.const_mul M)
    (((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
      hf).aestronglyMeasurable.restrict) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hb t (mem_Ici.mp ht)) (Real.exp_pos _).le

private lemma eq_zero_of_laplace_eq_zero {h : ℝ≥0 → ℝ} (hrc : IsRightContinuous h)
    (hmeas : Measurable h) {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ s : ℝ≥0, |h s| ≤ M)
    (hlap : ∀ α : ℝ, 0 < α →
      ∫ t in Ici (0 : ℝ), Real.exp (-α * t) * h (Real.toNNReal t) = 0) :
    ∀ t₀ : ℝ≥0, h t₀ = 0 := by
  have hpos_false : ∀ {f : ℝ≥0 → ℝ}, IsRightContinuous f → Measurable f → (∀ s, |f s| ≤ M) →
      (∀ α : ℝ, 0 < α → ∫ t in Ici (0 : ℝ), Real.exp (-α * t) * f (Real.toNNReal t) = 0) →
      ∀ t₀ : ℝ≥0, ¬ (0 < f t₀) := by
    intro f hfrc hfmeas hfbdd hflap t₀ hft₀
    have hpoly : ∀ p : Polynomial ℝ,
        IntegrableOn (fun t : ℝ ↦
          Polynomial.eval (Real.exp (-t)) p * (Real.exp (-t) * f t.toNNReal)) (Ici 0) ∧
        ∫ t in Ici (0 : ℝ),
          Polynomial.eval (Real.exp (-t)) p * (Real.exp (-t) * f t.toNNReal) = 0 := fun p ↦ by
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
        refine ⟨by convert hp.1.add hq.1 using 1; ext t; simp [Polynomial.eval_add, add_mul], ?_⟩
        simp_rw [Polynomial.eval_add, add_mul]; rw [integral_add hp.1 hq.1, hp.2, hq.2, add_zero]
      | monomial n c =>
        simp only [Polynomial.eval_monomial]
        have heq : (fun t : ℝ ↦ c * (Real.exp (-t)) ^ n * (Real.exp (-t) * f t.toNNReal)) =
            fun t : ℝ ↦ c * (Real.exp (-((n : ℝ) + 1) * t) * f t.toNNReal) := by
          ext t; rw [← Real.exp_nat_mul, mul_assoc c, ← mul_assoc (Real.exp _), ← Real.exp_add]
          ring_nf
        rw [heq]
        have hi := integrableOn_exp_mul_bdd (α := (n : ℝ) + 1) (by positivity)
          (hfmeas.comp continuous_real_toNNReal.measurable) fun _ _ ↦ hfbdd _
        exact ⟨hi.const_mul c,
          by rw [integral_const_mul, hflap ((n : ℝ) + 1) (by positivity), mul_zero]⟩
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hfrc t₀) (f t₀ / 2) (half_pos hft₀)
    let a : ℝ := Real.exp (-((t₀ : ℝ) + δ)); let b : ℝ := Real.exp (-(t₀ : ℝ))
    let c : ℝ := Real.exp (-((t₀ : ℝ) + δ / 2)); let r : ℝ := min (c - a) (b - c)
    have hac : a < c := Real.exp_lt_exp.mpr (by linarith)
    have hcb : c < b := Real.exp_lt_exp.mpr (by linarith)
    have hr_pos : 0 < r := lt_min (sub_pos.mpr hac) (sub_pos.mpr hcb)
    let φ : ℝ → ℝ := fun u ↦ max 0 (1 - |u - c| / r)
    have hφ_cont : Continuous φ := by unfold φ; fun_prop
    have hφ_nonneg : ∀ u, 0 ≤ φ u := fun _ ↦ le_max_left _ _
    have hφ_le_one : ∀ u, φ u ≤ 1 := fun _ ↦
      max_le zero_le_one (sub_le_self 1 (div_nonneg (abs_nonneg _) hr_pos.le))
    have hφ_supp : ∀ u, u ≤ a ∨ b ≤ u → φ u = 0 := fun u hu ↦ by
      have hge : r ≤ |u - c| := by
        rcases hu with h1 | h2
        · rw [abs_of_nonpos (by linarith)]; linarith [min_le_left (c - a) (b - c)]
        · rw [abs_of_nonneg (by linarith)]; linarith [min_le_right (c - a) (b - c)]
      exact max_eq_left (sub_nonpos.mpr ((one_le_div hr_pos).mpr hge))
    let g : ℝ → ℝ := fun t ↦ φ (Real.exp (-t)) * (Real.exp (-t) * f t.toNNReal)
    obtain ⟨hexp1, hexp1_int⟩ := integrableOn_exp_neg_mul_Ici (α := 1) zero_lt_one
    have hexp1' : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ici 0) := by simpa using hexp1
    have hexp1_eq : ∫ t in Ici (0 : ℝ), Real.exp (-t) = 1 := by simpa using hexp1_int
    have hg_int : IntegrableOn g (Ici 0) := by
      have hi := integrableOn_exp_mul_bdd (f := fun t ↦ φ (Real.exp (-t)) * f t.toNNReal)
        (α := 1) (M := M) zero_lt_one
        ((hφ_cont.measurable.comp (Real.measurable_exp.comp measurable_neg)).mul
          (hfmeas.comp continuous_real_toNNReal.measurable)) fun t _ ↦ by
        rw [abs_mul, abs_of_nonneg (hφ_nonneg _)]
        exact (mul_le_mul (hφ_le_one _) (hfbdd _) (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
      exact hi.congr_fun (fun t _ ↦ by simp only [g, neg_one_mul]; ring) measurableSet_Ici
    have hg_le : ∫ t in Ici (0 : ℝ), g t ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]; let η : ℝ := ε / (M + 1)
      have hη : 0 < η := div_pos hε (by linarith)
      obtain ⟨p, hp_near⟩ := exists_polynomial_near_of_continuousOn 0 1 φ hφ_cont.continuousOn η hη
      rw [show ∫ t in Ici (0 : ℝ), g t = ∫ t in Ici (0 : ℝ),
          (g t - Polynomial.eval (Real.exp (-t)) p * (Real.exp (-t) * f t.toNNReal)) by
        rw [integral_sub hg_int (hpoly p).1, (hpoly p).2, sub_zero]]
      have hsub_le : ∀ t ∈ Ici (0 : ℝ),
          |g t - Polynomial.eval (Real.exp (-t)) p * (Real.exp (-t) * f t.toNNReal)| ≤
            (η * M) * Real.exp (-t) := fun t ht ↦ by
        have hmem : Real.exp (-t) ∈ Icc (0 : ℝ) 1 :=
          ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [mem_Ici.mp ht])⟩
        have hnear : |φ (Real.exp (-t)) - Polynomial.eval (Real.exp (-t)) p| ≤ η := by
          rw [abs_sub_comm]; exact (hp_near _ hmem).le
        dsimp only [g]; rw [← sub_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_mul hnear (mul_le_mul_of_nonneg_left (hfbdd _) (Real.exp_pos _).le)
          (by positivity) hη.le).trans_eq (by ring)
      exact (integral_mono (hg_int.sub (hpoly p).1) (hg_int.sub (hpoly p).1).abs
        fun _ ↦ le_abs_self _).trans ((setIntegral_mono_on (hg_int.sub (hpoly p).1).abs
          (hexp1'.const_mul (η * M)) measurableSet_Ici hsub_le).trans
          (by rw [integral_const_mul, hexp1_eq, mul_one]; dsimp [η]
              rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith))
    have hf_on_Ioo : ∀ {t : ℝ}, 0 ≤ t → (t₀ : ℝ) < t → t < (t₀ : ℝ) + δ →
        f t₀ / 2 ≤ f t.toNNReal := fun {t} ht0 h1 h2 ↦ by
      have ht_nn : t₀ < t.toNNReal := by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal t ht0]; exact h1
      have hdist : dist t.toNNReal t₀ < δ := by
        rw [NNReal.dist_eq, Real.coe_toNNReal t ht0, abs_of_pos (sub_pos.mpr h1)]; linarith
      have := hδ ht_nn hdist; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).1]
    have hg_nonneg : ∀ t ∈ Ici (0 : ℝ), 0 ≤ g t := fun t ht ↦ by
      dsimp only [g]
      by_cases h1 : t ≤ (t₀ : ℝ)
      · rw [hφ_supp _ (Or.inr (Real.exp_le_exp.mpr (neg_le_neg h1))), zero_mul]
      · by_cases h2 : (t₀ : ℝ) + δ ≤ t
        · rw [hφ_supp _ (Or.inl (Real.exp_le_exp.mpr (neg_le_neg h2))), zero_mul]
        · push Not at h1 h2
          exact mul_nonneg (hφ_nonneg _) (mul_nonneg (Real.exp_pos _).le
            (by linarith [hf_on_Ioo (mem_Ici.mp ht) h1 h2]))
    let tStar : ℝ := (t₀ : ℝ) + δ / 2
    have hcont_comp : Continuous (fun t : ℝ ↦ φ (Real.exp (-t))) := by fun_prop
    obtain ⟨ρ, hρ_pos, hρ⟩ :=
      Metric.continuousAt_iff.mp (hcont_comp.continuousAt (x := tStar)) (1 / 2) (by norm_num)
    let η₀ : ℝ := min (ρ / 2) (δ / 4)
    have hη₀_pos : 0 < η₀ := lt_min (half_pos hρ_pos) (by positivity)
    let J : Set ℝ := Icc (tStar - η₀) (tStar + η₀)
    have hJ_sub : J ⊆ Ici 0 := fun t ht ↦ mem_Ici.mpr <| by
      dsimp [J, tStar] at ht; linarith [ht.1, NNReal.coe_nonneg t₀, min_le_right (ρ / 2) (δ / 4)]
    let κ : ℝ := (1 / 2) * (Real.exp (-(tStar + η₀)) * (f t₀ / 2))
    have _hκ_pos : 0 < κ := by positivity
    have hg_J : ∀ t ∈ J, κ ≤ g t := fun t ht ↦ by
      have hdt : dist t tStar < ρ := by
        rw [Real.dist_eq]
        have : |t - tStar| ≤ η₀ := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        linarith [min_le_left (ρ / 2) (δ / 4)]
      have hφ_t : 1 / 2 ≤ φ (Real.exp (-t)) := by
        have := hρ hdt; simp only [φ, c, tStar, sub_self, abs_zero, zero_div, sub_zero,
          max_eq_right zero_le_one, Real.dist_eq] at this
        linarith [(abs_lt.mp this).1]
      have hηδ : η₀ ≤ δ / 4 := min_le_right _ _
      exact mul_le_mul hφ_t (mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg ht.2))
        (hf_on_Ioo (mem_Ici.mp (hJ_sub ht)) (by dsimp [J, tStar] at ht; linarith [ht.1])
          (by dsimp [J, tStar] at ht; linarith [ht.2]))
        (by positivity) (Real.exp_pos _).le) (by positivity) (hφ_nonneg _)
    have h1 : ∫ _t in J, κ ≤ ∫ t in J, g t :=
      setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        (hg_int.mono_set hJ_sub) measurableSet_Icc hg_J
    have h2 : 0 < ∫ _t in J, κ := by
      rw [setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le (by linarith : tStar - η₀ ≤ tStar + η₀),
        show tStar + η₀ - (tStar - η₀) = 2 * η₀ by ring]; positivity
    have h3 : ∫ t in J, g t ≤ ∫ t in Ici (0 : ℝ), g t :=
      setIntegral_mono_set hg_int (ae_restrict_of_forall_mem measurableSet_Ici hg_nonneg)
        (Eventually.of_forall hJ_sub)
    linarith
  intro t₀; by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hpos_false (f := fun s ↦ -h s) (IsRightContinuous.continuous_comp hrc continuous_neg)
      hmeas.neg (fun s ↦ (abs_neg (h s)).trans_le (hbdd s))
      (fun α hα ↦ by simp_rw [mul_neg]; rw [integral_neg, hlap α hα, neg_zero]) t₀ (neg_pos.mpr hlt)
  · exact hpos_false hrc hmeas hbdd hlap t₀ hgt

/-- **Uniqueness of the associated resistance Hunt process family**: on any compact metric Borel
space `(K, d)` equipped with a finite Borel measure `μ` of full support (`[μ.IsOpenPosMeasure]`),
there is at most one family `P : K → Measure (SkorokhodSpace K)` satisfying
`IsResistanceHuntFamily μ P`. -/
theorem isResistanceHuntFamily_unique {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] {P₁ P₂ : K → Measure (SkorokhodSpace K)}
    (hP₁ : IsResistanceHuntFamily μ P₁) (hP₂ : IsResistanceHuntFamily μ P₂) :
    P₁ = P₂ := by
  rcases isEmpty_or_nonempty K with _ | _hNE
  · exact funext fun x ↦ isEmptyElim x
  have : ∀ x : K, IsProbabilityMeasure (P₁ x) := hP₁.isProbabilityMeasure
  have : ∀ x : K, IsProbabilityMeasure (P₂ x) := hP₂.isProbabilityMeasure
  have hres_eq : ∀ (α : ℝ), 0 < α → ∀ g : C(K, ℝ),
      huntResolvent P₁ α g = huntResolvent P₂ α g := fun α hα g ↦ by
    obtain ⟨hu₁_cont, hu₁_fin, hu₁_var⟩ := hP₁.2.2.2 α hα g
    obtain ⟨hu₂_cont, hu₂_fin, hu₂_var⟩ := hP₂.2.2.2 α hα g
    have hv₁ := (hu₁_var ⟨huntResolvent P₂ α g, hu₂_cont⟩ hu₂_fin).2
    have hv₂ := (hu₂_var ⟨huntResolvent P₁ α g, hu₁_cont⟩ hu₁_fin).2
    dsimp only [ContinuousMap.coe_mk] at hv₁ hv₂
    rw [show (∫ x, (huntResolvent P₂ α g x - huntResolvent P₁ α g x) ^ 2 ∂μ) =
        ∫ x, (huntResolvent P₁ α g x - huntResolvent P₂ α g x) ^ 2 ∂μ from
      integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)] at hv₁
    exact eq_of_sq_integral_le_zero μ hu₁_cont hu₂_cont
      (nonpos_of_mul_nonpos_right (a := 2 * α) (by linarith) (by positivity))
  have hsemigroup_eq : ∀ (x : K) (t : ℝ≥0) (g : C(K, ℝ)),
      ∫ ω : SkorokhodSpace K, g (ω t) ∂(P₁ x) = ∫ ω : SkorokhodSpace K, g (ω t) ∂(P₂ x) := by
    intro x t₀ g
    obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn g.continuous.continuousOn
    let M : ℝ := max M₀ 0
    have hg_bdd : ∀ y : K, |g y| ≤ M := fun y ↦ by
      simpa only [Real.norm_eq_abs] using (hM₀ y (mem_univ y)).trans (le_max_left _ _)
    let I₁ : ℝ≥0 → ℝ := fun s ↦ ∫ ω : SkorokhodSpace K, g (ω s) ∂(P₁ x)
    let I₂ : ℝ≥0 → ℝ := fun s ↦ ∫ ω : SkorokhodSpace K, g (ω s) ∂(P₂ x)
    have hrc_of : ∀ (P : K → Measure (SkorokhodSpace K)), IsProbabilityMeasure (P x) →
        IsRightContinuous (fun s : ℝ≥0 ↦ ∫ ω : SkorokhodSpace K, g (ω s) ∂(P x)) :=
      fun P _ s₀ ↦ Filter.tendsto_iff_seq_tendsto.mpr fun u hu_nhdsGT ↦
        tendsto_integral_of_dominated_convergence (fun _ ↦ M)
          (fun n ↦ (g.continuous.measurable.comp
            (measurable_eval_of_secondCountable (u n))).aestronglyMeasurable) (integrable_const M)
          (fun n ↦ Eventually.of_forall fun ω ↦ Real.norm_eq_abs _ ▸ hg_bdd (ω (u n)))
          (Eventually.of_forall fun ω ↦ g.continuous.continuousAt.tendsto.comp
            ((ω.isRightContinuous s₀).tendsto.comp hu_nhdsGT))
    have hrc₁ : IsRightContinuous I₁ := hrc_of P₁ inferInstance
    have hrc₂ : IsRightContinuous I₂ := hrc_of P₂ inferInstance
    have hmeas₁ : Measurable I₁ := (stronglyMeasurable_of_isRightContinuous hrc₁).measurable
    have hmeas₂ : Measurable I₂ := (stronglyMeasurable_of_isRightContinuous hrc₂).measurable
    have hbdd_of : ∀ (P : K → Measure (SkorokhodSpace K)), IsProbabilityMeasure (P x) →
        ∀ s : ℝ≥0, |∫ ω : SkorokhodSpace K, g (ω s) ∂(P x)| ≤ M := fun P _ s ↦ by
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_of_norm_le_const (Eventually.of_forall fun ω ↦
        Real.norm_eq_abs _ ▸ hg_bdd (ω s))).trans_eq (by simp)
    have hlap_diff : ∀ α : ℝ, 0 < α →
        ∫ t in Ici (0 : ℝ), Real.exp (-α * t) * (I₁ t.toNNReal - I₂ t.toNNReal) = 0 := fun α hα ↦ by
      have hi₁ := integrableOn_exp_mul_bdd (f := fun t ↦ I₁ t.toNNReal) hα
        (hmeas₁.comp continuous_real_toNNReal.measurable) fun _ _ ↦ hbdd_of P₁ inferInstance _
      have hi₂ := integrableOn_exp_mul_bdd (f := fun t ↦ I₂ t.toNNReal) hα
        (hmeas₂.comp continuous_real_toNNReal.measurable) fun _ _ ↦ hbdd_of P₂ inferInstance _
      simp_rw [mul_sub]; rw [integral_sub hi₁ hi₂]
      exact sub_eq_zero.mpr (congrFun (hres_eq α hα g) x)
    exact sub_eq_zero.mp (eq_zero_of_laplace_eq_zero (h := fun s ↦ I₁ s - I₂ s) (M := 2 * M)
      (hrc₁.sub hrc₂) (hmeas₁.sub hmeas₂) (mul_nonneg zero_le_two (le_max_right M₀ 0))
      (fun s ↦ (abs_sub (I₁ s) (I₂ s)).trans (by
        linarith [hbdd_of P₁ inferInstance s, hbdd_of P₂ inferInstance s])) hlap_diff t₀)
  have hmap_eval_eq : ∀ (x : K) (t : ℝ≥0),
      (P₁ x).map (fun ω : SkorokhodSpace K ↦ ω t) =
        (P₂ x).map (fun ω : SkorokhodSpace K ↦ ω t) := fun x t ↦ by
    have hm : Measurable (fun ω : SkorokhodSpace K ↦ ω t) := measurable_eval_of_secondCountable t
    have : IsProbabilityMeasure ((P₁ x).map (fun ω : SkorokhodSpace K ↦ ω t)) :=
      ⟨by rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]⟩
    have : IsProbabilityMeasure ((P₂ x).map (fun ω : SkorokhodSpace K ↦ ω t)) :=
      ⟨by rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]⟩
    refine MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
    rw [integral_map hm.aemeasurable f.continuous.aestronglyMeasurable,
      integral_map hm.aemeasurable f.continuous.aestronglyMeasurable]
    exact hsemigroup_eq x t f.toContinuousMap
  have hrect_eq : ∀ (m : ℕ) (x : K) (t : Fin m → ℝ≥0), Monotone t →
      ∀ (E : Fin m → Set K), (∀ i, MeasurableSet (E i)) →
        P₁ x (⋂ i : Fin m, {ω : SkorokhodSpace K | ω (t i) ∈ E i}) =
          P₂ x (⋂ i : Fin m, {ω : SkorokhodSpace K | ω (t i) ∈ E i}) := by
    intro m; induction m with
    | zero => intro x _ _ _ _; simp
    | succ m ih =>
      intro x t ht E hE
      let s : ℝ≥0 := t 0; let A : Set (SkorokhodSpace K) := {ω | ω s ∈ E 0}
      let B : Set (SkorokhodSpace K) :=
        ⋂ j : Fin m, {ω : SkorokhodSpace K | ω (t j.succ - s) ∈ E j.succ}
      have hA_filt : @MeasurableSet (SkorokhodSpace K) (skorokhodFiltration s) A := by
        rw [skorokhodFiltration_def]
        exact le_iSup₂ (f := fun (r : ℝ≥0) (_ : r ≤ s) ↦
          MeasurableSpace.comap (fun ω : SkorokhodSpace K ↦ ω r) inferInstance) s le_rfl
          A ⟨E 0, hE 0, rfl⟩
      have hB_meas : MeasurableSet B := MeasurableSet.iInter fun j ↦
        (hE j.succ).preimage (measurable_eval_of_secondCountable (t j.succ - s))
      have hset_eq : (⋂ i : Fin (m + 1), {ω : SkorokhodSpace K | ω (t i) ∈ E i}) =
          A ∩ {ω : SkorokhodSpace K | skorokhodShift s ω ∈ B} := by
        ext ω; simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq, Fin.forall_fin_succ, A, B,
          skorokhodShift_apply]
        exact and_congr_right fun _ ↦ forall_congr' fun j ↦ by
          rw [add_tsub_cancel_of_le (ht (Fin.zero_le j.succ))]
      have ht' : Monotone (fun j : Fin m ↦ t j.succ - s) :=
        fun _ _ hj ↦ tsub_le_tsub_right (ht (Fin.succ_le_succ_iff.mpr hj)) s
      rw [hset_eq, hP₁.markov_shift_eq x s hA_filt hB_meas,
        hP₂.markov_shift_eq x s hA_filt hB_meas,
        show (∫⁻ ω in A, P₁ (ω s) B ∂(P₁ x)) = ∫⁻ ω in A, P₂ (ω s) B ∂(P₁ x) from
          lintegral_congr fun ω ↦
            ih (ω s) (fun j ↦ t j.succ - s) ht' (fun j ↦ E j.succ) (fun j ↦ hE j.succ)]
      let ψ : K → ℝ≥0∞ := (E 0).indicator (fun y ↦ P₂ y B)
      have hψ_meas : Measurable ψ := (hP₂.2.1 B hB_meas).indicator (hE 0)
      have hA_meas : MeasurableSet A := (hE 0).preimage (measurable_eval_of_secondCountable s)
      have hl : ∀ (P : K → Measure (SkorokhodSpace K)), (∫⁻ ω in A, P₂ (ω s) B ∂(P x)) =
          ∫⁻ y, ψ y ∂((P x).map (fun ω : SkorokhodSpace K ↦ ω s)) := fun P ↦ by
        rw [← lintegral_indicator hA_meas,
          lintegral_map hψ_meas (measurable_eval_of_secondCountable s)]
        exact lintegral_congr fun ω ↦ by by_cases hω : ω s ∈ E 0 <;> simp [A, ψ, hω]
      rw [hl P₁, hl P₂, hmap_eval_eq x s]
  funext x
  refine ext_of_generate_finite (finDimRectCylinders (fun (ω : SkorokhodSpace K) t ↦ ω t))
    ((instMeasurableSpace_eq_cylindricalSigmaAlgebra.trans (cylindricalSigmaAlgebra_def K)).trans
      (generateFrom_finDimRectCylinders_eq_iSup _).symm)
    (isPiSystem_finDimRectCylinders _) ?_ (by simp)
  intro _ hs; rw [finDimRectCylinders_def] at hs; rcases hs with ⟨m, t, E, ht, hE, rfl⟩
  exact hrect_eq m x t ht E hE

end KigamiResistanceMetric

/-! ### Section 2: Scaling Invariance, Base Cases, and Finite-Graph VSRW Generator -/

section ScalingAndVSRW

/-- Scaling conductances by `r : ℝ≥0` scales `networkDirichlet` by `(r : ℝ)`. -/
lemma networkDirichlet_smul_conductance {V : Type*} [Fintype V] (r : ℝ≥0) (c : V → V → ℝ≥0)
    (f g : V → ℝ) :
    networkDirichlet (r • c) f g = (r : ℝ) * networkDirichlet c f g := by
  rw [networkDirichlet_def, networkDirichlet_def]
  have hsum : (∑ x : V, ∑ y : V, (((r • c) x y : ℝ≥0) : ℝ) * (f x - f y) * (g x - g y)) =
      (r : ℝ) * ∑ x : V, ∑ y : V, (c x y : ℝ) * (f x - f y) * (g x - g y) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]; ring
  rw [hsum]; ring

/-- Scaling conductances by `r : ℝ≥0` scales `networkEnergy` by `(r : ℝ)`. -/
lemma networkEnergy_smul_conductance {V : Type*} [Fintype V] (r : ℝ≥0) (c : V → V → ℝ≥0)
    (f : V → ℝ) : networkEnergy (r • c) f = (r : ℝ) * networkEnergy c f := by
  rw [networkEnergy_def, networkEnergy_def]; exact networkDirichlet_smul_conductance r c f f

/-- Scaling conductances by `r : ℝ≥0` scales `effectiveConductance` by `(r : ℝ)`. -/
lemma effectiveConductance_smul_conductance {V : Type*} [Fintype V] (r : ℝ≥0) (c : V → V → ℝ≥0)
    (A B : Set V) :
    effectiveConductance (r • c) A B = (r : ℝ) * effectiveConductance c A B := by
  rw [effectiveConductance_def, effectiveConductance_def]
  set S := networkEnergy c '' voltageSet A B
  have himg : networkEnergy (r • c) '' voltageSet A B = ((r : ℝ) * ·) '' S := by
    ext y; simp only [S, mem_image, exists_exists_and_eq_and, networkEnergy_smul_conductance]
  rw [himg]
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  · rcases eq_or_lt_of_le (r.2 : (0 : ℝ) ≤ r) with hr0 | hr_pos
    · have hr0' : (r : ℝ) = 0 := hr0.symm
      have hconst : ((r : ℝ) * ·) '' S = {0} := by
        ext y; rw [hr0', mem_image, mem_singleton_iff]
        exact ⟨fun ⟨_, _, hy⟩ ↦ by linarith, fun hy ↦ ⟨hS.some, hS.some_mem, by linarith⟩⟩
      rw [hconst, csInf_singleton, hr0', zero_mul]
    · have h0S : ∀ x ∈ S, 0 ≤ x := by rintro _ ⟨f, _, rfl⟩; exact networkEnergy_nonneg c f
      have hbS : BddBelow S := ⟨0, h0S⟩
      have hbImg : BddBelow (((r : ℝ) * ·) '' S) :=
        ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact mul_nonneg r.2 (h0S x hx)⟩
      refine le_antisymm ((div_le_iff₀' hr_pos).mp
        (le_csInf hS fun x hx ↦ (div_le_iff₀' hr_pos).mpr (csInf_le hbImg ⟨x, hx, rfl⟩)))
        (le_csInf (hS.image _) ?_)
      rintro _ ⟨x, hx, rfl⟩; exact mul_le_mul_of_nonneg_left (csInf_le hbS hx) r.2

/-- Scaling conductances by `r : ℝ≥0` scales `effectiveResistance` by `(r : ℝ)⁻¹`. -/
lemma effectiveResistance_smul_conductance {V : Type*} [Fintype V] (r : ℝ≥0) (c : V → V → ℝ≥0)
    (a b : V) : effectiveResistance (r • c) a b = (r : ℝ)⁻¹ * effectiveResistance c a b := by
  rw [effectiveResistance_def, effectiveResistance_def, effectiveConductance_smul_conductance,
    mul_inv]

/-- **Scaling invariance of Kigami resistance metrics**: if `IsKigamiResistanceMetric R` and
`0 < α`, then `fun x y ↦ α * R x y` is also a Kigami resistance metric (with trace weights scaled
by `α⁻¹`). -/
theorem IsKigamiResistanceMetric.const_mul {K : Type*} {R : K → K → ℝ}
    (hR : IsKigamiResistanceMetric R) {α : ℝ} (hα : 0 < α) :
    IsKigamiResistanceMetric (fun x y ↦ α * R x y) := by
  refine ⟨fun x ↦ by simp [hR.1 x], fun x y ↦ by simp [hR.2.1 x y],
    fun x y hxy ↦ mul_pos hα (hR.2.2.1 x y hxy), fun A hA ↦ ?_⟩
  obtain ⟨w₀, ⟨hw₀_zero, hw₀_eff⟩, hw₀_uniq⟩ := hR.2.2.2 A hA
  let r : ℝ≥0 := ⟨α⁻¹, inv_nonneg.mpr hα.le⟩
  have hr_coe : (r : ℝ) = α⁻¹ := rfl
  refine ⟨r • w₀, ⟨hw₀_zero.smul r, fun a b hab ↦ ?_⟩, fun w' ⟨hw'_zero, hw'_eff⟩ ↦ ?_⟩
  · obtain ⟨hc_pos, hreq⟩ := hw₀_eff a b hab
    exact ⟨by rw [effectiveConductance_smul_conductance]; exact mul_pos (inv_pos.mpr hα) hc_pos,
      by dsimp only; rw [effectiveResistance_smul_conductance, hr_coe, inv_inv, hreq]⟩
  · let s : ℝ≥0 := ⟨α, hα.le⟩
    have hs_coe : (s : ℝ) = α := rfl
    have hsw' : s • w' = w₀ := hw₀_uniq (s • w') ⟨hw'_zero.smul s, fun a b hab ↦ by
      obtain ⟨hc'_pos, hr'_eq⟩ := hw'_eff a b hab
      refine ⟨by rw [effectiveConductance_smul_conductance, hs_coe]; exact mul_pos hα hc'_pos, ?_⟩
      rw [effectiveResistance_smul_conductance, hs_coe]
      have hmul := congrArg (α⁻¹ * ·) hr'_eq; dsimp only at hmul
      rwa [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul] at hmul⟩
    funext a b; apply NNReal.coe_injective
    have hab_eq := congrArg NNReal.toReal (congrFun (congrFun hsw' a) b)
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, hr_coe, hs_coe] at hab_eq ⊢
    rw [← hab_eq, ← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]

/-- **Two-point base case (`Fin 2`)**: for every `r > 0`, the metric kernel assigning distance `r`
between `0` and `1` on `Fin 2` satisfies `IsKigamiResistanceMetric` under standard Lean axioms. -/
theorem isKigamiResistanceMetric_twoPoint {r : ℝ} (hr : 0 < r) :
    IsKigamiResistanceMetric (fun i j : Fin 2 ↦ if i = j then 0 else r) := by
  refine ⟨fun i ↦ by simp, fun i j ↦ by by_cases h : i = j <;> simp [h, eq_comm],
    fun i j hij ↦ by simp [hij, hr], fun A hA ↦ ?_⟩
  by_cases hcard : A.card = 1
  · refine ⟨0, ⟨⟨isConductanceNetwork_iff.mpr fun _ _ ↦ rfl, fun _ ↦ rfl⟩,
      fun a b hab ↦ ?_⟩, fun w ⟨hw_zero, _⟩ ↦ ?_⟩
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
      have ha : a.1 = x := Finset.mem_singleton.mp (hx ▸ a.2)
      have hb : b.1 = x := Finset.mem_singleton.mp (hx ▸ b.2)
      exact (hab (Subtype.ext (ha.trans hb.symm))).elim
    · funext a b; obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
      have ha : a.1 = x := Finset.mem_singleton.mp (hx ▸ a.2)
      have hb : b.1 = x := Finset.mem_singleton.mp (hx ▸ b.2)
      exact Subtype.ext (ha.trans hb.symm) ▸ hw_zero.2 a
  · have hA_univ : A = Finset.univ := by
      have hpos : 0 < A.card := Finset.card_pos.mpr hA
      have hle : A.card ≤ 2 := (Finset.card_le_univ A).trans_eq (Fintype.card_fin 2)
      exact Finset.eq_univ_of_card A (show A.card = 2 by omega)
    subst hA_univ
    let c₀ : ℝ≥0 := ⟨r⁻¹, inv_nonneg.mpr hr.le⟩
    have hc₀ : (c₀ : ℝ) = r⁻¹ := rfl
    let w₀ : ↥(Finset.univ : Finset (Fin 2)) → ↥(Finset.univ : Finset (Fin 2)) → ℝ≥0 :=
      fun a b ↦ if a = b then 0 else c₀
    have heff_energy : ∀ (w : ↥(Finset.univ : Finset (Fin 2)) →
        ↥(Finset.univ : Finset (Fin 2)) → ℝ≥0), IsZeroDiagConductance w →
        ∀ a b : ↥(Finset.univ : Finset (Fin 2)), a ≠ b →
          effectiveConductance w {a} {b} = (w a b : ℝ) := fun w hw a b hab ↦ by
      have hvolt : ∀ f ∈ voltageSet ({a} : Set ↥(Finset.univ : Finset (Fin 2))) {b},
          networkEnergy w f = (w a b : ℝ) := fun f hf ↦ by
        rw [mem_voltageSet_iff] at hf
        have huniv : (Finset.univ : Finset ↥(Finset.univ : Finset (Fin 2))) = {a, b} := by
          ext ⟨u, _⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          rcases a with ⟨a, _⟩; rcases b with ⟨b, _⟩
          fin_cases u <;> fin_cases a <;> fin_cases b <;> simp at hab ⊢
        rw [networkEnergy_def, networkDirichlet_def, huniv, Finset.sum_pair hab,
          Finset.sum_pair hab, Finset.sum_pair hab, hw.2 a, hw.2 b, hw.1.symm b a,
          hf.1 a (mem_singleton a), hf.2 b (mem_singleton b)]; simp only [NNReal.coe_zero]; ring
      rw [effectiveConductance_def]
      obtain ⟨f₀, hf₀⟩ := voltageSet_nonempty (Set.disjoint_singleton.mpr hab)
      have himg : networkEnergy w '' voltageSet ({a} : Set ↥(Finset.univ : Finset (Fin 2))) {b} =
          {(w a b : ℝ)} := by
        ext y; simp only [mem_image, mem_singleton_iff]
        exact ⟨fun ⟨f, hf, hfy⟩ ↦ hfy.symm.trans (hvolt f hf),
          fun hy ↦ ⟨f₀, hf₀, (hvolt f₀ hf₀).trans hy.symm⟩⟩
      rw [himg, csInf_singleton]
    have hw₀_zero : IsZeroDiagConductance w₀ :=
      ⟨isConductanceNetwork_iff.mpr fun x y ↦ by by_cases h : x = y <;> simp [w₀, h, eq_comm],
        fun x ↦ by simp [w₀]⟩
    refine ⟨w₀, ⟨hw₀_zero, fun a b hab ↦ ?_⟩, fun w ⟨hw_zero, hw_eff⟩ ↦ ?_⟩
    · have heff := heff_energy w₀ hw₀_zero a b hab
      have hab_val : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
      have hwab : (w₀ a b : ℝ) = r⁻¹ := by simp [w₀, hab, hc₀]
      exact ⟨by rw [heff, hwab]; exact inv_pos.mpr hr,
        by simp only [hab_val, ↓reduceIte, effectiveResistance_def, heff, hwab, inv_inv]⟩
    · funext a b; by_cases hab : a = b
      · subst hab; simp [w₀, hw_zero.2 a]
      · obtain ⟨_, hreq⟩ := hw_eff a b hab
        have hab_val : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
        simp only [hab_val, ↓reduceIte, effectiveResistance_def,
          heff_energy w hw_zero a b hab] at hreq
        apply NNReal.coe_injective; simpa [w₀, hab, hc₀] using (congrArg Inv.inv hreq).symm

/-- **Sharpness witness**: any kernel `R : K → K → ℝ` taking a nonpositive value `R x y ≤ 0` at
distinct points `x ≠ y` fails `IsKigamiResistanceMetric`. -/
theorem not_isKigamiResistanceMetric_of_nonpos_offDiag {K : Type*} {R : K → K → ℝ} {x y : K}
    (hxy : x ≠ y) (hle : R x y ≤ 0) : ¬ IsKigamiResistanceMetric R :=
  fun hR ↦ (hR.2.2.1 x y hxy).not_ge hle

/-- **Finite-graph VSRW resolvent identity**: on a finite simple graph `G : SimpleGraph V` equipped
with scaled unit conductances `q • G.unitConductance` (`q > 0`) and uniform vertex measure
`μ = β • Measure.count` (`β > 0`), the Dirichlet resolvent pairing
`networkDirichlet (q • G.unitConductance) u v + α * ∑ x, β * u x * v x = ∑ x, β * g x * v x` holds
for all `v : V → ℝ` if and only if `u` solves the rate-`b` (`b = q / β`) VSRW generator equation
`α * u x - b * ∑ y, (G.unitConductance x y : ℝ) * (u y - u x) = g x` for every `x : V`. -/
theorem finite_graph_dirichlet_resolvent_iff_vsrw {V : Type*} [Fintype V]
    (G : SimpleGraph V) {q β α : ℝ} (hq : 0 < q) (hβ : 0 < β) (u g : V → ℝ) :
    let qNN : ℝ≥0 := ⟨q, hq.le⟩
    (∀ v : V → ℝ,
      networkDirichlet (qNN • G.unitConductance) u v +
        α * (∑ x : V, β * u x * v x) = ∑ x : V, β * g x * v x) ↔
      ∀ x : V,
        α * u x - (q / β) * (∑ y : V, (G.unitConductance x y : ℝ) * (u y - u x)) = g x := by
  classical
  intro qNN
  have hgreen : ∀ v : V → ℝ, networkDirichlet (qNN • G.unitConductance) u v =
      ∑ x : V, (-q * ∑ y : V, (G.unitConductance x y : ℝ) * (u y - u x)) * v x := fun v ↦ by
    rw [networkDirichlet_smul_conductance, show (qNN : ℝ) = q from rfl, networkDirichlet_def]
    have h1 : ∑ x : V, ∑ y : V, (G.unitConductance x y : ℝ) * (u x - u y) * (v x - v y) =
        (∑ x : V, ∑ y : V, (G.unitConductance x y : ℝ) * (u x - u y) * v x) -
          (∑ x : V, ∑ y : V, (G.unitConductance x y : ℝ) * (u x - u y) * v y) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun y _ ↦ by ring
    have h2 : (∑ x : V, ∑ y : V, (G.unitConductance x y : ℝ) * (u x - u y) * v y) =
        -(∑ x : V, ∑ y : V, (G.unitConductance x y : ℝ) * (u x - u y) * v x) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [G.isConductanceNetwork_unitConductance.symm y x]; ring
    rw [h1, h2, sub_neg_eq_add, ← two_mul, show q * ((1 / 2 : ℝ) *
        (2 * ∑ x : V, ∑ y : V, (G.unitConductance x y : ℝ) * (u x - u y) * v x)) =
        q * ∑ x : V, ∑ y : V, (G.unitConductance x y : ℝ) * (u x - u y) * v x by ring,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_mul, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    exact congrArg (· * v x) (Finset.sum_congr rfl fun y _ ↦ by ring)
  refine ⟨fun h x ↦ ?_, fun h v ↦ ?_⟩
  · have hx := h (fun z ↦ if z = x then 1 else 0)
    rw [hgreen] at hx
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hx
    field_simp [hβ.ne']; linarith
  · rw [hgreen v, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hmul := congrArg (fun r ↦ β * r * v x) (h x)
    have hrew : β * (α * u x - q / β * ∑ y : V, (G.unitConductance x y : ℝ) * (u y - u x)) =
        α * (β * u x) + (-q * ∑ y : V, (G.unitConductance x y : ℝ) * (u y - u x)) := by
      rw [show β * (α * u x - q / β * ∑ y : V, (G.unitConductance x y : ℝ) * (u y - u x)) =
        α * (β * u x) - (β * (q / β)) * ∑ y : V, (G.unitConductance x y : ℝ) * (u y - u x) by ring,
        mul_div_cancel₀ q hβ.ne']; ring
    exact (by ring : (-q * ∑ y : V, (G.unitConductance x y : ℝ) * (u y - u x)) * v x +
      α * (β * u x * v x) =
      (α * (β * u x) + (-q * ∑ y : V, (G.unitConductance x y : ℝ) * (u y - u x))) * v x).trans
      (hrew ▸ hmul)

end ScalingAndVSRW

/-! ### Section 3: Compact-Uniform Càdlàg Discrepancy and Continuous-Limit Equivalence -/

section CompactUniformTransfer

/-- Compact-uniform discrepancy `d_lu(x, y) = ∑' k : ℕ, 2^{-(k+1)} min(sup_{t ≤ k} d(x t, y t), 1)`
between càdlàg paths in `SkorokhodSpace Y`. -/
def compactUniformCadlagDist {Y : Type*} [PseudoMetricSpace Y]
    (x y : SkorokhodSpace Y) : ℝ :=
  countableProductDist (fun k : ℕ ↦ ⨆ t : Iic (k : ℝ≥0), dist (x t.1) (y t.1))

/-- Definitional formula for `PaperLib.Analysis.compactUniformCadlagDist`. -/
lemma compactUniformCadlagDist_def {Y : Type*} [PseudoMetricSpace Y]
    (x y : SkorokhodSpace Y) : compactUniformCadlagDist x y =
      countableProductDist (fun k : ℕ ↦ ⨆ t : Iic (k : ℝ≥0), dist (x t.1) (y t.1)) := by rfl

private lemma bddAbove_dist_Iic {Y : Type*} [PseudoMetricSpace Y] (x y : SkorokhodSpace Y)
    (T : ℝ≥0) : BddAbove (range fun t : Iic T ↦ dist (x t.1) (y t.1)) := by
  obtain ⟨Rx, hRx⟩ := (isBounded_image_Iic_of_isCadlag x.isCadlag T).subset_closedBall (x 0)
  obtain ⟨Ry, hRy⟩ := (isBounded_image_Iic_of_isCadlag y.isCadlag T).subset_closedBall (y 0)
  refine ⟨Rx + dist (x 0) (y 0) + Ry, ?_⟩; rintro _ ⟨t, rfl⟩
  linarith [Metric.mem_closedBall.mp (hRx ⟨t.1, t.2, rfl⟩),
    Metric.mem_closedBall.mp (hRy ⟨t.1, t.2, rfl⟩),
    dist_triangle4 (x t.1) (x 0) (y 0) (y t.1), dist_comm (y 0) (y t.1)]

private lemma ciSup_dist_Iic_nonneg {Y : Type*} [PseudoMetricSpace Y] (x y : SkorokhodSpace Y)
    (T : ℝ≥0) : 0 ≤ ⨆ t : Iic T, dist (x t.1) (y t.1) :=
  dist_nonneg.trans (le_ciSup (bddAbove_dist_Iic x y T) ⟨0, (zero_le : (0 : ℝ≥0) ≤ T)⟩)

/-- Nonnegativity of `compactUniformCadlagDist`. -/
lemma compactUniformCadlagDist_nonneg {Y : Type*} [PseudoMetricSpace Y]
    (x y : SkorokhodSpace Y) : 0 ≤ compactUniformCadlagDist x y := countableProductDist_nonneg _

/-- Self-discrepancy vanishes for `compactUniformCadlagDist`. -/
@[simp, grind =]
lemma compactUniformCadlagDist_self {Y : Type*} [PseudoMetricSpace Y] (x : SkorokhodSpace Y) :
    compactUniformCadlagDist x x = 0 := by simp [compactUniformCadlagDist_def]

/-- **The subset of continuous paths `{x : SkorokhodSpace Y | Continuous x}` is closed in the
Skorokhod $J_1$ topology** (hence Borel measurable). -/
theorem isClosed_setOf_continuous_skorokhodSpace {Y : Type*} [PseudoMetricSpace Y] :
    IsClosed {x : SkorokhodSpace Y | Continuous x} := by
  rw [← isOpen_compl_iff, SkorokhodSpace.isOpen_iff]; intro x hx
  have hnc : ¬ ∀ t₀ : ℝ≥0, ContinuousAt x t₀ := by rwa [← continuous_iff_continuousAt]
  push Not at hnc; obtain ⟨t₀, ht₀⟩ := hnc
  rw [Metric.continuousAt_iff] at ht₀; push Not at ht₀; obtain ⟨ε, hε, hbad⟩ := ht₀
  let T : ℝ≥0 := t₀ + 2
  refine ⟨T, min (ε / 3) (1 / 2), lt_min (by positivity) (by norm_num),
    fun y ⟨γ, hγ⟩ hy_cont ↦ ?_⟩
  have htd : timeDistortion γ T < 1 / 2 :=
    ((timeDistortion_le_skorokhodCostAt x y T γ).trans_lt hγ).trans_le (min_le_right _ _)
  have hds : distSupAt x y γ T < ε / 3 :=
    ((distSupAt_le_skorokhodCostAt x y T γ).trans_lt hγ).trans_le (min_le_left _ _)
  have hmem_T : ∀ s : ℝ≥0, s ≤ t₀ + 1 → γ.symm s ≤ T := fun s hs ↦ by
    by_contra! hgt
    have habs := (abs_coe_sub_le_timeDistortion γ (le_refl T)).trans_lt htd
    have hs_coe : (s : ℝ) ≤ (t₀ : ℝ) + 1 := by exact_mod_cast hs
    have hT_coe : (T : ℝ) = (t₀ : ℝ) + 2 := by exact_mod_cast rfl
    have hγT_coe : (γ T : ℝ) < (s : ℝ) := NNReal.coe_lt_coe.mpr (γ.lt_symm_apply.mp hgt)
    linarith [(abs_lt.mp habs).1]
  have hyγ_cont : Continuous (fun s : ℝ≥0 ↦ y (γ.symm s)) := hy_cont.comp γ.symm.continuous
  obtain ⟨δ₀, hδ₀, hyδ₀⟩ :=
    Metric.continuousAt_iff.mp (hyγ_cont.continuousAt (x := t₀)) (ε / 3) (by positivity)
  obtain ⟨s, hs_dist, hs_ge⟩ := hbad (min δ₀ 1) (lt_min hδ₀ zero_lt_one)
  have hs_le : s ≤ t₀ + 1 := by
    rw [NNReal.dist_eq] at hs_dist; rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_one]
    linarith [(abs_lt.mp (hs_dist.trans_le (min_le_right _ _))).2]
  have hd1 : dist (x s) (y (γ.symm s)) < ε / 3 := by
    simpa [γ.apply_symm_apply] using (dist_le_distSupAt x y γ (hmem_T s hs_le)).trans_lt hds
  have hd2 : dist (y (γ.symm s)) (y (γ.symm t₀)) < ε / 3 :=
    hyδ₀ (hs_dist.trans_le (min_le_left _ _))
  have hd3 : dist (x t₀) (y (γ.symm t₀)) < ε / 3 := by
    simpa [γ.apply_symm_apply] using
      (dist_le_distSupAt x y γ (hmem_T t₀ le_self_add)).trans_lt hds
  linarith [dist_triangle4 (x s) (y (γ.symm s)) (y (γ.symm t₀)) (x t₀),
    dist_comm (x t₀) (y (γ.symm t₀))]

/-- **Equivalence of `compactUniformCadlagDist` convergence and Skorokhod $J_1$ convergence at
continuous limits.** -/
theorem tendsto_compactUniformCadlagDist_zero_iff_skorokhod_of_continuous {Y : Type*}
    [PseudoMetricSpace Y] {u : ℕ → SkorokhodSpace Y} {x : SkorokhodSpace Y} (hx : Continuous x) :
    Tendsto (fun n ↦ compactUniformCadlagDist (u n) x) atTop (𝓝 0) ↔ Tendsto u atTop (𝓝 x) := by
  simp only [compactUniformCadlagDist_def]
  rw [tendsto_countableProductDist_zero_iff (fun n k ↦ ciSup_dist_Iic_nonneg (u n) x (k : ℝ≥0)),
    tendsto_iff_forall_Iic_of_continuous hx]
  refine ⟨fun h T ε hε ↦ ?_, fun h k ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  · obtain ⟨k, hk⟩ := exists_nat_ge (T : ℝ)
    filter_upwards [(Metric.tendsto_nhds.mp (h k)) ε hε] with n hn t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ciSup_dist_Iic_nonneg (u n) x (k : ℝ≥0))] at hn
    exact (le_ciSup (bddAbove_dist_Iic (u n) x (k : ℝ≥0))
      ⟨t, ht.trans (NNReal.coe_le_coe.mp hk)⟩).trans_lt hn
  · filter_upwards [h (k : ℝ≥0) (ε / 2) (half_pos hε)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ciSup_dist_Iic_nonneg (u n) x (k : ℝ≥0))]
    exact (ciSup_le fun (t : Iic (k : ℝ≥0)) ↦ (hn t.1 t.2).le).trans_lt (half_lt_self hε)

/-- Almost-sure Skorokhod $J_1$ convergence to a continuous limit process `ofContinuous ∘ W`
implies almost-sure locally uniform convergence on `ℝ≥0` and `compactUniformCadlagDist → 0`. -/
theorem ae_tendstoLocallyUniformly_of_ae_skorokhod_continuous {Ω Y : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [PseudoMetricSpace Y] {Wn : ℕ → Ω → SkorokhodSpace Y} {W : Ω → C(ℝ≥0, Y)}
    (hae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Wn n ω) atTop (𝓝 (ofContinuous (W ω)))) :
    ∀ᵐ ω ∂P, TendstoLocallyUniformly (fun n t ↦ Wn n ω t) (W ω) atTop ∧
      Tendsto (fun n ↦ compactUniformCadlagDist (Wn n ω) (ofContinuous (W ω))) atTop (𝓝 0) := by
  filter_upwards [hae] with ω hω
  exact ⟨(tendsto_iff_tendstoLocallyUniformly_of_continuous (W ω).continuous).mp hω,
    (tendsto_compactUniformCadlagDist_zero_iff_skorokhod_of_continuous (W ω).continuous).mpr hω⟩

/-- Weak convergence in `SkorokhodSpace Y` to a process almost surely in `{x | Continuous x}`
transfers to every Borel-measurable functional `Φ : SkorokhodSpace Y → Z` that is sequentially
continuous with respect to `compactUniformCadlagDist`. -/
theorem tendstoInDistribution_of_compactUniform_continuous_functional
    {Ω' : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {Y Z : Type*} [PseudoMetricSpace Y] [TopologicalSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] {Wn : (n : ℕ) → Ω n → SkorokhodSpace Y} {W : Ω' → SkorokhodSpace Y}
    {Φ : SkorokhodSpace Y → Z} (hW : TendstoInDistribution Wn atTop W μ μ')
    (hW_cont : ∀ᵐ ω ∂μ', Continuous (W ω)) (hΦ_meas : Measurable Φ)
    (hΦ_cont : ∀ (u : ℕ → SkorokhodSpace Y) (x : SkorokhodSpace Y),
      Tendsto (fun n ↦ compactUniformCadlagDist (u n) x) atTop (𝓝 0) →
        Tendsto (fun n ↦ Φ (u n)) atTop (𝓝 (Φ x))) :
    TendstoInDistribution (fun n ↦ Φ ∘ Wn n) atTop (Φ ∘ W) μ μ' :=
  hW.comp_seq_eval (Φn := fun _ ↦ Φ) (Φ := Φ) (C := {x : SkorokhodSpace Y | Continuous x})
    (fun _ ↦ hΦ_meas) hΦ_meas isClosed_setOf_continuous_skorokhodSpace.measurableSet hW_cont
    fun x hx u hu ↦ hΦ_cont u x
      ((tendsto_compactUniformCadlagDist_zero_iff_skorokhod_of_continuous hx).mpr hu)

end CompactUniformTransfer

/-! ### Section 4: Kigami and Croydon Compact Resistance Scaling-Limit Pillars -/

section KigamiCroydonPillars

/-- **Kigami finite-network resistance metric and trace theorem**: on any nonempty finite vertex
type `V`, a symmetric zero-diagonal conductance network `c : V → V → ℝ≥0` with positive pairwise
effective conductances induces a `IsKigamiResistanceMetric (effectiveResistance c)` whose full-set
trace conductance weight on `Finset.univ` recovers `c` and whose supremum energy equals
`networkEnergy c`.

References: J. Kigami, *Analysis on Fractals*, Cambridge Tracts in Math. **143**, Cambridge Univ.
Press (2001), Theorems 2.1.6 and 2.1.14; J. Kigami, *Resistance Forms, Quasisymmetric Maps and
Heat Kernel Estimates*, Mem. Amer. Math. Soc. **216** (2012), No. 1015, §2. -/
theorem kigami_effectiveResistance_isKigamiResistanceMetric {V : Type*} [Fintype V]
    [Nonempty V] {c : V → V → ℝ≥0} (hc_zero : IsZeroDiagConductance c)
    (hc_conn : ∀ x y : V, x ≠ y → 0 < effectiveConductance c {x} {y}) :
    IsKigamiResistanceMetric (effectiveResistance c) ∧
      (∀ a b : ↥(Finset.univ : Finset V),
        traceConductanceWeight (effectiveResistance c) Finset.univ a b = c a.1 b.1) ∧
      ∀ f : V → ℝ,
        kigamiResistanceENNReal (effectiveResistance c) f = ENNReal.ofReal (networkEnergy c f) := by
  have hmet : IsKigamiResistanceMetric (effectiveResistance c) := by
    refine ⟨effectiveResistance_self c, effectiveResistance_symm c,
      fun x y hxy ↦ by rw [effectiveResistance_def]; exact inv_pos.mpr (hc_conn x y hxy),
      fun A hA ↦ ?_⟩
    obtain ⟨w, hw_net, hw_diag, hw_eff, _, _⟩ :=
      exists_traceConductance_of_effectiveConductance_pos hc_zero.1 hc_zero.2 hc_conn A hA
    have hw_spec : IsZeroDiagConductance w ∧
        ∀ a b : A, a ≠ b →
          0 < effectiveConductance w {a} {b} ∧
            effectiveResistance c a.1 b.1 = effectiveResistance w a b :=
      ⟨⟨hw_net, hw_diag⟩, fun a b hab ↦
        have hval : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
        ⟨by rw [hw_eff a b hab]; exact hc_conn a.1 b.1 hval,
          by simp only [effectiveResistance_def, hw_eff a b hab]⟩⟩
    refine ⟨w, hw_spec, fun w' ⟨hw'_zero, hw'_eff⟩ ↦ eq_of_effectiveResistance_eq
      hw'_zero.1 hw'_zero.2 (fun a b hab ↦ (hw'_eff a b hab).1)
      hw_net hw_diag (fun a b hab ↦ (hw_spec.2 a b hab).1)
      fun a b hab ↦ (hw'_eff a b hab).2.symm.trans (hw_spec.2 a b hab).2⟩
  let cU : ↥(Finset.univ : Finset V) → ↥(Finset.univ : Finset V) → ℝ≥0 := fun a b ↦ c a.1 b.1
  have hE_univ : ∀ f : V → ℝ, networkEnergy cU (fun a : ↥(Finset.univ : Finset V) ↦ f a.1) =
      networkEnergy c f := fun f ↦ by
    simp only [networkEnergy_def, networkDirichlet_def, cU]
    congr 1
    exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv Finset.mem_univ) _ _ fun _ ↦
      Fintype.sum_equiv (Equiv.subtypeUnivEquiv Finset.mem_univ) _ _ fun _ ↦ rfl
  have hce_univ : ∀ a b : ↥(Finset.univ : Finset V),
      effectiveConductance cU {a} {b} = effectiveConductance c {a.1} {b.1} := fun a b ↦ by
    rw [effectiveConductance_def, effectiveConductance_def]
    congr 1; ext r; simp only [Set.mem_image, mem_voltageSet_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨g, ⟨hg1, hg0⟩, hgr⟩ ↦ ⟨fun x ↦ g ⟨x, Finset.mem_univ x⟩,
        ⟨fun x hx ↦ hx ▸ hg1 a rfl, fun x hx ↦ hx ▸ hg0 b rfl⟩,
        (hE_univ (fun x ↦ g ⟨x, Finset.mem_univ x⟩)).symm.trans hgr⟩,
      fun ⟨f, ⟨hf1, hf0⟩, hfr⟩ ↦ ⟨fun x ↦ f x.1,
        ⟨fun x hx ↦ hf1 x.1 (congrArg Subtype.val hx),
          fun x hx ↦ hf0 x.1 (congrArg Subtype.val hx)⟩,
        (hE_univ f).trans hfr⟩⟩
  have htrace_univ : cU = traceConductanceWeight (effectiveResistance c) Finset.univ :=
    eq_traceConductanceWeight_of_realizes hmet Finset.univ_nonempty
      ⟨isConductanceNetwork_iff.mpr fun a b ↦ hc_zero.1.symm a.1 b.1, fun a ↦ hc_zero.2 a.1⟩
      fun a b hab ↦
        have hval : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
        ⟨by rw [hce_univ a b]; exact hc_conn a.1 b.1 hval,
          by simp only [effectiveResistance_def, hce_univ a b]⟩
  refine ⟨hmet, fun a b ↦ congrFun (congrFun htrace_univ.symm a) b, fun f ↦ ?_⟩
  rw [kigamiResistanceENNReal_def]
  refine le_antisymm (iSup₂_le fun A hA ↦ ?_) ?_
  · obtain ⟨w, hw_net, hw_diag, hw_eff, hw_le, _⟩ :=
      exists_traceConductance_of_effectiveConductance_pos hc_zero.1 hc_zero.2 hc_conn A hA
    have hw_eq : w = traceConductanceWeight (effectiveResistance c) A :=
      eq_traceConductanceWeight_of_realizes hmet hA ⟨hw_net, hw_diag⟩ fun a b hab ↦
        have hval : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
        ⟨by rw [hw_eff a b hab]; exact hc_conn a.1 b.1 hval,
          by simp only [effectiveResistance_def, hw_eff a b hab]⟩
    rw [← hw_eq]
    exact ENNReal.ofReal_le_ofReal (hw_le f)
  · refine le_iSup₂_of_le (Finset.univ : Finset V) Finset.univ_nonempty ?_
    rw [← htrace_univ, hE_univ f]

/-- Rescaled finite-network effective resistance `α • effectiveResistance c` (`0 < α`) is a Kigami
resistance metric on any electrically connected finite network `(V, c)`. -/
theorem kigami_effectiveResistance_rescaled {V : Type*} [Fintype V] [Nonempty V]
    {c : V → V → ℝ≥0} (hc_zero : IsZeroDiagConductance c)
    (hc_conn : ∀ x y : V, x ≠ y → 0 < effectiveConductance c {x} {y})
    {α : ℝ} (hα : 0 < α) :
    IsKigamiResistanceMetric (fun x y : V ↦ α * effectiveResistance c x y) :=
  (kigami_effectiveResistance_isKigamiResistanceMetric hc_zero hc_conn).1.const_mul hα

/-- **Kigami–Fukushima existence of the resistance Hunt process family**: every nonempty compact
metric space `(K, d)` whose metric is a Kigami resistance metric, equipped with a finite Borel
measure `μ` of full support (`[μ.IsOpenPosMeasure]`), admits an associated resistance Hunt family
`P : K → Measure (SkorokhodSpace K)`.

References: J. Kigami, *Resistance Forms, Quasisymmetric Maps and Heat Kernel Estimates*, Mem.
Amer. Math. Soc. **216** (2012), No. 1015, Corollary 6.4; M. Fukushima, Y. Oshima, and M. Takeda,
*Dirichlet Forms and Symmetric Markov Processes*, 2nd ed., De Gruyter (2011), Theorem 7.2.1;
D. A. Croydon, *Ann. Inst. Henri Poincaré Probab. Stat.* **54**(4) (2018), 1939–1968, §2.1. -/
theorem kigami_exists_resistanceHuntFamily (K : Type*) [MetricSpace K] [CompactSpace K]
    [Nonempty K] [MeasurableSpace K] [BorelSpace K]
    (hd : IsKigamiResistanceMetric (dist : K → K → ℝ))
    (μ : Measure K) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] :
    ∃ P : K → Measure (SkorokhodSpace K), IsResistanceHuntFamily μ P := by
  let w : ∀ A : Finset K, A.Nonempty → A → A → ℝ≥0 :=
    fun A _ ↦ traceConductanceWeight (dist : K → K → ℝ) A
  obtain ⟨S, hpos, hcons, hres⟩ := exists_conservative_semigroup_of_kigamiTrace w
    (fun A hA ↦ (traceConductanceWeight_spec hd hA).1.1)
    (fun A hA a ↦ (traceConductanceWeight_spec hd hA).1.2 a)
    (fun A hA a b hab ↦ (traceConductanceWeight_spec hd hA).2 a b hab) μ
  obtain ⟨P, hprob, hmeas, hsm, _, hlap⟩ :=
    exists_cadlag_strongMarkov_of_compactFeller S hpos hcons
  have hE_eq : ∀ f : K → ℝ,
      kigamiResistanceENNReal (dist : K → K → ℝ) f = traceSupEnergy w f := fun f ↦ by
    rw [kigamiResistanceENNReal_def, traceSupEnergy_def]
  have hP_eq : ∀ f g : K → ℝ,
      kigamiPolarizedEnergy (dist : K → K → ℝ) f g = tracePolarizedEnergy w f g := fun f g ↦ by
    rw [kigamiPolarizedEnergy_def, tracePolarizedEnergy_def, hE_eq, hE_eq]
  refine ⟨P, hprob, hmeas, fun x τ A B hτ hA hB ↦ hsm x τ A B hτ hA hB, fun α hα g ↦ ?_⟩
  have hres_eq : huntResolvent P α g = ⇑(S.resolvent α hα g) := funext fun x ↦ by
    rw [huntResolvent_def]; exact hlap α hα g x
  rw [hres_eq, hE_eq]
  refine ⟨(S.resolvent α hα g).continuous, (hres α hα g).1, fun v hv ↦ ?_⟩
  rw [hE_eq] at hv
  simpa only [hP_eq, hE_eq] using (hres α hα g).2 v hv

private lemma isResistanceHuntFamily_compactFellerPathLaw {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μX : Measure X)
    (SX : TauCeti.Semigroups.ContractionSemigroup C(X, ℝ))
    (hposX : ∀ (t : ℝ≥0) (g : C(X, ℝ)), (∀ x, 0 ≤ g x) → ∀ x, 0 ≤ SX t g x)
    (hconsX : ∀ t : ℝ≥0, SX t 1 = 1)
    (hresX : ∀ (α : ℝ) (hα : 0 < α) (g : C(X, ℝ)),
      traceSupEnergy (fun A _ ↦ traceConductanceWeight (dist : X → X → ℝ) A)
          (SX.resolvent α hα g) < ⊤ ∧
        ∀ v : C(X, ℝ),
          traceSupEnergy (fun A _ ↦ traceConductanceWeight (dist : X → X → ℝ) A) v < ⊤ →
            tracePolarizedEnergy (fun A _ ↦ traceConductanceWeight (dist : X → X → ℝ) A)
                (SX.resolvent α hα g) v +
                α * ∫ x, SX.resolvent α hα g x * v x ∂μX = ∫ x, g x * v x ∂μX ∧
              (traceSupEnergy (fun A _ ↦ traceConductanceWeight (dist : X → X → ℝ) A)
                  (SX.resolvent α hα g)).toReal +
                  α * ∫ x, (SX.resolvent α hα g x) ^ 2 ∂μX -
                  2 * ∫ x, g x * SX.resolvent α hα g x ∂μX +
                  α * ∫ x, (v x - SX.resolvent α hα g x) ^ 2 ∂μX ≤
                (traceSupEnergy (fun A _ ↦ traceConductanceWeight (dist : X → X → ℝ) A) v).toReal +
                  α * ∫ x, (v x) ^ 2 ∂μX - 2 * ∫ x, g x * v x ∂μX) :
    IsResistanceHuntFamily μX (compactFellerPathLaw SX hposX hconsX) := by
  have hE_eq : ∀ f : X → ℝ, kigamiResistanceENNReal (dist : X → X → ℝ) f =
      traceSupEnergy (fun A _ ↦ traceConductanceWeight (dist : X → X → ℝ) A) f := fun f ↦ by
    rw [kigamiResistanceENNReal_def, traceSupEnergy_def]
  have hP_eq : ∀ f g : X → ℝ, kigamiPolarizedEnergy (dist : X → X → ℝ) f g =
      tracePolarizedEnergy (fun A _ ↦ traceConductanceWeight (dist : X → X → ℝ) A) f g :=
    fun f g ↦ by rw [kigamiPolarizedEnergy_def, tracePolarizedEnergy_def, hE_eq, hE_eq]
  have hshift : ∀ (s : ℝ≥0) (ω : SkorokhodSpace X), shiftPath s ω = skorokhodShift s ω :=
    fun s ω ↦ by ext t; rw [shiftPath_apply, skorokhodShift_apply]
  refine ⟨fun x ↦ ⟨isProbabilityMeasure_compactFellerPathLaw SX hposX hconsX x,
      compactFellerPathLaw_eval_zero SX hposX hconsX x⟩,
    fun B hB ↦ measurable_compactFellerPathLaw SX hposX hconsX B hB,
    fun x τ A B hτ hA hB ↦ ?_,
    fun α hα g ↦ ?_⟩
  · simp_rw [← hshift]
    exact strongMarkov_compactFellerPathLaw SX hposX hconsX x τ A B hτ hA hB
  · have hlap : huntResolvent (compactFellerPathLaw SX hposX hconsX) α g =
        ⇑(SX.resolvent α hα g) := funext fun x ↦ by
      rw [huntResolvent_def]; exact laplace_resolvent_compactFellerPathLaw SX hposX hconsX α hα g x
    rw [hlap, hE_eq]
    refine ⟨(SX.resolvent α hα g).continuous, (hresX α hα g).1, fun v hv ↦ ?_⟩
    rw [hE_eq] at hv; simpa only [hP_eq, hE_eq] using (hresX α hα g).2 v hv

/-- **Croydon spatial resistance-metric random walk scaling limit (`rGHPf` → Skorokhod $J_1$)**: if
rooted compact Kigami resistance metric-measure-function spaces `(K_n, d_n, μ_n, f_n, ρ_n)` with
finite full-support Borel measures and associated resistance Hunt families `P_n` converge in
`rghpfDist` to `(K, d, μ, f, ρ)` with associated resistance Hunt family `P`, where `f_n : K_n → Y`
and `f : K → Y` are continuous into a metric space `Y`, then the pushforward trajectories
`SkorokhodSpace.map f_n hf_n` under `P_n n (ρ_n n)` converge in distribution on `SkorokhodSpace Y`
to `SkorokhodSpace.map f hf` under `P ρ`.

Reference: D. A. Croydon, *Scaling limits of stochastic processes associated with resistance forms*,
Ann. Inst. Henri Poincaré Probab. Stat. **54**(4) (2018), 1939–1968, Theorems 1.2 and 7.1. -/
theorem croydon_rghpf_resistance_hunt_convergence
    {Kn : ℕ → Type*} [∀ n, MetricSpace (Kn n)] [∀ n, CompactSpace (Kn n)]
    [∀ n, Nonempty (Kn n)] [∀ n, MeasurableSpace (Kn n)] [∀ n, BorelSpace (Kn n)]
    {K Y : Type*} [MetricSpace K] [CompactSpace K] [Nonempty K] [MeasurableSpace K] [BorelSpace K]
    [MetricSpace Y]
    (hdn : ∀ n, IsKigamiResistanceMetric (dist : Kn n → Kn n → ℝ))
    (hd : IsKigamiResistanceMetric (dist : K → K → ℝ))
    (μn : ∀ n, Measure (Kn n)) [∀ n, IsFiniteMeasure (μn n)] [∀ n, (μn n).IsOpenPosMeasure]
    (μ : Measure K) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {fn : ∀ n, Kn n → Y} (hfn : ∀ n, Continuous (fn n))
    {f : K → Y} (hf : Continuous f)
    (ρn : ∀ n, Kn n) (ρ : K)
    {Pn : ∀ n, Kn n → Measure (SkorokhodSpace (Kn n))}
    (hPn : ∀ n, IsResistanceHuntFamily (μn n) (Pn n))
    {P : K → Measure (SkorokhodSpace K)} (hP : IsResistanceHuntFamily μ P)
    [∀ n, IsProbabilityMeasure (Pn n (ρn n))] [IsProbabilityMeasure (P ρ)]
    (hconv : Tendsto (fun n ↦ rghpfDist (μn n) (fn n) (ρn n) μ f ρ) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ↦ SkorokhodSpace.map (fn n) (hfn n)) atTop
      (SkorokhodSpace.map f hf) (fun n ↦ Pn n (ρn n)) (P ρ) := by
  obtain ⟨Z, _, _, _, _, ιn, ι, F, hιn, hι, hF, hF_n, hF_lim, hρ, hH₁, hH₂, hweak⟩ :=
    exists_compact_ambientGlue_of_rghpf μn μ hfn hf ρn ρ hconv
  let wn : ∀ n (A : Finset (Kn n)), A.Nonempty → A → A → ℝ≥0 :=
    fun n A _ ↦ traceConductanceWeight (dist : Kn n → Kn n → ℝ) A
  let w : ∀ (A : Finset K), A.Nonempty → A → A → ℝ≥0 :=
    fun A _ ↦ traceConductanceWeight (dist : K → K → ℝ) A
  have hwn_net : ∀ n (A : Finset (Kn n)) (hA : A.Nonempty), IsConductanceNetwork (wn n A hA) :=
    fun n A hA ↦ (traceConductanceWeight_spec (hdn n) hA).1.1
  have hwn_diag : ∀ n (A : Finset (Kn n)) (hA : A.Nonempty) (a : A), wn n A hA a a = 0 :=
    fun n A hA a ↦ (traceConductanceWeight_spec (hdn n) hA).1.2 a
  have hwn_eff : ∀ n (A : Finset (Kn n)) (hA : A.Nonempty) (a b : A), a ≠ b →
      0 < effectiveConductance (wn n A hA) {a} {b} ∧
        dist a.1 b.1 = effectiveResistance (wn n A hA) a b :=
    fun n A hA a b hab ↦ (traceConductanceWeight_spec (hdn n) hA).2 a b hab
  have hw_net : ∀ (A : Finset K) (hA : A.Nonempty), IsConductanceNetwork (w A hA) :=
    fun A hA ↦ (traceConductanceWeight_spec hd hA).1.1
  have hw_diag : ∀ (A : Finset K) (hA : A.Nonempty) (a : A), w A hA a a = 0 :=
    fun A hA a ↦ (traceConductanceWeight_spec hd hA).1.2 a
  have hw_eff : ∀ (A : Finset K) (hA : A.Nonempty) (a b : A), a ≠ b →
      0 < effectiveConductance (w A hA) {a} {b} ∧
        dist a.1 b.1 = effectiveResistance (w A hA) a b :=
    fun A hA a b hab ↦ (traceConductanceWeight_spec hd hA).2 a b hab
  choose Sn hposn hconsn hresn using fun n ↦
    exists_conservative_semigroup_of_kigamiTrace (wn n) (hwn_net n) (hwn_diag n) (hwn_eff n) (μn n)
  obtain ⟨S, hpos, hcons, hres⟩ :=
    exists_conservative_semigroup_of_kigamiTrace w hw_net hw_diag hw_eff μ
  have hPn_eq : ∀ n, Pn n = compactFellerPathLaw (Sn n) (hposn n) (hconsn n) := fun n ↦
    isResistanceHuntFamily_unique (μn n) (hPn n)
      (isResistanceHuntFamily_compactFellerPathLaw (μn n) (Sn n) (hposn n) (hconsn n) (hresn n))
  have hP_eq : P = compactFellerPathLaw S hpos hcons :=
    isResistanceHuntFamily_unique μ hP
      (isResistanceHuntFamily_compactFellerPathLaw μ S hpos hcons hres)
  have hres_conv := kigami_semigroup_resolvent_tendsto_of_ambient wn hwn_net hwn_diag hwn_eff
    w hw_net hw_diag hw_eff μn μ ιn hιn ι hι hH₁ hH₂ hweak Sn S
    (fun n α hα g ↦ ⟨(hresn n α hα g).1, fun v hv ↦ ((hresn n α hα g).2 v hv).1⟩)
    (fun α hα g ↦ ⟨(hres α hα g).1, fun v hv ↦ ((hres α hα g).2 v hv).1⟩)
  have hZ : TendstoInDistribution (fun n ↦ SkorokhodSpace.map (ιn n) (hιn n).continuous) atTop
      (SkorokhodSpace.map ι hι.continuous) (fun n ↦ Pn n (ρn n)) (P ρ) := by
    have h := tendstoInDistribution_compactFellerPathLaw_of_resolvent
      (fun n ↦ (hιn n).continuous) hι.continuous hι.injective Sn hposn hconsn S hpos hcons
      ρn ρ hρ hH₁ hres_conv
    simpa only [← hPn_eq, ← hP_eq] using h
  have hY := hZ.continuous_comp (SkorokhodSpace.continuous_map F hF)
  have hcomp_n : ∀ n, SkorokhodSpace.map F hF ∘ SkorokhodSpace.map (ιn n) (hιn n).continuous =
      SkorokhodSpace.map (fn n) (hfn n) := fun n ↦ funext fun ω ↦ by
    ext t; exact hF_n n (ω t)
  have hcomp_lim : SkorokhodSpace.map F hF ∘ SkorokhodSpace.map ι hι.continuous =
      SkorokhodSpace.map f hf := funext fun ω ↦ by ext t; exact hF_lim (ω t)
  simpa only [hcomp_n, hcomp_lim] using hY

/-- **Croydon `rGHPf`-to-compact-uniform transfer**: under the hypotheses of
`croydon_rghpf_resistance_hunt_convergence`, if the limiting Hunt process `P ρ` is almost surely
continuous (a diffusion), then for every Borel-measurable functional `Φ : SkorokhodSpace Y → Z`
that is sequentially continuous under `compactUniformCadlagDist`, `Φ ∘ map f_n` converges in
distribution to `Φ ∘ map f`. -/
theorem croydon_rghpf_compactUniform_functional_convergence
    {Kn : ℕ → Type*} [∀ n, MetricSpace (Kn n)] [∀ n, CompactSpace (Kn n)]
    [∀ n, Nonempty (Kn n)] [∀ n, MeasurableSpace (Kn n)] [∀ n, BorelSpace (Kn n)]
    {K Y Z : Type*} [MetricSpace K] [CompactSpace K] [Nonempty K] [MeasurableSpace K]
    [BorelSpace K] [MetricSpace Y]
    [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (hdn : ∀ n, IsKigamiResistanceMetric (dist : Kn n → Kn n → ℝ))
    (hd : IsKigamiResistanceMetric (dist : K → K → ℝ))
    (μn : ∀ n, Measure (Kn n)) [∀ n, IsFiniteMeasure (μn n)] [∀ n, (μn n).IsOpenPosMeasure]
    (μ : Measure K) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {fn : ∀ n, Kn n → Y} (hfn : ∀ n, Continuous (fn n))
    {f : K → Y} (hf : Continuous f)
    (ρn : ∀ n, Kn n) (ρ : K)
    {Pn : ∀ n, Kn n → Measure (SkorokhodSpace (Kn n))}
    (hPn : ∀ n, IsResistanceHuntFamily (μn n) (Pn n))
    {P : K → Measure (SkorokhodSpace K)} (hP : IsResistanceHuntFamily μ P)
    [∀ n, IsProbabilityMeasure (Pn n (ρn n))] [IsProbabilityMeasure (P ρ)]
    (hcont_lim : ∀ᵐ ω : SkorokhodSpace K ∂(P ρ), Continuous ω)
    (hconv : Tendsto (fun n ↦ rghpfDist (μn n) (fn n) (ρn n) μ f ρ) atTop (𝓝 0))
    {Φ : SkorokhodSpace Y → Z} (hPhi_meas : Measurable Φ)
    (hPhi_cont : ∀ (u : ℕ → SkorokhodSpace Y) (x : SkorokhodSpace Y),
      Tendsto (fun n ↦ compactUniformCadlagDist (u n) x) atTop (𝓝 0) →
        Tendsto (fun n ↦ Φ (u n)) atTop (𝓝 (Φ x))) :
    TendstoInDistribution (fun n ↦ Φ ∘ SkorokhodSpace.map (fn n) (hfn n)) atTop
      (Φ ∘ SkorokhodSpace.map f hf) (fun n ↦ Pn n (ρn n)) (P ρ) := by
  have hJ1 := croydon_rghpf_resistance_hunt_convergence hdn hd μn μ hfn hf ρn ρ hPn hP hconv
  have hcont_map : ∀ᵐ ω ∂(P ρ), Continuous (SkorokhodSpace.map f hf ω) := by
    filter_upwards [hcont_lim] with ω hω
    exact hf.comp hω
  exact tendstoInDistribution_of_compactUniform_continuous_functional hJ1 hcont_map hPhi_meas
    hPhi_cont

end KigamiCroydonPillars

end PaperLib.Analysis
