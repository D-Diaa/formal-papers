module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import TauCeti.MeasureTheory.Constructions.EuclideanSpace
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Basic

/-!
# Cost-Regularized Optimal Transport and Concave Coupling Duality

General formulation of cost-regularized optimal transport and concave minimization over couplings
on measurable and topological spaces (Paty–Cuturi, ICML 2020; Cuturi, NeurIPS 2013):

- Real-valued optimal transport infimum `MeasureTheory.realTransportInf` and optimal coupling
  predicate `MeasureTheory.IsRealOptimalCoupling` for signed continuous or measurable cost
  functions `c : X × Y → ℝ`, together with the bridge to `TauCeti.transportCost` when `0 ≤ c`.
- Concave minimization over couplings `MeasureTheory.concaveCouplingInf`, cost-regularized
  optimal transport `MeasureTheory.costRegularizedTransportInf`, and their entropy-regularized
  counterparts `MeasureTheory.entropicConcaveCouplingInf` and
  `MeasureTheory.entropicCostRegularizedInf`.
- Coupling-level Fenchel conjugate `MeasureTheory.negConcaveCouplingConjugate` and weak duality
  `MeasureTheory.concaveCouplingInf_le_costRegularizedTransportInf`.

## Main declarations

- `MeasureTheory.realTransportInf`, `MeasureTheory.realTransportInf_def`,
  `MeasureTheory.realTransportInf_le`, `MeasureTheory.le_realTransportInf`,
  `MeasureTheory.realTransportInf_eq_ofReal_transportCost`, `MeasureTheory.IsRealOptimalCoupling`.
- `MeasureTheory.concaveCouplingInf`, `MeasureTheory.concaveCouplingInf_def`,
  `MeasureTheory.costRegularizedTransportInf`, `MeasureTheory.costRegularizedTransportInf_def`,
  `MeasureTheory.entropicConcaveCouplingInf`, `MeasureTheory.entropicCostRegularizedInf`.
- `MeasureTheory.negConcaveCouplingConjugate`,
  `MeasureTheory.concaveCouplingInf_le_costRegularizedTransportInf`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped NNReal ENNReal BoundedContinuousFunction Gradient

namespace MeasureTheory

section Definitions

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Extended-real-valued infimum of the expected cost `∫ z, c z ∂π` over all couplings `π` of
`μ` and `ν`, accommodating signed real-valued cost functions `c : X × Y → ℝ`. -/
@[expose] def realTransportInf (c : X × Y → ℝ) (μ : Measure X) (ν : Measure Y) : EReal :=
  ⨅ (π : Measure (X × Y)) (_ : TauCeti.IsCoupling π μ ν), ((∫ z, c z ∂π : ℝ) : EReal)

/-- Unfolding lemma for `MeasureTheory.realTransportInf`. -/
theorem realTransportInf_def (c : X × Y → ℝ) (μ : Measure X) (ν : Measure Y) :
    realTransportInf c μ ν =
      ⨅ (π : Measure (X × Y)) (_ : TauCeti.IsCoupling π μ ν), ((∫ z, c z ∂π : ℝ) : EReal) :=
  rfl

/-- Upper bound on `MeasureTheory.realTransportInf` from any valid coupling. -/
theorem realTransportInf_le {c : X × Y → ℝ} {π : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}
    (hπ : TauCeti.IsCoupling π μ ν) :
    realTransportInf c μ ν ≤ ((∫ z, c z ∂π : ℝ) : EReal) :=
  iInf₂_le π hπ

/-- Lower bound on `MeasureTheory.realTransportInf` from a uniform lower bound across couplings. -/
theorem le_realTransportInf {c : X × Y → ℝ} {μ : Measure X} {ν : Measure Y} {a : EReal}
    (h : ∀ π, TauCeti.IsCoupling π μ ν → a ≤ ((∫ z, c z ∂π : ℝ) : EReal)) :
    a ≤ realTransportInf c μ ν :=
  le_iInf₂ h

/-- A coupling `π` of `μ` and `ν` is optimal for a real-valued cost `c` when `c` is `π`-integrable
and achieves `MeasureTheory.realTransportInf c μ ν`. -/
structure IsRealOptimalCoupling (c : X × Y → ℝ) (π : Measure (X × Y))
    (μ : Measure X) (ν : Measure Y) : Prop extends TauCeti.IsCoupling π μ ν where
  integrable : Integrable c π
  integral_eq : ((∫ z, c z ∂π : ℝ) : EReal) = realTransportInf c μ ν

/-- Characterization of `MeasureTheory.IsRealOptimalCoupling`. -/
@[simp]
theorem isRealOptimalCoupling_iff {c : X × Y → ℝ} {π : Measure (X × Y)}
    {μ : Measure X} {ν : Measure Y} :
    IsRealOptimalCoupling c π μ ν ↔
      TauCeti.IsCoupling π μ ν ∧ Integrable c π ∧
        ((∫ z, c z ∂π : ℝ) : EReal) = realTransportInf c μ ν :=
  ⟨fun h ↦ ⟨h.toIsCoupling, h.integrable, h.integral_eq⟩,
   fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Bridge between `MeasureTheory.realTransportInf` and `TauCeti.transportCost` for nonnegative
measurable costs with finite coupling integrals. -/
theorem realTransportInf_eq_ofReal_transportCost {c : X × Y → ℝ}
    (hc_nonneg : ∀ z, 0 ≤ c z) (μ : Measure X) (ν : Measure Y)
    (hfin : ∀ π, TauCeti.IsCoupling π μ ν → Integrable c π) :
    realTransportInf c μ ν =
      ((TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z)) μ ν : ℝ≥0∞) : EReal) := by
  have hconv : ∀ π, TauCeti.IsCoupling π μ ν →
      ((∫ z, c z ∂π : ℝ) : EReal) = ((∫⁻ z, ENNReal.ofReal (c z) ∂π : ℝ≥0∞) : EReal) := by
    intro π hπ
    have hnonneg : 0 ≤ ∫ z, c z ∂π := integral_nonneg hc_nonneg
    rw [← ofReal_integral_eq_lintegral_ofReal (hfin π hπ) (Eventually.of_forall hc_nonneg)]
    simp [EReal.coe_ennreal_ofReal, hnonneg]
  apply le_antisymm
  · rw [TauCeti.transportCost_def]
    simp only [EReal.coe_ennreal_iInf]
    refine le_iInf₂ fun π hπ ↦ ?_
    exact (realTransportInf_le hπ).trans (hconv π hπ).le
  · refine le_realTransportInf fun π hπ ↦ ?_
    rw [hconv π hπ]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (TauCeti.transportCost_le_lintegral hπ _)

/-- Concave minimization over couplings: `inf_{π ∈ Π(μ, ν)} Q(π)`. -/
@[expose] def concaveCouplingInf (Q : Measure (X × Y) → EReal)
    (μ : Measure X) (ν : Measure Y) : EReal :=
  ⨅ (π : Measure (X × Y)) (_ : TauCeti.IsCoupling π μ ν), Q π

/-- Unfolding lemma for `MeasureTheory.concaveCouplingInf`. -/
theorem concaveCouplingInf_def (Q : Measure (X × Y) → EReal) (μ : Measure X) (ν : Measure Y) :
    concaveCouplingInf Q μ ν = ⨅ (π : Measure (X × Y)) (_ : TauCeti.IsCoupling π μ ν), Q π :=
  rfl

/-- Cost-regularized optimal transport infimum over continuous real-valued cost functions:
`inf_{c ∈ C(X × Y)} (W_c(μ, ν) + R(c))`. -/
@[expose] def costRegularizedTransportInf [TopologicalSpace X] [TopologicalSpace Y]
    (R : (X × Y → ℝ) → EReal) (μ : Measure X) (ν : Measure Y) : EReal :=
  ⨅ (c : X × Y → ℝ) (_ : Continuous c), realTransportInf c μ ν + R c

/-- Unfolding lemma for `MeasureTheory.costRegularizedTransportInf`. -/
theorem costRegularizedTransportInf_def [TopologicalSpace X] [TopologicalSpace Y]
    (R : (X × Y → ℝ) → EReal) (μ : Measure X) (ν : Measure Y) :
    costRegularizedTransportInf R μ ν =
      ⨅ (c : X × Y → ℝ) (_ : Continuous c), realTransportInf c μ ν + R c :=
  rfl

/-- Entropy-regularized concave minimization over couplings:
`inf_{π ∈ Π(μ, ν)} (Q(π) + ε * KL(π ‖ μ ⊗ ν))`. -/
@[expose] def entropicConcaveCouplingInf (Q : Measure (X × Y) → EReal) (ε : ℝ≥0)
    (μ : Measure X) (ν : Measure Y) : EReal :=
  ⨅ (π : Measure (X × Y)) (_ : TauCeti.IsCoupling π μ ν),
    Q π + (((ε : ℝ≥0∞) * InformationTheory.klDiv π (μ.prod ν) : ℝ≥0∞) : EReal)

/-- Unfolding lemma for `MeasureTheory.entropicConcaveCouplingInf`. -/
theorem entropicConcaveCouplingInf_def (Q : Measure (X × Y) → EReal) (ε : ℝ≥0)
    (μ : Measure X) (ν : Measure Y) :
    entropicConcaveCouplingInf Q ε μ ν =
      ⨅ (π : Measure (X × Y)) (_ : TauCeti.IsCoupling π μ ν),
        Q π + (((ε : ℝ≥0∞) * InformationTheory.klDiv π (μ.prod ν) : ℝ≥0∞) : EReal) :=
  rfl

/-- Entropy-regularized cost-regularized optimal transport:
`inf_{c ∈ C(X × Y)} (W_c^ε(μ, ν) + R(c))` with `W_c^ε` using signed cost `c`. -/
@[expose] def entropicCostRegularizedInf [TopologicalSpace X] [TopologicalSpace Y]
    (R : (X × Y → ℝ) → EReal) (ε : ℝ≥0) (μ : Measure X) (ν : Measure Y) : EReal :=
  ⨅ (c : X × Y → ℝ) (_ : Continuous c),
    (⨅ (π : Measure (X × Y)) (_ : TauCeti.IsCoupling π μ ν),
      ((∫ z, c z ∂π : ℝ) : EReal) +
        (((ε : ℝ≥0∞) * InformationTheory.klDiv π (μ.prod ν) : ℝ≥0∞) : EReal)) + R c

end Definitions

section Duality

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace (X × Y)]

/-- Fenchel conjugate of `-Q` restricted to couplings `Π(μ, ν)`, evaluated at `-c` for a bounded
continuous cost function `c : X × Y →ᵇ ℝ`: `sup_{π ∈ Π(μ, ν)} (Q(π) - ∫ c dπ)`. -/
@[expose] def negConcaveCouplingConjugate (Q : ProbabilityMeasure (X × Y) → EReal)
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) (c : X × Y →ᵇ ℝ) : EReal :=
  ⨆ (π : TauCeti.Coupling μ ν), (Q π.1 - ((∫ z, c z ∂π.1.toMeasure : ℝ) : EReal))

/-- Weak duality between concave coupling minimization and cost-regularized optimal transport:
for any coupling objective `Q` (with `Q π ≠ ⊥`), `inf_{π ∈ Π(μ, ν)} Q(π)` is bounded above by
`inf_{c ∈ C_b(X × Y)} (W_c(μ, ν) + (-Q)^*(-c))`. -/
theorem concaveCouplingInf_le_costRegularizedTransportInf
    (Q : ProbabilityMeasure (X × Y) → EReal) (hQ_bot : ∀ π, Q π ≠ ⊥)
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    (⨅ (π : TauCeti.Coupling μ ν), Q π.1) ≤
      ⨅ (cb : X × Y →ᵇ ℝ),
        realTransportInf (cb : X × Y → ℝ) μ.toMeasure ν.toMeasure +
          negConcaveCouplingConjugate Q μ ν cb := by
  refine le_iInf fun cb ↦ ?_
  have hpoint : ∀ π0 : TauCeti.Coupling μ ν,
      (⨅ (π : TauCeti.Coupling μ ν), Q π.1) ≤
        ((∫ z, cb z ∂π0.1.toMeasure : ℝ) : EReal) + negConcaveCouplingConjugate Q μ ν cb := by
    intro π0
    have h1 : (⨅ (π : TauCeti.Coupling μ ν), Q π.1) ≤ Q π0.1 :=
      iInf_le (fun π : TauCeti.Coupling μ ν ↦ Q π.1) π0
    have hconj : Q π0.1 - ((∫ z, cb z ∂π0.1.toMeasure : ℝ) : EReal) ≤
        negConcaveCouplingConjugate Q μ ν cb :=
      le_iSup (fun π : TauCeti.Coupling μ ν ↦
        Q π.1 - ((∫ z, cb z ∂π.1.toMeasure : ℝ) : EReal)) π0
    have hsum : Q π0.1 ≤ ((∫ z, cb z ∂π0.1.toMeasure : ℝ) : EReal) +
        negConcaveCouplingConjugate Q μ ν cb := by
      have hQπ : Q π0.1 ≠ ⊥ := hQ_bot π0.1
      by_cases hQtop : Q π0.1 = ⊤
      · rw [hQtop, EReal.top_sub_coe] at hconj
        rw [top_le_iff.mp hconj, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
        exact le_top
      · lift Q π0.1 to ℝ using ⟨hQtop, hQπ⟩ with q
        by_cases hctop : negConcaveCouplingConjugate Q μ ν cb = ⊤
        · rw [hctop, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
          exact le_top
        · have hcbot : negConcaveCouplingConjugate Q μ ν cb ≠ ⊥ := by
            intro hbot
            rw [hbot] at hconj
            exact not_le_of_gt (EReal.bot_lt_coe _) hconj
          lift negConcaveCouplingConjugate Q μ ν cb to ℝ using ⟨hctop, hcbot⟩ with w
          norm_cast at hconj ⊢
          linarith
    exact h1.trans hsum
  have hbdd :
      ((-‖cb‖ : ℝ) : EReal) ≤ realTransportInf (cb : X × Y → ℝ) μ.toMeasure ν.toMeasure := by
    refine le_realTransportInf fun π hπ ↦ ?_
    have hprob : IsProbabilityMeasure π := ⟨hπ.measure_univ_left.symm.trans μ.2.measure_univ⟩
    refine EReal.coe_le_coe_iff.mpr ?_
    calc
      -‖cb‖ = ∫ _, (-‖cb‖) ∂π := by simp
      _ ≤ ∫ z, cb z ∂π :=
        integral_mono (integrable_const _) (cb.integrable π) fun z ↦
          neg_le.mp ((neg_le_abs _).trans (Real.norm_eq_abs _ ▸ cb.norm_coe_le_norm z))
  have hne_bot : realTransportInf (cb : X × Y → ℝ) μ.toMeasure ν.toMeasure ≠ ⊥ := by
    intro hbot
    rw [hbot] at hbdd
    exact not_le_of_gt (EReal.bot_lt_coe _) hbdd
  by_cases hctop : negConcaveCouplingConjugate Q μ ν cb = ⊤
  · rw [hctop, EReal.add_top_of_ne_bot hne_bot]
    exact le_top
  · have hcbot : negConcaveCouplingConjugate Q μ ν cb ≠ ⊥ := by
      intro hbot
      let π0 : TauCeti.Coupling μ ν := TauCeti.Coupling.prod μ ν
      have hconj : Q π0.1 - ((∫ z, cb z ∂π0.1.toMeasure : ℝ) : EReal) ≤
          negConcaveCouplingConjugate Q μ ν cb :=
        le_iSup (fun π : TauCeti.Coupling μ ν ↦
          Q π.1 - ((∫ z, cb z ∂π.1.toMeasure : ℝ) : EReal)) π0
      rw [hbot] at hconj
      have hQπ : Q π0.1 ≠ ⊥ := hQ_bot π0.1
      by_cases hQtop : Q π0.1 = ⊤
      · rw [hQtop, EReal.top_sub_coe] at hconj
        exact top_ne_bot (top_le_iff.mp hconj).symm
      · lift Q π0.1 to ℝ using ⟨hQtop, hQπ⟩ with q
        exact not_le_of_gt (EReal.bot_lt_coe _) hconj
    lift negConcaveCouplingConjugate Q μ ν cb to ℝ using ⟨hctop, hcbot⟩ with w
    rw [realTransportInf_def]
    refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
    rcases eq_top_or_lt_top r with rfl | hr_lt_top
    · exact le_top
    · have hr_ne_bot : r ≠ ⊥ := by
        intro hbot
        rw [hbot] at hr
        exact not_lt_of_ge bot_le hr
      lift r to ℝ using ⟨hr_lt_top.ne, hr_ne_bot⟩ with r₀
      have hr' : (⨅ (π : Measure (X × Y)) (_ : TauCeti.IsCoupling π μ.toMeasure ν.toMeasure),
          ((∫ z, cb z ∂π : ℝ) : EReal)) < ((r₀ - w : ℝ) : EReal) := by
        by_contra hnot
        rw [not_lt] at hnot
        have h1 := add_le_add hnot (le_refl (w : EReal))
        rw [← EReal.coe_add, sub_add_cancel] at h1
        exact not_lt_of_ge h1 hr
      rw [iInf_lt_iff] at hr'
      obtain ⟨π, hr''⟩ := hr'
      rw [iInf_lt_iff] at hr''
      obtain ⟨hπ, hlt⟩ := hr''
      have hprob : IsProbabilityMeasure π := ⟨hπ.measure_univ_left.symm.trans μ.2.measure_univ⟩
      let πc : TauCeti.Coupling μ ν := ⟨⟨π, hprob⟩, hπ⟩
      have hlt_real : ∫ z, cb z ∂π < r₀ - w := EReal.coe_lt_coe_iff.mp hlt
      exact (hpoint πc).trans (by exact_mod_cast (by linarith : ∫ z, cb z ∂π + w ≤ r₀))

end Duality

end MeasureTheory
