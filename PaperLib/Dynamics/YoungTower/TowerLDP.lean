module

public import PaperLib.Dynamics.YoungTower.CorrelationDecay
public import PaperLib.Dynamics.YoungTower.HyperbolicTower
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Dynamics.BirkhoffSum.Average

import PaperLib.Dynamics.Birkhoff.BochnerErgodic
import PaperLib.Dynamics.BirkhoffSum.Basic
import PaperLib.Dynamics.YoungTower.LocalGartnerEllis
import PaperLib.Dynamics.YoungTower.RenewalPressure
import PaperLib.Dynamics.YoungTower.SinaiBowen
import PaperLib.Dynamics.YoungTower.SpectralGap
import PaperLib.Dynamics.YoungTower.TiltedPressure
import PaperLib.Dynamics.YoungTower.TowerCoboundary
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Local Large Deviations and Quotient Correlation Decay on Hyperbolic Young Towers

Proves the local large-deviation theorem under standard Lean axioms for bounded Hölder
non-coboundary observables on hyperbolic Young towers with exponential return-time tails
(Rey-Bellet–Young 2008, Theorems 3.1 and 4.1; Melbourne–Nicol 2008, Theorem 2.1), defines bounded
Hölder and $L^1$-coboundary predicates (`Dynamics.IsHolderBounded`, `Dynamics.IsL1Coboundary`), and
establishes quotient correlation decay and Birkhoff return-time limits under standard Lean axioms:

- Bounded-Hölder regularity (`continuous`, `measurable`, `integrable`, Lipschitz specializations)
  and $L^1$-coboundary / lifted-LDP APIs under standard Lean axioms
  (`IsHyperbolicYoungTower.hasLocalLDP_towerLift`,
  `IsHyperbolicYoungTower.hasLocalLDP_towerLift_iff`).
- Pullback of exponential correlation decay to $W^s$-constant observables on hyperbolic Young towers
  (`IsHyperbolicYoungTower.exponential_decay_of_correlations_quotient`).
- Pointwise Birkhoff ergodic limit of the return-time roof on base and tower
  (`IsHyperbolicYoungTower.ae_tendsto_birkhoffAverage_roof`,
  `IsHyperbolicYoungTower.ae_tendsto_birkhoffAverage_roof_tower`) for arbitrary hyperbolic Young
  towers (without requiring exponential tails).
- Lipschitz specialization on bounded metric spaces
  (`IsHyperbolicYoungTower.exists_hasLocalLDP_of_lipschitz`) and tower-lift existence
  (`IsHyperbolicYoungTower.exists_hasLocalLDP_towerLift`).

Base cases and hypothesis-sharpness counterexamples under standard Lean axioms live in
`PaperLib.Dynamics.YoungTower.Witnesses`.

## Main declarations

- `Dynamics.IsHolderBounded`, `Dynamics.IsL1Coboundary`,
  `Dynamics.IsHyperbolicYoungTower.hasLocalLDP_towerLift_iff`,
  `Dynamics.IsHyperbolicYoungTower.hasLocalLDP_towerLift`: regularity, coboundary, and tower-lift
  local LDP APIs under standard Lean axioms.
- `Dynamics.IsHyperbolicYoungTower.exponential_decay_of_correlations_quotient`:
  exponential correlation decay for $W^s$-constant observables on hyperbolic Young towers.
- `Dynamics.IsHyperbolicYoungTower.ae_tendsto_birkhoffAverage_roof`,
  `Dynamics.IsHyperbolicYoungTower.ae_tendsto_birkhoffAverage_roof_tower`:
  almost-sure Birkhoff average convergence of the return-time roof to `∫ y, (R y : ℝ) ∂ν`.
- `Dynamics.exists_hasLocalLDP_of_isHyperbolicYoungTower`: local large deviations of bounded Hölder
  non-$L^1$-coboundary observables on hyperbolic Young towers with exponential return-time tails.
- `Dynamics.IsHyperbolicYoungTower.exists_hasLocalLDP_of_lipschitz`,
  `Dynamics.IsHyperbolicYoungTower.exists_hasLocalLDP_towerLift`: Lipschitz-on-bounded-space and
  tower-lift specializations.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

open PaperLib.Dynamics

namespace Dynamics

/-! ### Bounded Hölder and $L^1$-Coboundary Predicates -/

section Predicates

/-- Bounded `η`-Hölder regularity predicate on a metric space `M`: `0 < η`, `φ` is uniformly
bounded, and `|φ x - φ y| ≤ C * (dist x y) ^ η` for some `C ≥ 0`. -/
def IsHolderBounded {M : Type*} [MetricSpace M] (η : ℝ) (φ : M → ℝ) : Prop :=
  0 < η ∧ (∃ B ≥ 0, ∀ x, |φ x| ≤ B) ∧ (∃ C ≥ 0, ∀ x y, |φ x - φ y| ≤ C * (dist x y) ^ η)

lemma isHolderBounded_def {M : Type*} [MetricSpace M] (η : ℝ) (φ : M → ℝ) :
    IsHolderBounded η φ ↔
      0 < η ∧ (∃ B ≥ 0, ∀ x, |φ x| ≤ B) ∧ (∃ C ≥ 0, ∀ x y, |φ x - φ y| ≤ C * (dist x y) ^ η) :=
  Iff.rfl

/-- Every bounded `η`-Hölder function (`η > 0`) on a metric space is continuous. -/
theorem IsHolderBounded.continuous {M : Type*} [MetricSpace M] {η : ℝ} {φ : M → ℝ}
    (h : IsHolderBounded η φ) : Continuous φ := by
  rcases h with ⟨hη, _, ⟨C, hC, hlip⟩⟩
  rw [Metric.continuous_iff]
  intro x ε hε
  have hC1 : 0 < C + 1 := by linarith
  refine ⟨(ε / (C + 1)) ^ (1 / η), Real.rpow_pos_of_pos (div_pos hε hC1) _, fun y hy ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 : |φ y - φ x| ≤ (C + 1) * (dist y x) ^ η :=
    (hlip y x).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg η))
  have h2 : (dist y x) ^ η < ((ε / (C + 1)) ^ (1 / η)) ^ η :=
    Real.rpow_lt_rpow dist_nonneg hy hη
  have h3 : ((ε / (C + 1)) ^ (1 / η)) ^ η = ε / (C + 1) := by
    rw [← Real.rpow_mul (div_pos hε hC1).le, one_div_mul_cancel hη.ne', Real.rpow_one]
  rw [h3] at h2
  have h4 : (C + 1) * (dist y x) ^ η < (C + 1) * (ε / (C + 1)) :=
    mul_lt_mul_of_pos_left h2 hC1
  rw [mul_div_cancel₀ ε hC1.ne'] at h4
  exact h1.trans_lt h4

/-- Every bounded `η`-Hölder function on a Borel metric space is Borel measurable. -/
theorem IsHolderBounded.measurable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {η : ℝ} {φ : M → ℝ} (h : IsHolderBounded η φ) : Measurable φ :=
  h.continuous.measurable

/-- Every bounded `η`-Hölder function on a Borel metric space is integrable with respect to any
finite measure. -/
theorem IsHolderBounded.integrable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {μ : Measure M} [IsFiniteMeasure μ] {η : ℝ} {φ : M → ℝ} (h : IsHolderBounded η φ) :
    Integrable φ μ := by
  rcases h.2.1 with ⟨B, _, hB⟩
  exact Integrable.of_bound h.measurable.aestronglyMeasurable B
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hB x)

/-- Every bounded Lipschitz function on a metric space satisfies `IsHolderBounded 1`. -/
theorem IsHolderBounded.of_lipschitzWith_bounded {M : Type*} [MetricSpace M] {φ : M → ℝ}
    {L : NNReal} (hlip : LipschitzWith L φ) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x, |φ x| ≤ B) :
    IsHolderBounded 1 φ :=
  ⟨zero_lt_one, ⟨B, hB0, hB⟩, ⟨L, L.2, fun x y ↦ by
    simpa [Real.dist_eq, Real.rpow_one] using hlip.dist_le_mul x y⟩⟩

/-- On a bounded metric space (`Bornology.IsBounded Set.univ`), every Lipschitz function is
automatically bounded and satisfies `IsHolderBounded 1`. -/
theorem IsHolderBounded.of_lipschitzWith_isBounded {M : Type*} [MetricSpace M] {φ : M → ℝ}
    {L : NNReal} (hlip : LipschitzWith L φ) (hbdd : Bornology.IsBounded (Set.univ : Set M)) :
    IsHolderBounded 1 φ := by
  by_cases hM : Nonempty M
  · rcases hM with ⟨x₀⟩
    rcases Metric.isBounded_iff.mp hbdd with ⟨D, hD⟩
    have hD0 : 0 ≤ D := le_trans dist_nonneg (hD (Set.mem_univ x₀) (Set.mem_univ x₀))
    refine IsHolderBounded.of_lipschitzWith_bounded hlip (by positivity : 0 ≤ |φ x₀| + L * D)
      fun x ↦ ?_
    have h1 : |φ x - φ x₀| ≤ (L : ℝ) * dist x x₀ := by
      simpa [Real.dist_eq] using hlip.dist_le_mul x x₀
    have h2 : |φ x| - |φ x₀| ≤ |φ x - φ x₀| := abs_sub_abs_le_abs_sub (φ x) (φ x₀)
    have h3 : dist x x₀ ≤ D := hD (Set.mem_univ x) (Set.mem_univ x₀)
    have hL0 : (0 : ℝ) ≤ (L : ℝ) := L.2
    nlinarith
  · refine IsHolderBounded.of_lipschitzWith_bounded hlip le_rfl fun x ↦ False.elim (hM ⟨x⟩)

/-- `φ : M → ℝ` is a `μ`-a.e. $L^1(\mu)$-coboundary for `T : M → M` if there exists `ψ ∈ L^1(μ)`
such that `φ x = ψ (T x) - ψ x` for `μ`-a.e. `x`. -/
def IsL1Coboundary {M : Type*} [MeasurableSpace M] (T : M → M) (μ : Measure M) (φ : M → ℝ) :
    Prop :=
  ∃ ψ : M → ℝ, Integrable ψ μ ∧ φ =ᵐ[μ] fun x ↦ ψ (T x) - ψ x

lemma isL1Coboundary_def {M : Type*} [MeasurableSpace M] (T : M → M) (μ : Measure M) (φ : M → ℝ) :
    IsL1Coboundary T μ φ ↔ ∃ ψ : M → ℝ, Integrable ψ μ ∧ φ =ᵐ[μ] fun x ↦ ψ (T x) - ψ x :=
  Iff.rfl

@[simp] lemma isL1Coboundary_zero {M : Type*} [MeasurableSpace M] (T : M → M) (μ : Measure M) :
    IsL1Coboundary T μ (0 : M → ℝ) :=
  ⟨0, integrable_zero M ℝ μ, ae_of_all _ fun _ ↦ by simp⟩

lemma isL1Coboundary_neg {M : Type*} [MeasurableSpace M] {T : M → M} {μ : Measure M} {φ : M → ℝ}
    (h : IsL1Coboundary T μ φ) : IsL1Coboundary T μ (-φ) := by
  rcases h with ⟨ψ, hψ, heq⟩
  refine ⟨-ψ, hψ.neg, ?_⟩
  filter_upwards [heq] with x hx
  simp only [Pi.neg_apply, hx]
  ring

/-- Pullback of an $L^1$-coboundary along a measure-preserving semiconjugacy `π ∘ F = T ∘ π`. -/
theorem IsL1Coboundary.comp_semiconj {N M : Type*} [MeasurableSpace N] [MeasurableSpace M]
    {F : N → N} {T : M → M} {ν : Measure N} {μ : Measure M} {π : N → M}
    (hπ : Function.Semiconj π F T) (hmp : MeasurePreserving π ν μ) {φ : M → ℝ}
    (h : IsL1Coboundary T μ φ) : IsL1Coboundary F ν (φ ∘ π) := by
  rcases h with ⟨ψ, hψ, heq⟩
  refine ⟨ψ ∘ π, hmp.integrable_comp_of_integrable hψ, ?_⟩
  filter_upwards [hmp.quasiMeasurePreserving.ae heq] with y hy
  simpa only [Function.comp_apply, hπ y] using hy

end Predicates

/-! ### Tower-Lift Local LDP and Base-Ergodic Birkhoff Helpers -/

section TowerHelpers

variable {M Q J : Type*} [MetricSpace M] [CompleteSpace M] [TopologicalSpace.SeparableSpace M]
  [MeasurableSpace M] [BorelSpace M]
  [MetricSpace Q] [CompleteSpace Q] [MeasurableSpace Q] [BorelSpace Q]
  [Countable J] [Nonempty J]
  {T : M → M} {Λ : Set M} {Ws Wu : Λ → Set Λ}
  {R : Λ → ℕ} {f : Λ → Λ} {ν : Measure Λ}
  {πbar : Λ → Q} {fbar : Q → Q} {m νbar : Measure Q} {P : J → Set Q}
  {β₁ K : ℝ}

/-- Equivalence under standard Lean axioms between a local LDP on `(M, T, towerModeledMeasure T ν)`
and on its tower lift `(YoungTower R, h.towerMap, YoungTower.measure ν R)` for measurable `φ`. -/
theorem IsHyperbolicYoungTower.hasLocalLDP_towerLift_iff
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K)
    {φ : M → ℝ} (hφ : Measurable φ) {U : Set ℝ} {I : ℝ → ℝ} :
    HasLocalLDP T (towerModeledMeasure T (R := R) ν) φ U I ↔
      HasLocalLDP h.towerMap (YoungTower.measure ν R) (φ ∘ towerProj T (R := R)) U I :=
  HasLocalLDP.comp_semiconj h.semiconj_towerProj h.measurePreserving_towerProj h.measurable_T hφ

/-- Lift under standard Lean axioms of a local LDP from `(M, T, towerModeledMeasure T ν)` to
`(YoungTower R, h.towerMap, YoungTower.measure ν R)` (without extra measurability assumptions). -/
theorem IsHyperbolicYoungTower.hasLocalLDP_towerLift
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K)
    {φ : M → ℝ} {U : Set ℝ} {I : ℝ → ℝ}
    (hldp : HasLocalLDP T (towerModeledMeasure T (R := R) ν) φ U I) :
    HasLocalLDP h.towerMap (YoungTower.measure ν R) (φ ∘ towerProj T (R := R)) U I :=
  hldp.pullback h.semiconj_towerProj h.measurePreserving_towerProj
    h.measurePreserving_modeled_T.quasiMeasurePreserving

attribute [-instance] InnerProductSpace.toNormedSpace in
/-- Birkhoff ergodic limit of the return-time roof `R` pulled back from an ergodic quotient
`(Q, fbar, νbar)` along `πbar` under standard Lean axioms. -/
theorem IsHyperbolicYoungTower.ae_tendsto_birkhoffAverage_roof_of_ergodic
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K)
    (herg : Ergodic fbar νbar) :
    ∀ᵐ x ∂ν, Tendsto (fun N : ℕ ↦ birkhoffAverage ℝ f (fun y ↦ (R y : ℝ)) N x)
      atTop (𝓝 (∫ y, (R y : ℝ) ∂ν)) := by
  have : IsProbabilityMeasure νbar := h.gibbsMarkov.isProbabilityMeasure_inv
  have hmp : MeasurePreserving πbar ν νbar := ⟨h.measurable_πbar, h.map_πbar_ν⟩
  have hquot_ae := herg.ae_tendsto_bochner_birkhoffAverage_integral h.integrable_quotRoof
  have hint_eq : ∫ q, (h.quotRoof q : ℝ) ∂νbar = ∫ y, (R y : ℝ) ∂ν := by
    let g : Q → ℝ := fun q ↦ (h.quotRoof q : ℝ)
    have hsm : AEStronglyMeasurable g νbar :=
      (measurable_from_top.comp h.measurable_quotRoof).aestronglyMeasurable
    have h1 : ∫ q, g q ∂(ν.map πbar) = ∫ y, g (πbar y) ∂ν :=
      integral_map h.measurable_πbar.aemeasurable (h.map_πbar_ν.symm ▸ hsm)
    rw [h.map_πbar_ν] at h1
    exact h1.trans (integral_congr_ae (ae_of_all _ fun y ↦ by simp only [g, h.quotRoof_apply]))
  rw [hint_eq] at hquot_ae
  filter_upwards [hmp.quasiMeasurePreserving.ae hquot_ae] with x hx
  have heq : (fun N : ℕ ↦ birkhoffAverage ℝ f (fun y ↦ (R y : ℝ)) N x) =
      (fun N : ℕ ↦ birkhoffAverage ℝ fbar (fun q ↦ (h.quotRoof q : ℝ)) N (πbar x)) := by
    funext N
    have hcomp : (fun y : Λ ↦ (R y : ℝ)) = (fun q : Q ↦ (h.quotRoof q : ℝ)) ∘ πbar :=
      funext fun y ↦ by simp only [Function.comp_apply, h.quotRoof_apply]
    rw [hcomp]
    exact h.semiconj_πbar.birkhoffAverage_comp_apply ℝ _ N x
  rwa [heq]

end TowerHelpers

/-! ### Quotient Correlation Decay and Birkhoff Roof Limits on Hyperbolic Young Towers -/

section CorrelationCorollaries

variable {M Q J : Type*} [MetricSpace M] [CompleteSpace M] [TopologicalSpace.SeparableSpace M]
  [MeasurableSpace M] [BorelSpace M]
  [MetricSpace Q] [CompleteSpace Q] [MeasurableSpace Q] [BorelSpace Q]
  [Countable J] [Nonempty J]
  {T : M → M} {Λ : Set M} {Ws Wu : Λ → Set Λ}
  {R : Λ → ℕ} {f : Λ → Λ} {ν : Measure Λ}
  {πbar : Λ → Q} {fbar : Q → Q} {m νbar : Measure Q} {P : J → Set Q}
  {β₁ K : ℝ}

attribute [-instance] InnerProductSpace.toNormedSpace in
/-- **Exponential decay of correlations for $W^s$-constant observables on hyperbolic Young towers**:
If a hyperbolic Young tower satisfies the exponential return-time tail bound
`(YoungTower.measure ν R).real {p | j < R p.baseProj} ≤ C₂ * β₂ ^ j` (`C₂ > 0`, `0 < β₂ < 1`),
then there exist `C₃ > 0` and `β₃ ∈ (0, 1)` such that every bounded symbolic-Lipschitz
`φ : YoungTower h.quotRoof → ℝ` and every bounded measurable `ψ : YoungTower h.quotRoof → ℝ`
pulled back along `h.quotTowerProj` satisfy exponential decay of correlations under
`(h.towerMap, YoungTower.measure ν R)`. -/
theorem IsHyperbolicYoungTower.exponential_decay_of_correlations_quotient
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K)
    {C₂ β₂ : ℝ} (hC₂ : 0 < C₂) (hβ₂_pos : 0 < β₂) (hβ₂_lt : β₂ < 1)
    (htail : ∀ j : ℕ,
      (YoungTower.measure ν R).real { p | j < R p.baseProj } ≤ C₂ * β₂ ^ j) :
    ∃ C₃ > 0, ∃ β₃ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (φ ψ : YoungTower h.quotRoof → ℝ),
        IsTowerBounded φ → IsTowerSymbolicLip φ →
        Measurable ψ → IsTowerBounded ψ →
        ∀ j : ℕ,
          |∫ p, φ (h.quotTowerProj p) * ψ (h.quotTowerProj (h.towerMap^[j] p))
              ∂(YoungTower.measure ν R) -
            (∫ p, φ (h.quotTowerProj p) ∂(YoungTower.measure ν R)) *
              (∫ p, ψ (h.quotTowerProj p) ∂(YoungTower.measure ν R))| ≤
            C₃ * towerSymbolicNorm φ * towerSupNorm ψ * β₃ ^ j := by
  have htail_q : ∀ j : ℕ,
      (YoungTower.measure νbar h.quotRoof).real { q | j < h.quotRoof q.baseProj } ≤
        C₂ * β₂ ^ j := fun j ↦ by
    rw [h.quotTower_tail_eq_tower_tail j]
    exact htail j
  obtain ⟨C₃, hC₃, β₃, hβ₃, hdec⟩ :=
    h.gibbsMarkov.exponential_decay_of_correlations_tower h.measurable_quotRoof
      h.one_le_quotRoof h.integrable_quotRoof h.exists_piece_quotRoof hC₂ hβ₂_pos hβ₂_lt htail_q
  refine ⟨C₃, hC₃, β₃, hβ₃, fun φ ψ hφb hφl hψm hψb j ↦ ?_⟩
  have hmp := h.measurePreserving_quotTowerProj
  have hφm : Measurable φ := hφl.measurable h.measurable_quotRoof
  have hmap_eq : (YoungTower.measure ν R).map h.quotTowerProj =
      YoungTower.measure νbar h.quotRoof := hmp.map_eq
  have hint_φ : ∫ p, φ (h.quotTowerProj p) ∂(YoungTower.measure ν R) =
      ∫ q, φ q ∂(YoungTower.measure νbar h.quotRoof) := by
    rw [← hmap_eq, integral_map h.measurable_quotTowerProj.aemeasurable
      (hmap_eq.symm ▸ hφm.aestronglyMeasurable)]
  have hint_ψ : ∫ p, ψ (h.quotTowerProj p) ∂(YoungTower.measure ν R) =
      ∫ q, ψ q ∂(YoungTower.measure νbar h.quotRoof) := by
    rw [← hmap_eq, integral_map h.measurable_quotTowerProj.aemeasurable
      (hmap_eq.symm ▸ hψm.aestronglyMeasurable)]
  have hprod_meas : Measurable (fun q : YoungTower h.quotRoof ↦
      φ q * ψ ((YoungTower.map fbar h.one_le_quotRoof)^[j] q)) :=
    hφm.mul (hψm.comp
      ((YoungTower.measurable_map h.gibbsMarkov.measurable_f h.measurable_quotRoof
        h.one_le_quotRoof).iterate j))
  have hint_prod : ∫ p, φ (h.quotTowerProj p) * ψ (h.quotTowerProj (h.towerMap^[j] p))
      ∂(YoungTower.measure ν R) =
      ∫ q, φ q * ψ ((YoungTower.map fbar h.one_le_quotRoof)^[j] q)
        ∂(YoungTower.measure νbar h.quotRoof) := by
    have hcomp_eq : (fun p : YoungTower R ↦
        φ (h.quotTowerProj p) * ψ (h.quotTowerProj (h.towerMap^[j] p))) =
        (fun q : YoungTower h.quotRoof ↦
          φ q * ψ ((YoungTower.map fbar h.one_le_quotRoof)^[j] q)) ∘ h.quotTowerProj := by
      funext p
      simp only [Function.comp_apply, (h.semiconj_quotTowerProj.iterate_right j) p,
        IsHyperbolicYoungTower.quotTowerMap_def]
    rw [hcomp_eq, ← hmap_eq, integral_map h.measurable_quotTowerProj.aemeasurable
      (hmap_eq.symm ▸ hprod_meas.aestronglyMeasurable)]
    rfl
  rw [hint_prod, hint_φ, hint_ψ]
  exact hdec φ ψ hφb hφl hψm hψb j

attribute [-instance] InnerProductSpace.toNormedSpace in
/-- **Almost-sure Birkhoff average convergence of the return-time roof on the base `Λ`**:
For any hyperbolic Young tower (including polynomial-tail towers without exponential tail bounds),
`birkhoffAverage ℝ f (fun y ↦ (R y : ℝ)) N x → ∫ y, (R y : ℝ) ∂ν` for `ν`-a.e. `x : Λ`. -/
theorem IsHyperbolicYoungTower.ae_tendsto_birkhoffAverage_roof
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K) :
    ∀ᵐ x ∂ν, Tendsto (fun N : ℕ ↦ birkhoffAverage ℝ f (fun y ↦ (R y : ℝ)) N x)
      atTop (𝓝 (∫ y, (R y : ℝ) ∂ν)) :=
  h.ae_tendsto_birkhoffAverage_roof_of_ergodic h.gibbsMarkov.ergodic

attribute [-instance] InnerProductSpace.toNormedSpace in
/-- **Almost-sure Birkhoff average convergence of the return-time roof lifted to the tower**:
For any hyperbolic Young tower, `birkhoffAverage ℝ f (fun y ↦ (R y : ℝ)) N p.baseProj →
∫ y, (R y : ℝ) ∂ν` for `(YoungTower.measure ν R)`-a.e. `p : YoungTower R`. -/
theorem IsHyperbolicYoungTower.ae_tendsto_birkhoffAverage_roof_tower
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K) :
    ∀ᵐ p ∂(YoungTower.measure ν R),
      Tendsto (fun N : ℕ ↦ birkhoffAverage ℝ f (fun y ↦ (R y : ℝ)) N p.baseProj)
        atTop (𝓝 (∫ y, (R y : ℝ) ∂ν)) :=
  ae_tower_of_ae_base h.measurable_R h.ae_tendsto_birkhoffAverage_roof

end CorrelationCorollaries

/-! ### Local Large Deviations on Hyperbolic Young Towers -/

section LocalLDPPillar

/-- **Local Large Deviations on Hyperbolic Young Towers with Exponential Tails**
(Rey-Bellet and Young 2008, *Ergodic Theory Dynam. Systems* 28, Theorems 3.1 and 4.1;
Melbourne and Nicol 2008, *Trans. Amer. Math. Soc.* 360, Theorem 2.1).
For any hyperbolic Young tower over a complete separable Borel metric space `M` whose return time
has exponential tails `(YoungTower.measure ν R).real {p | j < R p.baseProj} ≤ C₂ * β₂ ^ j`
(`C₂ > 0`, `0 < β₂ < 1`), every bounded `η`-Hölder observable `φ : M → ℝ` (`η > 0`) with
`∫ x, φ x ∂(towerModeledMeasure T ν) = 0` that is not an $L^1$-coboundary satisfies a local large
deviation principle on some open convex neighborhood `U` of `0` with strictly convex rate function
`I`. -/
theorem exists_hasLocalLDP_of_isHyperbolicYoungTower
    {M Q J : Type*} [MetricSpace M] [CompleteSpace M] [TopologicalSpace.SeparableSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [MetricSpace Q] [CompleteSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    [Countable J] [Nonempty J]
    {T : M → M} {Λ : Set M} {Ws Wu : Λ → Set Λ}
    {R : Λ → ℕ} {f : Λ → Λ} {ν : Measure Λ}
    {πbar : Λ → Q} {fbar : Q → Q} {m νbar : Measure Q} {P : J → Set Q}
    {β₁ K : ℝ}
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K)
    {C₂ β₂ : ℝ} (hC₂ : 0 < C₂) (hβ₂_pos : 0 < β₂) (hβ₂_lt : β₂ < 1)
    (htail : ∀ j : ℕ,
      (YoungTower.measure ν R).real { p | j < R p.baseProj } ≤ C₂ * β₂ ^ j)
    {η : ℝ} {φ : M → ℝ}
    (hφ_holder : IsHolderBounded η φ)
    (hφ_mean : ∫ x, φ x ∂(towerModeledMeasure T (R := R) ν) = 0)
    (hφ_ncob : ¬ IsL1Coboundary T (towerModeledMeasure T (R := R) ν) φ) :
    ∃ (U : Set ℝ) (I : ℝ → ℝ), HasLocalLDP T (towerModeledMeasure T (R := R) ν) φ U I := by
  have : IsProbabilityMeasure νbar := h.gibbsMarkov.isProbabilityMeasure_inv
  have : IsProbabilityMeasure (YoungTower.measure ν R) := h.isProbabilityMeasure_towerMeasure
  have : IsProbabilityMeasure (towerModeledMeasure T (R := R) ν) :=
    h.isProbabilityMeasure_towerModeledMeasure
  have hφ_m : Measurable φ := hφ_holder.measurable
  rcases hφ_holder with ⟨hη, ⟨B_φ, hBφ, hφ_bdd⟩, ⟨C_φ, hCφ, hφ_hol⟩⟩
  rcases h.exists_piece_quotRoof with ⟨Rj, hRj1, hRj_gcd, hRj_eq⟩
  obtain ⟨ρ, γ, C₀, C_u, C_err, u_sb, Φbar, hρ0, hρ1, hγ0, hγ1, hγ_eq, _, hCu, hCerr,
      hu_m, hΦm, hu_bdd, hcohom, hΦ_mean, hSB, hexcur⟩ :=
    h.exists_sinaiBowen_reduction hRj_eq hη hBφ hCφ hφ_m hφ_bdd hφ_hol hφ_mean
  obtain ⟨α, M_α, δ₀, hα0, hM_α1, hβM_α, hδ₀, hM_α, hSum_high, hInt_w, hInt_2w, hInt_3w⟩ :=
    h.exists_tilted_exp_params hRj1 hRj_eq hC₂ hβ₂_pos hβ₂_lt htail hρ0 hρ1 hγ_eq
  obtain ⟨t₁, ε_sub, Λ_p, w₁, ht₁, hε_sub, hΛ_C2, hΛ0, hdΛ0, hdom_mid, hint_gk, hgk_eq,
      h_sup, h_sub⟩ :=
    h.gibbsMarkov.exists_tilted_pressure_package h.measurable_quotRoof h.integrable_quotRoof
      hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hβM_α hM_α hδ₀ hSum_high hInt_w hInt_2w hInt_3w
      hΦm hSB hΦ_mean
  have hR_pos : 0 < ∫ y : Q, (h.quotRoof y : ℝ) ∂νbar :=
    lt_of_lt_of_le zero_lt_one <| (by simp : (1 : ℝ) = ∫ _y : Q, (1 : ℝ) ∂νbar).trans_le
      (integral_mono (integrable_const 1) h.integrable_quotRoof
        fun y ↦ by exact_mod_cast h.one_le_quotRoof y)
  have hddΛ0 : 0 < deriv (deriv Λ_p) 0 := by
    have hnn_int : 0 ≤ ∫ y : Q, (Φbar y + w₁.extZero y - w₁.extZero (fbar y)) ^ 2 ∂νbar :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hdd_nn : 0 ≤ deriv (deriv Λ_p) 0 := by nlinarith [hgk_eq]
    refine lt_of_le_of_ne hdd_nn fun heq_z ↦ hφ_ncob ?_
    have hint_z : ∫ y : Q, (Φbar y + w₁.extZero y - w₁.extZero (fbar y)) ^ 2 ∂νbar = 0 := by
      rw [← hgk_eq, ← heq_z, mul_zero]
    have hae_sq := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun _ ↦ sq_nonneg _) hint_gk).mp hint_z
    have hae_gk : ∀ᵐ y ∂νbar, Φbar y + w₁.extZero y - w₁.extZero (fbar y) = 0 :=
      hae_sq.mono fun _ hy ↦ sq_eq_zero_iff.mp hy
    have hg_m : Measurable w₁.extZero :=
      w₁.measurable_extZero
        (measurableSet_goodRoofSet h.gibbsMarkov.measurable_f h.measurable_quotRoof ρ)
        (measurable_roofEnvelope h.gibbsMarkov.measurable_f h.measurable_quotRoof ρ) hγ0
    exact h.exists_coboundary_of_quotient_cohomologous hρ0 hρ1 hα0 hCu hBφ
      hInt_3w hφ_m hφ_bdd hu_m hu_bdd hg_m w₁.abs_extZero_le_norm hcohom hae_gk
  let φ_Δ : YoungTower R → ℝ := φ ∘ towerProj T (R := R)
  have hφΔ_m : Measurable φ_Δ := hφ_m.comp (measurable_towerProj h.measurable_T)
  have hGm : ∀ n : ℕ, Measurable (birkhoffSum h.towerMap φ_Δ n) := fun n ↦ by
    unfold birkhoffSum
    exact Finset.measurable_sum _ fun i _ ↦
      hφΔ_m.comp (h.measurePreserving_towerMap.measurable.iterate i)
  have hGb : ∀ n : ℕ, ∃ B_n : ℝ, ∀ p : YoungTower R, |birkhoffSum h.towerMap φ_Δ n p| ≤ B_n :=
      fun n ↦ ⟨(n : ℝ) * B_φ, fun p ↦ by
    calc |birkhoffSum h.towerMap φ_Δ n p|
      _ ≤ ∑ i ∈ Finset.range n, |φ_Δ (h.towerMap^[i] p)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range n, B_φ := Finset.sum_le_sum fun _ _ ↦ hφ_bdd _
      _ = (n : ℝ) * B_φ := by simp⟩
  obtain ⟨t₂, ht₂, ht₂_le, hcgf⟩ :=
    h.gibbsMarkov.tendsto_cgf_of_quotient_excursion_bounds h.measurable_quotRoof
      h.one_le_quotRoof h.integrable_quotRoof hRj1 hRj_gcd hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hδ₀
      hSum_high hInt_w hInt_2w hΦm hSB ht₁ hε_sub hΛ_C2.continuousOn hΛ0 hdom_mid h_sup h_sub
      h.measurePreserving_quotTowerProj hGm hGb hCerr hexcur
  have hφΔ_mean : ∫ p, φ_Δ p ∂(YoungTower.measure ν R) = 0 := by
    rw [towerModeledMeasure_def, integral_map (measurable_towerProj h.measurable_T).aemeasurable
      (towerModeledMeasure_def T ν ▸
        (Integrable.of_bound hφ_m.aestronglyMeasurable B_φ
          (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using hφ_bdd z) :
            Integrable φ (towerModeledMeasure T (R := R) ν)).aestronglyMeasurable)] at hφ_mean
    exact hφ_mean
  have hΛ_C2_t₂ : ContDiffOn ℝ 2 Λ_p (Set.Ioo (-t₂) t₂) :=
    hΛ_C2.mono fun t ht ↦ ⟨by linarith [ht.1], ht.2.trans_le ht₂_le⟩
  obtain ⟨U, I, hldp_Δ⟩ :=
    hasLocalLDP_of_tendsto_localCGF h.measurePreserving_towerMap.measurable hφΔ_m hBφ
      (fun p ↦ hφ_bdd _) hφΔ_mean ht₂ hΛ_C2_t₂ hΛ0 hdΛ0 hddΛ0 hcgf
  exact ⟨U, I, (h.hasLocalLDP_towerLift_iff hφ_m).mpr hldp_Δ⟩

end LocalLDPPillar

/-! ### Standard Corollaries of the Local LDP Theorem -/

section LocalLDPCorollaries

variable {M Q J : Type*} [MetricSpace M] [CompleteSpace M] [TopologicalSpace.SeparableSpace M]
  [MeasurableSpace M] [BorelSpace M]
  [MetricSpace Q] [CompleteSpace Q] [MeasurableSpace Q] [BorelSpace Q]
  [Countable J] [Nonempty J]
  {T : M → M} {Λ : Set M} {Ws Wu : Λ → Set Λ}
  {R : Λ → ℕ} {f : Λ → Λ} {ν : Measure Λ}
  {πbar : Λ → Q} {fbar : Q → Q} {m νbar : Measure Q} {P : J → Set Q}
  {β₁ K : ℝ}

attribute [-instance] InnerProductSpace.toNormedSpace in
/-- **Local large deviations for Lipschitz observables on bounded metric spaces**:
On a bounded metric space (`Bornology.IsBounded Set.univ`), every Lipschitz centered
non-$L^1$-coboundary observable on a hyperbolic Young tower with exponential return-time tails
satisfies a local large deviation principle. -/
theorem IsHyperbolicYoungTower.exists_hasLocalLDP_of_lipschitz
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K)
    (hbdd : Bornology.IsBounded (Set.univ : Set M))
    {C₂ β₂ : ℝ} (hC₂ : 0 < C₂) (hβ₂_pos : 0 < β₂) (hβ₂_lt : β₂ < 1)
    (htail : ∀ j : ℕ,
      (YoungTower.measure ν R).real { p | j < R p.baseProj } ≤ C₂ * β₂ ^ j)
    {L : NNReal} {φ : M → ℝ} (hlip : LipschitzWith L φ)
    (hφ_mean : ∫ x, φ x ∂(towerModeledMeasure T (R := R) ν) = 0)
    (hφ_ncob : ¬ IsL1Coboundary T (towerModeledMeasure T (R := R) ν) φ) :
    ∃ (U : Set ℝ) (I : ℝ → ℝ), HasLocalLDP T (towerModeledMeasure T (R := R) ν) φ U I :=
  exists_hasLocalLDP_of_isHyperbolicYoungTower h hC₂ hβ₂_pos hβ₂_lt htail
    (IsHolderBounded.of_lipschitzWith_isBounded hlip hbdd) hφ_mean hφ_ncob

attribute [-instance] InnerProductSpace.toNormedSpace in
/-- **Tower-lifted local large deviations for bounded Hölder non-coboundaries**:
Under the hypotheses of `exists_hasLocalLDP_of_isHyperbolicYoungTower`, the tower lift
`φ ∘ towerProj T` satisfies a local large deviation principle on `(YoungTower R, h.towerMap,
YoungTower.measure ν R)`. -/
theorem IsHyperbolicYoungTower.exists_hasLocalLDP_towerLift
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K)
    {C₂ β₂ : ℝ} (hC₂ : 0 < C₂) (hβ₂_pos : 0 < β₂) (hβ₂_lt : β₂ < 1)
    (htail : ∀ j : ℕ,
      (YoungTower.measure ν R).real { p | j < R p.baseProj } ≤ C₂ * β₂ ^ j)
    {η : ℝ} {φ : M → ℝ}
    (hφ_holder : IsHolderBounded η φ)
    (hφ_mean : ∫ x, φ x ∂(towerModeledMeasure T (R := R) ν) = 0)
    (hφ_ncob : ¬ IsL1Coboundary T (towerModeledMeasure T (R := R) ν) φ) :
    ∃ (U : Set ℝ) (I : ℝ → ℝ),
      HasLocalLDP h.towerMap (YoungTower.measure ν R) (φ ∘ towerProj T (R := R)) U I := by
  obtain ⟨U, I, hldp⟩ :=
    exists_hasLocalLDP_of_isHyperbolicYoungTower h hC₂ hβ₂_pos hβ₂_lt htail
      hφ_holder hφ_mean hφ_ncob
  exact ⟨U, I, h.hasLocalLDP_towerLift hldp⟩

end LocalLDPCorollaries

end Dynamics
