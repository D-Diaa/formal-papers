module

public import PaperLib.Probability.StochasticCalculus.StieltjesIntegral.ProcessIntegral
public import TauCeti.MeasureTheory.Function.Lp.AbsolutelyContinuous

/-!
# Continuous-Time BV Admissible Trading Strategies, Cones, and BV-NFLVR Definitions

This module defines pathwise Stieltjes integrability, `a`-admissible bounded-variation trading
strategies, attainable terminal payoff cones, `L^∞`-bounded dominated payoffs, BV no-arbitrage
(`SatisfiesBVNoArbitrage`), and BV No Free Lunch with Vanishing Risk (`SatisfiesBVNFLVR`),
together with closure under scaling and invariance under mutually absolutely continuous probability
measures (`Q ≪ P` and `P ≪ Q`).

## Main declarations

* `ProbabilityTheory.IsPathwiseStieltjesIntegrable`,
  `ProbabilityTheory.isPathwiseStieltjesIntegrable_def`,
  `ProbabilityTheory.isPathwiseStieltjesIntegrable_iff`,
  `ProbabilityTheory.IsPathwiseStieltjesIntegrable.mono_ac`,
  `ProbabilityTheory.isPathwiseStieltjesIntegrable_iff_of_ac`,
  `ProbabilityTheory.isPathwiseStieltjesIntegrable_zero_left`,
  `ProbabilityTheory.IsPathwiseStieltjesIntegrable.smul_left`,
  `ProbabilityTheory.IsPathwiseStieltjesIntegrable.add_left`.
* `ProbabilityTheory.IsAdmissibleBVStrategy`, `ProbabilityTheory.isAdmissibleBVStrategy_def`,
  `ProbabilityTheory.isAdmissibleBVStrategy_iff`, `ProbabilityTheory.IsAdmissibleBVStrategy.nonneg`,
  `ProbabilityTheory.IsAdmissibleBVStrategy.isStronglyPredictable`,
  `ProbabilityTheory.IsAdmissibleBVStrategy.isPathwiseStieltjesIntegrable`,
  `ProbabilityTheory.IsAdmissibleBVStrategy.ae_ge_neg`,
  `ProbabilityTheory.IsAdmissibleBVStrategy.mono_ac`,
  `ProbabilityTheory.isAdmissibleBVStrategy_iff_of_ac`,
  `ProbabilityTheory.IsAdmissibleBVStrategy.mono_bound`,
  `ProbabilityTheory.IsAdmissibleBVStrategy.smul_nonneg`,
  `ProbabilityTheory.isAdmissibleBVStrategy_zero`.
* `ProbabilityTheory.admissibleTerminalCone`, `ProbabilityTheory.mem_admissibleTerminalCone_iff`,
  `ProbabilityTheory.admissibleTerminalCone_eq_of_ac`,
  `ProbabilityTheory.smul_mem_admissibleTerminalCone`.
* `ProbabilityTheory.dominatedBoundedPayoffs`, `ProbabilityTheory.mem_dominatedBoundedPayoffs_iff`,
  `ProbabilityTheory.dominatedBoundedPayoffs_eq_of_ac`.
* `ProbabilityTheory.SatisfiesBVNoArbitrage`, `ProbabilityTheory.satisfiesBVNoArbitrage_iff`,
  `ProbabilityTheory.satisfiesBVNoArbitrage_iff_of_ac`.
* `ProbabilityTheory.SatisfiesBVNFLVR`, `ProbabilityTheory.satisfiesBVNFLVR_iff`,
  `ProbabilityTheory.satisfiesBVNFLVR_iff_of_ac`,
  `ProbabilityTheory.SatisfiesBVNFLVR.satisfiesBVNoArbitrage`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section Definitions

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- A process `H : ℝ≥0 → Ω → ℝ` is **pathwise Stieltjes integrable** against `V` on `[0, T]` under
`P` if for `P`-almost every `ω`, `r ↦ V r.toNNReal ω` has bounded variation on `Icc 0 (T : ℝ)` and
`r ↦ H r.toNNReal ω` is integrable on `Ioc 0 (T : ℝ)` with respect to the total variation measure
of the finite-horizon Stieltjes vector measure `hV.vectorMeasureIcc T.coe_nonneg`. -/
def IsPathwiseStieltjesIntegrable (H V : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (P : Measure Ω) : Prop :=
  ∀ᵐ ω ∂P, ∃ hV : BoundedVariationOn (fun r : ℝ ↦ V r.toNNReal ω) (Icc 0 (T : ℝ)),
    IntegrableOn (fun r : ℝ ↦ H r.toNNReal ω) (Ioc 0 (T : ℝ))
      (hV.vectorMeasureIcc T.coe_nonneg).variation

/-- Definitional characterization of `IsPathwiseStieltjesIntegrable`. -/
theorem isPathwiseStieltjesIntegrable_def (H V : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (P : Measure Ω) :
    IsPathwiseStieltjesIntegrable H V T P =
      (∀ᵐ ω ∂P, ∃ hV : BoundedVariationOn (fun r : ℝ ↦ V r.toNNReal ω) (Icc 0 (T : ℝ)),
        IntegrableOn (fun r : ℝ ↦ H r.toNNReal ω) (Ioc 0 (T : ℝ))
          (hV.vectorMeasureIcc T.coe_nonneg).variation) := rfl

/-- Equivalence characterization of `IsPathwiseStieltjesIntegrable`. -/
@[simp, grind =]
theorem isPathwiseStieltjesIntegrable_iff {H V : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {P : Measure Ω} :
    IsPathwiseStieltjesIntegrable H V T P ↔
      ∀ᵐ ω ∂P, ∃ hV : BoundedVariationOn (fun r : ℝ ↦ V r.toNNReal ω) (Icc 0 (T : ℝ)),
        IntegrableOn (fun r : ℝ ↦ H r.toNNReal ω) (Ioc 0 (T : ℝ))
          (hV.vectorMeasureIcc T.coe_nonneg).variation := Iff.rfl

/-- Pathwise Stieltjes integrability transfers to any absolutely continuous measure. -/
theorem IsPathwiseStieltjesIntegrable.mono_ac {H V : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {P Q : Measure Ω}
    (h : IsPathwiseStieltjesIntegrable H V T P) (hQP : Q ≪ P) :
    IsPathwiseStieltjesIntegrable H V T Q := hQP.ae_le h

/-- Pathwise Stieltjes integrability is invariant under mutually absolutely continuous measures. -/
theorem isPathwiseStieltjesIntegrable_iff_of_ac {H V : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {P Q : Measure Ω}
    (hQP : Q ≪ P) (hPQ : P ≪ Q) :
    IsPathwiseStieltjesIntegrable H V T Q ↔ IsPathwiseStieltjesIntegrable H V T P :=
  ⟨fun h ↦ h.mono_ac hPQ, fun h ↦ h.mono_ac hQP⟩

/-- The zero integrand is pathwise Stieltjes integrable whenever `V` has `P`-a.s. bounded
variation on `[0, T]`. -/
theorem isPathwiseStieltjesIntegrable_zero_left {V : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {P : Measure Ω}
    (hV : ∀ᵐ ω ∂P, BoundedVariationOn (fun r : ℝ ↦ V r.toNNReal ω) (Icc 0 (T : ℝ))) :
    IsPathwiseStieltjesIntegrable (0 : ℝ≥0 → Ω → ℝ) V T P := by
  filter_upwards [hV] with ω hVω
  exact ⟨hVω, integrableOn_zero⟩

/-- Pathwise Stieltjes integrability is closed under real scalar multiplication. -/
theorem IsPathwiseStieltjesIntegrable.smul_left {H V : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {P : Measure Ω}
    (h : IsPathwiseStieltjesIntegrable H V T P) (c : ℝ) :
    IsPathwiseStieltjesIntegrable (c • H) V T P := by
  filter_upwards [h] with ω ⟨hVω, hint⟩
  exact ⟨hVω, hint.smul c⟩

/-- Pathwise Stieltjes integrability is closed under addition in the integrand. -/
theorem IsPathwiseStieltjesIntegrable.add_left {H₁ H₂ V : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    {P : Measure Ω} (h₁ : IsPathwiseStieltjesIntegrable H₁ V T P)
    (h₂ : IsPathwiseStieltjesIntegrable H₂ V T P) :
    IsPathwiseStieltjesIntegrable (H₁ + H₂) V T P := by
  filter_upwards [h₁, h₂] with ω ⟨hVω, hint₁⟩ ⟨_, hint₂⟩
  exact ⟨hVω, hint₁.add hint₂⟩

/-- A strategy `H : ℝ≥0 → Ω → ℝ` is **`a`-admissible** for the BV price process `V` on `[0, T]`
with respect to `(ℱ, P)` if `0 ≤ a`, `H` is strongly `ℱ`-predictable, `H` is pathwise Stieltjes
integrable against `V` on `[0, T]` under `P`, and `stieltjesProcessIntegral H V t ≥ᵐ[P] -a` for
every `t ≤ T`. -/
def IsAdmissibleBVStrategy (ℱ : Filtration ℝ≥0 m) (P : Measure Ω) (V : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (a : ℝ) (H : ℝ≥0 → Ω → ℝ) : Prop :=
  0 ≤ a ∧ IsStronglyPredictable ℱ H ∧ IsPathwiseStieltjesIntegrable H V T P ∧
    ∀ t ≤ T, ∀ᵐ ω ∂P, -a ≤ stieltjesProcessIntegral H V t ω

/-- Definitional characterization of `IsAdmissibleBVStrategy`. -/
theorem isAdmissibleBVStrategy_def (ℱ : Filtration ℝ≥0 m) (P : Measure Ω) (V : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (a : ℝ) (H : ℝ≥0 → Ω → ℝ) :
    IsAdmissibleBVStrategy ℱ P V T a H =
      (0 ≤ a ∧ IsStronglyPredictable ℱ H ∧ IsPathwiseStieltjesIntegrable H V T P ∧
        ∀ t ≤ T, ∀ᵐ ω ∂P, -a ≤ stieltjesProcessIntegral H V t ω) := rfl

/-- Equivalence characterization of `IsAdmissibleBVStrategy`. -/
@[simp, grind =]
theorem isAdmissibleBVStrategy_iff {ℱ : Filtration ℝ≥0 m} {P : Measure Ω} {V : ℝ≥0 → Ω → ℝ}
    {T : ℝ≥0} {a : ℝ} {H : ℝ≥0 → Ω → ℝ} :
    IsAdmissibleBVStrategy ℱ P V T a H ↔
      0 ≤ a ∧ IsStronglyPredictable ℱ H ∧ IsPathwiseStieltjesIntegrable H V T P ∧
        ∀ t ≤ T, ∀ᵐ ω ∂P, -a ≤ stieltjesProcessIntegral H V t ω := Iff.rfl

/-- Credit-limit nonnegativity projection for `IsAdmissibleBVStrategy`. -/
theorem IsAdmissibleBVStrategy.nonneg {ℱ : Filtration ℝ≥0 m} {P : Measure Ω} {V : ℝ≥0 → Ω → ℝ}
    {T : ℝ≥0} {a : ℝ} {H : ℝ≥0 → Ω → ℝ} (h : IsAdmissibleBVStrategy ℱ P V T a H) :
    0 ≤ a := h.1

/-- Predictability projection for `IsAdmissibleBVStrategy`. -/
theorem IsAdmissibleBVStrategy.isStronglyPredictable {ℱ : Filtration ℝ≥0 m} {P : Measure Ω}
    {V : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {a : ℝ} {H : ℝ≥0 → Ω → ℝ}
    (h : IsAdmissibleBVStrategy ℱ P V T a H) : IsStronglyPredictable ℱ H := h.2.1

/-- Pathwise Stieltjes integrability projection for `IsAdmissibleBVStrategy`. -/
theorem IsAdmissibleBVStrategy.isPathwiseStieltjesIntegrable {ℱ : Filtration ℝ≥0 m} {P : Measure Ω}
    {V : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {a : ℝ} {H : ℝ≥0 → Ω → ℝ}
    (h : IsAdmissibleBVStrategy ℱ P V T a H) : IsPathwiseStieltjesIntegrable H V T P := h.2.2.1

/-- Uniform lower bound projection for `IsAdmissibleBVStrategy`. -/
theorem IsAdmissibleBVStrategy.ae_ge_neg {ℱ : Filtration ℝ≥0 m} {P : Measure Ω} {V : ℝ≥0 → Ω → ℝ}
    {T : ℝ≥0} {a : ℝ} {H : ℝ≥0 → Ω → ℝ} (h : IsAdmissibleBVStrategy ℱ P V T a H)
    {t : ℝ≥0} (ht : t ≤ T) : ∀ᵐ ω ∂P, -a ≤ stieltjesProcessIntegral H V t ω := h.2.2.2 t ht

/-- Admissibility transfers to any absolutely continuous measure. -/
theorem IsAdmissibleBVStrategy.mono_ac {ℱ : Filtration ℝ≥0 m} {P Q : Measure Ω}
    {V : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {a : ℝ} {H : ℝ≥0 → Ω → ℝ}
    (h : IsAdmissibleBVStrategy ℱ P V T a H) (hQP : Q ≪ P) :
    IsAdmissibleBVStrategy ℱ Q V T a H :=
  ⟨h.1, h.2.1, h.2.2.1.mono_ac hQP, fun t ht ↦ hQP.ae_le (h.2.2.2 t ht)⟩

/-- Admissibility is invariant under mutually absolutely continuous measures. -/
theorem isAdmissibleBVStrategy_iff_of_ac {ℱ : Filtration ℝ≥0 m} {P Q : Measure Ω}
    {V : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {a : ℝ} {H : ℝ≥0 → Ω → ℝ} (hQP : Q ≪ P) (hPQ : P ≪ Q) :
    IsAdmissibleBVStrategy ℱ Q V T a H ↔ IsAdmissibleBVStrategy ℱ P V T a H :=
  ⟨fun h ↦ h.mono_ac hPQ, fun h ↦ h.mono_ac hQP⟩

/-- Relaxing the credit limit `a ≤ b` preserves admissibility. -/
theorem IsAdmissibleBVStrategy.mono_bound {ℱ : Filtration ℝ≥0 m} {P : Measure Ω}
    {V : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {a b : ℝ} {H : ℝ≥0 → Ω → ℝ}
    (h : IsAdmissibleBVStrategy ℱ P V T a H) (hab : a ≤ b) :
    IsAdmissibleBVStrategy ℱ P V T b H :=
  ⟨h.1.trans hab, h.2.1, h.2.2.1, fun t ht ↦ (h.2.2.2 t ht).mono fun _ hω ↦ by linarith⟩

/-- Nonnegative scalar multiplication preserves admissibility. -/
theorem IsAdmissibleBVStrategy.smul_nonneg {ℱ : Filtration ℝ≥0 m} {P : Measure Ω}
    {V : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {a c : ℝ} {H : ℝ≥0 → Ω → ℝ}
    (h : IsAdmissibleBVStrategy ℱ P V T a H) (hc : 0 ≤ c) :
    IsAdmissibleBVStrategy ℱ P V T (c * a) (c • H) := by
  refine ⟨mul_nonneg hc h.1, h.2.1.const_mul c, h.2.2.1.smul_left c, fun t ht ↦ ?_⟩
  filter_upwards [h.2.2.2 t ht] with ω hω
  change -(c * a) ≤ stieltjesProcessIntegral (fun s ω' ↦ c * H s ω') V t ω
  rw [stieltjesProcessIntegral_const_mul_left]
  nlinarith

/-- The zero strategy is `0`-admissible whenever `V` has `P`-a.s. bounded variation on `[0, T]`. -/
theorem isAdmissibleBVStrategy_zero (ℱ : Filtration ℝ≥0 m) (P : Measure Ω) {V : ℝ≥0 → Ω → ℝ}
    {T : ℝ≥0} (hV : ∀ᵐ ω ∂P, BoundedVariationOn (fun r : ℝ ↦ V r.toNNReal ω) (Icc 0 (T : ℝ))) :
    IsAdmissibleBVStrategy ℱ P V T 0 (0 : ℝ≥0 → Ω → ℝ) :=
  ⟨le_rfl, stronglyMeasurable_zero, isPathwiseStieltjesIntegrable_zero_left hV,
    fun t _ ↦ .of_forall fun ω ↦ by simp⟩

/-- The cone of terminal payoffs attainable by admissible BV strategies on `[0, T]`. -/
def admissibleTerminalCone (ℱ : Filtration ℝ≥0 m) (P : Measure Ω) (V : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) : Set (Ω → ℝ) :=
  {K | ∃ a : ℝ, ∃ H : ℝ≥0 → Ω → ℝ,
    IsAdmissibleBVStrategy ℱ P V T a H ∧ K = fun ω ↦ stieltjesProcessIntegral H V T ω}

/-- Definitional characterization of `admissibleTerminalCone`. -/
@[simp, grind =]
theorem mem_admissibleTerminalCone_iff {ℱ : Filtration ℝ≥0 m} {P : Measure Ω}
    {V : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {K : Ω → ℝ} :
    K ∈ admissibleTerminalCone ℱ P V T ↔
      ∃ a : ℝ, ∃ H : ℝ≥0 → Ω → ℝ,
        IsAdmissibleBVStrategy ℱ P V T a H ∧ K = fun ω ↦ stieltjesProcessIntegral H V T ω :=
  Iff.rfl

/-- `admissibleTerminalCone` depends only on the null sets of `P`. -/
theorem admissibleTerminalCone_eq_of_ac {ℱ : Filtration ℝ≥0 m} {P Q : Measure Ω}
    {V : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hQP : Q ≪ P) (hPQ : P ≪ Q) :
    admissibleTerminalCone ℱ Q V T = admissibleTerminalCone ℱ P V T := by
  ext K; simp only [mem_admissibleTerminalCone_iff, isAdmissibleBVStrategy_iff_of_ac hQP hPQ]

/-- The cone `admissibleTerminalCone` is closed under nonnegative scaling. -/
theorem smul_mem_admissibleTerminalCone {ℱ : Filtration ℝ≥0 m} {P : Measure Ω}
    {V : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {K : Ω → ℝ} (hK : K ∈ admissibleTerminalCone ℱ P V T)
    {c : ℝ} (hc : 0 ≤ c) : (c • K) ∈ admissibleTerminalCone ℱ P V T := by
  rcases hK with ⟨a, H, hadm, rfl⟩
  refine ⟨c * a, c • H, hadm.smul_nonneg hc, funext fun ω ↦ ?_⟩
  change c * stieltjesProcessIntegral H V T ω =
    stieltjesProcessIntegral (fun s ω' ↦ c * H s ω') V T ω
  rw [stieltjesProcessIntegral_const_mul_left]

/-- The set `C` of `L^∞(P)`-bounded payoffs dominated `P`-almost surely by an admissible terminal
payoff. -/
def dominatedBoundedPayoffs (ℱ : Filtration ℝ≥0 m) (P : Measure Ω) (V : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) : Set (Ω → ℝ) :=
  {g | AEStronglyMeasurable g P ∧ eLpNorm g ⊤ P < ⊤ ∧
    ∃ f ∈ admissibleTerminalCone ℱ P V T, g ≤ᵐ[P] f}

/-- Definitional characterization of `dominatedBoundedPayoffs`. -/
@[simp, grind =]
theorem mem_dominatedBoundedPayoffs_iff {ℱ : Filtration ℝ≥0 m} {P : Measure Ω}
    {V : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {g : Ω → ℝ} :
    g ∈ dominatedBoundedPayoffs ℱ P V T ↔
      AEStronglyMeasurable g P ∧ eLpNorm g ⊤ P < ⊤ ∧
        ∃ f ∈ admissibleTerminalCone ℱ P V T, g ≤ᵐ[P] f := Iff.rfl

/-- `dominatedBoundedPayoffs` depends only on the null sets of `P`. -/
theorem dominatedBoundedPayoffs_eq_of_ac {ℱ : Filtration ℝ≥0 m} {P Q : Measure Ω}
    {V : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hQP : Q ≪ P) (hPQ : P ≪ Q) :
    dominatedBoundedPayoffs ℱ Q V T = dominatedBoundedPayoffs ℱ P V T := by
  ext g
  have heLp : eLpNorm g ⊤ Q = eLpNorm g ⊤ P :=
    le_antisymm (eLpNorm_top_mono_ac g hQP) (eLpNorm_top_mono_ac g hPQ)
  simp only [mem_dominatedBoundedPayoffs_iff, admissibleTerminalCone_eq_of_ac hQP hPQ, heLp]
  exact and_congr ⟨fun h ↦ h.mono_ac hPQ, fun h ↦ h.mono_ac hQP⟩
    (and_congr Iff.rfl (exists_congr fun _ ↦ and_congr Iff.rfl ⟨fun h ↦ hPQ.ae_le h,
      fun h ↦ hQP.ae_le h⟩))

/-- **Bounded-variation No-Arbitrage (`BV-NA`)**: no nonnegative bounded payoff in `C` is
positive with positive `P`-measure. -/
def SatisfiesBVNoArbitrage (ℱ : Filtration ℝ≥0 m) (P : Measure Ω) (V : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) : Prop :=
  ∀ g ∈ dominatedBoundedPayoffs ℱ P V T, (0 ≤ᵐ[P] g) → g =ᵐ[P] 0

/-- Equivalence characterization of `SatisfiesBVNoArbitrage`. -/
@[simp, grind =]
theorem satisfiesBVNoArbitrage_iff {ℱ : Filtration ℝ≥0 m} {P : Measure Ω} {V : ℝ≥0 → Ω → ℝ}
    {T : ℝ≥0} :
    SatisfiesBVNoArbitrage ℱ P V T ↔
      ∀ g ∈ dominatedBoundedPayoffs ℱ P V T, (0 ≤ᵐ[P] g) → g =ᵐ[P] 0 := Iff.rfl

/-- `SatisfiesBVNoArbitrage` depends only on the null sets of `P`. -/
theorem satisfiesBVNoArbitrage_iff_of_ac {ℱ : Filtration ℝ≥0 m} {P Q : Measure Ω}
    {V : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hQP : Q ≪ P) (hPQ : P ≪ Q) :
    SatisfiesBVNoArbitrage ℱ Q V T ↔ SatisfiesBVNoArbitrage ℱ P V T := by
  simp only [satisfiesBVNoArbitrage_iff, dominatedBoundedPayoffs_eq_of_ac hQP hPQ]
  exact forall₂_congr fun _ _ ↦ imp_congr ⟨fun h ↦ hPQ.ae_le h, fun h ↦ hQP.ae_le h⟩
    ⟨fun h ↦ hPQ.ae_eq h, fun h ↦ hQP.ae_eq h⟩

/-- **Bounded-variation No Free Lunch with Vanishing Risk (`BV-NFLVR`)**: the `L^∞(P)`-closure of
`dominatedBoundedPayoffs` contains no nontrivial nonnegative payoff. -/
def SatisfiesBVNFLVR (ℱ : Filtration ℝ≥0 m) (P : Measure Ω) (V : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) : Prop :=
  ∀ f : Ω → ℝ, AEStronglyMeasurable f P → eLpNorm f ⊤ P < ⊤ → (0 ≤ᵐ[P] f) →
    (∃ u : ℕ → Ω → ℝ, (∀ n, u n ∈ dominatedBoundedPayoffs ℱ P V T) ∧
      Tendsto (fun n ↦ eLpNorm (u n - f) ⊤ P) atTop (𝓝 0)) →
    f =ᵐ[P] 0

/-- Equivalence characterization of `SatisfiesBVNFLVR`. -/
@[simp, grind =]
theorem satisfiesBVNFLVR_iff {ℱ : Filtration ℝ≥0 m} {P : Measure Ω} {V : ℝ≥0 → Ω → ℝ}
    {T : ℝ≥0} :
    SatisfiesBVNFLVR ℱ P V T ↔
      ∀ f : Ω → ℝ, AEStronglyMeasurable f P → eLpNorm f ⊤ P < ⊤ → (0 ≤ᵐ[P] f) →
        (∃ u : ℕ → Ω → ℝ, (∀ n, u n ∈ dominatedBoundedPayoffs ℱ P V T) ∧
          Tendsto (fun n ↦ eLpNorm (u n - f) ⊤ P) atTop (𝓝 0)) →
        f =ᵐ[P] 0 := Iff.rfl

/-- `SatisfiesBVNFLVR` depends only on the null sets of `P`. -/
theorem satisfiesBVNFLVR_iff_of_ac {ℱ : Filtration ℝ≥0 m} {P Q : Measure Ω}
    {V : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hQP : Q ≪ P) (hPQ : P ≪ Q) :
    SatisfiesBVNFLVR ℱ Q V T ↔ SatisfiesBVNFLVR ℱ P V T := by
  have heLp (h : Ω → ℝ) : eLpNorm h ⊤ Q = eLpNorm h ⊤ P :=
    le_antisymm (eLpNorm_top_mono_ac h hQP) (eLpNorm_top_mono_ac h hPQ)
  simp only [satisfiesBVNFLVR_iff, dominatedBoundedPayoffs_eq_of_ac hQP hPQ, heLp]
  exact forall_congr' fun f ↦ imp_congr ⟨fun h ↦ h.mono_ac hPQ, fun h ↦ h.mono_ac hQP⟩
    (imp_congr Iff.rfl (imp_congr ⟨fun h ↦ hPQ.ae_le h, fun h ↦ hQP.ae_le h⟩
      (imp_congr Iff.rfl ⟨fun h ↦ hPQ.ae_eq h, fun h ↦ hQP.ae_eq h⟩)))

/-- `BV-NFLVR` implies `BV-NA` (taking the constant approximating sequence `u _ = g`). -/
theorem SatisfiesBVNFLVR.satisfiesBVNoArbitrage {ℱ : Filtration ℝ≥0 m} {P : Measure Ω}
    {V : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (h : SatisfiesBVNFLVR ℱ P V T) :
    SatisfiesBVNoArbitrage ℱ P V T := by
  intro g hg hg0
  refine h g hg.1 hg.2.1 hg0 ⟨fun _ ↦ g, fun _ ↦ hg, ?_⟩
  simp

end Definitions

end ProbabilityTheory
