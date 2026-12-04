/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovProcess.FukushimaDirichlet
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Order.Cadlag

import PaperLib.Probability.MarkovProcess.DirichletHunt.CadlagFiltration
import PaperLib.Probability.MarkovProcess.DirichletHunt.CadlagRegularization
import PaperLib.Probability.MarkovProcess.DirichletHunt.HuntMarkovProperties
import PaperLib.Probability.MarkovProcess.DirichletHunt.QuasiLeftContinuity
import PaperLib.Probability.MarkovProcess.DirichletHunt.RationalTransition
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.Rat.Encodable
import Mathlib.MeasureTheory.Function.Floor

/-!
# Hunt Processes Associated with Regular Symmetric Dirichlet Forms

Develops the canonical `m`-symmetric Hunt process carrier
(`ProbabilityTheory.AssociatedHuntProcess`) on the one-point compactification `OnePoint E` of a
topological state space `E`, proves Fukushima–Oshima–Takeda's Hunt process association theorem
(Theorem 7.2.1) unconditionally under standard Lean axioms together with a resolvent-identification
corollary, and supplies sharpness counterexamples:

1. **Canonical Hunt process carrier & API** (`ProbabilityTheory.AssociatedHuntProcess`):
   right-continuous filtration, Markov path measures `ℙ^x`, càdlàg paths absorbed at the cemetery
   `∞ = none`, Markovian transition kernels `p_t`, Chapman–Kolmogorov, simple and strong Markov
   properties, quasi-left-continuity, `m`-symmetry, `L²(m)`-resolvent Laplace identification, and
   continuous compactly supported semigroup operator API.
2. **Fukushima–Oshima–Takeda Theorem 7.2.1** (`SymmetricDirichletForm.exists_associated_huntProcess`
   and `exists_associated_huntProcess_resolvent_ae`), proved unconditionally under standard Lean
   axioms from the `PaperLib/Probability/MarkovProcess/DirichletHunt/` construction.
3. **Sharpness counterexamples** (`singularPotentialDirichletForm`,
   `not_isRegular_singularPotentialDirichletForm`, `not_isOpenPosMeasure_dirac_counterexample`):
   failure of regularity via a dense-pole singular potential on `ℝ`, and failure of everywhere
   uniqueness of continuous versions without `IsOpenPosMeasure`.

## Main declarations

* `ProbabilityTheory.AssociatedHuntProcess` and semigroup/resolvent API.
* `ProbabilityTheory.SymmetricDirichletForm.exists_associated_huntProcess`,
  `ProbabilityTheory.SymmetricDirichletForm.exists_associated_huntProcess_resolvent_ae`.
* `ProbabilityTheory.singularPotentialDirichletForm`,
  `ProbabilityTheory.not_isRegular_singularPotentialDirichletForm`,
  `ProbabilityTheory.not_isOpenPosMeasure_dirac_counterexample`.
-/

public section

universe u v

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace MeasureTheory NNReal Topology CompactlySupported

namespace ProbabilityTheory

section HuntProcess

/-- An `m`-symmetric Hunt process on the one-point compactification `OnePoint E` associated with
a symmetric Dirichlet form `ℰ` on `L²(E, m)`. -/
structure AssociatedHuntProcess {E : Type u} [TopologicalSpace E] [MeasurableSpace E]
    {m : Measure E} (ℰ : SymmetricDirichletForm m) {mΔ : MeasurableSpace (OnePoint E)}
    {Ω : Type v} (mΩ : MeasurableSpace Ω) where
  /-- Compatibility of `mΔ` with the Alexandroff compactification topology on `OnePoint E`. -/
  measurable_eq_borel : mΔ = borel (OnePoint E)
  /-- Right-continuous filtration on `(Ω, mΩ)`. -/
  filt : Filtration ℝ≥0 mΩ
  /-- Right-continuity of `filt`. -/
  rightCont_filt : filt.IsRightContinuous
  /-- Family of path measures `ℙ^x` indexed by `x : OnePoint E`. -/
  prob : OnePoint E → @Measure Ω mΩ
  /-- Every `ℙ^x` is a probability measure. -/
  prob_isProb : ∀ x, IsProbabilityMeasure (prob x)
  /-- Measurability of `x ↦ ℙ^x(A)` with respect to `mΔ` for every `mΩ`-measurable event `A`. -/
  prob_measurable : ∀ A : Set Ω, MeasurableSet[mΩ] A → Measurable[mΔ] (fun x ↦ prob x A)
  /-- Sample paths `t ↦ X_t(ω)` valued in `OnePoint E`. -/
  path : ℝ≥0 → Ω → OnePoint E
  /-- Adaptedness of `path` to `filt`. -/
  adapted : @Adapted Ω ℝ≥0 mΩ _ (fun _ ↦ OnePoint E) (fun _ ↦ mΔ) filt path
  /-- Every sample path `t ↦ X_t(ω)` is càdlàg. -/
  isCadlag : ∀ ω, IsCadlag (fun t : ℝ≥0 ↦ path t ω)
  /-- Almost-sure initial law `X_0 = x` under `ℙ^x`. -/
  start_ae : ∀ x, ∀ᵐ ω ∂(prob x), path 0 ω = x
  /-- Cemetery absorption: once `X_s(ω) = ∞`, `X_t(ω) = ∞` for all `t ≥ s`. -/
  cemetery_absorbed : ∀ (ω : Ω) {s t : ℝ≥0}, s ≤ t →
    path s ω = OnePoint.infty → path t ω = OnePoint.infty
  /-- Transition Markov kernels `(p_t)_{t ≥ 0}` on `(OnePoint E, mΔ)`. -/
  transition : ℝ≥0 → @Kernel (OnePoint E) (OnePoint E) mΔ mΔ
  /-- Every transition kernel `p_t` is Markovian. -/
  transition_isMarkovKernel : ∀ t, @IsMarkovKernel (OnePoint E) (OnePoint E) mΔ mΔ (transition t)
  /-- The cemetery `∞` is an absorbing trap for every `p_t`. -/
  transition_none : ∀ t, transition t OnePoint.infty = @Measure.dirac (OnePoint E) mΔ OnePoint.infty
  /-- Marginal law of `X_t` under `ℙ^x` equals `p_t(x, ·)`. -/
  law_eq_transition : ∀ t x, @Measure.map Ω (OnePoint E) mΩ mΔ (path t) (prob x) = transition t x
  /-- Chapman–Kolmogorov semigroup identity `p_s ∘ₖ p_t = p_{s + t}`. -/
  chapman_kolmogorov : ∀ s t : ℝ≥0,
    @Kernel.comp (OnePoint E) (OnePoint E) (OnePoint E) mΔ mΔ mΔ (transition s) (transition t) =
      transition (s + t)
  /-- Simple Markov property at deterministic times `s, t ≥ 0`. -/
  markov_property : ∀ (x : OnePoint E) (s t : ℝ≥0) {B : Set Ω} {A : Set (OnePoint E)},
    MeasurableSet[filt s] B → MeasurableSet[mΔ] A →
    prob x (B ∩ path (s + t) ⁻¹' A) = ∫⁻ ω in B, transition t (path s ω) A ∂(prob x)
  /-- Strong Markov property at any `filt`-stopping time `τ`. -/
  strong_markov : ∀ (x : OnePoint E) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime filt τ)
    (t : ℝ≥0) {B : Set Ω} {A : Set (OnePoint E)},
    MeasurableSet[hτ.measurableSpace] B → MeasurableSet[mΔ] A →
    prob x (B ∩ {ω | τ ω < ⊤} ∩ {ω | path ((τ ω).untopD 0 + t) ω ∈ A}) =
      ∫⁻ ω in B ∩ {ω | τ ω < ⊤}, transition t (path ((τ ω).untopD 0) ω) A ∂(prob x)
  /-- Quasi-left-continuity along increasing sequences of `filt`-stopping times on `OnePoint E`. -/
  quasi_left_continuous : ∀ (x : OnePoint E) (τ : ℕ → Ω → WithTop ℝ≥0),
    Monotone τ → (∀ n, IsStoppingTime filt (τ n)) →
    ∀ᵐ ω ∂(prob x), (⨆ n, τ n) ω < ⊤ →
      Tendsto (fun n ↦ path ((τ n ω).untopD 0) ω) atTop
        (𝓝 (path (((⨆ n, τ n) ω).untopD 0) ω))
  /-- Symmetry of `p_t` with respect to `m` on `E` (vanishing at the cemetery `∞`). -/
  symmetric : ∀ (t : ℝ≥0) {f g : E → ℝ≥0∞}, Measurable f → Measurable g →
    ∫⁻ x : E, f x * ∫⁻ y : OnePoint E, Option.elim y 0 g ∂transition t (OnePoint.some x) ∂m =
      ∫⁻ x : E, g x * ∫⁻ y : OnePoint E, Option.elim y 0 f ∂transition t (OnePoint.some x) ∂m
  /-- Identification of the Laplace transform of `p_t` with `ℰ.resolvent` in `L²(m)`. -/
  resolvent_ae_eq : ∀ {α : ℝ} (hα : 0 < α) (f : C_c(E, ℝ)) (hf2 : MemLp (f : E → ℝ) 2 m),
    (fun x : E ↦ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) *
        ∫ y : OnePoint E, Option.elim y 0 (f : E → ℝ)
          ∂transition t.toNNReal (OnePoint.some x)) =ᵐ[m]
      ((ℰ.resolvent hα (hf2.toLp (f : E → ℝ)) : ℰ.domain) : E → ℝ)

section ExtendCompactSupport

variable {E : Type u} [TopologicalSpace E]

/-- Continuous extension of `f : C_c(E, ℝ)` to `OnePoint E` taking value `0` at `∞`. -/
def extendCompactSupport (f : C_c(E, ℝ)) : C(OnePoint E, ℝ) :=
  OnePoint.continuousMapMk f.toContinuousMap 0 <| by
    rw [hasBasis_coclosedCompact.tendsto_left_iff]
    intro s hs
    refine ⟨tsupport (f : E → ℝ), ⟨isClosed_tsupport _, f.hasCompactSupport⟩, fun x hx ↦ ?_⟩
    simpa [image_eq_zero_of_notMem_tsupport hx] using mem_of_mem_nhds hs

/-- Definitional unfolding of `extendCompactSupport`. -/
theorem extendCompactSupport_def (f : C_c(E, ℝ)) :
    extendCompactSupport f =
      OnePoint.continuousMapMk f.toContinuousMap 0 (by
        rw [hasBasis_coclosedCompact.tendsto_left_iff]
        intro s hs
        refine ⟨tsupport (f : E → ℝ), ⟨isClosed_tsupport _, f.hasCompactSupport⟩, fun x hx ↦ ?_⟩
        simpa [image_eq_zero_of_notMem_tsupport hx] using mem_of_mem_nhds hs) := by rfl

/-- Evaluation of `extendCompactSupport f` at `OnePoint.some x` equals `f x`. -/
@[simp, grind =]
theorem extendCompactSupport_some (f : C_c(E, ℝ)) (x : E) :
    extendCompactSupport f (OnePoint.some x) = f x := by
  rw [extendCompactSupport_def]; rfl

/-- Evaluation of `extendCompactSupport f` at the cemetery `OnePoint.infty` equals `0`. -/
@[simp, grind =]
theorem extendCompactSupport_infty (f : C_c(E, ℝ)) :
    extendCompactSupport f OnePoint.infty = 0 := by
  rw [extendCompactSupport_def]; rfl

/-- Evaluation of `extendCompactSupport f` at `none` equals `0`. -/
theorem extendCompactSupport_none (f : C_c(E, ℝ)) :
    extendCompactSupport f none = 0 :=
  extendCompactSupport_infty f

/-- On all of `OnePoint E`, `extendCompactSupport f y` equals `Option.elim y 0 f`. -/
theorem extendCompactSupport_eq_option_elim (f : C_c(E, ℝ)) (y : OnePoint E) :
    extendCompactSupport f y = Option.elim y 0 (f : E → ℝ) := by
  induction y using OnePoint.rec with
  | infty =>
    change extendCompactSupport f OnePoint.infty = (OnePoint.infty : OnePoint E).elim 0 (f : E → ℝ)
    rw [extendCompactSupport_infty, OnePoint.elim_infty]
  | coe x =>
    change extendCompactSupport f (OnePoint.some x) = (OnePoint.some x).elim 0 (f : E → ℝ)
    rw [extendCompactSupport_some, OnePoint.elim_some]

/-- Any compactly supported continuous function `f : C_c(E, ℝ)` extended by `0` at `none` is
uniformly bounded on `OnePoint E`. -/
theorem exists_bound_extendCompactSupport (f : C_c(E, ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : OnePoint E, |Option.elim y 0 (f : E → ℝ)| ≤ C := by
  have hcomp : IsCompact (Set.range (fun y : OnePoint E ↦ |extendCompactSupport f y|)) :=
    isCompact_range (extendCompactSupport f).continuous.abs
  obtain ⟨C, hC⟩ := hcomp.bddAbove
  refine ⟨max C 0, le_max_right _ _, fun y ↦ ?_⟩
  rw [← extendCompactSupport_eq_option_elim]
  exact (hC ⟨y, rfl⟩).trans (le_max_left _ _)

end ExtendCompactSupport

section AssociatedHuntProcessAPI

variable {E : Type u} [TopologicalSpace E] [MeasurableSpace E] {m : Measure E}
  {ℰ : SymmetricDirichletForm m} {mΔ : MeasurableSpace (OnePoint E)} {Ω : Type v}
  {mΩ : MeasurableSpace Ω}

namespace AssociatedHuntProcess

/-- The measurable structure `mΔ` on `OnePoint E` is the Borel `σ`-algebra of the Alexandroff
compactification topology. -/
theorem borelSpace (H : AssociatedHuntProcess (mΔ := mΔ) ℰ mΩ) :
    @BorelSpace (OnePoint E) _ mΔ :=
  ⟨H.measurable_eq_borel⟩

/-- The path measure `H.prob x` assigns measure `1` to the whole space. -/
theorem prob_univ (H : AssociatedHuntProcess (mΔ := mΔ) ℰ mΩ) (x : OnePoint E) :
    H.prob x Set.univ = 1 :=
  (H.prob_isProb x).measure_univ

/-- The transition kernel `H.transition t` is Markovian: `H.transition t x univ = 1`. -/
theorem transition_univ (H : AssociatedHuntProcess (mΔ := mΔ) ℰ mΩ) (t : ℝ≥0) (x : OnePoint E) :
    H.transition t x Set.univ = 1 :=
  (H.transition_isMarkovKernel t).isProbabilityMeasure x |>.measure_univ

/-- At `t = 0`, `H.transition 0 x` is the Dirac measure at `x`. -/
theorem transition_zero_apply (H : AssociatedHuntProcess (mΔ := mΔ) ℰ mΩ) (x : OnePoint E) :
    H.transition 0 x = @Measure.dirac (OnePoint E) mΔ x := by
  have hprob : IsProbabilityMeasure (H.prob x) := H.prob_isProb x
  rw [← H.law_eq_transition 0 x,
    @Measure.map_congr Ω (OnePoint E) mΩ mΔ (H.prob x) (H.path 0) (fun _ ↦ x) (H.start_ae x),
    @Measure.map_const Ω (OnePoint E) mΩ mΔ (H.prob x) x, H.prob_univ x, one_smul]

/-- At `t = 0`, `H.transition 0` equals the identity kernel on `(OnePoint E, mΔ)`. -/
theorem transition_zero (H : AssociatedHuntProcess (mΔ := mΔ) ℰ mΩ) :
    H.transition 0 = @Kernel.id (OnePoint E) mΔ := by
  refine @Kernel.ext (OnePoint E) (OnePoint E) mΔ mΔ _ _ fun x ↦ ?_
  rw [H.transition_zero_apply x, @Kernel.id_apply (OnePoint E) mΔ x]

/-- Semigroup composition of transition kernels: `H.transition (s + t) = p_s ∘ₖ p_t`. -/
theorem transition_add (H : AssociatedHuntProcess (mΔ := mΔ) ℰ mΩ) (s t : ℝ≥0) :
    H.transition (s + t) =
      @Kernel.comp (OnePoint E) (OnePoint E) (OnePoint E) mΔ mΔ mΔ
        (H.transition s) (H.transition t) :=
  (H.chapman_kolmogorov s t).symm

/-- Chapman–Kolmogorov evaluation on a measurable set `A`. -/
theorem transition_add_apply (H : AssociatedHuntProcess (mΔ := mΔ) ℰ mΩ) (s t : ℝ≥0)
    (x : OnePoint E) {A : Set (OnePoint E)} (hA : MeasurableSet[mΔ] A) :
    H.transition (s + t) x A = ∫⁻ y, H.transition s y A ∂(H.transition t x) := by
  rw [H.transition_add s t, @Kernel.comp_apply' _ _ _ mΔ mΔ mΔ _ _ x A hA]

/-- Semigroup action `(P_t f)(x) = ∫ y, f̃(y) ∂p_t(x, dy)` for `f : C_c(E, ℝ)` and
`x : OnePoint E`. -/
noncomputable def semigroupOp (H : AssociatedHuntProcess (mΔ := mΔ) ℰ mΩ) (t : ℝ≥0)
    (f : C_c(E, ℝ)) (x : OnePoint E) : ℝ :=
  ∫ y : OnePoint E, Option.elim y 0 (f : E → ℝ) ∂H.transition t x

/-- Definitional unfolding of `AssociatedHuntProcess.semigroupOp`. -/
theorem semigroupOp_def (H : AssociatedHuntProcess (mΔ := mΔ) ℰ mΩ) (t : ℝ≥0)
    (f : C_c(E, ℝ)) (x : OnePoint E) :
    H.semigroupOp t f x = ∫ y : OnePoint E, Option.elim y 0 (f : E → ℝ) ∂H.transition t x := by rfl

/-- Evaluation formula for `AssociatedHuntProcess.semigroupOp`. -/
theorem semigroupOp_apply (H : AssociatedHuntProcess (mΔ := mΔ) ℰ mΩ) (t : ℝ≥0)
    (f : C_c(E, ℝ)) (x : OnePoint E) :
    H.semigroupOp t f x = ∫ y : OnePoint E, Option.elim y 0 (f : E → ℝ) ∂H.transition t x := by rfl

/-- At the cemetery `OnePoint.infty`, `H.semigroupOp t f OnePoint.infty = 0`. -/
@[simp, grind =]
theorem semigroupOp_infty (H : AssociatedHuntProcess (mΔ := mΔ) ℰ mΩ) (t : ℝ≥0) (f : C_c(E, ℝ)) :
    H.semigroupOp t f OnePoint.infty = 0 := by
  have hBorel : @BorelSpace (OnePoint E) _ mΔ := H.borelSpace
  have hcont : Continuous (fun y : OnePoint E ↦ Option.elim y 0 (f : E → ℝ)) := by
    simpa only [← extendCompactSupport_eq_option_elim] using (extendCompactSupport f).continuous
  let _ : MeasurableSpace (OnePoint E) := mΔ
  rw [semigroupOp_apply, H.transition_none t,
    integral_dirac' (fun y : OnePoint E ↦ Option.elim y 0 (f : E → ℝ)) OnePoint.infty
      hcont.stronglyMeasurable]
  change (OnePoint.infty : OnePoint E).elim 0 (f : E → ℝ) = 0
  rw [OnePoint.elim_infty]

/-- At the cemetery `none`, `H.semigroupOp t f none = 0`. -/
theorem semigroupOp_none (H : AssociatedHuntProcess (mΔ := mΔ) ℰ mΩ) (t : ℝ≥0) (f : C_c(E, ℝ)) :
    H.semigroupOp t f none = 0 :=
  H.semigroupOp_infty t f

/-- At time `t = 0`, `H.semigroupOp 0 f x = Option.elim x 0 f`. -/
@[simp, grind =]
theorem semigroupOp_zero (H : AssociatedHuntProcess (mΔ := mΔ) ℰ mΩ)
    (f : C_c(E, ℝ)) (x : OnePoint E) :
    H.semigroupOp 0 f x = Option.elim x 0 (f : E → ℝ) := by
  have hBorel : @BorelSpace (OnePoint E) _ mΔ := H.borelSpace
  have hcont : Continuous (fun y : OnePoint E ↦ Option.elim y 0 (f : E → ℝ)) := by
    simpa only [← extendCompactSupport_eq_option_elim] using (extendCompactSupport f).continuous
  let _ : MeasurableSpace (OnePoint E) := mΔ
  rw [semigroupOp_apply, H.transition_zero_apply x,
    integral_dirac' (fun y : OnePoint E ↦ Option.elim y 0 (f : E → ℝ)) x hcont.stronglyMeasurable]

/-- Expectation representation `(P_t f)(x) = 𝔼^x[f̃(X_t)]`. -/
theorem semigroupOp_eq_integral_prob (H : AssociatedHuntProcess (mΔ := mΔ) ℰ mΩ) (t : ℝ≥0)
    (f : C_c(E, ℝ)) (x : OnePoint E) :
    H.semigroupOp t f x = ∫ ω, Option.elim (H.path t ω) 0 (f : E → ℝ) ∂(H.prob x) := by
  have hBorel : @BorelSpace (OnePoint E) _ mΔ := H.borelSpace
  have hm : @Measurable Ω (OnePoint E) mΩ mΔ (H.path t) := (H.adapted t).mono (H.filt.le t) le_rfl
  have hcont : Continuous (fun y : OnePoint E ↦ Option.elim y 0 (f : E → ℝ)) := by
    simpa only [← extendCompactSupport_eq_option_elim] using (extendCompactSupport f).continuous
  let _ : MeasurableSpace (OnePoint E) := mΔ
  rw [semigroupOp_apply, ← H.law_eq_transition t x,
    integral_map hm.aemeasurable hcont.aestronglyMeasurable]

/-- Uniform bound for `|H.semigroupOp t f x|` on `ℝ≥0 × OnePoint E`. -/
theorem abs_semigroupOp_le (H : AssociatedHuntProcess (mΔ := mΔ) ℰ mΩ) {C : ℝ}
    (f : C_c(E, ℝ)) (hC : ∀ y : OnePoint E, |Option.elim y 0 (f : E → ℝ)| ≤ C)
    (t : ℝ≥0) (x : OnePoint E) :
    |H.semigroupOp t f x| ≤ C := by
  have hprob : IsProbabilityMeasure (H.prob x) := H.prob_isProb x
  rw [H.semigroupOp_eq_integral_prob t f x, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hle : ∫ ω, ‖Option.elim (H.path t ω) 0 (f : E → ℝ)‖ ∂(H.prob x) ≤
      ∫ _ : Ω, C ∂(H.prob x) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const C)
      (ae_of_all _ fun ω ↦ hC (H.path t ω))
  rwa [integral_const, Measure.real_def, H.prob_univ x, ENNReal.toReal_one, one_smul] at hle

/-- Right-continuity of `t ↦ H.semigroupOp t f x` on `ℝ≥0`. -/
theorem isRightContinuous_semigroupOp (H : AssociatedHuntProcess (mΔ := mΔ) ℰ mΩ)
    (f : C_c(E, ℝ)) (x : OnePoint E) :
    IsRightContinuous (fun t : ℝ≥0 ↦ H.semigroupOp t f x) := by
  intro t₀
  have hprob : IsProbabilityMeasure (H.prob x) := H.prob_isProb x
  have hBorel : @BorelSpace (OnePoint E) _ mΔ := H.borelSpace
  obtain ⟨C, _, hC⟩ := exists_bound_extendCompactSupport f
  have hcont : Continuous (fun y : OnePoint E ↦ Option.elim y 0 (f : E → ℝ)) := by
    simpa only [← extendCompactSupport_eq_option_elim] using (extendCompactSupport f).continuous
  simp_rw [H.semigroupOp_eq_integral_prob]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C) ?_ ?_
    (integrable_const C) ?_
  · refine Eventually.of_forall fun t ↦ ?_
    have hm : @Measurable Ω (OnePoint E) mΩ mΔ (H.path t) :=
      (H.adapted t).mono (H.filt.le t) le_rfl
    exact (hcont.aestronglyMeasurable.comp_measurable hm)
  · exact Eventually.of_forall fun t ↦ ae_of_all _ fun ω ↦ hC (H.path t ω)
  · exact ae_of_all _ fun ω ↦ (hcont.tendsto _).comp ((H.isCadlag ω).isRightContinuous t₀)

/-- Measurability of `t ↦ H.semigroupOp t f x` on `ℝ≥0`. -/
theorem measurable_semigroupOp (H : AssociatedHuntProcess (mΔ := mΔ) ℰ mΩ)
    (f : C_c(E, ℝ)) (x : OnePoint E) :
    Measurable (fun t : ℝ≥0 ↦ H.semigroupOp t f x) := by
  let g : ℝ≥0 → ℝ := fun t ↦ H.semigroupOp t f x
  let q (n : ℕ) (k : ℕ) : ℝ≥0 := ((k + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n
  let approx (n : ℕ) (t : ℝ≥0) : ℝ := g (q n (Nat.floor ((2 : ℝ) ^ n * (t : ℝ))))
  have hmeas (n : ℕ) : Measurable (approx n) := by
    let idx : ℝ≥0 → ℕ := fun t ↦ Nat.floor ((2 : ℝ) ^ n * (t : ℝ))
    have hidx : Measurable idx :=
      Nat.measurable_floor.comp (measurable_const.mul measurable_coe_nnreal_real)
    exact (measurable_from_top (f := fun k : ℕ ↦ g (q n k))).comp hidx
  refine measurable_of_tendsto_metrizable hmeas (tendsto_pi_nhds.mpr fun t ↦ ?_)
  have hrc : Tendsto g (𝓝[Set.Ioi t] t) (𝓝 (g t)) := H.isRightContinuous_semigroupOp f x t
  refine hrc.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
  · rw [← NNReal.tendsto_coe]
    have hpow : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (2 : ℝ)⁻¹ < 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add hpow) (fun n ↦ ?_) (fun n ↦ ?_)
    · have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      dsimp only [Function.comp_apply, q]; push_cast
      exact (le_div_iff₀ h2).mpr (by
        linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ n * (t : ℝ))])
    · have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hfl := Nat.floor_le (by positivity : 0 ≤ (2 : ℝ) ^ n * (t : ℝ))
      dsimp only [Function.comp_apply, q]; push_cast
      rw [div_le_iff₀ h2]; nlinarith [inv_mul_cancel₀ h2.ne']
  · exact Eventually.of_forall fun n ↦ by
      have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      rw [Set.mem_Ioi, ← NNReal.coe_lt_coe]
      dsimp only [q]; push_cast
      exact (lt_div_iff₀ h2).mpr (by
        have hlt := Nat.lt_floor_add_one ((2 : ℝ) ^ n * (t : ℝ))
        linarith)

/-- Right-continuity of `t ↦ Real.exp (-α * t) * H.semigroupOp t.toNNReal f x` on `ℝ`. -/
theorem isRightContinuous_exp_mul_semigroupOp (H : AssociatedHuntProcess (mΔ := mΔ) ℰ mΩ)
    (α : ℝ) (f : C_c(E, ℝ)) (x : OnePoint E) :
    IsRightContinuous (fun t : ℝ ↦ Real.exp (-α * t) * H.semigroupOp t.toNNReal f x) := by
  intro t₀
  have hexp : ContinuousWithinAt (fun t : ℝ ↦ Real.exp (-α * t)) (Set.Ioi t₀) t₀ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousWithinAt
  refine hexp.mul ?_
  by_cases ht₀ : 0 ≤ t₀
  · have hm : MapsTo Real.toNNReal (Set.Ioi t₀) (Set.Ioi t₀.toNNReal) := fun t ht ↦ by
      rw [Set.mem_Ioi] at ht ⊢
      exact (Real.lt_toNNReal_iff_coe_lt).mpr (by rwa [Real.coe_toNNReal t₀ ht₀])
    exact (H.isRightContinuous_semigroupOp f x t₀.toNNReal).comp
      continuous_real_toNNReal.continuousAt.continuousWithinAt hm
  · push Not at ht₀
    have hev : ∀ᶠ t in 𝓝[Set.Ioi t₀] t₀,
        H.semigroupOp t.toNNReal f x = H.semigroupOp t₀.toNNReal f x := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds ht₀)] with t ht
      rw [Real.toNNReal_of_nonpos ht.le, Real.toNNReal_of_nonpos ht₀.le]
    exact continuousWithinAt_const.congr_of_eventuallyEq hev
      (by rw [Real.toNNReal_of_nonpos ht₀.le])

/-- Integrability of `t ↦ Real.exp (-α * t) * H.semigroupOp t.toNNReal f x` on `(0, ∞)` for
every `α > 0`, `f : C_c(E, ℝ)`, and `x : OnePoint E`. -/
theorem integrableOn_exp_mul_semigroupOp (H : AssociatedHuntProcess (mΔ := mΔ) ℰ mΩ) {α : ℝ}
    (hα : 0 < α) (f : C_c(E, ℝ)) (x : OnePoint E) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-α * t) * H.semigroupOp t.toNNReal f x) (Set.Ioi 0) := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_extendCompactSupport f
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ Real.exp (-α * t) * H.semigroupOp t.toNNReal f x)
      (volume.restrict (Set.Ioi 0)) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
      ((H.measurable_semigroupOp f x).comp measurable_real_toNNReal)).aestronglyMeasurable
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).const_mul C).mono' hmeas ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm C]
  exact mul_le_mul_of_nonneg_left (H.abs_semigroupOp_le f hC t.toNNReal x) (Real.exp_pos _).le

end AssociatedHuntProcess

end AssociatedHuntProcessAPI

end HuntProcess

section ExistenceTheorem

open PaperLib.ProbabilityTheory PaperLib.ProbabilityTheory.SymmetricDirichletForm in
/-- **Fukushima–Oshima–Takeda Hunt Process Association Theorem**: every regular symmetric
Dirichlet form `ℰ` on `L²(E, m)`—where `E` is a second-countable locally compact Hausdorff space
and `m` is a Radon measure with full topological support—admits an associated `m`-symmetric Hunt
process on the one-point compactification `OnePoint E`.

Citation: M. Fukushima, Y. Oshima, and M. Takeda, *Dirichlet Forms and Symmetric Markov Processes*,
2nd rev. and ext. ed., De Gruyter Studies in Mathematics, vol. 19, Walter de Gruyter, Berlin, 2011,
Theorem 7.2.1 (`\label{thm:dh-exists-associated-hunt}`). -/
theorem SymmetricDirichletForm.exists_associated_huntProcess
    {E : Type u} [TopologicalSpace E] [LocallyCompactSpace E] [T2Space E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {m : Measure E} [m.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts m]
    (ℰ : SymmetricDirichletForm m) (hReg : ℰ.IsRegular) :
    ∃ (mΔ : MeasurableSpace (OnePoint E)) (_ : @BorelSpace (OnePoint E) _ mΔ)
      (Ω : Type u) (mΩ : MeasurableSpace Ω),
      Nonempty (@AssociatedHuntProcess E _ _ m ℰ mΔ Ω mΩ) := by
  let _ : MeasurableSpace (OnePoint E) := borel (OnePoint E)
  obtain ⟨rts⟩ := exists_rationalTransitionSemigroup ℰ hReg
  refine ⟨borel (OnePoint E), ⟨rfl⟩, CadlagAbsorbedPath E, cadlagMeasurableSpace E, ⟨{
    measurable_eq_borel := rfl
    filt := cadlagRightContFilt E
    rightCont_filt := isRightContinuous_cadlagRightContFilt
    prob := huntProb rts
    prob_isProb := isProbabilityMeasure_huntProb rts
    prob_measurable := fun _ hA ↦ measurable_huntProb_apply rts hA
    path := cadlagEval
    adapted := adapted_cadlagEval
    isCadlag := isCadlag_cadlagEval
    start_ae := huntProb_start_ae rts
    cemetery_absorbed := fun ω _ _ hst h ↦ cadlagEval_cemetery_absorbed ω hst h
    transition := huntTransition rts
    transition_isMarkovKernel := isMarkovKernel_huntTransition rts
    transition_none := huntTransition_infty rts
    law_eq_transition := fun t x ↦ (huntTransition_apply rts t x).symm
    chapman_kolmogorov := huntTransition_chapman_kolmogorov rts
    markov_property := fun x s t _ _ hB hA ↦ huntProb_markov_property rts x s t hB hA
    strong_markov := fun x _ hτ t _ _ hB hA ↦ huntProb_strong_markov rts x hτ t hB hA
    quasi_left_continuous := fun x τ hmono hτ ↦ huntProb_quasi_left_continuous rts x τ hmono hτ
    symmetric := fun t _ _ hf hg ↦ huntTransition_symmetric rts t hf hg
    resolvent_ae_eq := fun hα f hf2 ↦ huntTransition_resolvent_ae_eq rts hα f hf2
  }⟩⟩

/-- Every compactly supported continuous map `f : C_c(E, ℝ)` belongs to `L²(E, m)` when `m` is
finite on compacts. -/
theorem memLp_two_of_compactlySupported
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {m : Measure E} [IsFiniteMeasureOnCompacts m] (f : C_c(E, ℝ)) :
    MemLp (f : E → ℝ) 2 m := by
  obtain ⟨C, _, hC⟩ := exists_bound_extendCompactSupport f
  have hf_meas : AEStronglyMeasurable (f : E → ℝ) m := f.continuous.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hf_meas]
  have hts : MeasurableSet (tsupport (f : E → ℝ)) := (isClosed_tsupport _).measurableSet
  have hint_ind : Integrable ((tsupport (f : E → ℝ)).indicator (fun _ ↦ C ^ 2)) m := by
    rw [integrable_indicator_iff hts]
    exact integrableOn_const (hs := f.hasCompactSupport.isCompact.measure_lt_top.ne)
  refine hint_ind.mono' (hf_meas.pow 2) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_sq]
  by_cases hx : x ∈ tsupport (f : E → ℝ)
  · rw [Set.indicator_of_mem hx, ← sq_abs (f x)]
    have hfx : |f x| ≤ C := hC (OnePoint.some x)
    nlinarith [abs_nonneg (f x)]
  · rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]; norm_num

/-- **Resolvent-identification corollary of Hunt process association**: for every regular
symmetric Dirichlet form `ℰ` satisfying the Fukushima–Oshima–Takeda hypotheses, there exists an
associated Hunt process whose Laplace transform is right-continuous, `(0, ∞)`-integrable for
`exp (-α t)`, symmetric on `E`, and `m`-a.e. equal to `ℰ.resolvent α f` for every
`f : C_c(E, ℝ)`. -/
theorem SymmetricDirichletForm.exists_associated_huntProcess_resolvent_ae
    {E : Type u} [TopologicalSpace E] [LocallyCompactSpace E] [T2Space E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {m : Measure E} [m.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts m]
    (ℰ : SymmetricDirichletForm m) (hReg : ℰ.IsRegular) :
    ∃ (mΔ : MeasurableSpace (OnePoint E)) (_ : @BorelSpace (OnePoint E) _ mΔ)
      (Ω : Type u) (mΩ : MeasurableSpace Ω) (H : @AssociatedHuntProcess E _ _ m ℰ mΔ Ω mΩ),
      (∀ (t : ℝ≥0) {f g : E → ℝ≥0∞}, Measurable f → Measurable g →
        ∫⁻ x : E, f x * ∫⁻ y : OnePoint E, Option.elim y 0 g
            ∂H.transition t (OnePoint.some x) ∂m =
          ∫⁻ x : E, g x * ∫⁻ y : OnePoint E, Option.elim y 0 f
            ∂H.transition t (OnePoint.some x) ∂m) ∧
      (∀ {α : ℝ} (hα : 0 < α) (f : C_c(E, ℝ)) (hf2 : MemLp (f : E → ℝ) 2 m),
        (∀ x : OnePoint E,
          IsRightContinuous (fun t : ℝ ↦ Real.exp (-α * t) * H.semigroupOp t.toNNReal f x) ∧
          IntegrableOn (fun t : ℝ ↦ Real.exp (-α * t) * H.semigroupOp t.toNNReal f x)
            (Set.Ioi 0)) ∧
        ((fun x : E ↦ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) *
            H.semigroupOp t.toNNReal f (OnePoint.some x)) =ᵐ[m]
          ((ℰ.resolvent hα (hf2.toLp (f : E → ℝ)) : ℰ.domain) : E → ℝ))) := by
  obtain ⟨mΔ, hBorel, Ω, mΩ, ⟨H⟩⟩ := ℰ.exists_associated_huntProcess hReg
  refine ⟨mΔ, hBorel, Ω, mΩ, H, H.symmetric, fun {α} hα f hf2 ↦ ⟨fun x ↦
    ⟨H.isRightContinuous_exp_mul_semigroupOp α f x,
      H.integrableOn_exp_mul_semigroupOp hα f x⟩, ?_⟩⟩
  simpa only [AssociatedHuntProcess.semigroupOp_apply] using H.resolvent_ae_eq hα f hf2

end ExistenceTheorem

section SharpnessCounterexamples

private noncomputable def enumRat (n : ℕ) : ℝ :=
  ((Encodable.decode₂ ℚ n).getD 0 : ℝ)

private lemma exists_nat_enumRat_eq (q : ℚ) : ∃ n : ℕ, enumRat n = (q : ℝ) :=
  ⟨Encodable.encode q, by simp [enumRat, Encodable.decode₂_encode]⟩

private noncomputable def dyadicAnnulus (k : ℕ) : Set ℝ :=
  Set.Ioc ((4 : ℝ)⁻¹ ^ (k + 1)) ((4 : ℝ)⁻¹ ^ k)

private lemma measurableSet_dyadicAnnulus (k : ℕ) : MeasurableSet (dyadicAnnulus k) :=
  measurableSet_Ioc

private lemma pairwise_disjoint_dyadicAnnulus :
    Pairwise fun k₁ k₂ ↦ Disjoint (dyadicAnnulus k₁) (dyadicAnnulus k₂) := by
  have hmono {a b : ℕ} (hab : a < b) : Disjoint (dyadicAnnulus a) (dyadicAnnulus b) := by
    rw [Set.disjoint_left]; intro y hy1 hy2
    have hle : (4 : ℝ)⁻¹ ^ b ≤ (4 : ℝ)⁻¹ ^ (a + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hab
    linarith [hy1.1, hy2.2]
  intro k₁ k₂ hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hmono h
  · exact (hmono h).symm

private noncomputable def dyadicSpike (y : ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, (dyadicAnnulus k).indicator (fun _ ↦ (2 : ℝ≥0∞) ^ k) y

private lemma measurable_dyadicSpike : Measurable dyadicSpike :=
  Measurable.tsum fun k ↦ measurable_const.indicator (measurableSet_dyadicAnnulus k)

private lemma ennreal_tsum_half_pow : ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k = 2 := by
  rw [ENNReal.tsum_geometric]
  have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
    have h1 : (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 1 := by
      rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    rw [← h1, ENNReal.add_sub_cancel_right (by simp)]
  rw [hsub, inv_inv]

private lemma lintegral_dyadicSpike : ∫⁻ y : ℝ, dyadicSpike y ∂volume = 3 / 2 := by
  dsimp only [dyadicSpike]
  rw [lintegral_tsum fun k ↦
    (measurable_const.indicator (measurableSet_dyadicAnnulus k)).aemeasurable]
  have h2top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hterm (k : ℕ) :
      ∫⁻ y : ℝ, (dyadicAnnulus k).indicator (fun _ ↦ (2 : ℝ≥0∞) ^ k) y ∂volume =
        (3 / 4 : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ k := by
    rw [lintegral_indicator (measurableSet_dyadicAnnulus k), setLIntegral_const,
      dyadicAnnulus, Real.volume_Ioc]
    have hsub : (4 : ℝ)⁻¹ ^ k - (4 : ℝ)⁻¹ ^ (k + 1) = (3 / 4 : ℝ) * (4 : ℝ)⁻¹ ^ k := by
      rw [pow_succ]; ring
    rw [hsub, ENNReal.ofReal_mul (by norm_num),
      show ENNReal.ofReal (3 / 4 : ℝ) = (3 / 4 : ℝ≥0∞) by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num,
      ENNReal.ofReal_pow (by norm_num),
      show ENNReal.ofReal (4 : ℝ)⁻¹ = (4⁻¹ : ℝ≥0∞) by
        rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num]
    have h4 : (2 : ℝ≥0∞) ^ k * (4⁻¹ : ℝ≥0∞) ^ k = (2⁻¹ : ℝ≥0∞) ^ k := by
      rw [← mul_pow]; congr 1
      rw [show (4⁻¹ : ℝ≥0∞) = (2 * 2 : ℝ≥0∞)⁻¹ by norm_num,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) h2top, one_mul]
    rw [← mul_assoc, mul_comm ((2 : ℝ≥0∞) ^ k) (3 / 4 : ℝ≥0∞), mul_assoc, h4]
  simp_rw [hterm, ENNReal.tsum_mul_left, ennreal_tsum_half_pow]
  rw [div_eq_mul_inv, mul_assoc, show (4 : ℝ≥0∞)⁻¹ * 2 = 2⁻¹ by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num) h2top, mul_one]]
  rfl

private noncomputable def singularPot (x : ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n * dyadicSpike (x - enumRat n)

private lemma measurable_singularPot : Measurable singularPot :=
  Measurable.tsum fun _ ↦
    measurable_const.mul (measurable_dyadicSpike.comp (measurable_id.sub measurable_const))

private lemma lintegral_singularPot : ∫⁻ x : ℝ, singularPot x ∂volume = 3 := by
  dsimp only [singularPot]
  have hf_meas (n : ℕ) :
      AEMeasurable (fun x : ℝ ↦ (2⁻¹ : ℝ≥0∞) ^ n * dyadicSpike (x - enumRat n)) volume :=
    (measurable_const.mul
      (measurable_dyadicSpike.comp (measurable_id.sub measurable_const))).aemeasurable
  rw [lintegral_tsum hf_meas]
  have hterm (n : ℕ) :
      ∫⁻ x : ℝ, (2⁻¹ : ℝ≥0∞) ^ n * dyadicSpike (x - enumRat n) ∂volume =
        (3 / 2 : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ n := by
    have hms : Measurable (fun x : ℝ ↦ dyadicSpike (x - enumRat n)) :=
      measurable_dyadicSpike.comp (measurable_id.sub measurable_const)
    rw [lintegral_const_mul _ hms]
    have hshift : ∫⁻ x : ℝ, dyadicSpike (x - enumRat n) ∂volume =
        ∫⁻ y : ℝ, dyadicSpike y ∂volume := by
      simpa [sub_eq_add_neg] using lintegral_add_right_eq_self dyadicSpike (-enumRat n)
    rw [hshift, lintegral_dyadicSpike, mul_comm]
  simp_rw [hterm, ENNReal.tsum_mul_left, ennreal_tsum_half_pow]
  rw [div_eq_mul_inv, mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]

private lemma ae_singularPot_lt_top : ∀ᵐ x : ℝ ∂volume, singularPot x < ⊤ :=
  ae_lt_top measurable_singularPot (by rw [lintegral_singularPot]; exact ENNReal.ofNat_ne_top)

private noncomputable def singularPotReal (x : ℝ) : ℝ :=
  (singularPot x).toReal

private lemma measurable_singularPotReal : Measurable singularPotReal :=
  measurable_singularPot.ennreal_toReal

private lemma singularPotReal_nonneg (x : ℝ) : 0 ≤ singularPotReal x :=
  ENNReal.toReal_nonneg

private noncomputable def singularPotentialDomain : Submodule ℝ (Lp ℝ 2 (volume : Measure ℝ)) where
  carrier := {u : Lp ℝ 2 volume | MemLp (fun x ↦ singularPotReal x * (u : ℝ → ℝ) x) 2 volume}
  zero_mem' := by
    refine (MemLp.zero (p := 2) (μ := volume)).ae_eq ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx
    change (0 : ℝ) = singularPotReal x * ((0 : Lp ℝ 2 (volume : Measure ℝ)) : ℝ → ℝ) x
    rw [hx, Pi.zero_apply, mul_zero]
  add_mem' {u v} hu hv := by
    refine (hu.add hv).ae_eq ?_
    filter_upwards [Lp.coeFn_add u v] with x hx
    simp only [Pi.add_apply, hx, mul_add]
  smul_mem' c {u} hu := by
    refine (hu.const_smul c).ae_eq ?_
    filter_upwards [Lp.coeFn_smul c u] with x hx
    simp only [Pi.smul_apply, smul_eq_mul, hx]; ring

private noncomputable def singularPotentialForm :
    singularPotentialDomain →ₗ[ℝ] singularPotentialDomain →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦
        ∫ x : ℝ, (singularPotReal x * (u.1 : ℝ → ℝ) x) *
          (singularPotReal x * (v.1 : ℝ → ℝ) x) ∂volume
      map_add' := fun v₁ v₂ ↦ by
        have hint₁ : Integrable (fun x ↦ (singularPotReal x * (u.1 : ℝ → ℝ) x) *
            (singularPotReal x * (v₁.1 : ℝ → ℝ) x)) volume := u.2.integrable_mul v₁.2
        have hint₂ : Integrable (fun x ↦ (singularPotReal x * (u.1 : ℝ → ℝ) x) *
            (singularPotReal x * (v₂.1 : ℝ → ℝ) x)) volume := u.2.integrable_mul v₂.2
        rw [← integral_add hint₁ hint₂]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add v₁.1 v₂.1] with x hx
        simp only [Submodule.coe_add, Pi.add_apply] at *
        rw [hx]; ring
      map_smul' := fun c v ↦ by
        rw [RingHom.id_apply, ← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c v.1] with x hx
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at *
        rw [hx]; ring }
  map_add' u₁ u₂ := by
    ext v
    have hint₁ : Integrable (fun x ↦ (singularPotReal x * (u₁.1 : ℝ → ℝ) x) *
        (singularPotReal x * (v.1 : ℝ → ℝ) x)) volume := u₁.2.integrable_mul v.2
    have hint₂ : Integrable (fun x ↦ (singularPotReal x * (u₂.1 : ℝ → ℝ) x) *
        (singularPotReal x * (v.1 : ℝ → ℝ) x)) volume := u₂.2.integrable_mul v.2
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [← integral_add hint₁ hint₂]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add u₁.1 u₂.1] with x hx
    simp only [Submodule.coe_add, Pi.add_apply] at *
    rw [hx]; ring
  map_smul' c u := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
    rw [← integral_smul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c u.1] with x hx
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at *
    rw [hx]; ring

private lemma isBeurlingDeny_singularPotential :
    Analysis.IsBeurlingDenyDirichletForm (volume : Measure ℝ)
      singularPotentialDomain singularPotentialForm := by
  rw [Analysis.isBeurlingDenyDirichletForm_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Metric.dense_iff]
    intro f r hr
    let S (M : ℕ) : Set ℝ := {x | singularPot x ≤ (M : ℝ≥0∞)}
    have hS_meas (M : ℕ) : MeasurableSet (S M) := measurable_singularPot measurableSet_Iic
    let g (M : ℕ) (x : ℝ) : ℝ := (S M).indicator (f : ℝ → ℝ) x
    have hg_mem (M : ℕ) : MemLp (g M) 2 volume :=
      (Lp.memLp f).indicator (hS_meas M).nullMeasurableSet
    let uM (M : ℕ) : Lp ℝ 2 volume := (hg_mem M).toLp (g M)
    have huM_dom (M : ℕ) : uM M ∈ singularPotentialDomain := by
      have hmeas : AEStronglyMeasurable
          (fun x ↦ singularPotReal x * (uM M : ℝ → ℝ) x) volume :=
        (measurable_singularPotReal.aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable (uM M)))
      refine ((Lp.memLp f).const_smul (M : ℝ)).mono hmeas ?_
      filter_upwards [(hg_mem M).coeFn_toLp] with x hx
      rw [hx, Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_mul]
      dsimp only [g]
      by_cases hxS : x ∈ S M
      · rw [Set.indicator_of_mem hxS, abs_of_nonneg (singularPotReal_nonneg x),
          abs_of_nonneg (a := (M : ℝ)) (Nat.cast_nonneg M)]
        have hle : singularPotReal x ≤ (M : ℝ) := by
          simpa [singularPotReal] using ENNReal.toReal_mono (ENNReal.natCast_ne_top M) hxS
        exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
      · rw [Set.indicator_of_notMem hxS, abs_zero, mul_zero]; positivity
    have hdist_sq (M : ℕ) :
        dist (uM M) f ^ 2 = ∫ x : ℝ, (g M x - (f : ℝ → ℝ) x) ^ 2 ∂volume := by
      rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hg_mem M).coeFn_toLp, Lp.coeFn_sub (uM M) f] with x hx1 hx2
      rw [RCLike.inner_apply, hx2, Pi.sub_apply, hx1, starRingEnd_apply, star_trivial]; ring
    have hbound : Integrable (fun x : ℝ ↦ ((f : ℝ → ℝ) x) ^ 2) volume :=
      (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
    have hpt : ∀ᵐ x : ℝ ∂volume,
        Tendsto (fun M : ℕ ↦ (g M x - (f : ℝ → ℝ) x) ^ 2) atTop (𝓝 0) := by
      filter_upwards [ae_singularPot_lt_top] with x hxfin
      obtain ⟨M₀, hM₀⟩ := ENNReal.exists_nat_gt hxfin.ne
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨M₀, fun M hM ↦ ?_⟩)
      have hxS : x ∈ S M := hM₀.le.trans (Nat.cast_le.mpr hM)
      simp [g, Set.indicator_of_mem hxS]
    have htend : Tendsto (fun M : ℕ ↦ ∫ x : ℝ, (g M x - (f : ℝ → ℝ) x) ^ 2 ∂volume)
        atTop (𝓝 0) := by
      simpa using tendsto_integral_of_dominated_convergence
        (fun x : ℝ ↦ ((f : ℝ → ℝ) x) ^ 2)
        (fun M ↦ ((hg_mem M).aestronglyMeasurable.sub
          (Lp.aestronglyMeasurable f)).pow 2)
        hbound
        (fun M ↦ ae_of_all _ fun x ↦ by
          dsimp only [Pi.sub_apply, Pi.pow_apply]
          rw [Real.norm_eq_abs, abs_sq]
          by_cases hxS : x ∈ S M
          · dsimp only [g]
            rw [Set.indicator_of_mem hxS, sub_self, zero_pow (by norm_num)]
            positivity
          · dsimp only [g]; rw [Set.indicator_of_notMem hxS, zero_sub, neg_sq])
        hpt
    obtain ⟨M, hM⟩ := (htend.eventually (gt_mem_nhds (sq_pos_of_pos hr))).exists
    refine ⟨uM M, ?_, huM_dom M⟩
    rw [Metric.mem_ball, ← (sq_lt_sq₀ dist_nonneg hr.le), hdist_sq M]
    exact hM
  · intro u v; refine integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  · intro u; exact integral_nonneg fun x ↦ mul_self_nonneg _
  · intro s hs
    let Ts (n : ℕ) : Lp ℝ 2 volume :=
      (s n).2.toLp (fun x ↦ singularPotReal x * ((s n).1 : ℝ → ℝ) x)
    have hdiff_eq (m n : ℕ) :
        singularPotentialForm (s m - s n) (s m - s n) = ‖Ts m - Ts n‖ ^ 2 := by
      have hTs : ((Ts m - Ts n : Lp ℝ 2 volume) : ℝ → ℝ) =ᵐ[volume]
          fun x ↦ singularPotReal x * ((s m - s n).1 : ℝ → ℝ) x := by
        filter_upwards [(s m).2.coeFn_toLp, (s n).2.coeFn_toLp,
          Lp.coeFn_sub (Ts m) (Ts n), Lp.coeFn_sub (s m).1 (s n).1] with x hm hn hT hS
        simp only [Submodule.coe_sub, Pi.sub_apply] at hS hT ⊢
        rw [hT, hm, hn, hS]; ring
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hTs] with x hx
      simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
      rw [hx]
    have hCauchy_u : CauchySeq (fun n ↦ (s n).1) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hs (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have h1 := hN m hm n hn
      have hnn : 0 ≤ singularPotentialForm (s m - s n) (s m - s n) :=
        integral_nonneg fun x ↦ mul_self_nonneg _
      have hsq : dist (s m).1 (s n).1 ^ 2 < ε ^ 2 := by
        rw [dist_eq_norm]; linarith
      exact (sq_lt_sq₀ dist_nonneg hε.le).mp hsq
    have hCauchy_T : CauchySeq Ts := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hs (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have h1 := hN m hm n hn
      have hsq : dist (Ts m) (Ts n) ^ 2 < ε ^ 2 := by
        rw [dist_eq_norm, ← hdiff_eq m n]; linarith [sq_nonneg ‖(s m).1 - (s n).1‖]
      exact (sq_lt_sq₀ dist_nonneg hε.le).mp hsq
    obtain ⟨u, hu_tend⟩ := cauchySeq_tendsto_of_complete hCauchy_u
    obtain ⟨w, hw_tend⟩ := cauchySeq_tendsto_of_complete hCauchy_T
    obtain ⟨ns, hns_tend, hns_ae⟩ :=
      (tendstoInMeasure_of_tendsto_Lp hu_tend).exists_seq_tendsto_ae'
    obtain ⟨ns', hns'_tend, hns'_ae⟩ :=
      (tendstoInMeasure_of_tendsto_Lp (hw_tend.comp hns_tend)).exists_seq_tendsto_ae'
    have hw_ae : (w : ℝ → ℝ) =ᵐ[volume] fun x ↦ singularPotReal x * (u : ℝ → ℝ) x := by
      have hsub_u : ∀ᵐ x ∂volume,
          Tendsto (fun k ↦ ((s (ns (ns' k))).1 : ℝ → ℝ) x) atTop (𝓝 ((u : ℝ → ℝ) x)) := by
        filter_upwards [hns_ae] with x hx using hx.comp hns'_tend
      have hTs_ae : ∀ k : ℕ, (Ts (ns (ns' k)) : ℝ → ℝ) =ᵐ[volume]
          fun x ↦ singularPotReal x * ((s (ns (ns' k))).1 : ℝ → ℝ) x :=
        fun k ↦ (s (ns (ns' k))).2.coeFn_toLp
      filter_upwards [hsub_u, hns'_ae, ae_all_iff.mpr hTs_ae] with x hxu hxw hxk
      have hmul : Tendsto (fun k ↦ singularPotReal x * ((s (ns (ns' k))).1 : ℝ → ℝ) x)
          atTop (𝓝 (singularPotReal x * (u : ℝ → ℝ) x)) :=
        tendsto_const_nhds.mul hxu
      have hlim : Tendsto (fun k ↦ singularPotReal x * ((s (ns (ns' k))).1 : ℝ → ℝ) x)
          atTop (𝓝 ((w : ℝ → ℝ) x)) :=
        hxw.congr fun k ↦ hxk k
      exact tendsto_nhds_unique hlim hmul
    have hu_dom : u ∈ singularPotentialDomain := (Lp.memLp w).ae_eq hw_ae
    let uSub : singularPotentialDomain := ⟨u, hu_dom⟩
    refine ⟨uSub, ?_⟩
    have hdiff_lim (n : ℕ) : singularPotentialForm (s n - uSub) (s n - uSub) = ‖Ts n - w‖ ^ 2 := by
      have hTs : ((Ts n - w : Lp ℝ 2 volume) : ℝ → ℝ) =ᵐ[volume]
          fun x ↦ singularPotReal x * ((s n - uSub).1 : ℝ → ℝ) x := by
        filter_upwards [(s n).2.coeFn_toLp, hw_ae, Lp.coeFn_sub (Ts n) w,
          Lp.coeFn_sub (s n).1 u] with x hn hw' hT hS
        simp only [Submodule.coe_sub, Pi.sub_apply] at hS hT ⊢
        rw [hT, hn, hw', hS]; ring
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hTs] with x hx
      simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
      rw [hx]
    have h1 : Tendsto (fun n ↦ ‖(s n).1 - u‖ ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hu_tend).pow 2
    have h2 : Tendsto (fun n ↦ singularPotentialForm (s n - uSub) (s n - uSub)) atTop (𝓝 0) := by
      simp_rw [hdiff_lim]
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hw_tend).pow 2
    simpa [uSub] using h1.add h2
  · intro u
    let f_star (x : ℝ) : ℝ := Analysis.unitCutoff ((u.1 : ℝ → ℝ) x)
    have hf_star_meas : AEStronglyMeasurable f_star volume :=
      Analysis.continuous_unitCutoff.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable u.1)
    have hf_star_le (x : ℝ) : |f_star x| ≤ |(u.1 : ℝ → ℝ) x| := by
      simpa [f_star, Analysis.unitCutoff_zero] using
        Analysis.abs_unitCutoff_sub_le ((u.1 : ℝ → ℝ) x) 0
    have hf_star_mem : MemLp f_star 2 volume :=
      (Lp.memLp u.1).mono hf_star_meas (ae_of_all _ fun x ↦ by
        simpa [Real.norm_eq_abs] using hf_star_le x)
    let u_star_lp : Lp ℝ 2 volume := hf_star_mem.toLp f_star
    have hu_star_dom : u_star_lp ∈ singularPotentialDomain := by
      have hmeas : AEStronglyMeasurable (fun x ↦ singularPotReal x * (u_star_lp : ℝ → ℝ) x)
          volume :=
        measurable_singularPotReal.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u_star_lp)
      refine u.2.mono hmeas ?_
      filter_upwards [hf_star_mem.coeFn_toLp] with x hx
      rw [hx, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hf_star_le x) (abs_nonneg _)
    refine ⟨⟨u_star_lp, hu_star_dom⟩, hf_star_mem.coeFn_toLp, ?_⟩
    refine integral_mono_of_nonneg (ae_of_all _ fun x ↦ mul_self_nonneg _)
      (u.2.integrable_mul u.2) ?_
    filter_upwards [hf_star_mem.coeFn_toLp] with x hx
    change (singularPotReal x * (u_star_lp : ℝ → ℝ) x) *
        (singularPotReal x * (u_star_lp : ℝ → ℝ) x) ≤
      (singularPotReal x * (u.1 : ℝ → ℝ) x) * (singularPotReal x * (u.1 : ℝ → ℝ) x)
    rw [hx, ← sq, ← sq, ← sq_abs (singularPotReal x * f_star x),
      ← sq_abs (singularPotReal x * (u.1 : ℝ → ℝ) x), abs_mul, abs_mul]
    have hle : |singularPotReal x| * |f_star x| ≤ |singularPotReal x| * |(u.1 : ℝ → ℝ) x| :=
      mul_le_mul_of_nonneg_left (hf_star_le x) (abs_nonneg _)
    exact (sq_le_sq₀ (a := |singularPotReal x| * |f_star x|)
      (b := |singularPotReal x| * |(u.1 : ℝ → ℝ) x|)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))).mpr hle

/-- A closed, densely defined, non-regular symmetric Dirichlet form on `(ℝ, volume)` obtained
by closing the singular potential multiplication form `∫ (V · u) (V · v) dx`, where `V` has a
dense countable family of dyadically scaled spikes centered at every rational point. -/
noncomputable def singularPotentialDirichletForm :
    SymmetricDirichletForm (volume : Measure ℝ) where
  domain := singularPotentialDomain
  form := singularPotentialForm
  isBeurlingDeny := isBeurlingDeny_singularPotential

private noncomputable def scalarTent (c : ℝ) : C_c(ℝ, ℝ) :=
  ⟨⟨fun x ↦ c * max (1 - |x|) 0,
    continuous_const.mul ((continuous_const.sub continuous_abs).max continuous_const)⟩,
   HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
     fun x hx ↦ by
       by_contra hnot
       have h1 : 1 < |x| := by
         rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
         rcases hnot with hlt | hgt
         · rw [abs_of_neg (by linarith)]; linarith
         · rw [abs_of_pos (by linarith)]; linarith
       have hmax : max (1 - |x|) 0 = 0 := max_eq_right (by linarith)
       exact hx (by simp [hmax])⟩

private lemma scalarTent_zero (c : ℝ) : scalarTent c 0 = c := by simp [scalarTent]

private lemma eq_zero_of_singularPotential_ae_eq_cc
    {v : singularPotentialDirichletForm.domain} {g : C_c(ℝ, ℝ)}
    (hvg : (v.1 : ℝ → ℝ) =ᵐ[volume] g) : (g : ℝ → ℝ) = 0 := by
  by_contra hne
  have hex : ∃ x₀ : ℝ, g x₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨x₀, hx₀⟩ := hex
  let c : ℝ := |g x₀| / 2
  have hc : 0 < c := half_pos (abs_pos.mpr hx₀)
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp g.continuous.continuousAt c hc
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open
    (isOpen_Ioo (a := x₀ - δ / 2) (b := x₀ + δ / 2)) ⟨x₀, by constructor <;> linarith⟩
  change (q : ℝ) ∈ Set.Ioo (x₀ - δ / 2) (x₀ + δ / 2) at hq
  obtain ⟨n, hn⟩ := exists_nat_enumRat_eq q
  have hpow : Tendsto (fun K : ℕ ↦ (4 : ℝ)⁻¹ ^ K) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨K, hK⟩ := (hpow.eventually (Iic_mem_nhds (half_pos hδ))).exists
  have hint_g : Integrable (fun x : ℝ ↦ (singularPotReal x * g x) ^ 2) volume := by
    have hmul : MemLp (fun x : ℝ ↦ singularPotReal x * g x) 2 volume :=
      v.2.ae_eq (hvg.mono fun x hx ↦ by simp only [hx])
    exact (memLp_two_iff_integrable_sq hmul.aestronglyMeasurable).mp hmul
  let I : ℝ := ∫ x : ℝ, (singularPotReal x * g x) ^ 2 ∂volume
  let L : ℝ := ((2⁻¹ : ℝ) ^ n * c) ^ 2 * (3 / 4 : ℝ)
  have hL : 0 < L := by positivity
  obtain ⟨M, hM⟩ := exists_nat_gt (I / L)
  let J (k : ℕ) : Set ℝ := (fun x : ℝ ↦ x - enumRat n) ⁻¹' dyadicAnnulus k
  have hJ_meas (k : ℕ) : MeasurableSet (J k) :=
    (measurableSet_dyadicAnnulus k).preimage (measurable_id.sub measurable_const)
  have hJ_disj : Pairwise fun k₁ k₂ ↦ Disjoint (J k₁) (J k₂) := fun k₁ k₂ hne ↦
    (pairwise_disjoint_dyadicAnnulus hne).preimage _
  have hJ_vol (k : ℕ) : volume (J k) = ENNReal.ofReal ((3 / 4 : ℝ) * (4 : ℝ)⁻¹ ^ k) := by
    have hpre : J k = Set.Ioc (enumRat n + (4 : ℝ)⁻¹ ^ (k + 1)) (enumRat n + (4 : ℝ)⁻¹ ^ k) := by
      ext x; simp only [J, Set.mem_preimage, dyadicAnnulus, Set.mem_Ioc]
      constructor <;> intro h <;> constructor <;> linarith
    rw [hpre, Real.volume_Ioc]
    congr 1; rw [pow_succ]; ring
  have hJ_lb (k : ℕ) (hk : K ≤ k) :
      L ≤ ∫ x in J k, (singularPotReal x * g x) ^ 2 ∂volume := by
    have hae : ∀ᵐ x ∂(volume.restrict (J k)),
        ((2⁻¹ : ℝ) ^ n * c) ^ 2 * (4 : ℝ) ^ k ≤ (singularPotReal x * g x) ^ 2 := by
      filter_upwards [ae_restrict_mem (hJ_meas k),
        ae_restrict_of_ae ae_singularPot_lt_top] with x hxJ hxfin
      have h_ann : x - enumRat n ∈ dyadicAnnulus k := hxJ
      have h_le4 : (4 : ℝ)⁻¹ ^ k ≤ (4 : ℝ)⁻¹ ^ K :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      have hx_dist : dist x x₀ < δ := by
        rw [Real.dist_eq, abs_lt]
        have hpos : 0 < x - enumRat n := lt_of_le_of_lt (by positivity) h_ann.1
        have hsub : x - enumRat n ≤ δ / 2 := h_ann.2.trans (h_le4.trans hK)
        rw [hn] at hpos hsub
        constructor <;> linarith [hq.1, hq.2]
      have hgx_ge : c ≤ |g x| := by
        have hsub : |g x - g x₀| < c := hcont hx_dist
        have htri := abs_sub_abs_le_abs_sub (g x₀) (g x)
        rw [abs_sub_comm] at htri
        dsimp only [c] at hsub ⊢; linarith
      have hpot_ge_enn : (2⁻¹ : ℝ≥0∞) ^ n * (2 : ℝ≥0∞) ^ k ≤ singularPot x := by
        dsimp only [singularPot]
        refine le_trans ?_ (le_tsum _ n)
        refine mul_le_mul_right ?_ _
        dsimp only [dyadicSpike]
        refine le_trans ?_ (le_tsum _ k)
        rw [Set.indicator_of_mem h_ann]
      have hpot_ge : (2⁻¹ : ℝ) ^ n * (2 : ℝ) ^ k ≤ singularPotReal x := by
        have htr := ENNReal.toReal_mono hxfin.ne hpot_ge_enn
        simpa [singularPotReal, ENNReal.toReal_mul, ENNReal.toReal_pow] using htr
      have hprod : (2⁻¹ : ℝ) ^ n * c * (2 : ℝ) ^ k ≤ singularPotReal x * |g x| := by
        calc
          (2⁻¹ : ℝ) ^ n * c * (2 : ℝ) ^ k = ((2⁻¹ : ℝ) ^ n * (2 : ℝ) ^ k) * c := by ring
          _ ≤ singularPotReal x * |g x| :=
            mul_le_mul hpot_ge hgx_ge hc.le (singularPotReal_nonneg x)
      have h0_le : 0 ≤ (2⁻¹ : ℝ) ^ n * c * (2 : ℝ) ^ k := by positivity
      have h0_prod : 0 ≤ singularPotReal x * |g x| :=
        mul_nonneg (singularPotReal_nonneg x) (abs_nonneg (g x))
      have hsq := sq_le_sq' (by linarith) hprod
      have heq1 :
          ((2⁻¹ : ℝ) ^ n * c * (2 : ℝ) ^ k) ^ 2 = ((2⁻¹ : ℝ) ^ n * c) ^ 2 * (4 : ℝ) ^ k := by
        rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
      have heq2 : (singularPotReal x * |g x|) ^ 2 = (singularPotReal x * g x) ^ 2 := by
        rw [mul_pow, sq_abs, ← mul_pow]
      rwa [heq1, heq2] at hsq
    have hint_c : IntegrableOn (fun _ : ℝ ↦ ((2⁻¹ : ℝ) ^ n * c) ^ 2 * (4 : ℝ) ^ k)
        (J k) volume := by
      refine integrableOn_const (hs := ?_)
      rw [hJ_vol k]; exact ENNReal.ofReal_ne_top
    have hmono := setIntegral_mono_ae_restrict hint_c hint_g.integrableOn hae
    rw [setIntegral_const, Measure.real_def, hJ_vol k,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at hmono
    have hval : (3 / 4 : ℝ) * (4 : ℝ)⁻¹ ^ k * (((2⁻¹ : ℝ) ^ n * c) ^ 2 * (4 : ℝ) ^ k) = L := by
      have h4k : (4 : ℝ)⁻¹ ^ k * (4 : ℝ) ^ k = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
      calc
        (3 / 4 : ℝ) * (4 : ℝ)⁻¹ ^ k * (((2⁻¹ : ℝ) ^ n * c) ^ 2 * (4 : ℝ) ^ k) =
            ((2⁻¹ : ℝ) ^ n * c) ^ 2 * (3 / 4 : ℝ) * ((4 : ℝ)⁻¹ ^ k * (4 : ℝ) ^ k) := by ring
        _ = L := by rw [h4k, mul_one]
    rwa [hval] at hmono
  let S := Finset.Ico K (K + M)
  have hsum_le : (M : ℝ) * L ≤
      ∑ k ∈ S, ∫ x in J k, (singularPotReal x * g x) ^ 2 ∂volume := by
    have hM_card : (M : ℝ) * L = ∑ _ ∈ S, L := by
      simp [S, Finset.sum_const, nsmul_eq_mul]
    rw [hM_card]
    refine Finset.sum_le_sum fun k hk ↦ hJ_lb k (Finset.mem_Ico.mp hk).1
  have hbi : ∑ k ∈ S, ∫ x in J k, (singularPotReal x * g x) ^ 2 ∂volume =
      ∫ x in ⋃ k ∈ S, J k, (singularPotReal x * g x) ^ 2 ∂volume := by
    refine (integral_biUnion_finset S (fun k _ ↦ hJ_meas k)
      (fun k₁ _ k₂ _ hne ↦ hJ_disj hne)
      (fun k _ ↦ hint_g.integrableOn)).symm
  have hle_I : ∫ x in ⋃ k ∈ S, J k, (singularPotReal x * g x) ^ 2 ∂volume ≤ I :=
    setIntegral_le_integral hint_g (ae_of_all _ fun x ↦ sq_nonneg _)
  have hlt : I < (M : ℝ) * L := (div_lt_iff₀ hL).mp hM
  linarith

/-- Sharpness counterexample: `singularPotentialDirichletForm` on `(ℝ, volume)` is closed and
densely defined, yet fails to be regular (`¬ IsRegular`). -/
theorem not_isRegular_singularPotentialDirichletForm :
    ¬ singularPotentialDirichletForm.IsRegular := by
  intro hReg
  obtain ⟨v, g, hvg, hsup⟩ :=
    (singularPotentialDirichletForm.isRegular_iff.mp hReg).2 (scalarTent 1) (1 / 2) (by norm_num)
  have hg0 : (g : ℝ → ℝ) = 0 := eq_zero_of_singularPotential_ae_eq_cc hvg
  have h0 := hsup 0
  rw [show g 0 = 0 from congrFun hg0 0, scalarTent_zero] at h0
  norm_num at h0

/-- Sharpness counterexample for `IsOpenPosMeasure`: `Measure.dirac (0 : ℝ)` fails
`IsOpenPosMeasure`, admits a regular symmetric Dirichlet form on `L²(Measure.dirac 0)` (the
zero form with full domain `⊤`), and allows distinct continuous functions to agree almost
everywhere. -/
theorem not_isOpenPosMeasure_dirac_counterexample :
    ¬ (Measure.dirac (0 : ℝ)).IsOpenPosMeasure ∧
      ∃ ℰ : SymmetricDirichletForm (Measure.dirac (0 : ℝ)), ℰ.IsRegular ∧
        ∃ f g : ℝ → ℝ, Continuous f ∧ Continuous g ∧
          f =ᵐ[Measure.dirac (0 : ℝ)] g ∧ f ≠ g := by
  have hnot : ¬ (Measure.dirac (0 : ℝ)).IsOpenPosMeasure := by
    intro hopen
    have hpos := hopen.open_pos (Set.Ioo (1 : ℝ) 2) isOpen_Ioo ⟨3 / 2, by norm_num, by norm_num⟩
    have h0 : Measure.dirac (0 : ℝ) (Set.Ioo (1 : ℝ) 2) = 0 := by
      rw [Measure.dirac_apply' _ measurableSet_Ioo]
      simp [show (0 : ℝ) ∉ Set.Ioo 1 2 from fun h ↦ by linarith [h.1]]
    exact hpos h0
  have hdirac_memLp (φ : ℝ → ℝ) : MemLp φ 2 (Measure.dirac (0 : ℝ)) := by
    refine (memLp_const (φ 0) : MemLp (fun _ : ℝ ↦ φ 0) 2 (Measure.dirac 0)).ae_eq ?_
    rw [EventuallyEq, ae_iff]
    have hsub : {x : ℝ | ¬φ 0 = φ x} ⊆ ({0}ᶜ : Set ℝ) := fun x hx h0 ↦ hx (by rw [h0])
    exact measure_mono_null hsub (by simp)
  have hbd : Analysis.IsBeurlingDenyDirichletForm (Measure.dirac (0 : ℝ))
      (⊤ : Submodule ℝ (Lp ℝ 2 (Measure.dirac (0 : ℝ)))) 0 := by
    rw [Analysis.isBeurlingDenyDirichletForm_iff]
    refine ⟨dense_univ, fun _ _ ↦ rfl, fun _ ↦ le_rfl, ?_, ?_⟩
    · intro s hs
      have hcauchy : CauchySeq (fun n ↦ (s n).1) := by
        rw [Metric.cauchySeq_iff]; intro ε hε
        obtain ⟨N, hN⟩ := hs (ε ^ 2) (sq_pos_of_pos hε)
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        have h1 := hN m hm n hn
        simp only [LinearMap.zero_apply, add_zero] at h1
        exact (sq_lt_sq₀ dist_nonneg hε.le).mp (by rwa [dist_eq_norm])
      obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hcauchy
      refine ⟨⟨u, Submodule.mem_top⟩, ?_⟩
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hu).pow 2
    · intro u
      let f_star (x : ℝ) : ℝ := Analysis.unitCutoff ((u.1 : ℝ → ℝ) x)
      refine ⟨⟨(hdirac_memLp f_star).toLp f_star, Submodule.mem_top⟩,
        (hdirac_memLp f_star).coeFn_toLp, le_rfl⟩
  let ℰ : SymmetricDirichletForm (Measure.dirac (0 : ℝ)) :=
    { domain := ⊤
      form := 0
      isBeurlingDeny := hbd }
  have hReg : ℰ.IsRegular := by
    rw [ℰ.isRegular_iff]
    refine ⟨fun u ε hε ↦ ?_, fun f ε hε ↦ ?_⟩
    · let fc := scalarTent ((u.1 : ℝ → ℝ) 0)
      have hae : (u.1 : ℝ → ℝ) =ᵐ[Measure.dirac (0 : ℝ)] fc := by
        have hp : MeasurableSet {x : ℝ | (u.1 : ℝ → ℝ) x = fc x} :=
          measurableSet_eq_fun (Lp.stronglyMeasurable u.1).measurable fc.continuous.measurable
        rw [EventuallyEq, ae_dirac_iff hp]
        exact (scalarTent_zero _).symm
      refine ⟨u, fc, hae, ?_⟩
      simpa [SymmetricDirichletForm.innerOne_apply, ℰ] using hε
    · refine ⟨⟨(hdirac_memLp (f : ℝ → ℝ)).toLp f, Submodule.mem_top⟩, f,
        (hdirac_memLp (f : ℝ → ℝ)).coeFn_toLp, fun _ ↦ by simpa using hε⟩
  refine ⟨hnot, ℰ, hReg, 0, id, continuous_const, continuous_id, ?_, ?_⟩
  · have hp : MeasurableSet {x : ℝ | (0 : ℝ → ℝ) x = id x} :=
      measurableSet_eq_fun continuous_const.measurable continuous_id.measurable
    rw [EventuallyEq, ae_dirac_iff hp]
    rfl
  · intro h; exact absurd (congrFun h 1) (by norm_num)

end SharpnessCounterexamples

end ProbabilityTheory
