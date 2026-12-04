module

public import PaperLib.InformationTheory.FisherInformation.AccessibleFeatureInfo
public import Mathlib.Probability.Kernel.Composition.CompProd
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Adaptive Markov Transcript Chains and Sequential Binary Hypothesis Testers

General measure-theoretic formalization of adaptive $N$-round Markov transcript chains, prefix
marginal laws, hybrid chain interpolation, adaptive experiment protocols driven by independent
samples from a signal distribution, and sequential two-point hypothesis testers over arbitrary
measurable spaces.

## Main declarations

- **Snoc measurable equivalence and transcript chains**:
  `Statistics.finSnocMeasurableEquiv`, `Statistics.finSnocMeasurableEquiv_apply`,
  `Statistics.finSnocMeasurableEquiv_symm_apply`, `Statistics.TranscriptChain`,
  `Statistics.TranscriptChain.instIsMarkovKernelStep`,
  `Statistics.TranscriptChain.ext`, `Statistics.TranscriptChain.prefixLaw`,
  `Statistics.TranscriptChain.prefixLaw_zero`, `Statistics.TranscriptChain.prefixLaw_succ`,
  `Statistics.TranscriptChain.instIsProbabilityMeasurePrefixLaw`,
  `Statistics.TranscriptChain.fullLaw`, `Statistics.TranscriptChain.fullLaw_def`,
  `Statistics.TranscriptChain.instIsProbabilityMeasureFullLaw`,
  `Statistics.TranscriptChain.swapAt`, `Statistics.TranscriptChain.swapAt_step`,
  `Statistics.TranscriptChain.swapAt_zero`, `Statistics.TranscriptChain.swapAt_self`,
  `Statistics.TranscriptChain.swapAt_prefixLaw_eq_left`,
  `Statistics.TranscriptChain.swapAt_fullLaw_zero`,
  `Statistics.TranscriptChain.swapAt_fullLaw_self`.
- **Adaptive protocols and induced transcript laws**:
  `Statistics.AdaptiveTranscriptProtocol`,
  `Statistics.AdaptiveTranscriptProtocol.instIsMarkovKernelStep`,
  `Statistics.AdaptiveTranscriptProtocol.sliceKernel`,
  `Statistics.AdaptiveTranscriptProtocol.sliceKernel_def`,
  `Statistics.AdaptiveTranscriptProtocol.instIsMarkovKernelSliceKernel`,
  `Statistics.AdaptiveTranscriptProtocol.chain`,
  `Statistics.AdaptiveTranscriptProtocol.chain_step_def`,
  `Statistics.AdaptiveTranscriptProtocol.chain_step`,
  `Statistics.AdaptiveTranscriptProtocol.transcriptLaw`,
  `Statistics.AdaptiveTranscriptProtocol.transcriptLaw_def`,
  `Statistics.AdaptiveTranscriptProtocol.instIsProbabilityMeasureTranscriptLaw`.
- **Sequential binary hypothesis testers**:
  `Statistics.AdaptiveTester`, `Statistics.AdaptiveTester.errorProb`,
  `Statistics.AdaptiveTester.errorProb_def`, `Statistics.AdaptiveTester.errorProb_nonneg`,
  `Statistics.AdaptiveTester.successProb`, `Statistics.AdaptiveTester.successProb_def`,
  `Statistics.AdaptiveTester.successProb_nonneg`, `Statistics.AdaptiveTester.Distinguishes`,
  `Statistics.AdaptiveTester.distinguishes_iff`,
  `Statistics.AdaptiveTester.successProb_add_errorProb`,
  `Statistics.AdaptiveTester.successProb_le_one`, `Statistics.AdaptiveTester.errorProb_le_one`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace Statistics

universe u v

/-! ### 1. Prefix-Snoc Measurable Equivalence and Adaptive Markov Transcript Chains -/

section TranscriptChains

/-- Measurable equivalence `(Fin k → Ω) × Ω ≃ᵐ (Fin (k + 1) → Ω)` via `Fin.snoc` and
`(Fin.init, · (Fin.last k))`. -/
def finSnocMeasurableEquiv (Ω : Type u) [MeasurableSpace Ω] (k : ℕ) :
    ((Fin k → Ω) × Ω) ≃ᵐ (Fin (k + 1) → Ω) :=
  let e : ((Fin k → Ω) × Ω) ≃ (Fin (k + 1) → Ω) :=
    { toFun := fun p ↦ Fin.snoc p.1 p.2
      invFun := fun f ↦ (Fin.init f, f (Fin.last k))
      left_inv := fun p ↦ Prod.ext (@Fin.init_snoc k (fun _ ↦ Ω) p.2 p.1)
        (@Fin.snoc_last k (fun _ ↦ Ω) p.2 p.1)
      right_inv := Fin.snoc_init_self }
  ⟨e,
    Measurable.of_eval fun i ↦
      Fin.lastCases (motive := fun i ↦ Measurable fun p : (Fin k → Ω) × Ω ↦ e p i)
        (by
          rw [show (fun p : (Fin k → Ω) × Ω ↦ e p (Fin.last k)) = Prod.snd from
            funext fun p ↦ @Fin.snoc_last k (fun _ ↦ Ω) p.2 p.1]
          exact measurable_snd)
        (fun j ↦ by
          rw [show (fun p : (Fin k → Ω) × Ω ↦ e p j.castSucc) = fun p ↦ p.1 j from
            funext fun p ↦ @Fin.snoc_castSucc k (fun _ ↦ Ω) p.2 p.1 j]
          exact (measurable_pi_apply j).comp measurable_fst)
        i,
    (Measurable.of_eval fun j : Fin k ↦ measurable_pi_apply (Fin.castSucc j)).prodMk
      (measurable_pi_apply (Fin.last k))⟩

/-- Forward evaluation of `finSnocMeasurableEquiv`. -/
@[simp] theorem finSnocMeasurableEquiv_apply (Ω : Type u) [MeasurableSpace Ω] (k : ℕ)
    (p : (Fin k → Ω) × Ω) :
    finSnocMeasurableEquiv Ω k p = Fin.snoc p.1 p.2 := rfl

/-- Inverse evaluation of `finSnocMeasurableEquiv`. -/
@[simp] theorem finSnocMeasurableEquiv_symm_apply (Ω : Type u) [MeasurableSpace Ω] (k : ℕ)
    (f : Fin (k + 1) → Ω) :
    (finSnocMeasurableEquiv Ω k).symm f = (Fin.init f, f (Fin.last k)) := rfl

/-- Adaptive $N$-round Markov transcript chain $Q_1(q_1) Q_2(q_2 \mid q_1) \cdots
Q_N(q_N \mid q_{<N})$ over outcome space `Ω`. -/
structure TranscriptChain (Ω : Type u) [MeasurableSpace Ω] (N : ℕ) where
  /-- Round-$j$ conditional Markov kernel given transcript prefix `Fin j → Ω`. -/
  step : (j : Fin N) → ProbabilityTheory.Kernel (Fin j → Ω) Ω
  /-- Markov property of each step kernel. -/
  isMarkov : ∀ j, ProbabilityTheory.IsMarkovKernel (step j)

namespace TranscriptChain

variable {Ω : Type u} [MeasurableSpace Ω] {N : ℕ}

/-- Markov kernel instance for each step kernel `C.step j` of a transcript chain. -/
instance instIsMarkovKernelStep (C : TranscriptChain Ω N) (j : Fin N) :
    ProbabilityTheory.IsMarkovKernel (C.step j) :=
  C.isMarkov j

/-- Extensionality for `TranscriptChain` via its step kernel family. -/
@[ext] theorem ext {C₀ C₁ : TranscriptChain Ω N} (h : C₀.step = C₁.step) : C₀ = C₁ := by
  cases C₀; cases C₁; congr

/-- Marginal probability law on the first $k \le N$ transcript coordinates. -/
def prefixLaw (C : TranscriptChain Ω N) : ∀ (k : ℕ), k ≤ N → Measure (Fin k → Ω)
  | 0, _ => Measure.dirac Fin.elim0
  | k + 1, hk =>
    ((C.prefixLaw k (Nat.le_of_succ_le hk)).compProd (C.step ⟨k, hk⟩)).map
      (finSnocMeasurableEquiv Ω k)

/-- Zero-length prefix marginal of a transcript chain is the Dirac measure on `Fin.elim0`. -/
@[simp] theorem prefixLaw_zero (C : TranscriptChain Ω N) (hk : 0 ≤ N) :
    C.prefixLaw 0 hk = Measure.dirac Fin.elim0 := rfl

/-- Inductive step formula for the `(k + 1)`-step prefix law of a transcript chain. -/
theorem prefixLaw_succ (C : TranscriptChain Ω N) (k : ℕ) (hk : k + 1 ≤ N) :
    C.prefixLaw (k + 1) hk =
      ((C.prefixLaw k (Nat.le_of_succ_le hk)).compProd (C.step ⟨k, hk⟩)).map
        (finSnocMeasurableEquiv Ω k) := rfl

/-- Probability measure instance for every prefix marginal `C.prefixLaw k hk`. -/
instance instIsProbabilityMeasurePrefixLaw (C : TranscriptChain Ω N) (k : ℕ) (hk : k ≤ N) :
    IsProbabilityMeasure (C.prefixLaw k hk) := by
  induction k with
  | zero => rw [prefixLaw_zero]; infer_instance
  | succ k ih =>
    have : IsProbabilityMeasure (C.prefixLaw k (Nat.le_of_succ_le hk)) :=
      ih (Nat.le_of_succ_le hk)
    have : ProbabilityTheory.IsMarkovKernel (C.step ⟨k, hk⟩) := C.isMarkov ⟨k, hk⟩
    rw [prefixLaw_succ]
    refine ⟨?_⟩
    rw [Measure.map_apply (finSnocMeasurableEquiv Ω k).measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]

/-- Full $N$-round transcript probability law on `Fin N → Ω`. -/
def fullLaw (C : TranscriptChain Ω N) : Measure (Fin N → Ω) :=
  C.prefixLaw N le_rfl

/-- Definitional unfolding of `TranscriptChain.fullLaw`. -/
theorem fullLaw_def (C : TranscriptChain Ω N) : C.fullLaw = C.prefixLaw N le_rfl := rfl

/-- Probability measure instance for the full transcript law `C.fullLaw`. -/
instance instIsProbabilityMeasureFullLaw (C : TranscriptChain Ω N) :
    IsProbabilityMeasure C.fullLaw :=
  instIsProbabilityMeasurePrefixLaw C N le_rfl

/-- Hybrid transcript chain using `C₀` for steps `j < m` and `C₁` for steps `j ≥ m`. -/
def swapAt (C₀ C₁ : TranscriptChain Ω N) (m : ℕ) : TranscriptChain Ω N where
  step j := if (j : ℕ) < m then C₀.step j else C₁.step j
  isMarkov j := by split_ifs <;> [exact C₀.isMarkov j; exact C₁.isMarkov j]

/-- Step kernel evaluation of the hybrid chain `swapAt C₀ C₁ m`. -/
@[simp] theorem swapAt_step (C₀ C₁ : TranscriptChain Ω N) (m : ℕ) (j : Fin N) :
    (swapAt C₀ C₁ m).step j = if (j : ℕ) < m then C₀.step j else C₁.step j := rfl

/-- Swapping at index `0` recovers `C₁`. -/
@[simp] theorem swapAt_zero (C₀ C₁ : TranscriptChain Ω N) : swapAt C₀ C₁ 0 = C₁ := by
  ext j; simp

/-- Swapping at index `N` recovers `C₀`. -/
@[simp] theorem swapAt_self (C₀ C₁ : TranscriptChain Ω N) : swapAt C₀ C₁ N = C₀ := by
  ext j; simp [j.isLt]

/-- The `k`-step prefix law of `swapAt C₀ C₁ m` agrees with `C₀` whenever `k ≤ m`. -/
theorem swapAt_prefixLaw_eq_left (C₀ C₁ : TranscriptChain Ω N) {m k : ℕ} (hkm : k ≤ m)
    (hk : k ≤ N) :
    (C₀.swapAt C₁ m).prefixLaw k hk = C₀.prefixLaw k hk := by
  induction k with
  | zero => rw [prefixLaw_zero, prefixLaw_zero]
  | succ k ih =>
    have hlt : k < m := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hkm
    rw [prefixLaw_succ, prefixLaw_succ, ih (Nat.le_of_succ_le hkm) (Nat.le_of_succ_le hk),
      swapAt_step]
    simp [hlt]

/-- Full law of `swapAt C₀ C₁ 0` equals `C₁.fullLaw`. -/
theorem swapAt_fullLaw_zero (C₀ C₁ : TranscriptChain Ω N) :
    (C₀.swapAt C₁ 0).fullLaw = C₁.fullLaw := by
  rw [swapAt_zero]

/-- Full law of `swapAt C₀ C₁ N` equals `C₀.fullLaw`. -/
theorem swapAt_fullLaw_self (C₀ C₁ : TranscriptChain Ω N) :
    (C₀.swapAt C₁ N).fullLaw = C₀.fullLaw := by
  rw [swapAt_self]

end TranscriptChain

end TranscriptChains

/-! ### 2. Adaptive Protocols and Sequential Binary Hypothesis Testers -/

section AdaptiveProtocolsAndTesters

/-- Adaptive $N$-round sensing protocol whose round-$j$ step kernel depends on past outcomes
`Fin j → Ω` and the unknown realization `x : X`. -/
structure AdaptiveTranscriptProtocol (X : Type u) (Ω : Type v) [MeasurableSpace X]
    [MeasurableSpace Ω] (N : ℕ) where
  /-- Round-$j$ conditional experiment kernel `(Fin j → Ω) × X ⇝ Ω`. -/
  step : (j : Fin N) → ProbabilityTheory.Kernel ((Fin j → Ω) × X) Ω
  /-- Markov property of each round kernel. -/
  isMarkov : ∀ j, ProbabilityTheory.IsMarkovKernel (step j)

namespace AdaptiveTranscriptProtocol

variable {X : Type u} {Ω : Type v} [MeasurableSpace X] [MeasurableSpace Ω] {N : ℕ}

/-- Markov kernel instance for each step kernel `A.step j` of an adaptive protocol. -/
instance instIsMarkovKernelStep (A : AdaptiveTranscriptProtocol X Ω N) (j : Fin N) :
    ProbabilityTheory.IsMarkovKernel (A.step j) :=
  A.isMarkov j

/-- Fixed-history single-query kernel `X ⇝ Ω` chosen at round `j` given history `hist`. -/
def sliceKernel (A : AdaptiveTranscriptProtocol X Ω N) (j : Fin N) (hist : Fin j → Ω) :
    ProbabilityTheory.Kernel X Ω :=
  ProbabilityTheory.Kernel.sectR (A.step j) hist

/-- Definitional unfolding of `AdaptiveTranscriptProtocol.sliceKernel`. -/
theorem sliceKernel_def (A : AdaptiveTranscriptProtocol X Ω N) (j : Fin N) (hist : Fin j → Ω) :
    A.sliceKernel j hist = ProbabilityTheory.Kernel.sectR (A.step j) hist := rfl

/-- Markov kernel instance for the sliced single-round kernel `A.sliceKernel j hist`. -/
instance instIsMarkovKernelSliceKernel (A : AdaptiveTranscriptProtocol X Ω N) (j : Fin N)
    (hist : Fin j → Ω) : ProbabilityTheory.IsMarkovKernel (A.sliceKernel j hist) := by
  have : ProbabilityTheory.IsMarkovKernel (A.step j) := A.isMarkov j
  rw [sliceKernel_def]; infer_instance

/-- Transcript Markov chain induced when each round draws an independent realization `x ~ P`. -/
def chain (A : AdaptiveTranscriptProtocol X Ω N) (P : Measure X) [IsProbabilityMeasure P] :
    TranscriptChain Ω N where
  step j := (A.step j) ∘ₖ (ProbabilityTheory.Kernel.id.prod
    (ProbabilityTheory.Kernel.const (Fin j → Ω) P))
  isMarkov j := by
    have : ProbabilityTheory.IsMarkovKernel (A.step j) := A.isMarkov j
    infer_instance

/-- Definitional unfolding of `(A.chain P).step`. -/
theorem chain_step_def (A : AdaptiveTranscriptProtocol X Ω N) (P : Measure X)
    [IsProbabilityMeasure P] (j : Fin N) :
    (A.chain P).step j = (A.step j) ∘ₖ (ProbabilityTheory.Kernel.id.prod
      (ProbabilityTheory.Kernel.const (Fin j → Ω) P)) := rfl

/-- Single-step marginalization of the induced transcript chain as `kernelMarginal`. -/
theorem chain_step (A : AdaptiveTranscriptProtocol X Ω N) (P : Measure X)
    [IsProbabilityMeasure P] (j : Fin N) (hist : Fin j → Ω) :
    (A.chain P).step j hist = InformationTheory.kernelMarginal (A.sliceKernel j hist) P := by
  rw [chain_step_def, ProbabilityTheory.Kernel.comp_apply, ProbabilityTheory.Kernel.prod_apply,
    ProbabilityTheory.Kernel.id_apply, ProbabilityTheory.Kernel.const_apply]
  ext s hs
  rw [Measure.bind_apply hs (A.step j).aemeasurable,
    InformationTheory.kernelMarginal_apply _ _ hs,
    MeasureTheory.lintegral_prod _ ((A.step j).measurable_coe hs).aemeasurable,
    MeasureTheory.lintegral_dirac' hist
      (Measurable.lintegral_prod_right' ((A.step j).measurable_coe hs))]
  simp [sliceKernel, ProbabilityTheory.Kernel.sectR_apply]

/-- Full $N$-round transcript probability distribution induced under signal law `P`. -/
def transcriptLaw (A : AdaptiveTranscriptProtocol X Ω N) (P : Measure X)
    [IsProbabilityMeasure P] : Measure (Fin N → Ω) :=
  (A.chain P).fullLaw

/-- Definitional unfolding of `AdaptiveTranscriptProtocol.transcriptLaw`. -/
theorem transcriptLaw_def (A : AdaptiveTranscriptProtocol X Ω N) (P : Measure X)
    [IsProbabilityMeasure P] : A.transcriptLaw P = (A.chain P).fullLaw := rfl

/-- Probability measure instance for the induced transcript law `A.transcriptLaw P`. -/
instance instIsProbabilityMeasureTranscriptLaw (A : AdaptiveTranscriptProtocol X Ω N)
    (P : Measure X) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (A.transcriptLaw P) :=
  TranscriptChain.instIsProbabilityMeasureFullLaw (A.chain P)

end AdaptiveTranscriptProtocol

/-- Adaptive two-point hypothesis tester pairing an $N$-round protocol with a measurable decision
function `decide` (`false` for `P₀`, `true` for `P₁`). -/
structure AdaptiveTester (X : Type u) (Ω : Type v) [MeasurableSpace X] [MeasurableSpace Ω]
    (N : ℕ) where
  /-- Underlying $N$-round adaptive protocol. -/
  protocol : AdaptiveTranscriptProtocol X Ω N
  /-- Classical decision rule on full transcripts (`false` selects `P₀`, `true` selects `P₁`). -/
  decide : (Fin N → Ω) → Bool
  /-- Measurability of `decide`. -/
  measurable_decide : Measurable decide

namespace AdaptiveTester

variable {X : Type u} {Ω : Type v} [MeasurableSpace X] [MeasurableSpace Ω] {N : ℕ}

/-- Average hypothesis-testing error probability under uniform $1/2$ prior on `(P₀, P₁)`. -/
def errorProb (T : AdaptiveTester X Ω N) (P₀ P₁ : Measure X)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] : ℝ :=
  (1 / 2 : ℝ) * ((T.protocol.transcriptLaw P₀).real (T.decide ⁻¹' {true}) +
    (T.protocol.transcriptLaw P₁).real (T.decide ⁻¹' {false}))

/-- Definitional unfolding of `AdaptiveTester.errorProb`. -/
theorem errorProb_def (T : AdaptiveTester X Ω N) (P₀ P₁ : Measure X)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] :
    T.errorProb P₀ P₁ =
      (1 / 2 : ℝ) * ((T.protocol.transcriptLaw P₀).real (T.decide ⁻¹' {true}) +
        (T.protocol.transcriptLaw P₁).real (T.decide ⁻¹' {false})) := rfl

/-- Average hypothesis-testing success probability under uniform $1/2$ prior on `(P₀, P₁)`. -/
def successProb (T : AdaptiveTester X Ω N) (P₀ P₁ : Measure X)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] : ℝ :=
  (1 / 2 : ℝ) * ((T.protocol.transcriptLaw P₀).real (T.decide ⁻¹' {false}) +
    (T.protocol.transcriptLaw P₁).real (T.decide ⁻¹' {true}))

/-- Definitional unfolding of `AdaptiveTester.successProb`. -/
theorem successProb_def (T : AdaptiveTester X Ω N) (P₀ P₁ : Measure X)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] :
    T.successProb P₀ P₁ =
      (1 / 2 : ℝ) * ((T.protocol.transcriptLaw P₀).real (T.decide ⁻¹' {false}) +
        (T.protocol.transcriptLaw P₁).real (T.decide ⁻¹' {true})) := rfl

/-- Predicate that `T` distinguishes `P₀` from `P₁` with success probability at least `p`. -/
def Distinguishes (T : AdaptiveTester X Ω N) (P₀ P₁ : Measure X)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (p : ℝ) : Prop :=
  p ≤ T.successProb P₀ P₁

/-- Definitional equivalence for `AdaptiveTester.Distinguishes`. -/
theorem distinguishes_iff (T : AdaptiveTester X Ω N) (P₀ P₁ : Measure X)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (p : ℝ) :
    T.Distinguishes P₀ P₁ p ↔ p ≤ T.successProb P₀ P₁ := Iff.rfl

/-- Nonnegativity of `AdaptiveTester.errorProb`. -/
theorem errorProb_nonneg (T : AdaptiveTester X Ω N) (P₀ P₁ : Measure X)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] : 0 ≤ T.errorProb P₀ P₁ := by
  rw [errorProb_def]; positivity

/-- Nonnegativity of `AdaptiveTester.successProb`. -/
theorem successProb_nonneg (T : AdaptiveTester X Ω N) (P₀ P₁ : Measure X)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] : 0 ≤ T.successProb P₀ P₁ := by
  rw [successProb_def]; positivity

/-- Conservation identity `successProb + errorProb = 1` for binary testers. -/
theorem successProb_add_errorProb (T : AdaptiveTester X Ω N) (P₀ P₁ : Measure X)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] :
    T.successProb P₀ P₁ + T.errorProb P₀ P₁ = 1 := by
  have hdisj : Disjoint (T.decide ⁻¹' {false}) (T.decide ⁻¹' {true}) :=
    Set.disjoint_iff.mpr fun _ ⟨h0, h1⟩ ↦ by simp_all
  have hunion : T.decide ⁻¹' {false} ∪ T.decide ⁻¹' {true} = Set.univ := by
    ext q; cases hq : T.decide q <;> simp [hq]
  have hm1 : MeasurableSet (T.decide ⁻¹' {true}) :=
    T.measurable_decide (measurableSet_singleton true)
  have hsum₀ : (T.protocol.transcriptLaw P₀).real (T.decide ⁻¹' {false}) +
      (T.protocol.transcriptLaw P₀).real (T.decide ⁻¹' {true}) = 1 := by
    rw [← MeasureTheory.measureReal_union hdisj hm1, hunion, probReal_univ]
  have hsum₁ : (T.protocol.transcriptLaw P₁).real (T.decide ⁻¹' {false}) +
      (T.protocol.transcriptLaw P₁).real (T.decide ⁻¹' {true}) = 1 := by
    rw [← MeasureTheory.measureReal_union hdisj hm1, hunion, probReal_univ]
  rw [successProb_def, errorProb_def]; linarith

/-- Upper bound `successProb ≤ 1` for binary testers. -/
theorem successProb_le_one (T : AdaptiveTester X Ω N) (P₀ P₁ : Measure X)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] : T.successProb P₀ P₁ ≤ 1 := by
  linarith [T.successProb_add_errorProb P₀ P₁, T.errorProb_nonneg P₀ P₁]

/-- Upper bound `errorProb ≤ 1` for binary testers. -/
theorem errorProb_le_one (T : AdaptiveTester X Ω N) (P₀ P₁ : Measure X)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] : T.errorProb P₀ P₁ ≤ 1 := by
  linarith [T.successProb_add_errorProb P₀ P₁, T.successProb_nonneg P₀ P₁]

end AdaptiveTester

end AdaptiveProtocolsAndTesters

end Statistics
