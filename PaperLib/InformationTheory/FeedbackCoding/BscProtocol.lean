module

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.FeedbackCoding.NoiseRenewal
public import TauCeti.MeasureTheory.MeasurableSpace.Option

/-!
# Deterministic and Randomized BSC(p) Feedback Coding Protocols

This module defines deterministic and randomized variable-length coding protocols over a binary
symmetric channel $\mathrm{BSC}(p)$ with noiseless feedback:

1. **Deterministic $\mathrm{BSC}(p)$ feedback codes** (`InformationTheory.DetBscFeedbackCode`):
   causal encoder `encode` taking `(k, m, X^k, W^{k+1})`, causal receiver `decideOrFeedback`
   taking `(k, Y^{k+1}, W^{k+1})`, full transcript `trace`, receiver transcript `run`,
   causality reconstructions (`inputsFromFeedback`, `feedbackFromOutputs`, `decisionAt`),
   `stoppingTime`, `estimate`, and prefix-filtration stopping-time and measurability API.
2. **Randomized $\mathrm{BSC}(p)$ feedback codes** (`InformationTheory.BscFeedbackCode`):
   measurable mixtures over `(Ω₀, μ₀)` with finite nonempty feedback alphabet `W`, `jointMeasure`,
   `errorProb`, `IsFiniteExpectedLength`, `expectedLength`, pair measurability, almost-sure
   finite termination, and Bochner integrability of `(C.stoppingTime x).toNat`.
3. **Nontrivial witness**: 1-bit uncoded code `uncodedDetBscFeedbackTwo` /
   `uncodedBscFeedbackTwo` on `Fin 2`, attaining `stoppingTime = 1`, `errorProb p = p`, and
   `expectedLength p = 1`.

## Main declarations

* `InformationTheory.DetBscFeedbackCode`, `InformationTheory.DetBscFeedbackCode.trace`,
  `InformationTheory.DetBscFeedbackCode.run`, `InformationTheory.DetBscFeedbackCode.channelInput`,
  `InformationTheory.DetBscFeedbackCode.channelOutput`,
  `InformationTheory.DetBscFeedbackCode.feedbackAt`,
  `InformationTheory.DetBscFeedbackCode.stoppingTime`,
  `InformationTheory.DetBscFeedbackCode.estimate`,
  `InformationTheory.DetBscFeedbackCode.isStoppingTime_stoppingTime`.
* `InformationTheory.BscFeedbackCode`, `InformationTheory.BscFeedbackCode.jointMeasure`,
  `InformationTheory.BscFeedbackCode.stoppingTime`, `InformationTheory.BscFeedbackCode.estimate`,
  `InformationTheory.BscFeedbackCode.errorProb`,
  `InformationTheory.BscFeedbackCode.IsFiniteExpectedLength`,
  `InformationTheory.BscFeedbackCode.expectedLength`,
  `InformationTheory.BscFeedbackCode.measurable_run_pair`,
  `InformationTheory.BscFeedbackCode.measurable_decisionAt_pair`,
  `InformationTheory.BscFeedbackCode.measurable_stoppingTime_pair`,
  `InformationTheory.BscFeedbackCode.measurable_estimate_pair`,
  `InformationTheory.BscFeedbackCode.ae_stoppingTime_lt_top`,
  `InformationTheory.BscFeedbackCode.integrable_and_integral_stoppingTime_eq_expectedLength`.
* `InformationTheory.uncodedDetBscFeedbackTwo`, `InformationTheory.uncodedBscFeedbackTwo`,
  `InformationTheory.uncodedBscFeedbackTwo_errorProb`,
  `InformationTheory.uncodedBscFeedbackTwo_expectedLength`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval

namespace InformationTheory

/-! ### Shared Measurability Helpers -/

private lemma measurable_comp_finite {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [Finite α] [MeasurableSingletonClass α]
    {g : Ω → α} (hg : Measurable g) {F : α → Ω → β} (hF : ∀ a, Measurable (F a)) :
    Measurable fun ω ↦ F (g ω) ω := by
  intro s hs
  rw [show (fun ω ↦ F (g ω) ω) ⁻¹' s = ⋃ a : α, (g ⁻¹' {a}) ∩ (F a ⁻¹' s) by ext ω; simp]
  exact MeasurableSet.iUnion fun a ↦ (hg (measurableSet_singleton a)).inter (hF a hs)

private lemma measurable_xor {Ω : Type*} [MeasurableSpace Ω]
    {f g : Ω → Bool} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun ω ↦ xor (f ω) (g ω) :=
  (measurable_of_finite fun p : Bool × Bool ↦ xor p.1 p.2).comp (hf.prodMk hg)

private lemma measurable_fin_snoc {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {k : ℕ} {f : Ω → Fin k → α} (hf : Measurable f) {g : Ω → α} (hg : Measurable g) :
    Measurable (fun ω ↦ (Fin.snoc (f ω) (g ω) : Fin (k + 1) → α)) := by
  refine measurable_pi_iff.mpr fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [show (fun ω ↦ (Fin.snoc (f ω) (g ω) : Fin (k + 1) → α) (Fin.last k)) = g by
      funext ω; simp]
    exact hg
  · rw [show (fun ω ↦ (Fin.snoc (f ω) (g ω) : Fin (k + 1) → α) j.castSucc) = fun ω ↦ f ω j by
      funext ω; simp]
    exact (measurable_pi_apply j).comp hf

private lemma measurableSet_sum_singleton {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] (x : α ⊕ β) :
    MeasurableSet ({x} : Set (α ⊕ β)) := by
  cases x with
  | inl a =>
    rw [← Set.image_singleton (f := Sum.inl)]
    exact MeasurableSet.inl_image (measurableSet_singleton a)
  | inr b =>
    rw [← Set.image_singleton (f := Sum.inr)]
    exact MeasurableSet.inr_image (measurableSet_singleton b)

private lemma measurable_enat_of_measurableSet_le {Ω : Type*} [MeasurableSpace Ω]
    {τ : Ω → ℕ∞} (hτ : ∀ k : ℕ, MeasurableSet {ω | τ ω ≤ (k : ℕ∞)}) :
    Measurable τ := by
  have heq_set : ∀ k : ℕ, MeasurableSet {ω | τ ω = (k : ℕ∞)} := fun k ↦ by
    cases k with
    | zero =>
      convert hτ 0 using 1; ext ω; simp [nonpos_iff_eq_zero]
    | succ k =>
      convert (hτ (k + 1)).diff (hτ k) using 1
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_le]
      cases τ ω with
      | top =>
        refine ⟨fun h ↦ absurd h (ENat.top_ne_natCast (k + 1)), fun h ↦ ?_⟩
        exact absurd h.1 (not_le_of_gt (ENat.natCast_lt_top (k + 1)))
      | coe a => norm_cast; omega
  have htop : MeasurableSet {ω | τ ω = ⊤} := by
    convert (MeasurableSet.iUnion hτ).compl using 1
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists, not_le]
    cases τ ω with
    | top => simp
    | coe a => simp only [ENat.natCast_ne_top, false_iff, not_forall, not_lt]; exact ⟨a, le_rfl⟩
  intro s _
  rw [show τ ⁻¹' s = ⋃ x ∈ s, τ ⁻¹' {x} by ext ω; simp]
  refine MeasurableSet.biUnion (Set.to_countable s) fun x _ ↦ ?_
  cases x with | top => exact htop | coe k => exact heq_set k

/-! ### Deterministic and Randomized BSC(p) Feedback Codes -/

section BscFeedbackCodes

/-- A deterministic variable-length coding scheme over a $\mathrm{BSC}(p)$ channel with
noiseless feedback alphabet `W`. -/
@[ext]
structure DetBscFeedbackCode (n : ℕ) (W : Type*) where
  /-- Initial feedback symbol $\tilde{W}_0$ sent by the receiver before step `0`. -/
  initFeedback : W
  /-- Optional zero-transmission decision before any bit is transmitted. -/
  initDecide : Option (Fin n) := none
  /-- Causal encoder selecting the `(k + 1)`-th channel input bit from message `m`, previous
  transmitted channel inputs `X^k`, and feedback history `W^{k+1}`. -/
  encode : (k : ℕ) → Fin n → (Fin k → Bool) → (Fin (k + 1) → W) → Bool
  /-- Causal receiver rule producing either a decoded message estimate in `Fin n` or the next
  feedback symbol in `W`. -/
  decideOrFeedback : (k : ℕ) → (Fin (k + 1) → Bool) → (Fin (k + 1) → W) → Fin n ⊕ W

namespace DetBscFeedbackCode

variable {n : ℕ} {W : Type*}

/-- Purely transmitter-side reconstruction of the transmitted input tuple `X^k` from message `m`
and feedback history `W^{k+1}`. -/
def inputsFromFeedback (C : DetBscFeedbackCode n W) (m : Fin n) :
    (k : ℕ) → (Fin (k + 1) → W) → (Fin k → Bool)
  | 0, _ => ![]
  | k + 1, w =>
    let wPrev := Fin.init w
    let xPrev := C.inputsFromFeedback m k wPrev
    Fin.snoc xPrev (C.encode k m xPrev wPrev)

/-- Purely receiver-side reconstruction of the feedback tuple `W^{k+1}` from the first `k`
channel outputs `Y^k`. -/
def feedbackFromOutputs (C : DetBscFeedbackCode n W) :
    (k : ℕ) → (Fin k → Bool) → (Fin (k + 1) → W)
  | 0, _ => fun _ ↦ C.initFeedback
  | k + 1, y =>
    let wPrev := C.feedbackFromOutputs k (Fin.init y)
    let wNext := (C.decideOrFeedback k y wPrev).elim (fun _ ↦ C.initFeedback) id
    Fin.snoc wPrev wNext

/-- Purely receiver-side cumulative decision status after observing `k` channel outputs `Y^k`. -/
def decisionAt (C : DetBscFeedbackCode n W) :
    (k : ℕ) → (Fin k → Bool) → Option (Fin n)
  | 0, _ => C.initDecide
  | k + 1, y =>
    (C.decisionAt k (Fin.init y)).elim
      ((C.decideOrFeedback k y (C.feedbackFromOutputs k (Fin.init y))).elim some (fun _ ↦ none))
      some

/-- Full recursive protocol transcript `(X^k, Y^k, W^{k+1})` after `k` channel uses on message `m`
and binary noise sequence `z : ℕ → Bool`. -/
def trace (C : DetBscFeedbackCode n W) (m : Fin n) (z : ℕ → Bool) :
    (k : ℕ) → (Fin k → Bool) × (Fin k → Bool) × (Fin (k + 1) → W)
  | 0 => (![], ![], fun _ ↦ C.initFeedback)
  | k + 1 =>
    let prev := C.trace m z k
    let xPrev := prev.1
    let yPrev := prev.2.1
    let wPrev := prev.2.2
    let xk := C.encode k m xPrev wPrev
    let yNext := Fin.snoc yPrev (xor xk (z k))
    let wNext := (C.decideOrFeedback k yNext wPrev).elim (fun _ ↦ C.initFeedback) id
    (Fin.snoc xPrev xk, yNext, Fin.snoc wPrev wNext)

/-- Recursive receiver-side transcript `(Y^k, W^{k+1})` after `k` channel uses on message `m` and
binary noise sequence `z : ℕ → Bool`. -/
def run (C : DetBscFeedbackCode n W) (m : Fin n) (z : ℕ → Bool) (k : ℕ) :
    (Fin k → Bool) × (Fin (k + 1) → W) :=
  ((C.trace m z k).2.1, (C.trace m z k).2.2)

/-- The `(k + 1)`-th transmitted bit `X_k` on message `m` and noise `z`. -/
def channelInput (C : DetBscFeedbackCode n W) (m : Fin n) (z : ℕ → Bool) (k : ℕ) : Bool :=
  C.encode k m (C.trace m z k).1 (C.trace m z k).2.2

/-- The `(k + 1)`-th received channel output `Y_k` on message `m` and noise `z`. -/
def channelOutput (C : DetBscFeedbackCode n W) (m : Fin n) (z : ℕ → Bool) (k : ℕ) : Bool :=
  (C.run m z (k + 1)).1 (Fin.last k)

/-- The feedback symbol `W_k` sent before the `(k + 1)`-th transmission. -/
def feedbackAt (C : DetBscFeedbackCode n W) (m : Fin n) (z : ℕ → Bool) (k : ℕ) : W :=
  (C.run m z k).2 (Fin.last k)

@[simp]
lemma decisionAt_zero (C : DetBscFeedbackCode n W) (y : Fin 0 → Bool) :
    C.decisionAt 0 y = C.initDecide := rfl

@[simp]
lemma decisionAt_succ (C : DetBscFeedbackCode n W) (k : ℕ) (y : Fin (k + 1) → Bool) :
    C.decisionAt (k + 1) y =
      (C.decisionAt k (Fin.init y)).elim
        ((C.decideOrFeedback k y (C.feedbackFromOutputs k (Fin.init y))).elim some (fun _ ↦ none))
        some := rfl

/-- Base case of `DetBscFeedbackCode.feedbackFromOutputs` at step `0`. -/
lemma feedbackFromOutputs_zero (C : DetBscFeedbackCode n W) (y : Fin 0 → Bool) :
    C.feedbackFromOutputs 0 y = fun _ ↦ C.initFeedback := by rfl

/-- Step recursion of `DetBscFeedbackCode.feedbackFromOutputs` at step `k + 1`. -/
lemma feedbackFromOutputs_succ (C : DetBscFeedbackCode n W) (k : ℕ) (y : Fin (k + 1) → Bool) :
    C.feedbackFromOutputs (k + 1) y =
      Fin.snoc (C.feedbackFromOutputs k (Fin.init y))
        ((C.decideOrFeedback k y (C.feedbackFromOutputs k (Fin.init y))).elim
          (fun _ ↦ C.initFeedback) id) := by rfl

/-- Definitional unfolding of `DetBscFeedbackCode.channelInput`. -/
lemma channelInput_def (C : DetBscFeedbackCode n W) (m : Fin n) (z : ℕ → Bool) (k : ℕ) :
    C.channelInput m z k = C.encode k m (C.trace m z k).1 (C.run m z k).2 := rfl

/-- Base case of `DetBscFeedbackCode.trace` at step `0`. -/
@[simp]
lemma trace_zero (C : DetBscFeedbackCode n W) (m : Fin n) (z : ℕ → Bool) :
    C.trace m z 0 = (![], ![], fun _ ↦ C.initFeedback) := rfl

/-- Step recursion of `DetBscFeedbackCode.trace` at `k + 1`. -/
@[simp]
lemma trace_succ (C : DetBscFeedbackCode n W) (m : Fin n) (z : ℕ → Bool) (k : ℕ) :
    C.trace m z (k + 1) =
      (Fin.snoc (C.trace m z k).1 (C.channelInput m z k),
        Fin.snoc (C.run m z k).1 (xor (C.channelInput m z k) (z k)),
        Fin.snoc (C.run m z k).2
          ((C.decideOrFeedback k
            (Fin.snoc (C.run m z k).1 (xor (C.channelInput m z k) (z k)))
            (C.run m z k).2).elim (fun _ ↦ C.initFeedback) id)) := rfl

/-- Base case of `DetBscFeedbackCode.run` at step `0`. -/
@[simp]
lemma run_zero (C : DetBscFeedbackCode n W) (m : Fin n) (z : ℕ → Bool) :
    C.run m z 0 = (![], fun _ ↦ C.initFeedback) := rfl

/-- Step recursion of `DetBscFeedbackCode.run` at `k + 1`. -/
@[simp]
lemma run_succ (C : DetBscFeedbackCode n W) (m : Fin n) (z : ℕ → Bool) (k : ℕ) :
    C.run m z (k + 1) =
      (Fin.snoc (C.run m z k).1 (xor (C.channelInput m z k) (z k)),
        Fin.snoc (C.run m z k).2
          ((C.decideOrFeedback k
            (Fin.snoc (C.run m z k).1 (xor (C.channelInput m z k) (z k)))
            (C.run m z k).2).elim (fun _ ↦ C.initFeedback) id)) := rfl

/-- Exact additive-noise relation `Y_k = xor X_k (z k)`. -/
lemma channelOutput_eq_xor (C : DetBscFeedbackCode n W) (m : Fin n) (z : ℕ → Bool) (k : ℕ) :
    C.channelOutput m z k = xor (C.channelInput m z k) (z k) := by
  simp [channelOutput, Fin.snoc_last]

/-- The transmitted input prefix `(C.trace m z k).1` depends solely on `m` and the feedback
history `(C.run m z k).2`. -/
theorem trace_fst_eq_inputsFromFeedback (C : DetBscFeedbackCode n W) (m : Fin n)
    (z : ℕ → Bool) (k : ℕ) :
    (C.trace m z k).1 = C.inputsFromFeedback m k (C.run m z k).2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [trace_succ, run_succ, inputsFromFeedback, Fin.init_snoc, ← ih]
    rfl

/-- The feedback prefix in `run m z k` depends solely on the channel outputs `(C.run m z k).1`. -/
theorem run_snd_eq_feedbackFromOutputs (C : DetBscFeedbackCode n W) (m : Fin n)
    (z : ℕ → Bool) (k : ℕ) :
    (C.run m z k).2 = C.feedbackFromOutputs k (C.run m z k).1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [run_succ, feedbackFromOutputs, Fin.init_snoc, ← ih]

/-- Prefix consistency of the transmitted input tuple `(C.trace m z k).1` along `j < k`. -/
theorem trace_fst_apply_eq_channelInput (C : DetBscFeedbackCode n W) (m : Fin n) (z : ℕ → Bool)
    {j k : ℕ} (hjk : j < k) :
    (C.trace m z k).1 ⟨j, hjk⟩ = C.channelInput m z j := by
  induction k with
  | zero => omega
  | succ k ih =>
    obtain hlt | rfl := Nat.lt_succ_iff_lt_or_eq.mp hjk
    · have hcast : (⟨j, hjk⟩ : Fin (k + 1)) = Fin.castSucc ⟨j, hlt⟩ := rfl
      rw [hcast, trace_succ]
      dsimp only
      rw [Fin.snoc_castSucc, ih hlt]
    · have hlast : (⟨j, hjk⟩ : Fin (j + 1)) = Fin.last j := Fin.ext rfl
      rw [hlast, trace_succ]
      dsimp only
      rw [Fin.snoc_last]

/-- Prefix consistency of the output tuple `(C.run m z k).1` along `j < k`. -/
theorem run_fst_apply_eq_channelOutput (C : DetBscFeedbackCode n W) (m : Fin n) (z : ℕ → Bool)
    {j k : ℕ} (hjk : j < k) :
    (C.run m z k).1 ⟨j, hjk⟩ = C.channelOutput m z j := by
  induction k with
  | zero => omega
  | succ k ih =>
    obtain hlt | rfl := Nat.lt_succ_iff_lt_or_eq.mp hjk
    · have hcast : (⟨j, hjk⟩ : Fin (k + 1)) = Fin.castSucc ⟨j, hlt⟩ := rfl
      rw [hcast, run_succ]
      dsimp only
      rw [Fin.snoc_castSucc, ih hlt]
    · have hlast : (⟨j, hjk⟩ : Fin (j + 1)) = Fin.last j := Fin.ext rfl
      rw [hlast]; rfl

/-- Prefix consistency of the feedback tuple `(C.run m z k).2` along `j ≤ k`. -/
theorem run_snd_apply_eq_feedbackAt (C : DetBscFeedbackCode n W) (m : Fin n) (z : ℕ → Bool)
    {j k : ℕ} (hjk : j ≤ k) :
    (C.run m z k).2 ⟨j, Nat.lt_succ_of_le hjk⟩ = C.feedbackAt m z j := by
  induction k with
  | zero =>
    obtain rfl : j = 0 := Nat.le_zero.mp hjk
    rfl
  | succ k ih =>
    obtain hlt | rfl := Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hjk)
    · have hle : j ≤ k := Nat.lt_succ_iff.mp hlt
      have hcast : (⟨j, Nat.lt_succ_of_le hjk⟩ : Fin (k + 2)) =
          Fin.castSucc ⟨j, Nat.lt_succ_of_le hle⟩ := rfl
      rw [hcast, run_succ]
      dsimp only
      rw [Fin.snoc_castSucc, ih hle]
    · have hlast : (⟨k + 1, Nat.lt_succ_of_le hjk⟩ : Fin (k + 2)) = Fin.last (k + 1) :=
        Fin.ext rfl
      rw [hlast]; rfl

/-- Stopping time (number of channel uses before termination, or `⊤`) of a deterministic
$\mathrm{BSC}(p)$ feedback code. -/
noncomputable def stoppingTime (C : DetBscFeedbackCode n W) (m : Fin n) (z : ℕ → Bool) : ℕ∞ :=
  by classical exact
    if h : ∃ k : ℕ, (C.decisionAt k (C.run m z k).1).isSome then (Nat.find h : ℕ∞) else ⊤

/-- Decoded message estimate (defaulting to `0` on non-termination) of a deterministic
$\mathrm{BSC}(p)$ feedback code. -/
noncomputable def estimate [NeZero n] (C : DetBscFeedbackCode n W) (m : Fin n) (z : ℕ → Bool) :
    Fin n :=
  (C.decisionAt (C.stoppingTime m z).toNat (C.run m z (C.stoppingTime m z).toNat).1).getD 0

/-- Definitional unfolding of `DetBscFeedbackCode.estimate`. -/
lemma estimate_def [NeZero n] (C : DetBscFeedbackCode n W) (m : Fin n) (z : ℕ → Bool) :
    C.estimate m z =
      (C.decisionAt (C.stoppingTime m z).toNat (C.run m z (C.stoppingTime m z).toNat).1).getD 0 :=
  rfl

private lemma decisionAt_run_eq_of_le (C : DetBscFeedbackCode n W) (m : Fin n) (z : ℕ → Bool)
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) {d : Fin n}
    (h1 : C.decisionAt k₁ (C.run m z k₁).1 = some d) :
    C.decisionAt k₂ (C.run m z k₂).1 = some d := by
  induction k₂ with
  | zero => obtain rfl := Nat.le_zero.mp hle; exact h1
  | succ k₂ ih =>
    obtain hlt | rfl := Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hle)
    · simp only [decisionAt_succ, run_succ, Fin.init_snoc, ih (Nat.lt_succ_iff.mp hlt),
        Option.elim_some]
    · exact h1

/-- Monotonicity of `decisionAt` along `run m z`: once `isSome` holds, it remains `isSome`. -/
lemma decisionAt_isSome_of_le (C : DetBscFeedbackCode n W) (m : Fin n) (z : ℕ → Bool)
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (h1 : (C.decisionAt k₁ (C.run m z k₁).1).isSome) :
    (C.decisionAt k₂ (C.run m z k₂).1).isSome := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h1
  rw [C.decisionAt_run_eq_of_le m z hle hd]
  rfl

/-- Characterization of `{stoppingTime m z ≤ k}` purely in terms of the receiver's decision
function `decisionAt k` applied to the channel output prefix `(Y_0, ..., Y_{k-1})`. -/
theorem stoppingTime_le_iff_decisionAt (C : DetBscFeedbackCode n W) (m : Fin n) (z : ℕ → Bool)
    (k : ℕ) :
    C.stoppingTime m z ≤ (k : ℕ∞) ↔ (C.decisionAt k (C.run m z k).1).isSome = true := by
  classical
  simp only [stoppingTime]
  constructor
  · intro hle
    split_ifs at hle with hex
    · exact C.decisionAt_isSome_of_le m z (ENat.natCast_le_natCast.mp hle) (Nat.find_spec hex)
    · exact ((not_le_of_gt (ENat.natCast_lt_top k)) hle).elim
  · intro hsome
    split_ifs with hex'
    · exact ENat.natCast_le_natCast.mpr (Nat.find_le hsome)
    · exact (hex' ⟨k, hsome⟩).elim

/-- Characterization of `C.stoppingTime m z = k` as the earliest step with `decisionAt` present. -/
theorem stoppingTime_eq_iff (C : DetBscFeedbackCode n W) (m : Fin n) (z : ℕ → Bool) (k : ℕ) :
    C.stoppingTime m z = (k : ℕ∞) ↔
      (C.decisionAt k (C.run m z k).1).isSome = true ∧
        ∀ j < k, (C.decisionAt j (C.run m z j).1).isSome = false := by
  constructor
  · intro hst
    refine ⟨(C.stoppingTime_le_iff_decisionAt m z k).mp hst.le, fun j hj ↦ ?_⟩
    by_contra hne
    have hle := (C.stoppingTime_le_iff_decisionAt m z j).mpr (Bool.eq_true_of_not_eq_false hne)
    rw [hst, ENat.natCast_le_natCast] at hle
    omega
  · rintro ⟨hk, hj⟩
    refine le_antisymm ((C.stoppingTime_le_iff_decisionAt m z k).mpr hk) ?_
    cases hval : C.stoppingTime m z with
    | top => exact le_top
    | coe m' =>
      by_contra hlt
      have hm_lt : m' < k := by rw [not_le, ENat.natCast_lt_natCast] at hlt; exact hlt
      have htrue := (C.stoppingTime_le_iff_decisionAt m z m').mp hval.le
      rw [hj m' hm_lt] at htrue
      exact Bool.false_ne_true htrue

/-- Stopping at time `0` holds iff `C.initDecide.isSome`. -/
theorem stoppingTime_zero_iff (C : DetBscFeedbackCode n W) (m : Fin n) (z : ℕ → Bool) :
    C.stoppingTime m z = 0 ↔ C.initDecide.isSome = true := by
  rw [← nonpos_iff_eq_zero]
  exact C.stoppingTime_le_iff_decisionAt m z 0

/-- Congruence helper on `(C.decisionAt · (C.run m z ·).1).getD 0` for `estimate`. -/
lemma decisionAt_run_getD_congr (C : DetBscFeedbackCode n W) [NeZero n] (m : Fin n)
    (z : ℕ → Bool) {k₁ k₂ : ℕ} (hk : k₁ = k₂) :
    (C.decisionAt k₁ (C.run m z k₁).1).getD 0 = (C.decisionAt k₂ (C.run m z k₂).1).getD 0 := by
  subst hk; rfl

/-- On `{stoppingTime m z ≤ k}`, `C.decisionAt k (C.run m z k).1 = some (C.estimate m z)`, so
the estimate is determined solely by `(Y_0, ..., Y_{k-1})`. -/
theorem estimate_eq_of_stoppingTime_le [NeZero n] (C : DetBscFeedbackCode n W) (m : Fin n)
    (z : ℕ → Bool) {k : ℕ} (hle : C.stoppingTime m z ≤ (k : ℕ∞)) :
    C.decisionAt k (C.run m z k).1 = some (C.estimate m z) := by
  classical
  have hne : C.stoppingTime m z ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top k) hle
  have hex : ∃ j : ℕ, (C.decisionAt j (C.run m z j).1).isSome := by
    by_contra hno; simp [stoppingTime, hno] at hne
  have hfind : C.stoppingTime m z = (Nat.find hex : ℕ∞) := by simp [stoppingTime, hex]
  have hle_nat : Nat.find hex ≤ k := by rw [hfind, ENat.natCast_le_natCast] at hle; exact hle
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (Nat.find_spec hex)
  have hnat : (C.stoppingTime m z).toNat = Nat.find hex := by rw [hfind, ENat.toNat_natCast]
  have hest : C.estimate m z = d := by
    rw [estimate, C.decisionAt_run_getD_congr m z hnat, hd, Option.getD_some]
  rw [hest]
  exact C.decisionAt_run_eq_of_le m z hle_nat hd

/-- Output-history causality: two runs producing the same channel output prefix
`(Y_0, ..., Y_{k-1})` agree on whether they stop by step `k`. -/
theorem stoppingTime_le_congr_of_outputs_eq (C : DetBscFeedbackCode n W) {m₁ m₂ : Fin n}
    {z₁ z₂ : ℕ → Bool} {k : ℕ} (hy : (C.run m₁ z₁ k).1 = (C.run m₂ z₂ k).1) :
    C.stoppingTime m₁ z₁ ≤ (k : ℕ∞) ↔ C.stoppingTime m₂ z₂ ≤ (k : ℕ∞) := by
  rw [C.stoppingTime_le_iff_decisionAt, C.stoppingTime_le_iff_decisionAt, hy]

/-- Output-history causality for the decoded estimate: on `{stoppingTime ≤ k}`, equal output
prefixes `(Y_0, ..., Y_{k-1})` determine identical estimates. -/
theorem estimate_congr_of_outputs_eq [NeZero n] (C : DetBscFeedbackCode n W) {m₁ m₂ : Fin n}
    {z₁ z₂ : ℕ → Bool} {k : ℕ} (hy : (C.run m₁ z₁ k).1 = (C.run m₂ z₂ k).1)
    (hle : C.stoppingTime m₁ z₁ ≤ (k : ℕ∞)) :
    C.estimate m₁ z₁ = C.estimate m₂ z₂ := by
  have hle₂ : C.stoppingTime m₂ z₂ ≤ (k : ℕ∞) :=
    (C.stoppingTime_le_congr_of_outputs_eq hy).mp hle
  have h1 := C.estimate_eq_of_stoppingTime_le m₁ z₁ hle
  have h2 := C.estimate_eq_of_stoppingTime_le m₂ z₂ hle₂
  rw [hy, h2] at h1
  exact (Option.some.inj h1).symm

/-- Noise causality for `trace`: `C.trace m z k` depends only on `z 0, ..., z (k - 1)`. -/
theorem trace_eq_of_eq_lt (C : DetBscFeedbackCode n W) (m : Fin n) {z₁ z₂ : ℕ → Bool} {k : ℕ}
    (hz : ∀ i < k, z₁ i = z₂ i) :
    C.trace m z₁ k = C.trace m z₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hprev : C.trace m z₁ k = C.trace m z₂ k := ih fun i hi ↦ hz i (Nat.lt_succ_of_lt hi)
    have hzk : z₁ k = z₂ k := hz k (Nat.lt_succ_self k)
    have hrun : C.run m z₁ k = C.run m z₂ k := by simp only [run, hprev]
    have hinp : C.channelInput m z₁ k = C.channelInput m z₂ k := by simp only [channelInput, hprev]
    simp only [trace_succ, hprev, hrun, hinp, hzk]

/-- Noise causality for `run`: `C.run m z k` depends only on `z 0, ..., z (k - 1)`. -/
theorem run_eq_of_eq_lt (C : DetBscFeedbackCode n W) (m : Fin n) {z₁ z₂ : ℕ → Bool} {k : ℕ}
    (hz : ∀ i < k, z₁ i = z₂ i) :
    C.run m z₁ k = C.run m z₂ k := by
  simp only [run, C.trace_eq_of_eq_lt m hz]

/-- Noise causality for `channelInput`: `X_k` depends only on `z 0, ..., z (k - 1)`. -/
theorem channelInput_eq_of_eq_lt (C : DetBscFeedbackCode n W) (m : Fin n) {z₁ z₂ : ℕ → Bool}
    {k : ℕ} (hz : ∀ i < k, z₁ i = z₂ i) :
    C.channelInput m z₁ k = C.channelInput m z₂ k := by
  simp only [channelInput, C.trace_eq_of_eq_lt m hz]

/-- Noise causality for `channelOutput`: `Y_k` depends only on `z 0, ..., z k`. -/
theorem channelOutput_eq_of_eq_le (C : DetBscFeedbackCode n W) (m : Fin n) {z₁ z₂ : ℕ → Bool}
    {k : ℕ} (hz : ∀ i ≤ k, z₁ i = z₂ i) :
    C.channelOutput m z₁ k = C.channelOutput m z₂ k := by
  simp only [channelOutput, C.run_eq_of_eq_lt m fun i hi ↦ hz i (Nat.lt_succ_iff.mp hi)]

/-- Noise causality for `stoppingTime`: `{stoppingTime m z ≤ k}` depends only on
`z 0, ..., z (k - 1)`. -/
theorem stoppingTime_le_congr_of_eq_lt (C : DetBscFeedbackCode n W) (m : Fin n)
    {z₁ z₂ : ℕ → Bool} {k : ℕ} (hz : ∀ i < k, z₁ i = z₂ i) :
    C.stoppingTime m z₁ ≤ (k : ℕ∞) ↔ C.stoppingTime m z₂ ≤ (k : ℕ∞) :=
  C.stoppingTime_le_congr_of_outputs_eq (congrArg Prod.fst (C.run_eq_of_eq_lt m hz))

/-- Noise causality for `estimate`: on `{stoppingTime m z₁ ≤ k}`, `estimate` depends only on
`z 0, ..., z (k - 1)`. -/
theorem estimate_congr_of_eq_lt [NeZero n] (C : DetBscFeedbackCode n W) (m : Fin n)
    {z₁ z₂ : ℕ → Bool} {k : ℕ} (hle : C.stoppingTime m z₁ ≤ (k : ℕ∞))
    (hz : ∀ i < k, z₁ i = z₂ i) :
    C.estimate m z₁ = C.estimate m z₂ :=
  C.estimate_congr_of_outputs_eq (congrArg Prod.fst (C.run_eq_of_eq_lt m hz)) hle

/-- `DetBscFeedbackCode.stoppingTime m` is a stopping time with respect to the strict-prefix
filtration `ProbabilityTheory.strictPrefixFiltration` on `ℕ → Bool`. -/
theorem isStoppingTime_stoppingTime (C : DetBscFeedbackCode n W) (m : Fin n) :
    IsStoppingTime
      (ProbabilityTheory.strictPrefixFiltration
        (fun k (z : ℕ → Bool) ↦ z k) measurable_pi_apply)
      (C.stoppingTime m) := by
  intro k
  rw [ProbabilityTheory.strictPrefixFiltration_eq_comap_prefix]
  let g : (Fin k → Bool) → ℕ → Bool := fun p i ↦ if hi : i < k then p ⟨i, hi⟩ else false
  refine ⟨{p : Fin k → Bool | C.stoppingTime m (g p) ≤ (k : ℕ∞)},
    MeasurableSet.of_discrete, ?_⟩
  ext z
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  refine C.stoppingTime_le_congr_of_eq_lt m fun i hi ↦ ?_
  dsimp only [g]; split_ifs; rfl

/-- Measurability of `DetBscFeedbackCode.stoppingTime m` on `ℕ → Bool`. -/
theorem measurable_stoppingTime (C : DetBscFeedbackCode n W) (m : Fin n) :
    Measurable (C.stoppingTime m) :=
  measurable_enat_of_measurableSet_le fun k ↦
    (ProbabilityTheory.strictPrefixFiltration
      (fun j (z : ℕ → Bool) ↦ z j) measurable_pi_apply).le k _
      (C.isStoppingTime_stoppingTime m k)

/-- Measurability of `DetBscFeedbackCode.run C m · k` output prefix on `ℕ → Bool`. -/
theorem measurable_run (C : DetBscFeedbackCode n W) (m : Fin n) (k : ℕ) :
    Measurable (fun z : ℕ → Bool ↦ (C.run m z k).1) := by
  let g : (Fin k → Bool) → ℕ → Bool := fun p i ↦ if hi : i < k then p ⟨i, hi⟩ else false
  have heq : (fun z : ℕ → Bool ↦ (C.run m z k).1) =
      (fun p : Fin k → Bool ↦ (C.run m (g p) k).1) ∘ (fun z (i : Fin k) ↦ z i) := by
    ext z i
    have hrun := C.run_eq_of_eq_lt m (k := k) (z₁ := z) (z₂ := g fun j : Fin k ↦ z j)
      fun j hj ↦ by dsimp only [g]; simp [hj]
    exact congrArg (fun x ↦ x.1 i) hrun
  rw [heq]
  exact (measurable_of_finite _).comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)

private lemma measurable_estimate_aux [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {scheme : Ω → DetBscFeedbackCode n W} (m : Fin n)
    (hτ : Measurable fun q : Ω × (ℕ → Bool) ↦ (scheme q.1).stoppingTime m q.2)
    (hdec : ∀ k, Measurable fun q : Ω × (ℕ → Bool) ↦
      (scheme q.1).decisionAt k ((scheme q.1).run m q.2 k).1) :
    Measurable fun q : Ω × (ℕ → Bool) ↦ (scheme q.1).estimate m q.2 := by
  intro s _
  have hest_top : ∀ q : Ω × (ℕ → Bool),
      (scheme q.1).stoppingTime m q.2 = ⊤ → (scheme q.1).estimate m q.2 = 0 := by
    intro q htop
    have hnone : (scheme q.1).decisionAt 0 ((scheme q.1).run m q.2 0).1 = none := by
      by_contra hne
      have hle := ((scheme q.1).stoppingTime_le_iff_decisionAt m q.2 0).mpr
        (Option.isSome_iff_ne_none.mpr hne)
      rw [htop] at hle
      exact (not_le_of_gt (ENat.natCast_lt_top 0)) hle
    have hnat : ((scheme q.1).stoppingTime m q.2).toNat = 0 := by rw [htop, ENat.toNat_top]
    rw [DetBscFeedbackCode.estimate,
      (scheme q.1).decisionAt_run_getD_congr m q.2 hnat, hnone, Option.getD_none]
  have heq : (fun q : Ω × (ℕ → Bool) ↦ (scheme q.1).estimate m q.2) ⁻¹' s =
      ({q | (scheme q.1).stoppingTime m q.2 = ⊤} ∩ {q | (0 : Fin n) ∈ s}) ∪
        ⋃ k : ℕ, ({q | (scheme q.1).stoppingTime m q.2 = (k : ℕ∞)} ∩
          (fun q : Ω × (ℕ → Bool) ↦
            ((scheme q.1).decisionAt k ((scheme q.1).run m q.2 k).1).getD 0) ⁻¹' s) := by
    ext q
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_iUnion]
    cases hval : (scheme q.1).stoppingTime m q.2 with
    | top => simp [hest_top q hval]
    | coe k =>
      have hle : (scheme q.1).stoppingTime m q.2 ≤ (k : ℕ∞) := by rw [hval]
      have hdec_eq := (scheme q.1).estimate_eq_of_stoppingTime_le m q.2 hle
      constructor
      · intro hz; refine Or.inr ⟨k, rfl, ?_⟩; simpa [hdec_eq] using hz
      · rintro (⟨h, _⟩ | ⟨k', hk', hz⟩)
        · exact absurd h (ENat.natCast_ne_top k)
        · obtain rfl : k = k' := ENat.natCast_inj.mp hk'; simpa [hdec_eq] using hz
  rw [heq]
  refine ((hτ (measurableSet_singleton ⊤)).inter (MeasurableSet.const _)).union
    (MeasurableSet.iUnion fun k ↦ (hτ (measurableSet_singleton (k : ℕ∞))).inter ?_)
  have hopt : Measurable (fun o : Option (Fin n) ↦ o.getD 0) :=
    Option.measurable_iff.mpr measurable_id
  exact (hopt.comp (hdec k)) MeasurableSet.of_discrete

/-- Measurability of `DetBscFeedbackCode.estimate m` on `ℕ → Bool`. -/
theorem measurable_estimate [NeZero n] (C : DetBscFeedbackCode n W) (m : Fin n) :
    Measurable (C.estimate m) := by
  let f : Unit × (ℕ → Bool) → Fin n := fun q ↦ C.estimate m q.2
  have hf : Measurable f := measurable_estimate_aux (scheme := fun _ : Unit ↦ C) m
    ((C.measurable_stoppingTime m).comp measurable_snd)
    fun k ↦ (measurable_of_finite fun y ↦ C.decisionAt k y).comp
      ((C.measurable_run m k).comp measurable_snd)
  exact hf.comp ((measurable_const (a := ())).prodMk measurable_id)

end DetBscFeedbackCode

/-- A randomized variable-length coding scheme over a $\mathrm{BSC}(p)$ channel with
noiseless feedback, mixing deterministic schemes over a probability space `(Ω₀, μ₀)`. -/
structure BscFeedbackCode (n : ℕ) where
  /-- Underlying probability space of shared randomness. -/
  Ω₀ : Type*
  /-- Measurable space structure on `Ω₀`. -/
  [mΩ₀ : MeasurableSpace Ω₀]
  /-- Probability measure on `Ω₀`. -/
  μ₀ : Measure Ω₀
  /-- Proof that `μ₀` is a probability measure. -/
  [hμ₀ : IsProbabilityMeasure μ₀]
  /-- Finite nonempty feedback alphabet. -/
  W : Type*
  /-- Finiteness of the feedback alphabet `W`. -/
  [fintypeW : Fintype W]
  /-- Nonemptiness of the feedback alphabet `W`. -/
  [nonemptyW : Nonempty W]
  /-- Measurable space structure on `W`. -/
  [mW : MeasurableSpace W]
  /-- Measurable-singleton property on `W`. -/
  [measurableSingletonW : MeasurableSingletonClass W]
  /-- Measurable family of deterministic feedback coding schemes indexed by `ω₀ : Ω₀`. -/
  scheme : Ω₀ → DetBscFeedbackCode n W
  /-- Measurability of the initial zero-transmission decision rule. -/
  measurable_initDecide : Measurable fun ω₀ ↦ (scheme ω₀).initDecide
  /-- Measurability of the initial feedback symbol. -/
  measurable_initFeedback : Measurable fun ω₀ ↦ (scheme ω₀).initFeedback
  /-- Measurability of the causal encoder for every fixed `(k, m, x, w)`. -/
  measurable_encode : ∀ (k : ℕ) (m : Fin n) (x : Fin k → Bool) (w : Fin (k + 1) → W),
    Measurable fun ω₀ ↦ (scheme ω₀).encode k m x w
  /-- Measurability of the receiver decision/feedback map for every fixed `(k, y, w)`. -/
  measurable_decideOrFeedback : ∀ (k : ℕ) (y : Fin (k + 1) → Bool) (w : Fin (k + 1) → W),
    Measurable fun ω₀ ↦ (scheme ω₀).decideOrFeedback k y w

namespace BscFeedbackCode

section Instances

variable {n : ℕ}

/-- `MeasurableSpace` instance on `C.Ω₀`. -/
instance instMeasurableSpaceOmega (C : BscFeedbackCode n) : MeasurableSpace C.Ω₀ := C.mΩ₀

/-- `IsProbabilityMeasure` instance on `C.μ₀`. -/
instance instIsProbabilityMeasureMu (C : BscFeedbackCode n) : IsProbabilityMeasure C.μ₀ := C.hμ₀

/-- `Fintype` instance on `C.W`. -/
instance instFintypeW (C : BscFeedbackCode n) : Fintype C.W := C.fintypeW

/-- `Nonempty` instance on `C.W`. -/
instance instNonemptyW (C : BscFeedbackCode n) : Nonempty C.W := C.nonemptyW

/-- `MeasurableSpace` instance on `C.W`. -/
instance instMeasurableSpaceW (C : BscFeedbackCode n) : MeasurableSpace C.W := C.mW

/-- `MeasurableSingletonClass` instance on `C.W`. -/
instance instMeasurableSingletonClassW (C : BscFeedbackCode n) : MeasurableSingletonClass C.W :=
  C.measurableSingletonW

end Instances

variable {n : ℕ}

/-- Joint probability measure over uniform message `Fin n`, code randomness `C.μ₀`, and
i.i.d. $\mathrm{BSC}(p)$ noise `bscNoiseMeasure p`. -/
noncomputable def jointMeasure [NeZero n] (C : BscFeedbackCode n) (p : unitInterval) :
    Measure (Fin n × C.Ω₀ × (ℕ → Bool)) :=
  (PMF.uniformFintype (Fin n)).toMeasure.prod (C.μ₀.prod (bscNoiseMeasure p))

/-- Definitional unfolding of `BscFeedbackCode.jointMeasure`. -/
lemma jointMeasure_def [NeZero n] (C : BscFeedbackCode n) (p : unitInterval) :
    C.jointMeasure p =
      (PMF.uniformFintype (Fin n)).toMeasure.prod (C.μ₀.prod (bscNoiseMeasure p)) := rfl

/-- `BscFeedbackCode.jointMeasure` is a probability measure. -/
instance instIsProbabilityMeasureJointMeasure [NeZero n] (C : BscFeedbackCode n)
    (p : unitInterval) : IsProbabilityMeasure (C.jointMeasure p) := by
  rw [jointMeasure_def]; infer_instance

/-- Stopping time on the joint probability space `Fin n × C.Ω₀ × (ℕ → Bool)`. -/
noncomputable def stoppingTime (C : BscFeedbackCode n)
    (x : Fin n × C.Ω₀ × (ℕ → Bool)) : ℕ∞ :=
  (C.scheme x.2.1).stoppingTime x.1 x.2.2

/-- Definitional unfolding of `BscFeedbackCode.stoppingTime`. -/
lemma stoppingTime_def (C : BscFeedbackCode n) (x : Fin n × C.Ω₀ × (ℕ → Bool)) :
    C.stoppingTime x = (C.scheme x.2.1).stoppingTime x.1 x.2.2 := rfl

/-- Decoded message estimate on the joint probability space `Fin n × C.Ω₀ × (ℕ → Bool)`. -/
noncomputable def estimate [NeZero n] (C : BscFeedbackCode n)
    (x : Fin n × C.Ω₀ × (ℕ → Bool)) : Fin n :=
  (C.scheme x.2.1).estimate x.1 x.2.2

/-- Definitional unfolding of `BscFeedbackCode.estimate`. -/
lemma estimate_def [NeZero n] (C : BscFeedbackCode n) (x : Fin n × C.Ω₀ × (ℕ → Bool)) :
    C.estimate x = (C.scheme x.2.1).estimate x.1 x.2.2 := rfl

/-- Average decoding error probability $\mathbb{P}(\hat{M} \neq M)$ under uniform message prior
and crossover probability `p`. -/
noncomputable def errorProb [NeZero n] (C : BscFeedbackCode n) (p : unitInterval) : ℝ :=
  (C.jointMeasure p).real {x | C.estimate x ≠ x.1}

/-- Definitional unfolding of `BscFeedbackCode.errorProb`. -/
lemma errorProb_def [NeZero n] (C : BscFeedbackCode n) (p : unitInterval) :
    C.errorProb p = (C.jointMeasure p).real {x | C.estimate x ≠ x.1} := rfl

/-- Predicate asserting that the expected transmission length under `C.jointMeasure p` is
finite (avoiding `ENNReal.toReal ⊤ = 0` truncation). -/
def IsFiniteExpectedLength [NeZero n] (C : BscFeedbackCode n) (p : unitInterval) : Prop :=
  ∫⁻ x, (C.stoppingTime x : ℝ≥0∞) ∂(C.jointMeasure p) ≠ ⊤

/-- Definitional unfolding of `BscFeedbackCode.IsFiniteExpectedLength`. -/
lemma isFiniteExpectedLength_def [NeZero n] (C : BscFeedbackCode n) (p : unitInterval) :
    C.IsFiniteExpectedLength p =
      (∫⁻ x, (C.stoppingTime x : ℝ≥0∞) ∂(C.jointMeasure p) ≠ ⊤) := rfl

/-- Expected transmission length (number of $\mathrm{BSC}(p)$ channel uses) under
`C.jointMeasure p`, meaningful when `C.IsFiniteExpectedLength p` holds. -/
noncomputable def expectedLength [NeZero n] (C : BscFeedbackCode n) (p : unitInterval) : ℝ :=
  (∫⁻ x, (C.stoppingTime x : ℝ≥0∞) ∂(C.jointMeasure p)).toReal

/-- Definitional unfolding of `BscFeedbackCode.expectedLength`. -/
lemma expectedLength_def [NeZero n] (C : BscFeedbackCode n) (p : unitInterval) :
    C.expectedLength p = (∫⁻ x, (C.stoppingTime x : ℝ≥0∞) ∂(C.jointMeasure p)).toReal := rfl

private lemma measurable_trace_pair (C : BscFeedbackCode n) (m : Fin n) (k : ℕ) :
    Measurable (fun q : C.Ω₀ × (ℕ → Bool) ↦ (C.scheme q.1).trace m q.2 k) := by
  induction k with
  | zero =>
    exact measurable_const.prodMk (measurable_const.prodMk
      (measurable_pi_iff.mpr fun _ ↦ C.measurable_initFeedback.comp measurable_fst))
  | succ k ih =>
    have hxPrev : Measurable fun q : C.Ω₀ × (ℕ → Bool) ↦ ((C.scheme q.1).trace m q.2 k).1 :=
      measurable_fst.comp ih
    have hyPrev : Measurable fun q : C.Ω₀ × (ℕ → Bool) ↦ ((C.scheme q.1).run m q.2 k).1 :=
      measurable_fst.comp (measurable_snd.comp ih)
    have hwPrev : Measurable fun q : C.Ω₀ × (ℕ → Bool) ↦ ((C.scheme q.1).run m q.2 k).2 :=
      measurable_snd.comp (measurable_snd.comp ih)
    have hxk : Measurable fun q : C.Ω₀ × (ℕ → Bool) ↦ (C.scheme q.1).channelInput m q.2 k :=
      measurable_comp_finite (hxPrev.prodMk hwPrev) fun d ↦
        (C.measurable_encode k m d.1 d.2).comp measurable_fst
    have hyk := measurable_xor hxk ((measurable_pi_apply k).comp measurable_snd)
    have hxNext := measurable_fin_snoc hxPrev hxk
    have hyNext := measurable_fin_snoc hyPrev hyk
    have hdec : Measurable fun q : C.Ω₀ × (ℕ → Bool) ↦
        (C.scheme q.1).decideOrFeedback k
          (Fin.snoc ((C.scheme q.1).run m q.2 k).1
            (xor ((C.scheme q.1).channelInput m q.2 k) (q.2 k)))
          ((C.scheme q.1).run m q.2 k).2 :=
      measurable_comp_finite (hyNext.prodMk hwPrev) fun d ↦
        (C.measurable_decideOrFeedback k d.1 d.2).comp measurable_fst
    have hsum_ms : MeasurableSingletonClass (Fin n ⊕ C.W) :=
      ⟨fun x ↦ measurableSet_sum_singleton x⟩
    have hwNext_elem : Measurable fun q : C.Ω₀ × (ℕ → Bool) ↦
        ((C.scheme q.1).decideOrFeedback k
          (Fin.snoc ((C.scheme q.1).run m q.2 k).1
            (xor ((C.scheme q.1).channelInput m q.2 k) (q.2 k)))
          ((C.scheme q.1).run m q.2 k).2).elim (fun _ ↦ (C.scheme q.1).initFeedback) id :=
      measurable_comp_finite hdec
        (F := fun a (q : C.Ω₀ × (ℕ → Bool)) ↦ a.elim (fun _ ↦ (C.scheme q.1).initFeedback) id)
        fun a ↦ by
          cases a with
          | inl _ => exact C.measurable_initFeedback.comp measurable_fst
          | inr _ => exact measurable_const
    exact hxNext.prodMk (hyNext.prodMk (measurable_fin_snoc hwPrev hwNext_elem))

/-- Measurability of the step transcript `(C.scheme q.1).run m q.2 k` on `C.Ω₀ × (ℕ → Bool)`. -/
theorem measurable_run_pair (C : BscFeedbackCode n) (m : Fin n) (k : ℕ) :
    Measurable (fun q : C.Ω₀ × (ℕ → Bool) ↦ (C.scheme q.1).run m q.2 k) :=
  (measurable_fst.comp (measurable_snd.comp (C.measurable_trace_pair m k))).prodMk
    (measurable_snd.comp (measurable_snd.comp (C.measurable_trace_pair m k)))

/-- Measurability of the cumulative decision status at step `k` on `C.Ω₀ × (ℕ → Bool)`. -/
theorem measurable_decisionAt_pair (C : BscFeedbackCode n) (m : Fin n) (k : ℕ) :
    Measurable (fun q : C.Ω₀ × (ℕ → Bool) ↦
      (C.scheme q.1).decisionAt k ((C.scheme q.1).run m q.2 k).1) := by
  induction k with
  | zero =>
    change Measurable fun q : C.Ω₀ × (ℕ → Bool) ↦ (C.scheme q.1).initDecide
    exact C.measurable_initDecide.comp measurable_fst
  | succ k ih =>
    have hrun := C.measurable_run_pair m (k + 1)
    have hrun_prev := C.measurable_run_pair m k
    have hdec : Measurable (fun q : C.Ω₀ × (ℕ → Bool) ↦
        (C.scheme q.1).decideOrFeedback k ((C.scheme q.1).run m q.2 (k + 1)).1
          ((C.scheme q.1).run m q.2 k).2) :=
      measurable_comp_finite
        ((measurable_fst.comp hrun).prodMk (measurable_snd.comp hrun_prev))
        fun d ↦ (C.measurable_decideOrFeedback k d.1 d.2).comp measurable_fst
    have hsum_ms : MeasurableSingletonClass (Fin n ⊕ C.W) :=
      ⟨fun x ↦ measurableSet_sum_singleton x⟩
    have hbranch : Measurable (fun q : C.Ω₀ × (ℕ → Bool) ↦
        ((C.scheme q.1).decideOrFeedback k ((C.scheme q.1).run m q.2 (k + 1)).1
          ((C.scheme q.1).run m q.2 k).2).elim some (fun _ ↦ none)) :=
      (Option.measurable_some.sumElim measurable_const).comp hdec
    have hopt_ms : MeasurableSingletonClass (Option (Fin n)) :=
      ⟨fun o ↦ by
        cases o with
        | none => exact Option.measurableSet_none
        | some a =>
          rw [← Set.image_singleton (f := some)]
          exact Option.measurableEmbedding_some.measurableSet_image.mpr
            (measurableSet_singleton a)⟩
    have hprev_eq : ∀ q : C.Ω₀ × (ℕ → Bool),
        (C.scheme q.1).decisionAt k (Fin.init ((C.scheme q.1).run m q.2 (k + 1)).1) =
          (C.scheme q.1).decisionAt k ((C.scheme q.1).run m q.2 k).1 := fun q ↦ by
      simp [DetBscFeedbackCode.run_succ, Fin.init_snoc]
    have hfb_eq : ∀ q : C.Ω₀ × (ℕ → Bool),
        (C.scheme q.1).feedbackFromOutputs k (Fin.init ((C.scheme q.1).run m q.2 (k + 1)).1) =
          ((C.scheme q.1).run m q.2 k).2 := fun q ↦ by
      simp only [DetBscFeedbackCode.run_succ, Fin.init_snoc,
        DetBscFeedbackCode.run_snd_eq_feedbackFromOutputs]
    simp only [DetBscFeedbackCode.decisionAt_succ, hprev_eq, hfb_eq]
    exact measurable_comp_finite ih
      (F := fun o (q : C.Ω₀ × (ℕ → Bool)) ↦
        o.elim ((C.scheme q.1).decideOrFeedback k ((C.scheme q.1).run m q.2 (k + 1)).1
          ((C.scheme q.1).run m q.2 k).2 |>.elim some (fun _ ↦ none)) some)
      fun o ↦ by
        cases o with
        | none => exact hbranch
        | some d => exact measurable_const

/-- Measurability of `(C.scheme q.1).stoppingTime m q.2` on `C.Ω₀ × (ℕ → Bool)`. -/
theorem measurable_stoppingTime_pair (C : BscFeedbackCode n) (m : Fin n) :
    Measurable (fun q : C.Ω₀ × (ℕ → Bool) ↦ (C.scheme q.1).stoppingTime m q.2) := by
  refine measurable_enat_of_measurableSet_le fun k ↦ ?_
  have heq : {q : C.Ω₀ × (ℕ → Bool) | (C.scheme q.1).stoppingTime m q.2 ≤ (k : ℕ∞)} =
      (fun q : C.Ω₀ × (ℕ → Bool) ↦
        ((C.scheme q.1).decisionAt k ((C.scheme q.1).run m q.2 k).1).isSome) ⁻¹' {true} := by
    ext q
    simp [DetBscFeedbackCode.stoppingTime_le_iff_decisionAt]
  rw [heq]
  have his : Measurable (Option.isSome : Option (Fin n) → Bool) :=
    Option.measurable_iff.mpr measurable_const
  exact (his.comp (C.measurable_decisionAt_pair m k)) (measurableSet_singleton true)

/-- Measurability of `(C.scheme q.1).estimate m q.2` on `C.Ω₀ × (ℕ → Bool)`. -/
theorem measurable_estimate_pair [NeZero n] (C : BscFeedbackCode n) (m : Fin n) :
    Measurable (fun q : C.Ω₀ × (ℕ → Bool) ↦ (C.scheme q.1).estimate m q.2) :=
  DetBscFeedbackCode.measurable_estimate_aux m (C.measurable_stoppingTime_pair m)
    (C.measurable_decisionAt_pair m)

/-- Measurability of `BscFeedbackCode.stoppingTime` on `Fin n × C.Ω₀ × (ℕ → Bool)`. -/
theorem measurable_stoppingTime (C : BscFeedbackCode n) :
    Measurable C.stoppingTime :=
  measurable_comp_finite measurable_fst fun m ↦
    (C.measurable_stoppingTime_pair m).comp measurable_snd

/-- Measurability of `BscFeedbackCode.estimate` on `Fin n × C.Ω₀ × (ℕ → Bool)`. -/
theorem measurable_estimate [NeZero n] (C : BscFeedbackCode n) :
    Measurable C.estimate :=
  measurable_comp_finite measurable_fst fun m ↦
    (C.measurable_estimate_pair m).comp measurable_snd

/-- Measurability of the decoding error event `{x | C.estimate x ≠ x.1}`. -/
theorem measurableSet_error [NeZero n] (C : BscFeedbackCode n) :
    MeasurableSet {x : Fin n × C.Ω₀ × (ℕ → Bool) | C.estimate x ≠ x.1} :=
  (measurableSet_eq_fun C.measurable_estimate measurable_fst).compl

/-- `0 ≤ C.errorProb p`. -/
theorem errorProb_nonneg [NeZero n] (C : BscFeedbackCode n) (p : unitInterval) :
    0 ≤ C.errorProb p :=
  measureReal_nonneg

/-- `C.errorProb p ≤ 1`. -/
theorem errorProb_le_one [NeZero n] (C : BscFeedbackCode n) (p : unitInterval) :
    C.errorProb p ≤ 1 :=
  measureReal_le_one

/-- `0 ≤ C.expectedLength p`. -/
theorem expectedLength_nonneg [NeZero n] (C : BscFeedbackCode n) (p : unitInterval) :
    0 ≤ C.expectedLength p :=
  ENNReal.toReal_nonneg

/-- If `C.IsFiniteExpectedLength p`, then `C.stoppingTime x < ⊤` almost everywhere under
`C.jointMeasure p`. -/
theorem ae_stoppingTime_lt_top [NeZero n] (C : BscFeedbackCode n) (p : unitInterval)
    (hfin : C.IsFiniteExpectedLength p) :
    ∀ᵐ x ∂(C.jointMeasure p), C.stoppingTime x < ⊤ := by
  have hae : ∀ᵐ x ∂(C.jointMeasure p), (C.stoppingTime x : ℝ≥0∞) < ⊤ :=
    ae_lt_top ((measurable_of_countable _).comp C.measurable_stoppingTime) hfin
  filter_upwards [hae] with x hx
  by_contra hnot
  have htop : C.stoppingTime x = ⊤ := top_le_iff.mp (not_lt.mp hnot)
  rw [htop, ENat.toENNReal_top] at hx
  exact lt_irrefl _ hx

/-- If `C.IsFiniteExpectedLength p`, then `fun x ↦ ((C.stoppingTime x).toNat : ℝ)` is
integrable and its Bochner integral equals `C.expectedLength p`. -/
theorem integrable_and_integral_stoppingTime_eq_expectedLength [NeZero n]
    (C : BscFeedbackCode n) (p : unitInterval) (hfin : C.IsFiniteExpectedLength p) :
    Integrable (fun x ↦ ((C.stoppingTime x).toNat : ℝ)) (C.jointMeasure p) ∧
      ∫ x, ((C.stoppingTime x).toNat : ℝ) ∂(C.jointMeasure p) = C.expectedLength p := by
  have hae_lt := C.ae_stoppingTime_lt_top p hfin
  have hmeas_enn : Measurable (fun x ↦ (C.stoppingTime x : ℝ≥0∞)) :=
    (measurable_of_countable _).comp C.measurable_stoppingTime
  have hae_eq : (fun x ↦ ((C.stoppingTime x).toNat : ℝ)) =ᵐ[C.jointMeasure p]
      fun x ↦ (C.stoppingTime x : ℝ≥0∞).toReal := by
    filter_upwards [hae_lt] with x hx
    lift C.stoppingTime x to ℕ using lt_top_iff_ne_top.mp hx with k hk
    simp [ENat.toNat_natCast, ENat.toENNReal_coe]
  have hae_fin : ∀ᵐ x ∂(C.jointMeasure p), (C.stoppingTime x : ℝ≥0∞) < ⊤ := by
    filter_upwards [hae_lt] with x hx
    lift C.stoppingTime x to ℕ using lt_top_iff_ne_top.mp hx with k hk
    simp [ENat.toENNReal_coe]
  refine ⟨(integrable_toReal_of_lintegral_ne_top hmeas_enn.aemeasurable hfin).congr hae_eq.symm,
    ?_⟩
  rw [integral_congr_ae hae_eq, integral_toReal hmeas_enn.aemeasurable hae_fin, expectedLength]

end BscFeedbackCode

end BscFeedbackCodes

/-! ### Nontrivial Concrete BSC(p) Feedback Code Witness -/

section Witnesses

/-- Deterministic 1-bit uncoded transmission scheme over $\mathrm{BSC}(p)$ for `Fin 2`:
transmits `decide (m.val = 1)` at step `0` and immediately decodes the received bit. -/
def uncodedDetBscFeedbackTwo : DetBscFeedbackCode 2 Bool where
  initFeedback := false
  initDecide := none
  encode _ m _ _ := decide (m.val = 1)
  decideOrFeedback _ y _ := Sum.inl (if y 0 then 1 else 0)

/-- Randomized (point-mass seed) 1-bit uncoded transmission scheme over $\mathrm{BSC}(p)$ on
`Fin 2`. -/
noncomputable def uncodedBscFeedbackTwo : BscFeedbackCode 2 where
  Ω₀ := Unit
  μ₀ := Measure.dirac ()
  W := Bool
  scheme := fun _ ↦ uncodedDetBscFeedbackTwo
  measurable_initDecide := measurable_const
  measurable_initFeedback := measurable_const
  measurable_encode := fun _ _ _ _ ↦ measurable_const
  measurable_decideOrFeedback := fun _ _ _ ↦ measurable_const

/-- `uncodedDetBscFeedbackTwo` always stops after `1` channel use. -/
@[simp]
theorem uncodedDetBscFeedbackTwo_stoppingTime (m : Fin 2) (z : ℕ → Bool) :
    uncodedDetBscFeedbackTwo.stoppingTime m z = 1 := by
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, DetBscFeedbackCode.stoppingTime_eq_iff]
  refine ⟨?_, fun j hj ↦ ?_⟩
  · simp [DetBscFeedbackCode.decisionAt, uncodedDetBscFeedbackTwo]
  · obtain rfl : j = 0 := Nat.lt_one_iff.mp hj; rfl

/-- Exact decoded estimate of `uncodedDetBscFeedbackTwo`. -/
theorem uncodedDetBscFeedbackTwo_estimate (m : Fin 2) (z : ℕ → Bool) :
    uncodedDetBscFeedbackTwo.estimate m z =
      if xor (decide (m.val = 1)) (z 0) then 1 else 0 := by
  have hst : (uncodedDetBscFeedbackTwo.stoppingTime m z).toNat = 1 := by simp
  rw [DetBscFeedbackCode.estimate, hst]
  simp [DetBscFeedbackCode.decisionAt, DetBscFeedbackCode.channelInput,
    uncodedDetBscFeedbackTwo]

/-- `uncodedBscFeedbackTwo` has nontrivial message type `Fin 2` and error probability `p`. -/
theorem uncodedBscFeedbackTwo_errorProb (p : unitInterval) :
    Nontrivial (Fin 2) ∧ uncodedBscFeedbackTwo.errorProb p = (p : ℝ) := by
  refine ⟨inferInstance, ?_⟩
  have hiff : ∀ (m : Fin 2) (b : Bool),
      ((if xor (decide (m.val = 1)) b then (1 : Fin 2) else 0) ≠ m) ↔ b = true := by
    intro m b; fin_cases m <;> cases b <;> simp
  have hset :
      {x : Fin 2 × uncodedBscFeedbackTwo.Ω₀ × (ℕ → Bool) |
          uncodedBscFeedbackTwo.estimate x ≠ x.1} =
        Set.univ ×ˢ (Set.univ ×ˢ {z : ℕ → Bool | z 0 = true}) := by
    ext ⟨m, ω₀, z⟩
    rw [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_prod, Set.mem_ofPred_eq]
    simp only [BscFeedbackCode.estimate, uncodedBscFeedbackTwo, uncodedDetBscFeedbackTwo_estimate,
      hiff m (z 0)]
    exact ⟨fun h ↦ ⟨Set.mem_univ m, Set.mem_univ ω₀, h⟩, fun h ↦ h.2.2⟩
  rw [BscFeedbackCode.errorProb, hset, BscFeedbackCode.jointMeasure, measureReal_def,
    Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul, one_mul,
    ← measureReal_def, bscNoiseMeasure_eval_real_singleton_true]

/-- `uncodedBscFeedbackTwo` has finite expected length equal to `1`. -/
theorem uncodedBscFeedbackTwo_expectedLength (p : unitInterval) :
    uncodedBscFeedbackTwo.IsFiniteExpectedLength p ∧
      uncodedBscFeedbackTwo.expectedLength p = 1 := by
  have hconst : ∀ x : Fin 2 × uncodedBscFeedbackTwo.Ω₀ × (ℕ → Bool),
      (uncodedBscFeedbackTwo.stoppingTime x : ℝ≥0∞) = 1 := fun x ↦ by
    simp [BscFeedbackCode.stoppingTime, uncodedBscFeedbackTwo]
  have hlint : ∫⁻ x, (uncodedBscFeedbackTwo.stoppingTime x : ℝ≥0∞)
      ∂(uncodedBscFeedbackTwo.jointMeasure p) = 1 := by
    rw [lintegral_congr hconst, lintegral_one, measure_univ]
  exact ⟨by rw [BscFeedbackCode.IsFiniteExpectedLength, hlint]; exact ENNReal.one_ne_top,
    by rw [BscFeedbackCode.expectedLength, hlint, ENNReal.toReal_one]⟩

end Witnesses

end InformationTheory
