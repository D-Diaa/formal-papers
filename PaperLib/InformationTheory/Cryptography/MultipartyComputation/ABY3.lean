module

public import Cslib.Probability.PMF
public import CslibFrontier.Crypto.Protocols.MPC.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Probability.Uniform
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# ABY3: 3-Party RSS, Fixed-Point Truncation, Dot-Product, and A↔B↔Y Conversions

Formalizes Mohassel and Rindal (CCS 2018, *ABY3: A Mixed Protocol Framework for Machine Learning*)
purely over `Mathlib`, `Cslib`, and `CslibFrontier`:
1. 3PC 1-private RSS (`RSS3`), 1-round multiplication (`aby3Mul`), and length-`m` dot-product
   (`aby3DotProd`, 1 ring element/party online independent of `m`, `PerfectSemiHonestPrivateLe 1`).
2. Fixed-point truncation (`aby3Trunc1`, `aby3Trunc2`): `≤ 1`-bit error under no wrap-around and
   exact wrap-around probability `|x| / 2^k` for `2 ≤ k`, `d < k - 1`, `|x| < 2^(k-1)`.
3. Domain conversions `B2A`, `A2B` (`aby3RippleAdd`), zero-comm `Y2B`, and 3-party OT `B2Y` with
   correctness, 1-party simulation privacy, `A ↔ B ↔ Y` round-trips, and `k = 8, d = 2, x = -20`
   non-vacuity witness.

## References
* P. Mohassel and P. Rindal, *ABY3: A Mixed Protocol Framework for Machine Learning*, CCS '18,
  pp. 35–52, doi:10.1145/3243734.3243760.
* T. Araki, J. Furukawa, Y. Lindell, A. Nof, and K. Ohara, *High-Throughput Semi-Honest Secure
  Three-Party Computation with an Honest Majority*, CCS '16, pp. 805–817,
  doi:10.1145/2976749.2978331.
* P. Mohassel and Y. Zhang, *SecureML: A System for Scalable Privacy-Preserving Machine Learning*,
  IEEE S&P '17, pp. 19–38, doi:10.1109/SP.2017.12.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.MultipartyComputation

open Cslib Cslib.Crypto.Protocols.MPC Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

/-! ## Section 1: 3PC 1-Private Replicated Secret Sharing (`RSS3`) -/
/-- A 3-party replicated secret sharing over `R`: three additive shares `x 0, x 1, x 2`. -/
abbrev RSS3 (R : Type*) := Fin 3 → R
/-- The reconstructed secret `x 0 + x 1 + x 2` of a 3-party replicated sharing. -/
@[expose] def rss3Secret {R : Type*} [Add R] (x : RSS3 R) : R := x 0 + x 1 + x 2
/-- Party `i`'s replicated share view `(x i, x (i + 1))` (indices modulo `3`). -/
@[expose] def rss3PartyView {R : Type*} (i : Fin 3) (x : RSS3 R) : R × R := (x i, x (i + 1))
/-- Deterministic 2-of-3 reconstruction from party `i` and party `j`'s views (`i ≠ j`). -/
@[expose] def rss3ReconstructTwo {R : Type*} [Add R] (i j : Fin 3) (vi vj : R × R) : R :=
  if j = i + 1 then vi.1 + vi.2 + vj.2 else vi.1 + vi.2 + vj.1

/-- Any two distinct parties deterministically reconstruct `rss3Secret x` from their views. -/
theorem rss3_reconstruct_twoOfThree {R : Type*} [AddCommMonoid R] (x : RSS3 R)
    {i j : Fin 3} (hij : i ≠ j) :
    rss3ReconstructTwo i j (rss3PartyView i x) (rss3PartyView j x) = rss3Secret x := by
  fin_cases i <;> fin_cases j <;> simp_all [rss3ReconstructTwo, rss3PartyView, rss3Secret]
  all_goals abel

/-- Complete a secret `s` and two shares `(r₀, r₁)` into an `RSS3 R` sharing summing to `s`. -/
@[expose] def rss3ShareOfPair {R : Type*} [AddCommGroup R] (s : R) (p : R × R) : RSS3 R :=
  fun i => match i with | 0 => p.1 | 1 => p.2 | 2 => s - p.1 - p.2
@[simp] theorem rss3Secret_rss3ShareOfPair {R : Type*} [AddCommGroup R] (s : R) (p : R × R) :
    rss3Secret (rss3ShareOfPair s p) = s := by simp [rss3Secret, rss3ShareOfPair]
/-- Complete party `i`'s view `v = (x i, x (i + 1))` and secret `s` into `RSS3 R`. -/
@[expose] def rss3OfView {R : Type*} [AddCommGroup R] (i : Fin 3) (s : R) (v : R × R) : RSS3 R :=
  match i with
  | 0 => fun j => match j with | 0 => v.1 | 1 => v.2 | 2 => s - v.1 - v.2
  | 1 => fun j => match j with | 0 => s - v.1 - v.2 | 1 => v.1 | 2 => v.2
  | 2 => fun j => match j with | 0 => v.2 | 1 => s - v.1 - v.2 | 2 => v.1
/-- Uniform 3-party replicated sharing distribution of `s : R` as a `PMF`. -/
@[expose] noncomputable def rss3Deal {R : Type*} [AddCommGroup R] [Fintype R] (s : R) :
    PMF (RSS3 R) := (PMF.uniformOfFintype (R × R)).map (rss3ShareOfPair s)
/-- `ProbComp` sampler for a uniform 3-party replicated sharing of `s : R`. -/
@[expose] noncomputable def rss3Sample {R : Type} [AddCommGroup R] [Fintype R] (s : R) :
    ProbComp (RSS3 R) := rss3ShareOfPair s <$> ProbComp.uniform (R × R)
/-- Every sharing in `rss3Deal` reconstructs to `s`; party `i`'s view is uniform on `R × R`. -/
private def rss3ViewEquiv {R : Type*} [AddCommGroup R] (i : Fin 3) (s : R) : (R × R) ≃ (R × R) where
  toFun p := rss3PartyView i (rss3ShareOfPair s p)
  invFun v := rss3PartyView 0 (rss3OfView i s v)
  left_inv p := by
    fin_cases i <;> refine Prod.ext ?_ ?_ <;> simp [rss3PartyView, rss3ShareOfPair, rss3OfView]
    abel
  right_inv v := by
    fin_cases i <;> refine Prod.ext ?_ ?_ <;> simp [rss3PartyView, rss3ShareOfPair, rss3OfView]
    abel
/-- **1-Privacy of 3PC RSS**: party `i`'s view under `rss3Deal s` is uniform on `R × R`. -/
theorem rss3_one_private {R : Type*} [AddCommGroup R] [Fintype R] (i : Fin 3) (s : R) :
    (rss3Deal s).map (rss3PartyView i) = PMF.uniformOfFintype (R × R) := by
  rw [rss3Deal, PMF.map_comp]; exact PMF.uniformOfFintype_map_equiv (rss3ViewEquiv i s)
/-- Ideal randomized 3-party functionality outputting fresh uniform `RSS3 R` party views. -/
@[expose] noncomputable def rss3ViewFunctionality {R : Type} [AddCommGroup R] [Fintype R]
    {In : Fin 3 → Type} (target : ((j : Fin 3) → In j) → R) :
    Functionality 3 In (fun _ => R × R) :=
  fun x => (fun z i => rss3PartyView i z) <$> rss3Sample (target x)
private theorem rss3ViewFunctionality_eq {R : Type} [AddCommGroup R] [Fintype R]
    {In : Fin 3 → Type} (target : ((j : Fin 3) → In j) → R) :
    rss3ViewFunctionality target = fun x =>
      (fun p j => rss3PartyView j (rss3ShareOfPair (target x) p)) <$> ProbComp.uniform (R × R) := by
  funext x; simp [rss3ViewFunctionality, rss3Sample, Functor.map_map]
/-- Deterministic received-transcript execution of `steps` when `spec = noOracleSpec`. -/
@[expose] def stepsExecDet {m : ℕ} {State Out : Fin m → Type} {sc : Schedule m noOracleSpec}
    (steps : Steps State Out sc) (st : (i : Fin m) → State i) : (i : Fin m) → sc.Received i :=
  match steps with
  | .done _ => fun _ => ()
  | .message (sender := s) send next =>
    let r := Round.deliverMessage (spec := noOracleSpec) (send (st s))
    fun i => (r i, stepsExecDet next (fun j => (st j, r j)) i)
  | .oracle (op := op) .. => Empty.elim op
theorem stepsEvalWith_noOracle_eq_pure {m : ℕ} {State Out : Fin m → Type}
    {sc : Schedule m noOracleSpec} (steps : Steps State Out sc) (st : (i : Fin m) → State i) :
    steps.evalWith noOracleWorld st = PMF.pure (stepsExecDet steps st) := match steps with
  | .done _ => rfl
  | .message _ next => by simp [stepsExecDet, stepsEvalWith_noOracle_eq_pure next]
  | .oracle (op := op) .. => Empty.elim op

/-- Deterministic party views of a `noOracleSpec` protocol given inputs `x` and coins `r`. -/
@[expose] def protocolViewDet {m : ℕ} {sc : Schedule m noOracleSpec} {In Coins Out : Fin m → Type}
    (proto : Protocol m noOracleSpec sc In Coins Out) (x : (i : Fin m) → In i)
    (r : (i : Fin m) → Coins i) (i : Fin m) : PartyView In Coins sc i :=
  ⟨x i, r i, stepsExecDet proto.steps (fun j => (x j, r j)) i⟩
/-- Deterministic party outputs of a `noOracleSpec` protocol given inputs `x` and coins `r`. -/
@[expose] def protocolOutDet {m : ℕ} {sc : Schedule m noOracleSpec} {In Coins Out : Fin m → Type}
    (proto : Protocol m noOracleSpec sc In Coins Out) (x : (i : Fin m) → In i)
    (r : (i : Fin m) → Coins i) (i : Fin m) : Out i :=
  proto.outputOfView i (protocolViewDet proto x r i)
/-- Cast a single-party view onto a singleton coalition `I = {i}`. -/
@[expose] def mkSingletonView {sc : Schedule 3 noOracleSpec} {In Coins : Fin 3 → Type}
    {I : Finset (Fin 3)} {i : Fin 3} (hI : I = {i}) (v : PartyView In Coins sc i) :
    (k : I) → PartyView In Coins sc k.1 :=
  fun k => cast (congrArg (PartyView In Coins sc) (Finset.mem_singleton.mp (hI ▸ k.2)).symm) v
/-- Generic 1-party coalition simulator for 3-party `noOracleSpec` protocols. -/
@[expose] noncomputable def aby3SingleSim {sc : Schedule 3 noOracleSpec}
    {In Coins Out : Fin 3 → Type} (SimC : Fin 3 → Type)
    [∀ i, Fintype (SimC i)] [∀ i, Nonempty (SimC i)]
    (simView : (i : Fin 3) → In i → Out i → SimC i → PartyView In Coins sc i)
    (I : Finset (Fin 3)) : CoalitionSimulator sc In Coins Out I := fun xI yI =>
  if hI : I.card = 1 then
    let i := (Finset.card_eq_one.mp hI).choose
    have hi : I = {i} := (Finset.card_eq_one.mp hI).choose_spec
    (fun s => mkSingletonView hi (simView i (xI ⟨i, hi ▸ Finset.mem_singleton_self i⟩)
      (yI ⟨i, hi ▸ Finset.mem_singleton_self i⟩) s)) <$> ProbComp.uniform (SimC i)
  else pure fun k => simView k.1 (xI k) (yI k) (Classical.arbitrary (SimC k.1))
private theorem uniformOfFintype_prod_map_fst {α β : Type*}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] :
    (PMF.uniformOfFintype (α × β)).map Prod.fst = PMF.uniformOfFintype α := by
  rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
  have hc : ∀ a : α, (PMF.uniformOfFintype β).map (fun _ => a) = PMF.pure a := fun a => by
    ext x; by_cases h : x = a
    · subst h; simp only [PMF.map_apply, PMF.pure_apply, ↓reduceIte, PMF.tsum_coe]
    · simp only [PMF.map_apply, PMF.pure_apply, h, ↓reduceIte, tsum_zero]
  simp only [PMF.map_comp, Function.comp_def, hc, PMF.bind_pure]
/-- Pointwise 1-privacy lemma at input `x` for 3-party `noOracleSpec` protocols with uniform coins:
an explicit coin-space bijection `((j : Fin 3) → Coins j) ≃ IdealR × SimC i` certifies exact
equality of ideal and real joint distributions for every coalition `I` with `I.card ≤ 1`. -/
theorem idealJoint_eq_realJoint_of_equiv {sc : Schedule 3 noOracleSpec}
    {In Coins Out : Fin 3 → Type} [∀ j, Fintype (Coins j)] [∀ j, Nonempty (Coins j)]
    (proto : Protocol 3 noOracleSpec sc In Coins Out)
    (hCoins : ∀ j, proto.sampleCoins j = ProbComp.uniform (Coins j))
    {IdealR : Type} [Fintype IdealR] [Nonempty IdealR]
    (idealOut : ((j : Fin 3) → In j) → IdealR → ((j : Fin 3) → Out j))
    (SimC : Fin 3 → Type) [∀ i, Fintype (SimC i)] [∀ i, Nonempty (SimC i)]
    (simView : (i : Fin 3) → In i → Out i → SimC i → PartyView In Coins sc i)
    {x : (j : Fin 3) → In j}
    (hEquiv : ∀ i : Fin 3, ∃ e : ((j : Fin 3) → Coins j) ≃ IdealR × SimC i, ∀ r,
        protocolOutDet proto x r = idealOut x (e r).1 ∧
        protocolViewDet proto x r i = simView i (x i) (idealOut x (e r).1 i) (e r).2)
    (I : Finset (Fin 3)) (hI : I.card ≤ 1) :
    ProbComp.eval (idealJoint (fun y => idealOut y <$> ProbComp.uniform IdealR)
      I (aby3SingleSim SimC simView I) x) = proto.realJoint noOracleWorld I x := by
  have hreal : proto.realJoint noOracleWorld I x =
      (PMF.uniformOfFintype ((j : Fin 3) → Coins j)).map fun r =>
        (I.restrict (protocolViewDet proto x r), protocolOutDet proto x r) := by
    rw [Protocol.realJoint, Protocol.evalWith_eq,
      show proto.sampleCoins = fun j => ProbComp.uniform (Coins j) from funext hCoins,
      ProbComp.eval_pi_uniform]
    simp only [stepsEvalWith_noOracle_eq_pure, PMF.pure_map, PMF.map_bind]; rfl
  rw [hreal, eval_idealJoint]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hI with h0 | h1
  · obtain rfl : I = ∅ := Finset.card_eq_zero.mp h0; obtain ⟨e, he⟩ := hEquiv 0
    have hsim : ∀ y, aby3SingleSim SimC simView ∅ ((∅ : Finset (Fin 3)).restrict x)
        ((∅ : Finset (Fin 3)).restrict y) =
        pure (fun k : (∅ : Finset (Fin 3)) => (Finset.notMem_empty _ k.2).elim) := fun _ => by
      simp only [aby3SingleSim, Finset.card_empty, zero_ne_one, ↓reduceDIte]
      congr 1; funext k; exact (Finset.notMem_empty _ k.2).elim
    simp only [hsim, ProbComp.eval_map, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.pure_map, PMF.bind_map]
    change (PMF.uniformOfFintype IdealR).map (fun ir =>
      (fun k : (∅ : Finset (Fin 3)) => (Finset.notMem_empty _ k.2).elim, idealOut x ir)) = _
    rw [← uniformOfFintype_prod_map_fst (β := SimC 0), ← PMF.uniformOfFintype_map_equiv e,
      PMF.map_comp, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun r =>
      Prod.ext (funext fun k => (Finset.notMem_empty _ k.2).elim) (he r).1.symm)
  · set i := (Finset.card_eq_one.mp h1).choose
    have hi : I = {i} := (Finset.card_eq_one.mp h1).choose_spec; obtain ⟨e, he⟩ := hEquiv i
    rw [show (ProbComp.eval (idealOut x <$> ProbComp.uniform IdealR)).bind
        (fun y => (ProbComp.eval (aby3SingleSim SimC simView I (I.restrict x) (I.restrict y))).map
          (·, y)) = (PMF.uniformOfFintype (IdealR × SimC i)).map fun p =>
          (mkSingletonView hi (simView i (x i) (idealOut x p.1 i) p.2), idealOut x p.1) by
      rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
      simp only [aby3SingleSim, h1, ↓reduceDIte, ProbComp.eval_map, ProbComp.eval_uniform,
        PMF.bind_map, PMF.map_comp, Function.comp_def, Finset.restrict]; rfl,
      ← PMF.uniformOfFintype_map_equiv e, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun r =>
      Prod.ext (funext fun ⟨k, hk⟩ => ?_) (he r).1.symm)
    obtain rfl : k = i := Finset.mem_singleton.mp (hi ▸ hk); exact (he r).2.symm

/-! ## Section 2: 1-Round Resharing, ABY3 Multiplication, and Dot-Product -/
/-- Online 1-round resharing schedule: each party `j` sends **1 single ring element** to `j + 2`. -/
@[expose] def aby3Reshare1RoundSchedule (R : Type) : Schedule 3 noOracleSpec :=
  [.message 0 2 R, .message 1 0 R, .message 2 1 R]
theorem aby3Reshare1RoundSchedule_length (R : Type) :
    (aby3Reshare1RoundSchedule R).length = 3 := rfl
/-- Self-contained `noOracleSpec` resharing schedule (zero-share coins + 1-element resharing). -/
@[expose] def aby3ReshareSchedule (R : Type) : Schedule 3 noOracleSpec :=
  [.message 0 2 R, .message 1 0 R, .message 2 1 R, .message 0 2 R, .message 1 0 R, .message 2 1 R]
/-- Self-contained `noOracleSpec` 3-party resharing protocol from local shares `loc`. -/
@[expose] noncomputable def aby3ReshareProtocol {R : Type} [AddCommGroup R] [Fintype R]
    {In : Fin 3 → Type} (loc : (i : Fin 3) → In i → R) :
    Protocol 3 noOracleSpec (aby3ReshareSchedule R) In (fun _ => R) (fun _ => R × R) where
  sampleCoins _ := ProbComp.uniform R
  steps := .message (sender := 0) (receiver := 2) (fun (_, c) => c) <|
    .message (sender := 1) (receiver := 0) (fun ((_, c), _) => c) <|
    .message (sender := 2) (receiver := 1) (fun (((_, c), _), _) => c) <|
    .message (sender := 0) (receiver := 2) (fun ((((x, c), _), r1), _) => loc 0 x + c - r1 rfl) <|
    .message (sender := 1) (receiver := 0)
      (fun (((((x, c), _), _), r2), _) => loc 1 x + c - r2 rfl) <|
    .message (sender := 2) (receiver := 1)
      (fun ((((((x, c), r0), _), _), _), _) => loc 2 x + c - r0 rfl) <|
    .done fun i st => match i, st with
      | 0, (((((((x, c), _), r1), _), _), z1), _) => (loc 0 x + c - r1 rfl, z1 rfl)
      | 1, (((((((x, c), _), _), r2), _), _), z2) => (loc 1 x + c - r2 rfl, z2 rfl)
      | 2, (((((((x, c), r0), _), _), z0), _), _) => (loc 2 x + c - r0 rfl, z0 rfl)
/-- Received transcript of `aby3ReshareSchedule` for party `i` receiving `(cnext, znext)`. -/
@[expose] def aby3ReshareRecv {R : Type} (i : Fin 3) (cnext znext : R) :
    (aby3ReshareSchedule R).Received i := match i with
  | 0 => ((fun h => nomatch h), (fun _ => cnext), (fun h => nomatch h),
      (fun h => nomatch h), (fun _ => znext), (fun h => nomatch h), ())
  | 1 => ((fun h => nomatch h), (fun h => nomatch h), (fun _ => cnext),
      (fun h => nomatch h), (fun h => nomatch h), (fun _ => znext), ())
  | 2 => ((fun _ => cnext), (fun h => nomatch h), (fun h => nomatch h),
      (fun _ => znext), (fun h => nomatch h), (fun h => nomatch h), ())
private theorem aby3ReshareRecv_ext {R : Type} (i : Fin 3)
    {r₁ r₂ : (aby3ReshareSchedule R).Received i}
    (h1 : match i, r₁, r₂ with
      | 0, (_, a, _), (_, b, _) => a rfl = b rfl | 1, (_, _, a, _), (_, _, b, _) => a rfl = b rfl
      | 2, (a, _), (b, _) => a rfl = b rfl)
    (h2 : match i, r₁, r₂ with
      | 0, (_, _, _, _, a, _), (_, _, _, _, b, _) => a rfl = b rfl
      | 1, (_, _, _, _, _, a, _), (_, _, _, _, _, b, _) => a rfl = b rfl
      | 2, (_, _, _, a, _), (_, _, _, b, _) => a rfl = b rfl) : r₁ = r₂ := by
  fin_cases i <;> (rcases r₁ with ⟨_, _, _, _, _, _, ⟨⟩⟩; rcases r₂ with ⟨_, _, _, _, _, _, ⟨⟩⟩)
  · exact Prod.ext (Round.received_message_ext fun h => nomatch h) <|
      Prod.ext (Round.received_message_ext fun _ => h1) <|
      Prod.ext (Round.received_message_ext fun h => nomatch h) <|
      Prod.ext (Round.received_message_ext fun h => nomatch h) <|
      Prod.ext (Round.received_message_ext fun _ => h2) <|
      Prod.ext (Round.received_message_ext fun h => nomatch h) rfl
  · exact Prod.ext (Round.received_message_ext fun h => nomatch h) <|
      Prod.ext (Round.received_message_ext fun h => nomatch h) <|
      Prod.ext (Round.received_message_ext fun _ => h1) <|
      Prod.ext (Round.received_message_ext fun h => nomatch h) <|
      Prod.ext (Round.received_message_ext fun h => nomatch h) <|
      Prod.ext (Round.received_message_ext fun _ => h2) rfl
  · exact Prod.ext (Round.received_message_ext fun _ => h1) <|
      Prod.ext (Round.received_message_ext fun h => nomatch h) <|
      Prod.ext (Round.received_message_ext fun h => nomatch h) <|
      Prod.ext (Round.received_message_ext fun _ => h2) <|
      Prod.ext (Round.received_message_ext fun h => nomatch h) <|
      Prod.ext (Round.received_message_ext fun h => nomatch h) rfl
/-- The 1-party simulator view function for `aby3ReshareProtocol`. -/
@[expose] def aby3ReshareSimView {R : Type} [AddCommGroup R] {In : Fin 3 → Type}
    (loc : (i : Fin 3) → In i → R) (i : Fin 3) (xi : In i) (yi : R × R) (ci : R) :
    PartyView In (fun _ => R) (aby3ReshareSchedule R) i :=
  ⟨xi, ci, aby3ReshareRecv i (loc i xi + ci - yi.1) yi.2⟩
private def aby3ReshareEquiv {R : Type} [AddCommGroup R] (loc : Fin 3 → R) (i : Fin 3) :
    (Fin 3 → R) ≃ (R × R) × R where
  toFun c := ((loc 0 + c 0 - c 1, loc 1 + c 1 - c 2), c i)
  invFun p := let z := rss3ShareOfPair (loc 0 + loc 1 + loc 2) p.1; match i with
    | 0 => fun j => match j with
        | 0 => p.2 | 1 => loc 0 + p.2 - z 0 | 2 => loc 1 + (loc 0 + p.2 - z 0) - z 1
    | 1 => fun j => match j with
        | 0 => loc 2 + (loc 1 + p.2 - z 1) - z 2 | 1 => p.2 | 2 => loc 1 + p.2 - z 1
    | 2 => fun j => match j with
        | 0 => loc 2 + p.2 - z 2 | 1 => loc 0 + (loc 2 + p.2 - z 2) - z 0 | 2 => p.2
  left_inv c := by
    fin_cases i <;> ext j <;> fin_cases j <;> simp [rss3ShareOfPair]; all_goals abel
  right_inv := fun ⟨⟨_, _⟩, _⟩ => by
    fin_cases i <;> refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp [rss3ShareOfPair]; all_goals abel
private theorem aby3ReshareEquiv_apply {R : Type} [AddCommGroup R] (loc : Fin 3 → R) (i : Fin 3)
    (c : Fin 3 → R) :
    aby3ReshareEquiv loc i c = ((loc 0 + c 0 - c 1, loc 1 + c 1 - c 2), c i) := rfl

/-- Exact 1-party semi-honest privacy (`PerfectSemiHonestPrivateLe 1`) of `aby3ReshareProtocol`. -/
theorem aby3Reshare_one_private {R : Type} [AddCommGroup R] [Fintype R] {In : Fin 3 → Type}
    (loc : (i : Fin 3) → In i → R) :
    PerfectSemiHonestPrivateLe 1 (aby3ReshareProtocol loc) noOracleWorld
      (rss3ViewFunctionality fun x => loc 0 (x 0) + loc 1 (x 1) + loc 2 (x 2))
      (aby3SingleSim (fun _ => R) (aby3ReshareSimView loc)) := fun I hI x => by
  rw [rss3ViewFunctionality_eq]
  refine idealJoint_eq_realJoint_of_equiv (aby3ReshareProtocol loc) (fun _ => rfl)
    (fun y p j => rss3PartyView j (rss3ShareOfPair (loc 0 (y 0) + loc 1 (y 1) + loc 2 (y 2)) p))
    (fun _ => R) (aby3ReshareSimView loc) (fun i =>
      ⟨aby3ReshareEquiv (fun j => loc j (x j)) i, fun c => ⟨?_, ?_⟩⟩) I hI
  · ext j <;> (fin_cases j <;> simp [protocolOutDet, Protocol.outputOfView, protocolViewDet,
      aby3ReshareProtocol, stepsExecDet, Steps.outputAt, aby3ReshareEquiv_apply, rss3PartyView,
      rss3ShareOfPair])
    all_goals abel
  · refine PartyView.ext rfl rfl (aby3ReshareRecv_ext i ?_ ?_) <;>
    · fin_cases i <;> simp [protocolViewDet, aby3ReshareProtocol, stepsExecDet, aby3ReshareSimView,
        aby3ReshareRecv, aby3ReshareEquiv_apply, rss3PartyView, rss3ShareOfPair]
      abel

/-- Local multiplication term computed by party `i`: `x_i y_i + x_i y_{i+1} + x_{i+1} y_i`. -/
@[expose] def aby3MulLocal {R : Type*} [Add R] [Mul R] (vx vy : R × R) : R :=
  vx.1 * vy.1 + vx.1 * vy.2 + vx.2 * vy.1
/-- 1-round ABY3 multiplication share using a correlated zero-sharing `α : RSS3 R`. -/
@[expose] def aby3MulShare {R : Type*} [Add R] [Mul R] (x y α : RSS3 R) : RSS3 R :=
  fun i => aby3MulLocal (rss3PartyView i x) (rss3PartyView i y) + α i
theorem aby3MulLocal_sum {R : Type*} [CommRing R] (x y : RSS3 R) :
    aby3MulLocal (rss3PartyView 0 x) (rss3PartyView 0 y) +
    aby3MulLocal (rss3PartyView 1 x) (rss3PartyView 1 y) +
    aby3MulLocal (rss3PartyView 2 x) (rss3PartyView 2 y) = rss3Secret x * rss3Secret y := by
  simp [aby3MulLocal, rss3PartyView, rss3Secret]; ring
/-- **ABY3 Multiplication Correctness**: when `rss3Secret α = 0`, `aby3MulShare x y α` shares
`rss3Secret x * rss3Secret y`. -/
theorem aby3Mul_correct {R : Type*} [CommRing R] (x y α : RSS3 R) (hα : rss3Secret α = 0) :
    rss3Secret (aby3MulShare x y α) = rss3Secret x * rss3Secret y := by
  rw [show rss3Secret (aby3MulShare x y α) =
      (aby3MulLocal (rss3PartyView 0 x) (rss3PartyView 0 y) +
        aby3MulLocal (rss3PartyView 1 x) (rss3PartyView 1 y) +
        aby3MulLocal (rss3PartyView 2 x) (rss3PartyView 2 y)) + rss3Secret α by
    simp [rss3Secret, aby3MulShare]; abel, aby3MulLocal_sum, hα, add_zero]
/-- 3PC `noOracleSpec` protocol for ABY3 multiplication. -/
@[expose] noncomputable def aby3MulProtocol (R : Type) [CommRing R] [Fintype R] :
    Protocol 3 noOracleSpec (aby3ReshareSchedule R)
      (fun _ => (R × R) × (R × R)) (fun _ => R) (fun _ => R × R) :=
  aby3ReshareProtocol fun _ p => aby3MulLocal p.1 p.2
/-- **ABY3 Multiplication 1-Privacy** (`PerfectSemiHonestPrivateLe 1`). -/
theorem aby3Mul_one_private (R : Type) [CommRing R] [Fintype R] :
    PerfectSemiHonestPrivateLe 1 (aby3MulProtocol R) noOracleWorld
      (rss3ViewFunctionality fun inp => aby3MulLocal (inp 0).1 (inp 0).2 +
        aby3MulLocal (inp 1).1 (inp 1).2 + aby3MulLocal (inp 2).1 (inp 2).2)
      (aby3SingleSim (fun _ => R) (aby3ReshareSimView fun _ p => aby3MulLocal p.1 p.2)) :=
  aby3Reshare_one_private _
/-- Local dot-product term computed by party `i` for length-`m` vectors of `RSS3` views. -/
@[expose] def aby3DotProdLocal {m : ℕ} {R : Type*} [AddCommMonoid R] [Mul R]
    (vx vy : Fin m → R × R) : R := ∑ j : Fin m, aby3MulLocal (vx j) (vy j)
/-- ABY3 length-`m` vector dot-product share with a single correlated zero-sharing `α : RSS3 R`.
Resharing communicates **1 single ring element per party**, independent of `m`. -/
@[expose] def aby3DotProdShare {m : ℕ} {R : Type*} [AddCommMonoid R] [Mul R]
    (x y : Fin m → RSS3 R) (α : RSS3 R) : RSS3 R :=
  fun i => aby3DotProdLocal (fun j => rss3PartyView i (x j)) (fun j => rss3PartyView i (y j)) + α i
/-- **ABY3 Dot-Product Correctness**: when `rss3Secret α = 0`, `aby3DotProdShare x y α` shares
`∑ j, rss3Secret (x j) * rss3Secret (y j)`. -/
theorem aby3DotProd_correct {m : ℕ} {R : Type*} [CommRing R]
    (x y : Fin m → RSS3 R) (α : RSS3 R) (hα : rss3Secret α = 0) :
    rss3Secret (aby3DotProdShare x y α) = ∑ j : Fin m, rss3Secret (x j) * rss3Secret (y j) := by
  have hsum : aby3DotProdLocal (fun j => rss3PartyView 0 (x j)) (fun j => rss3PartyView 0 (y j)) +
      aby3DotProdLocal (fun j => rss3PartyView 1 (x j)) (fun j => rss3PartyView 1 (y j)) +
      aby3DotProdLocal (fun j => rss3PartyView 2 (x j)) (fun j => rss3PartyView 2 (y j)) =
      ∑ j : Fin m, rss3Secret (x j) * rss3Secret (y j) := by
    simp only [aby3DotProdLocal, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => aby3MulLocal_sum (x j) (y j)
  rw [show rss3Secret (aby3DotProdShare x y α) =
      (aby3DotProdLocal (fun j => rss3PartyView 0 (x j)) (fun j => rss3PartyView 0 (y j)) +
        aby3DotProdLocal (fun j => rss3PartyView 1 (x j)) (fun j => rss3PartyView 1 (y j)) +
        aby3DotProdLocal (fun j => rss3PartyView 2 (x j)) (fun j => rss3PartyView 2 (y j))) +
        rss3Secret α by simp [rss3Secret, aby3DotProdShare]; abel, hsum, hα, add_zero]
/-- Self-contained `noOracleSpec` protocol for ABY3 length-`m` dot-product (1 online element/party,
independent of `m`). -/
@[expose] noncomputable def aby3DotProdProtocol (m : ℕ) (R : Type) [CommRing R] [Fintype R] :
    Protocol 3 noOracleSpec (aby3ReshareSchedule R)
      (fun _ => (Fin m → R × R) × (Fin m → R × R)) (fun _ => R) (fun _ => R × R) :=
  aby3ReshareProtocol fun _ p => aby3DotProdLocal p.1 p.2
/-- **ABY3 Dot-Product 1-Privacy** (`PerfectSemiHonestPrivateLe 1`, independent of `m`). -/
theorem aby3DotProd_one_private (m : ℕ) (R : Type) [CommRing R] [Fintype R] :
    PerfectSemiHonestPrivateLe 1 (aby3DotProdProtocol m R) noOracleWorld
      (rss3ViewFunctionality fun inp => aby3DotProdLocal (inp 0).1 (inp 0).2 +
        aby3DotProdLocal (inp 1).1 (inp 1).2 + aby3DotProdLocal (inp 2).1 (inp 2).2)
      (aby3SingleSim (fun _ => R) (aby3ReshareSimView fun _ p => aby3DotProdLocal p.1 p.2)) :=
  aby3Reshare_one_private _

/-! ## Section 3: ABY3 Fixed-Point Truncation (`Trunc1` & `Trunc2`) -/
private theorem div_sub_div_error_le_one {x : ℤ} {a b D : ℕ} (hD : 0 < D)
    (hab : (b : ℤ) = x + (a : ℤ)) : |((b / D : ℕ) : ℤ) - ((a / D : ℕ) : ℤ) - x / (D : ℤ)| ≤ 1 := by
  have hDp : (0 : ℤ) < (D : ℤ) := Int.natCast_pos.mpr hD
  have hxb : (b : ℤ) / (D : ℤ) = ((b / D : ℕ) : ℤ) := by norm_cast
  have hxa : (a : ℤ) / (D : ℤ) = ((a / D : ℕ) : ℤ) := by norm_cast
  have hq : (b : ℤ) = (x / (D : ℤ) + (a : ℤ) / (D : ℤ)) * (D : ℤ) +
      (x % (D : ℤ) + (a : ℤ) % (D : ℤ)) := by
    have := Int.emod_add_mul_ediv x (D : ℤ); have := Int.emod_add_mul_ediv (a : ℤ) (D : ℤ); linarith
  have := Int.emod_nonneg x (ne_of_gt hDp); have := Int.emod_lt_of_pos x hDp
  have := Int.emod_nonneg (a : ℤ) (ne_of_gt hDp); have := Int.emod_lt_of_pos (a : ℤ) hDp
  have hdiv : (b : ℤ) / (D : ℤ) = x / (D : ℤ) + (a : ℤ) / (D : ℤ) +
      (x % (D : ℤ) + (a : ℤ) % (D : ℤ)) / (D : ℤ) := by
    rw [hq, add_comm, Int.add_mul_ediv_right _ _ (ne_of_gt hDp), add_comm]
  have := Int.ediv_nonneg (by linarith : 0 ≤ x % (D : ℤ) + (a : ℤ) % (D : ℤ)) (le_of_lt hDp)
  have := (Int.ediv_lt_iff_lt_mul hDp).mpr
    (by linarith : x % (D : ℤ) + (a : ℤ) % (D : ℤ) < 2 * (D : ℤ))
  rw [← hxb, ← hxa, hdiv, abs_le]; constructor <;> omega
private theorem zmod_neg_val_eq {N : ℕ} [NeZero N] (v : ZMod N) : (-v).val = (N - v.val) % N := by
  by_cases hv : v = 0
  · subst hv; simp
  · rw [ZMod.neg_val, ite_eq_right fun h => (hv h).elim, Nat.mod_eq_of_lt (Nat.sub_lt (NeZero.pos N)
      (Nat.pos_of_ne_zero fun h => hv (by rw [← ZMod.natCast_zmod_val v, h]; simp)))]

/-- ABY3 Protocol `Trunc1` integer output: `(u.val / 2^d : ℤ) - (((2^k - v.val) % 2^k) / 2^d : ℤ)`.
-/
@[expose] def aby3Trunc1 (k d : ℕ) (u v : ZMod (2 ^ k)) : ℤ :=
  ((u.val / 2 ^ d : ℕ) : ℤ) - ((((2 ^ k - v.val) % 2 ^ k) / 2 ^ d : ℕ) : ℤ)
/-- 3PC RSS output sharing of `aby3Trunc1`. -/
@[expose] def aby3Trunc1Share (k d : ℕ) (x : RSS3 (ZMod (2 ^ k))) (r : ZMod (2 ^ k)) :
    RSS3 (ZMod (2 ^ k)) :=
  ![((x 0).val / 2 ^ d : ℕ),
    -((((2 ^ k - (x 1 + x 2).val) % 2 ^ k) / 2 ^ d : ℕ) : ZMod (2 ^ k)) - r, r]
theorem rss3Secret_aby3Trunc1Share (k d : ℕ) (x : RSS3 (ZMod (2 ^ k))) (r : ZMod (2 ^ k)) :
    rss3Secret (aby3Trunc1Share k d x r) = (aby3Trunc1 k d (x 0) (x 1 + x 2) : ZMod (2 ^ k)) := by
  simp only [rss3Secret, aby3Trunc1Share, aby3Trunc1, Int.cast_sub, Int.cast_natCast,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
/-- No-wrap-around predicate for `aby3Trunc1`: `0 ≤ x ∧ x ≤ u.val`, or `x < 0 ∧ u.val < 2^k - |x|`.
-/
@[expose] def aby3Trunc1NoWrap (k : ℕ) (x : ℤ) (u : ZMod (2 ^ k)) : Prop :=
  (0 ≤ x ∧ x ≤ (u.val : ℤ)) ∨ (x < 0 ∧ (u.val : ℤ) < (2 ^ k : ℤ) - |x|)
instance (k : ℕ) (x : ℤ) (u : ZMod (2 ^ k)) : Decidable (aby3Trunc1NoWrap k x u) :=
  inferInstanceAs
    (Decidable ((0 ≤ x ∧ x ≤ (u.val : ℤ)) ∨ (x < 0 ∧ (u.val : ℤ) < (2 ^ k : ℤ) - |x|)))
/-- **ABY3 `Trunc1` Precision Bound (1-bit error)**: under no wrap-around, the error from floor
division `x / 2^d` is at most `1`. -/
theorem aby3Trunc1_error_le_one_of_noWrap {k d : ℕ} (_hk : 2 ≤ k) (_hd : d < k - 1)
    {x : ℤ} (_hx : |x| < (2 ^ (k - 1) : ℤ)) {u v : ZMod (2 ^ k)}
    (hsum : u + v = (x : ZMod (2 ^ k))) (hno : aby3Trunc1NoWrap k x u) :
    |aby3Trunc1 k d u v - x / (2 ^ d : ℤ)| ≤ 1 := by
  refine div_sub_div_error_le_one (by positivity : 0 < 2 ^ d) ?_
  have h2k_eq : ((2 ^ k : ℕ) : ℤ) = (2 ^ k : ℤ) := by norm_cast
  rw [← zmod_neg_val_eq v, show -v = u - (x : ZMod (2 ^ k)) by rw [← hsum]; ring]
  rcases hno with ⟨hx0, hxu⟩ | ⟨hx0, hxu⟩
  · have hle : x.toNat ≤ u.val := by omega
    rw [show u - (x : ZMod (2 ^ k)) = ((u.val - x.toNat : ℕ) : ZMod (2 ^ k)) by
        rw [Nat.cast_sub hle, ZMod.natCast_zmod_val, ← Int.cast_natCast, Int.toNat_of_nonneg hx0],
      ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) u.val_lt)]; omega
  · have hax : |x| = -x := abs_of_neg hx0; have hlt : u.val + (-x).toNat < 2 ^ k := by omega
    rw [show u - (x : ZMod (2 ^ k)) = ((u.val + (-x).toNat : ℕ) : ZMod (2 ^ k)) by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, ← Int.cast_natCast,
          Int.toNat_of_nonneg (by omega), Int.cast_neg, sub_eq_add_neg],
      ZMod.val_natCast_of_lt hlt]; omega
/-- Real floor-division form of `aby3Trunc1_error_le_one_of_noWrap`. -/
theorem aby3Trunc1_floor_error_le_one_of_noWrap {k d : ℕ} (hk : 2 ≤ k) (hd : d < k - 1)
    {x : ℤ} (hx : |x| < (2 ^ (k - 1) : ℤ)) {u v : ZMod (2 ^ k)}
    (hsum : u + v = (x : ZMod (2 ^ k))) (hno : aby3Trunc1NoWrap k x u) :
    |aby3Trunc1 k d u v - ⌊(x : ℝ) / (2 ^ d : ℝ)⌋| ≤ 1 := by
  have hfl : ⌊(x : ℝ) / (2 ^ d : ℝ)⌋ = x / (2 ^ d : ℤ) := by
    have hD : (0 : ℝ) < (2 ^ d : ℝ) := by positivity
    have hDZ : (0 : ℤ) < (2 ^ d : ℤ) := by positivity
    rw [Int.floor_eq_iff, le_div_iff₀ hD, div_lt_iff₀ hD]
    have := Int.emod_add_mul_ediv x (2 ^ d : ℤ)
    have := Int.emod_nonneg x (ne_of_gt hDZ); have := Int.emod_lt_of_pos x hDZ
    exact ⟨by exact_mod_cast (by nlinarith : (x / (2 ^ d : ℤ)) * (2 ^ d : ℤ) ≤ x),
      by exact_mod_cast (by nlinarith : x < (x / (2 ^ d : ℤ) + 1) * (2 ^ d : ℤ))⟩
  rw [hfl]; exact aby3Trunc1_error_le_one_of_noWrap hk hd hx hsum hno

private theorem card_filter_val_lt {N a : ℕ} [NeZero N] (ha : a ≤ N) :
    (Finset.univ.filter fun u : ZMod N => u.val < a).card = a := by
  trans (Finset.range a).card
  · refine Finset.card_bij (fun u _ => u.val)
      (fun u hu => Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
      (fun u₁ _ u₂ _ h => by rw [← ZMod.natCast_zmod_val u₁, ← ZMod.natCast_zmod_val u₂, h])
      fun n hn => ⟨(n : ZMod N), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hn) ha)]
        exact Finset.mem_range.mp hn⟩,
        ZMod.val_natCast_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hn) ha)⟩
  · exact Finset.card_range a
private theorem card_filter_val_ge {N a : ℕ} [NeZero N] (ha : a ≤ N) :
    (Finset.univ.filter fun u : ZMod N => N - a ≤ u.val).card = a := by
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (ZMod N))) (p := fun u : ZMod N => N - a ≤ u.val)
  simp only [not_le, Finset.card_univ, ZMod.card] at hpart
  have := card_filter_val_lt (N := N) (Nat.sub_le N a); omega
private theorem wrapProb_of_card {k : ℕ} {x : ℤ} (hx : |x| < (2 ^ (k - 1) : ℤ))
    (p : ZMod (2 ^ k) → Prop) [DecidablePred p]
    (hcard : x.natAbs ≤ 2 ^ k → ((2 ^ k - x.natAbs : ℕ) : ℤ) = (2 ^ k : ℤ) - |x| →
      (Finset.univ.filter p).card = x.natAbs) :
    (((PMF.uniformOfFintype (ZMod (2 ^ k))).map fun u => decide (p u)) true).toReal =
      (|x| : ℝ) / (2 ^ k : ℝ) := by
  have h2k_eq : ((2 ^ k : ℕ) : ℤ) = (2 ^ k : ℤ) := by norm_cast
  have hpow : (2 ^ (k - 1) : ℤ) ≤ (2 ^ k : ℤ) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.sub_le k 1)
  have hax : (x.natAbs : ℤ) = |x| := Int.natCast_natAbs x
  have habs_le : x.natAbs ≤ 2 ^ k := by omega
  have hsub : ((2 ^ k - x.natAbs : ℕ) : ℤ) = (2 ^ k : ℤ) - |x| := by
    rw [Nat.cast_sub habs_le, h2k_eq, hax]
  have hsum : ((PMF.uniformOfFintype (ZMod (2 ^ k))).map fun u => decide (p u)) true =
      ((Finset.univ.filter p).card : ℝ≥0∞) * (Fintype.card (ZMod (2 ^ k)) : ℝ≥0∞)⁻¹ := by
    rw [PMF.map_apply, tsum_fintype]
    trans ∑ u : ZMod (2 ^ k), if p u then (Fintype.card (ZMod (2 ^ k)) : ℝ≥0∞)⁻¹ else 0
    · refine Finset.sum_congr rfl fun u _ => ?_
      by_cases h : p u
      · rw [decide_eq_true h]; simp [h, uniformOfFintype_apply]
      · rw [decide_eq_false h]; simp [h]
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    div_eq_mul_inv, ZMod.card, hcard habs_le hsub, show ((x.natAbs : ℕ) : ℝ) = ((|x| : ℤ) : ℝ) by
      rw [← Int.cast_natCast, Int.natCast_natAbs]]
  norm_cast
/-- Exact wrap-around probability of `aby3Trunc1` over uniform `u : ZMod (2^k)`. -/
@[expose] noncomputable def aby3Trunc1WrapProb (k : ℕ) (x : ℤ) : ℝ :=
  (((PMF.uniformOfFintype (ZMod (2 ^ k))).map fun u =>
    decide (¬ aby3Trunc1NoWrap k x u)) true).toReal
/-- **Exact `Trunc1` Wrap-Around Probability**: exact `(|x| : ℝ) / 2^k` whenever `|x| < 2^(k-1)`. -/
theorem aby3Trunc1_wrapProb_eq {k : ℕ} {x : ℤ} (hx : |x| < (2 ^ (k - 1) : ℤ)) :
    aby3Trunc1WrapProb k x = (|x| : ℝ) / (2 ^ k : ℝ) := by
  refine wrapProb_of_card hx (fun u => ¬ aby3Trunc1NoWrap k x u) fun habs_le hsub => ?_
  have hax : (x.natAbs : ℤ) = |x| := Int.natCast_natAbs x
  by_cases hx0 : 0 ≤ x
  · rw [show (Finset.univ.filter fun u : ZMod (2 ^ k) => ¬ aby3Trunc1NoWrap k x u) =
        Finset.univ.filter fun u : ZMod (2 ^ k) => u.val < x.natAbs from by
      ext u; have : (x.natAbs : ℤ) = x := by rw [hax, abs_of_nonneg hx0]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, aby3Trunc1NoWrap, not_or, not_and,
        not_le, not_lt]; constructor <;> intro h <;> omega, card_filter_val_lt habs_le]
  · rw [show (Finset.univ.filter fun u : ZMod (2 ^ k) => ¬ aby3Trunc1NoWrap k x u) =
        Finset.univ.filter fun u : ZMod (2 ^ k) => 2 ^ k - x.natAbs ≤ u.val from by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, aby3Trunc1NoWrap, not_or,
        not_and, not_le, not_lt]; constructor <;> intro h <;> omega, card_filter_val_ge habs_le]
/-- Standard ABY3 upper bound: `aby3Trunc1WrapProb k x ≤ |x| / 2^(k-1)`. -/
theorem aby3Trunc1_wrapProb_le {k : ℕ} (_hk : 1 ≤ k) {x : ℤ} (hx : |x| < (2 ^ (k - 1) : ℤ)) :
    aby3Trunc1WrapProb k x ≤ (|x| : ℝ) / (2 ^ (k - 1) : ℝ) := by
  rw [aby3Trunc1_wrapProb_eq hx]
  exact div_le_div_of_nonneg_left (by exact_mod_cast abs_nonneg x) (by positivity)
    (by exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.sub_le k 1))

/-- ABY3 Protocol `Trunc2` integer output: `(y.val / 2^d : ℤ) - (r.val / 2^d : ℤ)`. -/
@[expose] def aby3Trunc2 (k d : ℕ) (y r : ZMod (2 ^ k)) : ℤ :=
  ((y.val / 2 ^ d : ℕ) : ℤ) - ((r.val / 2 ^ d : ℕ) : ℤ)
/-- 3PC RSS output sharing of `aby3Trunc2` from opened `y = x + r` and precomputed `rTrunc`. -/
@[expose] def aby3Trunc2Share (k d : ℕ) (y : ZMod (2 ^ k)) (rTrunc : RSS3 (ZMod (2 ^ k))) :
    RSS3 (ZMod (2 ^ k)) :=
  ![((y.val / 2 ^ d : ℕ) : ZMod (2 ^ k)) - rTrunc 0, -rTrunc 1, -rTrunc 2]
theorem rss3Secret_aby3Trunc2Share (k d : ℕ) (y r : ZMod (2 ^ k))
    (rTrunc : RSS3 (ZMod (2 ^ k))) (hr : rss3Secret rTrunc = ((r.val / 2 ^ d : ℕ) : ZMod (2 ^ k))) :
    rss3Secret (aby3Trunc2Share k d y rTrunc) = (aby3Trunc2 k d y r : ZMod (2 ^ k)) := by
  rw [show rss3Secret (aby3Trunc2Share k d y rTrunc) =
      ((y.val / 2 ^ d : ℕ) : ZMod (2 ^ k)) - rss3Secret rTrunc by
    simp only [rss3Secret, aby3Trunc2Share, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; ring, hr]
  simp only [aby3Trunc2, Int.cast_sub, Int.cast_natCast]
/-- No-wrap-around predicate for `aby3Trunc2`: `0 ≤ x + r.val < 2^k`. -/
@[expose] def aby3Trunc2NoWrap (k : ℕ) (x : ℤ) (r : ZMod (2 ^ k)) : Prop :=
  0 ≤ x + (r.val : ℤ) ∧ x + (r.val : ℤ) < (2 ^ k : ℤ)
instance (k : ℕ) (x : ℤ) (r : ZMod (2 ^ k)) : Decidable (aby3Trunc2NoWrap k x r) :=
  inferInstanceAs (Decidable (0 ≤ x + (r.val : ℤ) ∧ x + (r.val : ℤ) < (2 ^ k : ℤ)))
/-- **ABY3 `Trunc2` Correctness (≤ 1-bit error)**: when `0 ≤ x + r.val < 2^k`, opening
`y = (x : ZMod (2^k)) + r` and subtracting `r.val / 2^d` yields error `≤ 1` from `x / 2^d`. -/
theorem aby3Trunc2_correct_of_noWrap {k d : ℕ} (_hk : 2 ≤ k) (_hd : d < k - 1)
    {x : ℤ} {r : ZMod (2 ^ k)} (hno : aby3Trunc2NoWrap k x r) :
    |aby3Trunc2 k d ((x : ZMod (2 ^ k)) + r) r - x / (2 ^ d : ℤ)| ≤ 1 := by
  rcases hno with ⟨hno1, hno2⟩
  have h2k_eq : ((2 ^ k : ℕ) : ℤ) = (2 ^ k : ℤ) := by norm_cast
  have hsum : ((x + (r.val : ℤ)).toNat : ℤ) = x + (r.val : ℤ) := Int.toNat_of_nonneg hno1
  have hlt : (x + (r.val : ℤ)).toNat < 2 ^ k := by omega
  have hcast : ((x + (r.val : ℤ)).toNat : ZMod (2 ^ k)) = (x : ZMod (2 ^ k)) + r := by
    rw [← Int.cast_natCast, hsum, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
  exact div_sub_div_error_le_one (by positivity : 0 < 2 ^ d)
    (by rw [← hcast, ZMod.val_natCast_of_lt hlt, hsum])
/-- Exact wrap-around probability of `aby3Trunc2` over uniform `r : ZMod (2^k)`. -/
@[expose] noncomputable def aby3Trunc2WrapProb (k : ℕ) (x : ℤ) : ℝ :=
  (((PMF.uniformOfFintype (ZMod (2 ^ k))).map fun r =>
    decide (¬ aby3Trunc2NoWrap k x r)) true).toReal
/-- **Exact `Trunc2` Wrap-Around Probability**: exact `(|x| : ℝ) / 2^k` whenever `|x| < 2^(k-1)`. -/
theorem aby3Trunc2_wrapProb_eq {k : ℕ} {x : ℤ} (hx : |x| < (2 ^ (k - 1) : ℤ)) :
    aby3Trunc2WrapProb k x = (|x| : ℝ) / (2 ^ k : ℝ) := by
  refine wrapProb_of_card hx (fun r => ¬ aby3Trunc2NoWrap k x r) fun habs_le hsub => ?_
  have hax : (x.natAbs : ℤ) = |x| := Int.natCast_natAbs x
  by_cases hx0 : 0 ≤ x
  · rw [show (Finset.univ.filter fun r : ZMod (2 ^ k) => ¬ aby3Trunc2NoWrap k x r) =
        Finset.univ.filter fun r : ZMod (2 ^ k) => 2 ^ k - x.natAbs ≤ r.val from by
      ext r; have : (x.natAbs : ℤ) = x := by rw [hax, abs_of_nonneg hx0]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, aby3Trunc2NoWrap, not_and, not_lt]
      constructor <;> intro h <;> omega, card_filter_val_ge habs_le]
  · rw [show (Finset.univ.filter fun r : ZMod (2 ^ k) => ¬ aby3Trunc2NoWrap k x r) =
        Finset.univ.filter fun r : ZMod (2 ^ k) => r.val < x.natAbs from by
      ext r; have : (r.val : ℤ) < (2 ^ k : ℤ) := by exact_mod_cast r.val_lt
      have : (x.natAbs : ℤ) = -x := by rw [hax, abs_of_neg (by omega)]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, aby3Trunc2NoWrap, not_and, not_lt]
      constructor <;> intro h <;> omega, card_filter_val_lt habs_le]
/-- Opening `y = x + r` in `aby3Trunc2` under uniform `r : ZMod (2^k)` reveals a uniform value. -/
theorem aby3Trunc2_one_private (k : ℕ) (x : ZMod (2 ^ k)) :
    (PMF.uniformOfFintype (ZMod (2 ^ k))).map (fun r => x + r) =
      PMF.uniformOfFintype (ZMod (2 ^ k)) := PMF.uniformOfFintype_map_add_left x

/-! ## Section 4: Binary ↔ `ZMod (2^k)` Representation and `B2A` Conversion -/
/-- Embed a Boolean bit into `ZMod (2^k)` as `0` or `1`. -/
@[expose] def boolToZMod {k : ℕ} (b : Bool) : ZMod (2 ^ k) := if b then 1 else 0
/-- Unsigned natural value of a `k`-bit little-endian vector. -/
@[expose] def bitsToNat {k : ℕ} (bits : Fin k → Bool) : ℕ :=
  ∑ j : Fin k, if bits j then 2 ^ j.1 else 0
/-- Embed a `k`-bit little-endian vector into `ZMod (2^k)`. -/
@[expose] def bitsToZMod {k : ℕ} (bits : Fin k → Bool) : ZMod (2 ^ k) :=
  (bitsToNat bits : ZMod (2 ^ k))
/-- Extract the `k`-bit little-endian binary representation of `x : ZMod (2^k)`. -/
@[expose] def zmodToBits {k : ℕ} (x : ZMod (2 ^ k)) : Fin k → Bool := fun j => Nat.testBit x.val j.1

theorem bitsToZMod_eq_sum {k : ℕ} (bits : Fin k → Bool) :
    bitsToZMod bits = ∑ j : Fin k, (2 ^ j.1 : ZMod (2 ^ k)) * boolToZMod (bits j) := by
  simp only [bitsToZMod, bitsToNat, Nat.cast_sum]
  exact Finset.sum_congr rfl fun j _ => by cases bits j <;> simp [boolToZMod]
theorem bitsToNat_lt {k : ℕ} (bits : Fin k → Bool) : bitsToNat bits < 2 ^ k := by
  induction k with
  | zero => simp [bitsToNat]
  | succ k ih =>
    rw [bitsToNat, Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    have hlo : (∑ j : Fin k, if bits j.castSucc then 2 ^ j.1 else 0) < 2 ^ k := ih _
    have : (if bits (Fin.last k) then 2 ^ k else 0) ≤ 2 ^ k := by cases bits (Fin.last k) <;> simp
    have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    omega
private theorem bitsToNat_testBit_eq (k n : ℕ) (hn : n < 2 ^ k) :
    (∑ j : Fin k, if Nat.testBit n j.1 then 2 ^ j.1 else 0) = n := by
  induction k generalizing n with
  | zero => simp at hn; simp [hn]
  | succ k ih =>
    rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, Fin.val_succ, pow_zero]
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hrest : (∑ i : Fin k, if Nat.testBit n (i.1 + 1) then 2 ^ (i.1 + 1) else 0) =
        2 * (n / 2) := by
      have ht : ∀ i : Fin k, (if Nat.testBit n (i.1 + 1) then 2 ^ (i.1 + 1) else 0) =
          2 * (if Nat.testBit (n / 2) i.1 then 2 ^ i.1 else 0) := fun i => by
        rw [Nat.testBit_succ]; cases Nat.testBit (n / 2) i.1 <;> simp [pow_succ']
      simp_rw [ht, ← Finset.mul_sum, ih (n / 2) (by omega)]
    rw [show (if Nat.testBit n 0 then 1 else 0) = n % 2 by
      rw [Nat.testBit_zero]; by_cases h : n % 2 = 1 <;> simp [h]; omega, hrest]; omega
theorem bitsToZMod_zmodToBits {k : ℕ} (x : ZMod (2 ^ k)) : bitsToZMod (zmodToBits x) = x := by
  unfold zmodToBits
  rw [bitsToZMod, bitsToNat, bitsToNat_testBit_eq k x.val x.val_lt, ZMod.natCast_zmod_val]
private theorem testBit_bitsToNat {k : ℕ} (bits : Fin k → Bool) (j : Fin k) :
    Nat.testBit (bitsToNat bits) j.1 = bits j := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    rw [show bitsToNat bits = (if bits 0 then 1 else 0) +
        2 * bitsToNat (fun i : Fin k => bits i.succ) by
      rw [bitsToNat, Fin.sum_univ_succ, bitsToNat, Finset.mul_sum]
      exact congrArg₂ (· + ·) (by simp)
        (Finset.sum_congr rfl fun i _ => by cases bits i.succ <;> simp [pow_succ'])]
    cases j using Fin.cases with
    | zero => rw [Fin.val_zero, Nat.testBit_zero]; cases bits 0 <;> simp
    | succ i =>
      rw [Fin.val_succ, Nat.testBit_succ, show ((if bits 0 then 1 else 0) +
          2 * bitsToNat (fun l : Fin k => bits l.succ)) / 2 =
          bitsToNat (fun l : Fin k => bits l.succ) by cases bits 0 <;> simp; omega]
      exact ih (fun l => bits l.succ) i
theorem zmodToBits_bitsToZMod {k : ℕ} (bits : Fin k → Bool) :
    zmodToBits (bitsToZMod bits) = bits := by
  ext j; unfold zmodToBits
  rw [bitsToZMod, ZMod.val_natCast_of_lt (bitsToNat_lt bits), testBit_bitsToNat]

/-- Secret bit of a 3-party replicated binary bit sharing `b : RSS3 Bool`. -/
@[expose] def rss3BitSecret (b : RSS3 Bool) : Bool := xor (xor (b 0) (b 1)) (b 2)
/-- Componentwise XOR of two `k`-bit vectors. -/
@[expose] def bitVecXor {k : ℕ} (a b : Fin k → Bool) : Fin k → Bool := fun j => xor (a j) (b j)
/-- Secret `k`-bit vector of a 3-party replicated binary sharing `b : RSS3 (Fin k → Bool)`. -/
@[expose] def rss3BoolSecret {k : ℕ} (b : RSS3 (Fin k → Bool)) : Fin k → Bool :=
  fun j => xor (xor (b 0 j) (b 1 j)) (b 2 j)
/-- Complete two `k`-bit shares `p` and secret `s` into an `RSS3 (Fin k → Bool)` sharing. -/
@[expose] def rss3BoolShareOfPair {k : ℕ} (s : Fin k → Bool)
    (p : (Fin k → Bool) × (Fin k → Bool)) : RSS3 (Fin k → Bool) :=
  fun i => match i with | 0 => p.1 | 1 => p.2 | 2 => bitVecXor (bitVecXor p.1 p.2) s

/-- Core ABY3 bit-to-arithmetic identity over `ZMod (2^k)`: `u ⊕ v = u + v - 2 u v`. -/
theorem boolToZMod_xor {k : ℕ} (a b : Bool) : boolToZMod (k := k) (xor a b) =
    boolToZMod a + boolToZMod b - 2 * (boolToZMod a * boolToZMod b) := by
  cases a <;> cases b <;> simp [boolToZMod]; ring
/-- Single-bit ABY3 B2A via one `aby3MulShare` over `ZMod (2^k)`:
`u = b₀ ⊕ b₁`, `v = b₂`, `u + v - 2 * u * v = (b₀ ⊕ b₁) ⊕ b₂`. -/
@[expose] def aby3B2ABit (k : ℕ) (b : RSS3 Bool) (m : ZMod (2 ^ k))
    (α : RSS3 (ZMod (2 ^ k))) : RSS3 (ZMod (2 ^ k)) :=
  let uShare : RSS3 (ZMod (2 ^ k)) := ![m, boolToZMod (xor (b 0) (b 1)) - m, 0]
  let vShare : RSS3 (ZMod (2 ^ k)) := ![0, 0, boolToZMod (b 2)]
  fun i => uShare i + vShare i - 2 * aby3MulShare uShare vShare α i
/-- **Single-Bit `aby3B2ABit` Correctness** via one `aby3MulShare` over `ZMod (2^k)`. -/
theorem aby3B2ABit_correct (k : ℕ) (b : RSS3 Bool) (m : ZMod (2 ^ k))
    (α : RSS3 (ZMod (2 ^ k))) (hα : rss3Secret α = 0) :
    rss3Secret (aby3B2ABit k b m α) = boolToZMod (rss3BitSecret b) := by
  let u : RSS3 (ZMod (2 ^ k)) := ![m, boolToZMod (xor (b 0) (b 1)) - m, 0]
  let v : RSS3 (ZMod (2 ^ k)) := ![0, 0, boolToZMod (b 2)]
  rw [show rss3Secret (aby3B2ABit k b m α) =
      rss3Secret u + rss3Secret v - 2 * rss3Secret (aby3MulShare u v α) by
    simp only [rss3Secret, aby3B2ABit, u, v]; ring, aby3Mul_correct u v α hα,
    show rss3Secret u = boolToZMod (xor (b 0) (b 1)) by simp [rss3Secret, u],
    show rss3Secret v = boolToZMod (b 2) by simp [rss3Secret, v], ← boolToZMod_xor, rss3BitSecret]
/-- Local additive share for `k`-bit `aby3B2A` given `P₀`'s masks `m` and `s₁ = u - m`. -/
@[expose] def aby3B2ALocal (k : ℕ) (i : Fin 3) (vb : (Fin k → Bool) × (Fin k → Bool))
    (mask : Fin k → ZMod (2 ^ k)) : ZMod (2 ^ k) := match i with
  | 0 => ∑ j : Fin k, (2 ^ j.1 : ZMod (2 ^ k)) * boolToZMod (xor (vb.1 j) (vb.2 j))
  | 1 => ∑ j : Fin k, (2 ^ j.1 : ZMod (2 ^ k)) *
      (boolToZMod (vb.2 j) - 2 * mask j * boolToZMod (vb.2 j))
  | 2 => ∑ j : Fin k, (2 ^ j.1 : ZMod (2 ^ k)) * (-2 * mask j * boolToZMod (vb.1 j))
/-- Full `k`-bit ABY3 B2A output sharing combining `k` bit injections into one resharing `α`. -/
@[expose] def aby3B2AShare (k : ℕ) (b : RSS3 (Fin k → Bool)) (m : Fin k → ZMod (2 ^ k))
    (α : RSS3 (ZMod (2 ^ k))) : RSS3 (ZMod (2 ^ k)) := fun i => match i with
  | 0 => aby3B2ALocal k 0 (rss3PartyView 0 b) m + α 0
  | 1 => aby3B2ALocal k 1 (rss3PartyView 1 b)
      (fun j => boolToZMod (xor (b 0 j) (b 1 j)) - m j) + α 1
  | 2 => aby3B2ALocal k 2 (rss3PartyView 2 b) m + α 2
/-- **ABY3 `k`-Bit `B2A` Correctness**. -/
theorem aby3B2A_correct (k : ℕ) (b : RSS3 (Fin k → Bool)) (m : Fin k → ZMod (2 ^ k))
    (α : RSS3 (ZMod (2 ^ k))) (hα : rss3Secret α = 0) :
    rss3Secret (aby3B2AShare k b m α) = bitsToZMod (rss3BoolSecret b) := by
  have h1 : aby3B2ALocal k 0 (rss3PartyView 0 b) m +
      aby3B2ALocal k 1 (rss3PartyView 1 b) (fun j => boolToZMod (xor (b 0 j) (b 1 j)) - m j) +
      aby3B2ALocal k 2 (rss3PartyView 2 b) m = bitsToZMod (rss3BoolSecret b) := by
    rw [bitsToZMod_eq_sum]
    simp only [aby3B2ALocal, rss3PartyView, Fin.reduceAdd, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [rss3BoolSecret, boolToZMod_xor (xor (b 0 j) (b 1 j)) (b 2 j)]; ring
  rw [show rss3Secret (aby3B2AShare k b m α) = (aby3B2ALocal k 0 (rss3PartyView 0 b) m +
      aby3B2ALocal k 1 (rss3PartyView 1 b) (fun j => boolToZMod (xor (b 0 j) (b 1 j)) - m j) +
      aby3B2ALocal k 2 (rss3PartyView 2 b) m) + rss3Secret α by
    simp only [rss3Secret, aby3B2AShare]; ring, h1, hα, add_zero]
/-- Schedule for `aby3B2AProtocol`: `P₀` sends masked `u` shares to `P₁, P₂`, then reshares. -/
@[expose] def aby3B2ASchedule (k : ℕ) : Schedule 3 noOracleSpec :=
  .message 0 1 (Fin k → ZMod (2 ^ k)) :: .message 0 2 (Fin k → ZMod (2 ^ k)) ::
    aby3ReshareSchedule (ZMod (2 ^ k))
/-- Coin type for `aby3B2AProtocol`: `P₀` draws `(m, c₀)`, while `P₁, P₂` draw `c₁, c₂`. -/
abbrev aby3B2ACoins (k : ℕ) : Fin 3 → Type
  | 0 => (Fin k → ZMod (2 ^ k)) × ZMod (2 ^ k) | 1 => ZMod (2 ^ k) | 2 => ZMod (2 ^ k)
/-- 3PC `noOracleSpec` protocol for `k`-bit `aby3B2A`. -/
@[expose] noncomputable def aby3B2AProtocol (k : ℕ) :
    Protocol 3 noOracleSpec (aby3B2ASchedule k) (fun _ => (Fin k → Bool) × (Fin k → Bool))
      (aby3B2ACoins k) (fun _ => ZMod (2 ^ k) × ZMod (2 ^ k)) where
  sampleCoins
    | 0 => ProbComp.uniform ((Fin k → ZMod (2 ^ k)) × ZMod (2 ^ k))
    | 1 => ProbComp.uniform (ZMod (2 ^ k)) | 2 => ProbComp.uniform (ZMod (2 ^ k))
  steps := .message (sender := 0) (receiver := 1)
      (fun (vb, (m, _)) j => boolToZMod (xor (vb.1 j) (vb.2 j)) - m j) <|
    .message (sender := 0) (receiver := 2) (fun ((_, (m, _)), _) => m) <|
    .message (sender := 0) (receiver := 2) (fun (((_, (_, c0)), _), _) => c0) <|
    .message (sender := 1) (receiver := 0) (fun ((((_, c1), _), _), _) => c1) <|
    .message (sender := 2) (receiver := 1) (fun (((((_, c2), _), _), _), _) => c2) <|
    .message (sender := 0) (receiver := 2)
      (fun ((((((vb, (m, c0)), _), _), _), r1), _) => aby3B2ALocal k 0 vb m + c0 - r1 rfl) <|
    .message (sender := 1) (receiver := 0)
      (fun (((((((vb, c1), s1), _), _), _), r2), _) =>
        aby3B2ALocal k 1 vb (s1 rfl) + c1 - r2 rfl) <|
    .message (sender := 2) (receiver := 1)
      (fun ((((((((vb, c2), _), m2), r0), _), _), _), _) =>
        aby3B2ALocal k 2 vb (m2 rfl) + c2 - r0 rfl) <|
    .done fun i st => match i, st with
      | 0, (((((((((vb, (m, c0)), _), _), _), r1), _), _), z1), _) =>
        (aby3B2ALocal k 0 vb m + c0 - r1 rfl, z1 rfl)
      | 1, (((((((((vb, c1), s1), _), _), _), r2), _), _), z2) =>
        (aby3B2ALocal k 1 vb (s1 rfl) + c1 - r2 rfl, z2 rfl)
      | 2, (((((((((vb, c2), _), m2), r0), _), _), z0), _), _) =>
        (aby3B2ALocal k 2 vb (m2 rfl) + c2 - r0 rfl, z0 rfl)
/-- 1-party simulator view for `aby3B2AProtocol`. -/
@[expose] def aby3B2ASimView (k : ℕ) (i : Fin 3) (xi : (Fin k → Bool) × (Fin k → Bool))
    (yi : ZMod (2 ^ k) × ZMod (2 ^ k)) (s : (Fin k → ZMod (2 ^ k)) × ZMod (2 ^ k)) :
    PartyView (fun _ => (Fin k → Bool) × (Fin k → Bool)) (aby3B2ACoins k) (aby3B2ASchedule k) i :=
  match i with
  | 0 => ⟨xi, s, ((fun h => nomatch h), (fun h => nomatch h),
      aby3ReshareRecv 0 (aby3B2ALocal k 0 xi s.1 + s.2 - yi.1) yi.2)⟩
  | 1 => ⟨xi, s.2, ((fun _ => s.1), (fun h => nomatch h),
      aby3ReshareRecv 1 (aby3B2ALocal k 1 xi s.1 + s.2 - yi.1) yi.2)⟩
  | 2 => ⟨xi, s.2, ((fun h => nomatch h), (fun _ => s.1),
      aby3ReshareRecv 2 (aby3B2ALocal k 2 xi s.1 + s.2 - yi.1) yi.2)⟩

/-- **ABY3 `B2A` 1-Privacy**: on every consistent `RSS3 (Fin k → Bool)` sharing `b`,
`aby3B2AProtocol k` is perfectly 1-private (`I.card ≤ 1`) in `noOracleWorld`. -/
theorem aby3B2A_one_private (k : ℕ) (b : RSS3 (Fin k → Bool))
    (I : Finset (Fin 3)) (hI : I.card ≤ 1) :
    let inp : Fin 3 → (Fin k → Bool) × (Fin k → Bool) := fun i => rss3PartyView i b
    ProbComp.eval (idealJoint
      (rss3ViewFunctionality fun _ : Fin 3 → (Fin k → Bool) × (Fin k → Bool) =>
        bitsToZMod (rss3BoolSecret b))
      I (aby3SingleSim (fun _ => (Fin k → ZMod (2 ^ k)) × ZMod (2 ^ k)) (aby3B2ASimView k) I) inp) =
    (aby3B2AProtocol k).realJoint noOracleWorld I inp := by
  intro inp
  let _ : ∀ j, Fintype (aby3B2ACoins k j) := fun j => match j with
    | 0 => inferInstanceAs (Fintype ((Fin k → ZMod (2 ^ k)) × ZMod (2 ^ k)))
    | 1 => inferInstanceAs (Fintype (ZMod (2 ^ k))) | 2 => inferInstanceAs (Fintype (ZMod (2 ^ k)))
  let _ : ∀ j, Nonempty (aby3B2ACoins k j) := fun j => match j with
    | 0 => ⟨(0, 0)⟩ | 1 => ⟨0⟩ | 2 => ⟨0⟩
  rw [rss3ViewFunctionality_eq]
  let uVec : Fin k → ZMod (2 ^ k) := fun j => boolToZMod (xor (b 0 j) (b 1 j))
  let locOf (m : Fin k → ZMod (2 ^ k)) : Fin 3 → ZMod (2 ^ k)
    | 0 => aby3B2ALocal k 0 (inp 0) m
    | 1 => aby3B2ALocal k 1 (inp 1) (fun l => uVec l - m l) | 2 => aby3B2ALocal k 2 (inp 2) m
  have hls : ∀ m, locOf m 0 + locOf m 1 + locOf m 2 = bitsToZMod (rss3BoolSecret b) := fun m => by
    simpa [rss3Secret, aby3B2AShare, locOf, inp, uVec] using
      aby3B2A_correct k b m 0 (by simp [rss3Secret])
  let coinsEquiv : ((j : Fin 3) → aby3B2ACoins k j) ≃
      (Fin k → ZMod (2 ^ k)) × (Fin 3 → ZMod (2 ^ k)) :=
    { toFun := fun r => ((r 0).1, fun j => match j with | 0 => (r 0).2 | 1 => r 1 | 2 => r 2)
      invFun := fun p j => match j with | 0 => (p.1, p.2 0) | 1 => p.2 1 | 2 => p.2 2
      left_inv := fun r => by ext j; fin_cases j <;> rfl
      right_inv := fun ⟨_, _⟩ => Prod.ext rfl (by ext j; fin_cases j <;> rfl) }
  let maskEquiv (i : Fin 3) : (Fin k → ZMod (2 ^ k)) ≃ (Fin k → ZMod (2 ^ k)) := match i with
    | 0 => Equiv.refl _ | 2 => Equiv.refl _
    | 1 => ⟨fun m j => uVec j - m j, fun s j => uVec j - s j,
        fun m => funext fun j => by ring, fun s => funext fun j => by ring⟩
  refine idealJoint_eq_realJoint_of_equiv (aby3B2AProtocol k) (fun j => by fin_cases j <;> rfl)
    (fun _ p j => rss3PartyView j (rss3ShareOfPair (bitsToZMod (rss3BoolSecret b)) p))
    (fun _ => (Fin k → ZMod (2 ^ k)) × ZMod (2 ^ k)) (aby3B2ASimView k) (fun i => ?_) I hI
  let fullB2A := coinsEquiv.trans
    ⟨fun ⟨m, c⟩ => let e := aby3ReshareEquiv (locOf m) i c; (e.1, (maskEquiv i m, e.2)),
     fun ⟨z, s⟩ =>
       let m := (maskEquiv i).symm s.1; (m, (aby3ReshareEquiv (locOf m) i).symm (z, s.2)),
     fun ⟨_, _⟩ => by simp, fun ⟨_, _⟩ => by simp⟩
  have hfull : ∀ r, fullB2A r =
      ((locOf (r 0).1 0 + (r 0).2 - r 1, locOf (r 0).1 1 + r 1 - r 2),
        (maskEquiv i (r 0).1, match i with | 0 => (r 0).2 | 1 => r 1 | 2 => r 2)) := fun r => by
    fin_cases i <;> rfl
  refine ⟨fullB2A, fun r => ⟨?_, ?_⟩⟩
  · ext j <;> (fin_cases j <;> simp [protocolOutDet, Protocol.outputOfView, protocolViewDet,
      aby3B2AProtocol, stepsExecDet, Steps.outputAt, hfull, rss3PartyView, rss3ShareOfPair,
      locOf, inp, uVec, ← hls (r 0).1])
    all_goals abel
  · fin_cases i
    · refine PartyView.ext rfl rfl (Prod.ext (Round.received_message_ext fun h => nomatch h) <|
        Prod.ext (Round.received_message_ext fun h => nomatch h) (aby3ReshareRecv_ext 0
          (by simp [protocolViewDet, aby3B2AProtocol, stepsExecDet, aby3B2ASimView, aby3ReshareRecv,
            hfull, maskEquiv, rss3PartyView, rss3ShareOfPair, locOf, inp])
          (by simp [protocolViewDet, aby3B2AProtocol, stepsExecDet, aby3B2ASimView, aby3ReshareRecv,
            hfull, maskEquiv, rss3PartyView, rss3ShareOfPair, locOf, inp, uVec])))
    · refine PartyView.ext rfl rfl (Prod.ext (Round.received_message_ext fun _ => by
          simp [protocolViewDet, aby3B2AProtocol, stepsExecDet, aby3B2ASimView, hfull, maskEquiv,
            inp, uVec, rss3PartyView]) <|
        Prod.ext (Round.received_message_ext fun h => nomatch h) (aby3ReshareRecv_ext 1
          (by simp [protocolViewDet, aby3B2AProtocol, stepsExecDet, aby3B2ASimView, aby3ReshareRecv,
            hfull, maskEquiv, rss3PartyView, rss3ShareOfPair, locOf, inp, uVec])
          (by
            simp [protocolViewDet, aby3B2AProtocol, stepsExecDet, aby3B2ASimView, aby3ReshareRecv,
              hfull, maskEquiv, rss3PartyView, rss3ShareOfPair, locOf, inp, uVec, ← hls (r 0).1]
            abel)))
    · refine PartyView.ext rfl rfl (Prod.ext (Round.received_message_ext fun h => nomatch h) <|
        Prod.ext (Round.received_message_ext fun _ => rfl) (aby3ReshareRecv_ext 2
          (by
            simp [protocolViewDet, aby3B2AProtocol, stepsExecDet, aby3B2ASimView, aby3ReshareRecv,
              hfull, maskEquiv, rss3PartyView, rss3ShareOfPair, locOf, inp, uVec, ← hls (r 0).1]
            abel)
          (by simp [protocolViewDet, aby3B2AProtocol, stepsExecDet, aby3B2ASimView, aby3ReshareRecv,
            hfull, maskEquiv, rss3PartyView, rss3ShareOfPair, locOf, inp])))

/-! ## Section 5: 3PC RSS Ripple-Carry Adder (`aby3RippleAdd`) and `A2B` Conversion -/

/-- Recursive carry sequence of a 1-AND-per-bit ripple-carry adder on bit streams `a, b`. -/
@[expose] def rippleCarryAux (a b : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n + 1 => let c := rippleCarryAux a b n; xor ((xor (a n) c) && (xor (b n) c)) c
/-- `n`-th carry bit of the `k`-bit ripple-carry adder on `a, b : Fin k → Bool`. -/
@[expose] def rippleCarry {k : ℕ} (a b : Fin k → Bool) (n : ℕ) : Bool :=
  rippleCarryAux (fun i => if h : i < k then a ⟨i, h⟩ else false)
    (fun i => if h : i < k then b ⟨i, h⟩ else false) n
/-- `k`-bit ripple-carry addition on `Fin k → Bool`. -/
@[expose] def rippleAdd {k : ℕ} (a b : Fin k → Bool) : Fin k → Bool :=
  fun j => xor (xor (a j) (b j)) (rippleCarry a b j.1)

private theorem rippleAdd_nat_aux (a b : ℕ → Bool) (n : ℕ) :
    (∑ j ∈ Finset.range n, if xor (xor (a j) (b j)) (rippleCarryAux a b j) then 2 ^ j else 0) +
      (if rippleCarryAux a b n then 2 ^ n else 0) =
    (∑ j ∈ Finset.range n, if a j then 2 ^ j else 0) +
      (∑ j ∈ Finset.range n, if b j then 2 ^ j else 0) := by
  induction n with
  | zero => simp [rippleCarryAux]
  | succ n ih =>
    simp only [Finset.sum_range_succ, rippleCarryAux]
    have hstep : (if xor (xor (a n) (b n)) (rippleCarryAux a b n) then 2 ^ n else 0) +
        (if xor ((xor (a n) (rippleCarryAux a b n)) && (xor (b n) (rippleCarryAux a b n)))
          (rippleCarryAux a b n) then 2 ^ (n + 1) else 0) =
        (if a n then 2 ^ n else 0) + (if b n then 2 ^ n else 0) +
          (if rippleCarryAux a b n then 2 ^ n else 0) := by
      have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
      cases a n <;> cases b n <;> cases rippleCarryAux a b n <;> simp [hpow]; omega
    exact (by omega : ∀ s c sa sb u v x y : ℕ, s + c = sa + sb → u + v = x + y + c →
      (s + u) + v = (sa + x) + (sb + y)) _ _ _ _ _ _ _ _ ih hstep
/-- Ripple-carry addition on `Fin k → Bool` agrees with addition in `ZMod (2^k)`. -/
theorem bitsToZMod_rippleAdd {k : ℕ} (a b : Fin k → Bool) :
    bitsToZMod (rippleAdd a b) = bitsToZMod a + bitsToZMod b := by
  let af : ℕ → Bool := fun i => if h : i < k then a ⟨i, h⟩ else false
  let bf : ℕ → Bool := fun i => if h : i < k then b ⟨i, h⟩ else false
  have hnat := rippleAdd_nat_aux af bf k
  have hbij : ∀ (g : ℕ → ℕ) (f : Fin k → ℕ), (∀ j : Fin k, g j.1 = f j) →
      (∑ j ∈ Finset.range k, g j) = ∑ j : Fin k, f j := fun g f hgf =>
    (Finset.sum_bij (fun (j : Fin k) _ => j.1) (fun j _ => Finset.mem_range.mpr j.2)
      (fun _ _ _ _ h => Fin.ext h) (fun n hn => ⟨⟨n, Finset.mem_range.mp hn⟩, Finset.mem_univ _,
        rfl⟩) (fun j _ => (hgf j).symm)).symm
  rw [hbij _ (fun j => if rippleAdd a b j then 2 ^ j.1 else 0)
      (fun j => by simp [j.2, rippleAdd, rippleCarry, af, bf]),
    hbij _ (fun j => if a j then 2 ^ j.1 else 0) (fun j => by simp [j.2, af]),
    hbij _ (fun j => if b j then 2 ^ j.1 else 0) (fun j => by simp [j.2, bf])] at hnat
  have hcast := congrArg (Nat.cast (R := ZMod (2 ^ k))) hnat
  simp only [Nat.cast_add] at hcast
  rw [show ((if rippleCarryAux af bf k then 2 ^ k else 0 : ℕ) : ZMod (2 ^ k)) = 0 by
    cases rippleCarryAux af bf k <;> simp, add_zero] at hcast
  exact hcast
/-- Local binary AND share computed by party `i` from its replicated bit views. -/
@[expose] def aby3BoolMulLocal (vp vq : Bool × Bool) : Bool :=
  xor (xor (vp.1 && vq.1) (vp.1 && vq.2)) (vp.2 && vq.1)
/-- 3PC replicated binary AND gate using a bit zero-sharing `α : RSS3 Bool`. -/
@[expose] def aby3BoolMulShare (p q α : RSS3 Bool) : RSS3 Bool :=
  fun i => xor (aby3BoolMulLocal (rss3PartyView i p) (rss3PartyView i q)) (α i)
theorem aby3BoolMul_correct (p q α : RSS3 Bool) (hα : rss3BitSecret α = false) :
    rss3BitSecret (aby3BoolMulShare p q α) = (rss3BitSecret p && rss3BitSecret q) := by
  have hα2 : α 2 = xor (α 0) (α 1) := by
    simp only [rss3BitSecret] at hα
    cases h0 : α 0 <;> cases h1 : α 1 <;> cases h2 : α 2 <;> simp_all
  simp only [rss3BitSecret, aby3BoolMulShare, rss3PartyView, Fin.reduceAdd, hα2]
  exact (by decide : ∀ a0 a1 a2 b0 b1 b2 c0 c1 : Bool,
    xor (xor (xor (aby3BoolMulLocal (a0, a1) (b0, b1)) c0)
      (xor (aby3BoolMulLocal (a1, a2) (b1, b2)) c1))
      (xor (aby3BoolMulLocal (a2, a0) (b2, b0)) (xor c0 c1)) =
    (xor (xor a0 a1) a2 && xor (xor b0 b1) b2)) _ _ _ _ _ _ _ _
/-- 3PC RSS carry sharing sequence of `aby3RippleAdd` using carry zero-sharings `α`. -/
@[expose] def aby3RippleCarryShare {k : ℕ} (A B : RSS3 (Fin k → Bool))
    (α : Fin k → RSS3 Bool) : ℕ → RSS3 Bool
  | 0 => fun _ => false
  | n + 1 => if h : n < k then
      let c := aby3RippleCarryShare A B α n; let j : Fin k := ⟨n, h⟩
      fun i => xor (aby3BoolMulShare (fun p => xor (A p j) (c p))
        (fun p => xor (B p j) (c p)) (α j) i) (c i)
    else fun _ => false
/-- `k`-bit 3PC RSS ripple-carry adder output sharing with carry zero-sharings `α` and output
refresh zero-sharing `β`. -/
@[expose] def aby3RippleAddShare {k : ℕ} (A B : RSS3 (Fin k → Bool))
    (α : Fin k → RSS3 Bool) (β : RSS3 (Fin k → Bool)) : RSS3 (Fin k → Bool) :=
  fun i j => xor (xor (xor (A i j) (B i j)) (aby3RippleCarryShare A B α j.1 i)) (β i j)
private theorem rss3BitSecret_aby3RippleCarryShare {k : ℕ} (A B : RSS3 (Fin k → Bool))
    (α : Fin k → RSS3 Bool) (hα : ∀ j, rss3BitSecret (α j) = false) :
    ∀ n ≤ k, rss3BitSecret (aby3RippleCarryShare A B α n) =
      rippleCarry (rss3BoolSecret A) (rss3BoolSecret B) n
  | 0, _ => rfl
  | n + 1, hn => by
    have hlt : n < k := by omega
    have ih := rss3BitSecret_aby3RippleCarryShare A B α hα n (by omega)
    simp only [aby3RippleCarryShare, hlt, ↓reduceDIte, rippleCarry, rippleCarryAux]
    let c := aby3RippleCarryShare A B α n
    have hx : ∀ u v : RSS3 Bool,
        rss3BitSecret (fun i => xor (u i) (v i)) = xor (rss3BitSecret u) (rss3BitSecret v) :=
      fun u v => by
        simp only [rss3BitSecret]
        cases u 0 <;> cases u 1 <;> cases u 2 <;> cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl
    rw [hx, aby3BoolMul_correct _ _ (α ⟨n, hlt⟩) (hα ⟨n, hlt⟩),
      hx (fun i => A i ⟨n, hlt⟩) c, hx (fun i => B i ⟨n, hlt⟩) c, ih]; rfl
/-- **3PC RSS Ripple-Carry Adder Correctness**. -/
theorem aby3RippleAdd_correct {k : ℕ} (A B : RSS3 (Fin k → Bool))
    (α : Fin k → RSS3 Bool) (β : RSS3 (Fin k → Bool))
    (hα : ∀ j, rss3BitSecret (α j) = false) (hβ : rss3BoolSecret β = fun _ => false) :
    rss3BoolSecret (aby3RippleAddShare A B α β) =
      rippleAdd (rss3BoolSecret A) (rss3BoolSecret B) := by
  ext j
  have hβj : xor (xor (β 0 j) (β 1 j)) (β 2 j) = false := congrFun hβ j
  have hd2 : β 2 j = xor (β 0 j) (β 1 j) := by
    cases h0 : β 0 j <;> cases h1 : β 1 j <;> cases h2 : β 2 j <;> simp_all
  simp only [rss3BoolSecret, aby3RippleAddShare, rippleAdd]
  rw [← rss3BitSecret_aby3RippleCarryShare A B α hα j.1 (le_of_lt j.2), hd2]
  simp only [rss3BitSecret]
  exact (by decide : ∀ a0 a1 a2 b0 b1 b2 c0 c1 c2 d0 d1 : Bool,
    xor (xor (xor (xor (xor a0 b0) c0) d0) (xor (xor (xor a1 b1) c1) d1))
      (xor (xor (xor a2 b2) c2) (xor d0 d1)) =
    xor (xor (xor (xor a0 a1) a2) (xor (xor b0 b1) b2)) (xor (xor c0 c1) c2))
    _ _ _ _ _ _ _ _ _ (β 0 j) (β 1 j)
/-- ABY3 `A2B` sharing: splits `x = (x₀ + x₁) + x₂` into two `RSS3 (Fin k → Bool)` sharings
and evaluates `aby3RippleAddShare`. -/
@[expose] def aby3A2BShare {k : ℕ} (x : RSS3 (ZMod (2 ^ k))) (m : Fin k → Bool)
    (α : Fin k → RSS3 Bool) (β : RSS3 (Fin k → Bool)) : RSS3 (Fin k → Bool) :=
  aby3RippleAddShare (fun i => match i with
      | 0 => m | 1 => bitVecXor (zmodToBits (x 0 + x 1)) m | 2 => fun _ => false)
    (fun i => match i with | 0 => fun _ => false | 1 => fun _ => false | 2 => zmodToBits (x 2)) α β
/-- **ABY3 `A2B` Correctness**: `aby3A2BShare` produces an `RSS3 (Fin k → Bool)` sharing of
`zmodToBits (rss3Secret x)`. -/
theorem aby3A2B_correct {k : ℕ} (x : RSS3 (ZMod (2 ^ k))) (m : Fin k → Bool)
    (α : Fin k → RSS3 Bool) (β : RSS3 (Fin k → Bool))
    (hα : ∀ j, rss3BitSecret (α j) = false) (hβ : rss3BoolSecret β = fun _ => false) :
    rss3BoolSecret (aby3A2BShare x m α β) = zmodToBits (rss3Secret x) := by
  let A : RSS3 (Fin k → Bool) := fun i => match i with
    | 0 => m | 1 => bitVecXor (zmodToBits (x 0 + x 1)) m | 2 => fun _ => false
  let B : RSS3 (Fin k → Bool) := fun i => match i with
    | 0 => fun _ => false | 1 => fun _ => false | 2 => zmodToBits (x 2)
  have hA : rss3BoolSecret A = zmodToBits (x 0 + x 1) := by
    ext j; simp only [rss3BoolSecret, A, bitVecXor]
    cases m j <;> cases zmodToBits (x 0 + x 1) j <;> rfl
  have hB : rss3BoolSecret B = zmodToBits (x 2) := by
    ext j; simp only [rss3BoolSecret, B]; cases zmodToBits (x 2) j <;> rfl
  rw [aby3A2BShare, aby3RippleAdd_correct A B α β hα hβ, hA, hB, ← zmodToBits_bitsToZMod
    (rippleAdd _ _), bitsToZMod_rippleAdd, bitsToZMod_zmodToBits, bitsToZMod_zmodToBits, rss3Secret]

private def aby3ReshareBitTuple (l0 l1 l2 : Bool) (i : Fin 3) :
    (Bool × Bool × Bool) ≃ (Bool × Bool) × Bool where
  toFun := fun (c0, c1, c2) =>
    ((xor (xor l0 c0) c1, xor (xor l1 c1) c2), match i with | 0 => c0 | 1 => c1 | 2 => c2)
  invFun := fun ((z0, z1), ci) =>
    let z2 := xor (xor z0 z1) (xor (xor l0 l1) l2)
    match i with
    | 0 => (ci, xor (xor l0 ci) z0, xor (xor l1 (xor (xor l0 ci) z0)) z1)
    | 1 => (xor (xor l2 (xor (xor l1 ci) z1)) z2, ci, xor (xor l1 ci) z1)
    | 2 => (xor (xor l2 ci) z2, xor (xor l0 (xor (xor l2 ci) z2)) z0, ci)
  left_inv := fun (c0, c1, c2) => by fin_cases i <;> revert l0 l1 l2 c0 c1 c2 <;> decide
  right_inv := fun ((z0, z1), ci) => by fin_cases i <;> revert l0 l1 l2 z0 z1 ci <;> decide
private def aby3ReshareBitVecEquiv {k : ℕ} (loc : Fin 3 → Fin k → Bool) (i : Fin 3) :
    (Fin 3 → Fin k → Bool) ≃ ((Fin k → Bool) × (Fin k → Bool)) × (Fin k → Bool) where
  toFun c :=
    ((bitVecXor (bitVecXor (loc 0) (c 0)) (c 1), bitVecXor (bitVecXor (loc 1) (c 1)) (c 2)), c i)
  invFun p := fun q l =>
    let t := (aby3ReshareBitTuple (loc 0 l) (loc 1 l) (loc 2 l) i).symm ((p.1.1 l, p.1.2 l), p.2 l)
    match q with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2
  left_inv c := by
    funext q l
    have h := (aby3ReshareBitTuple (loc 0 l) (loc 1 l) (loc 2 l) i).left_inv (c 0 l, c 1 l, c 2 l)
    fin_cases i <;> fin_cases q <;> first
      | exact congrArg Prod.fst h | exact congrArg (Prod.fst ∘ Prod.snd) h
      | exact congrArg (Prod.snd ∘ Prod.snd) h
  right_inv := fun ⟨⟨z0, z1⟩, ci⟩ => by
    have hr := fun l =>
      (aby3ReshareBitTuple (loc 0 l) (loc 1 l) (loc 2 l) i).right_inv ((z0 l, z1 l), ci l)
    refine Prod.ext (Prod.ext (funext fun l => congrArg (Prod.fst ∘ Prod.fst) (hr l))
      (funext fun l => congrArg (Prod.snd ∘ Prod.fst) (hr l))) (funext fun l => ?_)
    have h := congrArg Prod.snd (hr l); fin_cases i <;> exact h
/-- Party `i`'s `k`-gate carry transcript `(c_i j, c_{i+1} j, w j (i+1))` in `aby3RippleAdd`. -/
@[expose] def aby3RippleCarryView {k : ℕ} (A B : RSS3 (Fin k → Bool)) (i : Fin 3)
    (c : Fin 3 → Fin k → Bool) (j : Fin k) : Bool × Bool × Bool :=
  let α : Fin k → RSS3 Bool := fun l p => xor (c p l) (c (p + 1) l)
  let car := aby3RippleCarryShare A B α j.1
  let w := aby3BoolMulShare (fun p => xor (A p j) (car p)) (fun p => xor (B p j) (car p)) (α j)
  (c i j, c (i + 1) j, w (i + 1))
private def aby3RippleCarryInvAux {k : ℕ} (A B : RSS3 (Fin k → Bool)) (i : Fin 3)
    (t : Fin k → Bool × Bool × Bool) : (n : ℕ) → (Fin 3 → Fin k → Bool) × RSS3 Bool
  | 0 => (fun _ _ => false, fun _ => false)
  | n + 1 =>
    let prev := aby3RippleCarryInvAux A B i t n
    if h : n < k then
      let j : Fin k := ⟨n, h⟩; let car := prev.2
      let locNext := aby3BoolMulLocal
        (xor (A (i + 1) j) (car (i + 1)), xor (A (i + 2) j) (car (i + 2)))
        (xor (B (i + 1) j) (car (i + 1)), xor (B (i + 2) j) (car (i + 2)))
      let cNew : Fin 3 → Fin k → Bool := fun p l =>
        if l = j then
          if p = i then (t j).1 else if p = i + 1 then (t j).2.1
          else xor (xor (t j).2.2 locNext) (t j).2.1
        else prev.1 p l
      let w := aby3BoolMulShare (fun p => xor (A p j) (car p)) (fun p => xor (B p j) (car p))
        (fun p => xor (cNew p j) (cNew (p + 1) j))
      (cNew, fun p => xor (w p) (car p))
    else prev
private theorem aby3RippleCarryShare_congr {k : ℕ} (A B : RSS3 (Fin k → Bool))
    (α₁ α₂ : Fin k → RSS3 Bool) (n : ℕ) (h : ∀ j : Fin k, j.1 < n → α₁ j = α₂ j) :
    aby3RippleCarryShare A B α₁ n = aby3RippleCarryShare A B α₂ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [aby3RippleCarryShare]; split_ifs with hn
    · rw [ih (fun j hj => h j (by omega)), h ⟨n, hn⟩ (Nat.lt_succ_self n)]
    · rfl
private theorem aby3RippleCarryInv_left {k : ℕ} (A B : RSS3 (Fin k → Bool)) (i : Fin 3)
    (c : Fin 3 → Fin k → Bool) : ∀ n ≤ k,
      (∀ p : Fin 3, ∀ j : Fin k, j.1 < n →
        (aby3RippleCarryInvAux A B i (aby3RippleCarryView A B i c) n).1 p j = c p j) ∧
      (aby3RippleCarryInvAux A B i (aby3RippleCarryView A B i c) n).2 =
        aby3RippleCarryShare A B (fun l p => xor (c p l) (c (p + 1) l)) n
  | 0, _ => ⟨fun _ _ hj => by omega, rfl⟩
  | n + 1, hn => by
    have hlt : n < k := by omega
    obtain ⟨ihc, ihcar⟩ := aby3RippleCarryInv_left A B i c n (by omega)
    have hcEq : ∀ p : Fin 3,
        (aby3RippleCarryInvAux A B i (aby3RippleCarryView A B i c) (n + 1)).1 p ⟨n, hlt⟩ =
          c p ⟨n, hlt⟩ := fun p => by
      simp only [aby3RippleCarryInvAux, hlt, ↓reduceDIte, ↓reduceIte, ihcar, aby3RippleCarryView,
        aby3BoolMulShare, rss3PartyView]
      by_cases hp0 : p = i
      · subst hp0; simp
      · by_cases hp1 : p = i + 1
        · subst hp1; simp [hp0]
        · have hp2 : p = i + 2 := by fin_cases i <;> fin_cases p <;> simp_all
          have hidx : (i + 1 : Fin 3) + 1 = i + 2 := by fin_cases i <;> decide
          subst hp2; simp only [hp0, hp1, ↓reduceIte, hidx]
          cases aby3BoolMulLocal _ _ <;> cases c (i + 1) ⟨n, hlt⟩ <;>
            cases c (i + 2) ⟨n, hlt⟩ <;> rfl
    refine ⟨fun p l hl => ?_, ?_⟩
    · by_cases hlj : l = ⟨n, hlt⟩
      · subst hlj; exact hcEq p
      · simp only [aby3RippleCarryInvAux, hlt, ↓reduceDIte, hlj, ↓reduceIte]
        exact ihc p l (by have : l.1 ≠ n := fun h => hlj (Fin.ext h); omega)
    · simp only [aby3RippleCarryInvAux, hlt, ↓reduceDIte, ihcar] at hcEq
      simp only [aby3RippleCarryInvAux, hlt, ↓reduceDIte, aby3RippleCarryShare, ihcar]
      funext p; congr 2; funext q; exact congrArg₂ xor (hcEq q) (hcEq (q + 1))
private theorem aby3RippleCarryInv_right {k : ℕ} (A B : RSS3 (Fin k → Bool)) (i : Fin 3)
    (t : Fin k → Bool × Bool × Bool) : ∀ n ≤ k,
      let c := (aby3RippleCarryInvAux A B i t n).1
      (∀ j : Fin k, j.1 < n → aby3RippleCarryView A B i c j = t j) ∧
      (aby3RippleCarryInvAux A B i t n).2 =
        aby3RippleCarryShare A B (fun l p => xor (c p l) (c (p + 1) l)) n
  | 0, _ => ⟨fun _ hj => by omega, rfl⟩
  | n + 1, hn => by
    have hlt : n < k := by omega
    obtain ⟨iht, ihcar⟩ := aby3RippleCarryInv_right A B i t n (by omega)
    let cPrev := (aby3RippleCarryInvAux A B i t n).1
    let cCur := (aby3RippleCarryInvAux A B i t (n + 1)).1
    have hagree : ∀ l : Fin k, l.1 < n → ∀ p, cCur p l = cPrev p l := fun l hl p => by
      have hne : l ≠ ⟨n, hlt⟩ := fun h => by subst h; exact Nat.lt_irrefl n hl
      simp [cCur, cPrev, aby3RippleCarryInvAux, hlt, hne]
    have hcarPrev : aby3RippleCarryShare A B (fun l p => xor (cCur p l) (cCur (p + 1) l)) n =
        (aby3RippleCarryInvAux A B i t n).2 := by
      rw [ihcar]; refine aby3RippleCarryShare_congr A B _ _ n fun l hl => ?_
      funext p; rw [hagree l hl p, hagree l hl (p + 1)]
    refine ⟨fun l hl => ?_, ?_⟩
    · by_cases hlj : l = ⟨n, hlt⟩
      · subst hlj; change aby3RippleCarryView A B i cCur ⟨n, hlt⟩ = t ⟨n, hlt⟩
        have ⟨hne1, hne2, hne21, hidx⟩ : i + 1 ≠ i ∧ i + 2 ≠ i ∧ i + 2 ≠ i + 1 ∧
            (i + 1 : Fin 3) + 1 = i + 2 := by fin_cases i <;> decide
        let loc := aby3BoolMulLocal
          (xor (A (i + 1) ⟨n, hlt⟩) ((aby3RippleCarryInvAux A B i t n).2 (i + 1)),
           xor (A (i + 2) ⟨n, hlt⟩) ((aby3RippleCarryInvAux A B i t n).2 (i + 2)))
          (xor (B (i + 1) ⟨n, hlt⟩) ((aby3RippleCarryInvAux A B i t n).2 (i + 1)),
           xor (B (i + 2) ⟨n, hlt⟩) ((aby3RippleCarryInvAux A B i t n).2 (i + 2)))
        have hc0 : cCur i ⟨n, hlt⟩ = (t ⟨n, hlt⟩).1 := by simp [cCur, aby3RippleCarryInvAux, hlt]
        have hc1 : cCur (i + 1) ⟨n, hlt⟩ = (t ⟨n, hlt⟩).2.1 := by
          simp [cCur, aby3RippleCarryInvAux, hlt, hne1]
        have hc2 : cCur (i + 2) ⟨n, hlt⟩ = xor (xor (t ⟨n, hlt⟩).2.2 loc) (t ⟨n, hlt⟩).2.1 := by
          simp [cCur, aby3RippleCarryInvAux, hlt, hne2, hne21, loc]
        simp only [aby3RippleCarryView, hcarPrev, aby3BoolMulShare, rss3PartyView, hidx,
          hc0, hc1, hc2]
        refine Prod.ext rfl (Prod.ext rfl ?_)
        dsimp only [loc]
        cases aby3BoolMulLocal _ _ <;> cases (t ⟨n, hlt⟩).2.1 <;> cases (t ⟨n, hlt⟩).2.2 <;> rfl
      · have hl' : l.1 < n := by have : l.1 ≠ n := fun h => hlj (Fin.ext h); omega
        have hcarL : aby3RippleCarryShare A B (fun q p => xor (cCur p q) (cCur (p + 1) q)) l.1 =
            aby3RippleCarryShare A B (fun q p => xor (cPrev p q) (cPrev (p + 1) q)) l.1 :=
          aby3RippleCarryShare_congr A B _ _ l.1 fun q hq => by
            funext p; rw [hagree q (by omega) p, hagree q (by omega) (p + 1)]
        rw [show aby3RippleCarryView A B i cCur l = aby3RippleCarryView A B i cPrev l by
          simp only [aby3RippleCarryView, hcarL, aby3BoolMulShare]
          rw [hagree l hl' i, hagree l hl' (i + 1), hagree l hl' (i + 1 + 1)]]
        exact iht l hl'
    · dsimp only [cCur] at hcarPrev
      simp only [aby3RippleCarryShare, hlt, ↓reduceDIte, hcarPrev]
      simp only [aby3RippleCarryInvAux, hlt, ↓reduceDIte]
private def aby3RippleCarryEquiv {k : ℕ} (A B : RSS3 (Fin k → Bool)) (i : Fin 3) :
    (Fin 3 → Fin k → Bool) ≃ (Fin k → Bool × Bool × Bool) where
  toFun := aby3RippleCarryView A B i
  invFun t := (aby3RippleCarryInvAux A B i t k).1
  left_inv c := funext fun p => funext fun j => (aby3RippleCarryInv_left A B i c k le_rfl).1 p j j.2
  right_inv t := funext fun j => (aby3RippleCarryInv_right A B i t k le_rfl).1 j j.2

/-- **ABY3 `aby3RippleAdd` 1-Privacy**: party `i`'s complete carry transcript and refresh coin
paired with the output sharing equal independent uniform simulator coins paired with a fresh
uniform `RSS3 (Fin k → Bool)` sharing of `rippleAdd`. -/
theorem aby3RippleAdd_one_private {k : ℕ} (A B : RSS3 (Fin k → Bool)) (i : Fin 3) :
    let outOf : (Fin 3 → Fin k → Bool) × (Fin 3 → Fin k → Bool) → RSS3 (Fin k → Bool) :=
      fun ⟨c, d⟩ => aby3RippleAddShare A B (fun j p => xor (c p j) (c (p + 1) j))
        (fun p => bitVecXor (d p) (d (p + 1)))
    ((PMF.uniformOfFintype ((Fin 3 → Fin k → Bool) × (Fin 3 → Fin k → Bool))).map fun ⟨c, d⟩ =>
        ((aby3RippleCarryView A B i c, d i), outOf (c, d))) =
    (PMF.uniformOfFintype ((Fin k → Bool × Bool × Bool) × (Fin k → Bool) ×
        ((Fin k → Bool) × (Fin k → Bool)))).map fun ⟨t, di, op⟩ =>
      ((t, di), rss3BoolShareOfPair (rippleAdd (rss3BoolSecret A) (rss3BoolSecret B)) op) := by
  intro outOf
  let rawOf (c : Fin 3 → Fin k → Bool) : RSS3 (Fin k → Bool) :=
    fun p j => xor (xor (A p j) (B p j))
      (aby3RippleCarryShare A B (fun l q => xor (c q l) (c (q + 1) l)) j.1 p)
  have hrawSec : ∀ c, rss3BoolSecret (rawOf c) = rippleAdd (rss3BoolSecret A) (rss3BoolSecret B) :=
    fun c => by
      have hα : ∀ j, rss3BitSecret (fun p => xor (c p j) (c (p + 1) j)) = false := fun j => by
        simp only [rss3BitSecret, Fin.reduceAdd]
        cases c 0 j <;> cases c 1 j <;> cases c 2 j <;> rfl
      rw [← aby3RippleAdd_correct A B (fun j p => xor (c p j) (c (p + 1) j))
        (fun _ _ => false) hα rfl]
      congr 1; funext p j; simp [aby3RippleAddShare, rawOf]
  let fullEq : ((Fin 3 → Fin k → Bool) × (Fin 3 → Fin k → Bool)) ≃
      (Fin k → Bool × Bool × Bool) × (Fin k → Bool) × ((Fin k → Bool) × (Fin k → Bool)) :=
    ⟨fun ⟨c, d⟩ =>
       let e := aby3ReshareBitVecEquiv (rawOf c) i d; (aby3RippleCarryEquiv A B i c, e.2, e.1),
     fun ⟨t, di, op⟩ => let c := (aby3RippleCarryEquiv A B i).symm t
       (c, (aby3ReshareBitVecEquiv (rawOf c) i).symm (op, di)),
     fun ⟨_, _⟩ => by simp, fun ⟨_, _, _⟩ => by simp⟩
  rw [← PMF.uniformOfFintype_map_equiv fullEq, PMF.map_comp]
  congr 1; funext ⟨c, d⟩; refine Prod.ext rfl ?_; have hsec := hrawSec c; ext p j; fin_cases p
  · simp [outOf, aby3RippleAddShare, fullEq, aby3ReshareBitVecEquiv, rss3BoolShareOfPair,
      bitVecXor, rawOf]
  · simp [outOf, aby3RippleAddShare, fullEq, aby3ReshareBitVecEquiv, rss3BoolShareOfPair,
      bitVecXor, rawOf]
  · simp only [outOf, aby3RippleAddShare, fullEq, aby3ReshareBitVecEquiv, bitVecXor,
      Equiv.coe_fn_mk]
    rw [← hsec]; simp only [rawOf]
    exact (by decide : ∀ u0 u1 u2 d0 d1 d2 : Bool,
      xor u2 (xor d2 d0) = xor (xor (xor (xor u0 d0) d1) (xor (xor u1 d1) d2))
        (xor (xor u0 u1) u2)) _ _ _ (d 0 j) (d 1 j) (d 2 j)
/-- **ABY3 `A2B` 1-Privacy**: party `i`'s full `A2B` transcript (mask share, all `k` carry-gate
triples, and output refresh coin) paired with the output sharing equal independent uniform
simulator coins paired with a fresh `RSS3 (Fin k → Bool)` sharing of `zmodToBits (rss3Secret x)`.
-/
theorem aby3A2B_one_private {k : ℕ} (x : RSS3 (ZMod (2 ^ k))) (i : Fin 3) :
    let mVis : (Fin k → Bool) → Fin k → Bool := fun m => match i with
      | 0 => m | 1 => bitVecXor (zmodToBits (x 0 + x 1)) m | 2 => m
    let Aof (m : Fin k → Bool) : RSS3 (Fin k → Bool) := fun p => match p with
      | 0 => m | 1 => bitVecXor (zmodToBits (x 0 + x 1)) m | 2 => fun _ => false
    let B : RSS3 (Fin k → Bool) := fun p => match p with
      | 0 => fun _ => false | 1 => fun _ => false | 2 => zmodToBits (x 2)
    ((PMF.uniformOfFintype ((Fin k → Bool) × (Fin 3 → Fin k → Bool) ×
        (Fin 3 → Fin k → Bool))).map fun ⟨m, c, d⟩ =>
        ((mVis m, aby3RippleCarryView (Aof m) B i c, d i),
          aby3A2BShare x m (fun j p => xor (c p j) (c (p + 1) j))
            (fun p => bitVecXor (d p) (d (p + 1))))) =
    (PMF.uniformOfFintype ((Fin k → Bool) × (Fin k → Bool × Bool × Bool) × (Fin k → Bool) ×
        ((Fin k → Bool) × (Fin k → Bool)))).map fun ⟨mv, t, di, op⟩ =>
      ((mv, t, di), rss3BoolShareOfPair (zmodToBits (rss3Secret x)) op) := by
  intro mVis Aof B
  let hmEquiv : (Fin k → Bool) ≃ (Fin k → Bool) := match i with
    | 0 => Equiv.refl _ | 2 => Equiv.refl _
    | 1 => ⟨bitVecXor (zmodToBits (x 0 + x 1)), bitVecXor (zmodToBits (x 0 + x 1)),
        fun m => funext fun j => by
          simp only [bitVecXor]; cases zmodToBits (x 0 + x 1) j <;> cases m j <;> rfl,
        fun s => funext fun j => by
          simp only [bitVecXor]; cases zmodToBits (x 0 + x 1) j <;> cases s j <;> rfl⟩
  have hmVis : ∀ m, mVis m = hmEquiv m := fun m => by fin_cases i <;> rfl
  have hrip : ∀ m,
      ((PMF.uniformOfFintype ((Fin 3 → Fin k → Bool) × (Fin 3 → Fin k → Bool))).map fun ⟨c, d⟩ =>
          ((mVis m, aby3RippleCarryView (Aof m) B i c, d i),
            aby3A2BShare x m (fun j p => xor (c p j) (c (p + 1) j))
              (fun p => bitVecXor (d p) (d (p + 1))))) =
      (PMF.uniformOfFintype ((Fin k → Bool × Bool × Bool) × (Fin k → Bool) ×
          ((Fin k → Bool) × (Fin k → Bool)))).map fun ⟨t, di, op⟩ =>
        ((mVis m, t, di), rss3BoolShareOfPair (zmodToBits (rss3Secret x)) op) := fun m => by
    have hsec : rippleAdd (rss3BoolSecret (Aof m)) (rss3BoolSecret B) =
        zmodToBits (rss3Secret x) :=
      (aby3RippleAdd_correct (Aof m) B (fun _ _ => false) (fun _ _ => false)
        (fun _ => rfl) rfl).symm.trans
        (aby3A2B_correct x m (fun _ _ => false) (fun _ _ => false) (fun _ => rfl) rfl)
    simpa only [PMF.map_comp, Function.comp_def, hsec, aby3A2BShare, Aof, B] using congrArg
      (PMF.map fun p : ((Fin k → Bool × Bool × Bool) × (Fin k → Bool)) × RSS3 (Fin k → Bool) =>
        ((mVis m, p.1.1, p.1.2), p.2)) (aby3RippleAdd_one_private (Aof m) B i)
  rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
  trans (PMF.uniformOfFintype (Fin k → Bool)).bind fun m =>
      (PMF.uniformOfFintype ((Fin k → Bool × Bool × Bool) × (Fin k → Bool) ×
        ((Fin k → Bool) × (Fin k → Bool)))).map fun ⟨t, di, op⟩ =>
        ((hmEquiv m, t, di), rss3BoolShareOfPair (zmodToBits (rss3Secret x)) op)
  · congr 1; funext m; rw [PMF.map_comp, ← hmVis m]; exact hrip m
  · conv_rhs => rw [← PMF.uniformOfFintype_prod, PMF.map_bind,
      ← PMF.uniformOfFintype_map_equiv hmEquiv, PMF.bind_map]
    congr 1; funext m; simp only [Function.comp_apply, PMF.map_comp]; rfl

/-! ## Section 6: Yao ↔ Binary (`aby3Y2B`, `aby3B2Y`), Round-Trips, and Concrete Witness -/

/-- A 3-party Yao garbled wire-label sharing of a `k`-bit value with point-and-permute bits. -/
structure YShare3 (k : ℕ) (L : Type*) where
  /-- Pair of wire labels `(lbl j false, lbl j true)` for each bit `j`. -/
  lbl : Fin k → Bool → L
  /-- Point-and-permute color masks `perm j` known to garblers `P₀, P₁`. -/
  perm : Fin k → Bool
  /-- Active wire labels with point-and-permute color bits known to evaluator `P₂`. -/
  active : Fin k → L × Bool
/-- Validity invariant of a `YShare3 k L` encoding `x : Fin k → Bool`. -/
@[expose] def YShare3.Valid {k : ℕ} {L : Type*} (y : YShare3 k L) (x : Fin k → Bool) : Prop :=
  ∀ j : Fin k, y.active j = (y.lbl j (x j), xor (y.perm j) (x j))
/-- Zero-communication point-and-permute `Y2B` color-bit extraction. -/
@[expose] def aby3Y2BExtract {k : ℕ} {L : Type*} (y : YShare3 k L) :
    (Fin k → Bool) × (Fin k → Bool) := (y.perm, fun j => (y.active j).2)

/-- **Zero-Communication `aby3Y2B` Extraction Correctness**: `perm ⊕ color = x`. -/
theorem aby3Y2BExtract_correct {k : ℕ} {L : Type*} {y : YShare3 k L} {x : Fin k → Bool}
    (hv : y.Valid x) : bitVecXor (aby3Y2BExtract y).1 (aby3Y2BExtract y).2 = x := by
  ext j; simp only [bitVecXor, aby3Y2BExtract, hv j]; cases y.perm j <;> cases x j <;> rfl
/-- Zero-communication `noOracleSpec` protocol for `aby3Y2B` (empty schedule `[]`): garblers output
`perm`, evaluator outputs `fun j => (active j).2`. -/
@[expose] def aby3Y2BProtocol (k : ℕ) (L : Type) : Protocol 3 noOracleSpec []
    (fun i => match i with | 0 => Fin k → Bool | 1 => Fin k → Bool | 2 => Fin k → L × Bool)
    (fun _ => Unit) (fun _ => Fin k → Bool) where
  sampleCoins _ := pure ()
  steps := .done fun i (xi, _) => match i, xi with
    | 0, perm => perm | 1, perm => perm | 2, active => fun j => (active j).2
/-- **`aby3Y2B` 1-Privacy** (zero-comm): `aby3Y2BProtocol` has exact
`PerfectSemiHonestPrivateLe 1`. -/
theorem aby3Y2B_one_private (k : ℕ) (L : Type) :
    PerfectSemiHonestPrivateLe 1 (aby3Y2BProtocol k L) noOracleWorld
      (Functionality.ofDeterministic fun inp i => match i, inp i with
        | 0, perm => perm | 1, perm => perm | 2, active => fun j => (active j).2)
      (fun _ xI _ => pure fun j => ⟨xI j, (), ()⟩) := by
  have hpi : ProbComp.eval (OracleComp.pi (fun _ : Fin 3 => (pure () : ProbComp Unit))) =
      PMF.pure (fun _ => ()) := by
    ext f; rw [show f = fun _ => () from funext fun _ => rfl, PMF.pure_apply_self]
    have := (ProbComp.eval (OracleComp.pi (fun _ : Fin 3 => (pure () : ProbComp Unit)))).tsum_coe
    simp only [tsum_fintype, Fintype.sum_unique] at this; exact this
  refine perfectSemiHonestPrivateLe_of_deterministic 1 _ _ _ _ (fun _ _ x => ?_) (fun x r hr => ?_)
  · simp [Protocol.evalWith_eq, aby3Y2BProtocol, hpi, Steps.evalWith_done]; rfl
  · simp only [Protocol.evalWith_eq, aby3Y2BProtocol, hpi, Steps.evalWith_done, PMF.pure_bind,
      PMF.pure_map, PMF.mem_support_pure_iff] at hr
    subst hr; funext i; fin_cases i <;> rfl
/-- Uniformity of the evaluator's extracted color bits `perm ⊕ x` under uniform `perm`. -/
theorem aby3Y2BExtract_color_uniform {k : ℕ} (x : Fin k → Bool) :
    (PMF.uniformOfFintype (Fin k → Bool)).map (fun perm => bitVecXor perm x) =
      PMF.uniformOfFintype (Fin k → Bool) :=
  PMF.uniformOfFintype_map_equiv
    { toFun := fun p => bitVecXor p x, invFun := fun p => bitVecXor p x
      left_inv := fun p => funext fun j => by simp only [bitVecXor]; cases p j <;> cases x j <;> rfl
      right_inv := fun p => funext fun j => by
        simp only [bitVecXor]; cases p j <;> cases x j <;> rfl }
/-- One-time-pad masking on tagged wire labels `L × Bool`. -/
@[expose] def maskLabel {L : Type*} [Add L] (x p : L × Bool) : L × Bool := (x.1 + p.1, xor x.2 p.2)
/-- Unmasking on tagged wire labels `L × Bool`. -/
@[expose] def unmaskLabel {L : Type*} [Sub L] (y p : L × Bool) : L × Bool :=
  (y.1 - p.1, xor y.2 p.2)
@[simp] theorem unmaskLabel_maskLabel {L : Type*} [AddCommGroup L] (x p : L × Bool) :
    unmaskLabel (maskLabel x p) p = x := by
  rcases x with ⟨_, xb⟩; rcases p with ⟨_, pb⟩
  refine Prod.ext (by simp [unmaskLabel, maskLabel]) ?_
  simp only [unmaskLabel, maskLabel]; cases xb <;> cases pb <;> rfl
/-- Schedule for `aby3B2YProtocol`: 3-party information-theoretic OT label transfer (`0 → 1`,
`0 → 2`, `1 → 2`), requiring zero base OTs. -/
@[expose] def aby3B2YSchedule (k : ℕ) (L : Type) : Schedule 3 noOracleSpec :=
  [.message 0 1 (Fin k → Bool → L × Bool), .message 0 2 (Fin k → Bool → L × Bool),
   .message 1 2 (Fin k → L × Bool)]
/-- Input type for `aby3B2YProtocol`. -/
abbrev aby3B2YIn (k : ℕ) (L : Type) : Fin 3 → Type
  | 0 => ((Fin k → Bool) × (Fin k → Bool)) × ((Fin k → Bool → L) × (Fin k → Bool))
  | 1 => (Fin k → Bool) × (Fin k → Bool) | 2 => (Fin k → Bool) × (Fin k → Bool)
/-- Coin type for `aby3B2YProtocol`. -/
abbrev aby3B2YCoins (k : ℕ) (L : Type) : Fin 3 → Type
  | 0 => Fin k → Bool → L × Bool | 1 => Unit | 2 => Unit
/-- Output type for `aby3B2YProtocol`. -/
abbrev aby3B2YOut (k : ℕ) (L : Type) : Fin 3 → Type
  | 0 => Unit | 1 => Unit | 2 => Fin k → L × Bool
/-- 3PC `noOracleSpec` protocol for `aby3B2Y` (3-party information-theoretic OT label transfer). -/
@[expose] noncomputable def aby3B2YProtocol (k : ℕ) (L : Type) [AddCommGroup L] [Fintype L] :
    Protocol 3 noOracleSpec (aby3B2YSchedule k L) (aby3B2YIn k L) (aby3B2YCoins k L)
      (aby3B2YOut k L) where
  sampleCoins
    | 0 => ProbComp.uniform (Fin k → Bool → L × Bool)
    | 1 => ProbComp.uniform Unit | 2 => ProbComp.uniform Unit
  steps := .message (sender := 0) (receiver := 1)
      (fun (((b0, b1), (lbl, perm)), pad) j d =>
        let bit := xor (b1 j) (xor (b0 j) d); maskLabel (lbl j bit, xor (perm j) bit) (pad j d)) <|
    .message (sender := 0) (receiver := 2) (fun ((_, pad), _) => pad) <|
    .message (sender := 1) (receiver := 2) (fun ((((_, b2), _), ct), _) j => ct rfl j (b2 j)) <|
    .done fun i st => match i, st with
      | 0, _ => () | 1, _ => ()
      | 2, (((((b2, _), _), _), pad), selCt) =>
        fun j => unmaskLabel (selCt rfl j) (pad rfl j (b2 j))
/-- Deterministic ideal output of `aby3B2YProtocol`. -/
@[expose] def aby3B2YIdealOut (k : ℕ) (L : Type) (inp : (i : Fin 3) → aby3B2YIn k L i) :
    (i : Fin 3) → aby3B2YOut k L i
  | 0 => () | 1 => ()
  | 2 => let ((b0, b1), (lbl, perm)) := inp 0; let (_, b2) := inp 1
    fun j => let bit := xor (b1 j) (xor (b0 j) (b2 j)); (lbl j bit, xor (perm j) bit)
/-- **`aby3B2Y` Exact Correctness**: evaluator `P₂` recovers exact valid `YShare3` active labels. -/
theorem aby3B2Y_correct {k : ℕ} {L : Type} [AddCommGroup L] [Fintype L]
    (b : RSS3 (Fin k → Bool)) (lbl : Fin k → Bool → L) (perm : Fin k → Bool)
    (r : (i : Fin 3) → aby3B2YCoins k L i) :
    let inp : (i : Fin 3) → aby3B2YIn k L i := fun i => match i with
      | 0 => (rss3PartyView 0 b, (lbl, perm)) | 1 => rss3PartyView 1 b | 2 => rss3PartyView 2 b
    YShare3.Valid ⟨lbl, perm, protocolOutDet (aby3B2YProtocol k L) inp r 2⟩ (rss3BoolSecret b) := by
  intro inp j
  simp only [protocolOutDet, Protocol.outputOfView, protocolViewDet, aby3B2YProtocol, stepsExecDet,
    Steps.outputAt, Round.deliverMessage_apply, inp, rss3PartyView, Fin.reduceAdd,
    unmaskLabel_maskLabel, rss3BoolSecret]
  rw [show xor (b 1 j) (xor (b 0 j) (b 2 j)) = xor (xor (b 0 j) (b 1 j)) (b 2 j) by
    cases b 0 j <;> cases b 1 j <;> cases b 2 j <;> rfl]
/-- 1-party simulator view for `aby3B2YProtocol`. -/
@[expose] def aby3B2YSimView (k : ℕ) (L : Type) [AddCommGroup L] (i : Fin 3)
    (xi : aby3B2YIn k L i) (yi : aby3B2YOut k L i) (s : Fin k → Bool → L × Bool) :
    PartyView (aby3B2YIn k L) (aby3B2YCoins k L) (aby3B2YSchedule k L) i :=
  match i, xi, yi with
  | 0, x0, _ => ⟨x0, s, ((fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), ())⟩
  | 1, x1, _ => ⟨x1, (), ((fun _ => s), (fun h => nomatch h), (fun h => nomatch h), ())⟩
  | 2, (b2, b0), out2 =>
    ⟨(b2, b0), (), ((fun h => nomatch h), (fun _ => s),
      (fun _ j => maskLabel (out2 j) (s j (b2 j))), ())⟩

/-- **`aby3B2Y` 1-Privacy** (`I.card ≤ 1` in `noOracleWorld`). -/
theorem aby3B2Y_one_private {k : ℕ} {L : Type} [AddCommGroup L] [Fintype L]
    (b : RSS3 (Fin k → Bool)) (lbl : Fin k → Bool → L) (perm : Fin k → Bool)
    (I : Finset (Fin 3)) (hI : I.card ≤ 1) :
    let inp : (i : Fin 3) → aby3B2YIn k L i := fun i => match i with
      | 0 => (rss3PartyView 0 b, (lbl, perm)) | 1 => rss3PartyView 1 b | 2 => rss3PartyView 2 b
    ProbComp.eval (idealJoint (Functionality.ofDeterministic (aby3B2YIdealOut k L))
      I (aby3SingleSim (fun _ => Fin k → Bool → L × Bool) (aby3B2YSimView k L) I) inp) =
    (aby3B2YProtocol k L).realJoint noOracleWorld I inp := by
  intro inp
  let _ : ∀ j, Fintype (aby3B2YCoins k L j) := fun j => match j with
    | 0 => inferInstanceAs (Fintype (Fin k → Bool → L × Bool))
    | 1 => inferInstanceAs (Fintype Unit) | 2 => inferInstanceAs (Fintype Unit)
  let _ : ∀ j, Nonempty (aby3B2YCoins k L j) := fun j => match j with
    | 0 => ⟨fun _ _ => (0, false)⟩ | 1 => ⟨()⟩ | 2 => ⟨()⟩
  have hunit : PMF.uniformOfFintype Unit = PMF.pure () := by
    ext ⟨⟩; rw [PMF.pure_apply_self, uniformOfFintype_apply]; simp
  rw [show ProbComp.eval (idealJoint (Functionality.ofDeterministic (aby3B2YIdealOut k L)) I
      (aby3SingleSim (fun _ => Fin k → Bool → L × Bool) (aby3B2YSimView k L) I) inp) =
      ProbComp.eval (idealJoint (fun x => (fun _ : Unit => aby3B2YIdealOut k L x) <$>
        ProbComp.uniform Unit) I
      (aby3SingleSim (fun _ => Fin k → Bool → L × Bool) (aby3B2YSimView k L) I) inp) by
    simp only [eval_idealJoint, Functionality.ofDeterministic, ProbComp.eval_pure,
      ProbComp.eval_map, ProbComp.eval_uniform, hunit, PMF.pure_map]]
  refine idealJoint_eq_realJoint_of_equiv (aby3B2YProtocol k L) (fun j => by fin_cases j <;> rfl)
    (fun x _ => aby3B2YIdealOut k L x) (fun _ => Fin k → Bool → L × Bool) (aby3B2YSimView k L)
    (fun i => ?_) I hI
  let msg (j : Fin k) (d : Bool) : L × Bool :=
    let bit := xor (b 1 j) (xor (b 0 j) d); (lbl j bit, xor (perm j) bit)
  let baseEq : ((j : Fin 3) → aby3B2YCoins k L j) ≃ Unit × (Fin k → Bool → L × Bool) :=
    ⟨fun r => ((), r 0), fun p j => match j with | 0 => p.2 | 1 => () | 2 => (),
     fun r => by ext j; fin_cases j <;> rfl, fun ⟨⟨⟩, _⟩ => rfl⟩
  let padShift : (Fin k → Bool → L × Bool) ≃ (Fin k → Bool → L × Bool) :=
    ⟨fun pad j d => maskLabel (msg j d) (pad j d),
     fun ct j d => ((ct j d).1 - (msg j d).1, xor (ct j d).2 (msg j d).2),
     fun pad => funext fun j => funext fun d => Prod.ext (by simp [maskLabel])
       (by simp only [maskLabel]; cases (msg j d).2 <;> cases (pad j d).2 <;> rfl),
     fun ct => funext fun j => funext fun d => Prod.ext (by simp [maskLabel])
       (by simp only [maskLabel]; cases (msg j d).2 <;> cases (ct j d).2 <;> rfl)⟩
  let eqI : ((j : Fin 3) → aby3B2YCoins k L j) ≃ Unit × (Fin k → Bool → L × Bool) := match i with
    | 0 => baseEq | 1 => baseEq.trans (Equiv.prodCongr (Equiv.refl Unit) padShift) | 2 => baseEq
  refine ⟨eqI, fun r => ⟨?_, ?_⟩⟩
  · ext j; fin_cases j
    · rfl
    · rfl
    · funext l; simp [protocolOutDet, Protocol.outputOfView, protocolViewDet, aby3B2YProtocol,
        stepsExecDet, Steps.outputAt, aby3B2YIdealOut, inp, rss3PartyView]
  · fin_cases i
    · refine PartyView.ext rfl rfl (Prod.ext (Round.received_message_ext fun h => nomatch h) <|
        Prod.ext (Round.received_message_ext fun h => nomatch h) <|
        Prod.ext (Round.received_message_ext fun h => nomatch h) rfl)
    · refine PartyView.ext rfl rfl (Prod.ext (Round.received_message_ext fun _ => by
          funext j d; simp [protocolViewDet, aby3B2YProtocol, stepsExecDet, aby3B2YSimView,
            eqI, baseEq, padShift, msg, inp, rss3PartyView]) <|
        Prod.ext (Round.received_message_ext fun h => nomatch h) <|
        Prod.ext (Round.received_message_ext fun h => nomatch h) rfl)
    · refine PartyView.ext rfl rfl (Prod.ext (Round.received_message_ext fun h => nomatch h) <|
        Prod.ext (Round.received_message_ext fun _ => rfl) <|
        Prod.ext (Round.received_message_ext fun _ => by
          funext j; simp [protocolViewDet, aby3B2YProtocol, stepsExecDet, aby3B2YSimView,
            aby3B2YIdealOut, eqI, baseEq, inp, rss3PartyView]) rfl)
/-! ### Round-Trip Conversion Identities and Concrete Non-Vacuity Witness -/
/-- **Round-Trip `A → B → A`**: `aby3B2AShare ∘ aby3A2BShare` recovers `rss3Secret x`. -/
theorem aby3_roundtrip_A_B_A {k : ℕ} (x : RSS3 (ZMod (2 ^ k))) (mA : Fin k → Bool)
    (αA : Fin k → RSS3 Bool) (βA : RSS3 (Fin k → Bool)) (mB : Fin k → ZMod (2 ^ k))
    (αB : RSS3 (ZMod (2 ^ k))) (hαA : ∀ j, rss3BitSecret (αA j) = false)
    (hβA : rss3BoolSecret βA = fun _ => false) (hαB : rss3Secret αB = 0) :
    rss3Secret (aby3B2AShare k (aby3A2BShare x mA αA βA) mB αB) = rss3Secret x := by
  rw [aby3B2A_correct k _ mB αB hαB, aby3A2B_correct x mA αA βA hαA hβA, bitsToZMod_zmodToBits]
/-- **Round-Trip `B → A → B`**: `aby3A2BShare ∘ aby3B2AShare` recovers `rss3BoolSecret b`. -/
theorem aby3_roundtrip_B_A_B {k : ℕ} (b : RSS3 (Fin k → Bool)) (mB : Fin k → ZMod (2 ^ k))
    (αB : RSS3 (ZMod (2 ^ k))) (mA : Fin k → Bool) (αA : Fin k → RSS3 Bool)
    (βA : RSS3 (Fin k → Bool)) (hαB : rss3Secret αB = 0)
    (hαA : ∀ j, rss3BitSecret (αA j) = false) (hβA : rss3BoolSecret βA = fun _ => false) :
    rss3BoolSecret (aby3A2BShare (aby3B2AShare k b mB αB) mA αA βA) = rss3BoolSecret b := by
  rw [aby3A2B_correct _ mA αA βA hαA hβA, aby3B2A_correct k b mB αB hαB, zmodToBits_bitsToZMod]
/-- **Round-Trip `B → Y → B`**: `aby3Y2BExtract ∘ aby3B2YProtocol` recovers `rss3BoolSecret b`. -/
theorem aby3_roundtrip_B_Y_B {k : ℕ} {L : Type} [AddCommGroup L] [Fintype L]
    (b : RSS3 (Fin k → Bool)) (lbl : Fin k → Bool → L) (perm : Fin k → Bool)
    (r : (i : Fin 3) → aby3B2YCoins k L i) :
    let inp : (i : Fin 3) → aby3B2YIn k L i := fun i => match i with
      | 0 => (rss3PartyView 0 b, (lbl, perm)) | 1 => rss3PartyView 1 b | 2 => rss3PartyView 2 b
    let y : YShare3 k L := ⟨lbl, perm, protocolOutDet (aby3B2YProtocol k L) inp r 2⟩
    bitVecXor (aby3Y2BExtract y).1 (aby3Y2BExtract y).2 = rss3BoolSecret b :=
  aby3Y2BExtract_correct (aby3B2Y_correct b lbl perm r)

/-- Concrete length-4 input vector `x` of `RSS3 (ZMod 256)` sharings encoding `(1, 2, -5, -1)`. -/
@[expose] def witnessDotX : Fin 4 → RSS3 (ZMod (2 ^ 8))
  | 0 => ![10, 20, -29] | 1 => ![5, 7, -10] | 2 => ![30, 40, -75] | 3 => ![12, 13, -26]
/-- Concrete length-4 input vector `y` of `RSS3 (ZMod 256)` sharings encoding `(3, 4, 6, 1)`. -/
@[expose] def witnessDotY : Fin 4 → RSS3 (ZMod (2 ^ 8))
  | 0 => ![1, 1, 1] | 1 => ![2, 1, 1] | 2 => ![2, 2, 2] | 3 => ![5, 6, -10]
/-- Concrete zero-sharing over `ZMod 256` summing to `0`. -/
@[expose] def witnessZero256 : RSS3 (ZMod (2 ^ 8)) := ![17, 29, -46]
/-- Concrete `RSS3 (ZMod 256)` sharing of `x = -20` with `u = 100, v = 136`. -/
@[expose] def witnessShareNeg20 : RSS3 (ZMod (2 ^ 8)) := ![100, 50, 86]
/-- **Concrete Non-Vacuity Witness (`k = 8, d = 2, x = -20`)**: verifies parameter bounds,
length-`4` dot-product producing `-20`, `aby3Trunc1` error `≤ 1` and exact wrap probability
`20 / 256` (for both `Trunc1` and `Trunc2`), and `aby3B2A (aby3A2B x) = x`. -/
theorem witness_aby3_k8_d2_neg20 :
    (2 ≤ 8 ∧ 2 < 8 - 1 ∧ |(-20 : ℤ)| < (2 ^ (8 - 1) : ℤ)) ∧
    rss3Secret (aby3DotProdShare witnessDotX witnessDotY witnessZero256) = (-20 : ZMod (2 ^ 8)) ∧
    |aby3Trunc1 8 2 (witnessShareNeg20 0) (witnessShareNeg20 1 + witnessShareNeg20 2) -
      (-20 : ℤ) / (2 ^ 2 : ℤ)| ≤ 1 ∧
    aby3Trunc1WrapProb 8 (-20) = (20 : ℝ) / 256 ∧
    aby3Trunc2WrapProb 8 (-20) = (20 : ℝ) / 256 ∧
    rss3Secret (aby3B2AShare 8
      (aby3A2BShare witnessShareNeg20 (fun _ => false) (fun _ _ => false) (fun _ _ => false))
      (fun _ => 0) witnessZero256) = (-20 : ZMod (2 ^ 8)) := by
  have hbounds : 2 ≤ 8 ∧ 2 < 8 - 1 ∧ |(-20 : ℤ)| < (2 ^ (8 - 1) : ℤ) := by norm_num
  have hzero : rss3Secret witnessZero256 = 0 := by simp [rss3Secret, witnessZero256]; ring
  have hshare : rss3Secret witnessShareNeg20 = (-20 : ZMod (2 ^ 8)) := by decide
  have hsum : witnessShareNeg20 0 + (witnessShareNeg20 1 + witnessShareNeg20 2) =
      ((-20 : ℤ) : ZMod (2 ^ 8)) := by
    rw [show witnessShareNeg20 0 + (witnessShareNeg20 1 + witnessShareNeg20 2) =
      rss3Secret witnessShareNeg20 by simp [rss3Secret]; ring, hshare]; norm_num
  exact ⟨hbounds, (by
      rw [aby3DotProd_correct witnessDotX witnessDotY witnessZero256 hzero]
      simp [Fin.sum_univ_four, rss3Secret, witnessDotX, witnessDotY]
      ring),
    aby3Trunc1_error_le_one_of_noWrap hbounds.1 hbounds.2.1 hbounds.2.2 hsum
      (Or.inr ⟨by norm_num, by
        change ((100 : ZMod (2 ^ 8)).val : ℤ) < (2 ^ 8 : ℤ) - |(-20 : ℤ)|; decide⟩),
    by rw [aby3Trunc1_wrapProb_eq hbounds.2.2]; norm_num,
    by rw [aby3Trunc2_wrapProb_eq hbounds.2.2]; norm_num,
    by rw [aby3_roundtrip_A_B_A witnessShareNeg20 _ _ _ _ _ (fun _ => rfl) rfl hzero, hshare]⟩
end PaperLib.InformationTheory.Cryptography.MultipartyComputation
