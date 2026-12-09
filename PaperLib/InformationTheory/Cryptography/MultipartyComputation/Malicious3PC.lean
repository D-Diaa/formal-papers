module

public import Cslib.Probability.PMF
public import CslibFrontier.Crypto.Protocols.MPC.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Probability.LinearCombination
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Malicious 3-Party Computation over Replicated Secret Sharing

Formalizes active-security 3-party computation over 2-out-of-3 replicated secret sharing (RSS)
following Furukawa, Lindell, Nof, and Weinstein (EUROCRYPT '17), Araki et al. (IEEE S&P '17),
and Chida et al. (CRYPTO '18), purely over `Mathlib`, `Cslib`, and `CslibFrontier`:

1. **Replicated-Share Consistency Check (`rss3OpenVerify`)**: each party `j : Fin 3` compares its
   missing share `x (j + 2)` received from both `j + 1` and `j + 2`, aborting (`none`) on mismatch.
   Against any single actively corrupted party `c : Fin 3`, every non-aborting honest party outputs
   the exact true secret (`rss3OpenVerify_active_sound`), and any tampering is caught with
   probability `1` (`rss3OpenVerify_active_detect`).
2. **1-Round Active Multiplication, Masking Dot-Product, and Additive Attack Extraction**: any
   active corruption of a single party `c : Fin 3` in 1-round RSS multiplication or dot-product is
   strictly equivalent to an additive error `(e, e_dot)` computable solely from `c`'s local view and
   outgoing message (`mulErr_mal3MulActiveShare`, `dotErr_mal3DotProdActiveShare`).
3. **Post-Execution Batched Multiplication Verification (`batchMulVerify`)**: checks `M` candidate
   multiplication triples `(a_m, b_m, c_m)` using a single fresh masking dot-product `(a', c')`
   (1 field element per party) and a uniform challenge `r : Fin M → F`:
   - Exact algebraic residual identity `T = (∑ m, r m * e m) - e_dot` (`batchMulVerify_T_eq`),
   - Perfect completeness (`batchMulVerify_complete`),
   - Exact soundness probability `1 / Fintype.card F` (`batchMulVerify_sound_eq`) and `k`-fold
     parallel amplification `(1 / Fintype.card F) ^ k` (`batchMulVerify_parallel_sound_eq`,
     `batchMulVerify_parallel_sound_le`),
   - Perfect transcript privacy `(r, ρ, T) ~ (r, u, 0)` (`batchMulVerify_private`).
4. **1-Corrupted Active Simulator (`malicious3PC_sim_equiv`)**: against any single actively
   corrupted (and possibly rushing, adaptive) party `c : Fin 3`, an explicit simulator extracts
   `(e, e_dot)` from `c`'s Stage-1 messages, matches the real joint distribution of `c`'s view,
   extracted errors, and honest abort decisions identically without accessing the honest parties'
   hidden shares, and yields cheating probability `≤ 1 / Fintype.card F`
   (`malicious3PC_active_cheat_prob_le`).
5. **Non-Vacuity Witness (`malicious3PC_zmod11_M3_c2`)**: concrete `F = ZMod 11, M = 3, c = 2`
   witness verifying probability-1 opening tampering detection, error injection `e_1 = 3` caught
   with exact probability `10 / 11`, 2-fold parallel soundness `1 / 121`, and simulator
   equivalence.

## References
* J. Furukawa, Y. Lindell, A. Nof, and O. Weinstein, *High-Throughput Secure Three-Party
  Computation for Malicious Adversaries and an Honest Majority*, EUROCRYPT 2017, Part II,
  LNCS 10211, pp. 225–255, doi:10.1007/978-3-319-56614-6_8.
* T. Araki, A. Barak, J. Furukawa, T. Lichter, Y. Lindell, A. Nof, K. Ohara, A. Watzman, and
  O. Weinstein, *Optimized Honest-Majority MPC for Malicious Adversaries — Breaking the
  1 Billion-Gate Per Second Barrier*, IEEE S&P 2017, pp. 843–862, doi:10.1109/SP.2017.15.
* K. Chida, D. Genkin, K. Hamada, D. Ikarashi, R. Kikuchi, Y. Lindell, and A. Nof, *Fast
  Large-Scale Honest-Majority MPC for Malicious Adversaries*, CRYPTO 2018, Part III, LNCS 10993,
  pp. 34–64, doi:10.1007/978-3-319-96878-0_2.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.MultipartyComputation

open Cslib Cslib.Crypto.Protocols.MPC Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-! ## Section 1: 3-Party Replicated Secret Sharing (`MalRSS3`) -/

/-- A 3-party replicated secret sharing over `R`: three additive shares `(x 0, x 1, x 2)` where
party `i : Fin 3` holds `(x i, x (i + 1))`. -/
abbrev MalRSS3 (R : Type*) := Fin 3 → R

/-- The reconstructed secret `x 0 + x 1 + x 2` of a 3-party replicated sharing. -/
@[expose] def malRSS3Secret {R : Type*} [Add R] (x : MalRSS3 R) : R :=
  x 0 + x 1 + x 2

/-- Party `i`'s replicated share view `(x i, x (i + 1))` (indices modulo `3`). -/
@[expose] def malRSS3View {R : Type*} (i : Fin 3) (x : MalRSS3 R) : R × R :=
  (x i, x (i + 1))

/-- Assemble a `MalRSS3 R` sharing from party `c`'s view `v = (x c, x (c + 1))` and its missing
share `h = x (c + 2)`. -/
@[expose] def malRSS3OfView {R : Type*} (c : Fin 3) (v : R × R) (h : R) : MalRSS3 R :=
  fun i => if i = c then v.1 else if i = c + 1 then v.2 else h

/-- Assemble a zero-sum `MalRSS3 R` sharing from party `c`'s coordinate pair `p = (α c, α (c+1))`,
setting `α (c + 2) = -(p.1 + p.2)`. -/
@[expose] def malRSS3ZeroOfPair {R : Type*} [AddCommGroup R] (c : Fin 3) (p : R × R) :
    MalRSS3 R :=
  malRSS3OfView c p (-(p.1 + p.2))

/-- `malRSS3OfView c v h` recovers `v.1` at coordinate `c`. -/
@[simp] theorem malRSS3OfView_self {R : Type*} (c : Fin 3) (v : R × R) (h : R) :
    malRSS3OfView c v h c = v.1 := by
  simp [malRSS3OfView]

/-- `malRSS3OfView c v h` recovers `v.2` at coordinate `c + 1`. -/
@[simp] theorem malRSS3OfView_next {R : Type*} (c : Fin 3) (v : R × R) (h : R) :
    malRSS3OfView c v h (c + 1) = v.2 := by
  fin_cases c <;> simp [malRSS3OfView]

/-- `malRSS3OfView c v h` recovers `h` at coordinate `c + 2`. -/
@[simp] theorem malRSS3OfView_prev {R : Type*} (c : Fin 3) (v : R × R) (h : R) :
    malRSS3OfView c v h (c + 2) = h := by
  fin_cases c <;> simp [malRSS3OfView]

/-- Party `c`'s view of `malRSS3OfView c v h` is `v`. -/
@[simp] theorem malRSS3View_ofView {R : Type*} (c : Fin 3) (v : R × R) (h : R) :
    malRSS3View c (malRSS3OfView c v h) = v := by
  simp [malRSS3View]

/-- Cyclic secret sum identity: `malRSS3Secret x = x c + x (c + 1) + x (c + 2)`. -/
theorem malRSS3Secret_eq_from {R : Type*} [AddCommMonoid R] (c : Fin 3) (x : MalRSS3 R) :
    malRSS3Secret x = x c + x (c + 1) + x (c + 2) := by
  fin_cases c <;> simp [malRSS3Secret] <;> abel

/-- `malRSS3ZeroOfPair c p` is always a sharing of `0`. -/
@[simp] theorem malRSS3Secret_zeroOfPair {R : Type*} [AddCommGroup R] (c : Fin 3) (p : R × R) :
    malRSS3Secret (malRSS3ZeroOfPair c p) = 0 := by
  rw [malRSS3Secret_eq_from c, malRSS3ZeroOfPair, malRSS3OfView_self, malRSS3OfView_next,
    malRSS3OfView_prev]
  abel

/-- Secret reconstruction commutes with pointwise addition of `MalRSS3` sharings. -/
theorem malRSS3Secret_add {R : Type*} [AddCommMonoid R] (x y : MalRSS3 R) :
    malRSS3Secret (fun i => x i + y i) = malRSS3Secret x + malRSS3Secret y := by
  simp only [malRSS3Secret]
  abel

/-- Secret reconstruction commutes with pointwise subtraction of `MalRSS3` sharings. -/
theorem malRSS3Secret_sub {R : Type*} [AddCommGroup R] (x y : MalRSS3 R) :
    malRSS3Secret (fun i => x i - y i) = malRSS3Secret x - malRSS3Secret y := by
  simp only [malRSS3Secret]
  abel

/-- Secret reconstruction commutes with left scalar multiplication of `MalRSS3` sharings. -/
theorem malRSS3Secret_smul {R : Type*} [Semiring R] (r : R) (x : MalRSS3 R) :
    malRSS3Secret (fun i => r * x i) = r * malRSS3Secret x := by
  simp only [malRSS3Secret, mul_add]

/-- Secret reconstruction commutes with finite sums of `MalRSS3` sharings. -/
theorem malRSS3Secret_sum {ι R : Type*} [AddCommMonoid R] (s : Finset ι) (f : ι → MalRSS3 R) :
    malRSS3Secret (fun i => ∑ m ∈ s, f m i) = ∑ m ∈ s, malRSS3Secret (f m) := by
  simp only [malRSS3Secret, Finset.sum_add_distrib]

/-! ## Section 2: Replicated-Share Consistency Check (`rss3OpenVerify`) -/

/-- Local replicated-share consistency check performed by a party holding `own = (x j, x (j+1))`
upon receiving claims `fromNext` (from party `j + 1`) and `fromPrev` (from party `j + 2`) of its
missing share `x (j + 2)`: returns `some (own.1 + own.2 + fromNext)` if `fromNext = fromPrev`,
and aborts (`none`) on any mismatch. -/
@[expose] def rss3OpenVerify {R : Type*} [Add R] [DecidableEq R]
    (own : R × R) (fromNext fromPrev : R) : Option R :=
  if fromNext = fromPrev then some (own.1 + own.2 + fromNext) else none

/-- Active 3-party execution of `rss3OpenVerify` on sharing `x` when single party `c : Fin 3` is
actively corrupted and sends arbitrary forged share `advMsg j` to party `j`, while each honest
party `i ≠ c` faithfully forwards `x (j + 2)` to party `j`. -/
@[expose] def rss3OpenVerifyActive {R : Type*} [Add R] [DecidableEq R]
    (x : MalRSS3 R) (c : Fin 3) (advMsg : Fin 3 → R) (j : Fin 3) : Option R :=
  rss3OpenVerify (malRSS3View j x)
    (if j + 1 = c then advMsg j else x (j + 2))
    (if j + 2 = c then advMsg j else x (j + 2))

/-- Honest `rss3OpenVerify` always reconstructs `some (malRSS3Secret x)` for every party `j`. -/
theorem rss3OpenVerify_honest {R : Type*} [AddCommMonoid R] [DecidableEq R]
    (x : MalRSS3 R) (j : Fin 3) :
    rss3OpenVerify (malRSS3View j x) (x (j + 2)) (x (j + 2)) = some (malRSS3Secret x) := by
  simp [rss3OpenVerify, malRSS3View, malRSS3Secret_eq_from j]

/-- Characterization of active `rss3OpenVerifyActive` for any honest party `j ≠ c`: party `j`
outputs `some y` if and only if the corrupted party sent the true missing share `x (j + 2)` and
`y = malRSS3Secret x`. -/
theorem rss3OpenVerifyActive_eq_some_iff {R : Type*} [AddCommMonoid R] [DecidableEq R]
    (x : MalRSS3 R) (c : Fin 3) (advMsg : Fin 3 → R) {j : Fin 3} (hj : j ≠ c) (y : R) :
    rss3OpenVerifyActive x c advMsg j = some y ↔
      advMsg j = x (j + 2) ∧ y = malRSS3Secret x := by
  have hcase : (j + 1 = c ∧ j + 2 ≠ c) ∨ (j + 1 ≠ c ∧ j + 2 = c) := by
    fin_cases c <;> fin_cases j <;> simp_all
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [rss3OpenVerifyActive, rss3OpenVerify, malRSS3View, h1, h2, ↓reduceIte]
    split_ifs with h
    · rw [Option.some.injEq, h, malRSS3Secret_eq_from j]
      simp [h1, eq_comm]
    · simp [h]
  · simp only [rss3OpenVerifyActive, rss3OpenVerify, malRSS3View, h1, h2, ↓reduceIte]
    split_ifs with h
    · rw [Option.some.injEq, malRSS3Secret_eq_from j]
      simp [h.symm, h2, eq_comm]
    · simp [Ne.symm h]

/-- **Active Soundness of `rss3OpenVerify`**: against any single actively corrupted party
`c : Fin 3` sending arbitrary messages `advMsg`, every non-aborting honest party `j ≠ c` outputs
the exact true secret `malRSS3Secret x`. -/
theorem rss3OpenVerify_active_sound {R : Type*} [AddCommMonoid R] [DecidableEq R]
    (x : MalRSS3 R) (c : Fin 3) (advMsg : Fin 3 → R) {j : Fin 3} (hj : j ≠ c) {y : R}
    (hy : rss3OpenVerifyActive x c advMsg j = some y) :
    y = malRSS3Secret x :=
  ((rss3OpenVerifyActive_eq_some_iff x c advMsg hj y).mp hy).2

/-- **Probability-1 Tampering Detection**: if the single corrupted party `c` sends any forged share
`advMsg j ≠ x (j + 2)` to honest party `j ≠ c`, then `rss3OpenVerifyActive` deterministically
aborts (`none`). -/
theorem rss3OpenVerify_active_detect {R : Type*} [AddCommMonoid R] [DecidableEq R]
    (x : MalRSS3 R) (c : Fin 3) (advMsg : Fin 3 → R) {j : Fin 3} (hj : j ≠ c)
    (htamper : advMsg j ≠ x (j + 2)) :
    rss3OpenVerifyActive x c advMsg j = none := by
  cases h : rss3OpenVerifyActive x c advMsg j with
  | none => rfl
  | some y => exact (htamper ((rss3OpenVerifyActive_eq_some_iff x c advMsg hj y).mp h).1).elim

/-- At the corrupted party `c` itself, both incoming shares come from honest parties, so
`rss3OpenVerifyActive` always returns `some (malRSS3Secret x)`. -/
theorem rss3OpenVerifyActive_self {R : Type*} [AddCommMonoid R] [DecidableEq R]
    (x : MalRSS3 R) (c : Fin 3) (advMsg : Fin 3 → R) :
    rss3OpenVerifyActive x c advMsg c = some (malRSS3Secret x) := by
  fin_cases c <;> simp [rss3OpenVerifyActive, rss3OpenVerify, malRSS3View, malRSS3Secret]
  all_goals abel

/-- Communication schedule for the 3-party replicated-share opening protocol: every party `j`
receives its missing share `x (j + 2)` from both `j + 1` and `j + 2`. -/
@[expose] def rss3OpenSchedule (R : Type) : Schedule 3 noOracleSpec :=
  [ .message (spec := noOracleSpec) 1 0 R, .message (spec := noOracleSpec) 2 0 R,
    .message (spec := noOracleSpec) 2 1 R, .message (spec := noOracleSpec) 0 1 R,
    .message (spec := noOracleSpec) 0 2 R, .message (spec := noOracleSpec) 1 2 R ]

/-- Honest 3-party opening protocol over `Cslib.Crypto.Protocols.MPC.Protocol` implementing
`rss3OpenVerify`: each party `i` sends `x (i + 1)` to `i + 2` and `x i` to `i + 1`, then verifies
equality of the two received copies of its missing share `x (i + 2)`. -/
@[expose] noncomputable def rss3OpenProtocol (R : Type) [Add R] [DecidableEq R] :
    Protocol 3 noOracleSpec (rss3OpenSchedule R)
      (fun _ => R × R) (fun _ => Unit) (fun _ => Option R) where
  sampleCoins _ := pure ()
  steps :=
    .message (sender := 1) (receiver := 0) (fun st => st.1.2) <|
    .message (sender := 2) (receiver := 0) (fun st => st.1.1.1) <|
    .message (sender := 2) (receiver := 1) (fun st => st.1.1.1.2) <|
    .message (sender := 0) (receiver := 1) (fun st => st.1.1.1.1.1) <|
    .message (sender := 0) (receiver := 2) (fun st => st.1.1.1.1.1.2) <|
    .message (sender := 1) (receiver := 2) (fun st => st.1.1.1.1.1.1.1) <|
    .done fun i st =>
      match i with
      | 0 => rss3OpenVerify st.1.1.1.1.1.1.1 (st.1.1.1.1.1.2 rfl) (st.1.1.1.1.2 rfl)
      | 1 => rss3OpenVerify st.1.1.1.1.1.1.1 (st.1.1.1.2 rfl) (st.1.1.2 rfl)
      | 2 => rss3OpenVerify st.1.1.1.1.1.1.1 (st.1.2 rfl) (st.2 rfl)

/-- Honest completeness of `rss3OpenProtocol`: on consistent replicated shares of `x`, all three
parties output `some (malRSS3Secret x)` with probability `1`. -/
theorem rss3OpenProtocol_correct {R : Type} [AddCommMonoid R] [DecidableEq R] (x : MalRSS3 R) :
    ((rss3OpenProtocol R).evalWith noOracleWorld (fun i => malRSS3View i x)).map Prod.snd =
      PMF.pure (fun _ => some (malRSS3Secret x)) := by
  rw [Protocol.evalWith_eq]
  have hpi : ProbComp.eval (OracleComp.pi (rss3OpenProtocol R).sampleCoins) =
      PMF.pure (fun _ => ()) := by
    ext r
    have hr : r = fun _ => () := funext fun _ => rfl
    rw [hr, PMF.pure_apply_self]
    have hts := (ProbComp.eval (OracleComp.pi (rss3OpenProtocol R).sampleCoins)).tsum_coe
    simp only [tsum_fintype, Fintype.sum_unique] at hts
    exact hts
  rw [hpi, PMF.pure_bind]
  dsimp only [rss3OpenProtocol, rss3OpenSchedule]
  simp only [Steps.evalWith_message, Steps.evalWith_done, PMF.pure_map]
  congr 1
  funext i
  fin_cases i <;>
    simp [Protocol.outputOfView, Steps.outputAt, Round.deliverMessage,
      rss3OpenVerify, malRSS3View, malRSS3Secret]
  all_goals abel

/-! ## Section 3: Active 1-Round Multiplication, Dot-Product & Error Extraction -/

/-- Local 3PC RSS multiplication cross-term computed by party `i` from its views `va, vb`. -/
@[expose] def mal3MulLocal {R : Type*} [Add R] [Mul R] (va vb : R × R) : R :=
  va.1 * vb.1 + va.1 * vb.2 + va.2 * vb.1

/-- Honest 1-round 3PC RSS multiplication output sharing using zero-sharing `α`. -/
@[expose] def mal3MulShare {R : Type*} [Add R] [Mul R] (a b α : MalRSS3 R) : MalRSS3 R :=
  fun i => mal3MulLocal (malRSS3View i a) (malRSS3View i b) + α i

/-- Honest 1-round 3PC RSS multiplication reconstructs `malRSS3Secret a * malRSS3Secret b`. -/
theorem mal3MulShare_correct {R : Type*} [CommRing R] (a b α : MalRSS3 R)
    (hα : malRSS3Secret α = 0) :
    malRSS3Secret (mal3MulShare a b α) = malRSS3Secret a * malRSS3Secret b := by
  have hsum : malRSS3Secret (mal3MulShare a b α) =
      malRSS3Secret a * malRSS3Secret b + malRSS3Secret α := by
    simp only [malRSS3Secret, mal3MulShare, mal3MulLocal, malRSS3View,
      Fin.isValue, Fin.reduceAdd]
    ring
  rw [hsum, hα, add_zero]

/-- Local 3PC RSS length-`M` dot-product cross-term computed by party `i` (1 field element). -/
@[expose] def mal3DotProdLocal {M : ℕ} {R : Type*} [AddCommMonoid R] [Mul R]
    (va vb : Fin M → R × R) : R :=
  ∑ m, mal3MulLocal (va m) (vb m)

/-- Honest 1-round 3PC RSS length-`M` dot-product output sharing (communicates 1 field element
per party, independent of `M`). -/
@[expose] def mal3DotProdShare {M : ℕ} {R : Type*} [AddCommMonoid R] [Mul R]
    (a b : Fin M → MalRSS3 R) (α : MalRSS3 R) : MalRSS3 R :=
  fun i => mal3DotProdLocal (fun m => malRSS3View i (a m)) (fun m => malRSS3View i (b m)) + α i

/-- Honest 1-round 3PC RSS dot-product reconstructs
`∑ m, malRSS3Secret (a m) * malRSS3Secret (b m)`. -/
theorem mal3DotProdShare_correct {M : ℕ} {R : Type*} [CommRing R]
    (a b : Fin M → MalRSS3 R) (α : MalRSS3 R) (hα : malRSS3Secret α = 0) :
    malRSS3Secret (mal3DotProdShare a b α) =
      ∑ m, malRSS3Secret (a m) * malRSS3Secret (b m) := by
  have hterm (m : Fin M) :
      mal3MulLocal (malRSS3View 0 (a m)) (malRSS3View 0 (b m)) +
      mal3MulLocal (malRSS3View 1 (a m)) (malRSS3View 1 (b m)) +
      mal3MulLocal (malRSS3View 2 (a m)) (malRSS3View 2 (b m)) =
        malRSS3Secret (a m) * malRSS3Secret (b m) := by
    simp only [mal3MulLocal, malRSS3View, malRSS3Secret, Fin.isValue, Fin.reduceAdd]
    ring
  have hsum : malRSS3Secret (mal3DotProdShare a b α) =
      (∑ m, (mal3MulLocal (malRSS3View 0 (a m)) (malRSS3View 0 (b m)) +
        mal3MulLocal (malRSS3View 1 (a m)) (malRSS3View 1 (b m)) +
        mal3MulLocal (malRSS3View 2 (a m)) (malRSS3View 2 (b m)))) +
        malRSS3Secret α := by
    simp only [malRSS3Secret, mal3DotProdShare, mal3DotProdLocal, Finset.sum_add_distrib]
    ring
  simp_rw [hterm] at hsum
  rw [hsum, hα, add_zero]

/-- Effective additive multiplication error `e = secret cShare - secret a * secret b`. -/
@[expose] def mulErr {R : Type*} [CommRing R] (a b cShare : MalRSS3 R) : R :=
  malRSS3Secret cShare - malRSS3Secret a * malRSS3Secret b

/-- Effective additive dot-product error `e_dot = secret c' - ∑ m, secret (a' m) * secret (b m)`. -/
@[expose] def dotErr {M : ℕ} {R : Type*} [CommRing R]
    (a' b : Fin M → MalRSS3 R) (c' : MalRSS3 R) : R :=
  malRSS3Secret c' - ∑ m, malRSS3Secret (a' m) * malRSS3Secret (b m)

/-- Active 1-round multiplication sharing when corrupted party `c : Fin 3` replaces its outgoing
share with `advMul` (leaving honest parties' shares consistent on the unique RSS3 sharing). -/
@[expose] def mal3MulActiveShare {R : Type*} [Add R] [Mul R]
    (a b α : MalRSS3 R) (c : Fin 3) (advMul : R) : MalRSS3 R :=
  Function.update (mal3MulShare a b α) c advMul

/-- Active 1-round dot-product sharing when corrupted party `c : Fin 3` replaces its outgoing share
with `advDot`. -/
@[expose] def mal3DotProdActiveShare {M : ℕ} {R : Type*} [AddCommMonoid R] [Mul R]
    (a' b : Fin M → MalRSS3 R) (α' : MalRSS3 R) (c : Fin 3) (advDot : R) : MalRSS3 R :=
  Function.update (mal3DotProdShare a' b α') c advDot

/-- **Additive Attack Extraction (Multiplication)**: replacing party `c`'s single outgoing
multiplication share with `advMul` induces exact additive error
`advMul - (mal3MulLocal (malRSS3View c a) (malRSS3View c b) + α c)`, which depends only on
party `c`'s local view and outgoing message. -/
theorem mulErr_mal3MulActiveShare {R : Type*} [CommRing R]
    (a b α : MalRSS3 R) (hα : malRSS3Secret α = 0) (c : Fin 3) (advMul : R) :
    mulErr a b (mal3MulActiveShare a b α c advMul) =
      advMul - (mal3MulLocal (malRSS3View c a) (malRSS3View c b) + α c) := by
  unfold mulErr
  rw [← mal3MulShare_correct a b α hα,
    malRSS3Secret_eq_from c (mal3MulActiveShare a b α c advMul),
    malRSS3Secret_eq_from c (mal3MulShare a b α)]
  have h1 : c + 1 ≠ c := by fin_cases c <;> decide
  have h2 : c + 2 ≠ c := by fin_cases c <;> decide
  simp [mal3MulActiveShare, mal3MulShare, h1, h2]

/-- **Additive Attack Extraction (Dot-Product)**: replacing party `c`'s single outgoing
dot-product share with `advDot` induces exact additive error
`advDot - (mal3DotProdLocal a'_view b_view + α' c)`. -/
theorem dotErr_mal3DotProdActiveShare {M : ℕ} {R : Type*} [CommRing R]
    (a' b : Fin M → MalRSS3 R) (α' : MalRSS3 R) (hα' : malRSS3Secret α' = 0)
    (c : Fin 3) (advDot : R) :
    dotErr a' b (mal3DotProdActiveShare a' b α' c advDot) =
      advDot - (mal3DotProdLocal (fun m => malRSS3View c (a' m))
        (fun m => malRSS3View c (b m)) + α' c) := by
  unfold dotErr
  rw [← mal3DotProdShare_correct a' b α' hα',
    malRSS3Secret_eq_from c (mal3DotProdActiveShare a' b α' c advDot),
    malRSS3Secret_eq_from c (mal3DotProdShare a' b α')]
  have h1 : c + 1 ≠ c := by fin_cases c <;> decide
  have h2 : c + 2 ≠ c := by fin_cases c <;> decide
  simp [mal3DotProdActiveShare, mal3DotProdShare, h1, h2]

/-! ## Section 4: Post-Execution Batched Multiplication Verification (`batchMulVerify`) -/

/-- Local RSS3 sharing of masked opening `ρ_m = r_m · a_m - a'_m`. -/
@[expose] def batchMulRhoShare {M : ℕ} {F : Type*} [Ring F]
    (a a' : Fin M → MalRSS3 F) (r : Fin M → F) (m : Fin M) : MalRSS3 F :=
  fun i => r m * a m i - a' m i

/-- Reconstructed masked opening value `ρ_m = r_m · secret(a_m) - secret(a'_m)`. -/
@[expose] def batchMulRho {M : ℕ} {F : Type*} [Ring F]
    (a a' : Fin M → MalRSS3 F) (r : Fin M → F) (m : Fin M) : F :=
  malRSS3Secret (batchMulRhoShare a a' r m)

/-- Local RSS3 sharing of verification residual
`T = (∑ m, r_m · c_m) - c' - (∑ m, ρ_m · b_m)`. -/
@[expose] def batchMulTShare {M : ℕ} {F : Type*} [CommRing F]
    (b cShare : Fin M → MalRSS3 F) (c' : MalRSS3 F) (r ρ : Fin M → F) : MalRSS3 F :=
  fun i => (∑ m, r m * cShare m i) - c' i - ∑ m, ρ m * b m i

/-- Reconstructed verification residual `T` for challenge `r`. -/
@[expose] def batchMulT {M : ℕ} {F : Type*} [CommRing F]
    (a b cShare a' : Fin M → MalRSS3 F) (c' : MalRSS3 F) (r : Fin M → F) : F :=
  malRSS3Secret (batchMulTShare b cShare c' r (batchMulRho a a' r))

/-- **Post-Execution Batched Multiplication Verification (`batchMulVerify`)**:
given `M` candidate multiplication triples `(a_m, b_m, c_m)`, one masking dot-product `(a', c')`,
and challenge `r : Fin M → F`, opens each `ρ_m = r_m · a_m - a'_m` via `rss3OpenVerify`, locally
forms `T = (∑ m, r_m · c_m) - c' - (∑ m, ρ_m · b_m)`, opens `T` via `rss3OpenVerify`, and accepts
(`true`) iff `T = 0`. -/
@[expose] def batchMulVerify {M : ℕ} {F : Type*} [CommRing F] [DecidableEq F]
    (a b cShare a' : Fin M → MalRSS3 F) (c' : MalRSS3 F) (r : Fin M → F) : Bool :=
  let ρShare := batchMulRhoShare a a' r
  let ρOpen : Fin M → Option F := fun m =>
    rss3OpenVerify (malRSS3View 0 (ρShare m)) (ρShare m 2) (ρShare m 2)
  if ∀ m : Fin M, (ρOpen m).isSome then
    let ρ : Fin M → F := fun m => (ρOpen m).getD 0
    let tShare := batchMulTShare b cShare c' r ρ
    match rss3OpenVerify (malRSS3View 0 tShare) (tShare 2) (tShare 2) with
    | none => false
    | some t => decide (t = 0)
  else
    false

/-- Active-opening version of `batchMulVerify` at party `j : Fin 3` when corrupted party `c`
sends arbitrary opening messages `advOpenRho` (for `ρ`) and `advOpenT` (for `T`). -/
@[expose] def batchMulVerifyActive {M : ℕ} {F : Type*} [CommRing F] [DecidableEq F]
    (a b cShare a' : Fin M → MalRSS3 F) (c' : MalRSS3 F) (r : Fin M → F)
    (c : Fin 3) (advOpenRho : Fin M → Fin 3 → F) (advOpenT : Fin 3 → F)
    (j : Fin 3) : Bool :=
  let ρShare := batchMulRhoShare a a' r
  if ∀ m : Fin M, (rss3OpenVerifyActive (ρShare m) c (advOpenRho m) j).isSome then
    let ρ : Fin M → F := fun m =>
      (rss3OpenVerifyActive (ρShare m) c (advOpenRho m) j).getD 0
    let tShare := batchMulTShare b cShare c' r ρ
    match rss3OpenVerifyActive tShare c advOpenT j with
    | none => false
    | some t => decide (t = 0)
  else
    false

/-- `batchMulVerify` simplifies to `decide (batchMulT a b cShare a' c' r = 0)`. -/
theorem batchMulVerify_eq_decide {M : ℕ} {F : Type*} [CommRing F] [DecidableEq F]
    (a b cShare a' : Fin M → MalRSS3 F) (c' : MalRSS3 F) (r : Fin M → F) :
    batchMulVerify a b cShare a' c' r = decide (batchMulT a b cShare a' c' r = 0) := by
  have hρ : ∀ m, rss3OpenVerify (malRSS3View 0 (batchMulRhoShare a a' r m))
      (batchMulRhoShare a a' r m 2) (batchMulRhoShare a a' r m 2) =
      some (batchMulRho a a' r m) := fun m => rss3OpenVerify_honest (batchMulRhoShare a a' r m) 0
  have ht : rss3OpenVerify (malRSS3View 0 (batchMulTShare b cShare c' r (batchMulRho a a' r)))
      (batchMulTShare b cShare c' r (batchMulRho a a' r) 2)
      (batchMulTShare b cShare c' r (batchMulRho a a' r) 2) =
      some (batchMulT a b cShare a' c' r) :=
    rss3OpenVerify_honest (batchMulTShare b cShare c' r (batchMulRho a a' r)) 0
  dsimp only [batchMulVerify]
  simp only [hρ, Option.isSome_some, Option.getD_some]
  simp [ht]

/-- If an honest party `j ≠ c` accepts under active opening tampering `advOpenRho, advOpenT`, then
the true verification residual `batchMulT` must vanish (`batchMulT = 0`). -/
theorem batchMulVerifyActive_imp_T_eq_zero {M : ℕ} {F : Type*} [CommRing F] [DecidableEq F]
    (a b cShare a' : Fin M → MalRSS3 F) (c' : MalRSS3 F) (r : Fin M → F)
    (c : Fin 3) (advOpenRho : Fin M → Fin 3 → F) (advOpenT : Fin 3 → F)
    {j : Fin 3} (hj : j ≠ c)
    (hacc : batchMulVerifyActive a b cShare a' c' r c advOpenRho advOpenT j = true) :
    batchMulT a b cShare a' c' r = 0 := by
  dsimp only [batchMulVerifyActive] at hacc
  split_ifs at hacc with hρ
  have hρEq : (fun m => (rss3OpenVerifyActive (batchMulRhoShare a a' r m) c
      (advOpenRho m) j).getD 0) = batchMulRho a a' r := by
    funext m
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hρ m)
    rw [hv, Option.getD_some]
    exact rss3OpenVerify_active_sound (batchMulRhoShare a a' r m) c (advOpenRho m) hj hv
  rw [hρEq] at hacc
  cases ht : rss3OpenVerifyActive
      (batchMulTShare b cShare c' r (batchMulRho a a' r)) c advOpenT j with
  | none => rw [ht] at hacc; simp at hacc
  | some t =>
    rw [ht] at hacc
    have htEq : t = batchMulT a b cShare a' c' r :=
      rss3OpenVerify_active_sound _ c advOpenT hj ht
    rw [← htEq]
    exact of_decide_eq_true hacc

/-- **Exact Residual Identity (`batchMulVerify_T_eq`)**:
`T = (∑ m, r m * e m) - e_dot`, where `e m = mulErr (a m) (b m) (cShare m)` and
`e_dot = dotErr a' b c'`. -/
theorem batchMulVerify_T_eq {M : ℕ} {F : Type*} [CommRing F]
    (a b cShare a' : Fin M → MalRSS3 F) (c' : MalRSS3 F) (r : Fin M → F) :
    batchMulT a b cShare a' c' r =
      (∑ m, r m * mulErr (a m) (b m) (cShare m)) - dotErr a' b c' := by
  unfold batchMulT batchMulTShare batchMulRho batchMulRhoShare mulErr dotErr
  rw [malRSS3Secret_sub, malRSS3Secret_sub, malRSS3Secret_sum, malRSS3Secret_sum]
  have h1 : ∀ m, malRSS3Secret (fun i => r m * cShare m i) = r m * malRSS3Secret (cShare m) :=
    fun m => malRSS3Secret_smul (r m) (cShare m)
  have h2 : ∀ m, malRSS3Secret (fun i => r m * a m i - a' m i) =
      r m * malRSS3Secret (a m) - malRSS3Secret (a' m) := fun m => by
    rw [malRSS3Secret_sub, malRSS3Secret_smul]
  have h3 : ∀ m, malRSS3Secret (fun i =>
      (r m * malRSS3Secret (a m) - malRSS3Secret (a' m)) * b m i) =
      (r m * malRSS3Secret (a m) - malRSS3Secret (a' m)) * malRSS3Secret (b m) :=
    fun m => malRSS3Secret_smul _ (b m)
  simp_rw [h1, h2, h3, mul_sub, sub_mul, Finset.sum_sub_distrib, mul_assoc]
  ring

/-- Deterministic completeness of `batchMulVerify`: if every triple and the masking dot-product
have zero error, `batchMulVerify` accepts on every challenge `r`. -/
theorem batchMulVerify_complete_det {M : ℕ} {F : Type*} [CommRing F] [DecidableEq F]
    (a b cShare a' : Fin M → MalRSS3 F) (c' : MalRSS3 F)
    (hMul : ∀ m, mulErr (a m) (b m) (cShare m) = 0) (hDot : dotErr a' b c' = 0)
    (r : Fin M → F) :
    batchMulVerify a b cShare a' c' r = true := by
  rw [batchMulVerify_eq_decide, batchMulVerify_T_eq]
  simp [hMul, hDot]

/-- **Completeness of `batchMulVerify`**: if all `M` multiplication triples and the masking
dot-product are valid (`e = 0` and `e_dot = 0`), then `batchMulVerify` accepts with probability
`1` over uniform challenge `r : Fin M → F`. -/
theorem batchMulVerify_complete {M : ℕ} {F : Type} [CommRing F] [Fintype F] [DecidableEq F]
    (a b cShare a' : Fin M → MalRSS3 F) (c' : MalRSS3 F)
    (hMul : ∀ m, mulErr (a m) (b m) (cShare m) = 0) (hDot : dotErr a' b c' = 0) :
    ((PMF.uniformOfFintype (Fin M → F)).map (batchMulVerify a b cShare a' c')) true = 1 := by
  have hfn : batchMulVerify a b cShare a' c' = Function.const _ true :=
    funext (batchMulVerify_complete_det a b cShare a' c' hMul hDot)
  rw [hfn, PMF.map_const, PMF.pure_apply_self]

/-- **Exact Soundness of `batchMulVerify`**: over any finite field `F`, if at least one triple
has nonzero error (`∃ m₀, e m₀ ≠ 0`), then `batchMulVerify` accepts with probability *exactly*
`1 / Fintype.card F` over uniform challenge `r : Fin M → F` (regardless of `e_dot`). -/
theorem batchMulVerify_sound_eq {M : ℕ} {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (a b cShare a' : Fin M → MalRSS3 F) (c' : MalRSS3 F)
    (herr : ∃ m₀ : Fin M, mulErr (a m₀) (b m₀) (cShare m₀) ≠ 0) :
    ((PMF.uniformOfFintype (Fin M → F)).map (batchMulVerify a b cShare a' c')) true =
      1 / (Fintype.card F : ℝ≥0∞) := by
  obtain ⟨m₀, hm₀⟩ := herr
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  have hpre : batchMulVerify a b cShare a' c' ⁻¹' {true} =
      {r : Fin M → F | ∑ m, r m * mulErr (a m) (b m) (cShare m) = dotErr a' b c'} := by
    ext r
    simp [batchMulVerify_eq_decide, batchMulVerify_T_eq, sub_eq_zero]
  rw [hpre]
  exact toOuterMeasure_uniform_linearComb_eq
    (d := fun m => mulErr (a m) (b m) (cShare m)) hm₀ (dotErr a' b c')

/-- Active-opening soundness of `batchMulVerifyActive`: even against an `r`-adaptive active
adversary tampering with the `ρ` and `T` openings, an honest party `j ≠ c` accepts with
probability at most `1 / Fintype.card F` whenever `∃ m₀, e m₀ ≠ 0`. -/
theorem batchMulVerifyActive_sound_le {M : ℕ} {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (a b cShare a' : Fin M → MalRSS3 F) (c' : MalRSS3 F)
    (herr : ∃ m₀ : Fin M, mulErr (a m₀) (b m₀) (cShare m₀) ≠ 0)
    (c : Fin 3) (advOpenRho : (Fin M → F) → Fin M → Fin 3 → F)
    (advOpenT : (Fin M → F) → Fin 3 → F) {j : Fin 3} (hj : j ≠ c) :
    ((PMF.uniformOfFintype (Fin M → F)).map
      (fun r => batchMulVerifyActive a b cShare a' c' r c (advOpenRho r) (advOpenT r) j)) true ≤
      1 / (Fintype.card F : ℝ≥0∞) := by
  rw [← batchMulVerify_sound_eq a b cShare a' c' herr,
    ← PMF.toOuterMeasure_apply_singleton, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  refine (PMF.uniformOfFintype (Fin M → F)).toOuterMeasure.mono fun r hr => ?_
  have hacc : batchMulVerifyActive a b cShare a' c' r c (advOpenRho r) (advOpenT r) j = true := hr
  have ht := batchMulVerifyActive_imp_T_eq_zero a b cShare a' c' r c
    (advOpenRho r) (advOpenT r) hj hacc
  change batchMulVerify a b cShare a' c' r = true
  rw [batchMulVerify_eq_decide, ht, decide_eq_true rfl]

/-- `k`-fold parallel repetition of `batchMulVerify` using `k` independent masking dot-products
`(a' l, c' l)` and independent challenges `r l : Fin M → F`. -/
@[expose] def batchMulVerifyParallel {k M : ℕ} {F : Type*} [CommRing F] [DecidableEq F]
    (a b cShare : Fin M → MalRSS3 F) (a' : Fin k → Fin M → MalRSS3 F)
    (c' : Fin k → MalRSS3 F) (r : Fin k → Fin M → F) : Bool :=
  decide (∀ l : Fin k, batchMulVerify a b cShare (a' l) (c' l) (r l) = true)

/-- **Exact `k`-Fold Parallel Soundness**: repeating `batchMulVerify` `k` times in parallel with
independent uniform challenges `r : Fin k → Fin M → F` reduces the acceptance probability for any
erroneous triple to *exactly* `(1 / Fintype.card F) ^ k`. -/
theorem batchMulVerify_parallel_sound_eq {k M : ℕ} {F : Type} [Field F] [Fintype F]
    [DecidableEq F] (a b cShare : Fin M → MalRSS3 F) (a' : Fin k → Fin M → MalRSS3 F)
    (c' : Fin k → MalRSS3 F)
    (herr : ∃ m₀ : Fin M, mulErr (a m₀) (b m₀) (cShare m₀) ≠ 0) :
    ((PMF.uniformOfFintype (Fin k → Fin M → F)).map
      (batchMulVerifyParallel a b cShare a' c')) true =
      (1 / (Fintype.card F : ℝ≥0∞)) ^ k := by
  classical
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  let S : Fin k → Finset (Fin M → F) := fun l =>
    Finset.univ.filter (fun v => batchMulVerify a b cShare (a' l) (c' l) v = true)
  have hS (l : Fin k) :
      ((S l).card : ℝ≥0∞) * (Fintype.card (Fin M → F) : ℝ≥0∞)⁻¹ =
        1 / (Fintype.card F : ℝ≥0∞) := by
    have h1 := batchMulVerify_sound_eq a b cShare (a' l) (c' l) herr
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
      toOuterMeasure_uniformOfFintype] at h1
    simpa only [S, Set.mem_preimage, Set.mem_singleton_iff] using h1
  rw [toOuterMeasure_uniformOfFintype]
  have hfilt : Finset.univ.filter (fun r : Fin k → Fin M → F =>
      r ∈ batchMulVerifyParallel a b cShare a' c' ⁻¹' {true}) = Fintype.piFinset S := by
    ext r
    simp [S, batchMulVerifyParallel, Fintype.mem_piFinset]
  rw [hfilt, Fintype.card_piFinset, Fintype.card_fun, Fintype.card_fin, Nat.cast_prod,
    Nat.cast_pow, ENNReal.inv_pow]
  calc (∏ l : Fin k, ((S l).card : ℝ≥0∞)) * ((Fintype.card (Fin M → F) : ℝ≥0∞)⁻¹) ^ k
      = (∏ l : Fin k, ((S l).card : ℝ≥0∞)) *
          ∏ _ : Fin k, (Fintype.card (Fin M → F) : ℝ≥0∞)⁻¹ := by
        simp [Finset.prod_const]
    _ = ∏ l : Fin k, (((S l).card : ℝ≥0∞) * (Fintype.card (Fin M → F) : ℝ≥0∞)⁻¹) := by
        rw [Finset.prod_mul_distrib]
    _ = ∏ _ : Fin k, (1 / (Fintype.card F : ℝ≥0∞)) := by
        refine Finset.prod_congr rfl fun l _ => hS l
    _ = (1 / (Fintype.card F : ℝ≥0∞)) ^ k := by simp [Finset.prod_const]

/-- **`k`-Fold Parallel Active Soundness (`≤ (1 / Fintype.card F) ^ k`)**: even against arbitrary
adaptive opening tampering across all `k` parallel checks, an honest party `j ≠ c` accepts with
probability at most `(1 / Fintype.card F) ^ k` whenever `∃ m₀, e m₀ ≠ 0`. -/
theorem batchMulVerify_parallel_sound_le {k M : ℕ} {F : Type} [Field F] [Fintype F]
    [DecidableEq F] (a b cShare : Fin M → MalRSS3 F) (a' : Fin k → Fin M → MalRSS3 F)
    (c' : Fin k → MalRSS3 F)
    (herr : ∃ m₀ : Fin M, mulErr (a m₀) (b m₀) (cShare m₀) ≠ 0)
    (c : Fin 3) (advOpenRho : (Fin k → Fin M → F) → Fin k → Fin M → Fin 3 → F)
    (advOpenT : (Fin k → Fin M → F) → Fin k → Fin 3 → F) {j : Fin 3} (hj : j ≠ c) :
    ((PMF.uniformOfFintype (Fin k → Fin M → F)).map (fun r =>
      decide (∀ l : Fin k, batchMulVerifyActive a b cShare (a' l) (c' l) (r l)
        c (advOpenRho r l) (advOpenT r l) j = true))) true ≤
      (1 / (Fintype.card F : ℝ≥0∞)) ^ k := by
  rw [← batchMulVerify_parallel_sound_eq a b cShare a' c' herr,
    ← PMF.toOuterMeasure_apply_singleton, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  refine (PMF.uniformOfFintype (Fin k → Fin M → F)).toOuterMeasure.mono fun r hr => ?_
  have hall : ∀ l : Fin k, batchMulVerifyActive a b cShare (a' l) (c' l) (r l)
      c (advOpenRho r l) (advOpenT r l) j = true := of_decide_eq_true hr
  change batchMulVerifyParallel a b cShare a' c' r = true
  rw [batchMulVerifyParallel, decide_eq_true_eq]
  intro l
  rw [batchMulVerify_eq_decide,
    batchMulVerifyActive_imp_T_eq_zero a b cShare (a' l) (c' l) (r l)
      c (advOpenRho r l) (advOpenT r l) hj (hall l), decide_eq_true rfl]

/-- Public verification transcript `(r, ρ, T)` produced by `batchMulVerify` using honest masking
dot-product `c' = mal3DotProdShare a' b α'`. -/
@[expose] def batchMulTranscript {M : ℕ} {F : Type*} [CommRing F]
    (a b cShare : Fin M → MalRSS3 F) (α' : MalRSS3 F)
    (ra' : (Fin M → F) × (Fin M → MalRSS3 F)) : (Fin M → F) × (Fin M → F) × F :=
  let r := ra'.1
  let a' := ra'.2
  let c' := mal3DotProdShare a' b α'
  (r, batchMulRho a a' r, batchMulT a b cShare a' c' r)

private def malRSS3SecretVecAddHom (M : ℕ) (F : Type) [CommRing F] :
    (Fin M → MalRSS3 F) →+ (Fin M → F) where
  toFun a' m := malRSS3Secret (a' m)
  map_zero' := by funext m; simp [malRSS3Secret]
  map_add' x y := by funext m; exact malRSS3Secret_add (x m) (y m)

private theorem malRSS3SecretVecAddHom_surjective (M : ℕ) (F : Type) [CommRing F] :
    Function.Surjective (malRSS3SecretVecAddHom M F) := by
  intro s
  refine ⟨fun m i => if i = 0 then s m else 0, ?_⟩
  funext m
  simp [malRSS3SecretVecAddHom, malRSS3Secret]

private def batchMulMaskEquiv {M : ℕ} {F : Type} [CommRing F]
    (a : Fin M → MalRSS3 F) :
    ((Fin M → F) × (Fin M → F)) ≃ ((Fin M → F) × (Fin M → F)) where
  toFun p := (p.1, fun m => p.1 m * malRSS3Secret (a m) - p.2 m)
  invFun p := (p.1, fun m => p.1 m * malRSS3Secret (a m) - p.2 m)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

/-- **Perfect Transcript Privacy (`batchMulVerify_private`)**: for valid triples (`∀ m, e_m = 0`)
and a fresh uniform masking vector `a' : Fin M → MalRSS3 F` with honest masking dot-product, the
public verification transcript `(r, ρ, T)` has exact distribution `(r, u, 0)` where `(r, u)` is
uniform on `(Fin M → F) × (Fin M → F)` — perfectly independent of `(a, b, cShare, α')`. -/
theorem batchMulVerify_private {M : ℕ} {F : Type} [CommRing F] [Fintype F]
    (a b cShare : Fin M → MalRSS3 F) (α' : MalRSS3 F)
    (hMul : ∀ m, mulErr (a m) (b m) (cShare m) = 0)
    (hα' : malRSS3Secret α' = 0) :
    (PMF.uniformOfFintype ((Fin M → F) × (Fin M → MalRSS3 F))).map
        (batchMulTranscript a b cShare α') =
      (PMF.uniformOfFintype ((Fin M → F) × (Fin M → F))).map (fun p => (p.1, p.2, (0 : F))) := by
  have htr : batchMulTranscript a b cShare α' =
      (fun p : (Fin M → F) × (Fin M → F) => (p.1, p.2, (0 : F))) ∘
        (batchMulMaskEquiv a) ∘
        (Prod.map id (malRSS3SecretVecAddHom M F)) := by
    funext ⟨r, a'⟩
    have hdot : dotErr a' b (mal3DotProdShare a' b α') = 0 := by
      simp [dotErr, mal3DotProdShare_correct a' b α' hα']
    have hT : batchMulT a b cShare a' (mal3DotProdShare a' b α') r = 0 := by
      rw [batchMulVerify_T_eq]
      simp [hMul, hdot]
    have hρ : batchMulRho a a' r = fun m => r m * malRSS3Secret (a m) - malRSS3Secret (a' m) := by
      funext m
      unfold batchMulRho batchMulRhoShare
      rw [malRSS3Secret_sub, malRSS3Secret_smul]
    simp only [batchMulTranscript, Function.comp_apply, Prod.map_apply, id_eq,
      batchMulMaskEquiv, Equiv.coe_fn_mk, malRSS3SecretVecAddHom, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, hT, hρ]
  rw [htr, ← PMF.map_comp, ← PMF.map_comp]
  have hprod : (PMF.uniformOfFintype ((Fin M → F) × (Fin M → MalRSS3 F))).map
      (Prod.map id (malRSS3SecretVecAddHom M F)) =
      PMF.uniformOfFintype ((Fin M → F) × (Fin M → F)) := by
    let hom : ((Fin M → F) × (Fin M → MalRSS3 F)) →+ ((Fin M → F) × (Fin M → F)) :=
      AddMonoidHom.prodMap (AddMonoidHom.id _) (malRSS3SecretVecAddHom M F)
    have hsurj : Function.Surjective hom :=
      Function.Surjective.prodMap Function.surjective_id (malRSS3SecretVecAddHom_surjective M F)
    exact PMF.uniformOfFintype_map_addHom hom hsurj
  rw [hprod, PMF.uniformOfFintype_map_equiv (batchMulMaskEquiv a)]

/-! ## Section 5: 1-Corrupted Active Simulator (`malicious3PC_sim_equiv`) -/

/-- Corrupted party `c`'s Stage-1 view (inputs, local zero-shares, and shares received from `c+1`
in the multiplication and dot-product round). -/
@[ext] structure Mal3Stage1View (M : ℕ) (F : Type*) where
  /-- Party `c`'s replicated input shares of `a`. -/
  aView : Fin M → F × F
  /-- Party `c`'s replicated input shares of `b`. -/
  bView : Fin M → F × F
  /-- Party `c`'s replicated shares of the masking vector `a'`. -/
  a'View : Fin M → F × F
  /-- Party `c`'s additive zero-shares `α_m c` for the `M` multiplications. -/
  αView : Fin M → F
  /-- Party `c`'s additive zero-share `α' c` for the masking dot-product. -/
  α'View : F
  /-- Multiplication shares `c_m (c + 1)` received by `c` from honest party `c + 1`. -/
  zNext : Fin M → F
  /-- Masking dot-product share `c' (c + 1)` received by `c` from honest party `c + 1`. -/
  z'Next : F

/-- Arbitrary (possibly rushing, adaptive) active adversary corrupting a single party `c : Fin 3`.
-/
structure Mal3Adversary (M : ℕ) (F : Type*) where
  /-- Stage-1 outgoing multiplication shares sent by `c` to `c + 2`. -/
  mulMsg : Mal3Stage1View M F → Fin M → F
  /-- Stage-1 outgoing masking dot-product share sent by `c` to `c + 2`. -/
  dotMsg : Mal3Stage1View M F → F
  /-- Stage-2 `rss3OpenVerify` opening messages for `ρ_m` sent by `c`, given `(v1, r, ρMissing)`. -/
  openRhoMsg : Mal3Stage1View M F → (Fin M → F) → (Fin M → F) → Fin M → Fin 3 → F
  /-- Stage-3 `rss3OpenVerify` opening messages for `T` sent by `c`, given Stage-1/2 view and the
  optional `T`-shares received from `c + 1` and `c + 2`. -/
  openTMsg : Mal3Stage1View M F → (Fin M → F) → (Fin M → F) →
    Option F → Option F → Fin 3 → F

/-- Joint execution outcome recording the corrupted party's full transcript view, the extracted
additive multiplication and dot-product errors, and every party's final acceptance bit. -/
@[ext] structure Mal3ExecOutcome (M : ℕ) (F : Type*) where
  /-- Corrupted party `c`'s Stage-1 view. -/
  stage1 : Mal3Stage1View M F
  /-- Public random verification challenge `r : Fin M → F`. -/
  challenge : Fin M → F
  /-- Honest missing shares `ρ_m (c + 2)` received by `c` in Stage 2. -/
  rhoMissing : Fin M → F
  /-- Optional missing share `T (c + 2)` received by `c` from `c + 1` in Stage 3. -/
  tFromNext : Option F
  /-- Optional missing share `T (c + 2)` received by `c` from `c + 2` in Stage 3. -/
  tFromPrev : Option F
  /-- Extracted effective additive multiplication errors `e_m = secret c_m - secret a_m * b_m`. -/
  extractedMulErr : Fin M → F
  /-- Extracted effective additive dot-product error `e_dot`. -/
  extractedDotErr : F
  /-- Final acceptance bit of each party `j : Fin 3` (`false` on abort or `T ≠ 0`). -/
  honestAccepted : Fin 3 → Bool

/-- Honest-view randomness component `(a'View, αView, α'View, r)`. -/
abbrev Mal3PubRand (M : ℕ) (F : Type*) :=
  (Fin M → F × F) × (Fin M → F) × F × (Fin M → F)

/-- Hidden randomness component `(αNext, a'Hidden, α'Next)` (real) or
`(zNext, ρMissing, z'Next)` (ideal simulator). -/
abbrev Mal3HidRand (M : ℕ) (F : Type*) :=
  (Fin M → F) × (Fin M → F) × F

/-- Deterministic real execution of 1-round 3PC RSS multiplication, masking dot-product, and
`batchMulVerify` against active adversary `adv` corrupting party `c : Fin 3`. -/
@[expose] def malicious3PCRealDet {M : ℕ} {F : Type*} [CommRing F] [DecidableEq F]
    (a b : Fin M → MalRSS3 F) (c : Fin 3) (adv : Mal3Adversary M F)
    (ω : Mal3PubRand M F × Mal3HidRand M F) : Mal3ExecOutcome M F :=
  let (a'View, αView, α'View, r) := ω.1
  let (αNext, a'Hidden, α'Next) := ω.2
  let a' : Fin M → MalRSS3 F := fun m => malRSS3OfView c (a'View m) (a'Hidden m)
  let α : Fin M → MalRSS3 F := fun m => malRSS3ZeroOfPair c (αView m, αNext m)
  let α' : MalRSS3 F := malRSS3ZeroOfPair c (α'View, α'Next)
  let zNext : Fin M → F := fun m => mal3MulShare (a m) (b m) (α m) (c + 1)
  let z'Next : F := mal3DotProdShare a' b α' (c + 1)
  let v1 : Mal3Stage1View M F :=
    ⟨fun m => malRSS3View c (a m), fun m => malRSS3View c (b m),
      a'View, αView, α'View, zNext, z'Next⟩
  let advMul : Fin M → F := adv.mulMsg v1
  let advDot : F := adv.dotMsg v1
  let cShare : Fin M → MalRSS3 F := fun m => mal3MulActiveShare (a m) (b m) (α m) c (advMul m)
  let c'Share : MalRSS3 F := mal3DotProdActiveShare a' b α' c advDot
  let ρShare := batchMulRhoShare a a' r
  let ρMissing : Fin M → F := fun m => ρShare m (c + 2)
  let advOpenRho := adv.openRhoMsg v1 r ρMissing
  let rhoOk (j : Fin 3) : Bool :=
    decide (∀ m : Fin M, (rss3OpenVerifyActive (ρShare m) c (advOpenRho m) j).isSome)
  let tShare := batchMulTShare b cShare c'Share r (batchMulRho a a' r)
  let tFromNext : Option F := if rhoOk (c + 1) then some (tShare (c + 2)) else none
  let tFromPrev : Option F := if rhoOk (c + 2) then some (tShare (c + 2)) else none
  let advOpenT := adv.openTMsg v1 r ρMissing tFromNext tFromPrev
  { stage1 := v1
    challenge := r
    rhoMissing := ρMissing
    tFromNext := tFromNext
    tFromPrev := tFromPrev
    extractedMulErr := fun m => mulErr (a m) (b m) (cShare m)
    extractedDotErr := dotErr a' b c'Share
    honestAccepted := fun j =>
      batchMulVerifyActive a b cShare a' c'Share r c advOpenRho advOpenT j }

/-- Real execution distribution of active 3PC multiplication and `batchMulVerify` over fresh
uniform masks `a'`, uniform zero-sharings `(α, α')`, and uniform challenge `r`. -/
@[expose] noncomputable def malicious3PCReal {M : ℕ} {F : Type} [CommRing F] [Fintype F]
    [DecidableEq F] (a b : Fin M → MalRSS3 F) (c : Fin 3) (adv : Mal3Adversary M F) :
    PMF (Mal3ExecOutcome M F) :=
  (PMF.uniformOfFintype (Mal3PubRand M F × Mal3HidRand M F)).map
    (malicious3PCRealDet a b c adv)

/-- Deterministic 1-corrupted active simulator: receives ONLY `c`'s input views `(aView, bView)`
(never the honest parties' hidden shares `a m (c + 2), b m (c + 2)`), extracts `(e, e_dot)` from
`c`'s Stage-1 messages, synthesizes `T (c + 2)` from `(r, e, e_dot)`, and aborts iff
`rss3OpenVerify` fails or `T ≠ 0`. -/
@[expose] def malicious3PCSimDet {M : ℕ} {F : Type*} [CommRing F] [DecidableEq F]
    (aView bView : Fin M → F × F) (c : Fin 3) (adv : Mal3Adversary M F)
    (ω : Mal3PubRand M F × Mal3HidRand M F) : Mal3ExecOutcome M F :=
  let (a'View, αView, α'View, r) := ω.1
  let (zNext, ρMissing, z'Next) := ω.2
  let v1 : Mal3Stage1View M F := ⟨aView, bView, a'View, αView, α'View, zNext, z'Next⟩
  let advMul : Fin M → F := adv.mulMsg v1
  let advDot : F := adv.dotMsg v1
  let e : Fin M → F := fun m => advMul m - (mal3MulLocal (aView m) (bView m) + αView m)
  let eDot : F := advDot - (mal3DotProdLocal a'View bView + α'View)
  let advOpenRho := adv.openRhoMsg v1 r ρMissing
  let ρC : Fin M → F := fun m => r m * (aView m).1 - (a'View m).1
  let ρC1 : Fin M → F := fun m => r m * (aView m).2 - (a'View m).2
  let ρVal : Fin M → F := fun m => ρC m + ρC1 m + ρMissing m
  let rhoOkNext : Bool := decide (∀ m : Fin M, advOpenRho m (c + 1) = ρC m)
  let rhoOkPrev : Bool := decide (∀ m : Fin M, advOpenRho m (c + 2) = ρC1 m)
  let tVal : F := (∑ m, r m * e m) - eDot
  let tC : F := (∑ m, r m * advMul m) - advDot - ∑ m, ρVal m * (bView m).1
  let tC1 : F := (∑ m, r m * zNext m) - z'Next - ∑ m, ρVal m * (bView m).2
  let tMissing : F := tVal - tC - tC1
  let tFromNext : Option F := if rhoOkNext then some tMissing else none
  let tFromPrev : Option F := if rhoOkPrev then some tMissing else none
  let advOpenT := adv.openTMsg v1 r ρMissing tFromNext tFromPrev
  let acc (j : Fin 3) : Bool :=
    if j = c then decide (tVal = 0)
    else if j = c + 1 then rhoOkNext && decide (advOpenT (c + 1) = tC) && decide (tVal = 0)
    else rhoOkPrev && decide (advOpenT (c + 2) = tC1) && decide (tVal = 0)
  { stage1 := v1
    challenge := r
    rhoMissing := ρMissing
    tFromNext := tFromNext
    tFromPrev := tFromPrev
    extractedMulErr := e
    extractedDotErr := eDot
    honestAccepted := acc }

/-- Ideal 1-corrupted active simulator distribution (independent of honest hidden shares). -/
@[expose] noncomputable def malicious3PCSim {M : ℕ} {F : Type} [CommRing F] [Fintype F]
    [DecidableEq F] (aView bView : Fin M → F × F) (c : Fin 3) (adv : Mal3Adversary M F) :
    PMF (Mal3ExecOutcome M F) :=
  (PMF.uniformOfFintype (Mal3PubRand M F × Mal3HidRand M F)).map
    (malicious3PCSimDet aView bView c adv)

private def mal3RandEquiv {M : ℕ} {F : Type*} [CommRing F]
    (a b : Fin M → MalRSS3 F) (c : Fin 3) :
    (Mal3PubRand M F × Mal3HidRand M F) ≃ (Mal3PubRand M F × Mal3HidRand M F) where
  toFun ω :=
    let (a'View, αView, α'View, r) := ω.1
    let (αNext, a'Hidden, α'Next) := ω.2
    let a' : Fin M → MalRSS3 F := fun m => malRSS3OfView c (a'View m) (a'Hidden m)
    let zNext : Fin M → F := fun m =>
      mal3MulLocal (malRSS3View (c + 1) (a m)) (malRSS3View (c + 1) (b m)) + αNext m
    let ρMissing : Fin M → F := fun m => r m * a m (c + 2) - a'Hidden m
    let z'Next : F :=
      mal3DotProdLocal (fun m => malRSS3View (c + 1) (a' m))
        (fun m => malRSS3View (c + 1) (b m)) + α'Next
    ((a'View, αView, α'View, r), (zNext, ρMissing, z'Next))
  invFun ω :=
    let (a'View, αView, α'View, r) := ω.1
    let (zNext, ρMissing, z'Next) := ω.2
    let a'Hidden : Fin M → F := fun m => r m * a m (c + 2) - ρMissing m
    let a' : Fin M → MalRSS3 F := fun m => malRSS3OfView c (a'View m) (a'Hidden m)
    let αNext : Fin M → F := fun m =>
      zNext m - mal3MulLocal (malRSS3View (c + 1) (a m)) (malRSS3View (c + 1) (b m))
    let α'Next : F :=
      z'Next - mal3DotProdLocal (fun m => malRSS3View (c + 1) (a' m))
        (fun m => malRSS3View (c + 1) (b m))
    ((a'View, αView, α'View, r), (αNext, a'Hidden, α'Next))
  left_inv ω := by
    rcases ω with ⟨⟨a'View, αView, α'View, r⟩, ⟨αNext, a'Hidden, α'Next⟩⟩
    have hHidPt : ∀ m, r m * a m (c + 2) - (r m * a m (c + 2) - a'Hidden m) = a'Hidden m :=
      fun m => by ring
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext (funext hHidPt) ?_))
    · funext m; dsimp only; ring
    · dsimp only; simp_rw [hHidPt]; ring
  right_inv ω := by
    rcases ω with ⟨⟨a'View, αView, α'View, r⟩, ⟨zNext, ρMissing, z'Next⟩⟩
    have hRho : (fun m => r m * a m (c + 2) - (r m * a m (c + 2) - ρMissing m)) = ρMissing := by
      funext m; ring
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext hRho ?_))
    · funext m; dsimp only; ring
    · dsimp only; ring

private theorem rss3OpenVerifyActive_isSome_iff {R : Type*} [AddCommMonoid R] [DecidableEq R]
    (x : MalRSS3 R) (c : Fin 3) (advMsg : Fin 3 → R) {j : Fin 3} (hj : j ≠ c) :
    (rss3OpenVerifyActive x c advMsg j).isSome ↔ advMsg j = x (j + 2) := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h
    exact ((rss3OpenVerifyActive_eq_some_iff x c advMsg hj y).mp hy).1
  · intro h
    rw [Option.isSome_iff_exists]
    exact ⟨malRSS3Secret x, (rss3OpenVerifyActive_eq_some_iff x c advMsg hj _).mpr ⟨h, rfl⟩⟩

private theorem batchMulVerifyActive_at_self {M : ℕ} {F : Type*} [CommRing F] [DecidableEq F]
    (a b cShare a' : Fin M → MalRSS3 F) (c' : MalRSS3 F) (r : Fin M → F)
    (c : Fin 3) (advOpenRho : Fin M → Fin 3 → F) (advOpenT : Fin 3 → F) :
    batchMulVerifyActive a b cShare a' c' r c advOpenRho advOpenT c =
      decide (batchMulT a b cShare a' c' r = 0) := by
  simp [batchMulVerifyActive, rss3OpenVerifyActive_self, batchMulT]
  rfl

private theorem batchMulVerifyActive_at_honest {M : ℕ} {F : Type*} [CommRing F] [DecidableEq F]
    (a b cShare a' : Fin M → MalRSS3 F) (c' : MalRSS3 F) (r : Fin M → F)
    (c : Fin 3) (advOpenRho : Fin M → Fin 3 → F) (advOpenT : Fin 3 → F)
    {j : Fin 3} (hj : j ≠ c) :
    batchMulVerifyActive a b cShare a' c' r c advOpenRho advOpenT j =
      (decide (∀ m : Fin M, advOpenRho m j = batchMulRhoShare a a' r m (j + 2)) &&
        decide (advOpenT j = batchMulTShare b cShare c' r (batchMulRho a a' r) (j + 2)) &&
        decide (batchMulT a b cShare a' c' r = 0)) := by
  dsimp only [batchMulVerifyActive]
  by_cases hρ : ∀ m : Fin M, (rss3OpenVerifyActive (batchMulRhoShare a a' r m) c
      (advOpenRho m) j).isSome
  · have hρ' : ∀ m : Fin M, advOpenRho m j = batchMulRhoShare a a' r m (j + 2) :=
      fun m => (rss3OpenVerifyActive_isSome_iff _ c _ hj).mp (hρ m)
    have hρFun : (fun m => (rss3OpenVerifyActive (batchMulRhoShare a a' r m) c
        (advOpenRho m) j).getD 0) = batchMulRho a a' r := by
      funext m
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hρ m)
      rw [hv, Option.getD_some]
      exact rss3OpenVerify_active_sound _ c _ hj hv
    rw [ite_eq_left_iff.mpr fun h => (h hρ).elim, hρFun, decide_eq_true hρ', Bool.true_and]
    by_cases ht : advOpenT j = batchMulTShare b cShare c' r (batchMulRho a a' r) (j + 2)
    · have hsome : rss3OpenVerifyActive (batchMulTShare b cShare c' r (batchMulRho a a' r))
          c advOpenT j = some (batchMulT a b cShare a' c' r) :=
        (rss3OpenVerifyActive_eq_some_iff _ c _ hj _).mpr ⟨ht, rfl⟩
      rw [hsome, decide_eq_true ht, Bool.true_and]
    · have hnone : rss3OpenVerifyActive (batchMulTShare b cShare c' r (batchMulRho a a' r))
          c advOpenT j = none :=
        rss3OpenVerify_active_detect _ c _ hj ht
      rw [hnone, decide_eq_false ht, Bool.false_and]
  · have hρ' : ¬ ∀ m : Fin M, advOpenRho m j = batchMulRhoShare a a' r m (j + 2) := fun h =>
      hρ fun m => (rss3OpenVerifyActive_isSome_iff _ c _ hj).mpr (h m)
    rw [ite_eq_right_iff.mpr fun h => (hρ h).elim, decide_eq_false hρ',
      Bool.false_and, Bool.false_and]

private theorem malicious3PCRealDet_eq_simDet {M : ℕ} {F : Type*} [CommRing F] [DecidableEq F]
    (a b : Fin M → MalRSS3 F) (c : Fin 3) (adv : Mal3Adversary M F)
    (ω : Mal3PubRand M F × Mal3HidRand M F) :
    malicious3PCRealDet a b c adv ω =
      malicious3PCSimDet (fun m => malRSS3View c (a m)) (fun m => malRSS3View c (b m)) c adv
        (mal3RandEquiv a b c ω) := by
  rcases ω with ⟨⟨a'View, αView, α'View, r⟩, ⟨αNext, a'Hidden, α'Next⟩⟩
  dsimp only [malicious3PCRealDet, malicious3PCSimDet, mal3RandEquiv, Equiv.coe_fn_mk]
  have hc1 : c + 1 ≠ c := by fin_cases c <;> decide
  have hc2 : c + 2 ≠ c := by fin_cases c <;> decide
  have hc21 : c + 2 ≠ c + 1 := by fin_cases c <;> decide
  have h12 : (c + 1) + 2 = c := by fin_cases c <;> decide
  have h22 : (c + 2) + 2 = c + 1 := by fin_cases c <;> decide
  have hzNext_pt : ∀ m,
      mal3MulShare (a m) (b m) (malRSS3ZeroOfPair c (αView m, αNext m)) (c + 1) =
      mal3MulLocal (malRSS3View (c + 1) (a m)) (malRSS3View (c + 1) (b m)) + αNext m := fun m => by
    simp [mal3MulShare, malRSS3ZeroOfPair]
  have hz'Next :
      mal3DotProdShare (fun m => malRSS3OfView c (a'View m) (a'Hidden m)) b
        (malRSS3ZeroOfPair c (α'View, α'Next)) (c + 1) =
      mal3DotProdLocal (fun m => malRSS3View (c + 1) (malRSS3OfView c (a'View m) (a'Hidden m)))
        (fun m => malRSS3View (c + 1) (b m)) + α'Next := by
    simp [mal3DotProdShare, malRSS3ZeroOfPair]
  have hρMissing_pt : ∀ m,
      batchMulRhoShare a (fun m => malRSS3OfView c (a'View m) (a'Hidden m)) r m (c + 2) =
      r m * a m (c + 2) - a'Hidden m := fun m => by
    simp [batchMulRhoShare]
  simp_rw [hzNext_pt, hz'Next, hρMissing_pt]
  set v1 : Mal3Stage1View M F :=
    ⟨fun m => malRSS3View c (a m), fun m => malRSS3View c (b m), a'View, αView, α'View,
      fun m => mal3MulLocal (malRSS3View (c + 1) (a m)) (malRSS3View (c + 1) (b m)) + αNext m,
      mal3DotProdLocal (fun m => malRSS3View (c + 1) (malRSS3OfView c (a'View m) (a'Hidden m)))
        (fun m => malRSS3View (c + 1) (b m)) + α'Next⟩
  set ρMissing : Fin M → F := fun m => r m * a m (c + 2) - a'Hidden m
  set a' : Fin M → MalRSS3 F := fun m => malRSS3OfView c (a'View m) (a'Hidden m)
  set α : Fin M → MalRSS3 F := fun m => malRSS3ZeroOfPair c (αView m, αNext m)
  set α' : MalRSS3 F := malRSS3ZeroOfPair c (α'View, α'Next)
  set cShare : Fin M → MalRSS3 F :=
    fun m => mal3MulActiveShare (a m) (b m) (α m) c (adv.mulMsg v1 m)
  set c'Share : MalRSS3 F := mal3DotProdActiveShare a' b α' c (adv.dotMsg v1)
  have hρC : ∀ m, batchMulRhoShare a a' r m c =
      r m * (malRSS3View c (a m)).1 - (a'View m).1 := fun m => by
    simp [batchMulRhoShare, malRSS3View, a']
  have hρC1 : ∀ m, batchMulRhoShare a a' r m (c + 1) =
      r m * (malRSS3View c (a m)).2 - (a'View m).2 := fun m => by
    simp [batchMulRhoShare, malRSS3View, a']
  have hρVal : ∀ m, batchMulRho a a' r m =
      (r m * (malRSS3View c (a m)).1 - (a'View m).1) +
      (r m * (malRSS3View c (a m)).2 - (a'View m).2) + ρMissing m := fun m => by
    unfold batchMulRho
    rw [malRSS3Secret_eq_from c]
    simp [batchMulRhoShare, malRSS3View, a', ρMissing]
  have hMulErr : ∀ m, mulErr (a m) (b m) (cShare m) =
      adv.mulMsg v1 m - (mal3MulLocal (malRSS3View c (a m)) (malRSS3View c (b m)) + αView m) := by
    intro m
    rw [mulErr_mal3MulActiveShare (a m) (b m) (α m) (malRSS3Secret_zeroOfPair c _) c]
    simp [α, malRSS3ZeroOfPair]
  have hDotErr : dotErr a' b c'Share =
      adv.dotMsg v1 - (mal3DotProdLocal a'View (fun m => malRSS3View c (b m)) + α'View) := by
    rw [dotErr_mal3DotProdActiveShare a' b α' (malRSS3Secret_zeroOfPair c _) c]
    simp [a', α', malRSS3ZeroOfPair]
  have hTVal : batchMulT a b cShare a' c'Share r =
      (∑ m, r m * (adv.mulMsg v1 m -
        (mal3MulLocal (malRSS3View c (a m)) (malRSS3View c (b m)) + αView m))) -
      (adv.dotMsg v1 - (mal3DotProdLocal a'View (fun m => malRSS3View c (b m)) + α'View)) := by
    rw [batchMulVerify_T_eq, hDotErr]
    simp_rw [hMulErr]
  have htC : batchMulTShare b cShare c'Share r (batchMulRho a a' r) c =
      (∑ m, r m * adv.mulMsg v1 m) - adv.dotMsg v1 -
        ∑ m, ((r m * (malRSS3View c (a m)).1 - (a'View m).1) +
          (r m * (malRSS3View c (a m)).2 - (a'View m).2) + ρMissing m) *
          (malRSS3View c (b m)).1 := by
    simp only [batchMulTShare, cShare, c'Share, mal3MulActiveShare, mal3DotProdActiveShare,
      Function.update_self]
    simp_rw [hρVal]
    rfl
  have htC1 : batchMulTShare b cShare c'Share r (batchMulRho a a' r) (c + 1) =
      (∑ m, r m * v1.zNext m) - v1.z'Next -
        ∑ m, ((r m * (malRSS3View c (a m)).1 - (a'View m).1) +
          (r m * (malRSS3View c (a m)).2 - (a'View m).2) + ρMissing m) *
          (malRSS3View c (b m)).2 := by
    simp only [batchMulTShare, cShare, c'Share, mal3MulActiveShare, mal3DotProdActiveShare,
      Function.update_of_ne hc1, α, hzNext_pt, hz'Next, v1]
    simp_rw [hρVal]
    rfl
  have htMissing : batchMulTShare b cShare c'Share r (batchMulRho a a' r) (c + 2) =
      batchMulT a b cShare a' c'Share r -
        batchMulTShare b cShare c'Share r (batchMulRho a a' r) c -
        batchMulTShare b cShare c'Share r (batchMulRho a a' r) (c + 1) := by
    have h := malRSS3Secret_eq_from c (batchMulTShare b cShare c'Share r (batchMulRho a a' r))
    change batchMulT a b cShare a' c'Share r = _ at h
    rw [h]; ring
  have hRhoOkNext :
      decide (∀ m : Fin M, (rss3OpenVerifyActive (batchMulRhoShare a a' r m) c
        (adv.openRhoMsg v1 r ρMissing m) (c + 1)).isSome) =
      decide (∀ m : Fin M, adv.openRhoMsg v1 r ρMissing m (c + 1) =
        r m * (malRSS3View c (a m)).1 - (a'View m).1) := by
    congr 1; exact propext <| forall_congr' fun m => by
      rw [rss3OpenVerifyActive_isSome_iff _ c _ hc1, h12, hρC m]
  have hRhoOkPrev :
      decide (∀ m : Fin M, (rss3OpenVerifyActive (batchMulRhoShare a a' r m) c
        (adv.openRhoMsg v1 r ρMissing m) (c + 2)).isSome) =
      decide (∀ m : Fin M, adv.openRhoMsg v1 r ρMissing m (c + 2) =
        r m * (malRSS3View c (a m)).2 - (a'View m).2) := by
    congr 1; exact propext <| forall_congr' fun m => by
      rw [rss3OpenVerifyActive_isSome_iff _ c _ hc2, h22, hρC1 m]
  have hTFromNext :
      (if decide (∀ m : Fin M, (rss3OpenVerifyActive (batchMulRhoShare a a' r m) c
        (adv.openRhoMsg v1 r ρMissing m) (c + 1)).isSome)
      then some (batchMulTShare b cShare c'Share r (batchMulRho a a' r) (c + 2)) else none) =
      (if decide (∀ m : Fin M, adv.openRhoMsg v1 r ρMissing m (c + 1) =
        r m * (malRSS3View c (a m)).1 - (a'View m).1)
      then some (batchMulT a b cShare a' c'Share r -
        batchMulTShare b cShare c'Share r (batchMulRho a a' r) c -
        batchMulTShare b cShare c'Share r (batchMulRho a a' r) (c + 1)) else none) := by
    rw [hRhoOkNext, htMissing]
  have hTFromPrev :
      (if decide (∀ m : Fin M, (rss3OpenVerifyActive (batchMulRhoShare a a' r m) c
        (adv.openRhoMsg v1 r ρMissing m) (c + 2)).isSome)
      then some (batchMulTShare b cShare c'Share r (batchMulRho a a' r) (c + 2)) else none) =
      (if decide (∀ m : Fin M, adv.openRhoMsg v1 r ρMissing m (c + 2) =
        r m * (malRSS3View c (a m)).2 - (a'View m).2)
      then some (batchMulT a b cShare a' c'Share r -
        batchMulTShare b cShare c'Share r (batchMulRho a a' r) c -
        batchMulTShare b cShare c'Share r (batchMulRho a a' r) (c + 1)) else none) := by
    rw [hRhoOkPrev, htMissing]
  ext1
  · rfl
  · rfl
  · rfl
  · rw [hTFromNext, hTVal, htC, htC1]
  · rw [hTFromPrev, hTVal, htC, htC1]
  · funext m; exact hMulErr m
  · exact hDotErr
  · funext j
    dsimp only
    rw [hTFromNext, hTFromPrev]
    have hcase : j = c ∨ j = c + 1 ∨ j = c + 2 := by fin_cases c <;> fin_cases j <;> decide
    rcases hcase with rfl | rfl | rfl
    · rw [batchMulVerifyActive_at_self, hTVal]
      simp only [↓reduceIte]
    · rw [batchMulVerifyActive_at_honest _ _ _ _ _ _ _ _ _ hc1, h12, hTVal, htC, htC1]
      simp_rw [hρC]
      simp only [hc1, ↓reduceIte]
      rfl
    · rw [batchMulVerifyActive_at_honest _ _ _ _ _ _ _ _ _ hc2, h22, hTVal, htC, htC1]
      simp_rw [hρC1]
      simp only [hc2, hc21, ↓reduceIte]
      rfl

/-- **1-Corrupted Active Simulation Equivalence (`malicious3PC_sim_equiv`)**: against any single
actively corrupted (possibly rushing, adaptive) party `c : Fin 3`, the real joint distribution of
`c`'s complete transcript view, extracted additive errors `(e, e_dot)`, and every party's
acceptance bit equals the ideal simulator `malicious3PCSim`, which takes ONLY `c`'s input views
`(aView, bView)` and never sees the honest parties' hidden shares `a m (c + 2), b m (c + 2)`. -/
theorem malicious3PC_sim_equiv {M : ℕ} {F : Type} [CommRing F] [Fintype F] [DecidableEq F]
    (a b : Fin M → MalRSS3 F) (c : Fin 3) (adv : Mal3Adversary M F) :
    malicious3PCReal a b c adv =
      malicious3PCSim (fun m => malRSS3View c (a m)) (fun m => malRSS3View c (b m)) c adv := by
  unfold malicious3PCReal malicious3PCSim
  have hfn : malicious3PCRealDet a b c adv =
      malicious3PCSimDet (fun m => malRSS3View c (a m)) (fun m => malRSS3View c (b m)) c adv ∘
        mal3RandEquiv a b c :=
    funext (malicious3PCRealDet_eq_simDet a b c adv)
  rw [hfn, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv (mal3RandEquiv a b c)]

private abbrev Mal3NonChallengeRand (M : ℕ) (F : Type*) :=
  (Fin M → F × F) × (Fin M → F) × F × Mal3HidRand M F

private def mal3SplitChallengeEquiv (M : ℕ) (F : Type*) :
    (Mal3NonChallengeRand M F × (Fin M → F)) ≃ (Mal3PubRand M F × Mal3HidRand M F) where
  toFun p := ((p.1.1, p.1.2.1, p.1.2.2.1, p.2), p.1.2.2.2)
  invFun ω := ((ω.1.1, ω.1.2.1, ω.1.2.2.1, ω.2), ω.1.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Active Security with Abort (Cheating Probability Bound)**: in the real execution against any
single actively corrupted party `c : Fin 3` running an arbitrary rushing adaptive strategy `adv`,
the probability that `adv` both injects a nonzero multiplication error (`∃ m, e_m ≠ 0`) and causes
honest party `j ≠ c` to accept is at most `1 / Fintype.card F`. -/
theorem malicious3PC_active_cheat_prob_le {M : ℕ} {F : Type} [Field F] [Fintype F]
    [DecidableEq F] (a b : Fin M → MalRSS3 F) (c : Fin 3) (adv : Mal3Adversary M F)
    {j : Fin 3} (hj : j ≠ c) :
    (malicious3PCReal a b c adv).toOuterMeasure
        {o | (∃ m, o.extractedMulErr m ≠ 0) ∧ o.honestAccepted j = true} ≤
      1 / (Fintype.card F : ℝ≥0∞) := by
  rw [malicious3PC_sim_equiv a b c adv, malicious3PCSim]
  let aView := fun m => malRSS3View c (a m)
  let bView := fun m => malRSS3View c (b m)
  let E : Set (Mal3ExecOutcome M F) :=
    {o | (∃ m, o.extractedMulErr m ≠ 0) ∧ o.honestAccepted j = true}
  have hμ : PMF.uniformOfFintype (Mal3PubRand M F × Mal3HidRand M F) =
      (PMF.uniformOfFintype (Mal3NonChallengeRand M F)).bind fun s =>
        (PMF.uniformOfFintype (Fin M → F)).map fun r =>
          mal3SplitChallengeEquiv M F (s, r) := by
    rw [← PMF.uniformOfFintype_map_equiv (mal3SplitChallengeEquiv M F)]
    exact (PMF.uniformOfFintype_bind_map (fun s r => mal3SplitChallengeEquiv M F (s, r))).symm
  rw [hμ, PMF.map_bind]
  have hbind : ((PMF.uniformOfFintype (Mal3NonChallengeRand M F)).bind fun s =>
      ((PMF.uniformOfFintype (Fin M → F)).map
        fun r => mal3SplitChallengeEquiv M F (s, r)).map
          (malicious3PCSimDet aView bView c adv)).toOuterMeasure E =
      ∑' s, (PMF.uniformOfFintype (Mal3NonChallengeRand M F)) s *
        (((PMF.uniformOfFintype (Fin M → F)).map
          fun r => malicious3PCSimDet aView bView c adv
            (mal3SplitChallengeEquiv M F (s, r))).toOuterMeasure E) := by
    simp only [PMF.map_comp, Function.comp_def, PMF.toOuterMeasure_bind_apply]
  rw [hbind]
  refine PMF.tsum_mul_le_of_forall_le _ fun s => ?_
  rcases s with ⟨a'View, αView, α'View, zNext, ρMissing, z'Next⟩
  let v1 : Mal3Stage1View M F := ⟨aView, bView, a'View, αView, α'View, zNext, z'Next⟩
  let e : Fin M → F := fun m => adv.mulMsg v1 m - (mal3MulLocal (aView m) (bView m) + αView m)
  let eDot : F := adv.dotMsg v1 - (mal3DotProdLocal a'View bView + α'View)
  rw [PMF.toOuterMeasure_map_apply]
  by_cases herr : ∃ m₀ : Fin M, e m₀ ≠ 0
  · obtain ⟨m₀, hm₀⟩ := herr
    have hsub : (fun r => malicious3PCSimDet aView bView c adv
        (mal3SplitChallengeEquiv M F ((a'View, αView, α'View, zNext, ρMissing, z'Next), r))) ⁻¹'
        E ⊆ {r : Fin M → F | ∑ m, r m * e m = eDot} := by
      intro r hr
      have hacc : (malicious3PCSimDet aView bView c adv
          ((a'View, αView, α'View, r), (zNext, ρMissing, z'Next))).honestAccepted j = true := hr.2
      simp only [malicious3PCSimDet, hj, ↓reduceIte] at hacc
      by_cases hj1 : j = c + 1
      · simp only [hj1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hacc
        simpa [e, eDot, v1, sub_eq_zero] using hacc.2
      · simp only [hj1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hacc
        simpa [e, eDot, v1, sub_eq_zero] using hacc.2
    exact ((PMF.uniformOfFintype (Fin M → F)).toOuterMeasure.mono hsub).trans_eq
      (toOuterMeasure_uniform_linearComb_eq hm₀ eDot)
  · have hempty : (fun r => malicious3PCSimDet aView bView c adv
        (mal3SplitChallengeEquiv M F ((a'View, αView, α'View, zNext, ρMissing, z'Next), r))) ⁻¹'
        E = ∅ := by
      ext r
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      intro hr
      exact herr hr.1
    rw [hempty]
    simp

/-- Honest strategy for party `c` in `malicious3PCReal`: forwards true local multiplication,
dot-product, and `rss3OpenVerify` opening shares. -/
@[expose] def mal3HonestAdversary {M : ℕ} {F : Type*} [CommRing F] (c : Fin 3) :
    Mal3Adversary M F where
  mulMsg v1 m := mal3MulLocal (v1.aView m) (v1.bView m) + v1.αView m
  dotMsg v1 := mal3DotProdLocal v1.a'View v1.bView + v1.α'View
  openRhoMsg v1 r _ m j :=
    if j = c + 1 then r m * (v1.aView m).1 - (v1.a'View m).1
    else r m * (v1.aView m).2 - (v1.a'View m).2
  openTMsg v1 r ρMissing _ _ j :=
    let advMul m := mal3MulLocal (v1.aView m) (v1.bView m) + v1.αView m
    let advDot := mal3DotProdLocal v1.a'View v1.bView + v1.α'View
    let ρVal m := (r m * (v1.aView m).1 - (v1.a'View m).1) +
      (r m * (v1.aView m).2 - (v1.a'View m).2) + ρMissing m
    if j = c + 1 then (∑ m, r m * advMul m) - advDot - ∑ m, ρVal m * (v1.bView m).1
    else (∑ m, r m * v1.zNext m) - v1.z'Next - ∑ m, ρVal m * (v1.bView m).2

/-- **Honest Completeness of the Full Protocol**: when party `c` runs `mal3HonestAdversary`,
extracted errors vanish and every party `j : Fin 3` accepts with probability `1`. -/
theorem malicious3PC_honest_complete {M : ℕ} {F : Type} [CommRing F] [Fintype F] [DecidableEq F]
    (a b : Fin M → MalRSS3 F) (c : Fin 3) :
    (malicious3PCReal a b c (mal3HonestAdversary c)).map
        (fun o => (o.extractedMulErr, o.extractedDotErr, o.honestAccepted)) =
      PMF.pure (fun _ => 0, 0, fun _ => true) := by
  rw [malicious3PC_sim_equiv, malicious3PCSim, PMF.map_comp]
  have hconst : (fun o => (o.extractedMulErr, o.extractedDotErr, o.honestAccepted)) ∘
      malicious3PCSimDet (fun m => malRSS3View c (a m)) (fun m => malRSS3View c (b m)) c
        (mal3HonestAdversary c) = Function.const _ (fun _ => 0, 0, fun _ => true) := by
    funext ⟨⟨a'View, αView, α'View, r⟩, ⟨zNext, ρMissing, z'Next⟩⟩
    have hc12 : c + 2 ≠ c + 1 := by fin_cases c <;> decide
    simp only [Function.comp_apply, Function.const_apply, malicious3PCSimDet, mal3HonestAdversary,
      sub_self, mul_zero, Finset.sum_const_zero, ↓reduceIte, hc12, decide_true]
    refine Prod.ext (funext fun _ => rfl) (Prod.ext rfl (funext fun j => ?_))
    dsimp only
    split_ifs <;> simp
  rw [hconst, PMF.map_const]

/-! ## Section 6: Concrete Non-Vacuity Witness (`F = ZMod 11, M = 3, c = 2`) -/

/-- Concrete `M = 3` input sharings `a` over `ZMod 11` encoding secrets `(3, 5, 7)`. -/
@[expose] def mal3ExampleA : Fin 3 → MalRSS3 (ZMod 11)
  | 0 => ![1, 2, 0]
  | 1 => ![2, 1, 2]
  | 2 => ![4, 1, 2]

/-- Concrete `M = 3` input sharings `b` over `ZMod 11` encoding secrets `(2, 4, 6)`. -/
@[expose] def mal3ExampleB : Fin 3 → MalRSS3 (ZMod 11)
  | 0 => ![1, 0, 1]
  | 1 => ![1, 1, 2]
  | 2 => ![2, 2, 2]

/-- Concrete `M = 3` zero-sharings `α` over `ZMod 11` (each summing to `0 mod 11`). -/
@[expose] def mal3ExampleAlpha : Fin 3 → MalRSS3 (ZMod 11)
  | 0 => ![1, 2, 8]
  | 1 => ![3, 4, 4]
  | 2 => ![5, 1, 5]

/-- Concrete `M = 3` masking sharings `a'` over `ZMod 11`. -/
@[expose] def mal3ExampleA' : Fin 3 → MalRSS3 (ZMod 11)
  | 0 => ![3, 1, 2]
  | 1 => ![0, 4, 1]
  | 2 => ![2, 3, 5]

/-- Concrete zero-sharing `α'` over `ZMod 11` summing to `0 mod 11`. -/
@[expose] def mal3ExampleAlpha' : MalRSS3 (ZMod 11) := ![2, 3, 6]

/-- Concrete active multiplication sharings where corrupted party `c = 2` injects error `e_1 = 3`
into triple `1` while leaving triples `0` and `2` honest. -/
@[expose] def mal3ExampleCShare : Fin 3 → MalRSS3 (ZMod 11) := fun m =>
  let honest := mal3MulShare (mal3ExampleA m) (mal3ExampleB m) (mal3ExampleAlpha m) 2
  mal3MulActiveShare (mal3ExampleA m) (mal3ExampleB m) (mal3ExampleAlpha m) 2
    (if m = 1 then honest + 3 else honest)

/-- Concrete honest masking dot-product sharing `c'` over `ZMod 11`. -/
@[expose] def mal3ExampleC' : MalRSS3 (ZMod 11) :=
  mal3DotProdShare mal3ExampleA' mal3ExampleB mal3ExampleAlpha'

/-- Concrete active adversary for `c = 2` that injects `e_1 = 3` in multiplication `1` and
follows honest opening messages thereafter. -/
@[expose] def mal3ExampleAdv : Mal3Adversary 3 (ZMod 11) where
  mulMsg v1 m :=
    (mal3MulLocal (v1.aView m) (v1.bView m) + v1.αView m) + (if m = 1 then 3 else 0)
  dotMsg v1 := mal3DotProdLocal v1.a'View v1.bView + v1.α'View
  openRhoMsg := (mal3HonestAdversary 2).openRhoMsg
  openTMsg := (mal3HonestAdversary 2).openTMsg

/-- **Concrete Non-Vacuity Witness (`F = ZMod 11, M = 3, c = 2`)**: verifies simultaneously:
1. Active tampering by `c = 2` in `rss3OpenVerify` on `a_1` is caught deterministically (`none`)
   by both honest parties `0` and `1` (probability-1 detection), while honest opening recovers `5`;
2. Injecting `e_1 = 3` yields exact error `mulErr = 3` on triple `1` and `0` on triples `0, 2`;
3. `batchMulVerify` accepts with exact probability `1 / 11` and rejects (catches the error) with
   exact probability `10 / 11`;
4. 2-fold parallel `batchMulVerifyParallel` accepts with exact probability `(1 / 11) ^ 2`;
5. The active simulator `malicious3PCSim` matches `malicious3PCReal` identically and bounds active
   cheating probability for honest party `0` by `≤ 1 / 11`. -/
theorem malicious3PC_zmod11_M3_c2 :
    rss3OpenVerifyActive (mal3ExampleA 1) 2 ![9, 7, 0] 0 = none ∧
    rss3OpenVerifyActive (mal3ExampleA 1) 2 ![9, 7, 0] 1 = none ∧
    rss3OpenVerifyActive (mal3ExampleA 1) 2 (fun j => mal3ExampleA 1 (j + 2)) 0 = some 5 ∧
    mulErr (mal3ExampleA 1) (mal3ExampleB 1) (mal3ExampleCShare 1) = 3 ∧
    ((PMF.uniformOfFintype (Fin 3 → ZMod 11)).map
      (batchMulVerify mal3ExampleA mal3ExampleB mal3ExampleCShare
        mal3ExampleA' mal3ExampleC')) true = 1 / (11 : ℝ≥0∞) ∧
    ((PMF.uniformOfFintype (Fin 3 → ZMod 11)).map
      (batchMulVerify mal3ExampleA mal3ExampleB mal3ExampleCShare
        mal3ExampleA' mal3ExampleC')) false = 10 / (11 : ℝ≥0∞) ∧
    ((PMF.uniformOfFintype (Fin 2 → Fin 3 → ZMod 11)).map
      (batchMulVerifyParallel mal3ExampleA mal3ExampleB mal3ExampleCShare
        (fun _ => mal3ExampleA') (fun _ => mal3ExampleC'))) true = (1 / (11 : ℝ≥0∞)) ^ 2 ∧
    malicious3PCReal mal3ExampleA mal3ExampleB 2 mal3ExampleAdv =
      malicious3PCSim (fun m => malRSS3View 2 (mal3ExampleA m))
        (fun m => malRSS3View 2 (mal3ExampleB m)) 2 mal3ExampleAdv ∧
    (malicious3PCReal mal3ExampleA mal3ExampleB 2 mal3ExampleAdv).toOuterMeasure
        {o | (∃ m, o.extractedMulErr m ≠ 0) ∧ o.honestAccepted 0 = true} ≤
      1 / (11 : ℝ≥0∞) := by
  have hα1 : malRSS3Secret (mal3ExampleAlpha 1) = 0 := by decide
  have h3ne : (3 : ZMod 11) ≠ 0 := by decide
  have hopen0 : rss3OpenVerifyActive (mal3ExampleA 1) 2 ![9, 7, 0] 0 = none := by decide
  have hopen1 : rss3OpenVerifyActive (mal3ExampleA 1) 2 ![9, 7, 0] 1 = none := by decide
  have hopenH :
      rss3OpenVerifyActive (mal3ExampleA 1) 2 (fun j => mal3ExampleA 1 (j + 2)) 0 = some 5 := by
    decide
  have h0ne2 : (0 : Fin 3) ≠ 2 := by decide
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have herr1 : mulErr (mal3ExampleA 1) (mal3ExampleB 1) (mal3ExampleCShare 1) = 3 := by
    dsimp only [mal3ExampleCShare]
    rw [mulErr_mal3MulActiveShare _ _ _ hα1 2]
    simp [mal3MulShare]
  have herrNe : ∃ m₀ : Fin 3,
      mulErr (mal3ExampleA m₀) (mal3ExampleB m₀) (mal3ExampleCShare m₀) ≠ 0 :=
    ⟨1, by rw [herr1]; exact h3ne⟩
  have hsound : ((PMF.uniformOfFintype (Fin 3 → ZMod 11)).map
      (batchMulVerify mal3ExampleA mal3ExampleB mal3ExampleCShare
        mal3ExampleA' mal3ExampleC')) true = 1 / (11 : ℝ≥0∞) := by
    simpa [ZMod.card] using
      batchMulVerify_sound_eq mal3ExampleA mal3ExampleB mal3ExampleCShare
        mal3ExampleA' mal3ExampleC' herrNe
  have hcatch : ((PMF.uniformOfFintype (Fin 3 → ZMod 11)).map
      (batchMulVerify mal3ExampleA mal3ExampleB mal3ExampleCShare
        mal3ExampleA' mal3ExampleC')) false = 10 / (11 : ℝ≥0∞) := by
    let p := (PMF.uniformOfFintype (Fin 3 → ZMod 11)).map
      (batchMulVerify mal3ExampleA mal3ExampleB mal3ExampleCShare mal3ExampleA' mal3ExampleC')
    have hsum : p true + p false = 1 := by
      have hts := p.tsum_coe
      rw [tsum_fintype, Fintype.sum_bool] at hts
      exact hts
    have h1 : p true = 1 / (11 : ℝ≥0∞) := hsound
    have h11 : (11 : ℝ≥0∞) ≠ 0 := by norm_num
    have h11top : (11 : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top 11
    have hadd : (1 / (11 : ℝ≥0∞)) + (10 / (11 : ℝ≥0∞)) = 1 := by
      rw [← ENNReal.add_div]
      norm_num
      exact ENNReal.div_self h11 h11top
    have hneTop : (1 / (11 : ℝ≥0∞)) ≠ ⊤ := ENNReal.div_ne_top ENNReal.one_ne_top h11
    have heq : (1 / (11 : ℝ≥0∞)) + p false = (1 / (11 : ℝ≥0∞)) + 10 / (11 : ℝ≥0∞) := by
      calc (1 / (11 : ℝ≥0∞)) + p false = p true + p false := by rw [h1]
        _ = 1 := hsum
        _ = (1 / (11 : ℝ≥0∞)) + 10 / (11 : ℝ≥0∞) := hadd.symm
    exact (ENNReal.add_right_inj hneTop).mp heq
  have hpar : ((PMF.uniformOfFintype (Fin 2 → Fin 3 → ZMod 11)).map
      (batchMulVerifyParallel mal3ExampleA mal3ExampleB mal3ExampleCShare
        (fun _ => mal3ExampleA') (fun _ => mal3ExampleC'))) true = (1 / (11 : ℝ≥0∞)) ^ 2 := by
    simpa [ZMod.card] using
      batchMulVerify_parallel_sound_eq (k := 2) mal3ExampleA mal3ExampleB mal3ExampleCShare
        (fun _ => mal3ExampleA') (fun _ => mal3ExampleC') herrNe
  have hcheat : (malicious3PCReal mal3ExampleA mal3ExampleB 2 mal3ExampleAdv).toOuterMeasure
      {o | (∃ m, o.extractedMulErr m ≠ 0) ∧ o.honestAccepted 0 = true} ≤ 1 / (11 : ℝ≥0∞) := by
    simpa [ZMod.card] using
      malicious3PC_active_cheat_prob_le mal3ExampleA mal3ExampleB 2 mal3ExampleAdv
        (j := 0) h0ne2
  exact ⟨hopen0, hopen1, hopenH, herr1, hsound, hcatch, hpar,
    malicious3PC_sim_equiv mal3ExampleA mal3ExampleB 2 mal3ExampleAdv, hcheat⟩

end PaperLib.InformationTheory.Cryptography.MultipartyComputation
