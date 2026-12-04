/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.ChannelCapacity.ArbitrarilyVaryingChannel.CodingTools
public import PaperLib.InformationTheory.RateDistortion.CodingTheoremExt
public import TauCeti.Probability.ProbabilityMassFunction.Finite

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Discrete Memoryless Wiretap Secrecy Codes, Rényi Measures, and Smooth Max-Information

Foundational finite-alphabet carriers, natural-base entropy/divergence functionals, and smooth
max-information bounds for discrete memoryless wiretap channel coding under standard Lean axioms,
built directly over canonical `InformationTheory.DiscreteChannel`,
`InformationTheory.ChannelBlockCode`, `InformationTheory.dmcExtend`,
`InformationTheory.compChannel`, `InformationTheory.channelOutputPMF`,
`InformationTheory.channelJointPMF`, `InformationTheory.channelMutualInfoNat`,
`PaperLib.InformationTheory.jointMutualInfoReal`, `InformationTheory.infoCapacity`,
`InformationTheory.pmfShannonEntropyReal`, `InformationTheory.discreteKLDiv`,
`PMF.uniformFintype`, and `PMF.prod`:

1. **Natural-base conditional entropies, Rényi quantities, mutual information & capacity**:
   - `PaperLib.InformationTheory.condChannelEntropy` and
     `PaperLib.InformationTheory.condJointEntropy`, with the chain rule `condJointEntropy_eq_sub`,
     swap symmetry `condJointEntropy_channelJointPMF_swap`, and `condEntropyReal` bridge.
   - `PaperLib.InformationTheory.renyiDivOrder` ($D_{1+s}(P \Vert Q)$) and
     `PaperLib.InformationTheory.condRenyiEntropy` ($H_{1+s}(A \mid E)$), with exponential moment
     identities, KL domination `discreteKLDiv_le_renyiDivOrder`, order monotonicity
     `renyiDivOrder_mono`, and $s \to 0^+$ right-hand limits `tendsto_renyiDivOrder_nhdsGT_zero`
     and `tendsto_condRenyiEntropy_nhdsGT_zero`.
   - `PaperLib.InformationTheory.jointMutualInfoNat` ($I(X \wedge Y)$) and
     `PaperLib.InformationTheory.channelCapacityNat` ($C_W$), with entropy/KL decompositions and
     capacity attainment `isGreatest_range_channelMutualInfoNat`.
2. **Randomized wiretap secrecy codes and memoryless degradation**:
   - `PaperLib.InformationTheory.WiretapSecrecyCode` (with deterministic embedding
     `WiretapSecrecyCode.ofBlockCode`), average decoding error probability
     `PaperLib.InformationTheory.avgDecodingError` (agreeing with `avgBlockError` on
     `ofBlockCode`), and mutual-information secrecy leakage
     `PaperLib.InformationTheory.secrecyLeakage`.
   - Memoryless extension distributivity `PaperLib.InformationTheory.dmcExtend_compChannel` and
     degraded-channel data processing (`channelMutualInfoNat_compChannel_le`,
     `channelCapacityNat_compChannel_le`).
3. **Subnormalized channels, smooth max-information & positivity constants**:
   - `PaperLib.InformationTheory.SubnormChannel`,
     `PaperLib.InformationTheory.maskedSubchannel`, `PaperLib.InformationTheory.maxInfo`
     ($I_{\max}(W)$), `PaperLib.InformationTheory.smoothAdmSet`, and $\varepsilon$-smooth
     max-information `PaperLib.InformationTheory.smoothMaxInfo` ($I_{\max}^\varepsilon(W)$).
   - Encoded channels `PaperLib.InformationTheory.encodedChannel`, Hoeffding smoothing parameter
     `PaperLib.InformationTheory.smoothEps`, and minimum positive probability constants
     `PaperLib.InformationTheory.minPosProb`, `PaperLib.InformationTheory.minPosChannelProb`, and
     `PaperLib.InformationTheory.channelConst`.

## Main definitions

- `PaperLib.InformationTheory.condChannelEntropy`, `PaperLib.InformationTheory.condJointEntropy`,
  `PaperLib.InformationTheory.renyiDivOrder`, `PaperLib.InformationTheory.condRenyiEntropy`,
  `PaperLib.InformationTheory.jointMutualInfoNat`, `PaperLib.InformationTheory.channelCapacityNat`.
- `PaperLib.InformationTheory.WiretapSecrecyCode`,
  `PaperLib.InformationTheory.WiretapSecrecyCode.ofBlockCode`,
  `PaperLib.InformationTheory.avgDecodingError`, `PaperLib.InformationTheory.secrecyLeakage`.
- `PaperLib.InformationTheory.SubnormChannel`,
  `PaperLib.InformationTheory.SubnormChannel.ofChannel`,
  `PaperLib.InformationTheory.maskedSubchannel`, `PaperLib.InformationTheory.maxInfo`,
  `PaperLib.InformationTheory.smoothAdmSet`, `PaperLib.InformationTheory.smoothMaxInfo`,
  `PaperLib.InformationTheory.encodedChannel`, `PaperLib.InformationTheory.smoothEps`,
  `PaperLib.InformationTheory.minPosProb`, `PaperLib.InformationTheory.minPosChannelProb`,
  `PaperLib.InformationTheory.channelConst`.

## Main results

- `PaperLib.InformationTheory.condJointEntropy_eq_sub`,
  `PaperLib.InformationTheory.condJointEntropy_eq_condEntropyReal`,
  `PaperLib.InformationTheory.condJointEntropy_channelJointPMF_swap`,
  `PaperLib.InformationTheory.discreteKLDiv_le_renyiDivOrder`,
  `PaperLib.InformationTheory.renyiDivOrder_mono`,
  `PaperLib.InformationTheory.tendsto_renyiDivOrder_nhdsGT_zero`,
  `PaperLib.InformationTheory.tendsto_condRenyiEntropy_nhdsGT_zero`,
  `PaperLib.InformationTheory.isGreatest_range_channelMutualInfoNat`,
  `PaperLib.InformationTheory.channelMutualInfoNat_compChannel_le`,
  `PaperLib.InformationTheory.channelCapacityNat_compChannel_le`.
- `PaperLib.InformationTheory.avgDecodingError_ofBlockCode`,
  `PaperLib.InformationTheory.dmcExtend_compChannel`,
  `PaperLib.InformationTheory.smoothMaxInfo_le_of_mem`,
  `PaperLib.InformationTheory.neg_log_toReal_le_channelConst`.

## References

- A. D. Wyner, *The wire-tap channel*, Bell System Technical Journal 54(8):1355–1387, 1975,
  doi:10.1002/j.1538-7305.1975.tb02040.x.
- I. Csiszár and J. Körner, *Broadcast channels with confidential messages*, IEEE Trans. Inform.
  Theory 24(3):339–348, 1978, doi:10.1109/tit.1978.1055892.
- A. Rényi, *On measures of entropy and information*, Proc. Fourth Berkeley Symp. Math. Statist.
  Probab., Vol. 1, pp. 547–561, 1961.
- A. Vitanov, F. Dupuis, M. Tomamichel, and R. Renner, *Chain rules for smooth min- and
  max-entropies*, IEEE Trans. Inform. Theory 59(5):2603–2612, 2013,
  doi:10.1109/tit.2013.2238656.
- I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*,
  2nd ed., Cambridge University Press, 2011, ISBN 978-0-521-19681-9.
- A. El Gamal and Y.-H. Kim, *Network Information Theory*, Cambridge University Press, 2011,
  doi:10.1017/cbo9781139030687.
- M. Hayashi, *Quantum Information Theory and Quantum Statistics*, Springer-Verlag, Berlin, 2007,
  doi:10.1007/978-3-540-74636-2.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Set InformationTheory

namespace PaperLib.InformationTheory

/-! ### 1. Natural-base conditional entropies, Rényi quantities, mutual information & capacity -/

section EntropyAndCapacityDefs

variable {A E X Y : Type*}

/-- Conditional channel entropy
$H(W \mid P) = -\sum_{x \in X} \sum_{y \in Y} P(x) W(y \mid x) \log W(y \mid x)$ in nats of a
channel `W : DiscreteChannel X Y` given an input distribution `P : PMF X`. -/
def condChannelEntropy [Fintype X] [Fintype Y] (P : PMF X) (W : DiscreteChannel X Y) : ℝ :=
  -∑ x : X, ∑ y : Y, (P x).toReal * (W x y).toReal * Real.log (W x y).toReal

/-- Definitional unfolding of `condChannelEntropy`. -/
lemma condChannelEntropy_def [Fintype X] [Fintype Y] (P : PMF X) (W : DiscreteChannel X Y) :
    condChannelEntropy P W =
      -∑ x : X, ∑ y : Y, (P x).toReal * (W x y).toReal * Real.log (W x y).toReal := by rfl

/-- Conditional joint Shannon entropy
$H(A \mid E) = -\sum_{e \in E} \sum_{a \in A} P_{AE}(a, e) \log \frac{P_{AE}(a, e)}{P_E(e)}$
in nats of `P : PMF (A × E)`. -/
def condJointEntropy [Fintype A] [Fintype E] (P : PMF (A × E)) : ℝ :=
  -∑ e : E, ∑ a : A,
    (P (a, e)).toReal * Real.log ((P (a, e)).toReal / (P.map Prod.snd e).toReal)

/-- Definitional unfolding of `condJointEntropy`. -/
lemma condJointEntropy_def [Fintype A] [Fintype E] (P : PMF (A × E)) :
    condJointEntropy P =
      -∑ e : E, ∑ a : A,
        (P (a, e)).toReal * Real.log ((P (a, e)).toReal / (P.map Prod.snd e).toReal) := by rfl

/-- Natural-base Rényi divergence of order $1 + s$,
$D_{1+s}(P \Vert Q) = \frac{1}{s} \log \sum_{a \in A} P(a)^{1+s} Q(a)^{-s}$. -/
def renyiDivOrder [Fintype A] (s : ℝ) (P Q : PMF A) : ℝ :=
  (1 / s) * Real.log (∑ a : A, (P a).toReal ^ (1 + s) * (Q a).toReal ^ (-s))

/-- Definitional unfolding of `renyiDivOrder`. -/
lemma renyiDivOrder_def [Fintype A] (s : ℝ) (P Q : PMF A) :
    renyiDivOrder s P Q =
      (1 / s) * Real.log (∑ a : A, (P a).toReal ^ (1 + s) * (Q a).toReal ^ (-s)) := by rfl

/-- Conditional Rényi entropy of order $1 + s$ in nats,
$H_{1+s}(A \mid E) = -\frac{1}{s} \log \sum_e P_E(e) \sum_a (P_{AE}(a, e) / P_E(e))^{1+s}$. -/
def condRenyiEntropy [Fintype A] [Fintype E] (s : ℝ) (P : PMF (A × E)) : ℝ :=
  -(1 / s) * Real.log (∑ e : E, (P.map Prod.snd e).toReal *
    ∑ a : A, ((P (a, e)).toReal / (P.map Prod.snd e).toReal) ^ (1 + s))

/-- Definitional unfolding of `condRenyiEntropy`. -/
lemma condRenyiEntropy_def [Fintype A] [Fintype E] (s : ℝ) (P : PMF (A × E)) :
    condRenyiEntropy s P =
      -(1 / s) * Real.log (∑ e : E, (P.map Prod.snd e).toReal *
        ∑ a : A, ((P (a, e)).toReal / (P.map Prod.snd e).toReal) ^ (1 + s)) := by rfl

/-- Natural-base joint mutual information
$I(X \wedge Y) = (\log 2) \cdot I_2(P_{XY})$ of `P : PMF (X × Y)` in nats, built on canonical
`PaperLib.InformationTheory.jointMutualInfoReal`. -/
def jointMutualInfoNat [Fintype X] [Fintype Y] (P : PMF (X × Y)) : ℝ :=
  Real.log 2 * jointMutualInfoReal P

/-- Definitional unfolding of `jointMutualInfoNat`. -/
lemma jointMutualInfoNat_def [Fintype X] [Fintype Y] (P : PMF (X × Y)) :
    jointMutualInfoNat P = Real.log 2 * jointMutualInfoReal P := by rfl

/-- Single-letter natural-base channel capacity
$C_W = (\log 2) \cdot C_2(W)$ of `W : DiscreteChannel X Y` in nats, built on canonical
`InformationTheory.infoCapacity`. -/
def channelCapacityNat [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) : ℝ :=
  Real.log 2 * infoCapacity W

/-- Definitional unfolding of `channelCapacityNat`. -/
lemma channelCapacityNat_def [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) :
    channelCapacityNat W = Real.log 2 * infoCapacity W := by rfl

end EntropyAndCapacityDefs

/-! ### 2. Wiretap channel secrecy codes and memoryless degradation -/

section WiretapSystemModelDefs

variable {M X Y E : Type*}

/-- A length-$n$ wiretap secrecy code with randomized encoder $e : M \to \mathrm{PMF}(X^n)$ and
deterministic decoder $d : Y^n \to M$. -/
@[ext]
structure WiretapSecrecyCode (M X Y : Type*) (n : ℕ) where
  /-- Randomized encoder $e : M \to \mathrm{PMF}(X^n)$ generating $x^n \sim P_{X^n \mid M = m}$. -/
  encoder : M → PMF (Fin n → X)
  /-- Deterministic decoder $d : Y^n \to M$ mapping observation $y^n$ to $\hat{m} \in M$. -/
  decoder : (Fin n → Y) → M

/-- View any deterministic `InformationTheory.ChannelBlockCode X Y n M` as a `WiretapSecrecyCode`
with pure point-mass encoder `fun m ↦ PMF.pure (C.encoder m)`. -/
def WiretapSecrecyCode.ofBlockCode {n M : ℕ} (C : ChannelBlockCode X Y n M) :
    WiretapSecrecyCode (Fin M) X Y n where
  encoder m := PMF.pure (C.encoder m)
  decoder := C.decoder

/-- Definitional unfolding of `WiretapSecrecyCode.ofBlockCode`. -/
lemma WiretapSecrecyCode.ofBlockCode_def {n M : ℕ} (C : ChannelBlockCode X Y n M) :
    WiretapSecrecyCode.ofBlockCode C =
      ⟨fun m ↦ PMF.pure (C.encoder m), C.decoder⟩ := by rfl

/-- Encoder evaluation of `WiretapSecrecyCode.ofBlockCode`. -/
@[simp, grind =] lemma WiretapSecrecyCode.ofBlockCode_encoder {n M : ℕ}
    (C : ChannelBlockCode X Y n M) (m : Fin M) :
    (WiretapSecrecyCode.ofBlockCode C).encoder m = PMF.pure (C.encoder m) := by rfl

/-- Decoder evaluation of `WiretapSecrecyCode.ofBlockCode`. -/
@[simp, grind =] lemma WiretapSecrecyCode.ofBlockCode_decoder {n M : ℕ}
    (C : ChannelBlockCode X Y n M) :
    (WiretapSecrecyCode.ofBlockCode C).decoder = C.decoder := by rfl

/-- Average decoding error probability $\Pr(d(Y^n) \ne M)$ under a uniform message distribution on
nonempty `M` across `dmcExtend n V`. -/
def avgDecodingError [Fintype M] [Nonempty M] [Fintype Y] {n : ℕ}
    (C : WiretapSecrecyCode M X Y n) (V : DiscreteChannel X Y) : ℝ := by
  classical
  exact ∑ m : M, (PMF.uniformFintype M m).toReal * ∑ y : Fin n → Y,
    if C.decoder y ≠ m then (compChannel (dmcExtend n V) C.encoder m y).toReal else 0

/-- Definitional unfolding of `avgDecodingError`. -/
lemma avgDecodingError_def [Fintype M] [Nonempty M] [Fintype Y] [DecidableEq M] {n : ℕ}
    (C : WiretapSecrecyCode M X Y n) (V : DiscreteChannel X Y) :
    avgDecodingError C V =
      (1 / (Fintype.card M : ℝ)) *
        ∑ m : M, ∑ y : Fin n → Y,
          if C.decoder y ≠ m then (compChannel (dmcExtend n V) C.encoder m y).toReal else 0 := by
  rw [avgDecodingError]
  simp only [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div,
    ← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs <;> rfl

/-- Average decoding error probability is nonnegative. -/
theorem avgDecodingError_nonneg [Fintype M] [Nonempty M] [Fintype Y] {n : ℕ}
    (C : WiretapSecrecyCode M X Y n) (V : DiscreteChannel X Y) :
    0 ≤ avgDecodingError C V := by
  classical
  rw [avgDecodingError_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun y _ ↦ ?_)
  split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

/-- For a deterministic `ChannelBlockCode X Y n M` (`[NeZero M]`), `avgDecodingError` on
`WiretapSecrecyCode.ofBlockCode C` agrees exactly with `InformationTheory.avgBlockError V C`. -/
@[simp] theorem avgDecodingError_ofBlockCode [Fintype Y] {n M : ℕ} [NeZero M]
    (C : ChannelBlockCode X Y n M) (V : DiscreteChannel X Y) :
    avgDecodingError (WiretapSecrecyCode.ofBlockCode C) V = avgBlockError V C := by
  rw [avgDecodingError_def, avgBlockError_def, Fintype.card_fin, one_div, mul_comm]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [codeWordError_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp [compChannel_apply, PMF.pure_bind]

/-- Mutual-information secrecy leakage $I(M \wedge E^n)$ between $M \sim \mathrm{Unif}(\mathbf{M})$
and eavesdropper observation $E^n$ over $(W \circ V)^n$. -/
def secrecyLeakage [Fintype M] [Nonempty M] [Fintype E] {n : ℕ}
    (C : WiretapSecrecyCode M X Y n) (V : DiscreteChannel X Y) (W : DiscreteChannel Y E) : ℝ :=
  channelMutualInfoNat (PMF.uniformFintype M)
    (compChannel (dmcExtend n (compChannel W V)) C.encoder)

/-- Definitional unfolding of `secrecyLeakage`. -/
lemma secrecyLeakage_def [Fintype M] [Nonempty M] [Fintype E] {n : ℕ}
    (C : WiretapSecrecyCode M X Y n) (V : DiscreteChannel X Y) (W : DiscreteChannel Y E) :
    secrecyLeakage C V W =
      channelMutualInfoNat (PMF.uniformFintype M)
        (compChannel (dmcExtend n (compChannel W V)) C.encoder) := by rfl

/-- Mutual-information secrecy leakage is nonnegative. -/
theorem secrecyLeakage_nonneg [Fintype M] [Nonempty M] [Fintype E] {n : ℕ}
    (C : WiretapSecrecyCode M X Y n) (V : DiscreteChannel X Y) (W : DiscreteChannel Y E) :
    0 ≤ secrecyLeakage C V W :=
  channelMutualInfoNat_nonneg _ _

/-- The $n$-fold memoryless extension of `compChannel W V` equals
`compChannel (dmcExtend n W) (dmcExtend n V)`. -/
theorem dmcExtend_compChannel [Finite Y] (n : ℕ)
    (V : DiscreteChannel X Y) (W : DiscreteChannel Y E) :
    dmcExtend n (compChannel W V) = compChannel (dmcExtend n W) (dmcExtend n V) := by
  have := Fintype.ofFinite Y
  funext x; ext e
  rw [dmcExtend_apply, PMF.pi_apply, compChannel_apply, PMF.bind_apply, tsum_fintype]
  simp_rw [dmcExtend_apply, PMF.pi_apply, compChannel_apply, PMF.bind_apply, tsum_fintype,
    ← Finset.prod_mul_distrib]
  exact Fintype.prod_sum fun i y ↦ V (x i) y * W y (e i)

end WiretapSystemModelDefs

/-! ### 3. Subnormalized channels, smooth max-information & positivity constants -/

section SmoothMaxInfoAndPositivityDefs

variable {V X Y Z : Type*}

/-- A subnormalized channel $W : X \to Y$ into a finite output alphabet `Y`, with
`0 ≤ W(y | x)` and `∑ y, W(y | x) ≤ 1`. -/
@[ext]
structure SubnormChannel (X Y : Type*) [Fintype Y] where
  /-- Transition weight $W(y \mid x) \in \mathbb{R}$. -/
  toFun : X → Y → ℝ
  /-- Pointwise nonnegativity $0 \le W(y \mid x)$. -/
  nonneg' : ∀ x y, 0 ≤ toFun x y
  /-- Row-sum subnormalization $\sum_{y \in Y} W(y \mid x) \le 1$. -/
  sum_le_one' : ∀ x, ∑ y : Y, toFun x y ≤ 1

/-- Transition weights of a subnormalized channel are nonnegative. -/
@[simp] lemma SubnormChannel.nonneg [Fintype Y] (W : SubnormChannel X Y) (x : X) (y : Y) :
    0 ≤ W.toFun x y := W.nonneg' x y

/-- Each row of a subnormalized channel sums to at most `1`. -/
lemma SubnormChannel.sum_le_one [Fintype Y] (W : SubnormChannel X Y) (x : X) :
    ∑ y : Y, W.toFun x y ≤ 1 := W.sum_le_one' x

/-- Every normalized channel `W : DiscreteChannel X Y` defines a subnormalized channel. -/
def SubnormChannel.ofChannel [Fintype Y] (W : DiscreteChannel X Y) : SubnormChannel X Y where
  toFun x y := (W x y).toReal
  nonneg' _ _ := ENNReal.toReal_nonneg
  sum_le_one' x := (PMF.sum_toReal_eq_one (W x)).le

/-- Definitional unfolding of `SubnormChannel.ofChannel`. -/
lemma SubnormChannel.ofChannel_def [Fintype Y] (W : DiscreteChannel X Y) :
    SubnormChannel.ofChannel W =
      ⟨fun x y ↦ (W x y).toReal, fun _ _ ↦ ENNReal.toReal_nonneg,
        fun x ↦ (PMF.sum_toReal_eq_one (W x)).le⟩ := by rfl

/-- Pointwise evaluation of `SubnormChannel.ofChannel W`. -/
@[simp, grind =] lemma SubnormChannel.ofChannel_toFun [Fintype Y] (W : DiscreteChannel X Y)
    (x : X) (y : Y) :
    (SubnormChannel.ofChannel W).toFun x y = (W x y).toReal := by rfl

/-- Masked subnormalized channel $W_T(y \mid x) = W(y \mid x) \mathbf{1}((x, y) \in T)$ for
`W : DiscreteChannel X Y` and `T : Set (X × Y)`. -/
def maskedSubchannel [Fintype Y] (W : DiscreteChannel X Y) (T : Set (X × Y)) :
    SubnormChannel X Y where
  toFun x y := by classical exact if (x, y) ∈ T then (W x y).toReal else 0
  nonneg' x y := by classical split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  sum_le_one' x := by
    classical
    refine (Finset.sum_le_sum fun y _ ↦ ?_).trans_eq (PMF.sum_toReal_eq_one (W x))
    split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]

/-- Definitional unfolding of `(maskedSubchannel W T).toFun x y`. -/
lemma maskedSubchannel_toFun_def [Fintype Y] (W : DiscreteChannel X Y) (T : Set (X × Y))
    (x : X) (y : Y) :
    (maskedSubchannel W T).toFun x y =
      by classical exact if (x, y) ∈ T then (W x y).toReal else 0 := by rfl

/-- Pointwise evaluation of `(maskedSubchannel W T).toFun x y`. -/
@[simp, grind =] lemma maskedSubchannel_toFun [Fintype Y] (W : DiscreteChannel X Y)
    (T : Set (X × Y)) (x : X) (y : Y) [Decidable ((x, y) ∈ T)] :
    (maskedSubchannel W T).toFun x y = if (x, y) ∈ T then (W x y).toReal else 0 := by
  dsimp [maskedSubchannel]; split_ifs <;> rfl

/-- Evaluation of `(maskedSubchannel W T).toFun x y` when `(x, y) ∈ T`. -/
lemma maskedSubchannel_toFun_of_mem [Fintype Y] (W : DiscreteChannel X Y) {T : Set (X × Y)}
    {x : X} {y : Y} (h : (x, y) ∈ T) :
    (maskedSubchannel W T).toFun x y = (W x y).toReal := by
  classical simp [h]

/-- Evaluation of `(maskedSubchannel W T).toFun x y` when `(x, y) ∉ T`. -/
lemma maskedSubchannel_toFun_of_not_mem [Fintype Y] (W : DiscreteChannel X Y) {T : Set (X × Y)}
    {x : X} {y : Y} (h : (x, y) ∉ T) :
    (maskedSubchannel W T).toFun x y = 0 := by
  classical simp [h]

/-- The masked subnormalized channel is pointwise bounded above by `(W x y).toReal`. -/
lemma maskedSubchannel_toFun_le [Fintype Y] (W : DiscreteChannel X Y) (T : Set (X × Y))
    (x : X) (y : Y) :
    (maskedSubchannel W T).toFun x y ≤ (W x y).toReal := by
  classical
  rw [maskedSubchannel_toFun]
  split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]

/-- Masking by `Set.univ` recovers `SubnormChannel.ofChannel W`. -/
@[simp, grind =] lemma maskedSubchannel_univ [Fintype Y] (W : DiscreteChannel X Y) :
    maskedSubchannel W Set.univ = SubnormChannel.ofChannel W := by
  ext x y; classical simp

/-- Max-information $I_{\max}(W) = \log \sum_{y \in Y} \sup_{x \in X} W(y \mid x)$ of
`W : SubnormChannel X Y` into a finite output alphabet `Y`. -/
def maxInfo [Fintype Y] (W : SubnormChannel X Y) : ℝ :=
  Real.log (∑ y : Y, ⨆ x : X, W.toFun x y)

/-- Definitional unfolding of `maxInfo`. -/
lemma maxInfo_def [Fintype Y] (W : SubnormChannel X Y) :
    maxInfo W = Real.log (∑ y : Y, ⨆ x : X, W.toFun x y) := by rfl

/-- The family of $\varepsilon$-admissible smoothing sets $T \subseteq X \times Y$ satisfying
$\sum_{y \in Y} W_T(y \mid x) \ge 1 - \varepsilon$ for all $x$. -/
def smoothAdmSet [Fintype Y] (ε : ℝ) (W : DiscreteChannel X Y) : Set (Set (X × Y)) :=
  {T | ∀ x : X, 1 - ε ≤ ∑ y : Y, (maskedSubchannel W T).toFun x y}

/-- Definitional unfolding of `smoothAdmSet`. -/
lemma smoothAdmSet_def [Fintype Y] (ε : ℝ) (W : DiscreteChannel X Y) :
    smoothAdmSet ε W = {T | ∀ x : X, 1 - ε ≤ ∑ y : Y, (maskedSubchannel W T).toFun x y} := by rfl

/-- Membership characterization for `smoothAdmSet ε W`. -/
@[grind =] lemma mem_smoothAdmSet_iff [Fintype Y] {ε : ℝ} {W : DiscreteChannel X Y}
    {T : Set (X × Y)} :
    T ∈ smoothAdmSet ε W ↔ ∀ x : X, 1 - ε ≤ ∑ y : Y, (maskedSubchannel W T).toFun x y := Iff.rfl

/-- Whenever $\varepsilon \ge 0$, `Set.univ` is $\varepsilon$-admissible for any `W`. -/
theorem univ_mem_smoothAdmSet [Fintype Y] {ε : ℝ} (hε : 0 ≤ ε) (W : DiscreteChannel X Y) :
    Set.univ ∈ smoothAdmSet ε W := by
  rw [mem_smoothAdmSet_iff]; intro x
  simp only [maskedSubchannel_univ, SubnormChannel.ofChannel_toFun, PMF.sum_toReal_eq_one]
  linarith

/-- The $\varepsilon$-smooth max-information
$I_{\max}^\varepsilon(W) = \inf_{T \in \mathrm{smoothAdmSet}(\varepsilon, W)} I_{\max}(W_T)$ for a
channel `W : DiscreteChannel X Y` into a finite output alphabet `Y`. -/
def smoothMaxInfo [Fintype Y] (ε : ℝ) (W : DiscreteChannel X Y) : ℝ :=
  sInf ((fun T ↦ maxInfo (maskedSubchannel W T)) '' smoothAdmSet ε W)

/-- Definitional unfolding of `smoothMaxInfo`. -/
lemma smoothMaxInfo_def [Fintype Y] (ε : ℝ) (W : DiscreteChannel X Y) :
    smoothMaxInfo ε W =
      sInf ((fun T ↦ maxInfo (maskedSubchannel W T)) '' smoothAdmSet ε W) := by rfl

/-- Every $\varepsilon$-admissible set $T \in \mathrm{smoothAdmSet}(\varepsilon, W)$ satisfies
$I_{\max}^\varepsilon(W) \le I_{\max}(W_T)$. -/
theorem smoothMaxInfo_le_of_mem [Finite X] [Fintype Y] {ε : ℝ}
    {W : DiscreteChannel X Y} {T : Set (X × Y)} (hT : T ∈ smoothAdmSet ε W) :
    smoothMaxInfo ε W ≤ maxInfo (maskedSubchannel W T) := by
  rw [smoothMaxInfo_def]
  exact csInf_le ((fun S ↦ maxInfo (maskedSubchannel W S)) '' smoothAdmSet ε W).toFinite.bddBelow
    ⟨T, hT, rfl⟩

/-- Combined encoder-channel $W_{e_0} = W^n \circ e_0 : V \to \mathrm{PMF}(Z^n)$. -/
def encodedChannel (n : ℕ) (W : DiscreteChannel X Z) (e₀ : V → (Fin n → X)) :
    DiscreteChannel V (Fin n → Z) :=
  fun v ↦ dmcExtend n W (e₀ v)

/-- Definitional unfolding of `encodedChannel`. -/
lemma encodedChannel_def (n : ℕ) (W : DiscreteChannel X Z) (e₀ : V → (Fin n → X)) :
    encodedChannel n W e₀ = fun v ↦ dmcExtend n W (e₀ v) := by rfl

/-- Pointwise evaluation of `encodedChannel n W e₀` at `v : V`. -/
@[simp, grind =] lemma encodedChannel_apply (n : ℕ) (W : DiscreteChannel X Z)
    (e₀ : V → (Fin n → X)) (v : V) :
    encodedChannel n W e₀ v = dmcExtend n W (e₀ v) := by rfl

/-- Hoeffding concentration smoothing parameter $\varepsilon_n = 2 |X| |Z| e^{-2 n \delta^2}$. -/
def smoothEps (X Z : Type*) [Fintype X] [Fintype Z] (n : ℕ) (δ : ℝ) : ℝ :=
  2 * (Fintype.card X : ℝ) * (Fintype.card Z : ℝ) * Real.exp (-2 * (n : ℝ) * δ ^ 2)

/-- Definitional unfolding of `smoothEps`. -/
lemma smoothEps_def (X Z : Type*) [Fintype X] [Fintype Z] (n : ℕ) (δ : ℝ) :
    smoothEps X Z n δ =
      2 * (Fintype.card X : ℝ) * (Fintype.card Z : ℝ) * Real.exp (-2 * (n : ℝ) * δ ^ 2) := by
  rfl

/-- The smoothing parameter $\varepsilon_n$ is nonnegative. -/
theorem smoothEps_nonneg (X Z : Type*) [Fintype X] [Fintype Z] (n : ℕ) (δ : ℝ) :
    0 ≤ smoothEps X Z n δ := by
  rw [smoothEps_def]; positivity

/-- The finite set of support elements `{a : X | 0 < (P a).toReal}` is nonempty for every
`P : PMF X`. -/
lemma support_toReal_pos_nonempty [Fintype X] (P : PMF X) :
    (Finset.univ.filter fun a : X ↦ 0 < (P a).toReal).Nonempty := by
  obtain ⟨a, ha⟩ := P.support_nonempty
  refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩⟩
  exact ENNReal.toReal_pos ((P.mem_support_iff a).mp ha) (P.apply_ne_top a)

/-- Minimum positive probability mass $\min_{a \in \mathrm{supp}(P)} P(a)$ of `P : PMF X` on a
finite alphabet `X`. -/
def minPosProb [Fintype X] (P : PMF X) : ℝ :=
  (Finset.univ.filter fun a : X ↦ 0 < (P a).toReal).inf' (support_toReal_pos_nonempty P)
    (fun a ↦ (P a).toReal)

/-- Definitional unfolding of `minPosProb`. -/
lemma minPosProb_def [Fintype X] (P : PMF X) :
    minPosProb P =
      (Finset.univ.filter fun a : X ↦ 0 < (P a).toReal).inf' (support_toReal_pos_nonempty P)
        (fun a ↦ (P a).toReal) := by rfl

/-- `minPosProb P` is strictly positive. -/
theorem minPosProb_pos [Fintype X] (P : PMF X) : 0 < minPosProb P := by
  rw [minPosProb_def]
  exact (Finset.lt_inf'_iff _).mpr fun a ha ↦ (Finset.mem_filter.mp ha).2

/-- For every `a : X` with `0 < (P a).toReal`, `minPosProb P ≤ (P a).toReal`. -/
theorem minPosProb_le_of_pos [Fintype X] (P : PMF X) {a : X} (ha : 0 < (P a).toReal) :
    minPosProb P ≤ (P a).toReal := by
  rw [minPosProb_def]
  exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)

/-- `minPosProb P` is at most `1`. -/
theorem minPosProb_le_one [Fintype X] (P : PMF X) : minPosProb P ≤ 1 := by
  obtain ⟨a, ha⟩ := support_toReal_pos_nonempty P
  exact (minPosProb_le_of_pos P (Finset.mem_filter.mp ha).2).trans
    (ENNReal.toReal_mono ENNReal.one_ne_top (P.coe_le_one a))

/-- `Real.log (minPosProb P)` is nonpositive. -/
lemma log_minPosProb_nonpos [Fintype X] (P : PMF X) : Real.log (minPosProb P) ≤ 0 :=
  Real.log_nonpos (minPosProb_pos P).le (minPosProb_le_one P)

/-- The finite set of support pairs `{(x, y) : X × Y | 0 < (W x y).toReal}` is nonempty whenever
`X` is nonempty. -/
lemma channelSupport_toReal_pos_nonempty [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    (Finset.univ.filter fun p : X × Y ↦ 0 < (W p.1 p.2).toReal).Nonempty := by
  let x₀ : X := Classical.arbitrary X
  obtain ⟨y₀, hy₀⟩ := (W x₀).support_nonempty
  refine ⟨(x₀, y₀), Finset.mem_filter.mpr ⟨Finset.mem_univ (x₀, y₀), ?_⟩⟩
  exact ENNReal.toReal_pos (((W x₀).mem_support_iff y₀).mp hy₀) ((W x₀).apply_ne_top y₀)

/-- Minimum positive transition probability $\min_{(a, b) \in \mathrm{supp}(W)} W(b \mid a)$ of a
channel `W : DiscreteChannel X Y` on finite nonempty input alphabet `X`. -/
def minPosChannelProb [Fintype X] [Nonempty X] [Fintype Y] (W : DiscreteChannel X Y) : ℝ :=
  (Finset.univ.filter fun p : X × Y ↦ 0 < (W p.1 p.2).toReal).inf'
    (channelSupport_toReal_pos_nonempty W) (fun p ↦ (W p.1 p.2).toReal)

/-- Definitional unfolding of `minPosChannelProb`. -/
lemma minPosChannelProb_def [Fintype X] [Nonempty X] [Fintype Y] (W : DiscreteChannel X Y) :
    minPosChannelProb W =
      (Finset.univ.filter fun p : X × Y ↦ 0 < (W p.1 p.2).toReal).inf'
        (channelSupport_toReal_pos_nonempty W) (fun p ↦ (W p.1 p.2).toReal) := by rfl

/-- `minPosChannelProb W` is strictly positive. -/
theorem minPosChannelProb_pos [Fintype X] [Nonempty X] [Fintype Y] (W : DiscreteChannel X Y) :
    0 < minPosChannelProb W := by
  rw [minPosChannelProb_def]
  exact (Finset.lt_inf'_iff _).mpr fun p hp ↦ (Finset.mem_filter.mp hp).2

/-- For every `(a, b) : X × Y` with `0 < (W a b).toReal`,
`minPosChannelProb W ≤ (W a b).toReal`. -/
theorem minPosChannelProb_le_of_pos [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) {a : X} {b : Y} (hab : 0 < (W a b).toReal) :
    minPosChannelProb W ≤ (W a b).toReal := by
  rw [minPosChannelProb_def]
  exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), hab⟩)

/-- `minPosChannelProb W` is at most `1`. -/
theorem minPosChannelProb_le_one [Fintype X] [Nonempty X] [Fintype Y] (W : DiscreteChannel X Y) :
    minPosChannelProb W ≤ 1 := by
  obtain ⟨⟨a, b⟩, hab⟩ := channelSupport_toReal_pos_nonempty W
  exact (minPosChannelProb_le_of_pos W (Finset.mem_filter.mp hab).2).trans
    (ENNReal.toReal_mono ENNReal.one_ne_top ((W a).coe_le_one b))

/-- Channel constant $W_c = -\log \min_{(a, b) \in \mathrm{supp}(W)} W(b \mid a)$. -/
def channelConst [Fintype X] [Nonempty X] [Fintype Y] (W : DiscreteChannel X Y) : ℝ :=
  -Real.log (minPosChannelProb W)

/-- Definitional unfolding of `channelConst`. -/
lemma channelConst_def [Fintype X] [Nonempty X] [Fintype Y] (W : DiscreteChannel X Y) :
    channelConst W = -Real.log (minPosChannelProb W) := by rfl

/-- The channel constant $W_c$ is nonnegative. -/
theorem channelConst_nonneg [Fintype X] [Nonempty X] [Fintype Y] (W : DiscreteChannel X Y) :
    0 ≤ channelConst W := by
  rw [channelConst_def, Left.nonneg_neg_iff]
  exact Real.log_nonpos (minPosChannelProb_pos W).le (minPosChannelProb_le_one W)

/-- For every `(a, b) : X × Y` with `0 < (W a b).toReal`,
`-Real.log (W a b).toReal ≤ channelConst W`. -/
theorem neg_log_toReal_le_channelConst [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) {a : X} {b : Y} (hab : 0 < (W a b).toReal) :
    -Real.log (W a b).toReal ≤ channelConst W := by
  rw [channelConst_def, neg_le_neg_iff]
  exact Real.log_le_log (minPosChannelProb_pos W) (minPosChannelProb_le_of_pos W hab)

end SmoothMaxInfoAndPositivityDefs

/-! ### 4. Conditional entropies, Rényi limits, and natural-base capacity -/

section EntropyRenyiAndCapacityTheory

variable {A E X Y : Type*}

private lemma toReal_le_toReal_map_fst' [Finite E] (P : PMF (A × E)) (a : A) (e : E) :
    (P (a, e)).toReal ≤ (P.map Prod.fst a).toReal := by
  let _ : Fintype E := Fintype.ofFinite E
  rw [PMF.map_fst_apply_fintype, ENNReal.toReal_sum fun e' _ ↦ P.apply_ne_top (a, e')]
  exact Finset.single_le_sum (f := fun e' : E ↦ (P (a, e')).toReal)
    (fun e' _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ e)

private lemma toReal_le_toReal_map_snd' [Finite A] (P : PMF (A × E)) (a : A) (e : E) :
    (P (a, e)).toReal ≤ (P.map Prod.snd e).toReal := by
  let _ : Fintype A := Fintype.ofFinite A
  rw [PMF.map_snd_apply_fintype, ENNReal.toReal_sum fun a' _ ↦ P.apply_ne_top (a', e)]
  exact Finset.single_le_sum (f := fun a' : A ↦ (P (a', e)).toReal)
    (fun a' _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ a)

/-- `condChannelEntropy P W` equals the `P`-weighted average of `pmfShannonEntropyReal (W x)`. -/
theorem condChannelEntropy_eq_sum_pmfShannonEntropyReal [Fintype X] [Fintype Y]
    (P : PMF X) (W : DiscreteChannel X Y) :
    condChannelEntropy P W = ∑ x : X, (P x).toReal * pmfShannonEntropyReal (W x) := by
  rw [condChannelEntropy_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [pmfShannonEntropyReal_def, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [Real.negMulLog]; ring

/-- Conditional channel entropy $H(W \mid P)$ is nonnegative. -/
theorem condChannelEntropy_nonneg [Fintype X] [Fintype Y] (P : PMF X) (W : DiscreteChannel X Y) :
    0 ≤ condChannelEntropy P W := by
  rw [condChannelEntropy_eq_sum_pmfShannonEntropyReal]
  exact Finset.sum_nonneg fun x _ ↦
    mul_nonneg ENNReal.toReal_nonneg (pmfShannonEntropyReal_nonneg (W x))

/-- Joint Shannon entropy of `channelJointPMF P W` decomposes as $H(P_{XY}) = H(P) + H(W \mid P)$.
-/
theorem pmfShannonEntropyReal_channelJointPMF_eq_add [Fintype X] [Fintype Y]
    (P : PMF X) (W : DiscreteChannel X Y) :
    pmfShannonEntropyReal (channelJointPMF P W) =
      pmfShannonEntropyReal P + condChannelEntropy P W := by
  rw [condChannelEntropy_eq_sum_pmfShannonEntropyReal]
  exact pmfShannonEntropyReal_channelJointPMF P W

/-- Chain-rule identity $H(A \mid E) = H(A, E) - H(E)$ for `P : PMF (A × E)`. -/
theorem condJointEntropy_eq_sub [Fintype A] [Fintype E] (P : PMF (A × E)) :
    condJointEntropy P =
      pmfShannonEntropyReal P - pmfShannonEntropyReal (P.map Prod.snd) := by
  rw [condJointEntropy_def, pmfShannonEntropyReal_def, pmfShannonEntropyReal_def,
    Fintype.sum_prod_type_right]
  simp_rw [Real.negMulLog_def]
  have hrow : ∀ e : E,
      (∑ a : A, (P (a, e)).toReal *
          Real.log ((P (a, e)).toReal / (P.map Prod.snd e).toReal)) =
        (∑ a : A, (P (a, e)).toReal * Real.log (P (a, e)).toReal) -
          (P.map Prod.snd e).toReal * Real.log (P.map Prod.snd e).toReal := fun e ↦ by
    by_cases he : (P.map Prod.snd e).toReal = 0
    · have ha0 : ∀ a : A, (P (a, e)).toReal = 0 := fun a ↦
        le_antisymm ((toReal_le_toReal_map_snd' P a e).trans_eq he) ENNReal.toReal_nonneg
      simp only [ha0, he, zero_mul, Finset.sum_const_zero, sub_self]
    · rw [show (P.map Prod.snd e).toReal * Real.log (P.map Prod.snd e).toReal =
          ∑ a : A, (P (a, e)).toReal * Real.log (P.map Prod.snd e).toReal by
        rw [← Finset.sum_mul, PMF.map_snd_apply_fintype,
          ENNReal.toReal_sum fun a _ ↦ P.apply_ne_top (a, e)], ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : (P (a, e)).toReal = 0 <;> [simp [ha]; (rw [Real.log_div ha he]; ring)]
  simp_rw [hrow, Finset.sum_sub_distrib, neg_mul, Finset.sum_neg_distrib]; ring

/-- Canonical bridge identifying `condJointEntropy P` with `InformationTheory.condEntropyReal` on
`P.toMeasure`. -/
theorem condJointEntropy_eq_condEntropyReal [Fintype A] [Fintype E]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace E] [MeasurableSingletonClass E]
    (P : PMF (A × E)) :
    condJointEntropy P = condEntropyReal P.toMeasure := by
  rw [condJointEntropy_eq_sub, ← shannonEntropyReal_toMeasure P,
    ← shannonEntropyReal_toMeasure (P.map Prod.snd)]
  have hsnd : (P.map Prod.snd).toMeasure = P.toMeasure.snd := by
    rw [MeasureTheory.Measure.snd, PMF.toMeasure_map Prod.snd P measurable_snd]
  have hchain := shannonEntropyReal_eq_snd_add_condEntropyReal P.toMeasure
  rw [← hsnd] at hchain
  linarith

/-- Conditional joint Shannon entropy $H(A \mid E)$ is nonnegative. -/
theorem condJointEntropy_nonneg [Fintype A] [Fintype E] (P : PMF (A × E)) :
    0 ≤ condJointEntropy P := by
  rw [condJointEntropy_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_nonneg fun e _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_nonneg fun a _ ↦ ?_
  have hle : (P (a, e)).toReal / (P.map Prod.snd e).toReal ≤ 1 :=
    div_le_one_of_le₀ (toReal_le_toReal_map_snd' P a e) ENNReal.toReal_nonneg
  have hlog := Real.log_nonpos (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hle
  nlinarith [ENNReal.toReal_nonneg (a := P (a, e))]

/-- Conditioning the output `Y` on the input `X` in `(channelJointPMF P W).map Prod.swap`
recovers `condChannelEntropy P W`. -/
@[simp, grind =] theorem condJointEntropy_channelJointPMF_swap [Fintype X] [Fintype Y]
    (P : PMF X) (W : DiscreteChannel X Y) :
    condJointEntropy ((channelJointPMF P W).map Prod.swap) = condChannelEntropy P W := by
  rw [condJointEntropy_def, condChannelEntropy_def]; congr 1
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  have hswap : ((channelJointPMF P W).map Prod.swap (y, x)).toReal =
      (P x).toReal * (W x y).toReal := by
    have hmap : (channelJointPMF P W).map Prod.swap (y, x) = channelJointPMF P W (x, y) := by
      classical
      rw [PMF.map_apply, tsum_eq_single (x, y)]
      · simp
      · intro z hz
        have hne : (y, x) ≠ z.swap := fun h ↦ hz (Prod.ext (congrArg Prod.snd h).symm
          (congrArg Prod.fst h).symm)
        simp [hne]
    rw [hmap, channelJointPMF_apply, ENNReal.toReal_mul]
  have hmarg : ((channelJointPMF P W).map Prod.swap).map Prod.snd = P := by
    rw [PMF.map_comp, show Prod.snd ∘ (Prod.swap : X × Y → Y × X) = Prod.fst from rfl,
      map_fst_channelJointPMF]
  rw [hswap, hmarg]
  by_cases hpx : (P x).toReal = 0 <;> [simp [hpx]; rw [mul_div_cancel_left₀ (W x y).toReal hpx]]

/-- Backward conditional entropy identity for `channelJointPMF P W`:
$H(X \mid Y) = H(P) + H(W \mid P) - H(PW)$. -/
theorem condJointEntropy_channelJointPMF [Fintype X] [Fintype Y]
    (P : PMF X) (W : DiscreteChannel X Y) :
    condJointEntropy (channelJointPMF P W) =
      pmfShannonEntropyReal P + condChannelEntropy P W -
        pmfShannonEntropyReal (channelOutputPMF P W) := by
  rw [condJointEntropy_eq_sub, pmfShannonEntropyReal_channelJointPMF_eq_add,
    map_snd_channelJointPMF]

private lemma rpow_one_add_mul_rpow_neg_eq_exp {p q s : ℝ} (hp : 0 < p) (hq : 0 < q) :
    p ^ (1 + s) * q ^ (-s) = p * Real.exp (s * Real.log (p / q)) := by
  rw [Real.rpow_add hp, Real.rpow_one, mul_assoc]; congr 1
  rw [Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hq, ← Real.exp_add,
    Real.log_div hp.ne' hq.ne']
  congr 1; ring

private lemma sum_toReal_rpow_eq_sum_exp [Fintype X] {P : PMF X} {q : X → ℝ}
    (hq : ∀ x, (P x).toReal ≠ 0 → 0 < q x) {s : ℝ} (hs : -1 < s) :
    (∑ x : X, (P x).toReal ^ (1 + s) * q x ^ (-s)) =
      ∑ x : X, (P x).toReal * Real.exp (s * Real.log ((P x).toReal / q x)) := by
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hpx : (P x).toReal = 0
  · simp [hpx, Real.zero_rpow (by linarith : 1 + s ≠ 0)]
  · exact rpow_one_add_mul_rpow_neg_eq_exp
      (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hpx)) (hq x hpx)

private lemma sum_toReal_rpow_pos [Fintype X] {P : PMF X} {q : X → ℝ}
    (hq : ∀ x, (P x).toReal ≠ 0 → 0 < q x) {s : ℝ} (hs : -1 < s) :
    0 < ∑ x : X, (P x).toReal ^ (1 + s) * q x ^ (-s) := by
  rw [sum_toReal_rpow_eq_sum_exp hq hs]
  obtain ⟨x₀, hx₀⟩ := P.support_nonempty
  have hpx₀ : 0 < (P x₀).toReal := ENNReal.toReal_pos ((P.mem_support_iff x₀).mp hx₀)
    (P.apply_ne_top x₀)
  refine lt_of_lt_of_le
    (mul_pos hpx₀ (Real.exp_pos (s * Real.log ((P x₀).toReal / q x₀)))) ?_
  exact Finset.single_le_sum
    (f := fun x : X ↦ (P x).toReal * Real.exp (s * Real.log ((P x).toReal / q x)))
    (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) (Finset.mem_univ x₀)

private lemma tendsto_one_div_log_sum_rpow_nhdsGT_zero [Fintype X] {P : PMF X} {q : X → ℝ}
    (hq : ∀ x, (P x).toReal ≠ 0 → 0 < q x) :
    Filter.Tendsto
      (fun s : ℝ ↦ (1 / s) * Real.log (∑ x : X, (P x).toReal ^ (1 + s) * q x ^ (-s)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑ x : X, (P x).toReal * Real.log ((P x).toReal / q x))) := by
  let Z : ℝ → ℝ := fun s ↦ ∑ x : X, (P x).toReal * Real.exp (s * Real.log ((P x).toReal / q x))
  let L : ℝ := ∑ x : X, (P x).toReal * Real.log ((P x).toReal / q x)
  have hZ0 : Z 0 = 1 := by
    dsimp [Z]; simp only [zero_mul, Real.exp_zero, mul_one, PMF.sum_toReal_eq_one]
  have hderiv_Z : HasDerivAt Z L 0 := by
    dsimp [Z, L]
    refine HasDerivAt.fun_sum fun x _ ↦ ?_
    have h1 : HasDerivAt (fun s : ℝ ↦ s * Real.log ((P x).toReal / q x))
        (Real.log ((P x).toReal / q x)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (Real.log ((P x).toReal / q x))
    simpa [mul_comm (Real.exp _)] using (h1.exp).const_mul (P x).toReal
  have hderiv_log : HasDerivAt (fun s : ℝ ↦ Real.log (Z s)) L 0 := by
    have h := hderiv_Z.log (by rw [hZ0]; exact one_ne_zero); rwa [hZ0, div_one] at h
  have hslope : Filter.Tendsto (fun s : ℝ ↦ s⁻¹ * Real.log (Z s))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
    simpa [hZ0] using hderiv_log.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs_pos : 0 < s := Set.mem_Ioi.mp hs
  rw [one_div, sum_toReal_rpow_eq_sum_exp hq (by linarith)]

/-- Exponential reconstruction $\exp(s \, D_{1+s}(P \Vert Q)) = \sum_a P(a)^{1+s} Q(a)^{-s}$
for $s > 0$. -/
theorem exp_mul_renyiDivOrder [Fintype A] {s : ℝ} (hs : 0 < s) {P Q : PMF A}
    (hPQ : ∀ a, (P a).toReal ≠ 0 → (Q a).toReal ≠ 0) :
    Real.exp (s * renyiDivOrder s P Q) =
      ∑ a : A, (P a).toReal ^ (1 + s) * (Q a).toReal ^ (-s) := by
  have hQ_pos : ∀ a, (P a).toReal ≠ 0 → 0 < (Q a).toReal := fun a hpa ↦
    lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm (hPQ a hpa))
  rw [renyiDivOrder_def, ← mul_assoc, mul_one_div_cancel hs.ne', one_mul,
    Real.exp_log (sum_toReal_rpow_pos hQ_pos (by linarith))]

/-- KL lower bound $D(P \Vert Q) \le D_{1+s}(P \Vert Q)$ for $s > 0$. -/
theorem discreteKLDiv_le_renyiDivOrder [Fintype A] {s : ℝ} (hs : 0 < s) {P Q : PMF A}
    (hPQ : ∀ a, (P a).toReal ≠ 0 → (Q a).toReal ≠ 0) :
    discreteKLDiv (fun a ↦ (P a).toReal) (fun a ↦ (Q a).toReal) ≤ renyiDivOrder s P Q := by
  have hQ_pos : ∀ a, (P a).toReal ≠ 0 → 0 < (Q a).toReal := fun a hpa ↦
    lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm (hPQ a hpa))
  let M : ℝ := discreteKLDiv (fun a ↦ (P a).toReal) (fun a ↦ (Q a).toReal)
  let Z : ℝ := ∑ a : A, (P a).toReal ^ (1 + s) * (Q a).toReal ^ (-s)
  have hpoint : ∀ a : A,
      (P a).toReal + s * ((P a).toReal * Real.log ((P a).toReal / (Q a).toReal) -
          (P a).toReal * M) ≤
        ((P a).toReal * Real.exp (s * Real.log ((P a).toReal / (Q a).toReal))) *
          Real.exp (-s * M) :=
    fun a ↦ by
      have hexp := Real.add_one_le_exp (s * (Real.log ((P a).toReal / (Q a).toReal) - M))
      have hmul := mul_le_mul_of_nonneg_left hexp (ENNReal.toReal_nonneg (a := P a))
      have hrhs : (P a).toReal * Real.exp (s * (Real.log ((P a).toReal / (Q a).toReal) - M)) =
          ((P a).toReal * Real.exp (s * Real.log ((P a).toReal / (Q a).toReal))) *
            Real.exp (-s * M) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      linarith
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ hpoint a
  have hlhs : (∑ a : A,
      ((P a).toReal + s * ((P a).toReal * Real.log ((P a).toReal / (Q a).toReal) -
        (P a).toReal * M))) = 1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul,
      PMF.sum_toReal_eq_one P, one_mul, ← discreteKLDiv_eq_sum]; dsimp [M]; ring
  have hrhs : (∑ a : A,
      ((P a).toReal * Real.exp (s * Real.log ((P a).toReal / (Q a).toReal))) *
        Real.exp (-s * M)) = Z * Real.exp (-s * M) := by
    rw [← Finset.sum_mul]; congr 1
    exact (sum_toReal_rpow_eq_sum_exp hQ_pos (by linarith)).symm
  rw [hlhs, hrhs] at hsum
  have hexp_le : Real.exp (s * M) ≤ Z := by
    have hmul := mul_le_mul_of_nonneg_right hsum (Real.exp_pos (s * M)).le
    rwa [one_mul, mul_assoc, ← Real.exp_add, show -s * M + s * M = 0 by ring, Real.exp_zero,
      mul_one] at hmul
  have hlog : s * M ≤ Real.log Z := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos (s * M)) hexp_le
  rw [renyiDivOrder_def, one_div]; exact (le_inv_mul_iff₀ hs).mpr hlog

/-- Order monotonicity $D_{1+s_1}(P \Vert Q) \le D_{1+s_2}(P \Vert Q)$ for $0 < s_1 \le s_2$. -/
theorem renyiDivOrder_mono [Fintype A] {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₁₂ : s₁ ≤ s₂)
    {P Q : PMF A} (hPQ : ∀ a, (P a).toReal ≠ 0 → (Q a).toReal ≠ 0) :
    renyiDivOrder s₁ P Q ≤ renyiDivOrder s₂ P Q := by
  have hs₂ : 0 < s₂ := hs₁.trans_le hs₁₂
  have hQ_pos : ∀ a, (P a).toReal ≠ 0 → 0 < (Q a).toReal := fun a hpa ↦
    lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm (hPQ a hpa))
  let p : ℝ := s₂ / s₁
  have hp : 1 ≤ p := (one_le_div hs₁).mpr hs₁₂
  let u : A → ℝ := fun a ↦ Real.exp (s₁ * Real.log ((P a).toReal / (Q a).toReal))
  have hjensen := (convexOn_rpow hp).map_sum_le
    (t := Finset.univ) (w := fun a : A ↦ (P a).toReal) (p := u)
    (fun _ _ ↦ ENNReal.toReal_nonneg) (PMF.sum_toReal_eq_one P) (fun _ _ ↦ (Real.exp_pos _).le)
  have hZ₁ : (∑ a : A, (P a).toReal • u a) =
      ∑ a : A, (P a).toReal ^ (1 + s₁) * (Q a).toReal ^ (-s₁) := by
    simp only [smul_eq_mul, u]; exact (sum_toReal_rpow_eq_sum_exp hQ_pos (by linarith)).symm
  have hZ₂ : (∑ a : A, (P a).toReal • (u a ^ p)) =
      ∑ a : A, (P a).toReal ^ (1 + s₂) * (Q a).toReal ^ (-s₂) := by
    rw [sum_toReal_rpow_eq_sum_exp hQ_pos (by linarith)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [smul_eq_mul, u, p]; rw [← Real.exp_mul]; congr 2; field_simp [hs₁.ne']
  rw [hZ₁, hZ₂] at hjensen
  have hZ₁_pos : 0 < ∑ a : A, (P a).toReal ^ (1 + s₁) * (Q a).toReal ^ (-s₁) :=
    sum_toReal_rpow_pos hQ_pos (by linarith)
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hZ₁_pos p) hjensen
  rw [Real.log_rpow hZ₁_pos p] at hlog; dsimp [p] at hlog
  rw [renyiDivOrder_def, renyiDivOrder_def]
  refine (le_of_eq (by field_simp [hs₁.ne', hs₂.ne'])).trans
    (mul_le_mul_of_nonneg_left hlog (one_div_nonneg.mpr hs₂.le))

/-- Right-hand limit $\lim_{s \to 0^+} D_{1+s}(P \Vert Q) = D(P \Vert Q)$. -/
theorem tendsto_renyiDivOrder_nhdsGT_zero [Fintype A] {P Q : PMF A}
    (hPQ : ∀ a, (P a).toReal ≠ 0 → (Q a).toReal ≠ 0) :
    Filter.Tendsto (fun s ↦ renyiDivOrder s P Q) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (discreteKLDiv (fun a ↦ (P a).toReal) (fun a ↦ (Q a).toReal))) := by
  rw [discreteKLDiv_eq_sum]
  simp_rw [renyiDivOrder_def]
  exact tendsto_one_div_log_sum_rpow_nhdsGT_zero fun a hpa ↦
    lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm (hPQ a hpa))

private lemma condRenyiEntropy_inner_sum_eq [Fintype A] [Fintype E] {s : ℝ} (hs : -1 < s)
    (P : PMF (A × E)) :
    (∑ e : E, (P.map Prod.snd e).toReal *
        ∑ a : A, ((P (a, e)).toReal / (P.map Prod.snd e).toReal) ^ (1 + s)) =
      ∑ p : A × E, (P p).toReal ^ (1 + s) * (P.map Prod.snd p.2).toReal ^ (-s) := by
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h1s_pos : 0 < 1 + s := by linarith
  by_cases he : (P.map Prod.snd e).toReal = 0
  · have ha : (P (a, e)).toReal = 0 :=
      le_antisymm ((toReal_le_toReal_map_snd' P a e).trans_eq he) ENNReal.toReal_nonneg
    simp [ha, Real.zero_rpow h1s_pos.ne']
  · have he_pos : 0 < (P.map Prod.snd e).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm he)
    rw [Real.div_rpow ENNReal.toReal_nonneg he_pos.le, div_eq_mul_inv,
      ← Real.rpow_neg he_pos.le, mul_left_comm (P.map Prod.snd e).toReal]; congr 1
    nth_rw 1 [← Real.rpow_one (P.map Prod.snd e).toReal]
    rw [← Real.rpow_add he_pos]; congr 1; ring

/-- Joint-sum representation of conditional Rényi entropy for $s > 0$. -/
theorem condRenyiEntropy_eq_neg_div_log_sum [Fintype A] [Fintype E] {s : ℝ} (hs : 0 < s)
    (P : PMF (A × E)) :
    condRenyiEntropy s P =
      -(1 / s) * Real.log
        (∑ p : A × E, (P p).toReal ^ (1 + s) * (P.map Prod.snd p.2).toReal ^ (-s)) := by
  rw [condRenyiEntropy_def, condRenyiEntropy_inner_sum_eq (by linarith)]

/-- Exponential reconstruction of the conditional Rényi moment sum for $s > 0$. -/
theorem exp_neg_mul_condRenyiEntropy [Fintype A] [Fintype E] {s : ℝ} (hs : 0 < s)
    (P : PMF (A × E)) :
    Real.exp (-s * condRenyiEntropy s P) =
      ∑ e : E, (P.map Prod.snd e).toReal *
        ∑ a : A, ((P (a, e)).toReal / (P.map Prod.snd e).toReal) ^ (1 + s) := by
  have hmarg_pos : ∀ p : A × E, (P p).toReal ≠ 0 → 0 < (P.map Prod.snd p.2).toReal :=
    fun ⟨a, e⟩ hp ↦
      (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp)).trans_le (toReal_le_toReal_map_snd' P a e)
  have hS_pos : 0 < ∑ e : E, (P.map Prod.snd e).toReal *
      ∑ a : A, ((P (a, e)).toReal / (P.map Prod.snd e).toReal) ^ (1 + s) := by
    rw [condRenyiEntropy_inner_sum_eq (by linarith)]
    exact sum_toReal_rpow_pos hmarg_pos (by linarith)
  rw [condRenyiEntropy_def, ← mul_assoc, neg_mul_neg, mul_one_div_cancel hs.ne', one_mul,
    Real.exp_log hS_pos]

/-- Right-hand limit $\lim_{s \to 0^+} H_{1+s}(A \mid E) = H(A \mid E)$. -/
theorem tendsto_condRenyiEntropy_nhdsGT_zero [Fintype A] [Fintype E] (P : PMF (A × E)) :
    Filter.Tendsto (fun s ↦ condRenyiEntropy s P) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (condJointEntropy P)) := by
  have hmarg_pos : ∀ p : A × E, (P p).toReal ≠ 0 → 0 < (P.map Prod.snd p.2).toReal :=
    fun ⟨a, e⟩ hp ↦
      (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp)).trans_le (toReal_le_toReal_map_snd' P a e)
  have hlim := (tendsto_one_div_log_sum_rpow_nhdsGT_zero hmarg_pos).neg
  rw [show -(∑ p : A × E, (P p).toReal * Real.log ((P p).toReal / (P.map Prod.snd p.2).toReal)) =
      condJointEntropy P by rw [condJointEntropy_def, Fintype.sum_prod_type_right]] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [condRenyiEntropy_eq_neg_div_log_sum (Set.mem_Ioi.mp hs), neg_mul]

/-- Natural-base channel mutual information equals $H(PW) - H(W \mid P)$. -/
theorem channelMutualInfoNat_eq_sub [Fintype X] [Fintype Y]
    (P : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfoNat P W =
      pmfShannonEntropyReal (channelOutputPMF P W) - condChannelEntropy P W := by
  rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal,
    condChannelEntropy_eq_sum_pmfShannonEntropyReal]

/-- Entropy-sum expansion $I(X \wedge Y) = H(X) + H(Y) - H(X, Y)$. -/
theorem jointMutualInfoNat_eq_sub_pmfShannonEntropyReal [Fintype X] [Fintype Y]
    (P : PMF (X × Y)) :
    jointMutualInfoNat P =
      pmfShannonEntropyReal (P.map Prod.fst) + pmfShannonEntropyReal (P.map Prod.snd) -
        pmfShannonEntropyReal P := by
  rw [jointMutualInfoNat_def, jointMutualInfoReal_def]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp [hlog2]

/-- Entropy-reduction identity $I(X \wedge Y) = H(X) - H(X \mid Y)$. -/
theorem jointMutualInfoNat_eq_sub_condJointEntropy [Fintype X] [Fintype Y] (P : PMF (X × Y)) :
    jointMutualInfoNat P = pmfShannonEntropyReal (P.map Prod.fst) - condJointEntropy P := by
  rw [jointMutualInfoNat_eq_sub_pmfShannonEntropyReal, condJointEntropy_eq_sub]; ring

/-- KL-divergence representation $I(X \wedge Y) = D(P_{XY} \Vert P_X \times P_Y)$. -/
theorem jointMutualInfoNat_eq_discreteKLDiv [Fintype X] [Fintype Y] (P : PMF (X × Y)) :
    jointMutualInfoNat P =
      discreteKLDiv (fun z ↦ (P z).toReal)
        (fun z ↦ (((P.map Prod.fst).prod (P.map Prod.snd)) z).toReal) := by
  rw [jointMutualInfoNat_eq_sub_condJointEntropy, discreteKLDiv_eq_sum,
    condJointEntropy_def, pmfShannonEntropyReal_def, Fintype.sum_prod_type_right]
  simp_rw [Real.negMulLog_def]
  have hterm : ∀ (y : Y) (x : X),
      (P (x, y)).toReal *
          Real.log ((P (x, y)).toReal / (((P.map Prod.fst).prod (P.map Prod.snd)) (x, y)).toReal) =
        (P (x, y)).toReal * Real.log ((P (x, y)).toReal / (P.map Prod.snd y).toReal) -
          (P (x, y)).toReal * Real.log (P.map Prod.fst x).toReal := fun y x ↦ by
    rw [PMF.prod_apply, ENNReal.toReal_mul]
    by_cases hxy : (P (x, y)).toReal = 0
    · simp [hxy]
    · have hxy_pos : 0 < (P (x, y)).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hxy)
      have hx_pos := hxy_pos.trans_le (toReal_le_toReal_map_fst' P x y)
      have hy_pos := hxy_pos.trans_le (toReal_le_toReal_map_snd' P x y)
      rw [Real.log_div hxy (mul_ne_zero hx_pos.ne' hy_pos.ne'),
        Real.log_mul hx_pos.ne' hy_pos.ne', Real.log_div hxy hy_pos.ne']; ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hfst : (∑ y : Y, ∑ x : X, (P (x, y)).toReal * Real.log (P.map Prod.fst x).toReal) =
      ∑ x : X, (P.map Prod.fst x).toReal * Real.log (P.map Prod.fst x).toReal := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_mul, PMF.map_fst_apply_fintype,
      ENNReal.toReal_sum fun y _ ↦ P.apply_ne_top (x, y)]
  rw [hfst]; simp_rw [neg_mul, Finset.sum_neg_distrib]; ring

/-- Channel mutual information $I(P; W)$ coincides with joint mutual information
$I(X \wedge Y)$ of `channelJointPMF P W`. -/
theorem channelMutualInfoNat_eq_jointMutualInfoNat [Fintype X] [Fintype Y]
    (P : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfoNat P W = jointMutualInfoNat (channelJointPMF P W) := by
  rw [channelMutualInfoNat_eq_log_two_mul_channelMutualInfo, jointMutualInfoNat_def,
    jointMutualInfoReal_channelJointPMF]

/-- Joint mutual information $I(X \wedge Y)$ is nonnegative. -/
theorem jointMutualInfoNat_nonneg [Fintype X] [Fintype Y] (P : PMF (X × Y)) :
    0 ≤ jointMutualInfoNat P := by
  rw [jointMutualInfoNat_def]
  exact mul_nonneg (Real.log_pos (by norm_num)).le (jointMutualInfoReal_nonneg P)

/-- Every input distribution `P : PMF X` achieves at most `channelCapacityNat W`. -/
theorem channelMutualInfoNat_le_channelCapacityNat [Fintype X] [Fintype Y]
    (P : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfoNat P W ≤ channelCapacityNat W := by
  rw [channelMutualInfoNat_eq_log_two_mul_channelMutualInfo, channelCapacityNat_def]
  exact mul_le_mul_of_nonneg_left (channelMutualInfo_le_infoCapacity P W)
    (Real.log_pos (by norm_num)).le

/-- Natural-base channel capacity on a nonempty finite input alphabet `X` is nonnegative. -/
theorem channelCapacityNat_nonneg [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    0 ≤ channelCapacityNat W := by
  rw [channelCapacityNat_def]
  exact mul_nonneg (Real.log_pos (by norm_num)).le (infoCapacity_nonneg W)

/-- `channelCapacityNat W` is the supremum (and attained maximum) of `channelMutualInfoNat P W`.
-/
theorem isGreatest_range_channelMutualInfoNat [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    IsGreatest (Set.range fun P : PMF X ↦ channelMutualInfoNat P W) (channelCapacityNat W) := by
  obtain ⟨⟨P₀, hP₀⟩, _⟩ := isGreatest_range_channelMutualInfo W
  refine ⟨⟨P₀, ?_⟩, ?_⟩
  · dsimp only at hP₀ ⊢
    rw [channelMutualInfoNat_eq_log_two_mul_channelMutualInfo, hP₀, ← channelCapacityNat_def]
  · rintro _ ⟨P, rfl⟩
    exact channelMutualInfoNat_le_channelCapacityNat P W

/-- Post-processing data processing inequality for natural-base channel mutual information:
`channelMutualInfoNat P (compChannel W V) ≤ channelMutualInfoNat P V`. -/
theorem channelMutualInfoNat_compChannel_le [Fintype X] [Fintype Y] {E : Type*} [Fintype E]
    (P : PMF X) (V : DiscreteChannel X Y) (W : DiscreteChannel Y E) :
    channelMutualInfoNat P (compChannel W V) ≤ channelMutualInfoNat P V := by
  rw [channelMutualInfoNat_eq_log_two_mul_channelMutualInfo,
    channelMutualInfoNat_eq_log_two_mul_channelMutualInfo]
  exact mul_le_mul_of_nonneg_left (channelMutualInfo_compChannel_le_left P V W)
    (Real.log_pos (by norm_num)).le

/-- Degraded channel capacity monotonicity:
`channelCapacityNat (compChannel W V) ≤ channelCapacityNat V`. -/
theorem channelCapacityNat_compChannel_le [Fintype X] [Nonempty X] [Fintype Y] {E : Type*}
    [Fintype E] (V : DiscreteChannel X Y) (W : DiscreteChannel Y E) :
    channelCapacityNat (compChannel W V) ≤ channelCapacityNat V := by
  obtain ⟨P, hP⟩ := (isGreatest_range_channelMutualInfoNat (compChannel W V)).1
  rw [← hP]
  exact (channelMutualInfoNat_compChannel_le P V W).trans
    (channelMutualInfoNat_le_channelCapacityNat P V)

end EntropyRenyiAndCapacityTheory

end PaperLib.InformationTheory

end
