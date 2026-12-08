/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Cryptography.SecretKeyAgreement.Basic
public import PaperLib.InformationTheory.Entropy.InformationReconciliation
public import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Markov Sources and the Binary Symmetric Cascade

A *Markov source* `markovSource Q K` is the joint law of `(X, Y, Z)` obtained by drawing
`(X, Y) ~ Q` and then passing `Y` through a channel `K` to produce `Z`; it always forms a Markov
chain $X \to Y \to Z$. As a concrete benchmark for secret-key agreement from correlated
randomness, we study the *binary symmetric cascade*: `X` is a uniform bit,
`Y = BSC(1/8)(X)` is Bob's observation, and `Z = BSC(1/4)(Y)` is Eve's degraded observation.
Composing the two binary symmetric channels gives `BSC(5/16)` from `X` to `Z`, and

$$I_2(X; Y) - I_2(X; Z) = I_2(X; Y \mid Z) = h(5/16) - h(1/8) > 0,$$

so the one-way secret-key rate `I₂(X; Y) - I₂(X; Z)` of this source is strictly positive.

## Main definitions

* `markovSource Q K`: the joint law of `(X, Y, Z)` with `(X, Y) ~ Q` and `Z ~ K Y`.
* `bscCascadeSource`: the binary symmetric cascade source on `Bool × Bool × Bool`.

## Main results

* `map_markovSource_fst_snd_fst`, `isMarkovTriple_markovSource`: marginal and Markov property.
* `map_markovSource_channelJointPMF`: the `(X, Z)` marginal of a channel cascade.
* `binarySymmetricChannel_bind`: composition of binary symmetric channels.
* `mutualInfo2_bscCascadeSource_fst_snd_fst`, `mutualInfo2_bscCascadeSource_fst_snd_snd`:
  $I_2(X; Y) = 1 - h(1/8)$ and $I_2(X; Z) = 1 - h(5/16)$.
* `condMutualInfo2_bscCascadeSource_pos`: $0 < I_2(X; Y \mid Z)$.

## References

* U. M. Maurer, *Secret key agreement by public discussion from common information*, IEEE
  Trans. Inf. Theory **39** (1993), no. 3, 733–742, `doi:10.1109/18.256484`.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal
open _root_.InformationTheory

namespace PaperLib.InformationTheory.Cryptography.SecretKeyAgreement

open MutualInfoChain

/-! ### 1. Markov sources -/

section MarkovSource

variable {X Y Z : Type*}

/-- The **Markov source** with pair law `Q` on `X × Y` and channel `K : Y → PMF Z`: draw
`(X, Y) ~ Q`, then `Z ~ K Y`, and return `(X, Y, Z)`. -/
def markovSource (Q : PMF (X × Y)) (K : Y → PMF Z) : PMF (X × Y × Z) :=
  Q.bind fun xy ↦ (K xy.2).map fun z ↦ (xy.1, xy.2, z)

/-- Definitional unfolding of `markovSource`. -/
lemma markovSource_def (Q : PMF (X × Y)) (K : Y → PMF Z) :
    markovSource Q K = Q.bind fun xy ↦ (K xy.2).map fun z ↦ (xy.1, xy.2, z) := by rfl

/-- Pointwise evaluation: `markovSource Q K (x, y, z) = Q (x, y) * K y z`. -/
theorem markovSource_apply (Q : PMF (X × Y)) (K : Y → PMF Z) (x : X) (y : Y) (z : Z) :
    markovSource Q K (x, y, z) = Q (x, y) * K y z := by
  classical
  rw [markovSource_def, PMF.bind_apply, tsum_eq_single (x, y)]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single z]
    · simp
    · intro z' hz'
      simp [Ne.symm hz']
  · intro xy hxy
    rw [PMF.map_apply]
    have : ∀ z', (x, y, z) ≠ (xy.1, xy.2, z') := by
      intro z' h
      apply hxy
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1.symm h.2.1.symm
    simp [this]

/-- The `(X, Y)` marginal of `markovSource Q K` is `Q`. -/
@[simp]
theorem map_markovSource_fst_snd_fst (Q : PMF (X × Y)) (K : Y → PMF Z) :
    (markovSource Q K).map (fun t ↦ (t.1, t.2.1)) = Q := by
  rw [markovSource_def, PMF.map_bind]
  refine (congrArg _ (funext fun xy ↦ ?_)).trans (PMF.bind_pure Q)
  rw [PMF.map_comp]
  exact PMF.map_const (K xy.2) xy

/-- The `X` marginal of `markovSource Q K` is the first marginal of `Q`. -/
@[simp]
theorem map_markovSource_fst (Q : PMF (X × Y)) (K : Y → PMF Z) :
    (markovSource Q K).map Prod.fst = Q.map Prod.fst := by
  conv_rhs => rw [← map_markovSource_fst_snd_fst Q K, PMF.map_comp]
  rfl

/-- The `Y` marginal of `markovSource Q K` is the second marginal of `Q`. -/
@[simp]
theorem map_markovSource_snd_fst (Q : PMF (X × Y)) (K : Y → PMF Z) :
    (markovSource Q K).map (fun t ↦ t.2.1) = Q.map Prod.snd := by
  conv_rhs => rw [← map_markovSource_fst_snd_fst Q K, PMF.map_comp]
  rfl

/-- The `(Z, Y)` marginal of `markovSource Q K` is `(z, y) ↦ K y z * Q_Y y`. -/
theorem map_markovSource_snd_snd_snd_fst_apply [Finite X] [Finite Y] [Finite Z]
    (Q : PMF (X × Y)) (K : Y → PMF Z) (z : Z) (y : Y) :
    (markovSource Q K).map (fun t ↦ (t.2.2, t.2.1)) (z, y) = (Q.map Prod.snd) y * K y z := by
  classical
  have := Fintype.ofFinite X; have := Fintype.ofFinite Y; have := Fintype.ofFinite Z
  rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype, Finset.sum_mul]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
  · rw [Finset.sum_eq_single z]
    · simp [markovSource_apply]
    · intro z' _ hz'
      simp [Ne.symm hz']
    · simp
  · intro y' _ hy'
    refine Finset.sum_eq_zero fun z' _ ↦ ?_
    simp [Ne.symm hy']
  · simp

/-- **Markov property** of `markovSource Q K`: $X \to Y \to Z$. -/
theorem isMarkovTriple_markovSource [Finite X] [Finite Y] [Finite Z]
    (Q : PMF (X × Y)) (K : Y → PMF Z) :
    IsMarkovTriple (markovSource Q K) Prod.fst (fun t ↦ t.2.1) (fun t ↦ t.2.2) := by
  intro x y z
  have hid : (markovSource Q K).map (fun t ↦ (t.1, t.2.1, t.2.2)) = markovSource Q K :=
    PMF.map_id _
  beta_reduce
  rw [map_markovSource_fst_snd_fst, map_markovSource_snd_fst,
    map_markovSource_snd_snd_snd_fst_apply, hid, markovSource_apply]
  ring

/-- The `(X, Z)` marginal of a channel cascade: if `(X, Y) ~ p ⋉ W` and `Z ~ K Y`, then
`(X, Z) ~ p ⋉ (W ≫ K)`. -/
theorem map_markovSource_channelJointPMF (p : PMF X) (W : DiscreteChannel X Y)
    (K : Y → PMF Z) :
    (markovSource (channelJointPMF p W) K).map (fun t ↦ (t.1, t.2.2)) =
      channelJointPMF p fun x ↦ (W x).bind K := by
  rw [markovSource_def, channelJointPMF_def, channelJointPMF_def, PMF.map_bind,
    PMF.bind_bind]
  congr 1
  funext x
  rw [PMF.bind_map, PMF.map_bind]
  simp_rw [Function.comp_def, PMF.map_comp]
  rfl

end MarkovSource

/-! ### 2. Binary symmetric channels -/

section BinarySymmetric

/-- **Composition of binary symmetric channels**: `BSC(a)` followed by `BSC(b)` is
`BSC(a (1 - b) + (1 - a) b)`. -/
theorem binarySymmetricChannel_bind {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) (hc0 : 0 ≤ a * (1 - b) + (1 - a) * b)
    (hc1 : a * (1 - b) + (1 - a) * b ≤ 1) (x : Bool) :
    (binarySymmetricChannel a ha0 ha1 x).bind (binarySymmetricChannel b hb0 hb1) =
      binarySymmetricChannel (a * (1 - b) + (1 - a) * b) hc0 hc1 x := by
  have ha' : 0 ≤ 1 - a := by linarith
  have hb' : 0 ≤ 1 - b := by linarith
  ext y
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  cases x <;> cases y <;>
    simp only [binarySymmetricChannel_apply, Bool.true_eq_false, Bool.false_eq_true,
      ite_true, ite_false, ← ENNReal.ofReal_mul, ha0, ha', ← ENNReal.ofReal_add,
      mul_nonneg, hb0, hb'] <;>
    congr 1 <;> ring

end BinarySymmetric

/-! ### 3. The binary symmetric cascade -/

section Cascade

/-- Bob's channel `BSC(1/8)`. -/
abbrev bscBob : DiscreteChannel Bool Bool :=
  binarySymmetricChannel (1 / 8) (by norm_num) (by norm_num)

/-- Eve's degrading channel `BSC(1/4)`. -/
abbrev bscEve : DiscreteChannel Bool Bool :=
  binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num)

/-- The **binary symmetric cascade source**: `X` uniform on `Bool`, `Y = BSC(1/8)(X)`, and
`Z = BSC(1/4)(Y)`. -/
def bscCascadeSource : PMF (Bool × Bool × Bool) :=
  markovSource (channelJointPMF (PMF.uniformFintype Bool) bscBob) bscEve

/-- Definitional unfolding of `bscCascadeSource`. -/
lemma bscCascadeSource_def :
    bscCascadeSource =
      markovSource (channelJointPMF (PMF.uniformFintype Bool) bscBob) bscEve := by rfl

/-- The `(X, Y)` marginal of the cascade is `uniform ⋉ BSC(1/8)`. -/
theorem map_bscCascadeSource_fst_snd_fst :
    bscCascadeSource.map (fun t ↦ (t.1, t.2.1)) =
      channelJointPMF (PMF.uniformFintype Bool) bscBob :=
  map_markovSource_fst_snd_fst _ _

/-- **Cascade identity**: the `(X, Z)` marginal of the cascade is `uniform ⋉ BSC(5/16)`. -/
theorem map_bscCascadeSource_fst_snd_snd :
    bscCascadeSource.map (fun t ↦ (t.1, t.2.2)) =
      channelJointPMF (PMF.uniformFintype Bool)
        (binarySymmetricChannel (5 / 16) (by norm_num) (by norm_num)) := by
  rw [bscCascadeSource_def, map_markovSource_channelJointPMF]
  congr 1
  funext x
  rw [binarySymmetricChannel_bind (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  congr 1
  norm_num

/-- The cascade forms a Markov chain $X \to Y \to Z$. -/
theorem isMarkovTriple_bscCascadeSource :
    IsMarkovTriple bscCascadeSource Prod.fst (fun t ↦ t.2.1) (fun t ↦ t.2.2) :=
  isMarkovTriple_markovSource _ _

private lemma mutualInfo2_uniform_bsc {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    mutualInfo2 (channelJointPMF (PMF.uniformFintype Bool) (binarySymmetricChannel ε h0 h1))
      Prod.fst Prod.snd = 1 - Real.qaryEntropyBase 2 ε := by
  have hid : (channelJointPMF (PMF.uniformFintype Bool) (binarySymmetricChannel ε h0 h1)).map
      (fun ω ↦ (ω.1, ω.2)) = channelJointPMF _ _ := PMF.map_id _
  rw [mutualInfo2_eq_sub_pmfCondEntropy2, map_fst_channelJointPMF, hid,
    ← channelCondEntropy2_def, channelCondEntropy2_eq_sub,
    channelMutualInfo_uniformFintype_binarySymmetricChannel]
  ring

/-- $I_2(X; Y) = 1 - h(1/8)$ for the binary symmetric cascade. -/
theorem mutualInfo2_bscCascadeSource_fst_snd_fst :
    mutualInfo2 bscCascadeSource Prod.fst (fun t ↦ t.2.1) =
      1 - Real.qaryEntropyBase 2 (1 / 8) := by
  rw [mutualInfo2_eq_sub_pmfCondEntropy2, ← mutualInfo2_uniform_bsc (by norm_num) (by norm_num),
    mutualInfo2_eq_sub_pmfCondEntropy2, ← map_bscCascadeSource_fst_snd_fst, PMF.map_comp,
    PMF.map_comp]
  rfl

/-- $I_2(X; Z) = 1 - h(5/16)$ for the binary symmetric cascade. -/
theorem mutualInfo2_bscCascadeSource_fst_snd_snd :
    mutualInfo2 bscCascadeSource Prod.fst (fun t ↦ t.2.2) =
      1 - Real.qaryEntropyBase 2 (5 / 16) := by
  rw [mutualInfo2_eq_sub_pmfCondEntropy2, ← mutualInfo2_uniform_bsc (by norm_num) (by norm_num),
    mutualInfo2_eq_sub_pmfCondEntropy2, ← map_bscCascadeSource_fst_snd_snd, PMF.map_comp,
    PMF.map_comp]
  rfl

/-- **Markov rate gap**: $I_2(X; Y) - I_2(X; Z) = I_2(X; Y \mid Z)$ for the cascade. -/
theorem mutualInfo2_sub_eq_condMutualInfo2_bscCascadeSource :
    mutualInfo2 bscCascadeSource Prod.fst (fun t ↦ t.2.1) -
        mutualInfo2 bscCascadeSource Prod.fst (fun t ↦ t.2.2) =
      condMutualInfo2 bscCascadeSource Prod.fst (fun t ↦ t.2.1) (fun t ↦ t.2.2) :=
  condMutualInfo2_eq_sub_of_markov isMarkovTriple_bscCascadeSource

/-- Closed form: $I_2(X; Y \mid Z) = h(5/16) - h(1/8)$ for the cascade. -/
theorem condMutualInfo2_bscCascadeSource :
    condMutualInfo2 bscCascadeSource Prod.fst (fun t ↦ t.2.1) (fun t ↦ t.2.2) =
      Real.qaryEntropyBase 2 (5 / 16) - Real.qaryEntropyBase 2 (1 / 8) := by
  rw [← mutualInfo2_sub_eq_condMutualInfo2_bscCascadeSource,
    mutualInfo2_bscCascadeSource_fst_snd_fst, mutualInfo2_bscCascadeSource_fst_snd_snd]
  ring

/-- **Positive secret-key rate of the binary symmetric cascade**: $0 < I_2(X; Y \mid Z)$,
equivalently $I_2(X; Z) < I_2(X; Y)$. -/
theorem condMutualInfo2_bscCascadeSource_pos :
    0 < condMutualInfo2 bscCascadeSource Prod.fst (fun t ↦ t.2.1) (fun t ↦ t.2.2) := by
  rw [condMutualInfo2_bscCascadeSource, sub_pos, Real.qaryEntropyBase_def,
    Real.qaryEntropyBase_def, Real.qaryEntropy_two]
  have hlog : 0 < Real.log ((2 : ℕ) : ℝ) := Real.log_pos (by norm_num)
  refine div_lt_div_of_pos_right ?_ hlog
  exact Real.binEntropy_strictMonoOn (by norm_num) (by norm_num) (by norm_num)

/-- The cascade has a strictly positive one-way rate gap: $I_2(X; Z) < I_2(X; Y)$. -/
theorem mutualInfo2_bscCascadeSource_lt :
    mutualInfo2 bscCascadeSource Prod.fst (fun t ↦ t.2.2) <
      mutualInfo2 bscCascadeSource Prod.fst (fun t ↦ t.2.1) := by
  linarith [mutualInfo2_sub_eq_condMutualInfo2_bscCascadeSource,
    condMutualInfo2_bscCascadeSource_pos]

end Cascade

end PaperLib.InformationTheory.Cryptography.SecretKeyAgreement
