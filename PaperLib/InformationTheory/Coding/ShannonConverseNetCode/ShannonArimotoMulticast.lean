/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.InformationTheory.Coding.PlotkinGriesmer
public import TauCeti.InformationTheory.Coding.Krawtchouk
public import PaperLib.InformationTheory.NetworkInformation.RandomLinearMulticast
public import Mathlib.Analysis.Calculus.Deriv.Basic

import PaperLib.InformationTheory.Coding.SingletonBound
import PaperLib.InformationTheory.NetworkInformation.LinearNetworkCoding
import TauCeti.InformationTheory.Coding.MacWilliams.Normalized
import TauCeti.Probability.ProbabilityMassFunction.Finite
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Logic.Equiv.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Shannon Random Coding, Arimoto Strong Converse, Linear-Code Bounds, and Linear Multicast

Four pillars of finite-alphabet information theory, algebraic coding, and linear network coding,
verified under standard Lean axioms:
1. Gallager random coding exponent for arbitrary finite DMCs (`dmcGallagerE0`,
   `gallagerRandomCodingExp`, `hasDerivAt_dmcGallagerE0_zero`,
   `exists_channelBlockCode_avgBlockError_le_dmcGallagerE0`,
   `shannonDMC_gallagerRandomCoding_exponent`).
2. Capacity-achieving KKT conditions and Arimoto's strong converse (1973)
   (`klDiv_le_capacityNats_of_mem_optimalInputPMFSet`, `one_sub_avgBlockError_le_arimoto`,
   `arimoto_dmc_strongConverse_exponent`, `tendsto_avgBlockError_one_of_gt_capacity`).
3. MacWilliams–Krawtchouk identity and Singleton/Plotkin/Griesmer bounds
   (`macWilliams_krawtchouk_identity`, `linearCode_singleton_plotkin_griesmer_bounds`).
4. Ahlswede–Cai–Li–Yeung linear multicast via Koetter–Médard sink transfer matrices
   (`sinkTransferMatrix`, `decodesAt_rlncLocalScheme_iff_exists_isUnit_det_sinkTransferMatrix`,
   `ahlswedeLiYeung_linearMulticast_maxFlow`), with witnesses on `BSC(1/4)`, the ternary
   tetracode, and the butterfly network over `ZMod 3`.
-/

public section
noncomputable section

namespace Optimization.ADMMMultilinearNetCode

open InformationTheory PaperLib.InformationTheory
open scoped BigOperators NNReal ENNReal Topology Matrix

/-! ### Private Elementary Helpers -/

private theorem continuous_finset_sum_aux {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuousOn_finset_sum_aux {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (T : Set α) (hf : ∀ i ∈ s, ContinuousOn (f i) T) :
    ContinuousOn (fun a ↦ ∑ i ∈ s, f i a) T := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem tendsto_finset_sum_aux {ι α : Type*} {l : Filter α}
    (s : Finset ι) (f : ι → α → ℝ) (b : ι → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (𝓝 (b i))) :
    Filter.Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem finset_prod_rpow_nonneg_aux {ι : Type*} (s : Finset ι)
    {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.one_rpow]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem sum_prod_eq_one_aux {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (P : α → ℝ) (hP : ∑ a : α, P a = 1) : ∑ c : ι → α, ∏ i : ι, P (c i) = 1 := by
  rw [(Fintype.prod_sum (fun (_ : ι) (a : α) ↦ P a)).symm]; exact Finset.prod_eq_one fun _ _ ↦ hP

private theorem sum_indicator_eq_sum_eval {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (g : β → α) (f : α → β → ℝ) :
    ∑ a : α, ∑ b : β, (if g b = a then f a b else 0) = ∑ b : β, f (g b) b := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_eq_single (g b) (fun _ _ ha ↦ by simp [Ne.symm ha])
    (fun h ↦ absurd (Finset.mem_univ _) h)]; simp

private theorem prod_marginal_expectation {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (P : α → ℝ) (hP : ∑ a : α, P a = 1) (f : α → ℝ) (j : ι) :
    ∑ c : ι → α, (∏ i : ι, P (c i)) * f (c j) = ∑ a : α, P a * f a := by
  have h1 : ∀ c : ι → α, (∏ i : ι, P (c i)) * f (c j) =
      ∏ i : ι, (if i = j then P (c i) * f (c i) else P (c i)) := fun c ↦ by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Finset.prod_congr rfl fun i hi ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hi)]
    simp only [↓reduceIte]; ring
  simp_rw [h1]
  rw [(Fintype.prod_sum (fun (i : ι) (a : α) ↦ if i = j then P a * f a else P a)).symm,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Finset.prod_eq_one fun i hi ↦ by
      simp only [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hi), hP],
    mul_one]; simp only [↓reduceIte]

/-! ### Section 1: Finite Discrete Memoryless Channels and Capacity in Nats -/
-- Self-contained DMC/block-code defs (ChannelCapacity.Defs fails on v4.36.0 via CoveringRate).
/-- A discrete memoryless channel with input alphabet `X` and output alphabet `Y`. -/
abbrev DiscreteMemorylessChannel (X Y : Type*) : Type _ := X → PMF Y

/-- Output marginal distribution induced by input `p : PMF X` through channel `W`. -/
abbrev dmcOutputPMF {X Y : Type*} (p : PMF X) (W : DiscreteMemorylessChannel X Y) : PMF Y :=
  p.bind W

/-- Real-valued output marginal probability `(dmcOutputPMF p W y).toReal`. -/
theorem toReal_dmcOutputPMF_apply {X Y : Type*} [Fintype X]
    (p : PMF X) (W : DiscreteMemorylessChannel X Y) (y : Y) :
    (dmcOutputPMF p W y).toReal = ∑ x : X, (p x).toReal * (W x y).toReal := by
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun x _ ↦ ENNReal.mul_ne_top (p.apply_ne_top x) ((W x).apply_ne_top y))]
  exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
section FiniteDMC
variable {X Y : Type*} [Fintype X] [Fintype Y]
/-- Mutual information $I(p, W)$ in nats for a finite discrete memoryless channel `W`. -/
def channelMutualInfoNats (p : PMF X) (W : DiscreteMemorylessChannel X Y) : ℝ :=
  pmfShannonEntropyReal (dmcOutputPMF p W) - ∑ x : X, (p x).toReal * pmfShannonEntropyReal (W x)

/-- Definitional unfolding of `channelMutualInfoNats`. -/
theorem channelMutualInfoNats_def (p : PMF X) (W : DiscreteMemorylessChannel X Y) :
    channelMutualInfoNats p W =
      pmfShannonEntropyReal (dmcOutputPMF p W) -
        ∑ x : X, (p x).toReal * pmfShannonEntropyReal (W x) := by rfl

/-- Sum-of-log-ratios formula for `channelMutualInfoNats`. -/
theorem channelMutualInfoNats_eq_sum (p : PMF X) (W : DiscreteMemorylessChannel X Y) :
    channelMutualInfoNats p W = ∑ x : X, ∑ y : Y,
      (p x).toReal * (W x y).toReal * Real.log ((W x y).toReal / (dmcOutputPMF p W y).toReal) := by
  rw [channelMutualInfoNats_def, pmfShannonEntropyReal_def]
  simp_rw [pmfShannonEntropyReal_def, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  trans ∑ y : Y, ∑ x : X, (p x).toReal * (W x y).toReal *
      Real.log ((W x y).toReal / (dmcOutputPMF p W y).toReal)
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Real.negMulLog, toReal_dmcOutputPMF_apply, neg_mul, Finset.sum_mul,
      ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hpx : (p x).toReal = 0; · simp [hpx]
    by_cases hwy : (W x y).toReal = 0; · simp [hwy]
    have hp_pos : 0 < (p x).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hpx)
    have hw_pos : 0 < (W x y).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hwy)
    have hq_pos : 0 < ∑ x' : X, (p x').toReal * (W x' y).toReal :=
      lt_of_lt_of_le (mul_pos hp_pos hw_pos) (Finset.single_le_sum
        (f := fun x' : X ↦ (p x').toReal * (W x' y).toReal)
        (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ x))
    rw [Real.log_div hw_pos.ne' hq_pos.ne', Real.negMulLog]; ring
  · exact Finset.sum_comm

/-- Upper bound `channelMutualInfoNats p W ≤ Real.log (Fintype.card Y)`. -/
theorem channelMutualInfoNats_le_log_card (p : PMF X) (W : DiscreteMemorylessChannel X Y) :
    channelMutualInfoNats p W ≤ Real.log (Fintype.card Y) := by
  rw [channelMutualInfoNats_def]
  have h1 := pmfShannonEntropyReal_le_log_card (dmcOutputPMF p W)
  have h2 : 0 ≤ ∑ x : X, (p x).toReal * pmfShannonEntropyReal (W x) :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (pmfShannonEntropyReal_nonneg _)
  linarith

/-- Shannon channel capacity in nats: $\sup_{p \in \mathcal{P}(X)} I(p, W)$. -/
def channelCapacityNats (W : DiscreteMemorylessChannel X Y) : ℝ :=
  sSup (Set.range fun p : PMF X ↦ channelMutualInfoNats p W)

/-- Definitional unfolding of `channelCapacityNats`. -/
theorem channelCapacityNats_def (W : DiscreteMemorylessChannel X Y) :
    channelCapacityNats W = sSup (Set.range fun p : PMF X ↦ channelMutualInfoNats p W) := by rfl

/-- Set of capacity-achieving input distributions for channel `W`. -/
def optimalInputPMFSet (W : DiscreteMemorylessChannel X Y) : Set (PMF X) :=
  {p : PMF X | channelMutualInfoNats p W = channelCapacityNats W}

/-- Membership characterization for `optimalInputPMFSet`. -/
@[simp] theorem mem_optimalInputPMFSet_iff {W : DiscreteMemorylessChannel X Y} {p : PMF X} :
    p ∈ optimalInputPMFSet W ↔ channelMutualInfoNats p W = channelCapacityNats W := by rfl

/-- Every input distribution satisfies `channelMutualInfoNats p W ≤ channelCapacityNats W`. -/
theorem channelMutualInfoNats_le_channelCapacityNats (p : PMF X)
    (W : DiscreteMemorylessChannel X Y) : channelMutualInfoNats p W ≤ channelCapacityNats W :=
  le_csSup ⟨Real.log (Fintype.card Y), by
    rintro _ ⟨q, rfl⟩; exact channelMutualInfoNats_le_log_card q W⟩ ⟨p, rfl⟩

/-- Every finite DMC with nonempty input alphabet attains its capacity on `optimalInputPMFSet W`. -/
theorem optimalInputPMFSet_nonempty [Nonempty X] (W : DiscreteMemorylessChannel X Y) :
    (optimalInputPMFSet W).Nonempty := by
  let S : Set (X → ℝ) := {v : X → ℝ | (∀ x, 0 ≤ v x) ∧ ∑ x : X, v x = 1}
  have hS_sub : S ⊆ Set.univ.pi fun _ : X ↦ Set.Icc (0 : ℝ) 1 := fun v hv x _ ↦
    ⟨hv.1 x, (Finset.single_le_sum (fun x' _ ↦ hv.1 x') (Finset.mem_univ x)).trans_eq hv.2⟩
  have hS_closed : IsClosed S :=
    ((Set.ofPred_forall (fun x (v : X → ℝ) ↦ 0 ≤ v x)).symm ▸
      isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_apply x)).inter
      (isClosed_eq (continuous_finset_sum_aux Finset.univ (fun x (v : X → ℝ) ↦ v x)
        fun x _ ↦ continuous_apply x) continuous_const)
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let F : (X → ℝ) → ℝ := fun v ↦
    (∑ y : Y, Real.negMulLog (∑ x : X, v x * (W x y).toReal)) -
      ∑ x : X, v x * pmfShannonEntropyReal (W x)
  have hF_cont : Continuous F :=
    (continuous_finset_sum_aux Finset.univ _ fun _ _ ↦ Real.continuous_negMulLog.comp
      (continuous_finset_sum_aux Finset.univ _ fun x _ ↦
        (continuous_apply x).mul continuous_const)).sub
      (continuous_finset_sum_aux Finset.univ _ fun x _ ↦ (continuous_apply x).mul continuous_const)
  obtain ⟨vStar, hvStar, hvMax⟩ :=
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hS_closed hS_sub).exists_isMaxOn
      ⟨fun x ↦ (PMF.pure x₀ x).toReal, fun _ ↦ ENNReal.toReal_nonneg, PMF.sum_toReal_eq_one _⟩
      hF_cont.continuousOn
  let pStar : PMF X := PMF.ofFintype (fun x ↦ ENNReal.ofReal (vStar x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hvStar.1 x), hvStar.2, ENNReal.ofReal_one])
  have hF_eq : ∀ p : PMF X, channelMutualInfoNats p W = F (fun x ↦ (p x).toReal) := fun p ↦ by
    rw [channelMutualInfoNats_def, pmfShannonEntropyReal_def]
    simp_rw [toReal_dmcOutputPMF_apply]; rfl
  refine ⟨pStar, mem_optimalInputPMFSet_iff.mpr (le_antisymm
    (channelMutualInfoNats_le_channelCapacityNats pStar W) ?_)⟩
  rw [channelCapacityNats_def]
  refine csSup_le ⟨_, ⟨pStar, rfl⟩⟩ ?_
  rintro _ ⟨p, rfl⟩; dsimp only; rw [hF_eq p, hF_eq pStar]
  simp_rw [show ∀ x, (pStar x).toReal = vStar x from fun x ↦ by
    simp [pStar, ENNReal.toReal_ofReal (hvStar.1 x)]]
  exact hvMax ⟨fun _ ↦ ENNReal.toReal_nonneg, PMF.sum_toReal_eq_one p⟩
end FiniteDMC
/-- `n`-fold memoryless extension of a finite discrete channel `W`. -/
def dmcExtend {X Y : Type*} [Fintype Y] (n : ℕ) (W : DiscreteMemorylessChannel X Y) :
    DiscreteMemorylessChannel (Fin n → X) (Fin n → Y) :=
  fun x ↦ PMF.ofFintype (fun y : Fin n → Y ↦ ∏ i : Fin n, W (x i) (y i)) (by
    rw [(Fintype.prod_sum (fun (i : Fin n) (y : Y) ↦ W (x i) y)).symm]
    exact Finset.prod_eq_one fun i _ ↦ by simpa [tsum_fintype] using (W (x i)).tsum_coe)

/-- Evaluation of `(dmcExtend n W x y).toReal` as a product of single-letter transitions. -/
theorem toReal_dmcExtend_apply {X Y : Type*} [Fintype Y] (n : ℕ)
    (W : DiscreteMemorylessChannel X Y) (x : Fin n → X) (y : Fin n → Y) :
    (dmcExtend n W x y).toReal = ∏ i : Fin n, (W (x i) (y i)).toReal := by
  rw [dmcExtend, PMF.ofFintype_apply, ENNReal.toReal_prod]

/-- Deterministic `(n, M)` block code over input alphabet `X` and output alphabet `Y`. -/
structure ChannelBlockCode (X Y : Type*) (n M : ℕ) where
  /-- Codebook encoder mapping each message to a length-`n` input codeword. -/
  encoder : Fin M → (Fin n → X)
  /-- Deterministic decoder mapping each length-`n` received word to a message estimate. -/
  decoder : (Fin n → Y) → Fin M

/-- Average block error probability of block code `C` over finite DMC `W`. -/
def avgBlockError {X Y : Type*} [Fintype Y] {n M : ℕ}
    (W : DiscreteMemorylessChannel X Y) (C : ChannelBlockCode X Y n M) : ℝ :=
  (∑ m : Fin M, ∑ y : Fin n → Y,
    if C.decoder y ≠ m then (dmcExtend n W (C.encoder m) y).toReal else 0) / (M : ℝ)

/-- Definitional unfolding of `avgBlockError`. -/
theorem avgBlockError_def {X Y : Type*} [Fintype Y] {n M : ℕ}
    (W : DiscreteMemorylessChannel X Y) (C : ChannelBlockCode X Y n M) :
    avgBlockError W C = (∑ m : Fin M, ∑ y : Fin n → Y,
      if C.decoder y ≠ m then (dmcExtend n W (C.encoder m) y).toReal else 0) / (M : ℝ) := by rfl

/-- `avgBlockError W C ≤ 1` for every code with `1 ≤ M`. -/
theorem avgBlockError_le_one {X Y : Type*} [Fintype Y] {n M : ℕ} (hM : 1 ≤ M)
    (W : DiscreteMemorylessChannel X Y) (C : ChannelBlockCode X Y n M) : avgBlockError W C ≤ 1 := by
  rw [avgBlockError_def, div_le_one (Nat.cast_pos.mpr (by omega))]
  calc _ ≤ ∑ _ : Fin M, (1 : ℝ) := Finset.sum_le_sum fun m _ ↦ by
        rw [← PMF.sum_toReal_eq_one (dmcExtend n W (C.encoder m))]
        exact Finset.sum_le_sum fun _ _ ↦ by
          split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
    _ = (M : ℝ) := by simp

/-! ### Section 2: Gallager Error Exponent & Shannon Random Coding Theorem -/
section Gallager
variable {X Y : Type*} [Fintype X] [Fintype Y]
/-- Gallager's auxiliary error-exponent function $E_0(\rho, p, W)$ for a finite DMC `W`. -/
def dmcGallagerE0 (ρ : ℝ) (p : PMF X) (W : DiscreteMemorylessChannel X Y) : ℝ :=
  -Real.log (∑ y : Y, (∑ x : X, (p x).toReal * (W x y).toReal ^ (1 / (1 + ρ))) ^ (1 + ρ))

/-- Definitional unfolding of `dmcGallagerE0`. -/
theorem dmcGallagerE0_def (ρ : ℝ) (p : PMF X) (W : DiscreteMemorylessChannel X Y) :
    dmcGallagerE0 ρ p W =
      -Real.log (∑ y : Y, (∑ x : X, (p x).toReal * (W x y).toReal ^ (1 / (1 + ρ))) ^ (1 + ρ)) := by
        rfl

/-- Gallager's random coding error exponent $E_r(W, p, R) = \sup_{\rho \in [0, 1]} (E_0(\rho, p, W)
- \rho R)$ at rate `R` (in nats per channel use). -/
def gallagerRandomCodingExp (W : DiscreteMemorylessChannel X Y) (p : PMF X) (R : ℝ) : ℝ :=
  sSup {e : ℝ | ∃ ρ ∈ Set.Icc (0 : ℝ) 1, e = dmcGallagerE0 ρ p W - ρ * R}

/-- Definitional unfolding of `gallagerRandomCodingExp`. -/
theorem gallagerRandomCodingExp_def (W : DiscreteMemorylessChannel X Y) (p : PMF X) (R : ℝ) :
    gallagerRandomCodingExp W p R =
      sSup {e : ℝ | ∃ ρ ∈ Set.Icc (0 : ℝ) 1, e = dmcGallagerE0 ρ p W - ρ * R} := by rfl

/-- At `ρ = 0`, `dmcGallagerE0 0 p W = 0`. -/
@[simp] theorem dmcGallagerE0_zero (p : PMF X) (W : DiscreteMemorylessChannel X Y) :
    dmcGallagerE0 0 p W = 0 := by
  rw [dmcGallagerE0_def, show (∑ y : Y,
      (∑ x : X, (p x).toReal * (W x y).toReal ^ (1 / (1 + (0 : ℝ)))) ^ (1 + (0 : ℝ))) = 1 by
    simp only [add_zero, div_one, Real.rpow_one]
    simp_rw [← toReal_dmcOutputPMF_apply]; exact PMF.sum_toReal_eq_one (dmcOutputPMF p W),
    Real.log_one, neg_zero]

private theorem dmcGallagerSum_pos (ρ : ℝ) (p : PMF X) (W : DiscreteMemorylessChannel X Y) :
    0 < ∑ y : Y, (∑ x : X, (p x).toReal * (W x y).toReal ^ (1 / (1 + ρ))) ^ (1 + ρ) := by
  obtain ⟨x₀, hx₀⟩ := p.support_nonempty; obtain ⟨y₀, hy₀⟩ := (W x₀).support_nonempty
  have hnn : ∀ (y : Y) (x : X), 0 ≤ (p x).toReal * (W x y).toReal ^ (1 / (1 + ρ)) := fun _ _ ↦
    mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have hinner : 0 < ∑ x : X, (p x).toReal * (W x y₀).toReal ^ (1 / (1 + ρ)) :=
    (mul_pos (ENNReal.toReal_pos hx₀ (p.apply_ne_top x₀))
      (Real.rpow_pos_of_pos (ENNReal.toReal_pos hy₀ ((W x₀).apply_ne_top y₀)) _)).trans_le
      (Finset.single_le_sum (fun x _ ↦ hnn y₀ x) (Finset.mem_univ x₀))
  exact (Real.rpow_pos_of_pos hinner _).trans_le (Finset.single_le_sum
    (f := fun y : Y ↦ (∑ x : X, (p x).toReal * (W x y).toReal ^ (1 / (1 + ρ))) ^ (1 + ρ))
    (fun y _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun x _ ↦ hnn y x) _) (Finset.mem_univ y₀))

/-- For every `ρ ≥ 0`, `dmcGallagerE0 ρ p W ≥ 0` (by Jensen's inequality on `t ↦ t^(1 + ρ)`). -/
theorem dmcGallagerE0_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (p : PMF X) (W : DiscreteMemorylessChannel X Y) :
    0 ≤ dmcGallagerE0 ρ p W := by
  rw [dmcGallagerE0_def, neg_nonneg]; refine Real.log_nonpos (dmcGallagerSum_pos ρ p W).le ?_
  calc _ ≤ ∑ y : Y, ∑ x : X, (p x).toReal * (W x y).toReal := Finset.sum_le_sum fun y _ ↦ by
        have hconv := (convexOn_rpow (by linarith : 1 ≤ 1 + ρ)).map_sum_le (t := Finset.univ)
          (w := fun x ↦ (p x).toReal) (p := fun x ↦ (W x y).toReal ^ (1 / (1 + ρ)))
          (fun _ _ ↦ ENNReal.toReal_nonneg) (PMF.sum_toReal_eq_one p)
          (fun _ _ ↦ Set.mem_Ici.mpr (Real.rpow_nonneg ENNReal.toReal_nonneg _))
        simp only [smul_eq_mul] at hconv
        exact hconv.trans_eq (Finset.sum_congr rfl fun x _ ↦ by
          rw [← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel (by linarith),
            Real.rpow_one])
    _ = ∑ y : Y, (dmcOutputPMF p W y).toReal :=
        Finset.sum_congr rfl fun y _ ↦ (toReal_dmcOutputPMF_apply p W y).symm
    _ = 1 := PMF.sum_toReal_eq_one _

private theorem bddAbove_gallagerRandomCodingExp_set
    (W : DiscreteMemorylessChannel X Y) (p : PMF X) (R : ℝ) :
    BddAbove {e : ℝ | ∃ ρ ∈ Set.Icc (0 : ℝ) 1, e = dmcGallagerE0 ρ p W - ρ * R} := by
  obtain ⟨x₀, hx₀⟩ := p.support_nonempty; obtain ⟨y₀, hy₀⟩ := (W x₀).support_nonempty
  have hp₀ : 0 < (p x₀).toReal := ENNReal.toReal_pos hx₀ (p.apply_ne_top x₀)
  have hp₁ : (p x₀).toReal ≤ 1 :=
    (ENNReal.toReal_le_toReal (p.apply_ne_top x₀) ENNReal.one_ne_top).mpr (p.coe_le_one x₀)
  have hw₀ : 0 < (W x₀ y₀).toReal := ENNReal.toReal_pos hy₀ ((W x₀).apply_ne_top y₀)
  refine ⟨-Real.log ((p x₀).toReal ^ (2 : ℝ) * (W x₀ y₀).toReal) + max 0 (-R), ?_⟩
  rintro _ ⟨ρ, hρ, rfl⟩; have h1ρ : 0 < 1 + ρ := by linarith [hρ.1]
  have hnn : ∀ (y : Y) (x : X), 0 ≤ (p x).toReal * (W x y).toReal ^ (1 / (1 + ρ)) := fun _ _ ↦
    mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have hle_sum : (p x₀).toReal ^ (2 : ℝ) * (W x₀ y₀).toReal ≤
      ∑ y : Y, (∑ x : X, (p x).toReal * (W x y).toReal ^ (1 / (1 + ρ))) ^ (1 + ρ) := by
    have hpow : (p x₀).toReal ^ (2 : ℝ) * (W x₀ y₀).toReal ≤
        ((p x₀).toReal * (W x₀ y₀).toReal ^ (1 / (1 + ρ))) ^ (1 + ρ) := by
      rw [Real.mul_rpow hp₀.le (Real.rpow_nonneg hw₀.le _), ← Real.rpow_mul hw₀.le,
        one_div_mul_cancel h1ρ.ne', Real.rpow_one]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge hp₀ hp₁ (by linarith [hρ.2])) hw₀.le
    exact hpow.trans ((Real.rpow_le_rpow (hnn y₀ x₀)
      (Finset.single_le_sum (fun x _ ↦ hnn y₀ x) (Finset.mem_univ x₀)) h1ρ.le).trans
      (Finset.single_le_sum
        (f := fun y : Y ↦ (∑ x : X, (p x).toReal * (W x y).toReal ^ (1 / (1 + ρ))) ^ (1 + ρ))
        (fun y _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun x _ ↦ hnn y x) _) (Finset.mem_univ y₀)))
  have hE0 : dmcGallagerE0 ρ p W ≤ -Real.log ((p x₀).toReal ^ (2 : ℝ) * (W x₀ y₀).toReal) :=
    neg_le_neg (Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hp₀ _) hw₀) hle_sum)
  by_cases hR0 : 0 ≤ R
  · linarith [mul_nonneg hρ.1 hR0, le_max_left (0 : ℝ) (-R)]
  · push Not at hR0
    linarith [mul_le_mul_of_nonneg_right hρ.2 (show 0 ≤ -R by linarith), le_max_right (0 : ℝ) (-R)]

/-- Any `ρ ∈ [0, 1]` yields `dmcGallagerE0 ρ p W - ρ * R ≤ gallagerRandomCodingExp W p R`. -/
theorem le_gallagerRandomCodingExp (W : DiscreteMemorylessChannel X Y) (p : PMF X) (R : ℝ)
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    dmcGallagerE0 ρ p W - ρ * R ≤ gallagerRandomCodingExp W p R :=
  le_csSup (bddAbove_gallagerRandomCodingExp_set W p R) ⟨ρ, hρ, rfl⟩

/-- `gallagerRandomCodingExp W p R` is always nonnegative. -/
theorem gallagerRandomCodingExp_nonneg (W : DiscreteMemorylessChannel X Y) (p : PMF X) (R : ℝ) :
    0 ≤ gallagerRandomCodingExp W p R := by
  simpa using le_gallagerRandomCodingExp W p R (ρ := 0) ⟨le_rfl, zero_le_one⟩

/-- `gallagerRandomCodingExp W p R` is antitone in the rate `R`. -/
theorem gallagerRandomCodingExp_anti (W : DiscreteMemorylessChannel X Y) (p : PMF X)
    {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    gallagerRandomCodingExp W p R₂ ≤ gallagerRandomCodingExp W p R₁ := by
  rw [gallagerRandomCodingExp_def]; refine csSup_le ⟨0, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩⟩ ?_
  rintro _ ⟨ρ, hρ, rfl⟩
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hR hρ.1) _).trans
    (le_gallagerRandomCodingExp W p R₁ hρ)

/-- **Derivative of `dmcGallagerE0` at `ρ = 0` for arbitrary finite DMCs** (including zero entries):
the derivative equals `channelMutualInfoNats p W`. -/
theorem hasDerivAt_dmcGallagerE0_zero (p : PMF X) (W : DiscreteMemorylessChannel X Y) :
    HasDerivAt (fun ρ ↦ dmcGallagerE0 ρ p W) (channelMutualInfoNats p W) 0 := by
  classical
  let q : Y → ℝ := fun y ↦ (dmcOutputPMF p W y).toReal
  let w : X → Y → ℝ := fun x y ↦ (W x y).toReal
  let SY : Finset Y := Finset.univ.filter fun y ↦ 0 < q y
  let SX : Y → Finset X := fun y ↦ Finset.univ.filter fun x ↦ 0 < (p x).toReal ∧ 0 < w x y
  let A : Y → ℝ → ℝ := fun y ρ ↦ ∑ x ∈ SX y, (p x).toReal * w x y ^ (1 / (1 + ρ))
  let B' : Y → ℝ := fun y ↦
    (∑ x ∈ SX y, (p x).toReal * (-(w x y * Real.log (w x y)))) + q y * Real.log (q y)
  have h1_d : HasDerivAt (fun ρ : ℝ ↦ 1 + ρ) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
  have hinv_d : HasDerivAt (fun ρ : ℝ ↦ 1 / (1 + ρ)) (-1) 0 := by
    simpa only [one_div, add_zero, one_pow, div_one] using
      h1_d.fun_inv (by norm_num : (1 + (0 : ℝ)) ≠ 0)
  have hnotSX : ∀ y x, x ∉ SX y → (p x).toReal = 0 ∨ w x y = 0 := fun y x hx ↦ by
    simp only [SX, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hx
    exact hx.imp (le_antisymm · ENNReal.toReal_nonneg) (le_antisymm · ENNReal.toReal_nonneg)
  have hnotSY : ∀ y, y ∉ SY → ∀ x, (p x).toReal * w x y = 0 := fun y hy x ↦ by
    simp only [SY, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hy
    have hle : (p x).toReal * w x y ≤ q y := by
      rw [show q y = ∑ x' : X, (p x').toReal * w x' y from toReal_dmcOutputPMF_apply p W y]
      exact Finset.single_le_sum (f := fun x' : X ↦ (p x').toReal * w x' y)
        (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ x)
    exact le_antisymm ((le_antisymm hy ENNReal.toReal_nonneg) ▸ hle)
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hA_zero : ∀ y : Y, A y 0 = q y := fun y ↦ by
    simp only [A, add_zero, div_one, Real.rpow_one, q, toReal_dmcOutputPMF_apply]
    exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ by
      rcases hnotSX y x hx with h | h <;> simp [w, h]
  have hB_deriv : ∀ y ∈ SY, HasDerivAt (fun ρ : ℝ ↦ A y ρ ^ (1 + ρ)) (B' y) 0 := fun y hy ↦ by
    have hA_d : HasDerivAt (A y) (∑ x ∈ SX y, (p x).toReal * (-(w x y * Real.log (w x y)))) 0 := by
      have hterm : ∀ x ∈ SX y, HasDerivAt (fun ρ : ℝ ↦ (p x).toReal * w x y ^ (1 / (1 + ρ)))
          ((p x).toReal * (-(w x y * Real.log (w x y)))) 0 := fun x hx ↦ by
        convert (HasDerivAt.const_rpow (Finset.mem_filter.mp hx).2.2 hinv_d).const_mul
          (p x).toReal using 1; simp only [add_zero, div_one, Real.rpow_one]; ring
      simpa [A] using HasDerivAt.fun_sum hterm
    convert hA_d.rpow h1_d (by rw [hA_zero y]; exact (Finset.mem_filter.mp hy).2) using 1
    simp only [B', hA_zero y, add_zero, sub_self, Real.rpow_zero, Real.rpow_one]; ring
  have hI_zero : (∑ y ∈ SY, A y 0 ^ (1 + (0 : ℝ))) = 1 := by
    simp only [hA_zero, add_zero, Real.rpow_one]
    rw [Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ by
      simp only [SY, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hy
      exact le_antisymm hy ENNReal.toReal_nonneg]; exact PMF.sum_toReal_eq_one (dmcOutputPMF p W)
  have hI_deriv : HasDerivAt (fun ρ : ℝ ↦ ∑ y ∈ SY, A y ρ ^ (1 + ρ)) (∑ y ∈ SY, B' y) 0 := by
    simpa using HasDerivAt.fun_sum hB_deriv
  have hE0_local : HasDerivAt (fun ρ : ℝ ↦ -Real.log (∑ y ∈ SY, A y ρ ^ (1 + ρ)))
      (-(∑ y ∈ SY, B' y)) 0 := by
    have hlog := hI_deriv.log (by rw [hI_zero]; exact one_ne_zero)
    rw [hI_zero, div_one] at hlog; exact hlog.fun_neg
  have hev : (fun ρ : ℝ ↦ dmcGallagerE0 ρ p W) =ᶠ[𝓝 (0 : ℝ)]
      (fun ρ : ℝ ↦ -Real.log (∑ y ∈ SY, A y ρ ^ (1 + ρ))) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with ρ hρ
    have h1ρ : 0 < 1 + ρ := by linarith [Set.mem_Ioi.mp hρ]
    have hinv_pos : 0 < 1 / (1 + ρ) := by positivity
    rw [dmcGallagerE0_def]; congr 2
    simp_rw [show ∀ y : Y, ∑ x : X, (p x).toReal * (W x y).toReal ^ (1 / (1 + ρ)) = A y ρ from
      fun y ↦ (Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ by
        rcases hnotSX y x hx with h | h
        · simp [h]
        · rw [show (W x y).toReal = 0 from h, Real.zero_rpow hinv_pos.ne', mul_zero]).symm]
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ ?_
    have hSX_empty : SX y = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      obtain ⟨hp_pos, hw_pos⟩ := (Finset.mem_filter.mp hx).2
      linarith [hnotSY y hy x, mul_pos hp_pos hw_pos]
    simp [A, hSX_empty, Real.zero_rpow h1ρ.ne']
  have hval : -(∑ y ∈ SY, B' y) = channelMutualInfoNats p W := by
    rw [← Finset.sum_neg_distrib]
    trans ∑ y ∈ SY, ∑ x : X, (p x).toReal * w x y * Real.log (w x y / q y)
    · refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hq_pos : 0 < q y := (Finset.mem_filter.mp hy).2
      have hq_eq : q y = ∑ x ∈ SX y, (p x).toReal * w x y := by
        simpa [A, add_zero, div_one, Real.rpow_one] using (hA_zero y).symm
      trans ∑ x ∈ SX y, (p x).toReal * w x y * Real.log (w x y / q y)
      · dsimp only [B']
        rw [show q y * Real.log (q y) = (∑ x ∈ SX y, (p x).toReal * w x y) * Real.log (q y) from
          congrArg (· * Real.log (q y)) hq_eq, Finset.sum_mul, ← Finset.sum_add_distrib,
          ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun x hx ↦ by
          rw [Real.log_div (Finset.mem_filter.mp hx).2.2.ne' hq_pos.ne']; ring
      · exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ by
          rcases hnotSX y x hx with h | h <;> simp [h]
    · rw [Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦
        Finset.sum_eq_zero fun x _ ↦ by rw [hnotSY y hy x, zero_mul],
        Finset.sum_comm, channelMutualInfoNats_eq_sum]
  exact hval ▸ hE0_local.congr_of_eventuallyEq hev

private theorem gallager_ml_indicator_bound {M : ℕ} {ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (w : Fin M → ℝ) (hw : ∀ m, 0 ≤ w m) (m g : Fin M) (hg : w m ≤ w g) :
    (if g ≠ m then w m else 0) ≤
      w m ^ (1 / (1 + ρ)) * (∑ j : {j : Fin M // j ≠ m}, w j.1 ^ (1 / (1 + ρ))) ^ ρ := by
  have h1ρ : 0 < 1 + ρ := by linarith
  have hrhs_nn : 0 ≤ w m ^ (1 / (1 + ρ)) *
      (∑ j : {j : Fin M // j ≠ m}, w j.1 ^ (1 / (1 + ρ))) ^ ρ := mul_nonneg
    (Real.rpow_nonneg (hw m) _) (Real.rpow_nonneg (Finset.sum_nonneg fun j _ ↦
      Real.rpow_nonneg (hw j.1) _) _)
  split_ifs with hne
  · by_cases hw0 : w m = 0; · simpa [hw0] using hrhs_nn
    have hw_pos : 0 < w m := lt_of_le_of_ne (hw m) (Ne.symm hw0)
    have hle : w m ^ (1 / (1 + ρ)) ≤ ∑ j : {j : Fin M // j ≠ m}, w j.1 ^ (1 / (1 + ρ)) :=
      (Real.rpow_le_rpow hw_pos.le hg (by positivity)).trans
        (Finset.single_le_sum (f := fun j : {j : Fin M // j ≠ m} ↦ w j.1 ^ (1 / (1 + ρ)))
          (fun j _ ↦ Real.rpow_nonneg (hw j.1) _) (Finset.mem_univ ⟨g, hne⟩))
    calc w m = w m ^ (1 / (1 + ρ) + (1 / (1 + ρ)) * ρ) := by
          rw [show 1 / (1 + ρ) + (1 / (1 + ρ)) * ρ = 1 by field_simp [h1ρ.ne'], Real.rpow_one]
      _ = w m ^ (1 / (1 + ρ)) * (w m ^ (1 / (1 + ρ))) ^ ρ := by
          rw [Real.rpow_add hw_pos, Real.rpow_mul hw_pos.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Real.rpow_nonneg hw_pos.le _) hle hρ₀) (Real.rpow_nonneg hw_pos.le _)
  · exact hrhs_nn

private theorem gallager_codebook_step {α : Type*} [Fintype α] {M : ℕ} (hM : 1 ≤ M)
    {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (P : α → ℝ) (hP_nn : ∀ a, 0 ≤ P a)
    (hP_sum : ∑ a : α, P a = 1) (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (m : Fin M) :
    ∑ c : Fin M → α, (∏ j : Fin M, P (c j)) *
        (w (c m) ^ (1 / (1 + ρ)) * (∑ j : {j : Fin M // j ≠ m}, w (c j.1) ^ (1 / (1 + ρ))) ^ ρ) ≤
      (M : ℝ) ^ ρ * (∑ a : α, P a * w a ^ (1 / (1 + ρ))) ^ (1 + ρ) := by
  classical
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1ρ : 0 < 1 + ρ := by linarith
  let s : ℝ := 1 / (1 + ρ); let e := Equiv.piSplitAt m (fun _ : Fin M ↦ α)
  have hsplit : ∑ c : Fin M → α, (∏ j : Fin M, P (c j)) *
      (w (c m) ^ s * (∑ j : {j : Fin M // j ≠ m}, w (c j.1) ^ s) ^ ρ) =
      (∑ a : α, P a * w a ^ s) * (∑ c' : {j : Fin M // j ≠ m} → α,
        (∏ j : {j : Fin M // j ≠ m}, P (c' j)) * (∑ j, w (c' j) ^ s) ^ ρ) := by
    rw [Fintype.sum_equiv e _ (fun p' ↦ (P p'.1 * ∏ j, P (p'.2 j)) *
        (w p'.1 ^ s * (∑ j : {j : Fin M // j ≠ m}, w (p'.2 j) ^ s) ^ ρ)) (fun c ↦ by
          have hQ : (∏ j : Fin M, P (c j)) =
              P (e c).1 * ∏ j : {j : Fin M // j ≠ m}, P ((e c).2 j) := by
            simp only [e, Equiv.piSplitAt_apply]
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ m)]
            congr 1; exact Finset.prod_subtype (Finset.univ.erase m)
              (fun j ↦ by simp [Finset.mem_erase]) (fun j ↦ P (c j))
          rw [hQ]; rfl), Fintype.sum_prod_type]
    simp_rw [show ∀ (a b d f' : ℝ), (a * b) * (d * f') = (a * d) * (b * f') by intros; ring,
      ← Finset.mul_sum, ← Finset.sum_mul]
  have hjensen : ∑ c' : {j : Fin M // j ≠ m} → α, (∏ j : {j : Fin M // j ≠ m}, P (c' j)) *
      (∑ j, w (c' j) ^ s) ^ ρ ≤
      (∑ c' : {j : Fin M // j ≠ m} → α, (∏ j, P (c' j)) * ∑ j, w (c' j) ^ s) ^ ρ := by
    simpa only [smul_eq_mul] using (Real.concaveOn_rpow hρ₀ hρ₁).le_map_sum (t := Finset.univ)
      (w := fun c' : {j : Fin M // j ≠ m} → α ↦ ∏ j, P (c' j))
      (p := fun c' ↦ ∑ j : {j : Fin M // j ≠ m}, w (c' j) ^ s)
      (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hP_nn _) (sum_prod_eq_one_aux P hP_sum)
      (fun _ _ ↦ Set.mem_Ici.mpr (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (hw _) _))
  have hmarg : ∑ c' : {j : Fin M // j ≠ m} → α, (∏ j, P (c' j)) * ∑ j, w (c' j) ^ s =
      ((M - 1 : ℕ) : ℝ) * ∑ a : α, P a * w a ^ s := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    simp_rw [fun j : {j : Fin M // j ≠ m} ↦ prod_marginal_expectation P hP_sum (fun a ↦ w a ^ s) j,
      Finset.sum_const, Finset.card_univ, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_unique, nsmul_eq_mul, Finset.mul_sum]
  have hA_nn : 0 ≤ ∑ a : α, P a * w a ^ s :=
    Finset.sum_nonneg fun a _ ↦ mul_nonneg (hP_nn a) (Real.rpow_nonneg (hw a) _)
  rw [hsplit]
  calc _ ≤ (∑ a : α, P a * w a ^ s) * (((M - 1 : ℕ) : ℝ) * ∑ a : α, P a * w a ^ s) ^ ρ := by
          rw [← hmarg]; exact mul_le_mul_of_nonneg_left hjensen hA_nn
    _ ≤ (∑ a : α, P a * w a ^ s) * ((M : ℝ) * ∑ a : α, P a * w a ^ s) ^ ρ := by
          have : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Nat.sub_le M 1); gcongr
    _ = (M : ℝ) ^ ρ * (∑ a : α, P a * w a ^ s) ^ (1 + ρ) := by
          rw [Real.mul_rpow hM_pos.le hA_nn]
          by_cases hA0 : ∑ a : α, P a * w a ^ s = 0
          · simp [hA0, Real.zero_rpow h1ρ.ne']
          · rw [Real.rpow_add (lt_of_le_of_ne hA_nn (Ne.symm hA0)), Real.rpow_one]; ring

/-- **Finite-blocklength Gallager random coding bound** in terms of `dmcGallagerE0`. -/
theorem exists_channelBlockCode_avgBlockError_le_dmcGallagerE0
    {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (p : PMF X) (W : DiscreteMemorylessChannel X Y) :
    ∃ C : ChannelBlockCode X Y n M,
      avgBlockError W C ≤
        Real.exp (-(n : ℝ) * (dmcGallagerE0 ρ p W - ρ * (Real.log (M : ℝ) / (n : ℝ)))) := by
  classical
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let s : ℝ := 1 / (1 + ρ)
  let Wn : (Fin n → X) → (Fin n → Y) → ℝ := fun x y ↦ (dmcExtend n W x y).toReal
  let Pn : (Fin n → X) → ℝ := fun x ↦ ∏ i : Fin n, (p (x i)).toReal
  have hPn_nn : ∀ x, 0 ≤ Pn x := fun _ ↦ Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hPn_sum : ∑ x : Fin n → X, Pn x = 1 :=
    sum_prod_eq_one_aux (fun x ↦ (p x).toReal) (PMF.sum_toReal_eq_one p)
  let Qcb : (Fin M → Fin n → X) → ℝ := fun c ↦ ∏ m : Fin M, Pn (c m)
  have hQcb_nn : ∀ c, 0 ≤ Qcb c := fun _ ↦ Finset.prod_nonneg fun _ _ ↦ hPn_nn _
  have hQcb_sum : ∑ c : Fin M → Fin n → X, Qcb c = 1 := sum_prod_eq_one_aux Pn hPn_sum
  have hfinM_ne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let mlDec : (Fin M → Fin n → X) → (Fin n → Y) → Fin M := fun c y ↦
    (Finset.exists_max_image Finset.univ (fun m ↦ Wn (c m) y) hfinM_ne).choose
  have hmlDec : ∀ (c : Fin M → Fin n → X) (y : Fin n → Y) (m : Fin M),
      Wn (c m) y ≤ Wn (c (mlDec c y)) y := fun c y m ↦
    (Finset.exists_max_image Finset.univ (fun m ↦ Wn (c m) y) hfinM_ne).choose_spec.2 m
      (Finset.mem_univ m)
  let G : ℝ := ∑ y : Y, (∑ x : X, (p x).toReal * (W x y).toReal ^ s) ^ (1 + ρ)
  have hsum_y : ∑ y : Fin n → Y, (∑ x : Fin n → X, Pn x * Wn x y ^ s) ^ (1 + ρ) = G ^ n := by
    simp_rw [show ∀ y : Fin n → Y, ∑ x : Fin n → X, Pn x * Wn x y ^ s =
        ∏ i : Fin n, ∑ x_i : X, (p x_i).toReal * (W x_i (y i)).toReal ^ s from fun y ↦ by
      simp_rw [show ∀ x : Fin n → X, Pn x * Wn x y ^ s =
          ∏ i : Fin n, ((p (x i)).toReal * (W (x i) (y i)).toReal ^ s) from fun x ↦ by
        rw [show Wn x y = ∏ i : Fin n, (W (x i) (y i)).toReal from toReal_dmcExtend_apply n W x y,
          finset_prod_rpow_nonneg_aux _ (fun _ _ ↦ ENNReal.toReal_nonneg) s,
          ← Finset.prod_mul_distrib]]
      exact (Fintype.prod_sum (fun (i : Fin n) (x_i : X) ↦
        (p x_i).toReal * (W x_i (y i)).toReal ^ s)).symm,
      finset_prod_rpow_nonneg_aux _ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)) (1 + ρ)]
    rw [(Fintype.prod_sum (fun (_ : Fin n) (y_i : Y) ↦
      (∑ x_i : X, (p x_i).toReal * (W x_i y_i).toReal ^ s) ^ (1 + ρ))).symm]; simp [G]
  have hexp_le : ∑ c : Fin M → Fin n → X, Qcb c * avgBlockError W ⟨c, mlDec c⟩ ≤
      (M : ℝ) ^ ρ * G ^ n := by
    rw [show ∑ c : Fin M → Fin n → X, Qcb c * avgBlockError W ⟨c, mlDec c⟩ =
        (M : ℝ)⁻¹ * ∑ m : Fin M, ∑ y : Fin n → Y,
          ∑ c : Fin M → Fin n → X, Qcb c * (if mlDec c y ≠ m then Wn (c m) y else 0) by
      simp only [avgBlockError_def, div_eq_inv_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring]
    calc _ ≤ (M : ℝ)⁻¹ * ∑ _ : Fin M, ∑ y : Fin n → Y,
            (M : ℝ) ^ ρ * (∑ x : Fin n → X, Pn x * Wn x y ^ s) ^ (1 + ρ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun y _ ↦
            (Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left
              (gallager_ml_indicator_bound hρ₀ (fun m' ↦ Wn (c m') y)
                (fun _ ↦ ENNReal.toReal_nonneg) m (mlDec c y) (hmlDec c y m)) (hQcb_nn c)).trans
              (gallager_codebook_step hM hρ₀ hρ₁ Pn hPn_nn hPn_sum (fun x ↦ Wn x y)
                (fun _ ↦ ENNReal.toReal_nonneg) m)) (inv_nonneg.mpr hM_pos.le)
      _ = (M : ℝ) ^ ρ * G ^ n := by
          simp_rw [← Finset.mul_sum, hsum_y, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]; field_simp [hM_pos.ne']
  obtain ⟨c, hc⟩ : ∃ c : Fin M → Fin n → X, avgBlockError W ⟨c, mlDec c⟩ ≤ (M : ℝ) ^ ρ * G ^ n := by
    by_contra hall; push Not at hall
    obtain ⟨c₀, hc₀_pos⟩ : ∃ c₀, 0 < Qcb c₀ := by
      by_contra h0; push Not at h0
      linarith [hQcb_sum, Finset.sum_eq_zero (s := Finset.univ)
        fun c _ ↦ le_antisymm (h0 c) (hQcb_nn c)]
    have hgt : (M : ℝ) ^ ρ * G ^ n <
        ∑ c : Fin M → Fin n → X, Qcb c * avgBlockError W ⟨c, mlDec c⟩ := by
      rw [show (M : ℝ) ^ ρ * G ^ n = ∑ c : Fin M → Fin n → X, Qcb c * ((M : ℝ) ^ ρ * G ^ n) by
        rw [← Finset.sum_mul, hQcb_sum, one_mul]]
      exact Finset.sum_lt_sum (fun c _ ↦ mul_le_mul_of_nonneg_left (hall c).le (hQcb_nn c))
        ⟨c₀, Finset.mem_univ c₀, mul_lt_mul_of_pos_left (hall c₀) hc₀_pos⟩
    linarith
  refine ⟨⟨c, mlDec c⟩, hc.trans_eq ?_⟩
  rw [dmcGallagerE0_def, Real.rpow_def_of_pos hM_pos, ← Real.rpow_natCast G n,
    Real.rpow_def_of_pos (dmcGallagerSum_pos ρ p W), ← Real.exp_add]
  congr 1; field_simp [hn_pos.ne']; ring

/-- **Shannon–Gallager Random Coding Theorem for Finite DMCs**: for any finite DMC `W` and rate
`R < channelCapacityNats W` (in nats), there exists `p ∈ optimalInputPMFSet W` with
`0 < gallagerRandomCodingExp W p R` such that every `(n, M)` with `Real.log M ≤ n * R` admits
a block code `C` with
`avgBlockError W C ≤ Real.exp (-(n : ℝ) * gallagerRandomCodingExp W p R)`. -/
theorem shannonDMC_gallagerRandomCoding_exponent [Nonempty X]
    (W : DiscreteMemorylessChannel X Y) {R : ℝ} (hR : R < channelCapacityNats W) :
    ∃ p ∈ optimalInputPMFSet W,
      0 < gallagerRandomCodingExp W p R ∧
      ∀ {n M : ℕ}, 1 ≤ n → 1 ≤ M → Real.log (M : ℝ) ≤ (n : ℝ) * R →
        ∃ C : ChannelBlockCode X Y n M,
          avgBlockError W C ≤ Real.exp (-(n : ℝ) * gallagerRandomCodingExp W p R) := by
  obtain ⟨p, hp⟩ := optimalInputPMFSet_nonempty W
  have hI : channelMutualInfoNats p W = channelCapacityNats W := mem_optimalInputPMFSet_iff.mp hp
  let g : ℝ → ℝ := fun ρ ↦ dmcGallagerE0 ρ p W - ρ * R
  have hg_deriv : HasDerivAt g (channelCapacityNats W - R) 0 := by
    have hsub := (hasDerivAt_dmcGallagerE0_zero p W).sub
      (by simpa using (hasDerivAt_id (0 : ℝ)).mul_const R)
    rwa [hI] at hsub
  obtain ⟨ρ₀, hρ₀_slope, hρ₀_Ioo⟩ := ((hg_deriv.tendsto_slope_zero_right.eventually
    (Ioi_mem_nhds (sub_pos.mpr hR))).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  have hρ₀_Icc : ρ₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hρ₀_Ioo.1.le, hρ₀_Ioo.2.le⟩
  have hgρ₀_pos : 0 < g ρ₀ := by
    simp only [smul_eq_mul, zero_add, show g 0 = 0 by simp [g], sub_zero] at hρ₀_slope
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr hρ₀_Ioo.1)).mp hρ₀_slope
  have h1ρ_cont : ContinuousOn (fun ρ : ℝ ↦ 1 + ρ) (Set.Icc 0 1) :=
    continuousOn_const.add continuousOn_id
  have hinv_cont : ContinuousOn (fun ρ : ℝ ↦ 1 / (1 + ρ)) (Set.Icc 0 1) :=
    continuousOn_const.div h1ρ_cont fun ρ hρ ↦ by linarith [hρ.1]
  have hsum_cont : ContinuousOn
      (fun ρ : ℝ ↦ ∑ y : Y, (∑ x : X, (p x).toReal * (W x y).toReal ^ (1 / (1 + ρ))) ^ (1 + ρ))
      (Set.Icc (0 : ℝ) 1) :=
    continuousOn_finset_sum_aux Finset.univ
      (fun y (ρ : ℝ) ↦ (∑ x : X, (p x).toReal * (W x y).toReal ^ (1 / (1 + ρ))) ^ (1 + ρ))
      (Set.Icc (0 : ℝ) 1) fun y _ ↦
        (continuousOn_finset_sum_aux Finset.univ
          (fun x (ρ : ℝ) ↦ (p x).toReal * (W x y).toReal ^ (1 / (1 + ρ)))
          (Set.Icc (0 : ℝ) 1) fun x _ ↦
            continuousOn_const.mul (continuousOn_const.rpow hinv_cont fun ρ hρ ↦
              Or.inr (div_pos one_pos (by linarith [hρ.1])))).rpow
          h1ρ_cont fun ρ hρ ↦ Or.inr (by linarith [hρ.1])
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    ((hsum_cont.log fun ρ _ ↦ (dmcGallagerSum_pos ρ p W).ne').neg).sub
      (continuousOn_id.mul continuousOn_const)
  obtain ⟨ρStar, hρStar_mem, hρStar_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hg_cont
  have hE_eq : gallagerRandomCodingExp W p R = g ρStar := le_antisymm
    (csSup_le ⟨g 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ fun _ ⟨ρ, hρ, he⟩ ↦ he ▸ hρStar_max hρ)
    (le_gallagerRandomCodingExp W p R hρStar_mem)
  refine ⟨p, hp, hE_eq ▸ hgρ₀_pos.trans_le (hρStar_max hρ₀_Icc), fun {n M} hn hM hrate ↦ ?_⟩
  obtain ⟨C, hC⟩ :=
    exists_channelBlockCode_avgBlockError_le_dmcGallagerE0 hn hM hρStar_mem.1 hρStar_mem.2 p W
  refine ⟨C, hC.trans (Real.exp_le_exp.mpr ?_)⟩
  have hdiv : Real.log (M : ℝ) / (n : ℝ) ≤ R :=
    (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr (by linarith)
  rw [hE_eq]; dsimp only [g]
  nlinarith [mul_le_mul_of_nonneg_left hdiv hρStar_mem.1]
end Gallager

/-! ### Section 3: Capacity-Achieving KKT Condition & Arimoto Strong Converse -/
section Arimoto
variable {X Y : Type*} [Fintype Y]

/-- Arimoto's strong-converse divergence sum $\sum_y W(y \mid x)^{1/(1-s)} q(y)^{-s/(1-s)}$. -/
def arimotoDivSum (s : ℝ) (W : DiscreteMemorylessChannel X Y) (q : PMF Y) (x : X) : ℝ :=
  ∑ y : Y, (W x y).toReal ^ (1 / (1 - s)) * (q y).toReal ^ (-s / (1 - s))

/-- Definitional unfolding of `arimotoDivSum`. -/
theorem arimotoDivSum_def (s : ℝ) (W : DiscreteMemorylessChannel X Y) (q : PMF Y) (x : X) :
    arimotoDivSum s W q x =
      ∑ y : Y, (W x y).toReal ^ (1 / (1 - s)) * (q y).toReal ^ (-s / (1 - s)) := by rfl

/-- `arimotoDivSum` is always nonnegative. -/
theorem arimotoDivSum_nonneg (s : ℝ) (W : DiscreteMemorylessChannel X Y) (q : PMF Y) (x : X) :
    0 ≤ arimotoDivSum s W q x :=
  Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.rpow_nonneg ENNReal.toReal_nonneg _)

/-- At `s = 0`, `arimotoDivSum 0 W q x = 1`. -/
@[simp] theorem arimotoDivSum_zero (W : DiscreteMemorylessChannel X Y) (q : PMF Y) (x : X) :
    arimotoDivSum 0 W q x = 1 := by
  rw [arimotoDivSum_def]
  simp only [sub_zero, div_one, neg_zero, Real.rpow_one, Real.rpow_zero, mul_one]
  exact PMF.sum_toReal_eq_one (W x)

private theorem holderConjugate_arimoto {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    Real.HolderConjugate (1 / (1 - s)) (1 / s) := by
  have hs1 : 0 < 1 - s := sub_pos.mpr hs.2; rw [Real.holderConjugate_iff]
  exact ⟨(one_lt_div hs1).mpr (by linarith [hs.1]), by field_simp [hs.1.ne', hs1.ne']; ring⟩

/-- For `s ∈ (0, 1)` and any `q` dominating `W x`, Hölder gives `1 ≤ arimotoDivSum s W q x`. -/
theorem one_le_arimotoDivSum {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (W : DiscreteMemorylessChannel X Y) (q : PMF Y) (x : X)
    (hq : ∀ y : Y, 0 < (W x y).toReal → 0 < (q y).toReal) : 1 ≤ arimotoDivSum s W q x := by
  have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
  let f : Y → ℝ := fun y ↦ (W x y).toReal * (q y).toReal ^ (-s)
  let g : Y → ℝ := fun y ↦ (q y).toReal ^ s
  have hsum_fg : ∑ y : Y, f y * g y = 1 := by
    simp_rw [show ∀ y : Y, f y * g y = (W x y).toReal from fun y ↦ by
      dsimp only [f, g]; by_cases hw : (W x y).toReal = 0; · simp [hw]
      have hq_pos := hq y (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hw))
      rw [mul_assoc, ← Real.rpow_add hq_pos, neg_add_cancel, Real.rpow_zero, mul_one]]
    exact PMF.sum_toReal_eq_one (W x)
  have hholder := Real.inner_le_Lp_mul_Lq Finset.univ f g (holderConjugate_arimoto hs)
  have hf_pow : ∑ y : Y, |f y| ^ (1 / (1 - s)) = arimotoDivSum s W q x := by
    rw [arimotoDivSum_def]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)),
      Real.mul_rpow ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _),
      ← Real.rpow_mul ENNReal.toReal_nonneg]; congr 2; ring
  have hg_pow : ∑ y : Y, |g y| ^ (1 / s) = 1 := by
    simp_rw [show ∀ y, |g y| ^ (1 / s) = (q y).toReal from fun y ↦ by
      rw [abs_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _),
        ← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hs.1.ne', Real.rpow_one]]
    exact PMF.sum_toReal_eq_one q
  rw [hsum_fg, hf_pow, hg_pow, one_div_one_div, one_div_one_div, Real.one_rpow, mul_one] at hholder
  by_contra hlt; push Not at hlt
  linarith [(Real.rpow_lt_rpow (arimotoDivSum_nonneg s W q x) hlt hs1).trans_eq (Real.one_rpow _)]

/-- Arimoto's strong-converse exponent $E_{sc}(W, R)$ at rate `R` (in nats per channel use). -/
def arimotoExponent [Fintype X] [Nonempty X] (W : DiscreteMemorylessChannel X Y) (R : ℝ) : ℝ :=
  sSup {e : ℝ | e = 0 ∨ ∃ (s : ℝ) (q : PMF Y),
    s ∈ Set.Ioo (0 : ℝ) 1 ∧ (∀ x y, 0 < (W x y).toReal → 0 < (q y).toReal) ∧
    e = s * R - (1 - s) * Real.log (Finset.univ.sup' Finset.univ_nonempty (arimotoDivSum s W q))}

/-- Definitional unfolding of `arimotoExponent`. -/
theorem arimotoExponent_def [Fintype X] [Nonempty X] (W : DiscreteMemorylessChannel X Y) (R : ℝ) :
    arimotoExponent W R = sSup {e : ℝ | e = 0 ∨ ∃ (s : ℝ) (q : PMF Y),
      s ∈ Set.Ioo (0 : ℝ) 1 ∧ (∀ x y, 0 < (W x y).toReal → 0 < (q y).toReal) ∧
      e = s * R - (1 - s) *
        Real.log (Finset.univ.sup' Finset.univ_nonempty (arimotoDivSum s W q))} := by rfl

private theorem bddAbove_arimotoExponent_set [Fintype X] [Nonempty X]
    (W : DiscreteMemorylessChannel X Y) (R : ℝ) :
    BddAbove {e : ℝ | e = 0 ∨ ∃ (s : ℝ) (q : PMF Y),
      s ∈ Set.Ioo (0 : ℝ) 1 ∧ (∀ x y, 0 < (W x y).toReal → 0 < (q y).toReal) ∧
      e = s * R - (1 - s) *
        Real.log (Finset.univ.sup' Finset.univ_nonempty (arimotoDivSum s W q))} := by
  refine ⟨max 0 R, ?_⟩; rintro e (rfl | ⟨s, q, hs, hq, rfl⟩); · exact le_max_left 0 R
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hprod_nn : 0 ≤ (1 - s) *
      Real.log (Finset.univ.sup' Finset.univ_nonempty (arimotoDivSum s W q)) :=
    mul_nonneg (by linarith [hs.2]) (Real.log_nonneg ((one_le_arimotoDivSum hs W q x₀
      (hq x₀)).trans (Finset.le_sup' (arimotoDivSum s W q) (Finset.mem_univ x₀))))
  by_cases hR : 0 ≤ R
  · linarith [(mul_le_of_le_one_left hR hs.2.le).trans (le_max_right 0 R)]
  · push Not at hR
    linarith [(mul_nonpos_of_nonneg_of_nonpos hs.1.le hR.le).trans (le_max_left 0 R)]

/-- Any valid `(s, q)` yields a lower bound on `arimotoExponent W R`. -/
theorem le_arimotoExponent [Fintype X] [Nonempty X] (W : DiscreteMemorylessChannel X Y) (R : ℝ)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) {q : PMF Y}
    (hq : ∀ x y, 0 < (W x y).toReal → 0 < (q y).toReal) :
    s * R - (1 - s) * Real.log (Finset.univ.sup' Finset.univ_nonempty (arimotoDivSum s W q)) ≤
      arimotoExponent W R :=
  le_csSup (bddAbove_arimotoExponent_set W R) (Or.inr ⟨s, q, hs, hq, rfl⟩)

/-- `arimotoExponent W R` is always nonnegative. -/
theorem arimotoExponent_nonneg [Fintype X] [Nonempty X] (W : DiscreteMemorylessChannel X Y)
    (R : ℝ) : 0 ≤ arimotoExponent W R :=
  le_csSup (bddAbove_arimotoExponent_set W R) (Or.inl rfl)

/-- `arimotoExponent W R` is monotone in the rate `R`. -/
theorem arimotoExponent_mono [Fintype X] [Nonempty X] (W : DiscreteMemorylessChannel X Y)
    {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) : arimotoExponent W R₁ ≤ arimotoExponent W R₂ := by
  rw [arimotoExponent_def]; refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro e (rfl | ⟨s, q, hs, hq, rfl⟩); · exact arimotoExponent_nonneg W R₂
  exact (sub_le_sub_right (mul_le_mul_of_nonneg_left hR hs.1.le) _).trans
    (le_arimotoExponent W R₂ hs hq)

private theorem mixture_quotient_bound [Fintype X]
    (W : DiscreteMemorylessChannel X Y) {pStar : PMF X} (hp : pStar ∈ optimalInputPMFSet W)
    (x₀ : X) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∑ y : Y,
      (Real.negMulLog ((1 - t) * (dmcOutputPMF pStar W y).toReal + t * (W x₀ y).toReal) -
        Real.negMulLog (dmcOutputPMF pStar W y).toReal) / t ≤
      pmfShannonEntropyReal (W x₀) - pmfShannonEntropyReal (dmcOutputPMF pStar W) +
        channelCapacityNats W := by
  let a : ℝ≥0 := ⟨1 - t, by linarith⟩; let b : ℝ≥0 := ⟨t, ht0.le⟩
  have hab : a + b = 1 := by ext; change (1 - t) + t = 1; ring
  let pt : PMF X := pStar.mix hab (PMF.pure x₀)
  have hstar : channelMutualInfoNats pStar W = channelCapacityNats W :=
    mem_optimalInputPMFSet_iff.mp hp
  have hle : channelMutualInfoNats pt W ≤ channelMutualInfoNats pStar W :=
    hstar.symm ▸ channelMutualInfoNats_le_channelCapacityNats pt W
  rw [channelMutualInfoNats_def, channelMutualInfoNats_def] at hle
  have hmix_sum : ∀ f : X → ℝ, ∑ x : X, (pt x).toReal * f x =
      (1 - t) * (∑ x : X, (pStar x).toReal * f x) + t * f x₀ := fun f ↦ by
    simp_rw [show ∀ x : X, (pt x).toReal =
        (1 - t) * (pStar x).toReal + t * ((PMF.pure x₀) x).toReal from fun x ↦ by
      rw [show pt = pStar.mix hab (PMF.pure x₀) from rfl, PMF.mix_apply,
        ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (pStar.apply_ne_top x))
          (ENNReal.mul_ne_top ENNReal.coe_ne_top ((PMF.pure x₀).apply_ne_top x)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]; rfl,
      add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    congr 1; rw [Finset.sum_eq_single x₀ (fun _ _ hx ↦ by simp [PMF.pure_apply_of_ne _ _ hx])
      (fun h ↦ absurd (Finset.mem_univ x₀) h)]; simp
  have hsum_eq : pmfShannonEntropyReal (dmcOutputPMF pt W) -
      pmfShannonEntropyReal (dmcOutputPMF pStar W) =
      ∑ y : Y, (Real.negMulLog ((1 - t) * (dmcOutputPMF pStar W y).toReal + t * (W x₀ y).toReal) -
        Real.negMulLog (dmcOutputPMF pStar W y).toReal) := by
    rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by
      rw [toReal_dmcOutputPMF_apply, hmix_sum, toReal_dmcOutputPMF_apply]
  have hstar_cond : ∑ x : X, (pStar x).toReal * pmfShannonEntropyReal (W x) =
      pmfShannonEntropyReal (dmcOutputPMF pStar W) - channelCapacityNats W := by
    rw [channelMutualInfoNats_def] at hstar; linarith
  rw [← Finset.sum_div]; exact (div_le_iff₀ ht0).mpr (by rw [hmix_sum, hstar_cond] at hle; linarith)

/-- **Capacity-Achieving KKT Optimality Theorem**: for any finite DMC `W` and capacity-achieving
input `pStar ∈ optimalInputPMFSet W` with `qStar = dmcOutputPMF pStar W`:
1. `0 < (W x y).toReal → 0 < (qStar y).toReal`;
2. `∀ x, D(W(· | x) ‖ qStar) ≤ channelCapacityNats W`. -/
theorem klDiv_le_capacityNats_of_mem_optimalInputPMFSet [Fintype X]
    (W : DiscreteMemorylessChannel X Y) {pStar : PMF X} (hp : pStar ∈ optimalInputPMFSet W) :
    let qStar := dmcOutputPMF pStar W
    (∀ x y, 0 < (W x y).toReal → 0 < (qStar y).toReal) ∧
    (∀ x : X, ∑ y : Y, (W x y).toReal * Real.log ((W x y).toReal / (qStar y).toReal) ≤
      channelCapacityNats W) := by
  classical
  dsimp only; let qStar := dmcOutputPMF pStar W
  have hsupp : ∀ x₀ y₀, 0 < (W x₀ y₀).toReal → 0 < (qStar y₀).toReal := by
    intro x₀ y₀ hw₀; by_contra hq0_le; push Not at hq0_le
    have hq0 : (qStar y₀).toReal = 0 := le_antisymm hq0_le ENNReal.toReal_nonneg
    let B : ℝ := pmfShannonEntropyReal (W x₀) - pmfShannonEntropyReal qStar + channelCapacityNats W
    let Crem : ℝ := ∑ y ∈ Finset.univ.erase y₀,
      (Real.negMulLog (W x₀ y).toReal - Real.negMulLog (qStar y).toReal)
    let Mval : ℝ := (|B - Crem| + 1) / (W x₀ y₀).toReal
    let t : ℝ := min (1 / 2) (Real.exp (-Mval) / (W x₀ y₀).toReal)
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos (Real.exp_pos _) hw₀)
    have hbound := mixture_quotient_bound W hp x₀ ht0 ((min_le_left _ _).trans_lt (by norm_num))
    have hsplit := (Finset.add_sum_erase Finset.univ (fun y ↦
      (Real.negMulLog ((1 - t) * (qStar y).toReal + t * (W x₀ y).toReal) -
        Real.negMulLog (qStar y).toReal) / t) (Finset.mem_univ y₀)).symm
    have hrem : Crem ≤ ∑ y ∈ Finset.univ.erase y₀,
        (Real.negMulLog ((1 - t) * (qStar y).toReal + t * (W x₀ y).toReal) -
          Real.negMulLog (qStar y).toReal) / t := Finset.sum_le_sum fun y _ ↦ by
      have hconc := Real.concaveOn_negMulLog.2
        (Set.mem_Ici.mpr (ENNReal.toReal_nonneg : 0 ≤ (qStar y).toReal))
        (Set.mem_Ici.mpr (ENNReal.toReal_nonneg : 0 ≤ (W x₀ y).toReal))
        (by linarith [min_le_left (1 / 2) (Real.exp (-Mval) / (W x₀ y₀).toReal)] : 0 ≤ 1 - t)
        ht0.le (by ring : (1 - t) + t = 1)
      simp only [smul_eq_mul] at hconc; exact (le_div_iff₀ ht0).mpr (by linarith)
    have hmain : -(W x₀ y₀).toReal * Real.log (t * (W x₀ y₀).toReal) =
        (Real.negMulLog ((1 - t) * (qStar y₀).toReal + t * (W x₀ y₀).toReal) -
          Real.negMulLog (qStar y₀).toReal) / t := by
      rw [hq0, mul_zero, zero_add, Real.negMulLog_zero, sub_zero,
        Real.negMulLog]; field_simp [ht0.ne']
    have hlog_le : Real.log (t * (W x₀ y₀).toReal) ≤ -Mval := (Real.log_le_log (mul_pos ht0 hw₀)
      ((le_div_iff₀ hw₀).mp (min_le_right _ _))).trans_eq (Real.log_exp _)
    have h1 : (W x₀ y₀).toReal * Mval = |B - Crem| + 1 := mul_div_cancel₀ _ hw₀.ne'
    nlinarith [le_abs_self (B - Crem)]
  refine ⟨hsupp, fun x₀ ↦ ?_⟩
  let u : Y → ℝ := fun y ↦ (qStar y).toReal; let w : Y → ℝ := fun y ↦ (W x₀ y).toReal
  let Lterm : Y → ℝ := fun y ↦ if 0 < u y then -(Real.log (u y) + 1) * (w y - u y) else 0
  have hzero_w : ∀ y, ¬ 0 < u y → u y = 0 ∧ w y = 0 := fun y huy ↦
    ⟨le_antisymm (not_lt.mp huy) ENNReal.toReal_nonneg, by
      by_contra hne; exact huy (hsupp x₀ y (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)))⟩
  have htend_sum : Filter.Tendsto (fun t : ℝ ↦ ∑ y : Y,
      (Real.negMulLog ((1 - t) * u y + t * w y) - Real.negMulLog (u y)) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∑ y : Y, Lterm y)) :=
    tendsto_finset_sum_aux Finset.univ _ Lterm fun y _ ↦ by
      by_cases huy : 0 < u y
      · simp only [Lterm, huy, ↓reduceIte]
        have haff : HasDerivAt (fun t : ℝ ↦ (1 - t) * u y + t * w y) (w y - u y) 0 := by
          have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) * u y) (-u y) 0 := by
            simpa using
              ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id 0)).mul_const (u y)
          simpa [sub_eq_neg_add] using
            h1.fun_add (by simpa using (hasDerivAt_id (0 : ℝ)).mul_const (w y))
        have h0 : (1 - (0 : ℝ)) * u y + 0 * w y = u y := by ring
        convert ((h0.symm ▸ Real.hasDerivAt_negMulLog huy.ne').comp (0 : ℝ)
          haff).tendsto_slope_zero_right using 1
        · ext t; simp [smul_eq_mul, div_eq_inv_mul]
        · ring_nf
      · obtain ⟨hu0, hw0⟩ := hzero_w y huy; simp only [Lterm, huy, ↓reduceIte]
        rw [show (fun t : ℝ ↦
            (Real.negMulLog ((1 - t) * u y + t * w y) - Real.negMulLog (u y)) / t) =
            fun _ ↦ 0 by ext t; simp [hu0, hw0]]; exact tendsto_const_nhds
  have hlim_le : ∑ y : Y, Lterm y ≤
      pmfShannonEntropyReal (W x₀) - pmfShannonEntropyReal qStar + channelCapacityNats W :=
    le_of_tendsto htend_sum (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
                                exact mixture_quotient_bound W hp x₀ ht.1 ht.2)
  have hL_eq : ∑ y : Y, Lterm y =
      (∑ y : Y, -(w y * Real.log (u y))) - pmfShannonEntropyReal qStar := by
    simp_rw [show ∀ y : Y, Lterm y =
        -(w y * Real.log (u y)) - Real.negMulLog (u y) + (u y - w y) from fun y ↦ by
      by_cases huy : 0 < u y
      · simp only [Lterm, huy, ↓reduceIte, Real.negMulLog]; ring
      · obtain ⟨hu0, hw0⟩ := hzero_w y huy; simp [Lterm, hu0, hw0],
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← pmfShannonEntropyReal_def, PMF.sum_toReal_eq_one qStar,
      PMF.sum_toReal_eq_one (W x₀), sub_self, add_zero]
  have hkl : ∑ y : Y, w y * Real.log (w y / u y) =
      (∑ y : Y, -(w y * Real.log (u y))) - pmfShannonEntropyReal (W x₀) := by
    rw [pmfShannonEntropyReal_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hwy : w y = 0; · simp [w, hwy]
    have hw_pos : 0 < w y := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hwy)
    rw [Real.log_div hw_pos.ne' (hsupp x₀ y hw_pos).ne', Real.negMulLog]; dsimp only [w]; ring
  rw [hL_eq] at hlim_le
  change ∑ y : Y, w y * Real.log (w y / u y) ≤ channelCapacityNats W; linarith

/-- **Arimoto's Finite-Blocklength Strong Converse Inequality (1973)**: for any finite DMC `W`,
`s ∈ (0, 1)`, dominating `q`, `M ≥ 1`, and ANY `C : ChannelBlockCode X Y n M`,
`1 - avgBlockError W C ≤ M^(-s) * (max_x arimotoDivSum s W q x)^(n * (1 - s))`. -/
theorem one_sub_avgBlockError_le_arimoto [Fintype X] [Nonempty X]
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (W : DiscreteMemorylessChannel X Y) (q : PMF Y)
    (hq : ∀ x y, 0 < (W x y).toReal → 0 < (q y).toReal)
    {n M : ℕ} (hM : 1 ≤ M) (C : ChannelBlockCode X Y n M) :
    1 - avgBlockError W C ≤
      (M : ℝ) ^ (-s) *
        (Finset.univ.sup' Finset.univ_nonempty (arimotoDivSum s W q)) ^ ((n : ℝ) * (1 - s)) := by
  classical
  have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  let K : ℝ := Finset.univ.sup' Finset.univ_nonempty (arimotoDivSum s W q)
  have hK_nn : 0 ≤ K := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    exact (arimotoDivSum_nonneg s W q x₀).trans
      (Finset.le_sup' (arimotoDivSum s W q) (Finset.mem_univ x₀))
  let Wn : (Fin n → X) → (Fin n → Y) → ℝ := fun x y ↦ (dmcExtend n W x y).toReal
  let Q : (Fin n → Y) → ℝ := fun y ↦ ∏ i : Fin n, (q (y i)).toReal
  have hQ_nn : ∀ y, 0 ≤ Q y := fun _ ↦ Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hQ_sum : ∑ y : Fin n → Y, Q y = 1 :=
    sum_prod_eq_one_aux (fun y ↦ (q y).toReal) (PMF.sum_toReal_eq_one q)
  have hcorrect : 1 - avgBlockError W C =
      (M : ℝ)⁻¹ * ∑ y : Fin n → Y, Wn (C.encoder (C.decoder y)) y := by
    rw [avgBlockError_def, one_sub_div hM_pos.ne', div_eq_inv_mul]; congr 1
    rw [show (M : ℝ) = ∑ _ : Fin M, (1 : ℝ) by simp, ← Finset.sum_sub_distrib]
    trans ∑ m : Fin M, ∑ y : Fin n → Y, if C.decoder y = m then Wn (C.encoder m) y else 0
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← PMF.sum_toReal_eq_one (dmcExtend n W (C.encoder m)), ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ by by_cases h : C.decoder y = m <;> simp [h, Wn]
    · exact sum_indicator_eq_sum_eval C.decoder (fun m y ↦ Wn (C.encoder m) y)
  let f : (Fin n → Y) → ℝ := fun y ↦ Wn (C.encoder (C.decoder y)) y * Q y ^ (-s)
  let g : (Fin n → Y) → ℝ := fun y ↦ Q y ^ s
  have hfg : ∀ y : Fin n → Y, f y * g y = Wn (C.encoder (C.decoder y)) y := fun y ↦ by
    dsimp only [f, g]; by_cases hw : Wn (C.encoder (C.decoder y)) y = 0; · simp [hw]
    have hw_pos : 0 < Wn (C.encoder (C.decoder y)) y :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hw)
    have hQ_pos : 0 < Q y := by
      rw [show Wn (C.encoder (C.decoder y)) y =
        ∏ i : Fin n, (W (C.encoder (C.decoder y) i) (y i)).toReal
        from toReal_dmcExtend_apply n W _ y] at hw_pos
      refine Finset.prod_pos fun i _ ↦ hq (C.encoder (C.decoder y) i) (y i) ?_
      by_contra hle; linarith [Finset.prod_eq_zero
        (f := fun j : Fin n ↦ (W (C.encoder (C.decoder y) j) (y j)).toReal)
        (Finset.mem_univ i) (le_antisymm (not_lt.mp hle) ENNReal.toReal_nonneg)]
    rw [mul_assoc, ← Real.rpow_add hQ_pos, neg_add_cancel, Real.rpow_zero, mul_one]
  have hholder := Real.inner_le_Lp_mul_Lq Finset.univ f g (holderConjugate_arimoto hs)
  simp_rw [hfg] at hholder
  have hg_sum : ∑ y : Fin n → Y, |g y| ^ (1 / s) = 1 := by
    simp_rw [show ∀ y, |g y| ^ (1 / s) = Q y from fun y ↦ by
      rw [abs_of_nonneg (Real.rpow_nonneg (hQ_nn y) _), ← Real.rpow_mul (hQ_nn y),
        mul_one_div_cancel hs.1.ne', Real.rpow_one]]; exact hQ_sum
  have hf_sum_le : ∑ y : Fin n → Y, |f y| ^ (1 / (1 - s)) ≤ (M : ℝ) * K ^ n := by
    simp_rw [show ∀ y, |f y| ^ (1 / (1 - s)) =
        Wn (C.encoder (C.decoder y)) y ^ (1 / (1 - s)) * Q y ^ (-s / (1 - s)) from fun y ↦ by
      rw [abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (hQ_nn y) _)),
        Real.mul_rpow ENNReal.toReal_nonneg (Real.rpow_nonneg (hQ_nn y) _),
        ← Real.rpow_mul (hQ_nn y)]; congr 2; ring]
    rw [← sum_indicator_eq_sum_eval C.decoder
      (fun m y ↦ Wn (C.encoder m) y ^ (1 / (1 - s)) * Q y ^ (-s / (1 - s)))]
    refine (Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun y _ ↦ by
      split_ifs; · exact le_rfl
      exact mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
        (Real.rpow_nonneg (hQ_nn y) _)).trans ?_
    have hcode_le : ∀ x : Fin n → X,
        ∑ y : Fin n → Y, Wn x y ^ (1 / (1 - s)) * Q y ^ (-s / (1 - s)) ≤ K ^ n := fun x ↦ by
      rw [show ∑ y : Fin n → Y, Wn x y ^ (1 / (1 - s)) * Q y ^ (-s / (1 - s)) =
          ∏ i : Fin n, arimotoDivSum s W q (x i) by
        simp_rw [show ∀ y, Wn x y ^ (1 / (1 - s)) * Q y ^ (-s / (1 - s)) =
            ∏ i : Fin n, ((W (x i) (y i)).toReal ^ (1 / (1 - s)) *
              (q (y i)).toReal ^ (-s / (1 - s))) from fun y ↦ by
          rw [show Wn x y = ∏ i : Fin n, (W (x i) (y i)).toReal from toReal_dmcExtend_apply n W x y,
            finset_prod_rpow_nonneg_aux _ (fun _ _ ↦ ENNReal.toReal_nonneg),
            finset_prod_rpow_nonneg_aux _ (fun _ _ ↦ ENNReal.toReal_nonneg),
              ← Finset.prod_mul_distrib]]
        exact (Fintype.prod_sum (fun (i : Fin n) (y_i : Y) ↦
          (W (x i) y_i).toReal ^ (1 / (1 - s)) * (q y_i).toReal ^ (-s / (1 - s)))).symm]
      calc ∏ i : Fin n, arimotoDivSum s W q (x i) ≤ ∏ _ : Fin n, K := by
            gcongr with i
            · intro j _; exact arimotoDivSum_nonneg s W q (x j)
            · exact Finset.le_sup' (arimotoDivSum s W q) (Finset.mem_univ (x i))
        _ = K ^ n := by simp
    calc _ ≤ ∑ _ : Fin M, K ^ n := Finset.sum_le_sum fun m _ ↦ hcode_le (C.encoder m)
      _ = (M : ℝ) * K ^ n := by simp
  rw [hg_sum, one_div_one_div, one_div_one_div, Real.one_rpow, mul_one] at hholder; rw [hcorrect]
  calc (M : ℝ)⁻¹ * ∑ y : Fin n → Y, Wn (C.encoder (C.decoder y)) y
      ≤ (M : ℝ)⁻¹ * ((M : ℝ) * K ^ n) ^ (1 - s) :=
        mul_le_mul_of_nonneg_left (hholder.trans (Real.rpow_le_rpow
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hf_sum_le hs1.le))
          (inv_nonneg.mpr hM_pos.le)
    _ = (M : ℝ) ^ (-s) * K ^ ((n : ℝ) * (1 - s)) := by
        rw [Real.mul_rpow hM_pos.le (pow_nonneg hK_nn n), ← mul_assoc, ← Real.rpow_neg_one (M : ℝ),
          ← Real.rpow_add hM_pos, show (-1 : ℝ) + (1 - s) = -s by ring,
          ← Real.rpow_natCast K n, ← Real.rpow_mul hK_nn]

/-- Derivative of `s ↦ (1 - s) * Real.log (arimotoDivSum s W q x)` at `s = 0` equals
`D(W(· | x) ‖ q)` whenever `q` dominates `W x`. -/
theorem hasDerivAt_arimoto_scaledLog_zero (W : DiscreteMemorylessChannel X Y) (q : PMF Y) (x : X)
    (hq : ∀ y : Y, 0 < (W x y).toReal → 0 < (q y).toReal) :
    HasDerivAt (fun s : ℝ ↦ (1 - s) * Real.log (arimotoDivSum s W q x))
      (∑ y : Y, (W x y).toReal * Real.log ((W x y).toReal / (q y).toReal)) 0 := by
  classical
  let S : Finset Y := Finset.univ.filter fun y ↦ 0 < (W x y).toReal
  let w : Y → ℝ := fun y ↦ (W x y).toReal; let u : Y → ℝ := fun y ↦ (q y).toReal
  have h1s_d : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id 0); rwa [zero_sub] at h
  have hinv_d : HasDerivAt (fun s : ℝ ↦ 1 / (1 - s)) 1 0 := by
    simpa only [one_div, sub_zero, one_pow, div_one, neg_neg] using
      h1s_d.fun_inv (by norm_num : (1 - (0 : ℝ)) ≠ 0)
  have hneg_d : HasDerivAt (fun s : ℝ ↦ -s / (1 - s)) (-1) 0 := by
    have h1 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub hinv_d; rw [zero_sub] at h1
    refine h1.congr_of_eventuallyEq ?_; filter_upwards [Iio_mem_nhds zero_lt_one] with s hs
    have h1s : 1 - s ≠ 0 := (sub_pos.mpr (Set.mem_Iio.mp hs)).ne'; field_simp [h1s]; ring
  have hsum_d : HasDerivAt (fun s : ℝ ↦ ∑ y ∈ S, w y ^ (1 / (1 - s)) * u y ^ (-s / (1 - s)))
      (∑ y ∈ S, w y * Real.log (w y / u y)) 0 := by
    have hterm : ∀ y ∈ S, HasDerivAt (fun s : ℝ ↦ w y ^ (1 / (1 - s)) * u y ^ (-s / (1 - s)))
        (w y * Real.log (w y / u y)) 0 := fun y hy ↦ by
      have hw_pos : 0 < w y := (Finset.mem_filter.mp hy).2; have hu_pos : 0 < u y := hq y hw_pos
      convert (HasDerivAt.const_rpow hw_pos hinv_d).mul
        (HasDerivAt.const_rpow hu_pos hneg_d) using 1
      simp only [sub_zero, div_one, neg_zero, Real.rpow_one, Real.rpow_zero,
        Real.log_div hw_pos.ne' hu_pos.ne']; ring
    simpa using HasDerivAt.fun_sum hterm
  have hev : (fun s : ℝ ↦ arimotoDivSum s W q x) =ᶠ[𝓝 (0 : ℝ)]
      (fun s : ℝ ↦ ∑ y ∈ S, w y ^ (1 / (1 - s)) * u y ^ (-s / (1 - s))) := by
    filter_upwards [Iio_mem_nhds zero_lt_one] with s hs
    have hinv_pos : 0 < 1 / (1 - s) := div_pos zero_lt_one (sub_pos.mpr (Set.mem_Iio.mp hs))
    rw [arimotoDivSum_def]; symm; refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hy
    dsimp only [w]; rw [le_antisymm hy ENNReal.toReal_nonneg, Real.zero_rpow hinv_pos.ne', zero_mul]
  have hlog_d : HasDerivAt (fun s : ℝ ↦ Real.log (arimotoDivSum s W q x))
      (∑ y ∈ S, w y * Real.log (w y / u y)) 0 := by
    have hl := (hsum_d.congr_of_eventuallyEq hev).log
      (by rw [arimotoDivSum_zero]; exact one_ne_zero)
    rwa [arimotoDivSum_zero, div_one] at hl
  have hsum_eq : ∑ y ∈ S, w y * Real.log (w y / u y) =
      ∑ y : Y, (W x y).toReal * Real.log ((W x y).toReal / (q y).toReal) :=
    Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hy
      rw [show w y = 0 from le_antisymm hy ENNReal.toReal_nonneg, zero_mul]
  convert h1s_d.mul hlog_d using 1
  rw [arimotoDivSum_zero, Real.log_one, sub_zero, mul_zero, zero_add, one_mul, hsum_eq]

/-- **Arimoto's Strong Converse Theorem for Finite DMCs**: for every finite DMC `W` and rate
`R > channelCapacityNats W` (in nats), `0 < arimotoExponent W R` and for every `n ≥ 1`, `M ≥ 1`
with `n * R ≤ Real.log M`, and EVERY `C : ChannelBlockCode X Y n M`,
`1 - avgBlockError W C ≤ Real.exp (-(n : ℝ) * arimotoExponent W R)`. -/
theorem arimoto_dmc_strongConverse_exponent [Fintype X] [Nonempty X]
    (W : DiscreteMemorylessChannel X Y) {R : ℝ} (hR : channelCapacityNats W < R) :
    0 < arimotoExponent W R ∧
      ∀ {n M : ℕ}, 1 ≤ n → 1 ≤ M → (n : ℝ) * R ≤ Real.log (M : ℝ) →
        ∀ C : ChannelBlockCode X Y n M,
          1 - avgBlockError W C ≤ Real.exp (-(n : ℝ) * arimotoExponent W R) := by
  obtain ⟨pStar, hpStar⟩ := optimalInputPMFSet_nonempty W; let qStar := dmcOutputPMF pStar W
  obtain ⟨hsupp, hkkt⟩ := klDiv_le_capacityNats_of_mem_optimalInputPMFSet W hpStar
  let ε : ℝ := (R - channelCapacityNats W) / 2; have hε : 0 < ε := by dsimp only [ε]; linarith
  have hdelta : ∀ x : X, ∃ δ : ℝ, 0 < δ ∧
      ∀ s ∈ Set.Ioo (0 : ℝ) δ, (1 - s) * Real.log (arimotoDivSum s W qStar x) < s * (R - ε) := by
    intro x
    have hDx_lt : (∑ y : Y, (W x y).toReal * Real.log ((W x y).toReal / (qStar y).toReal)) <
        R - ε := by have := hkkt x; dsimp only [ε]; linarith
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp ((hasDerivAt_arimoto_scaledLog_zero W qStar
      x (hsupp x)).tendsto_slope_zero_right.eventually (Iio_mem_nhds hDx_lt))
    refine ⟨δ, hδ, fun s hs ↦ ?_⟩
    have hsl : s⁻¹ • ((1 - (0 + s)) * Real.log (arimotoDivSum (0 + s) W qStar x) -
        (1 - 0) * Real.log (arimotoDivSum 0 W qStar x)) < R - ε :=
      hsub ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2, hs.1⟩
    simp only [smul_eq_mul, zero_add, arimotoDivSum_zero, Real.log_one, mul_zero, sub_zero] at hsl
    have hmul := mul_lt_mul_of_pos_left hsl hs.1
    rwa [← mul_assoc, mul_inv_cancel₀ hs.1.ne', one_mul] at hmul
  choose δ hδ_pos hδ_lt using hdelta
  let δmin : ℝ := Finset.univ.inf' Finset.univ_nonempty δ
  have hδmin_pos : 0 < δmin := (Finset.lt_inf'_iff _).mpr fun x _ ↦ hδ_pos x
  let s₀ : ℝ := min (1 / 2) (δmin / 2); have hs₀_pos : 0 < s₀ := lt_min (by norm_num) (by linarith)
  have hs₀_Ioo : s₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs₀_pos, (min_le_left _ _).trans_lt (by norm_num)⟩
  let K : ℝ := Finset.univ.sup' Finset.univ_nonempty (arimotoDivSum s₀ W qStar)
  have hK_lt : (1 - s₀) * Real.log K < s₀ * (R - ε) := by
    obtain ⟨xMax, _, hxMax⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (arimotoDivSum s₀ W qStar)
    rw [show K = arimotoDivSum s₀ W qStar xMax from hxMax]
    exact hδ_lt xMax s₀ ⟨hs₀_pos,
      by linarith [min_le_right (1 / 2) (δmin / 2), Finset.inf'_le δ (Finset.mem_univ xMax)]⟩
  have hE_pos : 0 < arimotoExponent W R :=
    lt_of_lt_of_le (by nlinarith) (le_arimotoExponent W R hs₀_Ioo hsupp)
  refine ⟨hE_pos, fun {n M} hn hM hrate C ↦ ?_⟩
  by_cases hp_le : 1 - avgBlockError W C ≤ 0
  · exact hp_le.trans (Real.exp_pos _).le
  · push Not at hp_le
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have havg_nn : 0 ≤ avgBlockError W C := div_nonneg (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
      (Nat.cast_nonneg _)
    have hlog_nonpos : Real.log (1 - avgBlockError W C) ≤ 0 :=
      Real.log_nonpos hp_le.le (by linarith)
    have hsup_le : arimotoExponent W R ≤ -Real.log (1 - avgBlockError W C) / (n : ℝ) := by
      rw [arimotoExponent_def]; refine csSup_le ⟨0, Or.inl rfl⟩ ?_
      rintro e (rfl | ⟨s, q, hs, hq, rfl⟩)
      · exact div_nonneg (neg_nonneg.mpr hlog_nonpos) hn_pos.le
      · let Kq : ℝ := Finset.univ.sup' Finset.univ_nonempty (arimotoDivSum s W q)
        obtain ⟨x₀⟩ := ‹Nonempty X›
        have hKq_pos : 0 < Kq := lt_of_lt_of_le zero_lt_one
          ((one_le_arimotoDivSum hs W q x₀ (hq x₀)).trans
            (Finset.le_sup' (arimotoDivSum s W q) (Finset.mem_univ x₀)))
        have hbd : 1 - avgBlockError W C ≤
          Real.exp (-(n : ℝ) * (s * R - (1 - s) * Real.log Kq)) := by
          refine (one_sub_avgBlockError_le_arimoto hs W q hq hM C).trans ?_
          rw [Real.rpow_def_of_pos hM_pos, Real.rpow_def_of_pos hKq_pos, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hmul : (n : ℝ) * R * s ≤ Real.log (M : ℝ) * s :=
            mul_le_mul_of_nonneg_right hrate hs.1.le
          nlinarith
        exact (le_div_iff₀ hn_pos).mpr
          (by linarith [(Real.log_le_log hp_le hbd).trans_eq (Real.log_exp _)])
    rw [← Real.exp_log hp_le]
    exact Real.exp_le_exp.mpr (by linarith [(le_div_iff₀ hn_pos).mp hsup_le])

/-- **Asymptotic Strong Converse for Finite DMCs**: for any sequence of block codes operating at
rate `R > channelCapacityNats W` (in nats), `avgBlockError W (C n) → 1` as `n → ∞`. -/
theorem tendsto_avgBlockError_one_of_gt_capacity [Fintype X] [Nonempty X]
    (W : DiscreteMemorylessChannel X Y) {R : ℝ} (hR : channelCapacityNats W < R)
    (M : ℕ → ℕ) (C : ∀ n, ChannelBlockCode X Y n (M n))
    (hM : ∀ n : ℕ, 1 ≤ n → 1 ≤ M n)
    (hrate : ∀ n : ℕ, 1 ≤ n → (n : ℝ) * R ≤ Real.log (M n : ℝ)) :
    Filter.Tendsto (fun n : ℕ ↦ avgBlockError W (C n)) Filter.atTop (𝓝 1) := by
  obtain ⟨hE_pos, hbound⟩ := arimoto_dmc_strongConverse_exponent W hR
  have hlow : Filter.Tendsto (fun n : ℕ ↦ 1 - Real.exp (-(n : ℝ) * arimotoExponent W R))
      Filter.atTop (𝓝 1) := by
    have hprod : Filter.Tendsto (fun n : ℕ ↦ -(n : ℝ) * arimotoExponent W R)
        Filter.atTop Filter.atBot := by
      simpa only [Function.comp_def, neg_mul] using Filter.tendsto_neg_atTop_atBot.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hE_pos)
    simpa using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp hprod)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    linarith [hbound hn (hM n hn) (hrate n hn) (C n)]
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    exact avgBlockError_le_one (hM n hn) W (C n)
end Arimoto

/-! ### Section 4: MacWilliams–Krawtchouk Identity and Classical Linear-Code Bounds -/
/-- **MacWilliams Polynomial and Krawtchouk Weight-Distribution Identity**: for any linear code
`C : TauCeti.LinearCode 𝔽 ι` over a finite field `𝔽` and any characteristic-zero field `K`,
the weight enumerator and weight distributions of `C.euclideanDual` are determined by those of `C`
via the MacWilliams transform and Krawtchouk polynomials. -/
theorem macWilliams_krawtchouk_identity
    {ι 𝔽 K : Type*} [Fintype ι] [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]
    [Field K] [CharZero K] (C : TauCeti.LinearCode 𝔽 ι) :
    (∀ X Y : K,
      MvPolynomial.aeval ![X, Y] (C.euclideanDual : Set (ι → 𝔽)).weightEnumerator =
        (Nat.card C : K)⁻¹ *
          MvPolynomial.aeval ![X + ((Fintype.card 𝔽 : K) - 1) * Y, X - Y]
            (C : Set (ι → 𝔽)).weightEnumerator) ∧
    (∀ w : ℕ,
      ((C.euclideanDual : Set (ι → 𝔽)).weightDistribution w : K) =
        (Nat.card C : K)⁻¹ *
          ∑ j ∈ Finset.range (Fintype.card ι + 1),
            ((C : Set (ι → 𝔽)).weightDistribution j : K) *
              (TauCeti.krawtchouk (Fintype.card 𝔽) (Fintype.card ι) w j : K)) := by
  have hne : (Nat.card C : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.card_pos_iff.mpr ⟨⟨0, C.zero_mem⟩, inferInstance⟩).ne'
  refine ⟨fun X Y ↦ ?_, fun w ↦ ?_⟩
  · have h := Submodule.aeval_weightEnumerator_euclideanDual (A := K) C X Y
    rw [Algebra.smul_def, map_inv₀, map_natCast, Nat.card_eq_fintype_card (α := 𝔽)] at h; exact h
  · have hz := congrArg (Int.cast (R := K))
      (TauCeti.natCard_mul_weightDistribution_euclideanDual w C)
    rw [Nat.card_eq_fintype_card (α := 𝔽)] at hz
    simp only [Int.cast_mul, Int.cast_natCast, Int.cast_sum] at hz
    exact (eq_inv_mul_iff_mul_eq₀ hne).mpr hz

/-- **Singleton, Plotkin, and Griesmer Bounds for Linear Codes**: every nonzero linear code
`C : TauCeti.LinearCode 𝔽 ι` satisfies the Singleton, $q$-ary Plotkin, and Griesmer bounds. -/
theorem linearCode_singleton_plotkin_griesmer_bounds
    {ι 𝔽 : Type*} [Fintype ι] [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]
    {C : TauCeti.LinearCode 𝔽 ι} (hC : C ≠ ⊥) :
    (Module.finrank 𝔽 C + (C : Set (ι → 𝔽)).hammingMinDist ≤ Fintype.card ι + 1) ∧
    (Fintype.card 𝔽 * (C : Set (ι → 𝔽)).hammingMinDist * Nat.card C * (Nat.card C - 1) ≤
      Fintype.card ι * (Fintype.card 𝔽 - 1) * Nat.card C ^ 2) ∧
    (TauCeti.griesmerBound (Fintype.card 𝔽) (Module.finrank 𝔽 C)
      (C : Set (ι → 𝔽)).hammingMinDist ≤ Fintype.card ι) :=
  ⟨TauCeti.finrank_add_hammingMinDist_le_card_add_one hC,
    TauCeti.plotkin_mul_le (C : Set (ι → 𝔽)), TauCeti.griesmerBound_le_card hC⟩

/-! ### Section 5: Ahlswede–Cai–Li–Yeung Linear Multicast & Koetter–Médard Transfer Matrix -/
/-- **Koetter–Médard sink transfer matrix** at sink `t` induced by local coding coefficients `θ`
and `M` incoming wires `wires` into `t`. -/
def sinkTransferMatrix {V R : Type*} [Fintype V] [CommSemiring R]
    {c : V → V → ℕ} {s : V} {M : ℕ} (hc : IsAcyclicCapacity c)
    (θ : RLNCVar c s M → R) (t : V) (wires : Fin M → Σ w : V, Fin (c w t)) :
    Matrix (Fin M) (Fin M) R :=
  Matrix.of fun m k ↦ rlncTransfer hc θ (wires k).1 t m (wires k).2

/-- Definitional unfolding of `sinkTransferMatrix`. -/
theorem sinkTransferMatrix_def {V R : Type*} [Fintype V] [CommSemiring R]
    {c : V → V → ℕ} {s : V} {M : ℕ} (hc : IsAcyclicCapacity c)
    (θ : RLNCVar c s M → R) (t : V) (wires : Fin M → Σ w : V, Fin (c w t)) :
    sinkTransferMatrix hc θ t wires =
      Matrix.of fun m k ↦ rlncTransfer hc θ (wires k).1 t m (wires k).2 := by rfl

/-- Entrywise evaluation of `sinkTransferMatrix`. -/
@[simp] theorem sinkTransferMatrix_apply {V R : Type*} [Fintype V] [CommSemiring R]
    {c : V → V → ℕ} {s : V} {M : ℕ} (hc : IsAcyclicCapacity c)
    (θ : RLNCVar c s M → R) (t : V) (wires : Fin M → Σ w : V, Fin (c w t)) (m k : Fin M) :
    sinkTransferMatrix hc θ t wires m k = rlncTransfer hc θ (wires k).1 t m (wires k).2 := by rfl

/-- Applying the transpose of `sinkTransferMatrix` to a source vector `x : Fin M → R` reproduces
the exact symbols received on the `M` selected incoming wires at sink `t`. -/
theorem mulVec_transpose_sinkTransferMatrix {V R : Type*} [Fintype V] [CommSemiring R]
    {c : V → V → ℕ} {s : V} {M : ℕ} (hc : IsAcyclicCapacity c)
    (θ : RLNCVar c s M → R) (t : V) (wires : Fin M → Σ w : V, Fin (c w t))
    (x : Fin M → R) (k : Fin M) :
    (sinkTransferMatrix hc θ t wires)ᵀ.mulVec x k =
      evalEdgeMsg hc (rlncLocalScheme θ) x (wires k).1 t (wires k).2 := by
  rw [evalEdgeMsg_rlncLocalScheme_eq, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun m _ ↦ by simp [sinkTransferMatrix_apply, mul_comm]

/-- **Koetter–Médard Algebraic Decoding Characterization**: over any field `F`, a linear network
code `rlncLocalScheme θ` decodes at sink `t` iff there exist `M` incoming wires at `t` whose
`sinkTransferMatrix` has unit determinant. -/
theorem decodesAt_rlncLocalScheme_iff_exists_isUnit_det_sinkTransferMatrix
    {V F : Type*} [Fintype V] [Field F] {c : V → V → ℕ} {s t : V} {M : ℕ}
    (hc : IsAcyclicCapacity c) (θ : RLNCVar c s M → F) :
    DecodesAt hc (rlncLocalScheme θ) t ↔
      ∃ wires : Fin M → Σ w : V, Fin (c w t), IsUnit (sinkTransferMatrix hc θ t wires).det := by
  classical
  refine ⟨fun hdec ↦ ?_,
    fun ⟨wires, hdet⟩ ↦ decodesAt_rlncLocalScheme_of_isUnit_det hc θ wires hdet⟩
  let v : (Σ w : V, Fin (c w t)) → (Fin M → F) := fun p m ↦ rlncTransfer hc θ p.1 t m p.2
  have hpi : ∀ u : Fin M → F, u = ∑ m : Fin M, u m • Pi.single m (1 : F) := fun u ↦ by
    ext m; simp [Finset.sum_apply, Pi.single_apply]
  have hspan : Submodule.span F (Set.range v) = ⊤ := by
    by_contra hne; let S := Submodule.span F (Set.range v)
    obtain ⟨y, hy⟩ : ∃ y : Fin M → F, y ∉ S := by
      by_contra hall; push Not at hall; exact hne (eq_top_iff.mpr fun u _ ↦ hall u)
    have hy_q : Submodule.mkQ S y ≠ 0 := fun h0 ↦ hy ((Submodule.Quotient.mk_eq_zero S).mp h0)
    let bq := Module.Basis.ofVectorSpace F ((Fin M → F) ⧸ S)
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, bq.repr (Submodule.mkQ S y) i₀ ≠ 0 := by
      by_contra h0; push Not at h0
      exact hy_q (bq.repr.injective (by ext i; rw [h0 i, map_zero, Finsupp.zero_apply]))
    let φ : (Fin M → F) →ₗ[F] F := (bq.coord i₀).comp (Submodule.mkQ S)
    have hφ_ne : φ ≠ 0 := fun h0 ↦
      hi₀ (by simpa [φ, Module.Basis.coord_apply] using congrArg (· y) h0)
    let x : Fin M → F := fun m ↦ φ (Pi.single m 1)
    have hx_ne : x ≠ 0 := fun hx0 ↦ hφ_ne <| LinearMap.ext fun u ↦ by
      rw [hpi u, map_sum]; simp only [LinearMap.map_smul, smul_eq_mul, LinearMap.zero_apply]
      exact Finset.sum_eq_zero fun m _ ↦ by simp [x, congr_fun hx0 m]
    have hrec_eq : receivedAt hc (rlncLocalScheme θ) t x =
      receivedAt hc (rlncLocalScheme θ) t 0 := by
      ext w j; rw [receivedAt_apply, receivedAt_apply, evalEdgeMsg_rlncLocalScheme_eq,
        evalEdgeMsg_rlncLocalScheme_eq]; simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
      have hφv : φ (v ⟨w, j⟩) = 0 := by
        simp [φ, (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span ⟨⟨w, j⟩, rfl⟩)]
      rw [hpi (v ⟨w, j⟩), map_sum] at hφv
      simp only [LinearMap.map_smul, smul_eq_mul] at hφv; simpa [x, v, mul_comm] using hφv
    exact hx_ne (decodesAt_iff.mp hdec hrec_eq)
  obtain ⟨s₀, hs₀_sub, hs₀_span, hs₀_li⟩ := exists_linearIndependent F (Set.range v)
  rw [hspan] at hs₀_span
  let b := Module.Basis.mk hs₀_li (by rw [Subtype.range_coe, hs₀_span])
  have : Fintype s₀ := Set.Finite.fintype (Set.Finite.subset (Set.finite_range v) hs₀_sub)
  have hcard : Fintype.card s₀ = M := by
    have h1 := Module.finrank_eq_card_basis b; rw [Module.finrank_fin_fun] at h1; exact h1.symm
  let e : Fin M ≃ s₀ := (Fintype.equivFinOfCardEq hcard).symm
  choose wires hwires using fun k : Fin M ↦ hs₀_sub (e k).2
  refine ⟨wires, (Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.linearIndependent_col_iff_isUnit).mp
    ?_)⟩
  rw [show (sinkTransferMatrix hc θ t wires).col = fun k ↦ (e k).1 by
    ext k m; simpa [v, sinkTransferMatrix_apply, Matrix.col_apply] using congr_fun (hwires k) m]
  exact hs₀_li.comp e e.injective

/-- **Ahlswede–Cai–Li–Yeung Linear Multicast Max-Flow Min-Cut Theorem (Koetter–Médard Form)**:
over any finite field `F` with `T.card < Fintype.card F`, an acyclic capacitated network `(V, c)`
admits a linear multicast code from `s` to `T` at rate `M` whose Koetter–Médard sink transfer
matrix at every `t ∈ T` is nonsingular (`IsUnit det`) iff `M ≤ multicastMinCut c s T hT`. -/
theorem ahlswedeLiYeung_linearMulticast_maxFlow
    {V F : Type*} [Fintype V] [Field F] [Fintype F] {c : V → V → ℕ} {s : V} {M : ℕ} {T : Finset V}
    (hT : T.Nonempty) (hsT : ∀ t ∈ T, s ≠ t)
    (hc : IsAcyclicCapacity c) (hF : T.card < Fintype.card F) :
    (∃ θ : RLNCVar c s M → F,
      IsMulticastScheme hc (rlncLocalScheme θ) T ∧
      ∀ t ∈ T, ∃ wires : Fin M → Σ w : V, Fin (c w t),
        IsUnit (sinkTransferMatrix hc θ t wires).det) ↔
      M ≤ multicastMinCut c s T hT := by
  rw [← PaperLib.InformationTheory.NetworkInformation.linearNetworkCoding_multicast_minCut
    (F := F) hT hsT hc hF]
  refine ⟨fun ⟨θ, hM, _⟩ ↦ ⟨θ, hM⟩, fun ⟨θ, hM⟩ ↦ ⟨θ, hM, fun t ht ↦ ?_⟩⟩
  exact (decodesAt_rlncLocalScheme_iff_exists_isUnit_det_sinkTransferMatrix hc θ).mp
    (isMulticastScheme_iff.mp hM t ht)

/-! ### Section 6: Concrete Non-Vacuity Witnesses -/
/-- Binary symmetric channel `BSC(ε)` with crossover probability `ε ∈ [0, 1]`. -/
def bscChannel (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : DiscreteMemorylessChannel Bool Bool :=
  fun x ↦ PMF.ofFintype (fun y : Bool ↦ ENNReal.ofReal (if y = x then 1 - ε else ε)) (by
    cases x <;> simp [← ENNReal.ofReal_add, hε0, sub_nonneg.mpr hε1])

/-- Real-valued transition probability of `bscChannel`. -/
@[simp] theorem toReal_bscChannel_apply (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x y : Bool) :
    (bscChannel ε hε0 hε1 x y).toReal = if y = x then 1 - ε else ε := by
  simp only [bscChannel, PMF.ofFintype_apply]
  split_ifs <;> [exact ENNReal.toReal_ofReal (sub_nonneg.mpr hε1); exact ENNReal.toReal_ofReal hε0]

/-- Concrete non-vacuity witness on `BSC(1/4)`: its capacity in nats satisfies
`0 < channelCapacityNats W < Real.log 2`, simultaneously activating both
`shannonDMC_gallagerRandomCoding_exponent` and `arimoto_dmc_strongConverse_exponent`. -/
theorem witness_bsc_quarter_shannon_arimoto :
    let W := bscChannel (1 / 4) (by norm_num) (by norm_num)
    let Cnats := channelCapacityNats W
    0 < Cnats ∧ Cnats < Real.log 2 ∧
    (∃ p ∈ optimalInputPMFSet W,
      0 < gallagerRandomCodingExp W p (Cnats / 2) ∧
      ∀ {n M : ℕ}, 1 ≤ n → 1 ≤ M → Real.log (M : ℝ) ≤ (n : ℝ) * (Cnats / 2) →
        ∃ C : ChannelBlockCode Bool Bool n M,
          avgBlockError W C ≤ Real.exp (-(n : ℝ) * gallagerRandomCodingExp W p (Cnats / 2))) ∧
    (0 < arimotoExponent W (Real.log 2) ∧
      ∀ {n M : ℕ}, 1 ≤ n → 1 ≤ M → (n : ℝ) * Real.log 2 ≤ Real.log (M : ℝ) →
        ∀ C : ChannelBlockCode Bool Bool n M,
          1 - avgBlockError W C ≤ Real.exp (-(n : ℝ) * arimotoExponent W (Real.log 2))) := by
  dsimp only; let W := bscChannel (1 / 4) (by norm_num) (by norm_num)
  have hH_sym : pmfShannonEntropyReal (W true) = pmfShannonEntropyReal (W false) := by
    simp [pmfShannonEntropyReal_def, W, add_comm]
  have hH_lt : pmfShannonEntropyReal (W false) < Real.log 2 := by
    refine lt_of_le_of_ne (by simpa using pmfShannonEntropyReal_le_log_card (W false)) fun heq ↦ ?_
    have hunif : W false = PMF.uniformFintype Bool :=
      (pmfShannonEntropyReal_eq_log_card_iff (W false)).mp (by simpa using heq)
    have hval := congrArg (fun p : PMF Bool ↦ (p false).toReal) hunif
    simp only [W, toReal_bscChannel_apply, ↓reduceIte, PMF.uniformFintype_apply,
      Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at hval
    norm_num at hval
  have hH_pos : 0 < pmfShannonEntropyReal (W false) := by
    refine lt_of_le_of_ne (pmfShannonEntropyReal_nonneg _) fun heq ↦ ?_
    obtain ⟨b, hb⟩ := (pmfShannonEntropyReal_eq_zero_iff (W false)).mp heq.symm
    have hval := congrArg (fun p : PMF Bool ↦ (p (!b)).toReal) hb
    cases b <;> simp [W] at hval; norm_num at hval
  have hcond_const : ∀ p : PMF Bool,
      ∑ x : Bool, (p x).toReal * pmfShannonEntropyReal (W x) = pmfShannonEntropyReal (W false) :=
    fun p ↦ by
      simp_rw [Fintype.sum_bool, hH_sym, ← add_mul]
      rw [show (p true).toReal + (p false).toReal = 1 by
        simpa [Fintype.sum_bool] using PMF.sum_toReal_eq_one p, one_mul]
  have hcap_le : channelCapacityNats W ≤ Real.log 2 - pmfShannonEntropyReal (W false) := by
    rw [channelCapacityNats_def]
    refine csSup_le ⟨channelMutualInfoNats (PMF.uniformFintype Bool) W, ⟨_, rfl⟩⟩ ?_
    rintro _ ⟨p, rfl⟩; dsimp only; rw [channelMutualInfoNats_def, hcond_const p]
    have hle : pmfShannonEntropyReal (dmcOutputPMF p W) ≤ Real.log 2 := by
      simpa using pmfShannonEntropyReal_le_log_card (dmcOutputPMF p W)
    linarith
  have hout_unif : dmcOutputPMF (PMF.uniformFintype Bool) W = PMF.uniformFintype Bool := by
    ext y; exact (ENNReal.toReal_eq_toReal_iff' ((dmcOutputPMF _ W).apply_ne_top y)
      ((PMF.uniformFintype Bool).apply_ne_top y)).mp (by
        rw [toReal_dmcOutputPMF_apply]
        cases y <;> simp [W, PMF.uniformFintype_apply, ENNReal.toReal_inv] <;> norm_num)
  have hcap_ge : Real.log 2 - pmfShannonEntropyReal (W false) ≤ channelCapacityNats W := by
    have hI : channelMutualInfoNats (PMF.uniformFintype Bool) W =
        Real.log 2 - pmfShannonEntropyReal (W false) := by
      rw [channelMutualInfoNats_def, hout_unif, hcond_const]
      have h1 := (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Bool)).mpr rfl
      rw [Fintype.card_bool, Nat.cast_ofNat] at h1; rw [h1]
    exact hI ▸ channelMutualInfoNats_le_channelCapacityNats (PMF.uniformFintype Bool) W
  exact ⟨by linarith, by linarith, shannonDMC_gallagerRandomCoding_exponent W (by linarith),
    arimoto_dmc_strongConverse_exponent W (by linarith)⟩

/-- Concrete non-vacuity and sharpness witness on the ternary `[4, 2, 3]_3` tetracode: it achieves
simultaneous Singleton, Plotkin, and Griesmer equality while satisfying
`macWilliams_krawtchouk_identity` and `linearCode_singleton_plotkin_griesmer_bounds`. -/
theorem witness_tetracode_macWilliams_bounds :
    TauCeti.tetracode ≠ ⊥ ∧
    Module.finrank (ZMod 3) TauCeti.tetracode +
      (TauCeti.tetracode : Set (Fin 4 → ZMod 3)).hammingMinDist = Fintype.card (Fin 4) + 1 ∧
    (Fintype.card (ZMod 3) - 1) * Fintype.card (Fin 4) <
      Fintype.card (ZMod 3) * (TauCeti.tetracode : Set (Fin 4 → ZMod 3)).hammingMinDist ∧
    Nat.card (TauCeti.tetracode : Set (Fin 4 → ZMod 3)) =
      (Fintype.card (ZMod 3) * (TauCeti.tetracode : Set (Fin 4 → ZMod 3)).hammingMinDist) /
        (Fintype.card (ZMod 3) * (TauCeti.tetracode : Set (Fin 4 → ZMod 3)).hammingMinDist -
          (Fintype.card (ZMod 3) - 1) * Fintype.card (Fin 4)) ∧
    TauCeti.griesmerBound (Fintype.card (ZMod 3)) (Module.finrank (ZMod 3) TauCeti.tetracode)
      (TauCeti.tetracode : Set (Fin 4 → ZMod 3)).hammingMinDist = Fintype.card (Fin 4) ∧
    (∀ w : ℕ, ((TauCeti.tetracode.euclideanDual : Set (Fin 4 → ZMod 3)).weightDistribution w : ℚ) =
      (Nat.card TauCeti.tetracode : ℚ)⁻¹ *
        ∑ j ∈ Finset.range (Fintype.card (Fin 4) + 1),
          ((TauCeti.tetracode : Set (Fin 4 → ZMod 3)).weightDistribution j : ℚ) *
            (TauCeti.krawtchouk (Fintype.card (ZMod 3)) (Fintype.card (Fin 4)) w j : ℚ)) :=
  ⟨TauCeti.griesmerBound_tetracode.1,
    by rw [TauCeti.finrank_tetracode, TauCeti.hammingMinDist_tetracode]; decide,
    TauCeti.plotkin_tetracode_eq.1, TauCeti.plotkin_tetracode_eq.2,
    TauCeti.griesmerBound_tetracode.2,
    (macWilliams_krawtchouk_identity (K := ℚ) TauCeti.tetracode).2⟩

/-- Concrete non-vacuity and sharpness witness for `ahlswedeLiYeung_linearMulticast_maxFlow` on
the butterfly network over `ZMod 3`. -/
theorem witness_butterfly_ahlswedeLiYeung_zmod3 :
    (∃ θ : RLNCVar butterflyCap 0 2 → ZMod 3,
      IsMulticastScheme isAcyclicCapacity_butterflyCap (rlncLocalScheme θ)
        ({5, 6} : Finset (Fin 7)) ∧
      ∀ t ∈ ({5, 6} : Finset (Fin 7)),
        ∃ wires : Fin 2 → Σ w : Fin 7, Fin (butterflyCap w t),
          IsUnit (sinkTransferMatrix isAcyclicCapacity_butterflyCap θ t wires).det) ∧
    ¬ ∃ θ : RLNCVar butterflyCap 0 3 → ZMod 3,
      IsMulticastScheme isAcyclicCapacity_butterflyCap (rlncLocalScheme θ)
        ({5, 6} : Finset (Fin 7)) ∧
      ∀ t ∈ ({5, 6} : Finset (Fin 7)),
        ∃ wires : Fin 3 → Σ w : Fin 7, Fin (butterflyCap w t),
          IsUnit (sinkTransferMatrix isAcyclicCapacity_butterflyCap θ t wires).det := by
  have hT : ({5, 6} : Finset (Fin 7)).Nonempty := by decide
  have hsT : ∀ t ∈ ({5, 6} : Finset (Fin 7)), (0 : Fin 7) ≠ t := by decide
  have hF : ({5, 6} : Finset (Fin 7)).card < Fintype.card (ZMod 3) := by decide
  rw [ahlswedeLiYeung_linearMulticast_maxFlow hT hsT isAcyclicCapacity_butterflyCap hF,
    ahlswedeLiYeung_linearMulticast_maxFlow hT hsT isAcyclicCapacity_butterflyCap hF,
    multicastMinCut_butterflyCap_eq_two]; decide
end Optimization.ADMMMultilinearNetCode
