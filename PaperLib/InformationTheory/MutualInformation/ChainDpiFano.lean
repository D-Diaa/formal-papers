/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.RateDistortion.Defs
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Probability.Independence.Conditional

import PaperLib.InformationTheory.ChannelCapacity.Converse
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Discrete Mutual Information, Chain Rules, Markov Data Processing, and Fano's Inequality

Natural-base and base-2 discrete Shannon entropy, conditional entropy, mutual information
$I(X; Y) = D_{\mathrm{KL}}(P_{XY} \Vert P_X \otimes P_Y)$, and conditional mutual information
$I(X; Y \mid Z)$ for finite-valued random variables on `P : PMF Ω`, proved under standard
Lean axioms.

## Main definitions

* `PaperLib.InformationTheory.MutualInfoChain.discreteEntropy`,
  `PaperLib.InformationTheory.MutualInfoChain.discreteCondEntropy`,
  `PaperLib.InformationTheory.MutualInfoChain.discreteMutualInfo`,
  `PaperLib.InformationTheory.MutualInfoChain.discreteCondMutualInfo`,
  `PaperLib.InformationTheory.MutualInfoChain.discreteErrorProb`: discrete information functionals
  and estimation error probability.
* `PaperLib.InformationTheory.MutualInfoChain.IsMarkovTriple`: discrete Markov chain triple
  $X \to Y \to Z$.

## Main results

* KL/independence bridges, entropy and mutual-information chain rules, Markov data processing
  inequality, input concavity and channel convexity, memoryless tensorization, product
  superadditivity, and sharp/weakened Fano bounds.

## References

* C. E. Shannon, *A Mathematical Theory of Communication* (1948), *The Bell System Technical
  Journal* 27, no. 3, 379–423, doi:10.1002/j.1538-7305.1948.tb01338.x.
* T. S. Han and S. Verdú, *Generalizing the Fano inequality* (1994), *IEEE Transactions on
  Information Theory* 40, no. 4, 1247–1251, doi:10.1109/18.335943.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory* (2006), 2nd ed.,
  Wiley-Interscience, Hoboken, NJ, doi:10.1002/047174882x, ISBN 978-0-471-24195-9.
* I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*
  (2011), 2nd ed., Cambridge University Press, ISBN 978-0-521-19681-9.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace PaperLib.InformationTheory.MutualInfoChain

private abbrev TopMeasChain (α : Type*) := α

private instance instMeasurableSpaceTopMeasChain (α : Type*) :
    MeasurableSpace (TopMeasChain α) := ⊤

private instance instMeasurableSingletonClassTopMeasChain (α : Type*) :
    MeasurableSingletonClass (TopMeasChain α) := ⟨fun _ ↦ trivial⟩

private abbrev toTopPMFChain {Ω : Type*} (P : PMF Ω) : PMF (TopMeasChain Ω) := P

private abbrev toTopRVChain {Ω α : Type*} (X : Ω → α) : TopMeasChain Ω → TopMeasChain α := X

private lemma log_two_pos_chain : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma pmf_map_prod_fst {Ω α β : Type*} (P : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    (P.map fun ω ↦ (X ω, Y ω)).map Prod.fst = P.map X := by rw [PMF.map_comp]; rfl

private lemma pmf_map_prod_snd {Ω α β : Type*} (P : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    (P.map fun ω ↦ (X ω, Y ω)).map Prod.snd = P.map Y := by rw [PMF.map_comp]; rfl

private lemma pmf_map_prod_fst_toReal {Ω α β : Type*} [Fintype β] (P : PMF Ω) (X : Ω → α)
    (Y : Ω → β) (x : α) : (P.map X x).toReal =
      ∑ y : β, ((P.map fun ω ↦ (X ω, Y ω)) (x, y)).toReal := by
  rw [← pmf_map_prod_fst P X Y, PMF.map_fst_apply_fintype,
    ENNReal.toReal_sum fun y _ ↦ (P.map _).apply_ne_top (x, y)]

private lemma pmf_map_prod_snd_toReal {Ω α β : Type*} [Fintype α] (P : PMF Ω) (X : Ω → α)
    (Y : Ω → β) (y : β) : (P.map Y y).toReal =
      ∑ x : α, ((P.map fun ω ↦ (X ω, Y ω)) (x, y)).toReal := by
  rw [← pmf_map_prod_snd P X Y, PMF.map_snd_apply_fintype,
    ENNReal.toReal_sum fun x _ ↦ (P.map _).apply_ne_top (x, y)]

private lemma pmf_map_toMeasure_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (q : PMF (α × β)) : q.toMeasure.fst = (q.map Prod.fst).toMeasure :=
  PMF.toMeasure_map Prod.fst q measurable_fst

private lemma pmf_map_toMeasure_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (q : PMF (α × β)) : q.toMeasure.snd = (q.map Prod.snd).toMeasure :=
  PMF.toMeasure_map Prod.snd q measurable_snd

private lemma pmfShannonEntropyReal_pi {ι : Type*} [DecidableEq ι] [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i)) :
    pmfShannonEntropyReal (PMF.pi p) = ∑ i : ι, pmfShannonEntropyReal (p i) := by
  have h := congrArg (Real.log 2 * ·) (pmfEntropyBase_pi 2 p)
  simp only [pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def, Finset.mul_sum,
    mul_div_cancel₀ _ log_two_pos_chain.ne'] at h; exact h

private lemma measure_prod_eq_of_singleton {α β : Type*} [Finite α] [Finite β]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSingletonClass β] {μ ν : Measure (α × β)}
    (h : ∀ x y, μ {(x, y)} = ν {(x, y)}) : μ = ν := by
  ext s _; rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
  exact Finset.sum_congr rfl fun ⟨x, y⟩ _ ↦ h x y

private lemma toMeasure_real_preimage_singleton {Ω' α' : Type*} [MeasurableSpace Ω']
    [MeasurableSpace α'] [MeasurableSingletonClass α'] (P : PMF Ω') (f : Ω' → α')
    (hf : Measurable f) (a : α') : P.toMeasure.real (f ⁻¹' {a}) = (P.map f a).toReal := by
  rw [Measure.real, ← Measure.map_apply hf (measurableSet_singleton a), PMF.toMeasure_map f P hf,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]

/-! ### 1. Core Discrete Entropy, Conditional Entropy, and Mutual Information -/

section CoreDefinitions

variable {Ω α β γ δ : Type*}

/-- Natural-base Shannon entropy $H(X)$ (in nats) of `X : Ω → α` under `P : PMF Ω`. -/
@[expose] def discreteEntropy [Fintype α] (P : PMF Ω) (X : Ω → α) : ℝ :=
  pmfShannonEntropyReal (P.map X)

/-- Definitional unfolding of `discreteEntropy`. -/
lemma discreteEntropy_def [Fintype α] (P : PMF Ω) (X : Ω → α) :
    discreteEntropy P X = pmfShannonEntropyReal (P.map X) := rfl

/-- Explicit finite-sum formula for `discreteEntropy P X`. -/
theorem discreteEntropy_apply [Fintype α] (P : PMF Ω) (X : Ω → α) :
    discreteEntropy P X = ∑ x : α, Real.negMulLog (P.map X x).toReal := by
  rw [discreteEntropy_def, pmfShannonEntropyReal_def]

/-- Entropy under a point-mass `PMF.pure ω₀` vanishes. -/
@[simp, grind =] theorem discreteEntropy_pure [Fintype α] (ω₀ : Ω) (X : Ω → α) :
    discreteEntropy (PMF.pure ω₀) X = 0 := by
  rw [discreteEntropy_def, PMF.pure_map, pmfShannonEntropyReal_pure]

/-- Entropy of a constant random variable vanishes. -/
@[simp] theorem discreteEntropy_const [Fintype α] (P : PMF Ω) (c : α) :
    discreteEntropy P (fun _ : Ω ↦ c) = 0 := by
  rw [discreteEntropy_def]; exact (PMF.map_const P c).symm ▸ pmfShannonEntropyReal_pure c

/-- Entropy vanishes for random variables valued in a `Subsingleton`. -/
@[simp, grind =] theorem discreteEntropy_of_subsingleton [Fintype α] [Subsingleton α]
    (P : PMF Ω) (X : Ω → α) : discreteEntropy P X = 0 := by
  obtain ⟨ω₀, _⟩ := P.support_nonempty
  rw [show X = fun _ ↦ X ω₀ from funext fun _ ↦ Subsingleton.elim _ _, discreteEntropy_const]

/-- Nonnegativity of `discreteEntropy`. -/
theorem discreteEntropy_nonneg [Fintype α] (P : PMF Ω) (X : Ω → α) :
    0 ≤ discreteEntropy P X := pmfShannonEntropyReal_nonneg _

/-- Alphabet-cardinality upper bound $H(X) \le \log \lvert \alpha \rvert$. -/
theorem discreteEntropy_le_log_card [Fintype α] (P : PMF Ω) (X : Ω → α) :
    discreteEntropy P X ≤ Real.log (Fintype.card α) := pmfShannonEntropyReal_le_log_card _

/-- Bridge between `discreteEntropy` and `shannonEntropyRVReal`. -/
theorem discreteEntropy_eq_shannonEntropyRVReal [Fintype α] [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] (P : PMF Ω) (X : Ω → α) (hX : Measurable X) :
    discreteEntropy P X = shannonEntropyRVReal X P.toMeasure := by
  rw [discreteEntropy_def, shannonEntropyRVReal_def, PMF.toMeasure_map X P hX,
    shannonEntropyReal_toMeasure]

private lemma discreteEntropy_eq_top [Fintype α] (P : PMF Ω) (X : Ω → α) :
    discreteEntropy P X = shannonEntropyRVReal (toTopRVChain X) (toTopPMFChain P).toMeasure :=
  discreteEntropy_eq_shannonEntropyRVReal (toTopPMFChain P) (toTopRVChain X) measurable_from_top

private lemma discreteEntropy_prod_eq_top [Fintype α] [Fintype β] (P : PMF Ω) (X : Ω → α)
    (Y : Ω → β) : discreteEntropy P (fun ω ↦ (X ω, Y ω)) = shannonEntropyRVReal
      (fun ω ↦ (toTopRVChain X ω, toTopRVChain Y ω)) (toTopPMFChain P).toMeasure :=
  discreteEntropy_eq_shannonEntropyRVReal (toTopPMFChain P) _ measurable_from_top

/-- Equivalence invariance of `discreteEntropy`. -/
theorem discreteEntropy_comp_equiv [Fintype α] [Fintype β] (P : PMF Ω) (e : α ≃ β) (X : Ω → α) :
    discreteEntropy P (e ∘ X) = discreteEntropy P X := by
  rw [discreteEntropy_def, discreteEntropy_def, ← PMF.map_comp,
    pmfShannonEntropyReal_map_of_injective _ e.injective]

/-- Deterministic post-processing cannot increase `discreteEntropy`. -/
theorem discreteEntropy_comp_le [Fintype α] [Fintype β] (P : PMF Ω) (g : α → β) (X : Ω → α) :
    discreteEntropy P (g ∘ X) ≤ discreteEntropy P X := by
  rw [discreteEntropy_def, discreteEntropy_def, ← PMF.map_comp]
  exact pmfShannonEntropyReal_map_le _ g

/-- Additivity of `discreteEntropy` under product `PMF.pi` joint laws. -/
theorem discreteEntropy_eq_sum_of_pi {n : ℕ} {α : Fin n → Type*} [∀ k, Fintype (α k)]
    (P : PMF Ω) (X : ∀ k : Fin n, Ω → α k)
    (hpi : P.map (fun ω (k : Fin n) ↦ X k ω) = PMF.pi fun k ↦ P.map (X k)) :
    discreteEntropy P (fun ω (k : Fin n) ↦ X k ω) = ∑ k : Fin n, discreteEntropy P (X k) := by
  rw [discreteEntropy_def, hpi, pmfShannonEntropyReal_pi]; rfl

/-- Natural-base conditional Shannon entropy $H(X \mid Y)$ of `X : Ω → α`, `Y : Ω → β`. -/
@[expose] def discreteCondEntropy [Fintype α] [Fintype β] (P : PMF Ω) (X : Ω → α)
    (Y : Ω → β) : ℝ :=
  ∑ y : β, ∑ x : α, ((P.map fun ω ↦ (X ω, Y ω)) (x, y)).toReal *
    Real.log (((P.map Y) y).toReal / ((P.map fun ω ↦ (X ω, Y ω)) (x, y)).toReal)

/-- Definitional unfolding of `discreteCondEntropy`. -/
lemma discreteCondEntropy_def [Fintype α] [Fintype β] (P : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    discreteCondEntropy P X Y =
      ∑ y : β, ∑ x : α, ((P.map fun ω ↦ (X ω, Y ω)) (x, y)).toReal *
        Real.log (((P.map Y) y).toReal / ((P.map fun ω ↦ (X ω, Y ω)) (x, y)).toReal) := rfl

/-- Explicit double-sum formula for `discreteCondEntropy P X Y`. -/
theorem discreteCondEntropy_apply [Fintype α] [Fintype β] (P : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    discreteCondEntropy P X Y =
      ∑ y : β, ∑ x : α, ((P.map fun ω ↦ (X ω, Y ω)) (x, y)).toReal *
        Real.log (((P.map Y) y).toReal / ((P.map fun ω ↦ (X ω, Y ω)) (x, y)).toReal) := rfl

/-- Bridge between `discreteCondEntropy` and `condEntropyRVReal`. -/
theorem discreteCondEntropy_eq_condEntropyRVReal [Fintype α] [Fintype β] [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSingletonClass β] (P : PMF Ω) (X : Ω → α) (Y : Ω → β)
    (hX : Measurable X) (hY : Measurable Y) :
    discreteCondEntropy P X Y = condEntropyRVReal X Y P.toMeasure := by
  rw [discreteCondEntropy_def, condEntropyRVReal_def, condEntropyReal_def,
    PMF.toMeasure_map _ _ (hX.prodMk hY)]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    pmf_map_toMeasure_snd, pmf_map_prod_snd, Measure.real,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

private lemma discreteCondEntropy_eq_top [Fintype α] [Fintype β] (P : PMF Ω) (X : Ω → α)
    (Y : Ω → β) : discreteCondEntropy P X Y =
      condEntropyRVReal (toTopRVChain X) (toTopRVChain Y) (toTopPMFChain P).toMeasure :=
  discreteCondEntropy_eq_condEntropyRVReal (toTopPMFChain P) (toTopRVChain X) (toTopRVChain Y)
    measurable_from_top measurable_from_top

/-- Conditional entropy under a point-mass `PMF.pure ω₀` vanishes. -/
@[simp, grind =] theorem discreteCondEntropy_pure [Fintype α] [Fintype β] (ω₀ : Ω)
    (X : Ω → α) (Y : Ω → β) : discreteCondEntropy (PMF.pure ω₀) X Y = 0 := by
  rw [discreteCondEntropy_eq_top, condEntropyRVReal_def, PMF.toMeasure_map _ _ measurable_from_top,
    PMF.pure_map, PMF.toMeasure_pure, condEntropyReal_dirac]

/-- A deterministic function of `Y` has zero conditional entropy given `Y`. -/
@[simp, grind =] theorem discreteCondEntropy_comp_self [Fintype α] [Fintype β] (P : PMF Ω)
    (g : β → α) (Y : Ω → β) : discreteCondEntropy P (g ∘ Y) Y = 0 := by
  rw [discreteCondEntropy_eq_top]
  exact condEntropyRVReal_comp_self (g := (g : TopMeasChain β → TopMeasChain α))
    measurable_from_top measurable_from_top.aemeasurable

/-- Conditional entropy of a constant random variable vanishes. -/
@[simp] theorem discreteCondEntropy_const_left [Fintype α] [Fintype β] (P : PMF Ω) (c : α)
    (Y : Ω → β) : discreteCondEntropy P (fun _ : Ω ↦ c) Y = 0 :=
  discreteCondEntropy_comp_self P (fun _ : β ↦ c) Y

/-- Conditioning on a constant leaves entropy unchanged: $H(X \mid c) = H(X)$. -/
@[simp] theorem discreteCondEntropy_const_right [Fintype α] [Fintype β] (P : PMF Ω)
    (X : Ω → α) (c : β) : discreteCondEntropy P X (fun _ : Ω ↦ c) = discreteEntropy P X := by
  rw [discreteCondEntropy_eq_top, condEntropyRVReal_const_right c measurable_from_top.aemeasurable,
    ← discreteEntropy_eq_top]

/-- Conditional entropy vanishes when the target alphabet is a `Subsingleton`. -/
@[simp, grind =] theorem discreteCondEntropy_of_subsingleton_left [Fintype α] [Fintype β]
    [Subsingleton α] (P : PMF Ω) (X : Ω → α) (Y : Ω → β) : discreteCondEntropy P X Y = 0 := by
  obtain ⟨ω₀, _⟩ := P.support_nonempty
  rw [show X = (fun _ : β ↦ X ω₀) ∘ Y from funext fun _ ↦ Subsingleton.elim _ _,
    discreteCondEntropy_comp_self]

/-- Equivalence invariance of `discreteCondEntropy` on the first variable. -/
theorem discreteCondEntropy_comp_equiv_left [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω)
    (e : α ≃ γ) (X : Ω → α) (Y : Ω → β) :
    discreteCondEntropy P (e ∘ X) Y = discreteCondEntropy P X Y := by
  rw [discreteCondEntropy_eq_top P (e ∘ X) Y, discreteCondEntropy_eq_top]
  exact condEntropyRVReal_comp_equiv_left ⟨e, measurable_from_top, measurable_from_top⟩
    measurable_from_top.aemeasurable measurable_from_top.aemeasurable

/-- Equivalence invariance of `discreteCondEntropy` on the conditioning variable. -/
theorem discreteCondEntropy_comp_equiv_right [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω)
    (e : β ≃ γ) (X : Ω → α) (Y : Ω → β) :
    discreteCondEntropy P X (e ∘ Y) = discreteCondEntropy P X Y := by
  rw [discreteCondEntropy_eq_top P X (e ∘ Y), discreteCondEntropy_eq_top]
  exact condEntropyRVReal_comp_equiv_right ⟨e, measurable_from_top, measurable_from_top⟩
    measurable_from_top.aemeasurable measurable_from_top.aemeasurable

/-- Conditioning on a `Subsingleton`-valued variable leaves entropy unchanged. -/
@[simp, grind =] theorem discreteCondEntropy_of_subsingleton_right [Fintype α] [Fintype β]
    [Subsingleton β] (P : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    discreteCondEntropy P X Y = discreteEntropy P X := by
  obtain ⟨ω₀, _⟩ := P.support_nonempty
  rw [show Y = fun _ ↦ Y ω₀ from funext fun _ ↦ Subsingleton.elim _ _,
    discreteCondEntropy_const_right]

/-- Nonnegativity of `discreteCondEntropy`. -/
theorem discreteCondEntropy_nonneg [Fintype α] [Fintype β] (P : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    0 ≤ discreteCondEntropy P X Y := by
  rw [discreteCondEntropy_eq_top]; exact condEntropyRVReal_nonneg _ _ _

/-- Deterministic characterization of zero conditional entropy. -/
theorem discreteCondEntropy_eq_zero_iff [Fintype α] [Fintype β] (P : PMF Ω) (X : Ω → α)
    (Y : Ω → β) : discreteCondEntropy P X Y = 0 ↔
      ∀ y : β, P.map Y y ≠ 0 → ∃ x : α, (P.map fun ω ↦ (X ω, Y ω)) (x, y) = P.map Y y := by
  rw [discreteCondEntropy_eq_top,
    condEntropyRVReal_eq_zero_iff measurable_from_top.aemeasurable measurable_from_top.aemeasurable]
  simp_rw [PMF.toMeasure_map _ (toTopPMFChain P) measurable_from_top,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

/-- Natural-base mutual information $I(X; Y) = D_{\mathrm{KL}}(P_{XY} \Vert P_X \otimes P_Y)$. -/
@[expose] def discreteMutualInfo [Fintype α] [Fintype β] (P : PMF Ω) (X : Ω → α)
    (Y : Ω → β) : ℝ :=
  discreteKLDiv (fun z : α × β ↦ ((P.map fun ω ↦ (X ω, Y ω)) z).toReal)
    (fun z : α × β ↦ ((P.map X) z.1 * (P.map Y) z.2).toReal)

/-- Definitional unfolding of `discreteMutualInfo`. -/
lemma discreteMutualInfo_def [Fintype α] [Fintype β] (P : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    discreteMutualInfo P X Y =
      discreteKLDiv (fun z : α × β ↦ ((P.map fun ω ↦ (X ω, Y ω)) z).toReal)
        (fun z : α × β ↦ ((P.map X) z.1 * (P.map Y) z.2).toReal) := rfl

/-- Explicit `discreteKLDiv` representation of `discreteMutualInfo`. -/
theorem discreteMutualInfo_eq_discreteKLDiv [Fintype α] [Fintype β] (P : PMF Ω) (X : Ω → α)
    (Y : Ω → β) :
    discreteMutualInfo P X Y =
      discreteKLDiv (fun z : α × β ↦ ((P.map fun ω ↦ (X ω, Y ω)) z).toReal)
        (fun z : α × β ↦ ((P.map X) z.1 * (P.map Y) z.2).toReal) := rfl

/-- Joint-entropy identity $I(X; Y) = H(X) + H(Y) - H(X, Y)$. -/
theorem discreteMutualInfo_eq_add_sub_joint [Fintype α] [Fintype β] (P : PMF Ω) (X : Ω → α)
    (Y : Ω → β) :
    discreteMutualInfo P X Y =
      discreteEntropy P X + discreteEntropy P Y - discreteEntropy P (fun ω ↦ (X ω, Y ω)) := by
  rw [discreteMutualInfo_def, discreteKLDiv_eq_sum]
  set q := P.map fun ω ↦ (X ω, Y ω)
  have hterm : ∀ z : α × β,
      (q z).toReal * Real.log ((q z).toReal / ((P.map X z.1 * P.map Y z.2).toReal)) =
        (q z).toReal * Real.log (q z).toReal - (q z).toReal * Real.log (P.map X z.1).toReal -
          (q z).toReal * Real.log (P.map Y z.2).toReal := fun ⟨x, y⟩ ↦ by
    by_cases hxy : (q (x, y)).toReal = 0
    · simp [hxy]
    · have hp : 0 < (q (x, y)).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hxy)
      have hx : 0 < (P.map X x).toReal := (pmf_map_prod_fst_toReal P X Y x).symm ▸
        lt_of_lt_of_le hp (Finset.single_le_sum (f := fun y' ↦ (q (x, y')).toReal)
          (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ y))
      have hy : 0 < (P.map Y y).toReal := (pmf_map_prod_snd_toReal P X Y y).symm ▸
        lt_of_lt_of_le hp (Finset.single_le_sum (f := fun x' ↦ (q (x', y)).toReal)
          (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ x))
      rw [ENNReal.toReal_mul, Real.log_div hxy (mul_pos hx hy).ne',
        Real.log_mul hx.ne' hy.ne']; ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  rw [show (∑ z : α × β, (q z).toReal * Real.log (P.map X z.1).toReal) = -discreteEntropy P X by
      rw [Fintype.sum_prod_type, discreteEntropy_apply, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by
        dsimp only; rw [← Finset.sum_mul, ← pmf_map_prod_fst_toReal P X Y x, Real.negMulLog_def]
        ring,
    show (∑ z : α × β, (q z).toReal * Real.log (P.map Y z.2).toReal) = -discreteEntropy P Y by
      rw [Fintype.sum_prod_type_right, discreteEntropy_apply, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ by
        dsimp only; rw [← Finset.sum_mul, ← pmf_map_prod_snd_toReal P X Y y, Real.negMulLog_def]
        ring,
    show (∑ z : α × β, (q z).toReal * Real.log (q z).toReal) =
        -discreteEntropy P (fun ω ↦ (X ω, Y ω)) by
      rw [discreteEntropy_apply, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun z _ ↦ by rw [Real.negMulLog_def]; ring]; ring

/-- **KL-divergence identity for mutual information**:
$I(X; Y) = D_{\mathrm{KL}}(P_{XY} \Vert P_X \otimes P_Y)$ via `ENNReal.toReal` of `klDiv`. -/
theorem discreteMutualInfo_eq_klDiv [Fintype α] [Fintype β] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    (P : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    discreteMutualInfo P X Y =
      (klDiv (P.map fun ω ↦ (X ω, Y ω)).toMeasure
        ((P.map X).toMeasure.prod (P.map Y).toMeasure)).toReal := by
  set q := P.map fun ω ↦ (X ω, Y ω)
  have hfst : q.toMeasure.fst = (P.map X).toMeasure := by
    rw [pmf_map_toMeasure_fst, pmf_map_prod_fst]
  have hsnd : q.toMeasure.snd = (P.map Y).toMeasure := by
    rw [pmf_map_toMeasure_snd, pmf_map_prod_snd]
  rw [← hfst, ← hsnd, ← mutualInfo_def, toReal_mutualInfo_eq q.toMeasure, hfst, hsnd,
    shannonEntropyReal_toMeasure, shannonEntropyReal_toMeasure, shannonEntropyReal_toMeasure,
    discreteMutualInfo_eq_add_sub_joint, discreteEntropy_def, discreteEntropy_def,
      discreteEntropy_def]

/-- Bridge between `discreteMutualInfo` and `(mutualInfoRV X Y P.toMeasure).toReal`. -/
theorem discreteMutualInfo_eq_toReal_mutualInfoRV [Fintype α] [Fintype β] [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSingletonClass β] (P : PMF Ω) (X : Ω → α) (Y : Ω → β)
    (hX : Measurable X) (hY : Measurable Y) :
    discreteMutualInfo P X Y = (mutualInfoRV X Y P.toMeasure).toReal := by
  rw [discreteMutualInfo_eq_klDiv, mutualInfoRV_def, mutualInfo_def,
    ← PMF.toMeasure_map _ P (hX.prodMk hY), ← PMF.toMeasure_map X P hX, ← PMF.toMeasure_map Y P hY,
    Measure.fst_map_prodMk₀ hX.aemeasurable hY.aemeasurable,
    Measure.snd_map_prodMk₀ hX.aemeasurable hY.aemeasurable]

private lemma discreteMutualInfo_eq_top [Fintype α] [Fintype β] (P : PMF Ω) (X : Ω → α)
    (Y : Ω → β) : discreteMutualInfo P X Y =
      (mutualInfoRV (toTopRVChain X) (toTopRVChain Y) (toTopPMFChain P).toMeasure).toReal :=
  discreteMutualInfo_eq_toReal_mutualInfoRV (toTopPMFChain P) (toTopRVChain X) (toTopRVChain Y)
    measurable_from_top measurable_from_top

/-- Entropy-drop identity $I(X; Y) = H(X) - H(X \mid Y)$. -/
theorem discreteMutualInfo_eq_sub_condEntropy [Fintype α] [Fintype β] (P : PMF Ω) (X : Ω → α)
    (Y : Ω → β) :
    discreteMutualInfo P X Y = discreteEntropy P X - discreteCondEntropy P X Y := by
  rw [discreteMutualInfo_eq_top,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal measurable_from_top.aemeasurable
      measurable_from_top.aemeasurable, ← discreteEntropy_eq_top, ← discreteCondEntropy_eq_top]

/-- **Symmetry of discrete mutual information**: $I(X; Y) = I(Y; X)$. -/
theorem discreteMutualInfo_comm [Fintype α] [Fintype β] (P : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    discreteMutualInfo P X Y = discreteMutualInfo P Y X := by
  rw [discreteMutualInfo_eq_top, discreteMutualInfo_eq_top,
    mutualInfoRV_comm measurable_from_top.aemeasurable measurable_from_top.aemeasurable]

/-- Swapped entropy-drop identity: $I(X; Y) = H(Y) - H(Y \mid X)$. -/
theorem discreteMutualInfo_eq_sub_condEntropy_right [Fintype α] [Fintype β] (P : PMF Ω)
    (X : Ω → α) (Y : Ω → β) :
    discreteMutualInfo P X Y = discreteEntropy P Y - discreteCondEntropy P Y X := by
  rw [discreteMutualInfo_comm, discreteMutualInfo_eq_sub_condEntropy]

/-- **Nonnegativity of discrete mutual information**: $0 \le I(X; Y)$. -/
theorem discreteMutualInfo_nonneg [Fintype α] [Fintype β] (P : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    0 ≤ discreteMutualInfo P X Y := by rw [discreteMutualInfo_eq_top]; exact ENNReal.toReal_nonneg

/-- **Independence characterization of vanishing mutual information** (PMF form). -/
theorem discreteMutualInfo_eq_zero_iff [Fintype α] [Fintype β] (P : PMF Ω) (X : Ω → α)
    (Y : Ω → β) : discreteMutualInfo P X Y = 0 ↔
      ∀ (x : α) (y : β), (P.map fun ω ↦ (X ω, Y ω)) (x, y) = P.map X x * P.map Y y := by
  let ρ : Measure (TopMeasChain α × TopMeasChain β) :=
    ((toTopPMFChain P).map fun ω ↦ (toTopRVChain X ω, toTopRVChain Y ω)).toMeasure
  rw [show discreteMutualInfo P X Y = (mutualInfo ρ).toReal by rw [discreteMutualInfo_eq_top,
      mutualInfoRV_def, PMF.toMeasure_map _ (toTopPMFChain P) measurable_from_top],
    ENNReal.toReal_eq_zero_iff, or_iff_left (mutualInfo_ne_top_of_fintype ρ),
      mutualInfo_eq_zero_iff]
  have hsing : ∀ x y, (ρ {(x, y)} = (ρ.fst.prod ρ.snd) {(x, y)}) ↔
      (P.map fun ω ↦ (X ω, Y ω)) (x, y) = P.map X x * P.map Y y := fun x y ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), pmf_map_toMeasure_fst,
      pmf_map_prod_fst, pmf_map_toMeasure_snd, pmf_map_prod_snd, ← Set.singleton_prod_singleton,
      Measure.prod_prod, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact ⟨fun h x y ↦ (hsing x y).1 (by rw [← h]),
    fun h ↦ measure_prod_eq_of_singleton fun x y ↦ (hsing x y).2 (h x y)⟩

/-- **Independence characterization of vanishing mutual information** (`IndepFun` form). -/
theorem discreteMutualInfo_eq_zero_iff_indep [Fintype α] [Fintype β] [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSingletonClass β] {P : PMF Ω} {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) :
    discreteMutualInfo P X Y = 0 ↔ X ⟂ᵢ[P.toMeasure] Y := by
  rw [discreteMutualInfo_eq_toReal_mutualInfoRV P X Y hX hY,
    ENNReal.toReal_eq_zero_iff, or_iff_left (mutualInfoRV_ne_top_of_fintype X Y P.toMeasure),
    mutualInfoRV_eq_zero_iff_indepFun hX.aemeasurable hY.aemeasurable]

/-- Mutual information under a point-mass `PMF.pure ω₀` vanishes. -/
@[simp, grind =] theorem discreteMutualInfo_pure [Fintype α] [Fintype β] (ω₀ : Ω)
    (X : Ω → α) (Y : Ω → β) : discreteMutualInfo (PMF.pure ω₀) X Y = 0 := by
  simp [discreteMutualInfo_eq_sub_condEntropy]

/-- Mutual information with a constant left variable vanishes. -/
@[simp] theorem discreteMutualInfo_const_left [Fintype α] [Fintype β] (P : PMF Ω) (c : α)
    (Y : Ω → β) : discreteMutualInfo P (fun _ : Ω ↦ c) Y = 0 := by
  simp [discreteMutualInfo_eq_sub_condEntropy]

/-- Mutual information with a constant right variable vanishes. -/
@[simp] theorem discreteMutualInfo_const_right [Fintype α] [Fintype β] (P : PMF Ω) (X : Ω → α)
    (c : β) : discreteMutualInfo P X (fun _ : Ω ↦ c) = 0 := by
  rw [discreteMutualInfo_comm, discreteMutualInfo_const_left]

/-- Mutual information vanishes when the first alphabet is a `Subsingleton`. -/
@[simp, grind =] theorem discreteMutualInfo_of_subsingleton_left [Fintype α] [Fintype β]
    [Subsingleton α] (P : PMF Ω) (X : Ω → α) (Y : Ω → β) : discreteMutualInfo P X Y = 0 := by
  simp [discreteMutualInfo_eq_sub_condEntropy]

/-- Mutual information vanishes when the second alphabet is a `Subsingleton`. -/
@[simp, grind =] theorem discreteMutualInfo_of_subsingleton_right [Fintype α] [Fintype β]
    [Subsingleton β] (P : PMF Ω) (X : Ω → α) (Y : Ω → β) : discreteMutualInfo P X Y = 0 := by
  rw [discreteMutualInfo_comm, discreteMutualInfo_of_subsingleton_left]

/-- Self mutual information equals Shannon entropy: $I(X; X) = H(X)$. -/
@[simp, grind =] theorem discreteMutualInfo_self [Fintype α] (P : PMF Ω) (X : Ω → α) :
    discreteMutualInfo P X X = discreteEntropy P X := by
  rw [discreteMutualInfo_eq_sub_condEntropy,
    show discreteCondEntropy P X X = 0 from discreteCondEntropy_comp_self P id X, sub_zero]

/-- Mutual information is bounded above by the left marginal entropy. -/
theorem discreteMutualInfo_le_entropy_left [Fintype α] [Fintype β] (P : PMF Ω) (X : Ω → α)
    (Y : Ω → β) : discreteMutualInfo P X Y ≤ discreteEntropy P X := by
  linarith [discreteMutualInfo_eq_sub_condEntropy P X Y, discreteCondEntropy_nonneg P X Y]

/-- Mutual information is bounded above by the right marginal entropy. -/
theorem discreteMutualInfo_le_entropy_right [Fintype α] [Fintype β] (P : PMF Ω) (X : Ω → α)
    (Y : Ω → β) : discreteMutualInfo P X Y ≤ discreteEntropy P Y := by
  rw [discreteMutualInfo_comm]; exact discreteMutualInfo_le_entropy_left P Y X

/-- Equivalence invariance of `discreteMutualInfo` on the left argument. -/
theorem discreteMutualInfo_comp_equiv_left [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω)
    (e : α ≃ γ) (X : Ω → α) (Y : Ω → β) :
    discreteMutualInfo P (e ∘ X) Y = discreteMutualInfo P X Y := by
  rw [discreteMutualInfo_eq_sub_condEntropy, discreteMutualInfo_eq_sub_condEntropy,
    discreteEntropy_comp_equiv, discreteCondEntropy_comp_equiv_left]

/-- Equivalence invariance of `discreteMutualInfo` on the right argument. -/
theorem discreteMutualInfo_comp_equiv_right [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω)
    (e : β ≃ γ) (X : Ω → α) (Y : Ω → β) :
    discreteMutualInfo P X (e ∘ Y) = discreteMutualInfo P X Y := by
  rw [discreteMutualInfo_comm, discreteMutualInfo_comp_equiv_left, discreteMutualInfo_comm]

/-- Bridge between `discreteMutualInfo (channelJointPMF p W)` and `channelMutualInfoNat p W`. -/
theorem discreteMutualInfo_channelJointPMF [Fintype α] [Fintype β] (p : PMF α)
    (W : DiscreteChannel α β) :
    discreteMutualInfo (channelJointPMF p W) Prod.fst Prod.snd = channelMutualInfoNat p W := by
  let _ : MeasurableSpace α := ⊤; let _ : MeasurableSpace β := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass β := ⟨fun _ ↦ trivial⟩
  rw [discreteMutualInfo_eq_toReal_mutualInfoRV _ _ _ measurable_fst measurable_snd,
    mutualInfoRV_def, show (channelJointPMF p W).toMeasure.map (fun z : α × β ↦ (z.1, z.2)) =
      (channelJointPMF p W).toMeasure from Measure.map_id,
    toReal_mutualInfo_channelJointPMF_eq_channelMutualInfoNat]

/-- Natural-base conditional mutual information $I(X; Y \mid Z)$ (in nats). -/
@[expose] def discreteCondMutualInfo [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω)
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : ℝ :=
  discreteCondEntropy P X Z + discreteCondEntropy P Y Z -
    discreteCondEntropy P (fun ω ↦ (X ω, Y ω)) Z

/-- Definitional unfolding of `discreteCondMutualInfo`. -/
lemma discreteCondMutualInfo_def [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω)
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    discreteCondMutualInfo P X Y Z =
      discreteCondEntropy P X Z + discreteCondEntropy P Y Z -
        discreteCondEntropy P (fun ω ↦ (X ω, Y ω)) Z := rfl

/-- Bridge between `discreteCondMutualInfo` and `condMutualInfoRVReal`. -/
theorem discreteCondMutualInfo_eq_condMutualInfoRVReal [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] (P : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    discreteCondMutualInfo P X Y Z = condMutualInfoRVReal X Y Z P.toMeasure := by
  rw [discreteCondMutualInfo_def, condMutualInfoRVReal_def,
    discreteCondEntropy_eq_condEntropyRVReal P X Z hX hZ,
    discreteCondEntropy_eq_condEntropyRVReal P Y Z hY hZ,
    discreteCondEntropy_eq_condEntropyRVReal P _ Z (hX.prodMk hY) hZ]

private lemma discreteCondMutualInfo_eq_top [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω)
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : discreteCondMutualInfo P X Y Z =
      condMutualInfoRVReal (toTopRVChain X) (toTopRVChain Y) (toTopRVChain Z)
        (toTopPMFChain P).toMeasure := discreteCondMutualInfo_eq_condMutualInfoRVReal
    (toTopPMFChain P) _ _ _ measurable_from_top measurable_from_top measurable_from_top

/-- **Symmetry of conditional mutual information**: $I(X; Y \mid Z) = I(Y; X \mid Z)$. -/
theorem discreteCondMutualInfo_comm [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω)
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    discreteCondMutualInfo P X Y Z = discreteCondMutualInfo P Y X Z := by
  rw [discreteCondMutualInfo_eq_top, discreteCondMutualInfo_eq_top,
    condMutualInfoRVReal_comm measurable_from_top.aemeasurable measurable_from_top.aemeasurable
      measurable_from_top.aemeasurable]

/-- Four-entropy identity: $I(X; Y \mid Z) = H(X, Z) + H(Y, Z) - H(X, Y, Z) - H(Z)$. -/
theorem discreteCondMutualInfo_eq_joint [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω)
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    discreteCondMutualInfo P X Y Z =
      discreteEntropy P (fun ω ↦ (X ω, Z ω)) + discreteEntropy P (fun ω ↦ (Y ω, Z ω)) -
        discreteEntropy P (fun ω ↦ ((X ω, Y ω), Z ω)) - discreteEntropy P Z := by
  rw [discreteCondMutualInfo_eq_top, condMutualInfoRVReal_eq_joint measurable_from_top.aemeasurable
      measurable_from_top.aemeasurable measurable_from_top.aemeasurable,
    ← discreteEntropy_prod_eq_top, ← discreteEntropy_prod_eq_top,
    discreteEntropy_eq_shannonEntropyRVReal (toTopPMFChain P)
      (fun ω ↦ ((toTopRVChain X ω, toTopRVChain Y ω), toTopRVChain Z ω)) measurable_from_top,
    ← discreteEntropy_eq_top P Z]

/-- Entropy-drop identity: $I(X; Y \mid Z) = H(X \mid Z) - H(X \mid Y, Z)$. -/
theorem discreteCondMutualInfo_eq_cond_sub [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω)
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    discreteCondMutualInfo P X Y Z =
      discreteCondEntropy P X Z - discreteCondEntropy P X (fun ω ↦ (Y ω, Z ω)) := by
  rw [discreteCondMutualInfo_eq_top,
    condMutualInfoRVReal_eq_cond_sub measurable_from_top.aemeasurable
      measurable_from_top.aemeasurable measurable_from_top.aemeasurable,
    ← discreteCondEntropy_eq_top P X Z]
  congr 1; exact (discreteCondEntropy_eq_condEntropyRVReal (toTopPMFChain P) (toTopRVChain X)
    (fun ω ↦ (toTopRVChain Y ω, toTopRVChain Z ω)) measurable_from_top measurable_from_top).symm

/-- Conditional mutual information under a point-mass `PMF.pure ω₀` vanishes. -/
@[simp, grind =] theorem discreteCondMutualInfo_pure [Fintype α] [Fintype β] [Fintype γ]
    (ω₀ : Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    discreteCondMutualInfo (PMF.pure ω₀) X Y Z = 0 := by simp [discreteCondMutualInfo_def]

/-- Conditional mutual information vanishes when the first variable is constant. -/
@[simp] theorem discreteCondMutualInfo_const_left [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω)
    (c : α) (Y : Ω → β) (Z : Ω → γ) : discreteCondMutualInfo P (fun _ : Ω ↦ c) Y Z = 0 := by
  simp [discreteCondMutualInfo_eq_cond_sub]

/-- Conditional mutual information vanishes when the second variable is constant. -/
@[simp] theorem discreteCondMutualInfo_const_right [Fintype α] [Fintype β] [Fintype γ]
    (P : PMF Ω) (X : Ω → α) (c : β) (Z : Ω → γ) :
    discreteCondMutualInfo P X (fun _ : Ω ↦ c) Z = 0 := by
  rw [discreteCondMutualInfo_comm, discreteCondMutualInfo_const_left]

/-- Conditioning on a constant reduces conditional mutual info to mutual info. -/
@[simp] theorem discreteCondMutualInfo_const_cond [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω)
    (X : Ω → α) (Y : Ω → β) (c : γ) :
    discreteCondMutualInfo P X Y (fun _ : Ω ↦ c) = discreteMutualInfo P X Y := by
  simp [discreteCondMutualInfo_def, discreteMutualInfo_eq_add_sub_joint]

/-- Conditional mutual information vanishes when the first alphabet is a `Subsingleton`. -/
@[simp, grind =] theorem discreteCondMutualInfo_of_subsingleton_left [Fintype α] [Fintype β]
    [Fintype γ] [Subsingleton α] (P : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    discreteCondMutualInfo P X Y Z = 0 := by simp [discreteCondMutualInfo_eq_cond_sub]

/-- Conditional mutual information vanishes when the second alphabet is a `Subsingleton`. -/
@[simp, grind =] theorem discreteCondMutualInfo_of_subsingleton_right [Fintype α] [Fintype β]
    [Fintype γ] [Subsingleton β] (P : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    discreteCondMutualInfo P X Y Z = 0 := by
  rw [discreteCondMutualInfo_comm, discreteCondMutualInfo_of_subsingleton_left]

/-- Conditioning on a `Subsingleton` reduces conditional mutual info to mutual info. -/
@[simp, grind =] theorem discreteCondMutualInfo_of_subsingleton_cond [Fintype α] [Fintype β]
    [Fintype γ] [Subsingleton γ] (P : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    discreteCondMutualInfo P X Y Z = discreteMutualInfo P X Y := by
  simp [discreteCondMutualInfo_def, discreteMutualInfo_eq_add_sub_joint]

/-- **Nonnegativity of conditional mutual information**: $0 \le I(X; Y \mid Z)$. -/
theorem discreteCondMutualInfo_nonneg [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω)
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : 0 ≤ discreteCondMutualInfo P X Y Z := by
  rw [discreteCondMutualInfo_eq_top]
  exact condMutualInfoRVReal_nonneg measurable_from_top.aemeasurable
    measurable_from_top.aemeasurable measurable_from_top.aemeasurable

/-- **Nonnegativity and conditional-independence characterization**:
$0 \le I(X; Y \mid Z)$, and $I(X; Y \mid Z) = 0$ iff
$P_{XYZ}(x, y, z)\, P_Z(z) = P_{XZ}(x, z)\, P_{YZ}(y, z)$ for all $x, y, z$. -/
theorem condMutualInfo_nonneg_eq_zero_iff_condIndep [Fintype α] [Fintype β] [Fintype γ]
    (P : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    0 ≤ discreteCondMutualInfo P X Y Z ∧
      (discreteCondMutualInfo P X Y Z = 0 ↔
        ∀ (x : α) (y : β) (z : γ),
          (P.map fun ω ↦ (X ω, Y ω, Z ω)) (x, y, z) * (P.map Z) z =
            (P.map fun ω ↦ (X ω, Z ω)) (x, z) * (P.map fun ω ↦ (Y ω, Z ω)) (y, z)) := by
  refine ⟨discreteCondMutualInfo_nonneg P X Y Z, ?_⟩
  rw [discreteCondMutualInfo_eq_top, condMutualInfoRVReal_eq_zero_iff
    measurable_from_top.aemeasurable measurable_from_top.aemeasurable
    measurable_from_top.aemeasurable]
  refine forall₃_congr fun x y z ↦ ?_
  simp_rw [show toTopRVChain X ⁻¹' {x} ∩ (toTopRVChain Y ⁻¹' {y} ∩ toTopRVChain Z ⁻¹' {z}) =
      (fun ω ↦ (toTopRVChain X ω, toTopRVChain Y ω, toTopRVChain Z ω)) ⁻¹' {(x, y, z)} by
      ext; simp,
    show toTopRVChain X ⁻¹' {x} ∩ toTopRVChain Z ⁻¹' {z} =
      (fun ω ↦ (toTopRVChain X ω, toTopRVChain Z ω)) ⁻¹' {(x, z)} by ext; simp,
    show toTopRVChain Y ⁻¹' {y} ∩ toTopRVChain Z ⁻¹' {z} =
      (fun ω ↦ (toTopRVChain Y ω, toTopRVChain Z ω)) ⁻¹' {(y, z)} by ext; simp,
    toMeasure_real_preimage_singleton (toTopPMFChain P) _ measurable_from_top,
    ← ENNReal.toReal_mul, ENNReal.toReal_eq_toReal_iff'
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]

private lemma condExp_indicator_fiber_mul_chain {Ω' Z' : Type*} [MeasurableSpace Ω']
    [MeasurableSpace Z'] [MeasurableSingletonClass Z'] {W : Ω' → Z'} (P : Measure Ω')
    [IsFiniteMeasure P] (hW : Measurable W) {s : Set Ω'} (hs : MeasurableSet s)
    {w : Z'} {ω₀ : Ω'} (hω₀ : W ω₀ = w) :
    P.real (W ⁻¹' {w}) *
        (P[s.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap W inferInstance]) ω₀ =
      P.real (s ∩ W ⁻¹' {w}) := by
  set g := P[s.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap W inferInstance]
  have hg : Measurable[MeasurableSpace.comap W inferInstance] g :=
    stronglyMeasurable_condExp.measurable
  have hcongr : ∫ ω in W ⁻¹' {w}, g ω ∂P = ∫ _ in W ⁻¹' {w}, g ω₀ ∂P :=
    setIntegral_congr_fun (hW (measurableSet_singleton w)) fun ω hω ↦ by
      obtain ⟨B, -, hB⟩ := hg (measurableSet_singleton (g ω))
      have hw' : W ω = W ω₀ := (Set.mem_singleton_iff.mp hω).trans hω₀.symm
      have h2 : ω₀ ∈ W ⁻¹' B := by
        simpa [Set.mem_preimage, hw'] using hB.symm.subset (rfl : ω ∈ g ⁻¹' {g ω})
      exact (hB.subset h2).symm
  have hint : ∫ ω in W ⁻¹' {w}, g ω ∂P = P.real (s ∩ W ⁻¹' {w}) := by
    rw [setIntegral_condExp hW.comap_le ((integrable_const (1 : ℝ)).indicator hs)
        ⟨{w}, measurableSet_singleton w, rfl⟩,
      setIntegral_indicator hs, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
  rw [← hint, hcongr, setIntegral_const, smul_eq_mul]

private lemma fiber_sum_chain {Ω' X' Z' : Type*} [MeasurableSpace Ω'] [MeasurableSpace X']
    [MeasurableSingletonClass X'] [MeasurableSpace Z'] [MeasurableSingletonClass Z']
    {U : Ω' → X'} {W : Ω' → Z'} {P : Measure Ω'} [IsFiniteMeasure P]
    (hU : Measurable U) (hW : Measurable W) (sA : Finset X') (w : Z') :
    P.real (U ⁻¹' (sA : Set X') ∩ W ⁻¹' {w}) = ∑ x ∈ sA, P.real (U ⁻¹' {x} ∩ W ⁻¹' {w}) := by
  have hd : Set.PairwiseDisjoint (↑sA : Set X') fun x ↦ U ⁻¹' {x} ∩ W ⁻¹' {w} :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ ⟨h1, _⟩ ⟨h2, _⟩ ↦ hne (h1.symm.trans h2)
  rw [show U ⁻¹' (sA : Set X') ∩ W ⁻¹' {w} = ⋃ x ∈ sA, (U ⁻¹' {x} ∩ W ⁻¹' {w}) by ext ω; simp,
    measureReal_biUnion_finset hd fun x _ ↦
      (hU (measurableSet_singleton x)).inter (hW (measurableSet_singleton w))]

private lemma fiber_inter_sum_chain {Ω' X' Y' Z' : Type*} [MeasurableSpace Ω']
    [MeasurableSpace X'] [MeasurableSingletonClass X'] [MeasurableSpace Y']
    [MeasurableSingletonClass Y'] [MeasurableSpace Z'] [MeasurableSingletonClass Z']
    {U : Ω' → X'} {V : Ω' → Y'} {W : Ω' → Z'} {P : Measure Ω'} [IsFiniteMeasure P]
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W)
    (sA : Finset X') (sB : Finset Y') (w : Z') :
    P.real ((U ⁻¹' (sA : Set X') ∩ V ⁻¹' (sB : Set Y')) ∩ W ⁻¹' {w}) =
      ∑ x ∈ sA, ∑ y ∈ sB, P.real (U ⁻¹' {x} ∩ (V ⁻¹' {y} ∩ W ⁻¹' {w})) := by
  have hu : (U ⁻¹' (sA : Set X') ∩ V ⁻¹' (sB : Set Y')) ∩ W ⁻¹' {w} =
      ⋃ p ∈ sA ×ˢ sB, (U ⁻¹' {p.1} ∩ (V ⁻¹' {p.2} ∩ W ⁻¹' {w})) := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Finset.mem_coe, Set.mem_singleton_iff,
      Set.mem_iUnion, Finset.mem_product]
    exact ⟨fun ⟨⟨hA, hB⟩, hw⟩ ↦ ⟨(U ω, V ω), ⟨hA, hB⟩, rfl, rfl, hw⟩,
      fun ⟨_, ⟨hx, hy⟩, h1, h2, hw⟩ ↦ ⟨⟨h1 ▸ hx, h2 ▸ hy⟩, hw⟩⟩
  have hd : Set.PairwiseDisjoint (↑(sA ×ˢ sB) : Set (X' × Y'))
      fun p ↦ U ⁻¹' {p.1} ∩ (V ⁻¹' {p.2} ∩ W ⁻¹' {w}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ ⟨hx1, hy1, _⟩ ⟨hx2, hy2, _⟩ ↦
      hne (Prod.ext (hx1.symm.trans hx2) (hy1.symm.trans hy2))
  rw [hu, measureReal_biUnion_finset hd fun p _ ↦ (hU (measurableSet_singleton p.1)).inter
    ((hV (measurableSet_singleton p.2)).inter (hW (measurableSet_singleton w))), Finset.sum_product]

/-- Measure-theoretic `CondIndepFun` characterization of vanishing conditional mutual info. -/
theorem discreteCondMutualInfo_eq_zero_iff_condIndepFun [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] {P : PMF Ω} {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    discreteCondMutualInfo P X Y Z = 0 ↔ X ⟂ᵢ[Z, hZ; P.toMeasure] Y := by
  classical
  rw [discreteCondMutualInfo_eq_condMutualInfoRVReal P X Y Z hX hY hZ,
    condMutualInfoRVReal_eq_zero_iff hX.aemeasurable hY.aemeasurable hZ.aemeasurable,
    condIndepFun_iff_condExp_inter_preimage_eq_mul hX hY]
  let ce : Set Ω → Ω → ℝ := fun s ↦
    P.toMeasure[s.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap Z inferInstance]
  let hf := @condExp_indicator_fiber_mul_chain _ _ _ _ _ Z P.toMeasure _ hZ
  refine ⟨fun hprod A B hA hB ↦ ?_, fun hCI x y z ↦ ?_⟩
  · let sA := Finset.univ.filter (· ∈ A); let sB := Finset.univ.filter (· ∈ B)
    have hABz : ∀ z : γ,
        P.toMeasure.real ((X ⁻¹' A ∩ Y ⁻¹' B) ∩ Z ⁻¹' {z}) * P.toMeasure.real (Z ⁻¹' {z}) =
          P.toMeasure.real (X ⁻¹' A ∩ Z ⁻¹' {z}) * P.toMeasure.real (Y ⁻¹' B ∩ Z ⁻¹' {z}) := by
      intro z
      rw [show A = (sA : Set α) by ext x; simp [sA], show B = (sB : Set β) by ext y; simp [sB],
        fiber_sum_chain hX hZ sA z, fiber_sum_chain hY hZ sB z,
        fiber_inter_sum_chain hX hY hZ sA sB z, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ hprod x y z
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null
      (t := ⋃ z ∈ Finset.univ.filter (fun z : γ ↦ P.toMeasure (Z ⁻¹' {z}) = 0), Z ⁻¹' {z})
      (fun ω hω ↦ ?_) ((measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun z hz ↦
        (Finset.mem_filter.mp hz).2)
    by_cases hw : P.toMeasure (Z ⁻¹' {Z ω}) = 0
    · exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (Z ω), hw⟩) rfl
    · refine False.elim (hω ?_)
      have hp : P.toMeasure.real (Z ⁻¹' {Z ω}) ≠ 0 :=
        (ENNReal.toReal_pos hw (measure_ne_top P.toMeasure _)).ne'
      have h := hABz (Z ω)
      rw [← hf ((hX hA).inter (hY hB)) (rfl : Z ω = Z ω), ← hf (hX hA) (rfl : Z ω = Z ω),
        ← hf (hY hB) (rfl : Z ω = Z ω)] at h
      apply mul_left_cancel₀ (mul_ne_zero hp hp); linear_combination h
  · by_cases hw : P.toMeasure (Z ⁻¹' {z}) = 0
    · have hw0 : P.toMeasure.real (Z ⁻¹' {z}) = 0 := by simp [Measure.real, hw]
      simp [hw0, measureReal_mono_null Set.inter_subset_right hw0]
    · let sx := measurableSet_singleton x; let sy := measurableSet_singleton y
      obtain ⟨ω₀, hω₀, heq⟩ : ∃ ω₀ ∈ Z ⁻¹' {z},
          ce (X ⁻¹' {x} ∩ Y ⁻¹' {y}) ω₀ = ce (X ⁻¹' {x}) ω₀ * ce (Y ⁻¹' {y}) ω₀ := by
        by_contra! hne; exact hw (measure_mono_null (fun ω hω ↦ hne ω hω)
          (ae_iff.mp (hCI {x} {y} sx sy)))
      dsimp only [ce] at heq
      rw [← Set.inter_assoc, ← hf ((hX sx).inter (hY sy)) hω₀, ← hf (hX sx) hω₀,
        ← hf (hY sy) hω₀, heq]; ring

end CoreDefinitions

/-! ### 2. Entropy Chain Rules, Mutual Information Chain Rules, and Markov DPI -/

section ChainRulesAndDPI

variable {Ω α β γ δ : Type*}

/-- Binary entropy chain rule: $H(X, Y) = H(X) + H(Y \mid X)$. -/
theorem discreteEntropy_prod_eq_left [Fintype α] [Fintype β] (P : PMF Ω) (X : Ω → α)
    (Y : Ω → β) :
    discreteEntropy P (fun ω ↦ (X ω, Y ω)) = discreteEntropy P X + discreteCondEntropy P Y X := by
  rw [discreteEntropy_prod_eq_top, shannonEntropyRVReal_prod_eq_left
      measurable_from_top.aemeasurable measurable_from_top.aemeasurable,
    ← discreteEntropy_eq_top, ← discreteCondEntropy_eq_top]

/-- Binary entropy chain rule: $H(X, Y) = H(Y) + H(X \mid Y)$. -/
theorem discreteEntropy_prod_eq_right [Fintype α] [Fintype β] (P : PMF Ω) (X : Ω → α)
    (Y : Ω → β) :
    discreteEntropy P (fun ω ↦ (X ω, Y ω)) = discreteEntropy P Y + discreteCondEntropy P X Y := by
  rw [discreteEntropy_prod_eq_top, shannonEntropyRVReal_prod_eq_right
      measurable_from_top.aemeasurable measurable_from_top.aemeasurable,
    ← discreteEntropy_eq_top, ← discreteCondEntropy_eq_top]

/-- **Two-variable entropy chain rule**:
$H(X, Y) = H(X) + H(Y \mid X) = H(Y) + H(X \mid Y)$. -/
theorem entropy_chainRule_pair [Fintype α] [Fintype β] (P : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    discreteEntropy P (fun ω ↦ (X ω, Y ω)) = discreteEntropy P X + discreteCondEntropy P Y X ∧
      discreteEntropy P (fun ω ↦ (X ω, Y ω)) = discreteEntropy P Y + discreteCondEntropy P X Y :=
  ⟨discreteEntropy_prod_eq_left P X Y, discreteEntropy_prod_eq_right P X Y⟩

/-- Conditional binary entropy chain rule: $H(X, Y \mid Z) = H(Y \mid Z) + H(X \mid Y, Z)$. -/
theorem discreteCondEntropy_prod_left [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω)
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    discreteCondEntropy P (fun ω ↦ (X ω, Y ω)) Z =
      discreteCondEntropy P Y Z + discreteCondEntropy P X (fun ω ↦ (Y ω, Z ω)) := by
  rw [discreteCondEntropy_eq_condEntropyRVReal (toTopPMFChain P)
      (fun ω ↦ (toTopRVChain X ω, toTopRVChain Y ω)) (toTopRVChain Z)
      measurable_from_top measurable_from_top, condEntropyRVReal_prod_left
      measurable_from_top.aemeasurable measurable_from_top.aemeasurable
      measurable_from_top.aemeasurable, ← discreteCondEntropy_eq_top P Y Z]
  congr 1; exact (discreteCondEntropy_eq_condEntropyRVReal (toTopPMFChain P) (toTopRVChain X)
    (fun ω ↦ (toTopRVChain Y ω, toTopRVChain Z ω)) measurable_from_top measurable_from_top).symm

/-- **$n$-variable entropy chain rule**:
$H(X_0, \dots, X_{n-1}) = \sum_{k=0}^{n-1} H(X_k \mid X_0, \dots, X_{k-1})$. -/
theorem entropy_chainRule_fin {n : ℕ} {α : Fin n → Type*} [∀ k, Fintype (α k)]
    (P : PMF Ω) (X : ∀ k : Fin n, Ω → α k) :
    discreteEntropy P (fun ω (k : Fin n) ↦ X k ω) = ∑ k : Fin n,
      discreteCondEntropy P (X k) (fun ω (j : Fin k.val) ↦ X ⟨j.val, j.isLt.trans k.isLt⟩ ω) := by
  have h := shannonEntropyRVReal_pi_fin (P := (toTopPMFChain P).toMeasure)
    (U := fun k ↦ toTopRVChain (X k)) (fun _ ↦ measurable_from_top.aemeasurable)
  rw [← discreteEntropy_eq_shannonEntropyRVReal (toTopPMFChain P) _ measurable_from_top] at h
  exact h.trans (Finset.sum_congr rfl fun k _ ↦ (discreteCondEntropy_eq_condEntropyRVReal
    (toTopPMFChain P) (toTopRVChain (X k)) (fun ω (j : Fin k.val) ↦ toTopRVChain
      (X ⟨j.val, j.isLt.trans k.isLt⟩) ω) measurable_from_top measurable_from_top).symm)

/-- **Conditional $n$-variable entropy chain rule**:
$H(X_0, \dots, X_{n-1} \mid Z) = \sum_{k=0}^{n-1} H(X_k \mid X_0, \dots, X_{k-1}, Z)$. -/
theorem discreteCondEntropy_chainRule_fin {n : ℕ} {α : Fin n → Type*} [∀ k, Fintype (α k)]
    [Fintype γ] (P : PMF Ω) (X : ∀ k : Fin n, Ω → α k) (Z : Ω → γ) :
    discreteCondEntropy P (fun ω (k : Fin n) ↦ X k ω) Z = ∑ k : Fin n,
      discreteCondEntropy P (X k)
        (fun ω ↦ (fun j : Fin k.val ↦ X ⟨j.val, j.isLt.trans k.isLt⟩ ω, Z ω)) := by
  induction n with
  | zero => rw [Finset.univ_eq_empty, Finset.sum_empty, discreteCondEntropy_of_subsingleton_left]
  | succ m ih =>
    have hcomp : discreteCondEntropy P (fun ω (k : Fin (m + 1)) ↦ X k ω) Z =
        discreteCondEntropy P (fun ω ↦ (X (Fin.last m) ω, fun j : Fin m ↦ X j.castSucc ω)) Z :=
      (discreteCondEntropy_comp_equiv_left P (Fin.snocEquiv α).symm _ Z).symm
    rw [hcomp, discreteCondEntropy_prod_left, ih fun j ↦ X j.castSucc, Fin.sum_univ_castSucc]; rfl

/-- Conditioning never increases entropy: $H(X \mid Y) \le H(X)$. -/
theorem discreteCondEntropy_le_entropy [Fintype α] [Fintype β] (P : PMF Ω) (X : Ω → α)
    (Y : Ω → β) : discreteCondEntropy P X Y ≤ discreteEntropy P X := by
  linarith [discreteMutualInfo_eq_sub_condEntropy P X Y, discreteMutualInfo_nonneg P X Y]

/-- Adding an observation cannot increase conditional entropy: $H(X \mid Y, Z) \le H(X \mid Z)$. -/
theorem discreteCondEntropy_prod_right_le [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω)
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    discreteCondEntropy P X (fun ω ↦ (Y ω, Z ω)) ≤ discreteCondEntropy P X Z := by
  linarith [discreteCondMutualInfo_eq_cond_sub P X Y Z, discreteCondMutualInfo_nonneg P X Y Z]

/-- Deterministic coarsening cannot decrease conditional entropy:
$H(X \mid Y) \le H(X \mid g(Y))$. -/
theorem discreteCondEntropy_le_comp_right [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω)
    (X : Ω → α) (Y : Ω → β) (g : β → γ) :
    discreteCondEntropy P X Y ≤ discreteCondEntropy P X (g ∘ Y) := by
  rw [discreteCondEntropy_eq_top P X Y, discreteCondEntropy_eq_top P X (g ∘ Y)]
  exact condEntropyRVReal_le_comp_right measurable_from_top.aemeasurable
    measurable_from_top.aemeasurable (measurable_from_top : Measurable (g : TopMeasChain β → _))

private lemma condEntropy_le_proj {Ω α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : PMF Ω) (X : Ω → α) (Y : Ω → β) (g : β → γ) (Z : Ω → γ) (hZ : Z = g ∘ Y) :
    discreteCondEntropy P X Y ≤ discreteCondEntropy P X Z :=
  hZ ▸ discreteCondEntropy_le_comp_right P X Y g

/-- Subadditivity of joint Shannon entropy: $H(X, Y) \le H(X) + H(Y)$. -/
theorem discreteEntropy_prod_le_add [Fintype α] [Fintype β] (P : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    discreteEntropy P (fun ω ↦ (X ω, Y ω)) ≤ discreteEntropy P X + discreteEntropy P Y := by
  linarith [discreteEntropy_prod_eq_right P X Y, discreteCondEntropy_le_entropy P X Y]

/-- Finite-alphabet Markov triple $X \to Y \to Z$ under `P : PMF Ω`. -/
@[expose] def IsMarkovTriple (P : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : Prop :=
  ∀ (x : α) (y : β) (z : γ),
    (P.map fun ω ↦ (X ω, Y ω, Z ω)) (x, y, z) * (P.map Y) y =
      (P.map fun ω ↦ (X ω, Y ω)) (x, y) * (P.map fun ω ↦ (Z ω, Y ω)) (z, y)

/-- Definitional unfolding of `IsMarkovTriple`. -/
lemma isMarkovTriple_def (P : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    IsMarkovTriple P X Y Z ↔
      ∀ (x : α) (y : β) (z : γ),
        (P.map fun ω ↦ (X ω, Y ω, Z ω)) (x, y, z) * (P.map Y) y =
          (P.map fun ω ↦ (X ω, Y ω)) (x, y) * (P.map fun ω ↦ (Z ω, Y ω)) (z, y) := Iff.rfl

/-- Characterization of `IsMarkovTriple` via $I(X; Z \mid Y) = 0$. -/
theorem isMarkovTriple_iff_condMutualInfo_eq_zero [Fintype α] [Fintype β] [Fintype γ]
    (P : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    IsMarkovTriple P X Y Z ↔ discreteCondMutualInfo P X Z Y = 0 := by
  have hmap : ∀ x y z, (P.map fun ω ↦ (X ω, Z ω, Y ω)) (x, z, y) =
      (P.map fun ω ↦ (X ω, Y ω, Z ω)) (x, y, z) := fun x y z ↦ by
    rw [PMF.map_apply, PMF.map_apply]; refine tsum_congr fun ω ↦ ?_
    split_ifs with h1 h2 <;> simp_all [Prod.mk.injEq]
  rw [(condMutualInfo_nonneg_eq_zero_iff_condIndep P X Z Y).2, isMarkovTriple_def]
  exact ⟨fun h x z y ↦ (hmap x y z).symm ▸ h x y z, fun h x y z ↦ hmap x y z ▸ h x z y⟩

/-- Time-reversal symmetry of Markov triples: $X \to Y \to Z$ implies $Z \to Y \to X$. -/
theorem IsMarkovTriple.symm {P : PMF Ω} {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (h : IsMarkovTriple P X Y Z) : IsMarkovTriple P Z Y X := fun z y x ↦ by
  have hmap : (P.map fun ω ↦ (Z ω, Y ω, X ω)) (z, y, x) =
      (P.map fun ω ↦ (X ω, Y ω, Z ω)) (x, y, z) := by
    rw [PMF.map_apply, PMF.map_apply]; refine tsum_congr fun ω ↦ ?_
    split_ifs with h1 h2 <;> simp_all [Prod.mk.injEq]
  rw [hmap, h x y z, mul_comm]

/-- Deterministic post-processing forms a Markov triple $X \to Y \to g(Y)$. -/
theorem isMarkovTriple_of_comp_right [Finite α] [Finite β] [Finite γ] (P : PMF Ω)
    (X : Ω → α) (Y : Ω → β) (g : β → γ) : IsMarkovTriple P X Y (g ∘ Y) := by
  let _ := Fintype.ofFinite α; let _ := Fintype.ofFinite β; let _ := Fintype.ofFinite γ
  rw [isMarkovTriple_iff_condMutualInfo_eq_zero, discreteCondMutualInfo_comm,
    discreteCondMutualInfo_eq_cond_sub, discreteCondEntropy_comp_self,
    show discreteCondEntropy P (g ∘ Y) (fun ω ↦ (X ω, Y ω)) = 0 from
      discreteCondEntropy_comp_self P (g ∘ Prod.snd) fun ω ↦ (X ω, Y ω), sub_self]

/-- Deterministic pre-processing forms a Markov triple $f(Y) \to Y \to Z$. -/
theorem isMarkovTriple_of_comp_left [Finite α] [Finite β] [Finite γ] (P : PMF Ω)
    (f : β → α) (Y : Ω → β) (Z : Ω → γ) : IsMarkovTriple P (f ∘ Y) Y Z :=
  (isMarkovTriple_of_comp_right P Z Y f).symm

/-- Equivalence between `IsMarkovTriple` and measure-theoretic `CondIndepFun`. -/
theorem isMarkovTriple_iff_condIndepFun [Finite α] [Finite β] [Finite γ]
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] {P : PMF Ω} {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    IsMarkovTriple P X Y Z ↔ X ⟂ᵢ[Y, hY; P.toMeasure] Z := by
  let _ := Fintype.ofFinite α; let _ := Fintype.ofFinite β; let _ := Fintype.ofFinite γ
  rw [isMarkovTriple_iff_condMutualInfo_eq_zero,
    discreteCondMutualInfo_eq_zero_iff_condIndepFun hX hZ hY]

/-- Chain rule: $I(X; (Y, Z)) = I(X; Z) + I(X; Y \mid Z)$. -/
theorem discreteMutualInfo_prod_right [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω)
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    discreteMutualInfo P X (fun ω ↦ (Y ω, Z ω)) =
      discreteMutualInfo P X Z + discreteCondMutualInfo P X Y Z := by
  rw [discreteMutualInfo_eq_sub_condEntropy, discreteMutualInfo_eq_sub_condEntropy,
    discreteCondMutualInfo_eq_cond_sub]; ring

/-- Chain rule: $I(X; (Y, Z)) = I(X; Y) + I(X; Z \mid Y)$. -/
theorem discreteMutualInfo_prod_right' [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω)
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    discreteMutualInfo P X (fun ω ↦ (Y ω, Z ω)) =
      discreteMutualInfo P X Y + discreteCondMutualInfo P X Z Y := by
  have he := discreteMutualInfo_comp_equiv_right P (Equiv.prodComm β γ) X (fun ω ↦ (Y ω, Z ω))
  change discreteMutualInfo P X (fun ω ↦ (Z ω, Y ω)) = _ at he
  rw [← he, discreteMutualInfo_prod_right]

/-- Left-argument chain rule: $I((X, Z); Y) = I(Z; Y) + I(X; Y \mid Z)$. -/
theorem discreteMutualInfo_prod_left [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω)
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    discreteMutualInfo P (fun ω ↦ (X ω, Z ω)) Y =
      discreteMutualInfo P Z Y + discreteCondMutualInfo P X Y Z := by
  rw [discreteMutualInfo_comm, discreteMutualInfo_prod_right, discreteMutualInfo_comm P Y Z,
    discreteCondMutualInfo_comm]

/-- **$n$-variable chain rule for mutual information**:
$I(Z; (X_0, \dots, X_{n-1})) = \sum_{k=0}^{n-1} I(Z; X_k \mid X_0, \dots, X_{k-1})$. -/
theorem discreteMutualInfo_chainRule_fin {n : ℕ} {α : Fin n → Type*} [∀ k, Fintype (α k)]
    [Fintype γ] (P : PMF Ω) (Z : Ω → γ) (X : ∀ k : Fin n, Ω → α k) :
    discreteMutualInfo P Z (fun ω (k : Fin n) ↦ X k ω) = ∑ k : Fin n,
      discreteCondMutualInfo P Z (X k)
        (fun ω (j : Fin k.val) ↦ X ⟨j.val, j.isLt.trans k.isLt⟩ ω) := by
  rw [discreteMutualInfo_eq_sub_condEntropy_right, entropy_chainRule_fin,
    discreteCondEntropy_chainRule_fin, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [discreteCondMutualInfo_comm, discreteCondMutualInfo_eq_cond_sub,
    ← discreteCondEntropy_comp_equiv_right P
      (Equiv.prodComm γ (∀ j : Fin k.val, α ⟨j.val, j.isLt.trans k.isLt⟩)) (X k)]; rfl

/-- **Chain rule for mutual information and Markov-chain Data Processing Inequality**:
$I(X; (Y, Z)) = I(X; Z) + I(X; Y \mid Z) = I(X; Y) + I(X; Z \mid Y)$, and whenever
$X \to Y \to Z$ is a Markov chain, $I(X; Z) \le \min(I(X; Y), I(Y; Z))$ with exact equality
characterizations $I(X; Z) = I(X; Y) \iff I(X; Y \mid Z) = 0$ and
$I(X; Z) = I(Y; Z) \iff I(Z; Y \mid X) = 0$. -/
theorem mutualInfo_chainRule_and_markovDPI [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω)
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    (discreteMutualInfo P X (fun ω ↦ (Y ω, Z ω)) =
        discreteMutualInfo P X Z + discreteCondMutualInfo P X Y Z ∧
      discreteMutualInfo P X (fun ω ↦ (Y ω, Z ω)) =
        discreteMutualInfo P X Y + discreteCondMutualInfo P X Z Y) ∧
    (IsMarkovTriple P X Y Z →
      discreteMutualInfo P X Z ≤ min (discreteMutualInfo P X Y) (discreteMutualInfo P Y Z) ∧
      (discreteMutualInfo P X Z = discreteMutualInfo P X Y ↔
        discreteCondMutualInfo P X Y Z = 0) ∧
      (discreteMutualInfo P X Z = discreteMutualInfo P Y Z ↔
        discreteCondMutualInfo P Z Y X = 0)) := by
  refine ⟨⟨discreteMutualInfo_prod_right P X Y Z, discreteMutualInfo_prod_right' P X Y Z⟩, ?_⟩
  intro hMC
  have hmc0 := (isMarkovTriple_iff_condMutualInfo_eq_zero P X Y Z).1 hMC
  have h1 := discreteMutualInfo_prod_right P X Y Z
  rw [discreteMutualInfo_prod_right', hmc0, add_zero] at h1
  have h2 := discreteMutualInfo_prod_right P Z Y X
  rw [discreteMutualInfo_prod_right', discreteCondMutualInfo_comm, hmc0, add_zero,
    discreteMutualInfo_comm P Z X, discreteMutualInfo_comm P Z Y] at h2
  have := discreteCondMutualInfo_nonneg P X Y Z; have := discreteCondMutualInfo_nonneg P Z Y X
  exact ⟨le_min (by linarith) (by linarith),
    ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩, ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩⟩

/-- Deterministic post-processing DPI on the right: $I(X; g(Y)) \le I(X; Y)$. -/
theorem discreteMutualInfo_comp_right_le [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω)
    (X : Ω → α) (Y : Ω → β) (g : β → γ) :
    discreteMutualInfo P X (g ∘ Y) ≤ discreteMutualInfo P X Y :=
  ((mutualInfo_chainRule_and_markovDPI P X Y (g ∘ Y)).2
    (isMarkovTriple_of_comp_right P X Y g)).1.trans (min_le_left _ _)

/-- Deterministic pre-processing DPI on the left: $I(f(X); Y) \le I(X; Y)$. -/
theorem discreteMutualInfo_comp_left_le [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω)
    (X : Ω → α) (Y : Ω → β) (f : α → γ) :
    discreteMutualInfo P (f ∘ X) Y ≤ discreteMutualInfo P X Y := by
  rw [discreteMutualInfo_comm P (f ∘ X) Y, discreteMutualInfo_comm P X Y]
  exact discreteMutualInfo_comp_right_le P Y X f

/-- Measure-theoretic `CondIndepFun` form of the Data Processing Inequality. -/
theorem discreteMutualInfo_dpi_of_condIndepFun [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] {P : PMF Ω} {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hCI : X ⟂ᵢ[Y, hY; P.toMeasure] Z) :
    discreteMutualInfo P X Z ≤ min (discreteMutualInfo P X Y) (discreteMutualInfo P Y Z) :=
  ((mutualInfo_chainRule_and_markovDPI P X Y Z).2
    ((isMarkovTriple_iff_condIndepFun hX hY hZ).2 hCI)).1

end ChainRulesAndDPI

/-! ### 3. Concavity, Convexity, Tensorization, and Product Superadditivity -/

section GeometryAndTensorization

variable {Ω α β : Type*}

/-- **Concavity of mutual information in input distribution**:
$a\, I(p_1, W) + b\, I(p_2, W) \le I(a p_1 + b p_2, W)$ for $a + b = 1$. -/
theorem discreteMutualInfo_concave_left [Fintype α] [Fintype β] {a b : ℝ≥0} (hab : a + b = 1)
    (p₁ p₂ : PMF α) (W : DiscreteChannel α β) :
    (a : ℝ) * discreteMutualInfo (channelJointPMF p₁ W) Prod.fst Prod.snd +
        (b : ℝ) * discreteMutualInfo (channelJointPMF p₂ W) Prod.fst Prod.snd ≤
      discreteMutualInfo (channelJointPMF (p₁.mix hab p₂) W) Prod.fst Prod.snd := by
  simp only [discreteMutualInfo_channelJointPMF]
  exact add_mul_channelMutualInfoNat_le_mix hab p₁ p₂ W

/-- **Convexity of mutual information in transition channel**:
$I(p, a W_1 + b W_2) \le a\, I(p, W_1) + b\, I(p, W_2)$ for $a + b = 1$. -/
theorem discreteMutualInfo_convex_right [Fintype α] [Fintype β] {a b : ℝ≥0} (hab : a + b = 1)
    (p : PMF α) (W₁ W₂ : DiscreteChannel α β) :
    discreteMutualInfo (channelJointPMF p (channelMix hab W₁ W₂)) Prod.fst Prod.snd ≤
      (a : ℝ) * discreteMutualInfo (channelJointPMF p W₁) Prod.fst Prod.snd +
        (b : ℝ) * discreteMutualInfo (channelJointPMF p W₂) Prod.fst Prod.snd := by
  simp only [discreteMutualInfo_channelJointPMF]
  exact channelMutualInfoNat_channelMix_le hab p W₁ W₂

/-- **Tensorization / subadditivity under homogeneous memoryless channels**:
$I(X^n; Y^n) \le \sum_{i=0}^{n-1} I(X_i; Y_i)$ under $P_{Y^n \mid X^n} = W^n$. -/
theorem discreteMutualInfo_dmcExtend_le_sum [Fintype α] [Fintype β] (n : ℕ)
    (W : DiscreteChannel α β) (q : PMF (Fin n → α)) :
    discreteMutualInfo (channelJointPMF q (dmcExtend n W)) Prod.fst Prod.snd ≤
      ∑ i : Fin n,
        discreteMutualInfo (channelJointPMF (q.map fun x ↦ x i) W) Prod.fst Prod.snd := by
  simp only [discreteMutualInfo_channelJointPMF,
    channelMutualInfoNat_eq_log_two_mul_channelMutualInfo, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (channelMutualInfo_dmcExtend_le_sum n W q) log_two_pos_chain.le

private lemma map_eval_pi_gen {ι : Type*} [Fintype ι] {γ : ι → Type*}
    (p : ∀ j, PMF (γ j)) (i : ι) : (PMF.pi p).map (fun y ↦ y i) = p i := by
  classical
  let eqv := (Equiv.piSplitAt i γ).symm
  ext a; rw [PMF.map_apply, ← eqv.tsum_eq, _root_.tsum_prod']
  have hprod : ∀ (b : γ i) (g : ∀ j : {j // j ≠ i}, γ j.1),
      PMF.pi p (eqv (b, g)) = p i b * PMF.pi (fun j : {j // j ≠ i} ↦ p j.1) g := fun b g ↦ by
    rw [PMF.pi_apply, PMF.pi_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      show eqv (b, g) i = b by simp [eqv]]; congr 1
    let esub : ↥(Finset.univ.erase i) ≃ {j : ι // j ≠ i} :=
      ⟨fun j ↦ ⟨j.1, (Finset.mem_erase.mp j.2).1⟩,
       fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← Finset.prod_coe_sort (Finset.univ.erase i), ← esub.symm.prod_comp]
    exact Finset.prod_congr rfl fun j _ ↦ by
      simpa [esub] using congrArg (p j.1) (show eqv (b, g) j.1 = g j by simp [eqv, j.2])
  have hrow : ∀ b : γ i, (∑' g : ∀ j : {j // j ≠ i}, γ j.1,
      if a = eqv (b, g) i then PMF.pi p (eqv (b, g)) else 0) = if a = b then p i b else 0 :=
        fun b ↦ by
    simp_rw [show ∀ g, eqv (b, g) i = b from fun g ↦ by simp [eqv], hprod b]
    by_cases hab : a = b <;>
      [simp only [hab, ↓reduceIte, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]; simp [hab]]
  simp_rw [hrow]; rw [tsum_eq_single a] <;> [simp; (intro b hb; simp [hb.symm])]

private lemma sum_toReal_mul_comp_gen {γ δ : Type*} [Fintype γ] [Fintype δ] (q : PMF γ)
    (f : γ → δ) (φ : δ → ℝ) :
    (∑ a : γ, (q a).toReal * φ (f a)) = ∑ b : δ, (q.map f b).toReal * φ b := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (fun a _ ↦ Finset.mem_univ (f a))]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have heq : q.map f b = ∑ a with f a = b, q a := by
    rw [PMF.map_apply, tsum_fintype, Finset.sum_filter]
    exact Finset.sum_congr rfl fun a _ ↦ by
      by_cases hfa : f a = b <;> [simp [hfa]; simp [hfa, Ne.symm hfa]]
  rw [heq, ENNReal.toReal_sum fun a _ ↦ q.apply_ne_top a, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]

/-- **Tensorization / subadditivity under heterogeneous memoryless channels**:
$I(X; Y) \le \sum_i I(X_i; Y_i)$ when $P_{Y \mid X}(y \mid x) = \prod_i W_i(y_i \mid x_i)$. -/
theorem discreteMutualInfo_piChannel_le_sum {ι : Type*} [DecidableEq ι] [Fintype ι]
    {α β : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]
    (W : ∀ i, DiscreteChannel (α i) (β i)) (q : PMF (∀ i, α i)) :
    discreteMutualInfo (channelJointPMF q (fun x ↦ PMF.pi fun i ↦ W i (x i))) Prod.fst Prod.snd ≤
      ∑ i : ι,
        discreteMutualInfo (channelJointPMF (q.map fun x ↦ x i) (W i)) Prod.fst Prod.snd := by
  let Wpi : DiscreteChannel (∀ i, α i) (∀ i, β i) := fun x ↦ PMF.pi fun i ↦ W i (x i)
  let r := channelOutputPMF q Wpi; let rProd : PMF (∀ i, β i) := PMF.pi fun i ↦ r.map (fun y ↦ y i)
  have hmarg : ∀ i, r.map (fun y ↦ y i) = channelOutputPMF (q.map fun x ↦ x i) (W i) := fun i ↦ by
    rw [show r = channelOutputPMF q Wpi from rfl, channelOutputPMF_def, channelOutputPMF_def,
      PMF.map_bind, PMF.bind_map]; congr 1; funext x; exact map_eval_pi_gen (fun j ↦ W j (x j)) i
  have hle := pmfShannonEntropy_le_pmfCrossEntropy r rProd
  rw [pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal, pmfCrossEntropy_fintype fun y hy ↦ by
    rw [PMF.support_pi]; exact fun i _ ↦ (PMF.mem_support_map_iff _ r (y i)).mpr ⟨y, hy,
      rfl⟩] at hle
  have hrhs : (∑ y : ∀ i, β i, -(r y).toReal * Real.log (rProd y).toReal) =
      ∑ i : ι, pmfShannonEntropyReal (r.map (fun y ↦ y i)) := by
    have ht : ∀ y, -(r y).toReal * Real.log (rProd y).toReal =
        ∑ i, (r y).toReal * (-Real.log (r.map (fun z ↦ z i) (y i)).toReal) := fun y ↦ by
      by_cases hry : r y = 0
      · simp [hry]
      · have hi : ∀ i, (r.map (fun z ↦ z i) (y i)).toReal ≠ 0 := fun i ↦ (ENNReal.toReal_pos
          (((r.map _).mem_support_iff _).mp ((PMF.mem_support_map_iff _ r (y i)).mpr
            ⟨y, (r.mem_support_iff y).mpr hry, rfl⟩)) ((r.map _).apply_ne_top _)).ne'
        rw [show (rProd y).toReal = ∏ i, (r.map (fun z ↦ z i) (y i)).toReal from by
            simp only [rProd, PMF.pi_apply, ENNReal.toReal_prod],
          Real.log_prod fun i _ ↦ hi i, neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [ht]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_toReal_mul_comp_gen r (fun z ↦ z i) (fun b ↦ -Real.log (r.map (fun z ↦ z i) b).toReal),
      pmfShannonEntropyReal_def]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [Real.negMulLog_def]; ring
  have hout : pmfShannonEntropyReal r ≤
      ∑ i : ι, pmfShannonEntropyReal (channelOutputPMF (q.map fun x ↦ x i) (W i)) :=
    ((ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ ↦ pmfShannonEntropyReal_nonneg _)).mp
      (hrhs ▸ hle)).trans_eq (Finset.sum_congr rfl fun i _ ↦ by rw [hmarg i])
  have hcond : (∑ x : ∀ i, α i, (q x).toReal * pmfShannonEntropyReal (Wpi x)) = ∑ i : ι,
      ∑ x_i : α i, ((q.map (fun x ↦ x i)) x_i).toReal * pmfShannonEntropyReal (W i x_i) := by
    simp_rw [show ∀ x, pmfShannonEntropyReal (Wpi x) = ∑ i, pmfShannonEntropyReal (W i (x i))
      from fun x ↦ pmfShannonEntropyReal_pi fun i ↦ W i (x i), Finset.mul_sum]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦
      sum_toReal_mul_comp_gen q (fun x ↦ x i) (fun x_i ↦ pmfShannonEntropyReal (W i x_i))
  simp only [discreteMutualInfo_channelJointPMF, channelMutualInfoNat_eq_sub_pmfShannonEntropyReal,
    Finset.sum_sub_distrib]; linarith

/-- **Superadditivity of mutual information under independent inputs** ($n$-ary form). -/
theorem discreteMutualInfo_product_superadditive {n : ℕ} {α β : Fin n → Type*}
    [∀ k, Fintype (α k)] [∀ k, Fintype (β k)] (P : PMF Ω)
    (X : ∀ k : Fin n, Ω → α k) (Y : ∀ k : Fin n, Ω → β k)
    (hind : P.map (fun ω (k : Fin n) ↦ X k ω) = PMF.pi fun k ↦ P.map (X k)) :
    ∑ k : Fin n, discreteMutualInfo P (X k) (Y k) ≤
      discreteMutualInfo P (fun ω (k : Fin n) ↦ X k ω) (fun ω (k : Fin n) ↦ Y k ω) := by
  rw [discreteMutualInfo_eq_sub_condEntropy, discreteEntropy_eq_sum_of_pi P X hind,
    discreteCondEntropy_chainRule_fin]
  have hcond : ∑ k : Fin n, discreteCondEntropy P (X k)
        (fun ω ↦ (fun j : Fin k.val ↦ X ⟨j.val, j.isLt.trans k.isLt⟩ ω, fun i ↦ Y i ω)) ≤
      ∑ k : Fin n, discreteCondEntropy P (X k) (Y k) :=
    Finset.sum_le_sum fun k _ ↦ condEntropy_le_proj P (X k) _ (fun p ↦ p.2 k) (Y k) rfl
  simp only [discreteMutualInfo_eq_sub_condEntropy, Finset.sum_sub_distrib]; linarith

/-- **Superadditivity of mutual information under two independent inputs**. -/
theorem discreteMutualInfo_pair_superadditive {α₁ α₂ β₁ β₂ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    (P : PMF Ω) (X₁ : Ω → α₁) (X₂ : Ω → α₂) (Y₁ : Ω → β₁) (Y₂ : Ω → β₂)
    (hind : ∀ (x₁ : α₁) (x₂ : α₂),
      (P.map fun ω ↦ (X₁ ω, X₂ ω)) (x₁, x₂) = P.map X₁ x₁ * P.map X₂ x₂) :
    discreteMutualInfo P X₁ Y₁ + discreteMutualInfo P X₂ Y₂ ≤
      discreteMutualInfo P (fun ω ↦ (X₁ ω, X₂ ω)) (fun ω ↦ (Y₁ ω, Y₂ ω)) := by
  have hH12 : discreteEntropy P (fun ω ↦ (X₁ ω, X₂ ω)) =
      discreteEntropy P X₁ + discreteEntropy P X₂ := by
    linarith [discreteMutualInfo_eq_add_sub_joint P X₁ X₂,
      (discreteMutualInfo_eq_zero_iff P X₁ X₂).2 hind]
  rw [discreteMutualInfo_eq_sub_condEntropy P X₁ Y₁, discreteMutualInfo_eq_sub_condEntropy P X₂ Y₂,
    discreteMutualInfo_eq_sub_condEntropy P _ _, hH12,
    discreteCondEntropy_prod_left P X₁ X₂ (fun ω ↦ (Y₁ ω, Y₂ ω))]
  linarith [condEntropy_le_proj P X₁ (fun ω ↦ (X₂ ω, (Y₁ ω, Y₂ ω))) (fun p ↦ p.2.1) Y₁ rfl,
    condEntropy_le_proj P X₂ (fun ω ↦ (Y₁ ω, Y₂ ω)) (fun p ↦ p.2) Y₂ rfl]

/-- Measure-theoretic `iIndepFun` variant of `discreteMutualInfo_product_superadditive`. -/
theorem discreteMutualInfo_product_superadditive_of_iIndepFun {n : ℕ} {α β : Fin n → Type*}
    [∀ k, Fintype (α k)] [∀ k, Fintype (β k)]
    [MeasurableSpace Ω] [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSingletonClass (α k)]
    {P : PMF Ω} {X : ∀ k : Fin n, Ω → α k} (Y : ∀ k : Fin n, Ω → β k)
    (hX : ∀ k, Measurable (X k)) (hind : iIndepFun X P.toMeasure) :
    ∑ k : Fin n, discreteMutualInfo P (X k) (Y k) ≤
      discreteMutualInfo P (fun ω (k : Fin n) ↦ X k ω) (fun ω (k : Fin n) ↦ Y k ω) := by
  have hmX : Measurable (fun ω (k : Fin n) ↦ X k ω) := Measurable.of_eval hX
  refine discreteMutualInfo_product_superadditive P X Y ?_
  ext f; rw [← PMF.toMeasure_apply_singleton _ f (measurableSet_singleton f),
    ← PMF.toMeasure_map _ P hmX, PMF.pi_apply]
  conv_lhs => rw [(multiInfo_eq_zero_iff (μ := P.toMeasure.map fun ω k ↦ X k ω)).1
    ((multiInfo_map_eq_zero_iff_iIndepFun (P := P.toMeasure) (X := X)
      (fun k ↦ (hX k).aemeasurable)).2 hind)]
  simp_rw [fun k ↦ show (P.toMeasure.map fun ω r ↦ X r ω).map (Function.eval k) =
    P.toMeasure.map (X k) from by rw [Measure.map_map (measurable_pi_apply k) hmX]; rfl]
  rw [← Set.univ_pi_singleton, Measure.pi_pi]
  exact Finset.prod_congr rfl fun k _ ↦ by
    rw [PMF.toMeasure_map (X k) P (hX k),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

end GeometryAndTensorization

/-! ### 4. Sharp and Weakened Fano Inequalities -/

section Fano

variable {Ω α β : Type*}

/-- Probability of estimation error $P_e = \Pr(X \neq \hat{X})$. -/
@[expose] def discreteErrorProb [DecidableEq α] (P : PMF Ω) (X Xhat : Ω → α) : ℝ :=
  ((P.map fun ω ↦ decide (X ω ≠ Xhat ω)) true).toReal

/-- Definitional unfolding of `discreteErrorProb`. -/
lemma discreteErrorProb_def [DecidableEq α] (P : PMF Ω) (X Xhat : Ω → α) :
    discreteErrorProb P X Xhat = ((P.map fun ω ↦ decide (X ω ≠ Xhat ω)) true).toReal := rfl

/-- Finite-sum formula for `discreteErrorProb` over pairs `(x, x̂) : α × α`. -/
theorem discreteErrorProb_eq_sum [Fintype α] [DecidableEq α] (P : PMF Ω) (X Xhat : Ω → α) :
    discreteErrorProb P X Xhat =
      ∑ z : α × α, if z.1 ≠ z.2 then ((P.map fun ω ↦ (X ω, Xhat ω)) z).toReal else 0 := by
  let f : α × α → Bool := fun z ↦ decide (z.1 ≠ z.2)
  rw [discreteErrorProb_def, show (fun ω ↦ decide (X ω ≠ Xhat ω)) = f ∘ fun ω ↦ (X ω, Xhat ω)
      from rfl, ← PMF.map_comp, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun z _ ↦ by
      split_ifs <;> [exact (P.map _).apply_ne_top z; exact ENNReal.zero_ne_top]]
  exact Finset.sum_congr rfl fun z _ ↦ by by_cases hz : z.1 ≠ z.2 <;> simp [f, hz]

/-- Bridge between `discreteErrorProb` and `P.toMeasure.real {ω | X ω ≠ Xhat ω}`. -/
theorem discreteErrorProb_eq_toMeasure_real [Finite α] [DecidableEq α] [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] (P : PMF Ω) (X Xhat : Ω → α)
    (hX : Measurable X) (hXhat : Measurable Xhat) :
    discreteErrorProb P X Xhat = P.toMeasure.real {ω | X ω ≠ Xhat ω} := by
  have hm : Measurable (fun ω ↦ decide (X ω ≠ Xhat ω)) := Measurable.comp
    (g := fun z : α × α ↦ decide (z.1 ≠ z.2)) (fun _ _ ↦ (Set.toFinite _).measurableSet)
    (hX.prodMk hXhat)
  rw [discreteErrorProb_def, ← PMF.toMeasure_apply_singleton _ true (measurableSet_singleton true),
    ← PMF.toMeasure_map _ P hm, Measure.real, Measure.map_apply hm (measurableSet_singleton true)]
  congr 2; ext ω; simp

/-- Nonnegativity of `discreteErrorProb`. -/
theorem discreteErrorProb_nonneg [DecidableEq α] (P : PMF Ω) (X Xhat : Ω → α) :
    0 ≤ discreteErrorProb P X Xhat := ENNReal.toReal_nonneg

/-- Upper bound `discreteErrorProb ≤ 1`. -/
theorem discreteErrorProb_le_one [DecidableEq α] (P : PMF Ω) (X Xhat : Ω → α) :
    discreteErrorProb P X Xhat ≤ 1 :=
  ENNReal.toReal_mono ENNReal.one_ne_top ((P.map _).coe_le_one true)

/-- Error probability of exact recovery vanishes. -/
@[simp, grind =] theorem discreteErrorProb_self [DecidableEq α] (P : PMF Ω) (X : Ω → α) :
    discreteErrorProb P X X = 0 := by
  rw [discreteErrorProb_def, show (fun ω ↦ decide (X ω ≠ X ω)) = Function.const Ω false from
    funext fun ω ↦ by simp, PMF.map_const]; simp

/-- **Sharp Fano inequality (nats and base-2 bits)**:
$H(X \mid Y) \le H(X \mid \hat{X}) \le h_2(P_e) + P_e \log(\lvert \mathcal{X} \rvert - 1)$,
together with the corresponding base-$2$ bits inequalities. -/
theorem fanoInequality_sharp_binaryEntropy [Fintype α] [Fintype β] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) (P : PMF Ω) (X : Ω → α) (Y : Ω → β) (g : β → α) :
    let pe := discreteErrorProb P X (g ∘ Y)
    (discreteCondEntropy P X Y ≤ discreteCondEntropy P X (g ∘ Y) ∧
      discreteCondEntropy P X (g ∘ Y) ≤
        Real.binEntropy pe + pe * Real.log ((Fintype.card α : ℝ) - 1)) ∧
    (discreteCondEntropy P X Y / Real.log 2 ≤ discreteCondEntropy P X (g ∘ Y) / Real.log 2 ∧
      discreteCondEntropy P X (g ∘ Y) / Real.log 2 ≤
        Real.binEntropy pe / Real.log 2 + pe * Real.logb 2 ((Fintype.card α : ℝ) - 1)) := by
  intro pe; have h1 := discreteCondEntropy_le_comp_right P X Y g
  have hpe : pe = (toTopPMFChain P).toMeasure.real
      {ω | id (toTopRVChain (g ∘ Y) ω) ≠ toTopRVChain X ω} := by
    rw [show pe = discreteErrorProb (toTopPMFChain P) (toTopRVChain X) (toTopRVChain (g ∘ Y))
        from rfl, discreteErrorProb_eq_toMeasure_real _ _ _ measurable_from_top measurable_from_top]
    congr 1; ext ω; simp [ne_comm]
  have hfano : discreteCondEntropy P X (g ∘ Y) ≤
      Real.binEntropy pe + pe * Real.log ((Fintype.card α : ℝ) - 1) := by
    have hc := condEntropyRVReal_le_binEntropy_add_mul_log (X := TopMeasChain α)
      (Y := TopMeasChain α) hcard (U := toTopRVChain X) (V := toTopRVChain (g ∘ Y))
      (P := (toTopPMFChain P).toMeasure) measurable_from_top.aemeasurable
      measurable_from_top.aemeasurable (gHat := id) measurable_from_top
    rwa [← discreteCondEntropy_eq_top P X (g ∘ Y), ← hpe] at hc
  exact ⟨⟨h1, hfano⟩, ⟨div_le_div_of_nonneg_right h1 log_two_pos_chain.le, by
    rw [Real.logb, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right hfano log_two_pos_chain.le⟩⟩

/-- Direct conditional-entropy Fano bound (nats). -/
theorem discreteCondEntropy_le_binEntropy_add_mul_log [Fintype α] [Fintype β] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) (P : PMF Ω) (X : Ω → α) (Y : Ω → β) (g : β → α) :
    let pe := discreteErrorProb P X (g ∘ Y)
    discreteCondEntropy P X Y ≤
      Real.binEntropy pe + pe * Real.log ((Fintype.card α : ℝ) - 1) :=
  let h := fanoInequality_sharp_binaryEntropy hcard P X Y g; h.1.1.trans h.1.2

private lemma logb_sub_div_chain (a b : ℝ) :
    (a / Real.log 2 - 1) / Real.logb 2 b = (a - Real.log 2) / Real.log b := by
  rw [Real.logb, show a / Real.log 2 - 1 = (a - Real.log 2) / Real.log 2 by
    rw [sub_div, div_self log_two_pos_chain.ne'], div_div_div_cancel_right₀ log_two_pos_chain.ne']

/-- **Weakened Fano error-probability lower bound** for $2 \le \lvert \mathcal{X} \rvert$. -/
theorem fanoInequality_errorProb_lowerBound_of_two_le [Fintype α] [Fintype β] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) (P : PMF Ω) (X : Ω → α) (Y : Ω → β) (g : β → α) :
    let pe := discreteErrorProb P X (g ∘ Y)
    discreteCondEntropy P X Y - Real.log 2 ≤ pe * Real.log ((Fintype.card α : ℝ) - 1) ∧
      (discreteCondEntropy P X Y - Real.log 2) / Real.log (Fintype.card α : ℝ) ≤ pe ∧
      (discreteCondEntropy P X Y / Real.log 2 - 1) / Real.logb 2 (Fintype.card α : ℝ) ≤ pe := by
  intro pe; have hcardR : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hcard
  have haff : discreteCondEntropy P X Y - Real.log 2 ≤
      pe * Real.log ((Fintype.card α : ℝ) - 1) := by
    linarith [discreteCondEntropy_le_binEntropy_add_mul_log hcard P X Y g,
      Real.binEntropy_le_log_two (p := pe)]
  have hnat : (discreteCondEntropy P X Y - Real.log 2) / Real.log (Fintype.card α : ℝ) ≤ pe :=
    (div_le_iff₀ (Real.log_pos (by linarith))).2 (haff.trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by linarith) (by linarith)) (discreteErrorProb_nonneg P X (g ∘ Y))))
  exact ⟨haff, hnat, by rw [logb_sub_div_chain]; exact hnat⟩

/-- **Weakened Fano error-probability lower bound** for $3 \le \lvert \mathcal{X} \rvert$. -/
theorem fanoInequality_errorProb_lowerBound [Fintype α] [Fintype β] [DecidableEq α]
    (hcard : 3 ≤ Fintype.card α) (P : PMF Ω) (X : Ω → α) (Y : Ω → β) (g : β → α) :
    let pe := discreteErrorProb P X (g ∘ Y)
    (discreteCondEntropy P X Y - Real.log 2) / Real.log ((Fintype.card α : ℝ) - 1) ≤ pe ∧
      (discreteCondEntropy P X Y - Real.log 2) / Real.log (Fintype.card α : ℝ) ≤ pe ∧
      (discreteCondEntropy P X Y / Real.log 2 - 1) / Real.logb 2 ((Fintype.card α : ℝ) - 1) ≤ pe ∧
      (discreteCondEntropy P X Y / Real.log 2 - 1) / Real.logb 2 (Fintype.card α : ℝ) ≤ pe ∧
      (Real.log 2 ≤ discreteCondEntropy P X Y →
        (discreteCondEntropy P X Y - Real.log 2) / Real.log (Fintype.card α : ℝ) ≤
          (discreteCondEntropy P X Y - Real.log 2) / Real.log ((Fintype.card α : ℝ) - 1)) := by
  intro pe; have hcardR : (3 : ℝ) ≤ Fintype.card α := by exact_mod_cast hcard
  have h2 := fanoInequality_errorProb_lowerBound_of_two_le (by omega) P X Y g
  have hlog1 : 0 < Real.log ((Fintype.card α : ℝ) - 1) := Real.log_pos (by linarith)
  have hnat1 := (div_le_iff₀ hlog1).2 h2.1
  exact ⟨hnat1, h2.2.1, by rw [logb_sub_div_chain]; exact hnat1, h2.2.2, fun hge ↦
    div_le_div_of_nonneg_left (sub_nonneg.2 hge) hlog1
      (Real.log_le_log (by linarith) (by linarith))⟩

end Fano

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma pmf_map_bool_eq_inv2_chain (f : Bool × Bool → Bool) (y : Bool)
    (hy : (if y = f (false, false) then (4 : ℝ)⁻¹ else 0) +
        (if y = f (false, true) then 4⁻¹ else 0) + ((if y = f (true, false) then 4⁻¹ else 0) +
        (if y = f (true, true) then 4⁻¹ else 0)) = 2⁻¹) :
    (PMF.uniformFintype (Bool × Bool)).map f y = (2 : ℝ≥0∞)⁻¹ := by
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (by norm_num), PMF.map_apply,
    tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  repeat rw [ENNReal.toReal_add (by split_ifs <;> simp) (by split_ifs <;> simp)]
  simp only [apply_ite ENNReal.toReal, ENNReal.toReal_zero,
    show ∀ z, (PMF.uniformFintype (Bool × Bool) z).toReal = (4 : ℝ)⁻¹ from fun z ↦ by
      simp [PMF.uniformFintype_apply]]
  rw [show (2 : ℝ≥0∞)⁻¹.toReal = (2 : ℝ)⁻¹ by norm_num]
  by_cases h00 : y = f (false, false) <;> by_cases h01 : y = f (false, true) <;>
    by_cases h10 : y = f (true, false) <;> by_cases h11 : y = f (true, true) <;>
    simp only [h00, h01, h10, h11, ↓reduceIte, add_zero] at hy ⊢ <;> linarith

/-- **Non-vacuity and sharpness witness bundle** covering strict Markov DPI loss,
exact Fano equality attainment on `Fin 3`, strict superadditivity under independent inputs,
and strict input concavity / channel convexity. -/
private theorem exists_mutualInfoChain_witness :
    (∃ (P : PMF (Bool × Bool)) (X Z : Bool × Bool → Bool) (Y : Bool × Bool → Bool × Bool),
      IsMarkovTriple P X Y Z ∧ 0 < discreteMutualInfo P X Z ∧
        discreteMutualInfo P X Z < discreteMutualInfo P X Y ∧
        discreteMutualInfo P X Z < discreteMutualInfo P Y Z) ∧
    (∃ (P : PMF (Fin 3 × Fin 3)) (X Y : Fin 3 × Fin 3 → Fin 3) (g : Fin 3 → Fin 3),
      let pe := discreteErrorProb P X (g ∘ Y)
      0 < pe ∧ pe < 1 ∧
        discreteCondEntropy P X Y =
          Real.binEntropy pe + pe * Real.log ((Fintype.card (Fin 3) : ℝ) - 1)) ∧
    (∃ (P : PMF (Bool × Bool)) (X₁ X₂ Y₁ Y₂ : Bool × Bool → Bool),
      (∀ x₁ x₂, (P.map fun ω ↦ (X₁ ω, X₂ ω)) (x₁, x₂) = P.map X₁ x₁ * P.map X₂ x₂) ∧
        discreteMutualInfo P X₁ Y₁ + discreteMutualInfo P X₂ Y₂ <
          discreteMutualInfo P (fun ω ↦ (X₁ ω, X₂ ω)) (fun ω ↦ (Y₁ ω, Y₂ ω))) ∧
    (∃ (p₁ p₂ : PMF Bool) (W : DiscreteChannel Bool Bool) (a b : ℝ≥0) (hab : a + b = 1),
      (a : ℝ) * discreteMutualInfo (channelJointPMF p₁ W) Prod.fst Prod.snd +
          (b : ℝ) * discreteMutualInfo (channelJointPMF p₂ W) Prod.fst Prod.snd <
        discreteMutualInfo (channelJointPMF (p₁.mix hab p₂) W) Prod.fst Prod.snd) ∧
    (∃ (p : PMF Bool) (W₁ W₂ : DiscreteChannel Bool Bool) (a b : ℝ≥0) (hab : a + b = 1),
      discreteMutualInfo (channelJointPMF p (channelMix hab W₁ W₂)) Prod.fst Prod.snd <
        (a : ℝ) * discreteMutualInfo (channelJointPMF p W₁) Prod.fst Prod.snd +
          (b : ℝ) * discreteMutualInfo (channelJointPMF p W₂) Prod.fst Prod.snd) := by
  let Pbool := PMF.uniformFintype (Bool × Bool)
  have hPbool : ∀ z, Pbool z = (4 : ℝ≥0∞)⁻¹ := fun z ↦ by simp [Pbool, PMF.uniformFintype_apply]
  have hPbool_fst : ∀ x, Pbool.map Prod.fst x = (2 : ℝ≥0∞)⁻¹ := fun x ↦
    pmf_map_bool_eq_inv2_chain Prod.fst x (by cases x <;> norm_num)
  have hPbool_snd : ∀ y, Pbool.map Prod.snd y = (2 : ℝ≥0∞)⁻¹ := fun y ↦
    pmf_map_bool_eq_inv2_chain Prod.snd y (by cases y <;> norm_num)
  have hPid : Pbool.map (fun ω : Bool × Bool ↦ (ω.1, ω.2)) = Pbool := PMF.map_id Pbool
  have hab : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by ext; norm_num
  have hid : discreteMutualInfo (channelJointPMF (PMF.uniformFintype Bool)
      (PMF.pure : DiscreteChannel Bool Bool)) Prod.fst Prod.snd = Real.log 2 := by
    rw [discreteMutualInfo_channelJointPMF, channelMutualInfoNat_idChannel,
      (pmfShannonEntropyReal_eq_log_card_iff _).2 rfl]; simp [Fintype.card_bool]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · let X : Bool × Bool → Bool := fun p ↦ p.1 || p.2
    let Y : Bool × Bool → Bool × Bool := id; let Z : Bool × Bool → Bool := Prod.fst
    have hMC := isMarkovTriple_of_comp_left Pbool (fun q : Bool × Bool ↦ q.1 || q.2) Y Z
    have hdpi := (mutualInfo_chainRule_and_markovDPI Pbool X Y Z).2 hMC
    have hXZ : 0 < discreteMutualInfo Pbool X Z := by
      refine lt_of_le_of_ne (discreteMutualInfo_nonneg _ _ _) (Ne.symm fun h0 ↦ ?_)
      have h := congrArg ENNReal.toReal ((discreteMutualInfo_eq_zero_iff Pbool X Z).1 h0 false true)
      simp only [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, hPbool, X, Z,
        ENNReal.toReal_mul] at h; norm_num at h
    have hXYZ : discreteCondMutualInfo Pbool X Y Z ≠ 0 := fun h0 ↦ by
      have h := congrArg ENNReal.toReal (((condMutualInfo_nonneg_eq_zero_iff_condIndep Pbool
        X Y Z).2.1 h0) false (false, false) false)
      simp only [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, hPbool, X, Y, Z,
        ENNReal.toReal_mul] at h; norm_num at h
    have hZYX : discreteCondMutualInfo Pbool Z Y X ≠ 0 := fun h0 ↦ by
      have h := congrArg ENNReal.toReal (((condMutualInfo_nonneg_eq_zero_iff_condIndep Pbool
        Z Y X).2.1 h0) false (false, true) true)
      simp only [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool, hPbool, X,
        Y, Z, ENNReal.toReal_mul, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false,
        Bool.or_false, Bool.or_true, and_true, and_false, true_and, false_and, ↓reduceIte,
        add_zero, zero_add] at h; repeat rw [ENNReal.toReal_add (by simp) (by simp)] at h
      norm_num at h
    exact ⟨Pbool, X, Z, Y, hMC, hXZ,
      lt_of_le_of_ne (hdpi.1.trans (min_le_left _ _)) fun heq ↦ hXYZ (hdpi.2.1.1 heq),
      lt_of_le_of_ne (hdpi.1.trans (min_le_right _ _)) fun heq ↦ hZYX (hdpi.2.2.1 heq)⟩
  · have hne : ((0 : Fin 3) ≠ 1 ∧ (0 : Fin 3) ≠ 2) ∧ ((1 : Fin 3) ≠ 0 ∧ (1 : Fin 3) ≠ 2) ∧
        ((2 : Fin 3) ≠ 0 ∧ (2 : Fin 3) ≠ 1) := by decide
    let w : Fin 3 × Fin 3 → ℝ := fun z ↦ if z.1 = z.2 then 6⁻¹ else 12⁻¹
    have hnn : ∀ z, 0 ≤ w z := fun z ↦ by dsimp [w]; split_ifs <;> positivity
    let P := PMF.ofFintype (fun z ↦ ENNReal.ofReal (w z)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ hnn z, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_three, w, ↓reduceIte, hne]; norm_num)
    have hPid3 : P.map (fun ω : Fin 3 × Fin 3 ↦ (ω.1, ω.2)) = P := PMF.map_id P
    have hPr : ∀ i j : Fin 3, (P (i, j)).toReal = if i = j then (6 : ℝ)⁻¹ else (12 : ℝ)⁻¹ :=
      fun i j ↦ by simp [P, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hnn (i, j)), w]
    have hsnd : ∀ j, (P.map Prod.snd j).toReal = (3 : ℝ)⁻¹ := fun j ↦ by
      rw [pmf_map_prod_snd_toReal P Prod.fst Prod.snd j, hPid3]
      fin_cases j <;> simp only [Fin.sum_univ_three, hPr] <;> norm_num
    have hpe : discreteErrorProb P Prod.fst (id ∘ Prod.snd) = 2⁻¹ := by
      rw [discreteErrorProb_eq_sum, Fintype.sum_prod_type,
        show P.map (fun ω : Fin 3 × Fin 3 ↦ (ω.1, (id ∘ Prod.snd) ω)) = P from PMF.map_id P]
      simp only [Fin.sum_univ_three, hPr, ne_eq, hne, not_false_eq_true, not_true_eq_false,
        ↓reduceIte]; norm_num
    refine ⟨P, Prod.fst, Prod.snd, id, by rw [hpe]; norm_num, by rw [hpe]; norm_num, ?_⟩
    rw [discreteCondEntropy_def, hPid3, hpe, Fintype.card_fin, Real.binEntropy_two_inv]
    simp only [Fin.sum_univ_three, hsnd, hPr, hne, ↓reduceIte]
    rw [show ((3 : ℝ)⁻¹ / (6 : ℝ)⁻¹) = 2 by norm_num, show ((3 : ℝ)⁻¹ / (12 : ℝ)⁻¹) = 4 by norm_num,
      show Real.log 4 = 2 * Real.log 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring,
      show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num]; ring
  · let Y₁ : Bool × Bool → Bool := fun p ↦ xor p.1 p.2; let Y₂ : Bool × Bool → Bool := Prod.snd
    have hind : ∀ x₁ x₂, (Pbool.map fun ω ↦ (ω.1, ω.2)) (x₁, x₂) =
        Pbool.map Prod.fst x₁ * Pbool.map Prod.snd x₂ := fun x₁ x₂ ↦ by
      rw [hPid, hPbool, hPbool_fst, hPbool_snd,
        ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
    have hI1 : discreteMutualInfo Pbool Prod.fst Y₁ = 0 := by
      rw [discreteMutualInfo_eq_zero_iff]; intro x₁ y₁
      rw [hPbool_fst, pmf_map_bool_eq_inv2_chain Y₁ y₁ (by cases y₁ <;> norm_num [Y₁]),
        ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      cases x₁ <;> cases y₁ <;> simp only [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type,
        Fintype.sum_bool, hPbool, Y₁, Prod.mk.injEq, Bool.xor_false, Bool.xor_true,
        Bool.false_eq_true, Bool.true_eq_false, and_self, and_true, and_false, true_and,
        false_and, ↓reduceIte, add_zero, zero_add] <;> norm_num
    have hI2 : discreteMutualInfo Pbool Prod.snd Y₂ = Real.log 2 := by
      rw [show Y₂ = Prod.snd from rfl, discreteMutualInfo_self, discreteEntropy_def,
        show Pbool.map Prod.snd = PMF.uniformFintype Bool from by
          ext b; rw [hPbool_snd, PMF.uniformFintype_apply, Fintype.card_bool]; norm_num,
        (pmfShannonEntropyReal_eq_log_card_iff _).2 rfl]; simp [Fintype.card_bool]
    let e : Bool × Bool ≃ Bool × Bool := ⟨fun p ↦ (xor p.1 p.2, p.2), fun q ↦ (xor q.1 q.2, q.2),
      fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> rfl, fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> rfl⟩
    have hIj : discreteMutualInfo Pbool (fun ω ↦ (ω.1, ω.2)) (fun ω ↦ (Y₁ ω, Y₂ ω)) =
        2 * Real.log 2 := by
      rw [show (fun ω : Bool × Bool ↦ (Y₁ ω, Y₂ ω)) = e ∘ fun ω ↦ (ω.1, ω.2) from rfl,
        discreteMutualInfo_comp_equiv_right, discreteMutualInfo_self, discreteEntropy_def, hPid,
        (pmfShannonEntropyReal_eq_log_card_iff _).2 rfl]
      simp [Fintype.card_bool, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    exact ⟨Pbool, Prod.fst, Prod.snd, Y₁, Y₂, hind, by linarith [log_two_pos_chain]⟩
  · refine ⟨PMF.pure false, PMF.pure true, PMF.pure, 2⁻¹, 2⁻¹, hab, ?_⟩
    rw [show (PMF.pure false).mix hab (PMF.pure true) = PMF.uniformFintype Bool from by
        ext b; cases b <;> simp [PMF.mix_apply, PMF.uniformFintype_apply],
      hid, discreteMutualInfo_channelJointPMF, discreteMutualInfo_channelJointPMF,
      channelMutualInfoNat_pure, channelMutualInfoNat_pure, mul_zero, add_zero]
    exact log_two_pos_chain
  · let p := PMF.uniformFintype Bool; let W₁ : DiscreteChannel Bool Bool := PMF.pure
    let W₂ : DiscreteChannel Bool Bool := fun x ↦ PMF.pure (!x)
    have hmid :
        discreteMutualInfo (channelJointPMF p (channelMix hab W₁ W₂)) Prod.fst Prod.snd = 0 := by
      rw [show channelMix hab W₁ W₂ = fun _ ↦ PMF.uniformFintype Bool from by
          funext x; ext y; cases x <;> cases y <;> simp [W₁, W₂, PMF.uniformFintype_apply],
        discreteMutualInfo_channelJointPMF, channelMutualInfoNat_eq_sub_pmfShannonEntropyReal,
        channelOutputPMF_def, PMF.bind_const, ← Finset.sum_mul, PMF.sum_toReal_eq_one p, one_mul,
        sub_self]
    have h2 : discreteMutualInfo (channelJointPMF p W₂) Prod.fst Prod.snd = Real.log 2 := by
      rw [discreteMutualInfo_channelJointPMF, channelMutualInfoNat_eq_sub_pmfShannonEntropyReal,
        show channelOutputPMF p W₂ = PMF.uniformFintype Bool from by
          ext y; cases y <;> simp [p, W₂, channelOutputPMF_apply_fintype, PMF.uniformFintype_apply],
        (pmfShannonEntropyReal_eq_log_card_iff _).2 rfl]
      simp [Fintype.card_bool, W₂, pmfShannonEntropyReal_pure]
    exact ⟨p, W₁, W₂, 2⁻¹, 2⁻¹, hab, by rw [hmid, hid, h2]; norm_num [log_two_pos_chain]⟩

end Witnesses

end PaperLib.InformationTheory.MutualInfoChain
end
