/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.BooleanFunction.MonotoneNoiseStability
public import PaperLib.Computability.Complexity.HardcoreLemma

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hard-Core Mixture Decomposition and Hybrid Coordinate Replacement

This module provides the mixture-decomposition and hybrid coordinate-replacement infrastructure
for O'Donnell's noise-stability hardness amplification theorem:

1. **Combined Boolean functions and uniform agreement correlation**: `combineBoolFun`,
   `combineProdBoolFun`, and `measureAgreement_one_eq_half_add_half_cubeExpect`.
2. **Hard-core mixture decomposition and residual bias**: `hardcoreDist`, `compHardcoreDist`,
   `hardcore_mixture_eq_unif`, and `hardcore_bias_le_of_isHardOnMeasure`.
3. **Zero-gate-overhead hybrid coordinate replacement**:
   `abs_cubeExpect_combine_sub_coupledExpect_rerand_le`, using `coupledWeight`, `coupledExpect`,
   and `sq_coupledExpect_rerand_le_noiseStab_add` from
   `PaperLib.Combinatorics.BooleanFunction.MonotoneNoiseStability`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

- R. O'Donnell, "Hardness amplification within NP", *Journal of Computer and System Sciences* 69
  (2004), 68--94, DOI `10.1016/j.jcss.2004.04.001`.
- R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014,
  DOI `10.1017/cbo9781139814782`.
- R. Impagliazzo, "Hard-core distributions for somewhat hard problems", *Proceedings of the 36th
  Annual Symposium on Foundations of Computer Science (FOCS 1995)*, IEEE, 1995, pp. 538--545.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University
  Press, 2009, Chapter 19, DOI `10.1017/CBO9780511804090`, ISBN 978-0-521-42426-4,
  Zbl 1193.68112.
-/

public section

noncomputable section

open BooleanFunction
open scoped BigOperators BooleanFunction
open PaperLib.BooleanFunction
open CommunicationComplexity (boolSign boolSign_false boolSign_true boolSign_not boolSign_mul_self
  boolSign_sq boolSign_eq_one_or_neg_one)

namespace PaperLib.Complexity

/-! ### 1. Combined Boolean Functions and Uniform Agreement Correlation -/

section CombineBool

/-- Fixed-arity Boolean combiner composition $C(f(x_1), \dots, f(x_k))$ on `Fin k → (α → Bool)`. -/
@[expose]
def combineBoolFun {α : Type*} {k : ℕ} (C : (Fin k → Bool) → Bool)
    (f : (α → Bool) → Bool) (x : Fin k → (α → Bool)) : Bool :=
  C (fun i ↦ f (x i))

@[simp]
lemma combineBoolFun_apply {α : Type*} {k : ℕ} (C : (Fin k → Bool) → Bool)
    (f : (α → Bool) → Bool) (x : Fin k → (α → Bool)) :
    combineBoolFun C f x = C (fun i ↦ f (x i)) := rfl

/-- Product-domain version of `combineBoolFun` on `(Fin k × α) → Bool`, matching
`BooleanCircuit.Circuit (Fin k × α)`. -/
@[expose]
def combineProdBoolFun {α : Type*} {k : ℕ} (C : (Fin k → Bool) → Bool)
    (f : (α → Bool) → Bool) (v : (Fin k × α) → Bool) : Bool :=
  combineBoolFun C f (fun i a ↦ v (i, a))

@[simp]
lemma combineProdBoolFun_apply {α : Type*} {k : ℕ} (C : (Fin k → Bool) → Bool)
    (f : (α → Bool) → Bool) (v : (Fin k × α) → Bool) :
    combineProdBoolFun C f v = C (fun i ↦ f (fun a ↦ v (i, a))) := rfl

private lemma bool_indicator_eq_half_add_half_boolSign (a b : Bool) :
    (if a = b then (1 : ℝ) else 0) = (1 + boolSign a * boolSign b) / 2 := by
  cases a <;> cases b <;> norm_num [boolSign_false, boolSign_true]

private lemma cubeExpect_eq_piSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : (ι → Bool) → ℝ) :
    cubeExpect φ = (∑ x : ι → Bool, φ x) / (2 : ℝ) ^ Fintype.card ι := by
  rw [cubeExpect_def]
  congr 1
  exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

/-- Uniform agreement of `C` with `g` equals `1 / 2 + (1 / 2) * cubeExpect (σ(C) * σ(g))`. -/
theorem measureAgreement_one_eq_half_add_half_cubeExpect {β : Type*} [Fintype β] [DecidableEq β]
    (C : BooleanCircuit.Circuit β) (g : (β → Bool) → Bool) :
    measureAgreement C g (fun _ ↦ 1) =
      1 / 2 + (1 / 2) * cubeExpect (fun y ↦ boolSign (C.eval y) * boolSign (g y)) := by
  have hcard : (Fintype.card (β → Bool) : ℝ) = (2 : ℝ) ^ Fintype.card β := by
    rw [Fintype.card_fun, Fintype.card_bool]; push_cast; rfl
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card β := by positivity
  rw [measureAgreement_def, cubeExpect_eq_piSum]
  simp only [one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard]
  have hsum : (∑ y : β → Bool, if C.eval y = g y then (1 : ℝ) else 0) =
      ∑ y : β → Bool, (1 + boolSign (C.eval y) * boolSign (g y)) / 2 :=
    Finset.sum_congr rfl fun y _ ↦ bool_indicator_eq_half_add_half_boolSign _ _
  rw [hsum, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, hcard]
  field_simp [hpos.ne']

end CombineBool

/-! ### 2. Hard-Core Mixture Decomposition and Residual Bias -/

section HardcoreMixture

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Normalized hard-core probability distribution $P_\mu(\omega) = \mu(\omega) / (\delta \cdot 2^n)$
induced by an exact-mass $\delta$-dense measure $\mu$. -/
def hardcoreDist (δ : ℝ) (μ : (α → Bool) → ℝ) (ω : α → Bool) : ℝ :=
  μ ω / (δ * (Fintype.card (α → Bool) : ℝ))

/-- Complementary probability distribution $P_\nu$ satisfying
$U = \delta P_\mu + (1 - \delta) P_\nu$. -/
def compHardcoreDist (δ : ℝ) (μ : (α → Bool) → ℝ) (ω : α → Bool) : ℝ :=
  if δ < 1 then (1 - μ ω) / ((1 - δ) * (Fintype.card (α → Bool) : ℝ))
  else 1 / (Fintype.card (α → Bool) : ℝ)

private lemma card_bool_fun_pos : (0 : ℝ) < (Fintype.card (α → Bool) : ℝ) := by
  have hpos : 0 < Fintype.card (α → Bool) := Fintype.card_pos
  exact_mod_cast hpos

lemma hardcoreDist_nonneg {δ : ℝ} {μ : (α → Bool) → ℝ} (hδ : 0 < δ)
    (hμ : IsDenseMeasure δ μ) (ω : α → Bool) : 0 ≤ hardcoreDist δ μ ω :=
  div_nonneg (hμ.nonneg ω) (mul_nonneg hδ.le card_bool_fun_pos.le)

lemma sum_hardcoreDist {δ : ℝ} {μ : (α → Bool) → ℝ} (hδ : 0 < δ)
    (hmass : ∑ ω : α → Bool, μ ω = δ * (Fintype.card (α → Bool) : ℝ)) :
    ∑ ω : α → Bool, hardcoreDist δ μ ω = 1 := by
  have hden : δ * (Fintype.card (α → Bool) : ℝ) ≠ 0 :=
    mul_ne_zero hδ.ne' card_bool_fun_pos.ne'
  simp only [hardcoreDist, ← Finset.sum_div, hmass, div_self hden]

lemma compHardcoreDist_nonneg {δ : ℝ} {μ : (α → Bool) → ℝ} (hμ : IsDenseMeasure δ μ)
    (ω : α → Bool) : 0 ≤ compHardcoreDist δ μ ω := by
  unfold compHardcoreDist
  split_ifs with hlt
  · exact div_nonneg (sub_nonneg.mpr (hμ.le_one ω))
      (mul_nonneg (sub_nonneg.mpr hlt.le) card_bool_fun_pos.le)
  · exact div_nonneg zero_le_one card_bool_fun_pos.le

lemma sum_compHardcoreDist {δ : ℝ} {μ : (α → Bool) → ℝ}
    (hmass : ∑ ω : α → Bool, μ ω = δ * (Fintype.card (α → Bool) : ℝ)) :
    ∑ ω : α → Bool, compHardcoreDist δ μ ω = 1 := by
  unfold compHardcoreDist
  split_ifs with hlt
  · have hden : (1 - δ) * (Fintype.card (α → Bool) : ℝ) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr hlt.ne') card_bool_fun_pos.ne'
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, hmass]
    have hnum : (Fintype.card (α → Bool) : ℝ) - δ * (Fintype.card (α → Bool) : ℝ) =
        (1 - δ) * (Fintype.card (α → Bool) : ℝ) := by ring
    rw [hnum, div_self hden]
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div]
    exact mul_inv_cancel₀ card_bool_fun_pos.ne'

lemma hardcore_mixture_eq_unif {δ : ℝ} {μ : (α → Bool) → ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hμ : IsDenseMeasure δ μ) (hmass : ∑ ω : α → Bool, μ ω = δ * (Fintype.card (α → Bool) : ℝ))
    (ω : α → Bool) :
    δ * hardcoreDist δ μ ω + (1 - δ) * compHardcoreDist δ μ ω =
      1 / (Fintype.card (α → Bool) : ℝ) := by
  have hCpos : (Fintype.card (α → Bool) : ℝ) ≠ 0 := card_bool_fun_pos.ne'
  unfold hardcoreDist compHardcoreDist
  rcases lt_or_eq_of_le hδ1 with hlt | rfl
  · simp only [hlt, ↓reduceIte]
    have h1 : (1 - δ) ≠ 0 := sub_ne_zero.mpr hlt.ne'
    field_simp [hδ0.ne', h1, hCpos]
    ring
  · simp only [lt_self_iff_false, ↓reduceIte, sub_self, zero_mul, add_zero, one_mul]
    have hsum0 : ∑ x : α → Bool, (1 - μ x) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hmass,
        one_mul, sub_self]
    have hle1 : ∀ x, 1 - μ x = 0 := fun x ↦
      Finset.sum_eq_zero_iff_of_nonneg (fun y _ ↦ sub_nonneg.mpr (hμ.le_one y)) |>.mp hsum0
        x (Finset.mem_univ x)
    have hμω : μ ω = 1 := by linarith [hle1 ω]
    rw [hμω]

/-- Residual bias of `f` under `compHardcoreDist δ μ` when `f` is `(μ, 1 / 2 + ε, S)`-hard. -/
theorem hardcore_bias_le_of_isHardOnMeasure {δ ε : ℝ} {S : ℕ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {μ : (α → Bool) → ℝ} (hμ : IsDenseMeasure δ μ)
    (hmass : ∑ ω : α → Bool, μ ω = δ * (Fintype.card (α → Bool) : ℝ))
    {f : (α → Bool) → Bool} (hf : IsHardOnMeasure f μ (1 / 2 + ε) S) :
    |(∑ ω : α → Bool, if f ω = true then compHardcoreDist δ μ ω else 0) - 1 / 2| ≤
      (|cubeExpect (fun ω ↦ boolSign (f ω))| / 2 + δ * ε) / (1 - δ) := by
  let pμ : ℝ := ∑ ω : α → Bool, if f ω = true then hardcoreDist δ μ ω else 0
  let pν : ℝ := ∑ ω : α → Bool, if f ω = true then compHardcoreDist δ μ ω else 0
  let pU : ℝ := ∑ ω : α → Bool, if f ω = true then (1 / (Fintype.card (α → Bool) : ℝ)) else 0
  have hpos_mass : 0 < ∑ ω : α → Bool, μ ω := hμ.sum_pos hδ0
  have hpμ_le : pμ ≤ 1 / 2 + ε := by
    have hc := hf (BooleanCircuit.Circuit.const true) (Nat.zero_le S)
    have hsum_eq : (∑ ω : α → Bool, μ ω * (if true = f ω then (1 : ℝ) else 0)) /
        (∑ ω : α → Bool, μ ω) = pμ := by
      rw [hmass, Finset.sum_div]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases hω : f ω = true <;> simp [hω, hardcoreDist]
    rw [← hsum_eq, div_le_iff₀ hpos_mass]
    exact hc
  have hpμ_ge : 1 / 2 - ε ≤ pμ := by
    have hc := hf (BooleanCircuit.Circuit.const false) (Nat.zero_le S)
    have hsum_false : (∑ ω : α → Bool, μ ω * (if false = f ω then (1 : ℝ) else 0)) /
        (∑ ω : α → Bool, μ ω) = 1 - pμ := by
      have h1 : (1 : ℝ) = ∑ ω : α → Bool, hardcoreDist δ μ ω :=
        (sum_hardcoreDist hδ0 hmass).symm
      rw [hmass, Finset.sum_div]
      conv_rhs => rw [h1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases hω : f ω = true
      · simp [hω, hardcoreDist]
      · have hf0 : f ω = false := Bool.eq_false_iff.mpr hω
        simp [hf0, hardcoreDist]
    have hle : 1 - pμ ≤ 1 / 2 + ε := by
      rw [← hsum_false, div_le_iff₀ hpos_mass]
      exact hc
    linarith
  have hpμ_abs : |pμ - 1 / 2| ≤ ε := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hpU_eq : |pU - 1 / 2| = |cubeExpect (fun ω ↦ boolSign (f ω))| / 2 := by
    have hcard : (Fintype.card (α → Bool) : ℝ) = (2 : ℝ) ^ Fintype.card α := by
      rw [Fintype.card_fun, Fintype.card_bool]; push_cast; rfl
    have hcb : cubeExpect (fun ω ↦ boolSign (f ω)) = 1 - 2 * pU := by
      rw [cubeExpect_eq_piSum]
      have h1 : (1 : ℝ) = ∑ _ω : α → Bool, (1 / (Fintype.card (α → Bool) : ℝ)) := by simp
      have hsum : (∑ ω : α → Bool, boolSign (f ω)) / (2 : ℝ) ^ Fintype.card α =
          (∑ ω : α → Bool, (1 / (Fintype.card (α → Bool) : ℝ))) -
            2 * ∑ ω : α → Bool, if f ω = true then (1 / (Fintype.card (α → Bool) : ℝ)) else 0 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div, ← hcard]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        cases hω : f ω
        · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, sub_zero]
          rw [boolSign_false]
        · simp only [↓reduceIte]
          rw [boolSign_true]; ring
      exact hsum.trans (by rw [← h1])
    rw [hcb]
    have hsub : pU - 1 / 2 = -(1 - 2 * pU) / 2 := by ring
    rw [hsub, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hmix : δ * pμ + (1 - δ) * pν = pU := by
    simp only [pμ, pν, pU, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hω : f ω = true
    · simp only [hω, ↓reduceIte]; exact hardcore_mixture_eq_unif hδ0 hδ1.le hμ hmass ω
    · simp [hω]
  have hrel : (1 - δ) * (pν - 1 / 2) = (pU - 1 / 2) - δ * (pμ - 1 / 2) := by linarith
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  rw [le_div_iff₀ h1δ, mul_comm, ← abs_of_pos h1δ, ← abs_mul, hrel]
  calc |(pU - 1 / 2) - δ * (pμ - 1 / 2)|
      ≤ |pU - 1 / 2| + |δ * (pμ - 1 / 2)| := abs_sub _ _
    _ = |cubeExpect (fun ω ↦ boolSign (f ω))| / 2 + δ * |pμ - 1 / 2| := by
        rw [hpU_eq, abs_mul, abs_of_pos hδ0]
    _ ≤ |cubeExpect (fun ω ↦ boolSign (f ω))| / 2 + δ * ε := by gcongr

end HardcoreMixture

/-! ### 3. Hybrid Coordinate-Replacement Lemma -/

section HybridReplacement

variable {α : Type*} [Fintype α] [DecidableEq α]

private lemma sum_finset_prod_ite' {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → ℝ) :
    (∑ H : Finset ι, ∏ i : ι, if i ∈ H then a i else b i) = ∏ i : ι, (a i + b i) := by
  let e : Finset ι ≃ (ι → Bool) :=
    { toFun := fun H i ↦ decide (i ∈ H)
      invFun := fun f ↦ Finset.univ.filter (fun i ↦ f i = true)
      left_inv := fun H ↦ by ext i; simp
      right_inv := fun f ↦ by ext i; simp }
  rw [Fintype.sum_equiv e _ (fun f ↦ ∏ i : ι, if f i = true then a i else b i) (fun H ↦ by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [e])]
  rw [(Fintype.prod_sum (fun i (c : Bool) ↦ if c = true then a i else b i)).symm]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_bool]
  simp

private def hybridVec {k : ℕ} (f : (α → Bool) → Bool) (x : Fin k → (α → Bool))
    (H : Finset (Fin k)) (t : ℕ) (r : Fin k → Bool) : Fin k → Bool :=
  fun i ↦ if i ∈ H ∧ (i : ℕ) < t then r i else f (x i)

private def hybridTerm {k : ℕ} (D : BooleanCircuit.Circuit (Fin k × α))
    (C : (Fin k → Bool) → Bool) (f : (α → Bool) → Bool)
    (Pμ Pν : (α → Bool) → ℝ) (δ : ℝ) (t : ℕ) : ℝ :=
  coupledExpect Pμ Pν δ fun x H ↦
    boolSign (D.eval (Function.uncurry x)) *
      cubeExpect (fun r ↦ boolSign (C (hybridVec f x H t r)))

private def splitPiEquiv {ι β : Type*} [DecidableEq ι] (t : ι) :
    (β × ({j : ι // j ≠ t} → β)) ≃ (ι → β) where
  toFun p i := if h : i = t then p.1 else p.2 ⟨i, h⟩
  invFun x := (x t, fun j ↦ x j.1)
  left_inv p := by
    rcases p with ⟨b, f⟩
    exact Prod.ext (by simp) (funext fun j ↦ by simp [j.2])
  right_inv x := by
    ext i
    by_cases h : i = t <;> simp [h]

private def neEmb {ι : Type*} (t : ι) : {j : ι // j ≠ t} ↪ ι :=
  ⟨Subtype.val, Subtype.val_injective⟩

@[simp]
private lemma neEmb_apply {ι : Type*} (t : ι) (j : {j : ι // j ≠ t}) :
    neEmb t j = j.1 := rfl

private def splitFinsetEquiv {ι : Type*} [DecidableEq ι] (t : ι) :
    (Bool × Finset {j : ι // j ≠ t}) ≃ Finset ι where
  toFun p := if p.1 then insert t (p.2.map (neEmb t)) else p.2.map (neEmb t)
  invFun H := (t ∈ H, (H.erase t).preimage Subtype.val Subtype.val_injective.injOn)
  left_inv p := by
    rcases p with ⟨b, H'⟩
    have ht : t ∉ H'.map (neEmb t) := by
      simp only [Finset.mem_map, neEmb_apply, not_exists, not_and]
      intro x _ hx; exact x.2 hx
    cases b
    · dsimp only
      simp only [Bool.false_eq_true, ↓reduceIte]
      ext x
      · simp [ht]
      · simp only [Finset.mem_preimage, Finset.mem_erase, Finset.mem_map, neEmb_apply]
        constructor
        · rintro ⟨_, a, ha, haeq⟩; exact Subtype.ext haeq ▸ ha
        · intro hx; exact ⟨x.2, x, hx, rfl⟩
    · dsimp only
      simp only [↓reduceIte]
      ext x
      · simp
      · simp only [Finset.mem_preimage, Finset.mem_erase, Finset.mem_insert, Finset.mem_map,
          neEmb_apply]
        constructor
        · rintro ⟨hne, hmem | ⟨a, ha, haeq⟩⟩
          · exact absurd hmem hne
          · exact Subtype.ext haeq ▸ ha
        · intro hx; exact ⟨x.2, Or.inr ⟨x, hx, rfl⟩⟩
  right_inv H := by
    by_cases ht : t ∈ H
    · dsimp only; simp only [ht, decide_true, ↓reduceIte]
      ext a
      simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_preimage, neEmb_apply,
        Finset.mem_erase, Subtype.exists]
      constructor
      · rintro (rfl | ⟨b, _, ⟨_, hb⟩, rfl⟩)
        · exact ht
        · exact hb
      · intro ha
        by_cases hat : a = t
        · left; exact hat
        · right; exact ⟨a, hat, ⟨hat, ha⟩, rfl⟩
    · dsimp only; simp only [ht, decide_false, Bool.false_eq_true, ↓reduceIte]
      ext a
      simp only [Finset.mem_map, Finset.mem_preimage, neEmb_apply, Finset.mem_erase, Subtype.exists]
      constructor
      · rintro ⟨b, _, ⟨_, hb⟩, rfl⟩; exact hb
      · intro ha
        have hat : a ≠ t := fun h ↦ ht (h ▸ ha)
        exact ⟨a, hat, ⟨hat, ha⟩, rfl⟩

private lemma prod_ne_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ι) (g : ι → ℝ) :
    ∏ i : ι, g i = g t * ∏ j : {j : ι // j ≠ t}, g j.1 := by
  have heq : (∏ i : ι, g i) = g t * ∏ i ∈ Finset.univ.erase t, g i := by
    rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ t)]
  rw [heq]
  congr 1
  exact Finset.prod_subtype (Finset.univ.erase t) (fun _ ↦ by simp) g

private lemma hybridStep_abs_le_of_isHardOnMeasure {k : ℕ}
    (D : BooleanCircuit.Circuit (Fin k × α)) (C : (Fin k → Bool) → Bool)
    (f : (α → Bool) → Bool) {δ ε : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {μ : (α → Bool) → ℝ} (hμ : IsDenseMeasure δ μ)
    (hmass : ∑ ω : α → Bool, μ ω = δ * (Fintype.card (α → Bool) : ℝ))
    (hδpos : 0 < δ)
    (hhard : IsHardOnMeasure f μ (1 / 2 + ε) (D.size + 1))
    {t : ℕ} (ht : t < k) :
    |hybridTerm D C f (hardcoreDist δ μ) (compHardcoreDist δ μ) δ t -
        hybridTerm D C f (hardcoreDist δ μ) (compHardcoreDist δ μ) δ (t + 1)| ≤
      2 * δ * ε := by
  let Pμ := hardcoreDist δ μ
  let Pν := compHardcoreDist δ μ
  let t' : Fin k := ⟨t, ht⟩
  have hPμ0 : ∀ ω, 0 ≤ Pμ ω := hardcoreDist_nonneg hδpos hμ
  have hPμ1 : ∑ ω, Pμ ω = 1 := sum_hardcoreDist hδpos hmass
  have hPν0 : ∀ ω, 0 ≤ Pν ω := compHardcoreDist_nonneg hμ
  have hPν1 : ∑ ω, Pν ω = 1 := sum_compHardcoreDist hmass
  let restW : ({j : Fin k // j ≠ t'} → (α → Bool)) → Finset {j : Fin k // j ≠ t'} → ℝ :=
    fun xRest HRest ↦
      ∏ j : {j : Fin k // j ≠ t'},
        if j ∈ HRest then δ * Pμ (xRest j) else (1 - δ) * Pν (xRest j)
  have hrestW_nn : ∀ xRest HRest, 0 ≤ restW xRest HRest := fun xRest HRest ↦
    Finset.prod_nonneg fun j _ ↦ by
      split_ifs
      · exact mul_nonneg hδ0 (hPμ0 _)
      · exact mul_nonneg (sub_nonneg.mpr hδ1) (hPν0 _)
  have hrestW_sum : ∑ xRest : {j : Fin k // j ≠ t'} → (α → Bool),
      ∑ HRest : Finset {j : Fin k // j ≠ t'}, restW xRest HRest = 1 := by
    have hinner : ∀ xRest : {j : Fin k // j ≠ t'} → (α → Bool),
        (∑ HRest : Finset {j : Fin k // j ≠ t'}, restW xRest HRest) =
          ∏ j : {j : Fin k // j ≠ t'}, (δ * Pμ (xRest j) + (1 - δ) * Pν (xRest j)) :=
      fun xRest ↦ sum_finset_prod_ite' (fun j ↦ δ * Pμ (xRest j)) (fun j ↦ (1 - δ) * Pν (xRest j))
    have hsum_x : (∑ xRest : {j : Fin k // j ≠ t'} → (α → Bool),
        ∏ j : {j : Fin k // j ≠ t'}, (δ * Pμ (xRest j) + (1 - δ) * Pν (xRest j))) =
        ∏ _j : {j : Fin k // j ≠ t'},
          ∑ ω : α → Bool, (δ * Pμ ω + (1 - δ) * Pν ω) :=
      (Fintype.prod_sum (fun (_ : {j : Fin k // j ≠ t'}) (ω : α → Bool) ↦
        δ * Pμ ω + (1 - δ) * Pν ω)).symm
    simp only [hinner]
    rw [hsum_x]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hPμ1, hPν1]
    ring
  have hdiff_eq :
      hybridTerm D C f Pμ Pν δ t - hybridTerm D C f Pμ Pν δ (t + 1) =
        ∑ xRest : {j : Fin k // j ≠ t'} → (α → Bool),
        ∑ HRest : Finset {j : Fin k // j ≠ t'},
          restW xRest HRest *
            ((2 : ℝ) ^ (k - 1))⁻¹ *
            ∑ rRest : {j : Fin k // j ≠ t'} → Bool,
              δ * ∑ ω : α → Bool,
                Pμ ω * boolSign (D.eval (Function.uncurry (splitPiEquiv t' (ω, xRest)))) *
                  (boolSign (C (fun i ↦
                    if h : i = t' then f ω
                    else if (⟨i, h⟩ : {j : Fin k // j ≠ t'}) ∈ HRest ∧ (i : ℕ) < t then rRest ⟨i, h⟩
                    else f (xRest ⟨i, h⟩))) -
                   (boolSign (C (fun i ↦
                    if h : i = t' then false
                    else if (⟨i, h⟩ : {j : Fin k // j ≠ t'}) ∈ HRest ∧ (i : ℕ) < t then rRest ⟨i, h⟩
                    else f (xRest ⟨i, h⟩))) +
                    boolSign (C (fun i ↦
                    if h : i = t' then true
                    else if (⟨i, h⟩ : {j : Fin k // j ≠ t'}) ∈ HRest ∧ (i : ℕ) < t then rRest ⟨i, h⟩
                    else f (xRest ⟨i, h⟩)))) / 2) := by
    unfold hybridTerm
    simp_rw [coupledExpect_def]
    simp_rw [← Finset.sum_sub_distrib]
    rw [← Fintype.sum_equiv (splitPiEquiv t') _ _ fun _ ↦ rfl]
    rw [Fintype.sum_prod_type]
    have hsplitH : ∀ (ω : α → Bool) (xRest : {j : Fin k // j ≠ t'} → (α → Bool)),
        (∑ H : Finset (Fin k),
          (coupledWeight Pμ Pν δ (splitPiEquiv t' (ω, xRest)) H *
            (boolSign (D.eval (Function.uncurry (splitPiEquiv t' (ω, xRest)))) *
              cubeExpect (fun r ↦ boolSign (C (hybridVec f (splitPiEquiv t' (ω, xRest)) H t r)))) -
           coupledWeight Pμ Pν δ (splitPiEquiv t' (ω, xRest)) H *
            (boolSign (D.eval (Function.uncurry (splitPiEquiv t' (ω, xRest)))) *
              cubeExpect (fun r ↦
                boolSign (C (hybridVec f (splitPiEquiv t' (ω, xRest)) H (t + 1) r)))))) =
        ∑ HRest : Finset {j : Fin k // j ≠ t'},
          restW xRest HRest * (δ * Pμ ω) *
            boolSign (D.eval (Function.uncurry (splitPiEquiv t' (ω, xRest)))) *
            ((2 : ℝ) ^ (k - 1))⁻¹ *
            ∑ rRest : {j : Fin k // j ≠ t'} → Bool,
              (boolSign (C (fun i ↦
                if h : i = t' then f ω
                else if (⟨i, h⟩ : {j : Fin k // j ≠ t'}) ∈ HRest ∧ (i : ℕ) < t then rRest ⟨i, h⟩
                else f (xRest ⟨i, h⟩))) -
               (boolSign (C (fun i ↦
                if h : i = t' then false
                else if (⟨i, h⟩ : {j : Fin k // j ≠ t'}) ∈ HRest ∧ (i : ℕ) < t then rRest ⟨i, h⟩
                else f (xRest ⟨i, h⟩))) +
                boolSign (C (fun i ↦
                if h : i = t' then true
                else if (⟨i, h⟩ : {j : Fin k // j ≠ t'}) ∈ HRest ∧ (i : ℕ) < t then rRest ⟨i, h⟩
                else f (xRest ⟨i, h⟩)))) / 2) := by
      intro ω xRest
      rw [← Fintype.sum_equiv (splitFinsetEquiv t') _ _ fun _ ↦ rfl]
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      have hfalse : ∀ HRest : Finset {j : Fin k // j ≠ t'},
          let H := splitFinsetEquiv t' (false, HRest)
          cubeExpect (fun r ↦ boolSign (C (hybridVec f (splitPiEquiv t' (ω, xRest)) H t r))) =
            cubeExpect (fun r ↦
              boolSign (C (hybridVec f (splitPiEquiv t' (ω, xRest)) H (t + 1) r))) := by
        intro HRest H
        congr 1; ext r; congr 2; ext i
        simp only [hybridVec]
        by_cases hi : i ∈ H
        · have hne : i ≠ t' := by
            rintro rfl
            simp only [H, splitFinsetEquiv, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte,
              Finset.mem_map, neEmb_apply] at hi
            rcases hi with ⟨j, _, hj⟩
            exact j.2 hj
          have hval : ((i : ℕ) < t) ↔ ((i : ℕ) < t + 1) := by
            have : (i : ℕ) ≠ t := fun heq ↦ hne (Fin.ext heq)
            omega
          simp [hi, hval]
        · simp [hi]
      have htrue_w : ∀ HRest : Finset {j : Fin k // j ≠ t'},
          coupledWeight Pμ Pν δ (splitPiEquiv t' (ω, xRest))
              (splitFinsetEquiv t' (true, HRest)) =
            (δ * Pμ ω) * restW xRest HRest := by
        intro HRest
        rw [coupledWeight_def]
        unfold restW
        rw [prod_ne_eq t']
        have htmem : t' ∈ splitFinsetEquiv t' (true, HRest) := by simp [splitFinsetEquiv]
        simp only [htmem, ↓reduceIte, splitPiEquiv, Equiv.coe_fn_mk, ↓reduceDIte]
        congr 1
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hjmem : j.1 ∈ splitFinsetEquiv t' (true, HRest) ↔ j ∈ HRest := by
          simp [splitFinsetEquiv, j.2]
        simp [hjmem, j.2]
      have hcube_split : ∀ (φ : (Fin k → Bool) → ℝ),
          cubeExpect φ = ((2 : ℝ) ^ (k - 1))⁻¹ *
            ∑ rRest : {j : Fin k // j ≠ t'} → Bool,
              (φ (splitPiEquiv t' (false, rRest)) + φ (splitPiEquiv t' (true, rRest))) / 2 := by
        intro φ
        rw [cubeExpect_eq_piSum]
        have hsum_eqv : (∑ x : Fin k → Bool, φ x) =
            ∑ p : Bool × ({j : Fin k // j ≠ t'} → Bool), φ (splitPiEquiv t' p) := by
          symm
          refine Finset.sum_bij (fun p _ ↦ splitPiEquiv t' p)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ (splitPiEquiv t').injective h)
            (fun x _ ↦ ⟨(splitPiEquiv t').symm x, Finset.mem_univ _,
              (splitPiEquiv t').apply_symm_apply x⟩)
            (fun _ _ ↦ rfl)
        rw [hsum_eqv, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
        simp only [Fintype.card_fin]
        have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
          obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt ht))
          simp [pow_succ, mul_comm]
        rw [hpow, Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [add_comm]
        ring
      have h0_sum : (∑ x : Finset {j : Fin k // j ≠ t'},
          (coupledWeight Pμ Pν δ (splitPiEquiv t' (ω, xRest)) (splitFinsetEquiv t' (false, x)) *
            (boolSign (D.eval (Function.uncurry (splitPiEquiv t' (ω, xRest)))) *
              cubeExpect (fun r ↦ boolSign (C (hybridVec f (splitPiEquiv t' (ω, xRest))
                (splitFinsetEquiv t' (false, x)) t r)))) -
           coupledWeight Pμ Pν δ (splitPiEquiv t' (ω, xRest)) (splitFinsetEquiv t' (false, x)) *
            (boolSign (D.eval (Function.uncurry (splitPiEquiv t' (ω, xRest)))) *
              cubeExpect (fun r ↦ boolSign (C (hybridVec f (splitPiEquiv t' (ω, xRest))
                (splitFinsetEquiv t' (false, x)) (t + 1) r)))))) = 0 := by
        refine Finset.sum_eq_zero fun HRest _ ↦ ?_
        have h0 := hfalse HRest
        dsimp only at h0
        rw [h0, sub_self]
      rw [h0_sum, add_zero]
      refine Finset.sum_congr rfl fun HRest _ ↦ ?_
      rw [htrue_w HRest]
      let H := splitFinsetEquiv t' (true, HRest)
      have hsub_cube :
          cubeExpect (fun r ↦ boolSign (C (hybridVec f (splitPiEquiv t' (ω, xRest)) H t r))) -
            cubeExpect (fun r ↦
              boolSign (C (hybridVec f (splitPiEquiv t' (ω, xRest)) H (t + 1) r))) =
          ((2 : ℝ) ^ (k - 1))⁻¹ * ∑ rRest : {j : Fin k // j ≠ t'} → Bool,
            (boolSign (C (fun i ↦
              if h : i = t' then f ω
              else if (⟨i, h⟩ : {j : Fin k // j ≠ t'}) ∈ HRest ∧ (i : ℕ) < t then rRest ⟨i, h⟩
              else f (xRest ⟨i, h⟩))) -
             (boolSign (C (fun i ↦
              if h : i = t' then false
              else if (⟨i, h⟩ : {j : Fin k // j ≠ t'}) ∈ HRest ∧ (i : ℕ) < t then rRest ⟨i, h⟩
              else f (xRest ⟨i, h⟩))) +
              boolSign (C (fun i ↦
              if h : i = t' then true
              else if (⟨i, h⟩ : {j : Fin k // j ≠ t'}) ∈ HRest ∧ (i : ℕ) < t then rRest ⟨i, h⟩
              else f (xRest ⟨i, h⟩)))) / 2) := by
        rw [hcube_split, hcube_split, ← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun rRest _ ↦ ?_
        have hA : ∀ (b : Bool),
            hybridVec f (splitPiEquiv t' (ω, xRest)) H t (splitPiEquiv t' (b, rRest)) =
              fun i ↦
                if h : i = t' then f ω
                else if (⟨i, h⟩ : {j : Fin k // j ≠ t'}) ∈ HRest ∧ (i : ℕ) < t then rRest ⟨i, h⟩
                else f (xRest ⟨i, h⟩) := by
          intro b; ext i; simp only [hybridVec, splitPiEquiv, Equiv.coe_fn_mk]
          by_cases hit : i = t'
          · subst hit; simp [t']
          · have hiH : i ∈ H ↔ (⟨i, hit⟩ : {j : Fin k // j ≠ t'}) ∈ HRest := by
              simp [H, splitFinsetEquiv, hit]
            simp [hit, hiH]
        have hB : ∀ (b : Bool),
            hybridVec f (splitPiEquiv t' (ω, xRest)) H (t + 1) (splitPiEquiv t' (b, rRest)) =
              fun i ↦
                if h : i = t' then b
                else if (⟨i, h⟩ : {j : Fin k // j ≠ t'}) ∈ HRest ∧ (i : ℕ) < t then rRest ⟨i, h⟩
                else f (xRest ⟨i, h⟩) := by
          intro b; ext i; simp only [hybridVec, splitPiEquiv, Equiv.coe_fn_mk]
          by_cases hit : i = t'
          · subst hit
            have htmem : t' ∈ H := by simp [H, splitFinsetEquiv]
            simp [t', htmem]
          · have hiH : i ∈ H ↔ (⟨i, hit⟩ : {j : Fin k // j ≠ t'}) ∈ HRest := by
              simp [H, splitFinsetEquiv, hit]
            have hval : ((i : ℕ) < t + 1) ↔ ((i : ℕ) < t) := by
              have : (i : ℕ) ≠ t := fun heq ↦ hit (Fin.ext heq)
              omega
            simp [hit, hiH, hval]
        rw [hA false, hA true, hB false, hB true]
        ring
      rw [← mul_sub, ← mul_sub, hsub_cube]
      ring
    simp_rw [hsplitH]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun xRest _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun HRest _ ↦ ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun rRest _ ↦ ?_
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    ring
  rw [hdiff_eq]
  have hterm_bound : ∀ (xRest : {j : Fin k // j ≠ t'} → (α → Bool))
      (HRest : Finset {j : Fin k // j ≠ t'}) (rRest : {j : Fin k // j ≠ t'} → Bool),
      |∑ ω : α → Bool,
          Pμ ω * boolSign (D.eval (Function.uncurry (splitPiEquiv t' (ω, xRest)))) *
            (boolSign (C (fun i ↦
              if h : i = t' then f ω
              else if (⟨i, h⟩ : {j : Fin k // j ≠ t'}) ∈ HRest ∧ (i : ℕ) < t then rRest ⟨i, h⟩
              else f (xRest ⟨i, h⟩))) -
             (boolSign (C (fun i ↦
              if h : i = t' then false
              else if (⟨i, h⟩ : {j : Fin k // j ≠ t'}) ∈ HRest ∧ (i : ℕ) < t then rRest ⟨i, h⟩
              else f (xRest ⟨i, h⟩))) +
              boolSign (C (fun i ↦
              if h : i = t' then true
              else if (⟨i, h⟩ : {j : Fin k // j ≠ t'}) ∈ HRest ∧ (i : ℕ) < t then rRest ⟨i, h⟩
              else f (xRest ⟨i, h⟩)))) / 2)| ≤ 2 * ε := by
    intro xRest HRest rRest
    let base : Fin k → Bool := fun i ↦
      if h : i = t' then false
      else if (⟨i, h⟩ : {j : Fin k // j ≠ t'}) ∈ HRest ∧ (i : ℕ) < t then rRest ⟨i, h⟩
      else f (xRest ⟨i, h⟩)
    let v0 : Fin k → Bool := Function.update base t' false
    let v1 : Fin k → Bool := Function.update base t' true
    have hupd : ∀ b : Bool,
        (fun i ↦
          if h : i = t' then b
          else if (⟨i, h⟩ : {j : Fin k // j ≠ t'}) ∈ HRest ∧ (i : ℕ) < t then rRest ⟨i, h⟩
          else f (xRest ⟨i, h⟩)) = Function.update base t' b := fun b ↦ by
      ext i; by_cases h : i = t' <;> simp [base, h]
    simp_rw [hupd]
    let Dfix : BooleanCircuit.Circuit α :=
      D.fixInputs (fun p ↦ if h : p.1 = t' then Sum.inr p.2 else Sum.inl (xRest ⟨p.1, h⟩ p.2))
    have hDeval : ∀ ω : α → Bool,
        D.eval (Function.uncurry (splitPiEquiv t' (ω, xRest))) = Dfix.eval ω := fun ω ↦ by
      rw [BooleanCircuit.Circuit.eval_fixInputs]
      congr 1; ext ⟨j, a⟩
      by_cases hj : j = t' <;> simp [splitPiEquiv, hj]
    have hDfix_size : Dfix.size ≤ D.size + 1 := by
      rw [BooleanCircuit.Circuit.size_fixInputs]; omega
    have hDcompl_size : (BooleanCircuit.Circuit.compl Dfix).size ≤ D.size + 1 := by
      rw [BooleanCircuit.Circuit.size_compl, BooleanCircuit.Circuit.size_fixInputs]
    have hpos_mass : 0 < ∑ ω : α → Bool, μ ω := hμ.sum_pos hδpos
    have hcorr_bound :
        |∑ ω : α → Bool, Pμ ω * boolSign (Dfix.eval ω) * boolSign (f ω)| ≤ 2 * ε := by
      have hid : ∑ ω : α → Bool, Pμ ω * boolSign (Dfix.eval ω) * boolSign (f ω) =
          2 * measureAgreement Dfix f μ - 1 := by
        have heq_sum : (∑ ω : α → Bool, Pμ ω * boolSign (Dfix.eval ω) * boolSign (f ω)) =
            2 * (∑ ω : α → Bool, Pμ ω * (if Dfix.eval ω = f ω then 1 else 0)) -
              ∑ ω : α → Bool, Pμ ω := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          rw [bool_indicator_eq_half_add_half_boolSign]
          ring
        rw [heq_sum, hPμ1, measureAgreement_def, hmass]
        simp only [Pμ, hardcoreDist]
        congr 1; congr 1
        simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
      rw [hid]
      have hupper : measureAgreement Dfix f μ ≤ 1 / 2 + ε :=
        (isHardOnMeasure_iff_measureAgreement hpos_mass).mp hhard Dfix hDfix_size
      have hlower : 1 - measureAgreement Dfix f μ ≤ 1 / 2 + ε := by
        have hnot := (isHardOnMeasure_iff_measureAgreement hpos_mass).mp hhard
          (BooleanCircuit.Circuit.compl Dfix) hDcompl_size
        have hnot_eq : measureAgreement (BooleanCircuit.Circuit.compl Dfix) f μ =
            1 - measureAgreement Dfix f μ := by
          rw [measureAgreement_def, measureAgreement_def]
          have hs : (∑ ω : α → Bool, μ ω * (if (!Dfix.eval ω) = f ω then (1 : ℝ) else 0)) =
              (∑ ω : α → Bool, μ ω) -
                ∑ ω : α → Bool, μ ω * (if Dfix.eval ω = f ω then (1 : ℝ) else 0) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun ω _ ↦ ?_
            cases Dfix.eval ω <;> cases f ω <;> simp
          have heval : ∀ ω : α → Bool, (BooleanCircuit.Circuit.compl Dfix).eval ω = !Dfix.eval ω :=
            fun ω ↦ BooleanCircuit.Circuit.eval_compl Dfix ω
          simp_rw [heval]
          rw [hs, sub_div, div_self hpos_mass.ne']
        linarith
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    cases h0 : C v0 <;> cases h1 : C v1
    · have hzero : (∑ ω : α → Bool,
          Pμ ω * boolSign (D.eval (Function.uncurry (splitPiEquiv t' (ω, xRest)))) *
            (boolSign (C (Function.update base t' (f ω))) -
              (boolSign false + boolSign false) / 2)) = 0 := by
        refine Finset.sum_eq_zero fun ω _ ↦ ?_
        have h0' : C (Function.update base t' false) = false := h0
        have h1' : C (Function.update base t' true) = false := h1
        cases hω : f ω <;> simp only [h0', h1', boolSign_false] <;> ring
      rw [hzero, abs_zero]
      exact (abs_nonneg _).trans hcorr_bound
    · have hpos : (∑ ω : α → Bool,
          Pμ ω * boolSign (D.eval (Function.uncurry (splitPiEquiv t' (ω, xRest)))) *
            (boolSign (C (Function.update base t' (f ω))) -
              (boolSign false + boolSign true) / 2)) =
          ∑ ω : α → Bool, Pμ ω * boolSign (Dfix.eval ω) * boolSign (f ω) := by
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        rw [hDeval ω]
        have h0' : C (Function.update base t' false) = false := h0
        have h1' : C (Function.update base t' true) = true := h1
        cases hω : f ω <;> simp only [h0', h1', boolSign_false, boolSign_true] <;> ring
      rw [hpos]
      exact hcorr_bound
    · have hneg : (∑ ω : α → Bool,
          Pμ ω * boolSign (D.eval (Function.uncurry (splitPiEquiv t' (ω, xRest)))) *
            (boolSign (C (Function.update base t' (f ω))) -
              (boolSign true + boolSign false) / 2)) =
          -∑ ω : α → Bool, Pμ ω * boolSign (Dfix.eval ω) * boolSign (f ω) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        rw [hDeval ω]
        have h0' : C (Function.update base t' false) = true := h0
        have h1' : C (Function.update base t' true) = false := h1
        cases hω : f ω <;> simp only [h0', h1', boolSign_false, boolSign_true] <;> ring
      rw [hneg, abs_neg]
      exact hcorr_bound
    · have hzero : (∑ ω : α → Bool,
          Pμ ω * boolSign (D.eval (Function.uncurry (splitPiEquiv t' (ω, xRest)))) *
            (boolSign (C (Function.update base t' (f ω))) -
              (boolSign true + boolSign true) / 2)) = 0 := by
        refine Finset.sum_eq_zero fun ω _ ↦ ?_
        have h0' : C (Function.update base t' false) = true := h0
        have h1' : C (Function.update base t' true) = true := h1
        cases hω : f ω <;> simp only [h0', h1', boolSign_true] <;> ring
      rw [hzero, abs_zero]
      exact (abs_nonneg _).trans hcorr_bound
  have hcard_rest : ((2 : ℝ) ^ (k - 1))⁻¹ *
      (Fintype.card ({j : Fin k // j ≠ t'} → Bool) : ℝ) = 1 := by
    have h1 : Fintype.card (Bool × ({j : Fin k // j ≠ t'} → Bool)) =
        Fintype.card (Fin k → Bool) := Fintype.card_congr (splitPiEquiv t')
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin] at h1
    have hcard_eq : Fintype.card {j : Fin k // j ≠ t'} = k - 1 := by
      have h2 : 2 ^ (1 + Fintype.card {j : Fin k // j ≠ t'}) = 2 ^ k := by
        simpa [pow_add, pow_one] using h1
      have h3 : 1 + Fintype.card {j : Fin k // j ≠ t'} = k :=
        Nat.pow_right_injective (by decide : 1 < 2) h2
      omega
    rw [Fintype.card_fun, Fintype.card_bool, hcard_eq]
    push_cast
    exact inv_mul_cancel₀ (by positivity)
  calc |∑ xRest, ∑ HRest, restW xRest HRest * ((2 : ℝ) ^ (k - 1))⁻¹ *
          ∑ rRest, δ * ∑ ω,
            Pμ ω * boolSign (D.eval (Function.uncurry (splitPiEquiv t' (ω, xRest)))) *
            (boolSign (C _) - (boolSign (C _) + boolSign (C _)) / 2)|
      ≤ ∑ xRest, |∑ HRest, restW xRest HRest * ((2 : ℝ) ^ (k - 1))⁻¹ *
          ∑ rRest, δ * ∑ ω, _| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ xRest, ∑ HRest, |restW xRest HRest * ((2 : ℝ) ^ (k - 1))⁻¹ *
          ∑ rRest, δ * ∑ ω, _| := by
        gcongr with xRest
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ xRest, ∑ HRest, restW xRest HRest * ((2 : ℝ) ^ (k - 1))⁻¹ *
          ∑ _rRest : {j : Fin k // j ≠ t'} → Bool, (2 * δ * ε) := by
        refine Finset.sum_le_sum fun xRest _ ↦ Finset.sum_le_sum fun HRest _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (mul_nonneg (hrestW_nn xRest HRest) (by positivity))]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hrestW_nn xRest HRest) (by positivity))
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun rRest _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg hδ0]
        calc δ * |∑ ω, _| ≤ δ * (2 * ε) :=
              mul_le_mul_of_nonneg_left (hterm_bound xRest HRest rRest) hδ0
          _ = 2 * δ * ε := by ring
    _ = 2 * δ * ε := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hsum_out :
            (∑ xRest, ∑ HRest, restW xRest HRest * ((2 : ℝ) ^ (k - 1))⁻¹ *
              ((Fintype.card ({j : Fin k // j ≠ t'} → Bool) : ℝ) * (2 * δ * ε))) =
            (∑ xRest, ∑ HRest, restW xRest HRest) *
              (((2 : ℝ) ^ (k - 1))⁻¹ * (Fintype.card ({j : Fin k // j ≠ t'} → Bool) : ℝ)) *
              (2 * δ * ε) := by
          simp_rw [mul_assoc, ← Finset.sum_mul]
        rw [hsum_out, hrestW_sum, hcard_rest, one_mul, one_mul]

private lemma sum_telescoping (a : ℕ → ℝ) (k : ℕ) :
    a 0 - a k = ∑ t ∈ Finset.range k, (a t - a (t + 1)) := by
  induction k with
  | zero => simp
  | succ k' ih => rw [Finset.sum_range_succ, ← ih]; ring

/-- **Hybrid Coordinate-Replacement Lemma**:
under the coupled hard-core mixture `U = δ P_μ + (1 - δ) P_ν`, replacing every `f(x_i)` inside
`C(f(x_1), ..., f(x_k))` at coordinates `i ∈ H` with independent uniform bits `r_i` alters the
correlation with any circuit `D` of size at most `S'` by at most `2 * k * δ * ε`, provided `f` is
`(μ, 1 / 2 + ε, S' + 1)`-hard. -/
theorem abs_cubeExpect_combine_sub_coupledExpect_rerand_le {k : ℕ}
    (D : BooleanCircuit.Circuit (Fin k × α)) (C : (Fin k → Bool) → Bool)
    (f : (α → Bool) → Bool) {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {μ : (α → Bool) → ℝ} (hμ : IsDenseMeasure δ μ)
    (hmass : ∑ ω : α → Bool, μ ω = δ * (Fintype.card (α → Bool) : ℝ))
    (hhard : IsHardOnMeasure f μ (1 / 2 + ε) (D.size + 1)) :
    |cubeExpect (fun v : (Fin k × α) → Bool ↦
          boolSign (D.eval v) * boolSign (combineProdBoolFun C f v)) -
        coupledExpect (hardcoreDist δ μ) (compHardcoreDist δ μ) δ
          (fun x H ↦ boolSign (D.eval (Function.uncurry x)) *
            cubeExpect (fun r ↦ boolSign (C (rerandomize f x H r))))| ≤
      2 * (k : ℝ) * δ * ε := by
  let Pμ := hardcoreDist δ μ
  let Pν := compHardcoreDist δ μ
  have heq0 : cubeExpect (fun v : (Fin k × α) → Bool ↦
        boolSign (D.eval v) * boolSign (combineProdBoolFun C f v)) =
      hybridTerm D C f Pμ Pν δ 0 := by
    let eProd : (Fin k → (α → Bool)) ≃ ((Fin k × α) → Bool) :=
      { toFun := Function.uncurry
        invFun := Function.curry
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [cubeExpect_eq_piSum]
    have hsum_eqv : (∑ v : (Fin k × α) → Bool,
          boolSign (D.eval v) * boolSign (combineProdBoolFun C f v)) =
        ∑ x : Fin k → (α → Bool),
          boolSign (D.eval (Function.uncurry x)) *
            boolSign (combineProdBoolFun C f (Function.uncurry x)) := by
      symm
      refine Finset.sum_bij (fun x _ ↦ eProd x)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ eProd.injective h)
        (fun v _ ↦ ⟨eProd.symm v, Finset.mem_univ _, eProd.apply_symm_apply v⟩)
        (fun _ _ ↦ rfl)
    rw [hsum_eqv]
    have hcard_eq : (2 : ℝ) ^ Fintype.card (Fin k × α) =
        (Fintype.card (α → Bool) : ℝ) ^ k := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Nat.mul_comm]
      push_cast; rw [← pow_mul]
    rw [hcard_eq]
    have hsum_mix : (∑ x : Fin k → (α → Bool),
          boolSign (D.eval (Function.uncurry x)) *
            boolSign (combineProdBoolFun C f (Function.uncurry x))) /
          (Fintype.card (α → Bool) : ℝ) ^ k =
        ∑ x : Fin k → (α → Bool),
          (∏ i : Fin k, (δ * Pμ (x i) + (1 - δ) * Pν (x i))) *
            (boolSign (D.eval (Function.uncurry x)) * boolSign (C (fun i ↦ f (x i)))) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hprod : ∏ i : Fin k, (δ * Pμ (x i) + (1 - δ) * Pν (x i)) =
          ((Fintype.card (α → Bool) : ℝ) ^ k)⁻¹ := by
        calc ∏ i : Fin k, (δ * Pμ (x i) + (1 - δ) * Pν (x i))
            = ∏ _i : Fin k, (1 / (Fintype.card (α → Bool) : ℝ)) := by
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              exact hardcore_mixture_eq_unif hδ0 hδ1 hμ hmass (x i)
          _ = ((Fintype.card (α → Bool) : ℝ) ^ k)⁻¹ := by
              simp [Finset.prod_const, Fintype.card_fin]
      rw [hprod, div_eq_inv_mul]
      rfl
    rw [hsum_mix, hybridTerm, coupledExpect_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← sum_coupledWeight_finset Pμ Pν δ x, Finset.sum_mul]
    refine Finset.sum_congr rfl fun H _ ↦ ?_
    have hcube0 : cubeExpect (fun r ↦ boolSign (C (hybridVec f x H 0 r))) =
        boolSign (C (fun i ↦ f (x i))) := by
      have : (fun r ↦ boolSign (C (hybridVec f x H 0 r))) =
          fun _ ↦ boolSign (C (fun i ↦ f (x i))) := by
        ext r; congr 2; ext i; simp [hybridVec]
      rw [this, cubeExpect_const]
    rw [hcube0]
  have heqk : coupledExpect Pμ Pν δ
        (fun x H ↦ boolSign (D.eval (Function.uncurry x)) *
          cubeExpect (fun r ↦ boolSign (C (rerandomize f x H r)))) =
      hybridTerm D C f Pμ Pν δ k := by
    have hveck : ∀ x H r, hybridVec f x H k r = rerandomize f x H r := fun x H r ↦ by
      ext i
      have hlt : (i : ℕ) < k := i.isLt
      simp [hybridVec, rerandomize_apply, hlt]
    simp_rw [hybridTerm, hveck]
  rw [heq0, heqk, sum_telescoping (hybridTerm D C f Pμ Pν δ) k]
  calc |∑ t ∈ Finset.range k, (hybridTerm D C f Pμ Pν δ t - hybridTerm D C f Pμ Pν δ (t + 1))|
      ≤ ∑ t ∈ Finset.range k,
          |hybridTerm D C f Pμ Pν δ t - hybridTerm D C f Pμ Pν δ (t + 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ Finset.range k, (2 * δ * ε) := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        exact hybridStep_abs_le_of_isHardOnMeasure D C f hδ0.le hδ1 hμ hmass hδ0 hhard
          (Finset.mem_range.mp ht)
    _ = 2 * (k : ℝ) * δ * ε := by
        simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

private def witnessXor3 (x : Fin 3 → Bool) : Bool := bne (x 0) (bne (x 1) (x 2))

private lemma witness_wire0_unused (w : BooleanCircuit.Wire (Fin 3) 0) :
    ∃ k₁ : Fin 3, ∀ (k : Fin 3) (x : Fin 3 → Bool) (prev : Fin 0 → Bool), k ≠ k₁ →
      w.evalVal (Function.update x k (!x k)) prev = w.evalVal x prev := by
  cases w with
  | const b => exact ⟨0, fun _ _ _ _ ↦ by simp⟩
  | input j => exact ⟨j, fun k x _ hk ↦ by simp [Function.update_of_ne hk.symm]⟩
  | gate j => exact Fin.elim0 j

private lemma witness_gate0_unused (g : BooleanCircuit.Gate (Fin 3) 0) :
    ∃ k₁ k₂ : Fin 3, ∀ (k : Fin 3) (x : Fin 3 → Bool) (prev : Fin 0 → Bool),
      k ≠ k₁ → k ≠ k₂ → g.evalVal (Function.update x k (!x k)) prev = g.evalVal x prev := by
  cases g with
  | compl w =>
    rcases witness_wire0_unused w with ⟨k₁, hk₁⟩
    exact ⟨k₁, k₁, fun k x prev hk _ ↦ by simp [hk₁ k x prev hk]⟩
  | inf w₁ w₂ | sup w₁ w₂ =>
    rcases witness_wire0_unused w₁ with ⟨k₁, hk₁⟩
    rcases witness_wire0_unused w₂ with ⟨k₂, hk₂⟩
    exact ⟨k₁, k₂, fun k x prev h1 h2 ↦ by simp [hk₁ k x prev h1, hk₂ k x prev h2]⟩

private lemma witness_exists_ne2 (k₁ k₂ : Fin 3) : ∃ k : Fin 3, k ≠ k₁ ∧ k ≠ k₂ := by
  fin_cases k₁ <;> fin_cases k₂ <;> decide

private lemma witness_xor3_hard :
    IsHardOnMeasure witnessXor3 (fun _ : Fin 3 → Bool ↦ (1 / 2 : ℝ)) (1 / 2 + 0) 1 := by
  intro D hD
  have hflip_inv : ∃ k : Fin 3, ∀ x : Fin 3 → Bool,
      D.eval (Function.update x k (!x k)) = D.eval x := by
    rcases D with ⟨sz, gs, out⟩; dsimp only at hD
    have hsz : sz = 0 ∨ sz = 1 := by omega
    rcases hsz with rfl | rfl
    · cases out with
      | const b => exact ⟨0, fun x ↦ by cases b <;> simp [BooleanCircuit.Circuit.eval_def]⟩
      | input j =>
        obtain ⟨k, hk, _⟩ := witness_exists_ne2 j j
        exact ⟨k, fun x ↦ by
          simp [BooleanCircuit.Circuit.eval_def, Function.update_of_ne hk.symm]⟩
      | gate j => exact Fin.elim0 j
    · cases out with
      | const b => exact ⟨0, fun x ↦ by cases b <;> simp [BooleanCircuit.Circuit.eval_def]⟩
      | input j =>
        obtain ⟨k, hk, _⟩ := witness_exists_ne2 j j
        exact ⟨k, fun x ↦ by
          simp [BooleanCircuit.Circuit.eval_def, Function.update_of_ne hk.symm]⟩
      | gate j =>
        have hj0 : j = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim j _
        subst hj0
        rcases witness_gate0_unused (gs ⟨0, Nat.zero_lt_one⟩) with ⟨k₁, k₂, hk12⟩
        obtain ⟨k, hk1, hk2⟩ := witness_exists_ne2 k₁ k₂
        refine ⟨k, fun x ↦ ?_⟩
        simp only [BooleanCircuit.Circuit.eval_def, BooleanCircuit.Circuit.wireVal_gate]
        rw [BooleanCircuit.Circuit.gateVal_eq, BooleanCircuit.Circuit.gateVal_eq]
        dsimp only [BooleanCircuit.Circuit.gates]
        have hprev : (fun j : Fin 0 ↦ (⟨1, gs,
            BooleanCircuit.Wire.gate ⟨0, Nat.zero_lt_one⟩⟩ :
            BooleanCircuit.Circuit (Fin 3)).gateVal (Function.update x k (!x k))
            ⟨j.val, Nat.lt_trans j.isLt Nat.zero_lt_one⟩) = fun j : Fin 0 ↦ (⟨1, gs,
            BooleanCircuit.Wire.gate ⟨0, Nat.zero_lt_one⟩⟩ :
            BooleanCircuit.Circuit (Fin 3)).gateVal x
            ⟨j.val, Nat.lt_trans j.isLt Nat.zero_lt_one⟩ := funext fun j ↦ Fin.elim0 j
        rw [hprev]; exact hk12 k x _ hk1 hk2
  rcases hflip_inv with ⟨k, hk⟩
  let flipK : (Fin 3 → Bool) ≃ (Fin 3 → Bool) :=
    { toFun := fun x ↦ Function.update x k (!x k)
      invFun := fun x ↦ Function.update x k (!x k)
      left_inv := fun x ↦ by ext i; by_cases hi : i = k <;> simp [hi]
      right_inv := fun x ↦ by ext i; by_cases hi : i = k <;> simp [hi] }
  have hxor_flip : ∀ x : Fin 3 → Bool, witnessXor3 (flipK x) = !witnessXor3 x := fun x ↦ by
    fin_cases k <;> cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
      simp [witnessXor3, flipK, h0, h1, h2]
  have hsum_eq : (∑ x : Fin 3 → Bool, (1 / 2 : ℝ) *
        (if D.eval x = witnessXor3 x then 1 else 0)) =
      ∑ x : Fin 3 → Bool, (1 / 2 : ℝ) * (if D.eval x ≠ witnessXor3 x then 1 else 0) := by
    rw [← Fintype.sum_equiv flipK]; intro x
    have hD_eq : D.eval (flipK x) = D.eval x := hk x
    rw [hD_eq, hxor_flip x]
    cases D.eval x <;> cases witnessXor3 x <;> simp
  have htot : (∑ x : Fin 3 → Bool, (1 / 2 : ℝ) * (if D.eval x = witnessXor3 x then 1 else 0)) +
      (∑ x : Fin 3 → Bool, (1 / 2 : ℝ) * (if D.eval x ≠ witnessXor3 x then 1 else 0)) =
      ∑ _x : Fin 3 → Bool, (1 / 2 : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases h : D.eval x = witnessXor3 x <;> simp [h]
  linarith

-- Non-vacuity witnesses for `hardcore_bias_le_of_isHardOnMeasure` and
-- `abs_cubeExpect_combine_sub_coupledExpect_rerand_le` on `Fin 3 → Bool`:
example :
    let μ : (Fin 3 → Bool) → ℝ := fun _ ↦ 1 / 2
    let D : BooleanCircuit.Circuit (Fin 1 × Fin 3) := BooleanCircuit.Circuit.const false
    let C : (Fin 1 → Bool) → Bool := fun z ↦ z 0
    |(∑ ω : Fin 3 → Bool, if witnessXor3 ω = true then compHardcoreDist (1 / 2) μ ω else 0) -
        1 / 2| ≤
      (|cubeExpect (fun ω ↦ boolSign (witnessXor3 ω))| / 2 + (1 / 2 : ℝ) * 0) /
        (1 - (1 / 2 : ℝ)) ∧
    |cubeExpect (fun v : (Fin 1 × Fin 3) → Bool ↦
          boolSign (D.eval v) * boolSign (combineProdBoolFun C witnessXor3 v)) -
        coupledExpect (hardcoreDist (1 / 2) μ) (compHardcoreDist (1 / 2) μ) (1 / 2)
          (fun x H ↦ boolSign (D.eval (Function.uncurry x)) *
            cubeExpect (fun r ↦ boolSign (C (rerandomize witnessXor3 x H r))))| ≤
      2 * ((1 : ℕ) : ℝ) * (1 / 2 : ℝ) * 0 := by
  have hμ : IsDenseMeasure (1 / 2) (fun _ : Fin 3 → Bool ↦ (1 / 2 : ℝ)) :=
    isDenseMeasure_uniform (by norm_num) (by norm_num)
  have hmass : ∑ _ω : Fin 3 → Bool, (1 / 2 : ℝ) =
      (1 / 2 : ℝ) * (Fintype.card (Fin 3 → Bool) : ℝ) := by
    simp [Finset.sum_const, mul_comm]
  exact ⟨hardcore_bias_le_of_isHardOnMeasure (by norm_num) (by norm_num) hμ hmass
      witness_xor3_hard,
    abs_cubeExpect_combine_sub_coupledExpect_rerand_le (BooleanCircuit.Circuit.const false)
      (fun z : Fin 1 → Bool ↦ z 0) witnessXor3 (by norm_num) (by norm_num) hμ hmass
      witness_xor3_hard⟩

end HybridReplacement

end PaperLib.Complexity

end -- noncomputable section
