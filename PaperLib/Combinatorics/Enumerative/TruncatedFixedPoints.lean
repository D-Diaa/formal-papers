/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.Distributions.Poisson.Basic

import Mathlib.Algebra.Group.End
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm

/-!
# Truncated Permutation Fixed Points, Inclusion-Exclusion Laws, and Poisson Limits

Exact enumerative formulas and asymptotic Poisson limit theorems for the number of fixed points of a
uniform random permutation inside a prescribed subset of the domain:

1. **Subset fixed-point statistics (`Equiv.Perm.subsetFixedPointCount`,
   `Equiv.Perm.subsetFixedPointProb`)**: for a finite subset $s \subseteq \alpha$ of a finite type
   $\alpha$, counts $\chi_s(\sigma) = \#\{x \in s \mid \sigma(x) = x\}$ and uniform probabilities
   $\mathbb{P}(\chi_s = r)$ over $\mathrm{Perm}(\alpha)$.
2. **Exact inclusion-exclusion laws (`Equiv.Perm.card_perm_subsetFixedPointCount_eq_zero`,
   `Equiv.Perm.subsetFixedPointProb_eq_sum`, `Equiv.Perm.subsetFixedPointProb_univ_eq_sum`)**:
   closed-form alternating sums for subset derangements, exact $r$-fixed-point probabilities on any
   subset $s \subseteq \alpha$, and specialization to global fixed points and derangements on
   $\alpha$.
3. **Exact falling-factorial moments (`Equiv.Perm.descFactorial_moment_subsetFixedPointCount`)**:
   for every $k \le |\alpha|$, the uniform average of $\chi_s(\sigma)^{\underline{k}}$ over
   $\mathrm{Perm}(\alpha)$ equals $(\#s)^{\underline{k}} / |\alpha|^{\underline{k}}$.
4. **Factorial-to-ordinary Poisson moment bridge and truncated-permutation Poisson limit
   (`ProbabilityTheory.tendsto_moment_poissonMeasure_of_descFactorial`,
   `Equiv.Perm.tendsto_subsetFixedPointProb_poissonMeasure`,
   `Equiv.Perm.tendsto_moment_subsetFixedPointCount_poissonMeasure`)**: whenever $\#s_N / N \to t$
   as $N \to \infty$ for $s_N \subseteq \mathrm{Fin}\,N$ and $t \in \mathbb{R}_{\ge 0}$, both the
   point masses $\mathbb{P}(\chi_{s_N} = r)$ and all $m$-th moments converge to those of the Poisson
   measure $\mathrm{Po}(t)$.

## Main declarations

* `Equiv.Perm.subsetFixedPointCount`, `Equiv.Perm.subsetFixedPointProb`: fixed-point count and
  uniform probability on a subset $s \subseteq \alpha$.
* `Equiv.Perm.card_perm_fixing_finset`, `Equiv.Perm.card_perm_subsetFixedPointCount_eq_zero`,
  `Equiv.Perm.subsetFixedPointProb_eq_sum`, `Equiv.Perm.subsetFixedPointProb_univ_eq_sum`,
  `Equiv.Perm.subsetFixedPointProb_univ_zero`: pointwise stabilizer cardinalities and exact
  inclusion-exclusion distributions.
* `Equiv.Perm.descFactorial_moment_subsetFixedPointCount`: exact falling-factorial moment identity.
* `ProbabilityTheory.tendsto_moment_poissonMeasure_of_descFactorial`,
  `Equiv.Perm.tendsto_subsetFixedPointProb_poissonMeasure`,
  `Equiv.Perm.tendsto_moment_subsetFixedPointCount_poissonMeasure`: factorial-moment Poisson
  convergence criterion and asymptotic Poisson laws for truncated permutation fixed points.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace ProbabilityTheory

private def stirlingCoeff : ℕ → ℕ → ℝ
  | 0, k => if k = 0 then 1 else 0
  | m + 1, k => (if 0 < k then stirlingCoeff m (k - 1) else 0) + (k : ℝ) * stirlingCoeff m k

private lemma stirlingCoeff_eq_zero_of_gt :
    ∀ {m k : ℕ}, m < k → stirlingCoeff m k = 0
  | 0, k, h => by simp [stirlingCoeff, Nat.ne_of_gt h]
  | m + 1, k, h => by
      have hkpos : 0 < k := Nat.zero_lt_of_lt h
      have h1 : stirlingCoeff m (k - 1) = 0 := stirlingCoeff_eq_zero_of_gt (by omega)
      have h2 : stirlingCoeff m k = 0 := stirlingCoeff_eq_zero_of_gt (by omega)
      simp [stirlingCoeff, hkpos, h1, h2]

private lemma mul_descFactorial_cast (n k : ℕ) :
    (n : ℝ) * (n.descFactorial k : ℝ) =
      (n.descFactorial (k + 1) : ℝ) + (k : ℝ) * (n.descFactorial k : ℝ) := by
  by_cases hkn : k ≤ n
  · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hkn]
    ring
  · have hlt : n < k := Nat.lt_of_not_ge hkn
    rw [Nat.descFactorial_of_lt hlt, Nat.descFactorial_of_lt (Nat.lt_succ_of_lt hlt)]
    simp

private lemma nat_pow_eq_sum_stirlingCoeff_descFactorial :
    ∀ (m n : ℕ),
      (n : ℝ) ^ m = ∑ k ∈ range (m + 1), stirlingCoeff m k * (n.descFactorial k : ℝ)
  | 0, n => by simp [stirlingCoeff]
  | m + 1, n => by
      rw [pow_succ', nat_pow_eq_sum_stirlingCoeff_descFactorial m n, mul_sum]
      have hterm : ∀ k ∈ range (m + 1),
          (n : ℝ) * (stirlingCoeff m k * (n.descFactorial k : ℝ)) =
            stirlingCoeff m k * (n.descFactorial (k + 1) : ℝ) +
              ((k : ℝ) * stirlingCoeff m k) * (n.descFactorial k : ℝ) := by
        intro k _
        calc
          (n : ℝ) * (stirlingCoeff m k * (n.descFactorial k : ℝ))
              = stirlingCoeff m k * ((n : ℝ) * (n.descFactorial k : ℝ)) := by ring
          _ = stirlingCoeff m k *
                ((n.descFactorial (k + 1) : ℝ) + (k : ℝ) * (n.descFactorial k : ℝ)) := by
              rw [mul_descFactorial_cast]
          _ = stirlingCoeff m k * (n.descFactorial (k + 1) : ℝ) +
                ((k : ℝ) * stirlingCoeff m k) * (n.descFactorial k : ℝ) := by ring
      rw [sum_congr rfl hterm, sum_add_distrib]
      have hs1 :
          (∑ k ∈ range (m + 1), stirlingCoeff m k * (n.descFactorial (k + 1) : ℝ)) =
            ∑ k ∈ range (m + 2),
              (if 0 < k then stirlingCoeff m (k - 1) else 0) * (n.descFactorial k : ℝ) := by
        rw [sum_range_succ'
          (fun k ↦ (if 0 < k then stirlingCoeff m (k - 1) else 0) * (n.descFactorial k : ℝ))
          (m + 1)]
        simp only [lt_self_iff_false, ↓reduceIte, zero_mul, add_zero, Nat.succ_pos',
          Nat.add_sub_cancel]
      have hs2 :
          (∑ k ∈ range (m + 1), ((k : ℝ) * stirlingCoeff m k) * (n.descFactorial k : ℝ)) =
            ∑ k ∈ range (m + 2), ((k : ℝ) * stirlingCoeff m k) * (n.descFactorial k : ℝ) := by
        rw [sum_range_succ (f := fun k ↦ ((k : ℝ) * stirlingCoeff m k) * (n.descFactorial k : ℝ))
          (m + 1)]
        simp [stirlingCoeff_eq_zero_of_gt (Nat.lt_succ_self m)]
      rw [hs1, hs2, ← sum_add_distrib]
      refine sum_congr rfl fun k _ ↦ ?_
      simp only [stirlingCoeff]
      ring

private lemma integral_pow_poissonMeasure_eq_sum (r : ℝ≥0) (m : ℕ) :
    (∫ n : ℕ, (n : ℝ) ^ m ∂poissonMeasure r) =
      ∑ k ∈ range (m + 1), stirlingCoeff m k * (r : ℝ) ^ k := by
  have hint : Integrable (fun n : ℕ ↦ (n : ℝ) ^ m) (poissonMeasure r) := by
    have h := TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r (p := (m : ℝ))
      (Nat.cast_nonneg m)
    simpa [Real.rpow_natCast] using h
  have hhasSum := ProbabilityTheory.hasSum_integral_poissonMeasure hint
  simp only [smul_eq_mul] at hhasSum
  have hcomb : HasSum
      (fun n : ℕ ↦ ∑ k ∈ range (m + 1),
        stirlingCoeff m k * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ) *
          (n.descFactorial k : ℝ)))
      (∑ k ∈ range (m + 1), stirlingCoeff m k * (r : ℝ) ^ k) :=
    hasSum_sum fun k _ ↦
      (TauCeti.Probability.hasSum_descFactorial_poissonMeasure r k).mul_left (stirlingCoeff m k)
  have hfun : (fun n : ℕ ↦ Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ) * (n : ℝ) ^ m) =
      fun n : ℕ ↦ ∑ k ∈ range (m + 1),
        stirlingCoeff m k * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ) *
          (n.descFactorial k : ℝ)) := by
    funext n
    rw [nat_pow_eq_sum_stirlingCoeff_descFactorial m n, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hfun] at hhasSum
  exact hhasSum.unique hcomb

/-- If a sequence of integer-supported moment functionals `M N` satisfies
`M N (fun n ↦ n.descFactorial k) → r ^ k` for every `k : ℕ` and is linear on finite combinations,
then every ordinary `m`-th moment `M N (fun n ↦ n ^ m)` converges to the `m`-th moment of
`ProbabilityTheory.poissonMeasure r`. -/
theorem tendsto_moment_poissonMeasure_of_descFactorial {ι : Type*} {l : Filter ι}
    (r : ℝ≥0) (M : ι → (ℕ → ℝ) → ℝ)
    (hlin : ∀ (i : ι) (s : Finset ℕ) (c : ℕ → ℝ) (g : ℕ → ℕ → ℝ),
      M i (fun n ↦ ∑ k ∈ s, c k * g k n) = ∑ k ∈ s, c k * M i (g k))
    (hdesc : ∀ k : ℕ, Tendsto (fun i ↦ M i (fun n ↦ (n.descFactorial k : ℝ))) l (𝓝 ((r : ℝ) ^ k)))
    (m : ℕ) :
    Tendsto (fun i ↦ M i (fun n ↦ (n : ℝ) ^ m)) l
      (𝓝 (∫ n : ℕ, (n : ℝ) ^ m ∂poissonMeasure r)) := by
  rw [integral_pow_poissonMeasure_eq_sum r m]
  have hfun : (fun i ↦ M i (fun n ↦ (n : ℝ) ^ m)) =
      fun i ↦ ∑ k ∈ range (m + 1),
        stirlingCoeff m k * M i (fun n ↦ (n.descFactorial k : ℝ)) := by
    funext i
    have hpow : (fun n : ℕ ↦ (n : ℝ) ^ m) =
        fun n : ℕ ↦ ∑ k ∈ range (m + 1), stirlingCoeff m k * (n.descFactorial k : ℝ) :=
      funext (nat_pow_eq_sum_stirlingCoeff_descFactorial m)
    rw [hpow, hlin]
  rw [hfun]
  have hsum_tendsto : ∀ u : Finset ℕ,
      Tendsto (fun i ↦ ∑ k ∈ u, stirlingCoeff m k * M i (fun n ↦ (n.descFactorial k : ℝ))) l
        (𝓝 (∑ k ∈ u, stirlingCoeff m k * (r : ℝ) ^ k)) := by
    intro u
    induction u using Finset.cons_induction with
    | empty =>
        simp only [sum_empty]
        exact tendsto_const_nhds
    | cons a u ha ih =>
        simp_rw [sum_cons]
        exact ((hdesc a).const_mul (stirlingCoeff m a)).add ih
  exact hsum_tendsto (range (m + 1))

end ProbabilityTheory

namespace Equiv.Perm

section ExactCounts

/-- Number of fixed points `#(s.filter fun x ↦ σ x = x)` of a permutation `σ` inside a finite
subset `s`. -/
def subsetFixedPointCount {α : Type*} [DecidableEq α] (s : Finset α) (σ : Equiv.Perm α) : ℕ :=
  #(s.filter fun x ↦ σ x = x)

/-- Evaluation formula for `Equiv.Perm.subsetFixedPointCount`. -/
@[simp, grind =]
theorem subsetFixedPointCount_apply {α : Type*} [DecidableEq α] (s : Finset α)
    (σ : Equiv.Perm α) :
    subsetFixedPointCount s σ = #(s.filter fun x ↦ σ x = x) := by
  rfl

/-- Probability that a uniform random permutation `σ : Equiv.Perm α` has exactly `r` fixed points in
`s`. -/
noncomputable def subsetFixedPointProb {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (r : ℕ) : ℝ :=
  (#(univ.filter fun σ : Equiv.Perm α ↦ subsetFixedPointCount s σ = r) : ℝ) /
    (Fintype.card (Equiv.Perm α) : ℝ)

/-- Definitional formula for `Equiv.Perm.subsetFixedPointProb`. -/
theorem subsetFixedPointProb_def {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (r : ℕ) :
    subsetFixedPointProb s r =
      (#(univ.filter fun σ : Equiv.Perm α ↦ subsetFixedPointCount s σ = r) : ℝ) /
        (Fintype.card (Equiv.Perm α) : ℝ) := by
  rfl

/-- Number of permutations of `α` fixing every element of `t : Finset α` pointwise equals
`(Fintype.card α - #t)!`. -/
theorem card_perm_fixing_finset {α : Type*} [Fintype α] [DecidableEq α] (t : Finset α) :
    #(univ.filter fun σ : Equiv.Perm α ↦ ∀ x ∈ t, σ x = x) =
      (Fintype.card α - #t).factorial := by
  let p : α → Prop := fun x ↦ x ∉ t
  have heqv : Equiv.Perm (Subtype p) ≃ {σ : Equiv.Perm α // ∀ x ∈ t, σ x = x} :=
    (Equiv.Perm.subtypeEquivSubtypePerm p).trans
      (Equiv.subtypeEquivRight fun σ ↦ by
        simp only [p, Classical.not_not])
  have hcard_sub : Fintype.card {σ : Equiv.Perm α // ∀ x ∈ t, σ x = x} =
      #(univ.filter fun σ : Equiv.Perm α ↦ ∀ x ∈ t, σ x = x) :=
    Fintype.card_of_subtype (univ.filter fun σ : Equiv.Perm α ↦ ∀ x ∈ t, σ x = x)
      (fun _ ↦ mem_filter.trans ⟨fun h ↦ h.2, fun h ↦ ⟨mem_univ _, h⟩⟩)
  have hcard_p : Fintype.card (Subtype p) = Fintype.card α - #t := by
    have hsub : Fintype.card (Subtype p) = #(univ.filter p) :=
      Fintype.card_of_subtype (univ.filter p)
        (fun _ ↦ mem_filter.trans ⟨fun h ↦ h.2, fun h ↦ ⟨mem_univ _, h⟩⟩)
    have hfilt : univ.filter p = tᶜ := by
      ext x
      simp [p]
    rw [hsub, hfilt, card_compl]
  rw [← hcard_sub, ← Fintype.card_congr heqv, Fintype.card_perm, hcard_p]

/-- Inclusion-exclusion formula for the number of permutations `σ : Equiv.Perm α` having zero fixed
points in `s : Finset α`. -/
theorem card_perm_subsetFixedPointCount_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) :
    (#(univ.filter fun σ : Equiv.Perm α ↦ subsetFixedPointCount s σ = 0) : ℤ) =
      ∑ j ∈ range (#s + 1),
        (-1 : ℤ) ^ j * ((#s).choose j : ℤ) * ((Fintype.card α - j).factorial : ℤ) := by
  let S : α → Finset (Equiv.Perm α) := fun x ↦ univ.filter fun σ ↦ σ x = x
  have hinf_compl :
      (s.inf fun x ↦ (S x)ᶜ) =
        univ.filter (fun σ : Equiv.Perm α ↦ subsetFixedPointCount s σ = 0) := by
    ext σ
    simp only [Finset.mem_inf, mem_compl, mem_filter, mem_univ, true_and,
      subsetFixedPointCount_apply, card_eq_zero, filter_eq_empty_iff, S]
  have hinf_card : ∀ u ∈ s.powerset, #(u.inf S) = (Fintype.card α - #u).factorial := by
    intro u _
    have hu_eq : u.inf S = univ.filter (fun σ : Equiv.Perm α ↦ ∀ x ∈ u, σ x = x) := by
      ext σ
      simp [Finset.mem_inf, S]
    rw [hu_eq, card_perm_fixing_finset]
  rw [← hinf_compl, Finset.inclusion_exclusion_card_inf_compl]
  have hcongr :
      (∑ u ∈ s.powerset, (-1 : ℤ) ^ #u * (#(u.inf S) : ℤ)) =
        ∑ u ∈ s.powerset, (-1 : ℤ) ^ #u * ((Fintype.card α - #u).factorial : ℤ) :=
    sum_congr rfl fun u hu ↦ by rw [hinf_card u hu]
  rw [hcongr]
  have hmaps : ∀ u ∈ s.powerset, #u ∈ range (#s + 1) := fun u hu ↦
    mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp hu)))
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun j _ ↦ ?_
  have hfib : s.powerset.filter (fun u ↦ #u = j) = s.powersetCard j := by
    ext u
    simp [mem_powersetCard, mem_powerset]
  have hconst :
      (∑ u ∈ s.powerset.filter (fun u ↦ #u = j),
          (-1 : ℤ) ^ #u * ((Fintype.card α - #u).factorial : ℤ)) =
        ∑ _u ∈ s.powersetCard j,
          (-1 : ℤ) ^ j * ((Fintype.card α - j).factorial : ℤ) := by
    rw [← hfib]
    exact sum_congr rfl fun u hu ↦ by
      have huj : #u = j := (mem_filter.mp hu).2
      rw [huj]
  rw [hconst, sum_const, card_powersetCard, nsmul_eq_mul]
  ring

private lemma card_perm_subsetFixedPoints_eq_finset {α : Type*} [Fintype α] [DecidableEq α]
    {s t : Finset α} (hts : t ⊆ s) :
    (#(univ.filter fun σ : Equiv.Perm α ↦ s.filter (fun x ↦ σ x = x) = t) : ℤ) =
      ∑ j ∈ range (#s - #t + 1),
        (-1 : ℤ) ^ j * ((#s - #t).choose j : ℤ) *
          ((Fintype.card α - #t - j).factorial : ℤ) := by
  let p : α → Prop := fun x ↦ x ∉ t
  let s' : Finset (Subtype p) := univ.filter fun y : Subtype p ↦ y.1 ∈ s
  have hs'_card : #s' = #s - #t := by
    have hbij : #s' = #(s \ t) := by
      refine card_bij (fun (y : Subtype p) _ ↦ y.1) ?_ ?_ ?_
      · intro y hy
        simp only [s', mem_filter, mem_univ, true_and] at hy
        exact mem_sdiff.mpr ⟨hy, y.2⟩
      · intro y₁ _ y₂ _ h
        exact Subtype.ext h
      · intro x hx
        obtain ⟨hxs, hxnt⟩ := Finset.mem_sdiff.mp hx
        exact ⟨⟨x, hxnt⟩, mem_filter.mpr ⟨mem_univ _, hxs⟩, rfl⟩
    rw [hbij, card_sdiff, inter_eq_left.mpr hts]
  have hp_card : Fintype.card (Subtype p) = Fintype.card α - #t := by
    have hsub : Fintype.card (Subtype p) = #(univ.filter p) :=
      Fintype.card_of_subtype (univ.filter p)
        (fun _ ↦ mem_filter.trans ⟨fun h ↦ h.2, fun h ↦ ⟨mem_univ _, h⟩⟩)
    have hfilt : univ.filter p = tᶜ := by ext x; simp [p]
    rw [hsub, hfilt, card_compl]
  have hbij_perm :
      #(univ.filter fun τ : Equiv.Perm (Subtype p) ↦ subsetFixedPointCount s' τ = 0) =
        #(univ.filter fun σ : Equiv.Perm α ↦ s.filter (fun x ↦ σ x = x) = t) := by
    let φ := Equiv.Perm.subtypeEquivSubtypePerm p
    refine card_bij (fun τ _ ↦ (φ τ).1) ?_ ?_ ?_
    · intro τ hτ
      simp only [mem_filter, mem_univ, true_and, subsetFixedPointCount_apply, card_eq_zero,
        filter_eq_empty_iff] at hτ ⊢
      ext x
      simp only [mem_filter]
      refine ⟨fun ⟨hxs, hfix⟩ ↦ ?_, fun hxt ↦ ⟨hts hxt, ?_⟩⟩
      · by_contra hxnt
        have hτx : (φ τ).1 x = (τ ⟨x, hxnt⟩).1 :=
          Equiv.Perm.subtypeEquivSubtypePerm_apply_of_mem τ hxnt
        have hfix' : τ ⟨x, hxnt⟩ = ⟨x, hxnt⟩ := Subtype.ext (hτx.symm.trans hfix)
        exact @hτ ⟨x, hxnt⟩ (mem_filter.mpr ⟨mem_univ _, hxs⟩) hfix'
      · exact Equiv.Perm.subtypeEquivSubtypePerm_apply_of_not_mem τ (by simp [p, hxt])
    · intro τ₁ _ τ₂ _ h
      exact φ.injective (Subtype.ext h)
    · intro σ hσ
      simp only [mem_filter, mem_univ, true_and] at hσ
      have hfix_t : ∀ x : α, ¬p x → σ x = x := by
        intro x hnp
        have hxt : x ∈ t := by simpa [p] using hnp
        rw [← hσ, mem_filter] at hxt
        exact hxt.2
      let τ : Equiv.Perm (Subtype p) := φ.symm ⟨σ, hfix_t⟩
      have hφτ : (φ τ).1 = σ := congrArg Subtype.val (φ.apply_symm_apply ⟨σ, hfix_t⟩)
      refine ⟨τ, ?_, hφτ⟩
      simp only [mem_filter, mem_univ, true_and, subsetFixedPointCount_apply, card_eq_zero,
        filter_eq_empty_iff]
      intro y hy hτy
      simp only [s', mem_filter, mem_univ, true_and] at hy
      have hσy : σ y.1 = y.1 := by
        rw [← hφτ, Equiv.Perm.subtypeEquivSubtypePerm_apply_of_mem τ y.2, hτy]
      have hyt : y.1 ∈ t := by
        rw [← hσ]
        exact mem_filter.mpr ⟨hy, hσy⟩
      exact y.2 hyt
  rw [← hbij_perm, card_perm_subsetFixedPointCount_eq_zero s', hs'_card, hp_card]

private lemma descFactorial_mul_factorial_sub {m k : ℕ} (hk : k ≤ m) :
    m.descFactorial k * (m - k).factorial = m.factorial := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm k.factorial,
    Nat.choose_mul_factorial_mul_factorial hk]

private lemma choose_mul_choose_eq_descFactorial {m r j : ℕ} (hrj : r + j ≤ m) :
    (m.choose r : ℝ) * ((m - r).choose j : ℝ) * ((r.factorial : ℝ) * (j.factorial : ℝ)) =
      (m.descFactorial (r + j) : ℝ) := by
  have hr : r ≤ m := by omega
  have hj : j ≤ m - r := by omega
  have h1 : m.choose r * r.factorial * (m - r).factorial = m.factorial :=
    Nat.choose_mul_factorial_mul_factorial hr
  have h2 : (m - r).choose j * j.factorial * (m - r - j).factorial = (m - r).factorial :=
    Nat.choose_mul_factorial_mul_factorial hj
  have h3 : m.descFactorial (r + j) * (m - (r + j)).factorial = m.factorial :=
    descFactorial_mul_factorial_sub hrj
  have hsub : m - r - j = m - (r + j) := Nat.sub_sub m r j
  rw [hsub] at h2
  have hprod :
      (m.choose r * (m - r).choose j * (r.factorial * j.factorial)) *
          (m - (r + j)).factorial =
        m.descFactorial (r + j) * (m - (r + j)).factorial := by
    calc
      (m.choose r * (m - r).choose j * (r.factorial * j.factorial)) *
          (m - (r + j)).factorial
          = m.choose r * r.factorial *
              ((m - r).choose j * j.factorial * (m - (r + j)).factorial) := by ring
      _ = m.choose r * r.factorial * (m - r).factorial := by rw [h2]
      _ = m.factorial := h1
      _ = m.descFactorial (r + j) * (m - (r + j)).factorial := h3.symm
  have hnat := Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) hprod
  exact_mod_cast hnat

/-- Exact inclusion-exclusion probability formula for `Equiv.Perm.subsetFixedPointProb s r`:
valid for all `r : ℕ` (automatically vanishing when `#s < r`). -/
theorem subsetFixedPointProb_eq_sum {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (r : ℕ) :
    subsetFixedPointProb s r =
      ∑ j ∈ range (#s - r + 1),
        (-1 : ℝ) ^ j / ((r.factorial : ℝ) * (j.factorial : ℝ)) *
          (((#s).descFactorial (r + j) : ℝ) /
            ((Fintype.card α).descFactorial (r + j) : ℝ)) := by
  by_cases hrs : r ≤ #s
  · have hs_le : #s ≤ Fintype.card α := card_le_univ s
    let P : Finset (Equiv.Perm α) := univ.filter fun σ ↦ subsetFixedPointCount s σ = r
    have hmaps : ∀ σ ∈ P, s.filter (fun x ↦ σ x = x) ∈ s.powersetCard r := by
      intro σ hσ
      simp only [P, mem_filter, mem_univ, true_and, subsetFixedPointCount_apply] at hσ
      exact mem_powersetCard.mpr ⟨filter_subset _ s, hσ⟩
    have hpart : (#P : ℤ) =
        ∑ t ∈ s.powersetCard r,
          (#(univ.filter fun σ : Equiv.Perm α ↦ s.filter (fun x ↦ σ x = x) = t) : ℤ) := by
      have hcard := card_eq_sum_card_fiberwise hmaps
      have hcongr :
          (∑ t ∈ s.powersetCard r, #(P.filter fun σ ↦ s.filter (fun x ↦ σ x = x) = t)) =
            ∑ t ∈ s.powersetCard r,
              #(univ.filter fun σ : Equiv.Perm α ↦ s.filter (fun x ↦ σ x = x) = t) := by
        refine sum_congr rfl fun t ht ↦ congrArg Finset.card ?_
        have htr : #t = r := (mem_powersetCard.mp ht).2
        ext σ
        simp only [P, mem_filter, mem_univ, true_and, subsetFixedPointCount_apply]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [h, htr], h⟩⟩
      rw [hcongr] at hcard
      exact_mod_cast hcard
    have hconst :
        (∑ t ∈ s.powersetCard r,
            (#(univ.filter fun σ : Equiv.Perm α ↦ s.filter (fun x ↦ σ x = x) = t) : ℤ)) =
          ((#s).choose r : ℤ) *
            ∑ j ∈ range (#s - r + 1),
              (-1 : ℤ) ^ j * ((#s - r).choose j : ℤ) *
                ((Fintype.card α - r - j).factorial : ℤ) := by
      have hterm : ∀ t ∈ s.powersetCard r,
          (#(univ.filter fun σ : Equiv.Perm α ↦ s.filter (fun x ↦ σ x = x) = t) : ℤ) =
            ∑ j ∈ range (#s - r + 1),
              (-1 : ℤ) ^ j * ((#s - r).choose j : ℤ) *
                ((Fintype.card α - r - j).factorial : ℤ) := by
        intro t ht
        obtain ⟨hts, htr⟩ := mem_powersetCard.mp ht
        rw [card_perm_subsetFixedPoints_eq_finset hts, htr]
      rw [sum_congr rfl hterm, sum_const, card_powersetCard, nsmul_eq_mul]
    rw [hconst] at hpart
    have hreal : (#P : ℝ) =
        ((#s).choose r : ℝ) *
          ∑ j ∈ range (#s - r + 1),
            (-1 : ℝ) ^ j * ((#s - r).choose j : ℝ) *
              ((Fintype.card α - r - j).factorial : ℝ) := by
      exact_mod_cast hpart
    rw [subsetFixedPointProb_def]
    change (#P : ℝ) / (Fintype.card (Equiv.Perm α) : ℝ) = _
    rw [Fintype.card_perm, hreal, mul_sum, sum_div]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ #s - r := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hrj_s : r + j ≤ #s := by omega
    have hrj_N : r + j ≤ Fintype.card α := le_trans hrj_s hs_le
    have hN_fac : ((Fintype.card α).factorial : ℝ) =
        ((Fintype.card α).descFactorial (r + j) : ℝ) *
          ((Fintype.card α - (r + j)).factorial : ℝ) := by
      exact_mod_cast (descFactorial_mul_factorial_sub hrj_N).symm
    have hsubN : Fintype.card α - r - j = Fintype.card α - (r + j) :=
      Nat.sub_sub (Fintype.card α) r j
    have hr_ne : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hj_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hrem_ne : ((Fintype.card α - (r + j)).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hdesc_ne : ((Fintype.card α).descFactorial (r + j) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.descFactorial_pos.mpr hrj_N))
    have hchoose := choose_mul_choose_eq_descFactorial hrj_s
    rw [hsubN, hN_fac, ← hchoose]
    field_simp [hr_ne, hj_ne, hrem_ne, hdesc_ne]
  · have hlt : #s < r := Nat.lt_of_not_ge hrs
    have hempty : (univ.filter fun σ : Equiv.Perm α ↦ subsetFixedPointCount s σ = r) = ∅ := by
      rw [filter_eq_empty_iff]
      intro σ _ hEq
      have hle : subsetFixedPointCount s σ ≤ #s := card_filter_le s _
      omega
    have hsub0 : #s - r = 0 := Nat.sub_eq_zero_of_le hlt.le
    rw [subsetFixedPointProb_def, hempty, hsub0]
    simp [Nat.descFactorial_of_lt hlt]

/-- Global fixed-point probability over `Equiv.Perm α`: for `r ≤ Fintype.card α`, equals
`(r!)⁻¹ * ∑_{j = 0}^{|α| - r} (-1)^j / j!`, and `0` for `Fintype.card α < r`. -/
theorem subsetFixedPointProb_univ_eq_sum {α : Type*} [Fintype α] [DecidableEq α] (r : ℕ) :
    subsetFixedPointProb (univ : Finset α) r =
      if r ≤ Fintype.card α then
        (1 / (r.factorial : ℝ)) *
          ∑ j ∈ range (Fintype.card α - r + 1), (-1 : ℝ) ^ j / (j.factorial : ℝ)
      else 0 := by
  split_ifs with hr
  · rw [subsetFixedPointProb_eq_sum, card_univ, mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ Fintype.card α - r := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hrj : r + j ≤ Fintype.card α := by omega
    have hdesc_ne : ((Fintype.card α).descFactorial (r + j) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.descFactorial_pos.mpr hrj))
    rw [div_self hdesc_ne, mul_one]
    ring
  · rw [subsetFixedPointProb_eq_sum, card_univ]
    have hlt : Fintype.card α < r := Nat.lt_of_not_ge hr
    have hsub0 : Fintype.card α - r = 0 := Nat.sub_eq_zero_of_le hlt.le
    rw [hsub0]
    simp [Nat.descFactorial_of_lt hlt]

/-- Derangement probability over `Equiv.Perm α`: equals `∑_{j = 0}^{|α|} (-1)^j / j!`. -/
theorem subsetFixedPointProb_univ_zero {α : Type*} [Fintype α] [DecidableEq α] :
    subsetFixedPointProb (univ : Finset α) 0 =
      ∑ j ∈ range (Fintype.card α + 1), (-1 : ℝ) ^ j / (j.factorial : ℝ) := by
  rw [subsetFixedPointProb_univ_eq_sum]
  simp

/-- Exact falling-factorial moment of `Equiv.Perm.subsetFixedPointCount s`: for every
`k ≤ Fintype.card α`, the uniform average of `(subsetFixedPointCount s σ).descFactorial k` equals
`(#s).descFactorial k / (Fintype.card α).descFactorial k`. -/
theorem descFactorial_moment_subsetFixedPointCount {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) {k : ℕ} (hk : k ≤ Fintype.card α) :
    (∑ σ : Equiv.Perm α, ((subsetFixedPointCount s σ).descFactorial k : ℝ)) /
        (Fintype.card (Equiv.Perm α) : ℝ) =
      ((#s).descFactorial k : ℝ) / ((Fintype.card α).descFactorial k : ℝ) := by
  have hpointwise : ∀ σ : Equiv.Perm α,
      (subsetFixedPointCount s σ).descFactorial k =
        k.factorial * ∑ t ∈ s.powersetCard k, if ∀ x ∈ t, σ x = x then 1 else 0 := by
    intro σ
    rw [Nat.descFactorial_eq_factorial_mul_choose, subsetFixedPointCount_apply]
    congr 1
    rw [← card_powersetCard, sum_boole, Nat.cast_id]
    congr 1
    ext t
    simp only [mem_powersetCard, mem_filter, subset_iff]
    exact ⟨fun ⟨ht, hc⟩ ↦ ⟨⟨fun x hx ↦ (ht hx).1, hc⟩, fun x hx ↦ (ht hx).2⟩,
      fun ⟨⟨ht, hc⟩, hfix⟩ ↦ ⟨fun x hx ↦ ⟨ht hx, hfix x hx⟩, hc⟩⟩
  have hsum_nat :
      (∑ σ : Equiv.Perm α, (subsetFixedPointCount s σ).descFactorial k) =
        (#s).descFactorial k * (Fintype.card α - k).factorial := by
    simp_rw [hpointwise, ← mul_sum]
    rw [sum_comm]
    have dinner : ∀ t ∈ s.powersetCard k,
        (∑ σ : Equiv.Perm α, if ∀ x ∈ t, σ x = x then 1 else 0) =
          (Fintype.card α - k).factorial := by
      intro t ht
      have htk : #t = k := (mem_powersetCard.mp ht).2
      rw [sum_boole, Nat.cast_id, card_perm_fixing_finset, htk]
    rw [sum_congr rfl dinner, sum_const, card_powersetCard, smul_eq_mul, ← mul_assoc,
      ← Nat.descFactorial_eq_factorial_mul_choose]
  have hsum_real :
      (∑ σ : Equiv.Perm α, ((subsetFixedPointCount s σ).descFactorial k : ℝ)) =
        ((#s).descFactorial k : ℝ) * ((Fintype.card α - k).factorial : ℝ) := by
    exact_mod_cast hsum_nat
  have hN_fac : ((Fintype.card α).factorial : ℝ) =
      ((Fintype.card α).descFactorial k : ℝ) * ((Fintype.card α - k).factorial : ℝ) := by
    exact_mod_cast (descFactorial_mul_factorial_sub hk).symm
  have hrem_ne : ((Fintype.card α - k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [Fintype.card_perm, hsum_real, hN_fac, mul_div_mul_right _ _ hrem_ne]

end ExactCounts

section PoissonAsymptotics

private lemma descFactorial_mono_left {a b : ℕ} (hab : a ≤ b) :
    ∀ k : ℕ, a.descFactorial k ≤ b.descFactorial k
  | 0 => le_rfl
  | k + 1 => by
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
      exact Nat.mul_le_mul (Nat.sub_le_sub_right hab k) (descFactorial_mono_left hab k)

private lemma cast_descFactorial_succ (m d : ℕ) :
    (m.descFactorial (d + 1) : ℝ) = ((m : ℝ) - (d : ℝ)) * (m.descFactorial d : ℝ) := by
  by_cases hdm : d ≤ m
  · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hdm]
  · have hlt : m < d := Nat.lt_of_not_ge hdm
    rw [Nat.descFactorial_of_lt hlt, Nat.descFactorial_of_lt (Nat.lt_succ_of_lt hlt)]
    simp

private lemma tendsto_descFactorial_ratio {m : ℕ → ℕ} {t : ℝ}
    (hm : Tendsto (fun N : ℕ ↦ (m N : ℝ) / (N : ℝ)) atTop (𝓝 t)) (k : ℕ) :
    Tendsto (fun N : ℕ ↦ ((m N).descFactorial k : ℝ) / (N.descFactorial k : ℝ))
      atTop (𝓝 (t ^ k)) := by
  induction k with
  | zero =>
      simp
  | succ d ih =>
      have hfactor : Tendsto (fun N : ℕ ↦ ((m N : ℝ) - (d : ℝ)) / ((N : ℝ) - (d : ℝ)))
          atTop (𝓝 t) := by
        have hdN : Tendsto (fun N : ℕ ↦ (d : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have hnum : Tendsto (fun N : ℕ ↦ (m N : ℝ) / (N : ℝ) - (d : ℝ) / (N : ℝ))
            atTop (𝓝 (t - 0)) := hm.sub hdN
        have hden : Tendsto (fun N : ℕ ↦ (1 : ℝ) - (d : ℝ) / (N : ℝ))
            atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hdN
        have hquot := hnum.div hden (by norm_num)
        simp only [sub_zero, div_one] at hquot
        refine hquot.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with N hN
        have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
        simp only [Pi.div_apply]
        field_simp [hN0]
      have hprod : Tendsto
          (fun N : ℕ ↦ (((m N : ℝ) - (d : ℝ)) / ((N : ℝ) - (d : ℝ))) *
            (((m N).descFactorial d : ℝ) / (N.descFactorial d : ℝ)))
          atTop (𝓝 (t * t ^ d)) := hfactor.mul ih
      rw [pow_succ']
      refine hprod.congr' ?_
      filter_upwards [eventually_gt_atTop d] with N hN
      have hdN_le : d ≤ N := hN.le
      rw [cast_descFactorial_succ (m N) d, Nat.descFactorial_succ, Nat.cast_mul,
        Nat.cast_sub hdN_le, div_mul_div_comm]

/-- Pointwise convergence of `Equiv.Perm.subsetFixedPointProb (s N) r` to the Poisson mass
`(ProbabilityTheory.poissonMeasure t).real {r}` whenever `#(s N) / N → t` as `N → ∞`. -/
theorem tendsto_subsetFixedPointProb_poissonMeasure (s : ∀ N : ℕ, Finset (Fin N)) (t : ℝ≥0)
    (hs : Tendsto (fun N : ℕ ↦ (#(s N) : ℝ) / (N : ℝ)) atTop (𝓝 (t : ℝ))) (r : ℕ) :
    Tendsto (fun N : ℕ ↦ subsetFixedPointProb (s N) r)
      atTop (𝓝 ((poissonMeasure t).real {r})) := by
  let F : ℕ → ℕ → ℝ := fun N j ↦
    (-1 : ℝ) ^ j / ((r.factorial : ℝ) * (j.factorial : ℝ)) *
      (((#(s N)).descFactorial (r + j) : ℝ) / (N.descFactorial (r + j) : ℝ))
  let g : ℕ → ℝ := fun j ↦
    (-1 : ℝ) ^ j / ((r.factorial : ℝ) * (j.factorial : ℝ)) * (t : ℝ) ^ (r + j)
  let bound : ℕ → ℝ := fun j ↦ (r.factorial : ℝ)⁻¹ * ((1 : ℝ) ^ j / (j.factorial : ℝ))
  have hsum_bound : Summable bound :=
    (Real.summable_pow_div_factorial 1).mul_left (r.factorial : ℝ)⁻¹
  have hterm : ∀ j : ℕ, Tendsto (fun N ↦ F N j) atTop (𝓝 (g j)) := fun j ↦
    (tendsto_descFactorial_ratio hs (r + j)).const_mul _
  have hnorm : ∀ᶠ N : ℕ in atTop, ∀ j : ℕ, ‖F N j‖ ≤ bound j := by
    refine Filter.Eventually.of_forall fun N j ↦ ?_
    have hs_le : #(s N) ≤ N := by simpa using card_le_univ (s N)
    have hdesc_le : (#(s N)).descFactorial (r + j) ≤ N.descFactorial (r + j) :=
      descFactorial_mono_left hs_le (r + j)
    have hratio_nonneg :
        0 ≤ ((#(s N)).descFactorial (r + j) : ℝ) / (N.descFactorial (r + j) : ℝ) := by
      positivity
    have hratio_le :
        ((#(s N)).descFactorial (r + j) : ℝ) / (N.descFactorial (r + j) : ℝ) ≤ 1 := by
      by_cases h0 : N.descFactorial (r + j) = 0
      · simp [h0]
      · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
        exact_mod_cast hdesc_le
    rw [Real.norm_eq_abs]
    dsimp [F, bound]
    rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (r.factorial : ℝ) * (j.factorial : ℝ)),
      abs_of_nonneg hratio_nonneg]
    calc
      1 / ((r.factorial : ℝ) * (j.factorial : ℝ)) *
          (((#(s N)).descFactorial (r + j) : ℝ) / (N.descFactorial (r + j) : ℝ))
          ≤ 1 / ((r.factorial : ℝ) * (j.factorial : ℝ)) * 1 := by gcongr
      _ = (r.factorial : ℝ)⁻¹ * (1 / (j.factorial : ℝ)) := by ring
  have htsum := tendsto_tsum_of_dominated_convergence hsum_bound hterm hnorm
  have hF_eq : ∀ N : ℕ, (∑' j : ℕ, F N j) = subsetFixedPointProb (s N) r := by
    intro N
    rw [subsetFixedPointProb_eq_sum]
    simp only [Fintype.card_fin]
    refine tsum_eq_sum fun j hj ↦ ?_
    have hj_gt : #(s N) - r < j := Nat.lt_of_not_ge (Nat.lt_succ_iff.not.mp (mem_range.not.mp hj))
    have hlt : #(s N) < r + j := by omega
    simp [F, Nat.descFactorial_of_lt hlt]
  have hg_sum : (∑' j : ℕ, g j) = (poissonMeasure t).real {r} := by
    rw [poissonMeasure_real_singleton]
    have hexp : HasSum (fun j : ℕ ↦ (-(t : ℝ)) ^ j / (j.factorial : ℝ)) (Real.exp (-(t : ℝ))) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (-(t : ℝ))
    have hmul := hexp.mul_left ((t : ℝ) ^ r / (r.factorial : ℝ))
    have hg_eq : g = fun j : ℕ ↦
        ((t : ℝ) ^ r / (r.factorial : ℝ)) * ((-(t : ℝ)) ^ j / (j.factorial : ℝ)) := by
      funext j
      dsimp [g]
      rw [pow_add, neg_eq_neg_one_mul (t : ℝ), mul_pow]
      ring
    rw [hg_eq, hmul.tsum_eq]
    ring
  simp_rw [hF_eq] at htsum
  rwa [hg_sum] at htsum

/-- Convergence of all `m`-th moments of `Equiv.Perm.subsetFixedPointCount (s N)` to the `m`-th
moments of `ProbabilityTheory.poissonMeasure t` whenever `#(s N) / N → t` as `N → ∞`. -/
theorem tendsto_moment_subsetFixedPointCount_poissonMeasure
    (s : ∀ N : ℕ, Finset (Fin N)) (t : ℝ≥0)
    (hs : Tendsto (fun N : ℕ ↦ (#(s N) : ℝ) / (N : ℝ)) atTop (𝓝 (t : ℝ))) (m : ℕ) :
    Tendsto
      (fun N : ℕ ↦
        (∑ σ : Equiv.Perm (Fin N), (subsetFixedPointCount (s N) σ : ℝ) ^ m) /
          (Fintype.card (Equiv.Perm (Fin N)) : ℝ))
      atTop (𝓝 (∫ n : ℕ, (n : ℝ) ^ m ∂poissonMeasure t)) := by
  let M : ℕ → (ℕ → ℝ) → ℝ := fun N f ↦
    (∑ σ : Equiv.Perm (Fin N), f (subsetFixedPointCount (s N) σ)) /
      (Fintype.card (Equiv.Perm (Fin N)) : ℝ)
  refine ProbabilityTheory.tendsto_moment_poissonMeasure_of_descFactorial t M ?_ ?_ m
  · intro N u c g
    dsimp [M]
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [← mul_sum, mul_div_assoc]
  · intro k
    refine (tendsto_descFactorial_ratio hs k).congr' ?_
    filter_upwards [eventually_ge_atTop k] with N hN
    have hkN : k ≤ Fintype.card (Fin N) := by simpa using hN
    dsimp only [M]
    rw [descFactorial_moment_subsetFixedPointCount (s N) hkN, Fintype.card_fin]

end PoissonAsymptotics

end Equiv.Perm
