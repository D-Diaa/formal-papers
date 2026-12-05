/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Minimax.MinimaxValueDifferentiability.Differentiability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Examples and Sharpness Counterexamples for Minimax Value Differentiability

Concrete witness and hypothesis-sharpness examples illustrating the Bonnans–Shapiro Hadamard
directional differentiability theorem for `V(φ) = inf_{γ ∈ Γ} sup_{ξ ∈ Ξ} φ(γ, ξ)` on
`C(↥Γ × ↥Ξ, ℝ)`, proved under standard Lean axioms:

1. `kinked_minimax_example`: `Γ = [-1, 1]`, `Ξ = {-1, 1}`, `f(γ, ξ) = ξγ + γ^2`, verifying
   `M_f(γ) = |γ| + γ^2`, `Γ*_f = {0} ⊆ int(Γ)`, the unique two-point Lagrange multiplier measure
   `μ(0) = (1/2) δ_{-1} + (1/2) δ_1`, the Hadamard directional derivative formula `V'_f(η)`, and
   direct confirmation along `η(γ, ξ) = ξ`.
2. `sharpness_nonunique_multipliers`: `Γ = [-1, 1]`, `Ξ = {1, 2}`, `f(γ, ξ) = ξγ^2`, where
   `Λ_{≤ 2}(0)` contains an entire segment of multipliers and the two-sided bounds strictly
   separate.
3. `hadamard_not_frechet_example`: `Γ = [-1, 1]`, `Ξ = {0}`, `f(γ, 0) = γ^2`, where `V` is
   Hadamard directionally differentiable with continuous linear directional derivative `η ↦ η(0, 0)`
   yet fails to be Fréchet differentiable on `C(↥Γ × ↥Ξ, ℝ)`.
4. `boundary_optimum_empty_multipliers`: `Γ = [0, 1]`, `Ξ = {0}`, `f(γ, 0) = γ`, where the outer
   optimal solution `γ* = 0` lies on the boundary of `Γ` and the Lagrange multiplier set is empty.

## Main results

* `PaperLib.Optimization.Minimax.kinked_minimax_example`,
  `PaperLib.Optimization.Minimax.sharpness_nonunique_multipliers`,
  `PaperLib.Optimization.Minimax.hadamard_not_frechet_example`,
  `PaperLib.Optimization.Minimax.boundary_optimum_empty_multipliers`.

## References

* J. Frédéric Bonnans and Alexander Shapiro, *Perturbation Analysis of Optimization Problems*,
  Springer, 2000, Theorem 4.26 and Section 5.4.4, https://doi.org/10.1007/978-1-4612-1394-9.
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators

namespace PaperLib.Optimization.Minimax

section Examples

private lemma hasGradientAt_real_of_hasDerivAt {g : ℝ → ℝ} {g' x : ℝ} (h : HasDerivAt g g' x) :
    HasGradientAt g g' x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h.hasFDerivAt using 1
  apply ContinuousLinearMap.ext_ring
  simp [InnerProductSpace.toDual_apply_apply]

private lemma interior_Icc_real {a b : ℝ} : interior (Set.Icc a b) = Set.Ioo a b :=
  interior_Icc

/-- **Example (Kinked Minimax Witness with Unique Two-Point Multiplier)**:
on `Γ = [-1, 1]` and `Ξ = {-1, 1}` with `f(γ, ξ) = ξγ + γ^2`, we have `M_f(γ) = |γ| + γ^2`,
`V(f) = 0`, `Γ*_f = {0} ⊆ interior Γ`, unique Lagrange multiplier measure
`(1/2) δ_{-1} + (1/2) δ_1`, Hadamard directional derivative
`V'_f(η) = (1/2) η(0, -1) + (1/2) η(0, 1)` for every `η ∈ C(↥Γ × ↥Ξ, ℝ)`, and for `η(γ, ξ) = ξ`,
`V(f + t η) = t^2` for all `t ∈ [0, 1/2]`. -/
theorem kinked_minimax_example :
    let Γ : Set ℝ := Set.Icc (-1 : ℝ) 1
    let Ξ : Set ℝ := ({-1, 1} : Set ℝ)
    let f : C(↥Γ × ↥Ξ, ℝ) := ⟨fun p ↦ p.2.1 * p.1.1 + p.1.1 ^ 2, by continuity⟩
    let γ₀ : ↥Γ := ⟨0, by simp [Γ]⟩
    let gradf : ℝ → ℝ → ℝ := fun γ ξ ↦ ξ + 2 * γ
    let μ₀ : ℝ →₀ ℝ := Finsupp.single (-1 : ℝ) (1 / 2) + Finsupp.single (1 : ℝ) (1 / 2)
    let η₀ : C(↥Γ × ↥Ξ, ℝ) := ⟨fun p ↦ p.2.1, by continuity⟩
    (∀ γ : ↥Γ, innerSupVal Γ Ξ f γ = |γ.1| + γ.1 ^ 2) ∧
    minimaxValue Γ Ξ f = 0 ∧
    outerMinSet Γ Ξ f = {0} ∧
    outerMinSet Γ Ξ f ⊆ interior Γ ∧
    IsContGammaDiffAt Γ Ξ f (Set.Ioo (-1 : ℝ) 1) gradf ∧
    activeMaxSet Γ Ξ f γ₀ = Ξ ∧
    activeDiscreteMultipliers Γ Ξ f gradf γ₀ = {μ₀} ∧
    (∀ η : C(↥Γ × ↥Ξ, ℝ), Tendsto (fun p : ℝ × C(↥Γ × ↥Ξ, ℝ) ↦
        (minimaxValue Γ Ξ (f + p.1 • p.2) - minimaxValue Γ Ξ f) / p.1)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 η)
      (𝓝 ((1 / 2) * η (γ₀, ⟨-1, by simp [Ξ]⟩) + (1 / 2) * η (γ₀, ⟨1, by simp [Ξ]⟩)))) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), minimaxValue Γ Ξ (f + t • η₀) = t ^ 2) ∧
    Tendsto (fun t : ℝ ↦ (minimaxValue Γ Ξ (f + t • η₀) - minimaxValue Γ Ξ f) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  intro Γ Ξ f γ₀ gradf μ₀ η₀
  have hΓ_ne : Γ.Nonempty := ⟨0, by simp [Γ]⟩
  have hΞ_ne : Ξ.Nonempty := ⟨1, by simp [Ξ]⟩
  have : Nonempty ↥Γ := hΓ_ne.to_subtype
  have : CompactSpace ↥Ξ :=
    isCompact_iff_compactSpace.mp (isCompact_singleton.insert (-1))
  have hM : ∀ γ : ↥Γ, innerSupVal Γ Ξ f γ = |γ.1| + γ.1 ^ 2 := by
    intro γ
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun ξ ↦ ?_
      change ξ.1 * γ.1 + γ.1 ^ 2 ≤ |γ.1| + γ.1 ^ 2
      rcases ξ.2 with h1 | h1
      · rw [h1, neg_one_mul]; linarith [neg_le_abs γ.1]
      · rw [Set.mem_singleton_iff] at h1; rw [h1, one_mul]; linarith [le_abs_self γ.1]
    · have : Nonempty ↥Ξ := hΞ_ne.to_subtype
      rcases le_total γ.1 0 with hle | hge
      · have hle' := le_ciSup (f := fun ξ : ↥Ξ ↦ f (γ, ξ))
          ((Set.Finite.bddAbove (Set.finite_range _))) ⟨-1, by simp [Ξ]⟩
        change (-1 : ℝ) * γ.1 + γ.1 ^ 2 ≤ innerSupVal Γ Ξ f γ at hle'
        rw [neg_one_mul] at hle'
        nth_rw 1 [← abs_of_nonpos hle] at hle'
        exact hle'
      · have hle' := le_ciSup (f := fun ξ : ↥Ξ ↦ f (γ, ξ))
          ((Set.Finite.bddAbove (Set.finite_range _))) ⟨1, by simp [Ξ]⟩
        change (1 : ℝ) * γ.1 + γ.1 ^ 2 ≤ innerSupVal Γ Ξ f γ at hle'
        rw [one_mul] at hle'
        nth_rw 1 [← abs_of_nonneg hge] at hle'
        exact hle'
  have hV : minimaxValue Γ Ξ f = 0 := by
    refine le_antisymm ?_ ?_
    · calc minimaxValue Γ Ξ f
          ≤ innerSupVal Γ Ξ f γ₀ := minimaxValue_le hΞ_ne f γ₀
        _ = |(0 : ℝ)| + (0 : ℝ) ^ 2 := hM γ₀
        _ = 0 := by norm_num
    · refine le_ciInf fun γ ↦ ?_
      rw [hM γ]
      positivity
  have hO : outerMinSet Γ Ξ f = {0} := by
    ext γ
    simp only [mem_outerMinSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hγ, heq⟩
      rw [hM ⟨γ, hγ⟩, hV] at heq
      have h0 : |γ| ≤ 0 := by nlinarith [sq_nonneg γ]
      exact abs_nonpos_iff.mp h0
    · rintro rfl
      refine ⟨by simp [Γ], ?_⟩
      change innerSupVal Γ Ξ f γ₀ = minimaxValue Γ Ξ f
      rw [hM γ₀, hV]
      norm_num
  have hO_int : outerMinSet Γ Ξ f ⊆ interior Γ := by
    rw [hO, interior_Icc_real]
    simp [Set.singleton_subset_iff]
  have hdiff : IsContGammaDiffAt Γ Ξ f (Set.Ioo (-1 : ℝ) 1) gradf := by
    refine ⟨isOpen_Ioo, ?_, ?_, ?_, ?_⟩
    · rw [hO]; simp [Set.singleton_subset_iff]
    · rw [interior_Icc_real]
    · dsimp [gradf]
      continuity
    · intro γ ξ
      have hderiv : HasDerivAt (fun x : ℝ ↦ ξ.1 * x + x ^ 2) (gradf γ.1 ξ.1) γ.1 := by
        have h1 : HasDerivAt (fun x : ℝ ↦ ξ.1 * x) (ξ.1 * 1) γ.1 :=
          (hasDerivAt_id γ.1).const_mul ξ.1
        have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) ((2 : ℕ) * γ.1 ^ (2 - 1)) γ.1 :=
          hasDerivAt_pow 2 γ.1
        convert h1.add h2 using 1
        dsimp [gradf]
        ring
      have hev : Function.extend (Subtype.val : ↥Γ → ℝ) (fun x : ↥Γ ↦ f (x, ξ))
          (fun _ ↦ (0 : ℝ)) =ᶠ[𝓝 γ.1] fun x : ℝ ↦ ξ.1 * x + x ^ 2 := by
        filter_upwards [isOpen_Ioo.mem_nhds γ.2] with x hx
        have hxΓ : x ∈ Γ := Set.Ioo_subset_Icc_self hx
        exact Subtype.val_injective.extend_apply (fun y : ↥Γ ↦ f (y, ξ)) (fun _ ↦ 0) ⟨x, hxΓ⟩
      exact hasGradientAt_real_of_hasDerivAt (hderiv.congr_of_eventuallyEq hev)
  have hact : activeMaxSet Γ Ξ f γ₀ = Ξ := by
    ext ξ
    simp only [mem_activeMaxSet_iff]
    constructor
    · rintro ⟨hξ, _⟩; exact hξ
    · intro hξ
      refine ⟨hξ, ?_⟩
      rw [hM γ₀]
      change ξ * 0 + (0 : ℝ) ^ 2 = |(0 : ℝ)| + (0 : ℝ) ^ 2
      norm_num
  have hμ₀_mem : μ₀ ∈ activeDiscreteMultipliers Γ Ξ f gradf γ₀ := by
    rw [activeDiscreteMultipliers_def, mem_discreteLagrangeMultipliers_iff, hact]
    have hneg_ne : (-1 : ℝ) ≠ 1 := by norm_num
    refine ⟨fun ζ ↦ ?_, fun ζ hζ ↦ ?_, ?_, ?_⟩
    · dsimp [μ₀]
      simp only [Finsupp.single_apply]
      split_ifs <;> norm_num
    · rw [Finset.mem_coe, Finsupp.mem_support_iff] at hζ
      by_contra hnot
      have h1 : ζ ≠ -1 := fun heq ↦ hnot (by simp [Ξ, heq])
      have h2 : ζ ≠ 1 := fun heq ↦ hnot (by simp [Ξ, heq])
      apply hζ
      simp [μ₀, Ne.symm h1, Ne.symm h2]
    · have hsub : μ₀.support ⊆ ({-1, 1} : Finset ℝ) := by
        intro ζ hζ
        rw [Finsupp.mem_support_iff] at hζ
        by_contra hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        apply hζ
        simp [μ₀, Ne.symm hnot.1, Ne.symm hnot.2]
      rw [Finset.sum_subset hsub (fun ζ _ hnot ↦ Finsupp.notMem_support_iff.mp hnot)]
      rw [Finset.sum_pair hneg_ne]
      simp [μ₀, hneg_ne]
      norm_num
    · have hsub : μ₀.support ⊆ ({-1, 1} : Finset ℝ) := by
        intro ζ hζ
        rw [Finsupp.mem_support_iff] at hζ
        by_contra hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        apply hζ
        simp [μ₀, Ne.symm hnot.1, Ne.symm hnot.2]
      rw [Finset.sum_subset hsub (fun ζ _ hnot ↦ by
        simp [Finsupp.notMem_support_iff.mp hnot])]
      rw [Finset.sum_pair hneg_ne]
      simp [μ₀, gradf, hneg_ne]
      norm_num
  have huniq : activeDiscreteMultipliers Γ Ξ f gradf γ₀ = {μ₀} := by
    ext μ
    rw [Set.mem_singleton_iff]
    constructor
    · intro hμ
      rw [activeDiscreteMultipliers_def, mem_discreteLagrangeMultipliers_iff, hact] at hμ
      rcases hμ with ⟨_, hsupp, hsum, hgrad⟩
      have hneg_ne : (-1 : ℝ) ≠ 1 := by norm_num
      have hsub : μ.support ⊆ ({-1, 1} : Finset ℝ) := by
        intro ζ hζ
        have hζΞ : ζ ∈ Ξ := hsupp hζ
        simpa [Ξ] using hζΞ
      have hsum1 : μ (-1) + μ 1 = 1 := by
        rw [← Finset.sum_pair hneg_ne,
          ← Finset.sum_subset hsub (fun ζ _ hnot ↦ Finsupp.notMem_support_iff.mp hnot)]
        exact hsum
      have hgrad1 : μ (-1) * (-1) + μ 1 * 1 = 0 := by
        have hg := hgrad
        have hγ0_val : γ₀.1 = 0 := rfl
        rw [Finset.sum_subset hsub (fun ζ _ hnot ↦ by simp [Finsupp.notMem_support_iff.mp hnot]),
          Finset.sum_pair hneg_ne] at hg
        simp only [gradf, hγ0_val, smul_eq_mul, mul_zero, add_zero] at hg
        exact hg
      have hm1 : μ (-1) = 1 / 2 := by linarith
      have hp1 : μ 1 = 1 / 2 := by linarith
      ext ζ
      by_cases h1 : ζ = -1
      · subst h1; simp [μ₀, hm1, hneg_ne.symm]
      · by_cases h2 : ζ = 1
        · subst h2; simp [μ₀, hp1, hneg_ne]
        · have hnot : ζ ∉ μ.support := fun hm ↦ by
            have := hsub hm
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> contradiction
          rw [Finsupp.notMem_support_iff.mp hnot]
          simp [μ₀, Ne.symm h1, Ne.symm h2]
    · rintro rfl; exact hμ₀_mem
  have hhad : ∀ η : C(↥Γ × ↥Ξ, ℝ), Tendsto (fun p : ℝ × C(↥Γ × ↥Ξ, ℝ) ↦
      (minimaxValue Γ Ξ (f + p.1 • p.2) - minimaxValue Γ Ξ f) / p.1)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 η)
      (𝓝 ((1 / 2) * η (γ₀, ⟨-1, by simp [Ξ]⟩) + (1 / 2) * η (γ₀, ⟨1, by simp [Ξ]⟩))) := by
    intro η
    let k : ↥Γ → ℕ := fun _ ↦ 2
    let lam : ∀ _ : ↥Γ, Fin 2 → ℝ := fun _ _ ↦ 1 / 2
    let ξfn : ∀ _ : ↥Γ, Fin 2 → ℝ := fun _ ↦ ![(-1 : ℝ), 1]
    have hmain := hasHadamardDeriv_minimaxValue_of_unique hΓ_ne hΞ_ne hdiff k lam ξfn
      (fun γStar hγStar ↦ by
        have hγ_eq : γStar = γ₀ := by
          rw [hO, Set.mem_singleton_iff] at hγStar
          exact Subtype.ext hγStar
        subst hγ_eq
        refine ⟨by norm_num [k], by dsimp [k]; rw [Module.finrank_self],
          fun _ ↦ by norm_num [lam], ?_, ?_, ?_, ?_⟩
        · norm_num [lam, Fin.sum_univ_two]
        · intro i; fin_cases i <;> simp [hact, ξfn, Ξ]
        · rw [Fin.sum_univ_two]
          dsimp [lam, ξfn, gradf]
          norm_num
        · rw [huniq, Fin.sum_univ_two]
          rfl) η
    have hderiv_eq : sInf {r : ℝ | ∃ γStar : ↥Γ, γStar.1 ∈ outerMinSet Γ Ξ f ∧
        r = ∑ i : Fin (k γStar), lam γStar i *
          Function.extend (Subtype.val : ↥Ξ → ℝ) (fun ζ : ↥Ξ ↦ η (γStar, ζ)) (fun _ ↦ 0)
            (ξfn γStar i)} =
        (1 / 2) * η (γ₀, ⟨-1, by simp [Ξ]⟩) + (1 / 2) * η (γ₀, ⟨1, by simp [Ξ]⟩) := by
      have hset : {r : ℝ | ∃ γStar : ↥Γ, γStar.1 ∈ outerMinSet Γ Ξ f ∧
          r = ∑ i : Fin (k γStar), lam γStar i *
            Function.extend (Subtype.val : ↥Ξ → ℝ) (fun ζ : ↥Ξ ↦ η (γStar, ζ)) (fun _ ↦ 0)
              (ξfn γStar i)} =
          {(1 / 2) * η (γ₀, ⟨-1, by simp [Ξ]⟩) + (1 / 2) * η (γ₀, ⟨1, by simp [Ξ]⟩)} := by
        ext r
        rw [Set.mem_singleton_iff]
        constructor
        · rintro ⟨γStar, hγStar, rfl⟩
          have hγ_eq : γStar = γ₀ := by
            rw [hO, Set.mem_singleton_iff] at hγStar
            exact Subtype.ext hγStar
          subst hγ_eq
          dsimp [k]
          rw [Fin.sum_univ_two]
          dsimp [lam, ξfn]
          rw [Subtype.val_injective.extend_apply (fun ζ : ↥Ξ ↦ η (γ₀, ζ)) (fun _ ↦ 0)
              ⟨-1, by simp [Ξ]⟩,
            Subtype.val_injective.extend_apply (fun ζ : ↥Ξ ↦ η (γ₀, ζ)) (fun _ ↦ 0)
              ⟨1, by simp [Ξ]⟩]
        · rintro rfl
          refine ⟨γ₀, by rw [hO]; rfl, ?_⟩
          dsimp [k]
          rw [Fin.sum_univ_two]
          dsimp [lam, ξfn]
          rw [Subtype.val_injective.extend_apply (fun ζ : ↥Ξ ↦ η (γ₀, ζ)) (fun _ ↦ 0)
              ⟨-1, by simp [Ξ]⟩,
            Subtype.val_injective.extend_apply (fun ζ : ↥Ξ ↦ η (γ₀, ζ)) (fun _ ↦ 0)
              ⟨1, by simp [Ξ]⟩]
      rw [hset, csInf_singleton]
    rcases hmain with ⟨hmain_t, _, _⟩
    dsimp only at hmain_t
    rw [hderiv_eq] at hmain_t
    exact hmain_t
  have hquad : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), minimaxValue Γ Ξ (f + t • η₀) = t ^ 2 := by
    intro t ht
    have ht_Γ : -t ∈ Γ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hM_pt : ∀ γ : ↥Γ, innerSupVal Γ Ξ (f + t • η₀) γ = |γ.1 + t| + γ.1 ^ 2 := by
      intro γ
      refine le_antisymm ?_ ?_
      · refine ciSup_le fun ξ ↦ ?_
        change ξ.1 * γ.1 + γ.1 ^ 2 + t * ξ.1 ≤ |γ.1 + t| + γ.1 ^ 2
        rcases ξ.2 with h1 | h1
        · rw [h1]; linarith [neg_le_abs (γ.1 + t)]
        · rw [Set.mem_singleton_iff] at h1; rw [h1]; linarith [le_abs_self (γ.1 + t)]
      · have : Nonempty ↥Ξ := hΞ_ne.to_subtype
        rcases le_total (γ.1 + t) 0 with hle | hge
        · have hle' := le_ciSup (f := fun ξ : ↥Ξ ↦ (f + t • η₀) (γ, ξ))
            ((Set.Finite.bddAbove (Set.finite_range _))) ⟨-1, by simp [Ξ]⟩
          change (-1 : ℝ) * γ.1 + γ.1 ^ 2 + t * (-1) ≤ innerSupVal Γ Ξ (f + t • η₀) γ at hle'
          have : |γ.1 + t| = -(γ.1 + t) := abs_of_nonpos hle
          linarith
        · have hle' := le_ciSup (f := fun ξ : ↥Ξ ↦ (f + t • η₀) (γ, ξ))
            ((Set.Finite.bddAbove (Set.finite_range _))) ⟨1, by simp [Ξ]⟩
          change (1 : ℝ) * γ.1 + γ.1 ^ 2 + t * 1 ≤ innerSupVal Γ Ξ (f + t • η₀) γ at hle'
          have : |γ.1 + t| = γ.1 + t := abs_of_nonneg hge
          linarith
    refine le_antisymm ?_ ?_
    · calc minimaxValue Γ Ξ (f + t • η₀)
          ≤ innerSupVal Γ Ξ (f + t • η₀) ⟨-t, ht_Γ⟩ := minimaxValue_le hΞ_ne _ _
        _ = |-t + t| + (-t) ^ 2 := hM_pt ⟨-t, ht_Γ⟩
        _ = t ^ 2 := by simp
    · refine le_ciInf fun γ ↦ ?_
      rw [hM_pt γ]
      rcases le_total (γ.1 + t) 0 with hle | hge
      · have : |γ.1 + t| = -(γ.1 + t) := abs_of_nonpos hle
        have hfac : γ.1 ^ 2 - γ.1 - t - t ^ 2 = (γ.1 + t) * (γ.1 - t - 1) := by ring
        have hneg2 : γ.1 - t - 1 ≤ 0 := by linarith [γ.2.2, ht.1]
        nlinarith [mul_nonneg_of_nonpos_of_nonpos hle hneg2]
      · have : |γ.1 + t| = γ.1 + t := abs_of_nonneg hge
        have hfac : γ.1 ^ 2 + γ.1 + t - t ^ 2 = (γ.1 + t) * (γ.1 - t + 1) := by ring
        have hpos2 : 0 ≤ γ.1 - t + 1 := by linarith [γ.2.1, ht.2]
        nlinarith [mul_nonneg hge hpos2]
  have hdini : Tendsto (fun t : ℝ ↦ (minimaxValue Γ Ξ (f + t • η₀) - minimaxValue Γ Ξ f) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (tendsto_hadamard_minimaxValue_iff_dini hΓ_ne hΞ_ne f η₀ 0).mp (by
      have := hhad η₀
      simpa [η₀] using this)
  exact ⟨hM, hV, hO, hO_int, hdiff, hact, huniq, hhad, hquad, hdini⟩

/-- **Example (Sharpness — Non-Unique Lagrange Multiplier Measures)**:
on `Γ = [-1, 1]` and `Ξ = {1, 2}` with `f(γ, ξ) = ξ γ^2` and `η(γ, 1) = 1`, `η(γ, 2) = -1`,
the multiplier set `Λ_{≤ 2}(0)` contains an entire segment of probability measures, the two-sided
bounds strictly separate (`-1 < 1`), and `V'_f(η) = 1`. -/
theorem sharpness_nonunique_multipliers :
    let Γ : Set ℝ := Set.Icc (-1 : ℝ) 1
    let Ξ : Set ℝ := ({1, 2} : Set ℝ)
    let f : C(↥Γ × ↥Ξ, ℝ) := ⟨fun p ↦ p.2.1 * p.1.1 ^ 2, by continuity⟩
    let η : C(↥Γ × ↥Ξ, ℝ) := ⟨fun p ↦ 3 - 2 * p.2.1, by continuity⟩
    let gradf : ℝ → ℝ → ℝ := fun γ ξ ↦ 2 * ξ * γ
    let γ₀ : ↥Γ := ⟨0, by simp [Γ]⟩
    IsContGammaDiffAt Γ Ξ f (Set.Ioo (-1 : ℝ) 1) gradf ∧
    outerMinSet Γ Ξ f = {0} ∧
    activeMaxSet Γ Ξ f γ₀ = Ξ ∧
    (∀ lam ∈ Set.Icc (0 : ℝ) 1,
      lam • Finsupp.single (1 : ℝ) 1 + (1 - lam) • Finsupp.single (2 : ℝ) 1 ∈
        activeBoundedMultipliers Γ Ξ f gradf γ₀) ∧
    Finsupp.single (1 : ℝ) (1 : ℝ) ≠ Finsupp.single (2 : ℝ) 1 ∧
    sInf {r : ℝ | ∃ (γStar : ↥Γ), γStar.1 ∈ outerMinSet Γ Ξ f ∧
      ∃ μ ∈ activeBoundedMultipliers Γ Ξ f gradf γStar,
        r = ∑ ξ ∈ μ.support, μ ξ *
          Function.extend (Subtype.val : ↥Ξ → ℝ) (fun ζ : ↥Ξ ↦ η (γStar, ζ)) (fun _ ↦ 0) ξ} = -1 ∧
    sInf {r : ℝ | ∃ (γStar : ↥Γ), γStar.1 ∈ outerMinSet Γ Ξ f ∧
      r = sSup ((fun μ : ℝ →₀ ℝ ↦ ∑ ξ ∈ μ.support, μ ξ *
        Function.extend (Subtype.val : ↥Ξ → ℝ) (fun ζ : ↥Ξ ↦ η (γStar, ζ)) (fun _ ↦ 0) ξ) ''
        activeBoundedMultipliers Γ Ξ f gradf γStar)} = 1 ∧
    (∀ t : ℝ, 0 < t → minimaxValue Γ Ξ (f + t • η) = t) ∧
    Tendsto (fun p : ℝ × C(↥Γ × ↥Ξ, ℝ) ↦
        (minimaxValue Γ Ξ (f + p.1 • p.2) - minimaxValue Γ Ξ f) / p.1)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 η) (𝓝 1) := by
  intro Γ Ξ f η gradf γ₀
  have hΓ_ne : Γ.Nonempty := ⟨0, by simp [Γ]⟩
  have hΞ_ne : Ξ.Nonempty := ⟨1, by simp [Ξ]⟩
  have : Nonempty ↥Γ := hΓ_ne.to_subtype
  have : CompactSpace ↥Ξ :=
    isCompact_iff_compactSpace.mp (isCompact_singleton.insert 1)
  have hM : ∀ γ : ↥Γ, innerSupVal Γ Ξ f γ = 2 * γ.1 ^ 2 := by
    intro γ
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun ξ ↦ ?_
      change ξ.1 * γ.1 ^ 2 ≤ 2 * γ.1 ^ 2
      rcases ξ.2 with h1 | h1
      · rw [h1, one_mul]; linarith [sq_nonneg γ.1]
      · rw [Set.mem_singleton_iff] at h1; rw [h1]
    · have : Nonempty ↥Ξ := hΞ_ne.to_subtype
      have hle := le_ciSup (f := fun ξ : ↥Ξ ↦ f (γ, ξ))
        ((Set.Finite.bddAbove (Set.finite_range _))) ⟨2, by simp [Ξ]⟩
      change (2 : ℝ) * γ.1 ^ 2 ≤ innerSupVal Γ Ξ f γ at hle
      exact hle
  have hV : minimaxValue Γ Ξ f = 0 := by
    refine le_antisymm ?_ ?_
    · calc minimaxValue Γ Ξ f ≤ innerSupVal Γ Ξ f γ₀ := minimaxValue_le hΞ_ne f γ₀
        _ = 2 * (0 : ℝ) ^ 2 := hM γ₀
        _ = 0 := by norm_num
    · refine le_ciInf fun γ ↦ ?_
      rw [hM γ]; positivity
  have hO : outerMinSet Γ Ξ f = {0} := by
    ext γ
    simp only [mem_outerMinSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hγ, heq⟩
      rw [hM ⟨γ, hγ⟩, hV] at heq
      nlinarith [sq_nonneg γ]
    · rintro rfl
      refine ⟨by simp [Γ], ?_⟩
      change innerSupVal Γ Ξ f γ₀ = minimaxValue Γ Ξ f
      rw [hM γ₀, hV]; norm_num
  have hdiff : IsContGammaDiffAt Γ Ξ f (Set.Ioo (-1 : ℝ) 1) gradf := by
    refine ⟨isOpen_Ioo, ?_, ?_, ?_, ?_⟩
    · rw [hO]; simp [Set.singleton_subset_iff]
    · rw [interior_Icc_real]
    · dsimp [gradf]; continuity
    · intro γ ξ
      have hderiv : HasDerivAt (fun x : ℝ ↦ ξ.1 * x ^ 2) (gradf γ.1 ξ.1) γ.1 := by
        have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) ((2 : ℕ) * γ.1 ^ (2 - 1)) γ.1 :=
          hasDerivAt_pow 2 γ.1
        convert h2.const_mul ξ.1 using 1
        dsimp [gradf]; ring
      have hev : Function.extend (Subtype.val : ↥Γ → ℝ) (fun x : ↥Γ ↦ f (x, ξ))
          (fun _ ↦ (0 : ℝ)) =ᶠ[𝓝 γ.1] fun x : ℝ ↦ ξ.1 * x ^ 2 := by
        filter_upwards [isOpen_Ioo.mem_nhds γ.2] with x hx
        exact Subtype.val_injective.extend_apply (fun y : ↥Γ ↦ f (y, ξ)) (fun _ ↦ 0)
          ⟨x, Set.Ioo_subset_Icc_self hx⟩
      exact hasGradientAt_real_of_hasDerivAt (hderiv.congr_of_eventuallyEq hev)
  have hact : activeMaxSet Γ Ξ f γ₀ = Ξ := by
    ext ξ
    simp only [mem_activeMaxSet_iff]
    constructor
    · rintro ⟨hξ, _⟩; exact hξ
    · intro hξ
      refine ⟨hξ, ?_⟩
      rw [hM γ₀]; change ξ * (0 : ℝ) ^ 2 = 2 * (0 : ℝ) ^ 2; norm_num
  have hseg : ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      lam • Finsupp.single (1 : ℝ) 1 + (1 - lam) • Finsupp.single (2 : ℝ) 1 ∈
        activeBoundedMultipliers Γ Ξ f gradf γ₀ := by
    intro lam hlam
    have hγ0_val : γ₀.1 = 0 := rfl
    rw [activeBoundedMultipliers_def, mem_boundedLagrangeMultipliers_iff_exists_sum]
    refine ⟨2, by norm_num, by simp, ![lam, 1 - lam], ![1, 2],
      fun i ↦ by
        fin_cases i
        · exact hlam.1
        · exact sub_nonneg.mpr hlam.2,
      by simp [Fin.sum_univ_two],
      fun i ↦ by fin_cases i <;> simp [hact, Ξ],
      by simp [gradf, hγ0_val], ?_⟩
    rw [Fin.sum_univ_two]
    ext ζ
    simp [Finsupp.smul_single, smul_eq_mul]
  have hne_single : Finsupp.single (1 : ℝ) (1 : ℝ) ≠ Finsupp.single (2 : ℝ) 1 := by
    intro heq
    have := congr_arg (fun μ : ℝ →₀ ℝ ↦ μ 1) heq
    simp at this
  have hμ1 : Finsupp.single (1 : ℝ) 1 ∈ activeBoundedMultipliers Γ Ξ f gradf γ₀ := by
    have := hseg 1 ⟨zero_le_one, le_rfl⟩
    simpa using this
  have hμ2 : Finsupp.single (2 : ℝ) 1 ∈ activeBoundedMultipliers Γ Ξ f gradf γ₀ := by
    have := hseg 0 ⟨le_rfl, zero_le_one⟩
    simpa using this
  have hη_ge : ∀ (μ : ℝ →₀ ℝ), μ ∈ activeBoundedMultipliers Γ Ξ f gradf γ₀ →
      -1 ≤ ∑ ξ ∈ μ.support, μ ξ *
        Function.extend (Subtype.val : ↥Ξ → ℝ) (fun ζ : ↥Ξ ↦ η (γ₀, ζ)) (fun _ ↦ 0) ξ := by
    intro μ hμ
    calc (-1 : ℝ) = ∑ ξ ∈ μ.support, μ ξ * (-1) := by rw [← Finset.sum_mul, hμ.1.2.2.1, one_mul]
      _ ≤ ∑ ξ ∈ μ.support, μ ξ * Function.extend (Subtype.val : ↥Ξ → ℝ)
            (fun ζ : ↥Ξ ↦ η (γ₀, ζ)) (fun _ ↦ 0) ξ := by
          refine Finset.sum_le_sum fun ξ hξ ↦ mul_le_mul_of_nonneg_left ?_ (hμ.1.1 ξ)
          have hξΞ : ξ ∈ Ξ := activeMaxSet_subset Γ Ξ f γ₀ (hμ.1.2.1 hξ)
          rw [Subtype.val_injective.extend_apply (fun ζ : ↥Ξ ↦ η (γ₀, ζ)) (fun _ ↦ 0) ⟨ξ, hξΞ⟩]
          have hη_eq : η (γ₀, ⟨ξ, hξΞ⟩) = 3 - 2 * ξ := rfl
          rcases hξΞ with h1 | h2
          · rw [hη_eq, h1]; norm_num
          · rw [Set.mem_singleton_iff] at h2; rw [hη_eq, h2]; norm_num
  have hη_le : ∀ (ν : ℝ →₀ ℝ), ν ∈ activeBoundedMultipliers Γ Ξ f gradf γ₀ →
      ∑ ξ ∈ ν.support, ν ξ *
        Function.extend (Subtype.val : ↥Ξ → ℝ) (fun ζ : ↥Ξ ↦ η (γ₀, ζ)) (fun _ ↦ 0) ξ ≤ 1 := by
    intro ν hν
    calc ∑ ξ ∈ ν.support, ν ξ * Function.extend (Subtype.val : ↥Ξ → ℝ)
            (fun ζ : ↥Ξ ↦ η (γ₀, ζ)) (fun _ ↦ 0) ξ
        ≤ ∑ ξ ∈ ν.support, ν ξ * 1 := by
          refine Finset.sum_le_sum fun ξ hξ ↦ mul_le_mul_of_nonneg_left ?_ (hν.1.1 ξ)
          have hξΞ : ξ ∈ Ξ := activeMaxSet_subset Γ Ξ f γ₀ (hν.1.2.1 hξ)
          rw [Subtype.val_injective.extend_apply (fun ζ : ↥Ξ ↦ η (γ₀, ζ)) (fun _ ↦ 0) ⟨ξ, hξΞ⟩]
          have hη_eq : η (γ₀, ⟨ξ, hξΞ⟩) = 3 - 2 * ξ := rfl
          rcases hξΞ with h1 | h2
          · rw [hη_eq, h1]; norm_num
          · rw [Set.mem_singleton_iff] at h2; rw [hη_eq, h2]; norm_num
      _ = 1 := by rw [← Finset.sum_mul, hν.1.2.2.1, one_mul]
  have hlow_eq : sInf {r : ℝ | ∃ (γStar : ↥Γ), γStar.1 ∈ outerMinSet Γ Ξ f ∧
      ∃ μ ∈ activeBoundedMultipliers Γ Ξ f gradf γStar,
        r = ∑ ξ ∈ μ.support, μ ξ * Function.extend (Subtype.val : ↥Ξ → ℝ)
          (fun ζ : ↥Ξ ↦ η (γStar, ζ)) (fun _ ↦ 0) ξ} = -1 := by
    have hmem2 : ∑ ξ ∈ (Finsupp.single (2 : ℝ) (1 : ℝ)).support,
        (Finsupp.single (2 : ℝ) (1 : ℝ)) ξ *
          Function.extend (Subtype.val : ↥Ξ → ℝ) (fun ζ : ↥Ξ ↦ η (γ₀, ζ)) (fun _ ↦ 0) ξ = -1 := by
      have hext2 := Subtype.val_injective.extend_apply
        (fun ζ : ↥Ξ ↦ η (γ₀, ζ)) (fun _ ↦ 0) ⟨2, by simp [Ξ]⟩
      rw [Finset.sum_eq_single (2 : ℝ)]
      · rw [hext2]; norm_num [η]
      · intro b _ hne; simp [Finsupp.single_eq_of_ne hne]
      · intro hnot; simp at hnot
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨-1, ?_⟩ ⟨γ₀, by rw [hO]; rfl, Finsupp.single 2 1, hμ2, hmem2.symm⟩
      rintro _ ⟨γStar, hγStar, μ, hμ, rfl⟩
      have hγ_eq : γStar = γ₀ := Subtype.ext (by rwa [hO, Set.mem_singleton_iff] at hγStar)
      subst hγ_eq
      exact hη_ge μ hμ
    · refine le_csInf ⟨-1, γ₀, by rw [hO]; rfl, Finsupp.single 2 1, hμ2, hmem2.symm⟩ ?_
      rintro _ ⟨γStar, hγStar, μ, hμ, rfl⟩
      have hγ_eq : γStar = γ₀ := Subtype.ext (by rwa [hO, Set.mem_singleton_iff] at hγStar)
      subst hγ_eq
      exact hη_ge μ hμ
  have hup_eq : sInf {r : ℝ | ∃ (γStar : ↥Γ), γStar.1 ∈ outerMinSet Γ Ξ f ∧
      r = sSup ((fun μ : ℝ →₀ ℝ ↦ ∑ ξ ∈ μ.support, μ ξ *
        Function.extend (Subtype.val : ↥Ξ → ℝ) (fun ζ : ↥Ξ ↦ η (γStar, ζ)) (fun _ ↦ 0) ξ) ''
        activeBoundedMultipliers Γ Ξ f gradf γStar)} = 1 := by
    have hmem1 : ∑ ξ ∈ (Finsupp.single (1 : ℝ) (1 : ℝ)).support,
        (Finsupp.single (1 : ℝ) (1 : ℝ)) ξ *
          Function.extend (Subtype.val : ↥Ξ → ℝ) (fun ζ : ↥Ξ ↦ η (γ₀, ζ)) (fun _ ↦ 0) ξ = 1 := by
      have hext1 :=
        Subtype.val_injective.extend_apply (fun ζ : ↥Ξ ↦ η (γ₀, ζ)) (fun _ ↦ 0) ⟨1, by simp [Ξ]⟩
      rw [Finset.sum_eq_single (1 : ℝ)]
      · rw [hext1]; norm_num [η]
      · intro b _ hne; simp [Finsupp.single_eq_of_ne hne]
      · intro hnot; simp at hnot
    have hsup_γ₀ : sSup ((fun μ : ℝ →₀ ℝ ↦ ∑ ξ ∈ μ.support, μ ξ *
        Function.extend (Subtype.val : ↥Ξ → ℝ) (fun ζ : ↥Ξ ↦ η (γ₀, ζ)) (fun _ ↦ 0) ξ) ''
        activeBoundedMultipliers Γ Ξ f gradf γ₀) = 1 := by
      refine le_antisymm ?_ ?_
      · refine csSup_le ⟨_, Finsupp.single 1 1, hμ1, rfl⟩ ?_
        rintro _ ⟨ν, hν, rfl⟩
        exact hη_le ν hν
      · refine le_csSup ?_ ⟨Finsupp.single 1 1, hμ1, hmem1⟩
        refine ⟨1, ?_⟩
        rintro _ ⟨ν, hν, rfl⟩
        exact hη_le ν hν
    have hset : {r : ℝ | ∃ (γStar : ↥Γ), γStar.1 ∈ outerMinSet Γ Ξ f ∧
        r = sSup ((fun μ : ℝ →₀ ℝ ↦ ∑ ξ ∈ μ.support, μ ξ *
          Function.extend (Subtype.val : ↥Ξ → ℝ) (fun ζ : ↥Ξ ↦ η (γStar, ζ)) (fun _ ↦ 0) ξ) ''
          activeBoundedMultipliers Γ Ξ f gradf γStar)} = {1} := by
      ext r
      rw [Set.mem_singleton_iff]
      constructor
      · rintro ⟨γStar, hγStar, rfl⟩
        have hγ_eq : γStar = γ₀ := Subtype.ext (by rwa [hO, Set.mem_singleton_iff] at hγStar)
        subst hγ_eq
        exact hsup_γ₀
      · rintro rfl
        exact ⟨γ₀, by rw [hO]; rfl, hsup_γ₀.symm⟩
    rw [hset, csInf_singleton]
  have hVt : ∀ t : ℝ, 0 < t → minimaxValue Γ Ξ (f + t • η) = t := by
    intro t ht
    refine le_antisymm ?_ ?_
    · calc minimaxValue Γ Ξ (f + t • η)
          ≤ innerSupVal Γ Ξ (f + t • η) γ₀ := minimaxValue_le hΞ_ne _ _
        _ ≤ t := by
            refine ciSup_le fun ξ ↦ ?_
            change ξ.1 * (0 : ℝ) ^ 2 + t * (3 - 2 * ξ.1) ≤ t
            rcases ξ.2 with h1 | h2
            · rw [h1]; linarith
            · rw [Set.mem_singleton_iff] at h2; rw [h2]; linarith
    · refine le_ciInf fun γ ↦ ?_
      have : Nonempty ↥Ξ := hΞ_ne.to_subtype
      have hle := le_ciSup (f := fun ξ : ↥Ξ ↦ (f + t • η) (γ, ξ))
        ((Set.Finite.bddAbove (Set.finite_range _))) ⟨1, by simp [Ξ]⟩
      change (1 : ℝ) * γ.1 ^ 2 + t * (3 - 2 * 1) ≤ innerSupVal Γ Ξ (f + t • η) γ at hle
      linarith [sq_nonneg γ.1]
  have hhad : Tendsto (fun p : ℝ × C(↥Γ × ↥Ξ, ℝ) ↦
      (minimaxValue Γ Ξ (f + p.1 • p.2) - minimaxValue Γ Ξ f) / p.1)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 η) (𝓝 1) := by
    rw [tendsto_hadamard_minimaxValue_iff_dini hΓ_ne hΞ_ne f η 1]
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [hVt t ht, hV, sub_zero, div_self ht.ne']
  exact ⟨hdiff, hO, hact, hseg, hne_single, hlow_eq, hup_eq, hVt, hhad⟩

/-- **Example (Sharpness — Hadamard Differentiable but Not Fréchet Differentiable)**:
on `Γ = [-1, 1]` and `Ξ = {0}` with `f(γ, 0) = γ^2`, `V` is Hadamard directionally differentiable
at `f` with continuous linear directional derivative `V'_f(η) = η(0, 0)`, yet `V` is not Fréchet
differentiable at `f` on `C(↥Γ × ↥Ξ, ℝ)`. -/
theorem hadamard_not_frechet_example :
    let Γ : Set ℝ := Set.Icc (-1 : ℝ) 1
    let Ξ : Set ℝ := ({0} : Set ℝ)
    let f : C(↥Γ × ↥Ξ, ℝ) := ⟨fun p ↦ p.1.1 ^ 2, by continuity⟩
    let γ₀ : ↥Γ := ⟨0, by simp [Γ]⟩
    let ξ₀ : ↥Ξ := ⟨0, by simp [Ξ]⟩
    (∀ η : C(↥Γ × ↥Ξ, ℝ), Tendsto (fun p : ℝ × C(↥Γ × ↥Ξ, ℝ) ↦
        (minimaxValue Γ Ξ (f + p.1 • p.2) - minimaxValue Γ Ξ f) / p.1)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 η) (𝓝 (η (γ₀, ξ₀)))) ∧
    ∀ L : C(↥Γ × ↥Ξ, ℝ) →L[ℝ] ℝ, ¬ HasFDerivAt (minimaxValue Γ Ξ) L f := by
  intro Γ Ξ f γ₀ ξ₀
  have hΓ_ne : Γ.Nonempty := ⟨0, by simp [Γ]⟩
  have hΞ_ne : Ξ.Nonempty := ⟨0, by simp [Ξ]⟩
  have : Nonempty ↥Γ := hΓ_ne.to_subtype
  have : CompactSpace ↥Ξ := isCompact_iff_compactSpace.mp isCompact_singleton
  have hM_eq : ∀ (φ : C(↥Γ × ↥Ξ, ℝ)) (γ : ↥Γ), innerSupVal Γ Ξ φ γ = φ (γ, ξ₀) := by
    intro φ γ
    rw [innerSupVal_def]
    exact @ciSup_unique ℝ ↥Ξ _
      ⟨⟨ξ₀⟩, fun ξ ↦ Subtype.ext (by have h := ξ.2; rw [Set.mem_singleton_iff] at h; exact h)⟩
      (fun ξ ↦ φ (γ, ξ))
  have hV : minimaxValue Γ Ξ f = 0 := by
    refine le_antisymm ?_ ?_
    · calc minimaxValue Γ Ξ f ≤ innerSupVal Γ Ξ f γ₀ := minimaxValue_le hΞ_ne f γ₀
        _ = (0 : ℝ) ^ 2 := by rw [hM_eq]; rfl
        _ = 0 := by norm_num
    · refine le_ciInf fun γ ↦ ?_
      rw [hM_eq]; change (0 : ℝ) ≤ γ.1 ^ 2; exact sq_nonneg _
  have hO : outerMinSet Γ Ξ f = {0} := by
    ext γ
    simp only [mem_outerMinSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hγ, heq⟩
      rw [hM_eq f ⟨γ, hγ⟩, hV] at heq
      exact sq_eq_zero_iff.mp heq
    · rintro rfl
      refine ⟨by simp [Γ], ?_⟩
      change innerSupVal Γ Ξ f γ₀ = minimaxValue Γ Ξ f
      rw [hM_eq, hV]
      change (0 : ℝ) ^ 2 = 0
      norm_num
  let gradf : ℝ → ℝ → ℝ := fun γ _ ↦ 2 * γ
  have hdiff : IsContGammaDiffAt Γ Ξ f (Set.Ioo (-1 : ℝ) 1) gradf := by
    refine ⟨isOpen_Ioo, ?_, ?_, ?_, ?_⟩
    · rw [hO]; simp [Set.singleton_subset_iff]
    · rw [interior_Icc_real]
    · dsimp [gradf]; continuity
    · intro γ ξ
      have hderiv : HasDerivAt (fun x : ℝ ↦ x ^ 2) (gradf γ.1 ξ.1) γ.1 := by
        convert hasDerivAt_pow 2 γ.1 using 1
        dsimp [gradf]; ring
      have hev : Function.extend (Subtype.val : ↥Γ → ℝ) (fun x : ↥Γ ↦ f (x, ξ))
          (fun _ ↦ (0 : ℝ)) =ᶠ[𝓝 γ.1] fun x : ℝ ↦ x ^ 2 := by
        filter_upwards [isOpen_Ioo.mem_nhds γ.2] with x hx
        exact Subtype.val_injective.extend_apply (fun y : ↥Γ ↦ f (y, ξ)) (fun _ ↦ 0)
          ⟨x, Set.Ioo_subset_Icc_self hx⟩
      exact hasGradientAt_real_of_hasDerivAt (hderiv.congr_of_eventuallyEq hev)
  have hact : activeMaxSet Γ Ξ f γ₀ = Ξ := by
    ext ξ
    simp only [mem_activeMaxSet_iff]
    constructor
    · rintro ⟨hξ, _⟩; exact hξ
    · intro hξ
      refine ⟨hξ, ?_⟩
      rw [hM_eq]
      rfl
  have huniq_disc : activeDiscreteMultipliers Γ Ξ f gradf γ₀ = {Finsupp.single (0 : ℝ) 1} := by
    ext μ
    rw [Set.mem_singleton_iff]
    constructor
    · intro hμ
      rw [activeDiscreteMultipliers_def, mem_discreteLagrangeMultipliers_iff, hact] at hμ
      rcases hμ with ⟨_, hsupp, hsum, _⟩
      have hsub : μ.support ⊆ ({0} : Finset ℝ) := by
        intro ζ hζ
        have hζΞ : ζ ∈ Ξ := hsupp hζ
        simpa [Ξ] using hζΞ
      have h0 : μ 0 = 1 := by
        rw [← Finset.sum_singleton (f := μ) 0,
          ← Finset.sum_subset hsub (fun ζ _ hnot ↦ Finsupp.notMem_support_iff.mp hnot)]
        exact hsum
      ext ζ
      by_cases h0ζ : ζ = 0
      · subst h0ζ; simp [h0]
      · have hnot : ζ ∉ μ.support := fun hm ↦ h0ζ (Finset.mem_singleton.mp (hsub hm))
        rw [Finsupp.notMem_support_iff.mp hnot]
        simp [Ne.symm h0ζ]
    · rintro rfl
      have hγ0_val : γ₀.1 = 0 := rfl
      rw [activeDiscreteMultipliers_def, mem_discreteLagrangeMultipliers_iff, hact]
      refine ⟨fun ζ ↦ by by_cases h : ζ = 0 <;> simp [h], fun ζ hζ ↦ ?_, by simp,
        by simp [gradf, hγ0_val]⟩
      rw [Finset.mem_coe, Finsupp.mem_support_iff] at hζ
      by_contra hnot
      rw [Set.mem_singleton_iff] at hnot
      exact hζ (Finsupp.single_eq_of_ne fun heq ↦ hnot heq)
  have hhad : ∀ η : C(↥Γ × ↥Ξ, ℝ), Tendsto (fun p : ℝ × C(↥Γ × ↥Ξ, ℝ) ↦
      (minimaxValue Γ Ξ (f + p.1 • p.2) - minimaxValue Γ Ξ f) / p.1)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 η) (𝓝 (η (γ₀, ξ₀))) := by
    intro η
    let k : ↥Γ → ℕ := fun _ ↦ 1
    let lam : ∀ _ : ↥Γ, Fin 1 → ℝ := fun _ _ ↦ 1
    let ξfn : ∀ _ : ↥Γ, Fin 1 → ℝ := fun _ _ ↦ 0
    have hmain := hasHadamardDeriv_minimaxValue_of_unique hΓ_ne hΞ_ne hdiff k lam ξfn
      (fun γStar hγStar ↦ by
        have hγ_eq : γStar = γ₀ := Subtype.ext (by rwa [hO, Set.mem_singleton_iff] at hγStar)
        subst hγ_eq
        refine ⟨le_rfl, by rw [Module.finrank_self]; norm_num [k], fun _ ↦ zero_le_one,
          by simp [lam], fun _ ↦ by simp [hact, ξfn, Ξ], ?_, ?_⟩
        · have hγ0_val : γ₀.1 = 0 := rfl
          simp [lam, ξfn, gradf, hγ0_val]
        · rw [huniq_disc]
          simp [lam, ξfn]) η
    have hset : {r : ℝ | ∃ γStar : ↥Γ, γStar.1 ∈ outerMinSet Γ Ξ f ∧
        r = ∑ i : Fin (k γStar), lam γStar i *
          Function.extend (Subtype.val : ↥Ξ → ℝ) (fun ζ : ↥Ξ ↦ η (γStar, ζ)) (fun _ ↦ 0)
            (ξfn γStar i)} = {η (γ₀, ξ₀)} := by
      ext r
      rw [Set.mem_singleton_iff]
      constructor
      · rintro ⟨γStar, hγStar, rfl⟩
        have hγ_eq : γStar = γ₀ := Subtype.ext (by rwa [hO, Set.mem_singleton_iff] at hγStar)
        subst hγ_eq
        dsimp [k]
        rw [Fin.sum_univ_one]
        dsimp [lam, ξfn]
        rw [one_mul]
        exact Subtype.val_injective.extend_apply (fun ζ : ↥Ξ ↦ η (γ₀, ζ)) (fun _ ↦ 0) ξ₀
      · rintro rfl
        refine ⟨γ₀, by rw [hO]; rfl, ?_⟩
        dsimp [k]
        rw [Fin.sum_univ_one]
        dsimp [lam, ξfn]
        rw [one_mul]
        exact (Subtype.val_injective.extend_apply (fun ζ : ↥Ξ ↦ η (γ₀, ζ)) (fun _ ↦ 0) ξ₀).symm
    rcases hmain with ⟨hmain_t, _, _⟩
    dsimp only at hmain_t
    rw [hset, csInf_singleton] at hmain_t
    exact hmain_t
  refine ⟨hhad, fun L hF ↦ ?_⟩
  have hL_eq : ∀ η : C(↥Γ × ↥Ξ, ℝ), L η = η (γ₀, ξ₀) := by
    intro η
    have hdini : Tendsto (fun t : ℝ ↦ (minimaxValue Γ Ξ (f + t • η) - minimaxValue Γ Ξ f) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 (η (γ₀, ξ₀))) :=
      (tendsto_hadamard_minimaxValue_iff_dini hΓ_ne hΞ_ne f η (η (γ₀, ξ₀))).mp (hhad η)
    have hF' : HasFDerivAt (minimaxValue Γ Ξ) L (f + (0 : ℝ) • η) := by simpa using hF
    have hpath : HasDerivAt (fun t : ℝ ↦ minimaxValue Γ Ξ (f + t • η)) (L η) 0 := by
      have hp : HasDerivAt (fun t : ℝ ↦ f + t • η) η 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const η).const_add f
      exact hF'.comp_hasDerivAt 0 hp
    have hslope : Tendsto (fun t : ℝ ↦ (minimaxValue Γ Ξ (f + t • η) - minimaxValue Γ Ξ f) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 (L η)) := by
      have hs := hpath.tendsto_slope_zero_right
      simpa [slope_def_field, div_eq_inv_mul, mul_comm] using hs
    exact tendsto_nhds_unique hslope hdini
  let t : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 2)
  have ht_pos : ∀ j : ℕ, 0 < t j := fun j ↦ by dsimp [t]; positivity
  have ht_zero : Tendsto t atTop (𝓝 (0 : ℝ)) := by
    simpa [t] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let ηseq : ℕ → C(↥Γ × ↥Ξ, ℝ) := fun j ↦
    ⟨fun p ↦ t j * Real.sin (p.1.1 / t j), by continuity⟩
  have hη_norm : ∀ j : ℕ, ‖ηseq j‖ = t j := by
    intro j
    refine le_antisymm ?_ ?_
    · rw [ContinuousMap.norm_le _ (ht_pos j).le]
      rintro ⟨γ, ξ⟩
      change |t j * Real.sin (γ.1 / t j)| ≤ t j
      rw [abs_mul, abs_of_pos (ht_pos j)]
      calc t j * |Real.sin (γ.1 / t j)|
          ≤ t j * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (ht_pos j).le
        _ = t j := mul_one _
    · have hγj_mem : -(Real.pi / 2) * t j ∈ Γ := by
        have hpi := Real.pi_lt_four
        have hle2 : t j ≤ 1 / 2 := by
          dsimp [t]
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          linarith
        constructor <;> nlinarith [Real.pi_pos, ht_pos j]
      have hpt := (ηseq j).norm_coe_le_norm (⟨-(Real.pi / 2) * t j, hγj_mem⟩, ξ₀)
      have hsin : Real.sin ((-(Real.pi / 2) * t j) / t j) = -1 := by
        have hne : t j ≠ 0 := (ht_pos j).ne'
        rw [mul_div_cancel_right₀ _ hne, Real.sin_neg, Real.sin_pi_div_two]
      have hev : ‖ηseq j (⟨-(Real.pi / 2) * t j, hγj_mem⟩, ξ₀)‖ = t j := by
        change |t j * Real.sin ((-(Real.pi / 2) * t j) / t j)| = t j
        rw [hsin, mul_neg_one, abs_neg, abs_of_pos (ht_pos j)]
      linarith
  have hη_tendsto : Tendsto ηseq atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    refine (Metric.tendsto_nhds.mp ht_zero ε hε).mono fun j hj ↦ ?_
    rw [dist_zero_right, hη_norm j]
    rw [Real.dist_eq, sub_zero, abs_of_pos (ht_pos j)] at hj
    exact hj
  have hF_ratio : Tendsto (fun j : ℕ ↦
      ‖ηseq j‖⁻¹ * ‖minimaxValue Γ Ξ (f + ηseq j) - minimaxValue Γ Ξ f - L (ηseq j)‖)
      atTop (𝓝 0) := by
    have hfn : Tendsto (fun j : ℕ ↦ f + ηseq j) atTop (𝓝 f) := by
      simpa using (tendsto_const_nhds (x := f)).add hη_tendsto
    have hflim := (hasFDerivAt_iff_tendsto.mp hF).comp hfn
    convert hflim using 1
    ext j
    simp
  have hF_ub : ∀ j : ℕ,
      (minimaxValue Γ Ξ (f + ηseq j) - minimaxValue Γ Ξ f - L (ηseq j)) / ‖ηseq j‖ ≤
        (Real.pi ^ 2 / 4) * t j - 1 := by
    intro j
    have hL0 : L (ηseq j) = 0 := by
      rw [hL_eq]
      change t j * Real.sin ((0 : ℝ) / t j) = 0
      simp
    have hγj_mem : -(Real.pi / 2) * t j ∈ Γ := by
      have hpi := Real.pi_lt_four
      have hle2 : t j ≤ 1 / 2 := by
        dsimp [t]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        linarith
      constructor <;> nlinarith [Real.pi_pos, ht_pos j]
    have hV_le : minimaxValue Γ Ξ (f + ηseq j) ≤ (Real.pi ^ 2 / 4) * (t j) ^ 2 - t j := by
      calc minimaxValue Γ Ξ (f + ηseq j)
          ≤ innerSupVal Γ Ξ (f + ηseq j) ⟨-(Real.pi / 2) * t j, hγj_mem⟩ :=
            minimaxValue_le hΞ_ne _ _
        _ = (f + ηseq j) (⟨-(Real.pi / 2) * t j, hγj_mem⟩, ξ₀) := hM_eq _ _
        _ = (Real.pi ^ 2 / 4) * (t j) ^ 2 - t j := by
            have hne : t j ≠ 0 := (ht_pos j).ne'
            have hsin : Real.sin ((-(Real.pi / 2) * t j) / t j) = -1 := by
              rw [mul_div_cancel_right₀ _ hne, Real.sin_neg, Real.sin_pi_div_two]
            change (-(Real.pi / 2) * t j) ^ 2 + t j * Real.sin ((-(Real.pi / 2) * t j) / t j) = _
            rw [hsin]
            ring
    rw [hV, hL0, sub_zero, sub_zero, hη_norm j]
    rw [div_le_iff₀ (ht_pos j)]
    calc minimaxValue Γ Ξ (f + ηseq j)
        ≤ (Real.pi ^ 2 / 4) * (t j) ^ 2 - t j := hV_le
      _ = ((Real.pi ^ 2 / 4) * t j - 1) * t j := by ring
  have hneg_half : ∀ᶠ j : ℕ in atTop,
      (minimaxValue Γ Ξ (f + ηseq j) - minimaxValue Γ Ξ f - L (ηseq j)) / ‖ηseq j‖ ≤ -(1 / 2) := by
    have ht_small : ∀ᶠ j : ℕ in atTop, (Real.pi ^ 2 / 4) * t j ≤ 1 / 2 := by
      have hmul := (ht_zero.const_mul (Real.pi ^ 2 / 4))
      rw [mul_zero] at hmul
      refine (Metric.tendsto_nhds.mp hmul (1 / 2) (by norm_num)).mono fun j hj ↦ ?_
      rw [Real.dist_eq, sub_zero] at hj
      exact (le_abs_self _).trans hj.le
    filter_upwards [ht_small] with j hj
    exact (hF_ub j).trans (by linarith)
  have hzero_lim : Tendsto (fun j : ℕ ↦
      (minimaxValue Γ Ξ (f + ηseq j) - minimaxValue Γ Ξ f - L (ηseq j)) / ‖ηseq j‖)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    convert hF_ratio using 1
    ext j
    have hpos : 0 < ‖ηseq j‖ := by rw [hη_norm]; exact ht_pos j
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_eq_inv_mul, Real.norm_eq_abs]
  have hge_neg_quarter : ∀ᶠ j : ℕ in atTop,
      -(1 / 4 : ℝ) < (minimaxValue Γ Ξ (f + ηseq j) - minimaxValue Γ Ξ f - L (ηseq j)) / ‖ηseq j‖ :=
    (Metric.tendsto_nhds.mp hzero_lim (1 / 4) (by norm_num)).mono fun j hj ↦ by
      rw [Real.dist_eq, sub_zero, abs_lt] at hj
      exact hj.1
  obtain ⟨j, hj1, hj2⟩ := (hneg_half.and hge_neg_quarter).exists
  linarith

/-- **Example (Sharpness — Boundary Optimal Solution)**:
on `Γ = [0, 1]` and `Ξ = {0}` with `f(γ, 0) = γ`, the unique outer minimizer `γ* = 0` lies on
the boundary `Γ \ interior Γ`, and the Lagrange multiplier set at `γ* = 0` is empty. -/
theorem boundary_optimum_empty_multipliers :
    let Γ : Set ℝ := Set.Icc (0 : ℝ) 1
    let Ξ : Set ℝ := ({0} : Set ℝ)
    let f : C(↥Γ × ↥Ξ, ℝ) := ⟨fun p ↦ p.1.1, by continuity⟩
    let γ₀ : ↥Γ := ⟨0, by simp [Γ]⟩
    let gradf : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    minimaxValue Γ Ξ f = 0 ∧
    outerMinSet Γ Ξ f = {0} ∧
    ¬ (outerMinSet Γ Ξ f ⊆ interior Γ) ∧
    activeDiscreteMultipliers Γ Ξ f gradf γ₀ = ∅ ∧
    activeBoundedMultipliers Γ Ξ f gradf γ₀ = ∅ := by
  intro Γ Ξ f γ₀ gradf
  have hΓ_ne : Γ.Nonempty := ⟨0, by simp [Γ]⟩
  have hΞ_ne : Ξ.Nonempty := ⟨0, by simp [Ξ]⟩
  have : Nonempty ↥Γ := hΓ_ne.to_subtype
  have hM : ∀ γ : ↥Γ, innerSupVal Γ Ξ f γ = γ.1 := by
    intro γ
    rw [innerSupVal_def]
    exact @ciSup_unique ℝ ↥Ξ _
      ⟨⟨⟨0, by simp [Ξ]⟩⟩,
        fun ξ ↦ Subtype.ext (by have h := ξ.2; rw [Set.mem_singleton_iff] at h; exact h)⟩
      (fun ξ ↦ f (γ, ξ))
  have hV : minimaxValue Γ Ξ f = 0 := by
    refine le_antisymm ?_ ?_
    · calc minimaxValue Γ Ξ f ≤ innerSupVal Γ Ξ f γ₀ := minimaxValue_le hΞ_ne f γ₀
        _ = 0 := hM γ₀
    · refine le_ciInf fun γ ↦ ?_
      rw [hM γ]; exact γ.2.1
  have hO : outerMinSet Γ Ξ f = {0} := by
    ext γ
    simp only [mem_outerMinSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hγ, heq⟩; rwa [hM ⟨γ, hγ⟩, hV] at heq
    · rintro rfl; refine ⟨by simp [Γ], ?_⟩; change innerSupVal Γ Ξ f γ₀ = minimaxValue Γ Ξ f
      rw [hM γ₀, hV]
  have hnot_int : ¬ (outerMinSet Γ Ξ f ⊆ interior Γ) := by
    intro hsub
    have h0 : (0 : ℝ) ∈ interior Γ := hsub (by rw [hO]; rfl)
    rw [interior_Icc_real] at h0
    linarith [h0.1]
  have hempty_disc : activeDiscreteMultipliers Γ Ξ f gradf γ₀ = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro μ hμ
    rw [activeDiscreteMultipliers_def, mem_discreteLagrangeMultipliers_iff] at hμ
    rcases hμ with ⟨_, _, hsum, hgrad⟩
    have h1 : (∑ ξ ∈ μ.support, μ ξ • gradf γ₀.1 ξ) = 1 := by
      simpa [gradf, smul_eq_mul, mul_one] using hsum
    linarith [hgrad, h1]
  have hempty_bnd : activeBoundedMultipliers Γ Ξ f gradf γ₀ = ∅ :=
    Set.subset_empty_iff.mp
      ((boundedLagrangeMultipliers_subset_discrete _ _).trans_eq hempty_disc)
  exact ⟨hV, hO, hnot_int, hempty_disc, hempty_bnd⟩

end Examples

end PaperLib.Optimization.Minimax

end
