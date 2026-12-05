/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.Bounded
import PaperLib.MeasureTheory.Measure.DiracCombination
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Finite Discrete Lagrange Multiplier Measures and Convex Separation

Carathéodory support reduction, compact convex hulls, dual hyperplane separation, and equivalence
with unique Borel probability multipliers for finite discrete Lagrange multiplier measures
`Λ_disc(K, g)` and `Λ_{≤ n+1}(K, g)` associated with a continuous map `g : K → E` on a nonempty
compact subset `K ⊆ F` into a finite-dimensional real inner product space `E`, proved under
standard Lean axioms:

1. `discreteLagrangeMultipliers` (`Λ_disc(K, g)`) and `boundedLagrangeMultipliers`
   (`Λ_{≤ n+1}(K, g)`), with the explicit finite weighted Dirac sum characterization.
2. Carathéodory support reduction (`mem_convexHull_boundedLagrangeMultipliers`) and its
   nonemptiness and singleton corollaries.
3. Compactness and finite-dimensional Carathéodory representation of `convexHull ℝ (Φ '' K)`.
4. Dual hyperplane separation (`lagrangeMultiplierSup_props` and
   `exists_inner_add_lt_lagrangeMultiplierSup_add`).
5. Equivalence between unique finite discrete multipliers and unique Borel probability multipliers
   on compact metrizable `K` (`toBorelLagrangeMultiplier_injective` and
   `boundedLagrangeMultipliers_eq_singleton_iff_borel`).

## Main definitions

* `PaperLib.Optimization.Minimax.discreteLagrangeMultipliers`,
  `PaperLib.Optimization.Minimax.boundedLagrangeMultipliers`,
  `PaperLib.Optimization.Minimax.lagrangeMultiplierSup`,
  `PaperLib.Optimization.Minimax.borelLagrangeMultipliers`,
  `PaperLib.Optimization.Minimax.toBorelLagrangeMultiplier`.

## Main results

* `PaperLib.Optimization.Minimax.mem_boundedLagrangeMultipliers_iff_exists_sum`,
  `PaperLib.Optimization.Minimax.mem_convexHull_boundedLagrangeMultipliers`,
  `PaperLib.Optimization.Minimax.nonempty_discreteLagrangeMultipliers_iff_bounded`,
  `PaperLib.Optimization.Minimax.discreteLagrangeMultipliers_eq_singleton_iff_bounded`.
* `PaperLib.Optimization.Minimax.isCompact_convexHull_image`,
  `PaperLib.Optimization.Minimax.mem_convexHull_image_eq_sum_card_le`.
* `PaperLib.Optimization.Minimax.lagrangeMultiplierSup_props`,
  `PaperLib.Optimization.Minimax.exists_inner_add_lt_lagrangeMultiplierSup_add`.
* `PaperLib.Optimization.Minimax.toBorelLagrangeMultiplier_mem`,
  `PaperLib.Optimization.Minimax.toBorelLagrangeMultiplier_injective`,
  `PaperLib.Optimization.Minimax.boundedLagrangeMultipliers_eq_singleton_iff_borel`.

## References

* J. Frédéric Bonnans and Alexander Shapiro, *Perturbation Analysis of Optimization Problems*,
  Springer, 2000, Chapter 4 and Section 5.4.4, https://doi.org/10.1007/978-1-4612-1394-9.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace

namespace PaperLib.Optimization.Minimax

section LagrangeMultipliers

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Set `Λ_disc(K, g)` of finite discrete Lagrange multiplier measures for `(K, g)`, represented as
finitely supported nonnegative weight functions `μ : F →₀ ℝ` with `supp(μ) ⊆ K`,
`∑ ξ ∈ supp(μ), μ ξ = 1`, and `∑ ξ ∈ supp(μ), μ ξ • g ξ = 0`. -/
@[expose] def discreteLagrangeMultipliers (K : Set F) (g : F → E) : Set (F →₀ ℝ) :=
  {μ : F →₀ ℝ | (∀ ξ, 0 ≤ μ ξ) ∧ (μ.support : Set F) ⊆ K ∧
    ∑ ξ ∈ μ.support, μ ξ = 1 ∧ ∑ ξ ∈ μ.support, μ ξ • g ξ = 0}

omit [FiniteDimensional ℝ E] in
lemma mem_discreteLagrangeMultipliers_iff {K : Set F} {g : F → E} {μ : F →₀ ℝ} :
    μ ∈ discreteLagrangeMultipliers K g ↔
      (∀ ξ, 0 ≤ μ ξ) ∧ (μ.support : Set F) ⊆ K ∧
        ∑ ξ ∈ μ.support, μ ξ = 1 ∧ ∑ ξ ∈ μ.support, μ ξ • g ξ = 0 := Iff.rfl

/-- Set `Λ_{≤ n+1}(K, g)` of finite discrete Lagrange multiplier measures with support cardinality
at most `dim_ℝ E + 1`. -/
@[expose] def boundedLagrangeMultipliers (K : Set F) (g : F → E) : Set (F →₀ ℝ) :=
  {μ ∈ discreteLagrangeMultipliers K g | μ.support.card ≤ Module.finrank ℝ E + 1}

omit [FiniteDimensional ℝ E] in
lemma mem_boundedLagrangeMultipliers_iff {K : Set F} {g : F → E} {μ : F →₀ ℝ} :
    μ ∈ boundedLagrangeMultipliers K g ↔
      μ ∈ discreteLagrangeMultipliers K g ∧ μ.support.card ≤ Module.finrank ℝ E + 1 := Iff.rfl

omit [FiniteDimensional ℝ E] in
lemma boundedLagrangeMultipliers_subset_discrete (K : Set F) (g : F → E) :
    boundedLagrangeMultipliers K g ⊆ discreteLagrangeMultipliers K g := fun _ h ↦ h.1

private lemma finsupp_sum_apply {ι F M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → (F →₀ M)) (x : F) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.cons_induction <;> simp [*]

/-- Helper: properties of a finite weighted sum of `Finsupp.single (ξ i) (α i)`. -/
private lemma finsupp_single_sum_props {F M : Type*} [AddCommMonoid M] [Module ℝ M]
    (K : Set F) (k : ℕ) (α : Fin k → ℝ) (ξ : Fin k → F)
    (hα : ∀ i, 0 ≤ α i) (hξK : ∀ i, ξ i ∈ K) :
    let μ : F →₀ ℝ := ∑ i : Fin k, Finsupp.single (ξ i) (α i)
    (∀ ζ, 0 ≤ μ ζ) ∧ (μ.support : Set F) ⊆ K ∧
      μ.support.card ≤ k ∧
      (∀ (h : F → M), ∑ ζ ∈ μ.support, μ ζ • h ζ = ∑ i : Fin k, α i • h (ξ i)) := by
  classical
  intro μ
  have happly : ∀ ζ, μ ζ = ∑ i : Fin k, (Finsupp.single (ξ i) (α i)) ζ := fun ζ ↦
    finsupp_sum_apply Finset.univ (fun i ↦ Finsupp.single (ξ i) (α i)) ζ
  have hnn : ∀ ζ, 0 ≤ μ ζ := fun ζ ↦ by
    rw [happly ζ]
    exact Finset.sum_nonneg fun i _ ↦ by
      simp only [Finsupp.single_apply]
      split_ifs <;> linarith [hα i]
  have hsupp_sub : μ.support ⊆ Finset.image ξ Finset.univ := by
    intro ζ hζ
    rw [Finsupp.mem_support_iff, happly ζ] at hζ
    by_contra hnot
    apply hζ
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : ξ i ≠ ζ := fun heq ↦ hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq⟩)
    simp [hne]
  have hsupp : (μ.support : Set F) ⊆ K := fun ζ hζ ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (hsupp_sub hζ)
    exact hξK i
  have hcard : μ.support.card ≤ k :=
    (Finset.card_le_card hsupp_sub).trans (Finset.card_image_le.trans (by simp))
  have hsum : ∀ (h : F → M), ∑ ζ ∈ μ.support, μ ζ • h ζ = ∑ i : Fin k, α i • h (ξ i) := by
    intro h
    calc ∑ ζ ∈ μ.support, μ ζ • h ζ
        = ∑ ζ ∈ Finset.image ξ Finset.univ, μ ζ • h ζ := by
          refine Finset.sum_subset hsupp_sub fun ζ _ hnot ↦ ?_
          simp [Finsupp.notMem_support_iff.mp hnot]
      _ = ∑ ζ ∈ Finset.image ξ Finset.univ,
            ∑ i : Fin k, (Finsupp.single (ξ i) (α i)) ζ • h ζ := by
          refine Finset.sum_congr rfl fun ζ _ ↦ ?_
          rw [happly ζ, Finset.sum_smul]
      _ = ∑ i : Fin k, ∑ ζ ∈ Finset.image ξ Finset.univ,
            (Finsupp.single (ξ i) (α i)) ζ • h ζ := Finset.sum_comm
      _ = ∑ i : Fin k, α i • h (ξ i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single (ξ i)]
          · simp
          · intro ζ _ hne
            simp [hne.symm]
          · intro hnot
            exact False.elim (hnot (Finset.mem_image_of_mem ξ (Finset.mem_univ i)))
  exact ⟨hnn, hsupp, hcard, hsum⟩

omit [FiniteDimensional ℝ E] in
/-- Equivalence between `μ ∈ Λ_{≤ n+1}(K, g)` and explicit weighted Dirac representations
`μ = ∑ i : Fin k, λ_i δ_{ξ_i}` with `1 ≤ k ≤ n + 1`. -/
theorem mem_boundedLagrangeMultipliers_iff_exists_sum {K : Set F} {g : F → E} {μ : F →₀ ℝ} :
    μ ∈ boundedLagrangeMultipliers K g ↔
      ∃ (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ Module.finrank ℝ E + 1)
        (lam : Fin k → ℝ) (ξ : Fin k → F),
        (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i = 1) ∧ (∀ i, ξ i ∈ K) ∧
        (∑ i, lam i • g (ξ i) = 0) ∧ μ = ∑ i, Finsupp.single (ξ i) (lam i) := by
  classical
  constructor
  · rintro ⟨⟨hnn, hsupp, hsum, hgsum⟩, hcard⟩
    have hne : μ.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      simp [hemp] at hsum
    let k : ℕ := μ.support.card
    let e : Fin k ≃ ↥μ.support := (Finset.equivFin μ.support).symm
    refine ⟨k, hne.card_pos, hcard, fun i ↦ μ (e i).1, fun i ↦ (e i).1,
      fun i ↦ hnn _, ?_, fun i ↦ hsupp (e i).2, ?_, ?_⟩
    · calc ∑ i : Fin k, μ (e i).1
          = ∑ x : ↥μ.support, μ x.1 := Equiv.sum_comp e (fun x : ↥μ.support ↦ μ x.1)
        _ = ∑ x ∈ μ.support, μ x := Finset.sum_attach μ.support (fun x ↦ μ x)
        _ = 1 := hsum
    · calc ∑ i : Fin k, μ (e i).1 • g (e i).1
          = ∑ x : ↥μ.support, μ x.1 • g x.1 :=
            Equiv.sum_comp e (fun x : ↥μ.support ↦ μ x.1 • g x.1)
        _ = ∑ x ∈ μ.support, μ x • g x := Finset.sum_attach μ.support (fun x ↦ μ x • g x)
        _ = 0 := hgsum
    · ext ζ
      rw [finsupp_sum_apply]
      have hsum_single : ∑ i : Fin k, (Finsupp.single (e i).1 (μ (e i).1)) ζ =
          ∑ x ∈ μ.support, (Finsupp.single x (μ x)) ζ := by
        calc ∑ i : Fin k, (Finsupp.single (e i).1 (μ (e i).1)) ζ
            = ∑ x : ↥μ.support, (Finsupp.single x.1 (μ x.1)) ζ :=
              Equiv.sum_comp e (fun x : ↥μ.support ↦ (Finsupp.single x.1 (μ x.1)) ζ)
          _ = ∑ x ∈ μ.support, (Finsupp.single x (μ x)) ζ :=
              Finset.sum_attach μ.support (fun x ↦ (Finsupp.single x (μ x)) ζ)
      rw [hsum_single]
      by_cases hζ : ζ ∈ μ.support
      · rw [Finset.sum_eq_single ζ]
        · simp
        · intro x _ hxne
          simp [hxne]
        · intro h
          exact False.elim (h hζ)
      · rw [Finsupp.notMem_support_iff.mp hζ]
        refine Eq.symm (Finset.sum_eq_zero fun x hx ↦ ?_)
        have hxne : x ≠ ζ := fun heq ↦ hζ (heq ▸ hx)
        simp [hxne]
  · rintro ⟨k, _, hk2, lam, ξ, hlam, hsum, hξK, hgsum, rfl⟩
    obtain ⟨hnn, hsupp, hcard, hsum_eval⟩ :=
      finsupp_single_sum_props (M := ℝ) K k lam ξ hlam hξK
    obtain ⟨_, _, _, hsum_vec⟩ :=
      finsupp_single_sum_props (M := E) K k lam ξ hlam hξK
    refine ⟨⟨hnn, hsupp, ?_, ?_⟩, hcard.trans hk2⟩
    · simpa [smul_eq_mul] using (hsum_eval (fun _ ↦ (1 : ℝ))).trans (by simpa using hsum)
    · exact (hsum_vec g).trans hgsum

/-- **Lemma (Carathéodory Support Reduction)**: every `ν ∈ Λ_disc(K, g)` is a finite convex
combination of elements of `Λ_{≤ n+1}(K, g)`. -/
theorem mem_convexHull_boundedLagrangeMultipliers {K : Set F} {g : F → E} {ν : F →₀ ℝ}
    (hν : ν ∈ discreteLagrangeMultipliers K g) :
    ν ∈ convexHull ℝ (boundedLagrangeMultipliers K g) := by
  classical
  have hrec : ∀ m : ℕ, ∀ ν : F →₀ ℝ,
      ν.support.card = m → ν ∈ discreteLagrangeMultipliers K g →
      ν ∈ convexHull ℝ (boundedLagrangeMultipliers K g) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro ν hm hν
      by_cases hcard : ν.support.card ≤ Module.finrank ℝ E + 1
      · exact subset_convexHull ℝ (boundedLagrangeMultipliers K g) ⟨hν, hcard⟩
      · have hlt : Module.finrank ℝ E + 1 < ν.support.card := lt_of_not_ge hcard
        rcases hν with ⟨hnn, hsupp, hsum, hgsum⟩
        let v : ↥ν.support → E × ℝ := fun ξ ↦ (g ξ.1, 1)
        have hnot_ind : ¬ LinearIndependent ℝ v := by
          intro hind
          have hle := hind.fintype_card_le_finrank
          have hfin : Module.finrank ℝ (E × ℝ) = Module.finrank ℝ E + 1 := by
            rw [Module.finrank_prod, Module.finrank_self]
          rw [Fintype.card_coe] at hle
          omega
        rw [Fintype.linearIndependent_iff] at hnot_ind
        push Not at hnot_ind
        obtain ⟨c, hcv, ξ₀, hc₀⟩ := hnot_ind
        have hc_sum : ∑ ξ : ↥ν.support, c ξ = 0 := by
          have h2 := congrArg Prod.snd hcv
          simpa [v, Prod.snd_sum, smul_eq_mul] using h2
        have hc_g : ∑ ξ : ↥ν.support, c ξ • g ξ.1 = 0 := by
          have h1 := congrArg Prod.fst hcv
          simpa [v, Prod.fst_sum] using h1
        let Jpos : Finset ↥ν.support := Finset.univ.filter fun ξ ↦ 0 < c ξ
        let Jneg : Finset ↥ν.support := Finset.univ.filter fun ξ ↦ c ξ < 0
        have hJpos_ne : Jpos.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hle0 : ∀ ξ : ↥ν.support, c ξ ≤ 0 := by
            intro ξ
            by_contra hgt
            push Not at hgt
            have : ξ ∈ Jpos := Finset.mem_filter.mpr ⟨Finset.mem_univ ξ, hgt⟩
            rw [hemp] at this
            exact (Finset.notMem_empty ξ) this
          have hall0 : ∀ ξ ∈ Finset.univ, c ξ = 0 :=
            (Finset.sum_eq_zero_iff_of_nonpos (fun ξ _ ↦ hle0 ξ)).mp hc_sum
          exact hc₀ (hall0 ξ₀ (Finset.mem_univ ξ₀))
        have hJneg_ne : Jneg.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hge0 : ∀ ξ : ↥ν.support, 0 ≤ c ξ := by
            intro ξ
            by_contra hlt'
            push Not at hlt'
            have : ξ ∈ Jneg := Finset.mem_filter.mpr ⟨Finset.mem_univ ξ, hlt'⟩
            rw [hemp] at this
            exact (Finset.notMem_empty ξ) this
          have hall0 : ∀ ξ ∈ Finset.univ, c ξ = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun ξ _ ↦ hge0 ξ)).mp hc_sum
          exact hc₀ (hall0 ξ₀ (Finset.mem_univ ξ₀))
        let tpos : ℝ := Jpos.inf' hJpos_ne fun ξ ↦ ν ξ.1 / c ξ
        let tneg : ℝ := Jneg.inf' hJneg_ne fun ξ ↦ ν ξ.1 / (-c ξ)
        obtain ⟨ξp, hξp_mem, hξp_eq⟩ := Finset.exists_mem_eq_inf' hJpos_ne fun ξ ↦ ν ξ.1 / c ξ
        obtain ⟨ξn, hξn_mem, hξn_eq⟩ := Finset.exists_mem_eq_inf' hJneg_ne fun ξ ↦ ν ξ.1 / (-c ξ)
        have htpos_pos : 0 < tpos := by
          rw [show tpos = ν ξp.1 / c ξp from hξp_eq]
          have hcp : 0 < c ξp := (Finset.mem_filter.mp hξp_mem).2
          have hνp : 0 < ν ξp.1 := lt_of_le_of_ne (hnn _) (Finsupp.mem_support_iff.mp ξp.2).symm
          exact div_pos hνp hcp
        have htneg_pos : 0 < tneg := by
          rw [show tneg = ν ξn.1 / (-c ξn) from hξn_eq]
          have hcn : 0 < -c ξn := neg_pos.mpr (Finset.mem_filter.mp hξn_mem).2
          have hνn : 0 < ν ξn.1 := lt_of_le_of_ne (hnn _) (Finsupp.mem_support_iff.mp ξn.2).symm
          exact div_pos hνn hcn
        let cfn : F → ℝ := fun ζ ↦ if hζ : ζ ∈ ν.support then c ⟨ζ, hζ⟩ else 0
        have hcfn_eq : ∀ ξ : ↥ν.support, cfn ξ.1 = c ξ := fun ξ ↦ by
          dsimp [cfn]
          split_ifs with h
          · rfl
          · exact False.elim (h ξ.2)
        let νpos : F →₀ ℝ :=
          Finsupp.onFinset ν.support (fun ζ ↦ if ζ ∈ ν.support then ν ζ - tpos * cfn ζ else 0)
            (fun ζ hζ ↦ by
              by_contra hnot
              simp [hnot] at hζ)
        let νneg : F →₀ ℝ :=
          Finsupp.onFinset ν.support (fun ζ ↦ if ζ ∈ ν.support then ν ζ + tneg * cfn ζ else 0)
            (fun ζ hζ ↦ by
              by_contra hnot
              simp [hnot] at hζ)
        have hνpos_apply : ∀ ζ, νpos ζ = if ζ ∈ ν.support then ν ζ - tpos * cfn ζ else 0 :=
          fun _ ↦ rfl
        have hνneg_apply : ∀ ζ, νneg ζ = if ζ ∈ ν.support then ν ζ + tneg * cfn ζ else 0 :=
          fun _ ↦ rfl
        have hνpos_nn : ∀ ζ, 0 ≤ νpos ζ := by
          intro ζ
          rw [hνpos_apply]
          split_ifs with hζ
          · rw [hcfn_eq ⟨ζ, hζ⟩]
            rcases lt_trichotomy (c ⟨ζ, hζ⟩) 0 with hc_lt | hc_eq | hc_gt
            · have : 0 ≤ -tpos * c ⟨ζ, hζ⟩ := by nlinarith [htpos_pos]
              linarith [hnn ζ]
            · simp [hc_eq, hnn ζ]
            · have hmem : (⟨ζ, hζ⟩ : ↥ν.support) ∈ Jpos :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_gt⟩
              have hle : tpos ≤ ν ζ / c ⟨ζ, hζ⟩ := Finset.inf'_le _ hmem
              have hmul := (le_div_iff₀ hc_gt).mp hle
              linarith
          · exact le_rfl
        have hνneg_nn : ∀ ζ, 0 ≤ νneg ζ := by
          intro ζ
          rw [hνneg_apply]
          split_ifs with hζ
          · rw [hcfn_eq ⟨ζ, hζ⟩]
            rcases lt_trichotomy (c ⟨ζ, hζ⟩) 0 with hc_lt | hc_eq | hc_gt
            · have hmem : (⟨ζ, hζ⟩ : ↥ν.support) ∈ Jneg :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_lt⟩
              have hle : tneg ≤ ν ζ / (-c ⟨ζ, hζ⟩) := Finset.inf'_le _ hmem
              have hmul := (le_div_iff₀ (neg_pos.mpr hc_lt)).mp hle
              linarith
            · simp [hc_eq, hnn ζ]
            · have : 0 ≤ tneg * c ⟨ζ, hζ⟩ := by nlinarith [htneg_pos]
              linarith [hnn ζ]
          · exact le_rfl
        have hνpos_supp_sub : νpos.support ⊆ ν.support.erase ξp.1 := by
          intro ζ hζ
          rw [Finsupp.mem_support_iff, hνpos_apply] at hζ
          split_ifs at hζ with hmem
          · refine Finset.mem_erase.mpr ⟨?_, hmem⟩
            intro heq
            subst heq
            have hcp : 0 < c ξp := (Finset.mem_filter.mp hξp_mem).2
            have h1 : tpos * c ξp = ν ξp.1 := by
              rw [show tpos = ν ξp.1 / c ξp from hξp_eq, div_mul_cancel₀ _ hcp.ne']
            have hcf : cfn ξp.1 = c ξp := hcfn_eq ξp
            exact hζ (by rw [hcf]; linarith)
          · exact False.elim (hζ rfl)
        have hνneg_supp_sub : νneg.support ⊆ ν.support.erase ξn.1 := by
          intro ζ hζ
          rw [Finsupp.mem_support_iff, hνneg_apply] at hζ
          split_ifs at hζ with hmem
          · refine Finset.mem_erase.mpr ⟨?_, hmem⟩
            intro heq
            subst heq
            have hcn : c ξn < 0 := (Finset.mem_filter.mp hξn_mem).2
            have h1 : tneg * (-c ξn) = ν ξn.1 := by
              rw [show tneg = ν ξn.1 / (-c ξn) from hξn_eq, div_mul_cancel₀ _ (neg_pos.mpr hcn).ne']
            have hcf : cfn ξn.1 = c ξn := hcfn_eq ξn
            exact hζ (by rw [hcf]; linarith)
          · exact False.elim (hζ rfl)
        have hcfn_sum : ∑ ζ ∈ ν.support, cfn ζ = 0 := by
          rw [← Finset.sum_attach ν.support cfn]
          exact (Finset.sum_congr rfl fun ξ _ ↦ hcfn_eq ξ).trans hc_sum
        have hcfn_g : ∑ ζ ∈ ν.support, cfn ζ • g ζ = 0 := by
          rw [← Finset.sum_attach ν.support (fun ζ ↦ cfn ζ • g ζ)]
          exact (Finset.sum_congr rfl fun ξ _ ↦ by rw [hcfn_eq ξ]).trans hc_g
        have hνpos_sum : ∑ ζ ∈ νpos.support, νpos ζ = 1 := by
          calc ∑ ζ ∈ νpos.support, νpos ζ
              = ∑ ζ ∈ ν.support, νpos ζ := by
                refine Finset.sum_subset (hνpos_supp_sub.trans (Finset.erase_subset _ _)) ?_
                intro ζ _ hnot
                exact Finsupp.notMem_support_iff.mp hnot
            _ = ∑ ζ ∈ ν.support, (ν ζ - tpos * cfn ζ) := by
                refine Finset.sum_congr rfl fun ζ hζ ↦ by simp [hνpos_apply, hζ]
            _ = (∑ ζ ∈ ν.support, ν ζ) - tpos * ∑ ζ ∈ ν.support, cfn ζ := by
                rw [Finset.sum_sub_distrib, Finset.mul_sum]
            _ = 1 := by rw [hsum, hcfn_sum, mul_zero, sub_zero]
        have hνneg_sum : ∑ ζ ∈ νneg.support, νneg ζ = 1 := by
          calc ∑ ζ ∈ νneg.support, νneg ζ
              = ∑ ζ ∈ ν.support, νneg ζ := by
                refine Finset.sum_subset (hνneg_supp_sub.trans (Finset.erase_subset _ _)) ?_
                intro ζ _ hnot
                exact Finsupp.notMem_support_iff.mp hnot
            _ = ∑ ζ ∈ ν.support, (ν ζ + tneg * cfn ζ) := by
                refine Finset.sum_congr rfl fun ζ hζ ↦ by simp [hνneg_apply, hζ]
            _ = (∑ ζ ∈ ν.support, ν ζ) + tneg * ∑ ζ ∈ ν.support, cfn ζ := by
                rw [Finset.sum_add_distrib, Finset.mul_sum]
            _ = 1 := by rw [hsum, hcfn_sum, mul_zero, add_zero]
        have hνpos_g : ∑ ζ ∈ νpos.support, νpos ζ • g ζ = 0 := by
          calc ∑ ζ ∈ νpos.support, νpos ζ • g ζ
              = ∑ ζ ∈ ν.support, νpos ζ • g ζ := by
                refine Finset.sum_subset (hνpos_supp_sub.trans (Finset.erase_subset _ _)) ?_
                intro ζ _ hnot
                simp [Finsupp.notMem_support_iff.mp hnot]
            _ = ∑ ζ ∈ ν.support, (ν ζ - tpos * cfn ζ) • g ζ := by
                refine Finset.sum_congr rfl fun ζ hζ ↦ by simp [hνpos_apply, hζ]
            _ = (∑ ζ ∈ ν.support, ν ζ • g ζ) - tpos • ∑ ζ ∈ ν.support, cfn ζ • g ζ := by
                simp_rw [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum]
            _ = 0 := by rw [hgsum, hcfn_g, smul_zero, sub_zero]
        have hνneg_g : ∑ ζ ∈ νneg.support, νneg ζ • g ζ = 0 := by
          calc ∑ ζ ∈ νneg.support, νneg ζ • g ζ
              = ∑ ζ ∈ ν.support, νneg ζ • g ζ := by
                refine Finset.sum_subset (hνneg_supp_sub.trans (Finset.erase_subset _ _)) ?_
                intro ζ _ hnot
                simp [Finsupp.notMem_support_iff.mp hnot]
            _ = ∑ ζ ∈ ν.support, (ν ζ + tneg * cfn ζ) • g ζ := by
                refine Finset.sum_congr rfl fun ζ hζ ↦ by simp [hνneg_apply, hζ]
            _ = (∑ ζ ∈ ν.support, ν ζ • g ζ) + tneg • ∑ ζ ∈ ν.support, cfn ζ • g ζ := by
                simp_rw [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
            _ = 0 := by rw [hgsum, hcfn_g, smul_zero, add_zero]
        have hνpos_mem : νpos ∈ discreteLagrangeMultipliers K g :=
          ⟨hνpos_nn, fun ζ hζ ↦ hsupp (Finset.erase_subset _ _ (hνpos_supp_sub hζ)),
            hνpos_sum, hνpos_g⟩
        have hνneg_mem : νneg ∈ discreteLagrangeMultipliers K g :=
          ⟨hνneg_nn, fun ζ hζ ↦ hsupp (Finset.erase_subset _ _ (hνneg_supp_sub hζ)),
            hνneg_sum, hνneg_g⟩
        have hνpos_card : νpos.support.card < m := by
          rw [← hm]
          exact (Finset.card_le_card hνpos_supp_sub).trans_lt (Finset.card_erase_lt_of_mem ξp.2)
        have hνneg_card : νneg.support.card < m := by
          rw [← hm]
          exact (Finset.card_le_card hνneg_supp_sub).trans_lt (Finset.card_erase_lt_of_mem ξn.2)
        have hνpos_conv : νpos ∈ convexHull ℝ (boundedLagrangeMultipliers K g) :=
          ih _ hνpos_card νpos rfl hνpos_mem
        have hνneg_conv : νneg ∈ convexHull ℝ (boundedLagrangeMultipliers K g) :=
          ih _ hνneg_card νneg rfl hνneg_mem
        let a : ℝ := tneg / (tpos + tneg)
        let b : ℝ := tpos / (tpos + tneg)
        have hden : 0 < tpos + tneg := add_pos htpos_pos htneg_pos
        have ha_nn : 0 ≤ a := div_nonneg htneg_pos.le hden.le
        have hb_nn : 0 ≤ b := div_nonneg htpos_pos.le hden.le
        have hab_sum : a + b = 1 := by
          dsimp [a, b]
          rw [← add_div, add_comm tneg tpos, div_self hden.ne']
        have hcomb : a • νpos + b • νneg = ν := by
          ext ζ
          simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hνpos_apply, hνneg_apply]
          split_ifs with hζ
          · dsimp [a, b]
            field_simp
            ring
          · simp [Finsupp.notMem_support_iff.mp hζ]
        rw [← hcomb]
        exact (convex_convexHull ℝ (boundedLagrangeMultipliers K g))
          hνpos_conv hνneg_conv ha_nn hb_nn hab_sum
  exact hrec ν.support.card ν rfl hν

/-- Corollary (1) of Carathéodory support reduction: `Λ_disc(K, g)` is nonempty iff
`Λ_{≤ n+1}(K, g)` is nonempty. -/
theorem nonempty_discreteLagrangeMultipliers_iff_bounded {K : Set F} {g : F → E} :
    (discreteLagrangeMultipliers K g).Nonempty ↔ (boundedLagrangeMultipliers K g).Nonempty := by
  constructor
  · rintro ⟨ν, hν⟩
    have hconv := mem_convexHull_boundedLagrangeMultipliers hν
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, convexHull_empty] at hconv
    exact hconv
  · exact fun ⟨μ, hμ⟩ ↦ ⟨μ, hμ.1⟩

/-- Corollary (2) of Carathéodory support reduction: `Λ_disc(K, g) = {μ₀}` iff
`Λ_{≤ n+1}(K, g) = {μ₀}`. -/
theorem discreteLagrangeMultipliers_eq_singleton_iff_bounded {K : Set F} {g : F → E}
    (μ₀ : F →₀ ℝ) :
    discreteLagrangeMultipliers K g = {μ₀} ↔ boundedLagrangeMultipliers K g = {μ₀} := by
  constructor
  · intro heq
    have hμ₀ : μ₀ ∈ discreteLagrangeMultipliers K g := by rw [heq]; exact Set.mem_singleton μ₀
    have hne : (boundedLagrangeMultipliers K g).Nonempty :=
      nonempty_discreteLagrangeMultipliers_iff_bounded.mp ⟨μ₀, hμ₀⟩
    obtain ⟨μ₁, hμ₁⟩ := hne
    have h1 : μ₁ = μ₀ := by
      have : μ₁ ∈ discreteLagrangeMultipliers K g := hμ₁.1
      rw [heq] at this
      exact this
    subst h1
    ext μ
    constructor
    · intro hμ
      have : μ ∈ discreteLagrangeMultipliers K g := hμ.1
      rwa [heq] at this
    · intro hμ
      rw [Set.mem_singleton_iff] at hμ
      rwa [hμ]
  · intro heq
    ext μ
    constructor
    · intro hμ
      have hconv := mem_convexHull_boundedLagrangeMultipliers hμ
      rwa [heq, convexHull_singleton] at hconv
    · intro hμ
      rw [Set.mem_singleton_iff] at hμ
      have hμ₀ : μ₀ ∈ boundedLagrangeMultipliers K g := by rw [heq]; exact Set.mem_singleton μ₀
      rw [hμ]
      exact hμ₀.1

end LagrangeMultipliers

section CompactConvexHull

/-- **Lemma (Compactness of Finite-Dimensional Compact Convex Hulls)**: for nonempty compact `K`
and continuous `Φ : K → W` into a finite-dimensional real normed space `W`, `conv(Φ(K))` is
nonempty, compact, and convex. -/
theorem isCompact_convexHull_image {K_sp W : Type*} [TopologicalSpace K_sp]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {K : Set K_sp} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    {Φ : K_sp → W} (hΦ : ContinuousOn Φ K) :
    (convexHull ℝ (Φ '' K)).Nonempty ∧
    IsCompact (convexHull ℝ (Φ '' K)) ∧
    Convex ℝ (convexHull ℝ (Φ '' K)) :=
  ⟨(hK_ne.image Φ).convexHull, (hK_comp.image_of_continuousOn hΦ).convexHull,
    convex_convexHull ℝ (Φ '' K)⟩

/-- Carathéodory representation in `conv(Φ(K))` with at most `dim W + 1` points. -/
theorem mem_convexHull_image_eq_sum_card_le {K_sp W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] {K : Set K_sp} {Φ : K_sp → W} {w : W}
    (hw : w ∈ convexHull ℝ (Φ '' K)) :
    ∃ (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ Module.finrank ℝ W + 1)
      (α : Fin k → ℝ) (ξ : Fin k → K_sp),
      (∀ i, 0 ≤ α i) ∧ (∑ i, α i = 1) ∧ (∀ i, ξ i ∈ K) ∧ ∑ i, α i • Φ (ξ i) = w := by
  classical
  obtain ⟨ι, hιfin, p₀, α₀, hp₀_range, hp₀_ind, hα₀_pos, hα₀_sum, hα₀_comb⟩ :=
    eq_pos_convex_span_of_mem_convexHull hw
  let k : ℕ := Fintype.card ι
  let e : Fin k ≃ ι := (Fintype.equivFin ι).symm
  have hmem_img : ∀ i : Fin k, ∃ ξ ∈ K, Φ ξ = p₀ (e i) := fun i ↦
    hp₀_range (Set.mem_range_self (e i))
  choose ξ hξK hξeq using hmem_img
  have hk_pos : 1 ≤ k := by
    by_contra! hk0
    have hk_zero : k = 0 := Nat.lt_one_iff.mp hk0
    have hemp : (Finset.univ : Finset (Fin k)) = ∅ :=
      Finset.univ_eq_empty_iff.mpr (by rw [hk_zero]; infer_instance)
    have hsum0 : ∑ i : Fin k, α₀ (e i) = 1 :=
      (Equiv.sum_comp e α₀).trans hα₀_sum
    simp [hemp] at hsum0
  have hk_le : k ≤ Module.finrank ℝ W + 1 := by
    have hcard := hp₀_ind.card_le_finrank_succ
    have hsub : Module.finrank ℝ (vectorSpan ℝ (Set.range p₀)) ≤ Module.finrank ℝ W :=
      Submodule.finrank_le _
    dsimp [k]
    omega
  refine ⟨k, hk_pos, hk_le, fun i ↦ α₀ (e i), ξ, fun i ↦ (hα₀_pos (e i)).le,
    (Equiv.sum_comp e α₀).trans hα₀_sum, hξK, ?_⟩
  simpa [hξeq] using (Equiv.sum_comp e (fun j ↦ α₀ j • p₀ j)).trans hα₀_comb

end CompactConvexHull

section DualSeparation

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace F]

/-- The dual support value `α(K, g, ψ) = sup_{μ ∈ Λ_disc(K, g)} ∑ μ(ξ) ψ(ξ)`. -/
@[expose] def lagrangeMultiplierSup (K : Set F) (g : F → E) (ψ : F → ℝ) : ℝ :=
  sSup ((fun μ : F →₀ ℝ ↦ ∑ ξ ∈ μ.support, μ ξ * ψ ξ) '' discreteLagrangeMultipliers K g)

omit [FiniteDimensional ℝ E] [TopologicalSpace F] in
lemma lagrangeMultiplierSup_def (K : Set F) (g : F → E) (ψ : F → ℝ) :
    lagrangeMultiplierSup K g ψ =
      sSup ((fun μ : F →₀ ℝ ↦ ∑ ξ ∈ μ.support, μ ξ * ψ ξ) '' discreteLagrangeMultipliers K g) :=
  rfl

omit [TopologicalSpace F] in
/-- Helper: every element of `conv{(g(ξ), ψ(ξ)) | ξ ∈ K}` with first coordinate `0` corresponds to
a `ν ∈ Λ_disc(K, g)`. -/
private lemma exists_discreteLagrangeMultiplier_of_mem_convexHull {K : Set F} {g : F → E}
    {ψ : F → ℝ} {r : ℝ}
    (hr : ((0 : E), r) ∈ convexHull ℝ ((fun ξ ↦ (g ξ, ψ ξ)) '' K)) :
    ∃ ν ∈ discreteLagrangeMultipliers K g, ∑ ξ ∈ ν.support, ν ξ * ψ ξ = r := by
  classical
  obtain ⟨k, _, _, α, ξ, hα, hsum, hξK, hcomb⟩ := mem_convexHull_image_eq_sum_card_le hr
  have hgsum : ∑ i, α i • g (ξ i) = 0 := by
    have h1 := congrArg Prod.fst hcomb
    simpa [Prod.fst_sum] using h1
  have hrsum : ∑ i, α i * ψ (ξ i) = r := by
    have h2 := congrArg Prod.snd hcomb
    simpa [Prod.snd_sum, smul_eq_mul] using h2
  let ν : F →₀ ℝ := ∑ i : Fin k, Finsupp.single (ξ i) (α i)
  obtain ⟨hnn, hsupp, _, hsum_eval⟩ := finsupp_single_sum_props (M := ℝ) K k α ξ hα hξK
  obtain ⟨_, _, _, hsum_vec⟩ := finsupp_single_sum_props (M := E) K k α ξ hα hξK
  refine ⟨ν, ⟨hnn, hsupp, ?_, (hsum_vec g).trans hgsum⟩, ?_⟩
  · change ∑ ζ ∈ (∑ i, Finsupp.single (ξ i) (α i)).support,
        (∑ i, Finsupp.single (ξ i) (α i)) ζ = 1
    have h1 := hsum_eval (fun _ ↦ (1 : ℝ))
    simp only [smul_eq_mul, mul_one] at h1
    exact h1.trans hsum
  · change ∑ ζ ∈ (∑ i, Finsupp.single (ξ i) (α i)).support,
        (∑ i, Finsupp.single (ξ i) (α i)) ζ * ψ ζ = r
    have h2 := hsum_eval ψ
    simp only [smul_eq_mul] at h2
    exact h2.trans hrsum

/-- **Lemma (Dual Hyperplane Separation), Part (1)**: `α(K, g, ψ)` equals the supremum over
`Λ_{≤ n+1}(K, g)`, is finite (`BddAbove`), and `(0, α(K, g, ψ))` lies in
`conv{(g(ξ), ψ(ξ)) | ξ ∈ K}`. -/
theorem lagrangeMultiplierSup_props {K : Set F} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    {g : F → E} (hg : ContinuousOn g K) {ψ : F → ℝ} (hψ : ContinuousOn ψ K)
    (hΛ_ne : (discreteLagrangeMultipliers K g).Nonempty) :
    lagrangeMultiplierSup K g ψ =
      sSup ((fun μ : F →₀ ℝ ↦ ∑ ξ ∈ μ.support, μ ξ * ψ ξ) '' boundedLagrangeMultipliers K g) ∧
    BddAbove ((fun μ : F →₀ ℝ ↦ ∑ ξ ∈ μ.support, μ ξ * ψ ξ) '' discreteLagrangeMultipliers K g) ∧
    ((0 : E), lagrangeMultiplierSup K g ψ) ∈ convexHull ℝ ((fun ξ ↦ (g ξ, ψ ξ)) '' K) := by
  classical
  set S : Set (E × ℝ) := convexHull ℝ ((fun ξ ↦ (g ξ, ψ ξ)) '' K)
  have hΦ_cont : ContinuousOn (fun ξ ↦ (g ξ, ψ ξ)) K := hg.prodMk hψ
  have ⟨hS_ne, hS_comp, _⟩ := isCompact_convexHull_image hK_ne hK_comp hΦ_cont
  set R : Set ℝ := {r : ℝ | ((0 : E), r) ∈ S}
  have hR_eq : R = (fun μ : F →₀ ℝ ↦ ∑ ξ ∈ μ.support, μ ξ * ψ ξ) ''
      discreteLagrangeMultipliers K g := by
    ext r
    constructor
    · intro hr
      exact exists_discreteLagrangeMultiplier_of_mem_convexHull hr
    · rintro ⟨ν, hν, rfl⟩
      rcases hν with ⟨hnn, hsupp, hsum, hgsum⟩
      have hmem : ∑ ξ ∈ ν.support, ν ξ • (g ξ, ψ ξ) ∈ S :=
        (convex_convexHull ℝ _).sum_mem (fun ξ _ ↦ hnn ξ) hsum
          fun ξ hξ ↦ subset_convexHull ℝ _ (Set.mem_image_of_mem _ (hsupp hξ))
      have heq : ∑ ξ ∈ ν.support, ν ξ • (g ξ, ψ ξ) = ((0 : E), ∑ ξ ∈ ν.support, ν ξ * ψ ξ) := by
        ext
        · simpa [Prod.fst_sum] using hgsum
        · simp [Prod.snd_sum, smul_eq_mul]
      rwa [heq] at hmem
  have hR_ne : R.Nonempty := by
    rw [hR_eq]
    obtain ⟨ν, hν⟩ := hΛ_ne
    exact ⟨_, ν, hν, rfl⟩
  have hR_closed : IsClosed R :=
    hS_comp.isClosed.preimage (continuous_const.prodMk continuous_id)
  have hR_bdd : Bornology.IsBounded R := by
    have hS_bdd := hS_comp.isBounded
    rw [Metric.isBounded_iff_subset_closedBall (0 : E × ℝ)] at hS_bdd
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
    obtain ⟨C, hC⟩ := hS_bdd
    refine ⟨C, fun r hr ↦ ?_⟩
    have hmem := hC hr
    rw [Metric.mem_closedBall, dist_zero_right] at hmem ⊢
    exact (le_max_right ‖(0 : E)‖ ‖r‖).trans hmem
  have hR_comp : IsCompact R := Metric.isCompact_of_isClosed_isBounded hR_closed hR_bdd
  have hR_bddAbove : BddAbove R := hR_comp.bddAbove
  have hsup_mem : lagrangeMultiplierSup K g ψ ∈ R := by
    rw [lagrangeMultiplierSup_def, ← hR_eq]
    exact hR_comp.sSup_mem hR_ne
  refine ⟨?_, hR_eq ▸ hR_bddAbove, hsup_mem⟩
  set eval : (F →₀ ℝ) → ℝ := fun μ ↦ μ.sum fun ξ w ↦ w * ψ ξ
  have hbdd_disc : BddAbove (eval '' discreteLagrangeMultipliers K g) := hR_eq ▸ hR_bddAbove
  have hbdd_bnd : BddAbove (eval '' boundedLagrangeMultipliers K g) :=
    hbdd_disc.mono (Set.image_mono (boundedLagrangeMultipliers_subset_discrete K g))
  have hne_bnd : (eval '' boundedLagrangeMultipliers K g).Nonempty := by
    obtain ⟨μ, hμ⟩ := nonempty_discreteLagrangeMultipliers_iff_bounded.mp hΛ_ne
    exact ⟨eval μ, μ, hμ, rfl⟩
  refine le_antisymm ?_ ?_
  · rw [lagrangeMultiplierSup_def]
    refine csSup_le (hR_eq ▸ hR_ne) ?_
    rintro _ ⟨ν, hν, rfl⟩
    change eval ν ≤ sSup (eval '' boundedLagrangeMultipliers K g)
    set M : ℝ := sSup (eval '' boundedLagrangeMultipliers K g)
    have hconv_set : Convex ℝ {μ : F →₀ ℝ | eval μ ≤ M} := by
      intro μ₁ hμ₁ μ₂ hμ₂ a b ha hb hab
      change eval (a • μ₁ + b • μ₂) ≤ M
      have hlin : eval (a • μ₁ + b • μ₂) = a * eval μ₁ + b * eval μ₂ := by
        dsimp [eval]
        rw [Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
        rw [Finsupp.sum_smul_index' (fun _ ↦ zero_mul _),
          Finsupp.sum_smul_index' (fun _ ↦ zero_mul _)]
        simp only [smul_eq_mul, mul_assoc, ← Finsupp.mul_sum]
      rw [hlin]
      calc a * eval μ₁ + b * eval μ₂
          ≤ a * M + b * M :=
            add_le_add (mul_le_mul_of_nonneg_left hμ₁ ha) (mul_le_mul_of_nonneg_left hμ₂ hb)
        _ = (a + b) * M := by ring
        _ = M := by rw [hab, one_mul]
    have hsub : convexHull ℝ (boundedLagrangeMultipliers K g) ⊆ {μ : F →₀ ℝ | eval μ ≤ M} := by
      refine convexHull_min ?_ hconv_set
      intro μ hμ
      exact le_csSup hbdd_bnd (Set.mem_image_of_mem eval hμ)
    exact hsub (mem_convexHull_boundedLagrangeMultipliers hν)
  · exact csSup_le_csSup hbdd_disc hne_bnd
      (Set.image_mono (boundedLagrangeMultipliers_subset_discrete K g))

/-- **Lemma (Dual Hyperplane Separation), Part (2)**: for every `ε > 0`, there exists `d ∈ E`
such that `⟪g(ξ), d⟫ + ψ(ξ) < α(K, g, ψ) + ε` for all `ξ ∈ K`. -/
theorem exists_inner_add_lt_lagrangeMultiplierSup_add {K : Set F} (hK_ne : K.Nonempty)
    (hK_comp : IsCompact K) {g : F → E} (hg : ContinuousOn g K) {ψ : F → ℝ}
    (hψ : ContinuousOn ψ K) (hΛ_ne : (discreteLagrangeMultipliers K g).Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d : E, ∀ ξ ∈ K, ⟪g ξ, d⟫_ℝ + ψ ξ < lagrangeMultiplierSup K g ψ + ε := by
  set α : ℝ := lagrangeMultiplierSup K g ψ
  have ⟨_, hbdd, hα_mem⟩ := lagrangeMultiplierSup_props hK_ne hK_comp hg hψ hΛ_ne
  set S : Set (E × ℝ) := convexHull ℝ ((fun ξ ↦ (g ξ, ψ ξ)) '' K)
  have ⟨hS_ne, hS_comp, hS_conv⟩ := isCompact_convexHull_image hK_ne hK_comp (hg.prodMk hψ)
  let e : WithLp 2 (E × ℝ) ≃L[ℝ] (E × ℝ) := WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ
  set S₂ : Set (WithLp 2 (E × ℝ)) := e.symm '' S
  have hS₂_ne : S₂.Nonempty := hS_ne.image e.symm
  have hS₂_comp : IsCompact S₂ := hS_comp.image e.symm.continuous
  have hS₂_conv : Convex ℝ S₂ := hS_conv.linear_image e.symm.toLinearMap
  let q : WithLp 2 (E × ℝ) := e.symm ((0 : E), α + ε)
  have hq_not : q ∉ S₂ := by
    intro hqS
    obtain ⟨p, hpS, hpq⟩ := hqS
    have hpeq : p = ((0 : E), α + ε) := by
      have := congrArg e hpq
      simpa [q] using this
    rw [hpeq] at hpS
    obtain ⟨ν, hν, hν_eq⟩ := exists_discreteLagrangeMultiplier_of_mem_convexHull hpS
    have hle : α + ε ≤ α := by
      rw [← hν_eq]
      exact le_csSup hbdd (Set.mem_image_of_mem _ hν)
    linarith
  have hdist_cont : ContinuousOn (fun p : WithLp 2 (E × ℝ) ↦ dist q p) S₂ :=
    (continuous_dist.comp (continuous_const.prodMk continuous_id)).continuousOn
  obtain ⟨pStar, hpStarS, hpStar_min⟩ := hS₂_comp.exists_isMinOn hS₂_ne hdist_cont
  have hproj : ∀ p ∈ S₂, ⟪q - pStar, p - pStar⟫_ℝ ≤ 0 := by
    intro p hpS
    have hball : ∀ t : ℝ, 0 < t → t ≤ 1 →
        2 * ⟪q - pStar, p - pStar⟫_ℝ ≤ t * ‖p - pStar‖ ^ 2 := by
      intro t ht0 ht1
      have hconv_mem : pStar + t • (p - pStar) ∈ S₂ := by
        have heq : pStar + t • (p - pStar) = (1 - t) • pStar + t • p := by
          rw [smul_sub, sub_smul, one_smul]; abel
        rw [heq]
        exact hS₂_conv hpStarS hpS (by linarith) ht0.le (by ring)
      have hmin := hpStar_min hconv_mem
      change dist q pStar ≤ dist q (pStar + t • (p - pStar)) at hmin
      have hsq : ‖q - pStar‖ ^ 2 ≤ ‖(q - pStar) - t • (p - pStar)‖ ^ 2 := by
        simpa only [dist_eq_norm, show q - (pStar + t • (p - pStar)) =
          (q - pStar) - t • (p - pStar) by abel] using pow_le_pow_left₀ dist_nonneg hmin 2
      have hrhs : ‖(q - pStar) - t • (p - pStar)‖ ^ 2 =
          ‖q - pStar‖ ^ 2 - 2 * t * ⟪q - pStar, p - pStar⟫_ℝ + t ^ 2 * ‖p - pStar‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ht0.le, real_inner_smul_right]
        ring
      rw [hrhs] at hsq
      have hdiv : 0 ≤ -2 * ⟪q - pStar, p - pStar⟫_ℝ + t * ‖p - pStar‖ ^ 2 := by nlinarith [ht0]
      linarith
    by_contra hpos
    push Not at hpos
    set t : ℝ := min 1 (⟪q - pStar, p - pStar⟫_ℝ / (‖p - pStar‖ ^ 2 + 1))
    have ht0 : 0 < t := lt_min zero_lt_one (div_pos hpos (by positivity))
    have hle := hball t ht0 (min_le_left _ _)
    have ht_le : t * ‖p - pStar‖ ^ 2 ≤ ⟪q - pStar, p - pStar⟫_ℝ := by
      have hmin_r : t ≤ ⟪q - pStar, p - pStar⟫_ℝ / (‖p - pStar‖ ^ 2 + 1) := min_le_right _ _
      calc t * ‖p - pStar‖ ^ 2
          ≤ (⟪q - pStar, p - pStar⟫_ℝ / (‖p - pStar‖ ^ 2 + 1)) * ‖p - pStar‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hmin_r (sq_nonneg _)
        _ ≤ (⟪q - pStar, p - pStar⟫_ℝ / (‖p - pStar‖ ^ 2 + 1)) * (‖p - pStar‖ ^ 2 + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hpos.le (by positivity))
        _ = ⟪q - pStar, p - pStar⟫_ℝ := div_mul_cancel₀ _ (by positivity)
    linarith
  set δ : ℝ := ‖q - pStar‖ ^ 2
  have hδ : 0 < δ := by
    have hne : q - pStar ≠ 0 := fun h0 ↦ hq_not (by rw [sub_eq_zero.mp h0]; exact hpStarS)
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  let u : E := (e (q - pStar)).1
  let β : ℝ := (e (q - pStar)).2
  have hinner_id : ∀ p : WithLp 2 (E × ℝ),
      ⟪q - pStar, p⟫_ℝ = ⟪u, (e p).1⟫_ℝ + β * (e p).2 := fun p ↦ by
    rw [WithLp.prod_inner_apply]
    simp [u, β, e, mul_comm]
  have hineq_S : ∀ p ∈ S, ⟪u, p.1⟫_ℝ + β * p.2 ≤ β * (α + ε) - δ := by
    intro p hpS
    have h1 := hproj (e.symm p) (Set.mem_image_of_mem e.symm hpS)
    have h2 : ⟪q - pStar, e.symm p⟫_ℝ ≤ ⟪q - pStar, pStar⟫_ℝ := by
      rw [inner_sub_right] at h1; linarith
    have hsq : δ = ⟪q - pStar, q - pStar⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
    have h3 : ⟪q - pStar, pStar⟫_ℝ = ⟪q - pStar, q⟫_ℝ - δ := by
      rw [hsq, inner_sub_right]
      ring
    have he1 := hinner_id (e.symm p)
    have he2 := hinner_id q
    simp only [e.apply_symm_apply, q, inner_zero_right, zero_add] at he1 he2
    linarith
  have hβ_pos : 0 < β := by
    have h0 := hineq_S ((0 : E), α) hα_mem
    simp only [inner_zero_right, zero_add] at h0
    have hβε : δ ≤ β * ε := by linarith
    by_contra hβ_le
    push Not at hβ_le
    have : β * ε ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hβ_le hε.le
    linarith
  refine ⟨β⁻¹ • u, fun ξ hξK ↦ ?_⟩
  have hp_mem : (g ξ, ψ ξ) ∈ S := subset_convexHull ℝ _ (Set.mem_image_of_mem _ hξK)
  have hpt := hineq_S (g ξ, ψ ξ) hp_mem
  rw [real_inner_smul_right]
  have hmul : ⟪u, g ξ⟫_ℝ + β * ψ ξ ≤ β * (α + ε) - δ := by
    simpa [real_inner_comm (g ξ) u] using hpt
  have hlt : β * (β⁻¹ * ⟪g ξ, u⟫_ℝ + ψ ξ) < β * (α + ε) := by
    have hcomm : ⟪u, g ξ⟫_ℝ = ⟪g ξ, u⟫_ℝ := real_inner_comm (g ξ) u
    have hcalc : β * (β⁻¹ * ⟪g ξ, u⟫_ℝ + ψ ξ) = ⟪u, g ξ⟫_ℝ + β * ψ ξ := by
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hβ_pos.ne', one_mul, hcomm]
    linarith
  exact (mul_lt_mul_iff_right₀ hβ_pos).mp hlt

end DualSeparation

section BorelEquivalence

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Set `P_Borel(K, g)` of Borel probability measures `ν` on `↥K` satisfying
`∫_K g(ξ) dν(ξ) = 0`. -/
@[expose] def borelLagrangeMultipliers (K : Set F) [MeasurableSpace ↥K] (g : F → E) :
    Set (ProbabilityMeasure ↥K) :=
  {ν : ProbabilityMeasure ↥K | ∫ ξ : ↥K, g ξ.1 ∂(ν : Measure ↥K) = 0}

omit [FiniteDimensional ℝ E] in
@[simp]
lemma mem_borelLagrangeMultipliers_iff {K : Set F} [MeasurableSpace ↥K] {g : F → E}
    {ν : ProbabilityMeasure ↥K} :
    ν ∈ borelLagrangeMultipliers K g ↔ ∫ ξ : ↥K, g ξ.1 ∂(ν : Measure ↥K) = 0 := Iff.rfl

/-- Canonical embedding `ι(μ) = ∑_{ξ ∈ supp(μ)} μ(ξ) δ_ξ` of a discrete probability multiplier
`μ ∈ Λ_disc(K, g)` as a Borel probability measure on `↥K`. -/
def toBorelLagrangeMultiplier {K : Set F} [MeasurableSpace ↥K] {g : F → E}
    (μ : F →₀ ℝ) (hμ : μ ∈ discreteLagrangeMultipliers K g) : ProbabilityMeasure ↥K :=
  ⟨weightedDiracSum (fun ξ : ↥μ.support ↦ (⟨ξ.1, hμ.2.1 ξ.2⟩ : ↥K)) (fun ξ ↦ μ ξ.1),
    isProbabilityMeasure_weightedDiracSum _ (fun ξ ↦ hμ.1 ξ.1)
      ((Finset.sum_attach μ.support (fun x ↦ μ x)).trans hμ.2.2.1)⟩

omit [FiniteDimensional ℝ E] in
private lemma integral_toBorelLagrangeMultiplier' {K : Set F} [TopologicalSpace F]
    [MeasurableSpace ↥K] [OpensMeasurableSpace ↥K] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] [SecondCountableTopologyEither ↥K V]
    {g : F → E} (μ : F →₀ ℝ) (hμ : μ ∈ discreteLagrangeMultipliers K g)
    {h : ↥K → V} (hh : Continuous h) :
    ∫ ζ : ↥K, h ζ ∂((toBorelLagrangeMultiplier μ hμ : ProbabilityMeasure ↥K) : Measure ↥K) =
      ∑ ξ : ↥μ.support, μ ξ.1 • h ⟨ξ.1, hμ.2.1 ξ.2⟩ := by
  change ∫ ζ : ↥K, h ζ ∂weightedDiracSum
    (fun ξ : ↥μ.support ↦ (⟨ξ.1, hμ.2.1 ξ.2⟩ : ↥K)) (fun ξ ↦ μ ξ.1) = _
  exact integral_weightedDiracSum_of_nonneg'
    (fun ξ : ↥μ.support ↦ (⟨ξ.1, hμ.2.1 ξ.2⟩ : ↥K))
    (fun ξ : ↥μ.support ↦ hμ.1 ξ.1) hh.stronglyMeasurable

/-- **Proposition (Borel Equivalence), Part (1)**: `ι(μ) ∈ P_Borel(K, g)` and `ι` is injective on
`Λ_disc(K, g)`. -/
theorem toBorelLagrangeMultiplier_mem {K : Set F} [TopologicalSpace F] [MeasurableSpace ↥K]
    [OpensMeasurableSpace ↥K] {g : F → E} {μ : F →₀ ℝ}
    (hμ : μ ∈ discreteLagrangeMultipliers K g) (hg : ContinuousOn g K) :
    toBorelLagrangeMultiplier μ hμ ∈ borelLagrangeMultipliers K g := by
  rw [mem_borelLagrangeMultipliers_iff]
  have hg_cont : Continuous (fun ξ : ↥K ↦ g ξ.1) := continuousOn_iff_continuous_domRestrict.mp hg
  rw [integral_toBorelLagrangeMultiplier' μ hμ hg_cont]
  exact (Finset.sum_attach μ.support (fun x ↦ μ x • g x)).trans hμ.2.2.2

omit [FiniteDimensional ℝ E] in
theorem toBorelLagrangeMultiplier_injective {K : Set F}
    [MeasurableSpace ↥K] [MeasurableSingletonClass ↥K] {g : F → E}
    {μ₁ μ₂ : F →₀ ℝ} (h₁ : μ₁ ∈ discreteLagrangeMultipliers K g)
    (h₂ : μ₂ ∈ discreteLagrangeMultipliers K g)
    (heq : toBorelLagrangeMultiplier μ₁ h₁ = toBorelLagrangeMultiplier μ₂ h₂) :
    μ₁ = μ₂ := by
  have heval_pt : ∀ (μ : F →₀ ℝ) (hμ : μ ∈ discreteLagrangeMultipliers K g) (ζ : ↥K),
      ((toBorelLagrangeMultiplier μ hμ : ProbabilityMeasure ↥K) : Measure ↥K) {ζ} =
        ENNReal.ofReal (μ ζ.1) := by
    intro μ hμ ζ
    change weightedDiracSum (fun ξ : ↥μ.support ↦ (⟨ξ.1, hμ.2.1 ξ.2⟩ : ↥K))
      (fun ξ ↦ μ ξ.1) {ζ} = _
    rw [weightedDiracSum_apply_of_measurableSingleton]
    by_cases hζ : ζ.1 ∈ μ.support
    · rw [Finset.sum_eq_single ⟨ζ.1, hζ⟩]
      · simp
      · intro ξ _ hne
        have hne' : (⟨ξ.1, hμ.2.1 ξ.2⟩ : ↥K) ≠ ζ := fun h ↦
          hne (Subtype.ext (congrArg (Subtype.val : ↥K → F) h))
        rw [Set.indicator_of_notMem (by simpa using hne'), mul_zero]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))
    · rw [Finsupp.notMem_support_iff.mp hζ, ENNReal.ofReal_zero]
      refine Finset.sum_eq_zero fun ξ _ ↦ ?_
      have hne' : (⟨ξ.1, hμ.2.1 ξ.2⟩ : ↥K) ≠ ζ := fun h ↦
        hζ (by rw [← congrArg Subtype.val h]; exact ξ.2)
      rw [Set.indicator_of_notMem (by simpa using hne'), mul_zero]
  ext x
  by_cases hxK : x ∈ K
  · have h := congrArg (fun ν : ProbabilityMeasure ↥K ↦ (ν : Measure ↥K) {⟨x, hxK⟩}) heq
    rw [heval_pt μ₁ h₁ ⟨x, hxK⟩, heval_pt μ₂ h₂ ⟨x, hxK⟩] at h
    have henn := congrArg ENNReal.toReal h
    simpa [ENNReal.toReal_ofReal (h₁.1 x), ENNReal.toReal_ofReal (h₂.1 x)] using henn
  · have hx1 : x ∉ μ₁.support := fun h ↦ hxK (h₁.2.1 h)
    have hx2 : x ∉ μ₂.support := fun h ↦ hxK (h₂.2.1 h)
    rw [Finsupp.notMem_support_iff.mp hx1, Finsupp.notMem_support_iff.mp hx2]

omit [FiniteDimensional ℝ E] in
/-- Nearest-point separation for `0 ∉ C` when `C` is nonempty, compact, and convex in `E`. -/
private lemma exists_inner_pos_of_zero_notMem_compact_convex {C : Set E}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C) (h0 : (0 : E) ∉ C) :
    ∃ pStar ∈ C, 0 < ‖pStar‖ ^ 2 ∧ ∀ p ∈ C, ‖pStar‖ ^ 2 ≤ ⟪pStar, p⟫_ℝ := by
  have hdist_cont : ContinuousOn (fun p : E ↦ dist (0 : E) p) C :=
    (continuous_dist.comp (continuous_const.prodMk continuous_id)).continuousOn
  obtain ⟨pStar, hpStarC, hpStar_min⟩ := hC_comp.exists_isMinOn hC_ne hdist_cont
  have hpStar_ne : pStar ≠ 0 := fun h ↦ h0 (h ▸ hpStarC)
  have hnorm_pos : 0 < ‖pStar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hpStar_ne)
  refine ⟨pStar, hpStarC, hnorm_pos, fun p hpC ↦ ?_⟩
  have hball : ∀ t : ℝ, 0 < t → t ≤ 1 →
      2 * ⟪pStar, pStar - p⟫_ℝ ≤ t * ‖p - pStar‖ ^ 2 := by
    intro t ht0 ht1
    have hconv_mem : pStar + t • (p - pStar) ∈ C := by
      have heq : pStar + t • (p - pStar) = (1 - t) • pStar + t • p := by
        rw [smul_sub, sub_smul, one_smul]; abel
      rw [heq]
      exact hC_conv hpStarC hpC (by linarith) ht0.le (by ring)
    have hmin := hpStar_min hconv_mem
    change dist (0 : E) pStar ≤ dist (0 : E) (pStar + t • (p - pStar)) at hmin
    have hsq : ‖pStar‖ ^ 2 ≤ ‖pStar + t • (p - pStar)‖ ^ 2 := by
      simpa [dist_zero_left] using pow_le_pow_left₀ dist_nonneg hmin 2
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht0.le, real_inner_smul_right] at hsq
    have hcomm : ⟪pStar, p - pStar⟫_ℝ = -⟪pStar, pStar - p⟫_ℝ := by
      rw [inner_sub_right, inner_sub_right]; ring
    have hdiv : 0 ≤ -2 * ⟪pStar, pStar - p⟫_ℝ + t * ‖p - pStar‖ ^ 2 := by nlinarith [ht0]
    linarith
  have hproj : ⟪pStar, pStar - p⟫_ℝ ≤ 0 := by
    by_contra hpos
    push Not at hpos
    set t : ℝ := min 1 (⟪pStar, pStar - p⟫_ℝ / (‖p - pStar‖ ^ 2 + 1))
    have ht0 : 0 < t := lt_min zero_lt_one (div_pos hpos (by positivity))
    have hle := hball t ht0 (min_le_left _ _)
    have ht_le : t * ‖p - pStar‖ ^ 2 ≤ ⟪pStar, pStar - p⟫_ℝ := by
      have hmin_r : t ≤ ⟪pStar, pStar - p⟫_ℝ / (‖p - pStar‖ ^ 2 + 1) := min_le_right _ _
      calc t * ‖p - pStar‖ ^ 2
          ≤ (⟪pStar, pStar - p⟫_ℝ / (‖p - pStar‖ ^ 2 + 1)) * ‖p - pStar‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hmin_r (sq_nonneg _)
        _ ≤ (⟪pStar, pStar - p⟫_ℝ / (‖p - pStar‖ ^ 2 + 1)) * (‖p - pStar‖ ^ 2 + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hpos.le (by positivity))
        _ = ⟪pStar, pStar - p⟫_ℝ := div_mul_cancel₀ _ (by positivity)
    linarith
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at hproj
  linarith

/-- **Proposition (Borel Equivalence), Part (2)**: `Λ_{≤ n+1}(K, g)` is a singleton iff
`P_Borel(K, g)` is a singleton, and in that case the unique Borel multiplier is `ι(μ₀)`. -/
theorem boundedLagrangeMultipliers_eq_singleton_iff_borel {K : Set F} [TopologicalSpace F]
    [T2Space F] [TopologicalSpace.MetrizableSpace ↥K] [MeasurableSpace ↥K] [BorelSpace ↥K]
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) {g : F → E} (hg : ContinuousOn g K)
    (μ₀ : F →₀ ℝ) :
    boundedLagrangeMultipliers K g = {μ₀} ↔
      ∃ hμ₀ : μ₀ ∈ discreteLagrangeMultipliers K g,
        borelLagrangeMultipliers K g = {toBorelLagrangeMultiplier μ₀ hμ₀} := by
  classical
  let : MetricSpace ↥K := TopologicalSpace.metrizableSpaceMetric ↥K
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK_comp
  have hg_cont : Continuous (fun ξ : ↥K ↦ g ξ.1) := continuousOn_iff_continuous_domRestrict.mp hg
  constructor
  · intro hsing
    have hμ₀_bnd : μ₀ ∈ boundedLagrangeMultipliers K g := by
      rw [hsing]; exact Set.mem_singleton μ₀
    have hμ₀_disc : μ₀ ∈ discreteLagrangeMultipliers K g := hμ₀_bnd.1
    refine ⟨hμ₀_disc, ?_⟩
    have hdisc_sing : discreteLagrangeMultipliers K g = {μ₀} :=
      (discreteLagrangeMultipliers_eq_singleton_iff_bounded μ₀).mpr hsing
    ext ν
    constructor
    · intro hν
      rw [Set.mem_singleton_iff]
      have hint_eq : ∀ ψ : C(↥K, ℝ),
          ∫ ξ : ↥K, ψ ξ ∂(ν : Measure ↥K) =
          ∫ ξ : ↥K, ψ ξ ∂((toBorelLagrangeMultiplier μ₀ hμ₀_disc : ProbabilityMeasure ↥K) :
            Measure ↥K) := by
        have hle_all : ∀ ψ : C(↥K, ℝ),
            ∫ ξ : ↥K, ψ ξ ∂(ν : Measure ↥K) ≤
            ∫ ξ : ↥K, ψ ξ ∂((toBorelLagrangeMultiplier μ₀ hμ₀_disc : ProbabilityMeasure ↥K) :
              Measure ↥K) := by
          intro ψ
          let ψ_ext : F → ℝ := fun ξ ↦ if h : ξ ∈ K then ψ ⟨ξ, h⟩ else 0
          have hψ_ext_eq : ∀ (ξ : F) (hξ : ξ ∈ K), ψ_ext ξ = ψ ⟨ξ, hξ⟩ := fun ξ hξ ↦ by
            dsimp [ψ_ext]
            split_ifs
            rfl
          have hψ_cont : ContinuousOn ψ_ext K := by
            rw [continuousOn_iff_continuous_domRestrict]
            refine ψ.continuous.congr fun ξ ↦ ?_
            exact (hψ_ext_eq ξ.1 ξ.2).symm
          have hα_eq : lagrangeMultiplierSup K g ψ_ext =
              ∫ ξ : ↥K, ψ ξ ∂((toBorelLagrangeMultiplier μ₀ hμ₀_disc : ProbabilityMeasure ↥K) :
                Measure ↥K) := by
            rw [lagrangeMultiplierSup_def, hdisc_sing, Set.image_singleton, csSup_singleton,
              integral_toBorelLagrangeMultiplier' μ₀ hμ₀_disc ψ.continuous]
            calc ∑ ξ ∈ μ₀.support, μ₀ ξ * ψ_ext ξ
                = ∑ ξ : ↥μ₀.support, μ₀ ξ.1 * ψ_ext ξ.1 :=
                  (Finset.sum_attach μ₀.support (fun x ↦ μ₀ x * ψ_ext x)).symm
              _ = ∑ ξ : ↥μ₀.support, μ₀ ξ.1 • ψ ⟨ξ.1, hμ₀_disc.2.1 ξ.2⟩ := by
                  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
                  rw [smul_eq_mul, hψ_ext_eq ξ.1 (hμ₀_disc.2.1 ξ.2)]
          have hg_int : Integrable (fun ξ : ↥K ↦ g ξ.1) (ν : Measure ↥K) :=
            hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          have hψ_int : Integrable (fun ξ : ↥K ↦ ψ ξ) (ν : Measure ↥K) :=
            ψ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          obtain ⟨d, hd⟩ := exists_inner_add_lt_lagrangeMultiplierSup_add hK_ne hK_comp hg
            hψ_cont ⟨μ₀, hμ₀_disc⟩ hε
          have hinner_int : Integrable (fun ξ : ↥K ↦ ⟪g ξ.1, d⟫_ℝ) (ν : Measure ↥K) := by
            have heq : (fun ξ : ↥K ↦ ⟪g ξ.1, d⟫_ℝ) = fun ξ : ↥K ↦ (innerSL ℝ d) (g ξ.1) := by
              ext ξ; rw [innerSL_apply_apply, real_inner_comm]
            rw [heq]
            exact (innerSL ℝ d).integrable_comp hg_int
          have hinner_zero : ∫ ξ : ↥K, ⟪g ξ.1, d⟫_ℝ ∂(ν : Measure ↥K) = 0 := by
            have heq : (fun ξ : ↥K ↦ ⟪g ξ.1, d⟫_ℝ) = fun ξ : ↥K ↦ (innerSL ℝ d) (g ξ.1) := by
              ext ξ; rw [innerSL_apply_apply, real_inner_comm]
            rw [heq, ContinuousLinearMap.integral_comp_comm _ hg_int,
              mem_borelLagrangeMultipliers_iff.mp hν, map_zero]
          have hbound : ∀ ξ : ↥K, ⟪g ξ.1, d⟫_ℝ + ψ ξ ≤ lagrangeMultiplierSup K g ψ_ext + ε := by
            intro ξ
            have hpt := hd ξ.1 ξ.2
            have hdif := hψ_ext_eq ξ.1 ξ.2
            linarith
          have hmono := integral_mono_ae (hinner_int.add hψ_int) (integrable_const _)
            (ae_of_all _ hbound)
          simp only [Pi.add_apply] at hmono
          rw [integral_add hinner_int hψ_int, hinner_zero, zero_add, integral_const,
            measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, hα_eq] at hmono
          exact hmono
        intro ψ
        refine le_antisymm (hle_all ψ) ?_
        have hneg := hle_all (-ψ)
        simp only [ContinuousMap.neg_apply, integral_neg, neg_le_neg_iff] at hneg
        exact hneg
      have htendsto : Tendsto (fun _ : ℕ ↦ ν) atTop
          (𝓝 (toBorelLagrangeMultiplier μ₀ hμ₀_disc)) := by
        rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
        intro f
        change Tendsto (fun _ : ℕ ↦ ∫ ξ : ↥K, f.toContinuousMap ξ ∂(ν : Measure ↥K)) atTop
          (𝓝 (∫ ξ : ↥K, f.toContinuousMap ξ ∂((toBorelLagrangeMultiplier μ₀ hμ₀_disc :
            ProbabilityMeasure ↥K) : Measure ↥K)))
        rw [hint_eq f.toContinuousMap]
        exact tendsto_const_nhds
      exact tendsto_nhds_unique tendsto_const_nhds htendsto
    · intro hν
      rw [Set.mem_singleton_iff] at hν
      rw [hν]
      exact toBorelLagrangeMultiplier_mem hμ₀_disc hg
  · rintro ⟨hμ₀, hborel⟩
    have hν₀_mem : toBorelLagrangeMultiplier μ₀ hμ₀ ∈ borelLagrangeMultipliers K g :=
      toBorelLagrangeMultiplier_mem hμ₀ hg
    set C : Set E := convexHull ℝ (g '' K)
    obtain ⟨hC_ne, hC_comp, hC_conv⟩ := isCompact_convexHull_image hK_ne hK_comp hg
    have h0_mem : (0 : E) ∈ C := by
      by_contra h0_not
      obtain ⟨pStar, _, hnorm_pos, hpStar_le⟩ :=
        exists_inner_pos_of_zero_notMem_compact_convex hC_ne hC_comp hC_conv h0_not
      let ν₀ : ProbabilityMeasure ↥K := toBorelLagrangeMultiplier μ₀ hμ₀
      have hg_int : Integrable (fun ξ : ↥K ↦ g ξ.1) (ν₀ : Measure ↥K) :=
        hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hinner_zero : ∫ ξ : ↥K, ⟪pStar, g ξ.1⟫_ℝ ∂(ν₀ : Measure ↥K) = 0 := by
        have heq : (fun ξ : ↥K ↦ ⟪pStar, g ξ.1⟫_ℝ) = fun ξ : ↥K ↦ (innerSL ℝ pStar) (g ξ.1) := by
          ext ξ; rw [innerSL_apply_apply]
        rw [heq, ContinuousLinearMap.integral_comp_comm _ hg_int,
          mem_borelLagrangeMultipliers_iff.mp hν₀_mem, map_zero]
      have hinner_int : Integrable (fun ξ : ↥K ↦ ⟪pStar, g ξ.1⟫_ℝ) (ν₀ : Measure ↥K) := by
        have heq : (fun ξ : ↥K ↦ ⟪pStar, g ξ.1⟫_ℝ) = fun ξ : ↥K ↦ (innerSL ℝ pStar) (g ξ.1) := by
          ext ξ; rw [innerSL_apply_apply]
        rw [heq]
        exact (innerSL ℝ pStar).integrable_comp hg_int
      have hle_pt : ∀ ξ : ↥K, ‖pStar‖ ^ 2 ≤ ⟪pStar, g ξ.1⟫_ℝ := fun ξ ↦
        hpStar_le (g ξ.1) (subset_convexHull ℝ (g '' K) (Set.mem_image_of_mem g ξ.2))
      have hmono := integral_mono_ae (integrable_const _) hinner_int (ae_of_all _ hle_pt)
      rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
        hinner_zero] at hmono
      linarith
    obtain ⟨k, hk1, hk2, lam, ξ, hlam, hsum, hξK, hgsum⟩ :=
      mem_convexHull_image_eq_sum_card_le h0_mem
    let μ₁ : F →₀ ℝ := ∑ i : Fin k, Finsupp.single (ξ i) (lam i)
    have hμ₁_bnd : μ₁ ∈ boundedLagrangeMultipliers K g :=
      mem_boundedLagrangeMultipliers_iff_exists_sum.mpr
        ⟨k, hk1, hk2, lam, ξ, hlam, hsum, hξK, hgsum, rfl⟩
    have hμ₁_eq : toBorelLagrangeMultiplier μ₁ hμ₁_bnd.1 = toBorelLagrangeMultiplier μ₀ hμ₀ := by
      have hm1 : toBorelLagrangeMultiplier μ₁ hμ₁_bnd.1 ∈ borelLagrangeMultipliers K g :=
        toBorelLagrangeMultiplier_mem hμ₁_bnd.1 hg
      rwa [hborel, Set.mem_singleton_iff] at hm1
    have hμ₁_eq_μ₀ : μ₁ = μ₀ :=
      toBorelLagrangeMultiplier_injective hμ₁_bnd.1 hμ₀ hμ₁_eq
    have hμ₀_bnd : μ₀ ∈ boundedLagrangeMultipliers K g := hμ₁_eq_μ₀ ▸ hμ₁_bnd
    ext μ
    constructor
    · intro hμ
      have hm : toBorelLagrangeMultiplier μ hμ.1 ∈ borelLagrangeMultipliers K g :=
        toBorelLagrangeMultiplier_mem hμ.1 hg
      rw [hborel, Set.mem_singleton_iff] at hm
      exact toBorelLagrangeMultiplier_injective hμ.1 hμ₀ hm
    · intro hμ
      rw [Set.mem_singleton_iff] at hμ
      rwa [hμ]

end BorelEquivalence

end PaperLib.Optimization.Minimax

end
