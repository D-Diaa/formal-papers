/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Nonparametric.GammaGraphDimension.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Revealing-Subset Counterexample Separating $\gamma$-Graph Dimension from Learnability

This module constructs the ternary set encoding and the $[0, 1]$-valued revealing-subset
regression class $\mathcal{H}_{\mathrm{rev}} \subseteq [0, 1]^{\mathbb{N}}$, proving:

1. $\mathrm{Gdim}_\gamma(\mathcal{H}_{\mathrm{rev}}) = \infty$ for all $\gamma < 3/4$ while
   $\mathrm{DSdim}_\gamma(\mathcal{H}_{\mathrm{rev}}) = 1$ for all $\gamma \in [0, 3/4)$;
2. $\mathcal{H}_{\mathrm{rev}}$ is realizable PAC learnable (by a deterministic, proper,
   jointly measurable learner $A_{\mathrm{rev}}^{(m)}$) under both absolute and squared losses;
3. consequently, finiteness of $\gamma$-graph dimension for all $\gamma > 0$ is **not**
   necessary for realizable regression PAC learnability over $[0, 1]$.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.Statistics.ternarySetCode`, `PaperLib.Statistics.ternarySetCodeI`,
  `PaperLib.Statistics.ternaryCodeRange`: ternary encoding of finite subsets of $\mathbb{N}$
  into `[0, 1]`.
* `PaperLib.Statistics.revealingHypothesis`, `PaperLib.Statistics.revealingClass`: the
  $[0, 1]$-valued revealing-subset regression class $\mathcal{H}_{\mathrm{rev}}$.
* `PaperLib.Statistics.revealingLearner`: deterministic proper jointly measurable realizable
  PAC learner $A_{\mathrm{rev}}^{(m)}$ for $\mathcal{H}_{\mathrm{rev}}$.

## Main results

* `PaperLib.Statistics.three_fourths_le_ternarySetCode`,
  `PaperLib.Statistics.ternarySetCode_lt_seven_eighths`,
  `PaperLib.Statistics.ternarySetCode_injective`: bounds and injectivity of the ternary set
  encoding.
* `PaperLib.Statistics.gammaGraphDim_revealingClass_eq_top`,
  `PaperLib.Statistics.gammaDSDim_revealingClass_eq_one`: scale-sensitive separation
  $\mathrm{DSdim}_\gamma(\mathcal{H}_{\mathrm{rev}}) = 1 < \infty =
  \mathrm{Gdim}_\gamma(\mathcal{H}_{\mathrm{rev}})$ for $\gamma \in [0, 3/4)$.
* `PaperLib.Statistics.revealingLearner_mem`, `PaperLib.Statistics.measurable_revealingLearner`,
  `PaperLib.Statistics.isRealizablePACLearner_revealingLearner`: properness, joint
  measurability, and sample-complexity bound $m \ge \max(1, \lceil \ln(1/\delta)/\varepsilon
  \rceil)$ for $A_{\mathrm{rev}}^{(m)}$.
* `PaperLib.Statistics.exists_realizablePACLearnable_infinite_gammaGraphDim`,
  `PaperLib.Statistics.not_forall_realizablePACLearnable_finite_gammaGraphDim`: refutation of
  the $\gamma$-graph dimension characterization for realizable regression PAC learnability.

## References

* A. Daniely and S. Shalev-Shwartz, *Optimal learners for multiclass problems*, Proc. 27th
  Conference on Learning Theory (COLT 2014), PMLR **35**, 287–316.
* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*, Cambridge University Press, 2014, `doi:10.1017/CBO9781107298019`,
  `ISBN 978-1-107-05713-5`.

## Tags

revealing subset class, graph dimension, DS dimension, realizable PAC learning, counterexample
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal unitInterval

namespace PaperLib.Statistics

section Counterexample

/-- Ternary set encoding $\mathrm{code}(B) = \frac{3}{4} + \frac{1}{4}\sum_{k \in B} 3^{-(k+1)}$
for finite $B \subset \mathbb{N}$. -/
@[expose] def ternarySetCode (B : Finset ℕ) : ℝ :=
  3 / 4 + (1 / 4 : ℝ) * ∑ k ∈ B, (1 / 3 : ℝ) ^ (k + 1)

/-- Unfolding lemma for `PaperLib.Statistics.ternarySetCode`. -/
theorem ternarySetCode_def (B : Finset ℕ) :
    ternarySetCode B = 3 / 4 + (1 / 4 : ℝ) * ∑ k ∈ B, (1 / 3 : ℝ) ^ (k + 1) :=
  rfl

/-- Lower bound $\frac{3}{4} \le \mathrm{code}(B)$. -/
theorem three_fourths_le_ternarySetCode (B : Finset ℕ) : 3 / 4 ≤ ternarySetCode B := by
  rw [ternarySetCode_def]
  have hsum : 0 ≤ ∑ k ∈ B, (1 / 3 : ℝ) ^ (k + 1) :=
    Finset.sum_nonneg fun k _ ↦ by positivity
  linarith

private lemma sum_one_third_range (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 / 3 : ℝ) ^ (k + 1) = (1 - (1 / 3 : ℝ) ^ N) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- Upper bound $\mathrm{code}(B) < \frac{7}{8}$. -/
theorem ternarySetCode_lt_seven_eighths (B : Finset ℕ) : ternarySetCode B < 7 / 8 := by
  let N : ℕ := B.sup id + 1
  have hsub : B ⊆ Finset.range N := fun k hk ↦ by
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
  have hsum_le : ∑ k ∈ B, (1 / 3 : ℝ) ^ (k + 1) ≤ ∑ k ∈ Finset.range N, (1 / 3 : ℝ) ^ (k + 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  rw [sum_one_third_range] at hsum_le
  have hpow_pos : (0 : ℝ) < (1 / 3 : ℝ) ^ N := by positivity
  have hlt : ∑ k ∈ B, (1 / 3 : ℝ) ^ (k + 1) < 1 / 2 := by linarith
  rw [ternarySetCode_def]
  linarith

/-- Every ternary set code lies in `unitInterval`. -/
theorem ternarySetCode_mem_unitInterval (B : Finset ℕ) : ternarySetCode B ∈ I :=
  ⟨by linarith [three_fourths_le_ternarySetCode B],
    by linarith [ternarySetCode_lt_seven_eighths B]⟩

/-- Every ternary set code is nonzero. -/
theorem ternarySetCode_ne_zero (B : Finset ℕ) : ternarySetCode B ≠ 0 := by
  linarith [three_fourths_le_ternarySetCode B]

private lemma sum_one_third_tail (k0 M : ℕ) (hkM : k0 + 1 ≤ M) :
    ∑ k ∈ Finset.Ico (k0 + 1) M, (1 / 3 : ℝ) ^ (k + 1) =
      ((1 / 3 : ℝ) ^ (k0 + 1) - (1 / 3 : ℝ) ^ M) / 2 := by
  have hrange : Finset.Ico (k0 + 1) M ∪ Finset.range (k0 + 1) = Finset.range M := by
    ext k
    simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_range]
    omega
  have hdisj : Disjoint (Finset.Ico (k0 + 1) M) (Finset.range (k0 + 1)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Ico] at hk1
    simp only [Finset.mem_range] at hk2
    omega
  have hsum := Finset.sum_union hdisj (f := fun k ↦ (1 / 3 : ℝ) ^ (k + 1))
  rw [hrange, sum_one_third_range, sum_one_third_range] at hsum
  linarith

/-- Injectivity of the ternary set encoding $B \mapsto \mathrm{code}(B)$ on `Finset ℕ`. -/
theorem ternarySetCode_injective : Function.Injective ternarySetCode := by
  intro B1 B2 hEq
  by_contra hne
  have hsymm_ne : (symmDiff B1 B2).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    exact hne (Finset.symmDiff_eq_empty.mp h0)
  let k0 : ℕ := (symmDiff B1 B2).min' hsymm_ne
  have hk0_mem : k0 ∈ symmDiff B1 B2 := Finset.min'_mem _ hsymm_ne
  have hdiff_pos : ∀ {A C : Finset ℕ} (hAC : A ≠ C),
      (symmDiff A C).min' (Finset.nonempty_iff_ne_empty.mpr
        (mt Finset.symmDiff_eq_empty.mp hAC)) ∈ A \ C →
      ternarySetCode C < ternarySetCode A := by
    intro A C hAC hk_in
    let m0 := (symmDiff A C).min' (Finset.nonempty_iff_ne_empty.mpr
      (mt Finset.symmDiff_eq_empty.mp hAC))
    have hm0_A : m0 ∈ A := (Finset.mem_sdiff.mp hk_in).1
    have hm0_C : m0 ∉ C := (Finset.mem_sdiff.mp hk_in).2
    have hagree : ∀ k, k < m0 → (k ∈ A ↔ k ∈ C) := by
      intro k hklt
      by_contra hiff
      have hmem : k ∈ symmDiff A C := by
        rw [Finset.mem_symmDiff]
        tauto
      exact (Nat.not_lt_of_le (Finset.min'_le _ k hmem)) hklt
    let M : ℕ := max (m0 + 1) (C.sup id + 1)
    have hm0M : m0 + 1 ≤ M := le_max_left _ _
    have hsplitA : ∑ k ∈ A, (1 / 3 : ℝ) ^ (k + 1) =
        ∑ k ∈ A.filter (· < m0), (1 / 3 : ℝ) ^ (k + 1) +
        (1 / 3 : ℝ) ^ (m0 + 1) +
        ∑ k ∈ A.filter (m0 < ·), (1 / 3 : ℝ) ^ (k + 1) := by
      have h1 := Finset.sum_filter_add_sum_filter_not A (· < m0) (fun k ↦ (1 / 3 : ℝ) ^ (k + 1))
      have h2 : A.filter (fun k ↦ ¬ k < m0) = insert m0 (A.filter (m0 < ·)) := by
        ext k
        simp only [Finset.mem_filter, not_lt, Finset.mem_insert]
        constructor
        · intro ⟨hkA, hkge⟩
          rcases eq_or_lt_of_le hkge with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hkA, hlt⟩
        · rintro (rfl | ⟨hkA, hlt⟩)
          · exact ⟨hm0_A, le_rfl⟩
          · exact ⟨hkA, hlt.le⟩
      have hm0_not : m0 ∉ A.filter (m0 < ·) := by simp
      rw [← h1, h2, Finset.sum_insert hm0_not]
      ring
    have hsplitC : ∑ k ∈ C, (1 / 3 : ℝ) ^ (k + 1) =
        ∑ k ∈ C.filter (· < m0), (1 / 3 : ℝ) ^ (k + 1) +
        ∑ k ∈ C.filter (m0 < ·), (1 / 3 : ℝ) ^ (k + 1) := by
      have h1 := Finset.sum_filter_add_sum_filter_not C (· < m0) (fun k ↦ (1 / 3 : ℝ) ^ (k + 1))
      have h2 : C.filter (fun k ↦ ¬ k < m0) = C.filter (m0 < ·) := by
        ext k
        simp only [Finset.mem_filter, not_lt]
        constructor
        · intro ⟨hkC, hkge⟩
          exact ⟨hkC, lt_of_le_of_ne hkge (by rintro rfl; exact hm0_C hkC)⟩
        · intro ⟨hkC, hlt⟩
          exact ⟨hkC, hlt.le⟩
      rw [← h1, h2]
    have hfilter_eq : A.filter (· < m0) = C.filter (· < m0) := by
      ext k
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hA, hlt⟩ ↦ ⟨(hagree k hlt).mp hA, hlt⟩,
        fun ⟨hC, hlt⟩ ↦ ⟨(hagree k hlt).mpr hC, hlt⟩⟩
    have hC_tail_sub : C.filter (m0 < ·) ⊆ Finset.Ico (m0 + 1) M := fun k hk ↦ by
      simp only [Finset.mem_filter] at hk
      rw [Finset.mem_Ico]
      exact ⟨hk.2, lt_of_le_of_lt (Finset.le_sup (f := id) hk.1)
        (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))⟩
    have hC_tail_le : ∑ k ∈ C.filter (m0 < ·), (1 / 3 : ℝ) ^ (k + 1) ≤
        ((1 / 3 : ℝ) ^ (m0 + 1) - (1 / 3 : ℝ) ^ M) / 2 := by
      rw [← sum_one_third_tail m0 M hm0M]
      exact Finset.sum_le_sum_of_subset_of_nonneg hC_tail_sub fun _ _ _ ↦ by positivity
    have hA_tail_nonneg : 0 ≤ ∑ k ∈ A.filter (m0 < ·), (1 / 3 : ℝ) ^ (k + 1) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hpowM : (0 : ℝ) < (1 / 3 : ℝ) ^ M := by positivity
    have hpow_m0 : (0 : ℝ) < (1 / 3 : ℝ) ^ (m0 + 1) := by positivity
    rw [ternarySetCode_def, ternarySetCode_def, hsplitA, hsplitC, hfilter_eq]
    linarith
  rcases Finset.mem_symmDiff.mp hk0_mem with h12 | h21
  · exact (hdiff_pos hne (by simpa [k0] using h12)).ne' hEq
  · exact (hdiff_pos (Ne.symm hne) (by
      simpa [k0, symmDiff_comm B2 B1] using h21)).ne hEq

/-- The ternary set encoding valued in `unitInterval`. -/
@[expose] def ternarySetCodeI (B : Finset ℕ) : I :=
  ⟨ternarySetCode B, ternarySetCode_mem_unitInterval B⟩

/-- Coercion of `PaperLib.Statistics.ternarySetCodeI` to `ℝ`. -/
@[simp] theorem ternarySetCodeI_coe (B : Finset ℕ) :
    (ternarySetCodeI B : ℝ) = ternarySetCode B :=
  rfl

/-- Injectivity of `PaperLib.Statistics.ternarySetCodeI`. -/
theorem ternarySetCodeI_injective : Function.Injective ternarySetCodeI :=
  fun _ _ h ↦ ternarySetCode_injective (congrArg Subtype.val h)

/-- Nonvanishing of `PaperLib.Statistics.ternarySetCodeI`. -/
theorem ternarySetCodeI_ne_zero (B : Finset ℕ) : ternarySetCodeI B ≠ 0 :=
  fun h ↦ ternarySetCode_ne_zero B (congrArg Subtype.val h)

/-- Hypothesis $h_B : \mathbb{N} \to [0, 1]$ of the revealing-subset regression class. -/
@[expose] def revealingHypothesis (B : Finset ℕ) (x : ℕ) : I :=
  if x ∈ B then ternarySetCodeI B else 0

/-- Evaluation of `PaperLib.Statistics.revealingHypothesis` on $x \in B$. -/
@[simp] theorem revealingHypothesis_of_mem {B : Finset ℕ} {x : ℕ} (hx : x ∈ B) :
    revealingHypothesis B x = ternarySetCodeI B := by
  simp [revealingHypothesis, hx]

/-- Evaluation of `PaperLib.Statistics.revealingHypothesis` on $x \notin B$. -/
@[simp] theorem revealingHypothesis_of_notMem {B : Finset ℕ} {x : ℕ} (hx : x ∉ B) :
    revealingHypothesis B x = 0 := by
  simp [revealingHypothesis, hx]

/-- The $[0, 1]$-valued revealing-subset regression class $\mathcal{H}_{\mathrm{rev}} =
\{h_B : B \subset \mathbb{N}\ \text{finite}\}$. -/
@[expose] def revealingClass : Set (ℕ → I) :=
  Set.range revealingHypothesis

/-- Countability of `PaperLib.Statistics.revealingClass`. -/
theorem countable_revealingClass : revealingClass.Countable :=
  Set.countable_range revealingHypothesis

/-- For every $\gamma < \frac{3}{4}$, every finite subset $W \subset \mathbb{N}$ is
$\gamma$-graph shattered by $\mathcal{H}_{\mathrm{rev}}$ with witness $f \equiv 0$. -/
theorem gammaGraphShatters_revealingClass_of_lt {γ : ℝ} (hγ : γ < 3 / 4)
    {W : Set ℕ} (hW : W.Finite) :
    GammaGraphShatters revealingClass γ W := by
  refine ⟨fun _ ↦ 0, fun B hBW ↦ ?_⟩
  let Bf : Finset ℕ := (hW.subset hBW).toFinset
  have hBf : (Bf : Set ℕ) = B := Set.Finite.coe_toFinset _
  refine ⟨revealingHypothesis Bf, ⟨Bf, rfl⟩, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hxBf : x ∉ Bf := fun h ↦ hx.2 (hBf ▸ Finset.mem_coe.mpr h)
    simp [hxBf]
  · have hxBf : x ∈ Bf := Finset.mem_coe.mp (hBf.symm ▸ hx)
    simp only [revealingHypothesis_of_mem hxBf, ternarySetCodeI_coe, Set.Icc.coe_zero, sub_zero]
    rw [abs_of_nonneg (by linarith [three_fourths_le_ternarySetCode Bf])]
    linarith [three_fourths_le_ternarySetCode Bf]

/-- For every $\gamma < \frac{3}{4}$, $\mathrm{Gdim}_\gamma(\mathcal{H}_{\mathrm{rev}}) =
\infty$. -/
theorem gammaGraphDim_revealingClass_eq_top {γ : ℝ} (hγ : γ < 3 / 4) :
    gammaGraphDim revealingClass γ = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt fun a ha ↦ ?_
  lift a to ℕ using ha.ne
  let W : Finset ℕ := Finset.range (a + 1)
  have hW : GammaGraphShatters revealingClass γ (W : Set ℕ) :=
    gammaGraphShatters_revealingClass_of_lt hγ W.finite_toSet
  have hcard : ((a + 1 : ℕ) : ℕ∞) ≤ gammaGraphDim revealingClass γ := by
    simpa [W] using le_gammaGraphDim_of_shatters hW
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self a) hcard

/-- For every $\gamma \in [0, \frac{3}{4})$, $\mathrm{DSdim}_\gamma(\mathcal{H}_{\mathrm{rev}})
= 1$. -/
theorem gammaDSDim_revealingClass_eq_one {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ < 3 / 4) :
    gammaDSDim revealingClass γ = 1 := by
  have hge : 1 ≤ gammaDSDim revealingClass γ := by
    let W : Finset ℕ := {0}
    let g0 : W → I := fun x ↦ revealingHypothesis ∅ x.1
    let g1 : W → I := fun x ↦ revealingHypothesis {0} x.1
    let P : Finset (W → I) := {g0, g1}
    have hP : IsGammaPseudoCube γ W P := by
      refine ⟨⟨g0, Finset.mem_insert_self _ _⟩, fun g hg x ↦ ?_⟩
      have hx0 : x.1 = 0 := Finset.mem_singleton.mp x.2
      have hx_sub : x = ⟨0, Finset.mem_singleton_self 0⟩ := Subtype.ext hx0
      have hgap : γ < |(g1 x : ℝ) - g0 x| := by
        subst hx_sub
        simp only [g1, g0, revealingHypothesis_of_mem (Finset.mem_singleton_self 0),
          revealingHypothesis_of_notMem (Finset.notMem_empty 0), ternarySetCodeI_coe,
          Set.Icc.coe_zero, sub_zero]
        have hpos : 0 ≤ ternarySetCode {0} := by linarith [three_fourths_le_ternarySetCode {0}]
        rw [abs_of_nonneg hpos]
        linarith [three_fourths_le_ternarySetCode {0}]
      rcases Finset.mem_insert.mp hg with rfl | hg1
      · refine ⟨g1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), fun y hy ↦ ?_, hgap⟩
        have hy0 : y.1 = 0 := Finset.mem_singleton.mp y.2
        exact False.elim (hy (Subtype.ext (hy0.trans hx0.symm)))
      · rw [Finset.mem_singleton.mp hg1]
        refine ⟨g0, Finset.mem_insert_self _ _, fun y hy ↦ ?_, by simpa [abs_sub_comm] using hgap⟩
        have hy0 : y.1 = 0 := Finset.mem_singleton.mp y.2
        exact False.elim (hy (Subtype.ext (hy0.trans hx0.symm)))
    have hshat : GammaDSShatters revealingClass γ W := by
      refine ⟨P, hP, fun g hg ↦ ?_⟩
      rcases Finset.mem_coe.mp hg |> Finset.mem_insert.mp with rfl | hg1
      · exact ⟨revealingHypothesis ∅, ⟨∅, rfl⟩, rfl⟩
      · rw [Finset.mem_singleton.mp hg1]
        exact ⟨revealingHypothesis {0}, ⟨{0}, rfl⟩, rfl⟩
    simpa [W] using le_gammaDSDim_of_shatters hshat
  have hle : gammaDSDim revealingClass γ ≤ 1 := by
    rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, gammaDSDim_le_iff]
    intro W hW
    by_contra hgt
    have h2 : 2 ≤ W.card := by omega
    obtain ⟨P, ⟨⟨g, hgP⟩, hstep⟩, hP_sub⟩ := hW
    have hall_zero : ∀ g' ∈ P, ∀ x ∈ W, ∀ hx : x ∈ W, g' ⟨x, hx⟩ = 0 := by
      intro g' hg' x2 hx2 _
      have hW_ne : ∃ x1 ∈ W, x1 ≠ x2 := by
        by_contra hno
        push Not at hno
        have hsub : W ⊆ {x2} := fun z hz ↦ Finset.mem_singleton.mpr (hno z hz)
        have := Finset.card_le_card hsub
        simp at this
        omega
      obtain ⟨x1, hx1, hx12⟩ := hW_ne
      obtain ⟨g'', hg'', hagree, hgt_x1⟩ := hstep g' hg' ⟨x1, hx1⟩
      obtain ⟨_, ⟨B1, rfl⟩, hB1⟩ := hP_sub hg'
      obtain ⟨_, ⟨B2, rfl⟩, hB2⟩ := hP_sub hg''
      have hne_x1 : g'' ⟨x1, hx1⟩ ≠ g' ⟨x1, hx1⟩ := fun hEq ↦ by
        simp [hEq] at hgt_x1
        linarith
      have hB12 : B1 ≠ B2 := fun hEq ↦ by
        apply hne_x1
        rw [← congrFun hB2 ⟨x1, hx1⟩, ← congrFun hB1 ⟨x1, hx1⟩, hEq]
      have hx2_agree : g'' ⟨x2, hx2⟩ = g' ⟨x2, hx2⟩ :=
        hagree ⟨x2, hx2⟩ (fun h ↦ hx12.symm (congrArg Subtype.val h))
      by_contra hx2_ne
      have hx2_B1 : x2 ∈ B1 := by
        by_contra hnot
        apply hx2_ne
        have hval : g' ⟨x2, hx2⟩ = revealingHypothesis B1 x2 := (congrFun hB1 ⟨x2, hx2⟩).symm
        rw [hval, revealingHypothesis_of_notMem hnot]
      have hg'_val : g' ⟨x2, hx2⟩ = ternarySetCodeI B1 := by
        have hval : g' ⟨x2, hx2⟩ = revealingHypothesis B1 x2 := (congrFun hB1 ⟨x2, hx2⟩).symm
        rw [hval, revealingHypothesis_of_mem hx2_B1]
      have hx2_B2 : x2 ∈ B2 := by
        by_contra hnot
        have h0 : g'' ⟨x2, hx2⟩ = 0 := by
          have hval : g'' ⟨x2, hx2⟩ = revealingHypothesis B2 x2 := (congrFun hB2 ⟨x2, hx2⟩).symm
          rw [hval, revealingHypothesis_of_notMem hnot]
        rw [hx2_agree, hg'_val] at h0
        exact ternarySetCodeI_ne_zero B1 h0
      have hg''_val : g'' ⟨x2, hx2⟩ = ternarySetCodeI B2 := by
        have hval : g'' ⟨x2, hx2⟩ = revealingHypothesis B2 x2 := (congrFun hB2 ⟨x2, hx2⟩).symm
        rw [hval, revealingHypothesis_of_mem hx2_B2]
      rw [hg''_val, hg'_val] at hx2_agree
      exact hB12 (ternarySetCodeI_injective hx2_agree.symm)
    obtain ⟨x, hxW⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
    obtain ⟨g', hg', _, hgt_x⟩ := hstep g hgP ⟨x, hxW⟩
    have hz1 : g ⟨x, hxW⟩ = 0 := hall_zero g hgP x hxW hxW
    have hz2 : g' ⟨x, hxW⟩ = 0 := hall_zero g' hg' x hxW hxW
    rw [hz1, hz2, sub_self, abs_zero] at hgt_x
    linarith
  exact le_antisymm hle hge

/-- Set $C_{\mathrm{code}} = \{\mathrm{code}(B) : B \subset \mathbb{N}\ \text{finite}\} \subseteq
[0, 1]$ of valid ternary set encodings. -/
@[expose] def ternaryCodeRange : Set I :=
  Set.range ternarySetCodeI

/-- Deterministic proper learner $A_{\mathrm{rev}}^{(m)}$ for $\mathcal{H}_{\mathrm{rev}}$. -/
@[expose] def revealingLearner (m : ℕ) (S : Fin m → ℕ × I) : ℕ → I :=
  let _ := Classical.propDecidable
  let good : Finset (Fin m) := Finset.univ.filter fun i ↦ (S i).snd ∈ ternaryCodeRange
  if h : good.Nonempty then
    let iStar : Fin m := good.min' h
    have hi : (S iStar).snd ∈ ternaryCodeRange := (Finset.mem_filter.mp (good.min'_mem h)).2
    revealingHypothesis hi.choose
  else
    revealingHypothesis ∅

/-- Properness: `revealingLearner m S ∈ revealingClass` for every $m \in \mathbb{N}$ and sample
$S \in (\mathbb{N} \times [0, 1])^m$. -/
theorem revealingLearner_mem (m : ℕ) (S : Fin m → ℕ × I) :
    revealingLearner m S ∈ revealingClass := by
  classical
  simp only [revealingLearner]
  split_ifs with h
  · exact ⟨_, rfl⟩
  · exact ⟨∅, rfl⟩

/-- Joint measurability of $(S, x) \mapsto A_{\mathrm{rev}}^{(m)}(S)(x)$ on
$(\mathbb{N} \times [0, 1])^m \times \mathbb{N}$. -/
@[fun_prop] theorem measurable_revealingLearner (m : ℕ) :
    Measurable (fun p : (Fin m → ℕ × I) × ℕ ↦ revealingLearner m p.fst p.snd) := by
  classical
  have hcode_meas : MeasurableSet ternaryCodeRange :=
    (Set.countable_range ternarySetCodeI).measurableSet
  have hgood_meas : ∀ i : Fin m,
      MeasurableSet {S : Fin m → ℕ × I | (S i).snd ∈ ternaryCodeRange} :=
    fun i ↦ hcode_meas.preimage (measurable_snd.comp (measurable_pi_apply i))
  let E : Fin m → Finset ℕ → Set (Fin m → ℕ × I) := fun i B ↦
    {S : Fin m → ℕ × I | (S i).snd = ternarySetCodeI B ∧
      ∀ j : Fin m, j < i → (S j).snd ∉ ternaryCodeRange}
  have hE_meas : ∀ i B, MeasurableSet (E i B) := fun i B ↦ by
    have h1 : MeasurableSet {S : Fin m → ℕ × I | (S i).snd = ternarySetCodeI B} :=
      (MeasurableSet.singleton _).preimage (measurable_snd.comp (measurable_pi_apply i))
    have h2 : MeasurableSet
        {S : Fin m → ℕ × I | ∀ j : Fin m, j < i → (S j).snd ∉ ternaryCodeRange} := by
      have heq : {S : Fin m → ℕ × I | ∀ j : Fin m, j < i → (S j).snd ∉ ternaryCodeRange} =
          ⋂ j : {j : Fin m // j < i},
            {S : Fin m → ℕ × I | (S j.1).snd ∉ ternaryCodeRange} := by
        ext S
        simp
      rw [heq]
      exact MeasurableSet.iInter fun j ↦ (hgood_meas j.1).compl
    exact h1.inter h2
  have hS_meas : ∀ x : ℕ, Measurable (fun S : Fin m → ℕ × I ↦ revealingLearner m S x) := by
    intro x t ht
    let goodSet : Set (Fin m → ℕ × I) := ⋃ p : Fin m × Finset ℕ, E p.1 p.2
    have hgoodSet_meas : MeasurableSet goodSet :=
      MeasurableSet.iUnion fun p ↦ hE_meas p.1 p.2
    have hchar : (fun S ↦ revealingLearner m S x) ⁻¹' t =
        (⋃ p ∈ {p : Fin m × Finset ℕ | revealingHypothesis p.2 x ∈ t}, E p.1 p.2) ∪
          (if revealingHypothesis ∅ x ∈ t then goodSetᶜ else ∅) := by
      ext S
      simp only [mem_preimage, mem_union, mem_iUnion, mem_ofPred_eq, exists_prop]
      by_cases hgood : (Finset.univ.filter fun i : Fin m ↦ (S i).snd ∈ ternaryCodeRange).Nonempty
      · have hmin_mem : (Finset.univ.filter fun i ↦ (S i).snd ∈ ternaryCodeRange).min' hgood ∈
            Finset.univ.filter fun i ↦ (S i).snd ∈ ternaryCodeRange := Finset.min'_mem _ hgood
        let iStar := (Finset.univ.filter fun i : Fin m ↦ (S i).snd ∈ ternaryCodeRange).min' hgood
        have hiStar : (S iStar).snd ∈ ternaryCodeRange := (Finset.mem_filter.mp hmin_mem).2
        let BStar := hiStar.choose
        have hBStar_eq : ternarySetCodeI BStar = (S iStar).snd := hiStar.choose_spec
        have hS_E : S ∈ E iStar BStar := by
          refine ⟨hBStar_eq.symm, fun j hj hmem ↦ ?_⟩
          have hj_fil : j ∈ Finset.univ.filter fun i ↦ (S i).snd ∈ ternaryCodeRange :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmem⟩
          exact (not_le_of_gt hj) (Finset.min'_le _ j hj_fil)
        have hS_good : S ∈ goodSet := mem_iUnion.mpr ⟨(iStar, BStar), hS_E⟩
        have hL_eq : revealingLearner m S x = revealingHypothesis BStar x := by
          have hL0 : revealingLearner m S = revealingHypothesis BStar := by
            unfold revealingLearner
            dsimp only
            split
            · rfl
            · next h => exact False.elim (h hgood)
          rw [hL0]
        rw [hL_eq]
        constructor
        · intro hmem
          exact Or.inl ⟨(iStar, BStar), hmem, hS_E⟩
        · rintro (⟨⟨i, B⟩, hBt, hSE⟩ | hcomp)
          · have hi_eq : i = iStar := by
              refine le_antisymm ?_ ?_
              · by_contra hlt
                have hjlt : iStar < i := lt_of_not_ge hlt
                exact hSE.2 iStar hjlt hiStar
              · exact Finset.min'_le _ i
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨B, hSE.1.symm⟩⟩)
            subst hi_eq
            have hBB : B = BStar := ternarySetCodeI_injective (hSE.1.symm.trans hBStar_eq.symm)
            rwa [← hBB]
          · exfalso
            split_ifs at hcomp with h0t
            · exact hcomp hS_good
            · exact hcomp
      · have hS_not_good : S ∉ goodSet := by
          rintro ⟨_, ⟨⟨i, B⟩, rfl⟩, hSE⟩
          exact hgood ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨B, hSE.1.symm⟩⟩⟩
        have hL_eq : revealingLearner m S x = revealingHypothesis ∅ x := by
          have hL0 : revealingLearner m S = revealingHypothesis ∅ := by
            unfold revealingLearner
            dsimp only
            split
            · next h => exact False.elim (hgood h)
            · rfl
          rw [hL0]
        rw [hL_eq]
        constructor
        · intro hmem
          refine Or.inr ?_
          split_ifs
          exact hS_not_good
        · rintro (⟨⟨i, B⟩, _, hSE⟩ | hcomp)
          · exact False.elim (hS_not_good (mem_iUnion.mpr ⟨(i, B), hSE⟩))
          · split_ifs at hcomp with h0t
            · exact h0t
            · exact False.elim hcomp
    rw [hchar]
    refine MeasurableSet.union
      (MeasurableSet.biUnion (Set.to_countable _) fun p _ ↦ hE_meas p.1 p.2) ?_
    split_ifs
    · exact hgoodSet_meas.compl
    · exact MeasurableSet.empty
  intro t ht
  have hpre : (fun p : (Fin m → ℕ × I) × ℕ ↦ revealingLearner m p.fst p.snd) ⁻¹' t =
      ⋃ x : ℕ, ((fun S ↦ revealingLearner m S x) ⁻¹' t) ×ˢ {x} := by
    ext ⟨S, x⟩
    simp
  rw [hpre]
  exact MeasurableSet.iUnion fun x ↦ (hS_meas x ht).prod (MeasurableSet.singleton x)

/-- Sample-complexity bound for `PaperLib.Statistics.revealingLearner`: for every
$\varepsilon, \delta \in (0, 1)$ and $m \ge \max(1, \lceil \ln(1/\delta) / \varepsilon \rceil)$,
$A_{\mathrm{rev}}^{(m)}$ is a deterministic realizable $(\varepsilon, \delta)$-PAC learner for
$\mathcal{H}_{\mathrm{rev}}$ under both absolute loss and squared loss. -/
theorem isRealizablePACLearner_revealingLearner {ε δ : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {m : ℕ} (hm : max 1 (Nat.ceil (Real.log (1 / δ) / ε)) ≤ m) :
    IsRealizablePACLearner revealingClass .abs m ε δ (revealingLearner m) ∧
      IsRealizablePACLearner revealingClass .sq m ε δ (revealingLearner m) := by
  classical
  have hAllMeas : ∀ S : Fin m → ℕ × I, Measurable (revealingLearner m S) :=
    fun _ ↦ measurable_of_countable _
  have hm_ge : Real.log (1 / δ) / ε ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans hm)
  have hεm : Real.log (1 / δ) ≤ ε * m := by
    rw [mul_comm]
    exact (div_le_iff₀ hε.1).mp hm_ge
  have hcheck : ∀ ℓ : RegressionLoss, IsRealizablePACLearner revealingClass ℓ m ε δ
      (revealingLearner m) := by
    intro ℓ
    refine ⟨hAllMeas, fun D hD ↦ ?_⟩
    obtain ⟨hP, hstar, ⟨B0, rfl⟩, herr⟩ := hD
    let P : Measure ℕ := D.map Prod.fst
    have hP_prob : IsProbabilityMeasure P := ⟨by
      rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hae_eq : ∀ᵐ p ∂D, revealingHypothesis B0 p.fst = p.snd :=
      (ae_eq_of_regressionDisagreement_eq_zero D herr).1
    let 𝒢 : Set (Fin m → ℕ × I) :=
      {S | ∀ i : Fin m, (S i).snd = revealingHypothesis B0 (S i).fst}
    have h𝒢_meas : MeasurableSet 𝒢 := by
      have heq : 𝒢 =
          ⋂ i : Fin m, {S : Fin m → ℕ × I | (S i).snd = revealingHypothesis B0 (S i).fst} := by
        ext S
        simp [𝒢]
      rw [heq]
      refine MeasurableSet.iInter fun i ↦ ?_
      have h1 : Measurable fun S : Fin m → ℕ × I ↦ (S i).snd :=
        measurable_snd.comp (measurable_pi_apply i)
      have h2 : Measurable fun S : Fin m → ℕ × I ↦ revealingHypothesis B0 (S i).fst :=
        Measurable.comp (measurable_of_countable (revealingHypothesis B0))
          (measurable_fst.comp (measurable_pi_apply i))
      exact measurableSet_eq_fun h1 h2
    have h𝒢_full : (Measure.pi fun _ : Fin m ↦ D) 𝒢 = 1 := by
      let E : Set (ℕ × I) := {p | p.snd = revealingHypothesis B0 p.fst}
      have hE_full : D E = 1 := by
        have hcomp : D Eᶜ = 0 := by
          rw [ae_iff] at hae_eq
          convert hae_eq using 2
          ext p
          simp [E, eq_comm]
        have hE_meas : MeasurableSet E :=
          measurableSet_eq_fun measurable_snd
            (Measurable.comp (measurable_of_countable (revealingHypothesis B0)) measurable_fst)
        have hsub := measure_compl hE_meas (measure_ne_top D _)
        rw [hcomp, measure_univ] at hsub
        exact (tsub_eq_zero_iff_le.mp hsub.symm).antisymm'
          ((measure_mono (μ := D) (subset_univ E)).trans_eq measure_univ)
      have hbox : 𝒢 = Set.univ.pi fun _ : Fin m ↦ E := by
        ext S
        simp [𝒢, E]
      rw [hbox, Measure.pi_pi]
      simp [hE_full]
    have hrisk_zero : ∀ {S : Fin m → ℕ × I}, S ∈ 𝒢 → (∃ i : Fin m, (S i).fst ∈ B0) →
        regressionRisk D ℓ (revealingLearner m S) = 0 := by
      intro S hS ⟨i, hi⟩
      have hgood : (Finset.univ.filter fun j : Fin m ↦ (S j).snd ∈ ternaryCodeRange).Nonempty := by
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩
        rw [hS i, revealingHypothesis_of_mem hi]
        exact ⟨B0, rfl⟩
      let iStar := (Finset.univ.filter fun j : Fin m ↦ (S j).snd ∈ ternaryCodeRange).min' hgood
      have hiStar_fil := Finset.mem_filter.mp (Finset.min'_mem _ hgood)
      have hiStar_code : (S iStar).snd ∈ ternaryCodeRange := hiStar_fil.2
      have hx_in : (S iStar).fst ∈ B0 := by
        by_contra hnot
        have h0 : (S iStar).snd = 0 := by
          rw [hS iStar, revealingHypothesis_of_notMem hnot]
        obtain ⟨B, hB⟩ := hiStar_code
        exact ternarySetCodeI_ne_zero B (hB.trans h0)
      have hB_eq : hiStar_code.choose = B0 := by
        apply ternarySetCodeI_injective
        rw [hiStar_code.choose_spec, hS iStar, revealingHypothesis_of_mem hx_in]
      have hL_eq : revealingLearner m S = revealingHypothesis B0 := by
        unfold revealingLearner
        dsimp only
        split
        · exact congrArg revealingHypothesis hB_eq
        · next h => exact False.elim (h hgood)
      rw [hL_eq]
      cases ℓ with
      | abs => exact absRisk_eq_zero_of_regressionDisagreement_eq_zero D herr
      | sq => exact sqRisk_eq_zero_of_regressionDisagreement_eq_zero D herr
    have hrisk_none : ∀ {S : Fin m → ℕ × I}, S ∈ 𝒢 → (∀ i : Fin m, (S i).fst ∉ B0) →
        regressionRisk D ℓ (revealingLearner m S) ≤ P.real (B0 : Set ℕ) := by
      intro S hS hnone
      have hnot_good :
          ¬ (Finset.univ.filter fun j : Fin m ↦ (S j).snd ∈ ternaryCodeRange).Nonempty := by
        rintro ⟨j, hj⟩
        obtain ⟨B, hB⟩ := (Finset.mem_filter.mp hj).2
        have h0 : (S j).snd = 0 := by
          rw [hS j, revealingHypothesis_of_notMem (hnone j)]
        exact ternarySetCodeI_ne_zero B (hB.trans h0)
      have hL_eq : revealingLearner m S = revealingHypothesis ∅ := by
        unfold revealingLearner
        dsimp only
        split
        · next h => exact False.elim (hnot_good h)
        · rfl
      have h0_eq : revealingHypothesis ∅ = (0 : ℕ → I) := by
        ext x
        simp
      have habs_le : absRisk D (revealingLearner m S) ≤ P.real (B0 : Set ℕ) := by
        rw [hL_eq, h0_eq, absRisk_def]
        have hae_int : (fun p : ℕ × I ↦ |(0 : ℝ) - p.snd|) =ᵐ[D]
            fun p : ℕ × I ↦ (revealingHypothesis B0 p.fst : ℝ) := by
          refine hae_eq.mono fun p hp ↦ ?_
          dsimp only
          rw [← hp]
          simp [(revealingHypothesis B0 p.fst).property.1]
        calc
          ∫ p : ℕ × I, |((0 : ℕ → I) p.fst : ℝ) - p.snd| ∂D
              = ∫ p : ℕ × I, (revealingHypothesis B0 p.fst : ℝ) ∂D :=
            integral_congr_ae (by simpa using hae_int)
          _ = ∫ x : ℕ, (revealingHypothesis B0 x : ℝ) ∂P := by
            rw [integral_map measurable_fst.aemeasurable
              ((measurable_of_countable _).aestronglyMeasurable)]
          _ ≤ ∫ x : ℕ, (B0 : Set ℕ).indicator (1 : ℕ → ℝ) x ∂P := by
            refine integral_mono
              (Integrable.of_mem_Icc 0 1 (measurable_of_countable _).aemeasurable
                (Eventually.of_forall fun x ↦ ⟨(revealingHypothesis B0 x).property.1,
                  (revealingHypothesis B0 x).property.2⟩))
              ((integrable_const (1 : ℝ)).indicator B0.measurableSet) fun x ↦ ?_
            by_cases hx : x ∈ B0
            · simp [Set.indicator_of_mem hx, (revealingHypothesis B0 x).property.2]
            · simp [Set.indicator_of_notMem hx, revealingHypothesis_of_notMem hx]
          _ = P.real (B0 : Set ℕ) := by
            rw [integral_indicator_one B0.measurableSet]
      cases ℓ with
      | abs => exact habs_le
      | sq => exact (sqRisk_le_absRisk D (hAllMeas S)).trans habs_le
    by_cases hPB : P.real (B0 : Set ℕ) ≤ ε
    · have hsub : {S : Fin m → ℕ × I | ε < regressionRisk D ℓ (revealingLearner m S)} ⊆ 𝒢ᶜ := by
        intro S hS hSG
        have hS' : ε < regressionRisk D ℓ (revealingLearner m S) := hS
        by_cases hex : ∃ i : Fin m, (S i).fst ∈ B0
        · have h0 := hrisk_zero hSG hex
          linarith [hε.1]
        · push Not at hex
          have hle := hrisk_none hSG hex
          linarith
      have hnull : (Measure.pi fun _ : Fin m ↦ D).real 𝒢ᶜ = 0 := by
        rw [measureReal_def, measure_compl h𝒢_meas (measure_ne_top _ _), h𝒢_full,
          measure_univ, tsub_self, ENNReal.toReal_zero]
      exact (measureReal_mono hsub).trans (hnull.le.trans hδ.1.le)
    · push Not at hPB
      let ℬ : Set (Fin m → ℕ × I) := {S | ∀ i : Fin m, (S i).fst ∉ B0}
      have hsub : {S : Fin m → ℕ × I | ε < regressionRisk D ℓ (revealingLearner m S)} ⊆
          𝒢ᶜ ∪ ℬ := by
        intro S hS
        have hS' : ε < regressionRisk D ℓ (revealingLearner m S) := hS
        by_cases hSG : S ∈ 𝒢
        · refine Or.inr fun i hi ↦ ?_
          have h0 := hrisk_zero hSG ⟨i, hi⟩
          linarith [hε.1]
        · exact Or.inl hSG
      have hB_eq : ℬ = Set.univ.pi fun _ : Fin m ↦ (Prod.fst ⁻¹' (B0 : Set ℕ)ᶜ) := by
        ext S
        simp [ℬ]
      have hB_real : (Measure.pi fun _ : Fin m ↦ D).real ℬ = (1 - P.real (B0 : Set ℕ)) ^ m := by
        rw [hB_eq, measureReal_def, Measure.pi_pi]
        have hcomp : D ((Prod.fst : ℕ × I → ℕ) ⁻¹' (B0 : Set ℕ)ᶜ) =
            1 - D ((Prod.fst : ℕ × I → ℕ) ⁻¹' (B0 : Set ℕ)) := by
          have hmeas : MeasurableSet ((Prod.fst : ℕ × I → ℕ) ⁻¹' (B0 : Set ℕ)) :=
            B0.measurableSet.preimage measurable_fst
          have hpre : (Prod.fst : ℕ × I → ℕ) ⁻¹' (B0 : Set ℕ)ᶜ =
              ((Prod.fst : ℕ × I → ℕ) ⁻¹' (B0 : Set ℕ))ᶜ := rfl
          rw [hpre, measure_compl hmeas (measure_ne_top D _), measure_univ]
        have hP_eq : D.real ((Prod.fst : ℕ × I → ℕ) ⁻¹' (B0 : Set ℕ)) = P.real (B0 : Set ℕ) := by
          rw [measureReal_def, measureReal_def, Measure.map_apply measurable_fst B0.measurableSet]
        rw [Finset.prod_const, Finset.card_fin, ENNReal.toReal_pow, hcomp,
          ENNReal.toReal_sub_of_le (measure_mono (subset_univ _) |>.trans_eq (by simp)) (by simp),
          ENNReal.toReal_one, ← measureReal_def, hP_eq]
      have hG_null : (Measure.pi fun _ : Fin m ↦ D).real 𝒢ᶜ = 0 := by
        rw [measureReal_def, measure_compl h𝒢_meas (measure_ne_top _ _), h𝒢_full,
          measure_univ, tsub_self, ENNReal.toReal_zero]
      have h1mP_nonneg : 0 ≤ 1 - P.real (B0 : Set ℕ) := by
        have := measureReal_mono (μ := P) (subset_univ (B0 : Set ℕ))
        have huniv : P.real Set.univ = 1 := by simp [measureReal_def]
        linarith
      have h1mP_le : 1 - P.real (B0 : Set ℕ) ≤ 1 - ε := by linarith
      have hexp_bd : (1 - P.real (B0 : Set ℕ)) ^ m ≤ δ := by
        calc
          (1 - P.real (B0 : Set ℕ)) ^ m ≤ (1 - ε) ^ m := pow_le_pow_left₀ h1mP_nonneg h1mP_le m
          _ ≤ Real.exp (-ε) ^ m := pow_le_pow_left₀ (by linarith [hε.2])
            (by linarith [Real.add_one_le_exp (-ε)]) m
          _ = Real.exp (-(ε * m)) := by
            rw [← Real.exp_nsmul, nsmul_eq_mul]
            ring_nf
          _ ≤ Real.exp (-Real.log (1 / δ)) := Real.exp_le_exp.mpr (by linarith)
          _ = δ := by rw [Real.exp_neg, Real.exp_log (div_pos one_pos hδ.1), one_div, inv_inv]
      calc
        (Measure.pi fun _ : Fin m ↦ D).real
            {S : Fin m → ℕ × I | ε < regressionRisk D ℓ (revealingLearner m S)}
            ≤ (Measure.pi fun _ : Fin m ↦ D).real 𝒢ᶜ +
              (Measure.pi fun _ : Fin m ↦ D).real ℬ :=
          (measureReal_mono hsub).trans (measureReal_union_le _ _)
        _ = (1 - P.real (B0 : Set ℕ)) ^ m := by rw [hG_null, zero_add, hB_real]
        _ ≤ δ := hexp_bd
  exact ⟨hcheck .abs, hcheck .sq⟩

/-- Refutation witness: there exists a countable class $\mathcal{H} \subseteq [0, 1]^{\mathbb{N}}$
that is realizable PAC learnable (deterministically by a proper jointly measurable learner, and
hence also randomizedly under both criteria) under both absolute and squared losses, yet has
$\mathrm{Gdim}_\gamma(\mathcal{H}) = \infty$ for all $\gamma \in (0, 3/4)$ (in particular at
$\gamma = 1/2$) while $\mathrm{DSdim}_\gamma(\mathcal{H}) = 1$. -/
theorem exists_realizablePACLearnable_infinite_gammaGraphDim :
    ∃ ℋ : Set (ℕ → I), ℋ.Countable ∧
      IsRealizablePACLearnable ℋ .abs ∧
      IsRealizablePACLearnable ℋ .sq ∧
      IsJointlyMeasurableRandRealizablePACLearnable.{0, 0} ℋ .abs ∧
      IsJointlyMeasurableRandRealizablePACLearnable.{0, 0} ℋ .sq ∧
      IsUpperRandRealizablePACLearnable.{0, 0} ℋ .abs ∧
      IsUpperRandRealizablePACLearnable.{0, 0} ℋ .sq ∧
      (∀ γ : ℝ, γ < 3 / 4 → gammaGraphDim ℋ γ = ⊤) ∧
      (∀ γ : ℝ, 0 ≤ γ → γ < 3 / 4 → gammaDSDim ℋ γ = 1) := by
  refine ⟨revealingClass, countable_revealingClass, ?_, ?_, ?_, ?_, ?_, ?_,
    fun γ hγ ↦ gammaGraphDim_revealingClass_eq_top hγ,
    fun γ hγ0 hγ ↦ gammaDSDim_revealingClass_eq_one hγ0 hγ⟩
  · intro ε hε δ hδ
    exact ⟨_, revealingLearner _, (isRealizablePACLearner_revealingLearner hε hδ le_rfl).1⟩
  · intro ε hε δ hδ
    exact ⟨_, revealingLearner _, (isRealizablePACLearner_revealingLearner hε hδ le_rfl).2⟩
  · intro ε hε δ hδ
    let m := max 1 (Nat.ceil (Real.log (1 / δ) / ε))
    have hL := (isRealizablePACLearner_revealingLearner hε hδ (le_rfl : m ≤ m)).1
    refine ⟨PUnit, inferInstance, Measure.dirac PUnit.unit, inferInstance, m,
      fun _ ↦ revealingLearner m, ?_, fun D hD ↦ ?_⟩
    · exact (measurable_revealingLearner m).comp (measurable_snd.prodMap measurable_id)
    · simpa using hL.2 D hD
  · intro ε hε δ hδ
    let m := max 1 (Nat.ceil (Real.log (1 / δ) / ε))
    have hL := (isRealizablePACLearner_revealingLearner hε hδ (le_rfl : m ≤ m)).2
    refine ⟨PUnit, inferInstance, Measure.dirac PUnit.unit, inferInstance, m,
      fun _ ↦ revealingLearner m, ?_, fun D hD ↦ ?_⟩
    · exact (measurable_revealingLearner m).comp (measurable_snd.prodMap measurable_id)
    · simpa using hL.2 D hD
  · intro ε hε δ hδ
    let m := max 1 (Nat.ceil (Real.log (1 / δ) / ε))
    have hL := (isRealizablePACLearner_revealingLearner hε hδ (le_rfl : m ≤ m)).1
    refine ⟨PUnit, inferInstance, Measure.dirac PUnit.unit, inferInstance, m,
      fun _ ↦ revealingLearner m, fun _ S ↦ hL.1 S, fun D hD ↦ ?_⟩
    rw [upperLIntegral_const, measure_univ, mul_one]
    have hbd : ((Measure.pi fun _ : Fin m ↦ D)
        {S | ε < regressionRisk D .abs (revealingLearner m S)}).toReal ≤ δ :=
      hL.2 D hD
    simpa [Measure.real] using hbd
  · intro ε hε δ hδ
    let m := max 1 (Nat.ceil (Real.log (1 / δ) / ε))
    have hL := (isRealizablePACLearner_revealingLearner hε hδ (le_rfl : m ≤ m)).2
    refine ⟨PUnit, inferInstance, Measure.dirac PUnit.unit, inferInstance, m,
      fun _ ↦ revealingLearner m, fun _ S ↦ hL.1 S, fun D hD ↦ ?_⟩
    rw [upperLIntegral_const, measure_univ, mul_one]
    have hbd : ((Measure.pi fun _ : Fin m ↦ D)
        {S | ε < regressionRisk D .sq (revealingLearner m S)}).toReal ≤ δ :=
      hL.2 D hD
    simpa [Measure.real] using hbd

/-- Explicit refutation: it is false that every realizable PAC learnable $[0, 1]$-valued
function class has finite $\gamma$-graph dimension for all $\gamma > 0$. -/
theorem not_forall_realizablePACLearnable_finite_gammaGraphDim :
    ¬ ∀ (ℋ : Set (ℕ → I)),
      IsRealizablePACLearnable ℋ .abs → ∀ γ : ℝ, 0 < γ → gammaGraphDim ℋ γ < ⊤ := by
  intro h
  obtain ⟨ℋ, _, habs, _, _, _, _, _, hinf, _⟩ :=
    exists_realizablePACLearnable_infinite_gammaGraphDim
  have hfin := h ℋ habs (1 / 2) (by norm_num)
  rw [hinf (1 / 2) (by norm_num)] at hfin
  exact lt_irrefl ⊤ hfin

end Counterexample

end PaperLib.Statistics
