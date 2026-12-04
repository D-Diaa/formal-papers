/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.KreinRutman.SchwartzSimplicity
public import TauCeti.MeasureTheory.Function.Lp.CastMeasure
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# `T`-Invariant `σ`-Algebra, Block Compressions, and Boolean Atom Splitting on `Lᵖ(μ)`

This module develops `T`-invariant sets, the generated `T`-invariant `σ`-algebra, block
compressions on `Lᵖ(μ)`, and finite Boolean-atom multiplicity and spectral-radius splitting for
bounded linear operators `T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ`:

1. **`T`-invariant sets and `invariantSigmaAlgebra`**: `MeasureTheory.Lp.IsTInvariantSet T` is
   closed under `∅`, `Set.univ`, finite and countable unions/intersections, and a.e. equality,
   generating `MeasureTheory.Lp.invariantSigmaAlgebra T`.
2. **Block compressions**: `MeasureTheory.Lp.compressOp T B hB` on `Lp ℝ p μ` and
   `MeasureTheory.Lp.restrictCompressOp T B hB` on `Lp ℝ p (μ.restrict B)` preserve compactness
   and positivity and share `gelfandRadius` and nonzero generalized eigenspace dimensions.
3. **Finite Boolean-atom splitting (Schwartz Lemma 11)**:
   `MeasureTheory.Lp.finrank_maxGenEigenspace_complexify_eq_sum_booleanAtoms` and
   `MeasureTheory.Lp.finrank_maxGenEigenspace_eq_sum_of_isBooleanAtomUnion_partition`.

## Main declarations

* `MeasureTheory.Lp.IsTInvariantSet`, `MeasureTheory.Lp.isTInvariantSet_def`,
  `MeasureTheory.Lp.isTInvariantSet_iff`, `MeasureTheory.Lp.IsTInvariantSet.measurableSet`,
  `MeasureTheory.Lp.IsTInvariantSet.comp_eq_zero`, `MeasureTheory.Lp.isTInvariantSet_empty`,
  `MeasureTheory.Lp.isTInvariantSet_univ`, `MeasureTheory.Lp.isTInvariantSet_of_measure_eq_zero`,
  `MeasureTheory.Lp.isTInvariantSet_of_ae_eq`, `MeasureTheory.Lp.IsTInvariantSet.union`,
  `MeasureTheory.Lp.IsTInvariantSet.inter`, `MeasureTheory.Lp.IsTInvariantSet.iUnion`,
  `MeasureTheory.Lp.IsTInvariantSet.iInter`
* `MeasureTheory.Lp.invariantSigmaAlgebra`, `MeasureTheory.Lp.invariantSigmaAlgebra_def`,
  `MeasureTheory.Lp.invariantSigmaAlgebra_le`,
  `MeasureTheory.Lp.measurableSet_invariantSigmaAlgebra_of_isTInvariantSet`
* `MeasureTheory.Lp.compressOp`, `MeasureTheory.Lp.compressOp_def`,
  `MeasureTheory.Lp.extendByZeroB`, `MeasureTheory.Lp.restrictCompressOp`,
  `MeasureTheory.Lp.restrictCompressOp_def`
* `MeasureTheory.Lp.booleanAtom`, `MeasureTheory.Lp.booleanAtom_def`,
  `MeasureTheory.Lp.measurableSet_booleanAtom`,
  `MeasureTheory.Lp.finrank_maxGenEigenspace_complexify_eq_sum_booleanAtoms`
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology ContinuousLinearMap
open scoped ENNReal NNReal BigOperators

namespace MeasureTheory.Lp

/-- Multiplication operator on `Lp ℝ p μ` by the indicator of a measurable set `B`. -/
abbrev mInd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (B : Set Ω) (hB : MeasurableSet B) : Lp ℝ p μ →L[ℝ] Lp ℝ p μ :=
  Lp.mulOp (E := ℝ) (p := p) (TauCeti.linftyIndicator μ B hB)

@[simp]
theorem mInd_empty {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] : mInd (μ := μ) (p := p) ∅ MeasurableSet.empty = 0 := by
  simp [mInd]

@[simp]
theorem mInd_univ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] : mInd (μ := μ) (p := p) Set.univ MeasurableSet.univ = 1 := by
  simp [mInd]

/-! ### Part 1: `T`-invariant sets, `invariantSigmaAlgebra`, and block compressions -/

section InvariantSigmaAlgebra

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem coeFn_mInd {B : Set Ω} (hB : MeasurableSet B) (f : Lp ℝ p μ) :
    (mInd (μ := μ) (p := p) B hB f : Ω → ℝ) =ᵐ[μ]
      fun x ↦ B.indicator (fun _ ↦ (1 : ℝ)) x * f x := by
  filter_upwards [Lp.coeFn_mulOp (TauCeti.linftyIndicator μ B hB) f,
    TauCeti.coeFn_linftyIndicator (μ := μ) hB] with x h1 h2
  rw [h1, h2, smul_eq_mul]; rfl

theorem linftyIndicator_congr_ae {A B : Set Ω} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : A =ᵐ[μ] B) :
    TauCeti.linftyIndicator μ A hA = TauCeti.linftyIndicator μ B hB := Lp.ext <| by
  filter_upwards [TauCeti.coeFn_linftyIndicator (μ := μ) hA,
    TauCeti.coeFn_linftyIndicator (μ := μ) hB, hAB] with x h1 h2 hx
  rw [h1, h2]; by_cases h : x ∈ A <;> simp_all

theorem mInd_eq_of_eq {s t : Set Ω} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h : s = t) : mInd (μ := μ) (p := p) s hs = mInd (μ := μ) (p := p) t ht := by
  subst h; rfl

theorem mInd_inter {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    mInd (μ := μ) (p := p) (A ∩ B) (hA.inter hB) =
      mInd (μ := μ) (p := p) A hA ∘L mInd (μ := μ) (p := p) B hB := by
  dsimp only [mInd]; rw [Lp.mulOp_comp_mulOp]; congr 1; refine Lp.ext ?_
  filter_upwards [Lp.coeFn_mul (TauCeti.linftyIndicator μ A hA) (TauCeti.linftyIndicator μ B hB),
    TauCeti.coeFn_linftyIndicator (μ := μ) (hA.inter hB),
    TauCeti.coeFn_linftyIndicator (μ := μ) hA,
    TauCeti.coeFn_linftyIndicator (μ := μ) hB] with x hm hAB hAx hBx
  rw [hm, Pi.mul_apply, hAB, hAx, hBx]
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]

theorem mInd_comm {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    mInd (μ := μ) (p := p) A hA ∘L mInd (μ := μ) (p := p) B hB =
      mInd (μ := μ) (p := p) B hB ∘L mInd (μ := μ) (p := p) A hA := by
  rw [← mInd_inter, ← mInd_inter]; exact mInd_eq_of_eq _ _ (Set.inter_comm _ _)

theorem mInd_union_eq {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    mInd (μ := μ) (p := p) (A ∪ B) (hA.union hB) =
      mInd (μ := μ) (p := p) A hA + mInd (μ := μ) (p := p) (B \ A) (hB.diff hA) := by
  dsimp only [mInd]; rw [← Lp.mulOp_add]
  congr 1; rw [← TauCeti.linftyIndicator_union hA (hB.diff hA) disjoint_sdiff_self_right]
  exact linftyIndicator_congr_ae _ _ (Eventually.of_forall fun x ↦ by simp)

theorem mInd_sub_eq {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : A ⊆ B) :
    mInd (μ := μ) (p := p) A hA ∘L mInd (μ := μ) (p := p) B hB =
      mInd (μ := μ) (p := p) A hA := by
  rw [← mInd_inter]; exact mInd_eq_of_eq _ _ (Set.inter_eq_left.mpr hAB)

theorem mInd_disjoint_eq_zero {B C : Set Ω} (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hBC : Disjoint B C) :
    mInd (μ := μ) (p := p) B hB ∘L mInd (μ := μ) (p := p) C hC = 0 := by
  rw [← mInd_inter, mInd_eq_of_eq (hB.inter hC) MeasurableSet.empty hBC.inter_eq]
  dsimp only [mInd]; rw [TauCeti.linftyIndicator_empty, Lp.mulOp_zero]

theorem norm_mInd_apply_le {B : Set Ω} (hB : MeasurableSet B) (f : Lp ℝ p μ) :
    ‖mInd (μ := μ) (p := p) B hB f‖ ≤ ‖f‖ := by
  simpa using Lp.norm_le_mul_norm_of_ae_le_mul (c := (1 : ℝ)) <| by
    filter_upwards [coeFn_mInd hB f] with x hx
    rw [hx]; by_cases h : x ∈ B <;> simp [h]

theorem norm_mInd_le {B : Set Ω} (hB : MeasurableSet B) :
    ‖mInd (μ := μ) (p := p) B hB‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun f ↦ (norm_mInd_apply_le hB f).trans_eq (one_mul _).symm

/-- A subset `A : Set Ω` is *`T`-invariant* (`IsTInvariantSet T A`) if `A` is measurable and
`Lp.mulOp (1_{Aᶜ}) ∘L T ∘L Lp.mulOp (1_A) = 0`, i.e., `T` leaves the closed lattice ideal
`range (Lp.mulOp 1_A)` invariant. -/
@[expose]
def IsTInvariantSet (T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) (A : Set Ω) : Prop :=
  ∃ hA : MeasurableSet A,
    Lp.mulOp (E := ℝ) (p := p) (TauCeti.linftyIndicator μ Aᶜ hA.compl) ∘L T ∘L
      Lp.mulOp (E := ℝ) (p := p) (TauCeti.linftyIndicator μ A hA) = 0

theorem isTInvariantSet_def (T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) (A : Set Ω) :
    IsTInvariantSet T A =
      (∃ hA : MeasurableSet A,
        Lp.mulOp (E := ℝ) (p := p) (TauCeti.linftyIndicator μ Aᶜ hA.compl) ∘L T ∘L
          Lp.mulOp (E := ℝ) (p := p) (TauCeti.linftyIndicator μ A hA) = 0) := rfl

@[simp]
theorem isTInvariantSet_iff {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} {A : Set Ω}
    (hA : MeasurableSet A) :
    IsTInvariantSet T A ↔
      Lp.mulOp (E := ℝ) (p := p) (TauCeti.linftyIndicator μ Aᶜ hA.compl) ∘L T ∘L
        Lp.mulOp (E := ℝ) (p := p) (TauCeti.linftyIndicator μ A hA) = 0 :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hA, h⟩⟩

theorem IsTInvariantSet.measurableSet {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} {A : Set Ω}
    (h : IsTInvariantSet T A) : MeasurableSet A := h.1

theorem IsTInvariantSet.comp_eq_zero {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} {A : Set Ω}
    (h : IsTInvariantSet T A) :
    Lp.mulOp (E := ℝ) (p := p) (TauCeti.linftyIndicator μ Aᶜ h.1.compl) ∘L T ∘L
      Lp.mulOp (E := ℝ) (p := p) (TauCeti.linftyIndicator μ A h.1) = 0 := h.2

theorem isTInvariantSet_empty (T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) :
    IsTInvariantSet T ∅ := ⟨MeasurableSet.empty, by simp⟩

theorem isTInvariantSet_univ (T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) :
    IsTInvariantSet T Set.univ := ⟨MeasurableSet.univ, by simp⟩

theorem isTInvariantSet_of_measure_eq_zero (T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) {A : Set Ω}
    (hA : MeasurableSet A) (hμA : μ A = 0) : IsTInvariantSet T A :=
  ⟨hA, by simp [TauCeti.linftyIndicator_of_measure_eq_zero hA hμA]⟩

theorem isTInvariantSet_of_ae_eq {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} {A B : Set Ω}
    (hA : IsTInvariantSet T A) (hB : MeasurableSet B) (hAB : A =ᵐ[μ] B) :
    IsTInvariantSet T B := by
  refine ⟨hB, ?_⟩
  rw [linftyIndicator_congr_ae hB hA.1 hAB.symm,
    linftyIndicator_congr_ae hB.compl hA.1.compl (hAB.symm.mono fun _ h ↦ by simp [h]), hA.2]

theorem IsTInvariantSet.union {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} {A B : Set Ω}
    (hA : IsTInvariantSet T A) (hB : IsTInvariantSet T B) : IsTInvariantSet T (A ∪ B) := by
  refine ⟨hA.1.union hB.1, ContinuousLinearMap.ext fun f ↦ ?_⟩
  have hAc := (mInd_sub_eq (μ := μ) (p := p) (hA.1.union hB.1).compl hA.1.compl
    (Set.compl_subset_compl.mpr Set.subset_union_left)).symm
  have hBc := (mInd_sub_eq (μ := μ) (p := p) (hA.1.union hB.1).compl hB.1.compl
    (Set.compl_subset_compl.mpr Set.subset_union_right)).symm
  have hBs : mInd (μ := μ) (p := p) (B \ A) (hB.1.diff hA.1) =
      mInd B hB.1 ∘L mInd (B \ A) (hB.1.diff hA.1) := by
    rw [mInd_comm]; exact (mInd_sub_eq _ hB.1 Set.sdiff_subset).symm
  change mInd (A ∪ B)ᶜ (hA.1.union hB.1).compl (T (mInd (A ∪ B) (hA.1.union hB.1) f)) = 0
  rw [mInd_union_eq hA.1 hB.1, add_apply, map_add, map_add]
  have t1 : mInd (A ∪ B)ᶜ (hA.1.union hB.1).compl (T (mInd A hA.1 f)) = 0 := by
    rw [hAc, comp_apply, show mInd Aᶜ hA.1.compl (T (mInd A hA.1 f)) = 0 from
      DFunLike.congr_fun hA.2 f, map_zero]
  have t2 : mInd (A ∪ B)ᶜ (hA.1.union hB.1).compl
      (T (mInd (B \ A) (hB.1.diff hA.1) f)) = 0 := by
    rw [hBc, hBs, comp_apply, comp_apply, show mInd Bᶜ hB.1.compl
      (T (mInd B hB.1 (mInd (B \ A) (hB.1.diff hA.1) f))) = 0 from
        DFunLike.congr_fun hB.2 _, map_zero]
  rw [t1, t2, add_zero]

theorem IsTInvariantSet.inter {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} {A B : Set Ω}
    (hA : IsTInvariantSet T A) (hB : IsTInvariantSet T B) : IsTInvariantSet T (A ∩ B) := by
  refine ⟨hA.1.inter hB.1, ContinuousLinearMap.ext fun f ↦ ?_⟩
  have h1 : mInd (μ := μ) (p := p) (A ∩ B)ᶜ (hA.1.inter hB.1).compl =
      mInd Aᶜ hA.1.compl + mInd (A \ B) (hA.1.diff hB.1) := by
    rw [mInd_eq_of_eq _ (hA.1.compl.union (hA.1.diff hB.1))
        (by ext x; simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff]
            tauto),
      mInd_union_eq hA.1.compl (hA.1.diff hB.1)]
    congr 1
    exact mInd_eq_of_eq _ _ (by ext x; simp only [Set.mem_sdiff, Set.mem_compl_iff]; tauto)
  have hAB1 : mInd (μ := μ) (p := p) (A ∩ B) (hA.1.inter hB.1) =
      mInd A hA.1 ∘L mInd (A ∩ B) (hA.1.inter hB.1) := by
    rw [mInd_comm]; exact (mInd_sub_eq _ hA.1 Set.inter_subset_left).symm
  have hAB2 : mInd (μ := μ) (p := p) (A ∩ B) (hA.1.inter hB.1) =
      mInd B hB.1 ∘L mInd (A ∩ B) (hA.1.inter hB.1) := by
    rw [mInd_comm]; exact (mInd_sub_eq _ hB.1 Set.inter_subset_right).symm
  have hAdB : mInd (μ := μ) (p := p) (A \ B) (hA.1.diff hB.1) =
      mInd (A \ B) (hA.1.diff hB.1) ∘L mInd Bᶜ hB.1.compl :=
    (mInd_sub_eq _ hB.1.compl fun _ hx ↦ by simp [hx.2]).symm
  change mInd (A ∩ B)ᶜ (hA.1.inter hB.1).compl (T (mInd (A ∩ B) (hA.1.inter hB.1) f)) = 0
  rw [h1, add_apply]
  have t1 : mInd Aᶜ hA.1.compl (T (mInd (A ∩ B) (hA.1.inter hB.1) f)) = 0 := by
    rw [hAB1, comp_apply]; exact DFunLike.congr_fun hA.2 (mInd (A ∩ B) (hA.1.inter hB.1) f)
  have t2 : mInd (A \ B) (hA.1.diff hB.1) (T (mInd (A ∩ B) (hA.1.inter hB.1) f)) = 0 := by
    rw [hAdB, hAB2, comp_apply, comp_apply,
      show mInd Bᶜ hB.1.compl (T (mInd B hB.1 (mInd (A ∩ B) (hA.1.inter hB.1) f))) = 0 from
        DFunLike.congr_fun hB.2 _, map_zero]
  rw [t1, t2, add_zero]

theorem tendsto_mulOp_linftyIndicator_of_ae (hp : p ≠ ∞) {E : ℕ → Set Ω}
    (hE : ∀ n, MeasurableSet (E n)) {E₀ : Set Ω} (hE₀ : MeasurableSet E₀)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ (E n).indicator (fun _ ↦ (1 : ℝ)) x) atTop
      (𝓝 (E₀.indicator (fun _ ↦ (1 : ℝ)) x))) (f : Lp ℝ p μ) :
    Tendsto (fun n ↦ mInd (μ := μ) (p := p) (E n) (hE n) f) atTop
      (𝓝 (mInd (μ := μ) (p := p) E₀ hE₀ f)) := by
  let M := fun n ↦ mInd (μ := μ) (p := p) (E n) (hE n) f
  let M₀ := mInd (μ := μ) (p := p) E₀ hE₀ f
  have htend : ∀ᵐ x ∂μ, Tendsto (fun n ↦ (M n : Ω → ℝ) x) atTop (𝓝 (M₀ x)) := by
    filter_upwards [ae_all_iff.mpr fun n ↦ coeFn_mInd (hE n) f, coeFn_mInd hE₀ f, hae]
      with x hn h0 hx
    dsimp only [M, M₀]; rw [h0]
    exact (hx.mul_const (f x)).congr' (Eventually.of_forall fun n ↦ (hn n).symm)
  have hdom : ∀ᶠ n : ℕ in atTop,
      ∀ᵐ x ∂μ, ‖(M n : Ω → ℝ) x - M₀ x‖ₑ ≤ (2 : ℝ≥0) * ‖f x‖ₑ :=
    Eventually.of_forall fun n ↦ by
      filter_upwards [coeFn_mInd (hE n) f, coeFn_mInd hE₀ f] with x hn h0
      rw [hn, h0, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, ENNReal.coe_two]
      have h1 :
          |(E n).indicator (fun _ ↦ (1 : ℝ)) x -
            E₀.indicator (fun _ ↦ (1 : ℝ)) x| ≤ 2 := by
        by_cases a : x ∈ E n <;> by_cases b : x ∈ E₀ <;> simp [a, b]
      calc ENNReal.ofReal _ ≤ ENNReal.ofReal (2 * |f x|) := ENNReal.ofReal_le_ofReal
            (by rw [← sub_mul, abs_mul]; exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
        _ = (2 : ℝ≥0∞) * ENNReal.ofReal |f x| := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have heLp := TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto hp
    (Eventually.of_forall fun n ↦ Lp.aestronglyMeasurable (M n)) (Lp.memLp f) hdom htend
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
    ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp heLp).congr'
      (Eventually.of_forall fun n ↦ ?_)
  simp only [Function.comp_def, Lp.norm_def]
  exact congrArg ENNReal.toReal (eLpNorm_congr_ae (Lp.coeFn_sub (M n) M₀).symm)

private lemma isTInvariantSet_of_tendsto_approx (hp : p ≠ ∞)
    {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} {U : ℕ → Set Ω}
    (hU : ∀ N, IsTInvariantSet T (U N)) {A₀ : Set Ω} (hA₀ : MeasurableSet A₀)
    (haeU : ∀ᵐ x ∂μ, Tendsto (fun N ↦ (U N).indicator (fun _ ↦ (1 : ℝ)) x) atTop
      (𝓝 (A₀.indicator (fun _ ↦ (1 : ℝ)) x))) :
    IsTInvariantSet T A₀ := by
  refine ⟨hA₀, ContinuousLinearMap.ext fun f ↦ ?_⟩
  have haeUc : ∀ᵐ x ∂μ, Tendsto (fun N ↦ (U N)ᶜ.indicator (fun _ ↦ (1 : ℝ)) x) atTop
      (𝓝 (A₀ᶜ.indicator (fun _ ↦ (1 : ℝ)) x)) :=
    haeU.mono fun x hx ↦
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hx).congr fun N ↦ by
        by_cases h : x ∈ U N <;> simp [h]).trans_eq (by by_cases h : x ∈ A₀ <;> simp [h])
  have h2 := (T.continuous.tendsto _).comp
    (tendsto_mulOp_linftyIndicator_of_ae hp (fun N ↦ (hU N).1) hA₀ haeU f)
  set g := T (mInd (μ := μ) (p := p) A₀ hA₀ f)
  have h3 := tendsto_mulOp_linftyIndicator_of_ae hp (fun N ↦ (hU N).1.compl) hA₀.compl haeUc g
  have hsub : Tendsto (fun N ↦ mInd (μ := μ) (p := p) (U N)ᶜ (hU N).1.compl
      (T (mInd (U N) (hU N).1 f) - g)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun N ↦ norm_mInd_apply_le (hU N).1.compl _)
      (tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr h2))
  have hlim : Tendsto (fun N ↦ (mInd (μ := μ) (p := p) (U N)ᶜ (hU N).1.compl ∘L T ∘L
        mInd (U N) (hU N).1) f) atTop
      (𝓝 ((mInd A₀ᶜ hA₀.compl ∘L T ∘L mInd A₀ hA₀) f)) := by
    simpa [map_sub, sub_eq_add_neg] using (hsub.add h3).congr fun N ↦ by simp
  have h0 : Tendsto (fun N ↦ (mInd (μ := μ) (p := p) (U N)ᶜ (hU N).1.compl ∘L T ∘L
        mInd (U N) (hU N).1) f) atTop (𝓝 (0 : Lp ℝ p μ)) :=
    (tendsto_const_nhds (x := (0 : Lp ℝ p μ))).congr fun N ↦
      ((DFunLike.congr_fun (hU N).2 f).trans (zero_apply f)).symm
  exact (tendsto_nhds_unique hlim h0).trans (zero_apply f).symm

theorem IsTInvariantSet.iUnion (hp : p ≠ ∞) {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ}
    {A : ℕ → Set Ω} (hA : ∀ n, IsTInvariantSet T (A n)) :
    IsTInvariantSet T (⋃ n, A n) := by
  let U : ℕ → Set Ω := fun N ↦ ⋃ k ∈ Finset.range N, A k
  have hU : ∀ N, IsTInvariantSet T (U N) := fun N ↦ by
    induction N with
    | zero => simp [U]
    | succ N ih =>
      have heq : U (N + 1) = U N ∪ A N := by
        ext x; simp only [U, Set.mem_iUnion, Set.mem_union, Finset.mem_range, exists_prop,
          Nat.lt_succ_iff]
        exact ⟨fun ⟨i, hi, hx⟩ ↦ hi.eq_or_lt.elim (fun h ↦ Or.inr (h ▸ hx))
            (fun h ↦ Or.inl ⟨i, h, hx⟩),
          fun h ↦ h.elim (fun ⟨i, hi, hx⟩ ↦ ⟨i, hi.le, hx⟩)
            (fun hx ↦ ⟨N, le_rfl, hx⟩)⟩
      rw [heq]; exact ih.union (hA N)
  refine isTInvariantSet_of_tendsto_approx hp hU (MeasurableSet.iUnion fun n ↦ (hA n).1)
    (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ ⋃ n, A n
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact tendsto_atTop_of_eventually_const (i₀ := n + 1) fun N hN ↦ by
      have hxU : x ∈ U N := Set.mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr (by omega), hn⟩
      simp [hx, hxU]
  · exact tendsto_const_nhds.congr fun N ↦ by
      have hxU : x ∉ U N := fun h ↦ hx (by
        obtain ⟨k, _, hk⟩ := Set.mem_iUnion₂.mp h; exact Set.mem_iUnion.mpr ⟨k, hk⟩)
      simp [hx, hxU]

theorem IsTInvariantSet.iInter (hp : p ≠ ∞) {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ}
    {A : ℕ → Set Ω} (hA : ∀ n, IsTInvariantSet T (A n)) :
    IsTInvariantSet T (⋂ n, A n) := by
  let U : ℕ → Set Ω := fun N ↦ ⋂ k ∈ Finset.range (N + 1), A k
  have hU : ∀ N, IsTInvariantSet T (U N) := fun N ↦ by
    induction N with
    | zero => simpa [U] using hA 0
    | succ N ih =>
      have heq : U (N + 1) = U N ∩ A (N + 1) := by
        ext x; simp only [U, Set.mem_iInter, Finset.mem_range, Nat.lt_succ_iff, Set.mem_inter_iff]
        exact ⟨fun h ↦ ⟨fun k hk ↦ h k (Nat.le_succ_of_le hk), h (N + 1) le_rfl⟩,
          fun ⟨h1, h2⟩ k hk ↦ hk.eq_or_lt.elim (fun he ↦ he ▸ h2)
            (fun hl ↦ h1 k (Nat.lt_succ_iff.mp hl))⟩
      rw [heq]; exact ih.inter (hA (N + 1))
  refine isTInvariantSet_of_tendsto_approx hp hU (MeasurableSet.iInter fun n ↦ (hA n).1)
    (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ ⋂ n, A n
  · exact tendsto_const_nhds.congr fun N ↦ by
      have hxU : x ∈ U N := Set.mem_iInter₂.mpr fun k _ ↦ Set.mem_iInter.mp hx k
      simp [hx, hxU]
  · obtain ⟨n, hn⟩ : ∃ n, x ∉ A n := by simpa only [Set.mem_iInter, not_forall] using hx
    exact tendsto_atTop_of_eventually_const (i₀ := n) fun N hN ↦ by
      have hxU : x ∉ U N := fun h ↦
        hn (Set.mem_iInter₂.mp h n (Finset.mem_range.mpr (by omega)))
      simp [hx, hxU]

/-- The *`T`-invariant σ-algebra* generated by all `T`-invariant measurable sets
`IsTInvariantSet T`. -/
@[instance_reducible, expose]
def invariantSigmaAlgebra (T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) : MeasurableSpace Ω :=
  MeasurableSpace.generateFrom {A : Set Ω | IsTInvariantSet T A}

theorem invariantSigmaAlgebra_def (T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) :
    invariantSigmaAlgebra T = MeasurableSpace.generateFrom {A : Set Ω | IsTInvariantSet T A} := rfl

theorem invariantSigmaAlgebra_le {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} :
    invariantSigmaAlgebra T ≤ ‹MeasurableSpace Ω› :=
  MeasurableSpace.generateFrom_le fun _ hA ↦ hA.1

theorem measurableSet_invariantSigmaAlgebra_of_isTInvariantSet
    {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} {A : Set Ω} (hA : IsTInvariantSet T A) :
    MeasurableSet[invariantSigmaAlgebra T] A :=
  MeasurableSpace.measurableSet_generateFrom hA

/-- Compressed operator `M_B ∘L T ∘L M_B` on `Lp ℝ p μ` associated with a measurable
set `B`. -/
@[expose]
def compressOp (T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) (B : Set Ω) (hB : MeasurableSet B) :
    Lp ℝ p μ →L[ℝ] Lp ℝ p μ :=
  Lp.mulOp (E := ℝ) (p := p) (TauCeti.linftyIndicator μ B hB) ∘L T ∘L
    Lp.mulOp (E := ℝ) (p := p) (TauCeti.linftyIndicator μ B hB)

theorem compressOp_def (T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) (B : Set Ω) (hB : MeasurableSet B) :
    compressOp T B hB = Lp.mulOp (E := ℝ) (p := p) (TauCeti.linftyIndicator μ B hB) ∘L T ∘L
      Lp.mulOp (E := ℝ) (p := p) (TauCeti.linftyIndicator μ B hB) := rfl

/-- Extension-by-zero isometric embedding `Lp ℝ p (μ.restrict B) →L[ℝ] Lp ℝ p μ`. -/
@[expose]
def extendByZeroB (B : Set Ω) (hB : MeasurableSet B) :
    Lp ℝ p (μ.restrict B) →L[ℝ] Lp ℝ p μ :=
  (TauCeti.castLpₗᵢ (𝕜 := ℝ)
      (Measure.restrict_univ (μ := μ))).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (TauCeti.extendByZeroLpₗᵢ ℝ μ hB.nullMeasurableSet (Set.subset_univ B)).toContinuousLinearMap

/-- Restricted compressed operator `R_B ∘L T ∘L ι_B` on `Lp ℝ p (μ.restrict B)`. -/
@[expose]
def restrictCompressOp (T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) (B : Set Ω) (hB : MeasurableSet B) :
    Lp ℝ p (μ.restrict B) →L[ℝ] Lp ℝ p (μ.restrict B) :=
  MeasureTheory.LpToLpRestrictCLM Ω ℝ ℝ μ p B ∘L T ∘L extendByZeroB B hB

theorem restrictCompressOp_def (T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) (B : Set Ω)
    (hB : MeasurableSet B) :
    restrictCompressOp T B hB =
      MeasureTheory.LpToLpRestrictCLM Ω ℝ ℝ μ p B ∘L T ∘L extendByZeroB B hB := rfl

theorem coeFn_extendByZeroB {B : Set Ω} (hB : MeasurableSet B)
    (f : Lp ℝ p (μ.restrict B)) :
    (extendByZeroB (p := p) (μ := μ) B hB f : Ω → ℝ) =ᵐ[μ]
      B.indicator (f : Ω → ℝ) := by
  have h1 := TauCeti.coeFn_extendByZeroLpₗᵢ (𝕜 := ℝ) (μ := μ) (p := p) hB.nullMeasurableSet
    (Set.subset_univ B) f
  have h2 : (TauCeti.extendByZeroLpₗᵢ ℝ μ hB.nullMeasurableSet
      (Set.subset_univ B) f : Ω → ℝ) =ᵐ[μ] B.indicator (f : Ω → ℝ) := by
    convert h1; exact Measure.restrict_univ.symm
  filter_upwards [h2] with x hx
  exact (TauCeti.coeFn_castLpₗᵢ (𝕜 := ℝ) Measure.restrict_univ _ x).trans hx

theorem extendByZeroB_comp_restrict_eq_mulOp {B : Set Ω} (hB : MeasurableSet B) :
    extendByZeroB (p := p) (μ := μ) B hB ∘L MeasureTheory.LpToLpRestrictCLM Ω ℝ ℝ μ p B =
      mInd (μ := μ) (p := p) B hB := by
  ext f
  filter_upwards [coeFn_extendByZeroB hB (MeasureTheory.LpToLpRestrictCLM Ω ℝ ℝ μ p B f),
    ae_restrict_iff' hB |>.mp (MeasureTheory.LpToLpRestrictCLM_coeFn ℝ (μ := μ) (p := p) B f),
    coeFn_mInd hB f] with x h1 h2 h3
  change (extendByZeroB (p := p) (μ := μ) B hB
    (MeasureTheory.LpToLpRestrictCLM Ω ℝ ℝ μ p B f) : Ω → ℝ) x = _
  rw [h1, h3]; by_cases hx : x ∈ B <;> simp [hx, h2]

theorem restrict_comp_extendByZeroB_eq_one {B : Set Ω} (hB : MeasurableSet B) :
    MeasureTheory.LpToLpRestrictCLM Ω ℝ ℝ μ p B ∘L extendByZeroB (p := p) (μ := μ) B hB =
      (1 : Lp ℝ p (μ.restrict B) →L[ℝ] Lp ℝ p (μ.restrict B)) := by
  ext f
  have hcast : (extendByZeroB (p := p) (μ := μ) B hB f : Ω → ℝ) =ᵐ[μ.restrict B]
      (f : Ω → ℝ) := by
    filter_upwards [TauCeti.coeFn_extendByZeroLpₗᵢ_restrict (𝕜 := ℝ) (μ := μ) (p := p)
      hB.nullMeasurableSet (Set.subset_univ B) f] with x hx
    exact (TauCeti.coeFn_castLpₗᵢ (𝕜 := ℝ) Measure.restrict_univ _ x).trans hx
  filter_upwards [MeasureTheory.LpToLpRestrictCLM_coeFn ℝ (μ := μ) (p := p) B
    (extendByZeroB (p := p) (μ := μ) B hB f), hcast] with x h1 h2
  exact h1.trans h2

theorem restrictCompressOp_isCompactOperator {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ}
    (hT : IsCompactOperator T) {B : Set Ω} (hB : MeasurableSet B) :
    IsCompactOperator (restrictCompressOp T B hB) :=
  (hT.comp_clm (extendByZeroB B hB)).clm_comp (MeasureTheory.LpToLpRestrictCLM Ω ℝ ℝ μ p B)

theorem compressOp_isCompactOperator {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ}
    (hT : IsCompactOperator T) {B : Set Ω} (hB : MeasurableSet B) :
    IsCompactOperator (compressOp T B hB) :=
  (hT.comp_clm (mInd B hB)).clm_comp (mInd B hB)

theorem isPositiveLinearMap_mInd {B : Set Ω} (hB : MeasurableSet B) :
    IsPositiveLinearMap (mInd (μ := μ) (p := p) B hB) := fun f hf ↦ by
  rw [← Lp.coeFn_nonneg] at hf ⊢
  filter_upwards [hf, coeFn_mInd hB f] with x hfx hx
  change 0 ≤ (mInd B hB f : Ω → ℝ) x; rw [hx]
  by_cases h : x ∈ B <;> simp [h, show 0 ≤ f x from hfx]

theorem isPositiveLinearMap_compressOp {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ}
    (hT : IsPositiveLinearMap T) {B : Set Ω} (hB : MeasurableSet B) :
    IsPositiveLinearMap (compressOp T B hB) := fun _ hf ↦
  isPositiveLinearMap_mInd hB (hT (isPositiveLinearMap_mInd hB hf))

theorem isPositiveLinearMap_restrictCompressOp {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ}
    (hT : IsPositiveLinearMap T) {B : Set Ω} (hB : MeasurableSet B) :
    IsPositiveLinearMap (restrictCompressOp T B hB) := fun f hf ↦ by
  have h1 : 0 ≤ extendByZeroB (p := p) (μ := μ) B hB f := by
    rw [← Lp.coeFn_nonneg] at hf ⊢
    filter_upwards [coeFn_extendByZeroB hB f, ae_restrict_iff' hB |>.mp hf] with x hx hfx
    change 0 ≤ (extendByZeroB (p := p) (μ := μ) B hB f : Ω → ℝ) x
    rw [hx]; by_cases h : x ∈ B
    · simp only [h, Set.indicator_of_mem]; exact hfx h
    · rw [Set.indicator_of_notMem h]
  have h2 := hT h1
  rw [← Lp.coeFn_nonneg] at h2 ⊢
  filter_upwards [MeasureTheory.LpToLpRestrictCLM_coeFn ℝ (μ := μ) (p := p) B
    (T (extendByZeroB B hB f)), ae_restrict_of_ae h2] with x hx1 hx2
  change 0 ≤
    (MeasureTheory.LpToLpRestrictCLM Ω ℝ ℝ μ p B (T (extendByZeroB B hB f)) : Ω → ℝ) x
  rw [hx1]; exact hx2

theorem restrictCompressOp_spec_props {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ}
    {B : Set Ω} (hB : MeasurableSet B) :
    gelfandRadius (compressOp T B hB) = gelfandRadius (restrictCompressOp T B hB) ∧
    (∀ ν : ℂ, ν ≠ 0 →
      Module.finrank ℂ
          (Module.End.maxGenEigenspace (compressOp T B hB).complexify.toLinearMap ν) =
        Module.finrank ℂ
          (Module.End.maxGenEigenspace (restrictCompressOp T B hB).complexify.toLinearMap ν)) := by
  let ι := extendByZeroB (p := p) (μ := μ) B hB
  let R := MeasureTheory.LpToLpRestrictCLM Ω ℝ ℝ μ p B
  have h1 : compressOp T B hB = ι ∘L (restrictCompressOp T B hB ∘L R) := by
    rw [compressOp_def]; change mInd B hB ∘L T ∘L mInd B hB = _
    rw [← extendByZeroB_comp_restrict_eq_mulOp hB, restrictCompressOp_def]
    dsimp only [ι, R]; simp only [comp_assoc]
  have h2 : restrictCompressOp T B hB = (restrictCompressOp T B hB ∘L R) ∘L ι := by
    rw [comp_assoc, restrict_comp_extendByZeroB_eq_one hB]; rfl
  refine ⟨by rw [h1, gelfandRadius_comp_comm, ← h2], fun ν hν ↦ ?_⟩
  rw [h1, complexify_comp,
    show (restrictCompressOp T B hB).complexify =
      (restrictCompressOp T B hB ∘L R).complexify ∘L ι.complexify from
        by rw [← complexify_comp, ← h2]]
  exact finrank_maxGenEigenspace_comp_comm ι.complexify _ hν

theorem extendByZeroB_comp_mulOp_comp_restrict {A E : Set Ω} (hA : MeasurableSet A)
    (hE : MeasurableSet E) :
    extendByZeroB (p := p) (μ := μ) A hA ∘L
        mInd (μ := μ.restrict A) (p := p) E hE ∘L
        MeasureTheory.LpToLpRestrictCLM Ω ℝ ℝ μ p A =
      mInd (μ := μ) (p := p) (A ∩ E) (hA.inter hE) := by
  ext f
  let r := MeasureTheory.LpToLpRestrictCLM Ω ℝ ℝ μ p A f
  let m := mInd (μ := μ.restrict A) (p := p) E hE r
  have hm_ae :
      (m : Ω → ℝ) =ᵐ[μ.restrict A] fun x ↦ E.indicator (fun _ ↦ (1 : ℝ)) x * f x := by
    filter_upwards [coeFn_mInd (μ := μ.restrict A) (p := p) hE r,
      MeasureTheory.LpToLpRestrictCLM_coeFn ℝ (μ := μ) (p := p) A f] with x hx1 hx2
    rw [← hx2]; exact hx1
  filter_upwards [coeFn_extendByZeroB hA m, ae_restrict_iff' hA |>.mp hm_ae,
    coeFn_mInd (hA.inter hE) f] with x h1 h2 h3
  change (extendByZeroB (p := p) (μ := μ) A hA m : Ω → ℝ) x = _
  rw [h1, h3]; by_cases hxA : x ∈ A
  · rw [Set.indicator_of_mem hxA, h2 hxA]; by_cases hxE : x ∈ E <;> simp [hxA, hxE]
  · simp [hxA]

theorem compressOp_eq_extendByZeroB_comp_restrictCompressOp
    (T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) {B : Set Ω} (hB : MeasurableSet B) :
    compressOp T B hB = extendByZeroB (p := p) (μ := μ) B hB ∘L restrictCompressOp T B hB ∘L
      MeasureTheory.LpToLpRestrictCLM Ω ℝ ℝ μ p B := by
  rw [compressOp_def, restrictCompressOp_def]
  change mInd B hB ∘L T ∘L mInd B hB = _
  rw [← extendByZeroB_comp_restrict_eq_mulOp hB]; simp only [comp_assoc]

theorem finrank_maxGenEigenspace_zero_of_norm_lt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {U : E →L[ℝ] E} (hU : IsCompactOperator U) {ν : ℂ}
    (hν_lt : ‖U‖ < ‖ν‖) :
    Module.finrank ℂ (Module.End.maxGenEigenspace U.complexify.toLinearMap ν) = 0 := by
  by_contra hne
  have hν0 : ν ≠ 0 := norm_pos_iff.mp ((norm_nonneg U).trans_lt hν_lt)
  have hmem := (mem_spectrum_iff_finrank_maxGenEigenspace_ne_zero hU.complexify hν0).mpr hne
  obtain ⟨z, hz⟩ :=
    (hasEigenvalue_complexify_of_mem_spectrum_ne_zero hU hν0 hmem).exists_hasEigenvector
  exact absurd ((norm_le_gelfandRadius_of_eigenvalue_complexify hz.2 hz.apply_eq_smul).trans
    (gelfandRadius_le_norm U)) (not_le_of_gt hν_lt)

end InvariantSigmaAlgebra

/-! ### Part 2: Boolean-atom splitting and measurable-partition multiplicity additivity -/

section PartitionMultiplicity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Boolean atom `⋂ j, (if σ j then A j else (A j)ᶜ)` generated by a finite family
`A : Fin k → Set Ω`. -/
@[expose]
def booleanAtom {k : ℕ} (A : Fin k → Set Ω) (σ : Fin k → Bool) : Set Ω :=
  ⋂ j : Fin k, if σ j then A j else (A j)ᶜ

omit [MeasurableSpace Ω] in
theorem booleanAtom_def {k : ℕ} (A : Fin k → Set Ω) (σ : Fin k → Bool) :
    booleanAtom A σ = ⋂ j : Fin k, if σ j then A j else (A j)ᶜ := rfl

theorem measurableSet_booleanAtom {k : ℕ} {A : Fin k → Set Ω}
    (hA : ∀ j, MeasurableSet (A j)) (σ : Fin k → Bool) : MeasurableSet (booleanAtom A σ) :=
  MeasurableSet.iInter fun j ↦ by cases σ j <;> simp [(hA j).compl, hA j]

omit [MeasurableSpace Ω] in
private lemma pairwiseDisjoint_booleanAtom {k : ℕ} (A : Fin k → Set Ω) :
    Pairwise (Function.onFun Disjoint (booleanAtom A)) := fun σ τ hne ↦ by
  rw [Function.onFun, Set.disjoint_left]; intro x hxσ hxτ
  obtain ⟨j, hj⟩ : ∃ j, σ j ≠ τ j :=
    by_contra fun h ↦ by push Not at h; exact hne (funext h)
  have h1 := Set.mem_iInter.mp hxσ j; have h2 := Set.mem_iInter.mp hxτ j
  cases hσ : σ j <;> cases hτ : τ j <;> simp_all

omit [MeasurableSpace Ω] in
private lemma iUnion_booleanAtom {k : ℕ} (A : Fin k → Set Ω) :
    (⋃ σ : Fin k → Bool, booleanAtom A σ) = Set.univ := by
  classical
  ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨fun j ↦ decide (x ∈ A j),
    Set.mem_iInter.mpr fun j ↦ by by_cases h : x ∈ A j <;> simp [h]⟩

theorem isTInvariantSet_compressOp {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} {A B : Set Ω}
    (hA : IsTInvariantSet T A) (hB : MeasurableSet B) :
    IsTInvariantSet (compressOp T B hB) A := by
  refine ⟨hA.1, ContinuousLinearMap.ext fun f ↦ ?_⟩
  change mInd (μ := μ) (p := p) Aᶜ hA.1.compl (mInd B hB (T (mInd B hB (mInd A hA.1 f)))) = 0
  rw [← comp_apply (mInd Aᶜ _) (mInd B hB), mInd_comm hA.1.compl hB, comp_apply,
    ← comp_apply (mInd B hB) (mInd A _), mInd_comm hB hA.1, comp_apply,
    show mInd Aᶜ hA.1.compl (T (mInd A hA.1 (mInd B hB f))) = 0 from
      DFunLike.congr_fun hA.2 (mInd B hB f), map_zero]

theorem isTInvariantSet_comp_mulOp {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} {A : Set Ω}
    (hA : IsTInvariantSet T A) (η : Lp ℝ ∞ μ) :
    IsTInvariantSet (T ∘L Lp.mulOp (E := ℝ) (p := p) η) A := by
  refine ⟨hA.1, ContinuousLinearMap.ext fun f ↦ ?_⟩
  change mInd (μ := μ) (p := p) Aᶜ hA.1.compl (T (Lp.mulOp η (mInd A hA.1 f))) = 0
  rw [← comp_apply (Lp.mulOp η), Lp.mulOp_comp_mulOp, mul_comm η, ← Lp.mulOp_comp_mulOp,
    comp_apply]
  exact DFunLike.congr_fun hA.2 (Lp.mulOp η f)

theorem compressOp_comp_mulOp_comm {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} {B : Set Ω}
    (hB : MeasurableSet B) (η : Lp ℝ ∞ μ) :
    compressOp (T ∘L Lp.mulOp (E := ℝ) (p := p) η) B hB =
      compressOp T B hB ∘L Lp.mulOp (E := ℝ) (p := p) η := by
  refine ContinuousLinearMap.ext fun f ↦ ?_; simp only [compressOp_def, comp_apply]
  rw [← comp_apply (Lp.mulOp η), Lp.mulOp_comp_mulOp, mul_comm η, ← Lp.mulOp_comp_mulOp,
    comp_apply]

theorem isIdempotentElem_mInd {A : Set Ω} (hA : MeasurableSet A) :
    IsIdempotentElem (mInd (μ := μ) (p := p) A hA) := by
  rw [IsIdempotentElem]; dsimp only [mInd]; rw [← Lp.mulOp_mul]; congr 1; refine Lp.ext ?_
  filter_upwards [Lp.coeFn_mul (TauCeti.linftyIndicator μ A hA) (TauCeti.linftyIndicator μ A hA),
    TauCeti.coeFn_linftyIndicator (μ := μ) hA] with x hm hAx
  rw [hm, Pi.mul_apply, hAx]; by_cases hx : x ∈ A <;> simp [hx]

theorem one_sub_mInd {A : Set Ω} (hA : MeasurableSet A) :
    (1 : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) - mInd (μ := μ) (p := p) A hA =
      mInd (μ := μ) (p := p) Aᶜ hA.compl := by
  dsimp only [mInd]; rw [← Lp.mulOp_one, ← Lp.mulOp_sub]; congr 1; refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (1 : Lp ℝ ∞ μ) (TauCeti.linftyIndicator μ A hA),
    Lp.coeFn_one (E := ℝ) (μ := μ), TauCeti.coeFn_linftyIndicator (μ := μ) hA,
    TauCeti.coeFn_linftyIndicator (μ := μ) hA.compl] with x hs h1 hA1 hAc1
  rw [hs, Pi.sub_apply, h1, hA1, hAc1]; by_cases hx : x ∈ A <;> simp [hx]

theorem compressOp_eq_of_eq (T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) {B C : Set Ω}
    (hB : MeasurableSet B) (hC : MeasurableSet C) (hBC : B = C) :
    compressOp T B hB = compressOp T C hC := by subst hBC; rfl

theorem finrank_compressOp_eq_of_eq (T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) {B C : Set Ω}
    (hB : MeasurableSet B) (hC : MeasurableSet C) (hBC : B = C) (ν : ℂ) :
    Module.finrank ℂ
        (Module.End.maxGenEigenspace (compressOp T B hB).complexify.toLinearMap ν) =
      Module.finrank ℂ
        (Module.End.maxGenEigenspace (compressOp T C hC).complexify.toLinearMap ν) := by
  subst hBC; rfl

theorem compressOp_compressOp_eq_of_subset {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} {B C : Set Ω}
    (hB : MeasurableSet B) (hC : MeasurableSet C) (hBC : B ⊆ C) :
    compressOp (compressOp T C hC) B hB = compressOp T B hB := by
  refine ContinuousLinearMap.ext fun f ↦ ?_; simp only [compressOp_def, comp_apply]
  change mInd B hB (mInd C hC (T (mInd C hC (mInd B hB f)))) = mInd B hB (T (mInd B hB f))
  rw [← comp_apply (mInd C hC) (mInd B hB), ← mInd_inter hC hB,
    mInd_eq_of_eq _ _ (Set.inter_eq_right.mpr hBC),
    ← comp_apply (mInd B hB) (mInd C hC), ← mInd_inter hB hC,
    mInd_eq_of_eq _ _ (Set.inter_eq_left.mpr hBC)]

theorem compressOp_compressOp_eq_zero_of_disjoint {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ}
    {B C : Set Ω} (hB : MeasurableSet B) (hC : MeasurableSet C) (hBC : Disjoint B C) :
    compressOp (compressOp T C hC) B hB = 0 := by
  refine ContinuousLinearMap.ext fun f ↦ ?_; simp only [compressOp_def, comp_apply, zero_apply]
  change mInd B hB (mInd C hC (T (mInd C hC (mInd B hB f)))) = 0
  rw [← comp_apply (mInd C hC) (mInd B hB), mInd_disjoint_eq_zero hC hB hBC.symm, zero_apply,
    map_zero, map_zero, map_zero]

theorem compressOp_compressOp_eq_inter {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} {B C : Set Ω}
    (hB : MeasurableSet B) (hC : MeasurableSet C) :
    compressOp (compressOp T C hC) B hB = compressOp T (C ∩ B) (hC.inter hB) := by
  refine ContinuousLinearMap.ext fun f ↦ ?_; simp only [compressOp_def, comp_apply]
  change mInd B hB (mInd C hC (T (mInd C hC (mInd B hB f)))) =
    mInd (C ∩ B) (hC.inter hB) (T (mInd (C ∩ B) (hC.inter hB) f))
  rw [← comp_apply (mInd C hC) (mInd B hB), ← mInd_inter hC hB,
    ← comp_apply (mInd B hB) (mInd C hC), ← mInd_inter hB hC,
    mInd_eq_of_eq _ _ (Set.inter_comm B C)]

/-- **Schwartz (1961) Lemma 11 (finite Boolean-atom splitting)**: for a compact operator `T` on
`Lp ℝ p μ` and any finite family `A : Fin k → Set Ω` of `T`-invariant sets, the algebraic
multiplicity of `T` at any nonzero `ν : ℂ` equals the sum over all `2^k` Boolean atoms
`booleanAtom A σ` of the algebraic multiplicities of the compressions
`compressOp T (booleanAtom A σ) _`. -/
theorem finrank_maxGenEigenspace_complexify_eq_sum_booleanAtoms
    {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} (hT : IsCompactOperator T) {k : ℕ}
    (A : Fin k → Set Ω) (hA : ∀ j, IsTInvariantSet T (A j)) {ν : ℂ} (hν : ν ≠ 0) :
    Module.finrank ℂ (Module.End.maxGenEigenspace T.complexify.toLinearMap ν) =
      ∑ σ : Fin k → Bool, Module.finrank ℂ (Module.End.maxGenEigenspace
        (compressOp T (booleanAtom A σ)
          (measurableSet_booleanAtom (fun j ↦ (hA j).1) σ)).complexify.toLinearMap ν) := by
  induction k generalizing T with
  | zero =>
    have heq : compressOp T Set.univ MeasurableSet.univ = T := by
      rw [compressOp_def, TauCeti.linftyIndicator_univ, Lp.mulOp_one]; rfl
    rw [Fintype.sum_unique,
      compressOp_eq_of_eq T _ MeasurableSet.univ (by ext x; simp [booleanAtom]), heq]
  | succ k ih =>
    have hsplit := finrank_maxGenEigenspace_complexify_eq_add_of_comp_eq_zero hT
      (isIdempotentElem_mInd (hA 0).1) (by rw [one_sub_mInd]; exact (hA 0).2) hν
    rw [one_sub_mInd (hA 0).1] at hsplit
    set A' : Fin k → Set Ω := fun j ↦ A j.succ
    have ih1 := ih (compressOp_isCompactOperator hT (hA 0).1) A'
      (fun j ↦ isTInvariantSet_compressOp (hA j.succ) (hA 0).1)
    have ih2 := ih (compressOp_isCompactOperator hT (hA 0).1.compl) A'
      (fun j ↦ isTInvariantSet_compressOp (hA j.succ) (hA 0).1.compl)
    change Module.finrank ℂ (Module.End.maxGenEigenspace T.complexify.toLinearMap ν) =
        Module.finrank ℂ (Module.End.maxGenEigenspace
          (compressOp T (A 0) (hA 0).1).complexify.toLinearMap ν) +
        Module.finrank ℂ (Module.End.maxGenEigenspace
          (compressOp T (A 0)ᶜ (hA 0).1.compl).complexify.toLinearMap ν) at hsplit
    rw [hsplit, ih1, ih2]
    let eBool : (Fin (k + 1) → Bool) ≃ Bool × (Fin k → Bool) :=
      { toFun := fun σ ↦ (σ 0, fun j ↦ σ j.succ), invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun σ ↦ funext (Fin.cases rfl fun _ ↦ rfl)
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hsum_eq :
        (∑ σ : Fin (k + 1) → Bool, Module.finrank ℂ (Module.End.maxGenEigenspace
          (compressOp T (booleanAtom A σ)
            (measurableSet_booleanAtom (fun j ↦ (hA j).1) σ)).complexify.toLinearMap ν)) =
          ∑ p : Bool × (Fin k → Bool), Module.finrank ℂ (Module.End.maxGenEigenspace
            (compressOp T (booleanAtom A (Fin.cons p.1 p.2))
              (measurableSet_booleanAtom (fun j ↦ (hA j).1)
                (Fin.cons p.1 p.2))).complexify.toLinearMap ν) :=
      Fintype.sum_equiv eBool _ _ fun σ ↦
        finrank_compressOp_eq_of_eq T _ _ (congrArg (booleanAtom A) (eBool.left_inv σ).symm) ν
    rw [hsum_eq, Fintype.sum_prod_type, Fintype.sum_bool]
    have ht (σ' : Fin k → Bool) :
        A 0 ∩ booleanAtom A' σ' = booleanAtom A (Fin.cons true σ') := by
      ext x; simp [booleanAtom, Fin.forall_fin_succ, A']
    have hf (σ' : Fin k → Bool) :
        (A 0)ᶜ ∩ booleanAtom A' σ' = booleanAtom A (Fin.cons false σ') := by
      ext x; simp [booleanAtom, Fin.forall_fin_succ, A']
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun σ' _ ↦ ?_)
      (Finset.sum_congr rfl fun σ' _ ↦ ?_)
    · rw [compressOp_compressOp_eq_inter, finrank_compressOp_eq_of_eq T _ _ (ht σ') ν]
    · rw [compressOp_compressOp_eq_inter, finrank_compressOp_eq_of_eq T _ _ (hf σ') ν]

/-- A subset `B : Set Ω` is a *Boolean atom union* for `T` (`IsBooleanAtomUnion T B`) if it is
a union of Boolean atoms formed from a finite family of `T`-invariant sets. -/
@[expose] def IsBooleanAtomUnion (T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) (B : Set Ω) : Prop :=
  ∃ (k : ℕ) (A : Fin k → Set Ω) (S : Set (Fin k → Bool)),
    (∀ j, IsTInvariantSet T (A j)) ∧ B = ⋃ σ ∈ S, booleanAtom A σ

theorem IsBooleanAtomUnion.measurableSet {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} {B : Set Ω}
    (hB : IsBooleanAtomUnion T B) : MeasurableSet B := by
  obtain ⟨k, A, S, hA, rfl⟩ := hB
  exact MeasurableSet.biUnion (Set.to_countable S) fun σ _ ↦
    measurableSet_booleanAtom (fun j ↦ (hA j).1) σ

theorem isBooleanAtomUnion_empty (T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) :
    IsBooleanAtomUnion T ∅ :=
  ⟨0, Fin.elim0, ∅, fun j ↦ j.elim0, by simp⟩

theorem isBooleanAtomUnion_of_isTInvariantSet {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} {A : Set Ω}
    (hA : IsTInvariantSet T A) : IsBooleanAtomUnion T A :=
  ⟨1, fun _ ↦ A, {fun _ ↦ true}, fun _ ↦ hA, by ext x; simp [booleanAtom]⟩

theorem isBooleanAtomUnion_compl {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} {B : Set Ω}
    (hB : IsBooleanAtomUnion T B) : IsBooleanAtomUnion T Bᶜ := by
  obtain ⟨k, A, S, hA, rfl⟩ := hB; refine ⟨k, A, Sᶜ, hA, ?_⟩; ext x
  obtain ⟨σ₀, hσ₀⟩ := Set.mem_iUnion.mp (by rw [iUnion_booleanAtom]; trivial :
    x ∈ ⋃ σ : Fin k → Bool, booleanAtom A σ)
  have huniq : ∀ σ, x ∈ booleanAtom A σ ↔ σ = σ₀ := fun σ ↦
    ⟨fun hσ ↦ by_contra fun hne ↦
        Set.disjoint_left.mp (pairwiseDisjoint_booleanAtom A hne) hσ hσ₀,
      fun heq ↦ heq ▸ hσ₀⟩
  simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop]
  exact ⟨fun h ↦ ⟨σ₀, fun hσ₀S ↦ h ⟨σ₀, hσ₀S, hσ₀⟩, hσ₀⟩,
    fun ⟨σ, hσS, hxσ⟩ ⟨τ, hτS, hxτ⟩ ↦
      hσS (((huniq σ).mp hxσ).trans ((huniq τ).mp hxτ).symm ▸ hτS)⟩

private lemma exists_common_booleanAtom_fin {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} :
    ∀ {m : ℕ} (E : Fin m → Set Ω), (∀ j, IsBooleanAtomUnion T (E j)) →
      ∃ (k : ℕ) (A : Fin k → Set Ω) (S : Fin m → Set (Fin k → Bool)),
        (∀ j, IsTInvariantSet T (A j)) ∧ ∀ j, E j = ⋃ σ ∈ S j, booleanAtom A σ
  | 0, _, _ => ⟨0, Fin.elim0, Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩
  | m + 1, E, hE => by
    obtain ⟨k₁, A₁, S', hA₁, hE'⟩ :=
      exists_common_booleanAtom_fin (fun j : Fin m ↦ E j.succ) fun j ↦ hE j.succ
    obtain ⟨k₂, A₂, S₀, hA₂, hE₀⟩ := hE 0
    let A : Fin (k₂ + k₁) → Set Ω := Fin.addCases A₂ A₁
    have hA : ∀ j, IsTInvariantSet T (A j) :=
      Fin.addCases (motive := fun j ↦ IsTInvariantSet T (A j))
        (fun i ↦ by simpa [A] using hA₂ i) (fun i ↦ by simpa [A] using hA₁ i)
    let π₂ : (Fin (k₂ + k₁) → Bool) → (Fin k₂ → Bool) :=
      fun σ i ↦ σ (Fin.castAdd k₁ i)
    let π₁ : (Fin (k₂ + k₁) → Bool) → (Fin k₁ → Bool) :=
      fun σ j ↦ σ (Fin.natAdd k₂ j)
    have hsplit (σ : Fin (k₂ + k₁) → Bool) :
        booleanAtom A σ = booleanAtom A₂ (π₂ σ) ∩ booleanAtom A₁ (π₁ σ) := by
      ext x; simp [booleanAtom, Fin.forall_fin_add, A, π₂, π₁]
    have hpull₂ (T₀ : Set (Fin k₂ → Bool)) :
        (⋃ σ ∈ T₀, booleanAtom A₂ σ) =
          ⋃ σ ∈ π₂ ⁻¹' T₀, booleanAtom A σ := by
      ext x; simp only [Set.mem_iUnion, Set.mem_preimage, exists_prop]
      refine ⟨fun ⟨σ₂, hσ₂, hx₂⟩ ↦ ?_,
        fun ⟨σ, hσ, hx⟩ ↦ ⟨π₂ σ, hσ, (hsplit σ ▸ hx).1⟩⟩
      obtain ⟨σ₁, hx₁⟩ := Set.mem_iUnion.mp (by rw [iUnion_booleanAtom]; trivial :
        x ∈ ⋃ τ : Fin k₁ → Bool, booleanAtom A₁ τ)
      exact ⟨Fin.addCases (motive := fun _ ↦ Bool) σ₂ σ₁, by simpa [π₂] using hσ₂,
        by rw [hsplit]; exact ⟨by simpa [π₂] using hx₂, by simpa [π₁] using hx₁⟩⟩
    have hpull₁ (T₁ : Set (Fin k₁ → Bool)) :
        (⋃ σ ∈ T₁, booleanAtom A₁ σ) =
          ⋃ σ ∈ π₁ ⁻¹' T₁, booleanAtom A σ := by
      ext x; simp only [Set.mem_iUnion, Set.mem_preimage, exists_prop]
      refine ⟨fun ⟨σ₁, hσ₁, hx₁⟩ ↦ ?_,
        fun ⟨σ, hσ, hx⟩ ↦ ⟨π₁ σ, hσ, (hsplit σ ▸ hx).2⟩⟩
      obtain ⟨σ₂, hx₂⟩ := Set.mem_iUnion.mp (by rw [iUnion_booleanAtom]; trivial :
        x ∈ ⋃ τ : Fin k₂ → Bool, booleanAtom A₂ τ)
      exact ⟨Fin.addCases (motive := fun _ ↦ Bool) σ₂ σ₁, by simpa [π₁] using hσ₁,
        by rw [hsplit]; exact ⟨by simpa [π₂] using hx₂, by simpa [π₁] using hx₁⟩⟩
    refine ⟨k₂ + k₁, A, Fin.cons (π₂ ⁻¹' S₀) (fun j ↦ π₁ ⁻¹' S' j), hA,
      Fin.cases ?_ fun j ↦ ?_⟩
    · simpa [hE₀] using hpull₂ S₀
    · simpa [hE' j] using hpull₁ (S' j)

theorem IsBooleanAtomUnion.union {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} {B₁ B₂ : Set Ω}
    (h₁ : IsBooleanAtomUnion T B₁) (h₂ : IsBooleanAtomUnion T B₂) :
    IsBooleanAtomUnion T (B₁ ∪ B₂) := by
  obtain ⟨k, A, S, hA, hE⟩ :=
    exists_common_booleanAtom_fin ![B₁, B₂] (Fin.forall_fin_two.mpr ⟨h₁, h₂⟩)
  refine ⟨k, A, S 0 ∪ S 1, hA, ?_⟩
  have h0 := hE 0; have h1 := hE 1; dsimp at h0 h1; rw [h0, h1]
  ext x; simp [or_and_right, exists_or]

theorem IsBooleanAtomUnion.inter {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} {B₁ B₂ : Set Ω}
    (h₁ : IsBooleanAtomUnion T B₁) (h₂ : IsBooleanAtomUnion T B₂) :
    IsBooleanAtomUnion T (B₁ ∩ B₂) := by
  rw [show B₁ ∩ B₂ = (B₁ᶜ ∪ B₂ᶜ)ᶜ by
    rw [Set.compl_union, compl_compl, compl_compl]]
  exact isBooleanAtomUnion_compl
    ((isBooleanAtomUnion_compl h₁).union (isBooleanAtomUnion_compl h₂))

theorem IsBooleanAtomUnion.diff {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} {B₁ B₂ : Set Ω}
    (h₁ : IsBooleanAtomUnion T B₁) (h₂ : IsBooleanAtomUnion T B₂) :
    IsBooleanAtomUnion T (B₁ \ B₂) :=
  h₁.inter (isBooleanAtomUnion_compl h₂)

theorem isBooleanAtomUnion_finset_biUnion {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} {ι : Type*}
    (s : Finset ι) {B : ι → Set Ω} (hB : ∀ i ∈ s, IsBooleanAtomUnion T (B i)) :
    IsBooleanAtomUnion T (⋃ i ∈ s, B i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isBooleanAtomUnion_empty T
  | @insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (hB a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hB i (Finset.mem_insert_of_mem hi))

theorem finrank_maxGenEigenspace_zero_of_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : E →L[ℝ] E} (hS : S = 0) {ν : ℂ} (hν : ν ≠ 0) :
    Module.finrank ℂ (Module.End.maxGenEigenspace S.complexify.toLinearMap ν) = 0 := by
  subst hS; rw [complexify_zero, toLinearMap_zero]
  have hbot :
      Module.End.maxGenEigenspace (0 : Module.End ℂ (TauCeti.Complexification E)) ν = ⊥ := by
    refine eq_bot_iff.mpr fun x hx ↦ ?_
    rw [Module.End.mem_maxGenEigenspace] at hx; obtain ⟨k, hk⟩ := hx
    have hpow (n : ℕ) :
        (((0 : Module.End ℂ (TauCeti.Complexification E)) - ν • 1) ^ n) x =
          ((-ν) ^ n) • x := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.sub_apply, LinearMap.zero_apply,
          zero_sub, LinearMap.smul_apply, one_apply_eq_self, smul_smul, ← neg_smul,
          ← neg_mul, pow_succ']
    rw [hpow k] at hk; exact (smul_eq_zero.mp hk).resolve_left (pow_ne_zero k (neg_ne_zero.mpr hν))
  rw [hbot, finrank_bot]

private lemma finrank_maxGenEigenspace_empty {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} {ν : ℂ}
    (hν : ν ≠ 0) :
    Module.finrank ℂ (Module.End.maxGenEigenspace
      (compressOp T ∅ MeasurableSet.empty).complexify.toLinearMap ν) = 0 :=
  finrank_maxGenEigenspace_zero_of_eq_zero (by simp [compressOp_def]) hν

theorem finrank_maxGenEigenspace_eq_sum_of_isBooleanAtomUnion_partition
    {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} (hT : IsCompactOperator T) {m : ℕ}
    (E : Fin m → Set Ω) (hE : ∀ j, IsBooleanAtomUnion T (E j))
    (hdisj : Pairwise (Function.onFun Disjoint E)) (hcov : (⋃ j, E j) = Set.univ)
    {ν : ℂ} (hν : ν ≠ 0) :
    Module.finrank ℂ (Module.End.maxGenEigenspace T.complexify.toLinearMap ν) =
      ∑ j : Fin m, Module.finrank ℂ (Module.End.maxGenEigenspace
        (compressOp T (E j) (hE j).measurableSet).complexify.toLinearMap ν) := by
  classical
  obtain ⟨k, A, S, hA, hE_eq⟩ := exists_common_booleanAtom_fin E hE
  let f : (Fin k → Bool) → ℕ := fun σ ↦ Module.finrank ℂ (Module.End.maxGenEigenspace
    (compressOp T (booleanAtom A σ)
      (measurableSet_booleanAtom (fun i ↦ (hA i).1) σ)).complexify.toLinearMap ν)
  have hf_empty : ∀ σ, booleanAtom A σ = ∅ → f σ = 0 := fun σ hσ ↦ by
    dsimp [f]; rw [finrank_compressOp_eq_of_eq T _ MeasurableSet.empty hσ ν]
    exact finrank_maxGenEigenspace_empty hν
  have hpiece (j : Fin m) :
      Module.finrank ℂ (Module.End.maxGenEigenspace
          (compressOp T (E j) (hE j).measurableSet).complexify.toLinearMap ν) =
        ∑ σ ∈ (S j).toFinset, f σ := by
    rw [finrank_maxGenEigenspace_complexify_eq_sum_booleanAtoms
      (compressOp_isCompactOperator hT (hE j).measurableSet) A
      (fun i ↦ isTInvariantSet_compressOp (hA i) (hE j).measurableSet) hν]
    have hterm (σ : Fin k → Bool) :
        Module.finrank ℂ (Module.End.maxGenEigenspace
          (compressOp (compressOp T (E j) (hE j).measurableSet) (booleanAtom A σ)
            (measurableSet_booleanAtom (fun i ↦ (hA i).1) σ)).complexify.toLinearMap ν) =
          if σ ∈ S j then f σ else 0 := by
      by_cases hσ : σ ∈ S j
      · simp only [hσ, ↓reduceIte, f]
        rw [compressOp_compressOp_eq_of_subset _ (hE j).measurableSet
          (by rw [hE_eq j]; exact Set.subset_biUnion_of_mem hσ)]
      · simp only [hσ, ↓reduceIte]
        have hdisj_σ : Disjoint (booleanAtom A σ) (E j) := by
          rw [hE_eq j, Set.disjoint_iUnion₂_right]
          exact fun τ hτ ↦ pairwiseDisjoint_booleanAtom A (fun heq ↦ hσ (heq ▸ hτ))
        exact finrank_maxGenEigenspace_zero_of_eq_zero
          (compressOp_compressOp_eq_zero_of_disjoint _ (hE j).measurableSet hdisj_σ) hν
    simp_rw [hterm, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext σ; simp) fun _ _ ↦ rfl
  rw [finrank_maxGenEigenspace_complexify_eq_sum_booleanAtoms hT A hA hν]
  simp_rw [hpiece]
  have hsum_swap : (∑ j : Fin m, ∑ σ ∈ (S j).toFinset, f σ) =
      ∑ σ : Fin k → Bool, ∑ j : Fin m, (if σ ∈ S j then f σ else 0) := by
    have h1 (j : Fin m) : ∑ σ ∈ (S j).toFinset, f σ =
        ∑ σ : Fin k → Bool, (if σ ∈ S j then f σ else 0) := by
      rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl
    simp_rw [h1]; exact Finset.sum_comm
  rw [hsum_swap]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  by_cases hne : (booleanAtom A σ).Nonempty
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ x : x ∈ ⋃ j, E j)
    have hσj₀ : σ ∈ S j₀ := by
      rw [hE_eq j₀] at hj₀; obtain ⟨τ, hτ, hxτ⟩ := Set.mem_iUnion₂.mp hj₀
      exact (by_contra fun h ↦
        Set.disjoint_left.mp (pairwiseDisjoint_booleanAtom A h) hx hxτ : σ = τ) ▸ hτ
    have huniq : ∀ j, j ≠ j₀ → σ ∉ S j := fun j hj hσj ↦
      Set.disjoint_left.mp (hdisj hj) (by rw [hE_eq j]; exact Set.mem_biUnion hσj hx) hj₀
    rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [huniq j hj]) (by simp)]
    change f σ = if σ ∈ S j₀ then f σ else 0; simp [hσj₀]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact Eq.trans (hf_empty σ hne) (Finset.sum_eq_zero fun j _ ↦ by
      split_ifs <;> simp [hf_empty σ hne]).symm


private lemma gelfandRadius_compressOp_booleanAtoms {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ}
    (hT : IsCompactOperator T) {k : ℕ} (A : Fin k → Set Ω)
    (hA : ∀ j, IsTInvariantSet T (A j)) :
    gelfandRadius T =
      Finset.univ.sup' Finset.univ_nonempty fun σ : Fin k → Bool ↦
        gelfandRadius (compressOp T (booleanAtom A σ)
          (measurableSet_booleanAtom (fun j ↦ (hA j).1) σ)) := by
  induction k generalizing T with
  | zero =>
    have heq : compressOp T Set.univ MeasurableSet.univ = T := by
      rw [compressOp_def, TauCeti.linftyIndicator_univ, Lp.mulOp_one]; rfl
    refine le_antisymm ?_ (Finset.sup'_le _ _ fun σ _ ↦ ?_)
    · refine le_trans ?_ (Finset.le_sup' (fun σ : Fin 0 → Bool ↦ gelfandRadius (compressOp T
        (booleanAtom A σ) (measurableSet_booleanAtom (fun j ↦ (hA j).1) σ)))
        (Finset.mem_univ Fin.elim0))
      rw [compressOp_eq_of_eq T _ MeasurableSet.univ (by ext x; simp [booleanAtom]), heq]
    · rw [compressOp_eq_of_eq T _ MeasurableSet.univ (by ext x; simp [booleanAtom]), heq]
  | succ k ih =>
    have hsplit := gelfandRadius_eq_max_real_of_comp_eq_zero hT
      (isIdempotentElem_mInd (hA 0).1) (by rw [one_sub_mInd]; exact (hA 0).2)
    rw [one_sub_mInd (hA 0).1] at hsplit
    set A' : Fin k → Set Ω := fun j ↦ A j.succ
    have ih1 := ih (compressOp_isCompactOperator hT (hA 0).1) A'
      (fun j ↦ isTInvariantSet_compressOp (hA j.succ) (hA 0).1)
    have ih2 := ih (compressOp_isCompactOperator hT (hA 0).1.compl) A'
      (fun j ↦ isTInvariantSet_compressOp (hA j.succ) (hA 0).1.compl)
    change gelfandRadius T = max (gelfandRadius (compressOp T (A 0) (hA 0).1))
      (gelfandRadius (compressOp T (A 0)ᶜ (hA 0).1.compl)) at hsplit
    rw [hsplit, ih1, ih2]
    have ht (σ' : Fin k → Bool) :
        gelfandRadius (compressOp (compressOp T (A 0) (hA 0).1) (booleanAtom A' σ')
            (measurableSet_booleanAtom (fun j ↦ (hA j.succ).1) σ')) =
          gelfandRadius (compressOp T (booleanAtom A (Fin.cons true σ'))
            (measurableSet_booleanAtom (fun j ↦ (hA j).1) (Fin.cons true σ'))) := by
      rw [compressOp_compressOp_eq_inter]; congr 1; apply compressOp_eq_of_eq
      ext x; simp [booleanAtom, Fin.forall_fin_succ, A']
    have hf (σ' : Fin k → Bool) :
        gelfandRadius (compressOp (compressOp T (A 0)ᶜ (hA 0).1.compl) (booleanAtom A' σ')
            (measurableSet_booleanAtom (fun j ↦ (hA j.succ).1) σ')) =
          gelfandRadius (compressOp T (booleanAtom A (Fin.cons false σ'))
            (measurableSet_booleanAtom (fun j ↦ (hA j).1) (Fin.cons false σ'))) := by
      rw [compressOp_compressOp_eq_inter]; congr 1; apply compressOp_eq_of_eq
      ext x; simp [booleanAtom, Fin.forall_fin_succ, A']
    let F : (Fin (k + 1) → Bool) → ℝ := fun σ ↦ gelfandRadius
      (compressOp T (booleanAtom A σ) (measurableSet_booleanAtom (fun j ↦ (hA j).1) σ))
    refine le_antisymm (max_le ?_ ?_) ?_
    · refine Finset.sup'_le _ _ fun σ' _ ↦ ?_
      rw [ht σ']; exact Finset.le_sup' F (Finset.mem_univ (Fin.cons true σ'))
    · refine Finset.sup'_le _ _ fun σ' _ ↦ ?_
      rw [hf σ']; exact Finset.le_sup' F (Finset.mem_univ (Fin.cons false σ'))
    · refine Finset.sup'_le _ _ fun σ _ ↦ ?_
      have hcons : σ = Fin.cons (σ 0) (fun j ↦ σ j.succ) :=
        funext (Fin.cases rfl fun _ ↦ rfl)
      have hle : gelfandRadius (compressOp T (booleanAtom A σ)
          (measurableSet_booleanAtom (fun j ↦ (hA j).1) σ)) =
          gelfandRadius (compressOp T (booleanAtom A (Fin.cons (σ 0) (fun j ↦ σ j.succ)))
            (measurableSet_booleanAtom (fun j ↦ (hA j).1) _)) := by
        congr 1; exact compressOp_eq_of_eq T _ _ (congrArg (booleanAtom A) hcons)
      rw [hle]
      cases h0 : σ 0
      · rw [← hf (fun j ↦ σ j.succ)]
        exact le_max_of_le_right (Finset.le_sup'
          (fun τ : Fin k → Bool ↦ gelfandRadius
            (compressOp (compressOp T (A 0)ᶜ (hA 0).1.compl)
              (booleanAtom A' τ) (measurableSet_booleanAtom (fun j ↦ (hA j.succ).1) τ)))
          (Finset.mem_univ (fun j ↦ σ j.succ)))
      · rw [← ht (fun j ↦ σ j.succ)]
        exact le_max_of_le_left (Finset.le_sup'
          (fun τ : Fin k → Bool ↦ gelfandRadius
            (compressOp (compressOp T (A 0) (hA 0).1)
              (booleanAtom A' τ) (measurableSet_booleanAtom (fun j ↦ (hA j.succ).1) τ)))
          (Finset.mem_univ (fun j ↦ σ j.succ)))

theorem gelfandRadius_eq_sup_of_isBooleanAtomUnion_partition
    {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} (hT : IsCompactOperator T) {m : ℕ} (hm : 0 < m)
    (E : Fin m → Set Ω) (hE : ∀ j, IsBooleanAtomUnion T (E j))
    (hcov : (⋃ j, E j) = Set.univ) :
    gelfandRadius T = Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun j : Fin m ↦
      gelfandRadius (compressOp T (E j) (hE j).measurableSet) := by
  classical
  obtain ⟨k, A, S, hA, hE_eq⟩ := exists_common_booleanAtom_fin E hE
  let g : (Fin k → Bool) → ℝ := fun σ ↦ gelfandRadius (compressOp T (booleanAtom A σ)
    (measurableSet_booleanAtom (fun i ↦ (hA i).1) σ))
  have hg_empty : ∀ σ, booleanAtom A σ = ∅ → g σ = 0 := fun σ hσ ↦ by
    dsimp [g]; rw [compressOp_eq_of_eq T _ MeasurableSet.empty hσ]
    simp [compressOp_def]
  have hpiece (j : Fin m) :
      gelfandRadius (compressOp T (E j) (hE j).measurableSet) =
        Finset.univ.sup' Finset.univ_nonempty fun σ : Fin k → Bool ↦
          if σ ∈ S j then g σ else 0 := by
    rw [gelfandRadius_compressOp_booleanAtoms
      (compressOp_isCompactOperator hT (hE j).measurableSet)
      A (fun i ↦ isTInvariantSet_compressOp (hA i) (hE j).measurableSet)]
    refine congrArg₂ _ rfl (funext fun σ ↦ ?_)
    by_cases hσ : σ ∈ S j
    · simp only [hσ, ↓reduceIte, g]
      rw [compressOp_compressOp_eq_of_subset _ (hE j).measurableSet
        (by rw [hE_eq j]; exact Set.subset_biUnion_of_mem hσ)]
    · simp only [hσ, ↓reduceIte]
      have hdisj_σ : Disjoint (booleanAtom A σ) (E j) := by
        rw [hE_eq j, Set.disjoint_iUnion₂_right]
        exact fun τ hτ ↦ pairwiseDisjoint_booleanAtom A (fun heq ↦ hσ (heq ▸ hτ))
      rw [compressOp_compressOp_eq_zero_of_disjoint _ (hE j).measurableSet hdisj_σ,
        gelfandRadius_zero]
  rw [gelfandRadius_compressOp_booleanAtoms hT A hA]
  let F_E : Fin m → ℝ := fun j ↦ gelfandRadius (compressOp T (E j) (hE j).measurableSet)
  refine le_antisymm (Finset.sup'_le _ _ fun σ _ ↦ ?_) (Finset.sup'_le _ _ fun j _ ↦ ?_)
  · by_cases hne : (booleanAtom A σ).Nonempty
    · obtain ⟨x, hx⟩ := hne
      obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ x : x ∈ ⋃ j, E j)
      have hσj₀ : σ ∈ S j₀ := by
        rw [hE_eq j₀] at hj₀; obtain ⟨τ, hτ, hxτ⟩ := Set.mem_iUnion₂.mp hj₀
        exact (by_contra fun h ↦
          Set.disjoint_left.mp (pairwiseDisjoint_booleanAtom A h) hx hxτ : σ = τ) ▸ hτ
      have hle : g σ ≤ F_E j₀ := by
        dsimp only [F_E]; rw [hpiece j₀]
        refine (by simp [hσj₀] : g σ ≤ if σ ∈ S j₀ then g σ else 0).trans
          (Finset.le_sup' (fun τ ↦ if τ ∈ S j₀ then g τ else 0) (Finset.mem_univ σ))
      exact hle.trans (Finset.le_sup' F_E (Finset.mem_univ j₀))
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact (hg_empty σ hne).le.trans <|
        (gelfandRadius_nonneg _).trans (Finset.le_sup' F_E (Finset.mem_univ ⟨0, hm⟩))
  · rw [hpiece j]; refine Finset.sup'_le _ _ fun σ _ ↦ ?_
    split_ifs
    · exact Finset.le_sup' g (Finset.mem_univ σ)
    · exact (gelfandRadius_nonneg _).trans (Finset.le_sup' g (Finset.mem_univ σ))

theorem ae_tendsto_of_tsum_symmDiff_lt_top {ν : Measure Ω} {E : ℕ → Set Ω} {S : Set Ω}
    (hsum : (∑' n : ℕ, ν (symmDiff S (E n))) < ∞) (hμν : μ ≪ ν) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ (E n).indicator (fun _ ↦ (1 : ℝ)) x) atTop
      (𝓝 (S.indicator (fun _ ↦ (1 : ℝ)) x)) := by
  have hbc : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ symmDiff S (E n) :=
    hμν (ae_iff.mp (ae_eventually_notMem (ne_top_of_lt hsum)))
  filter_upwards [hbc] with x hx
  refine tendsto_const_nhds.congr' (hx.mono fun n hn ↦ ?_)
  have hmem : x ∈ E n ↔ x ∈ S := by
    by_contra hne; exact hn (by simp only [Set.mem_symmDiff]; tauto)
  by_cases hs : x ∈ S <;> simp [hs, hmem]

theorem exists_booleanAtomUnion_symmDiff_lt {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ}
    {ν : Measure Ω} [IsFiniteMeasure ν] {S : Set Ω}
    (hS : MeasurableSet[invariantSigmaAlgebra T] S) :
    ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ B : Set Ω, IsBooleanAtomUnion T B ∧ ν (symmDiff S B) < ε := by
  let C : Set (Set Ω) := {S : Set Ω | MeasurableSet S ∧ ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ B : Set Ω, IsBooleanAtomUnion T B ∧ ν (symmDiff S B) < ε}
  suffices S ∈ C from this.2
  rw [invariantSigmaAlgebra_def] at hS
  refine MeasurableSpace.generateFrom_induction {A : Set Ω | IsTInvariantSet T A}
    (fun S _ ↦ S ∈ C) ?_ ?_ ?_ ?_ S hS
  · intro A (hA : IsTInvariantSet T A) _
    exact ⟨hA.1, fun _ hε ↦
      ⟨A, isBooleanAtomUnion_of_isTInvariantSet hA, by simpa using hε⟩⟩
  · exact ⟨MeasurableSet.empty,
      fun _ hε ↦ ⟨∅, isBooleanAtomUnion_empty T, by simpa using hε⟩⟩
  · intro S _ hSC
    exact ⟨hSC.1.compl, fun ε hε ↦ by
      obtain ⟨B, hB, hlt⟩ := hSC.2 ε hε
      exact ⟨Bᶜ, isBooleanAtomUnion_compl hB,
        (congrArg ν (by ext x; simp [Set.mem_symmDiff])).trans_lt hlt⟩⟩
  · intro f _ hf
    refine ⟨MeasurableSet.iUnion fun n ↦ (hf n).1, fun ε hε ↦ ?_⟩
    by_cases hεtop : ε = ∞
    · subst hεtop; exact ⟨∅, isBooleanAtomUnion_empty T, measure_lt_top ν _⟩
    let U : ℕ → Set Ω := fun N ↦ ⋃ k ∈ Finset.range N, f k
    have hU_eq : (⋃ N, U N) = ⋃ n, f n := by
      ext x; simp only [U, Set.mem_iUnion, Finset.mem_range, exists_prop]
      exact ⟨fun ⟨_, k, _, h⟩ ↦ ⟨k, h⟩,
        fun ⟨k, h⟩ ↦ ⟨k + 1, k, Nat.lt_succ_self _, h⟩⟩
    have hmono : Monotone U := fun a b hab x hx ↦ by
      obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr
        (lt_of_lt_of_le (Finset.mem_range.mp hk) hab), hxk⟩
    have ht : Tendsto (fun N ↦ ν (U N)) atTop (𝓝 (ν (⋃ n, f n))) :=
      hU_eq ▸ tendsto_measure_iUnion_atTop hmono
    have hlim0 : Tendsto (fun N ↦ ν (⋃ n, f n) - ν (U N)) atTop (𝓝 0) := by
      rw [← tsub_self (ν (⋃ n, f n))]
      exact ENNReal.Tendsto.sub tendsto_const_nhds ht (Or.inl (measure_ne_top ν _))
    have hε4 : 0 < ε / 4 := ENNReal.div_pos hε.ne' (by norm_num)
    obtain ⟨N, hN_le⟩ := ENNReal.tendsto_atTop_zero.mp hlim0 (ε / 4) hε4
    have hN : ν ((⋃ n, f n) \ U N) < ε / 2 := by
      have hsub : U N ⊆ ⋃ n, f n := Set.iUnion₂_subset fun k _ ↦ Set.subset_iUnion f k
      have hm : MeasurableSet (U N) :=
        MeasurableSet.biUnion (Set.to_countable _) fun k _ ↦ (hf k).1
      rw [measure_sdiff hsub hm.nullMeasurableSet (measure_ne_top ν _)]
      refine (hN_le N le_rfl).trans_lt ?_
      rw [show ε / 4 = (ε / 2) / 2 by
        simp only [div_eq_mul_inv, mul_assoc]; congr 1
        rw [← ENNReal.mul_inv (by simp) (by simp)]; norm_num]
      exact ENNReal.half_lt_self (ENNReal.div_pos hε.ne' (by norm_num)).ne'
        (ENNReal.div_ne_top hεtop (by norm_num : (2 : ℝ≥0∞) ≠ 0))
    have hε2 : ∀ k : Fin N, ∃ B_k, IsBooleanAtomUnion T B_k ∧
        ν (symmDiff (f k) B_k) < (ε / 2) / (N + 1 : ℕ) := fun k ↦
      (hf k).2 _ (ENNReal.div_pos (ENNReal.div_pos hε.ne' (by norm_num)).ne'
        (ENNReal.natCast_ne_top _))
    choose B hB hB_lt using hε2
    refine ⟨⋃ k : Fin N, B k, ?_, ?_⟩
    · rw [show (⋃ k : Fin N, B k) = ⋃ k ∈ Finset.univ, B k by ext x; simp]
      exact isBooleanAtomUnion_finset_biUnion _ fun k _ ↦ hB k
    · have hU_fin : U N = ⋃ k : Fin N, f k := by
        ext x; simp only [U, Set.mem_iUnion, Finset.mem_range, exists_prop]
        exact ⟨fun ⟨k, hk, hx⟩ ↦ ⟨⟨k, hk⟩, hx⟩,
          fun ⟨k, hx⟩ ↦ ⟨k, k.isLt, hx⟩⟩
      have htri : symmDiff (⋃ n, f n) (⋃ k : Fin N, B k) ⊆
          ((⋃ n, f n) \ U N) ∪ symmDiff (U N) (⋃ k : Fin N, B k) := fun x hx ↦ by
        rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
        · by_cases hxU : x ∈ U N <;>
            [exact Or.inr (Or.inl ⟨hxU, hx2⟩); exact Or.inl ⟨hx1, hxU⟩]
        · refine Or.inr (Or.inr ⟨hx1, fun hxU ↦ hx2 ?_⟩)
          obtain ⟨k, _, hxk⟩ := Set.mem_iUnion₂.mp hxU; exact Set.mem_iUnion.mpr ⟨k, hxk⟩
      have hsd :
          symmDiff (U N) (⋃ k : Fin N, B k) ⊆ ⋃ k : Fin N, symmDiff (f k) (B k) := by
        rw [hU_fin]; intro x hx
        simp only [Set.mem_symmDiff, Set.mem_iUnion, not_exists] at hx ⊢
        rcases hx with ⟨⟨k, hfk⟩, hnb⟩ | ⟨⟨k, hbk⟩, hnf⟩ <;>
          [exact ⟨k, Or.inl ⟨hfk, hnb k⟩⟩; exact ⟨k, Or.inr ⟨hbk, hnf k⟩⟩]
      have hsum_le : (∑ _k : Fin N, (ε / 2) / (N + 1 : ℕ)) ≤ ε / 2 := by
        by_cases hN0 : N = 0
        · subst hN0; simp
        · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_div_assoc', ENNReal.div_le_iff (by positivity) (ENNReal.natCast_ne_top _),
            mul_comm (N : ℝ≥0∞)]
          exact mul_le_mul' le_rfl (by exact_mod_cast Nat.le_succ N)
      have h_sum : ∑ k : Fin N, ν (symmDiff (f k) (B k)) ≤ ε / 2 :=
        (Finset.sum_le_sum fun k _ ↦ (hB_lt k).le).trans hsum_le
      calc ν (symmDiff (⋃ n, f n) (⋃ k : Fin N, B k))
          ≤ ν ((⋃ n, f n) \ U N) + ν (symmDiff (U N) (⋃ k : Fin N, B k)) :=
            (measure_mono htri).trans (measure_union_le _ _)
        _ ≤ ν ((⋃ n, f n) \ U N) + ∑ k : Fin N, ν (symmDiff (f k) (B k)) := by
            gcongr; exact (measure_mono hsd).trans ((measure_iUnion_le _).trans_eq (tsum_fintype _))
        _ < ε / 2 + ε / 2 := ENNReal.add_lt_add_of_lt_of_le
            (ne_top_of_le_ne_top (ENNReal.div_ne_top hεtop (by norm_num : (2 : ℝ≥0∞) ≠ 0))
              h_sum)
            hN h_sum
        _ = ε := ENNReal.add_halves ε

end PartitionMultiplicity

end MeasureTheory.Lp
