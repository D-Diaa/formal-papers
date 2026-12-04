module

public import PaperLib.Probability.Contextuality.Cyclic

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# CbD Cyclic Markov-Gluing Upper Bound and Anti-Periodic PR-Box Cycle

This module establishes the sharp universal Markov-gluing upper bound on the contextuality degree
of cyclic binary content-context families of rank `n ≥ 2` on `ZMod n` and proves exact saturation
`contextualityDegree = 1` by the canonical anti-periodic Popescu--Rohrlich / Liar cycle.

## Main declarations

* `ProbabilityTheory.cyclic_contextualityDegree_le`,
  `ProbabilityTheory.cyclic_contextualityDegree_le_one`: sharp Markov-gluing upper bound
  `contextualityDegree ≤ 1 - couplingDist (marginal k₀ k₀) (marginal k₀ (k₀ - 1))` (`≤ 1`)
  for every cyclic binary system of rank `n ≥ 2`.
* `ProbabilityTheory.cyclicPRBoxLaws`, `ProbabilityTheory.cyclicPRBox`,
  `ProbabilityTheory.cyclicPRBox_contextualityDegree_eq`,
  `ProbabilityTheory.cyclicPRBox_isContextual`: canonical anti-periodic Popescu--Rohrlich / Liar
  cycle of rank `n ≥ 2` and proof that it attains `contextualityDegree = 1` and is contextual.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti
open scoped BigOperators ENNReal

namespace ProbabilityTheory

/-! ### Finite-Support Probability Measures and Cyclic Cell Coordinates -/

section CyclicMarkovHelpers

private abbrev CyclicCtxSpace (n : ℕ) (j : ZMod n) :=
  ∀ _ : {i : ZMod n // cyclicInc n i j}, Bool

private lemma one_ne_zero_of_two_le {n : ℕ} (hn : 2 ≤ n) : (1 : ZMod n) ≠ 0 := by
  intro h; have hv := congrArg ZMod.val h
  rw [ZMod.val_zero, ZMod.val_one'' (by omega : n ≠ 1)] at hv; exact one_ne_zero hv

private def finProbMeasure {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    (w : Ω → ℝ) (hw0 : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1) :
    ProbabilityMeasure Ω :=
  ⟨Measure.sum fun x ↦ ENNReal.ofReal (w x) • Measure.dirac x, ⟨by
    simp only [Measure.sum_apply _ .univ, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ .univ, indicator_univ, Pi.one_apply, mul_one, tsum_fintype]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hw0 x), hsum, ENNReal.ofReal_one]⟩⟩

private lemma finProbMeasure_real_singleton {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (w : Ω → ℝ) (hw0 : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1)
    (x : Ω) :
    (finProbMeasure w hw0 hsum : Measure Ω).real {x} = w x := by
  rw [measureReal_def]
  simp only [finProbMeasure, ProbabilityMeasure.coe_mk, Measure.sum_apply _ (.singleton x),
    _root_.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (.singleton x), tsum_fintype]
  rw [Finset.sum_eq_single x]
  · simp [ENNReal.toReal_ofReal (hw0 x)]
  · intro x' _ hne; simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ x) hmem

private lemma finProbMeasure_map_real_set {Ω β : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [MeasurableSpace β] [DiscreteMeasurableSpace β]
    (w : Ω → ℝ) (hw0 : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1)
    (f : Ω → β) (s : Set β) [DecidablePred (fun x ↦ f x ∈ s)] :
    ((finProbMeasure w hw0 hsum).map f : Measure β).real s =
      ∑ x : Ω, w x * (if f x ∈ s then (1 : ℝ) else 0) := by
  rw [measureReal_def, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply Measurable.of_discrete (DiscreteMeasurableSpace.forall_measurableSet s),
    ← measureReal_def]
  have hpre : (f ⁻¹' s) =
      ⋃ x ∈ (Finset.univ : Finset Ω).filter (fun x ↦ f x ∈ s), ({x} : Set Ω) := by
    ext x; simp
  rw [hpre, measureReal_biUnion_finset
    (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy) (fun _ _ ↦ .singleton _),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [finProbMeasure_real_singleton]; split_ifs <;> ring

private lemma finProbMeasure_map_real_singleton {Ω β : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [MeasurableSpace β] [DiscreteMeasurableSpace β] [DecidableEq β]
    (w : Ω → ℝ) (hw0 : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1) (f : Ω → β) (y : β) :
    ((finProbMeasure w hw0 hsum).map f : Measure β).real {y} =
      ∑ x : Ω, w x * (if f x = y then (1 : ℝ) else 0) := by
  simpa using finProbMeasure_map_real_set w hw0 hsum f {y}

private lemma probMeasure_eq_of_real_singleton {β : Type*} [MeasurableSpace β]
    [Countable β] (μ ν : ProbabilityMeasure β)
    (h : ∀ y : β, (μ : Measure β).real {y} = (ν : Measure β).real {y}) :
    (μ : Measure β) = (ν : Measure β) := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top (μ : Measure β) {y}),
    ← ENNReal.ofReal_toReal (measure_ne_top (ν : Measure β) {y}),
    ← measureReal_def, ← measureReal_def, h y]

private def cyclicCtxEmbed {n : ℕ} (hn : 2 ≤ n) (c : ZMod n) (s : Bool × Bool) :
    CyclicCtxSpace n c :=
  have _ := hn
  fun q ↦ if q.1 = c then s.1 else s.2

private lemma cyclicCtxEmbed_self {n : ℕ} (hn : 2 ≤ n) (c : ZMod n) (s : Bool × Bool) :
    cyclicCtxEmbed hn c s ⟨c, cyclicInc_self n c⟩ = s.1 := by
  simp [cyclicCtxEmbed]

private lemma cyclicCtxEmbed_succ {n : ℕ} (hn : 2 ≤ n) (c : ZMod n) (s : Bool × Bool) :
    cyclicCtxEmbed hn c s ⟨c + 1, cyclicInc_succ_self n c⟩ = s.2 := by
  have hne : c + 1 ≠ c := fun h ↦
    one_ne_zero_of_two_le hn (add_left_cancel (h.trans (add_zero c).symm))
  simp [cyclicCtxEmbed, hne]

private lemma cyclicCtxEmbed_surj {n : ℕ} (hn : 2 ≤ n) (c : ZMod n)
    (y : CyclicCtxSpace n c) :
    cyclicCtxEmbed hn c (y ⟨c, cyclicInc_self n c⟩, y ⟨c + 1, cyclicInc_succ_self n c⟩) = y := by
  have hne : c + 1 ≠ c := fun h ↦
    one_ne_zero_of_two_le hn (add_left_cancel (h.trans (add_zero c).symm))
  ext ⟨i, hi⟩; rcases hi with rfl | rfl <;> simp [cyclicCtxEmbed, hne]

private lemma cyclicCtxEmbed_bijective {n : ℕ} (hn : 2 ≤ n) (c : ZMod n) :
    Function.Bijective (cyclicCtxEmbed hn c) :=
  ⟨fun s t h ↦ Prod.ext
      (by simpa [cyclicCtxEmbed_self] using congrFun h ⟨c, cyclicInc_self n c⟩)
      (by simpa [cyclicCtxEmbed_succ] using congrFun h ⟨c + 1, cyclicInc_succ_self n c⟩),
    fun y ↦ ⟨_, cyclicCtxEmbed_surj hn c y⟩⟩

private def cyclicCell {n : ℕ} (hn : 2 ≤ n)
    (laws : ∀ j : ZMod n, ProbabilityMeasure (CyclicCtxSpace n j))
    (c : ZMod n) (s : Bool × Bool) : ℝ :=
  (laws c : Measure _).real {cyclicCtxEmbed hn c s}

private lemma sum_cyclicCell {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (laws : ∀ j : ZMod n, ProbabilityMeasure (CyclicCtxSpace n j)) (c : ZMod n) :
    ∑ s : Bool × Bool, cyclicCell hn laws c s = 1 := by
  classical
  have := Fintype.ofFinite (CyclicCtxSpace n c)
  have hsum : ∑ s : Bool × Bool, (laws c : Measure (CyclicCtxSpace n c)).real
      {cyclicCtxEmbed hn c s} = ∑ y : CyclicCtxSpace n c, (laws c : Measure _).real {y} :=
    Fintype.sum_bijective (cyclicCtxEmbed hn c) (cyclicCtxEmbed_bijective hn c) _ _ fun _ ↦ rfl
  simp only [cyclicCell]
  change ∑ s : Bool × Bool,
    (laws c : Measure (CyclicCtxSpace n c)).real {cyclicCtxEmbed hn c s} = 1
  rw [hsum, ← measureReal_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
    (fun _ _ ↦ .singleton _)]
  have huniv : (⋃ y ∈ (Finset.univ : Finset (CyclicCtxSpace n c)),
      ({y} : Set (CyclicCtxSpace n c))) = Set.univ := by ext y; simp
  rw [huniv, probReal_univ]

private lemma cyclicCell_coord_sum {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (laws : ∀ j : ZMod n, ProbabilityMeasure (CyclicCtxSpace n j))
    (c i : ZMod n) (hi : cyclicInc n i c) (b : Bool) :
    (∑ s : Bool × Bool, if (if i = c then s.1 else s.2) = b then cyclicCell hn laws c s else 0) =
      (((cyclicSystem laws).marginal i c hi : Measure Bool).real {b}) := by
  have hcoe : (((cyclicSystem laws).marginal i c hi : Measure Bool)) =
      (laws c : Measure (CyclicCtxSpace n c)).map (fun y ↦ y ⟨i, hi⟩) :=
    ContentContextFamily.coe_marginal (cyclicSystem laws) i c hi
  rw [hcoe, measureReal_def, Measure.map_apply Measurable.of_discrete (.singleton b),
    ← measureReal_def]
  have hne : c + 1 ≠ c := fun h ↦
    one_ne_zero_of_two_le hn (add_left_cancel (h.trans (add_zero c).symm))
  have hpre : ((fun y : CyclicCtxSpace n c ↦ y ⟨i, hi⟩) ⁻¹' {b}) =
      ⋃ s ∈ (Finset.univ : Finset (Bool × Bool)).filter
        (fun s ↦ (if i = c then s.1 else s.2) = b),
        ({cyclicCtxEmbed hn c s} : Set (CyclicCtxSpace n c)) := by
    ext y; constructor
    · intro hy; rw [← cyclicCtxEmbed_surj hn c y] at hy ⊢
      simp only [Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, exists_prop]
      refine ⟨(y ⟨c, cyclicInc_self n c⟩, y ⟨c + 1, cyclicInc_succ_self n c⟩), ?_, rfl⟩
      rcases hi with rfl | rfl
      · simpa [cyclicCtxEmbed_self] using hy
      · simpa [hne, cyclicCtxEmbed_succ] using hy
    · simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop,
        Set.mem_singleton_iff, Set.mem_preimage]
      rintro ⟨s, hs, rfl⟩
      rcases hi with rfl | rfl
      · simpa [cyclicCtxEmbed_self] using hs
      · simpa [hne, cyclicCtxEmbed_succ] using hs
  rw [hpre, measureReal_biUnion_finset
    (fun s _ t _ hst ↦ Set.disjoint_singleton.mpr
      (fun heq ↦ hst ((cyclicCtxEmbed_bijective hn c).1 heq)))
    (fun _ _ ↦ .singleton _), Finset.sum_filter]
  simp only [cyclicCell]

private lemma cyclicCell_col_sum {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (laws : ∀ j : ZMod n, ProbabilityMeasure (CyclicCtxSpace n j)) (c : ZMod n) (x : Bool) :
    ∑ u : Bool, cyclicCell hn laws c (u, x) =
      (((cyclicSystem laws).marginal (c + 1) c
        (cyclicInc_succ_self n c) : Measure Bool).real {x}) := by
  have hne : c + 1 ≠ c := fun h ↦
    one_ne_zero_of_two_le hn (add_left_cancel (h.trans (add_zero c).symm))
  have h := cyclicCell_coord_sum hn laws c (c + 1) (cyclicInc_succ_self n c) x
  cases x <;> simp [hne, Fintype.sum_prod_type, add_comm] at h ⊢ <;> linarith

private lemma cyclicCell_row_sum {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (laws : ∀ j : ZMod n, ProbabilityMeasure (CyclicCtxSpace n j)) (c : ZMod n) (y : Bool) :
    ∑ v : Bool, cyclicCell hn laws c (y, v) =
      (((cyclicSystem laws).marginal c c (cyclicInc_self n c) : Measure Bool).real {y}) := by
  have h := cyclicCell_coord_sum hn laws c c (cyclicInc_self n c) y
  cases y <;> simp [Fintype.sum_prod_type] at h ⊢ <;> linarith

private def cyclic_familyCoupling_of_fin {n : ℕ} [NeZero n]
    (laws : ∀ j : ZMod n, ProbabilityMeasure (CyclicCtxSpace n j))
    {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (μz : ProbabilityMeasure Ω) (toVar : Ω → ∀ _ : (cyclicSystem laws).VarIndex, Bool)
    (hmarg : ∀ (c : ZMod n) (y : CyclicCtxSpace n c),
      (μz.map (((cyclicSystem laws).contextProj c) ∘ toVar)).toMeasure.real {y} =
        (laws c : Measure _).real {y}) :
    (cyclicSystem laws).FamilyCoupling := by
  classical
  refine ⟨μz.map toVar, ?_⟩
  rw [ContentContextFamily.isFamilyCoupling_iff]
  intro c
  refine probMeasure_eq_of_real_singleton
    ((μz.map toVar).map ((cyclicSystem laws).contextProj c)) (laws c) fun y ↦ ?_
  have hcomp : ((μz.map toVar).map ((cyclicSystem laws).contextProj c)) =
      μz.map (((cyclicSystem laws).contextProj c) ∘ toVar) :=
    ProbabilityMeasure.toMeasure_injective (by
      rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
        ProbabilityMeasure.toMeasure_map,
        Measure.map_map ((cyclicSystem laws).measurable_contextProj c) Measurable.of_discrete])
  rw [hcomp]; exact hmarg c y

private lemma cyclic_pairDisagreement_of_fin {n : ℕ} [NeZero n]
    (laws : ∀ j : ZMod n, ProbabilityMeasure (CyclicCtxSpace n j))
    {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (w : Ω → ℝ) (hw0 : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1)
    (toVar : Ω → ∀ _ : (cyclicSystem laws).VarIndex, Bool)
    (hmarg : ∀ (c : ZMod n) (y : CyclicCtxSpace n c),
      ((finProbMeasure w hw0 hsum).map (((cyclicSystem laws).contextProj c) ∘ toVar)).toMeasure.real
        {y} = (laws c : Measure _).real {y})
    (q c₁ c₂ : ZMod n) (h₁ : cyclicInc n q c₁) (h₂ : cyclicInc n q c₂) :
    (cyclicSystem laws).pairDisagreement
      (cyclic_familyCoupling_of_fin laws (finProbMeasure w hw0 hsum) toVar hmarg)
      q c₁ c₂ h₁ h₂ =
      ∑ x : Ω, w x * (if toVar x ⟨(q, c₁), h₁⟩ ≠ toVar x ⟨(q, c₂), h₂⟩ then (1 : ℝ) else 0) := by
  classical
  exact (ContentContextFamily.pairDisagreement_def (F := cyclicSystem laws) _ q c₁ c₂ h₁ h₂).trans
    (finProbMeasure_map_real_set w hw0 hsum toVar
      {z : ∀ _ : (cyclicSystem laws).VarIndex, Bool | z ⟨(q, c₁), h₁⟩ ≠ z ⟨(q, c₂), h₂⟩})

end CyclicMarkovHelpers

/-! ### Markov-Gluing Upper Bound and Anti-Periodic PR-Box / Liar Cycle -/

section MarkovGluingAndPRBox

private def markovStepKernel (μ ν : ProbabilityMeasure Bool) (q : Bool × Bool → ℝ)
    (x : Bool) (yv : Bool × Bool) : ℝ :=
  (if (μ : Measure Bool).real {x} = 0 then (ν : Measure Bool).real {yv.1}
   else ((binaryMaxCoupling μ ν).1 : Measure (Bool × Bool)).real {(x, yv.1)} /
     (μ : Measure Bool).real {x}) *
  (if (ν : Measure Bool).real {yv.1} = 0 then (if yv.2 then 1 else 0)
   else q yv / (ν : Measure Bool).real {yv.1})

private lemma markovStepKernel_nonneg (μ ν : ProbabilityMeasure Bool) {q : Bool × Bool → ℝ}
    (hq : ∀ s, 0 ≤ q s) (x : Bool) (yv : Bool × Bool) :
    0 ≤ markovStepKernel μ ν q x yv := by
  dsimp only [markovStepKernel]
  refine mul_nonneg ?_ ?_
  · split_ifs
    · exact measureReal_nonneg
    · exact div_nonneg measureReal_nonneg measureReal_nonneg
  · split_ifs
    · exact zero_le_one
    · exact le_rfl
    · exact div_nonneg (hq yv) measureReal_nonneg

private lemma binaryMaxCoupling_row_sum (μ ν : ProbabilityMeasure Bool) (x : Bool) :
    ∑ y : Bool, ((binaryMaxCoupling μ ν).1 : Measure (Bool × Bool)).real {(x, y)} =
      (μ : Measure Bool).real {x} := by
  have hm := congrArg (fun m : Measure Bool ↦ (m {x}).toReal) (binaryMaxCoupling μ ν).2.fst_eq
  rw [Measure.fst_apply (.singleton x), ← measureReal_def, ← measureReal_def] at hm
  have hpre :
      (Prod.fst ⁻¹' ({x} : Set Bool)) = ({(x, true)} : Set (Bool × Bool)) ∪ {(x, false)} := by
    ext ⟨a, b⟩; cases a <;> cases b <;> cases x <;> simp
  rw [hpre, measureReal_union (by simp) (.singleton _)] at hm
  rw [Fintype.sum_bool]; exact hm

private lemma binaryMaxCoupling_col_sum (μ ν : ProbabilityMeasure Bool) (y : Bool) :
    ∑ x : Bool, ((binaryMaxCoupling μ ν).1 : Measure (Bool × Bool)).real {(x, y)} =
      (ν : Measure Bool).real {y} := by
  have hm := congrArg (fun m : Measure Bool ↦ (m {y}).toReal) (binaryMaxCoupling μ ν).2.snd_eq
  rw [Measure.snd_apply (.singleton y), ← measureReal_def, ← measureReal_def] at hm
  have hpre :
      (Prod.snd ⁻¹' ({y} : Set Bool)) = ({(true, y)} : Set (Bool × Bool)) ∪ {(false, y)} := by
    ext ⟨a, b⟩; cases a <;> cases b <;> cases y <;> simp
  rw [hpre, measureReal_union (by simp) (.singleton _)] at hm
  rw [Fintype.sum_bool]; exact hm

private lemma binaryMaxCoupling_mul_kernel (μ ν : ProbabilityMeasure Bool) (x y : Bool) :
    (μ : Measure Bool).real {x} *
      (if (μ : Measure Bool).real {x} = 0 then (ν : Measure Bool).real {y}
       else ((binaryMaxCoupling μ ν).1 : Measure (Bool × Bool)).real {(x, y)} /
         (μ : Measure Bool).real {x}) =
      ((binaryMaxCoupling μ ν).1 : Measure (Bool × Bool)).real {(x, y)} := by
  split_ifs with hx0
  · rw [hx0, zero_mul]
    have hrow := binaryMaxCoupling_row_sum μ ν x; rw [hx0, Fintype.sum_bool] at hrow
    have h1 : (0 : ℝ) ≤ ((binaryMaxCoupling μ ν).1 : Measure (Bool × Bool)).real {(x, true)} :=
      measureReal_nonneg
    have h2 : (0 : ℝ) ≤ ((binaryMaxCoupling μ ν).1 : Measure (Bool × Bool)).real {(x, false)} :=
      measureReal_nonneg
    cases y <;> linarith
  · exact mul_div_cancel₀ _ hx0

private lemma markovStepKernel_sum_snd (μ ν : ProbabilityMeasure Bool) {q : Bool × Bool → ℝ}
    (hq_row : ∀ y : Bool, ∑ v : Bool, q (y, v) = (ν : Measure Bool).real {y}) (x : Bool) :
    ∑ yv : Bool × Bool, markovStepKernel μ ν q x yv = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [markovStepKernel, ← Finset.mul_sum]
  have hL : ∀ y : Bool, ∑ v : Bool,
      (if (ν : Measure Bool).real {y} = 0 then (if v then (1 : ℝ) else 0)
       else q (y, v) / (ν : Measure Bool).real {y}) = 1 := fun y ↦ by
    split_ifs with h0
    · simp
    · rw [← Finset.sum_div, hq_row y, div_self h0]
  simp_rw [hL, mul_one]
  split_ifs with hx0
  · have huniv : ({true} : Set Bool) ∪ {false} = Set.univ := by ext b; cases b <;> simp
    rw [Fintype.sum_bool, ← measureReal_union (by simp) (.singleton _), huniv, probReal_univ]
  · rw [← Finset.sum_div, binaryMaxCoupling_row_sum μ ν x, div_self hx0]

private lemma markovStepKernel_sum_fst (μ ν : ProbabilityMeasure Bool) {p q : Bool × Bool → ℝ}
    (hp_col : ∀ x : Bool, ∑ u : Bool, p (u, x) = (μ : Measure Bool).real {x})
    (hq0 : ∀ s, 0 ≤ q s)
    (hq_row : ∀ y : Bool, ∑ v : Bool, q (y, v) = (ν : Measure Bool).real {y}) (yv : Bool × Bool) :
    ∑ ux : Bool × Bool, p ux * markovStepKernel μ ν q ux.2 yv = q yv := by
  rcases yv with ⟨y, b⟩
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hp_col]
  simp only [markovStepKernel, ← mul_assoc, binaryMaxCoupling_mul_kernel, ← Finset.sum_mul,
    binaryMaxCoupling_col_sum]
  by_cases hy0 : (ν : Measure Bool).real {y} = 0
  · simp only [hy0, ↓reduceIte, zero_mul]
    have hrow := hq_row y; rw [hy0, Fintype.sum_bool] at hrow
    cases b <;> linarith [hq0 (y, true), hq0 (y, false)]
  · simp only [hy0, ↓reduceIte]
    exact mul_div_cancel₀ (q (y, b)) hy0

private lemma markovStepKernel_disagreement (μ ν : ProbabilityMeasure Bool) {p q : Bool × Bool → ℝ}
    (hp_col : ∀ x : Bool, ∑ u : Bool, p (u, x) = (μ : Measure Bool).real {x})
    (hq_row : ∀ y : Bool, ∑ v : Bool, q (y, v) = (ν : Measure Bool).real {y}) :
    ∑ ux : Bool × Bool, ∑ yv : Bool × Bool,
      p ux * markovStepKernel μ ν q ux.2 yv * (if ux.2 ≠ yv.1 then (1 : ℝ) else 0) =
      couplingDist μ ν := by
  have hrow_sum : ∀ x y : Bool, ∑ v : Bool, markovStepKernel μ ν q x (y, v) =
      if (μ : Measure Bool).real {x} = 0 then (ν : Measure Bool).real {y}
      else ((binaryMaxCoupling μ ν).1 : Measure (Bool × Bool)).real {(x, y)} /
        (μ : Measure Bool).real {x} := fun x y ↦ by
    simp only [markovStepKernel, ← Finset.mul_sum]
    have hL : ∑ v : Bool,
        (if (ν : Measure Bool).real {y} = 0 then (if v then (1 : ℝ) else 0)
         else q (y, v) / (ν : Measure Bool).real {y}) = 1 := by
      split_ifs with h0
      · simp
      · rw [← Finset.sum_div, hq_row y, div_self h0]
    rw [hL, mul_one]
  have hp0 := hp_col true; have hp1 := hp_col false
  have hr0 := hrow_sum true false; have hr1 := hrow_sum false true
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ne_eq, Bool.true_eq_false,
    Bool.false_eq_true, not_true_eq_false, not_false_eq_true, ↓reduceIte, mul_zero,
    mul_one, add_zero, zero_add] at hp0 hp1 hr0 hr1 ⊢
  calc
    _ = (p (true, true) + p (false, true)) *
          (markovStepKernel μ ν q true (false, true) +
            markovStepKernel μ ν q true (false, false)) +
        (p (true, false) + p (false, false)) *
          (markovStepKernel μ ν q false (true, true) +
            markovStepKernel μ ν q false (true, false)) := by ring
    _ = couplingDist μ ν := by
      rw [hp0, hp1, hr0, hr1, binaryMaxCoupling_mul_kernel, binaryMaxCoupling_mul_kernel,
        ← binaryMaxCoupling_real_compl_diagonal μ ν]
      have hcompl : (diagonal Bool)ᶜ =
          ({(true, false)} : Set (Bool × Bool)) ∪ {(false, true)} := by
        ext ⟨a, b⟩; cases a <;> cases b <;> simp
      rw [hcompl, measureReal_union (by simp) (.singleton _)]

private def markovChainWeight {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (laws : ∀ j : ZMod n, ProbabilityMeasure (CyclicCtxSpace n j))
    (k₀ : ZMod n) : ∀ (m : ℕ), (Fin (m + 1) → Bool × Bool) → ℝ
  | 0, z => cyclicCell hn laws k₀ (z 0)
  | m + 1, z =>
      let cm : ZMod n := k₀ + (m : ZMod n)
      let cm1 : ZMod n := k₀ + ((m + 1 : ℕ) : ZMod n)
      markovChainWeight hn laws k₀ m (Fin.init z) *
        markovStepKernel
          ((cyclicSystem laws).marginal (cm + 1) cm (cyclicInc_succ_self n cm))
          ((cyclicSystem laws).marginal cm1 cm1 (cyclicInc_self n cm1))
          (cyclicCell hn laws cm1)
          (z (Fin.castSucc (Fin.last m))).2 (z (Fin.last (m + 1)))

private lemma markovChainWeight_nonneg {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (laws : ∀ j : ZMod n, ProbabilityMeasure (CyclicCtxSpace n j))
    (k₀ : ZMod n) : ∀ (m : ℕ) (z : Fin (m + 1) → Bool × Bool),
    0 ≤ markovChainWeight hn laws k₀ m z
  | 0, _ => measureReal_nonneg
  | m + 1, _ => mul_nonneg (markovChainWeight_nonneg hn laws k₀ m _)
      (markovStepKernel_nonneg _ _ (fun _ ↦ measureReal_nonneg) _ _)

private lemma markovChainWeight_marginals {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (laws : ∀ j : ZMod n, ProbabilityMeasure (CyclicCtxSpace n j))
    (k₀ : ZMod n) : ∀ (m : ℕ),
    (∑ z : Fin (m + 1) → Bool × Bool, markovChainWeight hn laws k₀ m z = 1) ∧
    (∀ (r : ℕ) (hr : r < m + 1) (s : Bool × Bool),
      ∑ z : Fin (m + 1) → Bool × Bool,
        markovChainWeight hn laws k₀ m z * (if z ⟨r, hr⟩ = s then (1 : ℝ) else 0) =
      cyclicCell hn laws (k₀ + (r : ZMod n)) s) ∧
    (∀ (r : ℕ) (hr : r < m),
      ∑ z : Fin (m + 1) → Bool × Bool,
        markovChainWeight hn laws k₀ m z *
          (if (z ⟨r, by omega⟩).2 ≠ (z ⟨r + 1, by omega⟩).1 then (1 : ℝ) else 0) =
      couplingDist
        ((cyclicSystem laws).marginal ((k₀ + (r : ZMod n)) + 1) (k₀ + (r : ZMod n))
          (cyclicInc_succ_self n _))
        ((cyclicSystem laws).marginal (k₀ + ((r + 1 : ℕ) : ZMod n)) (k₀ + ((r + 1 : ℕ) : ZMod n))
          (cyclicInc_self n _)))
  | 0 => by
      have hbij : Function.Bijective (fun z : Fin 1 → Bool × Bool ↦ z 0) :=
        ⟨fun _ _ h ↦ funext fun i ↦ by rw [Fin.eq_zero i]; exact h, fun s ↦ ⟨fun _ ↦ s, rfl⟩⟩
      refine ⟨(Fintype.sum_bijective _ hbij _ _ fun _ ↦ rfl).trans (sum_cyclicCell hn laws k₀),
        fun r hr s ↦ ?_, fun _ hr ↦ absurd hr (Nat.not_lt_zero _)⟩
      obtain rfl : r = 0 := by omega
      rw [Fintype.sum_bijective _ hbij
        (fun z : Fin 1 → Bool × Bool ↦
          markovChainWeight hn laws k₀ 0 z * (if z ⟨0, hr⟩ = s then (1 : ℝ) else 0))
        (fun t : Bool × Bool ↦ cyclicCell hn laws k₀ t * (if t = s then (1 : ℝ) else 0))
        (fun _ ↦ rfl)]
      simp
  | k + 1 => by
      obtain ⟨hsum_k, hcell_k, hedge_k⟩ := markovChainWeight_marginals hn laws k₀ k
      let ck : ZMod n := k₀ + (k : ZMod n)
      let ck1 : ZMod n := k₀ + ((k + 1 : ℕ) : ZMod n)
      let μ := (cyclicSystem laws).marginal (ck + 1) ck (cyclicInc_succ_self n ck)
      let ν := (cyclicSystem laws).marginal ck1 ck1 (cyclicInc_self n ck1)
      let e := Fin.snocEquiv (fun _ : Fin ((k + 1) + 1) ↦ Bool × Bool)
      have hsnoc_step : ∀ (yv : Bool × Bool) (z' : Fin (k + 1) → Bool × Bool),
          markovChainWeight hn laws k₀ (k + 1) (e (yv, z')) =
            markovChainWeight hn laws k₀ k z' *
              markovStepKernel μ ν (cyclicCell hn laws ck1) (z' (Fin.last k)).2 yv := fun yv z' ↦ by
        simp only [e, Fin.snocEquiv_apply, markovChainWeight, Fin.init_snoc,
          Fin.snoc_castSucc, Fin.snoc_last, ck, ck1, μ, ν]
      refine ⟨?_, ?_, ?_⟩
      · conv_lhs => rw [← e.sum_comp]
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp_rw [hsnoc_step, ← Finset.mul_sum]
        refine (Finset.sum_congr rfl fun z' _ ↦ by
          rw [markovStepKernel_sum_snd μ ν (cyclicCell_row_sum hn laws ck1), mul_one]).trans
          hsum_k
      · intro r hr s
        conv_lhs => rw [← e.sum_comp]
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hrk | rfl
        · have hidx : ∀ (yv : Bool × Bool) (z' : Fin (k + 1) → Bool × Bool),
              e (yv, z') ⟨r, hr⟩ = z' ⟨r, hrk⟩ := fun yv z' ↦ by
            simp only [e, Fin.snocEquiv_apply]
            exact Fin.snoc_castSucc (α := fun _ : Fin ((k + 1) + 1) ↦ Bool × Bool)
              yv z' (⟨r, hrk⟩ : Fin (k + 1))
          simp_rw [hsnoc_step, hidx, mul_assoc, ← Finset.mul_sum]
          refine (Finset.sum_congr rfl fun z' _ ↦ by
            rw [← Finset.sum_mul, markovStepKernel_sum_snd μ ν (cyclicCell_row_sum hn laws ck1),
              one_mul]).trans (hcell_k r hrk s)
        · have hidx : ∀ (yv : Bool × Bool) (z' : Fin (k + 1) → Bool × Bool),
              e (yv, z') ⟨k + 1, hr⟩ = yv := fun yv z' ↦ by
            simp only [e, Fin.snocEquiv_apply]
            exact Fin.snoc_last (α := fun _ : Fin ((k + 1) + 1) ↦ Bool × Bool) yv z'
          simp_rw [hsnoc_step, hidx]
          have hfib : ∀ z' : Fin (k + 1) → Bool × Bool, ∀ yv : Bool × Bool,
              markovChainWeight hn laws k₀ k z' *
                markovStepKernel μ ν (cyclicCell hn laws ck1) (z' (Fin.last k)).2 yv =
              ∑ ux : Bool × Bool, (markovChainWeight hn laws k₀ k z' *
                (if z' (Fin.last k) = ux then (1 : ℝ) else 0)) *
                markovStepKernel μ ν (cyclicCell hn laws ck1) ux.2 yv := by
            intro z' yv
            rw [Finset.sum_eq_single (z' (Fin.last k))]
            · simp
            · intro ux _ hne; simp [Ne.symm hne]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          have hlast : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k := rfl
          have hinner (yv : Bool × Bool) :
              (∑ z' : Fin (k + 1) → Bool × Bool,
                markovChainWeight hn laws k₀ k z' *
                  markovStepKernel μ ν (cyclicCell hn laws ck1) (z' (Fin.last k)).2 yv) =
              ∑ ux : Bool × Bool,
                cyclicCell hn laws (k₀ + (k : ZMod n)) ux *
                  markovStepKernel μ ν (cyclicCell hn laws ck1) ux.2 yv := by
            simp_rw [hfib]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ux _ ↦ ?_
            rw [← Finset.sum_mul, ← hlast, hcell_k k (Nat.lt_succ_self k) ux]
          rw [Finset.sum_comm]
          have houter_eq :
              (∑ yv : Bool × Bool, ∑ z' : Fin (k + 1) → Bool × Bool,
                markovChainWeight hn laws k₀ k z' *
                  markovStepKernel μ ν (cyclicCell hn laws ck1) (z' (Fin.last k)).2 yv *
                  (if yv = s then (1 : ℝ) else 0)) =
              ∑ yv : Bool × Bool,
                (∑ ux : Bool × Bool,
                  cyclicCell hn laws (k₀ + (k : ZMod n)) ux *
                    markovStepKernel μ ν (cyclicCell hn laws ck1) ux.2 yv) *
                  (if yv = s then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun yv _ ↦ by rw [← Finset.sum_mul, hinner yv]
          rw [houter_eq]
          have hfst_eq (yv : Bool × Bool) :
              (∑ ux : Bool × Bool,
                cyclicCell hn laws (k₀ + (k : ZMod n)) ux *
                  markovStepKernel μ ν (cyclicCell hn laws ck1) ux.2 yv) =
              cyclicCell hn laws ck1 yv :=
            markovStepKernel_sum_fst μ ν (q := cyclicCell hn laws ck1)
              (cyclicCell_col_sum hn laws ck) (fun _ ↦ measureReal_nonneg)
              (cyclicCell_row_sum hn laws ck1) yv
          simp_rw [hfst_eq]
          have hck1 : ck1 = (k₀ + (k : ZMod n)) + 1 := by dsimp only [ck1]; push_cast; ring
          rw [hck1]
          simp [add_assoc]
      · intro r hr
        conv_lhs => rw [← e.sum_comp]
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hrk | rfl
        · have h1 : ∀ (yv : Bool × Bool) (z' : Fin (k + 1) → Bool × Bool),
              e (yv, z') ⟨r, by omega⟩ = z' ⟨r, by omega⟩ := fun yv z' ↦ by
            simp only [e, Fin.snocEquiv_apply]
            exact Fin.snoc_castSucc (α := fun _ : Fin ((k + 1) + 1) ↦ Bool × Bool)
              yv z' (⟨r, by omega⟩ : Fin (k + 1))
          have h2 : ∀ (yv : Bool × Bool) (z' : Fin (k + 1) → Bool × Bool),
              e (yv, z') ⟨r + 1, by omega⟩ = z' ⟨r + 1, by omega⟩ := fun yv z' ↦ by
            simp only [e, Fin.snocEquiv_apply]
            exact Fin.snoc_castSucc (α := fun _ : Fin ((k + 1) + 1) ↦ Bool × Bool)
              yv z' (⟨r + 1, Nat.succ_lt_succ hrk⟩ : Fin (k + 1))
          simp_rw [hsnoc_step, h1, h2, mul_assoc, ← Finset.mul_sum]
          refine (Finset.sum_congr rfl fun z' _ ↦ by
            rw [← Finset.sum_mul, markovStepKernel_sum_snd μ ν (cyclicCell_row_sum hn laws ck1),
              one_mul]).trans (hedge_k r hrk)
        · have h1 : ∀ (yv : Bool × Bool) (z' : Fin (r + 1) → Bool × Bool),
              e (yv, z') ⟨r, by omega⟩ = z' (Fin.last r) := fun yv z' ↦ by
            simp only [e, Fin.snocEquiv_apply]
            exact Fin.snoc_castSucc (α := fun _ : Fin ((r + 1) + 1) ↦ Bool × Bool)
              yv z' (Fin.last r)
          have h2 : ∀ (yv : Bool × Bool) (z' : Fin (r + 1) → Bool × Bool),
              e (yv, z') ⟨r + 1, by omega⟩ = yv := fun yv z' ↦ by
            simp only [e, Fin.snocEquiv_apply]
            exact Fin.snoc_last (α := fun _ : Fin ((r + 1) + 1) ↦ Bool × Bool) yv z'
          simp_rw [hsnoc_step, h1, h2]
          have hfib : ∀ z' : Fin (r + 1) → Bool × Bool, ∀ yv : Bool × Bool,
              markovChainWeight hn laws k₀ r z' *
                markovStepKernel μ ν (cyclicCell hn laws ck1) (z' (Fin.last r)).2 yv *
                (if (z' (Fin.last r)).2 ≠ yv.1 then (1 : ℝ) else 0) =
              ∑ ux : Bool × Bool, (markovChainWeight hn laws k₀ r z' *
                (if z' (Fin.last r) = ux then (1 : ℝ) else 0)) *
                markovStepKernel μ ν (cyclicCell hn laws ck1) ux.2 yv *
                (if ux.2 ≠ yv.1 then (1 : ℝ) else 0) := by
            intro z' yv
            rw [Finset.sum_eq_single (z' (Fin.last r))]
            · simp
            · intro ux _ hne; simp [Ne.symm hne]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          rw [Finset.sum_comm]
          have hcell_last := hcell_k r (Nat.lt_succ_self r)
          have hlast : (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) = Fin.last r := rfl
          have houter (yv : Bool × Bool) :
              (∑ z' : Fin (r + 1) → Bool × Bool,
                markovChainWeight hn laws k₀ r z' *
                  markovStepKernel μ ν (cyclicCell hn laws ck1) (z' (Fin.last r)).2 yv *
                  (if (z' (Fin.last r)).2 ≠ yv.1 then (1 : ℝ) else 0)) =
              ∑ ux : Bool × Bool,
                cyclicCell hn laws (k₀ + (r : ZMod n)) ux *
                  markovStepKernel μ ν (cyclicCell hn laws ck1) ux.2 yv *
                  (if ux.2 ≠ yv.1 then (1 : ℝ) else 0) := by
            simp_rw [hfib]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ux _ ↦ ?_
            simp_rw [mul_assoc, ← mul_assoc (markovChainWeight hn laws k₀ r _)]
            rw [← Finset.sum_mul, ← hlast, hcell_last ux, ← mul_assoc]
          refine (Finset.sum_congr rfl fun yv _ ↦ houter yv).trans ?_
          rw [Finset.sum_comm]
          exact markovStepKernel_disagreement μ ν (cyclicCell_col_sum hn laws ck)
            (cyclicCell_row_sum hn laws ck1)

/-- **Sharp Markov-gluing upper bound on contextuality degree**: for any cyclic binary system of
rank `n ≥ 2` and any reference content `k₀ : ZMod n`, gluing optimal pairwise couplings along the
open chain of `n - 1` remaining contents yields
`contextualityDegree ≤ 1 - couplingDist (marginal k₀ k₀) (marginal k₀ (k₀ - 1))`. -/
theorem cyclic_contextualityDegree_le {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (laws : ∀ j : ZMod n, ProbabilityMeasure (∀ _ : {i : ZMod n // cyclicInc n i j}, Bool))
    (k₀ : ZMod n) :
    (cyclicSystem laws).contextualityDegree (cyclicCanonicalPairs laws) ≤
      1 - couplingDist ((cyclicSystem laws).marginal k₀ k₀ (cyclicInc_self n k₀))
        ((cyclicSystem laws).marginal k₀ (k₀ - 1) (cyclicInc_self_sub_one n k₀)) := by
  let m := n - 1
  have hm1 : m + 1 = n := Nat.sub_add_cancel (by omega : 1 ≤ n)
  obtain ⟨hsum_w, hcell_w, hedge_w⟩ := markovChainWeight_marginals hn laws k₀ m
  let idxFin (c : ZMod n) : Fin (m + 1) := ⟨(c - k₀).val, hm1.symm ▸ ZMod.val_lt (c - k₀)⟩
  have hctx_idxFin : ∀ c : ZMod n, k₀ + ((idxFin c).1 : ZMod n) = c := fun c ↦ by simp [idxFin]
  have hidxFin_nat : ∀ (r : ℕ) (hr : r < m + 1), idxFin (k₀ + (r : ZMod n)) = ⟨r, hr⟩ := by
    intro r hr; ext; simp only [idxFin, add_sub_cancel_left]
    exact ZMod.val_natCast_of_lt (by omega : r < n)
  let toVar : (Fin (m + 1) → Bool × Bool) → ∀ _ : (cyclicSystem laws).VarIndex, Bool :=
    fun z idx ↦ cyclicCtxEmbed hn idx.1.2 (z (idxFin idx.1.2)) ⟨idx.1.1, idx.2⟩
  have hmarg : ∀ (c : ZMod n) (y : CyclicCtxSpace n c),
      ((finProbMeasure (markovChainWeight hn laws k₀ m)
          (markovChainWeight_nonneg hn laws k₀ m) hsum_w).map
        (((cyclicSystem laws).contextProj c) ∘ toVar)).toMeasure.real {y} =
      (laws c : Measure _).real {y} := by
    classical
    intro c y
    change ((finProbMeasure (markovChainWeight hn laws k₀ m)
        (markovChainWeight_nonneg hn laws k₀ m) hsum_w).map
      (((cyclicSystem laws).contextProj c) ∘ toVar : _ → CyclicCtxSpace n c) :
      Measure (CyclicCtxSpace n c)).real {y} = _
    rw [finProbMeasure_map_real_singleton]
    let s0 : Bool × Bool := (y ⟨c, cyclicInc_self n c⟩, y ⟨c + 1, cyclicInc_succ_self n c⟩)
    have hiff : ∀ z : Fin (m + 1) → Bool × Bool,
        (((cyclicSystem laws).contextProj c ∘ toVar : _ → CyclicCtxSpace n c) z = y) ↔
          z (idxFin c) = s0 := by
      intro z
      refine ⟨fun h ↦ ?_, fun h ↦ funext fun q ↦ ?_⟩
      · have h' (q : {i : ZMod n // cyclicInc n i c}) :
            toVar z ⟨(q.1, c), q.2⟩ = y q :=
          (ContentContextFamily.contextProj_apply (cyclicSystem laws) c
            (toVar z) q).symm.trans (congrFun h q)
        dsimp only [s0]
        exact Prod.ext
          (by simpa [toVar, hctx_idxFin c, cyclicCtxEmbed_self] using h' ⟨c, cyclicInc_self n c⟩)
          (by simpa [toVar, hctx_idxFin c, cyclicCtxEmbed_succ] using
            h' ⟨c + 1, cyclicInc_succ_self n c⟩)
      · refine (ContentContextFamily.contextProj_apply (cyclicSystem laws) c
          (toVar z) q).trans ?_
        dsimp only [toVar]; rw [h]; exact congrFun (cyclicCtxEmbed_surj hn c y) ⟨q.1, q.2⟩
    have hsum_eq :
        (∑ x : Fin (m + 1) → Bool × Bool,
          markovChainWeight hn laws k₀ m x *
            if ((cyclicSystem laws).contextProj c ∘ toVar : _ → CyclicCtxSpace n c) x = y
              then 1 else 0) =
        ∑ x : Fin (m + 1) → Bool × Bool,
          markovChainWeight hn laws k₀ m x * if x (idxFin c) = s0 then 1 else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x (idxFin c) = s0
      · have hy' := (hiff x).mpr hx; simp [hx, hy']
      · have hy' := mt (hiff x).mp hx; simp [hx, hy']
    rw [hsum_eq]
    have hcell := hcell_w (idxFin c).1 (idxFin c).2 s0
    rw [hctx_idxFin c] at hcell
    exact hcell.trans (by dsimp only [cyclicCell]; rw [cyclicCtxEmbed_surj hn c y])
  let π := cyclic_familyCoupling_of_fin laws
    (finProbMeasure (markovChainWeight hn laws k₀ m)
      (markovChainWeight_nonneg hn laws k₀ m) hsum_w) toVar hmarg
  have hsum_shifted : ∀ f : ZMod n → ℝ, ∑ i : ZMod n, f i =
      ∑ r : Fin (m + 1), f (k₀ + (r.1 : ZMod n)) := fun f ↦
    (Fintype.sum_bijective (fun r : Fin (m + 1) ↦ k₀ + (r.1 : ZMod n))
      ⟨fun r₁ r₂ h ↦ by
        dsimp only at h
        have h1 := hidxFin_nat r₁.1 r₁.2; have h2 := hidxFin_nat r₂.1 r₂.2
        rw [h] at h1; exact Fin.ext (congrArg Fin.val (h1.symm.trans h2)),
      fun i ↦ ⟨idxFin i, hctx_idxFin i⟩⟩ _ _ fun _ ↦ rfl).symm
  have htot : (cyclicSystem laws).totalPairDisagreement (cyclicCanonicalPairs laws) π ≤
      1 - couplingDist ((cyclicSystem laws).marginal k₀ k₀ (cyclicInc_self n k₀))
        ((cyclicSystem laws).marginal k₀ (k₀ - 1) (cyclicInc_self_sub_one n k₀)) +
      (cyclicSystem laws).sumIsolatedDist (cyclicCanonicalPairs laws) := by
    rw [ContentContextFamily.totalPairDisagreement_def, ContentContextFamily.sumIsolatedDist_def]
    have hpair_eq : ∀ (p : (cyclicSystem laws).ContentPair) (q c₁ c₂ : ZMod n)
        (h₁ : cyclicInc n q c₁) (h₂ : cyclicInc n q c₂),
        p.content = q → p.fstContext = c₁ → p.sndContext = c₂ →
        (cyclicSystem laws).pairDisagreement π p.content p.fstContext
            p.sndContext p.fstInc p.sndInc =
          (cyclicSystem laws).pairDisagreement π q c₁ c₂ h₁ h₂ ∧
        couplingDist ((cyclicSystem laws).marginal p.content p.fstContext p.fstInc)
          ((cyclicSystem laws).marginal p.content p.sndContext p.sndInc) =
          couplingDist ((cyclicSystem laws).marginal q c₁ h₁)
            ((cyclicSystem laws).marginal q c₂ h₂) := by
      rintro ⟨q, c₁, c₂, h₁, h₂⟩ _ _ _ _ _ rfl rfl rfl; exact ⟨rfl, rfl⟩
    have hdis_congr :
        (∑ i : ZMod n,
          (cyclicSystem laws).pairDisagreement π
            (cyclicCanonicalPairs laws i).content
            (cyclicCanonicalPairs laws i).fstContext
            (cyclicCanonicalPairs laws i).sndContext
            (cyclicCanonicalPairs laws i).fstInc
            (cyclicCanonicalPairs laws i).sndInc) =
        ∑ i : ZMod n,
          (cyclicSystem laws).pairDisagreement π i i (i - 1)
            (cyclicInc_self n i) (cyclicInc_self_sub_one n i) :=
      Finset.sum_congr rfl fun i _ ↦
        (hpair_eq (cyclicCanonicalPairs laws i) i i (i - 1)
          (cyclicInc_self n i) (cyclicInc_self_sub_one n i)
          (cyclicCanonicalPairs_content laws i) (cyclicCanonicalPairs_fstContext laws i)
          (cyclicCanonicalPairs_sndContext laws i)).1
    have hiso_congr :
        (∑ i : ZMod n,
          couplingDist
            ((cyclicSystem laws).marginal (cyclicCanonicalPairs laws i).content
              (cyclicCanonicalPairs laws i).fstContext
              (cyclicCanonicalPairs laws i).fstInc)
            ((cyclicSystem laws).marginal (cyclicCanonicalPairs laws i).content
              (cyclicCanonicalPairs laws i).sndContext
              (cyclicCanonicalPairs laws i).sndInc)) =
        ∑ i : ZMod n,
          couplingDist
            ((cyclicSystem laws).marginal i i (cyclicInc_self n i))
            ((cyclicSystem laws).marginal i (i - 1) (cyclicInc_self_sub_one n i)) :=
      Finset.sum_congr rfl fun i _ ↦
        (hpair_eq (cyclicCanonicalPairs laws i) i i (i - 1)
          (cyclicInc_self n i) (cyclicInc_self_sub_one n i)
          (cyclicCanonicalPairs_content laws i) (cyclicCanonicalPairs_fstContext laws i)
          (cyclicCanonicalPairs_sndContext laws i)).2
    rw [hdis_congr, hiso_congr, hsum_shifted, hsum_shifted, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_succ]
    have h0_le : (cyclicSystem laws).pairDisagreement π k₀ k₀ (k₀ - 1)
        (cyclicInc_self n k₀) (cyclicInc_self_sub_one n k₀) ≤ 1 :=
      (cyclicSystem laws).pairDisagreement_le_one π _ _ _ _ _
    have hstep_eq : ∀ r : Fin m,
        (cyclicSystem laws).pairDisagreement π
          (k₀ + ((r.1 + 1 : ℕ) : ZMod n)) (k₀ + ((r.1 + 1 : ℕ) : ZMod n))
          ((k₀ + ((r.1 + 1 : ℕ) : ZMod n)) - 1)
          (cyclicInc_self n _) (cyclicInc_self_sub_one n _) =
        couplingDist
          ((cyclicSystem laws).marginal (k₀ + ((r.1 + 1 : ℕ) : ZMod n))
            (k₀ + ((r.1 + 1 : ℕ) : ZMod n)) (cyclicInc_self n _))
          ((cyclicSystem laws).marginal (k₀ + ((r.1 + 1 : ℕ) : ZMod n))
            ((k₀ + ((r.1 + 1 : ℕ) : ZMod n)) - 1) (cyclicInc_self_sub_one n _)) := by
      intro r
      let cr : ZMod n := k₀ + (r.1 : ZMod n)
      let cr1 : ZMod n := k₀ + ((r.1 + 1 : ℕ) : ZMod n)
      have hcr1_sub : cr1 - 1 = cr := by dsimp only [cr1, cr]; push_cast; ring
      have hcr1_eq : cr1 = cr + 1 := by dsimp only [cr1, cr]; push_cast; ring
      have hd := cyclic_pairDisagreement_of_fin laws (markovChainWeight hn laws k₀ m)
        (markovChainWeight_nonneg hn laws k₀ m) hsum_w toVar hmarg
        cr1 cr1 (cr1 - 1) (cyclicInc_self n cr1) (cyclicInc_self_sub_one n cr1)
      change (cyclicSystem laws).pairDisagreement π cr1 cr1 (cr1 - 1)
        (cyclicInc_self n cr1) (cyclicInc_self_sub_one n cr1) = _
      dsimp only [π]; rw [hd]
      have hiff : ∀ z : Fin (m + 1) → Bool × Bool,
          (toVar z ⟨(cr1, cr1), cyclicInc_self n cr1⟩ ≠
            toVar z ⟨(cr1, cr1 - 1), cyclicInc_self_sub_one n cr1⟩) ↔
          (z ⟨r.1, by omega⟩).2 ≠ (z ⟨r.1 + 1, by omega⟩).1 := by
        intro z
        have hv1 : toVar z ⟨(cr1, cr1), cyclicInc_self n cr1⟩ = (z ⟨r.1 + 1, by omega⟩).1 := by
          dsimp only [toVar]; rw [hidxFin_nat (r.1 + 1) (by omega), cyclicCtxEmbed_self]
        have hv2 : toVar z ⟨(cr1, cr1 - 1), cyclicInc_self_sub_one n cr1⟩ =
            (z ⟨r.1, by omega⟩).2 := by
          have hidx_eq : idxFin (cr1 - 1) = ⟨r.1, by omega⟩ := by
            rw [hcr1_sub]; exact hidxFin_nat r.1 (by omega)
          dsimp only [toVar]; rw [hidx_eq]
          have hcast : ∀ (c' : ZMod n) (hinc : cyclicInc n cr1 c'), c' = cr →
              cyclicCtxEmbed hn c' (z ⟨r.1, by omega⟩) ⟨cr1, hinc⟩ =
                cyclicCtxEmbed hn cr (z ⟨r.1, by omega⟩) ⟨cr + 1, cyclicInc_succ_self n cr⟩ := by
            rintro _ hinc rfl; congr 1; exact Subtype.ext hcr1_eq
          rw [hcast (cr1 - 1) (cyclicInc_self_sub_one n cr1) hcr1_sub, cyclicCtxEmbed_succ]
        rw [hv1, hv2, ne_comm]
      simp_rw [hiff]
      have heq_rhs :
          couplingDist ((cyclicSystem laws).marginal (cr + 1) cr (cyclicInc_succ_self n cr))
            ((cyclicSystem laws).marginal cr1 cr1 (cyclicInc_self n cr1)) =
          couplingDist ((cyclicSystem laws).marginal cr1 cr1 (cyclicInc_self n cr1))
            ((cyclicSystem laws).marginal cr1 (cr1 - 1) (cyclicInc_self_sub_one n cr1)) := by
        rw [couplingDist_symm]; congr 1
        have hm_eq : ∀ (a b : ZMod n) (hab : cyclicInc n a b), a = cr1 → b = cr1 - 1 →
            (cyclicSystem laws).marginal a b hab =
              (cyclicSystem laws).marginal cr1 (cr1 - 1) (cyclicInc_self_sub_one n cr1) := by
          rintro _ _ hab rfl rfl; rfl
        exact hm_eq (cr + 1) cr (cyclicInc_succ_self n cr) hcr1_eq.symm hcr1_sub.symm
      exact (hedge_w r.1 r.2).trans heq_rhs
    simp_rw [hstep_eq]
    have hm0 : ∀ (a : ZMod n) (ha1 : (cyclicSystem laws).inc a k₀)
        (ha2 : (cyclicSystem laws).inc a (k₀ - 1)), a = k₀ →
        couplingDist ((cyclicSystem laws).marginal a k₀ ha1)
          ((cyclicSystem laws).marginal a (k₀ - 1) ha2) =
        couplingDist ((cyclicSystem laws).marginal k₀ k₀ (cyclicInc_self n k₀))
          ((cyclicSystem laws).marginal k₀ (k₀ - 1) (cyclicInc_self_sub_one n k₀)) := by
      rintro _ ha1 ha2 rfl; rfl
    rw [hm0 _ _ _ (by simp)]
    linarith
  rw [ContentContextFamily.contextualityDegree_def]
  linarith [(cyclicSystem laws).minTotalDisagreement_le (cyclicCanonicalPairs laws) π]

/-- **Universal upper bound `contextualityDegree ≤ 1` for cyclic binary systems**: every cyclic
binary system of rank `n ≥ 2` has contextuality degree at most `1`. -/
theorem cyclic_contextualityDegree_le_one {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (laws : ∀ j : ZMod n, ProbabilityMeasure (∀ _ : {i : ZMod n // cyclicInc n i j}, Bool)) :
    (cyclicSystem laws).contextualityDegree (cyclicCanonicalPairs laws) ≤ 1 :=
  (cyclic_contextualityDegree_le hn laws 0).trans (sub_le_self 1 (couplingDist_nonneg _ _))

/-- Context-wise joint probability laws of the canonical anti-periodic Popescu--Rohrlich / Liar
cycle of rank `n ≥ 2`: context `0` is uniformly anti-correlated (`true ↦ false`, `false ↦ true`
with probability `1 / 2` each), while every context `j ≠ 0` is uniformly correlated (`true ↦ true`,
`false ↦ false` with probability `1 / 2` each). -/
def cyclicPRBoxLaws {n : ℕ} [NeZero n] (hn : 2 ≤ n) (j : ZMod n) :
    ProbabilityMeasure (∀ _ : {i : ZMod n // cyclicInc n i j}, Bool) := by
  classical
  have := Fintype.ofFinite (CyclicCtxSpace n j)
  let w : CyclicCtxSpace n j → ℝ := fun y ↦
    if j = 0 then
      if y ⟨j, cyclicInc_self n j⟩ ≠ y ⟨j + 1, cyclicInc_succ_self n j⟩ then 1 / 2 else 0
    else
      if y ⟨j, cyclicInc_self n j⟩ = y ⟨j + 1, cyclicInc_succ_self n j⟩ then 1 / 2 else 0
  have hw0 : ∀ y, 0 ≤ w y := fun y ↦ by dsimp only [w]; split_ifs <;> norm_num
  have hsum : ∑ y : CyclicCtxSpace n j, w y = 1 := by
    rw [← Fintype.sum_bijective (cyclicCtxEmbed hn j) (cyclicCtxEmbed_bijective hn j) _ _
      fun _ ↦ rfl, Fintype.sum_prod_type, Fintype.sum_bool]
    dsimp only [w]; simp only [cyclicCtxEmbed_self, cyclicCtxEmbed_succ]
    split_ifs <;> norm_num
  exact finProbMeasure w hw0 hsum

private lemma cyclicCell_cyclicPRBoxLaws {n : ℕ} [NeZero n] (hn : 2 ≤ n) (j : ZMod n)
    (s : Bool × Bool) :
    cyclicCell hn (cyclicPRBoxLaws hn) j s =
      if j = 0 then (if s.1 ≠ s.2 then 1 / 2 else 0)
      else (if s.1 = s.2 then 1 / 2 else 0) := by
  classical
  have := Fintype.ofFinite (CyclicCtxSpace n j)
  dsimp only [cyclicCell, cyclicPRBoxLaws]
  rw [measureReal_def]
  simp only [finProbMeasure, ProbabilityMeasure.coe_mk, Measure.sum_apply _ (.singleton _),
    _root_.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (.singleton _), tsum_fintype]
  rw [Finset.sum_eq_single (cyclicCtxEmbed hn j s)]
  · simp only [cyclicCtxEmbed_self, cyclicCtxEmbed_succ]
    split_ifs <;> norm_num
  · intro y _ hne; simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Canonical anti-periodic Popescu--Rohrlich / Liar cycle `cyclicPRBox hn` of rank `n ≥ 2`. -/
@[expose] def cyclicPRBox {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    ContentContextFamily (ZMod n) (ZMod n) (fun _ ↦ Bool) :=
  cyclicSystem (cyclicPRBoxLaws hn)

/-- **Exact saturation of the universal upper bound by the PR-box / Liar cycle**: for every rank
`n ≥ 2`, `(cyclicPRBox hn).contextualityDegree (cyclicCanonicalPairs _) = 1`. -/
theorem cyclicPRBox_contextualityDegree_eq {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (cyclicPRBox hn).contextualityDegree (cyclicCanonicalPairs (cyclicPRBoxLaws hn)) = 1 := by
  classical
  dsimp only [cyclicPRBox]
  refine le_antisymm (cyclic_contextualityDegree_le_one hn (cyclicPRBoxLaws hn)) ?_
  have hmarg : ∀ (i j : ZMod n) (h : cyclicInc n i j),
      (((cyclicSystem (cyclicPRBoxLaws hn)).marginal i j h : Measure Bool).real {true}) =
        1 / 2 := by
    intro i j h
    rcases eq_or_ne i j with rfl | hij
    · have hrow := cyclicCell_row_sum hn (cyclicPRBoxLaws hn) i true
      rw [Fintype.sum_bool, cyclicCell_cyclicPRBoxLaws, cyclicCell_cyclicPRBoxLaws] at hrow
      simp only [ne_eq, Bool.true_eq_false, not_false_eq_true,
        not_true_eq_false, ↓reduceIte] at hrow
      split_ifs at hrow <;> linarith
    · obtain rfl := h.resolve_left hij
      have hcol := cyclicCell_col_sum hn (cyclicPRBoxLaws hn) j true
      rw [Fintype.sum_bool, cyclicCell_cyclicPRBoxLaws, cyclicCell_cyclicPRBoxLaws] at hcol
      simp only [ne_eq, Bool.false_eq_true, not_false_eq_true,
        not_true_eq_false, ↓reduceIte] at hcol
      split_ifs at hcol <;> linarith
  have hshift : cyclicShiftIndex (cyclicPRBoxLaws hn) = 0 := by
    rw [cyclicShiftIndex_def]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [cyclicMarginalExp_def, cyclicMarginalExp_def, hmarg, hmarg]; ring
  have hcorr : ∀ j : ZMod n, cyclicPairCorr (cyclicPRBoxLaws hn) j = if j = 0 then -1 else 1 := by
    intro j
    have := Fintype.ofFinite (CyclicCtxSpace n j)
    rw [cyclicPairCorr_def, integral_fintype Integrable.of_finite,
      ← Fintype.sum_bijective (cyclicCtxEmbed hn j) (cyclicCtxEmbed_bijective hn j) _ _
        fun _ ↦ rfl, Fintype.sum_prod_type]
    simp only [smul_eq_mul, cyclicCtxEmbed_self, cyclicCtxEmbed_succ]
    change ∑ a : Bool, ∑ b : Bool,
      cyclicCell hn (cyclicPRBoxLaws hn) j (a, b) * (cyclicSign a * cyclicSign b) = _
    rcases eq_or_ne j 0 with rfl | hj
    · simp [cyclicCell_cyclicPRBoxLaws]; norm_num
    · simp [cyclicCell_cyclicPRBoxLaws, hj]
  let γ : ZMod n → ℤ := fun j ↦ if j = 0 then -1 else 1
  have hγ : IsOddParitySign γ :=
    (isOddParitySign_iff γ).mpr ⟨fun j ↦ by dsimp only [γ]; split_ifs <;> simp, by simp [γ]⟩
  have hsum : oddParitySignedSum (cyclicPRBoxLaws hn) γ = (n : ℝ) := by
    rw [oddParitySignedSum_def]
    have hterm : ∀ j : ZMod n, (γ j : ℝ) * cyclicPairCorr (cyclicPRBoxLaws hn) j = 1 := fun j ↦ by
      rw [hcorr j]; dsimp only [γ]; split_ifs <;> norm_num
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  have hge := two_mul_contextualityDegree_cyclic_ge hn (cyclicPRBoxLaws hn) γ hγ
  rw [hsum, hshift] at hge
  linarith

/-- For every rank `n ≥ 2`, the anti-periodic PR-box / Liar cycle `cyclicPRBox hn` is
contextual. -/
theorem cyclicPRBox_isContextual {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (cyclicPRBox hn).IsContextual := by
  have h := cyclicPRBox_contextualityDegree_eq hn
  dsimp only [cyclicPRBox] at h ⊢
  rw [cyclic_isContextual_iff_contextualityDegree_pos hn, h]
  exact zero_lt_one

end MarkovGluingAndPRBox

end ProbabilityTheory
