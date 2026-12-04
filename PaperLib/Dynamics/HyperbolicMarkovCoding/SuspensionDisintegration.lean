/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Flow.SuspensionMeasure.Basic
public import PaperLib.Dynamics.HyperbolicMarkovCoding.MarkovShift

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Suspension Koopman Operators, `C_susp` Separation, and Ambrose–Kakutani Disintegration

This module provides the functional-analytic and measure-theoretic core for lifting invariant flow
measures on a Bowen Markov suspension coding:

1. **Suspension observable space and Koopman semigroup**: the closed subspace
   `PaperLib.Dynamics.suspSubmodule` of continuous functions
   `f : C(TwoSidedMarkovSpace T × [0, 1], ℝ)` satisfying the seam condition
   `f (w, 1) = f (σ w, 0)`, together with its Koopman semigroup `PaperLib.Dynamics.koopmanOp`
   induced by `specialSemiflow` and uniform small-time continuity
   `PaperLib.Dynamics.koopmanFun_uniform_small`.
2. **Separation of suspension measures by `C_susp`**:
   `PaperLib.Dynamics.measure_eq_of_forall_integral_evalSpecial_eq` proves that two probability
   measures on `TwoSidedMarkovSpace T × ℝ` supported on `specialPhaseSpace roof` with identical
   integrals on `evalSpecial roof f` for all `f ∈ suspSubmodule T` are equal.
3. **Ambrose–Kakutani vertical-strip disintegration**:
   `PaperLib.Dynamics.ambrose_kakutani_disintegration` proves that every
   `specialSemiflow`-invariant probability measure supported on `specialPhaseSpace roof` has the
   form `suspensionMeasure νHat roof` for a `twoSidedMarkovShift T`-invariant probability measure
   `νHat`.

All results are proved without `sorry` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations
- `PaperLib.Dynamics.SuspUnitIcc`, `PaperLib.Dynamics.suspClamp`,
  `PaperLib.Dynamics.suspSubmodule`, `PaperLib.Dynamics.unitToSpecial`,
  `PaperLib.Dynamics.evalSpecial`, `PaperLib.Dynamics.koopmanFun`,
  `PaperLib.Dynamics.koopmanOp`
- `PaperLib.Dynamics.koopmanFun_uniform_small`
- `PaperLib.Dynamics.measure_eq_of_forall_integral_evalSpecial_eq`
- `PaperLib.Dynamics.ambrose_kakutani_disintegration`

## References
- W. Ambrose, *Representation of Ergodic Flows*, Ann. of Math. **42** (1941), 723–739.
- W. Ambrose and S. Kakutani, *Structure and continuity of measurable flows*, Duke Math. J. **9**
  (1942), 25–42.
- R. Bowen and D. Ruelle, *The ergodic theory of Axiom A flows*, Invent. Math. **29** (1975),
  181–202.
- I. P. Cornfeld, S. V. Fomin, and Ya. G. Sinai, *Ergodic Theory*, Grundlehren math. Wiss. **245**,
  Springer, 1982.
-/

open Dynamics Filter MeasureTheory Set
open scoped ENNReal Topology

namespace PaperLib.Dynamics

/-! ### Unit-Interval Clamping and Generating π-Systems -/

section UnitClampAndGen

/-- Closed unit interval `[0, 1] ⊆ ℝ` used for rescaled suspension coordinates. -/
public abbrev SuspUnitIcc : Type := Set.Icc (0 : ℝ) 1

/-- Clamping map `ℝ → [0, 1]` sending `x` to `max 0 (min 1 x)`. -/
@[expose] public def suspClamp (x : ℝ) : SuspUnitIcc :=
  ⟨max 0 (min 1 x), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Continuity of `suspClamp`. -/
public lemma continuous_suspClamp : Continuous suspClamp :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

/-- `suspClamp` fixes points of `[0, 1]`. -/
public lemma suspClamp_val_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (suspClamp x).1 = x := by
  dsimp only [suspClamp]
  rw [min_eq_right hx.2, max_eq_right hx.1]

/-- `suspClamp 0 = 0`. -/
@[simp] public lemma suspClamp_zero :
    suspClamp 0 = ⟨0, le_rfl, by norm_num⟩ :=
  Subtype.ext (suspClamp_val_of_mem ⟨le_rfl, by norm_num⟩)

/-- `suspClamp 1 = 1`. -/
@[simp] public lemma suspClamp_one :
    suspClamp 1 = ⟨1, by norm_num, le_rfl⟩ :=
  Subtype.ext (suspClamp_val_of_mem ⟨by norm_num, le_rfl⟩)

private lemma continuous_indicator_one_of_isClopen {X : Type*} [TopologicalSpace X]
    {C : Set X} (hC : IsClopen C) : Continuous (C.indicator (fun _ ↦ (1 : ℝ))) := by
  rw [continuous_def]
  intro U hU
  by_cases h1 : (1 : ℝ) ∈ U <;> by_cases h0 : (0 : ℝ) ∈ U
  · convert isOpen_univ
    ext x; by_cases hx : x ∈ C <;> simp [hx, h1, h0]
  · convert hC.isOpen
    ext x; by_cases hx : x ∈ C <;> simp [hx, h1, h0]
  · convert hC.isClosed.isOpen_compl
    ext x; by_cases hx : x ∈ C <;> simp [hx, h1, h0]
  · convert isOpen_empty
    ext x; by_cases hx : x ∈ C <;> simp [hx, h1, h0]

private lemma measurableSet_generateFrom_clopen {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [ZeroDimensionalSpace X] [MeasurableSpace X] [BorelSpace X] :
    (inferInstance : MeasurableSpace X) =
      MeasurableSpace.generateFrom {C : Set X | IsClopen C} := by
  apply le_antisymm
  · rw [BorelSpace.measurable_eq (α := X)]
    refine MeasurableSpace.generateFrom_le fun U hU ↦ ?_
    let S : Set (Set X) := {C : Set X | IsClopen C ∧ C ⊆ U}
    have hS_open : ∀ C ∈ S, IsOpen C := fun _ hC ↦ hC.1.isOpen
    obtain ⟨T, hTcount, hTS, hTunion⟩ := TopologicalSpace.isOpen_sUnion_countable S hS_open
    have hUeq : U = ⋃₀ T := by
      rw [hTunion]
      ext x
      simp only [Set.mem_sUnion, Set.mem_ofPred_eq, S]
      refine ⟨fun hx ↦ ?_, fun ⟨C, ⟨_, hCU⟩, hxC⟩ ↦ hCU hxC⟩
      obtain ⟨C, hCcl, hxC, hCU⟩ :=
        isTopologicalBasis_isClopen.exists_subset_of_mem_open hx hU
      exact ⟨C, ⟨hCcl, hCU⟩, hxC⟩
    rw [hUeq]
    exact MeasurableSet.sUnion hTcount fun C hC ↦
      MeasurableSpace.measurableSet_generateFrom (hTS hC).1
  · refine MeasurableSpace.generateFrom_le fun C hC ↦ hC.isClosed.measurableSet

private lemma measurableSet_generateFrom_Ico :
    (inferInstance : MeasurableSpace ℝ) =
      MeasurableSpace.generateFrom {I : Set ℝ | ∃ a b : ℝ, I = Set.Ico a b} := by
  apply le_antisymm
  · rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Iio]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨b, rfl⟩
    have hEq : Set.Iio b = ⋃ n : ℕ, Set.Ico (b - (n : ℝ) - 1) b := by
      ext x
      simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Ico]
      refine ⟨fun hxb ↦ ?_, fun ⟨_, _, h⟩ ↦ h⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (b - x)
      exact ⟨n, by linarith, hxb⟩
    rw [hEq]
    exact MeasurableSet.iUnion fun n ↦
      MeasurableSpace.measurableSet_generateFrom ⟨b - (n : ℝ) - 1, b, rfl⟩
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨a, b, rfl⟩
    exact measurableSet_Ico

private lemma isPiSystem_Ico :
    IsPiSystem {I : Set ℝ | ∃ a b : ℝ, I = Set.Ico a b} := by
  rintro _ ⟨a₁, b₁, rfl⟩ _ ⟨a₂, b₂, rfl⟩ _
  exact ⟨max a₁ a₂, min b₁ b₂, Set.Ico_inter_Ico⟩

private lemma isCountablySpanning_Ico :
    IsCountablySpanning {I : Set ℝ | ∃ a b : ℝ, I = Set.Ico a b} := by
  refine ⟨fun n : ℕ ↦ Set.Ico (-(n : ℝ) - 1) ((n : ℝ) + 1),
    fun n ↦ ⟨-(n : ℝ) - 1, (n : ℝ) + 1, rfl⟩, ?_⟩
  ext x
  simp only [Set.mem_iUnion, Set.mem_Ico, Set.mem_univ, iff_true]
  obtain ⟨n, hn⟩ := exists_nat_gt |x|
  have h1 := abs_lt.mp hn
  exact ⟨n, by linarith, by linarith⟩

private lemma isPiSystem_prod_of_isPiSystem {α β : Type*} {C : Set (Set α)} {D : Set (Set β)}
    (hC : IsPiSystem C) (hD : IsPiSystem D) :
    IsPiSystem (Set.image2 (· ×ˢ ·) C D) := by
  rintro _ ⟨A₁, hA₁, B₁, hB₁, rfl⟩ _ ⟨A₂, hA₂, B₂, hB₂, rfl⟩ hne
  rw [Set.prod_inter_prod] at hne ⊢
  obtain ⟨⟨a, b⟩, ha, hb⟩ := hne
  exact ⟨A₁ ∩ A₂, hC A₁ hA₁ A₂ hA₂ ⟨a, ha⟩, B₁ ∩ B₂, hD B₁ hB₁ B₂ hB₂ ⟨b, hb⟩, rfl⟩

private lemma measure_restrict_iUnion_eq {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} {E : ℕ → Set α} (hEm : ∀ n, MeasurableSet (E n))
    (heq : ∀ n, μ.restrict (E n) = ν.restrict (E n)) :
    μ.restrict (⋃ n, E n) = ν.restrict (⋃ n, E n) := by
  ext s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
  have hU : ⋃ n, E n = ⋃ n, disjointed E n := (iUnion_disjointed).symm
  rw [hU]
  simp_rw [Set.inter_iUnion]
  rw [measure_iUnion (fun i j hij ↦ ((disjoint_disjointed E) hij).mono Set.inter_subset_right
      Set.inter_subset_right) (fun n ↦ hs.inter (MeasurableSet.disjointed hEm n)),
    measure_iUnion (fun i j hij ↦ ((disjoint_disjointed E) hij).mono Set.inter_subset_right
      Set.inter_subset_right) (fun n ↦ hs.inter (MeasurableSet.disjointed hEm n))]
  refine tsum_congr fun n ↦ ?_
  have hsub : s ∩ disjointed E n ⊆ E n := Set.inter_subset_right.trans (disjointed_subset E n)
  have hm : MeasurableSet (s ∩ disjointed E n) := hs.inter (MeasurableSet.disjointed hEm n)
  have h1 := congrArg (fun ρ : Measure α ↦ ρ (s ∩ disjointed E n)) (heq n)
  rwa [Measure.restrict_apply hm, Measure.restrict_apply hm, Set.inter_eq_left.mpr hsub] at h1

end UnitClampAndGen

/-! ### Suspension Observable Subspace and Koopman Semigroup -/

section SuspensionKoopman

variable {ι : Type*} [TopologicalSpace ι] {T : ι → ι → Prop}

/-- Subspace `C_susp(T)` of continuous real-valued functions on `TwoSidedMarkovSpace T × [0, 1]`
satisfying the suspension seam condition `f (w, 1) = f (σ w, 0)`. -/
@[expose] public def suspSubmodule (T : ι → ι → Prop) :
    Submodule ℝ C(TwoSidedMarkovSpace T × SuspUnitIcc, ℝ) where
  carrier := {f | ∀ w : TwoSidedMarkovSpace T,
    f (w, ⟨1, by norm_num, le_rfl⟩) = f (twoSidedMarkovShift T w, ⟨0, le_rfl, by norm_num⟩)}
  add_mem' hf hg w := congrArg₂ (· + ·) (hf w) (hg w)
  zero_mem' _ := rfl
  smul_mem' c _ hf w := congrArg (c • ·) (hf w)

/-- Every constant continuous function belongs to `suspSubmodule T`. -/
public lemma const_mem_suspSubmodule (T : ι → ι → Prop) (c : ℝ) :
    ContinuousMap.const (TwoSidedMarkovSpace T × SuspUnitIcc) c ∈ suspSubmodule T := fun _ ↦ rfl

/-- Canonical measurable map from `TwoSidedMarkovSpace T × [0, 1]` into `specialPhaseSpace roof`,
sending `(w, u)` with `u < 1` to `(w, u * roof w)` and `(w, 1)` to `(σ w, 0)`. -/
@[expose] public noncomputable def unitToSpecial (T : ι → ι → Prop)
    (roof : TwoSidedMarkovSpace T → ℝ) (z : TwoSidedMarkovSpace T × SuspUnitIcc) :
    TwoSidedMarkovSpace T × ℝ :=
  if z.2.1 < 1 then (z.1, z.2.1 * roof z.1) else (twoSidedMarkovShift T z.1, 0)

/-- Evaluation of `unitToSpecial`. -/
@[simp] public lemma unitToSpecial_apply (T : ι → ι → Prop)
    (roof : TwoSidedMarkovSpace T → ℝ) (z : TwoSidedMarkovSpace T × SuspUnitIcc) :
    unitToSpecial T roof z =
      if z.2.1 < 1 then (z.1, z.2.1 * roof z.1) else (twoSidedMarkovShift T z.1, 0) := rfl

/-- `unitToSpecial` always lands inside `specialPhaseSpace roof` for strictly positive `roof`. -/
public lemma unitToSpecial_mem_specialPhaseSpace {roof : TwoSidedMarkovSpace T → ℝ}
    (hpos : ∀ w, 0 < roof w) (z : TwoSidedMarkovSpace T × SuspUnitIcc) :
    unitToSpecial T roof z ∈ specialPhaseSpace roof := by
  dsimp only [unitToSpecial]
  split_ifs with hlt
  · exact ⟨mul_nonneg z.2.2.1 (hpos z.1).le, by nlinarith [hpos z.1]⟩
  · exact ⟨le_rfl, hpos (twoSidedMarkovShift T z.1)⟩

/-- Measurability of `unitToSpecial`. -/
public lemma measurable_unitToSpecial [MeasurableSpace ι] [BorelSpace ι]
    [SecondCountableTopology ι] {roof : TwoSidedMarkovSpace T → ℝ} (hroof : Measurable roof) :
    Measurable (unitToSpecial T roof) := by
  have hcond : MeasurableSet {z : TwoSidedMarkovSpace T × SuspUnitIcc | z.2.1 < 1} :=
    measurableSet_lt (measurable_subtype_coe.comp measurable_snd) measurable_const
  exact Measurable.ite hcond
    (measurable_fst.prodMk ((measurable_subtype_coe.comp measurable_snd).mul
      (hroof.comp measurable_fst)))
    (((twoSidedMarkovShift T).continuous.measurable.comp measurable_fst).prodMk measurable_const)

/-- Rescaled lift `f̃ (w, s) = f (w, suspClamp (s / roof w))` of `f ∈ C(X × [0, 1], ℝ)`. -/
@[expose] public noncomputable def evalSpecial (roof : TwoSidedMarkovSpace T → ℝ)
    (f : C(TwoSidedMarkovSpace T × SuspUnitIcc, ℝ)) (p : TwoSidedMarkovSpace T × ℝ) : ℝ :=
  f (p.1, suspClamp (p.2 / roof p.1))

/-- Evaluation of `evalSpecial` on a pair `(w, s)`. -/
@[simp] public lemma evalSpecial_apply (roof : TwoSidedMarkovSpace T → ℝ)
    (f : C(TwoSidedMarkovSpace T × SuspUnitIcc, ℝ)) (p : TwoSidedMarkovSpace T × ℝ) :
    evalSpecial roof f p = f (p.1, suspClamp (p.2 / roof p.1)) := rfl

/-- Measurability of `evalSpecial roof f`. -/
public lemma measurable_evalSpecial [MeasurableSpace ι] [BorelSpace ι]
    [SecondCountableTopology ι] {roof : TwoSidedMarkovSpace T → ℝ} (hroof : Measurable roof)
    (f : C(TwoSidedMarkovSpace T × SuspUnitIcc, ℝ)) :
    Measurable (evalSpecial roof f) :=
  f.continuous.measurable.comp
    (measurable_fst.prodMk (continuous_suspClamp.measurable.comp
      (measurable_snd.div (hroof.comp measurable_fst))))

/-- Composing `evalSpecial roof f` with `unitToSpecial` recovers `f` for `f ∈ suspSubmodule T`. -/
public lemma evalSpecial_unitToSpecial {roof : TwoSidedMarkovSpace T → ℝ}
    (hpos : ∀ w, 0 < roof w) {f : C(TwoSidedMarkovSpace T × SuspUnitIcc, ℝ)}
    (hf : f ∈ suspSubmodule T) (z : TwoSidedMarkovSpace T × SuspUnitIcc) :
    evalSpecial roof f (unitToSpecial T roof z) = f z := by
  dsimp only [evalSpecial, unitToSpecial]
  split_ifs with hlt
  · have hdiv : z.2.1 * roof z.1 / roof z.1 = z.2.1 := mul_div_cancel_right₀ _ (hpos z.1).ne'
    have hcl : suspClamp (z.2.1 * roof z.1 / roof z.1) = z.2 :=
      Subtype.ext (by rw [hdiv, suspClamp_val_of_mem z.2.2])
    rw [hcl]
  · have hz1 : z.2 = ⟨1, by norm_num, le_rfl⟩ :=
      Subtype.ext (le_antisymm z.2.2.2 (le_of_not_gt hlt))
    rw [zero_div, suspClamp_zero, ← hf z.1, ← hz1]

/-- Pointwise Koopman action `U_t f z = evalSpecial roof f (Φ_t (unitToSpecial z))`. -/
@[expose] public noncomputable def koopmanFun (roof : TwoSidedMarkovSpace T → ℝ) (t : ℝ)
    (f : C(TwoSidedMarkovSpace T × SuspUnitIcc, ℝ)) (z : TwoSidedMarkovSpace T × SuspUnitIcc) :
    ℝ :=
  evalSpecial roof f (specialSemiflow (twoSidedMarkovShift T) roof t (unitToSpecial T roof z))

/-- Pointwise evaluation of `koopmanFun`. -/
@[simp] public lemma koopmanFun_apply (roof : TwoSidedMarkovSpace T → ℝ) (t : ℝ)
    (f : C(TwoSidedMarkovSpace T × SuspUnitIcc, ℝ)) (z : TwoSidedMarkovSpace T × SuspUnitIcc) :
    koopmanFun roof t f z =
      evalSpecial roof f
        (specialSemiflow (twoSidedMarkovShift T) roof t (unitToSpecial T roof z)) := rfl

private lemma koopmanFun_small_eq {roof : TwoSidedMarkovSpace T → ℝ} {τMin : ℝ}
    (hτMin : 0 < τMin) (hlo : ∀ w, τMin ≤ roof w) {t : ℝ} (ht0 : 0 ≤ t) (ht : t < τMin)
    {f : C(TwoSidedMarkovSpace T × SuspUnitIcc, ℝ)} (hf : f ∈ suspSubmodule T)
    (z : TwoSidedMarkovSpace T × SuspUnitIcc) :
    koopmanFun roof t f z =
      if z.2.1 * roof z.1 + t ≤ roof z.1 then
        f (z.1, suspClamp ((z.2.1 * roof z.1 + t) / roof z.1))
      else
        f (twoSidedMarkovShift T z.1,
          suspClamp ((z.2.1 * roof z.1 + t - roof z.1) / roof (twoSidedMarkovShift T z.1))) := by
  have hpos : ∀ w, 0 < roof w := fun w ↦ hτMin.trans_le (hlo w)
  have hrz : 0 < roof z.1 := hpos z.1
  have hrσ : 0 < roof (twoSidedMarkovShift T z.1) := hpos (twoSidedMarkovShift T z.1)
  dsimp only [koopmanFun, evalSpecial, unitToSpecial]
  by_cases hu : z.2.1 < 1
  · simp only [hu, ↓reduceIte]
    have hnn : 0 ≤ z.2.1 * roof z.1 + t := by nlinarith [z.2.2.1, hrz]
    by_cases hle : z.2.1 * roof z.1 + t ≤ roof z.1
    · simp only [hle, ↓reduceIte]
      rcases lt_or_eq_of_le hle with hlt | heq
      · have hlap : lapCount (twoSidedMarkovShift T) roof z.1 (z.2.1 * roof z.1 + t) = 0 :=
          lapCount_eq_zero_of_lt _ hlt
        rw [specialSemiflow_def, hlap, birkhoffSum_zero_apply, sub_zero, Function.iterate_zero,
          id_eq]
      · have hlap : lapCount (twoSidedMarkovShift T) roof z.1 (z.2.1 * roof z.1 + t) = 1 := by
          rw [lapCount_eq_one_iff_of_nonneg _ hτMin hlo z.1 hnn]
          exact ⟨heq.ge, by linarith⟩
        rw [specialSemiflow_def, hlap, birkhoffSum_one_apply, Function.iterate_one, heq,
          sub_self, zero_div, div_self hrz.ne', suspClamp_zero, suspClamp_one, hf z.1]
    · simp only [hle, ↓reduceIte]
      have hgt : roof z.1 < z.2.1 * roof z.1 + t := lt_of_not_ge hle
      have hlap : lapCount (twoSidedMarkovShift T) roof z.1 (z.2.1 * roof z.1 + t) = 1 := by
        rw [lapCount_eq_one_iff_of_nonneg _ hτMin hlo z.1 hnn]
        refine ⟨hgt.le, ?_⟩
        have : z.2.1 * roof z.1 < roof z.1 := by nlinarith
        linarith [hlo (twoSidedMarkovShift T z.1)]
      rw [specialSemiflow_def, hlap, birkhoffSum_one_apply, Function.iterate_one]
  · simp only [hu, ↓reduceIte]
    have hz1 : z.2.1 = 1 := le_antisymm z.2.2.2 (le_of_not_gt hu)
    have hlap : lapCount (twoSidedMarkovShift T) roof (twoSidedMarkovShift T z.1) (0 + t) = 0 :=
      lapCount_eq_zero_of_lt _ (by linarith [hlo (twoSidedMarkovShift T z.1)])
    rw [specialSemiflow_def, hlap, birkhoffSum_zero_apply, sub_zero, zero_add,
      Function.iterate_zero, id_eq]
    by_cases hle : z.2.1 * roof z.1 + t ≤ roof z.1
    · simp only [hle, ↓reduceIte]
      have ht_zero : t = 0 := by rw [hz1, one_mul] at hle; linarith
      rw [ht_zero, hz1, one_mul, add_zero, zero_div, div_self hrz.ne', suspClamp_zero,
        suspClamp_one, hf z.1]
    · simp only [hle, ↓reduceIte]
      rw [hz1, one_mul, add_sub_cancel_left]

private lemma continuous_koopmanFun_small {roof : TwoSidedMarkovSpace T → ℝ}
    (hroof_cont : Continuous roof) {τMin : ℝ} (hτMin : 0 < τMin) (hlo : ∀ w, τMin ≤ roof w)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t < τMin)
    {f : C(TwoSidedMarkovSpace T × SuspUnitIcc, ℝ)} (hf : f ∈ suspSubmodule T) :
    Continuous (koopmanFun roof t f) := by
  have hpos : ∀ w, 0 < roof w := fun w ↦ hτMin.trans_le (hlo w)
  have hfun : koopmanFun roof t f = fun z ↦
      if z.2.1 * roof z.1 + t ≤ roof z.1 then
        f (z.1, suspClamp ((z.2.1 * roof z.1 + t) / roof z.1))
      else
        f (twoSidedMarkovShift T z.1,
          suspClamp ((z.2.1 * roof z.1 + t - roof z.1) / roof (twoSidedMarkovShift T z.1))) :=
    funext fun z ↦ koopmanFun_small_eq hτMin hlo ht0 ht hf z
  rw [hfun]
  have h1 : Continuous (fun z : TwoSidedMarkovSpace T × SuspUnitIcc ↦ z.2.1 * roof z.1 + t) :=
    ((continuous_subtype_val.comp continuous_snd).mul (hroof_cont.comp continuous_fst)).add
      continuous_const
  have h2 : Continuous (fun z : TwoSidedMarkovSpace T × SuspUnitIcc ↦ roof z.1) :=
    hroof_cont.comp continuous_fst
  have hg₁ : Continuous (fun z : TwoSidedMarkovSpace T × SuspUnitIcc ↦
      f (z.1, suspClamp ((z.2.1 * roof z.1 + t) / roof z.1))) :=
    f.continuous.comp (continuous_fst.prodMk (continuous_suspClamp.comp
      (h1.div h2 fun z ↦ (hpos z.1).ne')))
  have hg₂ : Continuous (fun z : TwoSidedMarkovSpace T × SuspUnitIcc ↦
      f (twoSidedMarkovShift T z.1,
        suspClamp ((z.2.1 * roof z.1 + t - roof z.1) / roof (twoSidedMarkovShift T z.1)))) :=
    f.continuous.comp (((twoSidedMarkovShift T).continuous.comp continuous_fst).prodMk
      (continuous_suspClamp.comp ((h1.sub h2).div
        (hroof_cont.comp ((twoSidedMarkovShift T).continuous.comp continuous_fst))
        fun z ↦ (hpos (twoSidedMarkovShift T z.1)).ne')))
  refine Continuous.if_le hg₁ hg₂ h1 h2 fun z hzeq ↦ ?_
  rw [hzeq, div_self (hpos z.1).ne', sub_self, zero_div, suspClamp_zero, suspClamp_one, hf z.1]

private lemma koopmanFun_seam {roof : TwoSidedMarkovSpace T → ℝ} {t : ℝ}
    (f : C(TwoSidedMarkovSpace T × SuspUnitIcc, ℝ)) (w : TwoSidedMarkovSpace T) :
    koopmanFun roof t f (w, ⟨1, by norm_num, le_rfl⟩) =
      koopmanFun roof t f (twoSidedMarkovShift T w, ⟨0, le_rfl, by norm_num⟩) := by
  dsimp only [koopmanFun, unitToSpecial]
  have h1 : ¬ ((1 : ℝ) < 1) := lt_irrefl 1
  have h0 : (0 : ℝ) < 1 := by norm_num
  simp only [h1, h0, ↓reduceIte, zero_mul]

private lemma koopmanFun_add {roof : TwoSidedMarkovSpace T → ℝ} {τMin : ℝ}
    (hτMin : 0 < τMin) (hlo : ∀ w, τMin ≤ roof w) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (f : C(TwoSidedMarkovSpace T × SuspUnitIcc, ℝ))
    (gCont : C(TwoSidedMarkovSpace T × SuspUnitIcc, ℝ))
    (hgCont : ∀ z, gCont z = koopmanFun roof t₂ f z)
    (z : TwoSidedMarkovSpace T × SuspUnitIcc) :
    koopmanFun roof t₁ gCont z = koopmanFun roof (t₁ + t₂) f z := by
  have hpos : ∀ w, 0 < roof w := fun w ↦ hτMin.trans_le (hlo w)
  let p := unitToSpecial T roof z
  have hp : p ∈ specialPhaseSpace roof := unitToSpecial_mem_specialPhaseSpace hpos z
  let q := specialSemiflow (twoSidedMarkovShift T) roof t₁ p
  have hq : q ∈ specialPhaseSpace roof :=
    specialSemiflow_mem_specialPhaseSpace (twoSidedMarkovShift T) hτMin hlo ht₁ hp
  have hq_div_lt : q.2 / roof q.1 < 1 := (div_lt_one (hpos q.1)).mpr hq.2
  have hq_div_nn : 0 ≤ q.2 / roof q.1 := div_nonneg hq.1 (hpos q.1).le
  have hcl : suspClamp (q.2 / roof q.1) = ⟨q.2 / roof q.1, hq_div_nn, hq_div_lt.le⟩ :=
    Subtype.ext (suspClamp_val_of_mem ⟨hq_div_nn, hq_div_lt.le⟩)
  have huq : unitToSpecial T roof (q.1, suspClamp (q.2 / roof q.1)) = q := by
    dsimp only [unitToSpecial]
    rw [hcl]
    simp only [hq_div_lt, ↓reduceIte, div_mul_cancel₀ _ (hpos q.1).ne']
  calc koopmanFun roof t₁ gCont z
      = gCont (q.1, suspClamp (q.2 / roof q.1)) := rfl
    _ = koopmanFun roof t₂ f (q.1, suspClamp (q.2 / roof q.1)) := hgCont _
    _ = evalSpecial roof f (specialSemiflow (twoSidedMarkovShift T) roof t₂ q) := by
        dsimp only [koopmanFun]; rw [huq]
    _ = evalSpecial roof f (specialSemiflow (twoSidedMarkovShift T) roof (t₁ + t₂) p) := by
        rw [specialSemiflow_add_of_mem _ hτMin hlo ht₁ ht₂ hp]
    _ = koopmanFun roof (t₁ + t₂) f z := rfl

private lemma continuous_koopmanFun {roof : TwoSidedMarkovSpace T → ℝ}
    (hroof_cont : Continuous roof) {τMin : ℝ} (hτMin : 0 < τMin) (hlo : ∀ w, τMin ≤ roof w)
    {t : ℝ} (ht : 0 ≤ t) {f : C(TwoSidedMarkovSpace T × SuspUnitIcc, ℝ)}
    (hf : f ∈ suspSubmodule T) :
    Continuous (koopmanFun roof t f) := by
  let δ : ℝ := τMin / 2
  have hδ_pos : 0 < δ := half_pos hτMin
  have hδ_lt : δ < τMin := half_lt_self hτMin
  obtain ⟨k, hk⟩ := exists_nat_gt (t / δ)
  induction k generalizing t with
  | zero =>
    have ht_lt : t < τMin := by
      have : t / δ < 0 := by simpa using hk
      have := (div_lt_iff₀ hδ_pos).mp this
      linarith
    exact continuous_koopmanFun_small hroof_cont hτMin hlo ht ht_lt hf
  | succ k ih =>
    by_cases ht_lt : t < τMin
    · exact continuous_koopmanFun_small hroof_cont hτMin hlo ht ht_lt hf
    · have ht_ge : δ ≤ t := by linarith
      have ht'_nn : 0 ≤ t - δ := sub_nonneg.mpr ht_ge
      have ht'_lt : (t - δ) / δ < (k : ℝ) := by
        rw [sub_div, div_self hδ_pos.ne']
        push_cast at hk
        linarith
      have hcont' : Continuous (koopmanFun roof (t - δ) f) := ih ht'_nn ht'_lt
      let gCont : C(TwoSidedMarkovSpace T × SuspUnitIcc, ℝ) := ⟨koopmanFun roof (t - δ) f, hcont'⟩
      have hg_seam : gCont ∈ suspSubmodule T := fun w ↦ koopmanFun_seam f w
      have hfun : koopmanFun roof t f = koopmanFun roof δ gCont := by
        ext z
        rw [koopmanFun_add hτMin hlo hδ_pos.le ht'_nn f gCont (fun _ ↦ rfl) z,
          add_sub_cancel]
      rw [hfun]
      exact continuous_koopmanFun_small hroof_cont hτMin hlo hδ_pos.le hδ_lt hg_seam

/-- Koopman operator `U_t : suspSubmodule T →ₗ[ℝ] suspSubmodule T` (`LinearMap` acting on
continuous seam-matched observables) for `t ≥ 0`. -/
public noncomputable def koopmanOp {roof : TwoSidedMarkovSpace T → ℝ}
    (hroof_cont : Continuous roof) {τMin : ℝ} (hτMin : 0 < τMin) (hlo : ∀ w, τMin ≤ roof w)
    {t : ℝ} (ht : 0 ≤ t) : suspSubmodule T →ₗ[ℝ] suspSubmodule T where
  toFun f := ⟨⟨koopmanFun roof t f.1, continuous_koopmanFun hroof_cont hτMin hlo ht f.2⟩,
    fun w ↦ koopmanFun_seam f.1 w⟩
  map_add' _ _ := Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)
  map_smul' _ _ := Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)

/-- Pointwise evaluation of `koopmanOp`. -/
@[simp] public lemma koopmanOp_apply {roof : TwoSidedMarkovSpace T → ℝ}
    (hroof_cont : Continuous roof) {τMin : ℝ} (hτMin : 0 < τMin) (hlo : ∀ w, τMin ≤ roof w)
    {t : ℝ} (ht : 0 ≤ t) (f : suspSubmodule T) (z : TwoSidedMarkovSpace T × SuspUnitIcc) :
    (koopmanOp hroof_cont hτMin hlo ht f).1 z = koopmanFun roof t f.1 z := by rfl

/-- Semigroup law `U_{t₁} (U_{t₂} f) = U_{t₁ + t₂} f` for `koopmanOp`. -/
public lemma koopmanOp_add {roof : TwoSidedMarkovSpace T → ℝ}
    (hroof_cont : Continuous roof) {τMin : ℝ} (hτMin : 0 < τMin) (hlo : ∀ w, τMin ≤ roof w)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (f : suspSubmodule T) :
    koopmanOp hroof_cont hτMin hlo ht₁ (koopmanOp hroof_cont hτMin hlo ht₂ f) =
      koopmanOp hroof_cont hτMin hlo (add_nonneg ht₁ ht₂) f := by
  apply Subtype.ext; apply ContinuousMap.ext; intro z
  exact koopmanFun_add hτMin hlo ht₁ ht₂ f.1 (koopmanOp hroof_cont hτMin hlo ht₂ f).1
    (fun _ ↦ rfl) z

/-- Uniform small-time sup-norm continuity `|U_t f z - f z| ≤ ε` for every `f ∈ suspSubmodule T`. -/
public lemma koopmanFun_uniform_small [Finite ι] [DiscreteTopology ι]
    {roof : TwoSidedMarkovSpace T → ℝ} {τMin : ℝ}
    (hτMin : 0 < τMin) (hlo : ∀ w, τMin ≤ roof w)
    (f : suspSubmodule T) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t : ℝ, 0 ≤ t → t < δ →
      ∀ z : TwoSidedMarkovSpace T × SuspUnitIcc, |koopmanFun roof t f.1 z - f.1 z| ≤ ε := by
  let _ : MetricSpace (TwoSidedMarkovSpace T) := twoSidedMarkovMetricSpace T
  have hpos : ∀ w, 0 < roof w := fun w ↦ hτMin.trans_le (hlo w)
  have huc : UniformContinuous f.1 := CompactSpace.uniformContinuous_of_continuous f.1.continuous
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε)
  have hclose : ∀ (w : TwoSidedMarkovSpace T) (u₁ u₂ : SuspUnitIcc),
      |u₁.1 - u₂.1| < η → |f.1 (w, u₁) - f.1 (w, u₂)| < ε / 2 := by
    intro w u₁ u₂ hu
    have hdist : dist (w, u₁) (w, u₂) < η := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Subtype.dist_eq, Real.dist_eq]
      exact hu
    simpa [Real.dist_eq] using hη hdist
  refine ⟨min τMin (η * τMin), lt_min hτMin (mul_pos hη_pos hτMin), fun t ht0 htδ z ↦ ?_⟩
  have htτ : t < τMin := lt_of_lt_of_le htδ (min_le_left _ _)
  have htη : t < η * τMin := lt_of_lt_of_le htδ (min_le_right _ _)
  rw [koopmanFun_small_eq hτMin hlo ht0 htτ f.2 z]
  split_ifs with hle
  · have hmem1 : (z.2.1 * roof z.1 + t) / roof z.1 ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (by nlinarith [z.2.2.1, hpos z.1]) (hpos z.1).le,
        (div_le_one (hpos z.1)).mpr hle⟩
    have hdiff : |(suspClamp ((z.2.1 * roof z.1 + t) / roof z.1)).1 - z.2.1| < η := by
      rw [suspClamp_val_of_mem hmem1,
        show (z.2.1 * roof z.1 + t) / roof z.1 - z.2.1 = t / roof z.1 by
          field_simp [(hpos z.1).ne']; ring,
        abs_of_nonneg (div_nonneg ht0 (hpos z.1).le)]
      calc t / roof z.1 ≤ t / τMin := div_le_div_of_nonneg_left ht0 hτMin (hlo z.1)
        _ < η := (div_lt_iff₀ hτMin).mpr htη
    exact (hclose z.1 _ z.2 hdiff).le.trans (by linarith)
  · have hgt : roof z.1 < z.2.1 * roof z.1 + t := lt_of_not_ge hle
    have hrσ : τMin ≤ roof (twoSidedMarkovShift T z.1) := hlo (twoSidedMarkovShift T z.1)
    have hrσ_pos : 0 < roof (twoSidedMarkovShift T z.1) := hτMin.trans_le hrσ
    have hnum_nn : 0 ≤ z.2.1 * roof z.1 + t - roof z.1 := by linarith
    have hnum_le : z.2.1 * roof z.1 + t - roof z.1 ≤ t := by nlinarith [z.2.2.2, hpos z.1]
    have hmem2 : (z.2.1 * roof z.1 + t - roof z.1) / roof (twoSidedMarkovShift T z.1) ∈
        Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hnum_nn hrσ_pos.le, (div_le_one hrσ_pos).mpr (by linarith)⟩
    let u0 : SuspUnitIcc := ⟨0, le_rfl, by norm_num⟩
    let u1 : SuspUnitIcc := ⟨1, by norm_num, le_rfl⟩
    have hd1 : |(suspClamp ((z.2.1 * roof z.1 + t - roof z.1) /
        roof (twoSidedMarkovShift T z.1))).1 - u0.1| < η := by
      rw [suspClamp_val_of_mem hmem2]
      dsimp only [u0]
      rw [sub_zero, abs_of_nonneg (div_nonneg hnum_nn hrσ_pos.le)]
      calc (z.2.1 * roof z.1 + t - roof z.1) / roof (twoSidedMarkovShift T z.1)
          ≤ t / roof (twoSidedMarkovShift T z.1) := div_le_div_of_nonneg_right hnum_le hrσ_pos.le
        _ ≤ t / τMin := div_le_div_of_nonneg_left ht0 hτMin hrσ
        _ < η := (div_lt_iff₀ hτMin).mpr htη
    have hd2 : |u1.1 - z.2.1| < η := by
      dsimp only [u1]
      rw [abs_of_nonneg (sub_nonneg.mpr z.2.2.2)]
      have h1 : (1 - z.2.1) * roof z.1 < t := by linarith
      have h2 : 1 - z.2.1 < t / roof z.1 := (lt_div_iff₀ (hpos z.1)).mpr h1
      calc 1 - z.2.1 < t / roof z.1 := h2
        _ ≤ t / τMin := div_le_div_of_nonneg_left ht0 hτMin (hlo z.1)
        _ < η := (div_lt_iff₀ hτMin).mpr htη
    have hc1 := hclose (twoSidedMarkovShift T z.1) _ u0 hd1
    have hc2 := hclose z.1 u1 z.2 hd2
    have hseam : f.1 (twoSidedMarkovShift T z.1, u0) = f.1 (z.1, u1) := (f.2 z.1).symm
    rw [hseam] at hc1
    have hc2' : |f.1 (z.1, u1) - f.1 z| < ε / 2 := hc2
    have htri := abs_add_le
      (f.1 (twoSidedMarkovShift T z.1,
        suspClamp ((z.2.1 * roof z.1 + t - roof z.1) / roof (twoSidedMarkovShift T z.1))) -
        f.1 (z.1, u1))
      (f.1 (z.1, u1) - f.1 z)
    rw [sub_add_sub_cancel] at htri
    linarith

end SuspensionKoopman

/-! ### Separation by `C_susp` and Ambrose–Kakutani Vertical-Strip Disintegration -/

section MeasureDisintegration

variable {ι : Type*} [Finite ι] [TopologicalSpace ι] [DiscreteTopology ι]
  [MeasurableSpace ι] [BorelSpace ι] {T : ι → ι → Prop}

/-- Two probability measures on `TwoSidedMarkovSpace T × ℝ` supported on `specialPhaseSpace roof`
that integrate `evalSpecial roof f` identically for every `f ∈ suspSubmodule T` are equal. -/
public theorem measure_eq_of_forall_integral_evalSpecial_eq
    {roof : TwoSidedMarkovSpace T → ℝ} (hroof_cont : Continuous roof)
    {τMin : ℝ} (hτMin : 0 < τMin) (hlo : ∀ w, τMin ≤ roof w)
    {m₁ m₂ : Measure (TwoSidedMarkovSpace T × ℝ)}
    [IsProbabilityMeasure m₁] [IsProbabilityMeasure m₂]
    (hm₁ : m₁ (specialPhaseSpace roof)ᶜ = 0) (hm₂ : m₂ (specialPhaseSpace roof)ᶜ = 0)
    (heq : ∀ f ∈ suspSubmodule T,
      ∫ p, evalSpecial roof f p ∂m₁ = ∫ p, evalSpecial roof f p ∂m₂) :
    m₁ = m₂ := by
  classical
  have hpos : ∀ w, 0 < roof w := fun w ↦ hτMin.trans_le (hlo w)
  let π : TwoSidedMarkovSpace T × ℝ → TwoSidedMarkovSpace T × ℝ :=
    fun p ↦ (p.1, p.2 / roof p.1)
  let πInv : TwoSidedMarkovSpace T × ℝ → TwoSidedMarkovSpace T × ℝ :=
    fun p ↦ (p.1, p.2 * roof p.1)
  have hπ_meas : Measurable π :=
    measurable_fst.prodMk (measurable_snd.div (hroof_cont.measurable.comp measurable_fst))
  have hπInv_meas : Measurable πInv :=
    measurable_fst.prodMk (measurable_snd.mul (hroof_cont.measurable.comp measurable_fst))
  have hleft : Function.LeftInverse πInv π := fun p ↦
    Prod.ext rfl (div_mul_cancel₀ p.2 (hpos p.1).ne')
  let ν₁ := Measure.map π m₁
  let ν₂ := Measure.map π m₂
  have _ : IsProbabilityMeasure ν₁ :=
    ⟨by rw [Measure.map_apply hπ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have _ : IsProbabilityMeasure ν₂ :=
    ⟨by rw [Measure.map_apply hπ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hsupp_map : ∀ (m : Measure (TwoSidedMarkovSpace T × ℝ)),
      m (specialPhaseSpace roof)ᶜ = 0 →
      Measure.map π m (Set.univ ×ˢ Set.Ico (0 : ℝ) 1)ᶜ = 0 := by
    intro m hm
    have hpre : π ⁻¹' (Set.univ ×ˢ Set.Ico (0 : ℝ) 1)ᶜ = (specialPhaseSpace roof)ᶜ := by
      ext p
      simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and,
        Set.mem_Ico, mem_specialPhaseSpace_iff, π]
      rw [div_nonneg_iff, div_lt_one (hpos p.1)]
      exact not_congr (and_congr
        ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ by linarith [hpos p.1]),
          fun h ↦ Or.inl ⟨h, (hpos p.1).le⟩⟩ Iff.rfl)
    rw [Measure.map_apply hπ_meas (MeasurableSet.univ.prod measurableSet_Ico).compl, hpre, hm]
  have hν₁_supp : ν₁ (Set.univ ×ˢ Set.Ico (0 : ℝ) 1)ᶜ = 0 := hsupp_map m₁ hm₁
  have hν₂_supp : ν₂ (Set.univ ×ˢ Set.Ico (0 : ℝ) 1)ᶜ = 0 := hsupp_map m₂ hm₂
  have hint_ν : ∀ f ∈ suspSubmodule T,
      ∫ p, f (p.1, suspClamp p.2) ∂ν₁ = ∫ p, f (p.1, suspClamp p.2) ∂ν₂ := by
    intro f hf
    have hcont : Continuous (fun p : TwoSidedMarkovSpace T × ℝ ↦ f (p.1, suspClamp p.2)) :=
      f.continuous.comp (continuous_fst.prodMk (continuous_suspClamp.comp continuous_snd))
    rw [integral_map hπ_meas.aemeasurable hcont.aestronglyMeasurable,
      integral_map hπ_meas.aemeasurable hcont.aestronglyMeasurable]
    exact heq f hf
  -- Step 1: Agreement on `C ×ˢ {0}` for every clopen `C ⊆ TwoSidedMarkovSpace T`.
  have hzero : ∀ (C : Set (TwoSidedMarkovSpace T)), IsClopen C →
      ν₁ (C ×ˢ ({0} : Set ℝ)) = ν₂ (C ×ˢ ({0} : Set ℝ)) := by
    intro C hC
    let σ := twoSidedMarkovShift T
    have hCσ : IsClopen (σ ⁻¹' C) := hC.preimage σ.continuous
    let fSeq : ℕ → C(TwoSidedMarkovSpace T × SuspUnitIcc, ℝ) := fun n ↦
      ⟨fun z ↦ C.indicator (fun _ ↦ (1 : ℝ)) z.1 * max 0 (1 - ((n + 2 : ℕ) : ℝ) * z.2.1) +
        (σ ⁻¹' C).indicator (fun _ ↦ (1 : ℝ)) z.1 *
          max 0 (1 - ((n + 2 : ℕ) : ℝ) * (1 - z.2.1)), by
        have h1 : Continuous (fun z : TwoSidedMarkovSpace T × SuspUnitIcc ↦
            C.indicator (fun _ ↦ (1 : ℝ)) z.1) :=
          (continuous_indicator_one_of_isClopen hC).comp continuous_fst
        have h2 : Continuous (fun z : TwoSidedMarkovSpace T × SuspUnitIcc ↦
            (σ ⁻¹' C).indicator (fun _ ↦ (1 : ℝ)) z.1) :=
          (continuous_indicator_one_of_isClopen hCσ).comp continuous_fst
        have h3 : Continuous (fun z : TwoSidedMarkovSpace T × SuspUnitIcc ↦
            max (0 : ℝ) (1 - ((n + 2 : ℕ) : ℝ) * z.2.1)) :=
          continuous_const.max (continuous_const.sub
            (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))
        have h4 : Continuous (fun z : TwoSidedMarkovSpace T × SuspUnitIcc ↦
            max (0 : ℝ) (1 - ((n + 2 : ℕ) : ℝ) * (1 - z.2.1))) :=
          continuous_const.max (continuous_const.sub
            (continuous_const.mul (continuous_const.sub
              (continuous_subtype_val.comp continuous_snd))))
        exact (h1.mul h3).add (h2.mul h4)⟩
    have hfSeq_mem : ∀ n, fSeq n ∈ suspSubmodule T := fun n w ↦ by
      simp only [fSeq, ContinuousMap.coe_mk]
      have hn : (1 : ℝ) - ((n + 2 : ℕ) : ℝ) ≤ 0 := by push_cast; linarith
      rw [sub_self, sub_zero, mul_zero, mul_one,
        show max (0 : ℝ) (1 - 0) = 1 by norm_num,
        show max (0 : ℝ) (1 - ((n + 2 : ℕ) : ℝ)) = 0 from max_eq_left hn]
      simp only [mul_zero, zero_add, add_zero, mul_one]
      by_cases hw : twoSidedMarkovShift T w ∈ C <;> simp [σ, hw]
    have hlim : ∀ (ν : Measure (TwoSidedMarkovSpace T × ℝ)), [IsProbabilityMeasure ν] →
        ν (Set.univ ×ˢ Set.Ico (0 : ℝ) 1)ᶜ = 0 →
        Tendsto (fun n ↦ ∫ p, fSeq n (p.1, suspClamp p.2) ∂ν) atTop
          (𝓝 (ν.real (C ×ˢ ({0} : Set ℝ)))) := by
      intro ν _ hνsupp
      have htarget : ν.real (C ×ˢ ({0} : Set ℝ)) =
          ∫ p, (C ×ˢ ({0} : Set ℝ)).indicator (fun _ ↦ (1 : ℝ)) p ∂ν := by
        rw [integral_indicator_const _ (hC.isClosed.measurableSet.prod (measurableSet_singleton 0)),
          smul_eq_mul, mul_one]
      rw [htarget]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 : ℝ))
        (fun n ↦ ((fSeq n).continuous.comp
          (continuous_fst.prodMk (continuous_suspClamp.comp continuous_snd))).aestronglyMeasurable)
        (integrable_const 2) (fun n ↦ Eventually.of_forall fun p ↦ ?_) ?_
      · simp only [fSeq, ContinuousMap.coe_mk]
        have hu := (suspClamp p.2).2
        have hnn1 : 0 ≤ max (0 : ℝ) (1 - ((n + 2 : ℕ) : ℝ) * (suspClamp p.2).1) := le_max_left _ _
        have hle1 : max (0 : ℝ) (1 - ((n + 2 : ℕ) : ℝ) * (suspClamp p.2).1) ≤ 1 :=
          max_le (by norm_num) (by nlinarith [hu.1])
        have hnn2 : 0 ≤ max (0 : ℝ) (1 - ((n + 2 : ℕ) : ℝ) * (1 - (suspClamp p.2).1)) :=
          le_max_left _ _
        have hle2 : max (0 : ℝ) (1 - ((n + 2 : ℕ) : ℝ) * (1 - (suspClamp p.2).1)) ≤ 1 :=
          max_le (by norm_num) (by nlinarith [hu.2])
        have hi1 : C.indicator (fun _ ↦ (1 : ℝ)) p.1 ∈ Set.Icc (0 : ℝ) 1 := by
          by_cases h : p.1 ∈ C <;> simp [h]
        have hi2 : (σ ⁻¹' C).indicator (fun _ ↦ (1 : ℝ)) p.1 ∈ Set.Icc (0 : ℝ) 1 := by
          by_cases h : σ p.1 ∈ C <;> simp [h]
        rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (mul_nonneg hi1.1 hnn1)
          (mul_nonneg hi2.1 hnn2))]
        nlinarith [hi1.1, hi1.2, hi2.1, hi2.2, hnn1, hle1, hnn2, hle2]
      · refine (ae_iff.mpr hνsupp).mono fun p hp ↦ ?_
        have hp' : 0 ≤ p.2 ∧ p.2 < 1 := by simpa using hp
        have hcl : (suspClamp p.2).1 = p.2 := suspClamp_val_of_mem ⟨hp'.1, hp'.2.le⟩
        have h2zero : ∀ᶠ n : ℕ in atTop,
            max (0 : ℝ) (1 - ((n + 2 : ℕ) : ℝ) * (1 - p.2)) = 0 := by
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - p.2))
          refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ max_eq_left ?_⟩
          have h1p : 0 < 1 - p.2 := sub_pos.mpr hp'.2
          have hlt : 1 / (1 - p.2) < ((n + 2 : ℕ) : ℝ) := by
            have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
            push_cast; linarith
          have := (div_lt_iff₀ h1p).mp hlt
          linarith
        rcases eq_or_lt_of_le hp'.1 with h0 | hpos_p
        · have hev : ∀ᶠ n : ℕ in atTop,
              fSeq n (p.1, suspClamp p.2) =
                (C ×ˢ ({0} : Set ℝ)).indicator (fun _ ↦ (1 : ℝ)) p := by
            refine h2zero.mono fun n hn ↦ ?_
            simp only [fSeq, ContinuousMap.coe_mk]
            rw [hcl, hn, mul_zero, add_zero, ← h0, mul_zero, sub_zero,
              show max (0 : ℝ) 1 = 1 by norm_num, mul_one]
            by_cases hp1 : p.1 ∈ C <;> simp [hp1, ← h0]
          exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
        · have h1zero : ∀ᶠ n : ℕ in atTop,
              max (0 : ℝ) (1 - ((n + 2 : ℕ) : ℝ) * p.2) = 0 := by
            obtain ⟨N, hN⟩ := exists_nat_gt (1 / p.2)
            refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ max_eq_left ?_⟩
            have hlt : 1 / p.2 < ((n + 2 : ℕ) : ℝ) := by
              have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
              push_cast; linarith
            have := (div_lt_iff₀ hpos_p).mp hlt
            linarith
          have hev : ∀ᶠ n : ℕ in atTop,
              fSeq n (p.1, suspClamp p.2) =
                (C ×ˢ ({0} : Set ℝ)).indicator (fun _ ↦ (1 : ℝ)) p := by
            refine (h1zero.and h2zero).mono fun n ⟨hn1, hn2⟩ ↦ ?_
            simp only [fSeq, ContinuousMap.coe_mk]
            rw [hcl, hn1, hn2, mul_zero, mul_zero, add_zero]
            have hnot : p ∉ C ×ˢ ({0} : Set ℝ) := fun h ↦ hpos_p.ne' h.2
            simp [hnot]
          exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    have hreal : ν₁.real (C ×ˢ ({0} : Set ℝ)) = ν₂.real (C ×ˢ ({0} : Set ℝ)) := by
      have ht1 := hlim ν₁ hν₁_supp
      have ht2 := hlim ν₂ hν₂_supp
      simp_rw [fun n ↦ hint_ν (fSeq n) (hfSeq_mem n)] at ht1
      exact tendsto_nhds_unique ht1 ht2
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν₁ _) (measure_ne_top ν₂ _)).mp hreal
  -- Step 2: Agreement on `C ×ˢ Ioo a b` for clopen `C` and `0 ≤ a < b ≤ 1`.
  have hIoo : ∀ (C : Set (TwoSidedMarkovSpace T)), IsClopen C →
      ∀ (a b : ℝ), 0 ≤ a → a < b → b ≤ 1 →
        ν₁ (C ×ˢ Set.Ioo a b) = ν₂ (C ×ˢ Set.Ioo a b) := by
    intro C hC a b ha hab hb
    let gSeq : ℕ → C(TwoSidedMarkovSpace T × SuspUnitIcc, ℝ) := fun n ↦
      ⟨fun z ↦ C.indicator (fun _ ↦ (1 : ℝ)) z.1 *
        min 1 (((n + 1 : ℕ) : ℝ) * max 0 (min (z.2.1 - a) (b - z.2.1))), by
        have h1 : Continuous (fun z : TwoSidedMarkovSpace T × SuspUnitIcc ↦
            C.indicator (fun _ ↦ (1 : ℝ)) z.1) :=
          (continuous_indicator_one_of_isClopen hC).comp continuous_fst
        have h2 : Continuous (fun z : TwoSidedMarkovSpace T × SuspUnitIcc ↦
            min (1 : ℝ) (((n + 1 : ℕ) : ℝ) * max 0 (min (z.2.1 - a) (b - z.2.1)))) :=
          continuous_const.min (continuous_const.mul (continuous_const.max
            (((continuous_subtype_val.comp continuous_snd).sub continuous_const).min
              (continuous_const.sub (continuous_subtype_val.comp continuous_snd)))))
        exact h1.mul h2⟩
    have hgSeq_mem : ∀ n, gSeq n ∈ suspSubmodule T := fun n w ↦ by
      simp only [gSeq, ContinuousMap.coe_mk]
      have h1 : min ((1 : ℝ) - a) (b - 1) ≤ 0 := (min_le_right _ _).trans (by linarith)
      have h0 : min ((0 : ℝ) - a) (b - 0) ≤ 0 := (min_le_left _ _).trans (by linarith)
      rw [max_eq_left h1, max_eq_left h0, mul_zero, min_eq_right (by norm_num), mul_zero, mul_zero]
    have hlim : ∀ (ν : Measure (TwoSidedMarkovSpace T × ℝ)), [IsProbabilityMeasure ν] →
        ν (Set.univ ×ˢ Set.Ico (0 : ℝ) 1)ᶜ = 0 →
        Tendsto (fun n ↦ ∫ p, gSeq n (p.1, suspClamp p.2) ∂ν) atTop
          (𝓝 (ν.real (C ×ˢ Set.Ioo a b))) := by
      intro ν _ hνsupp
      have htarget : ν.real (C ×ˢ Set.Ioo a b) =
          ∫ p, (C ×ˢ Set.Ioo a b).indicator (fun _ ↦ (1 : ℝ)) p ∂ν := by
        rw [integral_indicator_const _ (hC.isClosed.measurableSet.prod measurableSet_Ioo),
          smul_eq_mul, mul_one]
      rw [htarget]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ ((gSeq n).continuous.comp
          (continuous_fst.prodMk (continuous_suspClamp.comp continuous_snd))).aestronglyMeasurable)
        (integrable_const 1) (fun n ↦ Eventually.of_forall fun p ↦ ?_) ?_
      · simp only [gSeq, ContinuousMap.coe_mk]
        have hnn : 0 ≤ min (1 : ℝ) (((n + 1 : ℕ) : ℝ) *
            max 0 (min ((suspClamp p.2).1 - a) (b - (suspClamp p.2).1))) :=
          le_min (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _))
        have hle : min (1 : ℝ) (((n + 1 : ℕ) : ℝ) *
            max 0 (min ((suspClamp p.2).1 - a) (b - (suspClamp p.2).1))) ≤ 1 := min_le_left _ _
        have hi : C.indicator (fun _ ↦ (1 : ℝ)) p.1 ∈ Set.Icc (0 : ℝ) 1 := by
          by_cases h : p.1 ∈ C <;> simp [h]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hi.1 hnn)]
        nlinarith [hi.1, hi.2, hnn, hle]
      · refine (ae_iff.mpr hνsupp).mono fun p hp ↦ ?_
        have hp' : 0 ≤ p.2 ∧ p.2 < 1 := by simpa using hp
        have hcl : (suspClamp p.2).1 = p.2 := suspClamp_val_of_mem ⟨hp'.1, hp'.2.le⟩
        by_cases hpab : p.2 ∈ Set.Ioo a b
        · have hd_pos : 0 < min (p.2 - a) (b - p.2) :=
            lt_min (sub_pos.mpr hpab.1) (sub_pos.mpr hpab.2)
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / min (p.2 - a) (b - p.2))
          have hev : ∀ᶠ n : ℕ in atTop,
              gSeq n (p.1, suspClamp p.2) =
                (C ×ˢ Set.Ioo a b).indicator (fun _ ↦ (1 : ℝ)) p := by
            refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
            simp only [gSeq, ContinuousMap.coe_mk]
            rw [hcl, max_eq_right hd_pos.le]
            have hge1 : 1 ≤ ((n + 1 : ℕ) : ℝ) * min (p.2 - a) (b - p.2) := by
              have hlt : 1 / min (p.2 - a) (b - p.2) < ((n + 1 : ℕ) : ℝ) := by
                have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
                push_cast; linarith
              exact ((div_lt_iff₀ hd_pos).mp hlt).le
            rw [min_eq_left hge1, mul_one]
            by_cases hp1 : p.1 ∈ C <;> simp [hp1, hpab]
          exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
        · have hd_le : min (p.2 - a) (b - p.2) ≤ 0 := by
            simp only [Set.mem_Ioo, not_and_or, not_lt] at hpab
            rcases hpab with h | h
            · exact (min_le_left _ _).trans (by linarith)
            · exact (min_le_right _ _).trans (by linarith)
          have hev : ∀ n : ℕ, gSeq n (p.1, suspClamp p.2) =
              (C ×ˢ Set.Ioo a b).indicator (fun _ ↦ (1 : ℝ)) p := fun n ↦ by
            simp only [gSeq, ContinuousMap.coe_mk]
            rw [hcl, max_eq_left hd_le, mul_zero, min_eq_right (by norm_num), mul_zero]
            have hnot : p ∉ C ×ˢ Set.Ioo a b := fun h ↦ hpab h.2
            simp [hnot]
          exact tendsto_const_nhds.congr fun n ↦ (hev n).symm
    have hreal : ν₁.real (C ×ˢ Set.Ioo a b) = ν₂.real (C ×ˢ Set.Ioo a b) := by
      have ht1 := hlim ν₁ hν₁_supp
      have ht2 := hlim ν₂ hν₂_supp
      simp_rw [fun n ↦ hint_ν (gSeq n) (hgSeq_mem n)] at ht1
      exact tendsto_nhds_unique ht1 ht2
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν₁ _) (measure_ne_top ν₂ _)).mp hreal
  -- Step 3: Agreement on `C ×ˢ Ico a b` for all clopen `C` and all `a b : ℝ`.
  have hIco0 : ∀ (C : Set (TwoSidedMarkovSpace T)), IsClopen C →
      ∀ (b : ℝ), 0 ≤ b → b ≤ 1 → ν₁ (C ×ˢ Set.Ico 0 b) = ν₂ (C ×ˢ Set.Ico 0 b) := by
    intro C hC b hb0 hb1
    rcases eq_or_lt_of_le hb0 with rfl | hbpos
    · simp
    · have hunion : C ×ˢ Set.Ico 0 b = (C ×ˢ ({0} : Set ℝ)) ∪ (C ×ˢ Set.Ioo 0 b) := by
        ext ⟨w, s⟩
        simp only [Set.mem_prod, Set.mem_union, Set.mem_Ico, Set.mem_singleton_iff, Set.mem_Ioo]
        constructor
        · rintro ⟨hw, hs0, hsb⟩
          rcases eq_or_lt_of_le hs0 with rfl | hsp
          · exact Or.inl ⟨hw, rfl⟩
          · exact Or.inr ⟨hw, hsp, hsb⟩
        · rintro (⟨hw, rfl⟩ | ⟨hw, hsp, hsb⟩)
          · exact ⟨hw, le_rfl, hbpos⟩
          · exact ⟨hw, hsp.le, hsb⟩
      have hdisj : Disjoint (C ×ˢ ({0} : Set ℝ)) (C ×ˢ Set.Ioo 0 b) :=
        Set.disjoint_left.mpr fun p h1 h2 ↦ (h2.2.1.ne' h1.2)
      rw [hunion, measure_union hdisj (hC.isClosed.measurableSet.prod measurableSet_Ioo),
        measure_union hdisj (hC.isClosed.measurableSet.prod measurableSet_Ioo),
        hzero C hC, hIoo C hC 0 b le_rfl hbpos hb1]
  have hIco : ∀ (C : Set (TwoSidedMarkovSpace T)), IsClopen C → ∀ (a b : ℝ),
      ν₁ (C ×ˢ Set.Ico a b) = ν₂ (C ×ˢ Set.Ico a b) := by
    intro C hC a b
    have hinter : ∀ (ν : Measure (TwoSidedMarkovSpace T × ℝ)),
        ν (Set.univ ×ˢ Set.Ico (0 : ℝ) 1)ᶜ = 0 →
        ν (C ×ˢ Set.Ico a b) = ν (C ×ˢ Set.Ico (max a 0) (min b 1)) := fun ν hν ↦ by
      have hsub : C ×ˢ Set.Ico (max a 0) (min b 1) =
          (C ×ˢ Set.Ico a b) ∩ (Set.univ ×ˢ Set.Ico (0 : ℝ) 1) := by
        rw [Set.prod_inter_prod, Set.inter_univ, Set.Ico_inter_Ico]
      rw [hsub]
      refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
      calc ν (C ×ˢ Set.Ico a b)
          ≤ ν ((C ×ˢ Set.Ico a b) ∩ (Set.univ ×ˢ Set.Ico (0 : ℝ) 1) ∪
              (Set.univ ×ˢ Set.Ico (0 : ℝ) 1)ᶜ) :=
            measure_mono fun p hp ↦
              if h : p ∈ Set.univ ×ˢ Set.Ico (0 : ℝ) 1 then Or.inl ⟨hp, h⟩ else Or.inr h
        _ ≤ ν ((C ×ˢ Set.Ico a b) ∩ (Set.univ ×ˢ Set.Ico (0 : ℝ) 1)) +
              ν (Set.univ ×ˢ Set.Ico (0 : ℝ) 1)ᶜ := measure_union_le _ _
        _ = ν ((C ×ˢ Set.Ico a b) ∩ (Set.univ ×ˢ Set.Ico (0 : ℝ) 1)) := by rw [hν, add_zero]
    rw [hinter ν₁ hν₁_supp, hinter ν₂ hν₂_supp]
    set a' := max a 0
    set b' := min b 1
    by_cases hab : a' < b'
    · have ha'0 : 0 ≤ a' := le_max_right a 0
      have ha'1 : a' ≤ 1 := hab.le.trans (min_le_right b 1)
      have hb'0 : 0 ≤ b' := ha'0.trans hab.le
      have hb'1 : b' ≤ 1 := min_le_right b 1
      have hdiff : C ×ˢ Set.Ico a' b' = (C ×ˢ Set.Ico 0 b') \ (C ×ˢ Set.Ico 0 a') := by
        ext ⟨w, s⟩
        simp only [Set.mem_prod, Set.mem_sdiff, Set.mem_Ico]
        constructor
        · rintro ⟨hw, hsa, hsb⟩
          exact ⟨⟨hw, ha'0.trans hsa, hsb⟩, fun h ↦ not_lt.mpr hsa h.2.2⟩
        · rintro ⟨⟨hw, _, hsb⟩, hnot⟩
          exact ⟨hw, not_lt.mp fun hlt ↦ hnot ⟨hw, by linarith, hlt⟩, hsb⟩
      have hsub : C ×ˢ Set.Ico 0 a' ⊆ C ×ˢ Set.Ico 0 b' :=
        Set.prod_mono Subset.rfl (Set.Ico_subset_Ico_right hab.le)
      rw [hdiff, measure_sdiff hsub
        (hC.isClosed.measurableSet.prod measurableSet_Ico).nullMeasurableSet (measure_ne_top ν₁ _),
        measure_sdiff hsub
        (hC.isClosed.measurableSet.prod measurableSet_Ico).nullMeasurableSet (measure_ne_top ν₂ _),
        hIco0 C hC b' hb'0 hb'1, hIco0 C hC a' ha'0 ha'1]
    · rw [Set.Ico_eq_empty hab, Set.prod_empty, measure_empty, measure_empty]
  -- Step 4: Conclude `ν₁ = ν₂` via `ext_of_generate_finite`, then push back by `πInv`.
  have hνeq : ν₁ = ν₂ := by
    let 𝒞 : Set (Set (TwoSidedMarkovSpace T × ℝ)) :=
      Set.image2 (· ×ˢ ·) {C : Set (TwoSidedMarkovSpace T) | IsClopen C}
        {I : Set ℝ | ∃ a b : ℝ, I = Set.Ico a b}
    have hgen : (inferInstance : MeasurableSpace (TwoSidedMarkovSpace T × ℝ)) =
        MeasurableSpace.generateFrom 𝒞 :=
      (generateFrom_eq_prod measurableSet_generateFrom_clopen.symm
        measurableSet_generateFrom_Ico.symm
        ⟨fun _ ↦ Set.univ, fun _ ↦ isClopen_univ, Set.iUnion_const _⟩
        isCountablySpanning_Ico).symm
    have hpi : IsPiSystem 𝒞 :=
      isPiSystem_prod_of_isPiSystem (fun _ h₁ _ h₂ _ ↦ h₁.inter h₂) isPiSystem_Ico
    refine ext_of_generate_finite 𝒞 hgen hpi ?_ (by rw [measure_univ, measure_univ])
    rintro _ ⟨C, hC, _, ⟨a, b, rfl⟩, rfl⟩
    exact hIco C hC a b
  calc m₁ = Measure.map id m₁ := Measure.map_id.symm
    _ = Measure.map (πInv ∘ π) m₁ := by rw [hleft.comp_eq_id]
    _ = Measure.map πInv ν₁ := (Measure.map_map hπInv_meas hπ_meas).symm
    _ = Measure.map πInv ν₂ := by rw [hνeq]
    _ = Measure.map (πInv ∘ π) m₂ := Measure.map_map hπInv_meas hπ_meas
    _ = Measure.map id m₂ := by rw [hleft.comp_eq_id]
    _ = m₂ := Measure.map_id

/-- **Ambrose–Kakutani Disintegration**: any probability measure `m` on `TwoSidedMarkovSpace T × ℝ`
supported on `specialPhaseSpace roof` and invariant under `specialSemiflow (twoSidedMarkovShift T)
roof t` for all `t ≥ 0` equals `suspensionMeasure νHat roof` for a shift-invariant Borel
probability measure `νHat` on `TwoSidedMarkovSpace T`. -/
public theorem ambrose_kakutani_disintegration
    {roof : TwoSidedMarkovSpace T → ℝ} (hroof : Measurable roof)
    {τMin τMax : ℝ} (hτMin : 0 < τMin) (hbounds : ∀ w, τMin ≤ roof w ∧ roof w ≤ τMax)
    {m : Measure (TwoSidedMarkovSpace T × ℝ)} [IsProbabilityMeasure m]
    (hsupp : m (specialPhaseSpace roof)ᶜ = 0)
    (hinv : ∀ t : ℝ, 0 ≤ t →
      MeasurePreserving (specialSemiflow (twoSidedMarkovShift T) roof t) m m) :
    ∃ νHat : Measure (TwoSidedMarkovSpace T), IsProbabilityMeasure νHat ∧
      MeasurePreserving (twoSidedMarkovShift T) νHat νHat ∧
      suspensionMeasure νHat roof = m := by
  classical
  let σ := twoSidedMarkovShift T
  have hlo : ∀ w, τMin ≤ roof w := fun w ↦ (hbounds w).1
  have hpos : ∀ w, 0 < roof w := fun w ↦ hτMin.trans_le (hlo w)
  have hroof_nn : ∀ w, 0 ≤ roof w := fun w ↦ (hpos w).le
  let ε : ℝ := τMin / 2
  have hε_eq : 2 * ε = τMin := by dsimp only [ε]; ring
  have hε_pos : 0 < ε := half_pos hτMin
  have hε_ne : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε_pos).ne'
  have hε_top : ENNReal.ofReal ε ≠ ⊤ := ENNReal.ofReal_ne_top
  -- Vertical strip translation invariance of `m`.
  have htrans : ∀ (A : Set (TwoSidedMarkovSpace T)), MeasurableSet A →
      ∀ (t r : ℝ), 0 ≤ t → 0 ≤ r → (∀ w ∈ A, t + r ≤ roof w) →
        m (A ×ˢ Set.Ico t (t + r)) = m (A ×ˢ Set.Ico 0 r) := by
    intro A hA t r ht hr htr
    have hpre : specialPhaseSpace roof ∩
        specialSemiflow σ roof t ⁻¹' (A ×ˢ Set.Ico t (t + r)) = A ×ˢ Set.Ico 0 r := by
      ext ⟨w, s⟩
      simp only [Set.mem_inter_iff, mem_specialPhaseSpace_iff, Set.mem_preimage, Set.mem_prod,
        Set.mem_Ico]
      constructor
      · rintro ⟨⟨hs0, hsr⟩, hmemA, hst_lo, hst_hi⟩
        set k := lapCount σ roof w (s + t)
        have hbk_le : birkhoffSum σ roof k w ≤ s := by
          have : t ≤ s + t - birkhoffSum σ roof k w := hst_lo
          linarith
        have hk0 : k = 0 := by
          by_contra hne
          have h1k : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hne
          have hmono := monotone_birkhoffSum_of_nonneg σ hroof_nn w h1k
          dsimp only at hmono
          rw [birkhoffSum_one_apply] at hmono
          linarith
        have hsf : specialSemiflow σ roof t (w, s) = (w, s + t) := by
          rw [specialSemiflow_def, show lapCount σ roof w (s + t) = 0 from hk0,
            birkhoffSum_zero_apply, sub_zero, Function.iterate_zero, id_eq]
        rw [hsf] at hmemA hst_lo hst_hi
        exact ⟨hmemA, hs0, by linarith⟩
      · rintro ⟨hwA, hs0, hsr⟩
        have hst_lt : s + t < roof w := by linarith [htr w hwA]
        have hlap : lapCount σ roof w (s + t) = 0 := lapCount_eq_zero_of_lt σ hst_lt
        have hsf : specialSemiflow σ roof t (w, s) = (w, s + t) := by
          rw [specialSemiflow_def, hlap, birkhoffSum_zero_apply, sub_zero, Function.iterate_zero,
            id_eq]
        refine ⟨⟨hs0, by linarith⟩, ?_⟩
        rw [hsf]
        exact ⟨hwA, by linarith, by linarith⟩
    have hmeas : MeasurableSet (A ×ˢ Set.Ico t (t + r)) := hA.prod measurableSet_Ico
    have h1 : m (A ×ˢ Set.Ico t (t + r)) =
        m (specialSemiflow σ roof t ⁻¹' (A ×ˢ Set.Ico t (t + r))) :=
      ((hinv t ht).measure_preimage hmeas.nullMeasurableSet).symm
    have h2 : m (specialSemiflow σ roof t ⁻¹' (A ×ˢ Set.Ico t (t + r))) =
        m (specialPhaseSpace roof ∩ specialSemiflow σ roof t ⁻¹' (A ×ˢ Set.Ico t (t + r))) := by
      refine le_antisymm ?_ (measure_mono Set.inter_subset_right)
      calc m (specialSemiflow σ roof t ⁻¹' (A ×ˢ Set.Ico t (t + r)))
          ≤ m (specialPhaseSpace roof ∩ specialSemiflow σ roof t ⁻¹' (A ×ˢ Set.Ico t (t + r)) ∪
              (specialPhaseSpace roof)ᶜ) :=
            measure_mono fun p hp ↦
              if h : p ∈ specialPhaseSpace roof then Or.inl ⟨h, hp⟩ else Or.inr h
        _ ≤ m (specialPhaseSpace roof ∩ specialSemiflow σ roof t ⁻¹' (A ×ˢ Set.Ico t (t + r))) +
              m (specialPhaseSpace roof)ᶜ := measure_union_le _ _
        _ = m (specialPhaseSpace roof ∩ specialSemiflow σ roof t ⁻¹' (A ×ˢ Set.Ico t (t + r))) := by
            rw [hsupp, add_zero]
    rw [h1, h2, hpre]
  -- Base measure `ν₀ A = ε⁻¹ * m (A ×ˢ Ico 0 ε)`.
  let ν₀ : Measure (TwoSidedMarkovSpace T) :=
    (ENNReal.ofReal ε)⁻¹ • Measure.map Prod.fst (m.restrict (Set.univ ×ˢ Set.Ico 0 ε))
  have hν₀_apply : ∀ (A : Set (TwoSidedMarkovSpace T)), MeasurableSet A →
      ν₀ A = (ENNReal.ofReal ε)⁻¹ * m (A ×ˢ Set.Ico 0 ε) := by
    intro A hA
    rw [_root_.smul_apply, smul_eq_mul, Measure.map_apply measurable_fst hA,
      Measure.restrict_apply (measurable_fst hA)]
    congr 2
    ext ⟨w, s⟩
    simp
  have hν₀_fin : IsFiniteMeasure ν₀ := ⟨by
    rw [hν₀_apply Set.univ MeasurableSet.univ]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hε_pos))
      (measure_lt_top m _)⟩
  -- Additive splitting of `A ×ˢ Ico 0 (k * δ)` into `k` translates.
  have hmul_nat : ∀ (A : Set (TwoSidedMarkovSpace T)), MeasurableSet A →
      ∀ (δ : ℝ), 0 ≤ δ → ∀ (k : ℕ), (∀ w ∈ A, (k : ℝ) * δ ≤ roof w) →
        m (A ×ˢ Set.Ico 0 ((k : ℝ) * δ)) = (k : ℝ≥0∞) * m (A ×ˢ Set.Ico 0 δ) := by
    intro A hA δ hδ k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hkle
      have hkle' : ∀ w ∈ A, (k : ℝ) * δ ≤ roof w := fun w hw ↦
        (mul_le_mul_of_nonneg_right (by norm_cast; omega) hδ).trans (hkle w hw)
      have hsplit : A ×ˢ Set.Ico 0 (((k + 1 : ℕ) : ℝ) * δ) =
          (A ×ˢ Set.Ico 0 ((k : ℝ) * δ)) ∪
            (A ×ˢ Set.Ico ((k : ℝ) * δ) ((k : ℝ) * δ + δ)) := by
        ext ⟨w, s⟩
        simp only [Set.mem_prod, Set.mem_union, Set.mem_Ico, Nat.cast_add, Nat.cast_one,
          add_mul, one_mul]
        constructor
        · rintro ⟨hw, hs0, hshi⟩
          by_cases h : s < (k : ℝ) * δ
          · exact Or.inl ⟨hw, hs0, h⟩
          · exact Or.inr ⟨hw, le_of_not_gt h, hshi⟩
        · rintro (⟨hw, hs0, hlt⟩ | ⟨hw, hge, hlt⟩)
          · exact ⟨hw, hs0, by linarith⟩
          · exact ⟨hw, le_trans (mul_nonneg (Nat.cast_nonneg k) hδ) hge, hlt⟩
      have hdisj : Disjoint (A ×ˢ Set.Ico 0 ((k : ℝ) * δ))
          (A ×ˢ Set.Ico ((k : ℝ) * δ) ((k : ℝ) * δ + δ)) :=
        Set.disjoint_left.mpr fun p h1 h2 ↦ not_le.mpr h1.2.2 h2.2.1
      rw [hsplit, measure_union hdisj (hA.prod measurableSet_Ico), ih hkle',
        htrans A hA ((k : ℝ) * δ) δ (mul_nonneg (Nat.cast_nonneg k) hδ) hδ
          (fun w hw ↦ by have := hkle w hw; push_cast at this; linarith)]
      push_cast
      ring
  -- Formula `m (A ×ˢ Ico 0 r) = ν₀ A * ofReal r` for `0 ≤ r ≤ ε`.
  have hsmall : ∀ (A : Set (TwoSidedMarkovSpace T)), MeasurableSet A →
      ∀ (r : ℝ), 0 ≤ r → r ≤ ε →
        m (A ×ˢ Set.Ico 0 r) = ν₀ A * ENNReal.ofReal r := by
    intro A hA r hr0 hrε
    have hreal : m.real (A ×ˢ Set.Ico 0 r) = (ν₀.real A) * r := by
      have hν_real : ν₀.real A = ε⁻¹ * m.real (A ×ˢ Set.Ico 0 ε) := by
        rw [Measure.real, hν₀_apply A hA, ENNReal.toReal_mul, ENNReal.toReal_inv,
          ENNReal.toReal_ofReal hε_pos.le, ← Measure.real]
      rw [hν_real]
      have hbound : ∀ n : ℕ, 1 ≤ n →
          |m.real (A ×ˢ Set.Ico 0 r) - (r / ε) * m.real (A ×ˢ Set.Ico 0 ε)| ≤
            m.real (A ×ˢ Set.Ico 0 ε) / (n : ℝ) := by
        intro n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        let δ : ℝ := ε / (n : ℝ)
        have hδ_pos : 0 < δ := div_pos hε_pos hn_pos
        have hδ_eq : m (A ×ˢ Set.Ico 0 ε) = (n : ℝ≥0∞) * m (A ×ˢ Set.Ico 0 δ) := by
          have h1 := hmul_nat A hA δ hδ_pos.le n (fun w _ ↦ by
            rw [mul_div_cancel₀ ε hn_pos.ne']; linarith [hlo w, hε_eq])
          rwa [mul_div_cancel₀ ε hn_pos.ne'] at h1
        have hδ_real : m.real (A ×ˢ Set.Ico 0 δ) = m.real (A ×ˢ Set.Ico 0 ε) / (n : ℝ) := by
          have := congrArg ENNReal.toReal hδ_eq
          rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at this
          exact eq_div_of_mul_eq hn_pos.ne' (by rw [mul_comm]; exact this.symm)
        let k : ℕ := ⌊r / δ⌋₊
        have hk_lo : (k : ℝ) * δ ≤ r :=
          (le_div_iff₀ hδ_pos).mp (Nat.floor_le (div_nonneg hr0 hδ_pos.le))
        have hk_hi : r < ((k + 1 : ℕ) : ℝ) * δ := by
          have := (div_lt_iff₀ hδ_pos).mp (Nat.lt_floor_add_one (r / δ))
          push_cast; linarith
        have hk1_le : ((k + 1 : ℕ) : ℝ) * δ ≤ 2 * ε := by
          push_cast
          have hδ_le : δ ≤ ε := div_le_self hε_pos.le (by exact_mod_cast hn)
          linarith
        have hlo_m : (k : ℝ) * m.real (A ×ˢ Set.Ico 0 δ) ≤ m.real (A ×ˢ Set.Ico 0 r) := by
          have hsub : A ×ˢ Set.Ico 0 ((k : ℝ) * δ) ⊆ A ×ˢ Set.Ico 0 r :=
            Set.prod_mono Subset.rfl (Set.Ico_subset_Ico_right hk_lo)
          have hle := ENNReal.toReal_mono (measure_ne_top m _) (measure_mono hsub)
          rw [hmul_nat A hA δ hδ_pos.le k (fun w _ ↦ by linarith [hlo w, hε_eq]),
            ENNReal.toReal_mul, ENNReal.toReal_natCast] at hle
          exact hle
        have hhi_m : m.real (A ×ˢ Set.Ico 0 r) ≤ ((k + 1 : ℕ) : ℝ) * m.real (A ×ˢ Set.Ico 0 δ) := by
          have hsub : A ×ˢ Set.Ico 0 r ⊆ A ×ˢ Set.Ico 0 (((k + 1 : ℕ) : ℝ) * δ) :=
            Set.prod_mono Subset.rfl (Set.Ico_subset_Ico_right hk_hi.le)
          have hle := ENNReal.toReal_mono (measure_ne_top m _) (measure_mono hsub)
          rw [hmul_nat A hA δ hδ_pos.le (k + 1) (fun w _ ↦ by linarith [hlo w, hε_eq]),
            ENNReal.toReal_mul, ENNReal.toReal_natCast] at hle
          exact hle
        have hk_div_lo : (k : ℝ) / (n : ℝ) ≤ r / ε := by
          rw [div_le_div_iff₀ hn_pos hε_pos]
          have : (k : ℝ) * ε = ((k : ℝ) * δ) * (n : ℝ) := by dsimp only [δ]; field_simp
          nlinarith
        have hk_div_hi : r / ε < ((k + 1 : ℕ) : ℝ) / (n : ℝ) := by
          rw [div_lt_div_iff₀ hε_pos hn_pos]
          have : ((k + 1 : ℕ) : ℝ) * ε = (((k + 1 : ℕ) : ℝ) * δ) * (n : ℝ) := by
            dsimp only [δ]; field_simp
          nlinarith
        rw [hδ_real] at hlo_m hhi_m
        have h1 : (k : ℝ) * (m.real (A ×ˢ Set.Ico 0 ε) / (n : ℝ)) =
            ((k : ℝ) / (n : ℝ)) * m.real (A ×ˢ Set.Ico 0 ε) := by ring
        have h2 : ((k + 1 : ℕ) : ℝ) * (m.real (A ×ˢ Set.Ico 0 ε) / (n : ℝ)) =
            (((k + 1 : ℕ) : ℝ) / (n : ℝ)) * m.real (A ×ˢ Set.Ico 0 ε) := by ring
        rw [h1] at hlo_m
        rw [h2] at hhi_m
        have hdiff_k : ((k + 1 : ℕ) : ℝ) / (n : ℝ) - (k : ℝ) / (n : ℝ) = 1 / (n : ℝ) := by
          push_cast; ring
        have hm_nn : 0 ≤ m.real (A ×ˢ Set.Ico 0 ε) := measureReal_nonneg
        have hdiv_eq : m.real (A ×ˢ Set.Ico 0 ε) / (n : ℝ) =
            (1 / (n : ℝ)) * m.real (A ×ˢ Set.Ico 0 ε) := by ring
        rw [abs_le, hdiv_eq]
        constructor <;> nlinarith
      have hzero : m.real (A ×ˢ Set.Ico 0 r) - (r / ε) * m.real (A ×ˢ Set.Ico 0 ε) = 0 := by
        by_contra hne
        have hpos_d : 0 < |m.real (A ×ˢ Set.Ico 0 r) - (r / ε) * m.real (A ×ˢ Set.Ico 0 ε)| :=
          abs_pos.mpr hne
        obtain ⟨n, hn⟩ := exists_nat_gt (m.real (A ×ˢ Set.Ico 0 ε) /
          |m.real (A ×ˢ Set.Ico 0 r) - (r / ε) * m.real (A ×ˢ Set.Ico 0 ε)|)
        have hn1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
        have hb := hbound (n + 1) hn1
        have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hn1
        have hlt : m.real (A ×ˢ Set.Ico 0 ε) / ((n + 1 : ℕ) : ℝ) <
            |m.real (A ×ˢ Set.Ico 0 r) - (r / ε) * m.real (A ×ˢ Set.Ico 0 ε)| := by
          rw [div_lt_iff₀ hn1_pos]
          have := (div_lt_iff₀ hpos_d).mp hn
          push_cast; nlinarith
        linarith
      linarith [show (r / ε) * m.real (A ×ˢ Set.Ico 0 ε) =
        ε⁻¹ * m.real (A ×ˢ Set.Ico 0 ε) * r by ring]
    rw [← ENNReal.ofReal_toReal (measure_ne_top m _), ← Measure.real, hreal,
      ENNReal.ofReal_mul measureReal_nonneg, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top ν₀ _)]
  -- General strip formula `m (A ×ˢ Ico a b) = ν₀ A * ofReal (b - a)`.
  have hstrip : ∀ (A : Set (TwoSidedMarkovSpace T)), MeasurableSet A →
      ∀ (a b : ℝ), 0 ≤ a → a ≤ b → (∀ w ∈ A, b ≤ roof w) →
        m (A ×ˢ Set.Ico a b) = ν₀ A * ENNReal.ofReal (b - a) := by
    intro A hA a b ha hab hb
    have htr : m (A ×ˢ Set.Ico a b) = m (A ×ˢ Set.Ico 0 (b - a)) := by
      have := htrans A hA a (b - a) ha (sub_nonneg.mpr hab)
        (fun w hw ↦ by linarith [hb w hw])
      rwa [add_sub_cancel] at this
    rw [htr]
    obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / ε)
    have hN1 : 1 ≤ N + 1 := Nat.succ_le_succ (Nat.zero_le N)
    have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hN1
    let δ : ℝ := (b - a) / ((N + 1 : ℕ) : ℝ)
    have hδ_nn : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hab) hN1_pos.le
    have hδ_le : δ ≤ ε := by
      rw [div_le_iff₀ hN1_pos]
      have := (div_lt_iff₀ hε_pos).mp hN
      push_cast; nlinarith
    have hmul := hmul_nat A hA δ hδ_nn (N + 1) (fun w hw ↦ by
      rw [mul_div_cancel₀ _ hN1_pos.ne']; linarith [hb w hw])
    rw [mul_div_cancel₀ _ hN1_pos.ne'] at hmul
    rw [hmul, hsmall A hA δ hδ_nn hδ_le, ← mul_assoc, mul_comm ((N + 1 : ℕ) : ℝ≥0∞) (ν₀ A),
      mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      mul_div_cancel₀ _ hN1_pos.ne']
  -- Identify `m = (ν₀.prod volume).restrict (specialPhaseSpace roof)`.
  let mProd : Measure (TwoSidedMarkovSpace T × ℝ) :=
    (ν₀.prod volume).restrict (specialPhaseSpace roof)
  have hmProd_fin : IsFiniteMeasure mProd := ⟨by
    rw [Measure.restrict_apply_univ, prod_volume_specialPhaseSpace ν₀ hroof]
    calc ∫⁻ w, ENNReal.ofReal (roof w) ∂ν₀
        ≤ ∫⁻ _w, ENNReal.ofReal τMax ∂ν₀ :=
          lintegral_mono fun w ↦ ENNReal.ofReal_le_ofReal (hbounds w).2
      _ = ENNReal.ofReal τMax * ν₀ Set.univ := by simp
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν₀ _)⟩
  have hm_eq_mProd : m = mProd := by
    let V : {q : ℚ // 0 < q} → Set (TwoSidedMarkovSpace T × ℝ) := fun q ↦
      {w : TwoSidedMarkovSpace T | (q.1 : ℝ) ≤ roof w} ×ˢ Set.Ico (0 : ℝ) (q.1 : ℝ)
    have hVm : ∀ q, MeasurableSet (V q) := fun q ↦
      (measurableSet_le measurable_const hroof).prod measurableSet_Ico
    have hVunion : ⋃ q : {q : ℚ // 0 < q}, V q = specialPhaseSpace roof := by
      ext ⟨w, s⟩
      simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_Ico,
        mem_specialPhaseSpace_iff, V]
      constructor
      · rintro ⟨q, hqr, hs0, hsq⟩
        exact ⟨hs0, hsq.trans_le hqr⟩
      · rintro ⟨hs0, hsr⟩
        obtain ⟨q, hsq, hqr⟩ := exists_rat_btwn hsr
        have hqpos : (0 : ℚ) < q := by exact_mod_cast hs0.trans_lt hsq
        exact ⟨⟨q, hqpos⟩, hqr.le, hs0, hsq⟩
    have hVeq : ∀ q : {q : ℚ // 0 < q}, m.restrict (V q) = mProd.restrict (V q) := by
      intro q
      let 𝒞 : Set (Set (TwoSidedMarkovSpace T × ℝ)) :=
        Set.image2 (· ×ˢ ·) {A : Set (TwoSidedMarkovSpace T) | MeasurableSet A}
          {I : Set ℝ | ∃ a b : ℝ, I = Set.Ico a b}
      have hgen : (inferInstance : MeasurableSpace (TwoSidedMarkovSpace T × ℝ)) =
          MeasurableSpace.generateFrom 𝒞 :=
        (generateFrom_eq_prod (MeasurableSpace.generateFrom_measurableSet)
          measurableSet_generateFrom_Ico.symm
          ⟨fun _ ↦ Set.univ, fun _ ↦ MeasurableSet.univ, Set.iUnion_const _⟩
          isCountablySpanning_Ico).symm
      have hpi : IsPiSystem 𝒞 :=
        isPiSystem_prod_of_isPiSystem
          (fun _ h₁ _ h₂ _ ↦ Set.mem_ofPred_eq.mpr
            (MeasurableSet.inter (Set.mem_ofPred_eq.mp h₁) (Set.mem_ofPred_eq.mp h₂)))
          isPiSystem_Ico
      have hagree : ∀ (A : Set (TwoSidedMarkovSpace T)), MeasurableSet A → ∀ (a b : ℝ),
          m.restrict (V q) (A ×ˢ Set.Ico a b) = mProd.restrict (V q) (A ×ˢ Set.Ico a b) := by
        intro A hA a b
        have hmeas := hA.prod (measurableSet_Ico (a := a) (b := b))
        rw [Measure.restrict_apply hmeas, Measure.restrict_apply hmeas]
        have hinter : (A ×ˢ Set.Ico a b) ∩ V q =
            (A ∩ {w | (q.1 : ℝ) ≤ roof w}) ×ˢ Set.Ico (max a 0) (min b (q.1 : ℝ)) := by
          dsimp only [V]
          rw [Set.prod_inter_prod, Set.Ico_inter_Ico]
        rw [hinter]
        set A' := A ∩ {w : TwoSidedMarkovSpace T | (q.1 : ℝ) ≤ roof w}
        have hA' : MeasurableSet A' := hA.inter (measurableSet_le measurable_const hroof)
        set a' := max a 0
        set b' := min b (q.1 : ℝ)
        by_cases hab : a' ≤ b'
        · have ha'0 : 0 ≤ a' := le_max_right a 0
          have hb'r : ∀ w ∈ A', b' ≤ roof w := fun w hw ↦ (min_le_right b _).trans hw.2
          have hsub_sp : A' ×ˢ Set.Ico a' b' ⊆ specialPhaseSpace roof := fun ⟨w, s⟩ ⟨hw, hs⟩ ↦
            ⟨ha'0.trans hs.1, hs.2.trans_le (hb'r w hw)⟩
          rw [hstrip A' hA' a' b' ha'0 hab hb'r,
            Measure.restrict_apply (hA'.prod measurableSet_Ico),
            Set.inter_eq_left.mpr hsub_sp, Measure.prod_prod, Real.volume_Ico]
        · rw [Set.Ico_eq_empty (not_lt.mpr (le_of_not_ge hab)), Set.prod_empty,
            measure_empty, measure_empty]
      refine ext_of_generate_finite 𝒞 hgen hpi ?_ ?_
      · rintro _ ⟨A, hA, _, ⟨a, b, rfl⟩, rfl⟩
        exact hagree A hA a b
      · have h1 := hagree Set.univ MeasurableSet.univ 0 (q.1 : ℝ)
        have hVsub : V q ⊆ Set.univ ×ˢ Set.Ico (0 : ℝ) (q.1 : ℝ) :=
          Set.prod_mono (Set.subset_univ _) Subset.rfl
        rw [Measure.restrict_apply (MeasurableSet.univ.prod measurableSet_Ico),
          Measure.restrict_apply (MeasurableSet.univ.prod measurableSet_Ico),
          Set.inter_eq_right.mpr hVsub] at h1
        rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ]
        exact h1
    let e := (exists_surjective_nat {q : ℚ // 0 < q}).choose
    have he : Function.Surjective e := (exists_surjective_nat {q : ℚ // 0 < q}).choose_spec
    have hUeq : ⋃ n : ℕ, V (e n) = specialPhaseSpace roof := by
      rw [← hVunion]
      ext p; simp only [Set.mem_iUnion]
      exact ⟨fun ⟨n, hn⟩ ↦ ⟨e n, hn⟩, fun ⟨q, hq⟩ ↦ let ⟨n, hn⟩ := he q; ⟨n, hn ▸ hq⟩⟩
    have hres := measure_restrict_iUnion_eq (fun n ↦ hVm (e n)) (fun n ↦ hVeq (e n))
    rw [hUeq] at hres
    have hm_res : m.restrict (specialPhaseSpace roof) = m :=
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsupp)
    have hmProd_res : mProd.restrict (specialPhaseSpace roof) = mProd :=
      Measure.restrict_restrict_of_subset Subset.rfl
    rwa [hm_res, hmProd_res] at hres
  -- Show `ν₀` is `σ`-invariant via `Φ_ε`.
  have hσ_mp : MeasurePreserving σ ν₀ ν₀ := by
    refine ⟨σ.continuous.measurable, Measure.ext fun A hA ↦ ?_⟩
    rw [Measure.map_apply σ.continuous.measurable hA]
    let E : Set (TwoSidedMarkovSpace T × ℝ) :=
      {p : TwoSidedMarkovSpace T × ℝ | σ p.1 ∈ A ∧ p.2 ∈ Set.Ico (roof p.1 - ε) (roof p.1)}
    have hpre : specialPhaseSpace roof ∩ specialSemiflow σ roof ε ⁻¹' (A ×ˢ Set.Ico 0 ε) = E := by
      ext ⟨w, s⟩
      simp only [Set.mem_inter_iff, mem_specialPhaseSpace_iff, Set.mem_preimage, Set.mem_prod,
        Set.mem_Ico, Set.mem_ofPred_eq, E]
      constructor
      · rintro ⟨⟨hs0, hsr⟩, hmemA, hsε0, hsε1⟩
        by_cases hlt : s + ε < roof w
        · have hlap := lapCount_eq_zero_of_lt σ hlt
          have hsf : specialSemiflow σ roof ε (w, s) = (w, s + ε) := by
            rw [specialSemiflow_def, hlap, birkhoffSum_zero_apply, sub_zero, Function.iterate_zero,
              id_eq]
          rw [hsf] at hsε1
          linarith
        · have hge : roof w ≤ s + ε := le_of_not_gt hlt
          have hlap : lapCount σ roof w (s + ε) = 1 := by
            rw [lapCount_eq_one_iff_of_nonneg σ hτMin hlo w (by linarith)]
            exact ⟨hge, by linarith [hlo (σ w), hε_eq]⟩
          have hsf : specialSemiflow σ roof ε (w, s) = (σ w, s + ε - roof w) := by
            rw [specialSemiflow_def, hlap, birkhoffSum_one_apply, Function.iterate_one]
          rw [hsf] at hmemA
          exact ⟨hmemA, by linarith, hsr⟩
      · rintro ⟨hσA, hs_lo, hs_hi⟩
        have hs0 : 0 ≤ s := by linarith [hlo w, hε_eq]
        have hlap : lapCount σ roof w (s + ε) = 1 := by
          rw [lapCount_eq_one_iff_of_nonneg σ hτMin hlo w (by linarith)]
          exact ⟨by linarith, by linarith [hlo (σ w), hε_eq]⟩
        have hsf : specialSemiflow σ roof ε (w, s) = (σ w, s + ε - roof w) := by
          rw [specialSemiflow_def, hlap, birkhoffSum_one_apply, Function.iterate_one]
        refine ⟨⟨hs0, hs_hi⟩, ?_⟩
        rw [hsf]
        exact ⟨hσA, by linarith, by linarith⟩
    have hE_sub : E ⊆ specialPhaseSpace roof := fun ⟨w, s⟩ ⟨_, hlo_s, hhi_s⟩ ↦
      ⟨by linarith [hlo w, hε_eq], hhi_s⟩
    have hE_meas : MeasurableSet E :=
      (σ.continuous.measurable.comp measurable_fst hA).inter
        ((measurableSet_le ((hroof.comp measurable_fst).sub measurable_const) measurable_snd).inter
          (measurableSet_lt measurable_snd (hroof.comp measurable_fst)))
    have hmE : m E = ν₀ (σ ⁻¹' A) * ENNReal.ofReal ε := by
      rw [hm_eq_mProd, Measure.restrict_apply hE_meas, Set.inter_eq_left.mpr hE_sub,
        Measure.prod_apply hE_meas]
      have hsec : ∀ w, volume (Prod.mk w ⁻¹' E) =
          (σ ⁻¹' A).indicator (fun _ ↦ ENNReal.ofReal ε) w := fun w ↦ by
        by_cases hw : σ w ∈ A
        · have hset : Prod.mk w ⁻¹' E = Set.Ico (roof w - ε) (roof w) := by
            ext s; simp [E, hw]
          rw [hset, Real.volume_Ico, sub_sub_cancel,
            Set.indicator_of_mem (show w ∈ σ ⁻¹' A from hw)]
        · have hset : Prod.mk w ⁻¹' E = ∅ := by ext s; simp [E, hw]
          rw [hset, measure_empty, Set.indicator_of_notMem (show w ∉ σ ⁻¹' A from hw)]
      simp_rw [hsec]
      rw [lintegral_indicator (σ.continuous.measurable hA), setLIntegral_const, mul_comm]
    have hmA : m (A ×ˢ Set.Ico 0 ε) = m E := by
      have h1 : m (A ×ˢ Set.Ico 0 ε) = m (specialSemiflow σ roof ε ⁻¹' (A ×ˢ Set.Ico 0 ε)) :=
        ((hinv ε hε_pos.le).measure_preimage (hA.prod measurableSet_Ico).nullMeasurableSet).symm
      have h2 : m (specialSemiflow σ roof ε ⁻¹' (A ×ˢ Set.Ico 0 ε)) =
          m (specialPhaseSpace roof ∩ specialSemiflow σ roof ε ⁻¹' (A ×ˢ Set.Ico 0 ε)) := by
        refine le_antisymm ?_ (measure_mono Set.inter_subset_right)
        calc m (specialSemiflow σ roof ε ⁻¹' (A ×ˢ Set.Ico 0 ε))
            ≤ m (specialPhaseSpace roof ∩ specialSemiflow σ roof ε ⁻¹' (A ×ˢ Set.Ico 0 ε) ∪
                (specialPhaseSpace roof)ᶜ) :=
              measure_mono fun p hp ↦
                if h : p ∈ specialPhaseSpace roof then Or.inl ⟨h, hp⟩ else Or.inr h
          _ ≤ m (specialPhaseSpace roof ∩ specialSemiflow σ roof ε ⁻¹' (A ×ˢ Set.Ico 0 ε)) +
                m (specialPhaseSpace roof)ᶜ := measure_union_le _ _
          _ = m (specialPhaseSpace roof ∩ specialSemiflow σ roof ε ⁻¹' (A ×ˢ Set.Ico 0 ε)) := by
              rw [hsupp, add_zero]
      rw [h1, h2, hpre]
    have hmul_eq : ν₀ (σ ⁻¹' A) * ENNReal.ofReal ε = ν₀ A * ENNReal.ofReal ε := by
      rw [← hmE, ← hmA, hsmall A hA ε hε_pos.le le_rfl]
    exact (ENNReal.mul_left_inj hε_ne hε_top).mp hmul_eq
  -- Normalize `ν₀` to a probability measure `νHat`.
  have hmass_eq : ∫⁻ w, ENNReal.ofReal (roof w) ∂ν₀ = 1 := by
    rw [← prod_volume_specialPhaseSpace ν₀ hroof, ← Measure.restrict_apply_univ]
    change mProd Set.univ = 1
    rw [← hm_eq_mProd, measure_univ]
  have hν₀_pos : 0 < ν₀ Set.univ := by
    by_contra h0
    have hzero : ν₀ Set.univ = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    have h1 : ∫⁻ w, ENNReal.ofReal (roof w) ∂ν₀ ≤ ENNReal.ofReal τMax * ν₀ Set.univ := by
      calc ∫⁻ w, ENNReal.ofReal (roof w) ∂ν₀
          ≤ ∫⁻ _w, ENNReal.ofReal τMax ∂ν₀ :=
            lintegral_mono fun w ↦ ENNReal.ofReal_le_ofReal (hbounds w).2
        _ = ENNReal.ofReal τMax * ν₀ Set.univ := by simp
    rw [hmass_eq, hzero, mul_zero] at h1
    exact absurd (le_antisymm h1 (by simp)) one_ne_zero
  have hν₀_ne0 : ν₀ Set.univ ≠ 0 := hν₀_pos.ne'
  have hν₀_top : ν₀ Set.univ ≠ ⊤ := measure_ne_top ν₀ Set.univ
  let c : ℝ≥0∞ := (ν₀ Set.univ)⁻¹
  have hc_ne0 : c ≠ 0 := ENNReal.inv_ne_zero.mpr hν₀_top
  have hc_top : c ≠ ⊤ := ENNReal.inv_ne_top.mpr hν₀_ne0
  let νHat : Measure (TwoSidedMarkovSpace T) := c • ν₀
  have hprob : IsProbabilityMeasure νHat := ⟨by
    rw [_root_.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hν₀_ne0 hν₀_top]⟩
  have hσ_hat : MeasurePreserving σ νHat νHat := hσ_mp.smul_measure c
  have hroof_int : Integrable roof νHat :=
    Integrable.of_bound hroof.aestronglyMeasurable τMax (Eventually.of_forall fun w ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hroof_nn w)]; exact (hbounds w).2)
  have hint_eq : ENNReal.ofReal (∫ w, roof w ∂νHat) = c := by
    rw [ofReal_integral_eq_lintegral_ofReal hroof_int (Eventually.of_forall hroof_nn),
      lintegral_smul_measure, smul_eq_mul, hmass_eq, mul_one]
  have hint_pos : 0 < ∫ w, roof w ∂νHat := by
    have h1 : τMin ≤ ∫ w, roof w ∂νHat := by
      calc τMin = ∫ _w, τMin ∂νHat := by simp [probReal_univ]
        _ ≤ ∫ w, roof w ∂νHat := integral_mono (integrable_const _) hroof_int hlo
    exact hτMin.trans_le h1
  refine ⟨νHat, hprob, hσ_hat, ?_⟩
  rw [suspensionMeasure_of_integrable_pos νHat hroof_int hint_pos,
    ENNReal.ofReal_inv_of_pos hint_pos, hint_eq, Measure.prod_smul_left, Measure.restrict_smul,
    smul_smul, ENNReal.inv_mul_cancel hc_ne0 hc_top, one_smul]
  exact hm_eq_mProd.symm

end MeasureDisintegration

end PaperLib.Dynamics
