/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Tactic.Positivity
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Modulus of Continuity, Dini's Theorem, and Quantitative Arzelà–Ascoli

This module develops quantitative equicontinuity, moduli of continuity, Dini's monotone
uniform convergence theorem, and explicit metric-entropy (`ε`-net) bounds for Arzelà–Ascoli
families of continuous functions on compact metric spaces, proved under standard Lean axioms.

## Main definitions

* `PaperLib.Analysis.FunctionSpace.modulusOfContinuityOn`: the uniform modulus of continuity of
  a map `f : X → Y` restricted to a subset `S : Set X` at scale `δ : ℝ`.
* `PaperLib.Analysis.FunctionSpace.modulusOfContinuity`: the global uniform modulus of continuity
  `modulusOfContinuityOn f Set.univ δ`.
* `PaperLib.Analysis.FunctionSpace.IsMetricLengthConvex`: metric length-convexity (intermediate
  point property for triangle-inequality splitting), satisfied by every convex subset of a
  real normed space.
* `PaperLib.Analysis.FunctionSpace.familyModulusOfContinuity`: the uniform modulus of continuity
  of an indexed family `F : ι → X → Y`.

## Main results

* **Modulus API and subadditivity**: monotonicity, Lipschitz and Hölder upper bounds,
  composition bound, and subadditivity on metric length-convex and convex normed domains
  (`modulusOfContinuityOn_add_le_of_lengthConvex`, `modulusOfContinuityOn_add_le_of_convex`,
  `modulusOfContinuityOn_nat_mul_le_of_convex`,
  `modulusOfContinuityOn_mul_le_one_add_of_convex`), together with the exact unit-interval
  formula `modulusOfContinuity_unitInterval_coe`.
* **Uniform continuity and equicontinuity characterizations**:
  `uniformContinuousOn_iff_tendsto_modulusOfContinuityOn`,
  `uniformContinuous_iff_tendsto_modulusOfContinuity`,
  `tendsto_modulusOfContinuity_of_compactSpace`,
  `uniformEquicontinuous_iff_tendsto_familyModulusOfContinuity`, and
  `equicontinuous_iff_uniformEquicontinuous_of_compactSpace`.
* **Dini's theorem**: `dini_tendstoUniformly_of_monotone`, `dini_tendstoUniformly_of_antitone`,
  `dini_tendsto_continuousMap_of_monotone`, `dini_tendsto_continuousMap_of_antitone`, and the
  sharpness counterexample `dini_counterexample_pow_unitInterval`.
* **Quantitative Arzelà–Ascoli metric-entropy bounds**:
  `arzelaAscoli_exists_finite_net_card_le`, `arzelaAscoli_coveringNumber_le`,
  `arzelaAscoli_totallyBounded`, and `arzelaAscoli_isCompact_closure`.

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Springer, New York, 2010, doi:10.1007/978-0-387-70914-7.
* R. M. Dudley, *Real Analysis and Probability*, Cambridge University Press, 2002,
  doi:10.1017/CBO9780511755347.
* J. Boman and H. S. Shapiro, *Comparison theorems for a generalized modulus of continuity*,
  Arkiv för Matematik **9** (1971), 91–116, doi:10.1007/BF02383639.
* J. W. Green and F. A. Valentine, *On the Arzelà–Ascoli theorem*, Mathematics Magazine **34**
  (1961), 199–202, doi:10.1080/0025570X.1961.11975217.
* P. Górka and H. Rafeiro, *From Arzelà–Ascoli to Riesz–Kolmogorov*, Nonlinear Analysis **144**
  (2016), 23–31, doi:10.1016/j.na.2016.06.004.

## Tags

modulus of continuity, Dini theorem, equicontinuity, Arzelà–Ascoli, covering number
-/

open Filter Set Metric
open scoped Topology NNReal ENNReal

namespace PaperLib.Analysis.FunctionSpace

public section

/-! ### Section 1: Uniform Modulus of Continuity on General Metric Spaces -/

/-- The uniform modulus of continuity of `f : X → Y` on a subset `S : Set X` at scale `δ : ℝ`,
defined as the supremum of `dist (f x) (f y)` over pairs `(x, y) ∈ S × S` with
`dist x y ≤ max 0 δ`. -/
noncomputable def modulusOfContinuityOn {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) (S : Set X) (δ : ℝ) : ℝ :=
  sSup ((fun p : X × X ↦ dist (f p.1) (f p.2)) ''
    {p : X × X | p.1 ∈ S ∧ p.2 ∈ S ∧ dist p.1 p.2 ≤ max 0 δ})

/-- The global uniform modulus of continuity of `f : X → Y` at scale `δ : ℝ`. -/
noncomputable def modulusOfContinuity {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) (δ : ℝ) : ℝ :=
  modulusOfContinuityOn f Set.univ δ

/-- Unapplied definitional equation for `modulusOfContinuityOn`. -/
theorem modulusOfContinuityOn_def {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) (S : Set X) :
    modulusOfContinuityOn f S = fun δ ↦
      sSup ((fun p : X × X ↦ dist (f p.1) (f p.2)) ''
        {p : X × X | p.1 ∈ S ∧ p.2 ∈ S ∧ dist p.1 p.2 ≤ max 0 δ}) := by
  rfl

/-- Applied definitional equation for `modulusOfContinuityOn`. -/
theorem modulusOfContinuityOn_apply {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) (S : Set X) (δ : ℝ) :
    modulusOfContinuityOn f S δ =
      sSup ((fun p : X × X ↦ dist (f p.1) (f p.2)) ''
        {p : X × X | p.1 ∈ S ∧ p.2 ∈ S ∧ dist p.1 p.2 ≤ max 0 δ}) := by
  rfl

/-- Unapplied definitional equation for `modulusOfContinuity`. -/
theorem modulusOfContinuity_def {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) :
    modulusOfContinuity f = modulusOfContinuityOn f Set.univ := by
  rfl

/-- Applied definitional equation for `modulusOfContinuity`. -/
theorem modulusOfContinuity_apply {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) (δ : ℝ) :
    modulusOfContinuity f δ = modulusOfContinuityOn f Set.univ δ := by
  rfl

private theorem bddAbove_dist_image_of_isBounded {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {S : Set X} (hbd : Bornology.IsBounded (f '' S)) (δ : ℝ) :
    BddAbove ((fun p : X × X ↦ dist (f p.1) (f p.2)) ''
      {p : X × X | p.1 ∈ S ∧ p.2 ∈ S ∧ dist p.1 p.2 ≤ max 0 δ}) := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hbd
  refine ⟨C, ?_⟩
  rintro _ ⟨p, ⟨hp1, hp2, _⟩, rfl⟩
  exact hC ⟨p.1, hp1, rfl⟩ ⟨p.2, hp2, rfl⟩

/-- The uniform modulus of continuity on a subset is always nonnegative. -/
theorem modulusOfContinuityOn_nonneg {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) (S : Set X) (δ : ℝ) :
    0 ≤ modulusOfContinuityOn f S δ := by
  rw [modulusOfContinuityOn_apply]
  apply Real.sSup_nonneg
  rintro _ ⟨p, _, rfl⟩
  exact dist_nonneg

/-- The global uniform modulus of continuity is always nonnegative. -/
theorem modulusOfContinuity_nonneg {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) (δ : ℝ) :
    0 ≤ modulusOfContinuity f δ :=
  modulusOfContinuityOn_nonneg f Set.univ δ

/-- On a metric space, `modulusOfContinuityOn` vanishes for nonpositive scales `δ ≤ 0`. -/
@[simp]
theorem modulusOfContinuityOn_of_nonpos {X Y : Type*}
    [MetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) (S : Set X) {δ : ℝ} (hδ : δ ≤ 0) :
    modulusOfContinuityOn f S δ = 0 := by
  apply le_antisymm _ (modulusOfContinuityOn_nonneg f S δ)
  rw [modulusOfContinuityOn_apply]
  apply Real.sSup_le _ le_rfl
  rintro _ ⟨p, ⟨_, _, hdist⟩, rfl⟩
  rw [max_eq_left hδ] at hdist
  have heq : p.1 = p.2 := dist_le_zero.mp hdist
  dsimp only
  rw [heq, dist_self]

/-- On a metric space, `modulusOfContinuity` vanishes for nonpositive scales `δ ≤ 0`. -/
@[simp]
theorem modulusOfContinuity_of_nonpos {X Y : Type*}
    [MetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) {δ : ℝ} (hδ : δ ≤ 0) :
    modulusOfContinuity f δ = 0 :=
  modulusOfContinuityOn_of_nonpos f Set.univ hδ

/-- The modulus of continuity on the empty set is `0`. -/
@[simp]
theorem modulusOfContinuityOn_empty {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) (δ : ℝ) :
    modulusOfContinuityOn f ∅ δ = 0 := by
  rw [modulusOfContinuityOn_apply]
  have hemp :
      ((fun p : X × X ↦ dist (f p.1) (f p.2)) ''
        {p : X × X | p.1 ∈ (∅ : Set X) ∧ p.2 ∈ (∅ : Set X) ∧ dist p.1 p.2 ≤ max 0 δ}) = ∅ := by
    ext r
    simp
  rw [hemp, Real.sSup_empty]

/-- The modulus of continuity of a constant function on any set is `0`. -/
@[simp]
theorem modulusOfContinuityOn_const {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (c : Y) (S : Set X) (δ : ℝ) :
    modulusOfContinuityOn (fun _ : X ↦ c) S δ = 0 := by
  apply le_antisymm _ (modulusOfContinuityOn_nonneg _ S δ)
  rw [modulusOfContinuityOn_apply]
  apply Real.sSup_le _ le_rfl
  rintro _ ⟨_, _, rfl⟩
  simp

/-- The global modulus of continuity of a constant function is `0`. -/
@[simp]
theorem modulusOfContinuity_const {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (c : Y) (δ : ℝ) :
    modulusOfContinuity (fun _ : X ↦ c) δ = 0 :=
  modulusOfContinuityOn_const c Set.univ δ

/-- Distance between values of `f` on `S` is bounded by `modulusOfContinuityOn f S δ` when
`f '' S` is bounded and `dist x y ≤ δ`. -/
theorem dist_le_modulusOfContinuityOn {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {S : Set X} (hbd : Bornology.IsBounded (f '' S))
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) {δ : ℝ} (hxy : dist x y ≤ δ) :
    dist (f x) (f y) ≤ modulusOfContinuityOn f S δ := by
  rw [modulusOfContinuityOn_apply]
  refine le_csSup (bddAbove_dist_image_of_isBounded hbd δ) ?_
  exact ⟨(x, y), ⟨hx, hy, hxy.trans (le_max_right 0 δ)⟩, rfl⟩

/-- Distance between values of `f` is bounded by `modulusOfContinuity f δ` when `Set.range f`
is bounded and `dist x y ≤ δ`. -/
theorem dist_le_modulusOfContinuity {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hbd : Bornology.IsBounded (Set.range f))
    {x y : X} {δ : ℝ} (hxy : dist x y ≤ δ) :
    dist (f x) (f y) ≤ modulusOfContinuity f δ := by
  rw [modulusOfContinuity_apply]
  refine dist_le_modulusOfContinuityOn ?_ (mem_univ x) (mem_univ y) hxy
  simpa [image_univ] using hbd

/-- Monotonicity of `modulusOfContinuityOn` in the scale parameter `δ`. -/
@[gcongr]
theorem modulusOfContinuityOn_mono {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {S : Set X} (hbd : Bornology.IsBounded (f '' S))
    {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    modulusOfContinuityOn f S δ₁ ≤ modulusOfContinuityOn f S δ₂ := by
  rw [modulusOfContinuityOn_apply]
  apply Real.sSup_le _ (modulusOfContinuityOn_nonneg f S δ₂)
  rintro _ ⟨p, ⟨hp1, hp2, hdist⟩, rfl⟩
  rw [modulusOfContinuityOn_apply]
  refine le_csSup (bddAbove_dist_image_of_isBounded hbd δ₂) ?_
  exact ⟨p, ⟨hp1, hp2, hdist.trans (max_le_max_left 0 hδ)⟩, rfl⟩

/-- Monotonicity of `modulusOfContinuity` in the scale parameter `δ`. -/
@[gcongr]
theorem modulusOfContinuity_mono {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hbd : Bornology.IsBounded (Set.range f))
    {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    modulusOfContinuity f δ₁ ≤ modulusOfContinuity f δ₂ := by
  rw [modulusOfContinuity_apply, modulusOfContinuity_apply]
  refine modulusOfContinuityOn_mono ?_ hδ
  simpa [image_univ] using hbd

/-- Monotonicity of `modulusOfContinuityOn` with respect to set inclusion `S ⊆ T`. -/
@[gcongr]
theorem modulusOfContinuityOn_subset {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {S T : Set X} (hST : S ⊆ T) (hbd : Bornology.IsBounded (f '' T)) (δ : ℝ) :
    modulusOfContinuityOn f S δ ≤ modulusOfContinuityOn f T δ := by
  rw [modulusOfContinuityOn_apply]
  apply Real.sSup_le _ (modulusOfContinuityOn_nonneg f T δ)
  rintro _ ⟨p, ⟨hp1, hp2, hdist⟩, rfl⟩
  rw [modulusOfContinuityOn_apply]
  refine le_csSup (bddAbove_dist_image_of_isBounded hbd δ) ?_
  exact ⟨p, ⟨hST hp1, hST hp2, hdist⟩, rfl⟩

/-- Characterization of upper bounds on `modulusOfContinuityOn f S δ` for `0 ≤ δ` and `0 ≤ M`. -/
theorem modulusOfContinuityOn_le_iff {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {S : Set X} (hbd : Bornology.IsBounded (f '' S))
    {δ M : ℝ} (hδ : 0 ≤ δ) (hM : 0 ≤ M) :
    modulusOfContinuityOn f S δ ≤ M ↔
      ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ δ → dist (f x) (f y) ≤ M := by
  constructor
  · intro h x hx y hy hxy
    exact (dist_le_modulusOfContinuityOn hbd hx hy hxy).trans h
  · intro h
    rw [modulusOfContinuityOn_apply]
    apply Real.sSup_le _ hM
    rintro _ ⟨p, ⟨hp1, hp2, hdist⟩, rfl⟩
    rw [max_eq_right hδ] at hdist
    exact h p.1 hp1 p.2 hp2 hdist

/-- Characterization of upper bounds on `modulusOfContinuity f δ` for `0 ≤ δ` and `0 ≤ M`. -/
theorem modulusOfContinuity_le_iff {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hbd : Bornology.IsBounded (Set.range f))
    {δ M : ℝ} (hδ : 0 ≤ δ) (hM : 0 ≤ M) :
    modulusOfContinuity f δ ≤ M ↔
      ∀ x y : X, dist x y ≤ δ → dist (f x) (f y) ≤ M := by
  rw [modulusOfContinuity_apply,
    modulusOfContinuityOn_le_iff (by simpa [image_univ] using hbd) hδ hM]
  simp

/-- A `K`-Lipschitz map satisfies `modulusOfContinuity f δ ≤ K * δ` for `0 ≤ δ`. -/
theorem modulusOfContinuity_le_of_lipschitzWith {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f) {δ : ℝ} (hδ : 0 ≤ δ) :
    modulusOfContinuity f δ ≤ (K : ℝ) * δ := by
  rw [modulusOfContinuity_apply, modulusOfContinuityOn_apply]
  apply Real.sSup_le _ (mul_nonneg K.coe_nonneg hδ)
  rintro _ ⟨p, ⟨_, _, hdist⟩, rfl⟩
  rw [max_eq_right hδ] at hdist
  exact (hf.dist_le_mul p.1 p.2).trans (mul_le_mul_of_nonneg_left hdist K.coe_nonneg)

/-- A `(C, r)`-Hölder map satisfies `modulusOfContinuity f δ ≤ C * δ ^ (r : ℝ)` for `0 ≤ δ`. -/
theorem modulusOfContinuity_le_of_holder {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C r : ℝ≥0} {f : X → Y} (hf : HolderWith C r f) {δ : ℝ} (hδ : 0 ≤ δ) :
    modulusOfContinuity f δ ≤ (C : ℝ) * δ ^ (r : ℝ) := by
  rw [modulusOfContinuity_apply, modulusOfContinuityOn_apply]
  apply Real.sSup_le _ (mul_nonneg C.coe_nonneg (Real.rpow_nonneg hδ (r : ℝ)))
  rintro _ ⟨p, ⟨_, _, hdist⟩, rfl⟩
  rw [max_eq_right hδ] at hdist
  exact hf.dist_le_of_le hdist

/-- Composition bound for uniform moduli of continuity. -/
theorem modulusOfContinuity_comp_le {X Y Z : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {f : X → Y} {g : Y → Z}
    (hbd_f : Bornology.IsBounded (Set.range f))
    (hbd_g : Bornology.IsBounded (Set.range g)) (δ : ℝ) :
    modulusOfContinuity (g ∘ f) δ ≤ modulusOfContinuity g (modulusOfContinuity f δ) := by
  rw [modulusOfContinuity_apply, modulusOfContinuityOn_apply]
  apply Real.sSup_le _ (modulusOfContinuity_nonneg g (modulusOfContinuity f δ))
  rintro _ ⟨p, ⟨_, _, hdist⟩, rfl⟩
  have h1 : dist (f p.1) (f p.2) ≤ modulusOfContinuity f δ := by
    rw [modulusOfContinuity_apply, modulusOfContinuityOn_apply]
    refine le_csSup (bddAbove_dist_image_of_isBounded (by simpa [image_univ] using hbd_f) δ) ?_
    exact ⟨p, ⟨mem_univ _, mem_univ _, hdist⟩, rfl⟩
  exact dist_le_modulusOfContinuity hbd_g h1

/-! ### Section 2: Subadditivity on Metric Length-Convex and Convex Normed Domains -/

/-- A subset `S` of a pseudometric space is *metric length-convex* if whenever `x, y ∈ S`
satisfy `dist x y ≤ δ₁ + δ₂` with `0 ≤ δ₁, δ₂`, there is an intermediate point `z ∈ S` with
`dist x z ≤ δ₁` and `dist z y ≤ δ₂`. -/
def IsMetricLengthConvex {X : Type*} [PseudoMetricSpace X] (S : Set X) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ δ₁ δ₂ : ℝ, 0 ≤ δ₁ → 0 ≤ δ₂ → dist x y ≤ δ₁ + δ₂ →
    ∃ z ∈ S, dist x z ≤ δ₁ ∧ dist z y ≤ δ₂

/-- Definitional characterization of `IsMetricLengthConvex`. -/
theorem isMetricLengthConvex_def {X : Type*} [PseudoMetricSpace X] (S : Set X) :
    IsMetricLengthConvex S ↔
      ∀ x ∈ S, ∀ y ∈ S, ∀ δ₁ δ₂ : ℝ, 0 ≤ δ₁ → 0 ≤ δ₂ → dist x y ≤ δ₁ + δ₂ →
        ∃ z ∈ S, dist x z ≤ δ₁ ∧ dist z y ≤ δ₂ :=
  Iff.rfl

/-- Every convex subset of a real normed vector space is metric length-convex. -/
theorem isMetricLengthConvex_of_convex {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} (hS : Convex ℝ S) :
    IsMetricLengthConvex S := by
  intro x hx y hy δ₁ δ₂ hδ₁ hδ₂ hxy
  by_cases hsum : δ₁ + δ₂ = 0
  · have h1 : δ₁ = 0 := by linarith
    refine ⟨x, hx, by simp [h1], ?_⟩
    linarith [dist_nonneg (x := x) (y := y)]
  · have hpos : 0 < δ₁ + δ₂ := lt_of_le_of_ne (by linarith) (Ne.symm hsum)
    let a : ℝ := δ₂ / (δ₁ + δ₂)
    let b : ℝ := δ₁ / (δ₁ + δ₂)
    have ha : 0 ≤ a := div_nonneg hδ₂ hpos.le
    have hb : 0 ≤ b := div_nonneg hδ₁ hpos.le
    have hab : a + b = 1 := by
      dsimp [a, b]
      rw [← add_div, add_comm, div_self hpos.ne']
    refine ⟨a • x + b • y, hS hx hy ha hb hab, ?_, ?_⟩
    · have hsub : x - (a • x + b • y) = b • (x - y) := by
        calc
          x - (a • x + b • y) = (a + b) • x - (a • x + b • y) := by rw [hab, one_smul]
          _ = b • x - b • y := by rw [add_smul]; abel
          _ = b • (x - y) := by rw [smul_sub]
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hb, ← dist_eq_norm]
      calc
        b * dist x y ≤ b * (δ₁ + δ₂) := mul_le_mul_of_nonneg_left hxy hb
        _ = δ₁ := by dsimp [b]; exact div_mul_cancel₀ δ₁ hpos.ne'
    · have hsub : (a • x + b • y) - y = a • (x - y) := by
        calc
          (a • x + b • y) - y = (a • x + b • y) - (a + b) • y := by rw [hab, one_smul]
          _ = a • x - a • y := by rw [add_smul]; abel
          _ = a • (x - y) := by rw [smul_sub]
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ha, ← dist_eq_norm]
      calc
        a * dist x y ≤ a * (δ₁ + δ₂) := mul_le_mul_of_nonneg_left hxy ha
        _ = δ₂ := by dsimp [a]; exact div_mul_cancel₀ δ₂ hpos.ne'

/-- Subadditivity of `modulusOfContinuityOn` on any metric length-convex domain. -/
theorem modulusOfContinuityOn_add_le_of_lengthConvex {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {S : Set X} (hS : IsMetricLengthConvex S)
    (hbd : Bornology.IsBounded (f '' S))
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) :
    modulusOfContinuityOn f S (δ₁ + δ₂) ≤
      modulusOfContinuityOn f S δ₁ + modulusOfContinuityOn f S δ₂ := by
  rw [modulusOfContinuityOn_apply]
  apply Real.sSup_le
  · rintro _ ⟨p, ⟨hp1, hp2, hdist⟩, rfl⟩
    rw [max_eq_right (add_nonneg hδ₁ hδ₂)] at hdist
    obtain ⟨z, hz, hxz, hzy⟩ := hS p.1 hp1 p.2 hp2 δ₁ δ₂ hδ₁ hδ₂ hdist
    calc
      dist (f p.1) (f p.2) ≤ dist (f p.1) (f z) + dist (f z) (f p.2) :=
        dist_triangle (f p.1) (f z) (f p.2)
      _ ≤ modulusOfContinuityOn f S δ₁ + modulusOfContinuityOn f S δ₂ :=
        add_le_add (dist_le_modulusOfContinuityOn hbd hp1 hz hxz)
          (dist_le_modulusOfContinuityOn hbd hz hp2 hzy)
  · exact add_nonneg (modulusOfContinuityOn_nonneg f S δ₁) (modulusOfContinuityOn_nonneg f S δ₂)

/-- Subadditivity of `modulusOfContinuityOn` on convex subsets of a real normed space. -/
theorem modulusOfContinuityOn_add_le_of_convex {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace Y]
    {f : E → Y} {S : Set E} (hS : Convex ℝ S)
    (hbd : Bornology.IsBounded (f '' S))
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) :
    modulusOfContinuityOn f S (δ₁ + δ₂) ≤
      modulusOfContinuityOn f S δ₁ + modulusOfContinuityOn f S δ₂ :=
  modulusOfContinuityOn_add_le_of_lengthConvex (isMetricLengthConvex_of_convex hS) hbd hδ₁ hδ₂

/-- Integer dilation bound `ω_f(m * δ) ≤ m * ω_f(δ)` on convex subsets of a real normed space. -/
theorem modulusOfContinuityOn_nat_mul_le_of_convex {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace Y]
    {f : E → Y} {S : Set E} (hS : Convex ℝ S)
    (hbd : Bornology.IsBounded (f '' S))
    (m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    modulusOfContinuityOn f S ((m : ℝ) * δ) ≤ (m : ℝ) * modulusOfContinuityOn f S δ := by
  induction m with
  | zero =>
    simp [modulusOfContinuityOn_of_nonpos]
  | succ m ih =>
    have hmul : ((m + 1 : ℕ) : ℝ) * δ = (m : ℝ) * δ + δ := by push_cast; ring
    rw [hmul]
    calc
      modulusOfContinuityOn f S ((m : ℝ) * δ + δ)
          ≤ modulusOfContinuityOn f S ((m : ℝ) * δ) + modulusOfContinuityOn f S δ :=
        modulusOfContinuityOn_add_le_of_convex hS hbd (mul_nonneg (Nat.cast_nonneg m) hδ) hδ
      _ ≤ (m : ℝ) * modulusOfContinuityOn f S δ + modulusOfContinuityOn f S δ :=
        add_le_add ih le_rfl
      _ = ((m + 1 : ℕ) : ℝ) * modulusOfContinuityOn f S δ := by push_cast; ring

/-- Real dilation bound `ω_f(λ * δ) ≤ (1 + λ) * ω_f(δ)` on convex subsets of a real normed
space for `0 ≤ λ` and `0 < δ`. -/
theorem modulusOfContinuityOn_mul_le_one_add_of_convex {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace Y]
    {f : E → Y} {S : Set E} (hS : Convex ℝ S)
    (hbd : Bornology.IsBounded (f '' S))
    {lam δ : ℝ} (hlam : 0 ≤ lam) (hδ : 0 < δ) :
    modulusOfContinuityOn f S (lam * δ) ≤ (1 + lam) * modulusOfContinuityOn f S δ := by
  let n : ℕ := ⌊lam⌋₊
  have hn_le : (n : ℝ) ≤ lam := Nat.floor_le hlam
  have hlam_lt : lam < (n : ℝ) + 1 := Nat.lt_floor_add_one lam
  have hscale : lam * δ ≤ ((n + 1 : ℕ) : ℝ) * δ := by
    have : lam ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact mul_le_mul_of_nonneg_right this hδ.le
  calc
    modulusOfContinuityOn f S (lam * δ)
        ≤ modulusOfContinuityOn f S (((n + 1 : ℕ) : ℝ) * δ) :=
      modulusOfContinuityOn_mono hbd hscale
    _ ≤ ((n + 1 : ℕ) : ℝ) * modulusOfContinuityOn f S δ :=
      modulusOfContinuityOn_nat_mul_le_of_convex hS hbd (n + 1) hδ.le
    _ ≤ (1 + lam) * modulusOfContinuityOn f S δ := by
      apply mul_le_mul_of_nonneg_right _ (modulusOfContinuityOn_nonneg f S δ)
      push_cast
      linarith

/-! ### Section 3: Uniform Continuity Characterization -/

/-- A function with bounded image on `S` is uniformly continuous on `S` if and only if its
uniform modulus of continuity on `S` tends to `0` as `δ → 0⁺`. -/
theorem uniformContinuousOn_iff_tendsto_modulusOfContinuityOn {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {S : Set X} (hbd : Bornology.IsBounded (f '' S)) :
    UniformContinuousOn f S ↔ Tendsto (modulusOfContinuityOn f S) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.uniformContinuousOn_iff, Metric.tendsto_nhdsWithin_nhds]
  constructor
  · intro huc ε hε
    obtain ⟨δ, hδ, hδ_prop⟩ := huc (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun t ht htdist ↦ ?_⟩
    have ht_pos : 0 < t := ht
    have ht_lt : t < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at htdist
      exact htdist
    have hω_le : modulusOfContinuityOn f S t ≤ ε / 2 := by
      rw [modulusOfContinuityOn_le_iff hbd ht_pos.le (half_pos hε).le]
      intro x hx y hy hxy
      exact (hδ_prop x hx y hy (hxy.trans_lt ht_lt)).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (modulusOfContinuityOn_nonneg f S t)]
    linarith
  · intro htend ε hε
    obtain ⟨δ, hδ, hδ_prop⟩ := htend ε hε
    refine ⟨δ / 2, half_pos hδ, fun x hx y hy hxy ↦ ?_⟩
    have ht_mem : δ / 2 ∈ Ioi (0 : ℝ) := half_pos hδ
    have ht_dist : dist (δ / 2) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
      linarith
    have hω_lt : modulusOfContinuityOn f S (δ / 2) < ε := by
      have h := hδ_prop ht_mem ht_dist
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (modulusOfContinuityOn_nonneg f S (δ / 2))] at h
    exact (dist_le_modulusOfContinuityOn hbd hx hy hxy.le).trans_lt hω_lt

/-- A function with bounded range is uniformly continuous if and only if its global modulus of
continuity tends to `0` as `δ → 0⁺`. -/
theorem uniformContinuous_iff_tendsto_modulusOfContinuity {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hbd : Bornology.IsBounded (Set.range f)) :
    UniformContinuous f ↔ Tendsto (modulusOfContinuity f) (𝓝[>] 0) (𝓝 0) := by
  rw [← uniformContinuousOn_univ, modulusOfContinuity_def]
  exact uniformContinuousOn_iff_tendsto_modulusOfContinuityOn (by simpa [image_univ] using hbd)

/-- Any continuous function on a compact pseudometric space has vanishing uniform modulus of
continuity as `δ → 0⁺`. -/
theorem tendsto_modulusOfContinuity_of_compactSpace {X Y : Type*}
    [PseudoMetricSpace X] [CompactSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : Continuous f) :
    Tendsto (modulusOfContinuity f) (𝓝[>] 0) (𝓝 0) := by
  have hbd : Bornology.IsBounded (Set.range f) := by
    rw [← image_univ]
    exact (isCompact_univ.image hf).isBounded
  exact (uniformContinuous_iff_tendsto_modulusOfContinuity hbd).mp
    (CompactSpace.uniformContinuous_of_continuous hf)

/-! ### Section 4: Quantitative Uniform-Modulus Characterization of Uniform Equicontinuity -/

/-- The uniform modulus of continuity of an indexed family `F : ι → X → Y` at scale `δ : ℝ`. -/
noncomputable def familyModulusOfContinuity {ι X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (F : ι → X → Y) (δ : ℝ) : ℝ :=
  sSup ((fun p : ι × X × X ↦ dist (F p.1 p.2.1) (F p.1 p.2.2)) ''
    {p : ι × X × X | dist p.2.1 p.2.2 ≤ max 0 δ})

/-- Unapplied definitional equation for `familyModulusOfContinuity`. -/
theorem familyModulusOfContinuity_def {ι X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (F : ι → X → Y) :
    familyModulusOfContinuity F = fun δ ↦
      sSup ((fun p : ι × X × X ↦ dist (F p.1 p.2.1) (F p.1 p.2.2)) ''
        {p : ι × X × X | dist p.2.1 p.2.2 ≤ max 0 δ}) := by
  rfl

/-- Applied definitional equation for `familyModulusOfContinuity`. -/
theorem familyModulusOfContinuity_apply {ι X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (F : ι → X → Y) (δ : ℝ) :
    familyModulusOfContinuity F δ =
      sSup ((fun p : ι × X × X ↦ dist (F p.1 p.2.1) (F p.1 p.2.2)) ''
        {p : ι × X × X | dist p.2.1 p.2.2 ≤ max 0 δ}) := by
  rfl

private theorem bddAbove_family_dist_image {ι X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {F : ι → X → Y} (hbd : ∃ M, ∀ i x y, dist (F i x) (F i y) ≤ M) (δ : ℝ) :
    BddAbove ((fun p : ι × X × X ↦ dist (F p.1 p.2.1) (F p.1 p.2.2)) ''
      {p : ι × X × X | dist p.2.1 p.2.2 ≤ max 0 δ}) := by
  obtain ⟨M, hM⟩ := hbd
  refine ⟨M, ?_⟩
  rintro _ ⟨p, _, rfl⟩
  exact hM p.1 p.2.1 p.2.2

/-- The uniform family modulus of continuity is always nonnegative. -/
theorem familyModulusOfContinuity_nonneg {ι X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (F : ι → X → Y) (δ : ℝ) :
    0 ≤ familyModulusOfContinuity F δ := by
  rw [familyModulusOfContinuity_apply]
  apply Real.sSup_nonneg
  rintro _ ⟨_, _, rfl⟩
  exact dist_nonneg

/-- Pointwise distances in `F` at pairs with `dist x y ≤ δ` are bounded by
`familyModulusOfContinuity F δ` under a uniform diameter bound. -/
theorem dist_le_familyModulusOfContinuity {ι X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {F : ι → X → Y} (hbd : ∃ M, ∀ i x y, dist (F i x) (F i y) ≤ M)
    (i : ι) {x y : X} {δ : ℝ} (hxy : dist x y ≤ δ) :
    dist (F i x) (F i y) ≤ familyModulusOfContinuity F δ := by
  rw [familyModulusOfContinuity_apply]
  refine le_csSup (bddAbove_family_dist_image hbd δ) ?_
  exact ⟨(i, x, y), hxy.trans (le_max_right 0 δ), rfl⟩

/-- Monotonicity of `familyModulusOfContinuity` in the scale parameter `δ`. -/
@[gcongr]
theorem familyModulusOfContinuity_mono {ι X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {F : ι → X → Y} (hbd : ∃ M, ∀ i x y, dist (F i x) (F i y) ≤ M)
    {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    familyModulusOfContinuity F δ₁ ≤ familyModulusOfContinuity F δ₂ := by
  rw [familyModulusOfContinuity_apply]
  apply Real.sSup_le _ (familyModulusOfContinuity_nonneg F δ₂)
  rintro _ ⟨p, hdist, rfl⟩
  rw [familyModulusOfContinuity_apply]
  refine le_csSup (bddAbove_family_dist_image hbd δ₂) ?_
  exact ⟨p, hdist.trans (max_le_max_left 0 hδ), rfl⟩

/-- Each member's modulus of continuity is bounded by the family modulus of continuity. -/
theorem modulusOfContinuity_le_familyModulusOfContinuity {ι X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {F : ι → X → Y} (hbd : ∃ M, ∀ i x y, dist (F i x) (F i y) ≤ M)
    (i : ι) (δ : ℝ) :
    modulusOfContinuity (F i) δ ≤ familyModulusOfContinuity F δ := by
  rw [modulusOfContinuity_apply, modulusOfContinuityOn_apply]
  apply Real.sSup_le _ (familyModulusOfContinuity_nonneg F δ)
  rintro _ ⟨p, ⟨_, _, hdist⟩, rfl⟩
  rw [familyModulusOfContinuity_apply]
  refine le_csSup (bddAbove_family_dist_image hbd δ) ?_
  exact ⟨(i, p.1, p.2), hdist, rfl⟩

/-- Characterization of upper bounds on `familyModulusOfContinuity F δ` for `0 ≤ δ` and `0 ≤ M`. -/
theorem familyModulusOfContinuity_le_iff {ι X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {F : ι → X → Y} (hbd : ∃ M, ∀ i x y, dist (F i x) (F i y) ≤ M)
    {δ M : ℝ} (hδ : 0 ≤ δ) (hM : 0 ≤ M) :
    familyModulusOfContinuity F δ ≤ M ↔
      ∀ i x y, dist x y ≤ δ → dist (F i x) (F i y) ≤ M := by
  constructor
  · intro h i x y hxy
    exact (dist_le_familyModulusOfContinuity hbd i hxy).trans h
  · intro h
    rw [familyModulusOfContinuity_apply]
    apply Real.sSup_le _ hM
    rintro _ ⟨p, hdist, rfl⟩
    rw [max_eq_right hδ] at hdist
    exact h p.1 p.2.1 p.2.2 hdist

/-- Under a uniform diameter bound, a family `F` is uniformly equicontinuous if and only if
`familyModulusOfContinuity F δ → 0` as `δ → 0⁺`. -/
theorem uniformEquicontinuous_iff_tendsto_familyModulusOfContinuity {ι X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {F : ι → X → Y} (hbd : ∃ M, ∀ i x y, dist (F i x) (F i y) ≤ M) :
    UniformEquicontinuous F ↔ Tendsto (familyModulusOfContinuity F) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.uniformEquicontinuous_iff, Metric.tendsto_nhdsWithin_nhds]
  constructor
  · intro heq ε hε
    obtain ⟨δ, hδ, hδ_prop⟩ := heq (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun t ht htdist ↦ ?_⟩
    have ht_pos : 0 < t := ht
    have ht_lt : t < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at htdist
      exact htdist
    have hω_le : familyModulusOfContinuity F t ≤ ε / 2 := by
      rw [familyModulusOfContinuity_le_iff hbd ht_pos.le (half_pos hε).le]
      intro i x y hxy
      exact (hδ_prop x y (hxy.trans_lt ht_lt) i).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (familyModulusOfContinuity_nonneg F t)]
    linarith
  · intro htend ε hε
    obtain ⟨δ, hδ, hδ_prop⟩ := htend ε hε
    refine ⟨δ / 2, half_pos hδ, fun x y hxy i ↦ ?_⟩
    have ht_mem : δ / 2 ∈ Ioi (0 : ℝ) := half_pos hδ
    have ht_dist : dist (δ / 2) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
      linarith
    have hω_lt : familyModulusOfContinuity F (δ / 2) < ε := by
      have h := hδ_prop ht_mem ht_dist
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (familyModulusOfContinuity_nonneg F (δ / 2))] at h
    exact (dist_le_familyModulusOfContinuity hbd i hxy.le).trans_lt hω_lt

/-- On a compact pseudometric space, pointwise equicontinuity is equivalent to uniform
equicontinuity. -/
theorem equicontinuous_iff_uniformEquicontinuous_of_compactSpace {ι X Y : Type*}
    [PseudoMetricSpace X] [CompactSpace X] [PseudoMetricSpace Y]
    (F : ι → X → Y) :
    Equicontinuous F ↔ UniformEquicontinuous F := by
  constructor
  · intro hF
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    have hloc : ∀ x : X, ∃ r > 0, ∀ y : X, dist y x < r → ∀ i : ι, dist (F i x) (F i y) < ε / 2 :=
      fun x ↦ (Metric.equicontinuousAt_iff.mp (hF x)) (ε / 2) (half_pos hε)
    choose r hr_pos hr_prop using hloc
    have hcover : (Set.univ : Set X) ⊆ ⋃ x : X, Metric.ball x (r x / 2) := by
      intro x _
      exact mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos (hr_pos x))⟩
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : X ↦ Metric.ball x (r x / 2))
      (fun x ↦ Metric.isOpen_ball) hcover
    by_cases hs_ne : s.Nonempty
    · let δ : ℝ := s.inf' hs_ne (fun x ↦ r x / 2)
      have hδ_pos : 0 < δ := by
        rw [Finset.lt_inf'_iff]
        intro x _
        exact half_pos (hr_pos x)
      refine ⟨δ, hδ_pos, fun y z hyz i ↦ ?_⟩
      have hy_mem : y ∈ ⋃ x ∈ s, Metric.ball x (r x / 2) := hs (mem_univ y)
      rcases mem_iUnion₂.mp hy_mem with ⟨x, hx_s, hy_ball⟩
      have hδ_le : δ ≤ r x / 2 := Finset.inf'_le (f := fun u ↦ r u / 2) hx_s
      have hyx : dist y x < r x := by
        rw [Metric.mem_ball] at hy_ball
        linarith [hr_pos x]
      have hzx : dist z x < r x := by
        rw [Metric.mem_ball] at hy_ball
        calc
          dist z x ≤ dist z y + dist y x := dist_triangle z y x
          _ = dist y z + dist y x := by rw [dist_comm z y]
          _ < δ + r x / 2 := add_lt_add hyz hy_ball
          _ ≤ r x / 2 + r x / 2 := add_le_add hδ_le le_rfl
          _ = r x := add_halves (r x)
      calc
        dist (F i y) (F i z) ≤ dist (F i y) (F i x) + dist (F i x) (F i z) :=
          dist_triangle (F i y) (F i x) (F i z)
        _ = dist (F i x) (F i y) + dist (F i x) (F i z) := by rw [dist_comm (F i y) (F i x)]
        _ < ε / 2 + ε / 2 := add_lt_add (hr_prop x y hyx i) (hr_prop x z hzx i)
        _ = ε := add_halves ε
    · rw [Finset.not_nonempty_iff_eq_empty] at hs_ne
      refine ⟨1, zero_lt_one, fun y _ _ _ ↦ ?_⟩
      have hy_mem : y ∈ ⋃ x ∈ s, Metric.ball x (r x / 2) := hs (mem_univ y)
      simp [hs_ne] at hy_mem
  · exact UniformEquicontinuous.equicontinuous

/-! ### Section 5: Dini's Monotone Uniform Convergence Theorem on Compact Spaces -/

/-- **Dini's Theorem (Monotone Increasing Version)**: a pointwise increasing sequence of
continuous real-valued functions on a compact topological space converging pointwise to a
continuous limit converges uniformly. -/
theorem dini_tendstoUniformly_of_monotone {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {f : ℕ → K → ℝ} {g : K → ℝ}
    (hf : ∀ n, Continuous (f n)) (hg : Continuous g)
    (hmono : ∀ x, Monotone (fun n ↦ f n x))
    (hlim : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    TendstoUniformly f g atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hle : ∀ n x, f n x ≤ g x := fun n x ↦
    ge_of_tendsto (hlim x) (eventually_atTop.mpr ⟨n, fun m hm ↦ hmono x hm⟩)
  let U : ℕ → Set K := fun n ↦ {x : K | g x - f n x < ε}
  have hU_open : ∀ n, IsOpen (U n) := fun n ↦
    isOpen_lt (hg.sub (hf n)) continuous_const
  have hU_cover : (Set.univ : Set K) ⊆ ⋃ n : ℕ, U n := by
    intro x _
    obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp (hlim x)) ε hε
    refine mem_iUnion.mpr ⟨n, ?_⟩
    have h := hn n le_rfl
    rw [Real.dist_eq, abs_lt] at h
    dsimp [U]
    linarith
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cover
  let N : ℕ := s.sup id
  refine eventually_atTop.mpr ⟨N, fun n hn x ↦ ?_⟩
  have hx_mem : x ∈ ⋃ m ∈ s, U m := hs (mem_univ x)
  rcases mem_iUnion₂.mp hx_mem with ⟨m, hm_s, hxm⟩
  have hmn : m ≤ n := (Finset.le_sup (f := id) hm_s).trans hn
  have hdiff_lt : g x - f n x < ε := by
    have hfm : f m x ≤ f n x := hmono x hmn
    dsimp [U] at hxm
    linarith
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hle n x))]
  exact hdiff_lt

/-- **Dini's Theorem (Monotone Decreasing Version)**: a pointwise decreasing sequence of
continuous real-valued functions on a compact topological space converging pointwise to a
continuous limit converges uniformly. -/
theorem dini_tendstoUniformly_of_antitone {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {f : ℕ → K → ℝ} {g : K → ℝ}
    (hf : ∀ n, Continuous (f n)) (hg : Continuous g)
    (hanti : ∀ x, Antitone (fun n ↦ f n x))
    (hlim : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    TendstoUniformly f g atTop := by
  have hneg : TendstoUniformly (fun n x ↦ -f n x) (fun x ↦ -g x) atTop :=
    dini_tendstoUniformly_of_monotone (fun n ↦ (hf n).neg) hg.neg
      (fun x a b hab ↦ neg_le_neg (hanti x hab))
      (fun x ↦ (hlim x).neg)
  rw [Metric.tendstoUniformly_iff] at hneg ⊢
  intro ε hε
  filter_upwards [hneg ε hε] with n hn x
  simpa [dist_neg_neg] using hn x

private lemma tendsto_continuousMap_of_tendstoUniformly {K : Type*}
    [TopologicalSpace K] [CompactSpace K] {f : ℕ → C(K, ℝ)} {g : C(K, ℝ)}
    (hunif : TendstoUniformly (fun n x ↦ f n x) (fun x ↦ g x) atTop) :
    Tendsto f atTop (𝓝 g) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hunif ε hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [ContinuousMap.dist_lt_iff hε]
  intro x
  rw [dist_comm]
  exact hN n hn x

/-- Dini's monotone increasing theorem stated as convergence in the uniform-norm space
`C(K, ℝ)`. -/
theorem dini_tendsto_continuousMap_of_monotone {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {f : ℕ → C(K, ℝ)} {g : C(K, ℝ)}
    (hmono : ∀ x, Monotone (fun n ↦ f n x))
    (hlim : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    Tendsto f atTop (𝓝 g) :=
  tendsto_continuousMap_of_tendstoUniformly <|
    dini_tendstoUniformly_of_monotone (fun n ↦ (f n).continuous) g.continuous hmono hlim

/-- Dini's monotone decreasing theorem stated as convergence in the uniform-norm space
`C(K, ℝ)`. -/
theorem dini_tendsto_continuousMap_of_antitone {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {f : ℕ → C(K, ℝ)} {g : C(K, ℝ)}
    (hanti : ∀ x, Antitone (fun n ↦ f n x))
    (hlim : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    Tendsto f atTop (𝓝 g) :=
  tendsto_continuousMap_of_tendstoUniformly <|
    dini_tendstoUniformly_of_antitone (fun n ↦ (f n).continuous) g.continuous hanti hlim

/-- **Sharpness Counterexample for Dini's Theorem**: on the compact unit interval `[0, 1]`,
the continuous functions `f n x = x ^ n` decrease pointwise to the indicator `g` of `{1}`,
which is discontinuous, and the convergence is not uniform. -/
theorem dini_counterexample_pow_unitInterval :
    let f : ℕ → unitInterval → ℝ := fun n x ↦ (x : ℝ) ^ n
    let g : unitInterval → ℝ := fun x ↦ if (x : ℝ) = 1 then 1 else 0
    (∀ n, Continuous (f n)) ∧
    (∀ x, Antitone (fun n ↦ f n x)) ∧
    (∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) ∧
    ¬ TendstoUniformly f g atTop := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    exact continuous_subtype_val.pow n
  · intro x m n hmn
    exact pow_le_pow_of_le_one x.2.1 x.2.2 hmn
  · intro x
    by_cases hx : (x : ℝ) = 1
    · simp [hx]
    · simp only [hx, ↓reduceIte]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one x.2.1 (lt_of_le_of_ne x.2.2 hx)
  · intro hunif
    obtain ⟨N, hN⟩ :=
      eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hunif (1 / 2) (by norm_num))
    let n : ℕ := max N 1
    have hn_ge : N ≤ n := le_max_left N 1
    have hn_pos : (0 : ℝ) < (n : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1))
    have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right N 1
    let t : ℝ := 1 - 1 / (2 * (n : ℝ))
    have ht_nonneg : 0 ≤ t := by
      dsimp [t]
      have h2n : (2 : ℝ) ≤ 2 * (n : ℝ) := by linarith
      have hdiv : 1 / (2 * (n : ℝ)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2n
      linarith
    have ht_lt_one : t < 1 := by
      dsimp [t]
      have hpos : 0 < 1 / (2 * (n : ℝ)) := by positivity
      linarith
    let x : unitInterval := ⟨t, ht_nonneg, ht_lt_one.le⟩
    have hbern : (1 / 2 : ℝ) ≤ t ^ n := by
      have ha : (-2 : ℝ) ≤ -(1 / (2 * (n : ℝ))) := by
        have h2n : (2 : ℝ) ≤ 2 * (n : ℝ) := by linarith
        have hdiv : 1 / (2 * (n : ℝ)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2n
        linarith
      have hpow := one_add_mul_le_pow ha n
      have hcalc : 1 + (n : ℝ) * (-(1 / (2 * (n : ℝ)))) = 1 / 2 := by
        field_simp [hn_pos.ne']
        ring
      have ht_eq : 1 + -(1 / (2 * (n : ℝ))) = t := by dsimp [t]; ring
      rw [hcalc, ht_eq] at hpow
      exact hpow
    have hlt := hN n hn_ge x
    have hx_ne : (x : ℝ) ≠ 1 := ne_of_lt ht_lt_one
    simp only [hx_ne, ↓reduceIte, Real.dist_eq, zero_sub, abs_neg] at hlt
    rw [abs_of_nonneg (pow_nonneg ht_nonneg n)] at hlt
    linarith

/-! ### Section 6: Quantitative `ε`-Net Metric-Entropy Bounds for Arzelà–Ascoli Families -/

/-- **Quantitative Arzelà–Ascoli Finite `ε`-Net Theorem**: if `A` is a finite `δ`-cover of a
compact metric space `K`, `B` is a finite `r₂`-cover of `S ⊆ E`, every `f ∈ ℱ ⊆ C(K, E)` maps
into `S` and has oscillation at most `r₁` at scale `δ`, and `2 * r₁ + 2 * r₂ ≤ ε`, then `ℱ`
admits an internal `ε`-cover `G ⊆ ℱ` of cardinality at most `B.card ^ A.card`. -/
theorem arzelaAscoli_exists_finite_net_card_le {K E : Type*}
    [PseudoMetricSpace K] [CompactSpace K] [PseudoMetricSpace E]
    (ℱ : Set C(K, E)) (S : Set E) {ε δ r₁ r₂ : ℝ≥0}
    (hε : 2 * r₁ + 2 * r₂ ≤ ε)
    (A : Finset K) (hA : Metric.IsCover δ (Set.univ : Set K) (A : Set K))
    (B : Finset E) (hB : Metric.IsCover r₂ S (B : Set E))
    (hS : ∀ f ∈ ℱ, ∀ x : K, f x ∈ S)
    (hEq : ∀ f ∈ ℱ, ∀ x y : K, dist x y ≤ (δ : ℝ) → dist (f x) (f y) ≤ (r₁ : ℝ)) :
    ∃ G : Finset C(K, E),
      (G : Set C(K, E)) ⊆ ℱ ∧
      G.card ≤ B.card ^ A.card ∧
      Metric.IsCover ε ℱ (G : Set C(K, E)) := by
  classical
  -- Step 1: Select one representative in `ℱ` for every realizable code `φ : A → B`.
  let Code := {a // a ∈ A} → {b // b ∈ B}
  let Good : Code → Prop := fun φ ↦ ∃ f ∈ ℱ, ∀ a : {a // a ∈ A}, dist (f a.1) (φ a).1 ≤ (r₂ : ℝ)
  let validCodes : Finset Code := Finset.univ.filter Good
  let rep : {φ // φ ∈ validCodes} → C(K, E) := fun φ ↦
    Classical.choose (Finset.mem_filter.mp φ.2).2
  have hrep_mem : ∀ φ : {φ // φ ∈ validCodes}, rep φ ∈ ℱ := fun φ ↦
    (Classical.choose_spec (Finset.mem_filter.mp φ.2).2).1
  have hrep_dist : ∀ φ : {φ // φ ∈ validCodes}, ∀ a : {a // a ∈ A},
      dist ((rep φ) a.1) (φ.1 a).1 ≤ (r₂ : ℝ) := fun φ ↦
    (Classical.choose_spec (Finset.mem_filter.mp φ.2).2).2
  let G : Finset C(K, E) := validCodes.attach.image rep
  refine ⟨G, ?_, ?_, ?_⟩
  · intro g hg
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hg) with ⟨φ, _, rfl⟩
    exact hrep_mem φ
  -- Step 2: Bound `G.card` by the total number `B.card ^ A.card` of codes `A → B`.
  · calc
      G.card ≤ validCodes.attach.card := Finset.card_image_le
      _ = validCodes.card := Finset.card_attach
      _ ≤ (Finset.univ : Finset Code).card := Finset.card_filter_le _ _
      _ = Fintype.card Code := Finset.card_univ
      _ = Fintype.card {b // b ∈ B} ^ Fintype.card {a // a ∈ A} := Fintype.card_fun
      _ = B.card ^ A.card := by simp [Fintype.card_coe]
  -- Step 3: Verify that `G` is an `ε`-cover of `ℱ` via a 4-step triangle inequality.
  · rw [Metric.isCover_iff_subset_iUnion_closedBall]
    intro f hf
    have hassign : ∀ a : {a // a ∈ A}, ∃ b : {b // b ∈ B}, dist (f a.1) b.1 ≤ (r₂ : ℝ) := by
      intro a
      have hmem := (Metric.isCover_iff_subset_iUnion_closedBall.mp hB) (hS f hf a.1)
      rcases mem_iUnion₂.mp hmem with ⟨b, hbB, hdist⟩
      rw [Metric.mem_closedBall] at hdist
      exact ⟨⟨b, Finset.mem_coe.mp hbB⟩, hdist⟩
    choose φ hφ using hassign
    have hφ_valid : φ ∈ validCodes := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ φ, ⟨f, hf, hφ⟩⟩
    let g : C(K, E) := rep ⟨φ, hφ_valid⟩
    have hg_G : g ∈ (G : Set C(K, E)) :=
      Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨φ, hφ_valid⟩, Finset.mem_attach _ _, rfl⟩)
    refine mem_iUnion₂.mpr ⟨g, hg_G, ?_⟩
    rw [Metric.mem_closedBall, ContinuousMap.dist_le ε.coe_nonneg]
    intro x
    have hx_mem := (Metric.isCover_iff_subset_iUnion_closedBall.mp hA) (mem_univ x)
    rcases mem_iUnion₂.mp hx_mem with ⟨a, haA, hxa⟩
    rw [Metric.mem_closedBall] at hxa
    let a' : {a // a ∈ A} := ⟨a, Finset.mem_coe.mp haA⟩
    have h1 : dist (f x) (f a) ≤ (r₁ : ℝ) := hEq f hf x a hxa
    have h2 : dist (f a) (φ a').1 ≤ (r₂ : ℝ) := hφ a'
    have h3 : dist (φ a').1 (g a) ≤ (r₂ : ℝ) := by
      rw [dist_comm]
      exact hrep_dist ⟨φ, hφ_valid⟩ a'
    have h4 : dist (g a) (g x) ≤ (r₁ : ℝ) := by
      rw [dist_comm (g a) (g x)]
      exact hEq g (hrep_mem ⟨φ, hφ_valid⟩) x a hxa
    have hε_real : 2 * (r₁ : ℝ) + 2 * (r₂ : ℝ) ≤ (ε : ℝ) := by exact_mod_cast hε
    linarith [dist_triangle (f x) (f a) (g x), dist_triangle (f a) (φ a').1 (g x),
      dist_triangle (φ a').1 (g a) (g x)]

private lemma coveringNumber_univ_ne_top_of_compact {K : Type*}
    [PseudoMetricSpace K] [CompactSpace K] {δ : ℝ≥0} (hδ : 0 < δ) :
    Metric.coveringNumber δ (Set.univ : Set K) ≠ ⊤ := by
  obtain ⟨N, hN_sub, hN_fin, hN_cov⟩ :=
    Metric.exists_finite_isCover_of_isCompact hδ.ne' (isCompact_univ : IsCompact (Set.univ : Set K))
  have hle : Metric.coveringNumber δ (Set.univ : Set K) ≤ N.encard :=
    hN_cov.coveringNumber_le_encard hN_sub
  exact ne_top_of_le_ne_top hN_fin.encard_lt_top.ne hle

/-- **Quantitative Arzelà–Ascoli Metric-Entropy Inequality**: for a family `ℱ ⊆ C(K, E)`
mapping into `S` with oscillation at most `ε / 4` at scale `δ > 0`,
`N(ε, ℱ) ≤ N(ε / 4, S) ^ N(δ, K)`. -/
theorem arzelaAscoli_coveringNumber_le {K E : Type*}
    [PseudoMetricSpace K] [CompactSpace K] [PseudoMetricSpace E]
    (ℱ : Set C(K, E)) (S : Set E) {ε δ : ℝ≥0} (hδ : 0 < δ)
    (hS : ∀ f ∈ ℱ, ∀ x : K, f x ∈ S)
    (hEq : ∀ f ∈ ℱ, ∀ x y : K, dist x y ≤ (δ : ℝ) → dist (f x) (f y) ≤ ((ε / 4 : ℝ≥0) : ℝ)) :
    Metric.coveringNumber ε ℱ ≤
      Metric.coveringNumber (ε / 4) S ^ (Metric.coveringNumber δ (Set.univ : Set K)).toNat := by
  have hK_ne_top : Metric.coveringNumber δ (Set.univ : Set K) ≠ ⊤ :=
    coveringNumber_univ_ne_top_of_compact hδ
  -- Step 1: Handle infinite codomain covering number (`K = ∅` vs `N(δ, K) ≥ 1`).
  by_cases hS_top : Metric.coveringNumber (ε / 4) S = ⊤
  · rw [hS_top]
    by_cases hK_zero : (Metric.coveringNumber δ (Set.univ : Set K)).toNat = 0
    · rw [hK_zero, pow_zero]
      have hcov_zero : Metric.coveringNumber δ (Set.univ : Set K) = 0 := by
        have := ENat.natCast_toNat hK_ne_top
        rw [hK_zero, Nat.cast_zero] at this
        exact this.symm
      have huniv_empty : (Set.univ : Set K) = ∅ := Metric.coveringNumber_eq_zero.mp hcov_zero
      have hsub : Subsingleton C(K, E) := by
        refine ⟨fun f g ↦ ?_⟩
        ext x
        exact absurd (mem_univ x) (by rw [huniv_empty]; exact notMem_empty x)
      exact Metric.coveringNumber_le_one_of_ediam_le (by
        rw [Metric.ediam_le_iff]
        intro f _ g _
        rw [Subsingleton.elim f g, edist_self]
        exact bot_le)
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hK_zero
      have htop : ∀ n : ℕ, (⊤ : ℕ∞) ^ (n + 1) = ⊤ := fun n ↦ by
        induction n with
        | zero => simp
        | succ k ih => rw [pow_succ, ih]; simp
      rw [hm, htop m]
      exact le_top
  -- Step 2: Realize minimal finite covers of `K` and `S` and apply the finite-net bound.
  · obtain ⟨Aset, _, hA_fin, hA_cov, hA_card⟩ :=
      Metric.exists_set_encard_eq_coveringNumber hK_ne_top
    obtain ⟨Bset, _, hB_fin, hB_cov, hB_card⟩ :=
      Metric.exists_set_encard_eq_coveringNumber hS_top
    let A : Finset K := hA_fin.toFinset
    let B : Finset E := hB_fin.toFinset
    have hA_coe : (A : Set K) = Aset := hA_fin.coe_toFinset
    have hB_coe : (B : Set E) = Bset := hB_fin.coe_toFinset
    have hε_eq : 2 * (ε / 4) + 2 * (ε / 4) ≤ ε := by
      apply le_of_eq
      ext
      push_cast
      ring
    obtain ⟨G, hG_sub, hG_card, hG_cov⟩ :=
      arzelaAscoli_exists_finite_net_card_le ℱ S hε_eq A (by rwa [hA_coe]) B (by rwa [hB_coe])
        hS hEq
    have hA_nat : A.card = (Metric.coveringNumber δ (Set.univ : Set K)).toNat := by
      have h1 : (A.card : ℕ∞) = Metric.coveringNumber δ (Set.univ : Set K) := by
        rw [← Set.encard_coe_eq_coe_finsetCard, hA_coe, hA_card]
      rw [← h1, ENat.toNat_natCast]
    have hB_enat : (B.card : ℕ∞) = Metric.coveringNumber (ε / 4) S := by
      rw [← Set.encard_coe_eq_coe_finsetCard, hB_coe, hB_card]
    calc
      Metric.coveringNumber ε ℱ ≤ (G : Set C(K, E)).encard :=
        hG_cov.coveringNumber_le_encard hG_sub
      _ = (G.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard G
      _ ≤ ((B.card ^ A.card : ℕ) : ℕ∞) := Nat.cast_le.mpr hG_card
      _ = (B.card : ℕ∞) ^ A.card := Nat.cast_pow B.card A.card
      _ = Metric.coveringNumber (ε / 4) S ^
            (Metric.coveringNumber δ (Set.univ : Set K)).toNat := by
        rw [hB_enat, hA_nat]

/-- **Quantitative Arzelà–Ascoli Total Boundedness**: a uniformly equicontinuous family
`ℱ ⊆ C(K, E)` on a compact metric space `K` whose values all lie in a totally bounded set
`S ⊆ E` is totally bounded in `C(K, E)`. -/
theorem arzelaAscoli_totallyBounded {K E : Type*}
    [PseudoMetricSpace K] [CompactSpace K] [PseudoMetricSpace E]
    (ℱ : Set C(K, E)) (S : Set E)
    (hS_tb : TotallyBounded S)
    (hS_mem : ∀ f ∈ ℱ, ∀ x : K, f x ∈ S)
    (hEq : UniformEquicontinuous (fun f : ℱ ↦ (f.1 : K → E))) :
    TotallyBounded ℱ := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  let ε' : ℝ≥0 := ⟨ε / 2, (half_pos hε).le⟩
  have hε'_pos : 0 < ε' := half_pos hε
  have hε'_lt : (ε' : ℝ) < ε := half_lt_self hε
  let r : ℝ≥0 := ε' / 4
  have hr_pos : 0 < r := div_pos hε'_pos (by norm_num)
  obtain ⟨δ₀, hδ₀_pos, hδ₀_prop⟩ := (Metric.uniformEquicontinuous_iff.mp hEq) (r : ℝ) hr_pos
  let δ : ℝ≥0 := ⟨δ₀ / 2, (half_pos hδ₀_pos).le⟩
  have hδ_pos : 0 < δ := half_pos hδ₀_pos
  obtain ⟨Aset, _, hA_fin, hA_cov⟩ :=
    Metric.exists_finite_isCover_of_isCompact hδ_pos.ne'
      (isCompact_univ : IsCompact (Set.univ : Set K))
  obtain ⟨Bset, _, hB_fin, hB_cov⟩ :=
    Metric.exists_finite_isCover_of_totallyBounded hr_pos.ne' hS_tb
  have hε_eq : 2 * r + 2 * r ≤ ε' := by
    apply le_of_eq
    ext
    dsimp [r]
    ring
  have hEq_quant : ∀ f ∈ ℱ, ∀ x y : K, dist x y ≤ (δ : ℝ) → dist (f x) (f y) ≤ (r : ℝ) := by
    intro f hf x y hxy
    have hlt : dist x y < δ₀ := lt_of_le_of_lt hxy (half_lt_self hδ₀_pos)
    exact (hδ₀_prop x y hlt ⟨f, hf⟩).le
  obtain ⟨G, _, _, hG_cov⟩ :=
    arzelaAscoli_exists_finite_net_card_le ℱ S hε_eq
      hA_fin.toFinset (by rwa [hA_fin.coe_toFinset])
      hB_fin.toFinset (by rwa [hB_fin.coe_toFinset])
      hS_mem hEq_quant
  refine ⟨(G : Set C(K, E)), G.finite_toSet, ?_⟩
  intro f hf
  have hmem := (Metric.isCover_iff_subset_iUnion_closedBall.mp hG_cov) hf
  rcases mem_iUnion₂.mp hmem with ⟨g, hgG, hdist⟩
  rw [Metric.mem_closedBall] at hdist
  exact mem_iUnion₂.mpr ⟨g, hgG, Metric.mem_ball.mpr (hdist.trans_lt hε'_lt)⟩

/-- **Arzelà–Ascoli Relative Compactness**: on a compact pseudometric space `K` with complete
target `E`, any uniformly equicontinuous family `ℱ ⊆ C(K, E)` taking values in a totally
bounded set `S ⊆ E` has compact closure in `C(K, E)`. -/
theorem arzelaAscoli_isCompact_closure {K E : Type*}
    [PseudoMetricSpace K] [CompactSpace K] [PseudoMetricSpace E] [CompleteSpace E]
    (ℱ : Set C(K, E)) (S : Set E)
    (hS_tb : TotallyBounded S)
    (hS_mem : ∀ f ∈ ℱ, ∀ x : K, f x ∈ S)
    (hEq : UniformEquicontinuous (fun f : ℱ ↦ (f.1 : K → E))) :
    IsCompact (closure ℱ) := by
  have htb : TotallyBounded (closure ℱ) :=
    (arzelaAscoli_totallyBounded ℱ S hS_tb hS_mem hEq).closure
  exact isCompact_iff_totallyBounded_isComplete.mpr ⟨htb, isClosed_closure.isComplete⟩

/-! ### Section 7: Explicit Unit-Interval Formula and Non-Vacuity Witness -/

/-- Exact modulus of continuity of the canonical inclusion `unitInterval → ℝ`: for `0 ≤ δ`,
`modulusOfContinuity (fun x : unitInterval ↦ (x : ℝ)) δ = min 1 δ`. -/
theorem modulusOfContinuity_unitInterval_coe {δ : ℝ} (hδ : 0 ≤ δ) :
    modulusOfContinuity (fun x : unitInterval ↦ (x : ℝ)) δ = min 1 δ := by
  apply le_antisymm
  · rw [modulusOfContinuity_apply, modulusOfContinuityOn_apply]
    apply Real.sSup_le _ (le_min zero_le_one hδ)
    rintro _ ⟨p, ⟨_, _, hdist⟩, rfl⟩
    rw [max_eq_right hδ] at hdist
    have hle1 : dist (p.1 : ℝ) (p.2 : ℝ) ≤ 1 := by
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [p.1.2.1, p.1.2.2, p.2.2.1, p.2.2.2]
    exact le_min hle1 hdist
  · have hbd : Bornology.IsBounded (Set.range (fun x : unitInterval ↦ (x : ℝ))) := by
      rw [← image_univ]
      exact (isCompact_univ.image continuous_subtype_val).isBounded
    let y : unitInterval := ⟨min 1 δ, le_min zero_le_one hδ, min_le_left 1 δ⟩
    have hxy : dist (0 : unitInterval) y ≤ δ := by
      change dist (0 : ℝ) (min 1 δ) ≤ δ
      rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (le_min zero_le_one hδ)]
      exact min_le_right 1 δ
    have hval : dist ((0 : unitInterval) : ℝ) (y : ℝ) = min 1 δ := by
      change dist (0 : ℝ) (min 1 δ) = min 1 δ
      rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (le_min zero_le_one hδ)]
    rw [← hval]
    exact dist_le_modulusOfContinuity hbd hxy

private lemma isCover_quarter_Icc_zero_one :
    Metric.IsCover (1 / 4 : ℝ≥0) (Set.Icc (0 : ℝ) 1)
      (({0, 1 / 2, 1} : Finset ℝ) : Set ℝ) := by
  rw [Metric.isCover_iff_subset_iUnion_closedBall]
  intro x hx
  rcases hx with ⟨hx0, hx1⟩
  by_cases h1 : x ≤ 1 / 4
  · refine mem_iUnion₂.mpr ⟨(0 : ℝ), by simp, ?_⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hx0]
    push_cast
    linarith
  · by_cases h2 : x ≤ 3 / 4
    · refine mem_iUnion₂.mpr ⟨(1 / 2 : ℝ), by simp, ?_⟩
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      push_cast
      constructor <;> linarith
    · refine mem_iUnion₂.mpr ⟨(1 : ℝ), by simp, ?_⟩
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      push_cast
      constructor <;> linarith

private theorem arzelaAscoli_lipschitz_unitInterval_witness :
    let ℱ : Set C(unitInterval, ℝ) :=
      {f | LipschitzWith 1 f ∧ ∀ x : unitInterval, f x ∈ Set.Icc (0 : ℝ) 1}
    ℱ.Nonempty ∧
    (∃ G : Finset C(unitInterval, ℝ),
      (G : Set C(unitInterval, ℝ)) ⊆ ℱ ∧ G.card ≤ 27 ∧
        Metric.IsCover 1 ℱ (G : Set C(unitInterval, ℝ))) ∧
    Metric.coveringNumber 1 ℱ ≤ 27 ∧
    IsCompact (closure ℱ) := by
  dsimp only
  let ℱ : Set C(unitInterval, ℝ) :=
    {f | LipschitzWith 1 f ∧ ∀ x : unitInterval, f x ∈ Set.Icc (0 : ℝ) 1}
  have hne : ℱ.Nonempty := by
    refine ⟨⟨fun x ↦ (x : ℝ), continuous_subtype_val⟩, ?_, fun x ↦ x.2⟩
    exact LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp [Subtype.dist_eq]
  let a0 : unitInterval := ⟨0, by norm_num, by norm_num⟩
  let a1 : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let a2 : unitInterval := ⟨1, by norm_num, by norm_num⟩
  let A : Finset unitInterval := {a0, a1, a2}
  let B : Finset ℝ := {0, 1 / 2, 1}
  have hA : Metric.IsCover (1 / 4 : ℝ≥0) (Set.univ : Set unitInterval) (A : Set unitInterval) := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]
    intro x _
    have hmem := (Metric.isCover_iff_subset_iUnion_closedBall.mp isCover_quarter_Icc_zero_one) x.2
    rcases mem_iUnion₂.mp hmem with ⟨b, hbB, hdist⟩
    rw [Finset.mem_coe] at hbB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hbB
    rcases hbB with rfl | rfl | rfl
    · exact mem_iUnion₂.mpr ⟨a0, by simp [A], hdist⟩
    · exact mem_iUnion₂.mpr ⟨a1, by simp [A], hdist⟩
    · exact mem_iUnion₂.mpr ⟨a2, by simp [A], hdist⟩
  have hB : Metric.IsCover (1 / 4 : ℝ≥0) (Set.Icc (0 : ℝ) 1) (B : Set ℝ) :=
    isCover_quarter_Icc_zero_one
  have hA_card : A.card ≤ 3 := by
    calc
      A.card ≤ ({a1, a2} : Finset unitInterval).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({a2} : Finset unitInterval).card + 1 + 1 := by
        gcongr; exact Finset.card_insert_le _ _
      _ = 3 := by norm_num
  have hB_card : B.card ≤ 3 := by
    calc
      B.card ≤ ({1 / 2, 1} : Finset ℝ).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({1} : Finset ℝ).card + 1 + 1 := by
        gcongr; exact Finset.card_insert_le _ _
      _ = 3 := by norm_num
  have hε : 2 * (1 / 4 : ℝ≥0) + 2 * (1 / 4 : ℝ≥0) ≤ 1 := by
    apply le_of_eq; ext; push_cast; norm_num
  have hEq : ∀ f ∈ ℱ, ∀ x y : unitInterval,
      dist x y ≤ ((1 / 4 : ℝ≥0) : ℝ) → dist (f x) (f y) ≤ ((1 / 4 : ℝ≥0) : ℝ) := by
    intro f hf x y hxy
    have hlip : dist (f x) (f y) ≤ dist x y := by
      simpa using hf.1.dist_le_mul x y
    exact hlip.trans hxy
  obtain ⟨G, hG_sub, hG_card, hG_cov⟩ :=
    arzelaAscoli_exists_finite_net_card_le ℱ (Set.Icc (0 : ℝ) 1) hε A hA B hB
      (fun f hf x ↦ hf.2 x) hEq
  have hG_le_27 : G.card ≤ 27 := by
    calc
      G.card ≤ B.card ^ A.card := hG_card
      _ ≤ 3 ^ A.card := Nat.pow_le_pow_left hB_card A.card
      _ ≤ 3 ^ 3 := Nat.pow_le_pow_right (by norm_num) hA_card
      _ = 27 := by norm_num
  have hcov_le_27 : Metric.coveringNumber 1 ℱ ≤ 27 := by
    calc
      Metric.coveringNumber 1 ℱ ≤ (G : Set C(unitInterval, ℝ)).encard :=
        hG_cov.coveringNumber_le_encard hG_sub
      _ = (G.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard G
      _ ≤ (27 : ℕ∞) := by exact_mod_cast hG_le_27
  have hcomp : IsCompact (closure ℱ) := by
    refine arzelaAscoli_isCompact_closure ℱ (Set.Icc (0 : ℝ) 1)
      isCompact_Icc.totallyBounded (fun f hf x ↦ hf.2 x) ?_
    exact LipschitzWith.uniformEquicontinuous (fun f : ℱ ↦ (f.1 : unitInterval → ℝ)) 1
      (fun f ↦ f.2.1)
  exact ⟨hne, ⟨G, hG_sub, hG_le_27, hG_cov⟩, hcov_le_27, hcomp⟩

end

end PaperLib.Analysis.FunctionSpace
