/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

import PaperLib.GroupTheory.Hyperbolic.InvolutionCayleyTreeGeod.CayleyTreeGeodesic
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Compact Ultrametric Cantor Visual Boundary of Regular Involution Cayley Trees

This module constructs and characterizes the visual boundary `∂T_I` of the regular involution
Cayley tree `T_I` of the universal Coxeter group `W_I = *_{i ∈ I} (ℤ/2ℤ)` under standard Lean
axioms:

1. **Infinite stutter-free rays and visual ultrametric**:
   `PaperLib.GroupTheory.Hyperbolic.InvolutionTreeRay` models points of `∂T_I` as sequences
   `r : ℕ → I` with `r n ≠ r (n + 1)`, equipped with the first disagreement index `firstDiff`
   (agreeing with `PiNat.firstDiff`) and the Gromov visual ultrametric
   `visualDist r₁ r₂ = (2 : ℝ)⁻¹ ^ (firstDiff h)` for `r₁ ≠ r₂`.
2. **Closed Cantor embedding and degree-two sharpness**: proves that `InvolutionTreeRay.toFun` is
   a closed topological embedding (in fact an isometry for `PiNat.metricSpace`) into `ℕ → I` with
   the discrete topology on `I`. Consequently `InvolutionTreeRay I` is always totally separated and
   totally disconnected (via `IsUltrametricDist`), compact whenever `[Finite I]`, and perfect (no
   isolated points) whenever `I` contains at least `3` distinct elements, while
   `Nat.card (InvolutionTreeRay (Fin 2)) = 2`
   (`PaperLib.GroupTheory.Hyperbolic.involutionTree_visualBoundary_cantorMetric`).

## Main definitions

* `PaperLib.GroupTheory.Hyperbolic.InvolutionTreeRay`: infinite stutter-free geodesic rays from `1`
  in `T_I`.
* `PaperLib.GroupTheory.Hyperbolic.InvolutionTreeRay.alternating`: alternating ray on two distinct
  generators.
* `PaperLib.GroupTheory.Hyperbolic.InvolutionTreeRay.firstDiff`: first index where two distinct
  rays disagree.
* `PaperLib.GroupTheory.Hyperbolic.InvolutionTreeRay.visualDist`: visual ultrametric distance on
  `InvolutionTreeRay I`.
* `PaperLib.GroupTheory.Hyperbolic.InvolutionTreeRay.instMetricSpace`,
  `PaperLib.GroupTheory.Hyperbolic.InvolutionTreeRay.instIsUltrametricDist`,
  `PaperLib.GroupTheory.Hyperbolic.InvolutionTreeRay.instCompactSpace`: metric, ultrametric, and
  compactness instances on `InvolutionTreeRay I`.

## Main results

* `PaperLib.GroupTheory.Hyperbolic.InvolutionTreeRay.firstDiff_eq_iff`,
  `PaperLib.GroupTheory.Hyperbolic.InvolutionTreeRay.min_firstDiff_le`: characterization and
  ultrametric inequality for the first disagreement index.
* `PaperLib.GroupTheory.Hyperbolic.InvolutionTreeRay.visualDist_ultrametric`,
  `PaperLib.GroupTheory.Hyperbolic.InvolutionTreeRay.dist_lt_pow_iff`: ultrametric inequality and
  prefix-agreement characterization of visual metric balls.
* `PaperLib.GroupTheory.Hyperbolic.InvolutionTreeRay.isClosedEmbedding_toFun`,
  `PaperLib.GroupTheory.Hyperbolic.InvolutionTreeRay.isClosedEmbedding_toFun_of_discrete`,
  `PaperLib.GroupTheory.Hyperbolic.InvolutionTreeRay.continuous_toFun`: closed topological
  embedding and continuity into `ℕ → I` with discrete `I`.
* `PaperLib.GroupTheory.Hyperbolic.InvolutionTreeRay.no_isolated_points_of_three_distinct`,
  `PaperLib.GroupTheory.Hyperbolic.involutionTree_visualBoundary_cantorMetric`: compact ultrametric
  Cantor space theorem for `|I| ≥ 3` and degree-two sharpness `|∂T_{Fin 2}| = 2`.

## References

* M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature* (1999),
  Springer-Verlag, Berlin, Chapters II.8 and III.H, ISBN 978-3-540-64324-1.
* [A. S. Kechris, *Classical Descriptive Set Theory*][kechris1995] (1995), Graduate Texts in
  Mathematics 156, Springer-Verlag, New York, Sections 2.D and 7.A, ISBN 0-387-94374-9,
  MR1321597, doi:10.1007/978-1-4612-4190-4.

## Tags

universal Coxeter group, Cayley tree, visual boundary, ultrametric, Cantor space
-/

public section

namespace PaperLib.GroupTheory.Hyperbolic

universe u

/-! ### 1. Infinite Stutter-Free Rays and Visual Ultrametric -/

section VisualBoundary

/-- Infinite stutter-free ray starting at the identity vertex `1` of `T_I`, representing a point of
the visual boundary `∂T_I`. -/
structure InvolutionTreeRay (I : Type u) where
  /-- Sequence of generator letters along the infinite geodesic ray. -/
  toFun : ℕ → I
  /-- Adjacent letters along the ray are distinct. -/
  step_ne : ∀ n : ℕ, toFun n ≠ toFun (n + 1)

namespace InvolutionTreeRay

/-- Extensionality for `InvolutionTreeRay`: two rays agree iff their generator sequences agree. -/
@[ext]
theorem ext {I : Type u} {r₁ r₂ : InvolutionTreeRay I} (h : ∀ n, r₁.toFun n = r₂.toFun n) :
    r₁ = r₂ := by
  cases r₁; cases r₂; simp only [mk.injEq]; exact funext h

/-- The underlying sequence map `InvolutionTreeRay.toFun` is injective. -/
theorem toFun_injective {I : Type u} : Function.Injective (toFun (I := I)) :=
  fun _ _ h ↦ ext (congrFun h)

/-- Canonical alternating ray `a, b, a, b, ...` determined by two distinct generators `a ≠ b`. -/
def alternating {I : Type u} {a b : I} (hab : a ≠ b) : InvolutionTreeRay I where
  toFun n := if Even n then a else b
  step_ne n := by
    by_cases hn : Even n
    · simp [hn, Nat.even_add_one, hab]
    · simp [hn, Nat.even_add_one, hab.symm]

/-- Evaluation of `InvolutionTreeRay.alternating` at index `n`. -/
theorem alternating_toFun {I : Type u} {a b : I} (hab : a ≠ b) (n : ℕ) :
    (alternating hab).toFun n = if Even n then a else b := by rfl

/-- At even indices, `InvolutionTreeRay.alternating hab` takes value `a`. -/
@[simp]
theorem alternating_toFun_of_even {I : Type u} {a b : I} (hab : a ≠ b) {n : ℕ} (hn : Even n) :
    (alternating hab).toFun n = a := by
  simp [alternating_toFun, hn]

/-- At odd indices, `InvolutionTreeRay.alternating hab` takes value `b`. -/
@[simp]
theorem alternating_toFun_of_odd {I : Type u} {a b : I} (hab : a ≠ b) {n : ℕ} (hn : ¬ Even n) :
    (alternating hab).toFun n = b := by
  simp [alternating_toFun, hn]

/-- When `I` is a subsingleton, no infinite stutter-free ray exists. -/
instance instIsEmpty_of_subsingleton (I : Type u) [Subsingleton I] :
    IsEmpty (InvolutionTreeRay I) :=
  ⟨fun r ↦ r.step_ne 0 (Subsingleton.elim _ _)⟩

/-- When `I` is nontrivial, `InvolutionTreeRay I` is inhabited by alternating two distinct
generators. -/
instance instNonempty_of_nontrivial (I : Type u) [Nontrivial I] :
    Nonempty (InvolutionTreeRay I) :=
  let ⟨_, _, hab⟩ := exists_pair_ne I
  ⟨alternating hab⟩

/-- First index where two distinct rays disagree (exact Gromov product `(r₁ | r₂)_1`). -/
noncomputable def firstDiff {I : Type u} {r₁ r₂ : InvolutionTreeRay I} (h : r₁ ≠ r₂) : ℕ := by
  classical
  exact Nat.find (show ∃ n, r₁.toFun n ≠ r₂.toFun n by
    by_contra hall; push Not at hall; exact h (ext hall))

private lemma firstDiff_eq_piNat {I : Type u} {r₁ r₂ : InvolutionTreeRay I} (h : r₁ ≠ r₂) :
    firstDiff h = PiNat.firstDiff r₁.toFun r₂.toFun := by
  classical
  have hfun : r₁.toFun ≠ r₂.toFun := toFun_injective.ne h
  rw [firstDiff, PiNat.firstDiff_def, dite_eq_left hfun]

/-- Two distinct rays agree at every index strictly below `firstDiff h`. -/
theorem toFun_eq_of_lt_firstDiff {I : Type u} {r₁ r₂ : InvolutionTreeRay I} (h : r₁ ≠ r₂)
    {k : ℕ} (hk : k < firstDiff h) : r₁.toFun k = r₂.toFun k := by
  rw [firstDiff_eq_piNat h] at hk
  exact PiNat.apply_eq_of_lt_firstDiff hk

/-- Two distinct rays disagree at index `firstDiff h`. -/
theorem toFun_firstDiff_ne {I : Type u} {r₁ r₂ : InvolutionTreeRay I} (h : r₁ ≠ r₂) :
    r₁.toFun (firstDiff h) ≠ r₂.toFun (firstDiff h) := by
  rw [firstDiff_eq_piNat h]
  exact PiNat.apply_firstDiff_ne (toFun_injective.ne h)

/-- Complete specification of `firstDiff h`: the rays disagree at `firstDiff h` and agree at all
strictly smaller indices. -/
theorem firstDiff_spec {I : Type u} {r₁ r₂ : InvolutionTreeRay I} (h : r₁ ≠ r₂) :
    r₁.toFun (firstDiff h) ≠ r₂.toFun (firstDiff h) ∧
      ∀ k < firstDiff h, r₁.toFun k = r₂.toFun k :=
  ⟨toFun_firstDiff_ne h, fun _ hk ↦ toFun_eq_of_lt_firstDiff h hk⟩

/-- Uniqueness characterization of `firstDiff h`: `firstDiff h = n` iff the rays disagree at `n`
and agree on all strictly smaller indices. -/
theorem firstDiff_eq_iff {I : Type u} {r₁ r₂ : InvolutionTreeRay I} (h : r₁ ≠ r₂) (n : ℕ) :
    firstDiff h = n ↔ r₁.toFun n ≠ r₂.toFun n ∧ ∀ k < n, r₁.toFun k = r₂.toFun k := by
  classical
  refine ⟨fun hn ↦ hn ▸ firstDiff_spec h, fun ⟨hne, hlt⟩ ↦ ?_⟩
  refine le_antisymm (Nat.find_min' _ hne) ?_
  by_contra hlt'
  exact toFun_firstDiff_ne h (hlt _ (Nat.lt_of_not_ge hlt'))

/-- Symmetry of the first disagreement index between two distinct rays. -/
theorem firstDiff_symm {I : Type u} {r₁ r₂ : InvolutionTreeRay I} (h : r₁ ≠ r₂) :
    firstDiff h.symm = firstDiff h := by
  rw [firstDiff_eq_piNat h.symm, firstDiff_eq_piNat h, PiNat.firstDiff_comm]

/-- Ultrametric inequality for first disagreement indices of three pairwise distinct rays. -/
theorem min_firstDiff_le {I : Type u} {r₁ r₂ r₃ : InvolutionTreeRay I}
    (h₁₂ : r₁ ≠ r₂) (h₂₃ : r₂ ≠ r₃) (h₁₃ : r₁ ≠ r₃) :
    min (firstDiff h₁₂) (firstDiff h₂₃) ≤ firstDiff h₁₃ := by
  rw [firstDiff_eq_piNat h₁₂, firstDiff_eq_piNat h₂₃, firstDiff_eq_piNat h₁₃]
  exact PiNat.min_firstDiff_le r₁.toFun r₂.toFun r₃.toFun (toFun_injective.ne h₁₃)

/-- Visual ultrametric distance on `InvolutionTreeRay I`: `0` on the diagonal and
`(2 : ℝ)⁻¹ ^ (firstDiff h)` for `r₁ ≠ r₂`. -/
noncomputable def visualDist {I : Type u} (r₁ r₂ : InvolutionTreeRay I) : ℝ :=
  let _ := Classical.propDecidable (r₁ = r₂)
  if h : r₁ = r₂ then 0 else ((2 : ℝ)⁻¹) ^ (firstDiff h)

/-- Definitional unfolding of `visualDist`. -/
theorem visualDist_def {I : Type u} (r₁ r₂ : InvolutionTreeRay I) :
    visualDist r₁ r₂ =
      let _ := Classical.propDecidable (r₁ = r₂)
      if h : r₁ = r₂ then 0 else ((2 : ℝ)⁻¹) ^ (firstDiff h) := by rfl

/-- The visual distance from a ray to itself is `0`. -/
@[simp]
theorem visualDist_self {I : Type u} (r : InvolutionTreeRay I) : visualDist r r = 0 := by
  simp [visualDist]

/-- Visual distance between two distinct rays equals `(2 : ℝ)⁻¹ ^ (firstDiff h)`. -/
theorem visualDist_of_ne {I : Type u} {r₁ r₂ : InvolutionTreeRay I} (h : r₁ ≠ r₂) :
    visualDist r₁ r₂ = ((2 : ℝ)⁻¹) ^ (firstDiff h) := by
  simp [visualDist, h]

/-- The visual distance is nonnegative. -/
theorem visualDist_nonneg {I : Type u} (r₁ r₂ : InvolutionTreeRay I) : 0 ≤ visualDist r₁ r₂ := by
  by_cases h : r₁ = r₂
  · rw [h, visualDist_self]
  · rw [visualDist_of_ne h]; positivity

/-- Distinct rays have strictly positive visual distance. -/
theorem visualDist_pos_of_ne {I : Type u} {r₁ r₂ : InvolutionTreeRay I} (h : r₁ ≠ r₂) :
    0 < visualDist r₁ r₂ := by
  rw [visualDist_of_ne h]; positivity

/-- Visual distance vanishes if and only if the two rays are equal. -/
@[simp]
theorem visualDist_eq_zero_iff {I : Type u} (r₁ r₂ : InvolutionTreeRay I) :
    visualDist r₁ r₂ = 0 ↔ r₁ = r₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ visualDist_self r₁⟩
  by_contra hne
  exact (visualDist_pos_of_ne hne).ne' h

/-- Visual distance is bounded above by `1`. -/
theorem visualDist_le_one {I : Type u} (r₁ r₂ : InvolutionTreeRay I) : visualDist r₁ r₂ ≤ 1 := by
  by_cases h : r₁ = r₂
  · rw [h, visualDist_self]; exact zero_le_one
  · rw [visualDist_of_ne h]
    exact pow_le_one₀ (by norm_num) (by norm_num)

/-- Symmetry of the visual distance. -/
theorem visualDist_symm {I : Type u} (r₁ r₂ : InvolutionTreeRay I) :
    visualDist r₁ r₂ = visualDist r₂ r₁ := by
  by_cases h : r₁ = r₂
  · subst h; rfl
  · rw [visualDist_of_ne h, visualDist_of_ne (Ne.symm h), firstDiff_symm]

/-- Strong triangle (ultrametric) inequality for `visualDist`. -/
theorem visualDist_ultrametric {I : Type u} (r₁ r₂ r₃ : InvolutionTreeRay I) :
    visualDist r₁ r₃ ≤ max (visualDist r₁ r₂) (visualDist r₂ r₃) := by
  by_cases h₁₃ : r₁ = r₃
  · rw [h₁₃, visualDist_self]; exact le_max_of_le_left (visualDist_nonneg _ _)
  · by_cases h₁₂ : r₁ = r₂
    · subst h₁₂; exact le_max_right _ _
    · by_cases h₂₃ : r₂ = r₃
      · subst h₂₃; exact le_max_left _ _
      · rw [visualDist_of_ne h₁₃, visualDist_of_ne h₁₂, visualDist_of_ne h₂₃]
        have hmin := min_firstDiff_le h₁₂ h₂₃ h₁₃
        rcases le_total (firstDiff h₁₂) (firstDiff h₂₃) with hle | hle
        · rw [min_eq_left hle] at hmin
          exact le_max_of_le_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hmin)
        · rw [min_eq_right hle] at hmin
          exact le_max_of_le_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hmin)

/-- Canonical visual metric space structure on `InvolutionTreeRay I` with `dist = visualDist`. -/
noncomputable instance instMetricSpace (I : Type u) : MetricSpace (InvolutionTreeRay I) where
  dist := visualDist
  dist_self := visualDist_self
  dist_comm := visualDist_symm
  dist_triangle x y z :=
    (visualDist_ultrametric x y z).trans (max_le (le_add_of_nonneg_right (visualDist_nonneg y z))
      (le_add_of_nonneg_left (visualDist_nonneg x y)))
  eq_of_dist_eq_zero {x y} h := (visualDist_eq_zero_iff x y).mp h

/-- The visual metric on `InvolutionTreeRay I` is an ultrametric (automatically yielding
`TotallySeparatedSpace` and `TotallyDisconnectedSpace`). -/
instance instIsUltrametricDist (I : Type u) : IsUltrametricDist (InvolutionTreeRay I) :=
  ⟨visualDist_ultrametric⟩

/-- Two rays lie within visual distance `(2 : ℝ)⁻¹ ^ N` iff they agree on all indices `k ≤ N`. -/
theorem dist_lt_pow_iff {I : Type u} (r₁ r₂ : InvolutionTreeRay I) (N : ℕ) :
    dist r₁ r₂ < ((2 : ℝ)⁻¹) ^ N ↔ ∀ k ≤ N, r₁.toFun k = r₂.toFun k := by
  by_cases h : r₁ = r₂
  · subst h; simp
  · change visualDist r₁ r₂ < _ ↔ _; rw [visualDist_of_ne h]
    refine ⟨fun hlt k hk ↦ toFun_eq_of_lt_firstDiff h (lt_of_le_of_lt hk (by
        by_contra hle; push Not at hle
        exact not_le_of_gt hlt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hle))),
      fun hall ↦ pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by
        by_contra hle; push Not at hle; exact toFun_firstDiff_ne h (hall _ hle))⟩

/-! ### 2. Closed Cantor Embedding and Degree-Two Sharpness -/

/-- Evaluating a ray to its generator sequence `ℕ → I` (with discrete topology on `I`) is a closed
topological embedding. -/
theorem isClosedEmbedding_toFun (I : Type u) :
    @Topology.IsClosedEmbedding (InvolutionTreeRay I) (ℕ → I) inferInstance
      (@Pi.topologicalSpace ℕ (fun _ ↦ I) (fun _ ↦ ⊥)) InvolutionTreeRay.toFun := by
  let _ : TopologicalSpace I := ⊥
  have _ : DiscreteTopology I := ⟨rfl⟩
  let _ : MetricSpace (ℕ → I) := PiNat.metricSpace
  have hisom : Isometry (InvolutionTreeRay.toFun (I := I)) := by
    refine Isometry.of_dist_eq fun r₁ r₂ ↦ ?_
    by_cases h : r₁ = r₂
    · subst h; simp
    · have hfun : r₁.toFun ≠ r₂.toFun := toFun_injective.ne h
      change @dist (ℕ → I) PiNat.metricSpace.toDist r₁.toFun r₂.toFun = visualDist r₁ r₂
      rw [PiNat.dist_eq_of_ne hfun, visualDist_of_ne h, firstDiff_eq_piNat h, one_div]
  have hclosed : IsClosed (Set.range (InvolutionTreeRay.toFun (I := I))) := by
    rw [show Set.range (InvolutionTreeRay.toFun (I := I)) =
        ⋂ n : ℕ, (fun f : ℕ → I ↦ (f n, f (n + 1))) ⁻¹' ({p : I × I | p.1 = p.2}ᶜ) by
      ext f
      simp only [Set.mem_range, Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff,
        Set.mem_ofPred_eq]
      exact ⟨fun ⟨r, hr⟩ n ↦ hr ▸ r.step_ne n, fun hf ↦ ⟨⟨f, hf⟩, rfl⟩⟩]
    exact isClosed_iInter fun n ↦ (isClosed_compl_iff.mpr (isOpen_discrete _)).preimage
      ((continuous_apply n).prodMk (continuous_apply (n + 1)))
  exact ⟨hisom.isEmbedding, hclosed⟩

/-- When `I` carries the discrete topology, `InvolutionTreeRay.toFun` is a closed embedding
into `ℕ → I`. -/
theorem isClosedEmbedding_toFun_of_discrete {I : Type u} [t : TopologicalSpace I]
    [DiscreteTopology I] :
    Topology.IsClosedEmbedding (toFun (I := I)) := by
  have ht : t = ⊥ := DiscreteTopology.eq_bot
  clear ‹DiscreteTopology I›
  subst ht
  exact isClosedEmbedding_toFun I

/-- When `I` carries the discrete topology, `InvolutionTreeRay.toFun` is continuous. -/
@[fun_prop]
theorem continuous_toFun {I : Type u} [TopologicalSpace I] [DiscreteTopology I] :
    Continuous (toFun (I := I)) :=
  isClosedEmbedding_toFun_of_discrete.continuous

/-- For any finite generator alphabet `I`, the visual boundary `InvolutionTreeRay I` is compact. -/
instance instCompactSpace (I : Type u) [Finite I] : CompactSpace (InvolutionTreeRay I) := by
  let _ : TopologicalSpace I := ⊥
  have _ : DiscreteTopology I := ⟨rfl⟩
  have _ : CompactSpace I := Finite.compactSpace
  exact (isClosedEmbedding_toFun I).compactSpace

private lemma exists_ne_pair {I : Type u} {a b c : I} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (u v : I) : ∃ x : I, x ≠ u ∧ x ≠ v := by
  by_cases ha1 : a = u
  · by_cases hb2 : b = v
    · exact ⟨c, ha1 ▸ hac.symm, hb2 ▸ hbc.symm⟩
    · exact ⟨b, ha1 ▸ hab.symm, hb2⟩
  · by_cases ha2 : a = v
    · by_cases hb1 : b = u
      · exact ⟨c, hb1 ▸ hbc.symm, ha2 ▸ hac.symm⟩
      · exact ⟨b, hb1, ha2 ▸ hab.symm⟩
    · exact ⟨a, ha1, ha2⟩

/-- Whenever `I` contains at least three distinct generators, `InvolutionTreeRay I` has no isolated
points. -/
theorem no_isolated_points_of_three_distinct {I : Type u} {a b c : I}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (r : InvolutionTreeRay I) (ε : ℝ) (hε : 0 < ε) :
    ∃ r' : InvolutionTreeRay I, r' ≠ r ∧ dist r' r < ε := by
  classical
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (show ((2 : ℝ)⁻¹) < 1 by norm_num)
  obtain ⟨x, hxN, hxN1⟩ := exists_ne_pair hab hbc hac (r.toFun N) (r.toFun (N + 1))
  let y : I := if x = a then b else a
  have hxy : y ≠ x := by
    dsimp only [y]; split_ifs with hxa <;> [exact hxa ▸ hab.symm; exact Ne.symm hxa]
  let tail : InvolutionTreeRay I := alternating hxy
  let f : ℕ → I := fun k ↦
    if k ≤ N then r.toFun k else if k = N + 1 then x else tail.toFun (k - (N + 2))
  have hf_step : ∀ k : ℕ, f k ≠ f (k + 1) := fun k ↦ by
    by_cases hk : k < N
    · simp [f, hk.le, hk, r.step_ne k]
    · by_cases hkN : k = N
      · subst hkN; simp [f, hxN.symm]
      · by_cases hkN1 : k = N + 1
        · subst hkN1
          simp only [f, show ¬ N + 1 ≤ N by omega, show ¬ N + 2 ≤ N by omega,
            show N + 2 ≠ N + 1 by omega, ↓reduceIte, Nat.sub_self, tail,
            alternating_toFun_of_even _ Even.zero]
          exact hxy.symm
        · simp only [f, show ¬ k ≤ N by omega, show ¬ k + 1 ≤ N by omega,
            show k ≠ N + 1 by omega, show k + 1 ≠ N + 1 by omega, ↓reduceIte,
            show k + 1 - (N + 2) = k - (N + 2) + 1 by omega]
          exact tail.step_ne (k - (N + 2))
  let r' : InvolutionTreeRay I := ⟨f, hf_step⟩
  have hne : r' ≠ r := fun heq ↦
    hxN1 (by simpa [r', f, show ¬ N + 1 ≤ N by omega] using
      congrArg (fun q : InvolutionTreeRay I ↦ q.toFun (N + 1)) heq)
  exact ⟨r', hne, lt_trans ((dist_lt_pow_iff r' r N).mpr fun k hk ↦ by simp [r', f, hk]) hN⟩

end InvolutionTreeRay

/-- **Compact Ultrametric Cantor Visual Boundary Theorem (`∂T_I`)**:
for any finite alphabet `I` with at least `3` distinct elements, `InvolutionTreeRay I` is a
nonempty compact totally disconnected ultrametric space with no isolated points (a Cantor metric
space), while for `I = Fin 2` the visual boundary has cardinality `2` (isolated points). -/
theorem involutionTree_visualBoundary_cantorMetric {I : Type u} [Finite I] {a b c : I}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    Nonempty (InvolutionTreeRay I) ∧ CompactSpace (InvolutionTreeRay I) ∧
      TotallyDisconnectedSpace (InvolutionTreeRay I) ∧ IsUltrametricDist (InvolutionTreeRay I) ∧
      (∀ (r : InvolutionTreeRay I) (ε : ℝ), 0 < ε →
        ∃ r' : InvolutionTreeRay I, r' ≠ r ∧ dist r' r < ε) ∧
      Nat.card (InvolutionTreeRay (Fin 2)) = 2 := by
  have hne : Nonempty (InvolutionTreeRay I) := ⟨InvolutionTreeRay.alternating hab⟩
  have hcard2 : Nat.card (InvolutionTreeRay (Fin 2)) = 2 := by
    let rayFin2 : Fin 2 → InvolutionTreeRay (Fin 2) := fun i ↦
      InvolutionTreeRay.alternating (a := i) (b := 1 - i) (by fin_cases i <;> decide)
    let e : InvolutionTreeRay (Fin 2) ≃ Fin 2 :=
      { toFun := fun r ↦ r.toFun 0
        invFun := rayFin2
        left_inv := fun r ↦ by
          apply InvolutionTreeRay.ext; intro n
          have hstep : ∀ x y : Fin 2, x ≠ y → y = 1 - x := by decide
          have hinv : ∀ x : Fin 2, 1 - (1 - x) = x := by decide
          induction n with
          | zero => simp [rayFin2]
          | succ n ih =>
            have h1 := hstep _ _ (r.step_ne n)
            by_cases hn : Even n
            · have hn1 : ¬ Even (n + 1) := by simpa [Nat.even_add_one] using hn
              simp only [rayFin2, InvolutionTreeRay.alternating_toFun_of_odd _ hn1,
                InvolutionTreeRay.alternating_toFun_of_even _ hn] at ih ⊢
              rw [h1, ← ih]
            · have hn1 : Even (n + 1) := Nat.even_add_one.mpr hn
              simp only [rayFin2, InvolutionTreeRay.alternating_toFun_of_even _ hn1,
                InvolutionTreeRay.alternating_toFun_of_odd _ hn] at ih ⊢
              rw [h1, ← ih]; exact (hinv _).symm
        right_inv := fun i ↦ by simp [rayFin2] }
    rw [Nat.card_congr e, Nat.card_fin]
  exact ⟨hne, inferInstance, inferInstance, inferInstance,
    InvolutionTreeRay.no_isolated_points_of_three_distinct hab hbc hac, hcard2⟩

/-! ### 3. Concrete Non-Vacuity and Sharpness Witnesses on `T₃`, `T₂`, and `T₁` -/

section Witness

open GroupTheory.InvolutionCoxeterTree GroupTheory.InvolutionCoxeterTree.UniversalCoxeterWord

-- Non-vacuity witness on `T₃` and `T₂`: vertex degree `3`, `d(s₀, s₁ s₂) = 3`, reflection
-- displacement `(1, 0)` for `s₀`, hyperbolic translation length `(2, 2)` for `s₀ s₁`,
-- `|∂T₂| = 2`, and `IsEmpty (∂T₁)`.
example :
    Nat.card ((involutionCayleyGraph (Fin 3)).neighborSet 1) = 3 ∧
      (involutionCayleyGraph (Fin 3)).dist (of 0) (of 1 * of 2) = 3 ∧
      vertexTranslationLength (of (0 : Fin 3)) = 1 ∧
      geometricTranslationLength (of (0 : Fin 3)) = 0 ∧
      vertexTranslationLength (of (0 : Fin 3) * of 1) = 2 ∧
      geometricTranslationLength (of (0 : Fin 3) * of 1) = 2 ∧
      Nat.card (InvolutionTreeRay (Fin 2)) = 2 ∧
      IsEmpty (InvolutionTreeRay (Fin 1)) := by
  have hdeg := involutionCayleyGraph_card_neighborSet (I := Fin 3) 1
  rw [Fintype.card_fin] at hdeg
  have hdist : (involutionCayleyGraph (Fin 3)).dist (of 0) (of 1 * of 2) = 3 := by
    rw [involutionCayleyGraph_dist, length_def, toList_mul, toList_inv, toList_of, toList_mul,
      toList_of, toList_of]; decide
  have hs0_v : vertexTranslationLength (of (0 : Fin 3)) = 1 ∧
      geometricTranslationLength (of (0 : Fin 3)) = 0 := by
    rcases cyclicallyReduced_translationLength_axis (of (0 : Fin 3)) with
      ⟨h1, _⟩ | ⟨_, _, hv, hg, _⟩ | ⟨hnf, _⟩
    · exact absurd h1 (of_ne_one 0)
    · exact ⟨hv, hg⟩
    · exact absurd ((isOfFinOrder_iff_sq_eq_one (of 0)).mpr (of_sq 0)) hnf
  have h01_list : (of (0 : Fin 3) * of 1).toList = [0, 1] := by
    rw [toList_mul, toList_of, toList_of]; decide
  have h01_len : (of (0 : Fin 3) * of 1).length = 2 := by rw [length_def, h01_list]; rfl
  have h01_cyc : (of (0 : Fin 3) * of 1).IsCyclicallyReduced :=
    isCyclicallyReduced_of_head_ne_getLast (by rw [h01_list]; simp) (by simp [h01_list])
  have h01_inf : ¬ IsOfFinOrder (of (0 : Fin 3) * of 1) :=
    not_isOfFinOrder_of_isCyclicallyReduced_two_le h01_cyc (by omega)
  have hv : vertexTranslationLength (of (0 : Fin 3) * of 1) = 2 := by
    rw [vertexTranslationLength_def]
    refine le_antisymm
      (Nat.sInf_le ⟨1, by simp [vertexDisplacement_def, h01_len]⟩)
      (le_csInf ⟨2, 1, by simp [vertexDisplacement_def, h01_len]⟩ fun d ⟨x, hx⟩ ↦ by
        rw [← hx, vertexDisplacement_def]
        have hge := length_le_conj_of_isCyclicallyReduced h01_cyc (by omega) x
        omega)
  have hg : geometricTranslationLength (of (0 : Fin 3) * of 1) = 2 := by
    rcases cyclicallyReduced_translationLength_axis (of (0 : Fin 3) * of 1) with
      ⟨h1, _⟩ | ⟨hfin, _⟩ | ⟨_, _, c, _, _, _, _, hvc, hgc, _⟩
    · exfalso; rw [h1, length_one] at h01_len; omega
    · exact absurd hfin h01_inf
    · omega
  have hcantor := involutionTree_visualBoundary_cantorMetric
    (a := (0 : Fin 3)) (b := 1) (c := 2) (by decide) (by decide) (by decide)
  exact ⟨hdeg, hdist, hs0_v.1, hs0_v.2, hv, hg, hcantor.2.2.2.2.2, inferInstance⟩

end Witness

end VisualBoundary

end PaperLib.GroupTheory.Hyperbolic
