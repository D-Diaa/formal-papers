module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Kleene Extremal Fixed Points on Coordinatewise Unit Cubes

This module develops the order-topological Kleene fixed-point theory for self-maps of the
coordinatewise unit cube $[0, 1]^\iota$ (`Set.Icc (0 : ι → ℝ) 1`) over an arbitrary index type
`ι`:

1. The forward and backward Kleene fixed-point candidates `ProbabilityTheory.kleeneMinFixedPt` and
   `ProbabilityTheory.kleeneMaxFixedPt` for maps `f : (ι → ℝ) → (ι → ℝ)`, defined coordinatewise
   as the supremum of `n ↦ f^[n] 0 i` and infimum of `n ↦ f^[n] 1 i`, together with evaluation
   identities at `0`-fixing maps, `1`-fixing maps, `id`, and constant `0`/`1` maps.
2. Coordinatewise boundedness of iterate ranges, unit-cube enclosure of all forward and backward
   Kleene iterates, and unit-cube membership of `ProbabilityTheory.kleeneMinFixedPt` and
   `ProbabilityTheory.kleeneMaxFixedPt` whenever `f` maps `[0, 1]^ι` into itself.
3. Monotone and antitone iterate convergence in the product topology on `ι → ℝ`, comparison
   `kleeneMinFixedPt f ≤ kleeneMaxFixedPt f`, pre-fixed and post-fixed point bounds on `[0, 1]^ι`,
   sequential fixed-point criteria, continuity-based least and greatest fixed-point
   characterizations (`IsLeast` and `IsGreatest`), order comparison across maps, and nontrivial
   strict separation witnesses.

## Main declarations

* `ProbabilityTheory.kleeneMinFixedPt`: coordinatewise supremum of forward Kleene iterates
  `f^[n] 0` for `f : (ι → ℝ) → (ι → ℝ)`.
* `ProbabilityTheory.kleeneMaxFixedPt`: coordinatewise infimum of backward Kleene iterates
  `f^[n] 1` for `f : (ι → ℝ) → (ι → ℝ)`.
* `ProbabilityTheory.tendsto_iterate_zero_kleeneMinFixedPt`,
  `ProbabilityTheory.tendsto_iterate_one_kleeneMaxFixedPt`: product-topology convergence of
  `f^[n] 0` to `kleeneMinFixedPt f` and of `f^[n] 1` to `kleeneMaxFixedPt f`.
* `ProbabilityTheory.kleeneMinFixedPt_le_of_map_le`,
  `ProbabilityTheory.le_kleeneMaxFixedPt_of_le_map`: pre-fixed and post-fixed point bounds on
  `[0, 1]^ι`.
* `ProbabilityTheory.isLeast_fixedPoints_unitCube_kleeneMinFixedPt`,
  `ProbabilityTheory.isGreatest_fixedPoints_unitCube_kleeneMaxFixedPt`: least and greatest
  fixed-point characterizations of `kleeneMinFixedPt f` and `kleeneMaxFixedPt f` on `[0, 1]^ι`
  under continuity.
* `ProbabilityTheory.kleeneMinFixedPt_mono`, `ProbabilityTheory.kleeneMaxFixedPt_mono`:
  monotonicity of extremal fixed-point candidates under pointwise dominance on `[0, 1]^ι`.
-/

public section

open Set Filter
open scoped Topology

namespace ProbabilityTheory

section Definitions

variable {ι : Type*}

/-- Forward Kleene fixed-point candidate for a map $f : \mathbb{R}^\iota \to \mathbb{R}^\iota$ on
an arbitrary index type $\iota$, defined coordinatewise by
$i \mapsto \sup \{f^{[n]}(0)_i : n \in \mathbb{N}\}$. -/
noncomputable def kleeneMinFixedPt (f : (ι → ℝ) → (ι → ℝ)) : ι → ℝ :=
  fun i ↦ sSup (Set.range fun n : ℕ ↦ f^[n] 0 i)

/-- Function-level unfolding equation for `ProbabilityTheory.kleeneMinFixedPt`. -/
lemma kleeneMinFixedPt_def (f : (ι → ℝ) → (ι → ℝ)) :
    kleeneMinFixedPt f = fun i ↦ sSup (Set.range fun n : ℕ ↦ f^[n] 0 i) := by
  rfl

/-- Coordinatewise unfolding equation for `ProbabilityTheory.kleeneMinFixedPt`. -/
lemma kleeneMinFixedPt_apply (f : (ι → ℝ) → (ι → ℝ)) (i : ι) :
    kleeneMinFixedPt f i = sSup (Set.range fun n : ℕ ↦ f^[n] 0 i) := by
  rfl

/-- Backward Kleene fixed-point candidate for a map $f : \mathbb{R}^\iota \to \mathbb{R}^\iota$ on
an arbitrary index type $\iota$, defined coordinatewise by
$i \mapsto \inf \{f^{[n]}(1)_i : n \in \mathbb{N}\}$. -/
noncomputable def kleeneMaxFixedPt (f : (ι → ℝ) → (ι → ℝ)) : ι → ℝ :=
  fun i ↦ sInf (Set.range fun n : ℕ ↦ f^[n] 1 i)

/-- Function-level unfolding equation for `ProbabilityTheory.kleeneMaxFixedPt`. -/
lemma kleeneMaxFixedPt_def (f : (ι → ℝ) → (ι → ℝ)) :
    kleeneMaxFixedPt f = fun i ↦ sInf (Set.range fun n : ℕ ↦ f^[n] 1 i) := by
  rfl

/-- Coordinatewise unfolding equation for `ProbabilityTheory.kleeneMaxFixedPt`. -/
lemma kleeneMaxFixedPt_apply (f : (ι → ℝ) → (ι → ℝ)) (i : ι) :
    kleeneMaxFixedPt f i = sInf (Set.range fun n : ℕ ↦ f^[n] 1 i) := by
  rfl

/-- If $f(0) = 0$, then every forward Kleene iterate equals $0$ and `kleeneMinFixedPt f = 0`. -/
theorem kleeneMinFixedPt_eq_zero_of_map_zero {f : (ι → ℝ) → (ι → ℝ)} (hf0 : f 0 = 0) :
    kleeneMinFixedPt f = 0 := by
  ext i
  rw [kleeneMinFixedPt_apply, Pi.zero_apply]
  have hconst : (fun n : ℕ ↦ f^[n] 0 i) = fun _ : ℕ ↦ (0 : ℝ) := by
    ext n
    rw [Function.iterate_fixed hf0 n, Pi.zero_apply]
  rw [hconst, Set.range_const, csSup_singleton]

/-- If $f(1) = 1$, then every backward Kleene iterate equals $1$ and `kleeneMaxFixedPt f = 1`. -/
theorem kleeneMaxFixedPt_eq_one_of_map_one {f : (ι → ℝ) → (ι → ℝ)} (hf1 : f 1 = 1) :
    kleeneMaxFixedPt f = 1 := by
  ext i
  rw [kleeneMaxFixedPt_apply, Pi.one_apply]
  have hconst : (fun n : ℕ ↦ f^[n] 1 i) = fun _ : ℕ ↦ (1 : ℝ) := by
    ext n
    rw [Function.iterate_fixed hf1 n, Pi.one_apply]
  rw [hconst, Set.range_const, csInf_singleton]

/-- The forward Kleene fixed-point candidate of the identity map on $\mathbb{R}^\iota$ is $0$. -/
@[simp, grind =]
lemma kleeneMinFixedPt_id : kleeneMinFixedPt (id : (ι → ℝ) → (ι → ℝ)) = 0 :=
  kleeneMinFixedPt_eq_zero_of_map_zero rfl

/-- The backward Kleene fixed-point candidate of the identity map on $\mathbb{R}^\iota$ is $1$. -/
@[simp, grind =]
lemma kleeneMaxFixedPt_id : kleeneMaxFixedPt (id : (ι → ℝ) → (ι → ℝ)) = 1 :=
  kleeneMaxFixedPt_eq_one_of_map_one rfl

/-- The forward Kleene fixed-point candidate of the constant-zero map on $\mathbb{R}^\iota$ is
$0$. -/
@[simp, grind =]
lemma kleeneMinFixedPt_const_zero : kleeneMinFixedPt (fun _ : ι → ℝ ↦ (0 : ι → ℝ)) = 0 :=
  kleeneMinFixedPt_eq_zero_of_map_zero rfl

/-- The backward Kleene fixed-point candidate of the constant-one map on $\mathbb{R}^\iota$ is
$1$. -/
@[simp, grind =]
lemma kleeneMaxFixedPt_const_one : kleeneMaxFixedPt (fun _ : ι → ℝ ↦ (1 : ι → ℝ)) = 1 :=
  kleeneMaxFixedPt_eq_one_of_map_one rfl

end Definitions

section UnitCubeEnclosure

variable {ι : Type*}

/-- If $f : \mathbb{R}^\iota \to \mathbb{R}^\iota$ maps $[0, 1]^\iota$ into itself, then every
forward Kleene iterate $f^{[n]}(0)$ lies in $[0, 1]^\iota$. -/
theorem iterate_zero_mem_Icc {f : (ι → ℝ) → (ι → ℝ)}
    (hmaps : MapsTo f (Icc (0 : ι → ℝ) 1) (Icc (0 : ι → ℝ) 1)) (n : ℕ) :
    f^[n] 0 ∈ Icc (0 : ι → ℝ) 1 := by
  induction n with
  | zero => exact ⟨le_rfl, fun _ ↦ zero_le_one⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hmaps ih

/-- If $f : \mathbb{R}^\iota \to \mathbb{R}^\iota$ maps $[0, 1]^\iota$ into itself, then every
backward Kleene iterate $f^{[n]}(1)$ lies in $[0, 1]^\iota$. -/
theorem iterate_one_mem_Icc {f : (ι → ℝ) → (ι → ℝ)}
    (hmaps : MapsTo f (Icc (0 : ι → ℝ) 1) (Icc (0 : ι → ℝ) 1)) (n : ℕ) :
    f^[n] 1 ∈ Icc (0 : ι → ℝ) 1 := by
  induction n with
  | zero => exact ⟨fun _ ↦ zero_le_one, le_rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hmaps ih

/-- If $f : \mathbb{R}^\iota \to \mathbb{R}^\iota$ maps $[0, 1]^\iota$ into itself, then $1$ is an
upper bound for the $i$-th forward iterate range $\{f^{[n]}(0)_i : n \in \mathbb{N}\}$. -/
theorem one_mem_upperBounds_range_iterate_zero {f : (ι → ℝ) → (ι → ℝ)}
    (hmaps : MapsTo f (Icc (0 : ι → ℝ) 1) (Icc (0 : ι → ℝ) 1)) (i : ι) :
    (1 : ℝ) ∈ upperBounds (Set.range fun n : ℕ ↦ f^[n] 0 i) := by
  rintro y ⟨n, rfl⟩
  exact (iterate_zero_mem_Icc hmaps n).2 i

/-- If $f : \mathbb{R}^\iota \to \mathbb{R}^\iota$ maps $[0, 1]^\iota$ into itself, then $0$ is a
lower bound for the $i$-th forward iterate range $\{f^{[n]}(0)_i : n \in \mathbb{N}\}$. -/
theorem zero_mem_lowerBounds_range_iterate_zero {f : (ι → ℝ) → (ι → ℝ)}
    (hmaps : MapsTo f (Icc (0 : ι → ℝ) 1) (Icc (0 : ι → ℝ) 1)) (i : ι) :
    (0 : ℝ) ∈ lowerBounds (Set.range fun n : ℕ ↦ f^[n] 0 i) := by
  rintro y ⟨n, rfl⟩
  exact (iterate_zero_mem_Icc hmaps n).1 i

/-- If $f : \mathbb{R}^\iota \to \mathbb{R}^\iota$ maps $[0, 1]^\iota$ into itself, then $1$ is an
upper bound for the $i$-th backward iterate range $\{f^{[n]}(1)_i : n \in \mathbb{N}\}$. -/
theorem one_mem_upperBounds_range_iterate_one {f : (ι → ℝ) → (ι → ℝ)}
    (hmaps : MapsTo f (Icc (0 : ι → ℝ) 1) (Icc (0 : ι → ℝ) 1)) (i : ι) :
    (1 : ℝ) ∈ upperBounds (Set.range fun n : ℕ ↦ f^[n] 1 i) := by
  rintro y ⟨n, rfl⟩
  exact (iterate_one_mem_Icc hmaps n).2 i

/-- If $f : \mathbb{R}^\iota \to \mathbb{R}^\iota$ maps $[0, 1]^\iota$ into itself, then $0$ is a
lower bound for the $i$-th backward iterate range $\{f^{[n]}(1)_i : n \in \mathbb{N}\}$. -/
theorem zero_mem_lowerBounds_range_iterate_one {f : (ι → ℝ) → (ι → ℝ)}
    (hmaps : MapsTo f (Icc (0 : ι → ℝ) 1) (Icc (0 : ι → ℝ) 1)) (i : ι) :
    (0 : ℝ) ∈ lowerBounds (Set.range fun n : ℕ ↦ f^[n] 1 i) := by
  rintro y ⟨n, rfl⟩
  exact (iterate_one_mem_Icc hmaps n).1 i

/-- If $f : \mathbb{R}^\iota \to \mathbb{R}^\iota$ maps $[0, 1]^\iota$ into itself, then for every
coordinate $i \in \iota$ the forward iterate range $\{f^{[n]}(0)_i : n \in \mathbb{N}\}$ is bounded
above. -/
theorem bddAbove_range_iterate_zero {f : (ι → ℝ) → (ι → ℝ)}
    (hmaps : MapsTo f (Icc (0 : ι → ℝ) 1) (Icc (0 : ι → ℝ) 1)) (i : ι) :
    BddAbove (Set.range fun n : ℕ ↦ f^[n] 0 i) :=
  ⟨1, one_mem_upperBounds_range_iterate_zero hmaps i⟩

/-- If $f : \mathbb{R}^\iota \to \mathbb{R}^\iota$ maps $[0, 1]^\iota$ into itself, then for every
coordinate $i \in \iota$ the forward iterate range $\{f^{[n]}(0)_i : n \in \mathbb{N}\}$ is bounded
below. -/
theorem bddBelow_range_iterate_zero {f : (ι → ℝ) → (ι → ℝ)}
    (hmaps : MapsTo f (Icc (0 : ι → ℝ) 1) (Icc (0 : ι → ℝ) 1)) (i : ι) :
    BddBelow (Set.range fun n : ℕ ↦ f^[n] 0 i) :=
  ⟨0, zero_mem_lowerBounds_range_iterate_zero hmaps i⟩

/-- If $f : \mathbb{R}^\iota \to \mathbb{R}^\iota$ maps $[0, 1]^\iota$ into itself, then for every
coordinate $i \in \iota$ the backward iterate range $\{f^{[n]}(1)_i : n \in \mathbb{N}\}$ is
bounded above. -/
theorem bddAbove_range_iterate_one {f : (ι → ℝ) → (ι → ℝ)}
    (hmaps : MapsTo f (Icc (0 : ι → ℝ) 1) (Icc (0 : ι → ℝ) 1)) (i : ι) :
    BddAbove (Set.range fun n : ℕ ↦ f^[n] 1 i) :=
  ⟨1, one_mem_upperBounds_range_iterate_one hmaps i⟩

/-- If $f : \mathbb{R}^\iota \to \mathbb{R}^\iota$ maps $[0, 1]^\iota$ into itself, then for every
coordinate $i \in \iota$ the backward iterate range $\{f^{[n]}(1)_i : n \in \mathbb{N}\}$ is
bounded below. -/
theorem bddBelow_range_iterate_one {f : (ι → ℝ) → (ι → ℝ)}
    (hmaps : MapsTo f (Icc (0 : ι → ℝ) 1) (Icc (0 : ι → ℝ) 1)) (i : ι) :
    BddBelow (Set.range fun n : ℕ ↦ f^[n] 1 i) :=
  ⟨0, zero_mem_lowerBounds_range_iterate_one hmaps i⟩

/-- If $f : \mathbb{R}^\iota \to \mathbb{R}^\iota$ maps $[0, 1]^\iota$ into itself, then every
forward Kleene iterate $f^{[n]}(0)$ is bounded above coordinatewise by `kleeneMinFixedPt f`. -/
theorem iterate_zero_le_kleeneMinFixedPt {f : (ι → ℝ) → (ι → ℝ)}
    (hmaps : MapsTo f (Icc (0 : ι → ℝ) 1) (Icc (0 : ι → ℝ) 1)) (n : ℕ) :
    f^[n] 0 ≤ kleeneMinFixedPt f := fun i ↦
  le_csSup (bddAbove_range_iterate_zero hmaps i) ⟨n, rfl⟩

/-- If $f : \mathbb{R}^\iota \to \mathbb{R}^\iota$ maps $[0, 1]^\iota$ into itself, then
`kleeneMaxFixedPt f` is bounded above coordinatewise by every backward Kleene iterate
$f^{[n]}(1)$. -/
theorem kleeneMaxFixedPt_le_iterate_one {f : (ι → ℝ) → (ι → ℝ)}
    (hmaps : MapsTo f (Icc (0 : ι → ℝ) 1) (Icc (0 : ι → ℝ) 1)) (n : ℕ) :
    kleeneMaxFixedPt f ≤ f^[n] 1 := fun i ↦
  csInf_le (bddBelow_range_iterate_one hmaps i) ⟨n, rfl⟩

/-- If $f : \mathbb{R}^\iota \to \mathbb{R}^\iota$ maps $[0, 1]^\iota$ into itself, then
`kleeneMinFixedPt f` lies in $[0, 1]^\iota$. -/
theorem kleeneMinFixedPt_mem_Icc {f : (ι → ℝ) → (ι → ℝ)}
    (hmaps : MapsTo f (Icc (0 : ι → ℝ) 1) (Icc (0 : ι → ℝ) 1)) :
    kleeneMinFixedPt f ∈ Icc (0 : ι → ℝ) 1 := by
  refine ⟨iterate_zero_le_kleeneMinFixedPt hmaps 0, fun i ↦ ?_⟩
  rw [kleeneMinFixedPt_apply]
  exact csSup_le (Set.range_nonempty _) (one_mem_upperBounds_range_iterate_zero hmaps i)

/-- If $f : \mathbb{R}^\iota \to \mathbb{R}^\iota$ maps $[0, 1]^\iota$ into itself, then
`kleeneMaxFixedPt f` lies in $[0, 1]^\iota$. -/
theorem kleeneMaxFixedPt_mem_Icc {f : (ι → ℝ) → (ι → ℝ)}
    (hmaps : MapsTo f (Icc (0 : ι → ℝ) 1) (Icc (0 : ι → ℝ) 1)) :
    kleeneMaxFixedPt f ∈ Icc (0 : ι → ℝ) 1 := by
  refine ⟨fun i ↦ ?_, kleeneMaxFixedPt_le_iterate_one hmaps 0⟩
  rw [kleeneMaxFixedPt_apply]
  exact le_csInf (Set.range_nonempty _) (zero_mem_lowerBounds_range_iterate_one hmaps i)

/-- If $f : \mathbb{R}^\iota \to \mathbb{R}^\iota$ maps $[0, 1]^\iota$ into itself, then
`0 ≤ kleeneMinFixedPt f`. -/
theorem kleeneMinFixedPt_nonneg {f : (ι → ℝ) → (ι → ℝ)}
    (hmaps : MapsTo f (Icc (0 : ι → ℝ) 1) (Icc (0 : ι → ℝ) 1)) :
    0 ≤ kleeneMinFixedPt f :=
  (kleeneMinFixedPt_mem_Icc hmaps).1

/-- If $f : \mathbb{R}^\iota \to \mathbb{R}^\iota$ maps $[0, 1]^\iota$ into itself, then
`kleeneMinFixedPt f ≤ 1`. -/
theorem kleeneMinFixedPt_le_one {f : (ι → ℝ) → (ι → ℝ)}
    (hmaps : MapsTo f (Icc (0 : ι → ℝ) 1) (Icc (0 : ι → ℝ) 1)) :
    kleeneMinFixedPt f ≤ 1 :=
  (kleeneMinFixedPt_mem_Icc hmaps).2

/-- If $f : \mathbb{R}^\iota \to \mathbb{R}^\iota$ maps $[0, 1]^\iota$ into itself, then
`0 ≤ kleeneMaxFixedPt f`. -/
theorem kleeneMaxFixedPt_nonneg {f : (ι → ℝ) → (ι → ℝ)}
    (hmaps : MapsTo f (Icc (0 : ι → ℝ) 1) (Icc (0 : ι → ℝ) 1)) :
    0 ≤ kleeneMaxFixedPt f :=
  (kleeneMaxFixedPt_mem_Icc hmaps).1

/-- If $f : \mathbb{R}^\iota \to \mathbb{R}^\iota$ maps $[0, 1]^\iota$ into itself, then
`kleeneMaxFixedPt f ≤ 1`. -/
theorem kleeneMaxFixedPt_le_one {f : (ι → ℝ) → (ι → ℝ)}
    (hmaps : MapsTo f (Icc (0 : ι → ℝ) 1) (Icc (0 : ι → ℝ) 1)) :
    kleeneMaxFixedPt f ≤ 1 :=
  (kleeneMaxFixedPt_mem_Icc hmaps).2

end UnitCubeEnclosure

section MonotoneConvergenceAndExtremalFixedPoints

variable {ι : Type*}

/-- If $f : \mathbb{R}^\iota \to \mathbb{R}^\iota$ maps $[0, 1]^\iota$ into itself and is monotone
on $[0, 1]^\iota$, then the forward Kleene iterate sequence $n \mapsto f^{[n]}(0)$ is monotone. -/
theorem monotone_iterate_zero_of_monotoneOn_unitCube {f : (ι → ℝ) → (ι → ℝ)}
    (hmaps : MapsTo f (Icc (0 : ι → ℝ) 1) (Icc (0 : ι → ℝ) 1))
    (hmono : MonotoneOn f (Icc (0 : ι → ℝ) 1)) :
    Monotone (fun n : ℕ ↦ f^[n] 0) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  induction n with
  | zero =>
    simpa using (iterate_zero_mem_Icc hmaps 1).1
  | succ n ih =>
    have hmem : f (f^[n] 0) ∈ Icc (0 : ι → ℝ) 1 := hmaps (iterate_zero_mem_Icc hmaps n)
    rw [Function.iterate_succ_apply' f (n + 1) 0, Function.iterate_succ_apply' f n 0]
    rw [Function.iterate_succ_apply' f n 0] at ih
    exact hmono (iterate_zero_mem_Icc hmaps n) hmem ih

/-- If $f : \mathbb{R}^\iota \to \mathbb{R}^\iota$ maps $[0, 1]^\iota$ into itself and is monotone
on $[0, 1]^\iota$, then the backward Kleene iterate sequence $n \mapsto f^{[n]}(1)$ is antitone. -/
theorem antitone_iterate_one_of_monotoneOn_unitCube {f : (ι → ℝ) → (ι → ℝ)}
    (hmaps : MapsTo f (Icc (0 : ι → ℝ) 1) (Icc (0 : ι → ℝ) 1))
    (hmono : MonotoneOn f (Icc (0 : ι → ℝ) 1)) :
    Antitone (fun n : ℕ ↦ f^[n] 1) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  induction n with
  | zero =>
    simpa using (iterate_one_mem_Icc hmaps 1).2
  | succ n ih =>
    have hmem : f (f^[n] 1) ∈ Icc (0 : ι → ℝ) 1 := hmaps (iterate_one_mem_Icc hmaps n)
    rw [Function.iterate_succ_apply' f (n + 1) 1, Function.iterate_succ_apply' f n 1]
    rw [Function.iterate_succ_apply' f n 1] at ih
    exact hmono hmem (iterate_one_mem_Icc hmaps n) ih

/-- If $f : \mathbb{R}^\iota \to \mathbb{R}^\iota$ maps $[0, 1]^\iota$ into itself and is monotone
on $[0, 1]^\iota$, then $f^{[n]}(0)$ converges to `kleeneMinFixedPt f` in the product topology as
$n \to \infty$. -/
theorem tendsto_iterate_zero_kleeneMinFixedPt {f : (ι → ℝ) → (ι → ℝ)}
    (hmaps : MapsTo f (Icc (0 : ι → ℝ) 1) (Icc (0 : ι → ℝ) 1))
    (hmono : MonotoneOn f (Icc (0 : ι → ℝ) 1)) :
    Tendsto (fun n : ℕ ↦ f^[n] 0) atTop (𝓝 (kleeneMinFixedPt f)) := by
  rw [tendsto_pi_nhds]
  intro i
  have hm : Monotone (fun n : ℕ ↦ f^[n] 0 i) :=
    fun m n hmn ↦ monotone_iterate_zero_of_monotoneOn_unitCube hmaps hmono hmn i
  exact tendsto_atTop_isLUB hm
    (isLUB_csSup (Set.range_nonempty _) (bddAbove_range_iterate_zero hmaps i))

/-- If $f : \mathbb{R}^\iota \to \mathbb{R}^\iota$ maps $[0, 1]^\iota$ into itself and is monotone
on $[0, 1]^\iota$, then $f^{[n]}(1)$ converges to `kleeneMaxFixedPt f` in the product topology as
$n \to \infty$. -/
theorem tendsto_iterate_one_kleeneMaxFixedPt {f : (ι → ℝ) → (ι → ℝ)}
    (hmaps : MapsTo f (Icc (0 : ι → ℝ) 1) (Icc (0 : ι → ℝ) 1))
    (hmono : MonotoneOn f (Icc (0 : ι → ℝ) 1)) :
    Tendsto (fun n : ℕ ↦ f^[n] 1) atTop (𝓝 (kleeneMaxFixedPt f)) := by
  rw [tendsto_pi_nhds]
  intro i
  have ha : Antitone (fun n : ℕ ↦ f^[n] 1 i) :=
    fun m n hmn ↦ antitone_iterate_one_of_monotoneOn_unitCube hmaps hmono hmn i
  exact tendsto_atTop_isGLB ha
    (isGLB_csInf (Set.range_nonempty _) (bddBelow_range_iterate_one hmaps i))

/-- If $f : \mathbb{R}^\iota \to \mathbb{R}^\iota$ maps $[0, 1]^\iota$ into itself and is monotone
on $[0, 1]^\iota$, then `kleeneMinFixedPt f ≤ kleeneMaxFixedPt f`. -/
theorem kleeneMinFixedPt_le_kleeneMaxFixedPt {f : (ι → ℝ) → (ι → ℝ)}
    (hmaps : MapsTo f (Icc (0 : ι → ℝ) 1) (Icc (0 : ι → ℝ) 1))
    (hmono : MonotoneOn f (Icc (0 : ι → ℝ) 1)) :
    kleeneMinFixedPt f ≤ kleeneMaxFixedPt f := by
  have hle : ∀ n : ℕ, f^[n] 0 ≤ f^[n] 1 := by
    intro n
    induction n with
    | zero => exact fun _ ↦ zero_le_one
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hmono (iterate_zero_mem_Icc hmaps n) (iterate_one_mem_Icc hmaps n) ih
  exact le_of_tendsto_of_tendsto (tendsto_iterate_zero_kleeneMinFixedPt hmaps hmono)
    (tendsto_iterate_one_kleeneMaxFixedPt hmaps hmono) (Eventually.of_forall hle)

/-- If $f : \mathbb{R}^\iota \to \mathbb{R}^\iota$ maps $[0, 1]^\iota$ into itself and is monotone
on $[0, 1]^\iota$, then `kleeneMinFixedPt f ≤ x` for every pre-fixed point $x \in [0, 1]^\iota$
satisfying $f(x) \le x$. -/
theorem kleeneMinFixedPt_le_of_map_le {f : (ι → ℝ) → (ι → ℝ)}
    (hmaps : MapsTo f (Icc (0 : ι → ℝ) 1) (Icc (0 : ι → ℝ) 1))
    (hmono : MonotoneOn f (Icc (0 : ι → ℝ) 1))
    {x : ι → ℝ} (hx : x ∈ Icc (0 : ι → ℝ) 1) (hfx : f x ≤ x) :
    kleeneMinFixedPt f ≤ x := by
  have hiter : ∀ n : ℕ, f^[n] 0 ≤ x := by
    intro n
    induction n with
    | zero => exact hx.1
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (hmono (iterate_zero_mem_Icc hmaps n) hx ih).trans hfx
  intro i
  rw [kleeneMinFixedPt_apply]
  exact csSup_le (Set.range_nonempty _) (by rintro y ⟨n, rfl⟩; exact hiter n i)

/-- If $f : \mathbb{R}^\iota \to \mathbb{R}^\iota$ maps $[0, 1]^\iota$ into itself and is monotone
on $[0, 1]^\iota$, then `x ≤ kleeneMaxFixedPt f` for every post-fixed point $x \in [0, 1]^\iota$
satisfying $x \le f(x)$. -/
theorem le_kleeneMaxFixedPt_of_le_map {f : (ι → ℝ) → (ι → ℝ)}
    (hmaps : MapsTo f (Icc (0 : ι → ℝ) 1) (Icc (0 : ι → ℝ) 1))
    (hmono : MonotoneOn f (Icc (0 : ι → ℝ) 1))
    {x : ι → ℝ} (hx : x ∈ Icc (0 : ι → ℝ) 1) (hxf : x ≤ f x) :
    x ≤ kleeneMaxFixedPt f := by
  have hiter : ∀ n : ℕ, x ≤ f^[n] 1 := by
    intro n
    induction n with
    | zero => exact hx.2
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hxf.trans (hmono hx (iterate_one_mem_Icc hmaps n) ih)
  intro i
  rw [kleeneMaxFixedPt_apply]
  exact le_csInf (Set.range_nonempty _) (by rintro y ⟨n, rfl⟩; exact hiter n i)

/-- If $f : \mathbb{R}^\iota \to \mathbb{R}^\iota$ maps $[0, 1]^\iota$ into itself, is monotone on
$[0, 1]^\iota$, and satisfies $f(f^{[n]}(0)) \to f(x_*)$ as $n \to \infty$ for
$x_* =$ `kleeneMinFixedPt f`, then `f (kleeneMinFixedPt f) = kleeneMinFixedPt f`. -/
theorem kleeneMinFixedPt_fixed_of_tendsto {f : (ι → ℝ) → (ι → ℝ)}
    (hmaps : MapsTo f (Icc (0 : ι → ℝ) 1) (Icc (0 : ι → ℝ) 1))
    (hmono : MonotoneOn f (Icc (0 : ι → ℝ) 1))
    (hftend : Tendsto (fun n : ℕ ↦ f (f^[n] 0)) atTop (𝓝 (f (kleeneMinFixedPt f)))) :
    f (kleeneMinFixedPt f) = kleeneMinFixedPt f := by
  have htend := tendsto_iterate_zero_kleeneMinFixedPt hmaps hmono
  have hshift : Tendsto (fun n : ℕ ↦ f (f^[n] 0)) atTop (𝓝 (kleeneMinFixedPt f)) := by
    simpa only [Function.iterate_succ_apply'] using (tendsto_add_atTop_iff_nat 1).mpr htend
  exact tendsto_nhds_unique hftend hshift

/-- If $f : \mathbb{R}^\iota \to \mathbb{R}^\iota$ maps $[0, 1]^\iota$ into itself, is monotone on
$[0, 1]^\iota$, and satisfies $f(f^{[n]}(1)) \to f(x^*)$ as $n \to \infty$ for
$x^* =$ `kleeneMaxFixedPt f`, then `f (kleeneMaxFixedPt f) = kleeneMaxFixedPt f`. -/
theorem kleeneMaxFixedPt_fixed_of_tendsto {f : (ι → ℝ) → (ι → ℝ)}
    (hmaps : MapsTo f (Icc (0 : ι → ℝ) 1) (Icc (0 : ι → ℝ) 1))
    (hmono : MonotoneOn f (Icc (0 : ι → ℝ) 1))
    (hftend : Tendsto (fun n : ℕ ↦ f (f^[n] 1)) atTop (𝓝 (f (kleeneMaxFixedPt f)))) :
    f (kleeneMaxFixedPt f) = kleeneMaxFixedPt f := by
  have htend := tendsto_iterate_one_kleeneMaxFixedPt hmaps hmono
  have hshift : Tendsto (fun n : ℕ ↦ f (f^[n] 1)) atTop (𝓝 (kleeneMaxFixedPt f)) := by
    simpa only [Function.iterate_succ_apply'] using (tendsto_add_atTop_iff_nat 1).mpr htend
  exact tendsto_nhds_unique hftend hshift

/-- If $f : \mathbb{R}^\iota \to \mathbb{R}^\iota$ maps $[0, 1]^\iota$ into itself, is monotone on
$[0, 1]^\iota$, and is continuous on $[0, 1]^\iota$, then `kleeneMinFixedPt f` is a fixed point of
$f$. -/
theorem kleeneMinFixedPt_fixed {f : (ι → ℝ) → (ι → ℝ)}
    (hmaps : MapsTo f (Icc (0 : ι → ℝ) 1) (Icc (0 : ι → ℝ) 1))
    (hmono : MonotoneOn f (Icc (0 : ι → ℝ) 1))
    (hcont : ContinuousOn f (Icc (0 : ι → ℝ) 1)) :
    f (kleeneMinFixedPt f) = kleeneMinFixedPt f := by
  have htend := tendsto_iterate_zero_kleeneMinFixedPt hmaps hmono
  have hmem := kleeneMinFixedPt_mem_Icc hmaps
  have htend_within :
      Tendsto (fun n : ℕ ↦ f^[n] 0) atTop (𝓝[Icc (0 : ι → ℝ) 1] (kleeneMinFixedPt f)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
      (Eventually.of_forall fun n ↦ iterate_zero_mem_Icc hmaps n)
  exact kleeneMinFixedPt_fixed_of_tendsto hmaps hmono
    ((hcont (kleeneMinFixedPt f) hmem).tendsto.comp htend_within)

/-- If $f : \mathbb{R}^\iota \to \mathbb{R}^\iota$ maps $[0, 1]^\iota$ into itself, is monotone on
$[0, 1]^\iota$, and is continuous on $[0, 1]^\iota$, then `kleeneMaxFixedPt f` is a fixed point of
$f$. -/
theorem kleeneMaxFixedPt_fixed {f : (ι → ℝ) → (ι → ℝ)}
    (hmaps : MapsTo f (Icc (0 : ι → ℝ) 1) (Icc (0 : ι → ℝ) 1))
    (hmono : MonotoneOn f (Icc (0 : ι → ℝ) 1))
    (hcont : ContinuousOn f (Icc (0 : ι → ℝ) 1)) :
    f (kleeneMaxFixedPt f) = kleeneMaxFixedPt f := by
  have htend := tendsto_iterate_one_kleeneMaxFixedPt hmaps hmono
  have hmem := kleeneMaxFixedPt_mem_Icc hmaps
  have htend_within :
      Tendsto (fun n : ℕ ↦ f^[n] 1) atTop (𝓝[Icc (0 : ι → ℝ) 1] (kleeneMaxFixedPt f)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
      (Eventually.of_forall fun n ↦ iterate_one_mem_Icc hmaps n)
  exact kleeneMaxFixedPt_fixed_of_tendsto hmaps hmono
    ((hcont (kleeneMaxFixedPt f) hmem).tendsto.comp htend_within)

/-- If $f : \mathbb{R}^\iota \to \mathbb{R}^\iota$ maps $[0, 1]^\iota$ into itself, is monotone on
$[0, 1]^\iota$, and is continuous on $[0, 1]^\iota$, then `kleeneMinFixedPt f` is the least fixed
point of $f$ in $[0, 1]^\iota$. -/
theorem isLeast_fixedPoints_unitCube_kleeneMinFixedPt {f : (ι → ℝ) → (ι → ℝ)}
    (hmaps : MapsTo f (Icc (0 : ι → ℝ) 1) (Icc (0 : ι → ℝ) 1))
    (hmono : MonotoneOn f (Icc (0 : ι → ℝ) 1))
    (hcont : ContinuousOn f (Icc (0 : ι → ℝ) 1)) :
    IsLeast {x : ι → ℝ | x ∈ Icc (0 : ι → ℝ) 1 ∧ f x = x} (kleeneMinFixedPt f) :=
  ⟨⟨kleeneMinFixedPt_mem_Icc hmaps, kleeneMinFixedPt_fixed hmaps hmono hcont⟩,
    fun _ ⟨hx, hfx⟩ ↦ kleeneMinFixedPt_le_of_map_le hmaps hmono hx hfx.le⟩

/-- If $f : \mathbb{R}^\iota \to \mathbb{R}^\iota$ maps $[0, 1]^\iota$ into itself, is monotone on
$[0, 1]^\iota$, and is continuous on $[0, 1]^\iota$, then `kleeneMaxFixedPt f` is the greatest
fixed point of $f$ in $[0, 1]^\iota$. -/
theorem isGreatest_fixedPoints_unitCube_kleeneMaxFixedPt {f : (ι → ℝ) → (ι → ℝ)}
    (hmaps : MapsTo f (Icc (0 : ι → ℝ) 1) (Icc (0 : ι → ℝ) 1))
    (hmono : MonotoneOn f (Icc (0 : ι → ℝ) 1))
    (hcont : ContinuousOn f (Icc (0 : ι → ℝ) 1)) :
    IsGreatest {x : ι → ℝ | x ∈ Icc (0 : ι → ℝ) 1 ∧ f x = x} (kleeneMaxFixedPt f) :=
  ⟨⟨kleeneMaxFixedPt_mem_Icc hmaps, kleeneMaxFixedPt_fixed hmaps hmono hcont⟩,
    fun _ ⟨hx, hfx⟩ ↦ le_kleeneMaxFixedPt_of_le_map hmaps hmono hx hfx.ge⟩

end MonotoneConvergenceAndExtremalFixedPoints

section ComparisonAndWitnesses

variable {ι : Type*}

/-- If $f, g : \mathbb{R}^\iota \to \mathbb{R}^\iota$ map $[0, 1]^\iota$ into itself, $f$ is
monotone on $[0, 1]^\iota$, and $f(x) \le g(x)$ for all $x \in [0, 1]^\iota$, then
`kleeneMinFixedPt f ≤ kleeneMinFixedPt g`. -/
theorem kleeneMinFixedPt_mono {f g : (ι → ℝ) → (ι → ℝ)}
    (hf_maps : MapsTo f (Icc (0 : ι → ℝ) 1) (Icc (0 : ι → ℝ) 1))
    (hg_maps : MapsTo g (Icc (0 : ι → ℝ) 1) (Icc (0 : ι → ℝ) 1))
    (hf_mono : MonotoneOn f (Icc (0 : ι → ℝ) 1))
    (hfg : ∀ x ∈ Icc (0 : ι → ℝ) 1, f x ≤ g x) :
    kleeneMinFixedPt f ≤ kleeneMinFixedPt g := by
  have hiter : ∀ n : ℕ, f^[n] 0 ≤ g^[n] 0 := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (hf_mono (iterate_zero_mem_Icc hf_maps n) (iterate_zero_mem_Icc hg_maps n) ih).trans
        (hfg (g^[n] 0) (iterate_zero_mem_Icc hg_maps n))
  intro i
  rw [kleeneMinFixedPt_apply]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro y ⟨n, rfl⟩
  exact (hiter n i).trans (iterate_zero_le_kleeneMinFixedPt hg_maps n i)

/-- If $f, g : \mathbb{R}^\iota \to \mathbb{R}^\iota$ map $[0, 1]^\iota$ into itself, $g$ is
monotone on $[0, 1]^\iota$, and $f(x) \le g(x)$ for all $x \in [0, 1]^\iota$, then
`kleeneMaxFixedPt f ≤ kleeneMaxFixedPt g`. -/
theorem kleeneMaxFixedPt_mono {f g : (ι → ℝ) → (ι → ℝ)}
    (hf_maps : MapsTo f (Icc (0 : ι → ℝ) 1) (Icc (0 : ι → ℝ) 1))
    (hg_maps : MapsTo g (Icc (0 : ι → ℝ) 1) (Icc (0 : ι → ℝ) 1))
    (hg_mono : MonotoneOn g (Icc (0 : ι → ℝ) 1))
    (hfg : ∀ x ∈ Icc (0 : ι → ℝ) 1, f x ≤ g x) :
    kleeneMaxFixedPt f ≤ kleeneMaxFixedPt g := by
  have hiter : ∀ n : ℕ, f^[n] 1 ≤ g^[n] 1 := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (hfg (f^[n] 1) (iterate_one_mem_Icc hf_maps n)).trans
        (hg_mono (iterate_one_mem_Icc hf_maps n) (iterate_one_mem_Icc hg_maps n) ih)
  intro i
  rw [kleeneMaxFixedPt_apply]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro y ⟨n, rfl⟩
  exact (kleeneMaxFixedPt_le_iterate_one hf_maps n i).trans (hiter n i)

/-- On any nonempty index type $\iota$, the forward and backward Kleene fixed-point candidates of
the identity map on $\mathbb{R}^\iota$ are distinct ($0 \ne 1$). -/
theorem kleeneMinFixedPt_id_ne_kleeneMaxFixedPt_id [Nonempty ι] :
    kleeneMinFixedPt (id : (ι → ℝ) → (ι → ℝ)) ≠
      kleeneMaxFixedPt (id : (ι → ℝ) → (ι → ℝ)) := by
  rw [kleeneMinFixedPt_id, kleeneMaxFixedPt_id]
  exact zero_ne_one

/-- On the two-coordinate space $\mathbb{R}^{\mathrm{Fin}\,2}$, there exists a continuous monotone
self-map of the unit cube $[0, 1]^{\mathrm{Fin}\,2}$ whose least fixed point `kleeneMinFixedPt f` is
strictly less than its greatest fixed point `kleeneMaxFixedPt f`. -/
theorem exists_nontrivial_kleeneMinFixedPt_lt_kleeneMaxFixedPt :
    ∃ f : (Fin 2 → ℝ) → (Fin 2 → ℝ),
      MapsTo f (Icc (0 : Fin 2 → ℝ) 1) (Icc (0 : Fin 2 → ℝ) 1) ∧
      MonotoneOn f (Icc (0 : Fin 2 → ℝ) 1) ∧
      ContinuousOn f (Icc (0 : Fin 2 → ℝ) 1) ∧
      kleeneMinFixedPt f < kleeneMaxFixedPt f := by
  refine ⟨id, mapsTo_id _, monotoneOn_id, continuousOn_id, ?_⟩
  rw [kleeneMinFixedPt_id, kleeneMaxFixedPt_id]
  exact Pi.lt_def.mpr ⟨fun _ ↦ zero_le_one, 0, zero_lt_one⟩

end ComparisonAndWitnesses

end ProbabilityTheory
