/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.MetricSpace.LipschitzSeminorm
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Uniform Density of Lipschitz Functions on Compact Metric Spaces

This module establishes the compact-domain unital `ℝ`-subalgebra structure of real-valued
Lipschitz continuous maps (reusing `Metric.IsLipschitz` from
`PaperLib.Topology.MetricSpace.LipschitzSeminorm`) and proves Georganopoulos's theorem (1967)
that real-valued Lipschitz functions are uniformly dense in `C(X, ℝ)` on every compact metric space
`X`, together with McShane-extended uniform approximation on compact subsets of arbitrary metric
spaces and a global non-compactness counterexample on `ℝ`.

## Main definitions

* `ContinuousMap.lipschitzSubmodule`: the `ℝ`-submodule of `Metric.IsLipschitz` maps in `C(X, ℝ)`
  on a pseudometric space `X`.
* `ContinuousMap.lipschitzSubalgebra`: the unital `ℝ`-subalgebra of `Metric.IsLipschitz` maps in
  `C(X, ℝ)` on a compact pseudometric space `X`.

## Main results

* `ContinuousMap.isLipschitz_mul`: compact-domain product closure for `Metric.IsLipschitz` maps in
  `C(X, ℝ)`.
* `ContinuousMap.separatesPoints_lipschitzSubalgebra`,
  `ContinuousMap.lipschitzSubalgebra_topologicalClosure_eq_top`: point separation and uniform
  density of `ContinuousMap.lipschitzSubalgebra` in `C(X, ℝ)` via the Stone–Weierstrass theorem.
* `ContinuousMap.exists_lipschitzWith_norm_sub_lt`,
  `ContinuousMap.exists_tendstoUniformly_lipschitzWith`: `ε`-supremum-norm and sequential uniform
  approximation by globally Lipschitz maps on compact metric spaces.
* `IsCompact.exists_lipschitzOnWith_abs_sub_lt`,
  `IsCompact.exists_tendstoUniformlyOn_lipschitzOnWith`: global Lipschitz uniform approximation on
  compact subsets of arbitrary metric spaces via McShane extension.
* `ContinuousMap.not_exists_lipschitzWith_abs_sub_sq_le_one`,
  `ContinuousMap.not_exists_tendstoUniformly_lipschitzWith_sq_real`: failure of global uniform
  Lipschitz approximation for `x ↦ x ^ 2` on non-compact `ℝ`.

## References

* G. Georganopoulos, "Sur l'approximation des fonctions continues par des fonctions
  lipschitziennes", *C. R. Acad. Sci. Paris Sér. A* **264** (1967), 319–321.
* E. J. McShane, "Extension of range of functions", *Bull. Amer. Math. Soc.* **40** (1934),
  837–842, `doi:10.1090/s0002-9904-1934-05978-0`.
* M. H. Stone, "Applications of the theory of Boolean rings to general topology", *Trans. Amer.
  Math. Soc.* **41** (1937), 375–481, `doi:10.1090/s0002-9947-1937-1501905-7`.
* J. Heinonen, *Lectures on Analysis on Metric Spaces*, Springer, 2001,
  `doi:10.1007/978-1-4613-0131-8`.
* R. Engelking, *General Topology*, Heldermann Verlag, Berlin, 1989, ISBN `3-88538-006-4`.

## Tags

Lipschitz functions, Stone-Weierstrass theorem, Georganopoulos theorem, uniform approximation,
McShane extension
-/

public section

open Filter Set
open scoped NNReal Topology

private lemma inv_nat_add_one_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ((n : ℝ) + 1)⁻¹ < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [inv_lt_comm₀ (by positivity) hε]
  linarith [show (N : ℝ) ≤ n from Nat.cast_le.mpr hn]

namespace ContinuousMap

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

variable (X) in
/-- The `ℝ`-submodule of globally Lipschitz real-valued continuous maps on `X`. -/
def lipschitzSubmodule : Submodule ℝ C(X, ℝ) where
  carrier := {f : C(X, ℝ) | Metric.IsLipschitz (f : X → ℝ)}
  zero_mem' := Metric.isLipschitz_zero
  add_mem' hf hg := by
    rw [Set.mem_ofPred_eq, ContinuousMap.coe_add]
    exact hf.add hg
  smul_mem' c {f} hf := by
    rw [Set.mem_ofPred_eq, ContinuousMap.coe_smul]
    exact hf.smul c

/-- A continuous map `f : C(X, ℝ)` belongs to `lipschitzSubmodule X` iff it is globally
Lipschitz. -/
@[simp, grind =]
theorem mem_lipschitzSubmodule {f : C(X, ℝ)} :
    f ∈ lipschitzSubmodule X ↔ Metric.IsLipschitz (f : X → ℝ) :=
  Iff.rfl

/-- On a compact pseudometric space, the pointwise product of two real-valued Lipschitz continuous
maps is Lipschitz. -/
theorem isLipschitz_mul [CompactSpace X] {f g : C(X, ℝ)}
    (hf : Metric.IsLipschitz (f : X → ℝ)) (hg : Metric.IsLipschitz (g : X → ℝ)) :
    Metric.IsLipschitz ((f * g : C(X, ℝ)) : X → ℝ) := by
  rcases Metric.isLipschitz_iff.mp hf with ⟨Kf, hKf⟩
  rcases Metric.isLipschitz_iff.mp hg with ⟨Kg, hKg⟩
  refine Metric.isLipschitz_iff.mpr
    ⟨‖f‖₊ * Kg + Kf * ‖g‖₊, lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_⟩
  have hfx : |f x| ≤ ‖f‖ := ContinuousMap.norm_coe_le_norm f x
  have hgy : |g y| ≤ ‖g‖ := ContinuousMap.norm_coe_le_norm g y
  have hdf : |f x - f y| ≤ Kf * dist x y := by
    simpa [Real.dist_eq] using lipschitzWith_iff_dist_le_mul.mp hKf x y
  have hdg : |g x - g y| ≤ Kg * dist x y := by
    simpa [Real.dist_eq] using lipschitzWith_iff_dist_le_mul.mp hKg x y
  calc
    dist ((f * g : C(X, ℝ)) x) ((f * g : C(X, ℝ)) y)
        = |f x * (g x - g y) + (f x - f y) * g y| := by
          simp only [ContinuousMap.mul_apply, Real.dist_eq]
          congr 1
          ring
    _ ≤ |f x * (g x - g y)| + |(f x - f y) * g y| := abs_add_le _ _
    _ = |f x| * |g x - g y| + |f x - f y| * |g y| := by simp only [abs_mul]
    _ ≤ ‖f‖ * (Kg * dist x y) + (Kf * dist x y) * ‖g‖ := by gcongr
    _ = ↑(‖f‖₊ * Kg + Kf * ‖g‖₊) * dist x y := by
          simp only [NNReal.coe_add, NNReal.coe_mul, coe_nnNorm]
          ring

variable (X) in
/-- On a compact pseudometric space `X`, the globally Lipschitz maps form a unital `ℝ`-subalgebra
of `C(X, ℝ)`. -/
def lipschitzSubalgebra [CompactSpace X] : Subalgebra ℝ C(X, ℝ) where
  carrier := {f : C(X, ℝ) | Metric.IsLipschitz (f : X → ℝ)}
  mul_mem' hf hg := isLipschitz_mul hf hg
  one_mem' := Metric.isLipschitz_const (1 : ℝ)
  add_mem' hf hg := by
    rw [Set.mem_ofPred_eq, ContinuousMap.coe_add]
    exact hf.add hg
  zero_mem' := Metric.isLipschitz_zero
  algebraMap_mem' r := Metric.isLipschitz_const r

/-- A continuous map `f : C(X, ℝ)` belongs to `lipschitzSubalgebra X` iff it is globally
Lipschitz. -/
@[simp, grind =]
theorem mem_lipschitzSubalgebra [CompactSpace X] {f : C(X, ℝ)} :
    f ∈ lipschitzSubalgebra X ↔ Metric.IsLipschitz (f : X → ℝ) :=
  Iff.rfl

end PseudoMetric

section CompactMetric

variable {X : Type*} [MetricSpace X]

/-- On a compact metric space `X`, `lipschitzSubalgebra X` separates points of `X`. -/
theorem separatesPoints_lipschitzSubalgebra [CompactSpace X] :
    (lipschitzSubalgebra X).SeparatesPoints := by
  intro x y hxy
  refine ⟨dist x, ⟨⟨dist x, continuous_const.dist continuous_id⟩,
    Metric.isLipschitz_dist_right x, rfl⟩, ?_⟩
  simp [hxy]

/-- **Georganopoulos's theorem** (Stone–Weierstrass form): on a compact metric space `X`, the
unital `ℝ`-subalgebra of Lipschitz continuous functions is uniformly dense in `C(X, ℝ)`. -/
theorem lipschitzSubalgebra_topologicalClosure_eq_top [CompactSpace X] :
    (lipschitzSubalgebra X).topologicalClosure = ⊤ :=
  subalgebra_topologicalClosure_eq_top_of_separatesPoints
    (lipschitzSubalgebra X) separatesPoints_lipschitzSubalgebra

/-- Every continuous real-valued function on a compact metric space can be uniformly approximated
within any `ε > 0` in supremum norm by a globally Lipschitz continuous map. -/
theorem exists_lipschitzWith_norm_sub_lt [CompactSpace X] (f : C(X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℝ≥0) (g : C(X, ℝ)), LipschitzWith K g ∧ ‖g - f‖ < ε := by
  have hf_mem : (f : C(X, ℝ)) ∈ ((lipschitzSubalgebra X).topologicalClosure : Set C(X, ℝ)) := by
    rw [lipschitzSubalgebra_topologicalClosure_eq_top]
    trivial
  rw [Subalgebra.topologicalClosure_coe, Metric.mem_closure_iff] at hf_mem
  rcases hf_mem ε hε with ⟨g, hg, hdist⟩
  rcases Metric.isLipschitz_iff.mp hg with ⟨K, hKg⟩
  refine ⟨K, g, hKg, ?_⟩
  rwa [dist_comm, dist_eq_norm] at hdist

/-- **Georganopoulos's theorem** (sequential form): every continuous real-valued function on a
compact metric space is the uniform limit of a sequence of Lipschitz continuous functions. -/
theorem exists_tendstoUniformly_lipschitzWith [CompactSpace X] (f : C(X, ℝ)) :
    ∃ (K : ℕ → ℝ≥0) (g : ℕ → C(X, ℝ)),
      (∀ n, LipschitzWith (K n) (g n)) ∧ TendstoUniformly (fun n x ↦ g n x) f atTop := by
  have happrox : ∀ n : ℕ, ∃ p : ℝ≥0 × C(X, ℝ),
      LipschitzWith p.1 p.2 ∧ ‖p.2 - f‖ < ((n : ℝ) + 1)⁻¹ := by
    intro n
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    rcases exists_lipschitzWith_norm_sub_lt f hpos with ⟨K, g, hKg, hnorm⟩
    exact ⟨(K, g), hKg, hnorm⟩
  choose p hp_lip hp_norm using happrox
  refine ⟨fun n ↦ (p n).1, fun n ↦ (p n).2, hp_lip, ?_⟩
  rw [← ContinuousMap.tendsto_iff_tendstoUniformly, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := inv_nat_add_one_lt hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  exact (hp_norm n).trans (hN n hn)

end CompactMetric

/-- On the non-compact real line `ℝ`, no globally Lipschitz function stays within uniform distance
`1` of `x ↦ x ^ 2`. -/
theorem not_exists_lipschitzWith_abs_sub_sq_le_one :
    ¬ ∃ (K : ℝ≥0) (g : ℝ → ℝ), LipschitzWith K g ∧ ∀ x : ℝ, |g x - x ^ 2| ≤ 1 := by
  rintro ⟨K, g, hKg, hbound⟩
  have hK0 : (0 : ℝ) ≤ (K : ℝ) := K.coe_nonneg
  have hg0 : g 0 ≤ 1 := by
    have h0 := (abs_le.mp (hbound 0)).2
    linarith
  set x : ℝ := (K : ℝ) + 2
  have hx_nonneg : 0 ≤ x := by positivity
  have hgx_lower : x ^ 2 - 1 ≤ g x := by
    have hx := (abs_le.mp (hbound x)).1
    linarith
  have hgx_upper : g x ≤ g 0 + (K : ℝ) * x := by
    have hlip := hKg.le_add_mul x 0
    simpa [Real.dist_eq, abs_of_nonneg hx_nonneg] using hlip
  have hineq : ((K : ℝ) + 2) ^ 2 - 1 ≤ 1 + (K : ℝ) * ((K : ℝ) + 2) := by
    linarith [hg0, hgx_lower, hgx_upper]
  nlinarith [hineq, hK0]

/-- The continuous function `x ↦ x ^ 2` on `ℝ` is not a global uniform limit of globally Lipschitz
functions on `ℝ`, showing compactness cannot be dropped from Georganopoulos's theorem. -/
theorem not_exists_tendstoUniformly_lipschitzWith_sq_real :
    ¬ ∃ (K : ℕ → ℝ≥0) (g : ℕ → ℝ → ℝ),
      (∀ n, LipschitzWith (K n) (g n)) ∧ TendstoUniformly g (fun x : ℝ ↦ x ^ 2) atTop := by
  rintro ⟨K, g, hlip, hunif⟩
  rw [Metric.tendstoUniformly_iff] at hunif
  have hev := hunif 1 zero_lt_one
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N, hN⟩
  refine not_exists_lipschitzWith_abs_sub_sq_le_one ⟨K N, g N, hlip N, fun x ↦ ?_⟩
  have hx := hN N le_rfl x
  rw [Real.dist_eq, abs_sub_comm] at hx
  exact hx.le

end ContinuousMap

namespace IsCompact

variable {X : Type*} [MetricSpace X]

/-- Given a compact subset `s` of an arbitrary metric space `X`, a function `f : X → ℝ` continuous
on `s`, and `ε > 0`, there exist `K : ℝ≥0` and a globally `K`-Lipschitz function `g : X → ℝ`
satisfying `|g x - f x| < ε` for all `x ∈ s`. -/
theorem exists_lipschitzOnWith_abs_sub_lt {s : Set X} (hs : IsCompact s) {f : X → ℝ}
    (hf : ContinuousOn f s) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℝ≥0) (g : X → ℝ), LipschitzWith K g ∧ ∀ x ∈ s, |g x - f x| < ε := by
  classical
  have : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let fs : C(s, ℝ) := ⟨s.domRestrict f, continuousOn_iff_continuous_domRestrict.mp hf⟩
  rcases ContinuousMap.exists_lipschitzWith_norm_sub_lt fs hε with ⟨K, gs, hKgs, hnorm⟩
  have hK_on : LipschitzOnWith K (fun x : X ↦ if hx : x ∈ s then gs ⟨x, hx⟩ else 0) s := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    simp only [hx, hy, ↓reduceDIte]
    exact lipschitzWith_iff_dist_le_mul.mp hKgs ⟨x, hx⟩ ⟨y, hy⟩
  rcases hK_on.extend_real with ⟨g, hg_lip, hg_eq⟩
  refine ⟨K, g, hg_lip, fun x hx ↦ ?_⟩
  have hgx : g x = gs ⟨x, hx⟩ := by simpa [hx] using (hg_eq hx).symm
  rw [hgx]
  calc
    |gs ⟨x, hx⟩ - f x| = |(gs - fs) ⟨x, hx⟩| := rfl
    _ ≤ ‖gs - fs‖ := ContinuousMap.norm_coe_le_norm (gs - fs) ⟨x, hx⟩
    _ < ε := hnorm

/-- Given a compact subset `s` of an arbitrary metric space `X` and `f : X → ℝ` continuous on `s`,
there exists a sequence of globally Lipschitz functions `g : ℕ → X → ℝ` converging uniformly to
`f` on `s`. -/
theorem exists_tendstoUniformlyOn_lipschitzOnWith {s : Set X} (hs : IsCompact s) {f : X → ℝ}
    (hf : ContinuousOn f s) :
    ∃ (K : ℕ → ℝ≥0) (g : ℕ → X → ℝ),
      (∀ n, LipschitzWith (K n) (g n)) ∧ TendstoUniformlyOn g f atTop s := by
  have happrox : ∀ n : ℕ, ∃ p : ℝ≥0 × (X → ℝ),
      LipschitzWith p.1 p.2 ∧ ∀ x ∈ s, |p.2 x - f x| < ((n : ℝ) + 1)⁻¹ := by
    intro n
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    rcases hs.exists_lipschitzOnWith_abs_sub_lt hf hpos with ⟨K, g, hKg, hbound⟩
    exact ⟨(K, g), hKg, hbound⟩
  choose p hp_lip hp_bound using happrox
  refine ⟨fun n ↦ (p n).1, fun n ↦ (p n).2, hp_lip, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rw [Filter.eventually_atTop]
  obtain ⟨N, hN⟩ := inv_nat_add_one_lt hε
  refine ⟨N, fun n hn x hx ↦ ?_⟩
  rw [Real.dist_eq, abs_sub_comm]
  exact (hp_bound n x hx).trans (hN n hn)

end IsCompact
