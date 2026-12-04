module

public import PaperLib.Topology.FixedPoint.TrianglePerimeter
public import PaperLib.Topology.MetricSpace.GMetricSpace.Basic

import Mathlib.Tactic

/-!
# Asymmetric Mustafa–Sims $G$-Metric Convergence, Completeness, and Metric Bridges

This module develops sequential convergence, Cauchy sequences, completeness, the Jleli–Samet
induced metric, and canonical metric-induced $G$-metrics for general (not necessarily symmetric)
Mustafa–Sims $G$-metric spaces $(X, G)$:

1. **Sequential convergence, Cauchy sequences, and completeness**:
   `PaperLib.GMetric.MSConvergesTo`, `PaperLib.GMetric.MSIsCauchySeq`, and
   `PaperLib.GMetric.MSIsComplete`.
2. **Factor-$2$ asymmetry bounds and sequential equivalences**:
   `PaperLib.GMetric.IsMustafaSimsGMetric.pair_right_le_two_mul_left`,
   `PaperLib.GMetric.IsMustafaSimsGMetric.pair_left_le_two_mul_right`,
   `PaperLib.GMetric.IsMustafaSimsGMetric.msConvergesTo_iff_tendsto_self_left`,
   `PaperLib.GMetric.IsMustafaSimsGMetric.msConvergesTo_iff_tendsto_self_right`,
   `PaperLib.GMetric.IsMustafaSimsGMetric.msConvergesTo_const`,
   `PaperLib.GMetric.IsMustafaSimsGMetric.msConvergesTo_unique`,
   `PaperLib.GMetric.IsMustafaSimsGMetric.msConvergesTo_comp_tendsto`,
   `PaperLib.GMetric.IsMustafaSimsGMetric.msConvergesTo_subseq`,
   `PaperLib.GMetric.IsMustafaSimsGMetric.msIsCauchySeq_of_msConvergesTo`,
   `PaperLib.GMetric.IsMustafaSimsGMetric.msIsCauchySeq_iff_three_index`, and
   `PaperLib.GMetric.IsMustafaSimsGMetric.msIsCauchySeq_const`.
3. **Jleli–Samet induced metric space bridge**: `PaperLib.GMetric.msInducedDist`,
   `PaperLib.GMetric.IsMustafaSimsGMetric.toMetricSpace`, the sandwich bounds
   `PaperLib.GMetric.pair_right_le_msInducedDist` and
   `PaperLib.GMetric.IsMustafaSimsGMetric.msInducedDist_le_two_mul_pair_right`, and exact
   agreement of convergence, Cauchy sequences, and completeness with the induced metric space.
4. **Canonical metric-induced Mustafa–Sims $G$-metrics and witnesses**:
   `PaperLib.GMetric.perimeterGMetric`, `PaperLib.GMetric.maxGMetric`,
   `PaperLib.GMetric.msIsComplete_perimeterGMetric_real`, and
   `PaperLib.GMetric.not_msIsComplete_perimeterGMetric_posReal`.

## Main definitions

- `PaperLib.GMetric.MSConvergesTo`, `PaperLib.GMetric.MSIsCauchySeq`,
  `PaperLib.GMetric.MSIsComplete`: sequential convergence, Cauchy sequences, and completeness in
  Mustafa–Sims $G$-metric spaces.
- `PaperLib.GMetric.msInducedDist`, `PaperLib.GMetric.IsMustafaSimsGMetric.toMetricSpace`:
  Jleli–Samet symmetrized metric and canonical `MetricSpace` structure.
- `PaperLib.GMetric.perimeterGMetric`, `PaperLib.GMetric.maxGMetric`: canonical metric-induced
  Mustafa–Sims $G$-metrics.

## Main results

- `PaperLib.GMetric.IsMustafaSimsGMetric.pair_right_le_two_mul_left`,
  `PaperLib.GMetric.IsMustafaSimsGMetric.pair_left_le_two_mul_right`,
  `PaperLib.GMetric.IsMustafaSimsGMetric.msConvergesTo_iff_tendsto_self_left`,
  `PaperLib.GMetric.IsMustafaSimsGMetric.msConvergesTo_iff_tendsto_self_right`,
  `PaperLib.GMetric.IsMustafaSimsGMetric.msConvergesTo_const`,
  `PaperLib.GMetric.IsMustafaSimsGMetric.msConvergesTo_unique`,
  `PaperLib.GMetric.IsMustafaSimsGMetric.msConvergesTo_comp_tendsto`,
  `PaperLib.GMetric.IsMustafaSimsGMetric.msConvergesTo_subseq`,
  `PaperLib.GMetric.IsMustafaSimsGMetric.msIsCauchySeq_of_msConvergesTo`,
  `PaperLib.GMetric.IsMustafaSimsGMetric.msIsCauchySeq_iff_three_index`,
  `PaperLib.GMetric.IsMustafaSimsGMetric.msIsCauchySeq_const`: factor-$2$ asymmetry bounds and
  sequential convergence equivalences.
- `PaperLib.GMetric.pair_right_le_msInducedDist`,
  `PaperLib.GMetric.IsMustafaSimsGMetric.msInducedDist_le_two_mul_pair_right`,
  `PaperLib.GMetric.IsMustafaSimsGMetric.msConvergesTo_iff_tendsto_toMetricSpace`,
  `PaperLib.GMetric.IsMustafaSimsGMetric.msIsCauchySeq_iff_cauchySeq_toMetricSpace`,
  `PaperLib.GMetric.IsMustafaSimsGMetric.msIsComplete_iff_completeSpace_toMetricSpace`:
  sandwich inequalities and equivalence of Mustafa–Sims convergence, Cauchy sequences, and
  completeness with the Jleli–Samet induced metric space.
- `PaperLib.GMetric.isMustafaSimsGMetric_perimeterGMetric`,
  `PaperLib.GMetric.msConvergesTo_perimeterGMetric_iff`,
  `PaperLib.GMetric.msIsCauchySeq_perimeterGMetric_iff`,
  `PaperLib.GMetric.msIsComplete_perimeterGMetric_iff`,
  `PaperLib.GMetric.maxGMetric_eq_supDist`, `PaperLib.GMetric.isMustafaSimsGMetric_maxGMetric`,
  `PaperLib.GMetric.msConvergesTo_maxGMetric_iff`,
  `PaperLib.GMetric.msIsCauchySeq_maxGMetric_iff`,
  `PaperLib.GMetric.msIsComplete_maxGMetric_iff`: bridges for canonical metric-induced
  $G$-metrics.
- `PaperLib.GMetric.msIsComplete_perimeterGMetric_real`,
  `PaperLib.GMetric.not_msIsComplete_perimeterGMetric_posReal`: positive and negative completeness
  witnesses on $\mathbb{R}$ and $(0, \infty)$.

## References

- Z. Mustafa and B. Sims, *A new approach to generalized metric spaces*, J. Nonlinear Convex
  Anal. (2006).
- M. Jleli and B. Samet, *Remarks on $G$-metric spaces and fixed point theorems*, Fixed Point
  Theory Appl. (2012), doi:10.1186/1687-1812-2012-210.
- T. Van An, N. Van Dũng, Z. Kadelburg, and S. Radenović, *Various generalizations of metric
  spaces and fixed point theorems*, Rev. R. Acad. Cienc. Exactas Fís. Nat. Ser. A Mat. (2014),
  doi:10.1007/s13398-014-0173-7.
- W. Kirk and N. Shahzad, *Fixed Point Theory in Distance Spaces*, Springer, Cham (2014),
  doi:10.1007/978-3-319-10927-5.
- K. Goebel and W. A. Kirk, *Topics in Metric Fixed Point Theory*, Cambridge University Press
  (1990), doi:10.1017/cbo9780511526152.

## Tags

G-metric space, Mustafa–Sims, generalized metric space, Jleli–Samet, completeness, metric space
-/

public section

open Filter
open scoped Topology

namespace PaperLib.GMetric

/-! ### Sequential Convergence, Cauchy Sequences, and Completeness -/

section Definitions

variable {X : Type*}

/-- A sequence `xseq : ℕ → X` *converges* in the Mustafa–Sims sense to `x ∈ X` with respect to
`G : X → X → X → ℝ` if for every `ε > 0` there exists `N : ℕ` such that
`G (xseq m) (xseq n) x < ε` for all `m, n ≥ N`. -/
@[expose] def MSConvergesTo (G : X → X → X → ℝ) (xseq : ℕ → X) (x : X) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → G (xseq m) (xseq n) x < ε

/-- Definitional unfolding of `PaperLib.GMetric.MSConvergesTo`. -/
lemma msConvergesTo_def (G : X → X → X → ℝ) (xseq : ℕ → X) (x : X) :
    MSConvergesTo G xseq x =
      (∀ ε > 0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → G (xseq m) (xseq n) x < ε) := rfl

/-- Unfolding characterization of `PaperLib.GMetric.MSConvergesTo`. -/
lemma msConvergesTo_iff {G : X → X → X → ℝ} {xseq : ℕ → X} {x : X} :
    MSConvergesTo G xseq x ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → G (xseq m) (xseq n) x < ε := Iff.rfl

/-- A sequence `xseq : ℕ → X` is *Cauchy* in the Mustafa–Sims sense with respect to
`G : X → X → X → ℝ` if for every `ε > 0` there exists `N : ℕ` such that
`G (xseq m) (xseq n) (xseq n) < ε` for all `m, n ≥ N`. -/
@[expose] def MSIsCauchySeq (G : X → X → X → ℝ) (xseq : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → G (xseq m) (xseq n) (xseq n) < ε

/-- Definitional unfolding of `PaperLib.GMetric.MSIsCauchySeq`. -/
lemma msIsCauchySeq_def (G : X → X → X → ℝ) (xseq : ℕ → X) :
    MSIsCauchySeq G xseq =
      (∀ ε > 0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → G (xseq m) (xseq n) (xseq n) < ε) := rfl

/-- Unfolding characterization of `PaperLib.GMetric.MSIsCauchySeq`. -/
lemma msIsCauchySeq_iff {G : X → X → X → ℝ} {xseq : ℕ → X} :
    MSIsCauchySeq G xseq ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → G (xseq m) (xseq n) (xseq n) < ε := Iff.rfl

/-- A space `(X, G)` is *complete* in the Mustafa–Sims sense if every
`PaperLib.GMetric.MSIsCauchySeq G` sequence converges in the Mustafa–Sims sense to some point of
`X`. -/
@[expose] def MSIsComplete (G : X → X → X → ℝ) : Prop :=
  ∀ xseq : ℕ → X, MSIsCauchySeq G xseq → ∃ x : X, MSConvergesTo G xseq x

/-- Definitional unfolding of `PaperLib.GMetric.MSIsComplete`. -/
lemma msIsComplete_def (G : X → X → X → ℝ) :
    MSIsComplete G =
      (∀ xseq : ℕ → X, MSIsCauchySeq G xseq → ∃ x : X, MSConvergesTo G xseq x) := rfl

/-- Unfolding characterization of `PaperLib.GMetric.MSIsComplete`. -/
lemma msIsComplete_iff {G : X → X → X → ℝ} :
    MSIsComplete G ↔
      ∀ xseq : ℕ → X, MSIsCauchySeq G xseq → ∃ x : X, MSConvergesTo G xseq x := Iff.rfl

end Definitions

/-! ### Asymmetry Bounds and Sequential Convergence Equivalences -/

section Properties

variable {X : Type*} {G : X → X → X → ℝ}

/-- Factor-$2$ asymmetry bound $G(x, y, y) \le 2 G(x, x, y)$ in any Mustafa–Sims $G$-metric
space. -/
theorem IsMustafaSimsGMetric.pair_right_le_two_mul_left (hG : IsMustafaSimsGMetric G) (x y : X) :
    G x y y ≤ 2 * G x x y := by
  have hrect := hG.rect_ineq y y x x
  rw [← hG.symm_zyx x y y, ← hG.symm_zxy x x y, hG.symm_xzy x y x] at hrect
  linarith

/-- Factor-$2$ asymmetry bound $G(x, x, y) \le 2 G(x, y, y)$ in any Mustafa–Sims $G$-metric
space. -/
theorem IsMustafaSimsGMetric.pair_left_le_two_mul_right (hG : IsMustafaSimsGMetric G) (x y : X) :
    G x x y ≤ 2 * G x y y := by
  have hle := hG.pair_right_le_two_mul_left y x
  rwa [hG.symm_yzx y x x, hG.symm_zyx y y x] at hle

private lemma IsMustafaSimsGMetric.tendsto_pair_left_iff_right (hG : IsMustafaSimsGMetric G)
    {u v : ℕ → X} :
    Tendsto (fun n ↦ G (u n) (u n) (v n)) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ G (u n) (v n) (v n)) atTop (𝓝 0) := by
  constructor
  · intro h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h.const_mul 2) (fun n ↦ hG.nonneg _ _ _)
      (fun n ↦ hG.pair_right_le_two_mul_left (u n) (v n))
  · intro h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h.const_mul 2) (fun n ↦ hG.nonneg _ _ _)
      (fun n ↦ hG.pair_left_le_two_mul_right (u n) (v n))

/-- In any Mustafa–Sims $G$-metric space, `MSConvergesTo G xseq x` is equivalent to
`G (xseq n) (xseq n) x → 0`. -/
theorem IsMustafaSimsGMetric.msConvergesTo_iff_tendsto_self_left (hG : IsMustafaSimsGMetric G)
    {xseq : ℕ → X} {x : X} :
    MSConvergesTo G xseq x ↔ Tendsto (fun n ↦ G (xseq n) (xseq n) x) atTop (𝓝 0) := by
  rw [msConvergesTo_def, Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    rcases h ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hG.nonneg _ _ _)]
    exact hN n n hn hn
  · intro h ε hε
    rcases h (ε / 4) (by linarith) with ⟨N, hN⟩
    refine ⟨N, fun m n hm hn ↦ ?_⟩
    have hm_lt : G (xseq m) (xseq m) x < ε / 4 := by
      have hd := hN m hm
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hG.nonneg _ _ _)] at hd
    have hn_lt : G (xseq n) (xseq n) x < ε / 4 := by
      have hd := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hG.nonneg _ _ _)] at hd
    calc
      G (xseq m) (xseq n) x
          ≤ G (xseq m) x x + G x (xseq n) x := hG.rect_ineq (xseq m) (xseq n) x x
      _ = G (xseq m) x x + G (xseq n) x x := by rw [hG.symm_yxz x (xseq n) x]
      _ ≤ 2 * G (xseq m) (xseq m) x + 2 * G (xseq n) (xseq n) x :=
            add_le_add (hG.pair_right_le_two_mul_left (xseq m) x)
              (hG.pair_right_le_two_mul_left (xseq n) x)
      _ < 2 * (ε / 4) + 2 * (ε / 4) := by linarith
      _ = ε := by ring

/-- In any Mustafa–Sims $G$-metric space, `MSConvergesTo G xseq x` is equivalent to
`G (xseq n) x x → 0`. -/
theorem IsMustafaSimsGMetric.msConvergesTo_iff_tendsto_self_right (hG : IsMustafaSimsGMetric G)
    {xseq : ℕ → X} {x : X} :
    MSConvergesTo G xseq x ↔ Tendsto (fun n ↦ G (xseq n) x x) atTop (𝓝 0) :=
  hG.msConvergesTo_iff_tendsto_self_left.trans hG.tendsto_pair_left_iff_right

/-- Every constant sequence converges in the Mustafa–Sims sense to its constant value. -/
@[simp]
theorem IsMustafaSimsGMetric.msConvergesTo_const (hG : IsMustafaSimsGMetric G) (x : X) :
    MSConvergesTo G (fun _ ↦ x) x := by
  rw [hG.msConvergesTo_iff_tendsto_self_left]
  simp only [hG.self x, tendsto_const_nhds]

/-- Limits of Mustafa–Sims convergent sequences are unique. -/
theorem IsMustafaSimsGMetric.msConvergesTo_unique (hG : IsMustafaSimsGMetric G)
    {xseq : ℕ → X} {x y : X} (hx : MSConvergesTo G xseq x) (hy : MSConvergesTo G xseq y) :
    x = y := by
  have htx := hG.msConvergesTo_iff_tendsto_self_left.mp hx
  have hty := hG.msConvergesTo_iff_tendsto_self_right.mp hy
  have hadd : Tendsto (fun n ↦ G (xseq n) (xseq n) x + G (xseq n) y y) atTop (𝓝 0) := by
    simpa only [add_zero] using htx.add hty
  have hle : G x y y ≤ 0 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hadd (Eventually.of_forall fun n ↦ ?_)
    calc
      G x y y ≤ G x (xseq n) (xseq n) + G (xseq n) y y := hG.rect_ineq x y y (xseq n)
      _ = G (xseq n) (xseq n) x + G (xseq n) y y := by rw [hG.symm_yzx x (xseq n) (xseq n)]
  have h0 : G x y y = 0 := le_antisymm hle (hG.nonneg x y y)
  exact (hG.eq_zero_iff.mp h0).1

/-- Reindexing a Mustafa–Sims convergent sequence along any `φ : ℕ → ℕ` tending to `Filter.atTop`
preserves Mustafa–Sims convergence. -/
theorem IsMustafaSimsGMetric.msConvergesTo_comp_tendsto (hG : IsMustafaSimsGMetric G)
    {xseq : ℕ → X} {x : X} {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hx : MSConvergesTo G xseq x) : MSConvergesTo G (xseq ∘ φ) x :=
  hG.msConvergesTo_iff_tendsto_self_left.mpr
    ((hG.msConvergesTo_iff_tendsto_self_left.mp hx).comp hφ)

/-- Every subsequence of a Mustafa–Sims convergent sequence converges to the same limit. -/
theorem IsMustafaSimsGMetric.msConvergesTo_subseq (hG : IsMustafaSimsGMetric G)
    {xseq : ℕ → X} {x : X} {φ : ℕ → ℕ} (hφ : StrictMono φ) (hx : MSConvergesTo G xseq x) :
    MSConvergesTo G (xseq ∘ φ) x :=
  hG.msConvergesTo_comp_tendsto hφ.tendsto_atTop hx

/-- Reindexing a Mustafa–Sims convergent sequence along any `φ : ℕ → ℕ` tending to `Filter.atTop`
preserves Mustafa–Sims convergence. -/
theorem IsMustafaSimsGMetric.MSConvergesTo.comp_tendsto (hG : IsMustafaSimsGMetric G)
    {xseq : ℕ → X} {x : X} {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hx : MSConvergesTo G xseq x) : MSConvergesTo G (xseq ∘ φ) x :=
  hG.msConvergesTo_comp_tendsto hφ hx

/-- Every subsequence of a Mustafa–Sims convergent sequence converges to the same limit. -/
theorem IsMustafaSimsGMetric.MSConvergesTo.subseq (hG : IsMustafaSimsGMetric G)
    {xseq : ℕ → X} {x : X} {φ : ℕ → ℕ} (hφ : StrictMono φ) (hx : MSConvergesTo G xseq x) :
    MSConvergesTo G (xseq ∘ φ) x :=
  hG.msConvergesTo_subseq hφ hx

/-- Every Mustafa–Sims convergent sequence is Mustafa–Sims Cauchy. -/
theorem IsMustafaSimsGMetric.msIsCauchySeq_of_msConvergesTo (hG : IsMustafaSimsGMetric G)
    {xseq : ℕ → X} {x : X} (hx : MSConvergesTo G xseq x) : MSIsCauchySeq G xseq := by
  have htr := Metric.tendsto_atTop.mp (hG.msConvergesTo_iff_tendsto_self_right.mp hx)
  have htl := Metric.tendsto_atTop.mp (hG.msConvergesTo_iff_tendsto_self_left.mp hx)
  rw [msIsCauchySeq_def]
  intro ε hε
  rcases htr (ε / 2) (half_pos hε) with ⟨N₁, hN₁⟩
  rcases htl (ε / 2) (half_pos hε) with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun m n hm hn ↦ ?_⟩
  have hm_lt : G (xseq m) x x < ε / 2 := by
    have hd := hN₁ m ((le_max_left N₁ N₂).trans hm)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hG.nonneg _ _ _)] at hd
  have hn_lt : G (xseq n) (xseq n) x < ε / 2 := by
    have hd := hN₂ n ((le_max_right N₁ N₂).trans hn)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hG.nonneg _ _ _)] at hd
  calc
    G (xseq m) (xseq n) (xseq n)
        ≤ G (xseq m) x x + G x (xseq n) (xseq n) :=
          hG.rect_ineq (xseq m) (xseq n) (xseq n) x
    _ = G (xseq m) x x + G (xseq n) (xseq n) x := by
          rw [hG.symm_yzx x (xseq n) (xseq n)]
    _ < ε / 2 + ε / 2 := add_lt_add hm_lt hn_lt
    _ = ε := add_halves ε

/-- Three-index characterization of Mustafa–Sims Cauchy sequences: `MSIsCauchySeq G xseq` holds
if and only if `G (xseq l) (xseq m) (xseq n) < ε` for all sufficiently large `l, m, n`. -/
theorem IsMustafaSimsGMetric.msIsCauchySeq_iff_three_index (hG : IsMustafaSimsGMetric G)
    {xseq : ℕ → X} :
    MSIsCauchySeq G xseq ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ l m n : ℕ, N ≤ l → N ≤ m → N ≤ n →
        G (xseq l) (xseq m) (xseq n) < ε := by
  rw [msIsCauchySeq_def]
  constructor
  · intro h ε hε
    rcases h (ε / 2) (half_pos hε) with ⟨N, hN⟩
    refine ⟨N, fun l m n hl hm hn ↦ ?_⟩
    calc
      G (xseq l) (xseq m) (xseq n)
          ≤ G (xseq l) (xseq n) (xseq n) + G (xseq n) (xseq m) (xseq n) :=
            hG.rect_ineq (xseq l) (xseq m) (xseq n) (xseq n)
      _ = G (xseq l) (xseq n) (xseq n) + G (xseq m) (xseq n) (xseq n) := by
            rw [hG.symm_yxz (xseq n) (xseq m) (xseq n)]
      _ < ε / 2 + ε / 2 := add_lt_add (hN l n hl hn) (hN m n hm hn)
      _ = ε := add_halves ε
  · intro h ε hε
    rcases h ε hε with ⟨N, hN⟩
    exact ⟨N, fun m n hm hn ↦ hN m n n hm hn hn⟩

/-- Every constant sequence in a Mustafa–Sims $G$-metric space is Mustafa–Sims Cauchy. -/
@[simp]
theorem IsMustafaSimsGMetric.msIsCauchySeq_const (hG : IsMustafaSimsGMetric G) (x : X) :
    MSIsCauchySeq G (fun _ ↦ x) :=
  hG.msIsCauchySeq_of_msConvergesTo (hG.msConvergesTo_const x)

end Properties

/-! ### Jleli–Samet Induced Metric Bridge -/

section InducedMetric

variable {X : Type*}

/-- The Jleli–Samet symmetrized metric $d_G(x, y) \coloneqq \max\{G(x, y, y), G(y, x, x)\}$
associated to a function $G : X \times X \times X \to \mathbb{R}$. -/
@[expose] def msInducedDist (G : X → X → X → ℝ) (x y : X) : ℝ :=
  max (G x y y) (G y x x)

/-- Definitional unfolding of `PaperLib.GMetric.msInducedDist`. -/
lemma msInducedDist_def (G : X → X → X → ℝ) (x y : X) :
    msInducedDist G x y = max (G x y y) (G y x x) := rfl

/-- Evaluation formula for `PaperLib.GMetric.msInducedDist`. -/
@[grind =]
lemma msInducedDist_apply (G : X → X → X → ℝ) (x y : X) :
    msInducedDist G x y = max (G x y y) (G y x x) := rfl

/-- Symmetry of `PaperLib.GMetric.msInducedDist`. -/
theorem msInducedDist_comm (G : X → X → X → ℝ) (x y : X) :
    msInducedDist G x y = msInducedDist G y x :=
  max_comm (G x y y) (G y x x)

section MetricProperties

variable {G : X → X → X → ℝ}

/-- Nonnegativity of `PaperLib.GMetric.msInducedDist` for a Mustafa–Sims $G$-metric. -/
theorem IsMustafaSimsGMetric.msInducedDist_nonneg (hG : IsMustafaSimsGMetric G) (x y : X) :
    0 ≤ msInducedDist G x y :=
  le_max_of_le_left (hG.nonneg x y y)

/-- Self-distance vanishes for `PaperLib.GMetric.msInducedDist`. -/
theorem IsMustafaSimsGMetric.msInducedDist_self (hG : IsMustafaSimsGMetric G) (x : X) :
    msInducedDist G x x = 0 := by
  simp [msInducedDist_apply, hG.self x]

/-- Separation of points for `PaperLib.GMetric.msInducedDist`. -/
theorem IsMustafaSimsGMetric.msInducedDist_eq_zero (hG : IsMustafaSimsGMetric G) {x y : X} :
    msInducedDist G x y = 0 ↔ x = y := by
  constructor
  · intro h0
    have hle : G x y y ≤ 0 := h0 ▸ le_max_left (G x y y) (G y x x)
    have hxyy : G x y y = 0 := le_antisymm hle (hG.nonneg x y y)
    exact (hG.eq_zero_iff.mp hxyy).1
  · rintro rfl
    exact hG.msInducedDist_self x

/-- Triangle inequality for `PaperLib.GMetric.msInducedDist`. -/
theorem IsMustafaSimsGMetric.msInducedDist_triangle (hG : IsMustafaSimsGMetric G) (x y z : X) :
    msInducedDist G x z ≤ msInducedDist G x y + msInducedDist G y z := by
  rw [msInducedDist_apply, msInducedDist_apply, msInducedDist_apply]
  refine max_le ?_ ?_
  · have hrect := hG.rect_ineq x z z y
    have h1 : G x y y ≤ max (G x y y) (G y x x) := le_max_left _ _
    have h2 : G y z z ≤ max (G y z z) (G z y y) := le_max_left _ _
    linarith
  · have hrect := hG.rect_ineq z x x y
    have h1 : G y x x ≤ max (G x y y) (G y x x) := le_max_right _ _
    have h2 : G z y y ≤ max (G y z z) (G z y y) := le_max_right _ _
    linarith

/-- Canonical `MetricSpace` structure on $X$ induced by a Mustafa–Sims $G$-metric via
`PaperLib.GMetric.msInducedDist`. -/
@[expose, instance_reducible]
noncomputable def IsMustafaSimsGMetric.toMetricSpace (hG : IsMustafaSimsGMetric G) :
    MetricSpace X where
  dist := msInducedDist G
  dist_self := hG.msInducedDist_self
  dist_comm := msInducedDist_comm G
  dist_triangle := hG.msInducedDist_triangle
  eq_of_dist_eq_zero := hG.msInducedDist_eq_zero.mp

/-- Distance evaluation in `PaperLib.GMetric.IsMustafaSimsGMetric.toMetricSpace`. -/
theorem IsMustafaSimsGMetric.toMetricSpace_dist (hG : IsMustafaSimsGMetric G) (x y : X) :
    @Dist.dist X hG.toMetricSpace.toDist x y = msInducedDist G x y := rfl

/-- Lower sandwich bound $G(x, y, y) \le d_G(x, y)$ for the Jleli–Samet induced metric
`PaperLib.GMetric.msInducedDist`. -/
theorem pair_right_le_msInducedDist (G : X → X → X → ℝ) (x y : X) :
    G x y y ≤ msInducedDist G x y :=
  le_max_left (G x y y) (G y x x)

/-- Upper sandwich bound $d_G(x, y) \le 2 G(x, y, y)$ for the Jleli–Samet induced metric
`PaperLib.GMetric.msInducedDist` of a Mustafa–Sims $G$-metric. -/
theorem IsMustafaSimsGMetric.msInducedDist_le_two_mul_pair_right (hG : IsMustafaSimsGMetric G)
    (x y : X) : msInducedDist G x y ≤ 2 * G x y y := by
  rw [msInducedDist_apply]
  refine max_le (by linarith [hG.nonneg x y y]) ?_
  rw [hG.symm_yzx y x x]
  exact hG.pair_left_le_two_mul_right x y

/-- Mustafa–Sims convergence coincides with topological convergence in
`PaperLib.GMetric.IsMustafaSimsGMetric.toMetricSpace`. -/
theorem IsMustafaSimsGMetric.msConvergesTo_iff_tendsto_toMetricSpace (hG : IsMustafaSimsGMetric G)
    {xseq : ℕ → X} {x : X} :
    MSConvergesTo G xseq x ↔
      @Tendsto ℕ X xseq atTop
        (@nhds X hG.toMetricSpace.toUniformSpace.toTopologicalSpace x) := by
  rw [hG.msConvergesTo_iff_tendsto_self_right,
    @tendsto_iff_dist_tendsto_zero X ℕ hG.toMetricSpace.toPseudoMetricSpace]
  have hdist : ∀ u v : X,
      @Dist.dist X hG.toMetricSpace.toPseudoMetricSpace.toDist u v = msInducedDist G u v :=
    fun _ _ ↦ rfl
  constructor
  · intro h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h.const_mul 2)
      (fun _ ↦ @dist_nonneg X hG.toMetricSpace.toPseudoMetricSpace _ _) fun n ↦ ?_
    rw [hdist]
    exact hG.msInducedDist_le_two_mul_pair_right (xseq n) x
  · intro h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun n ↦ hG.nonneg _ _ _) fun n ↦ ?_
    rw [hdist]
    exact pair_right_le_msInducedDist G (xseq n) x

/-- Mustafa–Sims Cauchy sequences coincide with `CauchySeq` in
`PaperLib.GMetric.IsMustafaSimsGMetric.toMetricSpace`. -/
theorem IsMustafaSimsGMetric.msIsCauchySeq_iff_cauchySeq_toMetricSpace
    (hG : IsMustafaSimsGMetric G) {xseq : ℕ → X} :
    MSIsCauchySeq G xseq ↔
      @CauchySeq X ℕ hG.toMetricSpace.toUniformSpace _ xseq := by
  rw [msIsCauchySeq_def, @Metric.cauchySeq_iff X ℕ hG.toMetricSpace.toPseudoMetricSpace]
  constructor
  · intro h ε hε
    rcases h (ε / 2) (half_pos hε) with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [hG.toMetricSpace_dist]
    have hle := hG.msInducedDist_le_two_mul_pair_right (xseq m) (xseq n)
    have hlt := hN m n hm hn
    linarith
  · intro h ε hε
    rcases h ε hε with ⟨N, hN⟩
    refine ⟨N, fun m n hm hn ↦ ?_⟩
    have hlt := hN m hm n hn
    rw [hG.toMetricSpace_dist] at hlt
    exact (pair_right_le_msInducedDist G (xseq m) (xseq n)).trans_lt hlt

/-- Mustafa–Sims completeness coincides with `CompleteSpace` for
`PaperLib.GMetric.IsMustafaSimsGMetric.toMetricSpace`. -/
theorem IsMustafaSimsGMetric.msIsComplete_iff_completeSpace_toMetricSpace
    (hG : IsMustafaSimsGMetric G) :
    MSIsComplete G ↔ @CompleteSpace X hG.toMetricSpace.toUniformSpace := by
  rw [msIsComplete_def]
  constructor
  · intro h
    refine @Metric.complete_of_cauchySeq_tendsto X hG.toMetricSpace.toPseudoMetricSpace
      fun xseq hx ↦ ?_
    rcases h xseq (hG.msIsCauchySeq_iff_cauchySeq_toMetricSpace.mpr hx) with ⟨x, hconv⟩
    exact ⟨x, hG.msConvergesTo_iff_tendsto_toMetricSpace.mp hconv⟩
  · intro h xseq hx
    rcases @cauchySeq_tendsto_of_complete X ℕ hG.toMetricSpace.toUniformSpace _ h xseq
        (hG.msIsCauchySeq_iff_cauchySeq_toMetricSpace.mp hx) with ⟨x, hconv⟩
    exact ⟨x, hG.msConvergesTo_iff_tendsto_toMetricSpace.mpr hconv⟩

end MetricProperties

end InducedMetric

/-! ### Canonical Metric-Induced Mustafa–Sims $G$-Metrics and Witnesses -/

section CanonicalExamples

/-- Triangle-perimeter Mustafa–Sims $G$-metric
$G_p(x, y, z) = d(x, y) + d(y, z) + d(x, z)$ on a pseudometric space. -/
@[expose] def perimeterGMetric {X : Type*} [PseudoMetricSpace X] (x y z : X) : ℝ :=
  trianglePerimeter x y z

/-- Definitional unfolding of `PaperLib.GMetric.perimeterGMetric`. -/
lemma perimeterGMetric_def {X : Type*} [PseudoMetricSpace X] (x y z : X) :
    perimeterGMetric x y z = trianglePerimeter x y z := rfl

/-- Evaluation formula for `PaperLib.GMetric.perimeterGMetric`. -/
@[grind =]
lemma perimeterGMetric_apply {X : Type*} [PseudoMetricSpace X] (x y z : X) :
    perimeterGMetric x y z = trianglePerimeter x y z := rfl

/-- Expanded pairwise-distance sum formula for `PaperLib.GMetric.perimeterGMetric`. -/
theorem perimeterGMetric_eq_add {X : Type*} [PseudoMetricSpace X] (x y z : X) :
    perimeterGMetric x y z = dist x y + dist y z + dist x z :=
  trianglePerimeter_def x y z

/-- On any metric space, `PaperLib.GMetric.perimeterGMetric` is a Mustafa–Sims $G$-metric. -/
theorem isMustafaSimsGMetric_perimeterGMetric {X : Type*} [MetricSpace X] :
    IsMustafaSimsGMetric (perimeterGMetric (X := X)) := by
  rw [isMustafaSimsGMetric_iff]
  refine ⟨fun x y z ↦ trianglePerimeter_nonneg x y z,
    fun x ↦ trianglePerimeter_self x,
    fun x y hxy ↦ ?_,
    fun x y z _ ↦ ?_,
    fun x y z ↦ ⟨(trianglePerimeter_comm_right x y z).symm,
      (trianglePerimeter_comm_left x y z).symm⟩,
    fun x y z a ↦ ?_⟩
  · rw [perimeterGMetric_apply, trianglePerimeter_self_left]
    exact mul_pos zero_lt_two (dist_pos.mpr hxy)
  · rw [perimeterGMetric_apply, trianglePerimeter_self_left, perimeterGMetric_apply]
    exact two_mul_dist_le_trianglePerimeter x y z
  · rw [perimeterGMetric_eq_add, perimeterGMetric_eq_add, perimeterGMetric_eq_add]
    linarith [dist_triangle x a y, dist_triangle x a z, dist_nonneg (x := a) (y := a)]

/-- Mustafa–Sims convergence for `PaperLib.GMetric.perimeterGMetric` coincides with metric
convergence. -/
theorem msConvergesTo_perimeterGMetric_iff {X : Type*} [MetricSpace X]
    {xseq : ℕ → X} {x : X} :
    MSConvergesTo (perimeterGMetric (X := X)) xseq x ↔ Tendsto xseq atTop (𝓝 x) := by
  have hG := isMustafaSimsGMetric_perimeterGMetric (X := X)
  rw [hG.msConvergesTo_iff_tendsto_self_left]
  conv_rhs => rw [tendsto_iff_dist_tendsto_zero]
  simp only [perimeterGMetric_apply, trianglePerimeter_self_left]
  constructor
  · intro h
    simpa using h.const_mul (2⁻¹ : ℝ)
  · intro h
    simpa using h.const_mul (2 : ℝ)

/-- Mustafa–Sims Cauchy sequences for `PaperLib.GMetric.perimeterGMetric` coincide with
`CauchySeq`. -/
theorem msIsCauchySeq_perimeterGMetric_iff {X : Type*} [MetricSpace X] {xseq : ℕ → X} :
    MSIsCauchySeq (perimeterGMetric (X := X)) xseq ↔ CauchySeq xseq := by
  have hG := isMustafaSimsGMetric_perimeterGMetric (X := X)
  rw [hG.msIsCauchySeq_iff_cauchySeq_toMetricSpace,
    @Metric.cauchySeq_iff X ℕ hG.toMetricSpace.toPseudoMetricSpace, Metric.cauchySeq_iff]
  simp only [hG.toMetricSpace_dist, msInducedDist_apply, perimeterGMetric_apply,
    trianglePerimeter_self_right, dist_comm, max_self]
  constructor
  · intro h ε hε
    rcases h ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hlt := hN m hm n hn
    linarith [dist_nonneg (x := xseq m) (y := xseq n)]
  · intro h ε hε
    rcases h (ε / 2) (half_pos hε) with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hlt := hN m hm n hn
    linarith

/-- Mustafa–Sims completeness for `PaperLib.GMetric.perimeterGMetric` coincides with
`CompleteSpace`. -/
theorem msIsComplete_perimeterGMetric_iff {X : Type*} [MetricSpace X] :
    MSIsComplete (perimeterGMetric (X := X)) ↔ CompleteSpace X := by
  rw [msIsComplete_def]
  constructor
  · intro h
    refine Metric.complete_of_cauchySeq_tendsto fun xseq hx ↦ ?_
    rcases h xseq (msIsCauchySeq_perimeterGMetric_iff.mpr hx) with ⟨x, hconv⟩
    exact ⟨x, msConvergesTo_perimeterGMetric_iff.mp hconv⟩
  · intro h xseq hx
    have hcomp : CompleteSpace X := h
    rcases cauchySeq_tendsto_of_complete (msIsCauchySeq_perimeterGMetric_iff.mp hx) with
      ⟨x, hconv⟩
    exact ⟨x, msConvergesTo_perimeterGMetric_iff.mpr hconv⟩

/-- Maximum-distance Mustafa–Sims $G$-metric
$G_m(x, y, z) = \max\{d(x, y), d(y, z), d(x, z)\}$ on a pseudometric space. -/
@[expose] def maxGMetric {X : Type*} [PseudoMetricSpace X] (x y z : X) : ℝ :=
  max (dist x y) (max (dist y z) (dist x z))

/-- Definitional unfolding of `PaperLib.GMetric.maxGMetric`. -/
lemma maxGMetric_def {X : Type*} [PseudoMetricSpace X] (x y z : X) :
    maxGMetric x y z = max (dist x y) (max (dist y z) (dist x z)) := rfl

/-- Evaluation formula for `PaperLib.GMetric.maxGMetric`. -/
@[grind =]
lemma maxGMetric_apply {X : Type*} [PseudoMetricSpace X] (x y z : X) :
    maxGMetric x y z = max (dist x y) (max (dist y z) (dist x z)) := rfl

/-- Agreement of `PaperLib.GMetric.maxGMetric` with the order-$2$ supremum $g$-metric
`PaperLib.GMetric.supDist 2`. -/
theorem maxGMetric_eq_supDist {X : Type*} [PseudoMetricSpace X] (x y z : X) :
    maxGMetric x y z = supDist 2 ![x, y, z] := by
  rw [maxGMetric_def, supDist_two_eq, max_comm (dist y z) (dist x z)]

/-- On any metric space, `PaperLib.GMetric.maxGMetric` is a Mustafa–Sims $G$-metric. -/
theorem isMustafaSimsGMetric_maxGMetric {X : Type*} [MetricSpace X] :
    IsMustafaSimsGMetric (maxGMetric (X := X)) := by
  have hfn : (fun x y z : X ↦ supDist 2 ![x, y, z]) = maxGMetric := by
    ext x y z
    exact (maxGMetric_eq_supDist x y z).symm
  rw [← hfn]
  exact (isGMetric_supDist (X := X) (by decide : 1 ≤ 2)).isMustafaSimsGMetric

private lemma maxGMetric_self_left {X : Type*} [PseudoMetricSpace X] (x y : X) :
    maxGMetric x x y = dist x y := by
  simp [maxGMetric_apply]

/-- Mustafa–Sims convergence for `PaperLib.GMetric.maxGMetric` coincides with metric convergence. -/
theorem msConvergesTo_maxGMetric_iff {X : Type*} [MetricSpace X] {xseq : ℕ → X} {x : X} :
    MSConvergesTo (maxGMetric (X := X)) xseq x ↔ Tendsto xseq atTop (𝓝 x) := by
  have hG := isMustafaSimsGMetric_maxGMetric (X := X)
  rw [hG.msConvergesTo_iff_tendsto_self_left]
  conv_rhs => rw [tendsto_iff_dist_tendsto_zero]
  simp only [maxGMetric_self_left]

/-- Mustafa–Sims Cauchy sequences for `PaperLib.GMetric.maxGMetric` coincide with `CauchySeq`. -/
theorem msIsCauchySeq_maxGMetric_iff {X : Type*} [MetricSpace X] {xseq : ℕ → X} :
    MSIsCauchySeq (maxGMetric (X := X)) xseq ↔ CauchySeq xseq := by
  have hG := isMustafaSimsGMetric_maxGMetric (X := X)
  rw [hG.msIsCauchySeq_iff_cauchySeq_toMetricSpace,
    @Metric.cauchySeq_iff X ℕ hG.toMetricSpace.toPseudoMetricSpace, Metric.cauchySeq_iff]
  simp only [hG.toMetricSpace_dist, msInducedDist_apply, maxGMetric_def, dist_self, max_self,
    dist_comm, max_eq_right dist_nonneg]

/-- Mustafa–Sims completeness for `PaperLib.GMetric.maxGMetric` coincides with `CompleteSpace`. -/
theorem msIsComplete_maxGMetric_iff {X : Type*} [MetricSpace X] :
    MSIsComplete (maxGMetric (X := X)) ↔ CompleteSpace X := by
  rw [msIsComplete_def]
  constructor
  · intro h
    refine Metric.complete_of_cauchySeq_tendsto fun xseq hx ↦ ?_
    rcases h xseq (msIsCauchySeq_maxGMetric_iff.mpr hx) with ⟨x, hconv⟩
    exact ⟨x, msConvergesTo_maxGMetric_iff.mp hconv⟩
  · intro h xseq hx
    have hcomp : CompleteSpace X := h
    rcases cauchySeq_tendsto_of_complete (msIsCauchySeq_maxGMetric_iff.mp hx) with ⟨x, hconv⟩
    exact ⟨x, msConvergesTo_maxGMetric_iff.mpr hconv⟩

/-- Positive completeness witness: `ℝ` equipped with `PaperLib.GMetric.perimeterGMetric` is
Mustafa–Sims complete. -/
theorem msIsComplete_perimeterGMetric_real :
    MSIsComplete (perimeterGMetric (X := ℝ)) :=
  (msIsComplete_perimeterGMetric_iff (X := ℝ)).mpr inferInstance

/-- Negative completeness witness: the open positive ray `(0, ∞)` equipped with
`PaperLib.GMetric.perimeterGMetric` is not Mustafa–Sims complete, witnessed by
`n ↦ ⟨1 / (n + 1 : ℝ), by positivity⟩`. -/
theorem not_msIsComplete_perimeterGMetric_posReal :
    ¬ MSIsComplete (perimeterGMetric (X := {r : ℝ // 0 < r})) := by
  rw [msIsComplete_perimeterGMetric_iff]
  intro hcomp
  let xseq : ℕ → {r : ℝ // 0 < r} := fun n ↦ ⟨1 / ((n : ℝ) + 1), by positivity⟩
  have hval_tendsto : Tendsto (fun n : ℕ ↦ (xseq n : ℝ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases exists_nat_gt (1 / ε) with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : 1 / ε < (n : ℝ) + 1 := by linarith
    have hmul := (div_lt_iff₀ hε).mp h1
    have hlt : 1 / ((n : ℝ) + 1) < ε := (div_lt_iff₀ hn_pos).mpr (by linarith)
    rw [Real.dist_eq, sub_zero, abs_of_pos (one_div_pos.mpr hn_pos)]
    exact hlt
  have hcauchy : CauchySeq xseq := by
    rw [Metric.cauchySeq_iff]
    have hvc := Metric.cauchySeq_iff.mp hval_tendsto.cauchySeq
    intro ε hε
    rcases hvc ε hε with ⟨N, hN⟩
    exact ⟨N, fun m hm n hn ↦ by simpa [Subtype.dist_eq] using hN m hm n hn⟩
  rcases cauchySeq_tendsto_of_complete hcauchy with ⟨a, ha⟩
  have ha_val : Tendsto (fun n ↦ (xseq n : ℝ)) atTop (𝓝 (a : ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp ha
  have ha0 : (a : ℝ) = 0 := tendsto_nhds_unique ha_val hval_tendsto
  exact a.2.ne' ha0

end CanonicalExamples

end PaperLib.GMetric
