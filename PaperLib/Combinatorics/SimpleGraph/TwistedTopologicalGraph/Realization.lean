/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.TwistedTopologicalGraph.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Planar Spiral Jordan-Arc Realization of Twisted Topological Graphs

This module constructs an explicit planar topological realization in `EuclideanSpace ℝ (Fin 2)` for
the twisted crossing graph `PaperLib.SimpleGraph.twistedCrossing` of any simple graph on a
linearly ordered vertex type `V` admitting a strictly monotone positive radius function
`r : V → ℝ`.

Vertices `v : V` are placed at `PaperLib.SimpleGraph.twistedVertex r v = (r v, 0)` along the
positive horizontal axis, and each ordered pair `(u, v)` is connected by the single-turn
Archimedean spiral `PaperLib.SimpleGraph.twistedSpiralPath r u v` whose polar radius interpolates
affinely from `r u` to `r v` via `PaperLib.SimpleGraph.twistedRadiusInterp r u v` as the polar
angle sweeps from `0` to `2 * π`. All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.SimpleGraph.twistedRadiusInterp`: affine-linear radius interpolation
  `(1 - t) * r u + t * r v`.
* `PaperLib.SimpleGraph.twistedVertex`: planar vertex placement `(r v, 0)` in
  `EuclideanSpace ℝ (Fin 2)`.
* `PaperLib.SimpleGraph.twistedSpiralPath`: continuous single-turn spiral path from
  `twistedVertex r u` to `twistedVertex r v`.
* `PaperLib.SimpleGraph.twistedEdgeArc`: canonical spiral path from `twistedVertex r e.inf` to
  `twistedVertex r e.sup` associated to an unordered pair `e : Sym2 V` in a linear order.
* `PaperLib.SimpleGraph.twistedIntersectionParam`: explicit parameter `t*` at which two strictly
  nested spiral edge arcs cross.

## Main results

* `PaperLib.SimpleGraph.twistedVertex_injective`: injectivity of vertex placement for injective
  `r`.
* `PaperLib.SimpleGraph.twistedSpiralPath_injective`: injectivity of `twistedSpiralPath r u v` for
  positive distinct endpoint radii.
* `PaperLib.SimpleGraph.twistedSpiralPath_isClosedEmbedding`: closed topological Jordan-arc
  embedding of `twistedSpiralPath r u v` for positive distinct endpoint radii.
* `PaperLib.SimpleGraph.twistedSpiralPath_ne_twistedVertex_of_mem_Ioo`: interior points of a
  positive-radius spiral path avoid all placed vertices of positive radius.
* `PaperLib.SimpleGraph.range_twistedEdgeArc_inter_eq_singleton_of_mem`: distinct non-diagonal
  edge arcs sharing a vertex `z` meet exclusively at `twistedVertex r z`.
* `PaperLib.SimpleGraph.subsingleton_range_twistedEdgeArc_inter`: any two distinct non-diagonal
  edge arcs share at most one point in `EuclideanSpace ℝ (Fin 2)`.
* `PaperLib.SimpleGraph.range_twistedEdgeArc_inter_nonempty_iff_isNested`: vertex-disjoint
  non-diagonal edge arcs intersect if and only if their endpoint pairs satisfy
  `PaperLib.Sym2.IsNested`.
* `PaperLib.SimpleGraph.existsUnique_mem_range_twistedEdgeArc_of_isNested`: strictly nested edge
  arcs cross at a unique point in `EuclideanSpace ℝ (Fin 2)`.
* `PaperLib.SimpleGraph.twistedCrossing_adj_iff_spiral_inter`: two edges of `G` cross in
  `PaperLib.SimpleGraph.twistedCrossing G` if and only if they are vertex-disjoint and their
  spiral edge arcs intersect, with canonical radius specializations
  `PaperLib.SimpleGraph.twistedCrossing_adj_iff_spiral_inter_fin`,
  `PaperLib.SimpleGraph.twistedCrossing_adj_iff_spiral_inter_nat`, and
  `PaperLib.SimpleGraph.twistedCrossing_adj_iff_spiral_inter_real`.

## References

* [J. R. Munkres, *Topology*][Munkres2000] (2000), Prentice Hall, Inc., Upper Saddle River, NJ,
  xvi+537, Chapter 3, §26, ISBN 0-13-181629-2.
* [R. Diestel, *Graph Theory*][diestel2025] (2025), Graduate Texts in Mathematics 173, Chapter 4,
  doi:10.1007/978-3-662-70107-2.

## Tags

simple graph, twisted topological graph, Jordan arc, Archimedean spiral, crossing graph
-/

public section

open SimpleGraph

namespace PaperLib.SimpleGraph

open scoped unitInterval

section SpiralDefs

variable {V : Type*}

private lemma affineCombo_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < (1 - t) * a + t * b := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simpa using ha
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) ha.le) (mul_pos ht0 hb)

private lemma affineCombo_neg {a b t : ℝ} (ha : a < 0) (hb : b < 0)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : (1 - t) * a + t * b < 0 := by
  have hpos := affineCombo_pos (neg_pos.mpr ha) (neg_pos.mpr hb) ht
  linarith

/-- Affine-linear radius interpolation `(1 - t) * r u + t * r v` between endpoint radii `r u` and
`r v`. -/
@[expose]
def twistedRadiusInterp (r : V → ℝ) (u v : V) (t : ℝ) : ℝ :=
  (1 - t) * r u + t * r v

/-- Definitional equality for `PaperLib.SimpleGraph.twistedRadiusInterp`. -/
theorem twistedRadiusInterp_def (r : V → ℝ) (u v : V) :
    twistedRadiusInterp r u v = fun t ↦ (1 - t) * r u + t * r v :=
  rfl

/-- Pointwise evaluation of `PaperLib.SimpleGraph.twistedRadiusInterp`. -/
@[grind =]
theorem twistedRadiusInterp_apply (r : V → ℝ) (u v : V) (t : ℝ) :
    twistedRadiusInterp r u v t = (1 - t) * r u + t * r v :=
  rfl

/-- At `t = 0`, `PaperLib.SimpleGraph.twistedRadiusInterp` equals the source radius `r u`. -/
@[simp]
theorem twistedRadiusInterp_zero (r : V → ℝ) (u v : V) :
    twistedRadiusInterp r u v 0 = r u := by
  simp [twistedRadiusInterp_apply]

/-- At `t = 1`, `PaperLib.SimpleGraph.twistedRadiusInterp` equals the target radius `r v`. -/
@[simp]
theorem twistedRadiusInterp_one (r : V → ℝ) (u v : V) :
    twistedRadiusInterp r u v 1 = r v := by
  simp [twistedRadiusInterp_apply]

/-- `PaperLib.SimpleGraph.twistedRadiusInterp` is nonnegative on `[0, 1]` whenever both endpoint
radii are nonnegative. -/
theorem twistedRadiusInterp_nonneg {r : V → ℝ} {u v : V} (hu : 0 ≤ r u) (hv : 0 ≤ r v)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ twistedRadiusInterp r u v t := by
  rw [twistedRadiusInterp_apply]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hu) (mul_nonneg ht.1 hv)

/-- `PaperLib.SimpleGraph.twistedRadiusInterp` is strictly positive on `[0, 1]` whenever both
endpoint radii are strictly positive. -/
theorem twistedRadiusInterp_pos {r : V → ℝ} {u v : V} (hu : 0 < r u) (hv : 0 < r v)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < twistedRadiusInterp r u v t := by
  rw [twistedRadiusInterp_apply]
  exact affineCombo_pos hu hv ht

/-- Planar vertex placement mapping `v : V` to `(r v, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
noncomputable def twistedVertex (r : V → ℝ) (v : V) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![r v, 0]

/-- Definitional equality for `PaperLib.SimpleGraph.twistedVertex`. -/
theorem twistedVertex_def (r : V → ℝ) (v : V) :
    twistedVertex r v = WithLp.toLp 2 ![r v, 0] :=
  rfl

/-- First coordinate of `PaperLib.SimpleGraph.twistedVertex r v`. -/
@[simp, grind =]
theorem twistedVertex_apply_zero (r : V → ℝ) (v : V) :
    (twistedVertex r v).ofLp 0 = r v :=
  rfl

/-- Second coordinate of `PaperLib.SimpleGraph.twistedVertex r v`. -/
@[simp, grind =]
theorem twistedVertex_apply_one (r : V → ℝ) (v : V) :
    (twistedVertex r v).ofLp 1 = 0 :=
  rfl

/-- Single-turn Archimedean spiral path in `EuclideanSpace ℝ (Fin 2)` from `twistedVertex r u` to
`twistedVertex r v` with polar radius `twistedRadiusInterp r u v t` and polar angle `2 * π * t`. -/
@[expose]
noncomputable def twistedSpiralPath (r : V → ℝ) (u v : V) :
    _root_.Path (twistedVertex r u) (twistedVertex r v) where
  toFun t := WithLp.toLp 2
    ![twistedRadiusInterp r u v (t : ℝ) * Real.cos (2 * Real.pi * (t : ℝ)),
      twistedRadiusInterp r u v (t : ℝ) * Real.sin (2 * Real.pi * (t : ℝ))]
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i <;> dsimp [twistedRadiusInterp] <;> fun_prop
  source' := by
    ext i
    fin_cases i <;> simp [twistedVertex_def]
  target' := by
    ext i
    fin_cases i <;> simp [twistedVertex_def]

/-- Definitional equality for `PaperLib.SimpleGraph.twistedSpiralPath` evaluated at `t : I`. -/
theorem twistedSpiralPath_def (r : V → ℝ) (u v : V) (t : I) :
    twistedSpiralPath r u v t = WithLp.toLp 2
      ![twistedRadiusInterp r u v (t : ℝ) * Real.cos (2 * Real.pi * (t : ℝ)),
        twistedRadiusInterp r u v (t : ℝ) * Real.sin (2 * Real.pi * (t : ℝ))] :=
  rfl

/-- First coordinate of `PaperLib.SimpleGraph.twistedSpiralPath r u v t`. -/
@[simp, grind =]
theorem twistedSpiralPath_ofLp_zero (r : V → ℝ) (u v : V) (t : I) :
    (twistedSpiralPath r u v t).ofLp 0 =
      twistedRadiusInterp r u v (t : ℝ) * Real.cos (2 * Real.pi * (t : ℝ)) :=
  rfl

/-- Second coordinate of `PaperLib.SimpleGraph.twistedSpiralPath r u v t`. -/
@[simp, grind =]
theorem twistedSpiralPath_ofLp_one (r : V → ℝ) (u v : V) (t : I) :
    (twistedSpiralPath r u v t).ofLp 1 =
      twistedRadiusInterp r u v (t : ℝ) * Real.sin (2 * Real.pi * (t : ℝ)) :=
  rfl

/-- Euclidean norm of `PaperLib.SimpleGraph.twistedSpiralPath` at parameter `t : I` when both
endpoint radii are nonnegative. -/
theorem norm_twistedSpiralPath {r : V → ℝ} {u v : V} (hu : 0 ≤ r u) (hv : 0 ≤ r v) (t : I) :
    ‖twistedSpiralPath r u v t‖ = twistedRadiusInterp r u v (t : ℝ) := by
  have hnonneg : 0 ≤ twistedRadiusInterp r u v (t : ℝ) :=
    twistedRadiusInterp_nonneg hu hv t.2
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hsq : ‖(twistedSpiralPath r u v t) 0‖ ^ 2 + ‖(twistedSpiralPath r u v t) 1‖ ^ 2 =
      twistedRadiusInterp r u v (t : ℝ) ^ 2 := by
    rw [twistedSpiralPath_ofLp_zero, twistedSpiralPath_ofLp_one, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]
    calc
      (twistedRadiusInterp r u v (t : ℝ) * Real.cos (2 * Real.pi * (t : ℝ))) ^ 2 +
          (twistedRadiusInterp r u v (t : ℝ) * Real.sin (2 * Real.pi * (t : ℝ))) ^ 2 =
          twistedRadiusInterp r u v (t : ℝ) ^ 2 *
            (Real.cos (2 * Real.pi * (t : ℝ)) ^ 2 + Real.sin (2 * Real.pi * (t : ℝ)) ^ 2) := by
        ring
      _ = twistedRadiusInterp r u v (t : ℝ) ^ 2 := by
        rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [hsq, Real.sqrt_sq hnonneg]

end SpiralDefs

section JordanArc

variable {V : Type*}

/-- `PaperLib.SimpleGraph.twistedVertex` is injective whenever the radius map `r` is
injective. -/
theorem twistedVertex_injective {r : V → ℝ} (hr : Function.Injective r) :
    Function.Injective (twistedVertex r) := by
  intro u v huv
  apply hr
  simpa using congrArg (fun p ↦ p.ofLp 0) huv

/-- Equality of placed vertices under an injective radius map `r` reduces to vertex equality. -/
theorem twistedVertex_eq_iff {r : V → ℝ} (hr : Function.Injective r) {u v : V} :
    twistedVertex r u = twistedVertex r v ↔ u = v :=
  (twistedVertex_injective hr).eq_iff

/-- For positive distinct endpoint radii `r u ≠ r v`, `PaperLib.SimpleGraph.twistedSpiralPath r u v`
is injective on the unit interval `I`. -/
theorem twistedSpiralPath_injective {r : V → ℝ} {u v : V} (hu : 0 < r u) (hv : 0 < r v)
    (huv : r u ≠ r v) : Function.Injective (twistedSpiralPath r u v) := by
  intro s t hst
  have hnorm : twistedRadiusInterp r u v (s : ℝ) = twistedRadiusInterp r u v (t : ℝ) := by
    simpa [norm_twistedSpiralPath hu.le hv.le] using congrArg norm hst
  rw [twistedRadiusInterp_apply, twistedRadiusInterp_apply] at hnorm
  have hmul : ((s : ℝ) - (t : ℝ)) * (r v - r u) = 0 := by linarith
  rcases mul_eq_zero.mp hmul with hsub | hrv
  · exact Subtype.ext (sub_eq_zero.mp hsub)
  · exact absurd (sub_eq_zero.mp hrv).symm huv

/-- For positive distinct endpoint radii `r u ≠ r v`, `PaperLib.SimpleGraph.twistedSpiralPath r u v`
is a closed topological embedding (a Jordan arc) of `I` into `EuclideanSpace ℝ (Fin 2)`. -/
theorem twistedSpiralPath_isClosedEmbedding {r : V → ℝ} {u v : V} (hu : 0 < r u) (hv : 0 < r v)
    (huv : r u ≠ r v) : Topology.IsClosedEmbedding (twistedSpiralPath r u v) :=
  (twistedSpiralPath r u v).continuous.isClosedEmbedding (twistedSpiralPath_injective hu hv huv)

/-- At any strict interior parameter `t ∈ (0, 1)`, a spiral path with positive endpoint radii
avoids every placed vertex of positive radius. -/
theorem twistedSpiralPath_ne_twistedVertex_of_mem_Ioo {r : V → ℝ} {u v w : V}
    (hu : 0 < r u) (hv : 0 < r v) (hw : 0 < r w) {t : I} (ht : (t : ℝ) ∈ Set.Ioo 0 1) :
    twistedSpiralPath r u v t ≠ twistedVertex r w := by
  intro h
  have hρ : 0 < twistedRadiusInterp r u v (t : ℝ) := twistedRadiusInterp_pos hu hv t.2
  have hcoord₁ : twistedRadiusInterp r u v (t : ℝ) * Real.sin (2 * Real.pi * (t : ℝ)) = 0 := by
    simpa using congrArg (fun p ↦ p.ofLp 1) h
  have hsin : Real.sin (2 * Real.pi * (t : ℝ)) = 0 :=
    (mul_eq_zero.mp hcoord₁).resolve_left hρ.ne'
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
  have hk_eq : (k : ℝ) = 2 * (t : ℝ) :=
    mul_right_cancel₀ Real.pi_ne_zero (by linarith)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith [ht.1]
  have hk_lt : (k : ℝ) < (2 : ℝ) := by linarith [ht.2]
  norm_cast at hk_pos hk_lt
  have hk1 : k = 1 := by omega
  have ht_half : (t : ℝ) = 1 / 2 := by
    rw [hk1, Int.cast_one] at hk_eq
    linarith
  have hcoord₀ : twistedRadiusInterp r u v (t : ℝ) * Real.cos (2 * Real.pi * (t : ℝ)) = r w := by
    simpa using congrArg (fun p ↦ p.ofLp 0) h
  have hangle : 2 * Real.pi * (t : ℝ) = Real.pi := by
    rw [ht_half]
    ring
  rw [hangle, Real.cos_pi, ht_half, twistedRadiusInterp_apply] at hcoord₀
  linarith

private theorem twistedSpiralPath_eq_cases {r : V → ℝ} {u₁ u₂ v₁ v₂ : V}
    (hu₁ : 0 < r u₁) (hu₂ : 0 < r u₂) (hv₁ : 0 < r v₁) (hv₂ : 0 < r v₂) {s t : I}
    (h : twistedSpiralPath r u₁ u₂ s = twistedSpiralPath r v₁ v₂ t) :
    (s = 0 ∧ t = 1 ∧ r u₁ = r v₂) ∨ (s = 1 ∧ t = 0 ∧ r u₂ = r v₁) ∨
      (s = t ∧ twistedRadiusInterp r u₁ u₂ (t : ℝ) = twistedRadiusInterp r v₁ v₂ (t : ℝ)) := by
  -- Step 1: Equate polar radii via Euclidean norms and divide out the positive radius.
  have hρ : twistedRadiusInterp r u₁ u₂ (s : ℝ) = twistedRadiusInterp r v₁ v₂ (t : ℝ) := by
    simpa [norm_twistedSpiralPath hu₁.le hu₂.le, norm_twistedSpiralPath hv₁.le hv₂.le] using
      congrArg norm h
  have hρ_pos : 0 < twistedRadiusInterp r v₁ v₂ (t : ℝ) :=
    twistedRadiusInterp_pos hv₁ hv₂ t.2
  have hcoord₀ : twistedRadiusInterp r v₁ v₂ (t : ℝ) * Real.cos (2 * Real.pi * (s : ℝ)) =
      twistedRadiusInterp r v₁ v₂ (t : ℝ) * Real.cos (2 * Real.pi * (t : ℝ)) := by
    have hc := congrArg (fun p ↦ p.ofLp 0) h
    rwa [twistedSpiralPath_ofLp_zero, twistedSpiralPath_ofLp_zero, hρ] at hc
  have hcoord₁ : twistedRadiusInterp r v₁ v₂ (t : ℝ) * Real.sin (2 * Real.pi * (s : ℝ)) =
      twistedRadiusInterp r v₁ v₂ (t : ℝ) * Real.sin (2 * Real.pi * (t : ℝ)) := by
    have hs := congrArg (fun p ↦ p.ofLp 1) h
    rwa [twistedSpiralPath_ofLp_one, twistedSpiralPath_ofLp_one, hρ] at hs
  have hcos : Real.cos (2 * Real.pi * (s : ℝ)) = Real.cos (2 * Real.pi * (t : ℝ)) :=
    mul_left_cancel₀ hρ_pos.ne' hcoord₀
  have hsin : Real.sin (2 * Real.pi * (s : ℝ)) = Real.sin (2 * Real.pi * (t : ℝ)) :=
    mul_left_cancel₀ hρ_pos.ne' hcoord₁
  -- Step 2: Conclude `2 * π * (s - t) ∈ 2 * π * ℤ` with `s - t ∈ [-1, 1]`.
  have hcos_sub : Real.cos (2 * Real.pi * ((s : ℝ) - (t : ℝ))) = 1 := by
    calc
      Real.cos (2 * Real.pi * ((s : ℝ) - (t : ℝ))) =
          Real.cos (2 * Real.pi * (s : ℝ) - 2 * Real.pi * (t : ℝ)) := by
        rw [mul_sub]
      _ = Real.cos (2 * Real.pi * (s : ℝ)) * Real.cos (2 * Real.pi * (t : ℝ)) +
            Real.sin (2 * Real.pi * (s : ℝ)) * Real.sin (2 * Real.pi * (t : ℝ)) :=
        Real.cos_sub _ _
      _ = Real.cos (2 * Real.pi * (t : ℝ)) ^ 2 + Real.sin (2 * Real.pi * (t : ℝ)) ^ 2 := by
        rw [hcos, hsin, sq, sq]
      _ = 1 := Real.cos_sq_add_sin_sq _
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp hcos_sub
  have h2pi : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hk_eq : (k : ℝ) = (s : ℝ) - (t : ℝ) :=
    mul_right_cancel₀ h2pi (by linarith)
  have hk_ge : (-1 : ℝ) ≤ (k : ℝ) := by linarith [s.2.1, t.2.2]
  have hk_le : (k : ℝ) ≤ (1 : ℝ) := by linarith [s.2.2, t.2.1]
  norm_cast at hk_ge hk_le
  -- Step 3: Split on the three integer values `k ∈ {-1, 0, 1}`.
  have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · norm_num at hk_eq
    have hs0 : s = 0 := Subtype.ext (show (s : ℝ) = 0 by linarith [s.2.1, t.2.2])
    have ht1 : t = 1 := Subtype.ext (show (t : ℝ) = 1 by linarith [s.2.1, t.2.2])
    subst hs0 ht1
    exact .inl ⟨rfl, rfl, by simpa using hρ⟩
  · norm_num at hk_eq
    have hst : s = t := Subtype.ext (show (s : ℝ) = (t : ℝ) by linarith)
    subst hst
    exact .inr (.inr ⟨rfl, hρ⟩)
  · norm_num at hk_eq
    have hs1 : s = 1 := Subtype.ext (show (s : ℝ) = 1 by linarith [s.2.2, t.2.1])
    have ht0 : t = 0 := Subtype.ext (show (t : ℝ) = 0 by linarith [s.2.2, t.2.1])
    subst hs1 ht0
    exact .inr (.inl ⟨rfl, rfl, by simpa using hρ⟩)

end JordanArc

section SpiralRealization

variable {V : Type*} [LinearOrder V]

private theorem sym2_mem_iff {e : Sym2 V} {z : V} :
    z ∈ e ↔ z = e.inf ∨ z = e.sup := by
  conv_lhs => rw [← PaperLib.Sym2.mk_inf_sup e]
  exact Sym2.mem_iff

private theorem sym2_not_isDiag_iff_inf_lt_sup {e : Sym2 V} :
    ¬ e.IsDiag ↔ e.inf < e.sup := by
  conv_lhs => rw [← PaperLib.Sym2.mk_inf_sup e]
  rw [Sym2.mk_isDiag_iff]
  exact (Sym2.inf_le_sup e).lt_iff_ne.symm

/-- Canonical spiral edge arc associated to an unordered pair `e : Sym2 V` in a linear order,
orienting `e` from `e.inf` to `e.sup`. -/
@[expose]
noncomputable def twistedEdgeArc (r : V → ℝ) (e : Sym2 V) :
    _root_.Path (twistedVertex r e.inf) (twistedVertex r e.sup) :=
  twistedSpiralPath r e.inf e.sup

/-- Definitional equality for `PaperLib.SimpleGraph.twistedEdgeArc`. -/
theorem twistedEdgeArc_def (r : V → ℝ) (e : Sym2 V) :
    twistedEdgeArc r e = twistedSpiralPath r e.inf e.sup :=
  rfl

/-- Pointwise evaluation of `PaperLib.SimpleGraph.twistedEdgeArc` at parameter `t : I`. -/
@[grind =]
theorem twistedEdgeArc_apply (r : V → ℝ) (e : Sym2 V) (t : I) :
    twistedEdgeArc r e t = twistedSpiralPath r e.inf e.sup t :=
  rfl

/-- For a strictly monotone positive radius map `r`, the spiral arc of any non-diagonal unordered
pair `e` is injective on `I`. -/
theorem twistedEdgeArc_injective {r : V → ℝ} (hr : StrictMono r) (hpos : ∀ v, 0 < r v)
    {e : Sym2 V} (he : ¬ e.IsDiag) :
    Function.Injective (twistedEdgeArc r e) :=
  twistedSpiralPath_injective (hpos e.inf) (hpos e.sup)
    (hr.injective.ne (sym2_not_isDiag_iff_inf_lt_sup.mp he).ne)

/-- For a strictly monotone positive radius map `r`, the spiral arc of any non-diagonal unordered
pair `e` is a closed topological embedding (a Jordan arc). -/
theorem twistedEdgeArc_isClosedEmbedding {r : V → ℝ} (hr : StrictMono r) (hpos : ∀ v, 0 < r v)
    {e : Sym2 V} (he : ¬ e.IsDiag) :
    Topology.IsClosedEmbedding (twistedEdgeArc r e) :=
  twistedSpiralPath_isClosedEmbedding (hpos e.inf) (hpos e.sup)
    (hr.injective.ne (sym2_not_isDiag_iff_inf_lt_sup.mp he).ne)

/-- At any strict interior parameter `t ∈ (0, 1)`, `PaperLib.SimpleGraph.twistedEdgeArc r e t`
avoids every placed vertex when `r` is strictly positive. -/
theorem twistedEdgeArc_ne_twistedVertex_of_mem_Ioo {r : V → ℝ} (hpos : ∀ v, 0 < r v)
    (e : Sym2 V) (w : V) {t : I} (ht : (t : ℝ) ∈ Set.Ioo 0 1) :
    twistedEdgeArc r e t ≠ twistedVertex r w :=
  twistedSpiralPath_ne_twistedVertex_of_mem_Ioo (hpos e.inf) (hpos e.sup) (hpos w) ht

private theorem twistedVertex_mem_range_twistedEdgeArc (r : V → ℝ) {e : Sym2 V} {z : V}
    (hz : z ∈ e) : twistedVertex r z ∈ Set.range (twistedEdgeArc r e) := by
  rcases sym2_mem_iff.mp hz with rfl | rfl
  · exact (twistedEdgeArc r e).source_mem_range
  · exact (twistedEdgeArc r e).target_mem_range

/-- Any two distinct non-diagonal unordered pairs `e ≠ f` sharing a vertex `z ∈ e` and `z ∈ f`
have spiral edge arcs intersecting exclusively at `{twistedVertex r z}`. -/
theorem range_twistedEdgeArc_inter_eq_singleton_of_mem {r : V → ℝ} (hr : StrictMono r)
    (hpos : ∀ v, 0 < r v) {e f : Sym2 V} (hef : e ≠ f) (he : ¬ e.IsDiag) (hf : ¬ f.IsDiag)
    {z : V} (hze : z ∈ e) (hzf : z ∈ f) :
    Set.range (twistedEdgeArc r e) ∩ Set.range (twistedEdgeArc r f) = {twistedVertex r z} := by
  have he_lt : e.inf < e.sup := sym2_not_isDiag_iff_inf_lt_sup.mp he
  have hf_lt : f.inf < f.sup := sym2_not_isDiag_iff_inf_lt_sup.mp hf
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr
    ⟨twistedVertex_mem_range_twistedEdgeArc r hze, twistedVertex_mem_range_twistedEdgeArc r hzf⟩)
  rintro q ⟨⟨s, rfl⟩, ⟨t, htf⟩⟩
  rw [Set.mem_singleton_iff]
  -- Step 1: Apply the spiral parameter-comparison trichotomy to `s` and `t`.
  have hst : twistedSpiralPath r e.inf e.sup s = twistedSpiralPath r f.inf f.sup t := htf.symm
  rcases twistedSpiralPath_eq_cases (hpos e.inf) (hpos e.sup) (hpos f.inf) (hpos f.sup) hst with
    ⟨rfl, rfl, hr_eq⟩ | ⟨rfl, rfl, hr_eq⟩ | ⟨rfl, hρ⟩
  · -- Endpoint case `(s, t) = (0, 1)` forces `z = e.inf = f.sup`.
    have hinf_sup : e.inf = f.sup := hr.injective hr_eq
    have hz_eq : z = e.inf := by
      rcases sym2_mem_iff.mp hze with hz1 | hz2
      · exact hz1
      · rcases sym2_mem_iff.mp hzf with hzf1 | hzf2
        · exfalso
          exact lt_irrefl z (by
            calc
              z = f.inf := hzf1
              _ < f.sup := hf_lt
              _ = e.inf := hinf_sup.symm
              _ < e.sup := he_lt
              _ = z := hz2.symm)
        · exfalso
          exact he_lt.ne (hinf_sup.trans (hzf2.symm.trans hz2))
    rw [hz_eq]
    exact (twistedEdgeArc r e).source
  · -- Endpoint case `(s, t) = (1, 0)` forces `z = e.sup = f.inf`.
    have hsup_inf : e.sup = f.inf := hr.injective hr_eq
    have hz_eq : z = e.sup := by
      rcases sym2_mem_iff.mp hze with hz1 | hz2
      · rcases sym2_mem_iff.mp hzf with hzf1 | hzf2
        · exfalso
          exact he_lt.ne (hz1.symm.trans (hzf1.trans hsup_inf.symm))
        · exfalso
          exact lt_irrefl z (by
            calc
              z = e.inf := hz1
              _ < e.sup := he_lt
              _ = f.inf := hsup_inf
              _ < f.sup := hf_lt
              _ = z := hzf2.symm)
      · exact hz2
    rw [hz_eq]
    exact (twistedEdgeArc r e).target
  · -- Step 2: Equal-parameter case `s = t`; analyze which endpoint equals `z`.
    rw [twistedRadiusInterp_apply, twistedRadiusInterp_apply] at hρ
    have hD : (1 - (s : ℝ)) * (r e.inf - r f.inf) + (s : ℝ) * (r e.sup - r f.sup) = 0 := by
      linarith
    rcases sym2_mem_iff.mp hze with rfl | rfl <;> rcases sym2_mem_iff.mp hzf with hzf' | hzf'
    · have hsup_ne : e.sup ≠ f.sup := fun hsup ↦
        hef (Sym2.inf_eq_inf_and_sup_eq_sup.mp ⟨hzf', hsup⟩)
      have hr_ne : r e.sup - r f.sup ≠ 0 := sub_ne_zero.mpr (hr.injective.ne hsup_ne)
      rw [hzf', sub_self, mul_zero, zero_add] at hD
      have hs0 : s = 0 := Subtype.ext ((mul_eq_zero.mp hD).resolve_right hr_ne)
      rw [hs0]
      exact (twistedEdgeArc r e).source
    · exact absurd hD (affineCombo_pos (sub_pos.mpr (hr (hzf' ▸ hf_lt)))
        (sub_pos.mpr (hr (hzf' ▸ he_lt))) s.2).ne'
    · exact absurd hD (affineCombo_neg (sub_neg.mpr (hr (hzf' ▸ he_lt)))
        (sub_neg.mpr (hr (hzf' ▸ hf_lt))) s.2).ne
    · have hinf_ne : e.inf ≠ f.inf := fun hinf ↦
        hef (Sym2.inf_eq_inf_and_sup_eq_sup.mp ⟨hinf, hzf'⟩)
      have hr_ne : r e.inf - r f.inf ≠ 0 := sub_ne_zero.mpr (hr.injective.ne hinf_ne)
      rw [hzf', sub_self, mul_zero, add_zero] at hD
      have hs1 : s = 1 :=
        Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hD).resolve_right hr_ne)).symm
      rw [hs1]
      exact (twistedEdgeArc r e).target

/-- Explicit interior parameter `t*` at which the spiral edge arcs of two strictly nested pairs
`e` and `f` intersect:
`(r f.inf - r e.inf) / ((r e.sup - r e.inf) - (r f.sup - r f.inf))`. -/
@[expose]
noncomputable def twistedIntersectionParam (r : V → ℝ) (e f : Sym2 V) : ℝ :=
  (r f.inf - r e.inf) / ((r e.sup - r e.inf) - (r f.sup - r f.inf))

/-- Definitional equality for `PaperLib.SimpleGraph.twistedIntersectionParam`. -/
theorem twistedIntersectionParam_def (r : V → ℝ) :
    twistedIntersectionParam r =
      fun e f ↦ (r f.inf - r e.inf) / ((r e.sup - r e.inf) - (r f.sup - r f.inf)) :=
  rfl

/-- Pointwise formula for `PaperLib.SimpleGraph.twistedIntersectionParam`. -/
@[grind =]
theorem twistedIntersectionParam_apply (r : V → ℝ) (e f : Sym2 V) :
    twistedIntersectionParam r e f =
      (r f.inf - r e.inf) / ((r e.sup - r e.inf) - (r f.sup - r f.inf)) :=
  rfl

private theorem twistedIntersectionParam_denom_ne_zero {r : V → ℝ} (hr : StrictMono r)
    {e f : Sym2 V} (h : PaperLib.Sym2.IsNested e f) :
    (r e.sup - r e.inf) - (r f.sup - r f.inf) ≠ 0 := by
  rcases PaperLib.Sym2.isNested_iff.mp h with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩
  · have hr1 := hr h1
    have hr3 := hr h3
    linarith
  · have hr1 := hr h1
    have hr3 := hr h3
    linarith

/-- Whenever `r` is strictly monotone and `PaperLib.Sym2.IsNested e f`, the crossing parameter
`PaperLib.SimpleGraph.twistedIntersectionParam r e f` lies strictly inside `(0, 1)`. -/
theorem twistedIntersectionParam_mem_Ioo {r : V → ℝ} (hr : StrictMono r) {e f : Sym2 V}
    (h : PaperLib.Sym2.IsNested e f) :
    twistedIntersectionParam r e f ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [twistedIntersectionParam_apply]
  rcases PaperLib.Sym2.isNested_iff.mp h with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩
  · have hr1 : r e.inf < r f.inf := hr h1
    have hr3 : r f.sup < r e.sup := hr h3
    have hnum : 0 < r f.inf - r e.inf := by linarith
    have hlt : r f.inf - r e.inf < (r e.sup - r e.inf) - (r f.sup - r f.inf) := by linarith
    have hden : 0 < (r e.sup - r e.inf) - (r f.sup - r f.inf) := hnum.trans hlt
    exact ⟨div_pos hnum hden, (div_lt_one hden).mpr hlt⟩
  · have hr1 : r f.inf < r e.inf := hr h1
    have hr3 : r e.sup < r f.sup := hr h3
    rw [← neg_div_neg_eq]
    have hnum : 0 < -(r f.inf - r e.inf) := by linarith
    have hlt : -(r f.inf - r e.inf) < -((r e.sup - r e.inf) - (r f.sup - r f.inf)) := by linarith
    have hden : 0 < -((r e.sup - r e.inf) - (r f.sup - r f.inf)) := hnum.trans hlt
    exact ⟨div_pos hnum hden, (div_lt_one hden).mpr hlt⟩

/-- For strictly monotone positive `r` and strictly nested pairs `e` and `f`, two spiral points
`twistedEdgeArc r e s` and `twistedEdgeArc r f t` coincide if and only if both parameters equal
`PaperLib.SimpleGraph.twistedIntersectionParam r e f`. -/
theorem twistedEdgeArc_eq_iff_eq_twistedIntersectionParam {r : V → ℝ} (hr : StrictMono r)
    (hpos : ∀ v, 0 < r v) {e f : Sym2 V} (h : PaperLib.Sym2.IsNested e f) (s t : I) :
    twistedEdgeArc r e s = twistedEdgeArc r f t ↔
      (s : ℝ) = twistedIntersectionParam r e f ∧ (t : ℝ) = twistedIntersectionParam r e f := by
  have hden : (r e.sup - r e.inf) - (r f.sup - r f.inf) ≠ 0 :=
    twistedIntersectionParam_denom_ne_zero hr h
  constructor
  · intro heq
    rcases twistedSpiralPath_eq_cases (hpos e.inf) (hpos e.sup) (hpos f.inf) (hpos f.sup) heq with
      ⟨_, _, hr_eq⟩ | ⟨_, _, hr_eq⟩ | ⟨hst, hρ⟩
    · exfalso
      exact h.disjoint e.inf ⟨sym2_mem_iff.mpr (.inl rfl),
        sym2_mem_iff.mpr (.inr (hr.injective hr_eq))⟩
    · exfalso
      exact h.disjoint e.sup ⟨sym2_mem_iff.mpr (.inr rfl),
        sym2_mem_iff.mpr (.inl (hr.injective hr_eq))⟩
    · rw [twistedRadiusInterp_apply, twistedRadiusInterp_apply] at hρ
      have ht_mul : (t : ℝ) * ((r e.sup - r e.inf) - (r f.sup - r f.inf)) =
          r f.inf - r e.inf := by linarith
      have ht_eq : (t : ℝ) = twistedIntersectionParam r e f := by
        rw [twistedIntersectionParam_apply, eq_div_iff hden]
        exact ht_mul
      exact ⟨hst ▸ ht_eq, ht_eq⟩
  · rintro ⟨hs, ht⟩
    have hst : s = t := Subtype.ext (hs.trans ht.symm)
    subst hst
    have hρ : twistedRadiusInterp r e.inf e.sup (s : ℝ) =
        twistedRadiusInterp r f.inf f.sup (s : ℝ) := by
      rw [twistedRadiusInterp_apply, twistedRadiusInterp_apply, hs,
        twistedIntersectionParam_apply]
      have hmul := div_mul_cancel₀ (r f.inf - r e.inf) hden
      linarith
    rw [twistedEdgeArc_apply, twistedEdgeArc_apply, twistedSpiralPath_def,
      twistedSpiralPath_def, hρ]

/-- For any two vertex-disjoint non-diagonal unordered pairs `e` and `f`, their spiral edge arcs
intersect if and only if `PaperLib.Sym2.IsNested e f`. -/
theorem range_twistedEdgeArc_inter_nonempty_iff_isNested {r : V → ℝ} (hr : StrictMono r)
    (hpos : ∀ v, 0 < r v) {e f : Sym2 V} (he : ¬ e.IsDiag) (hf : ¬ f.IsDiag)
    (hdisj : ∀ z : V, ¬ (z ∈ e ∧ z ∈ f)) :
    (Set.range (twistedEdgeArc r e) ∩ Set.range (twistedEdgeArc r f)).Nonempty ↔
      PaperLib.Sym2.IsNested e f := by
  have he_lt : e.inf < e.sup := sym2_not_isDiag_iff_inf_lt_sup.mp he
  have hf_lt : f.inf < f.sup := sym2_not_isDiag_iff_inf_lt_sup.mp hf
  constructor
  · rintro ⟨q, ⟨s, rfl⟩, ⟨t, htf⟩⟩
    -- Step 1: Vertex-disjointness eliminates the opposite-endpoint intersections `(0, 1), (1, 0)`.
    rcases twistedSpiralPath_eq_cases (hpos e.inf) (hpos e.sup) (hpos f.inf) (hpos f.sup)
        htf.symm with ⟨_, _, hr_eq⟩ | ⟨_, _, hr_eq⟩ | ⟨_, hρ⟩
    · exfalso
      exact hdisj e.inf ⟨sym2_mem_iff.mpr (.inl rfl),
        sym2_mem_iff.mpr (.inr (hr.injective hr_eq))⟩
    · exfalso
      exact hdisj e.sup ⟨sym2_mem_iff.mpr (.inr rfl),
        sym2_mem_iff.mpr (.inl (hr.injective hr_eq))⟩
    · -- Step 2: Equal-parameter radius equation `D(t) = 0` forces `t ∈ (0, 1)` and opposite signs.
      rw [twistedRadiusInterp_apply, twistedRadiusInterp_apply] at hρ
      have hD : (1 - (t : ℝ)) * (r e.inf - r f.inf) + (t : ℝ) * (r e.sup - r f.sup) = 0 := by
        linarith
      have hinf_ne : e.inf ≠ f.inf := fun hEq ↦
        hdisj e.inf ⟨sym2_mem_iff.mpr (.inl rfl), sym2_mem_iff.mpr (.inl hEq)⟩
      have hsup_ne : e.sup ≠ f.sup := fun hEq ↦
        hdisj e.sup ⟨sym2_mem_iff.mpr (.inr rfl), sym2_mem_iff.mpr (.inr hEq)⟩
      have hd0_ne : r e.inf - r f.inf ≠ 0 := sub_ne_zero.mpr (hr.injective.ne hinf_ne)
      have hd1_ne : r e.sup - r f.sup ≠ 0 := sub_ne_zero.mpr (hr.injective.ne hsup_ne)
      have ht0 : (t : ℝ) ≠ 0 := by
        intro ht0
        rw [ht0, sub_zero, one_mul, zero_mul, add_zero] at hD
        exact hd0_ne hD
      have ht1 : (t : ℝ) ≠ 1 := by
        intro ht1
        rw [ht1, sub_self, zero_mul, zero_add, one_mul] at hD
        exact hd1_ne hD
      have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 ht0.symm
      have ht_sub_pos : 0 < 1 - (t : ℝ) := sub_pos.mpr (lt_of_le_of_ne t.2.2 ht1)
      -- Step 3: Deduce `PaperLib.Sym2.IsNested e f` from opposite orders via strict mono `r`.
      rw [PaperLib.Sym2.isNested_iff]
      rcases lt_or_gt_of_ne hinf_ne with hinf_lt | hinf_gt
      · have hd0_neg : r e.inf - r f.inf < 0 := sub_neg.mpr (hr hinf_lt)
        have hd1_pos : 0 < r e.sup - r f.sup := by
          by_contra! hd1_nonpos
          have hneg : (1 - (t : ℝ)) * (r e.inf - r f.inf) +
              (t : ℝ) * (r e.sup - r f.sup) < 0 :=
            add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ht_sub_pos hd0_neg)
              (mul_nonpos_of_nonneg_of_nonpos ht_pos.le hd1_nonpos)
          exact hneg.ne hD
        exact .inl ⟨hinf_lt, hf_lt, hr.lt_iff_lt.mp (sub_pos.mp hd1_pos)⟩
      · have hd0_pos : 0 < r e.inf - r f.inf := sub_pos.mpr (hr hinf_gt)
        have hd1_neg : r e.sup - r f.sup < 0 := by
          by_contra! hd1_nonneg
          have hpos' : 0 < (1 - (t : ℝ)) * (r e.inf - r f.inf) +
              (t : ℝ) * (r e.sup - r f.sup) :=
            add_pos_of_pos_of_nonneg (mul_pos ht_sub_pos hd0_pos)
              (mul_nonneg ht_pos.le hd1_nonneg)
          exact hpos'.ne' hD
        exact .inr ⟨hinf_gt, he_lt, hr.lt_iff_lt.mp (sub_neg.mp hd1_neg)⟩
  · intro hnest
    let tStar : I := ⟨twistedIntersectionParam r e f,
      Set.Ioo_subset_Icc_self (twistedIntersectionParam_mem_Ioo hr hnest)⟩
    have heq : twistedEdgeArc r e tStar = twistedEdgeArc r f tStar :=
      (twistedEdgeArc_eq_iff_eq_twistedIntersectionParam hr hpos hnest tStar tStar).mpr ⟨rfl, rfl⟩
    exact ⟨twistedEdgeArc r e tStar, ⟨tStar, rfl⟩, ⟨tStar, heq.symm⟩⟩

/-- When `PaperLib.Sym2.IsNested e f`, the spiral edge arcs `twistedEdgeArc r e` and
`twistedEdgeArc r f` share a unique intersection point in `EuclideanSpace ℝ (Fin 2)`. -/
theorem existsUnique_mem_range_twistedEdgeArc_of_isNested {r : V → ℝ} (hr : StrictMono r)
    (hpos : ∀ v, 0 < r v) {e f : Sym2 V} (h : PaperLib.Sym2.IsNested e f) :
    ∃! q : EuclideanSpace ℝ (Fin 2),
      q ∈ Set.range (twistedEdgeArc r e) ∧ q ∈ Set.range (twistedEdgeArc r f) := by
  let tStar : I := ⟨twistedIntersectionParam r e f,
    Set.Ioo_subset_Icc_self (twistedIntersectionParam_mem_Ioo hr h)⟩
  have heq : twistedEdgeArc r e tStar = twistedEdgeArc r f tStar :=
    (twistedEdgeArc_eq_iff_eq_twistedIntersectionParam hr hpos h tStar tStar).mpr ⟨rfl, rfl⟩
  refine ⟨twistedEdgeArc r e tStar, ⟨⟨tStar, rfl⟩, ⟨tStar, heq.symm⟩⟩, ?_⟩
  rintro q ⟨⟨s, rfl⟩, ⟨t, htf⟩⟩
  obtain ⟨hs, _⟩ := (twistedEdgeArc_eq_iff_eq_twistedIntersectionParam hr hpos h s t).mp htf.symm
  have hs_eq : s = tStar := Subtype.ext hs
  rw [hs_eq]

/-- For any two distinct non-diagonal unordered pairs `e ≠ f`, the intersection of their spiral
edge arcs contains at most one point in `EuclideanSpace ℝ (Fin 2)`. -/
theorem subsingleton_range_twistedEdgeArc_inter {r : V → ℝ} (hr : StrictMono r)
    (hpos : ∀ v, 0 < r v) {e f : Sym2 V} (hef : e ≠ f) (he : ¬ e.IsDiag) (hf : ¬ f.IsDiag) :
    (Set.range (twistedEdgeArc r e) ∩ Set.range (twistedEdgeArc r f)).Subsingleton := by
  by_cases hshare : ∃ z : V, z ∈ e ∧ z ∈ f
  · obtain ⟨z, hze, hzf⟩ := hshare
    rw [range_twistedEdgeArc_inter_eq_singleton_of_mem hr hpos hef he hf hze hzf]
    exact Set.subsingleton_singleton
  · have hdisj : ∀ z : V, ¬ (z ∈ e ∧ z ∈ f) := fun z hz ↦ hshare ⟨z, hz⟩
    intro q₁ hq₁ q₂ hq₂
    have hnest : PaperLib.Sym2.IsNested e f :=
      (range_twistedEdgeArc_inter_nonempty_iff_isNested hr hpos he hf hdisj).mp ⟨q₁, hq₁⟩
    obtain ⟨q, _, huniq⟩ := existsUnique_mem_range_twistedEdgeArc_of_isNested hr hpos hnest
    exact (huniq q₁ hq₁).trans (huniq q₂ hq₂).symm

/-- Topological realization equivalence: for any simple graph `G` on `V` and any strictly monotone
positive radius map `r : V → ℝ`, two edges `e, f ∈ G.edgeSet` cross in
`PaperLib.SimpleGraph.twistedCrossing G` if and only if they are vertex-disjoint and their spiral
edge arcs intersect in `EuclideanSpace ℝ (Fin 2)`. -/
theorem twistedCrossing_adj_iff_spiral_inter {r : V → ℝ} (hr : StrictMono r)
    (hpos : ∀ v, 0 < r v) (G : SimpleGraph V) {e f : Sym2 V}
    (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) :
    (twistedCrossing G).Adj e f ↔
      (∀ z : V, ¬ (z ∈ e ∧ z ∈ f)) ∧
        (Set.range (twistedEdgeArc r e) ∩ Set.range (twistedEdgeArc r f)).Nonempty := by
  have he_nd : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet he
  have hf_nd : ¬ f.IsDiag := G.not_isDiag_of_mem_edgeSet hf
  rw [twistedCrossing_adj]
  constructor
  · rintro ⟨_, _, hnest⟩
    exact ⟨hnest.disjoint,
      (range_twistedEdgeArc_inter_nonempty_iff_isNested hr hpos he_nd hf_nd hnest.disjoint).mpr
        hnest⟩
  · rintro ⟨hdisj, hne⟩
    exact ⟨he, hf,
      (range_twistedEdgeArc_inter_nonempty_iff_isNested hr hpos he_nd hf_nd hdisj).mp hne⟩

end SpiralRealization

section CanonicalRadii

/-- Canonical spiral realization equivalence on `Fin n` via the strictly monotone positive radius
map `fun i : Fin n ↦ (i : ℝ) + 1`. -/
theorem twistedCrossing_adj_iff_spiral_inter_fin {n : ℕ} (G : SimpleGraph (Fin n))
    {e f : Sym2 (Fin n)} (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) :
    (twistedCrossing G).Adj e f ↔
      (∀ z : Fin n, ¬ (z ∈ e ∧ z ∈ f)) ∧
        (Set.range (twistedEdgeArc (fun i : Fin n ↦ (i : ℝ) + 1) e) ∩
          Set.range (twistedEdgeArc (fun i : Fin n ↦ (i : ℝ) + 1) f)).Nonempty :=
  twistedCrossing_adj_iff_spiral_inter (r := fun i : Fin n ↦ (i : ℝ) + 1)
    (fun i j hij ↦ by
      have hcast : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := Nat.cast_lt.mpr hij
      linarith)
    (fun _ ↦ by positivity) G he hf

/-- Canonical spiral realization equivalence on `ℕ` via the strictly monotone positive radius map
`fun n : ℕ ↦ (n : ℝ) + 1`. -/
theorem twistedCrossing_adj_iff_spiral_inter_nat (G : SimpleGraph ℕ)
    {e f : Sym2 ℕ} (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) :
    (twistedCrossing G).Adj e f ↔
      (∀ z : ℕ, ¬ (z ∈ e ∧ z ∈ f)) ∧
        (Set.range (twistedEdgeArc (fun n : ℕ ↦ (n : ℝ) + 1) e) ∩
          Set.range (twistedEdgeArc (fun n : ℕ ↦ (n : ℝ) + 1) f)).Nonempty :=
  twistedCrossing_adj_iff_spiral_inter (r := fun n : ℕ ↦ (n : ℝ) + 1)
    (fun a b hab ↦ by
      have hcast : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
      linarith)
    (fun _ ↦ by positivity) G he hf

/-- Canonical spiral realization equivalence on `ℝ` via the strictly monotone positive exponential
radius map `Real.exp : ℝ → ℝ`. -/
theorem twistedCrossing_adj_iff_spiral_inter_real (G : SimpleGraph ℝ)
    {e f : Sym2 ℝ} (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) :
    (twistedCrossing G).Adj e f ↔
      (∀ z : ℝ, ¬ (z ∈ e ∧ z ∈ f)) ∧
        (Set.range (twistedEdgeArc Real.exp e) ∩
          Set.range (twistedEdgeArc Real.exp f)).Nonempty :=
  twistedCrossing_adj_iff_spiral_inter (fun _ _ h ↦ Real.exp_lt_exp.mpr h) Real.exp_pos G he hf

/-- Positive geometric witness on `Fin 4`: the nested edges `s(0, 3)` and `s(1, 2)` have
intersecting canonical spiral edge arcs in `EuclideanSpace ℝ (Fin 2)`. -/
theorem spiral_inter_fin_four_nested_nonempty :
    (Set.range (twistedEdgeArc (fun i : Fin 4 ↦ (i : ℝ) + 1) s(0, 3)) ∩
      Set.range (twistedEdgeArc (fun i : Fin 4 ↦ (i : ℝ) + 1) s(1, 2))).Nonempty := by
  have he : s((0 : Fin 4), 3) ∈ (⊤ : SimpleGraph (Fin 4)).edgeSet := by decide
  have hf : s((1 : Fin 4), 2) ∈ (⊤ : SimpleGraph (Fin 4)).edgeSet := by decide
  have hadj : (twistedCrossing (⊤ : SimpleGraph (Fin 4))).Adj s(0, 3) s(1, 2) := by
    rw [twistedCrossing_adj]
    exact ⟨he, hf, by decide⟩
  exact ((twistedCrossing_adj_iff_spiral_inter_fin ⊤ he hf).mp hadj).2

/-- Negative geometric witness on `Fin 4`: the interleaved edges `s(0, 2)` and `s(1, 3)` have
disjoint canonical spiral edge arcs in `EuclideanSpace ℝ (Fin 2)`. -/
theorem spiral_inter_fin_four_interleaved_eq_empty :
    Set.range (twistedEdgeArc (fun i : Fin 4 ↦ (i : ℝ) + 1) s(0, 2)) ∩
      Set.range (twistedEdgeArc (fun i : Fin 4 ↦ (i : ℝ) + 1) s(1, 3)) = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty]
  intro hne
  have he : s((0 : Fin 4), 2) ∈ (⊤ : SimpleGraph (Fin 4)).edgeSet := by decide
  have hf : s((1 : Fin 4), 3) ∈ (⊤ : SimpleGraph (Fin 4)).edgeSet := by decide
  have hdisj : ∀ z : Fin 4, ¬ (z ∈ s((0 : Fin 4), 2) ∧ z ∈ s((1 : Fin 4), 3)) := by decide
  have hadj := (twistedCrossing_adj_iff_spiral_inter_fin ⊤ he hf).mpr ⟨hdisj, hne⟩
  rw [twistedCrossing_adj] at hadj
  exact (by decide : ¬ PaperLib.Sym2.IsNested s((0 : Fin 4), 2) s((1 : Fin 4), 3)) hadj.2.2

end CanonicalRadii

end PaperLib.SimpleGraph
